import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Sanity
import Canon.InfinityCat.Cofinal
import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductValues
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.TwoCocyclesNotContractible
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SatakeTheory.IndCompletion.HomotopyEquivalenceRealisation

/-!
# Tests of homotopy equivalences of simplicial sets

Isomorphisms and the collapse of the interval are homotopy equivalences; the collapse of two
points, the inclusion of one of two points and the map from the empty simplicial set to the point
are not, and neither is the collapse of the Eilenberg–MacLane space `K(ℤ/2, 2)`: a bijection on
components is not enough.

The notion is that of the simplicial category of simplicial sets, with homotopies on cylinders, in
path spaces or as edges of the simplicial sets of maps.  It is preserved by simplicial functors, by
products, by geometric realisation, both of simplicial objects and to spaces, and by the singular
simplicial set.  It agrees with the auxiliary notion in the definition of cofinal maps, and between
Kan complexes with the weak homotopy equivalences, with the isomorphisms up to the generated
homotopy relation, and with the maps whose geometric realisation is a homotopy equivalence.
-/

namespace InfinityFoundations.HomotopyEquivalenceSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.JoinSliceSanity (emptySSet fromEmpty homotopyMk)

/-- The notion is the one that cofinality uses. -/
theorem iff_infinityCat {A B : SSet.{u}} (f : A ⟶ B) :
    IsHomotopyEquivalence f ↔ InfinityCat.IsHomotopyEquivalence f :=
  Iff.rfl

/-- The constant homotopy. -/
noncomputable def reflHomotopy {A B : SSet.{u}} (f : A ⟶ B) : SSet.Homotopy f f :=
  homotopyMk (fst _ _ ≫ f) (by rw [← Category.assoc]; simp) (by rw [← Category.assoc]; simp)

/-- An isomorphism is a homotopy equivalence. -/
theorem of_iso {A B : SSet.{u}} (e : A ≅ B) : IsHomotopyEquivalence e.hom :=
  ⟨e.inv, ⟨e.hom_inv_id ▸ reflHomotopy _⟩, ⟨e.inv_hom_id ▸ reflHomotopy _⟩⟩

/-- The contraction `(i, t) ↦ i ∧ t` of the interval to its initial vertex. -/
def minInterval : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun z ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun i := min ((SSet.stdSimplex.objEquiv z.1).toOrderHom i)
        ((SSet.stdSimplex.objEquiv z.2).toOrderHom i)
      monotone' _ _ hij := min_le_min
        ((SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone hij)
        ((SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij) })
  naturality _ _ _ := rfl

/-- The interval is homotopy equivalent to the point. -/
theorem interval_toPoint :
    IsHomotopyEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
  refine ⟨SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0), ⟨homotopyMk minInterval ?_ ?_⟩,
    ⟨homotopyMk (fst _ _) ?_ ?_⟩⟩
  · rw [SSet.comp_const]
    ext m z
    refine congrArg SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
    exact min_eq_right (Fin.zero_le _)
  · ext m z
    refine (congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ ((SSet.stdSimplex.objEquiv z).toOrderHom) (funext fun i ↦ ?_)))).trans
        (Equiv.symm_apply_apply _ _)
    exact min_eq_left (Fin.le_last _)
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The discrete simplicial set with two vertices. -/
def twoPoints : SSet.{u} := (Functor.const _).obj (ULift.{u} Bool)

/-- A map to two points takes the two ends of an edge to the same point. -/
lemma twoPoints_δ_eq {Z : SSet.{u}} (f : Z ⟶ twoPoints.{u}) (z : Z _⦋1⦌) :
    f.app _ (Z.δ 0 z) = f.app _ (Z.δ 1 z) :=
  (NatTrans.naturality_apply f (SimplexCategory.δ 0).op z).trans
    (NatTrans.naturality_apply f (SimplexCategory.δ 1).op z).symm

/-- Homotopic maps into two points agree on vertices. -/
lemma twoPoints_homotopy {A : SSet.{u}} {f g : A ⟶ twoPoints.{u}} (H : SSet.Homotopy f g)
    (a : A _⦋0⦌) : f.app _ a = g.app _ a := by
  have h := twoPoints_δ_eq H.h (show A _⦋1⦌ × Δ[1] _⦋1⦌ from
    (A.σ 0 a, SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  have hv (i : Fin 2) : A.δ i (A.σ 0 a) = a := by
    fin_cases i
    · exact ConcreteCategory.congr_hom (A.δ_comp_σ_self (i := 0)) a
    · exact ConcreteCategory.congr_hom (A.δ_comp_σ_succ (i := 0)) a
  refine (congrArg (fun k : A ⟶ twoPoints ↦ k.app (op ⦋0⦌) a) H.h₀).symm.trans
    (Eq.trans ?_ (congrArg (fun k : A ⟶ twoPoints ↦ k.app (op ⦋0⦌) a) H.h₁))
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact congrArg (H.h.app (op ⦋0⦌)) (Prod.ext (hv 1).symm
      (SSet.stdSimplex.obj₀Equiv.injective rfl))
  · exact congrArg (H.h.app (op ⦋0⦌)) (Prod.ext (hv 0)
      (SSet.stdSimplex.obj₀Equiv.injective rfl))

/-- Two points are not homotopy equivalent to one, by the collapse. -/
theorem twoPoints_toPoint_not :
    ¬ IsHomotopyEquivalence (SSet.stdSimplex.isTerminalObj₀.from twoPoints.{u}) := by
  rintro ⟨g, ⟨H⟩, -⟩
  have hf := twoPoints_homotopy H (ULift.up false)
  have ht := twoPoints_homotopy H (ULift.up true)
  have e : (SSet.stdSimplex.isTerminalObj₀.from twoPoints.{u}).app (op ⦋0⦌) (ULift.up false) =
      (SSet.stdSimplex.isTerminalObj₀.from twoPoints.{u}).app (op ⦋0⦌) (ULift.up true) :=
    SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have := hf.symm.trans ((congrArg (g.app (op ⦋0⦌)) e).trans ht)
  exact Bool.false_ne_true (congrArg ULift.down this)

/-- The inclusion of one of two points is not a homotopy equivalence. -/
theorem point_toTwoPoints_not :
    ¬ IsHomotopyEquivalence (SSet.const (show twoPoints.{u} _⦋0⦌ from ULift.up true) :
      Δ[0] ⟶ twoPoints.{u}) := by
  rintro ⟨g, -, ⟨H⟩⟩
  have := twoPoints_homotopy H (ULift.up false)
  exact Bool.false_ne_true (congrArg ULift.down this).symm

/-- The empty simplicial set is not homotopy equivalent to the point. -/
theorem empty_toPoint_not : ¬ IsHomotopyEquivalence (fromEmpty (Δ[0] : SSet.{u})) :=
  fun ⟨g, _⟩ ↦ PEmpty.elim (g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))

open HigherCat InfinityCat in
/-- The simplicial set of two-cocycles `K(ℤ/2, 2)` has one vertex, but it is not homotopy
equivalent to the point. -/
theorem twoCocycles_toPoint_not :
    ¬ IsHomotopyEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (twoCocycles : SSet.{0})) := by
  rintro ⟨g, ⟨H⟩, -⟩
  rw [show SSet.stdSimplex.isTerminalObj₀.from (twoCocycles : SSet.{0}) ≫ g =
    SSet.const (g.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) from
      (congrArg (· ≫ g) (SSet.stdSimplex.isTerminalObj₀.hom_ext _
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))).trans (SSet.const_comp ..)] at H
  exact (TwoCocyclesMapSpace.isEmpty_homotopy_const_id _).false H

open HigherCat InfinityCat in
/-- A homotopy equivalence of simplicial sets, Kan or not, is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isHomotopyEquivalence {A B : SSet.{u}} (f : A ⟶ B)
    (h : InfinityFoundations.IsHomotopyEquivalence f) : HigherCat.IsWeakEquivalence f :=
  InfinityCat.IsHomotopyEquivalence.isWeakEquivalence h

open HigherCat InfinityCat in
/-- Between Kan complexes the homotopy equivalences are exactly the weak homotopy equivalences. -/
theorem iff_isWeakEquivalence {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]
    (f : A ⟶ B) :
    InfinityFoundations.IsHomotopyEquivalence f ↔ HigherCat.IsWeakEquivalence f :=
  ⟨fun h => InfinityCat.IsHomotopyEquivalence.isWeakEquivalence h,
    fun h => isHomotopyEquivalence_of_isWeakEquivalence h⟩

open HigherCat in
/-- Between Kan complexes nothing changes when homotopy is replaced by the equivalence relation
that it generates. -/
theorem iff_homotopyClasses {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]
    (f : A ⟶ B) :
    IsHomotopyEquivalence f ↔
    ∃ g : B ⟶ A, HomotopyClass.mk (f ≫ g) = HomotopyClass.mk (𝟙 A) ∧
      HomotopyClass.mk (g ≫ f) = HomotopyClass.mk (𝟙 B) :=
  ⟨fun ⟨g, hA, hB⟩ => ⟨g, Quot.sound hA, Quot.sound hB⟩,
    fun ⟨g, hA, hB⟩ => ⟨g, nonempty_homotopy_of_mk_eq hA, nonempty_homotopy_of_mk_eq hB⟩⟩

/-- Homotopy equivalences between Kan complexes are closed under composition. -/
theorem comp {A B C : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    {f : A ⟶ B} {g : B ⟶ C} (hf : IsHomotopyEquivalence f) (hg : IsHomotopyEquivalence g) :
    IsHomotopyEquivalence (f ≫ g) :=
  (iff_isWeakEquivalence _).2
    (((iff_isWeakEquivalence f).1 hf).comp ((iff_isWeakEquivalence g).1 hg))

/-- The value of a path in `X` at one of its ends. -/
noncomputable def pathEnd (X : SSet.{u}) (i : Fin 2) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev _).app X

/-- The notion with homotopies as families of paths: maps to the cotensor with the interval. -/
theorem iff_pathEnd {A B : SSet.{u}} (f : A ⟶ B) : IsHomotopyEquivalence f ↔ ∃ g : B ⟶ A,
    (∃ h : A ⟶ (ihom Δ[1]).obj A, h ≫ pathEnd A 0 = f ≫ g ∧ h ≫ pathEnd A 1 = 𝟙 A) ∧
      ∃ h : B ⟶ (ihom Δ[1]).obj B, h ≫ pathEnd B 0 = g ≫ f ∧ h ≫ pathEnd B 1 = 𝟙 B := by
  have key : ∀ {A B : SSet.{u}} (f g : A ⟶ B), Nonempty (SSet.Homotopy f g) ↔
      ∃ h : A ⟶ (ihom Δ[1]).obj B, h ≫ pathEnd B 0 = f ∧ h ≫ pathEnd B 1 = g := by
    intro A B f g
    have h1 (H : Δ[1] ⊗ A ⟶ B) (i : Fin 2) : MonoidalClosed.curry H ≫ pathEnd B i =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ H := by
      conv_rhs => rw [← MonoidalClosed.uncurry_curry H, MonoidalClosed.uncurry_eq]
      rw [pathEnd, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
    constructor
    · rintro ⟨H⟩
      refine ⟨MonoidalClosed.curry ((β_ _ _).hom ≫ H.h), ?_, ?_⟩
      · refine (h1 _ 0).trans (((Category.assoc _ _ _).symm.trans ?_).trans H.h₀)
        exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      · refine (h1 _ 1).trans (((Category.assoc _ _ _).symm.trans ?_).trans H.h₁)
        exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    · rintro ⟨h, rfl, rfl⟩
      obtain ⟨H, rfl⟩ : ∃ H, h = MonoidalClosed.curry H :=
        ⟨_, (MonoidalClosed.curry_uncurry h).symm⟩
      refine ⟨homotopyMk ((β_ _ _).hom ≫ H) ?_ ?_⟩
      · rw [h1, ← Category.assoc]
        exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      · rw [h1, ← Category.assoc]
        exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  simp only [← key]
  rfl

section SimplicialCategory

open SimplicialCategory SatakeTheory.HomotopyEquivalence

/-- The simplicial homotopy equivalences of a simplicial category: the morphisms with an inverse up
to edges of the simplicial sets of maps. -/
def IsSimplicialHomotopyEquivalence {C : Type*} [Category.{u} C] [SimplicialCategory C] {X Y : C}
    (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (SSet.Edge (homEquiv' X X (f ≫ g)) (homEquiv' X X (𝟙 X))) ∧
    Nonempty (SSet.Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 Y)))

/-- The notion is that of the simplicial category of simplicial sets. -/
theorem iff_isSimplicialHomotopyEquivalence {A B : SSet.{u}} (f : A ⟶ B) :
    IsHomotopyEquivalence f ↔ IsSimplicialHomotopyEquivalence f :=
  isHomotopyEquivalence_iff_edge f

section Functor

variable {C : Type*} [Category.{u} C] [SimplicialCategory C] {X Y Z : C}

/-- Composition with a morphism after it, on the vertices of the simplicial sets of maps. -/
theorem homEquiv'_comp_left (h : Z ⟶ X) (f : X ⟶ Y) :
    homEquiv' Z Y (h ≫ f) = (eHomWhiskerLeft SSet.{u} Z f).app _ (homEquiv' Z X h) := by
  refine congrArg (SSet.unitHomEquiv _)
    (show eHomEquiv SSet.{u} (h ≫ f) = eHomEquiv SSet.{u} h ≫ eHomWhiskerLeft SSet.{u} Z f from ?_)
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc, unitors_inv_equal]

/-- Composition with a morphism before it, on the vertices of the simplicial sets of maps. -/
theorem homEquiv'_comp_right (f : X ⟶ Y) (h : Y ⟶ Z) :
    homEquiv' X Z (f ≫ h) = (eHomWhiskerRight SSet.{u} f Z).app _ (homEquiv' Y Z h) := by
  refine congrArg (SSet.unitHomEquiv _)
    (show eHomEquiv SSet.{u} (f ≫ h) = eHomEquiv SSet.{u} h ≫ eHomWhiskerRight SSet.{u} f Z from ?_)
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc]

/-- In a simplicial category whose simplicial sets of maps are Kan complexes the simplicial homotopy
equivalences are the morphisms that induce homotopy equivalences of simplicial sets of maps. -/
theorem isSimplicialHomotopyEquivalence_iff [∀ Z W : C, SSet.KanComplex (sHom Z W)] (f : X ⟶ Y) :
    IsSimplicialHomotopyEquivalence f ↔
      ∀ Z : C, IsHomotopyEquivalence (eHomWhiskerLeft SSet.{u} Z f) := by
  refine ⟨fun h Z => isHomotopyEquivalence_whiskerLeft Z f h, fun h => ?_⟩
  have b (Z : C) := InfinityCat.IsHomotopyEquivalence.bijective_mapπ₀ (h Z)
  obtain ⟨c, hc⟩ := (b Y).2 (SSet.π₀.mk (homEquiv' Y Y (𝟙 Y)))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨g, rfl⟩ := (homEquiv' Y X).surjective v
  replace hc : SSet.π₀.mk (homEquiv' Y Y (g ≫ f)) = SSet.π₀.mk (homEquiv' Y Y (𝟙 Y)) := by
    rw [homEquiv'_comp_left]
    exact hc
  refine ⟨g, HigherCat.nonempty_edge_of_π₀_mk_eq _ ((b X).1 ?_),
    HigherCat.nonempty_edge_of_π₀_mk_eq _ hc⟩
  have h1 := congrArg (SSet.mapπ₀ (eHomWhiskerRight SSet.{u} f Y)) hc
  change SSet.π₀.mk _ = SSet.π₀.mk _ at h1 ⊢
  rw [← homEquiv'_comp_right, ← homEquiv'_comp_right, Category.comp_id] at h1
  rwa [← homEquiv'_comp_left, ← homEquiv'_comp_left, Category.assoc, Category.id_comp]

/-- A simplicial functor to simplicial sets carries the simplicial homotopy equivalences of any
simplicial category to homotopy equivalences. -/
theorem enrichedFunctor_map (F : EnrichedFunctor SSet.{u} C SSet.{u}) {f : X ⟶ Y}
    (hf : IsSimplicialHomotopyEquivalence f) :
    IsHomotopyEquivalence ((eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫ F.map X Y)) :=
  isHomotopyEquivalence_mapHom F f hf

end Functor

/-- The simplicial set `A` is the geometric realisation of the simplicial object `X` in simplicial
sets, by the maps `a n`: the coend of the products `Xₙ × Δⁿ`. -/
def IsRealisation (X : SimplicialObject SSet.{u}) {A : SSet.{u}}
    (a : ∀ n : SimplexCategory, X.obj (op n) ⊗ SSet.stdSimplex.obj n ⟶ A) : Prop :=
  (∀ (m n) (θ : m ⟶ n), X.map θ.op ▷ _ ≫ a m = _ ◁ SSet.stdSimplex.map θ ≫ a n) ∧
    ∀ (Z : SSet.{u}) (φ : ∀ n : SimplexCategory, X.obj (op n) ⊗ SSet.stdSimplex.obj n ⟶ Z),
      (∀ (m n) (θ : m ⟶ n), X.map θ.op ▷ _ ≫ φ m = _ ◁ SSet.stdSimplex.map θ ≫ φ n) →
        ∃! d : A ⟶ Z, ∀ n, a n ≫ d = φ n

/-- The diagonal is the geometric realisation. -/
theorem isRealisation_diagonalLeg (X : SimplicialObject SSet.{u}) :
    IsRealisation X (diagonalLeg X) :=
  ⟨fun _ _ θ => diagonalLeg_wedge X θ,
    fun _ φ hφ => existsUnique_diagonalLeg_comp X φ fun θ => hφ _ _ θ⟩

variable {X Y : SimplicialObject SSet.{u}} {A A' B : SSet.{u}}
  {a : ∀ n : SimplexCategory, X.obj (op n) ⊗ SSet.stdSimplex.obj n ⟶ A}
  {a' : ∀ n : SimplexCategory, X.obj (op n) ⊗ SSet.stdSimplex.obj n ⟶ A'}
  {b : ∀ n : SimplexCategory, Y.obj (op n) ⊗ SSet.stdSimplex.obj n ⟶ B}

/-- Two realisations are isomorphic. -/
theorem IsRealisation.exists_iso (ha : IsRealisation X a) (ha' : IsRealisation X a') :
    ∃ e : A ≅ A', ∀ n, a n ≫ e.hom = a' n := by
  obtain ⟨d, hd, -⟩ := ha.2 A' a' ha'.1
  obtain ⟨d', hd', -⟩ := ha'.2 A a ha.1
  refine ⟨⟨d, d', (ha.2 A a ha.1).unique (fun n => ?_) (fun n => Category.comp_id _),
    (ha'.2 A' a' ha'.1).unique (fun n => ?_) (fun n => Category.comp_id _)⟩, hd⟩
  · rw [← Category.assoc, hd, hd']
  · rw [← Category.assoc, hd', hd]

/-- Geometric realisation carries the simplicial homotopy equivalences of simplicial objects to
homotopy equivalences. -/
theorem realisation_map (ha : IsRealisation X a) (hb : IsRealisation Y b) {f : X ⟶ Y}
    (hf : IsSimplicialHomotopyEquivalence f) {φ : A ⟶ B}
    (hφ : ∀ n, a n ≫ φ = f.app (op n) ▷ _ ≫ b n) : IsHomotopyEquivalence φ := by
  obtain ⟨e, he⟩ := ha.exists_iso (isRealisation_diagonalLeg X)
  obtain ⟨e', he'⟩ := (isRealisation_diagonalLeg Y).exists_iso hb
  have h := InfinityCat.IsHomotopyEquivalence.iso_comp (InfinityCat.IsHomotopyEquivalence.comp_iso
    (isHomotopyEquivalence_diagonalMap f hf) e') e
  have h1 : ∀ n, diagonalLeg X n ≫ diagonalMap f = f.app (op n) ▷ _ ≫ diagonalLeg Y n := fun n => by
    ext c x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (SSet.stdSimplex.objEquiv x.2).op) c) x.1)
  have h2 : φ = e.hom ≫ diagonalMap f ≫ e'.hom := (ha.2 B (fun n => f.app (op n) ▷ _ ≫ b n)
    fun m n θ => by
      rw [← comp_whiskerRight_assoc, f.naturality, comp_whiskerRight_assoc, hb.1 m n θ,
        whisker_exchange_assoc]).unique hφ fun n => by
    rw [← Category.assoc, he, ← Category.assoc, h1, Category.assoc, he']
  rw [h2]
  exact h

end SimplicialCategory

/-- Products with homotopy equivalences. -/
theorem tensorHom {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'} (hf : IsHomotopyEquivalence f)
    (hg : IsHomotopyEquivalence g) : IsHomotopyEquivalence (f ⊗ₘ g) :=
  InfinityCat.IsHomotopyEquivalence.tensorHom hf hg

/-- The geometric realisation of a homotopy equivalence is a homotopy equivalence of spaces. -/
theorem toTop_map {A B : SSet.{u}} {f : A ⟶ B} (hf : IsHomotopyEquivalence f) :
    (SSet.toTop.map f).hom.IsHomotopyEquiv :=
  SatakeTheory.HomotopyEquivalence.isHomotopyEquiv_toTop_map hf

/-- The singular simplicial set of a homotopy equivalence of spaces is a homotopy equivalence. -/
theorem toSSet_map {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : f.hom.IsHomotopyEquiv) :
    IsHomotopyEquivalence (TopCat.toSSet.map f) :=
  SatakeTheory.HomotopyEquivalence.isHomotopyEquivalence_toSSet_map hf

open HigherCat CobordismProgram.Realization in
/-- Between Kan complexes the homotopy equivalences are the maps whose geometric realisation is a
homotopy equivalence of spaces. -/
theorem iff_toTop_map {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] (f : A ⟶ B) :
    IsHomotopyEquivalence f ↔ (SSet.toTop.map f).hom.IsHomotopyEquiv := by
  refine ⟨toTop_map, fun h => (iff_isWeakEquivalence f).2 ?_⟩
  refine (isWeakEquivalence_sSetTopAdj_unit B).of_comp_right ?_
  rw [show f ≫ sSetTopAdj.unit.app B = sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (SSet.toTop.map f)
    from sSetTopAdj.unit.naturality f]
  exact (isWeakEquivalence_sSetTopAdj_unit A).comp
    (isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _ h)

end InfinityFoundations.HomotopyEquivalenceSanity
