import Canon.AlgebraicTopology.Quasicategory.Enriched.FunctorSpace
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.AlgebraicTopology.SimplicialSpace.Rezk.Basic
import Canon.InfinityCat.UnitTransformation


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}


instance kanComplex_constDiscrete (X : Type u) :
    KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj X : SSet.{u}) := by
  have hc : ∀ {m : ℕ} (g : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)
      (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k), g.app k y = yonedaEquiv g := fun g k y => by
    conv_lhs => rw [← yonedaEquiv.symm_apply_apply g]
    rfl
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      yonedaEquiv (f j hj) = yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          yonedaEquiv (f j hj) = yonedaEquiv (f k hk) := fun j k hj hk hjk => by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [hc, hc] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  let x : X := yonedaEquiv (f j₀ hj₀)
  refine ⟨(yonedaEquiv (X := (Functor.const _).obj X) (n := ⦋n + 1⦌)).symm x,
    fun j hj => yonedaEquiv.injective ?_⟩
  rw [← hc (stdSimplex.δ j ≫ _) (op ⦋n⦌) (yonedaEquiv (𝟙 _)), NatTrans.comp_app_apply, hc,
    Equiv.apply_symm_apply, key]


structure MonoidalUnitSection (q : V ⟶ deltaOpNerve.{u}) where
  sec : deltaOpNerve.{u} ⟶ V
  sec_comp : sec ≫ q = 𝟙 _
  isCocartesian (e : deltaOpNerve.{u} _⦋1⦌) : IsCocartesianEdge q (sec.app _ e)

def relativeFunctorSpace.ofHom {A B C : SSet.{u}} {f : A ⟶ B} {p : C ⟶ B} (F : A ⟶ C)
    (hF : F ≫ p = f) : (relativeFunctorSpace f p) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

def enrichedCategoriesOn.ofHom (S : SSet.{u}) (F : operatorsOn S ⟶ V)
    (hF : F ≫ q = operatorsOnSpace S)
    (hI : ∀ e, IsPlanarInertEdge (operatorsOnSpace S) e → IsPlanarInertEdge q (F.app _ e)) :
    (enrichedCategoriesOn S q) _⦋0⦌ := by
  refine ⟨relativeFunctorSpace.ofHom F hF, ?_⟩
  have hv : relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom F hF) = F := by
    rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom, ← yonedaEquiv_comp,
      Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]
  have hle : Subcomplex.ofSimplex (relativeFunctorSpace.ofHom F hF) ≤ Subcomplex.largestWith _ 0
      fun v => ∀ e, IsPlanarInertEdge (operatorsOnSpace S) e →
        IsPlanarInertEdge q ((relativeFunctorSpace.toHom v).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, hv]
    exact hI
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

def trivialCategory (I : MonoidalUnitSection q) (S : SSet.{u}) [S.KanComplex] :
    CategoricalAlgebraOnSpace q where
  obj := S
  kan := inferInstance
  alg := enrichedCategoriesOn.ofHom S (operatorsOnSpace S ≫ I.sec)
    (by rw [Category.assoc, I.sec_comp, Category.comp_id]) fun e he => ⟨by
      have h : q.app _ (I.sec.app _ ((operatorsOnSpace S).app _ e)) =
          (operatorsOnSpace S).app _ e := by rw [← NatTrans.comp_app_apply, I.sec_comp]; rfl
      rw [NatTrans.comp_app_apply, h]; exact he.1, by solve_by_elim [I.isCocartesian, he.1]⟩

abbrev finTrivialCategory (I : MonoidalUnitSection q) (n : ℕ) : CategoricalAlgebraOnSpace q :=
  trivialCategory I ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin (n + 1))))

def trivialCategoryMap (I : MonoidalUnitSection q) {S T : SSet.{u}} [S.KanComplex]
    [T.KanComplex] (f : S ⟶ T) : (trivialCategory I S).Hom (trivialCategory I T) :=
  have key : ∀ (W : SSet.{u}) [W.KanComplex],
      (trivialCategory I W).toHom = operatorsOnSpace W ≫ I.sec := fun W _ => by
    have h : ∀ {A B D : SSet.{u}} {g : A ⟶ B} {p : D ⟶ B} (F : A ⟶ D) (hF : F ≫ p = g),
        relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom F hF) = F := fun F hF => by
      rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom,
        ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
        lift_fst_assoc, Category.id_comp]
    exact h (operatorsOnSpace W ≫ I.sec)
      (by rw [Category.assoc, I.sec_comp, Category.comp_id]; rfl)
  { map := f
    trans := fst _ _ ≫ (trivialCategory I S).toHom
    trans_zero := by rw [ι₀_fst_assoc]
    trans_one := by rw [ι₁_fst_assoc, key, key]; rfl
    trans_over := (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      ((congrArg (· ≫ q) (key S)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) I.sec_comp).trans (Category.comp_id _))))) }

def cosimplicialTrivialCategory (I : MonoidalUnitSection q) :
    SimplexCategory ⥤q CategoricalAlgebraOnSpace q where
  obj n := finTrivialCategory I n.len
  map φ := trivialCategoryMap I ((Functor.const SimplexCategoryᵒᵖ).map
    (↾fun i : ULift.{u} (Fin (_ + 1)) => ULift.up (φ.toOrderHom i.down)))

def CategoricalAlgebraOnSpace.Hom.precompTrivial (I : MonoidalUnitSection q) {S T : SSet.{u}}
    [S.KanComplex] [T.KanComplex] (f : S ⟶ T) {C : CategoricalAlgebraOnSpace q}
    (G : (trivialCategory I T).Hom C) : (trivialCategory I S).Hom C where
  map := f ≫ G.map
  trans := operatorsOnSpaceMap f ▷ Δ[1] ≫ G.trans
  trans_zero := by
    have key : ∀ (W : SSet.{u}) [W.KanComplex],
        (trivialCategory I W).toHom = operatorsOnSpace W ≫ I.sec := fun W _ => by
      have h : ∀ {A B D : SSet.{u}} {g : A ⟶ B} {p : D ⟶ B} (F : A ⟶ D) (hF : F ≫ p = g),
          relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom F hF) = F := fun F hF => by
        rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom,
          ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
          lift_fst_assoc, Category.id_comp]
      exact h (operatorsOnSpace W ≫ I.sec)
        (by rw [Category.assoc, I.sec_comp, Category.comp_id]; rfl)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.trans) (ι₀_comp _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (operatorsOnSpaceMap f ≫ ·) G.trans_zero).trans
        (by rw [key, key, ← Category.assoc]; rfl))))
  trans_one := by
    have hc : operatorsOnSpaceMap (f ≫ G.map) =
        operatorsOnSpaceMap f ≫ operatorsOnSpaceMap G.map := by
      ext n x
      all_goals first
        | rfl
        | (simp only [op_unop, operatorsOnSpaceMap, NatTrans.comp_app, TypeCat.hom_ofHom,
            TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Option.map_eq_some_iff, comp_apply,
            Option.map_map, Function.comp_apply]; rfl)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.trans) (ι₁_comp _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (operatorsOnSpaceMap f ≫ ·) G.trans_one).trans
        ((congrArg (· ≫ C.toHom) hc).trans (Category.assoc _ _ _)).symm)))
  trans_over := by
    exact (Category.assoc _ _ _).trans ((congrArg (operatorsOnSpaceMap f ▷ Δ[1] ≫ ·)
      G.trans_over).trans (whiskerRight_fst_assoc _ _ _))

abbrev CategoricalAlgebraOnSpace.Equivalence (C : CategoricalAlgebraOnSpace q)
    (I : MonoidalUnitSection q) : Type u :=
  (finTrivialCategory I 1).Hom C

end SSet

namespace ComplementaryLemmas

open SSet

variable {V S T W : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- The functor of `E_S` is the composite `Δ_Sᵒᵖ → Δᵒᵖ → V^⊗` through the unit algebra. -/
theorem toHom_trivialCategory (I : MonoidalUnitSection q) (S : SSet.{u}) [S.KanComplex] :
    (trivialCategory I S).toHom = operatorsOnSpace S ≫ I.sec := by
  have h : ∀ {A B D : SSet.{u}} {g : A ⟶ B} {p : D ⟶ B} (F : A ⟶ D) (hF : F ≫ p = g),
      relativeFunctorSpace.toHom (relativeFunctorSpace.ofHom F hF) = F := fun F hF => by
    rw [relativeFunctorSpace.toHom, homOfVertex, relativeFunctorSpace.ofHom,
      ← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  exact h (operatorsOnSpace S ≫ I.sec) (by rw [Category.assoc, I.sec_comp, Category.comp_id]; rfl)

/-- `E_S` is the pullback of `E_T` along any map `f : S → T`. -/
theorem operatorsOnSpaceMap_toHom_trivialCategory (I : MonoidalUnitSection q) [S.KanComplex]
    [T.KanComplex] (f : S ⟶ T) :
    operatorsOnSpaceMap f ≫ (trivialCategory I T).toHom = (trivialCategory I S).toHom := by
  rw [toHom_trivialCategory, toHom_trivialCategory]
  rfl

namespace functorSpace

/-- Restriction of the V-functors out of the trivial V-∞-category `E_T` along `f : S → T`. -/
def precompTrivial (I : MonoidalUnitSection q) [S.KanComplex] [T.KanComplex] (f : S ⟶ T)
    (C : CategoricalAlgebraOnSpace q) :
    functorSpace (trivialCategory I T) C ⟶ functorSpace (trivialCategory I S) C :=
  precomp (B := trivialCategory I S) (C := trivialCategory I T) f
    (operatorsOnSpaceMap_toHom_trivialCategory I f) C

theorem precompTrivial_comp (I : MonoidalUnitSection q) [S.KanComplex] [T.KanComplex]
    [W.KanComplex] (f : S ⟶ T) (g : T ⟶ W) (C : CategoricalAlgebraOnSpace q) :
    precompTrivial I (f ≫ g) C = precompTrivial I g C ≫ precompTrivial I f C :=
  precomp_comp (A := trivialCategory I S) (B := trivialCategory I T) (C := trivialCategory I W)
    f g _ _ _ C

end functorSpace

/-- The map of discrete spaces `{0, …, m} → {0, …, n}` of a monotone map. -/
abbrev finMap {m n : SimplexCategory} (φ : m ⟶ n) :
    ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin (m.len + 1))) : SSet.{u}) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin (n.len + 1))) :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾fun i => ULift.up (φ.toOrderHom i.down))

end ComplementaryLemmas

namespace SSet

open ComplementaryLemmas

variable {V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- The simplicial space `ι_•C` of *equivalences* of a V-∞-category `C`: the space `ι_nC` is the
mapping space from `E_n` to `C`, whose points are the V-functors out of the trivial V-∞-category
`E_n` on the objects `{0, …, n}`, and `φ : [m] → [n]` acts by restriction along `E_φ : E_m → E_n`.

See more: gepner-haugseng-enriched p.52
Convention: `V` is any map to `Δᵒᵖ` with a unit algebra `I`; the source takes `V` monoidal, and then `I` is unique up to equivalence. -/
def EquivalenceSpaces (I : MonoidalUnitSection q) (C : CategoricalAlgebraOnSpace q) :
    SimplicialObject SSet.{u} where
  obj n := functorSpace (finTrivialCategory I n.unop.len) C
  map φ := functorSpace.precompTrivial I (finMap φ.unop) C
  map_id n := functorSpace.precomp_id (C := finTrivialCategory I n.unop.len) _ C
  map_comp φ ψ := functorSpace.precompTrivial_comp I (finMap ψ.unop) (finMap φ.unop) C

/-- The *classifying space of equivalences* `ιC = |ι_•C|` of a V-∞-category `C`: the geometric
realization of its simplicial space of equivalences, as the diagonal.

See more: gepner-haugseng-enriched p.53 -/
def EquivalenceSpaces.classifyingSpace (I : MonoidalUnitSection q)
    (C : CategoricalAlgebraOnSpace q) : SSet.{u} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj (EquivalenceSpaces I C)

section UnderlyingSpaces

variable {W : SSet.{u + 1}} {r : W ⟶ deltaOpNerve.{u + 1}}

/-- The functor `Map(I, –)` from a monoidal ∞-category with unit `I` to the ∞-category of spaces,
with its lax monoidal structure: the functor `U : V^⊗ → S` that the object `∅` of `V^⊗` over `[0]`
corepresents. It sends `(X_1, …, X_n)` to the product of the spaces `Map(I, X_i)`.

See more: gepner-haugseng-enriched p.44 ; gepner-haugseng-enriched p.30
Convention: a lax monoidal functor to spaces with their products is given by the functor from `V^⊗` to spaces with which the source identifies it; `V^⊗` is any simplicial set over `Δᵒᵖ`. -/
structure UnderlyingSpaceData (r : W ⟶ deltaOpNerve.{u + 1}) where
  /-- The object `∅` over `[0]`. -/
  empty : {x : W _⦋0⦌ // r.app _ x = deltaOpVertex 0}
  /-- The functor `U`. -/
  right : W ⟶ infinityCategoryOfSpaces.{u}
  /-- The point of `U(∅)` given by the identity of `∅`. -/
  point : Edge kanComplexNerve.point (right.app _ empty.1)
  isUniversal : InfinityCat.IsUniversalArrow right point

/-- The underlying S-∞-category `U_*C` of a V-∞-category `C` with space of objects `S`, as a functor
from `Δ_Sᵒᵖ` to spaces: it sends `(x_0, …, x_n)` to the product of the spaces
`Map(I, C(x_{i-1}, x_i))`.

See more: gepner-haugseng-enriched p.51 ; gepner-haugseng-enriched p.30
Convention: an S-∞-category with space of objects `S` is given by the functor from `Δ_Sᵒᵖ` to spaces, a monoid object, with which the source identifies it; `S` stays the space of objects. -/
def CategoricalAlgebraOnSpace.underlying (U : UnderlyingSpaceData r)
    (C : CategoricalAlgebraOnSpace r) : operatorsOn C.obj ⟶ infinityCategoryOfSpaces.{u} :=
  C.toHom ≫ U.right

/-- A V-functor `F` with map `f` of spaces of objects gives a transformation from `U_*C` to
`f^*(U_*D)`. -/
def CategoricalAlgebraOnSpace.Hom.underlying (U : UnderlyingSpaceData r)
    {C D : CategoricalAlgebraOnSpace r} (F : C.Hom D) :
    operatorsOn C.obj ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u} :=
  F.trans ≫ U.right

end UnderlyingSpaces

def CategoricalAlgebraOnSpace.IsEquivalenceComponent (I : MonoidalUnitSection q)
    (C : CategoricalAlgebraOnSpace q) (x : (operatorsOn C.obj) _⦋0⦌) (e : V _⦋1⦌) : Prop :=
  ∃ (G : C.Equivalence I) (y : (operatorsOn _) _⦋0⦌) (σ : V _⦋2⦌),
    (operatorsOnSpaceMap G.map).app _ y = x ∧ IsObjectPair y (ULift.up 0) (ULift.up 1) ∧
    V.δ 2 σ = V.σ 0 (V.δ 1 (V.δ 1 σ)) ∧
    V.δ 1 σ = G.trans.app (op ⦋1⦌) ⟨(operatorsOn _).σ 0 y, yonedaEquiv (𝟙 Δ[1])⟩ ∧ V.δ 0 σ = e

def CategoricalAlgebraOnSpace.Hom.IsEssSurj (I : MonoidalUnitSection q)
    {C D : CategoricalAlgebraOnSpace q} (F : C.Hom D) : Prop :=
  ∀ y : D.obj _⦋0⦌, ∃ (G : D.Equivalence I) (x : C.obj _⦋0⦌),
    G.map.app _ (ULift.up 0) = y ∧ G.map.app _ (ULift.up 1) = F.map.app _ x

end SSet
