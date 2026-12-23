import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.AlgebraicTopology.SimplicialCategory.Spaces.Sanity
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Lemmas.InfinityCat.KanNerveHomotopy
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.Tactic.FinCases

universe v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory TypeCat
  HomotopicalAlgebra SSet

namespace CoherentDiagramSanity

/-- The product comonad `A × -` on types, `ε (a, x) = x`, `δ (a, x) = (a, (a, x))`. -/
def prodComonad (A : Type u) : Comonad (Type u) where
  obj X := A × X
  map f := ↾fun p => (p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  ε := { app _ := ↾fun p => p.2, naturality := fun _ _ _ => rfl }
  δ := { app _ := ↾fun p => (p.1, p), naturality := fun _ _ _ => rfl }
  coassoc _ := rfl
  left_counit _ := rfl
  right_counit _ := rfl

/-- For the product comonad `A × -`, in every comonadic resolution `B` of `d` (Bar's
`BarResolution`, `C_*(d) = B.toAugmented.left`), under `C₁ ≅ A × (A × d)` and `C₀ ≅ A × d` the face
`d₀` forgets the outer coordinate (`ε_{G d}`) and `d₁` the inner one (`G ε_d`). -/
theorem resolution_prod_δ {A d : Type u} (R : (prodComonad A).BarResolution d) :
    (R.iso 1).inv ≫ R.toAugmented.left.δ (n := 0) 0 ≫ (R.iso 0).hom =
        (↾fun p : A × (A × d) => p.2 : A × (A × d) ⟶ A × d) ∧
      (R.iso 1).inv ≫ R.toAugmented.left.δ (n := 0) 1 ≫ (R.iso 0).hom =
        (↾fun p : A × (A × d) => (p.1, p.2.2) : A × (A × d) ⟶ A × d) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [R.δ_eq]
    simp only [Nat.reduceAdd, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl

/-- For the product comonad `A × -`, in every comonadic resolution `B` of `d` (Bar's
`BarResolution`), under `C₁ ≅ A × (A × d)` and `C₂ ≅ A × (A × (A × d))` the degeneracy `s₀`
doubles the outer coordinate (`δ_{G d}`) and `s₁` the inner one (`G δ_d`). -/
theorem resolution_prod_σ {A d : Type u} (R : (prodComonad A).BarResolution d) :
    (R.iso 1).inv ≫ R.toAugmented.left.σ (n := 1) 0 ≫ (R.iso 2).hom =
        (↾fun p : A × (A × d) => (p.1, p) : A × (A × d) ⟶ A × (A × (A × d))) ∧
      (R.iso 1).inv ≫ R.toAugmented.left.σ (n := 1) 1 ≫ (R.iso 2).hom =
        (↾fun p : A × (A × d) => (p.1, (p.2.1, p.2)) : A × (A × d) ⟶ A × (A × (A × d))) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [R.σ_eq]
    simp only [Nat.reduceAdd, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl

section IdComonad

variable {D : Type u} [Category.{v} D]

/-- For the identity comonad, every iterate `Gᵏ d` is `d`. -/
theorem barObj_id (d : D) (k : ℕ) : (Comonad.id D).barObj d k = d := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- For the identity comonad, every face `barFace` is an identity (up to `barObj_id`). -/
theorem barFace_id (d : D) (k : ℕ) (i : Fin (k + 1)) :
    (Comonad.id D).barFace d k i = eqToHom (by rw [barObj_id, barObj_id]) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  | succ k ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

/-- For the identity comonad, every degeneracy `barDegeneracy` is an identity (up to
`barObj_id`). -/
theorem barDegeneracy_id (d : D) (k : ℕ) (i : Fin (k + 1)) :
    (Comonad.id D).barDegeneracy d k i = eqToHom (by rw [barObj_id, barObj_id]) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  | succ k ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

/-- Degenerate: for the identity comonad on `D`, the constant simplicial object at `d`, augmented
by the identity, is a comonadic resolution of `d` (`Gⁿ⁺¹ d = d`, every face and degeneracy the
identity). -/
theorem resolution_id_const (d : D) :
    ∃ B : (Comonad.id D).BarResolution d,
      B.toAugmented.left = (SimplicialObject.const D).obj d :=
  ⟨{ toAugmented := { left := (SimplicialObject.const D).obj d, right := d, hom := 𝟙 _ }
     iso := fun n => eqToIso (barObj_id d (n + 1)).symm
     isoRight := Iso.refl d
     δ_eq := fun n i => by rw [barFace_id]; simp; rfl
     σ_eq := fun n i => by rw [barDegeneracy_id]; simp; rfl
     hom_eq := by
       rw [barFace_id]
       change 𝟙 d = eqToHom rfl ≫ eqToHom rfl ≫ 𝟙 d
       simp }, rfl⟩

end IdComonad

section Coherent

variable {A : Type u} [SmallCategory A] {M : Type v} [Category.{u} M] [SimplicialCategory M]

/-- The augmentation `C_*A → A` in degree `k`: `ε : C_k A → B₋₁` followed by `B₋₁ ≅ A`. -/
abbrev augApp (R : PointedGraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory A›))
    (k : SimplexCategoryᵒᵖ) : R.toAugmented.left.obj k ⟶ CategoryOn.mk ‹SmallCategory A› :=
  R.toAugmented.hom.app k ≫ R.isoRight.hom

/-- On mapping spaces, a simplex `f` of `C_*A(a, b)` goes to the degenerate simplex at the
vertex `F(ε f)` (constant homotopies). -/
noncomputable def ofFunctorMap
    (R : PointedGraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory A›))
    (F : A ⥤ M) (a b : A) :
    CategoryOn.homSSet R.toAugmented.left a b ⟶ (F.obj a ⟶[SSet] F.obj b) where
  app k := ↾fun f => (toUnit _ ≫ eHomEquiv SSet (F.map ((augApp R k).map f))).app k f
  naturality k m θ := by
    ext f
    have h : (augApp R m).map ((R.toAugmented.left.map θ).map f) = (augApp R k).map f :=
      congrArg (fun H => CategoryOn.Hom.map (H ≫ R.isoRight.hom) f)
        (R.toAugmented.hom.naturality θ)
    refine Eq.trans ?_ (NatTrans.naturality_apply
      (toUnit (CategoryOn.homSSet R.toAugmented.left a b) ≫
        eHomEquiv SSet (F.map ((augApp R k).map f))) θ f)
    exact congrArg (fun g => (toUnit (CategoryOn.homSSet R.toAugmented.left a b) ≫
      eHomEquiv SSet g).app m ((CategoryOn.homSSet R.toAugmented.left a b).map θ f))
      (congrArg F.map h)

/-- The homotopy coherent diagram with constant homotopies of a strict diagram `F`, the
composite `C_*A → A → M` through the augmentation. -/
noncomputable def ofFunctor
    (R : PointedGraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory A›))
    (F : A ⥤ M) : HomotopyCoherentDiagram R M where
  obj a := F.obj a
  map a b := ofFunctorMap R F a b
  map_id a := by
    ext k u
    have h : F.map ((augApp R k).map (𝟙 (show (R.toAugmented.left.obj k).Obj from a))) =
        𝟙 (F.obj a) :=
      (congrArg F.map ((augApp R k).map_id a)).trans (F.map_id a)
    refine (congrArg (fun g => (toUnit (CategoryOn.homSSet R.toAugmented.left a a) ≫
      eHomEquiv SSet g).app k (𝟙 (show (R.toAugmented.left.obj k).Obj from a))) h).trans ?_
    rw [eHomEquiv_id]
    rfl
  map_comp a b c := by
    ext k ⟨f, g⟩
    have h : F.map ((augApp R k).map (f ≫ g)) =
        F.map ((augApp R k).map f) ≫ F.map ((augApp R k).map g) :=
      (congrArg F.map ((augApp R k).map_comp f g)).trans (F.map_comp _ _)
    refine (congrArg (fun φ => (toUnit (CategoryOn.homSSet R.toAugmented.left a c) ≫
      eHomEquiv SSet φ).app k (f ≫ g)) h).trans ?_
    rw [eHomEquiv_comp]
    rfl

/-- Every strict diagram `F : A ⥤ M` yields a homotopy coherent diagram by taking all the
homotopies constant: a simplicial functor `C_*A → M` that is `F` on objects and sends each vertex
`f` of `C_*A(a, b)` to the vertex `F(ε f)` of `Map(F a, F b)`. -/
theorem exists_homotopyCoherentDiagram_of_functor
    (R : PointedGraphOn.FreeBarResolution (CategoryOn.mk ‹SmallCategory A›)) (F : A ⥤ M) :
    ∃ G : HomotopyCoherentDiagram R M,
      ∀ (a b : A) (f : CategoryOn.homSSet R.toAugmented.left a b _⦋0⦌),
      G.obj a = F.obj a ∧ HEq ((G.map a b).app _ f)
        (SimplicialCategory.homEquiv' (F.obj a) (F.obj b)
          (F.map ((R.toAugmented.hom.app (op ⦋0⦌) ≫ R.isoRight.hom).map f))) :=
  ⟨ofFunctor R F, fun _ _ _ => ⟨rfl, HEq.rfl⟩⟩

/-- Degenerate: for the empty shape there is exactly one homotopy coherent diagram. -/
theorem homotopyCoherentDiagram_empty (R : PointedGraphOn.FreeBarResolution
    (CategoryOn.mk (inferInstance : SmallCategory (Discrete PEmpty.{u + 1})))) :
    ∃ G : HomotopyCoherentDiagram R M, ∀ H : HomotopyCoherentDiagram R M, H = G :=
  ⟨ofFunctor R (Functor.empty M), fun _ => EnrichedFunctor.ext _
    (fun a => PEmpty.elim (Discrete.as a)) (fun a => PEmpty.elim (Discrete.as a))⟩

end Coherent

section FreeResolution

instance : IsEmpty (Discrete PEmpty.{u + 1}) := ⟨fun X => (Discrete.as X).elim⟩

/-- The morphism of `Cat(S)` between two categories on an empty object set `S`. -/
def categoryOnHomOfIsEmpty {S : Type u} [IsEmpty S] (C D : CategoryOn.{u} S) : C ⟶ D where
  map {s} := isEmptyElim s
  map_id s := isEmptyElim s
  map_comp {s} := isEmptyElim s

/-- Any two morphisms of `Cat(S)` on an empty object set `S` agree. -/
theorem categoryOnHom_ext_of_isEmpty {S : Type u} [IsEmpty S] {C D : CategoryOn.{u} S}
    (F G : C ⟶ D) : F = G := by
  apply CategoryOn.Hom.ext
  funext s
  exact isEmptyElim s

/-- Any two categories on an empty object set `S` are isomorphic in `Cat(S)`. -/
def categoryOnIsoOfIsEmpty {S : Type u} [IsEmpty S] (C D : CategoryOn.{u} S) : C ≅ D where
  hom := categoryOnHomOfIsEmpty C D
  inv := categoryOnHomOfIsEmpty D C
  hom_inv_id := categoryOnHom_ext_of_isEmpty _ _
  inv_hom_id := categoryOnHom_ext_of_isEmpty _ _

/-- The free resolution `C_*∅ → ∅` of the empty category, constant at the empty category,
identified with the empty categories `(FU)ⁿ⁺¹ ∅` in `Cat(∅)` and augmented by the identity. -/
noncomputable def emptyFreeBarResolution : PointedGraphOn.FreeBarResolution
    (CategoryOn.mk (inferInstance : SmallCategory (Discrete PEmpty.{u + 1}))) where
  toAugmented :=
    { left := (SimplicialObject.const _).obj (CategoryOn.mk inferInstance)
      right := CategoryOn.mk inferInstance
      hom := 𝟙 _ }
  iso _ := categoryOnIsoOfIsEmpty _ _
  isoRight := Iso.refl _
  δ_eq _ _ := categoryOnHom_ext_of_isEmpty _ _
  σ_eq _ _ := categoryOnHom_ext_of_isEmpty _ _
  hom_eq := categoryOnHom_ext_of_isEmpty _ _

/-- Inhabitant: the empty category has a free resolution `C_*∅ = FU•∅`, the constant simplicial
category with no objects. -/
theorem freeBarResolution_nonempty : Nonempty (PointedGraphOn.FreeBarResolution
    (CategoryOn.mk (inferInstance : SmallCategory (Discrete PEmpty.{u + 1})))) :=
  ⟨emptyFreeBarResolution⟩

/-- Every level `(FU)ᵏ(pt)` of the free resolution of the point has at most one morphism
between any two objects (`F U` of a point is a point: the one loop of `U pt` is the base point, so
`F` sees no non-base edge and only the empty path). -/
theorem barObj_point (k : ℕ) (x y : Discrete PUnit.{u + 1}) :
    Subsingleton (@Quiver.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj
      (CategoryOn.mk (inferInstance : SmallCategory (Discrete PUnit.{u + 1}))) k).Obj _ x y) := by
  induction k generalizing x y with
  | zero => exact ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩
  | succ k ih =>
    let C := PointedGraphOn.freeAdjunction.toComonad.barObj
      (CategoryOn.mk (inferInstance : SmallCategory (Discrete PUnit.{u + 1}))) k
    have hE : ∀ p, IsEmpty ((PointedGraphOn.forget.obj C).nonBase p) := fun p =>
      ⟨fun e => e.2 ⟨Discrete.ext rfl, (ih p.1 p.2).elim _ _⟩⟩
    let _ := (PointedGraphOn.forget.obj C).nonBase.quiver
    change Subsingleton (Quiver.Path x y)
    refine ⟨fun f g => ?_⟩
    cases f with
    | nil => cases g with
      | nil => rfl
      | cons _ e => exact (hE _).elim e
    | cons _ e => exact (hE _).elim e

/-- Agreement: in every free resolution `C_*(pt)` of the point, each mapping space
`C_*(pt)(pt, pt)` has at most one simplex in each degree (`C_n(pt) ≅ (FU)ⁿ⁺¹(pt) = pt`). -/
theorem subsingleton_homSSet_point (R : PointedGraphOn.FreeBarResolution
    (CategoryOn.mk (inferInstance : SmallCategory (Discrete PUnit.{u + 1}))))
    (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((CategoryOn.homSSet R.toAugmented.left ⟨PUnit.unit⟩ ⟨PUnit.unit⟩).obj k) := by
  obtain ⟨⟨n⟩⟩ := k
  refine ⟨fun f g => ?_⟩
  have hf : (R.iso n).inv.map ((R.iso n).hom.map f) = f :=
    congrArg (fun H => CategoryOn.Hom.map H f) (R.iso n).hom_inv_id
  have hg : (R.iso n).inv.map ((R.iso n).hom.map g) = g :=
    congrArg (fun H => CategoryOn.Hom.map H g) (R.iso n).hom_inv_id
  rw [← hf, ← hg, (barObj_point (n + 1) _ _).elim ((R.iso n).hom.map f) ((R.iso n).hom.map g)]

/-- A morphism of `Cat(S)` into a category `D` with at most one morphism between any
two objects, given that `D(s, t)` is inhabited whenever `C(s, t)` is. -/
noncomputable def categoryOnHomOfThin {S : Type u} {C D : CategoryOn.{u} S}
    (hD : ∀ s t : S, Subsingleton (@Quiver.Hom D.Obj _ s t))
    (h : ∀ {s t : S}, @Quiver.Hom C.Obj _ s t → Nonempty (@Quiver.Hom D.Obj _ s t)) :
    C ⟶ D where
  map f := Classical.choice (h f)
  map_id _ := (hD _ _).elim _ _
  map_comp _ _ := (hD _ _).elim _ _

/-- Any two morphisms of `Cat(S)` into a category with at most one morphism between
any two objects agree. -/
theorem categoryOnHom_ext_of_thin {S : Type u} {C D : CategoryOn.{u} S}
    (hD : ∀ s t : S, Subsingleton (@Quiver.Hom D.Obj _ s t)) (F G : C ⟶ D) : F = G := by
  apply CategoryOn.Hom.ext
  funext s t f
  exact (hD s t).elim _ _

/-- The free resolution `C_*I → I` of a category `I ∈ Cat(S)` all of whose levels
`(FU)ᵏ I` have at most one morphism between any two objects, and a morphism `s → t` exactly
when `I` does: the constant simplicial object at `I`, augmented by the identity; faces,
degeneracies and augmentation agree with the comonadic ones by thinness. -/
noncomputable def freeBarResolutionOfThin {S : Type u} (I : CategoryOn.{u} S)
    (hI : ∀ (k : ℕ) (s t : S),
      Subsingleton (@Quiver.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj I k).Obj _ s t))
    (hI' : ∀ (k : ℕ) (s t : S), Nonempty (@Quiver.Hom I.Obj _ s t) ↔
      Nonempty (@Quiver.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj I k).Obj _ s t)) :
    PointedGraphOn.FreeBarResolution I where
  toAugmented :=
    { left := (SimplicialObject.const _).obj I
      right := I
      hom := 𝟙 _ }
  iso n :=
    { hom := categoryOnHomOfThin (hI (n + 1)) fun f => (hI' _ _ _).1 ⟨f⟩
      inv := categoryOnHomOfThin (hI 0) fun f => (hI' _ _ _).2 ⟨f⟩
      hom_inv_id := categoryOnHom_ext_of_thin (hI 0) _ _
      inv_hom_id := categoryOnHom_ext_of_thin (hI (n + 1)) _ _ }
  isoRight := Iso.refl _
  δ_eq _ _ := categoryOnHom_ext_of_thin (hI 0) _ _
  σ_eq _ _ := categoryOnHom_ext_of_thin (hI 0) _ _
  hom_eq := categoryOnHom_ext_of_thin (hI 0) _ _

/-- The free resolution `C_*(pt) → pt` of the point, constant at the point
(`(FU)ⁿ⁺¹(pt) = pt`, `barObj_point`). -/
noncomputable def pointFreeBarResolution : PointedGraphOn.FreeBarResolution
    (CategoryOn.mk (inferInstance : SmallCategory (Discrete PUnit.{u + 1}))) :=
  freeBarResolutionOfThin _ barObj_point fun _ s t => by
    obtain rfl : s = t := Subsingleton.elim s t
    exact ⟨fun _ => ⟨𝟙 (show CategoryOn.Obj _ from s)⟩, fun _ => ⟨𝟙 (show CategoryOn.Obj _ from s)⟩⟩

/-- Inhabitant: the point has a free resolution `C_*(pt) = FU•(pt)`, constant at the point. -/
theorem freeBarResolution_point_nonempty : Nonempty (PointedGraphOn.FreeBarResolution
    (CategoryOn.mk (inferInstance : SmallCategory (Discrete PUnit.{u + 1})))) :=
  ⟨pointFreeBarResolution⟩

/-- The interval `[1] = {0 → 1}` as an object of `Cat(ULift (Fin 2))`. -/
abbrev interval : CategoryOn.{u} (ULift.{u} (Fin 2)) :=
  CategoryOn.mk (inferInstance : SmallCategory (ULift.{u} (Fin 2)))

/-- Every level `(FU)ᵏ[1]` of the free resolution of `[1]` is `[1]` up to isomorphism:
at most one morphism `s → t` between any two objects, and one `s → t` exactly when `s ≤ t`
(`U[1]` has one non-base edge `0 → 1`, and the free category on it is `[1]` again). -/
theorem barObj_interval (k : ℕ) (s t : ULift.{u} (Fin 2)) :
    Subsingleton (@Quiver.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj
      interval.{u} k).Obj _ s t) ∧
      (Nonempty (@Quiver.Hom (PointedGraphOn.freeAdjunction.toComonad.barObj
        interval.{u} k).Obj _ s t) ↔ s ≤ t) := by
  induction k generalizing s t with
  | zero => exact ⟨inferInstanceAs (Subsingleton (ULift (PLift (s ≤ t)))),
      ⟨fun ⟨f⟩ => f.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩⟩
  | succ k ih =>
    let P := PointedGraphOn.forget.obj
      (PointedGraphOn.freeAdjunction.toComonad.barObj interval.{u} k)
    have hE : ∀ {c b : ULift.{u} (Fin 2)} (_ : P.nonBase (c, b)),
        c.down.val = 0 ∧ b.down.val = 1 := by
      intro c b e
      have hle : c ≤ b := (ih c b).2.1 ⟨e.1⟩
      have hne : c ≠ b := fun h => e.2 ⟨h, (ih c b).1.elim _ _⟩
      have h₁ : c.down.val ≤ b.down.val := hle
      have h₂ : c.down.val ≠ b.down.val := fun h => hne (ULift.ext _ _ (Fin.ext h))
      have := b.down.isLt
      omega
    let _ := P.nonBase.quiver
    change Subsingleton (Quiver.Path s t) ∧ (Nonempty (Quiver.Path s t) ↔ s ≤ t)
    refine ⟨⟨fun f g => ?_⟩, ⟨fun ⟨p⟩ => ?_, fun h => ?_⟩⟩
    · cases f with
      | nil => cases g with
        | nil => rfl
        | cons q e =>
          cases q with
          | nil => exact absurd (hE e) (by omega)
          | cons _ e' => exact absurd (And.intro (hE e') (hE e)) (by omega)
      | cons q e =>
        cases q with
        | nil => cases g with
          | nil => exact absurd (hE e) (by omega)
          | cons q' e' =>
            cases q' with
            | nil => exact congrArg _ (Subtype.ext ((ih _ _).1.elim _ _))
            | cons _ e'' => exact absurd (And.intro (hE e'') (hE e')) (by omega)
        | cons _ e' => exact absurd (And.intro (hE e') (hE e)) (by omega)
    · induction p with
      | nil => exact le_rfl
      | cons q e ihp => exact (ihp ⟨q⟩).trans ((ih _ _).2.1 ⟨e.1⟩)
    · by_cases hst : s = t
      · subst hst
        exact ⟨Quiver.Path.nil⟩
      · obtain ⟨f⟩ := (ih s t).2.2 h
        exact ⟨Quiver.Hom.toPath (⟨f, fun ⟨h', _⟩ => hst h'⟩ : P.nonBase (s, t))⟩

/-- The free resolution `C_*[1] → [1]` of the interval, constant at `[1]`
(`FU[1] ≅ [1]`, `barObj_interval`). -/
noncomputable def intervalFreeBarResolution : PointedGraphOn.FreeBarResolution interval.{u} :=
  freeBarResolutionOfThin _ (fun k s t => (barObj_interval k s t).1)
    fun k s t => ⟨fun ⟨f⟩ => (barObj_interval k s t).2.2 f.down.down,
      fun h => ⟨⟨⟨(barObj_interval k s t).2.1 h⟩⟩⟩⟩

/-- Inhabitant: the interval `[1]` has a free resolution `C_*[1] = FU•[1]`, constant at `[1]`
(`FU[1] ≅ [1]`: the free category on the one non-identity edge `0 → 1`). -/
theorem freeBarResolution_interval_nonempty :
    Nonempty (PointedGraphOn.FreeBarResolution interval.{u}) :=
  ⟨intervalFreeBarResolution⟩

/-- The vertex `0 → 1` of the mapping space `C_*[1](0, 1)`. -/
def intervalVertex :
    CategoryOn.homSSet intervalFreeBarResolution.{u}.toAugmented.left ⟨0⟩ ⟨1⟩ _⦋0⦌ :=
  ⟨⟨Fin.zero_le _⟩⟩

/-- At the model `C_*[1]`: for a strict diagram `F : [1] ⥤ M`, the homotopy coherent
diagram with constant homotopies is `F` on the objects `0, 1` and sends the vertex `0 → 1` of
`C_*[1](0, 1)` to the vertex `F(0 → 1)` of `Map(F 0, F 1)`. -/
theorem exists_homotopyCoherentDiagram_interval {M : Type v} [Category.{u} M]
    [SimplicialCategory M] (F : ULift.{u} (Fin 2) ⥤ M) :
    ∃ G : HomotopyCoherentDiagram intervalFreeBarResolution.{u} M,
      G.obj ⟨0⟩ = F.obj ⟨0⟩ ∧ G.obj ⟨1⟩ = F.obj ⟨1⟩ ∧
      HEq ((G.map ⟨0⟩ ⟨1⟩).app _ intervalVertex)
        (SimplicialCategory.homEquiv' (F.obj ⟨0⟩) (F.obj ⟨1⟩)
          (F.map (homOfLE (Fin.zero_le _ : (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩)))) := by
  obtain ⟨G, hG⟩ := exists_homotopyCoherentDiagram_of_functor intervalFreeBarResolution F
  obtain ⟨h₀, h⟩ := hG ⟨0⟩ ⟨1⟩ intervalVertex
  refine ⟨G, h₀, (hG ⟨1⟩ ⟨1⟩ ⟨⟨le_rfl⟩⟩).1, h.trans (heq_of_eq (congrArg _ ?_))⟩
  exact congrArg F.map (Subsingleton.elim _ _)

end FreeResolution

section FunctionComplex

variable {M : Type u} [Category.{v} M] [ModelCategory M] {x y : M}

/-- Degenerate: if the fibrant approximation `Ŷ` is terminal, every level of `Map(x, y)` has at
most one simplex (the simplices are maps into `Ŷ`, not into `y`). -/
theorem homotopyFunctionComplex_subsingleton (X : CosimplicialResolution x)
    (Y : FibrantApproximation y) (hY : IsTerminal Y.X₁.obj) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((homotopyFunctionComplex X Y).obj n) :=
  ⟨fun f g => hY.hom_ext f g⟩

/-- Agreement: the `n`-simplices of `Map(x, y)` are the maps `X̃ⁿ ⟶ Ŷ`, and the face `dᵢ` is
precomposition with the coface `dⁱ : X̃ⁿ ⟶ X̃ⁿ⁺¹`. -/
theorem homotopyFunctionComplex_δ (X : CosimplicialResolution x) (Y : FibrantApproximation y)
    (n : ℕ) (i : Fin (n + 2)) (f : X.obj.obj ⦋n + 1⦌ ⟶ Y.X₁.obj) :
    (homotopyFunctionComplex X Y).δ i f = X.obj.δ i ≫ f :=
  rfl

/-- `∂Δ[0]` has no simplices. -/
theorem isEmpty_boundary_zero (j : SimplexCategoryᵒᵖ) : IsEmpty ((∂Δ[0] : SSet.{0}).obj j) :=
  ⟨fun s => s.2 fun _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩

/-- The latching object `L⁰ X̃ = ∂Δ[0] ⊗ X̃` is initial (a colimit over no simplices). -/
noncomputable def isInitialLatchingZero (X : CosimplicialObject M)
    [HasWeightedColimit (∂Δ[0] : SSet.{0}) X] :
    IsInitial ((∂Δ[0] : SSet.{0}).weightedColimObjObj X) :=
  (IsTerminal.ofUniqueHom
    (fun Z => ((∂Δ[0] : SSet.{0}).isLimitWeightedLimCone X.op).lift (Z := Z)
      (fun j s => ((isEmpty_boundary_zero j).false s).elim)
      (fun j _ s _ => ((isEmpty_boundary_zero j).false s).elim))
    (fun _ _ => Functor.weightedLimObjObj.hom_ext
      (fun {j} s => ((isEmpty_boundary_zero j).false s).elim))).unop

/-- Characterisation (Reedy cofibrancy in degree `0`): the level `X̃⁰` of a cosimplicial
resolution is cofibrant, since its latching map is the cofibration `∅ = L⁰ X̃ ⟶ X̃⁰`. -/
theorem isCofibrant_cosimplicialResolution_obj_zero (X : CosimplicialResolution x) :
    IsCofibrant (X.obj.obj ⦋0⦌) :=
  (isCofibrant_iff_of_isInitial (SimplicialObject.matchingMap 0 X.obj.op).unop
    (isInitialLatchingZero X.obj)).2
    (X.cofibration_latchingMap 0)

/-- For fibrant `y`, the identity `y ⟶ y` is a fibrant approximation. -/
def fibrantApproximationSelf (y : M) [IsFibrant y] : FibrantApproximation y where
  X₁ := FibrantObject.mk y
  w := 𝟙 y
  hw := (weakEquivalence_iff (𝟙 y)).1 inferInstance

/-- Inhabitant: a fibrant object `y` is its own fibrant approximation, `𝟙 : y ⟶ y`. -/
theorem fibrantApproximation_nonempty (y : M) [IsFibrant y] :
    Nonempty (FibrantApproximation y) :=
  ⟨fibrantApproximationSelf y⟩

/-- The weighted cone at the terminal `op x` over the constant diagram at `op x`. -/
def constWeightedCone (hx : IsInitial x) (W : SSet.{0}) :
    WeightedCone W ((CosimplicialObject.const M).obj x).op :=
  WeightedCone.mk (op x) (fun _ _ => hx.op.from _) (fun _ _ _ _ => hx.op.hom_ext _ _)

/-- For `x` initial, `op x` is the `W`-weighted limit of the constant diagram at `op x`. -/
def isLimitConstWeightedCone (hx : IsInitial x) (W : SSet.{0}) :
    (constWeightedCone hx W).IsLimit where
  lift s := hx.op.from s.pt
  fac _ _ := hx.op.hom_ext _ _
  uniq _ _ _ := hx.op.hom_ext _ _

omit [ModelCategory M] in
/-- For `x` initial, the constant cosimplicial object at `x` has every weighted colimit. -/
theorem hasWeightedColimit_const (hx : IsInitial x) (W : SSet.{0}) :
    HasWeightedColimit W ((CosimplicialObject.const M).obj x) :=
  WeightedCone.IsLimit.hasWeightedLimit (isLimitConstWeightedCone hx W)

/-- For `x` initial, every weighted colimit of the constant cosimplicial object at `x` is
initial. -/
noncomputable def isInitialWeightedColimConst (hx : IsInitial x) (W : SSet.{0})
    [HasWeightedColimit W ((CosimplicialObject.const M).obj x)] :
    IsInitial (W.weightedColimObjObj ((CosimplicialObject.const M).obj x)) :=
  (IsTerminal.ofUniqueHom
    (fun Z => (W.isLimitWeightedLimCone ((CosimplicialObject.const M).obj x).op).lift (Z := Z)
      (fun _ _ => hx.op.from _) (fun _ _ _ _ => hx.op.hom_ext _ _))
    (fun _ _ => Functor.weightedLimObjObj.hom_ext (fun _ => hx.op.hom_ext _ _))).unop

/-- The constant cosimplicial object at an initial `x` is a cosimplicial resolution of
`x`: every latching object is initial, so every latching map is an isomorphism. -/
noncomputable def constCosimplicialResolution (hx : IsInitial x) : CosimplicialResolution x where
  obj := (CosimplicialObject.const M).obj x
  hasMatching _ := hasWeightedColimit_const hx _
  π := 𝟙 _
  weakEquivalence_π _ := by
    change WeakEquivalence (𝟙 x)
    infer_instance
  cofibration_latchingMap n := by
    have := hasWeightedColimit_const hx (∂Δ[n] : SSet.{0})
    have : IsIso (SimplicialObject.matchingMap n ((CosimplicialObject.const M).obj x).op).unop :=
      ⟨hx.to _, (isInitialWeightedColimConst hx _).hom_ext _ _, hx.hom_ext _ _⟩
    infer_instance

/-- Inhabitant: the initial object `⊥_ M` has a cosimplicial resolution, the constant cosimplicial
object at `⊥_ M`. -/
theorem cosimplicialResolution_nonempty : Nonempty (CosimplicialResolution (⊥_ M)) :=
  ⟨constCosimplicialResolution initialIsInitial⟩

end FunctionComplex

end CoherentDiagramSanity
