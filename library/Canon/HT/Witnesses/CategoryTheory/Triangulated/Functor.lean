import Canon.CategoryTheory.Triangulated.Functor
import Canon.CategoryTheory.Triangulated.Functor.Sanity
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.Data.Rat.Defs

open CategoryTheory Limits Pretriangulated DirectSum

namespace HT.Witnesses.CategoryTheory.Triangulated.Functor

/-- The homotopy category `K(ℚ)` of cochain complexes of `ℚ`-vector spaces. -/
abbrev KQ := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

/-- The homotopy category `K(ℤ)` of cochain complexes of abelian groups. -/
abbrev KZ := HomotopyCategory AddCommGrpCat.{0} (ComplexShape.up ℤ)

/-- Model: the restriction of scalars `K(ℚ) ⥤ K(ℤ)` (forgetting the `ℚ`-vector space structure of
each term of a complex), with `τ` its canonical commutation with the shift by `1`, is an exact
functor; this is the triangulated functor induced on homotopy categories by the additive functor
`forget₂ (ModuleCat ℚ) AddCommGrpCat`. -/
noncomputable def restrictScalars : TriangulatedFunctor KQ KZ where
  functor := (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).mapHomotopyCategory
    (ComplexShape.up ℤ)
  commShiftIso := Functor.commShiftIso _ (1 : ℤ)
  isExactPair := (isExactPair_commShiftIso_iff _).2 inferInstance

section Opposite

open Pretriangulated.Opposite

/-- Model: the duality `K(ℚ) → K(ℚ)ᵒᵖ`, the identity of `K(ℚ)ᵒᵖ` viewed as a contravariant functor
from `K(ℚ)` to its opposite with Mathlib's opposite triangulation, with `ψ` the negative of the
canonical isomorphism `op A ≅ (op (A⟦1⟧))⟦1⟧`, is a contravariant exact functor. -/
noncomputable def opDuality : ContravariantTriangulatedFunctor KQ KQᵒᵖ where
  functor := 𝟭 KQᵒᵖ
  shiftIso := opNegShiftIso KQ
  isContravariantExactPair := isContravariantExactPair_id_op KQ

end Opposite

/-- `ℤ`-graded `ℚ`-vector spaces, with the shift `(X⟦n⟧)ₜ = X_{t+n}`. -/
abbrev GrVect := GradedObjectWithShift (1 : ℤ) (ModuleCat.{0} ℚ)

/-- Morphisms of graded vector spaces are added degreewise. -/
instance : Preadditive GrVect where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

namespace GrVect

@[simp] lemma add_apply {X Y : GrVect} (f g : X ⟶ Y) (i : ℤ) : (f + g) i = f i + g i := rfl

@[simp] lemma zero_apply' {X Y : GrVect} (i : ℤ) : (0 : X ⟶ Y) i = 0 := rfl

@[simp] lemma comp_apply' {X Y Z : GrVect} (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g) i = f i ≫ g i := rfl

@[simp] lemma id_apply' (X : GrVect) (i : ℤ) : (𝟙 X) i = 𝟙 (X i) := rfl

section Sum

variable {ι : Type} [DecidableEq ι] (Y : ι → GrVect)

/-- The degreewise direct sum of a family of graded vector spaces. -/
def sumObj : GrVect := fun t => ModuleCat.of ℚ (⨁ i, Y i t)

/-- The inclusions into the degreewise direct sum. -/
noncomputable def sumι (i : ι) : Y i ⟶ sumObj Y := fun t =>
  ModuleCat.ofHom (DirectSum.lof ℚ ι (fun i => Y i t) i)

/-- The degreewise direct sum as a cofan. -/
noncomputable def sumCofan : Cofan Y := Cofan.mk (sumObj Y) (sumι Y)

/-- The degreewise direct sum is a coproduct. -/
noncomputable def sumIsColimit : IsColimit (sumCofan Y) :=
  Cofan.IsColimit.mk _
    (fun s t => ModuleCat.ofHom (DirectSum.toModule ℚ ι _ fun i => (s.inj i t).hom))
    (fun s i => funext fun t => by
      ext y
      change toModule ℚ ι (s.pt t) (fun i => (s.inj i t).hom)
        (lof ℚ ι (fun i => Y i t) i y) = _
      simp)
    (fun s m hm => funext fun t => by
      ext1
      apply DirectSum.linearMap_ext
      intro i
      ext y
      have := congrArg (fun g => (g t).hom y) (hm i)
      change (m t).hom (lof ℚ ι (fun i => Y i t) i y) = _ at this
      exact this.trans (toModule_lof ℚ (φ := fun i => (s.inj i t).hom) i y).symm)

end Sum

instance : HasCoproducts.{0} GrVect := fun J => by
  classical
  exact ⟨fun F =>
    have : HasColimit (Discrete.functor (F.obj ∘ Discrete.mk)) :=
      HasColimit.mk ⟨sumCofan _, sumIsColimit _⟩
    hasColimit_of_iso Discrete.natIsoFunctor⟩

/-- The graded vector space `ℚ[-j]`: the field `ℚ` concentrated in degree `j`. -/
noncomputable abbrev sphere (j : ℤ) : GrVect := (GradedObject.single j).obj (ModuleCat.of ℚ ℚ)

/-- The morphism `ℚ[-j] ⟶ Z` sending `1` to `z ∈ Z_j`. -/
noncomputable def fromSphere (j : ℤ) (Z : GrVect) (z : Z j) : sphere j ⟶ Z := fun i =>
  if h : i = j then (GradedObject.singleObjApplyIsoOfEq j _ i h).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z) ≫ eqToHom (by rw [h])
  else (GradedObject.isInitialSingleObjApply j _ i h).to _

lemma fromSphere_self (j : ℤ) (Z : GrVect) (z : Z j) :
    fromSphere j Z z j = (GradedObject.singleObjApplyIso j _).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z) := by
  simp [fromSphere]

/-- The generator `1 ∈ ℚ = ℚ[-j]_j`. -/
noncomputable def gen (j : ℤ) : sphere j j :=
  (GradedObject.singleObjApplyIso j (ModuleCat.of ℚ ℚ)).inv.hom (1 : ℚ)

/-- Evaluation of a morphism out of `ℚ[-j]` at the generator. -/
noncomputable def ev {j : ℤ} {Z : GrVect} (f : sphere j ⟶ Z) : Z j := (f j).hom (gen j)

lemma ev_fromSphere (j : ℤ) (Z : GrVect) (z : Z j) : ev (fromSphere j Z z) = z := by
  simp [ev, gen, fromSphere_self]

lemma ev_comp {j : ℤ} {Z W : GrVect} (f : sphere j ⟶ Z) (g : Z ⟶ W) :
    ev (f ≫ g) = (g j).hom (ev f) := rfl

lemma ev_add {j : ℤ} {Z : GrVect} (f g : sphere j ⟶ Z) : ev (f + g) = ev f + ev g := rfl

lemma ev_injective {j : ℤ} {Z : GrVect} : Function.Injective (ev (j := j) (Z := Z)) := by
  intro f g hfg
  funext i
  by_cases h : i = j
  · subst h
    rw [← cancel_epi (GradedObject.singleObjApplyIso i (ModuleCat.of ℚ ℚ)).inv]
    ext1
    apply LinearMap.ext_ring
    exact hfg
  · exact (GradedObject.isInitialSingleObjApply j _ i h).hom_ext _ _

/-- Morphisms out of `ℚ[-j]` are the elements of degree `j`. -/
noncomputable def evEquiv (j : ℤ) (Z : GrVect) : (sphere j ⟶ Z) ≃+ Z j :=
  AddEquiv.ofBijective (AddMonoidHom.mk' ev ev_add)
    ⟨ev_injective, fun z => ⟨fromSphere j Z z, ev_fromSphere j Z z⟩⟩

/-- The graded vector spaces `ℚ[-j]`, `j ∈ ℤ`, are weak generators. -/
theorem sphere_isWeakGenerator : (ObjectProperty.ofObj sphere).IsWeakGenerator := by
  intro X hX
  have h0 : ∀ (j : ℤ) (f : sphere j ⟶ X), f = 0 := fun j f => by
    have h := hX _ (ObjectProperty.ofObj_apply _ j) 0
      ((shiftFunctorZero GrVect ℤ).hom.app _ ≫ f)
    rw [← cancel_epi ((shiftFunctorZero GrVect ℤ).hom.app (sphere j)), h, comp_zero]
  refine (IsZero.iff_id_eq_zero X).2 (funext fun j => ?_)
  ext x
  have h := congrArg ev (h0 j (fromSphere j X x))
  rw [ev_fromSphere] at h
  exact h

/-- `ℚ[-j]` is compact: maps into a coproduct are exactly finite sums of maps into the
summands. -/
theorem sphere_compact (j : ℤ) (ι : Type) [DecidableEq ι] (Y : ι → GrVect) [HasCoproduct Y] :
    Function.Bijective (toAddMonoid fun i => Preadditive.rightComp (sphere j) (Sigma.ι Y i) :
      (⨁ i, (sphere j ⟶ Y i)) →+ _) := by
  let c : ColimitCocone (Discrete.functor Y) := ⟨sumCofan Y, sumIsColimit Y⟩
  let e : ∐ Y ≅ sumObj Y := colimit.isoColimitCocone c
  have he (i : ι) : Sigma.ι Y i ≫ e.hom = sumι Y i :=
    colimit.isoColimitCocone_ι_hom c (Discrete.mk i)
  let G : (sphere j ⟶ ∐ Y) → (⨁ i, Y i j) := fun f => evEquiv j (sumObj Y) (f ≫ e.hom)
  have hG : Function.Bijective G :=
    (evEquiv j (sumObj Y)).bijective.comp
      (Function.bijective_iff_has_inverse.2 ⟨fun f => f ≫ e.inv, fun f => by simp,
        fun f => by simp⟩)
  let Φ := (toAddMonoid fun i => Preadditive.rightComp (sphere j) (Sigma.ι Y i) :
      (⨁ i, (sphere j ⟶ Y i)) →+ _)
  have key : ∀ d, G (Φ d) = DFinsupp.mapRange.addEquiv (fun i => evEquiv j (Y i)) d := by
    intro d
    induction d using DirectSum.induction_on with
    | zero =>
      change evEquiv j _ (Φ 0 ≫ e.hom) = _
      rw [map_zero, zero_comp, map_zero, map_zero]
      rfl
    | of i f =>
      change ev (Φ (of _ i f) ≫ e.hom) = _
      simp only [Φ, toAddMonoid_of]
      change ev ((f ≫ Sigma.ι Y i) ≫ e.hom) = _
      rw [Category.assoc, he, ev_comp]
      change lof ℚ ι (fun i => Y i j) i (ev f) =
        DFinsupp.mapRange (fun i => evEquiv j (Y i)) (fun i => map_zero _) (DFinsupp.single i f)
      rw [DFinsupp.mapRange_single]
      rfl
    | add d d' hd hd' =>
      change evEquiv j _ (Φ (d + d') ≫ e.hom) = _
      rw [map_add, Preadditive.add_comp, map_add, map_add]
      exact congrArg₂ (· + ·) hd hd'
  have key' : G ∘ Φ = DFinsupp.mapRange.addEquiv (fun i => evEquiv j (Y i)) := funext key
  exact (Function.Bijective.of_comp_iff' hG Φ).1 (key' ▸ AddEquiv.bijective _)

end GrVect

/-- Model: `ℤ`-graded `ℚ`-vector spaces (a model of the derived category `D(ℚ)`) are compactly
generated, by the graded vector spaces `ℚ[-j]`, `j ∈ ℤ` (the field `ℚ` in one degree). -/
theorem grVect_isCompactlyGenerated : Pretriangulated.IsCompactlyGenerated GrVect where
  hasCoproducts := inferInstance
  exists_compact_weakGenerator :=
    ⟨ObjectProperty.ofObj GrVect.sphere, inferInstance, GrVect.sphere_isWeakGenerator,
      by rintro _ ⟨j⟩ ι _ Y _; exact GrVect.sphere_compact j ι Y⟩

end HT.Witnesses.CategoryTheory.Triangulated.Functor

