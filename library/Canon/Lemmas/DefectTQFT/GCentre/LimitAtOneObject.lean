/-
The crossing of the centre of a graded category is the endofunctor at any one object.
-/
import Canon.Lemmas.DefectTQFT.GCentre.CrossingUnique
import Canon.Lemmas.DefectTQFT.GCentre.NonSingular

/-!
# The projective limit of the endofunctors at the objects of one degree

Turaev and Virelizier define the crossing by `g` on the centre of a graded category as the
projective limit of the endofunctors `φ_V` at the objects `V` of degree `g` with invertible
dimension.  All maps of the system are isomorphisms, so the limit is each single `φ_V`.

## Main results

* `DefectTQFT.GCentre.CrossingFunctor.exists_iso`: the endofunctor at `V` does not depend on the
  choice of splittings.
* `DefectTQFT.GCentre.nonempty_crossingLimit_iff`: a monoidal endofunctor is the limit exactly when
  it is isomorphic to the endofunctor at one object.
-/

universe w w' v u

noncomputable section

namespace DefectTQFT.GCentre

open CategoryTheory MonoidalCategory TensorCat TensorCat.Grading
open Functor.LaxMonoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [MonoidalPreadditive C] {γ : Grading G C} {g : G}

namespace CrossingFunctor

variable {V : DimensionedObject γ g} (Φ Ψ : CrossingFunctor γ V)

/-- The projection of one splitting is that of another, followed by the comparison. -/
theorem proj_compare (A : γ.GCentre) : Φ.proj A ≫ Φ.incl A ≫ Ψ.proj A = Ψ.proj A := by
  rw [← Category.assoc, Φ.proj_incl, ← Ψ.proj_incl, Category.assoc, Ψ.incl_proj, Category.comp_id]

/-- The inclusion of one splitting is the comparison, followed by that of the other. -/
theorem compare_incl (A : γ.GCentre) : (Φ.incl A ≫ Ψ.proj A) ≫ Ψ.incl A = Φ.incl A := by
  rw [Category.assoc, Ψ.proj_incl, ← Φ.proj_incl, ← Category.assoc, Φ.incl_proj, Category.id_comp]

/-- The comparison of two splittings, as a morphism of the centre. -/
def compareHom (A : γ.GCentre) : Φ.functor.obj A ⟶ Ψ.functor.obj A where
  f := Φ.incl A ≫ Ψ.proj A
  comm X hX := by
    rw [Φ.halfBraiding_eq A X hX, Ψ.halfBraiding_eq A X hX, ← comp_whiskerRight_assoc,
      compare_incl, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      proj_compare]

/-- The comparisons in the two directions are inverse to each other. -/
theorem compareHom_compareHom (A : γ.GCentre) :
    compareHom Φ Ψ A ≫ compareHom Ψ Φ A = 𝟙 _ :=
  GCentre.hom_ext (((Category.assoc _ _ _).trans
    (congrArg (Φ.incl A ≫ ·) (proj_compare Ψ Φ A))).trans (Φ.incl_proj A))

/-- The endofunctors of two choices of splittings at one object are monoidally isomorphic. -/
theorem exists_iso : ∃ u : Φ.functor ≅ Ψ.functor,
    letI := Φ.monoidal; letI := Ψ.monoidal; NatTrans.IsMonoidal u.hom := by
  let := Φ.monoidal
  let := Ψ.monoidal
  refine ⟨NatIso.ofComponents (fun A => ⟨compareHom Φ Ψ A, compareHom Ψ Φ A,
    compareHom_compareHom Φ Ψ A, compareHom_compareHom Ψ Φ A⟩) fun {A B} m =>
      GCentre.hom_ext ?_, GCentre.hom_ext ?_, fun A B => GCentre.hom_ext ?_⟩
  · change (Φ.functor.map m).f ≫ Φ.incl B ≫ Ψ.proj B =
      (Φ.incl A ≫ Ψ.proj A) ≫ (Ψ.functor.map m).f
    rw [Φ.map_eq, Ψ.map_eq, ← Category.assoc _ (Ψ.incl A), compare_incl, Category.assoc,
      Category.assoc, proj_compare]
  · change (ε Φ.functor).f ≫ Φ.incl _ ≫ Ψ.proj _ = (ε Ψ.functor).f
    rw [Φ.ε_eq, Ψ.ε_eq]
    exact comp₃_comp _ _ _ _ _ (proj_compare Φ Ψ _)
  · change (μ Φ.functor A B).f ≫ Φ.incl (A ⊗ B) ≫ Ψ.proj (A ⊗ B) =
      ((Φ.incl A ≫ Ψ.proj A) ⊗ₘ (Φ.incl B ≫ Ψ.proj B)) ≫ (μ Ψ.functor A B).f
    rw [Φ.μ_eq, Ψ.μ_eq]
    have h : ((Φ.incl A ≫ Ψ.proj A) ⊗ₘ (Φ.incl B ≫ Ψ.proj B)) ≫ (Ψ.incl A ⊗ₘ Ψ.incl B) =
        Φ.incl A ⊗ₘ Φ.incl B := by
      rw [tensorHom_comp_tensorHom, compare_incl, compare_incl]
    exact (comp₃_comp _ (tensorContraction V.1 A.1 B.1) _ _ _ (proj_compare Φ Ψ (A ⊗ B))).trans
      ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))

end CrossingFunctor

/-- An endofunctor that is monoidally isomorphic to the limit is the limit. -/
def CrossingLimit.ofIso {φ ψ : γ.GCentre ⥤ γ.GCentre} [φ.Monoidal] [ψ.Monoidal]
    (L : CrossingLimit γ g ψ) (i : φ ≅ ψ) [NatTrans.IsMonoidal i.hom] : CrossingLimit γ g φ where
  system := L.system
  cone V := i ≪≫ L.cone V
  cone_isMonoidal V := by
    let := (L.system V).monoidal
    have := L.cone_isMonoidal V
    exact inferInstanceAs (NatTrans.IsMonoidal (i.hom ≫ (L.cone V).hom))
  cone_connecting U V A :=
    (Category.assoc _ _ _).trans (congrArg ((i.hom.app A).f ≫ ·) (L.cone_connecting U V A))
  isLimit χ _ c hc hδ := by
    obtain ⟨u, ⟨hu, huc⟩, huniq⟩ := L.isLimit χ c hc hδ
    refine ⟨u ≫ i.inv, ⟨inferInstance, fun V => ?_⟩, fun w ⟨hw, hwc⟩ => ?_⟩
    · rw [← huc V, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
    · rw [← huniq (w ≫ i.hom) ⟨inferInstance, fun V => by rw [← hwc V, Category.assoc]; rfl⟩,
        Category.assoc, i.hom_inv_id, Category.comp_id]

variable [Linear k C] [MonoidalLinear k C]

/-- **The projective limit is the endofunctor at any one object.**  If idempotents split and every
degree has an object with invertible dimension, a monoidal endofunctor of the centre is the limit at
`g` if and only if it is monoidally isomorphic to `φ_V`, for any such `V` of degree `g` and any
splittings. -/
theorem nonempty_crossingLimit_iff [IsIdempotentComplete C]
    (hend : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hne : ∀ h, Nonempty (DimensionedObject γ h)) {V : DimensionedObject γ g}
    (Φ : CrossingFunctor γ V) (φ : γ.GCentre ⥤ γ.GCentre) [φ.Monoidal] :
    Nonempty (CrossingLimit γ g φ) ↔
      ∃ e : φ ≅ Φ.functor, letI := Φ.monoidal; NatTrans.IsMonoidal e.hom := by
  let := Φ.monoidal
  have key {ψ : γ.GCentre ⥤ γ.GCentre} [ψ.Monoidal] (L : CrossingLimit γ g ψ) :
      ∃ e : ψ ≅ Φ.functor, NatTrans.IsMonoidal e.hom := by
    let := (L.system V).monoidal
    have := L.cone_isMonoidal V
    obtain ⟨u, hu⟩ := (L.system V).exists_iso Φ
    exact ⟨L.cone V ≪≫ u, inferInstanceAs (NatTrans.IsMonoidal ((L.cone V).hom ≫ u.hom))⟩
  refine ⟨fun ⟨L⟩ => key L, fun ⟨e, he⟩ => ?_⟩
  obtain ⟨S, hS⟩ := exists_isGCentreConstruction_of_nonempty hend hne
  obtain ⟨L, -⟩ := hS.2.2
  obtain ⟨e', he'⟩ := key (L g)
  have : NatTrans.IsMonoidal (e ≪≫ e'.symm).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ e'.inv))
  exact ⟨(L g).ofIso (e ≪≫ e'.symm)⟩

end DefectTQFT.GCentre
