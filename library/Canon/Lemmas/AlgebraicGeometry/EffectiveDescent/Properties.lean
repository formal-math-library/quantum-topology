/-
Properties of morphisms along fppf covering sieves.
-/
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Glue
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.RingTheory.RingHom.Flat

/-!
# Properties of morphisms along covering sieves

A property of morphisms that is local at the target and descends along faithfully flat
quasi-compact morphisms holds as soon as it holds after base change along an fppf covering sieve.

## Main results

* `AlgebraicGeometry.descendsAlong_flat_surjective_inf_flat_inf_quasicompact`: flatness descends.
* `AlgebraicGeometry.SieveDescent.of_forall_isPullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
/-- Being flat descends along faithfully flat quasi-compact morphisms. -/
@[stacks 02L2]
instance descendsAlong_flat_surjective_inf_flat_inf_quasicompact :
    DescendsAlong @Flat.{u} (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u}) :=
  HasRingHomProperty.descendsAlong_flat <|
    RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso fun R S T _ _ _ _ _ hS hT ↦ by
      rw [RingHom.faithfullyFlat_algebraMap_iff] at hS
      rw [RingHom.flat_algebraMap_iff] at hT ⊢
      exact Module.Flat.of_flat_tensorProduct R T S

namespace SieveDescent

variable {Y : Scheme.{u}} {R : Sieve Y}

set_option backward.isDefEq.respectTransparency.types false in
/-- A property local at the target that descends along faithfully flat quasi-compact morphisms
holds for `q : Z ⟶ Y` if it holds for its base changes to the members of an fppf covering
sieve. -/
theorem of_forall_isPullback (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u})] (hR : R ∈ Scheme.fppfTopology Y) {Z : Scheme.{u}} (q : Z ⟶ Y)
    (h : ∀ i : R.arrows.category, ∃ (Zi : Scheme.{u}) (z : Zi ⟶ Z) (qi : Zi ⟶ i.obj.left),
      IsPullback z qi q i.obj.hom ∧ P qi) : P q := by
  choose V hyV hV using exists_hasChart hR
  let 𝒰 : Y.OpenCover :=
    { I₀ := Y
      X := fun y ↦ (V y).1
      f := fun y ↦ (V y).1.ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun y ↦ ⟨y, ⟨y, hyV y⟩, rfl⟩, fun _ ↦ inferInstance⟩ }
  refine IsZariskiLocalAtTarget.of_openCover 𝒰 fun y ↦ ?_
  obtain ⟨W, π, -, hπ₁, hπ₂, hπ₃, hW⟩ := hV y
  obtain ⟨Zi, z, qi, hz, hqi⟩ := h (obj (π ≫ (V y).1.ι) hW)
  have hsq : IsPullback qi (pullback.lift z (qi ≫ π) (hz.w.trans (Category.assoc _ _ _).symm))
      π (pullback.snd q (V y).1.ι) :=
    (IsPullback.of_right (by rw [pullback.lift_fst]; exact hz) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback q (V y).1.ι)).flip
  have hQ : (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} : MorphismProperty Scheme.{u}) π :=
    ⟨⟨hπ₂, hπ₁⟩, hπ₃⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := P) hsq hQ hqi

end SieveDescent

end AlgebraicGeometry
