import Canon.AlgebraicGeometry.Group.Torus.Induced
import Mathlib.RingTheory.DualNumber


noncomputable section

namespace UnirationalWidthExample

open CategoryTheory AlgebraicGeometry

theorem asIdeal_eq_span_eps {F : Type} [Field F] (p : PrimeSpectrum (DualNumber F)) :
    p.asIdeal = Ideal.span {DualNumber.eps} := by
  have hε : (DualNumber.eps : DualNumber F) ∈ p.asIdeal :=
    p.isPrime.mem_of_pow_mem 2
      (by rw [pow_two, DualNumber.eps_mul_eps]; exact p.asIdeal.zero_mem)
  exact (DualNumber.isMaximal_span_singleton_eps.eq_of_le p.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hε)).symm

theorem isUnirational_dualNumber (F : Type) [Field F] :
    letI : (Spec (CommRingCat.of (DualNumber F))).Over (Spec (CommRingCat.of F)) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap F (DualNumber F)))⟩
    IsUnirational (F := F) (Spec (CommRingCat.of (DualNumber F))) := by
  let :(Spec (CommRingCat.of (DualNumber F))).Over (Spec (CommRingCat.of F)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap F (DualNumber F)))⟩
  have hs : Function.Surjective
      (𝔸(ULift.{0} (Fin 0); Spec (CommRingCat.of F)) ↘ Spec (CommRingCat.of F)) :=
    Surjective.surj
  obtain ⟨y, -⟩ := hs (IsLocalRing.closedPoint F)
  let π : CommRingCat.of (DualNumber F) ⟶ CommRingCat.of F :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom F F F).toRingHom
  have hπ : CommRingCat.ofHom (algebraMap F (DualNumber F)) ≫ π = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  refine ⟨0, ⊤, (⊤ : (𝔸(ULift.{0} (Fin 0); Spec (CommRingCat.of F))).Opens).ι ≫
    (𝔸(ULift.{0} (Fin 0); Spec (CommRingCat.of F)) ↘ Spec (CommRingCat.of F)) ≫ Spec.map π,
    ⟨y, trivial⟩, ?_, ⟨Function.Surjective.denseRange fun x => ?_⟩⟩
  · change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap F (DualNumber F))) = _
    rw [Category.assoc, Category.assoc, ← Spec.map_comp, hπ, Spec.map_id, Category.comp_id]
  · exact ⟨⟨y, trivial⟩, PrimeSpectrum.ext
      ((asIdeal_eq_span_eps _).trans (asIdeal_eq_span_eps x).symm)⟩

end UnirationalWidthExample
