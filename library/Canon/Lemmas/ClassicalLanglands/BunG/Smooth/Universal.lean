/-
The parameters of universal framed families are formally smooth.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Unobstructed
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameLift
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Interface
import Mathlib.RingTheory.Smooth.Basic

/-!
# Universal framed families are formally smooth

A family with a frame over a thickening whose reduction is a base change of a universal family is
itself one, as an element that is a unit modulo nilpotents is a unit.  So, as torsors under a
smooth linearly reductive group and frames lift along square-zero thickenings, the parameters of
universal framed families are formally smooth.

* `ClassicalLanglands.BunG.UniversalFrames.exists_extend`: base changes extend to thickenings.
* `ClassicalLanglands.BunG.UniversalFrames.formallySmooth`: formal smoothness.
-/

noncomputable section

open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.UniversalFrames

open TwoChartTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} (F : UniversalFrames C c m a) (i : F.ι)

/-- The universal families have no first cohomology at the twist of their frames. -/
theorem surjective_cech_twist : Function.Surjective ((F.U i).cech c m) :=
  surjective_cech_mono (F.surjective_cech i) (by omega)

/-- A map from a universal family is determined by the image of the frame. -/
theorem maps_eq {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
    {ψ ψ' : F.B i →ₐ[k] R} (h : TwoChartTorsor.Hom ψ (F.U i) T)
    (h' : TwoChartTorsor.Hom ψ' (F.U i) T) (he : h.mapPair ∘ F.v i = h'.mapPair ∘ F.v i) :
    ψ = ψ' ∧ h.maps = h'.maps := by
  obtain ⟨e, e₀, e₁, e₂⟩ := F.ext i R T ψ ψ' h h' (congr_fun he)
  exact ⟨e, Prod.ext e₀ (Prod.ext e₁ e₂)⟩

/-- A family with a frame over a thickening whose reduction is a base change of a universal
family is a compatible base change of it. -/
theorem exists_extend {R R₀ : Type u} [CommRing R] [Algebra k R] [CommRing R₀] [Algebra k R₀]
    {f : R →ₐ[k] R₀} (hf : Function.Surjective f) (hI : RingHom.ker f ≤ nilradical R)
    {T : TwoChartTorsor H C R} {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hT : Function.Surjective (T.cech c (m - 1))) (hw : T.IsFrame c m w)
    {T₀ : TwoChartTorsor H C R₀} {χ : F.B i →ₐ[k] R₀} (h : TwoChartTorsor.Hom f T T₀)
    (h₀ : TwoChartTorsor.Hom χ (F.U i) T₀) (he : h.mapPair ∘ w = h₀.mapPair ∘ F.v i) :
    ∃ (ψ : F.B i →ₐ[k] R) (h' : TwoChartTorsor.Hom ψ (F.U i) T),
      h'.mapPair ∘ F.v i = w ∧ f.comp ψ = χ ∧ (h.comp h').maps = h₀.maps := by
  obtain ⟨g, -, hg⟩ := F.cover R T w hT hw
  have hu : IsUnit (g i) := by
    obtain ⟨u, hu⟩ := (hg i R₀ f T₀ h).2 ⟨χ, h₀, fun j ↦ (congr_fun he j).symm⟩
    obtain ⟨y, hy⟩ := hf ↑u⁻¹
    have hn : IsNilpotent (1 - g i * y) := mem_nilradical.1 <| hI <| by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, hy, ← hu, Units.mul_inv, sub_self]
    have := hn.isUnit_one_sub
    rw [sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨ψ, h', hh'⟩ := (hg i R (AlgHom.id k R) T (Hom.id T)).1 (hu.map (AlgHom.id k R))
  have hv : h'.mapPair ∘ F.v i = w := funext fun j ↦
    (hh' j).trans (congr_fun (Hom.mapPair_id w) j)
  obtain ⟨e, em⟩ := F.maps_eq i (h.comp h') h₀
    (by rw [← Hom.mapPair_comp_eq (e := h.comp h') rfl, hv, he])
  exact ⟨ψ, h', hv, e, em⟩

/-- The parameters of universal framed families under a smooth linearly reductive group are
formally smooth. -/
theorem formallySmooth (hc : FDComod.IsComatrix (k := k) c) [Algebra.Smooth k H]
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) :
    Algebra.FormallySmooth k (F.B i) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun R _ _ I hI χ ↦ ?_
  have hker : RingHom.ker (Ideal.Quotient.mkₐ k I) = I := Ideal.mk_ker
  have hnil : RingHom.ker (Ideal.Quotient.mkₐ k I) ≤ nilradical R := fun x hx ↦
    mem_nilradical.2 ⟨2, Ideal.mem_bot.1 (hI ▸ Ideal.pow_mem_pow (hker ▸ hx) 2)⟩
  have hjac : RingHom.ker (Ideal.Quotient.mkₐ k I) ≤ Ideal.jacobson ⊥ :=
    hnil.trans Ideal.radical_le_jacobson
  obtain ⟨T₀, ⟨h₀⟩⟩ := (F.U i).exists_hom χ
  obtain ⟨T, ⟨h⟩⟩ := T₀.exists_thickening hμ (f := Ideal.Quotient.mkₐ k I)
    Ideal.Quotient.mk_surjective (by
      show RingHom.ker (Ideal.Quotient.mkₐ k I) ^ 2 = ⊥
      rw [hker, hI])
  have hT := h.surjective_cech_of_ker_le hc Ideal.Quotient.mk_surjective hjac
    (h₀.surjective_cech hc (F.surjective_cech i))
  obtain ⟨w, hw, hww⟩ := h.exists_frame_lift hc Ideal.Quotient.mk_surjective hjac
    (surjective_cech_mono hT (by omega)) (h₀.isFrame hc (F.surjective_cech_twist i) (F.isFrame i))
  obtain ⟨ψ, -, -, hψ, -⟩ :=
    F.exists_extend i Ideal.Quotient.mk_surjective hnil hT hw h h₀ hww
  exact ⟨ψ, hψ⟩

end ClassicalLanglands.BunG.UniversalFrames
