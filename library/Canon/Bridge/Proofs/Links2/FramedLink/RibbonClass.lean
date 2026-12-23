/-
Isotopy classes of links framed by normal fields and isotopy classes of annuli.
-/
import Canon.Lemmas.Links2.Proofs.FramedCurve.Isotopy
import Canon.Lemmas.Links2.Proofs.FramedLink.NormalFraming
import Canon.Lemmas.Links2.Proofs.FramedLink.Ribbon
import Canon.Lemmas.Links2.Proofs.Skein.LinkClass

/-!
# The class of the ribbons of a link with a normal field

A framed link in an oriented three-manifold, possibly with boundary, is a finite disjoint union of
embedded circles with a nowhere tangent vector field along them, or a finite disjoint union of
embedded annuli in the interior.  The narrow ribbons along the circles in the direction of the
field are the annuli of the second description.  Circles that meet the boundary are pushed into the
interior first.  This is a bijection of the isotopy classes.

## Main results

* `Published2.FramedCurve.IsotopicRel.comp_mul`: isotopies after a change of the parameters.
* `Published2.Links.FramedLink.isIsotopic_iff`: isotopy in the proofs.
* `Published2.FramedLinks.existsUnique_ribbonClass`: the bijection.
-/

open Function Set
open scoped Manifold ContDiff Real

namespace Published2

open FramedCurve FramedLinks Links.FramedLink Links.LinkClass Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι κ : Type*}

/-- Running through the curves of a framed link at other constant speeds gives a framed link. -/
theorem FramedCurve.IsFramedLinkOn.comp_mul {T T' : ℝ} {ν : ι → ℝ → TangentBundle I M}
    (h : IsFramedLinkOn I T ν univ) {e : κ → ι} (he : Injective e) {c : κ → ℝ}
    (hc : ∀ j, c j ≠ 0 ∧ ∃ ε : ℤˣ, c j * T' = ε • T) :
    IsFramedLinkOn I T' (fun j t => ν (e j) (c j * t)) univ := by
  have hν (j) : ContMDiff 𝓘(ℝ) I.tangent ∞ (ν j) := fun t => (h.2.1 (j, t) trivial).1
  refine ⟨fun j t => ?_, fun ⟨j, t⟩ _ => ⟨?_, ?_⟩, fun ⟨i, s⟩ _ ⟨j, t⟩ _ hst => ?_⟩
  · obtain ⟨-, ε, hε⟩ := hc j
    simp only [mul_add, hε]
    obtain rfl | rfl := Int.units_eq_one_or ε
    · simpa using h.1 (e j) (c j * t)
    · simpa using (h.1 (e j)).neg (c j * t)
  · exact (hν (e j)).comp (contDiff_const.mul contDiff_id).contMDiff t
  · exact (linearIndependent_comp_mul_iff (hc j).1 t
      (((Bundle.contMDiff_proj _).comp (hν (e j))).mdifferentiable (by simp) _) _).2
        (h.2.1 (e j, c j * t) trivial).2
  · obtain ⟨hij, k, hk⟩ := h.2.2 (e i, c i * s) trivial (e j, c j * t) trivial hst
    obtain rfl := he hij
    obtain ⟨h0, ε, hε⟩ := hc i
    refine ⟨rfl, ε * k, mul_left_cancel₀ h0 ?_⟩
    rw [Units.smul_def, zsmul_eq_mul] at hε
    have h1 : (ε : ℝ) * ε = 1 := by exact_mod_cast Int.units_coe_mul_self ε
    push_cast
    linear_combination hk - k * ε * hε - k * T * h1

/-- Isotopic framed links are isotopic after their curves are run through at other constant
speeds. -/
theorem FramedCurve.IsotopicRel.comp_mul {T T' : ℝ} {ν ν' : ι → ℝ → TangentBundle I M}
    (h : IsotopicRel I T ∅ ν ν') {e : κ → ι} (he : Injective e) {c : κ → ℝ}
    (hc : ∀ j, c j ≠ 0 ∧ ∃ ε : ℤˣ, c j * T' = ε • T) :
    IsotopicRel I T' ∅ (fun j t => ν (e j) (c j * t)) fun j t => ν' (e j) (c j * t) := by
  obtain ⟨G, hG, hl, -, rfl, rfl⟩ := h
  exact ⟨fun u j t => G u (e j) (c j * t), fun j =>
    (hG (e j)).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff,
    fun u => (hl u).comp_mul he hc, by simp, rfl, rfl⟩

/-- **Isotopy in the proofs** of links with vector fields is the official isotopy, after some
components have been renumbered and reversed. -/
theorem Links.FramedLink.isIsotopic_iff {L L' : Canon.FramedLink I M} :
    L.IsIsotopic L' ↔ ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (ε : Fin L.numComponents → ℤˣ),
      IsotopicRel I 1 ∅ L.band fun i t => L'.band (e i) (ε i • t) := by
  have hc {n : ℕ} (ε : Fin n → ℤˣ) (i : Fin n) :
      ((ε i : ℤ) : ℝ) ≠ 0 ∧ ∃ δ : ℤˣ, ((ε i : ℤ) : ℝ) * 1 = δ • (1 : ℝ) :=
    ⟨by simp, ε i, by rw [Units.smul_def, zsmul_eq_mul]⟩
  constructor
  · intro h
    induction h with
    | rel L L' h =>
      obtain ⟨e, r, Φ, hΦ, hb, h0, h1⟩ := h
      refine ⟨e, fun i => if r i then -1 else 1, fun u i t => Φ i (u, t), hΦ,
        fun u => FramedCurve.isFramedLinkOn_univ_iff.2 (hb u), by simp, funext₂ h0,
        funext₂ fun i t => (h1 i t).trans ?_⟩
      dsimp only
      split_ifs <;> simp
    | refl L => exact ⟨.refl _, 1, by
        simpa using .refl (FramedCurve.isFramedLinkOn_univ_iff.2 L.isFramedLinkBand) ∅⟩
    | symm L L' _ ih =>
      obtain ⟨e, ε, h⟩ := ih
      refine ⟨e.symm, ε ∘ e.symm, ?_⟩
      have h1 (ε : ℤˣ) : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self ε
      simpa only [Units.smul_def, zsmul_eq_mul, ← mul_assoc, comp_apply, e.apply_symm_apply, h1,
        one_mul] using (h.comp_mul e.symm.injective (hc (ε ∘ e.symm))).symm
    | trans L L' L'' _ _ ih ih' =>
      obtain ⟨e, ε, h⟩ := ih
      obtain ⟨e', ε', h'⟩ := ih'
      refine ⟨e.trans e', fun i => ε i * ε' (e i), h.trans ?_⟩
      simpa only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul, mul_assoc,
        mul_left_comm, mul_comm, Equiv.trans_apply] using h'.comp_mul e.injective (hc ε)
  · rintro ⟨e, ε, G, hG, hl, -, h0, h1⟩
    refine .rel _ _ ⟨e, fun i => ε i = -1, fun i p => G p.1 i p.2, hG,
      fun u => FramedCurve.isFramedLinkOn_univ_iff.1 (hl u), congrFun₂ h0,
      fun i t => (congrFun₂ h1 i t).trans ?_⟩
    obtain h | h := Int.units_eq_one_or (ε i) <;> simp [h]

/-- **The class of the ribbons.**  Let `M` be an oriented three-manifold, possibly with boundary.
There is exactly one map from the links of `M` with a normal field to the isotopy classes of annuli
that takes every link to the class of its ribbons and that is a bijection on isotopy classes. -/
theorem FramedLinks.existsUnique_ribbonClass [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) :
    ∃! Φ : (Σ n, {ν : Fin n → ℝ → TangentBundle I M //
        ∃ K : Knot.Link I M n, IsNormalFraming K ν}) → Skein.LinkClass I M,
      (∀ x (L : Skein.FramedLink I M), IsRibbonOf L x.2.1 → Φ x = Quotient.mk _ L) ∧
      Surjective Φ ∧ ∀ x y, Φ x = Φ y ↔ ∃ (e : Fin x.1 ≃ Fin y.1) (ε : Fin x.1 → ℤˣ),
        IsotopicRel I (2 * π) ∅ x.2.1 fun i t => y.2.1 (e i) (ε i • t) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (hE ▸ three_pos)
  let f (L : Canon.FramedLink I M) := linkClassEquiv o hE (Canon.LinkClass.mk L)
  have hf' {L : Canon.FramedLink I M} (hL : IsInterior L) : f L = linkClass L :=
    linkClassEquiv_mk o hE hL
  have hff (L L' : Canon.FramedLink I M) : f L = f L' ↔ L.IsIsotopic L' :=
    (linkClassEquiv o hE).injective.eq_iff.trans
      ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  have hπ : 2 * π ≠ 0 := Real.two_pi_pos.ne'
  have h2 (t : ℝ) : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ hπ t
  let P (x : Σ n, {ν : Fin n → ℝ → TangentBundle I M //
      ∃ K : Knot.Link I M n, IsNormalFraming K ν}) : Canon.FramedLink I M :=
    ⟨x.1, fun i t => x.2.1 i (2 * π * t), isFramedLinkBand_iff.2 (by simpa only [h2] using x.2.2)⟩
  have hP (x) (L : Skein.FramedLink I M) (h : IsRibbonOf L x.2.1) : f (P x) = Quotient.mk _ L := by
    have h' : Thickens L (P x) := thickens_iff_isRibbonOf.2 (by simpa only [P, h2] using h)
    rw [hf' (exists_thickens_iff.1 ⟨L, h'⟩), h'.linkClass_eq]
  have hQ (L : Canon.FramedLink I M) : ∃ x, P x = L := by
    obtain ⟨n, b, hb⟩ := L
    refine ⟨⟨n, fun i t => b i ((2 * π)⁻¹ * t), isFramedLinkBand_iff.1 hb⟩, ?_⟩
    simp only [P, inv_mul_cancel_left₀ hπ]
  have hR {x} {L : Skein.FramedLink I M} (h : Thickens L (P x)) : IsRibbonOf L x.2.1 := by
    simpa only [P, h2] using thickens_iff_isRibbonOf.1 h
  have hxy (x y) : (P x).IsIsotopic (P y) ↔ ∃ (e : Fin x.1 ≃ Fin y.1) (ε : Fin x.1 → ℤˣ),
      IsotopicRel I (2 * π) ∅ x.2.1 fun i t => y.2.1 (e i) (ε i • t) := by
    refine isIsotopic_iff.trans (exists₂_congr fun e ε => ⟨fun h => ?_, fun h => ?_⟩)
    · have := h.comp_mul (T' := 2 * π) injective_id (c := fun _ => (2 * π)⁻¹) fun _ =>
        ⟨inv_ne_zero hπ, 1, by rw [inv_mul_cancel₀ hπ, one_smul]⟩
      simpa only [P, ← mul_smul_comm, h2, id] using this
    · have := h.comp_mul (T' := 1) injective_id (c := fun _ => 2 * π) fun _ =>
        ⟨hπ, 1, by simp⟩
      simpa only [P, mul_smul_comm, id] using this
  refine ⟨fun x => f (P x), ⟨hP, fun c => ?_, fun x y => (hff _ _).trans (hxy x y)⟩,
    fun Φ ⟨h, _, hΦ⟩ => funext fun x => ?_⟩
  · induction c using Quotient.inductionOn with
    | h K =>
      obtain ⟨L, hL⟩ := exists_thickened K
      obtain ⟨x, rfl⟩ := hQ L
      exact ⟨x, hP x K (hR hL)⟩
  · obtain ⟨L, hL, hi⟩ := exists_isIsotopic_isInterior (P x)
    obtain ⟨y, rfl⟩ := hQ L
    obtain ⟨K, hK⟩ := exists_thickens_iff.2 hi
    rw [(hΦ x y).2 ((hxy x y).1 hL), h y K (hR hK), (hff _ _).2 hL, hP y K (hR hK)]

end Published2
