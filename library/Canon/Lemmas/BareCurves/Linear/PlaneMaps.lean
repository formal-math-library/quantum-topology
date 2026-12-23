/-
Automorphisms of a complex bundle near a closed set.
-/
import Canon.Lemmas.BareCurves.Linear.FieldsWithoutZeros

/-!
# Automorphisms with given values on a closed set

A rotation of a complex plane that is multiplication by `g` on a line and by the conjugate of `g` on
a second line has a positive determinant, and it is joined to the identity by complex automorphisms,
also when `g` winds around zero.  So rotations that are given on a closed set extend to
automorphisms of a bundle that are the identity away from the set.

## Main definition

* `BareCurves.planeMap`: linear maps of the plane of two vectors.

## Main result

* `BareCurves.exists_turn`: automorphisms with given values on a closed set.
-/

open Filter Function Manifold Module Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Plane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {z y : V} {μ ν : V →L[ℂ] ℂ}

/-- The linear map that acts on the plane of `z` and `y` by the matrix `!![a, b; c, d]`, where the
forms `μ` and `ν` are the coordinates. -/
def planeMap (z y : V) (μ ν : V →L[ℂ] ℂ) (a b c d : ℂ) : V →L[ℂ] V :=
  .id ℂ V + μ.smulRight ((a - 1) • z + c • y) + ν.smulRight (b • z + (d - 1) • y)

theorem planeMap_apply (a b c d : ℂ) (x : V) : planeMap z y μ ν a b c d x =
    x + μ x • ((a - 1) • z + c • y) + ν x • (b • z + (d - 1) • y) :=
  rfl

theorem planeMap_one (x : V) : planeMap z y μ ν 1 0 0 1 x = x := by
  simp [planeMap_apply]

/-- The maps of a plane are multiplied like their matrices. -/
theorem planeMap_planeMap (hμz : μ z = 1) (hμy : μ y = 0) (hνz : ν z = 0) (hνy : ν y = 1)
    (a b c d a' b' c' d' : ℂ) (x : V) :
    planeMap z y μ ν a b c d (planeMap z y μ ν a' b' c' d' x) =
      planeMap z y μ ν (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')
        x := by
  simp only [planeMap_apply, map_add, map_smul, hμz, hμy, hνz, hνy]
  module

end Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N] [T2Space N] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Automorphisms with given values on a closed set** `B`, where they are `G` on the line of `z`
and the conjugate of `G` on the line of `y`. -/
theorem exists_turn {z y : N → V} (hz : ContMDiff I 𝓘(ℝ, V) ∞ z) (hy : ContMDiff I 𝓘(ℝ, V) ∞ y)
    {μ : N → V →L[ℂ] ℂ} (hμ : ContMDiff I 𝓘(ℝ, V →L[ℂ] ℂ) ∞ μ) (hμz : ∀ p, μ p (z p) = 1)
    (hμy : ∀ p, μ p (y p) = 0) {B : Set N} (hB : IsClosed B) (hy0 : ∀ p ∈ B, y p ≠ 0) {G : N → ℂ}
    (hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ G) (hG0 : ∀ p ∈ B, G p ≠ 0) :
    ∃ κ κ' : N → V →L[ℂ] V, ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ κ ∧
      ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞ κ' ∧ (∀ p x, κ p (κ' p x) = x ∧ κ' p (κ p x) = x) ∧
      (∀ p x, (∃ c d : ℂ, κ p x = x + c • z p + d • y p) ∧
        ∃ c d : ℂ, κ' p x = x + c • z p + d • y p) ∧
      ∀ p ∈ B, ∀ c d : ℂ, κ p (c • z p + d • y p) = (G p * c) • z p + (star (G p) * d) • y p ∧
        κ' p (c • z p + d • y p) = ((G p)⁻¹ * c) • z p + ((star (G p))⁻¹ * d) • y p := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨O, hO, hBO, hOy⟩ := normal_exists_closure_subset hB
    (isOpen_ne_fun hy.continuous continuous_const) hy0
  obtain ⟨φ, hφ, hφr, hφ0, hφ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed I (n := ⊤)
    hO.isClosed_compl hB (disjoint_compl_left_iff_subset.2 hBO)
  have hz0 : ∀ p, z p ≠ 0 := fun p h => by
    have h1 := hμz p
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨ρ, hρ, hρz, hρy⟩ := exists_form_apply_eq_one hz (hz.add hy) hz0 isClosed_closure
    (B := closure O) fun p hp => LinearIndependent.pair_iff.2 fun s t h => by
      have h1 : s + t = 0 := by
        have h2 := congrArg (μ p) h
        simpa [hμz, hμy] using h2
      have h2 : t • y p = 0 := by
        rw [Pi.add_apply, smul_add, ← add_assoc, ← add_smul, h1, zero_smul, zero_add] at h
        exact h
      have h3 := (smul_eq_zero.1 h2).resolve_right (hOy hp)
      exact ⟨by rw [h3, add_zero] at h1; exact h1, h3⟩
  let ν : N → V →L[ℂ] ℂ := fun p => μ p - ρ p
  have hνz : ∀ p, ν p (z p) = 0 := fun p => by simp [ν, hμz, hρz]
  have hνy : ∀ p ∈ O, ν p (y p) = 1 := fun p hp => by
    have h1 := hρy p (subset_closure hp)
    rw [Pi.add_apply, map_add, hρz] at h1
    simp only [ν, sub_apply, hμy]
    linear_combination -h1
  have hνs : ContMDiff I 𝓘(ℝ, V →L[ℂ] ℂ) ∞ ν := hμ.sub hρ
  -- the entries of the matrix
  let g : N → ℂ := fun p => φ p • G p + (1 - φ p) • (1 : ℂ)
  let s : N → ℂ := fun p => (φ p * (1 - φ p)) • (1 : ℂ)
  let d : N → ℂ := fun p => g p * star (g p) + s p * s p
  have h1φ : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun p => 1 - φ p := contMDiff_const.sub hφ
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g := (hφ.smul hG).add (h1φ.smul contMDiff_const)
  have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ s := (hφ.mul h1φ).smul contMDiff_const
  have hmul : ∀ {f f' : N → ℂ}, ContMDiff I 𝓘(ℝ, ℂ) ∞ f → ContMDiff I 𝓘(ℝ, ℂ) ∞ f' →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun p => f p * f' p := fun hf hf' =>
    (contDiff_mul (𝕜 := ℝ)).contMDiff.comp (hf.prodMk_space hf')
  have hstar : ∀ {f : N → ℂ}, ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun p => star (f p) := fun hf =>
    Complex.conjCLE.contDiff.contMDiff.comp hf
  have hd : ContMDiff I 𝓘(ℝ, ℂ) ∞ d := (hmul hg (hstar hg)).add (hmul hs hs)
  have hd0 : ∀ p, d p ≠ 0 := fun p h => by
    have h1 : d p = ((Complex.normSq (g p) + (φ p * (1 - φ p)) ^ 2 : ℝ) : ℂ) := by
      simp only [d, s]
      rw [show g p * star (g p) = (Complex.normSq (g p) : ℂ) from Complex.mul_conj _]
      simp
      ring
    rw [h1, Complex.ofReal_eq_zero] at h
    have h2 := Complex.normSq_nonneg (g p)
    have h3 : (φ p * (1 - φ p)) ^ 2 = 0 := by nlinarith [sq_nonneg (φ p * (1 - φ p))]
    have h4 : g p = 0 := Complex.normSq_eq_zero.1 (by linarith)
    obtain h5 | h5 := mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
    · simp [g, h5] at h4
    · have h6 : φ p = 1 := by linarith
      exact hG0 p ((hφ1 p).2 h6) (by simpa [g, h6] using h4)
  have hdi : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun p => (d p)⁻¹ := fun p =>
    (contDiffAt_inv ℝ (hd0 p)).contMDiffAt.comp p (hd p)
  have hsm : ∀ {f : N → ℂ} {w : N → V}, ContMDiff I 𝓘(ℝ, ℂ) ∞ f → ContMDiff I 𝓘(ℝ, V) ∞ w →
      ContMDiff I 𝓘(ℝ, V) ∞ fun p => f p • w p := fun hf hw =>
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff.comp (hf.prodMk_space hw)
  have hpm : ∀ {a b c d : N → ℂ}, ContMDiff I 𝓘(ℝ, ℂ) ∞ a → ContMDiff I 𝓘(ℝ, ℂ) ∞ b →
      ContMDiff I 𝓘(ℝ, ℂ) ∞ c → ContMDiff I 𝓘(ℝ, ℂ) ∞ d → ContMDiff I 𝓘(ℝ, V →L[ℂ] V) ∞
        fun p => planeMap (z p) (y p) (μ p) (ν p) (a p) (b p) (c p) (d p) := fun ha hb hc hd => by
    have h1 := ((isBoundedBilinearMap_smulRight (𝕜 := ℂ) (E := V) (F := V)).contDiff
      (n := ∞)).restrict_scalars ℝ
    exact (contMDiff_const.add (h1.contMDiff.comp (hμ.prodMk_space
      ((hsm (ha.sub contMDiff_const) hz).add (hsm hc hy))))).add
        (h1.contMDiff.comp (hνs.prodMk_space ((hsm hb hz).add (hsm (hd.sub contMDiff_const) hy))))
  have hO0 : ∀ p ∉ O, g p = 1 ∧ s p = 0 := fun p hp => by
    have h1 := (hφ0 p).1 hp
    simp [g, s, h1]
  refine ⟨fun p => planeMap (z p) (y p) (μ p) (ν p) (g p) (-s p) (s p) (star (g p)),
    fun p => planeMap (z p) (y p) (μ p) (ν p) ((d p)⁻¹ * star (g p)) ((d p)⁻¹ * s p)
      (-((d p)⁻¹ * s p)) ((d p)⁻¹ * g p), hpm hg hs.neg hs (hstar hg),
    hpm (hmul hdi (hstar hg)) (hmul hdi hs) (hmul hdi hs).neg (hmul hdi hg), fun p x => ?_,
    fun p x => ⟨?_, ?_⟩, fun p hp c c' => ?_⟩
  · have h0 : ∀ {a b c d : ℂ}, a = 1 → b = 0 → c = 0 → d = 1 →
        planeMap (z p) (y p) (μ p) (ν p) a b c d x = x := by
      rintro _ _ _ _ rfl rfl rfl rfl
      exact planeMap_one x
    by_cases hp : p ∈ O
    · rw [planeMap_planeMap (hμz p) (hμy p) (hνz p) (hνy p hp),
        planeMap_planeMap (hμz p) (hμy p) (hνz p) (hνy p hp)]
      have h1 : (d p)⁻¹ * (g p * star (g p) + s p * s p) = 1 := inv_mul_cancel₀ (hd0 p)
      exact ⟨h0 (by linear_combination h1) (by ring) (by ring) (by linear_combination h1),
        h0 (by linear_combination h1) (by ring) (by ring) (by linear_combination h1)⟩
    · obtain ⟨h1, h2⟩ := hO0 p hp
      have h3 : planeMap (z p) (y p) (μ p) (ν p) (g p) (-s p) (s p) (star (g p)) x = x :=
        h0 h1 (by rw [h2, neg_zero]) h2 (by rw [h1, star_one])
      have h4 : planeMap (z p) (y p) (μ p) (ν p) ((d p)⁻¹ * star (g p)) ((d p)⁻¹ * s p)
          (-((d p)⁻¹ * s p)) ((d p)⁻¹ * g p) x = x :=
        h0 (by simp [d, h1, h2]) (by simp [h2]) (by simp [h2]) (by simp [d, h1, h2])
      exact ⟨(congrArg _ h4).trans h3, (congrArg _ h3).trans h4⟩
  · exact ⟨μ p x * (g p - 1) + ν p x * -s p, μ p x * s p + ν p x * (star (g p) - 1), by
      rw [planeMap_apply]
      module⟩
  · exact ⟨μ p x * ((d p)⁻¹ * star (g p) - 1) + ν p x * ((d p)⁻¹ * s p),
      μ p x * -((d p)⁻¹ * s p) + ν p x * ((d p)⁻¹ * g p - 1), by
      rw [planeMap_apply]
      module⟩
  · have h1 := (hφ1 p).1 hp
    have h2 : g p = G p := by simp [g, h1]
    have h3 : s p = 0 := by simp [s, h1]
    have h4 : d p = G p * star (G p) := by simp [d, h2, h3]
    have h5 := hG0 p hp
    have h6 : star (G p) ≠ 0 := star_ne_zero.2 h5
    have h7 : (d p)⁻¹ * star (G p) = (G p)⁻¹ := by
      rw [h4]
      field_simp
    have h8 : (d p)⁻¹ * G p = (star (G p))⁻¹ := by
      rw [h4]
      field_simp
    simp only [planeMap_apply, h2, h3, h7, h8, map_add, map_smul, hμz, hμy, hνz, hνy p (hBO hp)]
    constructor <;> module

end BareCurves
