/-
Critical values of the commutator of a compact Lie group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.AdjointQuotient
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.SingularElements
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.RootFamily
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Critical values of the commutator

The commutator is not a submersion at a pair of elements that fix a common non-central vector `η`.
Let `η` lie in a maximal abelian subspace `t` and let `λ` be the absolute value at `η` of one of
the functionals of the planes of `t`.  The planes of absolute value `λ` form a complex space, with
the bracket with `η` as `λ * I`, on which the elements fixing `η` act linearly.  Their determinants
multiply, so a commutator of two of them has determinant one.  For a regular commutator on the
one-parameter subgroup of `x ∈ t` this says that one of finitely many non-zero functionals on `t`
takes a value in `2 π ℤ` at `x`.  Hence the critical values form, together with their products by
elements acting trivially on the Lie algebra, a set of codimension one.

## Main results

* `Goldman.CompactErgodicity.exists_sign_sum_eq_two_pi_mul`: the functional.
* `Goldman.CompactErgodicity.exists_conj_mem_hyperplane`: the hyperplanes in `t`.
* `Goldman.CompactErgodicity.exists_cover_criticalValues`: the cover.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

section Block

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
  {S : Type*} (u u' : S → E)

/-- The complex matrix of a map in the frame `u`, `u'` of a space with quarter turn `u ↦ u'`. -/
private def blockMatrix (P : E →L[ℝ] E) : Matrix S S ℂ :=
  Matrix.of fun i j => ⟨B (u i) (P (u j)), B (u' i) (P (u j))⟩

variable [Fintype S] [DecidableEq S] {K : E →L[ℝ] E} {l : ℝ} (hl : l ≠ 0)
  (hskew : ∀ p q, B (K p) q = -B p (K q))
  (hu : ∀ i, K (u i) = l • u' i) (hu' : ∀ i, K (u' i) = -(l • u i))
  (hexpand : ∀ v, K (K v) = -((l * l) • v) → v = ∑ i, (B (u i) v • u i + B (u' i) v • u' i))

omit [DecidableEq S] in
include hl hskew hu hu' hexpand in
/-- Maps commuting with `K` have multiplicative matrices. -/
private theorem blockMatrix_comp {P Q : E →L[ℝ] E} (hP : ∀ v, P (K v) = K (P v))
    (hQ : ∀ v, Q (K v) = K (Q v)) :
    blockMatrix B u u' (P.comp Q) = blockMatrix B u u' P * blockMatrix B u u' Q := by
  ext i j
  have hj : K (K (Q (u j))) = -((l * l) • Q (u j)) := by
    rw [← hQ, ← hQ, hu, map_smul, hu', smul_neg, smul_smul, map_neg, map_smul]
  have hk : ∀ k, B (u i) (P (u' k)) = -B (u' i) (P (u k)) ∧
      B (u' i) (P (u' k)) = B (u i) (P (u k)) := fun k => by
    have h1 := hskew (u i) (P (u k))
    have h2 := hskew (u' i) (P (u k))
    rw [hu, map_smul, smul_apply, smul_eq_mul] at h1
    rw [hu', map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul] at h2
    rw [show u' k = l⁻¹ • K (u k) by rw [hu, inv_smul_smul₀ hl], map_smul, hP]
    simp only [map_smul, smul_eq_mul]
    constructor <;> field_simp <;> linarith
  simp only [blockMatrix, Matrix.of_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hexpand _ hj]
  apply Complex.ext <;>
    simp only [map_sum, map_add, map_smul, smul_eq_mul, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im] <;>
    refine Finset.sum_congr rfl fun k _ => ?_ <;> simp only [(hk k).1, (hk k).2] <;> ring

variable (h1 : ∀ i, B (u i) (u i) = 1 ∧ B (u i) (u' i) = 0 ∧ B (u' i) (u i) = 0 ∧
    B (u' i) (u' i) = 1)
  (h0 : ∀ i j, i ≠ j →
    B (u i) (u j) = 0 ∧ B (u i) (u' j) = 0 ∧ B (u' i) (u j) = 0 ∧ B (u' i) (u' j) = 0)

omit [Fintype S] in
include h1 h0 in
/-- The matrix of a map that rotates each plane of the frame is diagonal. -/
private theorem blockMatrix_eq_diagonal {P : E →L[ℝ] E} (θ : S → ℝ)
    (hP : ∀ j, P (u j) = Real.cos (θ j) • u j + Real.sin (θ j) • u' j) :
    blockMatrix B u u' P = Matrix.diagonal fun j => Complex.exp (θ j * Complex.I) := by
  ext i j
  simp only [blockMatrix, Matrix.of_apply, hP, map_add, map_smul, smul_eq_mul]
  rcases eq_or_ne i j with rfl | h
  · rw [Matrix.diagonal_apply_eq]
    apply Complex.ext <;>
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, (h1 i).1, (h1 i).2.1,
        (h1 i).2.2.1, (h1 i).2.2.2]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Complex.ext <;>
      simp [(h0 i j h).1, (h0 i j h).2.1, (h0 i j h).2.2.1, (h0 i j h).2.2.2]

omit [DecidableEq S] in
include h1 h0 in
/-- The expansion in the frame of a block: it is enough that no other vector of the block is
orthogonal to the frame. -/
private theorem block_expansion (hu : ∀ i, K (u i) = l • u' i)
    (hu' : ∀ i, K (u' i) = -(l • u i))
    (hcompl : ∀ v, K (K v) = -((l * l) • v) → (∀ i, B (u i) v = 0 ∧ B (u' i) v = 0) → v = 0)
    (v : E) (hv : K (K v) = -((l * l) • v)) :
    v = ∑ i, (B (u i) v • u i + B (u' i) v • u' i) := by
  rw [← sub_eq_zero]
  refine hcompl (v - ∑ i, (B (u i) v • u i + B (u' i) v • u' i)) ?_ fun j => ⟨?_, ?_⟩
  · have hsum : ∀ i, K (K (B (u i) v • u i + B (u' i) v • u' i)) =
        -((l * l) • (B (u i) v • u i + B (u' i) v • u' i)) := fun i => by
      simp only [map_add, map_smul, map_neg, hu, hu']
      module
    rw [map_sub, map_sub, map_sum, map_sum, Finset.sum_congr rfl fun i _ => hsum i, hv,
      Finset.sum_neg_distrib, ← Finset.smul_sum, smul_sub]
    abel
  all_goals
    rw [map_sub, map_sum, Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)]
    · simp [(h1 j).1, (h1 j).2.1, (h1 j).2.2.1, (h1 j).2.2.2]
    · simp [(h0 j i hij.symm).1, (h0 j i hij.symm).2.1, (h0 j i hij.symm).2.2.1,
        (h0 j i hij.symm).2.2.2]

end Block

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  {n : ℕ} {z w : Fin n → E} {α : Fin n → E →L[ℝ] ℝ}
  (hone : ∀ i, Bc (z i) (z i) = 1 ∧ Bc (w i) (w i) = 1 ∧ Bc (z i) (w i) = 0)
  (horth : ∀ i j, i ≠ j → Bc (z i) (z j) = 0 ∧ Bc (z i) (w j) = 0 ∧ Bc (w i) (w j) = 0)
  (hrot : ∀ i, IsRotated (structureForm 𝓘(ℝ, E) G) t (fun x => α i x) (z i) (w i))
  (hspan : t ⊔ Submodule.span ℝ (range z ∪ range w) = ⊤)

omit [FiniteDimensional ℝ E] in
include hspan in
/-- A linear map vanishing on `t` and on the planes vanishes. -/
private theorem eq_zero_of_planes {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    (h : ∀ x ∈ t, f x = 0) (hzw : ∀ i, f (z i) = 0 ∧ f (w i) = 0) (v : E) : f v = 0 := by
  have hle : t ⊔ Submodule.span ℝ (range z ∪ range w) ≤ LinearMap.ker f :=
    sup_le h (Submodule.span_le.2
      (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [(hzw i).1, (hzw i).2]))
  exact LinearMap.mem_ker.1 (hle (hspan ▸ Submodule.mem_top))

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ E] in
include hB hsym hpos habel hone horth hrot hspan in
/-- **The determinant on a block of planes.**  If two elements fix a non-central vector `η` of `t`
and their commutator acts like the one-parameter subgroup of `x ∈ t` at time one, a signed sum of
the functionals of the planes is not zero at `η` and is a multiple of `2 π` at `x`. -/
theorem exists_sign_sum_eq_two_pi_mul {η : E} (hη : η ∈ t)
    (hne : ∃ u, structureForm 𝓘(ℝ, E) G η u ≠ 0) {a b : G}
    (ha : chartAd 𝓘(ℝ, E) a η = η) (hb : chartAd 𝓘(ℝ, E) b η = η) {x : E} (hx : x ∈ t)
    {γ : ℝ → G} (h0 : γ 0 = 1)
    (hd : ∀ u s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) u)
      (-structureForm 𝓘(ℝ, E) G x (chartAd 𝓘(ℝ, E) (γ s) u)) s)
    (hc : chartAd 𝓘(ℝ, E) (γ 1) = chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹)) :
    ∃ s : Fin n → SignType, ∑ i, (s i : ℝ) * α i η ≠ 0 ∧
      ∃ m : ℤ, ∑ i, (s i : ℝ) * α i x = m * (2 * Real.pi) := by
  classical
  set β := structureForm 𝓘(ℝ, E) G
  have hskew : ∀ v p q : E, Bc (β v p) q = -Bc p (β v q) := fun v p q => by
    linarith [structureForm_invariant 𝓘(ℝ, E) Bc hB v p q]
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i η ≠ 0 := by
    by_contra! h
    obtain ⟨v, hv⟩ := hne
    exact hv (eq_zero_of_planes hspan (β η).toLinearMap (habel η hη)
      (fun i => by simp [β, (hrot i).fst η hη, (hrot i).snd η hη, h i]) v)
  set l := |α i₀ η| with hl
  have hl0 : 0 < l := abs_pos.2 hi₀
  let ε : Fin n → ℝ := fun i => if 0 < α i η then 1 else -1
  let S := {i : Fin n // |α i η| = l}
  let u : S → E := fun i => z i.1
  let u' : S → E := fun i => ε i.1 • w i.1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by simp only [ε]; split <;> simp
  have hεη : ∀ i : S, α i.1 η = ε i.1 * l := fun i => by
    have hi : |α i.1 η| = l := i.2
    rcases lt_trichotomy (α i.1 η) 0 with h | h | h
    · rw [abs_of_neg h] at hi
      simp [ε, h.not_gt, ← hi]
    · exact absurd hi (by simp [h, hl0.ne])
    · rw [abs_of_pos h] at hi
      simp [ε, h, ← hi]
  have hε2 : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> simp [h]
  have hKu : ∀ i, β η (u i) = l • u' i := fun i => by
    rw [(hrot i.1).fst η hη, hεη, smul_smul, mul_comm]
  have hKu' : ∀ i, β η (u' i) = -(l • u i) := fun i => by
    rw [map_smul, (hrot i.1).snd η hη, hεη, smul_neg, smul_smul, ← mul_assoc, hε2, one_mul]
  have h1 : ∀ i, Bc (u i) (u i) = 1 ∧ Bc (u i) (u' i) = 0 ∧ Bc (u' i) (u i) = 0 ∧
      Bc (u' i) (u' i) = 1 := fun i => by
    simp [u, u', (hone i.1).1, (hone i.1).2.1, (hone i.1).2.2, hsym (w i.1) (z i.1), hε2]
  have h0' : ∀ i j, i ≠ j → Bc (u i) (u j) = 0 ∧ Bc (u i) (u' j) = 0 ∧
      Bc (u' i) (u j) = 0 ∧ Bc (u' i) (u' j) = 0 := fun i j h => by
    obtain ⟨e1, e2, e3⟩ := horth i.1 j.1 fun e => h (Subtype.ext e)
    obtain ⟨-, e4, -⟩ := horth j.1 i.1 fun e => h (Subtype.ext e.symm)
    simp [u, u', e1, e2, e3, hsym (w i.1) (z j.1), e4]
  -- nothing else is in the block
  have hcompl : ∀ v, β η (β η v) = -((l * l) • v) →
      (∀ i, Bc (u i) v = 0 ∧ Bc (u' i) v = 0) → v = 0 := fun v hv hv0 => by
    have hsq : ∀ q c, β η (β η q) = -(c • q) → l * l ≠ c → Bc q v = 0 := fun q c hq hne => by
      have e1 := hskew η (β η q) v
      have e2 := hskew η q (β η v)
      rw [hq, map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul] at e1
      rw [hv, map_neg, map_smul, smul_eq_mul] at e2
      exact (mul_eq_zero.1 (show (l * l - c) * Bc q v = 0 by linarith)).resolve_left
        (sub_ne_zero.2 hne)
    have hout : ∀ j, |α j η| ≠ l → l * l ≠ α j η * α j η := fun j hj h => hj (by
      rw [← Real.sqrt_mul_self hl0.le, h, Real.sqrt_mul_self_eq_abs])
    by_contra hne
    refine (hpos v hne).ne' (eq_zero_of_planes hspan (Bc.flip v).toLinearMap (fun p hp => ?_)
      (fun j => ?_) v)
    · exact hsq p 0 (by simp [β, habel η hη p hp]) (by positivity)
    · rcases eq_or_ne (|α j η|) l with hj | hj
      · obtain ⟨e1, e2⟩ := hv0 ⟨j, hj⟩
        rcases hε j with h | h <;> simp_all [u, u']
      · exact ⟨hsq (z j) _ (by rw [(hrot j).fst η hη, map_smul, (hrot j).snd η hη, smul_neg,
          smul_smul]) (hout j hj), hsq (w j) _ (by rw [(hrot j).snd η hη, map_neg, map_smul,
          (hrot j).fst η hη, smul_smul]) (hout j hj)⟩
  -- determinants of the elements that fix `η`
  let D : G → ℂ := fun k => (blockMatrix Bc u u' (chartAd 𝓘(ℝ, E) k)).det
  have hmul : ∀ p q : G, chartAd 𝓘(ℝ, E) p η = η → chartAd 𝓘(ℝ, E) q η = η →
      D (p * q) = D p * D q := fun p q hp hq => by
    simp only [D, chartAd_mul]
    rw [blockMatrix_comp Bc u u' hl0.ne' (hskew η) hKu hKu'
      (block_expansion Bc u u' h1 h0' hKu hKu' hcompl)
      (fun v => by rw [chartAd_structureForm, hp]) (fun v => by rw [chartAd_structureForm, hq]),
      Matrix.det_mul]
  have hD1 : D 1 = 1 := by
    simp only [D]
    rw [chartAd_one, blockMatrix_eq_diagonal Bc u u' h1 h0' (fun _ => 0) (fun j => by simp)]
    simp
  have hAd : ∀ (p q : G) v, chartAd 𝓘(ℝ, E) (p * q) v =
      chartAd 𝓘(ℝ, E) p (chartAd 𝓘(ℝ, E) q v) := fun p q v => by rw [chartAd_mul]; rfl
  have hinv : ∀ k : G, chartAd 𝓘(ℝ, E) k η = η → chartAd 𝓘(ℝ, E) k⁻¹ η = η := fun k hk => by
    conv_lhs => rw [← hk, ← hAd, inv_mul_cancel, chartAd_one, ContinuousLinearMap.id_apply]
  have hab : chartAd 𝓘(ℝ, E) (a * b) η = η := by rw [hAd, hb, ha]
  have hDc : D (γ 1) = 1 := by
    have haba : chartAd 𝓘(ℝ, E) (a * b * a⁻¹) η = η := by rw [hAd, hinv a ha, hab]
    have hunit : ∀ k : G, chartAd 𝓘(ℝ, E) k η = η → D k * D k⁻¹ = 1 := fun k hk => by
      rw [← hmul k k⁻¹ hk (hinv k hk), mul_inv_cancel, hD1]
    rw [show D (γ 1) = D (a * b * a⁻¹ * b⁻¹) by simp only [D, hc],
      hmul _ _ haba (hinv b hb), hmul _ _ hab (hinv a ha), hmul _ _ ha hb]
    linear_combination D b * D b⁻¹ * hunit a ha + hunit b hb
  -- along the subgroup of `x` the planes rotate
  have hγ : ∀ j : S, chartAd 𝓘(ℝ, E) (γ 1) (u j) =
      Real.cos (-(ε j.1 * α j.1 x)) • u j + Real.sin (-(ε j.1 * α j.1 x)) • u' j := fun j => by
    have hder : ∀ r, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) (z j.1) -
        (Real.cos (r * α j.1 x) • z j.1 - Real.sin (r * α j.1 x) • w j.1))
        ((-β x) (chartAd 𝓘(ℝ, E) (γ r) (z j.1) -
          (Real.cos (r * α j.1 x) • z j.1 - Real.sin (r * α j.1 x) • w j.1))) r := fun r => by
      refine ((hd (z j.1) r).sub ((((hasDerivAt_id r).mul_const (α j.1 x)).cos.smul_const _).sub
        (((hasDerivAt_id r).mul_const (α j.1 x)).sin.smul_const _))).congr_deriv ?_
      simp only [id, neg_apply, map_sub, map_smul, (hrot j.1).fst x hx, (hrot j.1).snd x hx]
      module
    have h := eq_zero_of_hasDerivAt_skew Bc hpos (-β x) (fun p q => by
      simp only [neg_apply, map_neg, hskew x p q]
      ring) hder (by simp [h0]) 1
    rw [sub_eq_zero, one_mul] at h
    rcases hε j.1 with e | e <;> simp [u, u', e, h, sub_eq_add_neg]
  have hdiag := congrArg Matrix.det (blockMatrix_eq_diagonal Bc u u' h1 h0' _ hγ)
  rw [Matrix.det_diagonal, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum] at hdiag
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (hdiag.symm.trans hDc)
  -- the signs
  let s : Fin n → SignType := fun i =>
    if |α i η| = l then (if 0 < α i η then 1 else -1) else 0
  have hs : ∀ v : E, ∑ i, (s i : ℝ) * α i v = ∑ i : S, ε i.1 * α i.1 v := fun v => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => |α i η| = l) (by simp)
      (fun i => ε i * α i v), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [s, ε]
    split_ifs <;> simp
  refine ⟨s, ?_, -m, ?_⟩
  · rw [hs, Finset.sum_congr rfl fun (i : S) _ => show ε i.1 * α i.1 η = l by
      rw [hεη, ← mul_assoc, hε2, one_mul]]
    have : Nonempty S := ⟨⟨i₀, hl.symm⟩⟩
    simp [hl0.ne']
  · have := congrArg Complex.im hm
    simp [Finset.sum_neg_distrib] at this
    rw [hs]
    push_cast
    linarith

end Functional

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

omit [ConnectedSpace G] in
open scoped Matrix.Norms.L2Operator in
/-- Finitely many translates of the products of exponentials from a complement of `t` and from `t`
fill the group. -/
theorem exists_finite_mul_exp_mul_exp {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}
    (hι : Continuous ι) (hinj : Injective ι) {ex : E → G}
    (hex : ∀ v, ι (ex v) = NormedSpace.exp (repDeriv ι v))
    (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1) {q t : Submodule ℝ E}
    (hq : IsCompl t q) :
    ∃ F : Finset G, ∀ h : G, ∃ g ∈ F, ∃ v : q × t, h = g * ex (v.1 : E) * ex (v.2 : E) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  let e : (q × t) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl q t hq.symm).toContinuousLinearEquiv
  let R := repDeriv (E := E) ι
  obtain ⟨L, hL⟩ := R.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hι hinj))
  let Lc : Matrix (Fin N) (Fin N) ℂ →L[ℝ] E := LinearMap.toContinuousLinearMap L
  have hLR : ∀ u, Lc (R u) = u := fun u => LinearMap.congr_fun hL u
  obtain ⟨U, hU, hUinj⟩ := exists_nhds_one_injOn hι (L := Lc) hLR
  let fq : (q × t) →L[ℝ] E := q.subtypeL.comp (ContinuousLinearMap.fst ℝ q t)
  let ft : (q × t) →L[ℝ] E := t.subtypeL.comp (ContinuousLinearMap.snd ℝ q t)
  let Le := (e.symm : E →L[ℝ] q × t).comp Lc
  obtain ⟨-, -, -, himg⟩ := exists_nhds_injOn_exp_mul_exp (R.comp fq) (R.comp ft) Le fun v => by
    change e.symm (Lc (R (fq v) + R (ft v))) = v
    rw [← map_add, hLR]
    exact e.symm_apply_apply v
  let Ψ : q × t → G := fun v => ex (fq v) * ex (ft v)
  have hΨ : ∀ v, ι (Ψ v) = NormedSpace.exp ((R.comp fq) v) * NormedSpace.exp ((R.comp ft) v) :=
    fun v => by simp [Ψ, map_mul, hex, R]
  have hT : Ψ ⁻¹' U ∈ 𝓝 (0 : q × t) :=
    ((hexs.continuous.comp fq.continuous).mul (hexs.continuous.comp ft.continuous)).tendsto' 0 1
      (by simp [hex0]) hU
  have hO : {k | k ∈ U ∧ Le (ι k) ∈ (fun v => Le (NormedSpace.exp ((R.comp fq) v) *
      NormedSpace.exp ((R.comp ft) v))) '' (Ψ ⁻¹' U)} ∈ 𝓝 (1 : G) :=
    inter_mem hU ((Le.continuous.comp hι).tendsto' 1 (Le 1) (by simp) (himg _ hT))
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover
    (fun g : G => (fun h => g⁻¹ * h) ⁻¹' {k | k ∈ U ∧ Le (ι k) ∈ (fun v =>
      Le (NormedSpace.exp ((R.comp fq) v) * NormedSpace.exp ((R.comp ft) v))) '' (Ψ ⁻¹' U)})
    fun g _ => (continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g) hO
  have hsplit : ∀ h : G, ∃ g ∈ F, ∃ v : q × t, h = g * ex (v.1 : E) * ex (v.2 : E) := fun h => by
    obtain ⟨g, hg, hgh⟩ := mem_iUnion₂.1 (hF (mem_univ h))
    obtain ⟨hkU, v, hv, hve⟩ := hgh
    refine ⟨g, hg, v, ?_⟩
    have : g⁻¹ * h = Ψ v := hUinj hkU hv (e.symm.injective
      (hve.symm.trans (congrArg (fun M => Le M) (hΨ v).symm)))
    rw [eq_mul_of_inv_mul_eq this, ← mul_assoc]
    rfl
  exact ⟨F, hsplit⟩

open scoped Matrix.Norms.L2Operator in
include hB hsym hpos in
/-- A regular element that acts as the commutator of two elements fixing a non-central vector is
conjugate to the exponential of a vector of `t` at which one of the signed sums of the functionals
of the planes, not vanishing on `t`, is a multiple of `2 π`. -/
theorem exists_conj_mem_hyperplane {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}
    (hι : Continuous ι) (hinj : Injective ι)
    (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ) {ex : E → G}
    (hex : ∀ v, ι (ex v) = NormedSpace.exp (repDeriv ι v)) {t : Submodule ℝ E}
    (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
    (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
    {n : ℕ} {z w : Fin n → E} {α : Fin n → E →L[ℝ] ℝ}
    (hone : ∀ i, Bc (z i) (z i) = 1 ∧ Bc (w i) (w i) = 1 ∧ Bc (z i) (w i) = 0)
    (horth : ∀ i j, i ≠ j → Bc (z i) (z j) = 0 ∧ Bc (z i) (w j) = 0 ∧ Bc (w i) (w j) = 0)
    (hrot : ∀ i, IsRotated (structureForm 𝓘(ℝ, E) G) t (fun x => α i x) (z i) (w i))
    (hspan : t ⊔ Submodule.span ℝ (range z ∪ range w) = ⊤) {k a b : G} {η : E}
    (hne : ∃ u, structureForm 𝓘(ℝ, E) G η u ≠ 0) (ha : chartAd 𝓘(ℝ, E) a η = η)
    (hb : chartAd 𝓘(ℝ, E) b η = η)
    (hk : chartAd 𝓘(ℝ, E) k = chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹))
    (hsing : ∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) :
    ∃ g : G, ∃ v ∈ t, ex v = g * k * g⁻¹ ∧ (∀ u ∈ t, Commute (ex u) (g * k * g⁻¹)) ∧
      ∃ η' ∈ t, ∃ sgn : Fin n → SignType, ∑ i, (sgn i : ℝ) * α i η' ≠ 0 ∧
        ∃ m : ℤ, ∑ i, (sgn i : ℝ) * α i v = m * (2 * Real.pi) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hAd : ∀ (p r : G) u, chartAd 𝓘(ℝ, E) (p * r) u =
      chartAd 𝓘(ℝ, E) p (chartAd 𝓘(ℝ, E) r u) := fun p r u => by rw [chartAd_mul]; rfl
  have hinv : ∀ (p : G) u, chartAd 𝓘(ℝ, E) p u = u → chartAd 𝓘(ℝ, E) p⁻¹ u = u := fun p u hp => by
    conv_lhs => rw [← hp, ← hAd, inv_mul_cancel, chartAd_one, ContinuousLinearMap.id_apply]
  -- conjugate the fixed vectors of `k` into `t`
  let C : Submodule ℝ E := LinearMap.ker ((chartAd 𝓘(ℝ, E) k).toLinearMap - LinearMap.id)
  have hC : ∀ u, u ∈ C ↔ chartAd 𝓘(ℝ, E) k u = u := fun u => by simp [C, sub_eq_zero]
  obtain ⟨g, hg⟩ := exists_map_chartAd_eq Bc hB hpos habel hmax hsym (t' := C)
    (fun x hx y hy => hsing x y ((hC x).1 hx) ((hC y).1 hy))
    (fun u hu => (hC u).2 (chartAd_eq_self_of_commute_fixed Bc hB hpos fun x hx =>
      hu x ((hC x).2 hx)))
  have hgt : ∀ u, chartAd 𝓘(ℝ, E) k u = u → chartAd 𝓘(ℝ, E) g u ∈ t := fun u hu =>
    hg.le ⟨u, (hC u).2 hu, rfl⟩
  set k' := g * k * g⁻¹ with hk'
  have hfix : ∀ (p : G) u, chartAd 𝓘(ℝ, E) p u = u →
      chartAd 𝓘(ℝ, E) (g * p * g⁻¹) (chartAd 𝓘(ℝ, E) g u) = chartAd 𝓘(ℝ, E) g u := fun p u hp => by
    rw [← hAd, inv_mul_cancel_right, hAd, hp]
  have hηk : chartAd 𝓘(ℝ, E) k η = η := by
    rw [hk, hAd, hAd, hAd, hinv b η hb, hinv a η ha, hb, ha]
  -- the logarithm of the conjugate
  obtain ⟨v, hve⟩ := exists_rep_eq_exp (E := E) hι hinj hunit k'
  obtain ⟨γ, hγ, -, h0, hadd, hfixv, hd⟩ := exists_oneParameter_of_injective hι hinj v
  have h1 : γ 1 = k' := hinj (by rw [hγ, one_smul, hve])
  replace hve : ex v = k' := hinj (by rw [hex, hve])
  have hv : v ∈ t := by
    have h2 : chartAd 𝓘(ℝ, E) k' v = v := (hfixv k').2 fun r => by
      rw [← h1, commute_iff_eq, ← hadd, ← hadd, add_comm]
    have h4 : chartAd 𝓘(ℝ, E) k (chartAd 𝓘(ℝ, E) g⁻¹ v) = chartAd 𝓘(ℝ, E) g⁻¹ v := by
      rw [← hAd, show k * g⁻¹ = g⁻¹ * k' by rw [hk']; group, hAd, h2]
    simpa [chartAd_apply_inv] using hgt _ h4
  obtain ⟨sgn, hne', m, hm⟩ := exists_sign_sum_eq_two_pi_mul Bc hB hsym hpos habel
    hone horth hrot hspan
    (η := chartAd 𝓘(ℝ, E) g η) (hgt η hηk) (by
      obtain ⟨u, hu⟩ := hne
      refine ⟨chartAd 𝓘(ℝ, E) g u, fun h => hu ?_⟩
      rw [← chartAd_structureForm] at h
      have := congrArg (chartAd 𝓘(ℝ, E) g⁻¹) h
      rw [← hAd, inv_mul_cancel, chartAd_one] at this
      simpa using this)
    (hfix a η ha) (hfix b η hb) hv h0 hd (by
      ext u
      rw [h1, hk', hAd, hAd, hk,
        show g * a * g⁻¹ * (g * b * g⁻¹) * (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)⁻¹ =
          g * (a * b * a⁻¹ * b⁻¹) * g⁻¹ by group]
      simp only [hAd])
  refine ⟨g, v, hv, hve, fun p hp => ?_, _, hgt η hηk, sgn, hne', m, hm⟩
  obtain ⟨δ, hδ, -, hδ0, -, -, hδd⟩ := exists_oneParameter_of_injective hι hinj p
  have hδ1 : δ 1 = ex p := hinj (by rw [hδ, one_smul, hex])
  rw [← hδ1, ← hk', ← h1]
  exact (hfixv _).1 (chartAd_oneParameter_apply_of_structureForm_eq_zero Bc hB hpos
    (habel _ hp v hv) hδ0 hδd 1) 1

include hB hsym hpos in
open scoped Matrix.Norms.L2Operator in
/-- **Critical values have codimension one.**  The elements that act on the Lie algebra as the
commutator of two elements with a common fixed non-central vector are covered by countably many
continuously differentiable images of open subsets of a space of dimension `dim G - 1`. -/
theorem exists_cover_criticalValues :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) → G)
      (D : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))),
      (∀ i, IsOpen (D i) ∧ ContMDiffOn
        𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 𝓘(ℝ, E) 1 (f i) (D i)) ∧
      {k : G | ∃ (a b : G) (η : E), (∃ u, structureForm 𝓘(ℝ, E) G η u ≠ 0) ∧
        chartAd 𝓘(ℝ, E) a η = η ∧ chartAd 𝓘(ℝ, E) b η = η ∧
        chartAd 𝓘(ℝ, E) k = chartAd 𝓘(ℝ, E) (a * b * a⁻¹ * b⁻¹)} ⊆ ⋃ i, f i '' D i := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨t, -, habel, hmax⟩ := exists_maximalAbelian (G := G) (s := (⊥ : Submodule ℝ E))
    fun x hx y _ => by simp [(Submodule.mem_bot ℝ).1 hx]
  obtain ⟨X₀, hX₀, hreg⟩ := exists_regular_vector Bc hB hpos habel hmax
  obtain ⟨n, z, w, α, hone, -, horth, hrot, hspan, -⟩ :=
    exists_rootFamily Bc hB hsym hpos habel hmax hX₀ fun y hy => (hreg y).1 hy
  obtain ⟨N, ι, hι, hinj, hunit⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) hι hinj
  -- products of exponentials from a complement of `t` and from `t` fill a neighbourhood of `1`
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl t
  obtain ⟨F, hsplit⟩ := exists_finite_mul_exp_mul_exp hι hinj hex hexs hex0 hq
  -- the hyperplanes
  let ℓ : (Fin n → SignType) → E →L[ℝ] ℝ := fun s => ∑ i, (s i : ℝ) • α i
  let J := {s : Fin n → SignType // ∃ y ∈ t, ℓ s y = 1}
  choose y hy hy1 using fun s : J => s.2
  have hdim : ∀ s : J,
      finrank ℝ (q × ↥(t ⊓ LinearMap.ker (ℓ s.1).toLinearMap)) ≤ finrank ℝ E - 1 := fun s => by
    have hlt : t ⊓ LinearMap.ker (ℓ s.1).toLinearMap < t :=
      inf_le_left.lt_of_ne fun h => by
        have := LinearMap.mem_ker.1 ((inf_eq_left.1 h) (hy s))
        simp [hy1 s] at this
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_add_eq_of_isCompl hq
    rw [finrank_prod]
    omega
  choose P hP using fun s : J =>
    exists_clm_surjective (q × ↥(t ⊓ LinearMap.ker (ℓ s.1).toLinearMap)) (hdim s)
  let fH : F × J × ℤ → EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) → G := fun j r =>
    j.1 * ex ((P j.2.1 r).1 : E) *
      ex ((j.2.2 * (2 * Real.pi)) • y j.2.1 + ((P j.2.1 r).2 : E)) *
        (j.1 * ex ((P j.2.1 r).1 : E))⁻¹
  have hfH : ∀ j, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 𝓘(ℝ, E) 1 (fH j) := by
    intro j
    have h1 := hexs.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)
    have hv := h1.comp (contMDiff_iff_contDiff.2
      (q.subtypeL.contDiff.comp (contDiff_fst.comp (P j.2.1).contDiff)))
    have hw := h1.comp (contMDiff_iff_contDiff.2 (contDiff_const.add
      ((t ⊓ LinearMap.ker (ℓ j.2.1.1).toLinearMap).subtypeL.contDiff.comp
        (contDiff_snd.comp (P j.2.1).contDiff))) :
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 𝓘(ℝ, E) 1
        fun r => (j.2.2 * (2 * Real.pi)) • y j.2.1 + ((P j.2.1 r).2 : E))
    exact ((contMDiff_const.mul hv).mul hw).mul (contMDiff_const.mul hv).inv
  -- singular elements
  obtain ⟨f₁, D₁, hfD₁, hcov₁⟩ := exists_cover_singularElements Bc hB hpos
  obtain ⟨P₁, hP₁⟩ := exists_clm_surjective (EuclideanSpace ℝ (Fin (finrank ℝ E - 3)))
    (k := finrank ℝ E - 1) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨f, D, hfD, hsub⟩ := exists_nat_family (ι := ℕ ⊕ F × J × ℤ)
    (p := fun (h : EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) → G) S => IsOpen S ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 𝓘(ℝ, E) 1 h S)
    (fun _ => ⟨isOpen_empty, fun _ h => h.elim⟩)
    (f := Sum.elim (fun i => f₁ i ∘ P₁) fH) (D := Sum.elim (fun i => P₁ ⁻¹' D₁ i) fun _ => univ)
    (by
      rintro (i | j)
      · exact ⟨(hfD₁ i).1.preimage P₁.continuous,
          (hfD₁ i).2.comp P₁.contDiff.contMDiff.contMDiffOn subset_rfl⟩
      · exact ⟨isOpen_univ, (hfH j).contMDiffOn⟩)
  refine ⟨f, D, hfD, fun k hk => hsub ?_⟩
  obtain ⟨a, b, η, hne, ha, hb, hk⟩ := hk
  by_cases hsing : ∃ x y, chartAd 𝓘(ℝ, E) k x = x ∧ chartAd 𝓘(ℝ, E) k y = y ∧
      structureForm 𝓘(ℝ, E) G x y ≠ 0
  · obtain ⟨i, r, hr, hrk⟩ := mem_iUnion.1 (hcov₁ hsing)
    obtain ⟨r', rfl⟩ := hP₁ r
    exact mem_iUnion.2 ⟨.inl i, r', hr, hrk⟩
  push Not at hsing
  obtain ⟨g, v, hv, hve, hcomm, η', hη', sgn, hne', m, hm⟩ :=
    exists_conj_mem_hyperplane Bc hB hsym hpos hι hinj hunit hex habel hmax
      (fun i => ⟨(hone i).1, (hone i).2.1, (hone i).2.2.1⟩) horth hrot hspan hne ha hb hk hsing
  have hℓ : ∀ y, ℓ sgn y = ∑ i, (sgn i : ℝ) * α i y := fun y => by simp [ℓ]
  let j : J := ⟨sgn, (ℓ sgn η')⁻¹ • η',
    t.smul_mem _ hη', by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (by rwa [hℓ])]⟩
  have hker : v - ((m : ℝ) * (2 * Real.pi)) • y j ∈ t ⊓ LinearMap.ker (ℓ j.1).toLinearMap :=
    ⟨sub_mem hv (t.smul_mem _ (hy j)), by
      simp [hy1 j, show ℓ j.1 v = (m : ℝ) * (2 * Real.pi) by rw [hℓ]; exact hm]⟩
  obtain ⟨g₀, hg₀, p, hp⟩ := hsplit g⁻¹
  obtain ⟨r, hr⟩ := hP j (p.1, ⟨_, hker⟩)
  refine mem_iUnion.2 ⟨.inr (⟨g₀, hg₀⟩, j, m), r, mem_univ r, ?_⟩
  change g₀ * _ * _ * _ = k
  rw [hr, add_sub_cancel, hve]
  set k' := g * k * g⁻¹ with hk'
  have hpv : Commute (ex (p.2 : E)) k' := hcomm _ p.2.2
  rw [show k = g⁻¹ * k' * g by rw [hk']; group, show g = g⁻¹⁻¹ by rw [inv_inv], inv_inv g⁻¹, hp,
    show g₀ * ex (p.1 : E) * ex (p.2 : E) * k' = g₀ * ex (p.1 : E) * k' * ex (p.2 : E) by
      rw [mul_assoc _ (ex (p.2 : E)), hpv.eq, ← mul_assoc]]
  group

end Goldman.CompactErgodicity
