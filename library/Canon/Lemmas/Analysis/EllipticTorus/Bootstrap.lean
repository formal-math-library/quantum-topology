/-
Interior regularity of nearly elliptic systems on the torus through nested cut-offs.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Linear

/-!
# Interior regularity

For nested cut-offs `χ j`, each not seeing what the previous one removes, a family of finite
norm whose image under a nearly elliptic system is, after every cut-off, of order `k`, gains one
order with each cut-off until it reaches `k + m`.

## Main results

* `EllipticTorus.sobNorm_op_cutoff_le`: cut-offs commute with systems up to one order less.
* `EllipticTorus.Localises.conv_op`: systems are local.
* `EllipticTorus.NearlyElliptic.interior_regularity`: the gain of regularity.
-/

open scoped ENNReal NNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- The convolution with a kernel supported at the origin is pointwise application. -/
theorem conv_single_zero [DecidableEq ι] (T : V →L[ℂ] W) (c : (ι → ℤ) → V) (n : ι → ℤ) :
    conv (Pi.single 0 T) c n = T (c n) := by
  rw [conv, tsum_eq_single n fun m hm => by simp [sub_ne_zero.2 hm.symm]]
  simp

/-- A kernel supported at the origin has finite weighted sums. -/
theorem kerNorm_single_zero_ne_top [DecidableEq ι] (r : ℕ) (T : V →L[ℂ] W) :
    kerNorm r (Pi.single 0 T : (ι → ℤ) → V →L[ℂ] W) ≠ ⊤ := by
  rw [kerNorm, tsum_eq_single 0 fun k hk => by simp [hk]]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top

/-- The image under a system of finite data has finite norm. -/
theorem sobNorm_op_ne_top {s : ℤ} {d : ℕ} {S : Finset (ι → ℕ)} (hS : ∀ α ∈ S, degree α ≤ d)
    {k : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W} (hk : ∀ α ∈ S, ∀ r, kerNorm r (k α) ≠ ⊤)
    {c : (ι → ℤ) → V} (hc : sobNorm (s + d) c ≠ ⊤) : sobNorm s (op S k c) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.sum_ne_top.2 fun α hα => hk α hα _) ENNReal.ofReal_ne_top) hc)
      (sobNorm_op_le s hS k c)

variable [CompleteSpace W]

/-- Convolution commutes with finite sums of families of finite norm. -/
theorem conv_finsetSum {β : Type*} (S : Finset β) {s : ℤ} {b : (ι → ℤ) → V →L[ℂ] W}
    (hb : kerNorm s.natAbs b ≠ ⊤) {c : β → (ι → ℤ) → V}
    (hc : ∀ a ∈ S, sobNorm s (c a) ≠ ⊤) :
    conv b (∑ a ∈ S, c a) = ∑ a ∈ S, conv b (c a) := by
  funext n
  simp only [conv, Finset.sum_apply, map_sum]
  exact Summable.tsum_finsetSum fun a ha => summable_conv hb (hc a ha) n

/-- Convolution respects differences of families of finite norm. -/
theorem conv_sub {s : ℤ} {b : (ι → ℤ) → V →L[ℂ] W} (hb : kerNorm s.natAbs b ≠ ⊤)
    {c d : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤) (hd : sobNorm s d ≠ ⊤) :
    conv b (c - d) = conv b c - conv b d := by
  funext n
  simp only [conv, Pi.sub_apply, map_sub]
  exact (summable_conv hb hc n).tsum_sub (summable_conv hb hd n)

variable [CompleteSpace V]

/-- A cut-off commutes with a system up to one order less. -/
theorem sobNorm_op_cutoff_le (s : ℤ) {χ : (ι → ℤ) → ℂ} (hχ : ∀ r, kerNorm r χ ≠ ⊤) {d : ℕ}
    {S : Finset (ι → ℕ)} (hS : ∀ α ∈ S, degree α ≤ d)
    {k : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W} (hk : ∀ α ∈ S, ∀ r, kerNorm r (k α) ≠ ⊤)
    {c : (ι → ℤ) → V} (hc : sobNorm (s + d - 1) c ≠ ⊤) :
    sobNorm s (op S k (conv (scalarKer V χ) c) - conv (scalarKer W χ) (op S k c)) ≤
      (∑ α ∈ S, kerNorm s.natAbs (k α)) *
        (ENNReal.ofReal (d * (2 * Real.pi) ^ d) * kerNorm (s.natAbs + d) χ) *
          sobNorm (s + d - 1) c := by
  set t : ℤ := s - 1
  have ht : t + (d : ℤ) = s + d - 1 := by simp only [t]; ring
  have hV := fun r => kerNorm_scalarKer_ne_top (V := V) (hχ r)
  have hW := fun r => kerNorm_scalarKer_ne_top (V := W) (hχ r)
  have hd : ∀ α ∈ S, sobNorm t (deriv α c) ≠ ⊤ := fun α hα =>
    sobNorm_deriv_ne_top (hS α hα) (by rwa [ht])
  have hd' : ∀ α ∈ S, sobNorm t (deriv α (conv (scalarKer V χ) c)) ≠ ⊤ := fun α hα =>
    sobNorm_deriv_ne_top (hS α hα) (by rw [ht]; exact sobNorm_conv_ne_top (hV _) hc)
  have e : op S k (conv (scalarKer V χ) c) - conv (scalarKer W χ) (op S k c) =
      ∑ α ∈ S, conv (k α)
        (deriv α (conv (scalarKer V χ) c) - conv (scalarKer V χ) (deriv α c)) := by
    rw [op, op, conv_finsetSum S (hW _) fun α hα => sobNorm_conv_ne_top (hk α hα _) (hd α hα),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [conv_sub (hk α hα _) (hd' α hα) (sobNorm_conv_ne_top (hV _) (hd α hα)),
      conv_scalarKer_comm (hχ _) (hk α hα _) (hd α hα)]
  rw [e, Finset.sum_mul, Finset.sum_mul]
  refine (sobNorm_sum_le _ _ _).trans (Finset.sum_le_sum fun α hα => ?_)
  rw [mul_assoc]
  exact (sobNorm_conv_le _ _ _).trans
    (mul_le_mul' le_rfl (sobNorm_cutoff_commutator_le s hχ (hS α hα) hc))

/-- Systems are local. -/
theorem Localises.conv_op [DecidableEq ι] {χ θ : (ι → ℤ) → ℂ} (h : Localises V χ θ)
    (hχ : ∀ r, kerNorm r χ ≠ ⊤) (hθ : ∀ r, kerNorm r θ ≠ ⊤) {s : ℤ} {d : ℕ}
    {S : Finset (ι → ℕ)} (hS : ∀ α ∈ S, degree α ≤ d)
    {k : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W} (hk : ∀ α ∈ S, ∀ r, kerNorm r (k α) ≠ ⊤)
    {c : (ι → ℤ) → V} (hc : sobNorm (s + d) c ≠ ⊤) :
    conv (scalarKer W χ) (op S k (conv (scalarKer V θ) c)) =
      conv (scalarKer W χ) (op S k c) := by
  have hV := fun r => kerNorm_scalarKer_ne_top (V := V) (hθ r)
  have hW := fun r => kerNorm_scalarKer_ne_top (V := W) (hχ r)
  have hd : ∀ α ∈ S, sobNorm s (deriv α c) ≠ ⊤ := fun α hα => sobNorm_deriv_ne_top (hS α hα) hc
  have hd' : ∀ α ∈ S, sobNorm s (deriv α (conv (scalarKer V θ) c)) ≠ ⊤ := fun α hα =>
    sobNorm_deriv_ne_top (hS α hα) (sobNorm_conv_ne_top (hV _) hc)
  rw [op, op, conv_finsetSum S (hW _) fun α hα => sobNorm_conv_ne_top (hk α hα _) (hd' α hα),
    conv_finsetSum S (hW _) fun α hα => sobNorm_conv_ne_top (hk α hα _) (hd α hα)]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [← conv_scalarKer_comm (hχ _) (hk α hα _) (hd' α hα),
    ← conv_scalarKer_comm (hχ _) (hk α hα _) (hd α hα), h.conv_deriv hχ hθ α hc]

namespace NearlyElliptic

variable (P : NearlyElliptic ι V W)

omit [CompleteSpace W] [CompleteSpace V] in
/-- The system written with kernels throughout. -/
theorem apply_eq [DecidableEq ι] (c : (ι → ℤ) → V) :
    P.apply c = op P.top (fun α => Pi.single 0 (P.A α)) c + op P.top P.e c +
      op P.low P.b c := by
  rw [apply]
  congr 2
  funext n
  simp [op, conv_single_zero, deriv, map_smul]

omit [CompleteSpace W] [CompleteSpace V] in
/-- The image of a family of finite norm has finite norm. -/
theorem sobNorm_apply_ne_top {s : ℤ} {c : (ι → ℤ) → V} (hc : sobNorm (s + P.order) c ≠ ⊤) :
    sobNorm s (P.apply c) ≠ ⊤ := by
  classical
  rw [P.apply_eq]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (sobNorm_add_le _ _ _), ?_⟩) (sobNorm_add_le _ _ _)
  · exact sobNorm_op_ne_top (fun α hα => (P.degree_top α hα).le)
      (fun α _ r => kerNorm_single_zero_ne_top r _) hc
  · exact sobNorm_op_ne_top (fun α hα => (P.degree_top α hα).le) P.rapid_e hc
  · exact sobNorm_op_ne_top (fun α hα => (P.degree_low α hα).le) P.rapid_b hc

/-- A cut-off commutes with a nearly elliptic system up to one order less. -/
theorem sobNorm_cutoff_apply_ne_top (s : ℤ) {χ : (ι → ℤ) → ℂ} (hχ : ∀ r, kerNorm r χ ≠ ⊤)
    {c : (ι → ℤ) → V} (hc : sobNorm (s + P.order - 1) c ≠ ⊤) :
    sobNorm s (P.apply (conv (scalarKer V χ) c) - conv (scalarKer W χ) (P.apply c)) ≠ ⊤ := by
  classical
  have hs : sobNorm (s - 1 + P.order) c ≠ ⊤ := by
    rwa [show s - 1 + (P.order : ℤ) = s + P.order - 1 by ring]
  have hW := fun r => kerNorm_scalarKer_ne_top (V := W) (hχ r)
  have htop : ∀ α ∈ P.top, degree α ≤ P.order := fun α hα => (P.degree_top α hα).le
  have hlow : ∀ α ∈ P.low, degree α ≤ P.order := fun α hα => (P.degree_low α hα).le
  have hA : ∀ α ∈ P.top, ∀ r,
      kerNorm r (Pi.single 0 (P.A α) : (ι → ℤ) → V →L[ℂ] W) ≠ ⊤ :=
    fun α _ r => kerNorm_single_zero_ne_top r _
  have h1 := sobNorm_op_ne_top (S := P.top) htop hA hs
  have h2 := sobNorm_op_ne_top htop P.rapid_e hs
  have h3 := sobNorm_op_ne_top hlow P.rapid_b hs
  rw [P.apply_eq, P.apply_eq, conv_add (hW _)
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (sobNorm_add_le _ _ _)) h3,
    conv_add (hW _) h1 h2, add_sub_add_comm, add_sub_add_comm]
  have bound : ∀ (S : Finset (ι → ℕ)) (k : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W),
      (∀ α ∈ S, degree α ≤ P.order) → (∀ α ∈ S, ∀ r, kerNorm r (k α) ≠ ⊤) →
      sobNorm s (op S k (conv (scalarKer V χ) c) - conv (scalarKer W χ) (op S k c)) ≠ ⊤ :=
    fun S k hS hk => ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.sum_ne_top.2 fun α hα => hk α hα _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hχ _))) hc)
      (sobNorm_op_cutoff_le s hχ hS hk hc)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨bound _ _ htop hA, bound _ _ htop P.rapid_e⟩)
    (sobNorm_add_le _ _ _), bound _ _ hlow P.rapid_b⟩) (sobNorm_add_le _ _ _)

/-- A nearly elliptic system is local. -/
theorem cutoff_apply [DecidableEq ι] {χ θ : (ι → ℤ) → ℂ} (h : Localises V χ θ)
    (hχ : ∀ r, kerNorm r χ ≠ ⊤) (hθ : ∀ r, kerNorm r θ ≠ ⊤) {s : ℤ} {c : (ι → ℤ) → V}
    (hc : sobNorm (s + P.order) c ≠ ⊤) :
    conv (scalarKer W χ) (P.apply (conv (scalarKer V θ) c)) =
      conv (scalarKer W χ) (P.apply c) := by
  have hV := fun r => kerNorm_scalarKer_ne_top (V := V) (hθ r)
  have hW := fun r => kerNorm_scalarKer_ne_top (V := W) (hχ r)
  have htop : ∀ α ∈ P.top, degree α ≤ P.order := fun α hα => (P.degree_top α hα).le
  have hlow : ∀ α ∈ P.low, degree α ≤ P.order := fun α hα => (P.degree_low α hα).le
  have hA : ∀ α ∈ P.top, ∀ r,
      kerNorm r (Pi.single 0 (P.A α) : (ι → ℤ) → V →L[ℂ] W) ≠ ⊤ :=
    fun α _ r => kerNorm_single_zero_ne_top r _
  have hc' : sobNorm (s + P.order) (conv (scalarKer V θ) c) ≠ ⊤ :=
    sobNorm_conv_ne_top (hV _) hc
  have split : ∀ x : (ι → ℤ) → V, sobNorm (s + P.order) x ≠ ⊤ →
      conv (scalarKer W χ) (P.apply x) =
        conv (scalarKer W χ) (op P.top (fun α => Pi.single 0 (P.A α)) x) +
          conv (scalarKer W χ) (op P.top P.e x) + conv (scalarKer W χ) (op P.low P.b x) :=
    fun x hx => by
      rw [P.apply_eq, conv_add (hW _) (ne_top_of_le_ne_top (ENNReal.add_ne_top.2
          ⟨sobNorm_op_ne_top htop hA hx, sobNorm_op_ne_top htop P.rapid_e hx⟩)
          (sobNorm_add_le _ _ _)) (sobNorm_op_ne_top hlow P.rapid_b hx),
        conv_add (hW _) (sobNorm_op_ne_top htop hA hx) (sobNorm_op_ne_top htop P.rapid_e hx)]
  rw [split _ hc', split _ hc, h.conv_op hχ hθ htop hA hc, h.conv_op hχ hθ htop P.rapid_e hc,
    h.conv_op hχ hθ hlow P.rapid_b hc]

/-- Interior regularity: one order is gained with every cut-off. -/
theorem interior_regularity [DecidableEq ι] (χ : ℕ → (ι → ℤ) → ℂ)
    (hχ : ∀ j r, kerNorm r (χ j) ≠ ⊤) (hloc : ∀ j, Localises V (χ (j + 1)) (χ j))
    {t k : ℤ} {c : (ι → ℤ) → V} (hc : sobNorm t c ≠ ⊤)
    (hPc : ∀ j, sobNorm k (conv (scalarKer W (χ (j + 1))) (P.apply c)) ≠ ⊤) :
    ∀ j : ℕ, sobNorm (min (k + P.order) (t + j)) (conv (scalarKer V (χ j)) c) ≠ ⊤ := by
  have hV := fun j r => kerNorm_scalarKer_ne_top (V := V) (hχ j r)
  intro j
  induction j with
  | zero =>
    exact ne_top_of_le_ne_top (sobNorm_conv_ne_top (hV 0 _) hc)
      (sobNorm_mono ((min_le_right _ _).trans (by simp)) _)
  | succ j ih =>
    set T : ℤ := min (k + P.order) (t + j) with hT
    set d := conv (scalarKer V (χ j)) c
    set s : ℤ := min k (T - P.order + 1)
    have hd : sobNorm (s + P.order - 1) d ≠ ⊤ :=
      ne_top_of_le_ne_top ih (sobNorm_mono (by omega) _)
    have hnext : conv (scalarKer V (χ (j + 1))) d = conv (scalarKer V (χ (j + 1))) c := by
      have := (hloc j).conv_deriv (hχ _) (hχ _) 0 hc
      have h0 : ∀ x : (ι → ℤ) → V, deriv 0 x = x := fun x =>
        funext fun n => by simp [deriv, monomial]
      simpa only [h0] using this
    have hloc' : conv (scalarKer W (χ (j + 1))) (P.apply d) =
        conv (scalarKer W (χ (j + 1))) (P.apply c) :=
      P.cutoff_apply (hloc j) (hχ _) (hχ _) (s := t - P.order) (by rwa [sub_add_cancel])
    have hcomm := P.sobNorm_cutoff_apply_ne_top s (hχ (j + 1)) hd
    rw [hnext, hloc'] at hcomm
    have hP : sobNorm s (P.apply (conv (scalarKer V (χ (j + 1))) c)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2
        ⟨hcomm, ne_top_of_le_ne_top (hPc j) (sobNorm_mono (min_le_left k (T - P.order + 1)) _)⟩) ?_
      refine le_of_eq_of_le ?_ (sobNorm_add_le s _ _)
      rw [sub_add_cancel]
    have hlow : sobNorm (s + P.order - 1) (conv (scalarKer V (χ (j + 1))) c) ≠ ⊤ := by
      rw [← hnext]
      exact sobNorm_conv_ne_top (hV _ _) hd
    exact ne_top_of_le_ne_top (P.sobNorm_ne_top s hlow hP)
      (sobNorm_mono (by push_cast; omega) _)

end NearlyElliptic

end EllipticTorus
