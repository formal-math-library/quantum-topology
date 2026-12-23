import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spaces with kernels and their integrals over finitely many points

Two compact spaces with continuous kernels, whose values tell the diagonal, are homeomorphic with
their kernels as soon as all integrals of functions of the kernels of finitely many points agree.
The spaces have finite measures that are positive on open sets, which need not correspond.

## Main definitions and results

* `BareCurves.Sheets.pointIntegral`: the integral of a function of finitely many points.
* `BareCurves.Sheets.exists_homeomorph_of_forall_pointIntegral_eq`: the homeomorphism.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace BareCurves.Sheets

/-- The integral of `F` over `n` points. -/
def pointIntegral {S : Type} [MeasurableSpace S] (μ : Measure S) :
    ∀ n : ℕ, ((Fin n → S) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | n + 1, F => pointIntegral μ n fun p => ∫ z, F (Fin.cons z p) ∂μ

section Kernels

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {m : ℕ} {k : S → S → Fin m → ℝ}
  {k' : S' → S' → Fin m → ℝ} (hk : Continuous fun x : S × S => k x.1 x.2)
  (hk' : Continuous fun x : S' × S' => k' x.1 x.2) {D : Set (Fin m → ℝ)}
  (h : ∀ p q, k p q ∈ D ↔ p = q) (h' : ∀ p q, k' p q ∈ D ↔ p = q)

include hk h in
/-- A map of a compact space to itself that keeps a kernel is onto. -/
theorem surjective_of_kernel_eq [CompactSpace S] {g : S → S} (hg : Continuous g)
    (hgk : ∀ p q, k (g p) (g q) = k p q) : Function.Surjective g := by
  intro x
  by_contra hx
  let C := (fun y => k (g y) x) '' univ
  have hC : IsClosed C := (isCompact_univ.image (hk.comp (hg.prodMk continuous_const))).isClosed
  have hCD (c) (hc : c ∈ C) : c ∉ D := by
    obtain ⟨y, -, rfl⟩ := hc
    exact fun hy => hx ⟨y, (h _ _).1 hy⟩
  have hit (i j : ℕ) : k (g^[i + j] x) (g^[j] x) = k (g^[i] x) x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', hgk, ih]
  have hmem {i j : ℕ} (hij : j < i) : k (g^[i] x) (g^[j] x) ∈ C := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [show j + l + 1 = (l + 1) + j by ring, hit, Function.iterate_succ_apply']
    exact ⟨_, mem_univ _, rfl⟩
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map fun i => g^[i] x)
    (by simp)
  have hy' : Tendsto (fun i => g^[i] x) (hyperfilter ℕ) (𝓝 y) := hy
  have h1 (j : ℕ) : k y (g^[j] x) ∈ C :=
    hC.mem_of_tendsto ((hk.tendsto (y, g^[j] x)).comp (hy'.prodMk_nhds tendsto_const_nhds))
      (((eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop).mono fun i hi => hmem hi)
  exact hCD _ (hC.mem_of_tendsto ((hk.tendsto (y, y)).comp (tendsto_const_nhds.prodMk_nhds hy'))
    (.of_forall h1)) ((h y y).2 rfl)

include hk hk' h h' in
/-- A map to a compact space that keeps kernels is continuous. -/
theorem continuous_of_kernel_eq [CompactSpace S'] {φ : S → S'}
    (hφ : ∀ p q, k' (φ p) (φ q) = k p q) : Continuous φ := by
  refine continuous_iff_ultrafilter.2 fun p G hG => ?_
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (G.map φ) (by simp)
  have hx' : Tendsto φ G (𝓝 x) := hx
  have h1 : k' x (φ p) = k p p := by
    refine tendsto_nhds_unique ((hk'.tendsto (x, φ p)).comp (hx'.prodMk_nhds tendsto_const_nhds)) ?_
    exact ((hk.tendsto (p, p)).comp ((tendsto_id.mono_left hG).prodMk_nhds
      tendsto_const_nhds)).congr fun q => (hφ q p).symm
  rwa [(h' x (φ p)).1 (h1 ▸ (h p p).2 rfl)] at hx'

end Kernels

section Maps

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A continuous function that is not negative and positive somewhere has a positive integral. -/
theorem pointIntegral_pos {n : ℕ} {F : (Fin n → S) → ℝ} (hF : Continuous F) (hF0 : ∀ p, 0 ≤ F p)
    {p : Fin n → S} (hp : 0 < F p) : 0 < pointIntegral μ n F := by
  induction n with
  | zero => exact hp.trans_eq (congrArg F (Subsingleton.elim _ _))
  | succ n ih =>
    have hc : Continuous fun x : (Fin n → S) × S => F (Fin.cons x.2 x.1) := hF.comp (by fun_prop)
    refine ih (p := Fin.tail p) ?_ (fun p => integral_nonneg fun z => hF0 _) ?_
    · simpa using continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun p z => F (Fin.cons z p)) hc isCompact_univ
    · have h1 : Continuous fun z => F (Fin.cons z (Fin.tail p)) := by fun_prop
      refine h1.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
        (fun z => hF0 _) (x := p 0) ?_
      rw [Fin.cons_self_tail]
      exact hp.ne'

variable {S' : Type} [MeasurableSpace S'] {μ' : Measure S'} {m : ℕ} {k : S → S → Fin m → ℝ}
  {k' : S' → S' → Fin m → ℝ} (hk : Continuous fun x : S × S => k x.1 x.2)
  (hI : ∀ (n : ℕ) (Φ : (Fin n → Fin n → Fin m → ℝ) → ℝ), Continuous Φ →
    pointIntegral μ n (fun p => Φ fun i j => k (p i) (p j)) =
      pointIntegral μ' n fun p => Φ fun i j => k' (p i) (p j))

include hk hI

/-- Finitely many points have almost a copy in a space with the same integrals. -/
theorem exists_forall_dist_lt {n : ℕ} (p : Fin n → S) {η : ℝ} (hη : 0 < η) :
    ∃ p' : Fin n → S', ∀ i j, dist (k' (p' i) (p' j)) (k (p i) (p j)) < η := by
  by_contra! hp
  let Φ (z : Fin n → Fin n → Fin m → ℝ) := max 0 (η - dist z fun i j => k (p i) (p j))
  have hΦ : Continuous Φ := by fun_prop
  have h1 (p' : Fin n → S') : Φ (fun i j => k' (p' i) (p' j)) = 0 := by
    obtain ⟨i, j, hij⟩ := hp p'
    refine max_eq_left (sub_nonpos.2 (hij.trans ?_))
    exact (dist_le_pi_dist _ (fun j => k (p i) (p j)) j).trans
      (dist_le_pi_dist (fun i j => k' (p' i) (p' j)) (fun i j => k (p i) (p j)) i)
  have h2 : Continuous fun q : Fin n → S => Φ fun i j => k (q i) (q j) :=
    hΦ.comp (continuous_pi fun i => continuous_pi fun j =>
      hk.comp (f := fun q : Fin n → S => (q i, q j)) (by fun_prop))
  have h3 (n : ℕ) : pointIntegral μ' n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [pointIntegral] using ih
  refine (pointIntegral_pos (μ := μ) h2 (fun q => le_max_left _ _) (p := p) ?_).ne' ?_
  · simpa [Φ] using hη
  · rw [hI n Φ hΦ]
    simp only [h1, h3]

variable [TopologicalSpace S'] [CompactSpace S'] (hk' : Continuous fun x : S' × S' => k' x.1 x.2)

include hk'

/-- A space is mapped to a compact space with the same integrals. -/
theorem exists_forall_kernel_eq : ∃ φ : S → S', ∀ p q, k' (φ p) (φ q) = k p q := by
  classical
  have hS' (p : S) : Nonempty S' :=
    let ⟨p', _⟩ := exists_forall_dist_lt (k' := k') hk hI (fun _ : Fin 1 => p) one_pos
    ⟨p' 0⟩
  let K (T : Finset S × ℕ) : Set (S → S') :=
    {φ | ∀ p ∈ T.1, ∀ q ∈ T.1, dist (k' (φ p) (φ q)) (k p q) ≤ 1 / (T.2 + 1)}
  have hK (T) : IsClosed (K T) := by
    simp only [K, ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun q =>
      isClosed_iInter fun _ => isClosed_le ((hk'.comp (f := fun φ : S → S' => (φ p, φ q))
        (by fun_prop)).dist continuous_const) continuous_const
  have hne (T) : (K T).Nonempty := by
    obtain ⟨p', hp'⟩ := exists_forall_dist_lt (k' := k') hk hI (fun i => (T.1.equivFin.symm i : S))
      (show (0 : ℝ) < 1 / (T.2 + 1) by positivity)
    refine ⟨fun x => if hx : x ∈ T.1 then p' (T.1.equivFin ⟨x, hx⟩) else (hS' x).some,
      fun p hp q hq => ?_⟩
    have := hp' (T.1.equivFin ⟨p, hp⟩) (T.1.equivFin ⟨q, hq⟩)
    simp only [Equiv.symm_apply_apply] at this
    simpa only [hp, hq, dif_pos] using this.le
  have hdir : Directed (· ⊇ ·) K := fun T T' => by
    refine ⟨(T.1 ∪ T'.1, max T.2 T'.2), fun φ hφ p hp q hq => ?_, fun φ hφ p hp q hq => ?_⟩
    · refine (hφ p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq)).trans ?_
      gcongr
      exact le_max_left _ _
    · refine (hφ p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq)).trans ?_
      gcongr
      exact le_max_right _ _
  obtain ⟨φ, hφ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hdir hne
    (fun T => (hK T).isCompact) hK
  refine ⟨φ, fun p q => dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  rw [zero_add]
  exact (mem_iInter.1 hφ ({p, q}, n) p (by simp) q (by simp)).trans hn.le

end Maps

/-- **Compact spaces with kernels** that take values in a set `D` on the diagonal only are
homeomorphic, with their kernels, if all integrals of functions of the kernels of finitely many
points agree. -/
theorem exists_homeomorph_of_forall_pointIntegral_eq {S S' : Type} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace S'] [CompactSpace S'] [T2Space S'] [SecondCountableTopology S']
    [MeasurableSpace S'] [BorelSpace S'] {μ : Measure S} {μ' : Measure S'} [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] [μ.IsOpenPosMeasure] [μ'.IsOpenPosMeasure] {m : ℕ}
    {k : S → S → Fin m → ℝ} {k' : S' → S' → Fin m → ℝ} (hk : Continuous fun x : S × S => k x.1 x.2)
    (hk' : Continuous fun x : S' × S' => k' x.1 x.2) {D : Set (Fin m → ℝ)}
    (h : ∀ p q, k p q ∈ D ↔ p = q) (h' : ∀ p q, k' p q ∈ D ↔ p = q)
    (hI : ∀ (n : ℕ) (Φ : (Fin n → Fin n → Fin m → ℝ) → ℝ), Continuous Φ →
      pointIntegral μ n (fun p => Φ fun i j => k (p i) (p j)) =
        pointIntegral μ' n fun p => Φ fun i j => k' (p i) (p j)) :
    ∃ φ : S ≃ₜ S', ∀ p q, k' (φ p) (φ q) = k p q := by
  obtain ⟨φ, hφ⟩ := exists_forall_kernel_eq hk hI hk'
  obtain ⟨ψ, hψ⟩ := exists_forall_kernel_eq hk' (fun n Φ hΦ => (hI n Φ hΦ).symm) hk
  have hφ' := continuous_of_kernel_eq hk hk' h h' hφ
  have hφψ := surjective_of_kernel_eq hk' h' (hφ'.comp (continuous_of_kernel_eq hk' hk h' h hψ))
    fun p q => (hφ _ _).trans (hψ p q)
  have hb : Function.Bijective φ :=
    ⟨fun p q hpq => (h p q).1 (hφ p q ▸ (h' _ _).2 hpq), hφψ.of_comp⟩
  exact ⟨hφ'.homeoOfEquivCompactToT2 (f := .ofBijective φ hb), hφ⟩

end BareCurves.Sheets
