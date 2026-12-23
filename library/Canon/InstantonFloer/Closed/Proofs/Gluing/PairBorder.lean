/-
Glued framings keep their sign along glued pairs of trajectories with a moving end.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.GradientMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.RigidSignFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedNear
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PairSign
import Canon.Lemmas.FloerAnalysis.Orientation.TransportAppend

/-!
# The sign of a glued border along a glued pair

A family of paths near two pieces ends at transforms of the late end of the second piece, near
that end.  Continued by short paths back to this end it joins paths near the same pieces with
fixed ends, on segments of which the glued border of the pieces frames.  So the border has along
the family the sign it has along the spliced path, as short paths in an orbit count `1`.

## Main results

* `FarTopology.InstantonClosed.IsNearPieces.continued`: continued families stay near.
* `FarTopology.InstantonClosed.exists_continued_end`: the continuation back to the fixed end.
* `FarTopology.InstantonClosed.eventually_isPathSign_gluedPair_moved`: the sign along the family.
* `FarTopology.InstantonClosed.eventually_isSwitchable_gluedPair_moved`: its switch squares.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A border without unknowns and equations adds nothing in front. -/
theorem append_of_level_zero {x : Border (PairPath M) (PairPath M)} (hm : x.m = 0)
    (hn : x.n = 0) (y : Border (PairPath M) (PairPath M)) : x.append y = y := by
  obtain ⟨m, n, ψ, Q, N⟩ := x
  obtain ⟨m', n', ψ', Q', N'⟩ := y
  change m = 0 at hm
  change n = 0 at hn
  subst hm hn
  have key : ∀ (k l : ℕ) (hk : k = m') (hl : l = n'),
      (⟨k, l, ψ' ∘ Fin.cast hk, fun u => Q' u ∘ Fin.cast hl,
        N'.submatrix (Fin.cast hl) (Fin.cast hk)⟩ : Border (PairPath M) (PairPath M)) =
        ⟨m', n', ψ', Q', N'⟩ := by
    intro k l hk hl
    subst hk hl
    rfl
  refine Eq.trans ?_ (key (0 + m') (0 + n') (Nat.zero_add m') (Nat.zero_add n'))
  simp only [Border.append]
  have hc : ∀ {k : ℕ} (j : Fin k), Fin.cast (Nat.zero_add k) (Fin.natAdd 0 j) = j := fun j =>
    Fin.ext (Nat.zero_add _)
  congr 3
  · refine funext fun j => Fin.addCases (fun j => j.elim0) (fun j => ?_) j
    rw [Fin.append_right, Function.comp_apply, hc]
  · refine Prod.ext (funext fun u => funext fun i =>
      Fin.addCases (fun i => i.elim0) (fun i => ?_) i) (Matrix.ext fun i j =>
      Fin.addCases (fun i => i.elim0) (fun i => ?_) i)
    · show Fin.append (Q u) (Q' u) (Fin.natAdd 0 i) = Q' u (Fin.cast _ (Fin.natAdd 0 i))
      exact (Fin.append_right (Q u) (Q' u) i).trans (congrArg (Q' u) (hc i).symm)
    · refine Fin.addCases (fun j => j.elim0) (fun j => ?_) j
      simp only [Matrix.of_apply, Fin.addCases_right, Matrix.submatrix_apply, hc]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Glued borders moved in time. -/
theorem transport_gluedBorder (x y : Border (PairPath M) (PairPath M)) (p : ℝ × ℝ) (c : ℝ) :
    (gluedBorder x y p).transport (shift c) (shift (-c)) =
      gluedBorder x y (c + p.1, c + p.2) := by
  simp only [gluedBorder, FloerAnalysis.Orientation.transport_append, transport_shift_shift]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Convex combinations of connections stay, in an order, as near a third one as they are. -/
theorem norm_embed_formField_mix_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {u v w : Form M}
    (hu : IsConnection u) (hv : IsConnection v) (hw : IsConnection w)
    (h : IsConnection ((1 - σ) • u + σ • v)) (n : ℕ) {ε : ℝ}
    (hu' : ‖(trivialScale e).embed n (formField e u hu) -
      (trivialScale e).embed n (formField e w hw)‖ ≤ ε)
    (hv' : σ ≠ 0 → ‖(trivialScale e).embed n (formField e v hv) -
      (trivialScale e).embed n (formField e w hw)‖ ≤ ε) :
    ‖(trivialScale e).embed n (formField e ((1 - σ) • u + σ • v) h) -
      (trivialScale e).embed n (formField e w hw)‖ ≤ ε := by
  rw [formField_add (hu.smul _) (hv.smul _), formField_smul hu, formField_smul hv, map_add,
    map_smul, map_smul]
  rcases eq_or_ne σ 0 with rfl | h0
  · simpa using hu'
  have := (convex_closedBall ((trivialScale e).embed n (formField e w hw)) ε)
    (mem_closedBall_iff_norm.2 hu') (mem_closedBall_iff_norm.2 (hv' h0)) (sub_nonneg.2 hσ.2)
    hσ.1 (sub_add_cancel 1 σ)
  exact mem_closedBall_iff_norm.1 this

variable {X : Type*} {l : Filter X} {a b : X → ℝ} {α η γ : Form M} {A B : ℝ → Form M}
  {p : X → ℝ → Form M}

/-- Paths near two pieces, reparametrised and moved in time. -/
theorem IsNearPieces.comp_sub {Y : Type*} {l' : Filter Y} (h : IsNearPieces e l a b A B p)
    {φ : Y → X} (hφ : Tendsto φ l' l) (m : Y → ℝ) :
    IsNearPieces e l' (fun y => a (φ y) + m y) (fun y => b (φ y) + m y) A B
      fun y t => p (φ y) (t - m y) := by
  intro n ρ ε hε
  refine (hφ.eventually (h n ρ ε hε)).mono fun y hy =>
    ⟨fun t ht hp hA => ?_, fun t ht hp hB => ?_⟩
  · revert hA
    rw [show t - (a (φ y) + m y) = t - m y - a (φ y) by ring]
    exact fun hA => hy.1 _ (by linarith) hp hA
  · revert hB
    rw [show t - (b (φ y) + m y) = t - m y - b (φ y) by ring]
    exact fun hB => hy.2 _ (by linarith) hp hB

/-- Segments between paths near two pieces are near them. -/
theorem IsNearPieces.segment {p' : X → ℝ → Form M} (h : IsNearPieces e l a b A B p)
    (h' : IsNearPieces e l a b A B p') (hc : ∀ᶠ x in l, ∀ t, IsConnection (p x t))
    (hc' : ∀ᶠ x in l, ∀ t, IsConnection (p' x t)) {σ : X → ℝ}
    (hσ : ∀ x, σ x ∈ Icc (0 : ℝ) 1) :
    IsNearPieces e l a b A B fun x t => (1 - σ x) • p x t + σ x • p' x t := by
  intro n ρ ε hε
  filter_upwards [h n ρ ε hε, h' n ρ ε hε, hc, hc'] with x hx hx' hx₁ hx₂
  exact ⟨fun t ht hp hA => norm_embed_formField_mix_le (hσ x) (hx₁ t) (hx₂ t) hA hp n
      (hx.1 t ht (hx₁ t) hA) fun _ => hx'.1 t ht (hx₂ t) hA,
    fun t ht hp hB => norm_embed_formField_mix_le (hσ x) (hx₁ t) (hx₂ t) hB hp n
      (hx.2 t ht (hx₁ t) hB) fun _ => hx'.2 t ht (hx₂ t) hB⟩

/-- **Families continued far out back to the limit of their ends** stay near the pieces. -/
theorem IsNearPieces.continued {E : ℝ → ℝ → Form M} {q : ℝ → Form M}
    {a b S : ℝ → ℝ} (hnear : IsNearPieces e atTop a b A B E) (hαc : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ) (hB : IsEndPath e η γ B)
    (hq : ∀ᶠ T in atTop, IsConnection (q T) ∧ IsEndPath e α (q T) (E T))
    (hSge : ∀ T, |a T| + |b T| + |T| ≤ S T) :
    IsNearPieces e atTop a b A B fun T t => preglue (q T) (E T)
      (fun r => preglue γ (fun _ => q T) (fun _ => γ) 0 r) (S T) (t - S T) := by
  intro n ρ' ε hε
  obtain ⟨C, θ, hθ, -, hlate, -⟩ :=
    exists_bound_connectionEmbed isConnection_trivial hB hη hγ n
  simp only [connectionEmbed_trivial] at hlate
  have hexp : ∀ {θ : ℝ}, 0 < θ → ∀ C : ℝ,
      Tendsto (fun t => C * Real.exp (-θ * t)) atTop (𝓝 0) := fun {θ} hθ C => by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hθ))).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and
    ((hexp hθ C).eventually (eventually_le_nhds (half_pos hε))))
  filter_upwards [hnear n ρ' (ε / 2) (half_pos hε), hq,
    eventually_ge_atTop (|ρ'| + |N| + 2)] with T hT ⟨hqc, hE⟩ hTl
  have hTabs := le_abs_self T
  have hmix : ∀ t, preglue (q T) (E T) (fun r => preglue γ (fun _ => q T) (fun _ => γ) 0 r) (S T)
        (t - S T) =
      (1 - (1 - spliceCutOff (t - S T))) • E T t +
        (1 - spliceCutOff (t - S T)) • preglue γ (fun _ => q T) (fun _ => γ) 0
          (t - S T - S T) := fun t => funext fun i => funext fun y => by
    simp only [preglue_eq_mix, Pi.add_apply, Pi.smul_apply, sub_sub_cancel]
    rw [show t - S T + S T = t by ring]
  refine ⟨fun t ht hp hAc => ?_, fun t ht hp hBc => ?_⟩
  · have ht' : t - S T ≤ -1 := by
      linarith [hSge T, le_abs_self (a T), le_abs_self (b T), le_abs_self ρ', abs_nonneg N,
        abs_nonneg (a T), abs_nonneg (b T)]
    have hEq : preglue (q T) (E T) (fun r => preglue γ (fun _ => q T) (fun _ => γ) 0 r) (S T)
        (t - S T) = E T t := by
      simp only [preglue_of_le (q T) (E T) _ (S T) ht', sub_add_cancel]
    rw [formField_congr hEq hp (hE.1 t)]
    exact (hT.1 t ht (hE.1 t) hAc).trans (half_le_self hε.le)
  · -- the limits of the family and of the second piece
    have hq' : ‖(trivialScale e).embed n (formField e (q T) hqc) -
        (trivialScale e).embed n (formField e γ hγ)‖ ≤ ε / 2 := by
      obtain ⟨C', θ', hθ', -, hl, -⟩ :=
        exists_bound_connectionEmbed isConnection_trivial hE hαc hqc n
      simp only [connectionEmbed_trivial] at hl
      refine le_of_forall_pos_le_add fun r hr => ?_
      obtain ⟨s, h₁, h₂, h₃, h₄⟩ :=
        (((hexp hθ' C').eventually (eventually_le_nhds (half_pos hr))).and
          (((tendsto_atTop_add_const_right atTop (-b T) tendsto_id).eventually
            ((hexp hθ C).eventually (eventually_le_nhds (half_pos hr)))).and
            ((eventually_ge_atTop (max 0 (b T))).and
              (eventually_ge_atTop ((a T + b T) / 2 - ρ'))))).exists
      simp only [id_eq, ← sub_eq_add_neg] at h₂
      have g₁ := hT.2 s h₄ (hE.1 s) (hB.1 _)
      have g₂ := hl s ((le_max_left _ _).trans h₃)
      have g₃ := hlate (s - b T) (by linarith [le_max_right 0 (b T)])
      rw [norm_sub_rev] at g₂
      have g₄ := norm_sub_le_norm_sub_add_norm_sub
        ((trivialScale e).embed n (formField e (q T) hqc))
        ((trivialScale e).embed n (formField e (E T s) (hE.1 s)))
        ((trivialScale e).embed n (formField e γ hγ))
      have g₅ := norm_sub_le_norm_sub_add_norm_sub
        ((trivialScale e).embed n (formField e (E T s) (hE.1 s)))
        ((trivialScale e).embed n (formField e (B (s - b T)) (hB.1 _)))
        ((trivialScale e).embed n (formField e γ hγ))
      linarith
    have hc := isEndPath_splice_const (e := e) hqc hγ
    rw [formField_congr (hmix t) hp (hmix t ▸ hp)]
    refine norm_embed_formField_mix_le ⟨sub_nonneg.2 (spliceCutOff_mem _).2,
      sub_le_self _ (spliceCutOff_mem _).1⟩ (hE.1 t) (hc.1 _) hBc _ n
      ((hT.2 t ht (hE.1 t) hBc).trans (half_le_self hε.le)) fun hne => ?_
    have hts : -1 < t - S T := not_le.1 fun h => hne (by rw [spliceCutOff_of_le h, sub_self])
    have hγB : ‖(trivialScale e).embed n (formField e γ hγ) -
        (trivialScale e).embed n (formField e (B (t - b T)) hBc)‖ ≤ ε / 2 := by
      have hN' : N ≤ t - b T := by
        linarith [hSge T, le_abs_self (b T), abs_nonneg (a T), abs_nonneg ρ', le_abs_self N]
      obtain ⟨h0, hb⟩ := hN _ hN'
      rw [norm_sub_rev]
      exact (hlate _ h0).trans hb
    set s := t - S T - S T
    have heq : preglue γ (fun _ => q T) (fun _ => γ) 0 s =
        (1 - spliceCutOff s) • γ + spliceCutOff s • q T := funext fun i => funext fun y => by
      simp only [preglue_eq_mix, Pi.add_apply, Pi.smul_apply, add_comm]
    rw [formField_congr heq (hc.1 s) (heq ▸ hc.1 s)]
    refine norm_embed_formField_mix_le (spliceCutOff_mem s) hγ hqc hBc _ n
      (hγB.trans (half_le_self hε.le)) fun _ => ?_
    exact (norm_sub_le_norm_sub_add_norm_sub _
      ((trivialScale e).embed n (formField e γ hγ)) _).trans
        ((add_le_add hq' hγB).trans_eq (add_halves ε))

variable {P : PerturbationFamily e} {π : P.Element} (hS : HasSwitchTheory P π)
  (d : OrientationData P π) {fα : Border (PairPath M) (PairPath M)}
  (hα : IsEndFraming P π α fα) (hγ : γ ∈ criticalSet P π) (hγi : IsIrreducible e γ)
  {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  (hzero : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ C, IsEndPath e p q C →
    (∀ t i x, ‖C t i x - γ i x‖ ≤ ε₀) →
      ∃ c, c.m = 0 ∧ c.n = 0 ∧ IsPathFraming e (fun t => hessian P π (C t)) c)

include hS hα hγ hγi hε₀ hzero in
omit [T2Space M] in
/-- **The continuation back to the fixed end.**  Near `γ`, a path from `α` to a transform `q` of
`γ` continued far out by the short path back to `γ` keeps the sign of each of its framings. -/
theorem exists_continued_end :
    ∃ δ > 0, ∀ (k : M → ℍ[ℝ]) (C : ℝ → Form M) (x : Border (PairPath M) (PairPath M)),
      k ∈ gaugeGroup M → (∀ i y, ‖gaugeTransform e k γ i y - γ i y‖ ≤ δ) →
      IsEndPath e α (gaugeTransform e k γ) C → IsPathFraming e (fun t => hessian P π (C t)) x →
      ∀ᶠ S in atTop, ∀ σ,
        IsPathSign e (fun t => hessian P π (C t)) x fα (pointFraming d (gaugeTransform e k γ)) σ →
        IsPathSign e (fun t => hessian P π (preglue (gaugeTransform e k γ) C
            (fun r => preglue γ (fun _ => gaugeTransform e k γ) (fun _ => γ) 0 r) S (t - S)))
          x fα (pointFraming d γ) σ := by
  obtain ⟨δ₀, hδ₀, hroot⟩ := exists_radius_gauge_root hγ.1 hγi hε₀
  refine ⟨min δ₀ ε₀, lt_min hδ₀ hε₀, fun k C x hk hqn hC hx => ?_⟩
  set q := gaugeTransform e k γ
  have hq : q ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hk hγ
  have hfq := isEndFraming_pointFraming d hq (isIrreducible_gaugeTransform hγi hk)
  have hf₀ := isEndFraming_pointFraming d hγ hγi
  have hqε : ∀ i y, ‖q i y - γ i y‖ ≤ ε₀ := fun i y => (hqn i y).trans (min_le_right _ _)
  obtain ⟨h, hh, hhk, hh₁⟩ := hroot k hk fun i y => (hqn i y).trans (min_le_left _ _)
  set c : ℝ → Form M := fun r => preglue γ (fun _ => q) (fun _ => γ) 0 r with hcd
  have hc : IsEndPath e q γ c := isEndPath_splice_const hq.1 hγ.1
  have hcn : ∀ t i y, ‖c t i y - γ i y‖ ≤ ε₀ := fun t i y => by
    rw [hcd]
    dsimp only
    rw [preglue_eq_mix]
    exact norm_mix_sub_le (spliceCutOff_mem t) (fun _ => hqε i y) fun _ => by
      simpa using hε₀.le
  obtain ⟨bc, hbcm, hbcn, hbc⟩ := hzero _ hq _ hγ c hc hcn
  obtain ⟨tc, -, htc⟩ := (hS.switchable _ _ _ _ _ hfq hf₀ hc).exists_isPathSign hbc
  obtain rfl : tc = 1 := isPathSign_eq_one_of_orbit hS d hγ hγi hzero hε₀.le hh hh₁
    (fun i y => by rw [hhk]; exact hqε i y) (c := c) (by rw [hhk]; exact hc) hcn hbcm hbcn hbc
    (by rw [hhk]; exact htc)
  have hsw := hS.switchable _ _ _ _ _ hα hfq hC
  obtain ⟨σ₀, hσ₀u, hσ₀⟩ := hsw.exists_isPathSign hx
  filter_upwards [(hS.spliced α q γ C c _ _ _ hα hfq hf₀ hC hc).eventually_isPathSign hx hbc hσ₀
    htc hσ₀u isUnit_one] with S hS' σ hσ
  obtain rfl := hsw.isPathSign_unique hx hσ₀ hσ
  have key := hS'.2.translate S
  rw [transport_gluedBorder, mul_one] at key
  simp only [id_eq, add_neg_cancel, gluedBorder, transport_shift_zero] at key
  rwa [append_of_level_zero (by obtain ⟨m, n, ψ, Q, N⟩ := bc; exact hbcm)
    (by obtain ⟨m, n, ψ, Q, N⟩ := bc; exact hbcn)] at key

variable [ConnectedSpace M] {E : ℝ → ℝ → Form M} {q : ℝ → Form M} {a b : ℝ → ℝ}
  (hab : Tendsto (fun T => b T - a T) atTop atTop) (hη : IsConnection η)
  (hA : IsEndPath e α η A) (hB : IsEndPath e η γ B)
  (hq : ∀ᶠ T in atTop, ∃ k ∈ gaugeGroup M, q T = gaugeTransform e k γ ∧
    IsEndPath e α (q T) (E T))
include hα hγ hγi hS hq

omit [ConnectedSpace M] [T2Space M] in
/-- The switch squares along the family. -/
theorem eventually_isSwitchable_gluedPair_moved :
    ∀ᶠ T in atTop, IsSwitchable e (fun t => hessian P π (E T t)) fα (pointFraming d (q T)) := by
  filter_upwards [hq] with T ⟨k, hk, hqk, hE⟩
  exact hS.switchable _ _ _ _ _ hα (hqk ▸ isEndFraming_pointFraming d
    (gaugeTransform_mem_criticalSet P π hk hγ) (isIrreducible_gaugeTransform hγi hk)) hE

include hε₀ hzero hab hη hA hB

omit [ConnectedSpace M] in
/-- **The sign of the glued border along a glued pair with moving end.**  The family `E` is near
the two pieces at `a T` and `b T`, its ends `q T` tend to the transform `γ` of which they are
transforms, and the glued border of framings of the pieces frames along `E` and along every family
with fixed ends near them.  Then it has along `E` the sign it has along the spliced paths. -/
theorem eventually_isPathSign_gluedPair_moved (hnear : IsNearPieces e atTop a b A B E)
    (hqn : ∀ ε > 0, ∀ᶠ T in atTop, ∀ i x, ‖q T i x - γ i x‖ ≤ ε)
    {x₁ x₂ : Border (PairPath M) (PairPath M)}
    (hEx : ∀ᶠ T in atTop,
      IsPathFraming e (fun t => hessian P π (E T t)) (gluedBorder x₂ x₁ (b T, a T)))
    (hframe : ∀ p : ℝ → ℝ → Form M, (∀ᶠ T in atTop, IsEndPath e α γ (p T)) →
      IsNearPieces e atTop a b A B p →
        ∀ᶠ T in atTop, IsPathFraming e (fun t => hessian P π (p T t))
          (gluedBorder x₂ x₁ (b T, a T)))
    {ρ : ℤ} (hkey : ∀ᶠ T : ℝ in atTop,
      IsPathFraming e (fun t => hessian P π (preglue η A B T t)) (gluedBorder x₂ x₁ (T, -T)) ∧
      IsPathSign e (fun t => hessian P π (preglue η A B T t))
        (gluedBorder x₂ x₁ (T, -T)) fα (pointFraming d γ) ρ) :
    ∀ᶠ T : ℝ in atTop,
      IsPathFraming e (fun t => hessian P π (E T t)) (gluedBorder x₂ x₁ (b T, a T)) ∧
      IsPathSign e (fun t => hessian P π (E T t)) (gluedBorder x₂ x₁ (b T, a T)) fα
        (pointFraming d (q T)) ρ := by
  set x : ℝ → Border (PairPath M) (PairPath M) := fun T => gluedBorder x₂ x₁ (b T, a T)
  have hαc : IsConnection α := hα.1.1
  have hf₀ := isEndFraming_pointFraming d hγ hγi
  obtain ⟨δ, hδ, hcont⟩ := exists_continued_end hS d hα hγ hγi hε₀ hzero
  have hgood : ∀ᶠ T in atTop, ∀ᶠ S : ℝ in atTop, ∀ σ,
      IsPathSign e (fun t => hessian P π (E T t)) (x T) fα (pointFraming d (q T)) σ →
      IsPathSign e (fun t => hessian P π (preglue (q T) (E T)
          (fun r => preglue γ (fun _ => q T) (fun _ => γ) 0 r) S (t - S)))
        (x T) fα (pointFraming d γ) σ := by
    filter_upwards [hq, hqn δ hδ, hEx] with T ⟨k, hk, hqk, hE⟩ hn hx
    rw [hqk] at hn hE ⊢
    exact hcont k (E T) _ hk hn hE hx
  -- continue far enough
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hgood
  have hS₀ : ∀ T, ∃ S, |a T| + |b T| + |T| ≤ S ∧ (T₁ ≤ T → ∀ σ,
      IsPathSign e (fun t => hessian P π (E T t)) (x T) fα (pointFraming d (q T)) σ →
      IsPathSign e (fun t => hessian P π (preglue (q T) (E T)
          (fun r => preglue γ (fun _ => q T) (fun _ => γ) 0 r) S (t - S)))
        (x T) fα (pointFraming d γ) σ) := fun T => by
    by_cases hT : T₁ ≤ T
    · obtain ⟨S, h₁, h₂⟩ := ((eventually_ge_atTop (|a T| + |b T| + |T|)).and (hT₁ T hT)).exists
      exact ⟨S, h₁, fun _ => h₂⟩
    · exact ⟨_, le_rfl, fun h => absurd h hT⟩
  choose S hSge hScont using hS₀
  set W : ℝ → ℝ → Form M := fun T t => preglue (q T) (E T)
    (fun r => preglue γ (fun _ => q T) (fun _ => γ) 0 r) (S T) (t - S T) with hWd
  have hWe : ∀ᶠ T in atTop, IsEndPath e α γ (W T) := by
    filter_upwards [hq] with T ⟨k, hk, hqk, hE⟩
    have hqc : IsConnection (q T) := hqk ▸ (gaugeTransform_mem_criticalSet P π hk hγ).1
    have hc := isEndPath_splice_const (e := e) hqc hγ.1
    simpa [hWd, sub_eq_add_neg] using (isEndPath_preglue hαc hγ.1 hqc hE.1 hE.2.1 hc.1 hc.2.1
      hE.2.2.1 hc.2.2.2 (S T)).comp_add_time hαc hγ.1 (-S T)
  have hWn : IsNearPieces e atTop a b A B W :=
    hnear.continued hαc hη hγ.1 hB (hq.mono fun T ⟨k, hk, hqk, hE⟩ =>
      ⟨hqk ▸ (gaugeTransform_mem_criticalSet P π hk hγ).1, hE⟩) hSge
  -- the spliced paths
  set G : ℝ → ℝ → Form M := fun T t =>
    preglue η A B ((b T - a T) / 2) (t - (a T + b T) / 2) with hGd
  have hGe : ∀ T, IsEndPath e α γ (G T) := fun T => by
    simpa [hGd, sub_eq_add_neg] using (isEndPath_preglue hαc hγ.1 hη hA.1 hA.2.1 hB.1 hB.2.1
      hA.2.2.1 hB.2.2.2 ((b T - a T) / 2)).comp_add_time hαc hγ.1 (-((a T + b T) / 2))
  have hhalf : Tendsto (fun T => (b T - a T) / 2) atTop atTop := hab.atTop_div_const two_pos
  have hGn : IsNearPieces e atTop a b A B G := by
    have h := (isNearPieces_preglue hA hB hαc hη hγ.1 0).comp_sub hhalf
      fun T => (a T + b T) / 2
    convert h using 1
    · funext T; ring
    · funext T; ring
    · funext T t; simp [hGd]
  have hG : ∀ᶠ T in atTop, IsPathFraming e (fun t => hessian P π (G T t)) (x T) ∧
      IsPathSign e (fun t => hessian P π (G T t)) (x T) fα (pointFraming d γ) ρ := by
    filter_upwards [hhalf.eventually hkey, hframe G (.of_forall hGe) hGn]
      with T hk hf
    refine ⟨hf, ?_⟩
    have h := hk.2.translate ((a T + b T) / 2)
    rwa [transport_gluedBorder,
      show ((a T + b T) / 2 + (b T - a T) / 2, (a T + b T) / 2 + -((b T - a T) / 2)) =
        (b T, a T) from Prod.ext (by ring) (by ring)] at h
  -- the segments
  have hseg : ∀ᶠ T in atTop, ∀ σ ∈ Icc (0 : ℝ) 1,
      IsPathFraming e (fun t => hessian P π ((1 - σ) • G T t + σ • W T t)) (x T) := by
    classical
    let σ' : ℝ → ℝ := fun T =>
      if h : ∃ σ ∈ Icc (0 : ℝ) 1,
          ¬IsPathFraming e (fun t => hessian P π ((1 - σ) • G T t + σ • W T t)) (x T)
        then h.choose else 0
    have hσ' : ∀ T, σ' T ∈ Icc (0 : ℝ) 1 := fun T => by
      simp only [σ']
      split_ifs with h
      exacts [h.choose_spec.1, ⟨le_rfl, zero_le_one⟩]
    have hp := hframe (fun T t => (1 - σ' T) • G T t + σ' T • W T t)
      (hWe.mono fun T hW => (hGe T).segment hW hαc hγ.1 _)
      (hGn.segment hWn (.of_forall fun T => (hGe T).1) (hWe.mono fun T hW => hW.1) hσ')
    refine hp.mono fun T hT σ hσ => ?_
    by_contra hne
    have h : ∃ σ ∈ Icc (0 : ℝ) 1,
        ¬IsPathFraming e (fun t => hessian P π ((1 - σ) • G T t + σ • W T t)) (x T) :=
      ⟨σ, hσ, hne⟩
    exact h.choose_spec.2 (by simpa only [σ', dif_pos h] using hT)
  filter_upwards [hq, hEx, hWe, hG, hseg, eventually_ge_atTop T₁,
    eventually_isSwitchable_gluedPair_moved hS d hα hγ hγi hq] with
      T ⟨k, hk, hqk, hE⟩ hxE hW hG hseg hT hswE
  obtain ⟨σ₀, -, hσ₀⟩ := hswE.exists_isPathSign hxE
  have hfam := hS.family α γ (G T) (W T) _ _ hα hf₀ (hGe T) hW
  have h1 := hfam.isPathSign_right (bA := x T) hseg (s := ρ) (by simpa using hG.2)
  have hxW : IsPathFraming e (fun t => hessian P π (W T t)) (x T) := by
    simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  obtain rfl := (hS.switchable _ _ _ _ _ hα hf₀ hW).isPathSign_unique hxW (by simpa using h1)
    (hScont T hT σ₀ hσ₀)
  exact ⟨hxE, hσ₀⟩

end FarTopology.InstantonClosed

end
