/-
The signs of borders of the parameter along paths spliced from a trajectory and an exceptional
solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedEndSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentBorderMoves
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentEndBorders
import Canon.InstantonFloer.Closed.Proofs.Gluing.SegmentSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedSegmentModels
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdmissibleSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPointJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPathGauge

/-!
# Signs along paths spliced from a trajectory and an exceptional solution

Along a regular contraction at fixed frames glue a framing of a trajectory of index one by an
evaluation which is positive on its velocity to the border of the parameter of an exceptional
solution.  This is a border of the parameter with the evaluation moved.  It has the product of
the two signs along the spliced paths, and, with vectors moved a little on a window, it frames
along all paths with the same ends near the pieces at nearby parameters with one orientation.

## Main results

* `FarTopology.InstantonClosed.eventually_parameterSign_spliced_before`: the trajectory first.
* `FarTopology.InstantonClosed.eventually_parameterSign_spliced_after`: the trajectory last.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border relSign)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e e' : OrientedFrame o}

omit [CompactSpace M] in
/-- **The operators along a path and along its transform correspond**, where the gradients are
covariant. -/
theorem pathOperatorAt_gaugeConj {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (hG : ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) (t : ℝ) (v : Pair M) (hv : IsSmoothPair v) :
    pathOperatorAt e F G t (gaugeTransform (F t) g (A t))
        (fun x => (g x)⁻¹ * v.1 x * g x, fun i x => (g x)⁻¹ * v.2 i x * g x) =
      (fun x => (g x)⁻¹ * (pathOperatorAt e F G t (A t) v).1 x * g x,
        fun i x => (g x)⁻¹ * (pathOperatorAt e F G t (A t) v).2 i x * g x) := by
  simp only [pathOperatorAt, inv_eq_star_of_mem_gaugeGroup hg]
  rw [extendedHessian_gaugeTransform (F t) hg (A t) hv, matForm_conj]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [mul_add, add_mul]
  · simp [deriv_pathGradient_gaugeTransform hg hG t (hA t) hv.2.2, mul_add, add_mul]

/-- **The push of a border of the parameter** by conjugation. -/
theorem push_parameterBorder {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {n : ℕ} (col : PairPath M)
    (Q : PairPath M → Fin n → ℝ) (m : Fin n → ℝ) :
    (gaugeBorderEquiv e hg).push (parameterBorder col Q m) =
      parameterBorder (gaugeConj g col) (fun u => Q (gaugeConj g⁻¹ u)) m := by
  rw [push_gaugeBorderEquiv (e := e) hg]
  simp only [parameterBorder, Border.transport]
  congr 3
  funext j
  fin_cases j
  · funext t
    exact Prod.ext (funext fun x => by simp [gaugeConj])
      (funext fun a => funext fun x => by simp [gaugeConj])
  · rfl

omit [CompactSpace M] in
/-- Frames which are the first outside an interval rest outside it. -/
theorem isRestingPath_of_frame_eq {F : ℝ → OrientedFrame o} {R : ℝ} (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, R ≤ |t| → F t = e) : IsRestingPath e F R :=
  ⟨hF.smooth,
    fun t ht => by
      rw [hFe t (le_abs.2 (.inr (le_neg.1 ht))), hFe _ (by rw [abs_neg]; exact le_abs_self R)],
    fun t ht => by rw [hFe t (ht.trans (le_abs_self t)), hFe _ (le_abs_self R)]⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] in
/-- The vectors of a border of the parameter glued before a border without unknowns. -/
theorem vectors_gluedBorder_parameterBorder {bA : Border (PairPath M) (PairPath M)}
    (hm : bA.m = 0) (v : PairPath M) (c : ℝ)
    (j : Fin (gluedBorder bA (parameterBorder (n := 0) v (fun _ i => i.elim0) Fin.elim0)
      (c, 0)).m) :
    ((j : ℕ) = 0 ∧
        (gluedBorder bA (parameterBorder (n := 0) v (fun _ i => i.elim0) Fin.elim0) (c, 0)).ψ j =
          0) ∨
      ((j : ℕ) = 1 ∧
        (gluedBorder bA (parameterBorder (n := 0) v (fun _ i => i.elim0) Fin.elim0) (c, 0)).ψ j =
          v) := by
  obtain ⟨m, n, ψ, Q, N⟩ := bA
  change m = 0 at hm
  subst hm
  change Fin (0 + 2) at j
  rcases Nat.lt_or_ge (j : ℕ) 1 with h | h
  · obtain rfl : j = Fin.natAdd 0 (0 : Fin 2) := Fin.ext (by simp; omega)
    refine .inl ⟨by simp, ?_⟩
    show Fin.append (fun i => shift c (ψ i)) (fun i => shift 0 (![0, v] i)) (Fin.natAdd 0 0) = 0
    rw [Fin.append_right]
    rfl
  · obtain rfl : j = Fin.natAdd 0 (1 : Fin 2) := Fin.ext (by simp; omega)
    refine .inr ⟨by simp, ?_⟩
    show Fin.append (fun i => shift c (ψ i)) (fun i => shift 0 (![0, v] i)) (Fin.natAdd 0 1) = v
    rw [Fin.append_right]
    funext t
    simp [shift]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] in
/-- A border of the parameter glued before a border changes with the column in its vectors only. -/
theorem exists_fields_gluedBorder_parameterBorder (bA : Border (PairPath M) (PairPath M)) (c : ℝ) :
    ∃ (ψ : PairPath M → Fin (bA.m + 2) → PairPath M) (Q : PairPath M → Fin (bA.n + (0 + 1)) → ℝ)
      (N : Matrix (Fin (bA.n + (0 + 1))) (Fin (bA.m + 2)) ℝ),
      ∀ v, gluedBorder bA (parameterBorder (n := 0) v (fun _ i => i.elim0) Fin.elim0) (c, 0) =
        ⟨bA.m + 2, bA.n + (0 + 1), ψ v, Q, N⟩ :=
  ⟨_, _, _, fun _ => rfl⟩

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {F : ℝ → OrientedFrame o} {T : ℝ}
  {σ : ℝ × ℝ → P.Element}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The coefficients of a contraction** are bounded smooth in time at each parameter, at rest
outside the window and continuous in the parameter, uniformly in time. -/
theorem exists_contraction_coefficients (hT : 1 ≤ T) (hσ : ContDiff ℝ ∞ σ)
    (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0) :
    ∃ (Φ : ℝ × ℝ → P.Element) (Φ' : ℝ × ℝ → P'.Element), ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ' ∧
      (∀ r t B, IsConnection B → contractionGradient H K T (fun r t => (σ (r, t)).1) r t B =
        P.gradient (Φ (r, t)) B + matForm (cofactorField e' e)
          (P'.gradient (Φ' (r, t)) (matForm (e.transition e') B))) ∧
      (∀ r t, T + 1 < |t| → Φ (r, t) = π ∧ Φ' (r, t) = 0) ∧
      (∀ r j, IsBddSmooth j fun t => Φ (r, t)) ∧ (∀ r j, IsBddSmooth j fun t => Φ' (r, t)) ∧
      (∀ s₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ t, ‖Φ (s, t) - Φ (s₀, t)‖ ≤ ε) ∧
      ∀ s₀, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ t, ‖Φ' (s, t) - Φ' (s₀, t)‖ ≤ ε := by
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hout, -⟩ := exists_twoGradient_contraction (H := H) (K := K) hT hσ
    (c := fun r t => (σ (r, t)).1) (fun _ _ _ => rfl) hσout
  have hb : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ψ : ℝ × ℝ → Z} {c : Z},
      ContDiff ℝ ∞ Ψ → (∀ r t, T + 1 < |t| → Ψ (r, t) = c) →
        ∀ r j, IsBddSmooth j fun t => Ψ (r, t) := fun {Z} _ _ {Ψ c} hΨ hc r j => by
    simpa using isBddSmooth_add_of_support c (ρ := fun t => Ψ (r, t) - c)
      ((hΨ.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const) (a := T + 2)
      (fun t ht => sub_eq_zero.2 (hc r t (by linarith))) j
  exact ⟨Φ, Φ', hΦ, hΦ', hG, hout, hb hΦ fun r t ht => (hout r t ht).1,
    hb hΦ' fun r t ht => (hout r t ht).2,
    fun s₀ _ hε => eventually_norm_sub_le_of_rest hΦ.continuous
      (fun s t ht => (hout s t ht).1) s₀ hε,
    fun s₀ _ hε => eventually_norm_sub_le_of_rest hΦ'.continuous
      (fun s t ht => (hout s t ht).2) s₀ hε⟩

variable (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hπ : IsAdmissible P π) (hT : 1 ≤ T)
  (hF : IsSmoothFramePath e F) (hFe : ∀ t, T + 1 ≤ |t| → F t = e) (hσ : ContDiff ℝ ∞ σ)
  (hσout : ∀ r t, T + 1 ≤ |t| → σ (r, t) = 0)
  (hreg : IsRegularContraction H K T (fun r t => (σ (r, t)).1) fun _ => F)
  (hrest : ∀ r ∈ Ioo (0 : ℝ) 1, r ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
    ∀ t, deriv (fun s => σ (s, t)) r = 0)
  {d : OrientationData P π} {a b z : IrreducibleCriticalClass P π}
  {x : ℝ × (ℝ → Form M)} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)

include hM hπ hT hF hFe hσ hσout hreg hrest hg

/-- **The sign along a trajectory spliced before an exceptional solution.**  An evaluation that is
positive on the velocity of the trajectory gives, moved to the trajectory, borders of the
parameter which have the product of the signs along the spliced paths.  With vectors moved a
little on a window they frame along all paths with the same ends near the pieces at nearby
parameters, with the same orientation. -/
theorem eventually_parameterSign_spliced_before
    (hx : x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z)
    (hxs : IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep b)
      (gaugeTransform e g (d.rep z)) x.2) {w : ℤ}
    (hw : IsExceptionalSign H K T (fun r t => (σ (r, t)).1) (fun _ => F) d b z x w)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a b) {s : ℤ}
    (hs : IsTrajectorySign P π (d.framing a)
      ((d.framing b).transport (gaugeConj h) (gaugeConj h⁻¹)) A s) :
    ∃ q ∈ evalForms M, 0 < q (fun t => ((0 : M → ℍ[ℝ]), vectorField P π (A t))) ∧
      ∀ (ψ : ℝ → PairPath M) (ρ : ℝ), (∀ᶠ τ in atTop, ψ τ ∈ orientationSubmodule e) →
        (∀ᶠ τ in atTop, ∀ t, ρ < |t| → ψ τ t = parameterColumn e (fun _ => F)
          (contractionGradient H K T fun r t => (σ (r, t)).1) x.1
            (fun r => gaugeTransform (F r) h (x.2 r)) t) →
        (∀ ε > 0, ∀ᶠ τ in atTop, ∀ u : smoothPaths M, (u : PairPath M) = ψ τ -
            parameterColumn e (fun _ => F) (contractionGradient H K T fun r t => (σ (r, t)).1) x.1
              (fun r => gaugeTransform (F r) h (x.2 r)) →
          ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤ ε) →
        (∀ (p : ℝ → ℝ → Form M) (r : ℝ → ℝ), (∀ᶠ τ in atTop, IsEndPath e (d.rep a)
            (gaugeTransform e h (gaugeTransform e g (d.rep z))) (p τ)) →
          IsNearPieces e atTop (fun τ : ℝ => -τ - 1 * τ) (fun τ => τ - 1 * τ) A
            (fun r => gaugeTransform (F r) h (x.2 r)) p →
          Tendsto r atTop (𝓝 x.1) →
          ∀ᶠ τ in atTop, IsPathFraming e (fun t => pathOperatorAt e F
              (contractionGradient H K T (fun r t => (σ (r, t)).1) (r τ)) t (p τ t))
            (parameterBorder (ψ τ) (fun u (_ : Fin 1) => q (shift (-(-2 * τ)) u)) 0)) ∧
        ∀ᶠ τ in atTop, IsPathSign e (fun t => pathOperatorAt e F
            (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) t
              (preglue (gaugeTransform e h (d.rep b)) A
                (fun r => gaugeTransform (F r) h (x.2 r)) τ (t + τ)))
          (parameterBorder (ψ τ) (fun u (_ : Fin 1) => q (shift (-(-2 * τ)) u)) 0) (d.framing a)
          (pointFraming d (gaugeTransform e h (gaugeTransform e g (d.rep z)))) (s * w) := by
  set c : ℝ → ℝ → ℕ → ℝ := fun r t => (σ (r, t)).1
  set G := contractionGradient H K T c
  set xh : ℝ → Form M := fun r => gaugeTransform (F r) h (x.2 r)
  set η := gaugeTransform e h (d.rep b)
  set γ := gaugeTransform e h (gaugeTransform e g (d.rep z))
  set col := parameterColumn e (fun _ => F) G x.1 xh with hcol
  have hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A :=
    fun A hA' _ => hπ.2.1 A hA'
  have hsw := (hasMovingSwitchTheory_contraction H K hT hF hFe hσ hσout hnd).switchable
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hout, hb, hb', hc, hc'⟩ :=
    exists_contraction_coefficients (H := H) (K := K) hT hσ hσout
  have ha : (0 : ℝ) ≤ T + 1 := by linarith
  have hz := gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d z)
  have hzi := isIrreducible_gaugeTransform (isIrreducible_rep d z) hg
  have hηc := gaugeTransform_mem_criticalSet P π hA.1 (rep_mem_criticalSet d b)
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d b) hA.1
  have hγ := gaugeTransform_mem_criticalSet P π hA.1 hz
  have hγi := isIrreducible_gaugeTransform hzi hA.1
  have hend : IsEndFraming P π (d.rep a) (d.framing a) := by
    rw [← pointFraming_rep d a]
    exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a)
  have hend₂ : IsEndFraming P π (d.rep b) (d.framing b) := by
    rw [← pointFraming_rep d b]
    exact isEndFraming_pointFraming d (rep_mem_criticalSet d b) (isIrreducible_rep d b)
  have hlast₂ : IsEndFraming P π (gaugeTransform e g (d.rep z))
      ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹)) := by
    rw [← pointFraming_rep_gauge d z hg]
    exact isEndFraming_pointFraming d hz hzi
  have hfγ : (gaugeBorderEquiv e hA.1).push ((d.framing z).transport (gaugeConj g) (gaugeConj g⁻¹))
      = pointFraming d γ := by
    rw [push_gaugeBorderEquiv (e := e) hA.1, ← pointFraming_rep_gauge d z hg,
      ← pointFraming_gaugeTransform d hz hzi hA.1]
  have hγf := isEndFraming_pointFraming d hγ hγi
  have hmid : IsEndFraming P π η ((d.framing b).transport (gaugeConj h) (gaugeConj h⁻¹)) := by
    rw [← pointFraming_rep_gauge d _ hA.1]
    exact isEndFraming_pointFraming d hηc hηi
  have hA' : IsEndPath e (d.rep a) η A := isEndPath_of_isFlowLine hA.2.1
  have hxh := isPathSolution_gaugeTransform hF.smooth hFe hA.1
    (fun t _ hB => contractionGradient_gaugeTransform H K T c hA.1 x.1 t hB)
    (isConnection_rep d b) hz.1 hxs
  have hxh' : IsEndPath e η γ xh := ⟨hxh.1, hxh.2.1, hxh.2.2.2⟩
  -- the trajectory
  obtain ⟨hsu, ⟨bA, _, ⟨hmA, hnA, hfA, hposA, -⟩, -⟩, -⟩ := id hs
  have hbA : IsPathFraming e (fun r => hessian P π (A r)) bA :=
    ⟨by simp [hmA], by rw [pathOperator_hessian_zero, coe_orientationSubmodule]; exact hfA⟩
  have hswA := hsw x.1
  have hswA' : IsSwitchable e (fun t => hessian P π (A t)) (d.framing a)
      ((d.framing b).transport (gaugeConj h) (gaugeConj h⁻¹)) :=
    (hasSwitchTheory_of_isAdmissible hπ).switchable _ _ _ _ _ hend hmid hA'
  obtain ⟨s', -, hs'⟩ := hswA'.exists_isPathSign hbA
  obtain rfl := hswA'.eq_of_isTrajectorySign hs hmA hnA hbA hposA hs'
  let i₀ : Fin bA.n := ⟨0, by omega⟩
  have hvel : velocity A = fun r => ((0 : M → ℍ[ℝ]), vectorField P π (A r)) :=
    funext fun r => Prod.ext rfl (funext fun j => funext fun y => hA.2.1.2.2.1 r j y)
  -- the exceptional solution, transformed
  have hfr := isPathFraming_exceptional_segment hM hπ hT hF hFe hσ hσout hreg hrest d hx
  obtain ⟨-, g', hg', hxs', hw'⟩ := hw
  rw [transport_gaugeConj_eq (isIrreducible_rep d z) hg' hg
    (eq_of_isExpSmall_sub (c := 0) hxs'.2.2.2.2 (by simpa using hxs.2.2.2.2))] at hw'
  have hwu := (hsw x.1 _ _ x.2 _ _ hend₂ hlast₂ ⟨hxs.1, hxs.2.1, hxs.2.2.2⟩).isUnit_of_isPathSign
    hfr hw'
  have hcov := pathOperatorAt_gaugeConj (e := e) (F := F) hA.1
    (fun t _ hB => contractionGradient_gaugeTransform H K T c hA.1 x.1 t hB) hxs.1
  have hpush : (gaugeBorderEquiv e hA.1).push (parameterBorder (n := 0)
      (parameterColumn e (fun _ => F) G x.1 x.2) (fun _ i => i.elim0) Fin.elim0) =
      parameterBorder col (fun _ i => i.elim0) Fin.elim0 := by
    rw [push_parameterBorder, hcol, parameterColumn_gaugeTransform
      (fun k hk r t B hB => contractionGradient_gaugeTransform H K T c hk r t hB) hxs.1
      (fun _ => hA.1) x.1]
    rfl
  have hfr₂ := hfr.gaugeConj_of_covariant hA.1 hcov
  have hw₂ := hw'.gaugeConj_of_covariant hA.1 hcov
  rw [hpush] at hfr₂ hw₂
  rw [hfγ, push_gaugeBorderEquiv (e := e) hA.1] at hw₂
  -- the spliced paths
  have hspl := hasSplicedSwitchTheory_hessian_pathOperatorAt hF.smooth ha hFe (hb x.1) (hb' x.1)
    (fun t ht => (hout x.1 t ht).1) (fun t ht => (hout x.1 t ht).2) (hG x.1) hnd (hsw x.1)
  have hkey := (hspl _ _ _ _ _ _ _ _ hend hmid hγf hA' hxh').eventually_isPathSign hbA hfr₂ hs'
    hw₂ hsu hwu
  have heq : ∀ τ : ℝ, gluedBorder (parameterBorder (n := 0) col (fun _ i => i.elim0) Fin.elim0) bA
      (τ - 1 * τ, -τ - 1 * τ) =
      parameterBorder col (fun u (_ : Fin 1) => bA.Q (shift (-(-2 * τ)) u) i₀) 0 := fun τ => by
    rw [show (τ - 1 * τ, -τ - 1 * τ) = ((0 : ℝ), -2 * τ) from Prod.ext (by ring) (by ring)]
    exact gluedBorder_parameterBorder hmA hnA col _ i₀
  refine ⟨fun u => bA.Q u i₀, hbA.2.2.1 i₀, hvel ▸ hposA i₀, fun ψ ρ hψ h0 hsmall => ?_⟩
  set β : ℝ → Border (PairPath M) (PairPath M) := fun τ =>
    parameterBorder col (fun u (_ : Fin 1) => bA.Q (shift (-(-2 * τ)) u) i₀) 0
  set S : ℝ → ℝ → Form M := fun τ t => preglue η A xh τ (t + τ)
  have hSe : ∀ τ, IsEndPath e (d.rep a) γ (S τ) := fun τ =>
    (isEndPath_preglue (isConnection_rep d a) hγ.1 hηc.1 hA'.1 hA'.2.1 hxh'.1 hxh'.2.1 hA'.2.2.1
      hxh'.2.2.2 τ).comp_add_time (isConnection_rep d a) hγ.1 τ
  have hSn : IsNearPieces e atTop (fun τ : ℝ => -τ - 1 * τ) (fun τ => τ - 1 * τ) A xh S :=
    isNearPieces_of_close (isConnection_rep d a) hηc.1 hγ.1 hA' hxh'
      fun v ε hε => .of_forall fun τ t i y => by simpa [S, η] using hε.le
  -- pieces of the glued border along the spliced paths
  have hinj : ∀ {α : Form M} (hα : α ∈ criticalSet P π), IsIrreducible e α →
      Function.Injective (hessianEnd P π hα.1) := fun hα hi =>
    injective_hessianEnd_of_isNondegenerate hα.1 hi (hnd _ hα hi)
  have hi₀ := hinj (rep_mem_criticalSet d a) (isIrreducible_rep d a)
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_hessian P π (isConnection_rep d a) hηc.1 hi₀
    (hinj hηc hηi)
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_pathOperatorAt hF.smooth ha hFe (hb x.1) (hb' x.1)
    (fun t ht => (hout x.1 t ht).1) (fun t ht => (hout x.1 t ht).2) (hG x.1) hηc.1 hγ.1
    (hinj hηc hηi) (hinj hγ hγi)
  obtain ⟨g₃, hg₃, k₃⟩ := exists_isSwitchModel_pathOperatorAt hF.smooth ha hFe (hb x.1) (hb' x.1)
    (fun t ht => (hout x.1 t ht).1) (fun t ht => (hout x.1 t ht).2) (hG x.1)
    (isConnection_rep d a) hγ.1 hi₀ (hinj hγ hγi)
  have hrest₁ : IsRestingPath e (fun _ => e) 1 :=
    ⟨(isRestingPath_frame e).smooth, fun _ _ => rfl, fun _ _ => rfl⟩
  have hrestF := isRestingPath_of_frame_eq hF (R := max (T + 1) 1)
    fun t ht => hFe t ((le_max_left _ _).trans ht)
  have hpc := eventually_exists_gluingPiece_of_pieces hrestF hrest₁ hrestF
    (Φ := fun t => pathOperatorAt e F (G x.1) t) (Φ₁ := fun _ => hessian P π)
    (Φ₂ := fun t => pathOperatorAt e F (G x.1) t)
    (hasTermLift_hessian P π (by norm_num))
    (hasTermLift_pathOperatorAt hF.smooth ha hFe (hb x.1) (hb' x.1) (hG x.1) (by norm_num))
    (isConnection_rep d a) hηc.1 hγ.1
    (eventually_small_weight hg₁ fun v hv C hC => k₁ v hv 3 (by norm_num) C hC)
    (eventually_small_weight hg₂ fun v hv C hC => k₂ v hv 3 (by norm_num) C hC)
    (eventually_small_weight hg₃ fun v hv C hC => k₃ v hv 3 (by norm_num) C hC)
    hA' hxh' hbA hfr₂ (l := atTop) (a := fun τ : ℝ => -τ - 1 * τ) (b := fun τ => τ - 1 * τ)
    (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2) |>.congr fun τ => by simp; ring)
    (fun ρ' => (eventually_gt_atTop (T + 1 + ρ')).mono fun τ hτ t ht => by
      have hat : T + 1 < |t| := lt_of_lt_of_le (show T + 1 < -t by linarith) (neg_le_abs t)
      exact ⟨((continuous_abs.tendsto t).eventually (eventually_gt_nhds hat)).mono
          fun r hr => hFe r hr.le,
        fun C hC v hv => pathOperatorAt_eq_hessian_of_rest hFe (fun t ht => (hout x.1 t ht).1)
          (fun t ht => (hout x.1 t ht).2) (hG x.1) hat hC hv⟩)
    (fun ρ' => .of_forall fun τ t _ => ⟨.of_forall fun r => by simp, fun _ _ _ _ => by simp⟩)
    S (.of_forall hSe) hSn
  have hpieces : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∃ k, ∀ᶠ τ in atTop,
      ∃ (R : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
        (p : GluingPiece e 3 v F R (β τ) ((Fin 2 → ℝ) × (Fin bA.m → ℝ))
          ((Fin 1 → ℝ) × (Fin bA.n → ℝ))),
        IsReadOperator e F 3 v
          (pathOperator (fun t => pathOperatorAt e F (G x.1) t (S τ t)) fun _ => 0) R ∧
        ‖p.sol‖ ≤ k ∧ ∀ y, ‖y‖ ≤ ‖p.unknowns y‖ := by
    filter_upwards [hpc] with v ⟨k, hk⟩
    refine ⟨k, hk.mono fun τ h => ?_⟩
    obtain ⟨R, Zm, Zp, p, hR, hn', hu⟩ := h
    have hnorm : ∀ y, ‖y‖ ≤ ‖p.unknowns y‖ := fun y => by
      have hm : (parameterBorder (n := 0) col (fun _ i => i.elim0) Fin.elim0).m + bA.m =
          (gluedBorder (parameterBorder (n := 0) col (fun _ i => i.elim0) Fin.elim0) bA
            (τ - 1 * τ, -τ - 1 * τ)).m := rfl
      rw [hu hm y, show τ - 1 * τ = 0 by ring, mul_zero, Real.exp_zero, one_smul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      refine le_trans ?_ (norm_fst_le _)
      have hj : (j : ℕ) < 2 := lt_of_lt_of_le j.isLt
        (le_of_eq (show 2 + bA.m = 2 by rw [hmA]))
      refine le_of_eq_of_le ?_ (norm_le_pi_norm _ (⟨j, hj⟩ : Fin 2))
      rfl
    revert p
    rw [heq τ]
    exact fun p hn' _ hnorm => ⟨R 0, p, hR.linearised, hn', hnorm⟩
  have hmove : ∀ (p : ℝ → ℝ → Form M) (r : ℝ → ℝ) (χ : ℝ → PairPath M) (ρ' : ℝ),
      (∀ᶠ τ in atTop, IsEndPath e (d.rep a) γ (p τ)) →
      IsNearPieces e atTop (fun τ : ℝ => -τ - 1 * τ) (fun τ => τ - 1 * τ) A xh p →
      Tendsto r atTop (𝓝 x.1) → (∀ᶠ τ in atTop, χ τ ∈ orientationSubmodule e) →
      (∀ᶠ τ in atTop, ∀ t, ρ' < |t| → χ τ t = col t) →
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ u : smoothPaths M, (u : PairPath M) = χ τ - col →
        ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤ ε) →
      ∀ᶠ τ in atTop, IsPathFraming e (fun t => pathOperatorAt e F (G (r τ)) t (p τ t))
          (parameterBorder (χ τ) (fun u (_ : Fin 1) => bA.Q (shift (-(-2 * τ)) u) i₀) 0) ∧
        relSign (pathOperator (fun t => pathOperatorAt e F (G (r τ)) t (p τ t)) fun _ => 0)
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (parameterBorder (χ τ) (fun u (_ : Fin 1) => bA.Q (shift (-(-2 * τ)) u) i₀) 0)
          (β τ) = 1 := by
    intro p r χ ρ' hp hpn hr hχ hχ0 hχs
    refine (eventually_relSign_moved_parameter hF.smooth ha hFe hb hb'
      (fun r t ht => (hout r t ht).1) (fun r t ht => (hout r t ht).2) hG hc hc'
      (isConnection_rep d a) hγ.1 hi₀ (hinj hγ hγi) hA' hxh' hηc.1
      (.of_forall fun τ => (hSe τ).1) hSn (β := β) (fun _ => le_rfl) hpieces hp hpn hr
      (ψ := fun τ => (![0, χ τ] : Fin 2 → PairPath M)) ?_ (ρ := ρ') ?_ ?_).mono
      fun τ hτ => ⟨⟨even_two, hτ.1⟩, hτ.2⟩
    · exact hχ.mono fun τ hτ => Fin.forall_fin_two.2 ⟨(orientationSubmodule e).zero_mem, hτ⟩
    · exact hχ0.mono fun τ hτ => Fin.forall_fin_two.2 ⟨fun _ _ => rfl, hτ⟩
    · refine fun ε hε => (hχs ε hε).mono fun τ hτ => Fin.forall_fin_two.2 ⟨fun u hu t => ?_, hτ⟩
      obtain rfl : u = 0 := Subtype.ext (hu.trans (sub_self (0 : PairPath M)))
      simpa using hε.le
  refine ⟨fun p r hp hpn hr => (hmove p r ψ ρ hp hpn hr hψ h0 hsmall).mono fun τ h => h.1, ?_⟩
  filter_upwards [hkey, hmove S (fun _ => x.1) ψ ρ (.of_forall hSe) hSn tendsto_const_nhds hψ h0
    hsmall] with τ hkτ ⟨hψf, hrel⟩
  rw [heq τ] at hkτ
  simp only [one_mul] at hkτ
  have hsS := hsw x.1 _ _ _ _ _ hend hγf (hSe τ)
  obtain ⟨s₂, -, hs₂⟩ := hsS.exists_isPathSign hψf
  have hrs := hsS.eq_relSign_mul hkτ.1 hψf hkτ.2 hs₂
  rw [hrel, one_mul] at hrs
  exact hrs ▸ hs₂

/-- **The sign along an exceptional solution spliced before a trajectory.**  An evaluation that is
positive on the velocity of the transformed trajectory gives, moved to the trajectory, borders of
the parameter which have the opposite of the product of the signs along the spliced paths, as
gluing exchanges two equations.  With vectors moved a little on a window they frame along all
paths with the same ends near the pieces at nearby parameters, with the same orientation. -/
theorem eventually_parameterSign_spliced_after
    (hx : x ∈ exceptionalSolutions H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b)
    (hxs : IsPathSolution e F (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) (d.rep a)
      (gaugeTransform e g (d.rep b)) x.2) {w : ℤ}
    (hw : IsExceptionalSign H K T (fun r t => (σ (r, t)).1) (fun _ => F) d a b x w)
    {A : ℝ → Form M} {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d b z) {s : ℤ}
    (hs : IsTrajectorySign P π (d.framing b)
      ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) A s) :
    ∃ q ∈ evalForms M,
      0 < q (fun t => ((0 : M → ℍ[ℝ]), vectorField P π (gaugeTransform e g (A t)))) ∧
      ∀ (ψ : ℝ → PairPath M) (ρ : ℝ), (∀ᶠ τ in atTop, ψ τ ∈ orientationSubmodule e) →
        (∀ᶠ τ in atTop, ∀ t, ρ < |t| → ψ τ t = parameterColumn e (fun _ => F)
          (contractionGradient H K T fun r t => (σ (r, t)).1) x.1 x.2 t) →
        (∀ ε > 0, ∀ᶠ τ in atTop, ∀ u : smoothPaths M, (u : PairPath M) = ψ τ -
            parameterColumn e (fun _ => F) (contractionGradient H K T fun r t => (σ (r, t)).1) x.1
              x.2 →
          ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤ ε) →
        (∀ (p : ℝ → ℝ → Form M) (r : ℝ → ℝ), (∀ᶠ τ in atTop, IsEndPath e (d.rep a)
            (gaugeTransform e g (gaugeTransform e h (d.rep z))) (p τ)) →
          IsNearPieces e atTop (fun τ : ℝ => -τ - -1 * τ) (fun τ => τ - -1 * τ) x.2
            (fun r => gaugeTransform e g (A r)) p →
          Tendsto r atTop (𝓝 x.1) →
          ∀ᶠ τ in atTop, IsPathFraming e (fun t => pathOperatorAt e F
              (contractionGradient H K T (fun r t => (σ (r, t)).1) (r τ)) t (p τ t))
            (parameterBorder (ψ τ) (fun u (_ : Fin 1) => q (shift (-(2 * τ)) u)) 0)) ∧
        ∀ᶠ τ in atTop, IsPathSign e (fun t => pathOperatorAt e F
            (contractionGradient H K T (fun r t => (σ (r, t)).1) x.1) t
              (preglue (gaugeTransform e g (d.rep b)) x.2
                (fun r => gaugeTransform e g (A r)) τ (t - τ)))
          (parameterBorder (ψ τ) (fun u (_ : Fin 1) => q (shift (-(2 * τ)) u)) 0) (d.framing a)
          (pointFraming d (gaugeTransform e g (gaugeTransform e h (d.rep z)))) (-(w * s)) := by
  set c : ℝ → ℝ → ℕ → ℝ := fun r t => (σ (r, t)).1
  set G := contractionGradient H K T c
  set Ag : ℝ → Form M := fun r => gaugeTransform e g (A r)
  set η := gaugeTransform e g (d.rep b)
  set γ := gaugeTransform e g (gaugeTransform e h (d.rep z))
  set col := parameterColumn e (fun _ => F) G x.1 x.2
  have hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A :=
    fun A hA' _ => hπ.2.1 A hA'
  have hsw := (hasMovingSwitchTheory_contraction H K hT hF hFe hσ hσout hnd).switchable
  obtain ⟨Φ, Φ', hΦ, hΦ', hG, hout, hb, hb', hc, hc'⟩ :=
    exists_contraction_coefficients (H := H) (K := K) hT hσ hσout
  have ha : (0 : ℝ) ≤ T + 1 := by linarith
  have hz := gaugeTransform_mem_criticalSet P π hA.1 (rep_mem_criticalSet d z)
  have hzi := isIrreducible_gaugeTransform (isIrreducible_rep d z) hA.1
  have hηc := gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d b)
  have hηi := isIrreducible_gaugeTransform (isIrreducible_rep d b) hg
  have hγ := gaugeTransform_mem_criticalSet P π hg hz
  have hγi := isIrreducible_gaugeTransform hzi hg
  have hend : IsEndFraming P π (d.rep a) (d.framing a) := by
    rw [← pointFraming_rep d a]
    exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a)
  have hend₂ : IsEndFraming P π (d.rep b) (d.framing b) := by
    rw [← pointFraming_rep d b]
    exact isEndFraming_pointFraming d (rep_mem_criticalSet d b) (isIrreducible_rep d b)
  have hlast₂ : IsEndFraming P π (gaugeTransform e h (d.rep z))
      ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) := by
    rw [← pointFraming_rep_gauge d z hA.1]
    exact isEndFraming_pointFraming d hz hzi
  have hfγ : (gaugeBorderEquiv e hg).push ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹))
      = pointFraming d γ := by
    rw [push_gaugeBorderEquiv (e := e) hg, ← pointFraming_rep_gauge d z hA.1,
      ← pointFraming_gaugeTransform d hz hzi hg]
  have hγf := isEndFraming_pointFraming d hγ hγi
  have hmid : IsEndFraming P π η ((d.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)) := by
    rw [← pointFraming_rep_gauge d _ hg]
    exact isEndFraming_pointFraming d hηc hηi
  have hxs' : IsEndPath e (d.rep a) η x.2 := ⟨hxs.1, hxs.2.1, hxs.2.2.2⟩
  have hAg : IsEndPath e η γ Ag :=
    isEndPath_of_isFlowLine (isFlowLine_gaugeTransform hg (isConnection_rep d b) hz.1 hA.2.1)
  -- the trajectory, transformed
  obtain ⟨hsu, ⟨bA, _, ⟨hmA, hnA, hfA, hposA, -⟩, -⟩, -⟩ := id hs
  have hbA : IsPathFraming e (fun r => hessian P π (A r)) bA :=
    ⟨by simp [hmA], by rw [pathOperator_hessian_zero, coe_orientationSubmodule]; exact hfA⟩
  have hswA' : IsSwitchable e (fun t => hessian P π (A t)) (d.framing b)
      ((d.framing z).transport (gaugeConj h) (gaugeConj h⁻¹)) :=
    (hasSwitchTheory_of_isAdmissible hπ).switchable _ _ _ _ _ hend₂ hlast₂
      (isEndPath_of_isFlowLine hA.2.1)
  obtain ⟨s', -, hs'⟩ := hswA'.exists_isPathSign hbA
  obtain rfl := hswA'.eq_of_isTrajectorySign hs hmA hnA hbA hposA hs'
  have hcov := hessian_gaugeConj (P := P) (π := π) hg hA.2.1.1
  have hbA₂ := hbA.gaugeConj_of_covariant hg hcov
  have hs₂ := hs'.gaugeConj_of_covariant hg hcov
  rw [hfγ, push_gaugeBorderEquiv (e := e) hg (d.framing b)] at hs₂
  set bg := (gaugeBorderEquiv e hg).push bA with hbg
  have hmg : bg.m = 0 := ((gaugeBorderEquiv e hg).push_levels bA).1.trans hmA
  have hng : bg.n = 1 := ((gaugeBorderEquiv e hg).push_levels bA).2.trans hnA
  let i₀ : Fin bg.n := ⟨0, by omega⟩
  have hposg : 0 < bg.Q
      (fun r => ((0 : M → ℍ[ℝ]), vectorField P π (gaugeTransform e g (A r)))) i₀ := by
    show 0 < bA.Q (gaugeConj g⁻¹ _) _
    rw [show gaugeConj g⁻¹
        (fun r => ((0 : M → ℍ[ℝ]), vectorField P π (gaugeTransform e g (A r)))) = velocity A
      from funext fun r => Prod.ext (funext fun y => by simp [gaugeConj, velocity])
        (funext fun j => funext fun y => ?_)]
    · exact hposA _
    · have hne : g y ≠ 0 := fun h0 => by simpa [h0] using hg.2 y
      show (g⁻¹ y)⁻¹ * vectorField P π (gaugeTransform e g (A r)) j y * g⁻¹ y =
        deriv (fun r => A r j y) r
      rw [vectorField_gaugeTransform_apply P π (hA.2.1.1 r) hg,
        ← inv_eq_star_of_mem_gaugeGroup hg, hA.2.1.2.2.1 r j y]
      simp [vectorField, mul_assoc, hne]
  -- the exceptional solution
  have hfr := isPathFraming_exceptional_segment hM hπ hT hF hFe hσ hσout hreg hrest d hx
  obtain ⟨-, g', hg', hxg, hw'⟩ := hw
  rw [transport_gaugeConj_eq (isIrreducible_rep d b) hg' hg
    (eq_of_isExpSmall_sub (c := 0) hxg.2.2.2.2 (by simpa using hxs.2.2.2.2))] at hw'
  have hwu := (hsw x.1 _ _ x.2 _ _ hend hmid hxs').isUnit_of_isPathSign hfr hw'
  -- the spliced paths
  have hspl := hasSplicedSwitchTheory_pathOperatorAt hF.smooth ha hFe (hb x.1) (hb' x.1)
    (fun t ht => (hout x.1 t ht).1) (fun t ht => (hout x.1 t ht).2) (hG x.1) hnd
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL hmx hm hα hβ hγ hx₁ hx₂ hc₁ hc₂ =>
      ⟨isGluedPiece_of_models_left hmx hm hx₂, isGluedPiece_of_models_right hmx hm hc₁,
        exists_spliced_of_models hL hmx hm hα hβ hγ hx₁ hx₂ hc₁ hc₂⟩) (hsw x.1)
  have hkey := (hspl _ _ _ _ _ _ _ _ hend hmid hγf hxs' hAg).eventually_isPathSign hfr hbA₂
    hw' hs₂ hwu hsu
  have hlin : ∀ (r : ℝ) (C : ℝ → Form M), IsEndPath e (d.rep a) γ C → IsLinearMap ℝ
      fun u : orientationSubmodule e =>
        pathOperator (fun t => pathOperatorAt e F (G r) t (C t)) (fun _ => 0) u :=
    fun r C hC => (hsw r _ _ _ _ _ hend hγf hC).linear
  set gl : ℝ → PairPath M → Border (PairPath M) (PairPath M) := fun τ v =>
    gluedBorder bg (parameterBorder (n := 0) v (fun _ i => i.elim0) Fin.elim0) (2 * τ, 0)
  refine ⟨fun u => bg.Q u i₀, hbA₂.2.2.1 i₀, hposg, fun ψ ρ hψ h0 hsmall => ?_⟩
  set S : ℝ → ℝ → Form M := fun τ t => preglue η x.2 Ag τ (t - τ)
  have hSe : ∀ τ, IsEndPath e (d.rep a) γ (S τ) := fun τ => by
    simpa [S, sub_eq_add_neg] using
      (isEndPath_preglue (isConnection_rep d a) hγ.1 hηc.1 hxs'.1 hxs'.2.1 hAg.1 hAg.2.1
        hxs'.2.2.1 hAg.2.2.2 τ).comp_add_time (isConnection_rep d a) hγ.1 (-τ)
  have hSn : IsNearPieces e atTop (fun τ : ℝ => -τ - -1 * τ) (fun τ => τ - -1 * τ) x.2 Ag S :=
    isNearPieces_of_close (isConnection_rep d a) hηc.1 hγ.1 hxs' hAg
      fun v ε hε => .of_forall fun τ t i y => by simpa [S, η, sub_eq_add_neg] using hε.le
  -- pieces of the glued border along the spliced paths
  have hinj : ∀ {α : Form M} (hα : α ∈ criticalSet P π), IsIrreducible e α →
      Function.Injective (hessianEnd P π hα.1) := fun hα hi =>
    injective_hessianEnd_of_isNondegenerate hα.1 hi (hnd _ hα hi)
  have hi₀ := hinj (rep_mem_criticalSet d a) (isIrreducible_rep d a)
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_pathOperatorAt hF.smooth ha hFe (hb x.1) (hb' x.1)
    (fun t ht => (hout x.1 t ht).1) (fun t ht => (hout x.1 t ht).2) (hG x.1)
    (isConnection_rep d a) hηc.1 hi₀ (hinj hηc hηi)
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_hessian P π hηc.1 hγ.1 (hinj hηc hηi) (hinj hγ hγi)
  obtain ⟨g₃, hg₃, k₃⟩ := exists_isSwitchModel_pathOperatorAt hF.smooth ha hFe (hb x.1) (hb' x.1)
    (fun t ht => (hout x.1 t ht).1) (fun t ht => (hout x.1 t ht).2) (hG x.1)
    (isConnection_rep d a) hγ.1 hi₀ (hinj hγ hγi)
  have hrest₁ : IsRestingPath e (fun _ => e) 1 :=
    ⟨(isRestingPath_frame e).smooth, fun _ _ => rfl, fun _ _ => rfl⟩
  have hrestF := isRestingPath_of_frame_eq hF (R := max (T + 1) 1)
    fun t ht => hFe t ((le_max_left _ _).trans ht)
  have hpc := eventually_exists_gluingPiece_of_pieces hrestF hrestF hrest₁
    (Φ := fun t => pathOperatorAt e F (G x.1) t)
    (Φ₁ := fun t => pathOperatorAt e F (G x.1) t) (Φ₂ := fun _ => hessian P π)
    (hasTermLift_pathOperatorAt hF.smooth ha hFe (hb x.1) (hb' x.1) (hG x.1) (by norm_num))
    (hasTermLift_hessian P π (by norm_num))
    (isConnection_rep d a) hηc.1 hγ.1
    (eventually_small_weight hg₁ fun v hv C hC => k₁ v hv 3 (by norm_num) C hC)
    (eventually_small_weight hg₂ fun v hv C hC => k₂ v hv 3 (by norm_num) C hC)
    (eventually_small_weight hg₃ fun v hv C hC => k₃ v hv 3 (by norm_num) C hC)
    hxs' hAg hfr hbA₂ (l := atTop) (a := fun τ : ℝ => -τ - -1 * τ) (b := fun τ => τ - -1 * τ)
    (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2) |>.congr fun τ => by simp; ring)
    (fun ρ' => .of_forall fun τ t _ => ⟨.of_forall fun r => by simp, fun _ _ _ _ => by simp⟩)
    (fun ρ' => (eventually_gt_atTop (T + 1 + ρ')).mono fun τ hτ t ht => by
      have hat : T + 1 < |t| := lt_of_lt_of_le (show T + 1 < t by linarith) (le_abs_self t)
      exact ⟨((continuous_abs.tendsto t).eventually (eventually_gt_nhds hat)).mono
          fun r hr => hFe r hr.le,
        fun C hC v hv => pathOperatorAt_eq_hessian_of_rest hFe (fun t ht => (hout x.1 t ht).1)
          (fun t ht => (hout x.1 t ht).2) (hG x.1) hat hC hv⟩)
    S (.of_forall hSe) hSn
  have hab : ∀ τ : ℝ, (τ - -1 * τ, -τ - -1 * τ) = (2 * τ, (0 : ℝ)) := fun τ =>
    Prod.ext (by ring) (by ring)
  have hpieces : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∃ k, ∀ᶠ τ in atTop,
      ∃ (R : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
        (p : GluingPiece e 3 v F R (gl τ col) ((Fin bg.m → ℝ) × (Fin 2 → ℝ))
          ((Fin bg.n → ℝ) × (Fin 1 → ℝ))),
        IsReadOperator e F 3 v
          (pathOperator (fun t => pathOperatorAt e F (G x.1) t (S τ t)) fun _ => 0) R ∧
        ‖p.sol‖ ≤ k ∧ ∀ y, ‖y‖ ≤ ‖p.unknowns y‖ := by
    filter_upwards [hpc] with v ⟨k, hk⟩
    refine ⟨k, hk.mono fun τ h => ?_⟩
    obtain ⟨R, Zm, Zp, p, hR, hn', hu⟩ := h
    have hnorm : ∀ y, ‖y‖ ≤ ‖p.unknowns y‖ := fun y => by
      have hm : bg.m + (parameterBorder (n := 0) col (fun _ i => i.elim0) Fin.elim0).m =
          (gluedBorder bg (parameterBorder (n := 0) col (fun _ i => i.elim0) Fin.elim0)
            (τ - -1 * τ, -τ - -1 * τ)).m := rfl
      rw [hu hm y, show -τ - -1 * τ = 0 by ring, mul_zero, Real.exp_zero, one_smul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      refine le_trans ?_ (norm_snd_le _)
      have hj : (j : ℕ) < 2 := lt_of_lt_of_le j.isLt
        (le_of_eq (show bg.m + 2 = 2 by rw [hmg]))
      refine le_of_eq_of_le ?_ (norm_le_pi_norm _ (⟨j, hj⟩ : Fin 2))
      refine congrArg (fun i => ‖y i‖) (Fin.ext ?_)
      show (j : ℕ) = bg.m + (j : ℕ)
      omega
    revert p
    rw [hab τ]
    exact fun p hn' _ hnorm => ⟨R 0, p, hR.linearised, hn', hnorm⟩
  have hmove : ∀ (p : ℝ → ℝ → Form M) (r : ℝ → ℝ) (χ : ℝ → PairPath M) (ρ' : ℝ),
      (∀ᶠ τ in atTop, IsEndPath e (d.rep a) γ (p τ)) →
      IsNearPieces e atTop (fun τ : ℝ => -τ - -1 * τ) (fun τ => τ - -1 * τ) x.2 Ag p →
      Tendsto r atTop (𝓝 x.1) → (∀ᶠ τ in atTop, χ τ ∈ orientationSubmodule e) →
      (∀ᶠ τ in atTop, ∀ t, ρ' < |t| → χ τ t = col t) →
      (∀ ε > 0, ∀ᶠ τ in atTop, ∀ u : smoothPaths M, (u : PairPath M) = χ τ - col →
        ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤ ε) →
      ∀ᶠ τ in atTop, IsPathFraming e (fun t => pathOperatorAt e F (G (r τ)) t (p τ t))
          (gl τ (χ τ)) ∧
        relSign (pathOperator (fun t => pathOperatorAt e F (G (r τ)) t (p τ t)) fun _ => 0)
          (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M)
          (gl τ (χ τ)) (gl τ col) = 1 := by
    intro p r χ ρ' hp hpn hr hχ hχ0 hχs
    choose ψ₀ Q₀ N₀ hgl using fun τ : ℝ =>
      exists_fields_gluedBorder_parameterBorder bg (2 * τ)
    have hvec : ∀ τ (v : PairPath M) (j : Fin (bg.m + 2)),
        ((j : ℕ) = 0 ∧ ψ₀ τ v j = 0) ∨ ((j : ℕ) = 1 ∧ ψ₀ τ v j = v) := fun τ v => by
      have h := vectors_gluedBorder_parameterBorder hmg v (2 * τ)
      rw [hgl] at h
      exact h
    simp only [gl, hgl]
    refine (eventually_relSign_moved_parameter hF.smooth ha hFe hb hb'
      (fun r t ht => (hout r t ht).1) (fun r t ht => (hout r t ht).2) hG hc hc'
      (isConnection_rep d a) hγ.1 hi₀ (hinj hγ hγi) hxs' hAg hηc.1
      (.of_forall fun τ => (hSe τ).1) hSn
      (β := fun τ => ⟨bg.m + 2, bg.n + (0 + 1), ψ₀ τ col, Q₀ τ, N₀ τ⟩)
      (fun τ => le_of_eq (show bg.m + 2 = 2 by rw [hmg]))
      (hpieces.mono fun v ⟨k, hk⟩ => ⟨k, hk.mono fun τ h => by
        rw [show gl τ col = _ from hgl τ col] at h
        exact h⟩) hp hpn hr
      (ψ := fun τ => ψ₀ τ (χ τ)) ?_ (ρ := ρ') ?_ ?_).mono
      fun τ hτ => ⟨⟨show Even (bg.m + 2) by rw [hmg]; exact even_two, hτ.1⟩, hτ.2⟩
    · refine hχ.mono fun τ hτ j => ?_
      rcases hvec τ (χ τ) j with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      exacts [(orientationSubmodule e).zero_mem, hτ]
    · refine hχ0.mono fun τ hτ j t ht => ?_
      change ψ₀ τ (χ τ) j t = ψ₀ τ col j t
      rcases hvec τ (χ τ) j with ⟨hj, h⟩ | ⟨hj, h⟩ <;>
        rcases hvec τ col j with ⟨hj', h'⟩ | ⟨hj', h'⟩ <;> first | omega | (rw [h, h'])
      exact hτ t ht
    · refine fun ε hε => (hχs ε hε).mono fun τ hτ j u hu t => ?_
      change (u : PairPath M) = ψ₀ τ (χ τ) j - ψ₀ τ col j at hu
      rcases hvec τ (χ τ) j with ⟨hj, h⟩ | ⟨hj, h⟩ <;>
        rcases hvec τ col j with ⟨hj', h'⟩ | ⟨hj', h'⟩ <;> first | omega | (rw [h, h'] at hu)
      · obtain rfl : u = 0 := Subtype.ext (hu.trans (sub_self (0 : PairPath M)))
        simpa using hε.le
      · exact hτ u hu t
  refine ⟨fun p r hp hpn hr => ?_, ?_⟩
  · filter_upwards [hmove p r ψ ρ hp hpn hr hψ h0 hsmall, hp] with τ hτ hpτ
    exact ⟨even_two,
      (relSign_gluedBorder_parameterBorder (hlin _ _ hpτ) hmg hng (ψ τ) _ i₀ hτ.1.2).1⟩
  filter_upwards [hkey, hmove S (fun _ => x.1) ψ ρ (.of_forall hSe) hSn tendsto_const_nhds hψ h0
    hsmall] with τ hkτ ⟨hψf, hrel⟩
  rw [hab τ] at hkτ
  simp only [neg_one_mul, ← sub_eq_add_neg] at hkτ
  have hsS := hsw x.1 _ _ _ _ _ hend hγf (hSe τ)
  obtain ⟨hpf, hflip⟩ :=
    relSign_gluedBorder_parameterBorder (hlin _ _ (hSe τ)) hmg hng (ψ τ) _ i₀ hψf.2
  obtain ⟨s₁, -, hs₁⟩ := hsS.exists_isPathSign hψf
  obtain ⟨s₂, -, hs₂⟩ := hsS.exists_isPathSign (bA :=
    parameterBorder (ψ τ) (fun u (_ : Fin 1) => bg.Q (shift (-(2 * τ)) u) i₀) 0) ⟨even_two, hpf⟩
  have h₁ := hsS.eq_relSign_mul hkτ.1 hψf hkτ.2 hs₁
  have h₂ := hsS.eq_relSign_mul hψf ⟨even_two, hpf⟩ hs₁ hs₂
  rw [hrel, one_mul] at h₁
  rw [hflip, h₁, neg_one_mul] at h₂
  exact h₂ ▸ hs₂

end FarTopology.InstantonClosed

end
