/-
The borders of a switch square glue uniformly where the frames move with the parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPathModels
import Canon.InstantonFloer.Closed.Proofs.Gluing.PieceFamily

/-!
# Uniformity along moving frames

Where models of switch squares along members of a family of frames tend to one model in the sup
norm, in order zero and in the order of the models, a border framing one of the two operators of
the limit is a piece for gluing of those nearby, with one bound and one window.  So it glues to a
framing of the end beyond one distance for all of them.

## Main results

* `FarTopology.InstantonClosed.exists_isFraming_early_frames`: long before the centre.
* `FarTopology.InstantonClosed.exists_isFraming_late_frames`: long after the centre.
* `FarTopology.InstantonClosed.exists_uniform_movingFrames`: curves of parameters and paths.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

section Family

variable {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
  {a : ℝ} (hl : ∀ q t, t ≤ -a → F q t = e) (hu : ∀ q t, a ≤ t → F q t = e)
  {X : Type*} {l : Filter X} {r : X → ℝ} {s₀ : ℝ} (hr : Tendsto r l (𝓝 s₀))
  {Dm Dp : PairPath M → PairPath M} {L : ℝ → Pair M → Pair M} {Lx : X → ℝ → Pair M → Pair M}
  {n : ℕ} {d : ℝ} (hn : 2 ≤ n)
  {B₀ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {B : X → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {Z₀ Z₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Z : X → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hm : IsSwitchModel e n d L Dm Dp (F s₀) a B₀ Xm Xp)
  (hmx : ∀ᶠ x in l, IsSwitchModel e n d (Lx x) Dm Dp (F (r x)) a (B x) Xm Xp)
  (hB : ∀ j, Tendsto (fun x => B x j) l (𝓝 (B₀ j))) (hZ : Tendsto Z l (𝓝 Z₀))
  {b fe : Border (PairPath M) (PairPath M)}
  {Ψ Ψ₁ : (Fin b.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  {Q Q₁ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin b.n → ℝ)}
  {Ψ' : (Fin fe.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin fe.n → ℝ)}
  (hrb : IsBorderReading e (F s₀) n d b Ψ Q) (hrb₁ : IsBorderReading e (F s₀) (n + 1) d b Ψ₁ Q₁)
  (hre : IsBorderReading e (fun _ => e) n d fe Ψ' Q')

include hF hl hu hr hn hm hmx hB hZ hrb hrb₁ hre

/-- **Long before the centre, for nearby frames.**  A framing of the linearised operator of a
model and one of its early end glue for all models along nearby frames with nearby terms. -/
theorem exists_isFraming_early_frames
    (h₀ : IsReadOperator e (F s₀) 0 d (pathOperator L fun _ => 0) Z₀)
    (h₁ : IsReadOperator e (F s₀) (n + 1) d (pathOperator L fun _ => 0) Z₁)
    (hZx : ∀ᶠ x in l, IsReadOperator e (F (r x)) 0 d (pathOperator (Lx x) fun _ => 0) (Z x))
    (hb : b.IsFraming (pathOperator L fun _ => 0) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hfe : fe.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ R, ∀ᶠ x in l, b.IsFraming (pathOperator (Lx x) fun _ => 0) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) ∧
      ∀ c, c + R ≤ 0 → (b.append (fe.transport (shift c) (shift (-c)))).IsFraming
        (switchOperator (Lx x) (0, c)) (orientationSubmodule e) (orientationSubmodule e)
        (evalForms M) := by
  have hearly := hm.early
  rw [hl s₀ (-a) le_rfl] at hearly
  obtain ⟨pe, -, -, hpe⟩ := exists_gluingPiece hearly hre hfe
  obtain ⟨k, hk, hpb⟩ := exists_gluingPieces_family F hF (s₀ := s₀) (R := a)
    (fun q t ht => (hu q t ht).trans (hu s₀ a le_rfl).symm)
    (fun q t ht => (hl q t ht).trans (hl s₀ (-a) le_rfl).symm) hr hn h₀ hm.linearised h₁ hZx
    (hmx.mono fun x hx => hx.linearised) hZ (hB 0) hrb hrb₁ hb
  obtain ⟨C, -, hC⟩ := exists_isFrameBound_family hF (R := a)
    (fun q t ht => (hl q t ht).trans (hl q _ le_rfl).symm)
    (fun q t ht => (hu q t ht).trans (hu q _ le_rfl).symm) hn s₀
  obtain ⟨L₁, ε, η, hL₁, hε, hη, hglue⟩ := exists_switchedPiece_early (e := e) (n := n) (d := d)
    (P := Fin b.m → ℝ) (P' := Fin fe.m → ℝ) (Y := Fin b.n → ℝ) (Y' := Fin fe.n → ℝ) (C := C) hn
    (hk.trans (le_max_left k ‖pe.sol‖))
  obtain ⟨Tb, -, hTb⟩ := hpb η hη
  obtain ⟨Te, -, hTe⟩ := hpe η hη
  obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hm.tendsto_atBot j)).eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  obtain ⟨S, hSb, hSe, hSa, hSt⟩ : ∃ S, Tb ≤ S ∧ Te ≤ S ∧ |a| ≤ S ∧ -S ≤ t₀ :=
    ⟨max (max Tb Te) (max |a| (-t₀)), le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
      neg_le.1 (le_max_of_le_right (le_max_right _ _))⟩
  refine ⟨2 * (S + L₁ + 1), ?_⟩
  filter_upwards [hTb, hmx, hr.eventually hC, eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hB j)).eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with x hx hx' hCx hn'
  obtain ⟨pb, hpbT⟩ := hx
  refine ⟨pb.isFraming hx'.linearised, fun c hc => ?_⟩
  obtain ⟨p', hp'⟩ : ∃ p' : GluingPiece e n d (fun _ => F (r x) (-a))
      (switchTerm (BoundedContinuousFunction.const ℝ (Xm 0))
        (BoundedContinuousFunction.const ℝ (Xm 1)) 0) fe (Fin fe.m → ℝ) (Fin fe.n → ℝ),
      p'.IsTight (max k ‖pe.sol‖) η (-S) S := by
    rw [hl (r x) (-a) le_rfl]
    exact ⟨pe, hTe.mono (le_max_right _ _) le_rfl (by linarith) hSe⟩
  have hBd : ∀ j t, ‖B x j t - B₀ j t‖ ≤ ε / 2 := fun j t =>
    ((B x j - B₀ j).norm_coe_le_norm t).trans (hn' j)
  obtain ⟨q, -⟩ := hglue (B := B x) pb p' hx'.rest hCx hη.le le_rfl
    (hpbT.mono (le_max_left _ _) le_rfl (by linarith) hSb) hp' hSa
    (fun t ht j => by
      linarith [norm_sub_le_norm_sub_add_norm_sub (B x j t) (B₀ j t) (Xm j), hBd j t,
        ht₀ t (ht.trans hSt) j])
    (fun t => by rw [sub_self, norm_zero]; exact hε.le) hc
  exact q.isFraming (hx'.switched c)

/-- **Long after the centre, for nearby frames.**  A framing of the complex linear operator of a
model and one of its late end glue for all models along nearby frames with nearby terms. -/
theorem exists_isFraming_late_frames
    (h₀ : IsReadOperator e (F s₀) 0 d (pathOperator L fun _ => 1) Z₀)
    (h₁ : IsReadOperator e (F s₀) (n + 1) d (pathOperator L fun _ => 1) Z₁)
    (hZx : ∀ᶠ x in l, IsReadOperator e (F (r x)) 0 d (pathOperator (Lx x) fun _ => 1) (Z x))
    (hb : b.IsFraming (pathOperator L fun _ => 1) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hfe : fe.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    ∃ R, ∀ᶠ x in l, b.IsFraming (pathOperator (Lx x) fun _ => 1) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) ∧
      ∀ c, R ≤ c → (b.append (fe.transport (shift c) (shift (-c)))).IsFraming
        (switchOperator (Lx x) (0, c)) (orientationSubmodule e) (orientationSubmodule e)
        (evalForms M) := by
  have hlate := hm.late
  rw [hu s₀ a le_rfl] at hlate
  obtain ⟨pe, -, -, hpe⟩ := exists_gluingPiece hlate hre hfe
  obtain ⟨k, hk, hpb⟩ := exists_gluingPieces_family F hF (s₀ := s₀) (R := a)
    (fun q t ht => (hu q t ht).trans (hu s₀ a le_rfl).symm)
    (fun q t ht => (hl q t ht).trans (hl s₀ (-a) le_rfl).symm) hr hn h₀ hm.complexLinear h₁ hZx
    (hmx.mono fun x hx => hx.complexLinear) hZ (hB 1) hrb hrb₁ hb
  obtain ⟨C, -, hC⟩ := exists_isFrameBound_family hF (R := a)
    (fun q t ht => (hl q t ht).trans (hl q _ le_rfl).symm)
    (fun q t ht => (hu q t ht).trans (hu q _ le_rfl).symm) hn s₀
  obtain ⟨L₁, ε, η, hL₁, hε, hη, hglue⟩ := exists_switchedPiece_late (e := e) (n := n) (d := d)
    (P := Fin b.m → ℝ) (P' := Fin fe.m → ℝ) (Y := Fin b.n → ℝ) (Y' := Fin fe.n → ℝ) (C := C) hn
    (hk.trans (le_max_left k ‖pe.sol‖))
  obtain ⟨Tb, -, hTb⟩ := hpb η hη
  obtain ⟨Te, -, hTe⟩ := hpe η hη
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hm.tendsto_atTop j)).eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  obtain ⟨S, hSb, hSe, hSa, hSt⟩ : ∃ S, Tb ≤ S ∧ Te ≤ S ∧ |a| ≤ S ∧ t₀ ≤ S :=
    ⟨max (max Tb Te) (max |a| t₀), le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  refine ⟨2 * (S + L₁ + 1), ?_⟩
  filter_upwards [hTb, hmx, hr.eventually hC, eventually_all.2 fun j =>
    (tendsto_iff_norm_sub_tendsto_zero.1 (hB j)).eventually
      (ge_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with x hx hx' hCx hn'
  obtain ⟨pb, hpbT⟩ := hx
  refine ⟨pb.isFraming hx'.complexLinear, fun c hc => ?_⟩
  obtain ⟨p', hp'⟩ : ∃ p' : GluingPiece e n d (fun _ => F (r x) a)
      (switchTerm (BoundedContinuousFunction.const ℝ (Xp 0))
        (BoundedContinuousFunction.const ℝ (Xp 1)) 0) fe (Fin fe.m → ℝ) (Fin fe.n → ℝ),
      p'.IsTight (max k ‖pe.sol‖) η (-S) S := by
    rw [hu (r x) a le_rfl]
    exact ⟨pe, hTe.mono (le_max_right _ _) le_rfl (by linarith) hSe⟩
  have hBd : ∀ j t, ‖B x j t - B₀ j t‖ ≤ ε / 2 := fun j t =>
    ((B x j - B₀ j).norm_coe_le_norm t).trans (hn' j)
  obtain ⟨q, -⟩ := hglue (B := B x) pb p' hx'.rest hCx hη.le le_rfl
    (hpbT.mono (le_max_left _ _) le_rfl (by linarith) hSb) hp' hSa
    (fun t ht j => by
      linarith [norm_sub_le_norm_sub_add_norm_sub (B x j t) (B₀ j t) (Xp j), hBd j t,
        ht₀ t (hSt.trans ht) j])
    (fun t => by rw [sub_self, norm_zero]; exact hε.le) hc
  exact q.isFraming (hx'.switched c)

end Family

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'}

/-- **Uniformity along moving frames**, as the switch theory asks. -/
theorem exists_uniform_movingFrames {F : ℝ → ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    {η : ℝ → P.Element} {η' : ℝ → P'.Element} {a : ℝ}
    (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 i j)
    (ha : 0 ≤ a) (hFe : ∀ s t, a ≤ |t| → F s t = e)
    (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    {α β : Form M} {r : ℝ → ℝ} (hr : ContinuousOn r (Icc (0 : ℝ) 1)) {B : ℝ → ℝ → Form M}
    (hB : IsEndCurve e α β B) (hα : IsConnection α) (hβ : IsConnection β)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    {fα fβ b c : Border (PairPath M) (PairPath M)}
    (hfα : fα.IsFraming (endOperator P π α) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hfβ : fβ.IsFraming (endOperator P π β) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hb : IsPathFraming e (fun t => pathOperatorAt e (F (r σ)) G t (B σ t)) b)
    (hc : IsPathComplexFraming e (fun t => pathOperatorAt e (F (r σ)) G t (B σ t)) c) :
    ∃ R, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ,
      IsPathFraming e (fun t => pathOperatorAt e (F (r τ)) G t (B τ t)) b ∧
        IsPathComplexFraming e (fun t => pathOperatorAt e (F (r τ)) G t (B τ t)) c ∧
        IsGluedFraming e (fun t => pathOperatorAt e (F (r τ)) G t (B τ t)) b fα (switchEarly R) ∧
        IsGluedFraming e (fun t => pathOperatorAt e (F (r τ)) G t (B τ t)) c fβ
          (switchLate R) := by
  have hFs : ∀ q i j, IsSmoothFamily fun t x => e.transition (F q t) x i j :=
    fun q i j => isSmoothFamily_transition_family F hF q i j
  obtain ⟨k, m, ψ, Q, N, hceq, hQ, hcf⟩ := id hc
  obtain ⟨d, ⟨⟨⟨⟨⟨h2, h3⟩, db⟩, db₁⟩, dc⟩, dc₁⟩, dα, dβ⟩ := ((((((
    (exists_movingPathModels hF ha hFe hη hη' hπ hπ' hG hr hB hα hβ hinjα hinjβ
      (le_refl 2)).and
    (exists_movingPathModels hF ha hFe hη hη' hπ hπ' hG hr hB hα hβ hinjα hinjβ
      (show 2 ≤ 2 + 1 by norm_num))).and
    (eventually_exists_isBorderReading le_rfl b hb.2.1 hb.2.2.1)).and
    (eventually_exists_isBorderReading (show 2 ≤ 2 + 1 by norm_num) b hb.2.1 hb.2.2.1)).and
    (eventually_exists_isBorderReading le_rfl c hcf.1 hcf.2.1)).and
    (eventually_exists_isBorderReading (show 2 ≤ 2 + 1 by norm_num) c hcf.1 hcf.2.1)).and
    ((eventually_exists_isBorderReading le_rfl fα hfα.1 hfα.2.1).and
      (eventually_exists_isBorderReading le_rfl fβ hfβ.1 hfβ.2.1))).exists
  obtain ⟨Xm, Xp, Bm, Bz, hm, hcont⟩ := h2
  obtain ⟨_, _, Bm₃, _, hm₃, -⟩ := h3
  let z₀ : Icc (0 : ℝ) 1 := ⟨σ, hσ⟩
  let π₀ : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  have hπ₀ : Tendsto π₀ (𝓝[Icc (0 : ℝ) 1] σ) (𝓝 z₀) :=
    ((continuous_projIcc (h := zero_le_one)).tendsto' σ z₀
      (projIcc_of_mem zero_le_one hσ)).mono_left nhdsWithin_le_nhds
  have hrσ : Tendsto r (𝓝[Icc (0 : ℝ) 1] σ) (𝓝 (r σ)) := hr σ hσ
  have hl : ∀ q t, t ≤ -max a 1 → F q t = e := fun q t ht =>
    hFe q t (le_abs.2 (.inr (by linarith [le_max_left a 1])))
  have hu : ∀ q t, max a 1 ≤ t → F q t = e := fun q t ht =>
    hFe q t (((le_max_left a 1).trans ht).trans (le_abs_self t))
  have hmx : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ, IsSwitchModel e 2 d
      (fun t => pathOperatorAt e (F (r τ)) G t (B τ t)) (endOperator P π α) (endOperator P π β)
      (F (r τ)) (max a 1) (Bm (π₀ τ)) Xm Xp :=
    eventually_nhdsWithin_of_forall fun τ hτ => by
      simp only [π₀, projIcc_of_mem zero_le_one hτ]
      exact (hm ⟨τ, hτ⟩).1
  have hzx : ∀ j : Fin 2, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ, IsReadOperator e (F (r τ)) 0 d
      (pathOperator (fun t => pathOperatorAt e (F (r τ)) G t (B τ t)) fun _ => ((j : ℕ) : ℝ))
      (Bz (π₀ τ) j) := fun j => eventually_nhdsWithin_of_forall fun τ hτ => by
    simp only [π₀, projIcc_of_mem zero_le_one hτ]
    exact (hm ⟨τ, hτ⟩).2 j
  have hBt : ∀ j, Tendsto (fun τ => Bm (π₀ τ) j) (𝓝[Icc (0 : ℝ) 1] σ) (𝓝 (Bm z₀ j)) :=
    fun j => ((hcont j).1.tendsto z₀).comp hπ₀
  have hrest := (hm z₀).1.rest
  obtain ⟨_, _, hrb⟩ := db _ _ hrest
  obtain ⟨_, _, hrb₁⟩ := db₁ _ _ hrest
  obtain ⟨_, _, hrc⟩ := dc _ _ hrest
  obtain ⟨_, _, hrc₁⟩ := dc₁ _ _ hrest
  obtain ⟨_, _, hrα⟩ := dα (fun _ => e) 0 (isRestingPath_frame _)
  obtain ⟨_, _, hrβ⟩ := dβ (fun _ => e) 0 (isRestingPath_frame _)
  obtain ⟨R₁, hR₁⟩ := exists_isFraming_early_frames hF hl hu hrσ le_rfl (hm z₀).1 hmx hBt
    (((hcont 0).2.tendsto z₀).comp hπ₀) hrb hrb₁ hrα (by simpa using (hm z₀).2 0)
    (hm₃ z₀).1.linearised ((hzx 0).mono fun τ h => by simpa using h) hb.2 hfα
  obtain ⟨R₂, hR₂⟩ := exists_isFraming_late_frames hF hl hu hrσ le_rfl (hm z₀).1 hmx hBt
    (((hcont 1).2.tendsto z₀).comp hπ₀) hrc hrc₁ hrβ (by simpa using (hm z₀).2 1)
    (hm₃ z₀).1.complexLinear ((hzx 1).mono fun τ h => by simpa using h) hcf hfβ
  refine ⟨max R₁ R₂, ?_⟩
  filter_upwards [hR₁, hR₂, self_mem_nhdsWithin] with τ h₁ h₂ hτ
  have hLx : IsLocallyFramed e fun t => pathOperatorAt e (F (r τ)) G t (B τ t) :=
    isLocallyFramed_pathOperatorAt (hFs _) ha (hFe _) hη hη' hπ hπ' hG (hB.1 τ hτ) hα hβ hinjβ
  have hMx : HasSwitchModels e (fun t => pathOperatorAt e (F (r τ)) G t (B τ t))
      (endOperator P π α) (endOperator P π β) := fun n hn => by
    obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_pathOperatorAt (hFs (r τ)) ha (hFe _) hη hη' hπ
      hπ' hG hα hβ hinjα hinjβ
    exact eventually_small_weight hg fun d hd => ⟨_, max a 1, hmod d hd n hn _ (hB.1 τ hτ)⟩
  refine ⟨⟨hb.1, h₁.1⟩, ⟨k, m, ψ, Q, N, hceq, hQ, h₂.1⟩, ?_, ?_⟩
  · exact isGluedFraming_of_framings hLx hMx fun p (hp : p.2 + max R₁ R₂ ≤ p.1) =>
      isFraming_gluedBorder_of_centred (h₁.2 _ (by linarith [le_max_left R₁ R₂]))
  · exact isGluedFraming_of_framings hLx hMx fun p (hp : p.1 + max R₁ R₂ ≤ p.2) =>
      isFraming_gluedBorder_of_centred (h₂.2 _ (by linarith [le_max_right R₁ R₂]))

end FarTopology.InstantonClosed

end
