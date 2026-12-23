/-
Termination of the hierarchy of taut pieces in any three-manifold.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Bound
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Cores
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GoodStep
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChildRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetInjective

/-!
# The descent along good sheets

A taut piece into which discs retreat from the manifold and which holds a chain of stages has
cores, so a class that is not null on the edge of any core.  A good sheet of this class has
children into which discs retreat, and a chain in a child moves into a core, to which the class
adds one more stage: so chains get shorter along the hierarchy.  As their length is bounded, what
holds for pieces without stages and passes back along good sheets holds for every such piece.

## Main results

* `Canon.Chartwise.IsStageChain.exists_cons`
* `Canon.Sutured.Piece.exists_descending_sheet`
* `Canon.Sutured.Piece.IsTaut.induction_hierarchy`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A stage is put before a chain in its open part, with a map to the circle that has a lift on the
first stage and none on its own edge. -/
theorem IsStageChain.exists_cons {k : N → ℝ} {s : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ}
    (hc : IsStageChain univ s g n) (hk : IsStage univ k)
    (hsk : {x | 0 ≤ s 0 x} ⊆ {x | 0 < k x}) {φ : N → Circle}
    (hφ : ContinuousOn φ {x | 0 ≤ k x}) (hl : Sutured.HasLiftOn φ {x | 0 ≤ s 0 x})
    (hno : ¬ Sutured.HasLiftOn φ {x | k x = 0}) :
    ∃ s' g', IsStageChain univ s' g' (n + 1) ∧ s' 0 = k := by
  refine ⟨fun j => Nat.rec k (fun i _ => s i) j, fun j => Nat.rec φ (fun i _ => g i) j, ?_, rfl⟩
  exact
    { isCompactSide := fun j hj => by
        cases j with
        | zero => exact hk.isCompactSide
        | succ i => exact hc.isCompactSide i (by omega)
      isConnected := fun j hj => by
        cases j with
        | zero => exact hk.isConnected
        | succ i => exact hc.isConnected i (by omega)
      zero_subset := subset_univ _
      nested := fun j hj => by
        cases j with
        | zero => exact hsk
        | succ i => exact hc.nested i (by omega)
      exists_disc_in_edge := fun j hj f hf hfO hfz => by
        cases j with
        | zero =>
          exact hk.discsRetreat.trans hk.hasInjectiveEdge.discsRetreat (fun x hx => Eq.ge hx) f hf
            hfO hfz
        | succ i => exact hc.exists_disc_in_edge i (by omega) f hf hfO hfz
      not_sphere := fun j hj => by
        cases j with
        | zero => exact hk.not_sphere
        | succ i => exact hc.not_sphere i (by omega)
      continuousOn := fun j hj => by
        cases j with
        | zero => exact hφ
        | succ i => exact hc.continuousOn i (by omega)
      exists_lift_rim := fun j hj f hf hfO hfS => by
        cases j with
        | zero => exact hk.discsRetreat.exists_lift_rim hφ hf hfO hfS
        | succ i => exact hc.exists_lift_rim i (by omega) f hf hfO hfS
      exists_lift_succ := fun j hj => by
        cases j with
        | zero => exact hl
        | succ i => exact hc.exists_lift_succ i (by omega)
      not_exists_lift_edge := fun j hj => by
        cases j with
        | zero => exact hno
        | succ i => exact hc.not_exists_lift_edge i (by omega) }

end Canon.Chartwise

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] {P Q : Piece N}

/-- The side of the piece holds a chain of stages of length `n`. -/
def HasChain (P : Piece N) (n : ℕ) : Prop :=
  ∃ s g, Chartwise.IsStageChain univ s g n ∧ {x | 0 ≤ s 0 x} ⊆ P.side

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N] in
/-- A piece fills nothing along a sheet if the piece cut along it does not. -/
theorem IsChild.filled_eq_empty {φ : N → ℂ} (hc : P.IsChild φ Q) (hf : P.filled = ∅) :
    Q.filled = ∅ := by
  obtain ⟨ε, hc⟩ := hc
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨y, -, hy | ⟨-, c, -, -, -, -, hc1, -⟩⟩ := (hc.2.2.2.2 x (Q.filled_subset hx)).1 hx
  · exact notMem_empty y (hf ▸ hy)
  · exact notMem_empty _ (hf ▸ hc1 1)

omit [T2Space N] [SigmaCompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [ConnectedSpace N] in
/-- Away from the sheet a sheet map has a lift. -/
private theorem hasLiftOn_of_ne_one {φ : N → ℂ} {ψ : N → Circle} {S : Set N}
    (hφ : ContinuousOn φ S) (hψ : ∀ x ∈ S, (ψ x : ℂ) = φ x) (hne : ∀ x ∈ S, φ x ≠ 1) :
    HasLiftOn ψ S := by
  refine ⟨fun x => Complex.arg (-φ x) + Real.pi, ?_, fun x hx => Subtype.ext ?_⟩
  · refine ContinuousOn.add (fun x hx => ?_) continuousOn_const
    refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt (f := fun y => -φ y)
      ((hφ x hx).neg)
    have hn : ‖φ x‖ = 1 := hψ x hx ▸ Circle.norm_coe _
    refine Complex.mem_slitPlane_iff.2 (or_iff_not_imp_right.2 fun him => ?_)
    simp only [Complex.neg_im, neg_ne_zero, not_not] at him
    simp only [Complex.neg_re, Left.neg_pos_iff]
    rcases lt_or_ge (φ x).re 0 with hlt | hge
    · exact hlt
    refine absurd ?_ (hne x hx)
    have h2 := Complex.sq_norm (φ x)
    rw [hn, Complex.normSq_apply, him] at h2
    exact Complex.ext (by nlinarith [Complex.one_re]) (by simpa using him)
  · rw [hψ x hx, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I]
    have h := Complex.norm_mul_exp_arg_mul_I (-φ x)
    rw [norm_neg, show ‖φ x‖ = 1 from hψ x hx ▸ Circle.norm_coe _, Complex.ofReal_one,
      one_mul] at h
    rw [h, mul_neg_one, _root_.neg_neg]

/-- A taut piece, with a stage inside and discs retreating into it from the manifold, has a good
sheet along which chains of stages get shorter and discs still retreat into the children, which
are taut with sutures on every component of their edges. -/
theorem exists_descending_sheet (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hE : P.HasEdgeSutures) (hf : P.filled = ∅) (hr : Chartwise.DiscsRetreat univ P.side)
    (hne : P.side ≠ univ) {n : ℕ} (hch : P.HasChain n) :
    ∃ φ, IsGoodSheet P φ ∧ P.IsStepSheet φ ∧ P.HasNoCoherentLeaf φ ∧ P.HasReachingRim φ ∧
      ∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.HasEdgeSutures ∧ Q.filled = ∅ ∧
        Chartwise.DiscsRetreat univ Q.side ∧ Q.side ≠ univ ∧
        ∀ k, Q.HasChain k → P.HasChain (k + 1) := by
  classical
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation O
  obtain ⟨s, gs, hs, hsP⟩ := hch
  obtain ⟨ι, c, hc, hext, hedge, hpush⟩ :=
    P.isCompactSide.hasCores hP.spheresBoundBalls hr hne
  obtain ⟨i₀, -⟩ := hpush s gs n (fun _ => 1) hs hsP continuousOn_const
    ⟨fun _ => 0, continuousOn_const, fun x _ => Circle.exp_zero⟩
  choose gi hgi hgno using fun i => (hc i).1.isCompactSide.exists_circleMap_no_lift_edge O
    (hc i).1.isConnected (hc i).1.nonempty_edge (hc i).1.not_sphere
  obtain ⟨G, hG, hGlift⟩ := hext gi hgi
  -- a map with the lifts of the class has none on the edge of a core
  have hnocore : ∀ ψ : N → Circle, ContinuousOn ψ P.side →
      HasLiftOn (fun x => ψ x / G x) P.edge → ∀ i, ¬ HasLiftOn ψ {x | c i x = 0} :=
    fun ψ hψ hl i hli => hgno i <| by
      obtain ⟨a, ha, hag⟩ := hedge _ (hψ.div' hG) hl i
      obtain ⟨b, hb, hbg⟩ := (hGlift i).mono fun x (hx : c i x = 0) => show 0 ≤ c i x from hx.ge
      obtain ⟨θ, hθ, hθg⟩ := hli
      refine ⟨fun x => θ x - a x - b x, (hθ.sub ha).sub hb, fun x hx => ?_⟩
      simp only [Circle.exp_sub, hθg x hx, hag x hx, hbg x hx, Pi.div_apply, div_div_cancel]
  have hGE : ¬ HasLiftOn G P.edge := fun hl => hnocore 1 continuousOn_const (by
    obtain ⟨θ, hθ, hθg⟩ := hl
    exact ⟨fun x => -θ x, hθ.neg, fun x hx => by simp [Circle.exp_neg, hθg x hx]⟩) i₀
      ⟨fun _ => 0, continuousOn_const, fun x _ => Circle.exp_zero⟩
  -- the piece is no ball
  have hns : ∀ x ∈ P.edge, IsEmpty (connectedComponentIn P.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => ⟨fun q => by
    obtain ⟨δ, hδ, hp⟩ := P.isCompactSide.exists_push
    obtain ⟨s', g', hs', hs'P, -⟩ := (hp δ hδ.le le_rfl).exists_chain hs hsP
      (φ := fun _ => 1) continuousOn_const
      ⟨fun _ => 0, continuousOn_const, fun x _ => Circle.exp_zero⟩
    exact hs'.not_subset_ball P.isCompactSide P.isConnected hP.spheresBoundBalls hx ⟨q⟩
      fun y hy => hδ.trans (hs'P hy)⟩
  obtain ⟨x₀, hx₀⟩ : P.edge.Nonempty :=
    P.isCompactSide.nonempty_edge P.isConnected.nonempty hne
  obtain ⟨φ, hgood, hstep, hleaf, hreach, ⟨L, hL, hLG⟩, hchild⟩ :=
    exists_isGoodSheet_of_not_hasLiftOn_edge O hP hE ((hE x₀ hx₀).mono inter_subset_right)
      (not_hasFilledSphere_of_isEmpty_sphere hN hf hns)
      (noTrivialCircle_sutures_of_isEmpty_sphere hN hP hns) hG
      ⟨fun _ => 0, continuousOn_const, by simp [hf]⟩ hGE
  refine ⟨φ, hgood, hstep, hleaf, hreach, fun Q hQ => ?_⟩
  obtain ⟨hQt, hQE⟩ := hchild Q hQ
  have hQne : Q.sutures.Nonempty ∧ Q.side ≠ univ := by
    obtain ⟨ε, hε⟩ := hQ
    have hu : Q.side ≠ univ := fun hu => by
      obtain ⟨hpos, -⟩ := hε.side_subset (hu ▸ mem_univ x₀)
      exact (show 0 < P.height x₀ from hpos).ne' hx₀
    obtain ⟨y, hy⟩ := Q.isCompactSide.nonempty_edge Q.isConnected.nonempty hu
    exact ⟨(hQE y hy).mono inter_subset_right, hu⟩
  have hsubP : Q.side ⊆ P.side := by
    obtain ⟨ε, hε⟩ := hQ
    exact fun x hx => le_of_lt (show 0 < P.height x from (hε.side_subset hx).1)
  have hinj := hgood.1.injective_fundamentalGroup_sheet hN hP
    ((hE x₀ hx₀).mono inter_subset_right) hgood.2.2.1 (fun Q' hQ' => (hchild Q' hQ').1)
    fun Q' hQ' => by
      obtain ⟨ε, hε⟩ := hQ'
      obtain ⟨y, hy⟩ := Q'.isCompactSide.nonempty_edge Q'.isConnected.nonempty fun hu => by
        obtain ⟨hpos, -⟩ := hε.side_subset (show x₀ ∈ Q'.side from hu.symm.subset (mem_univ x₀))
        exact (show 0 < P.height x₀ from hpos).ne' hx₀
      exact ((hchild Q' ⟨ε, hε⟩).2 y hy).mono inter_subset_right
  refine ⟨hQt, hQE, hQ.filled_eq_empty hf,
    hr.trans (IsChild.discsRetreat hgood.1 hinj hQ) hsubP, hQne.2, ?_⟩
  rintro k ⟨t, gt, ht, htQ⟩
  -- the sheet as a map to the circle
  let ψ : N → Circle := fun x =>
    if hx : ‖φ x‖ = 1 then ⟨φ x, mem_sphere_zero_iff_norm.2 hx⟩ else 1
  have hψ : ∀ x ∈ P.side, (ψ x : ℂ) = φ x := fun x hx => by
    simp [ψ, hgood.1.norm_eq_one x hx]
  have hψc : ContinuousOn ψ P.side := continuousOn_iff_continuous_domRestrict.2
    (continuous_induced_rng.2 ((hgood.1.contMDiff.continuous.comp continuous_subtype_val).congr
      fun x => (hψ x x.2).symm))
  have hlE : HasLiftOn (fun x => ψ x / G x) P.edge := ⟨L, hL, fun x hx => Subtype.ext (by
    rw [Circle.coe_div, hψ x (edge_subset_side hx), hLG x hx,
      mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)])⟩
  have hlQ : HasLiftOn ψ Q.side := hasLiftOn_of_ne_one hgood.1.contMDiff.continuous.continuousOn
    (fun x hx => hψ x (hsubP hx)) fun x hx h1 => by
      obtain ⟨ε, hε⟩ := hQ
      exact (hε.side_subset hx).2 ⟨hsubP hx, h1⟩
  obtain ⟨i, t', gt', ht', ht'i, hl'⟩ := hpush t gt k ψ ht (htQ.trans hsubP) hψc (hlQ.mono htQ)
  obtain ⟨u, gu, hu, hu0⟩ := ht'.exists_cons (hc i).1 ht'i (hψc.mono (hc i).2) hl'
    (hnocore ψ hψc hlE i)
  exact ⟨u, gu, hu, hu0 ▸ (hc i).2⟩

/-- In an oriented connected manifold in which spheres bound balls, what holds for the taut pieces
with sutures on every component of the edge, none to fill, discs retreating into them and no stage
inside, and passes back along good sheets from the children, holds for all such pieces. -/
theorem IsTaut.induction_hierarchy (O : ManifoldOrientation (𝓡 3) N)
    (hB : Chartwise.SpheresBoundBalls (univ : Set N)) {C : Piece N → Prop}
    (base : ∀ P : Piece N, P.IsTaut → P.HasEdgeSutures → P.filled = ∅ → P.side ≠ univ →
      Chartwise.DiscsRetreat univ P.side → (∀ n, ¬ P.HasChain n) → C P)
    (step : ∀ (P : Piece N) (φ : N → ℂ), P.IsTaut → P.HasEdgeSutures → P.filled = ∅ →
      IsGoodSheet P φ → P.IsStepSheet φ → P.HasNoCoherentLeaf φ → P.HasReachingRim φ →
      (∀ Q, P.IsChild φ Q → Q.IsTaut ∧ Q.HasEdgeSutures ∧ C Q) → C P)
    (hP : P.IsTaut) (hE : P.HasEdgeSutures) (hf : P.filled = ∅) (hne : P.side ≠ univ)
    (hr : Chartwise.DiscsRetreat univ P.side) : C P := by
  obtain ⟨L, hL⟩ := Chartwise.exists_forall_length_le hB P.isCompact_side
  suffices H : ∀ (m : ℕ) (P : Piece N), P.IsTaut → P.HasEdgeSutures → P.filled = ∅ →
      P.side ≠ univ → Chartwise.DiscsRetreat univ P.side → (∀ n, P.HasChain n → n < m) → C P from
    H (L + 1) P hP hE hf hne hr fun n ⟨s, g, hs, hsP⟩ => Nat.lt_succ_of_le (hL s g n hs hsP)
  intro m
  induction m with
  | zero =>
    exact fun P hP hE hf hne hr hm =>
      base P hP hE hf hne hr fun n hn => (Nat.not_lt_zero n) (hm n hn)
  | succ m ih =>
    intro P hP hE hf hne hr hm
    by_cases hch : ∃ n, P.HasChain n
    · obtain ⟨n, hn⟩ := hch
      obtain ⟨φ, hgood, hstep, hleaf, hreach, hchild⟩ :=
        exists_descending_sheet O hP hE hf hr hne hn
      refine step P φ hP hE hf hgood hstep hleaf hreach fun Q hQ => ?_
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hchild Q hQ
      exact ⟨h1, h2, ih Q h1 h2 h3 h5 h4 fun k hk => Nat.lt_of_succ_lt_succ (hm _ (h6 k hk))⟩
    · exact base P hP hE hf hne hr (not_exists.1 hch)

end Canon.Sutured.Piece

end
