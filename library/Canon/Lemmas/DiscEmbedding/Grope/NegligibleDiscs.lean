import Canon.Lemmas.DiscEmbedding.Good.SquareKill
import Canon.Lemmas.DiscEmbedding.Grope.DualMeridians
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Chart

/-!
# Discs with dual tori become negligible by finitely many commutations

For plumbed discs whose rims miss an open set `W` and whose traces there are connected, with dual
tori in `W`, one meridian of each disc meeting `W` lies in the commutator subgroup of the kernel of
`π₁` of the complement.  So finitely many meridian classes at
one point of each disc suffice: when the discs are moved inside a compact set off these points so
that these classes commute, the discs become negligible in `W`, and low dual tori, which avoid
the compact set, are dual tori of the new discs.  Discs attached to a closed set `X` are the case
of the interior off `X`.

## Main results

* `DiscEmbedding.DualTori.nonempty_of_isMovedIn`: dual tori persist.
* `DiscEmbedding.PlumbedDiscs.exists_meridianClasses`: the classes whose commutation suffices.
* `DiscEmbedding.DualTori.exists_meridianClasses`: the same for discs attached to `X`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff unitInterval commutatorElement
open FundamentalGroup (RepresentsLoop circleLoop circleClass fundamentalGroupMulEquivOfPath
  fromPath)

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D D' : PlumbedDiscs J M ι} {X K : Set M}

/-- **Dual tori persist** when the discs move inside a compact set off `X`. -/
theorem DualTori.nonempty_of_isMovedIn (DT : DualTori J X D) (h : D.IsMovedIn D' K)
    (hK : IsCompact K) (hKY : K ⊆ J.interior M \ X) : Nonempty (DualTori J X D') := by
  obtain ⟨N, hN⟩ := DT.thin K hKY hK
  -- below the moved part nothing changes
  have hdisc : ∀ i j z (w : ℂ), w.re < N →
      (DT.torus i (z, w) ∈ D'.disc j ↔ DT.torus i (z, w) ∈ D.disc j) := fun i j z w hw => by
    have hoff := hN i z w hw
    constructor <;> rintro ⟨x, hx, he⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      rcases h.core j x (mem_closedBall_zero_iff.1 hx) with e | ⟨m, m'⟩
    exacts [e.symm.trans he, absurd (he ▸ m') hoff, e.trans he, absurd (he ▸ m) hoff]
  exact DT.nonempty_of_low (fun i j z w hw hm => (hdisc i j z w hw).1 hm)
    fun i w hw hm => (hdisc i i 0 w hw).2 hm

namespace PlumbedDiscs

variable [IsManifold J ∞ M]

omit [IsManifold J ∞ M] in
/-- The circles of all radii up to that of a meridian represent what the meridian does. -/
theorem IsMeridian.isMeridianClass {W : Set M} {i : ι} {x : ℂ} {ρ : ℝ}
    (hm : D.IsMeridian Wᶜ i x ρ) {b y : ↥(W \ D.support)} {μ : Path b b}
    (hμ : D.IsMeridianLoop i x ρ μ) (γ : Path b y) {a : FundamentalGroup ↥(W \ D.support) y}
    (ha : IsConj (fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk μ))) a) :
    D.IsMeridianClass W i x a := by
  have hdom : ∀ z : ℂ, ‖z‖ ≤ ρ → (x, z) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun z hz =>
    ⟨mem_ball_zero_iff.2 (hm.norm_lt.trans one_lt_two),
      mem_ball_zero_iff.2 (hz.trans_lt hm.radius_mem.2)⟩
  have hmem : ∀ z : ℂ, ‖z‖ ≤ ρ → z ≠ 0 → D.toFun i (x, z) ∈ W \ D.support :=
    fun z hz h0 => ⟨not_not.1 (hm.notMem z hz), hm.notMem_support z hz h0⟩
  refine ⟨not_not.1 (hm.notMem 0 (by simpa using hm.radius_mem.1.le)), ρ, hm.radius_mem.1,
    fun r hr hrρ => ?_⟩
  let rad : I → ℝ := fun s => (1 - (s : ℝ)) * ρ + (s : ℝ) * r
  have hrad : ∀ s, 0 < rad s ∧ rad s ≤ ρ := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    constructor
    · rcases h0.eq_or_lt with h | h <;> nlinarith [hm.radius_mem.1]
    · nlinarith
  have hnorm : ∀ s (z : Circle), ‖(rad s : ℂ) * z‖ ≤ ρ ∧ (rad s : ℂ) * z ≠ 0 := fun s z =>
    ⟨by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hrad s).1]; exact (hrad s).2,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (hrad s).1.ne') z.coe_ne_zero⟩
  have hcont : Continuous fun p : I × Circle => D.toFun i (x, (rad p.1 : ℂ) * (p.2 : ℂ)) :=
    (D.contMDiffOn i).continuousOn.comp_continuous
      (f := fun p : I × Circle => (x, (rad p.1 : ℂ) * (p.2 : ℂ))) (by fun_prop)
      fun p => hdom _ (hnorm p.1 p.2).1
  let H : C(I × Circle, ↥(W \ D.support)) :=
    ⟨fun p => ⟨D.toFun i (x, (rad p.1 : ℂ) * p.2), hmem _ (hnorm p.1 p.2).1 (hnorm p.1 p.2).2⟩,
      hcont.subtype_mk _⟩
  let at' : I → C(Circle, ↥(W \ D.support)) := fun s =>
    H.comp ((ContinuousMap.const _ s).prodMk (ContinuousMap.id _))
  refine ⟨at' 1, fun z => by simp [at', H, rad], ?_⟩
  have h0 : RepresentsLoop (fundamentalGroupMulEquivOfPath γ
      (fromPath (Path.Homotopic.Quotient.mk μ))) (at' 0) := by
    refine (FundamentalGroup.representsLoop_mulEquivOfPath_iff γ).2 ?_
    refine FundamentalGroup.representsLoop_fromPath μ _ fun t => Subtype.ext ?_
    rw [hμ t]
    show D.toFun i (x, ((rad 0 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ)) = _
    rw [Circle.coe_exp]
    simp [rad]
  refine (RepresentsLoop.of_homotopic h0 ?_).iff_isConj.2 ha
  exact ⟨{ toContinuousMap := H
           map_zero_left := fun z => rfl
           map_one_left := fun z => rfl }⟩

end PlumbedDiscs

variable [IsManifold J ∞ M] [T2Space M] [LocallyPathConnectedSpace M] [Finite ι]

/-- **The meridian classes whose commutation makes the traces negligible.**  The open set `W`
misses the rims and meets the discs in connected traces; each disc meeting it has a torus in `W`
at levels up to `0`, crossing the discs only over the lattice, in that disc, with curves
null-homotopic in `W`. -/
theorem PlumbedDiscs.exists_meridianClasses {W : Set M} (hW : IsOpen W)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W) (hc : IsPathConnected W)
    (htrace : ∀ i, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ W})
    (R : D.Meeting W → ℂ × ℂ → M) (hR : ∀ i, IsTube J gaussLattice (R i))
    (hRW : ∀ i z w, w.re ≤ 0 → R i (z, w) ∈ W)
    (hmem : ∀ i z w, w.re ≤ 0 → R i (z, w) ∈ D.support → z ∈ gaussLattice)
    (hdisc : ∀ i w, w.re ≤ 0 → R i (0, w) ∈ D.disc i.1)
    (hfst : ∀ i, IsNullIn W (R i) (Complex.I / 2) 1 0)
    (hsnd : ∀ i, IsNullIn W (R i) (1 / 2) Complex.I 0) (y : ↥(W \ D.support)) :
    ∃ (x : D.Meeting W → ℂ) (F : Finset (FundamentalGroup ↥(W \ D.support) y)),
      (∀ i, D.IsSimple i.1 (x i) ∧ D.toFun i.1 (x i, 0) ∈ W) ∧
      (∀ a ∈ F, ∃ i, D.IsMeridianClass W i.1 (x i) a) ∧
      ∀ {D' : PlumbedDiscs J M ι} {K : Set M}, D.IsMovedIn D' K → IsClosed K →
        K ∩ J.interior M ⊆ W → (∀ i, D.toFun i.1 (x i, 0) ∉ K) →
        ∀ {y' : ↥(W \ D'.support)}
          (φ : FundamentalGroup ↥(W \ D.support) y →* FundamentalGroup ↥(W \ D'.support) y'),
          (∀ i a, D.IsMeridianClass W i.1 (x i) a → D'.IsMeridianClass W i.1 (x i) (φ a)) →
            (∀ a ∈ F, ∀ b ∈ F, Commute (φ a) (φ b)) → IsNegligible W D'.support := by
  have hS := D.isPathConnected_diff_support_of_isOpen hW hrim hc
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  choose x ρ b μ hm hμ hcomm₀ using fun i => D.exists_meridian_mem_commutator hW hrim (hR i)
    (hRW i) (hmem i) (hdisc i) (hfst i) (hsnd i) hS y
  set γ := fun i => PathConnectedSpace.somePath (b i) y
  set m := fun i =>
    fundamentalGroupMulEquivOfPath (γ i) (fromPath (Path.Homotopic.Quotient.mk (μ i)))
  have hker := (D.surjective_map_diff_support_and_ker_of_isOpen hW hrim hc htrace y hm μ hμ γ).2
  obtain ⟨F, hF, hmemF⟩ := exists_finite_conjugates_mem_commutator (S := range m) m fun i => by
    have := hcomm₀ i (γ i)
    rwa [hker] at this
  have hxW : ∀ i, D.toFun i.1 (x i, 0) ∈ W := fun i =>
    not_not.1 ((hm i).notMem 0 (by simpa using (hm i).radius_mem.1.le))
  have hsimple : ∀ i, D.IsSimple i.1 (x i) := fun i => ⟨(hm i).norm_lt,
    fun z hz => ⟨((hm i).single z hz).1.symm, ((hm i).single z hz).2.symm⟩⟩
  refine ⟨x, F, fun i => ⟨hsimple i, hxW i⟩, fun a ha => ?_,
    fun {D' K} h hKc hKW hxK {y'} φ hφ hcomm => ?_⟩
  · obtain ⟨_, ⟨i, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 (hF ha)
    exact ⟨i, (hm i).isMeridianClass (hμ i) (γ i) hconj⟩
  -- the moved discs have the same traces
  have hdom : ∀ (E : PlumbedDiscs J M ι) i (x : ℂ), ‖x‖ ≤ 1 →
      E.toFun i (x, 0) ∈ J.interior M := fun E i x hx => E.mem_interior i _
    ⟨mem_ball_zero_iff.2 (hx.trans_lt one_lt_two), mem_ball_self E.radius_pos⟩
  have hiff : ∀ i (x : ℂ), ‖x‖ ≤ 1 → (D'.toFun i (x, 0) ∈ W ↔ D.toFun i (x, 0) ∈ W) :=
    fun i x hx => by
      rcases h.core i x hx with e | ⟨m₁, m₂⟩
      · rw [e]
      · exact iff_of_true (hKW ⟨m₂, hdom D' i x hx⟩) (hKW ⟨m₁, hdom D i x hx⟩)
  have hrim' : ∀ i x, ‖x‖ = 1 → D'.toFun i (x, 0) ∉ W := fun i x hx h' =>
    hrim i x hx ((hiff i x hx.le).1 h')
  have htrace' : ∀ i, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D'.toFun i (x, 0) ∈ W} := fun i => by
    convert htrace i using 1
    exact Set.ext fun x => and_congr_right fun hx => hiff i x hx.le
  refine D'.isNegligible_support_of_isOpen hW hrim' hc htrace' fun i' => ?_
  obtain ⟨z, hz, hzW⟩ := i'.2
  let i : D.Meeting W := ⟨i'.1, z, hz, (hiff _ z hz.le).1 hzW⟩
  obtain ⟨-, ε, hε, hcl⟩ := hφ i _ ((hm i).isMeridianClass (hμ i) (γ i) (IsConj.refl (m i)))
  obtain ⟨ε', hε', hmer⟩ := D'.exists_isMeridian_of_isOpen hW hrim' (hm i).norm_lt
    ((hiff _ _ (hm i).norm_lt.le).2 (hxW i))
    fun z hz => ⟨((h.isSimple (hsimple i) (hxK i)).2 z hz).1.symm,
      ((h.isSimple (hsimple i) (hxK i)).2 z hz).2.symm⟩
  obtain ⟨γ', hγ', hrep⟩ := hcl (min ε ε') (lt_min hε hε') (min_le_left _ _)
  rw [map_eq_one_of_mem_commutator_closure φ hcomm (hmemF i)] at hrep
  refine ⟨x i, min ε ε', γ' 1, circleLoop γ', hmer _ (lt_min hε hε') (min_le_right _ _),
    fun t => ?_, ?_⟩
  · show (γ' (Circle.exp (2 * Real.pi * t)) : M) = _
    rw [hγ', Circle.coe_exp]
    push_cast
    ring_nf
    rfl
  · exact (FundamentalGroup.representsLoop_circleClass γ').eq_one_iff_nullhomotopic.2
      (hrep.eq_one_iff_nullhomotopic.1 rfl)

/-- **The meridian classes of discs with dual tori** attached to a closed set. -/
theorem DualTori.exists_meridianClasses (DT : DualTori J X D) (hXc : IsClosed X)
    (hX : D.AttachedTo X) (hc : IsPathConnected (J.interior M \ X))
    (y : ↥((J.interior M \ X) \ D.support)) :
    ∃ (x : ι → ℂ) (F : Finset (FundamentalGroup ↥((J.interior M \ X) \ D.support) y)),
      (∀ i, D.IsSimple i (x i)) ∧ (∀ a ∈ F, ∃ i, D.IsMeridianClass (J.interior M \ X) i (x i) a) ∧
      ∀ {D' : PlumbedDiscs J M ι} {K : Set M}, D.IsMovedIn D' K → IsClosed K →
        Disjoint K X → (∀ i, D.toFun i (x i, 0) ∉ K) →
        ∀ {y' : ↥((J.interior M \ X) \ D'.support)}
          (φ : FundamentalGroup ↥((J.interior M \ X) \ D.support) y →*
            FundamentalGroup ↥((J.interior M \ X) \ D'.support) y'),
          PlumbedDiscs.KeepsLoops K φ → (∀ a ∈ F, ∀ b ∈ F, Commute (φ a) (φ b)) →
            IsNegligible (J.interior M \ X) D'.support := by
  have hmem : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ J.interior M \ X := fun i x hx => by
    obtain ⟨u, rfl⟩ := PlumbedDiscs.exists_planeParam_eq hx
    exact PlumbedDiscs.toFun_planeParam_mem hX i u
  have hall : ∀ i, ∃ x, ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ J.interior M \ X := fun i =>
    ⟨0, by simp, hmem i 0 (by simp)⟩
  obtain ⟨x, F, hx, hF, hneg⟩ := D.exists_meridianClasses
    ((J.isOpen_interior (n := ∞) (by simp)).sdiff hXc) hX.rim_notMem hc
    (fun i => by
      convert (convex_ball (0 : ℂ) 1).isPreconnected using 1
      ext z
      rw [mem_ball_zero_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hmem i z h⟩⟩)
    (fun i => DT.torus i.1) (fun i => DT.isTube i.1)
    (fun i z w _ => ⟨(DT.isTube i.1).mem_interior _, DT.notMem i.1 _⟩)
    (fun i => DT.mem_support i.1) (fun i => DT.mem_disc i.1)
    (fun i => DT.null_fst i.1) (fun i => DT.null_snd i.1) y
  refine ⟨fun i => x ⟨i, hall i⟩, F, fun i => (hx ⟨i, hall i⟩).1, fun a ha => ?_,
    fun {D' K} h hKc hKX hxK {y'} φ hφ => hneg h hKc
      (fun p hp => ⟨hp.2, disjoint_left.1 hKX hp.1⟩) (fun i => hxK i.1) φ
      fun i _ hi => hi.map h hKc (hx i).1.1.le (hxK i.1) hφ⟩
  obtain ⟨i, hi⟩ := hF a ha
  exact ⟨i.1, hi⟩

end DiscEmbedding
