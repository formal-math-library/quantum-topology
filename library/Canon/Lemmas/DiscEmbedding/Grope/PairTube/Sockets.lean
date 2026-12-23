import Canon.Lemmas.DiscEmbedding.Grope.PairTube.DualTori
import Canon.Lemmas.DiscEmbedding.Tower.FirstStage
import Canon.Lemmas.Port.Topology.CircleMapLoop

/-!
# Sockets of a first stage

Each couple of a first stage offers two sockets, like a torus of a later stage: the circle round
the tube, left on the positive side, and the circle along the tube, left on the negative side.  All
first children are built before all second ones.  While the complement has simply connected
preimage in a space in which the sockets lift to closed circles (in the simplest case, is simply
connected itself) the children have dual tori.

## Main definitions

* `DiscEmbedding.PairedDiscs.socket`: the framed circles for the children of a first stage.
* `DiscEmbedding.PairedDiscs.turnedSocket`: the same, turned in bands away from their crossings.

## Main results

* `DiscEmbedding.isNullIn_of_isSimplyConnected`: all loops of a torus die in a simply connected
  open set.
* `DiscEmbedding.isNullIn_of_lift`: so do those with a closed lift to a simply connected preimage.
* `DiscEmbedding.PairedDiscs.exists_sockets`: thin sockets are framed circles in the stages.
* `DiscEmbedding.PairedDiscs.exists_dualTori_socket_true`: dual tori of the first children.
* `DiscEmbedding.PairedDiscs.exists_dualTori_socket_false`: dual tori of the second children.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding

/-- A loop of a tube in a simply connected set is null-homotopic there. -/
theorem isNullIn_of_isSimplyConnected {M : Type*} [TopologicalSpace M] {Y : Set M}
    (hY : IsSimplyConnected Y) {R : ℂ × ℂ → M} (hR : Continuous R) {c d w : ℂ}
    (hper : R (c + d, w) = R (c, w)) (hperiodic : ∀ z, R (z + d, w) = R (z, w))
    (hmem : ∀ s : ℝ, R (c + s * d, w) ∈ Y) : IsNullIn Y R c d w := by
  have := hY.simplyConnectedSpace
  let f : ℝ → Y := fun s => ⟨R (c + s * d, w), hmem s⟩
  have hf : Continuous f := Continuous.subtype_mk (hR.comp (by fun_prop)) _
  let p : Path (f 0) (f 0) :=
    { toFun := fun t => f t
      continuous_toFun := hf.comp continuous_subtype_val
      source' := rfl
      target' := Subtype.ext (by simpa [f] using hper) }
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
  refine ⟨ℓ, fun s => ?_, Port.nullhomotopic_of_simplyConnectedSpace ℓ⟩
  have hP : Periodic f 1 := fun x => Subtype.ext (by
    show R (c + ((x + 1 : ℝ) : ℂ) * d, w) = R (c + (x : ℂ) * d, w)
    rw [ofReal_add, ofReal_one, add_mul, one_mul, ← add_assoc]
    exact hperiodic _)
  rw [show Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * Int.fract s) from
    Circle.exp_eq_exp.2 ⟨⌊s⌋, by rw [Int.fract]; ring⟩]
  have h1 := hℓ ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rw [h1]
  show ((f (Int.fract s) : Y) : M) = R (c + s * d, w)
  have h2 : f (Int.fract s) = f s := by
    rw [Int.fract]
    simpa [zsmul_eq_mul] using hP.sub_zsmul_eq (x := s) ⌊s⌋
  rw [h2]

/-- A loop of a tube with a closed lift to a simply connected preimage is null-homotopic below. -/
theorem isNullIn_of_lift {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] {p : E → M}
    (hp : Continuous p) {Y : Set M} (hY : IsSimplyConnected (p ⁻¹' Y)) {R : ℂ × ℂ → M} {c d w : ℂ}
    {L : ℝ → E} (hL : Continuous L) (hper : Periodic L 1)
    (hLp : ∀ s : ℝ, p (L s) = R (c + s * d, w)) (hmem : ∀ s : ℝ, R (c + s * d, w) ∈ Y) :
    IsNullIn Y R c d w := by
  obtain ⟨γ, hγ, hnull⟩ := isNullIn_of_isSimplyConnected (R := fun q => L q.1.re) (c := 0) (d := 1)
    (w := 0) hY (hL.comp (by fun_prop)) (by simpa using hper 0) (fun z => by simpa using hper z.re)
    fun s => show p (L _) ∈ Y by simpa [hLp] using hmem s
  exact ⟨(ContinuousMap.mk p hp).restrictPreimage Y |>.comp γ,
    fun s => (congrArg p (hγ s)).trans (by simpa using hLp s), hnull.comp_right _⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [TopologicalSpace E] {p : E → M}

/-- The two curves of a thin normal circle torus die off a closed set which is the zero section
along the circle, when the tube lifts to a periodic map into a space in which the preimage of the
complement is simply connected. -/
theorem isNullIn_circleTorus {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C) {X : Set M}
    (hp : Continuous p) (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ X))) {L : ℂ × ℂ → E}
    (hL : Continuous L) (hLper : ∀ z w, L (z + 1, w) = L (z, w)) (hLp : ∀ q, p (L q) = C q)
    {r : ℝ} (hr : 0 < r)
    (hflat : ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → (C (z, w) ∈ X ↔ w = 0)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioo 0 ε₀, IsNullIn (J.interior M \ X) (circleTorus C ε) (I / 2) 1 0 ∧
      IsNullIn (J.interior M \ X) (circleTorus C ε) (1 / 2) I 0 := by
  set ε := min ε₀ r / 2 with hε_def
  have hε : 0 < ε := half_pos (lt_min hε₀ hr)
  have hεr : 2 * ε ≤ r := by linarith [min_le_right ε₀ r]
  have hT : IsTube J gaussLattice (circleTorus C ε) := hC.circleTorus hε
  have hY : ∀ p, circleTorus C ε p ∈ J.interior M \ X := fun p => by
    obtain ⟨z, w, he, hz, hw⟩ := IsTube.exists_circleTorus_eq (C := C) hε p
    refine ⟨hT.mem_interior p, ?_⟩
    rw [he, hflat z w (by linarith) (by rw [hw]; nlinarith [Real.sigmoid_lt_one p.2.re])]
    exact norm_pos_iff.1 (hw ▸ mul_pos (by positivity) (Real.sigmoid_pos _))
  have h1 : (1 : ℂ) ∈ gaussLattice := AddSubgroup.subset_closure (mem_insert _ _)
  have hI : I ∈ gaussLattice := AddSubgroup.subset_closure (mem_insert_of_mem _ rfl)
  have hcont : ∀ c d : ℂ,
      Continuous fun s : ℝ => L (circleTurn (c + s * d, circleRadii ε 0)) := fun c d =>
    hL.comp (contDiff_circleTurn.continuous.comp (by fun_prop))
  exact ⟨ε, ⟨hε, by linarith [min_le_left ε₀ r]⟩,
    isNullIn_of_lift hp hs (hcont (I / 2) 1)
      (fun s => by
        show L _ = L _
        conv_rhs => rw [← hLper]
        congr 1
        simp [circleTurn, add_right_comm])
      (fun s => hLp _) (fun s => hY _),
    isNullIn_of_lift hp hs (hcont (1 / 2) I)
      (fun s => by
        show L _ = L _
        congr 1
        simp [circleTurn, polarPoint, circlePoint_eq_circlePoint_iff]
        exact Or.inl ⟨-1, by simp⟩)
      (fun s => hLp _) (fun s => hY _)⟩

namespace PairedDiscs

variable {ι : Type*} (P : PairedDiscs J M ι) {ε δ : ℝ}

/-- The socket of the child `s` at a couple: the circle round the tube, left on the positive side,
for `s = true`, and the circle along it, left on the negative side, for `s = false`; the coordinate
across the second is reversed, so that both orient the stage alike, as on a torus. -/
def socket (ε δ : ℝ) (s : Bool) (k : {k // k ∈ P.couples}) : ℂ × ℂ → M :=
  fun p => if s then P.meridian ε δ k.1 p else P.longitude ε δ k.1 (conj p.1, -p.2)

theorem socket_true (k : {k // k ∈ P.couples}) : P.socket ε δ true k = P.meridian ε δ k.1 := by
  funext p
  simp [socket]

theorem socket_false (k : {k // k ∈ P.couples}) :
    P.socket ε δ false k = fun p => P.longitude ε δ k.1 (conj p.1, -p.2) := by
  funext p
  simp [socket]

/-- The socket turned `j` times in a band away from its crossing. -/
def turnedSocket (ε δ : ℝ) (j : ℤ) (s : Bool) (k : {k // k ∈ P.couples}) (p : ℂ × ℂ) : M :=
  P.socket ε δ s k (p.1, bandPhase j p.1.re * p.2)

/-- Turned sockets are framed circles with the same middle lines, in which the stages are the zero
section. -/
theorem turnedSocket_spec {s : Bool} {k : {k // k ∈ P.couples}}
    (h : IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0) (j : ℤ) :
    IsTube J circlePeriods (P.turnedSocket ε δ j s k) ∧
      (∀ z, P.turnedSocket ε δ j s k (z, 0) = P.socket ε δ s k (z, 0)) ∧
      ∀ p, P.turnedSocket ε δ j s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0 := by
  refine ⟨h.1.bandTurn j, fun z => by simp [turnedSocket], fun p => ?_⟩
  refine (h.2 (p.1, bandPhase j p.1.re * p.2)).trans ?_
  simp [show bandPhase j p.1.re ≠ 0 from norm_ne_zero_iff.1 (by simp [norm_bandPhase])]

/-- Thin sockets are framed circles in which the stages are the zero section. -/
theorem exists_sockets [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) :
    ∃ δ, 0 < δ ∧ δ ≤ P.radius ∧ ∀ (k : {k // k ∈ P.couples}) (s : Bool),
      IsTube J circlePeriods (P.socket ε δ s k) ∧
        ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0 := by
  choose δ₀ hδ₀ h₀ using fun k : {k // k ∈ P.couples} => P.exists_circles hε hεr k.2
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, δ ≤ P.radius ∧ 0 < δ ∧ ∀ k, δ ≤ δ₀ k := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ P.radius ∧ ∀ k, δ ≤ δ₀ k :=
      Filter.Eventually.and
        (nhdsWithin_le_nhds ((eventually_lt_nhds P.radius_pos).mono fun _ h => h.le))
        (eventually_all.2 fun k =>
          nhdsWithin_le_nhds ((eventually_lt_nhds (hδ₀ k)).mono fun _ h => h.le))
    obtain ⟨δ, ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h4, h3⟩
  refine ⟨δ, hδ0.1, hδ, fun k s => ?_⟩
  obtain ⟨⟨hm, hm'⟩, hl, hl'⟩ := h₀ k δ hδ0.1 (hδ0.2 k)
  cases s
  · exact ⟨by simpa [socket_true, socket_false] using (hl.smul_fibre (u := -1) (by simp)).conj_fst,
      fun p => by simp [socket_false, hl']⟩
  · exact ⟨by simpa [socket_true, socket_false] using hm, fun p => by simp [socket_true, hm']⟩

/-- Lines along the tubes near their middles miss what the discs are attached to. -/
theorem meridian_line_notMem {X : Set M} (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X)
    {k : (ι × ℂ) × (ι × ℂ)} (h : k ∈ P.couples) (hδ : 0 < δ) (hδr : δ ≤ P.radius) (z : ℂ) :
    P.meridian ε δ k (z, 0) ∉ X := by
  refine disjoint_left.1 (htube k h) ?_
  have h1 : |OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im| < δ := by
    simpa using univBall_mem_ball (0 : ℝ) hδ z.im
  refine ⟨(z.re : ℂ) + OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im * I, ?_, ?_⟩
  · have h2 : P.radius < 1 := by
      linarith [(P.norm_couples k h).1, norm_nonneg k.1.2, P.halfLength_pos]
    simp
    linarith
  · simp [meridian, PairTube.bandCircle, OpenPartialHomeomorph.univBall_apply_zero]

/-- The middle lines of the loops miss what the discs are attached to. -/
theorem longitude_line_notMem {X : Set M} (hX : P.AttachedTo X)
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) (hε : 0 < ε)
    (hεr : 32 * ε ≤ P.radius) {k : (ι × ℂ) × (ι × ℂ)} (h : k ∈ P.couples) (x : ℝ) :
    P.longitude ε δ k ((x : ℂ), 0) ∉ X := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  simp [longitude, PairTube.bandCircle, OpenPartialHomeomorph.univBall_apply_zero]
  rcases fract_or_near x with ⟨n, hn⟩ | hx
  · rw [P.loopMap_line_tube hε h16 h (n := n) (by linarith)]
    refine disjoint_left.1 (htube k h) ⟨_, ?_, rfl⟩
    simp [abs_mul]
    linarith
  · rw [P.loopMap_line_sheet hε h16 h hx]
    obtain ⟨hin, -⟩ := P.loopAxis_outside hε hεr h hx
    exact fun hm => hin.ne ((hX _ _ (mem_closedBall_zero_iff.2 hin.le)).1 hm)

variable [T2Space M]

/-- **Dual tori of the first children.** The children leave the positive sockets; what has been
built before meets the stages and what they are attached to only on the negative ones and on
positive ones which no disc leaves, and leaves the complement with simply connected preimage, in
the space into which the sockets lift to periodic maps. -/
theorem exists_dualTori_socket_true (hp : Continuous p) (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    {X A : Set M}
    (hXc : IsClosed X) (hAc : IsClosed A) (hPX : P.AttachedTo X)
    {κ : Type*} [Finite κ] {f : κ → {k // k ∈ P.couples}} (hf : Injective f) (j : κ → ℤ)
    (hA : A ∩ (X ∪ ⋃ j, P.stage ε j) ⊆
      (⋃ k : {k // k ∈ P.couples}, range fun x : ℝ => P.socket ε δ false k ((x : ℂ), 0)) ∪
        ⋃ k ∈ (range f)ᶜ, range fun x : ℝ => P.socket ε δ true k ((x : ℂ), 0))
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) (hδ : 0 < δ) (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ ((X ∪ ⋃ j, P.stage ε j) ∪ A))))
    (hlift : ∀ k, ∃ L : ℂ × ℂ → E, Continuous L ∧ (∀ z w, L (z + 1, w) = L (z, w)) ∧
      ∀ q, p (L q) = P.socket ε δ false k q)
    {D : PlumbedDiscs J M κ} (hX : D.AttachedTo ((X ∪ ⋃ j, P.stage ε j) ∪ A))
    (hcollar : ∀ i, D.HasCollar i (P.turnedSocket ε δ (j i) true (f i))) :
    Nonempty (DualTori J ((X ∪ ⋃ j, P.stage ε j) ∪ A) D) := by
  rw [union_right_comm] at hs hX ⊢
  have hlong : ∀ k : {k // k ∈ P.couples}, IsTube J circlePeriods (P.longitude ε δ k.1) ∧
      ∀ p, P.longitude ε δ k.1 p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0 := fun k => by
    refine ⟨by
      simpa [socket_true, socket_false] using
        ((hsock k false).1.smul_fibre (u := -1) (by simp)).conj_fst,
      fun p => ?_⟩
    simpa [socket_true, socket_false] using (hsock k false).2 (conj p.1, -p.2)
  have hmer : ∀ k : {k // k ∈ P.couples}, IsTube J circlePeriods (P.meridian ε δ k.1) := fun k => by
    simpa [socket_true, socket_false] using (hsock k true).1
  -- a small height at which the parallels of the loops are free
  have hoff : ∀ᶠ t : ℝ in 𝓝 0, ∀ (k : {k // k ∈ P.couples}) (x : ℝ),
      P.longitude ε δ k.1 ((x : ℂ) + t * I, 0) ∉ X := eventually_all.2 fun k => by
    obtain ⟨d, hd, hmem⟩ := (hlong k).1.exists_circle_mem hXc.isOpen_compl fun x =>
      P.longitude_line_notMem hPX htube hε hεr k.2 x
    filter_upwards [ball_mem_nhds (0 : ℝ) hd] with t ht x
    exact hmem _ _ (by simpa using ht) (by simpa using hd)
  obtain ⟨t, ⟨⟨ht, hpar⟩, hX'⟩, ht0 : (0 : ℝ) < t⟩ :=
    ((((P.eventually_parallel_longitude hε hεr hδ hδr (fun k h => hmer ⟨k, h⟩)
      (fun k h => (hlong ⟨k, h⟩).1)).and hoff).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hline : ∀ (i : κ) (x : ℝ),
      P.longitude ε δ (f i).1 ((x : ℂ) + t * I, 0) ∉ X ∪ A := by
    rintro i x (hm | hm)
    · exact hX' (f i) x hm
    rcases hA ⟨hm, Or.inr (((hlong (f i)).2 _).2 rfl)⟩ with hm' | hm'
    · obtain ⟨k', y, hy⟩ := mem_iUnion.1 hm'
      simp [socket_false] at hy
      by_cases hk : (f i).1 = k'.1
      · rw [← hk] at hy
        obtain ⟨-, h3⟩ := ((hlong (f i)).1.eq_iff _ _).1 hy
        obtain ⟨m, hm'⟩ := mem_circlePeriods.1 h3
        have h4 := congrArg Complex.im hm'
        simp at h4
        linarith
      · exact ((hpar _ (f i).2 _ k'.2 y x).2 hk).2 hy.symm
    · obtain ⟨k', hk', y, hy⟩ := mem_iUnion₂.1 hm'
      simp [socket_true] at hy
      exact hk' ⟨i, Subtype.ext ((hpar _ (f i).2 _ k'.2 y x).1 hy.symm).1⟩
  have hB : ∀ k : {k // k ∈ P.couples}, IsTube J circlePeriods
      fun p => P.longitude ε δ k.1 (t * I + p.1, 1 * p.2) := fun k =>
    ((hlong k).1.smul_fibre one_ne_zero).translate (t * I)
  have hnull : ∀ i : κ, ∀ ε₀ > (0 : ℝ), ∃ η ∈ Ioo 0 ε₀,
      IsNullIn (J.interior M \ ((X ∪ A) ∪ ⋃ j, P.stage ε j)) (circleTorus
        (fun p => P.longitude ε δ (f i).1 (t * I + p.1, 1 * p.2)) η) (I / 2) 1 0 ∧
      IsNullIn (J.interior M \ ((X ∪ A) ∪ ⋃ j, P.stage ε j)) (circleTorus
        (fun p => P.longitude ε δ (f i).1 (t * I + p.1, 1 * p.2)) η) (1 / 2) I 0 := by
    intro i ε₀ hε₀
    obtain ⟨r, hr, hflat⟩ := exists_flat_union (fun _ : Unit => hB (f i)) (hXc.union hAc)
      (fun _ p => by rw [(hlong (f i)).2]; simp) (fun _ x => by
        simpa [add_comm] using hline i x)
    obtain ⟨L, hL, hLper, hLp⟩ := hlift (f i)
    exact isNullIn_circleTorus (hB (f i)) hp hs
      (L := fun q => L (conj (t * I + q.1), -q.2)) (hL.comp (by fun_prop))
      (fun z w => by simp [← add_assoc, hLper]) (fun q => by simp [hLp, socket_false]) hr
      (hflat ()) hε₀
  refine P.exists_dualTori_meridian hε hεr (hXc.union hAc) (f := fun i => (f i).1)
    (Subtype.val_injective.comp hf) (fun i => (f i).2) hδ hδr one_ne_zero j (fun i => hmer (f i))
    (fun i => (hlong (f i)).1) (fun i => (hlong (f i)).2) ht
    (fun i k a b => (hpar _ (f i).2 _ (f k).2 a b).1)
    (fun i k hne a b => ((hpar _ (f i).2 _ (f k).2 a b).2 hne).1) hline hX
    (fun i => by
      simpa [show P.turnedSocket ε δ (j i) true (f i) = fun p =>
          P.meridian ε δ (f i).1 (p.1, bandPhase (j i) p.1.re * p.2) from
        funext fun p => by simp [turnedSocket, socket_true]] using hcollar i)
    (fun i ε₀ hε₀ => ?_) (fun i ε₀ hε₀ => ?_)
  · obtain ⟨η, hη, h1, -⟩ := hnull i ε₀ hε₀
    exact ⟨η, hη, h1⟩
  · obtain ⟨η, hη, -, h2⟩ := hnull i ε₀ hε₀
    exact ⟨η, hη, h2⟩

/-- **Dual tori of the second children.** The children leave the negative sockets; what has been
built before meets the stages and what they are attached to only on the positive ones and on
negative ones which no disc leaves, and leaves the complement with simply connected preimage. -/
theorem exists_dualTori_socket_false (hp : Continuous p) (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    {X A : Set M}
    (hXc : IsClosed X) (hAc : IsClosed A)
    {κ : Type*} [Finite κ] {f : κ → {k // k ∈ P.couples}} (hf : Injective f) (j : κ → ℤ)
    (hA : A ∩ (X ∪ ⋃ j, P.stage ε j) ⊆
      (⋃ k : {k // k ∈ P.couples}, range fun x : ℝ => P.socket ε δ true k ((x : ℂ), 0)) ∪
        ⋃ k ∈ (range f)ᶜ, range fun x : ℝ => P.socket ε δ false k ((x : ℂ), 0))
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) (hδ : 0 < δ) (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ ((X ∪ ⋃ j, P.stage ε j) ∪ A))))
    (hlift : ∀ k, ∃ L : ℂ × ℂ → E, Continuous L ∧ (∀ z w, L (z + 1, w) = L (z, w)) ∧
      ∀ q, p (L q) = P.socket ε δ true k q)
    {D : PlumbedDiscs J M κ} (hX : D.AttachedTo ((X ∪ ⋃ j, P.stage ε j) ∪ A))
    (hcollar : ∀ i, D.HasCollar i (P.turnedSocket ε δ (j i) false (f i))) :
    Nonempty (DualTori J ((X ∪ ⋃ j, P.stage ε j) ∪ A) D) := by
  rw [union_right_comm] at hs hX ⊢
  have hmer : ∀ k : {k // k ∈ P.couples}, IsTube J circlePeriods (P.meridian ε δ k.1) ∧
      ∀ p, P.meridian ε δ k.1 p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0 := fun k => by
    simpa [socket_true, socket_false] using hsock k true
  have hline : ∀ (i : κ) (x : ℝ),
      P.meridian ε δ (f i).1 ((x : ℂ) + (1 : ℝ) * I, 0) ∉ X ∪ A := by
    rintro i x (hm | hm)
    · exact P.meridian_line_notMem htube (f i).2 hδ hδr _ hm
    rcases hA ⟨hm, Or.inr (((hmer (f i)).2 _).2 rfl)⟩ with hm' | hm'
    swap
    · obtain ⟨k', hk', y, hy⟩ := mem_iUnion₂.1 hm'
      simp [socket_false] at hy
      exact hk' ⟨i, Subtype.ext (P.eq_of_meridian_longitude hε hεr (f i).2 k'.2 hδ hδr hy.symm).1⟩
    · generalize f i = k at hm hm' ⊢
      obtain ⟨k', y, hy⟩ := mem_iUnion.1 hm'
      simp [socket_true] at hy
      obtain rfl : k' = k :=
        Subtype.ext (P.eq_of_meridian_meridian hε (by linarith) k'.2 k.2 hδ hδr hy)
      obtain ⟨-, h3⟩ := ((hmer k').1.eq_iff _ _).1 hy
      obtain ⟨m, hm'⟩ := mem_circlePeriods.1 h3
      simpa using congrArg Complex.im hm'
  have hB : ∀ k : {k // k ∈ P.couples}, IsTube J circlePeriods
      fun p => P.meridian ε δ k.1 (1 / 2 + (1 : ℝ) * I + p.1, -1 * p.2) := fun k =>
    ((hmer k).1.smul_fibre (u := -1) (by simp)).translate (1 / 2 + (1 : ℝ) * I)
  have hnull : ∀ i : κ, ∀ ε₀ > (0 : ℝ), ∃ η ∈ Ioo 0 ε₀,
      IsNullIn (J.interior M \ ((X ∪ A) ∪ ⋃ j, P.stage ε j)) (circleTorus
        (fun p => P.meridian ε δ (f i).1 (1 / 2 + (1 : ℝ) * I + p.1, -1 * p.2)) η) (I / 2) 1 0 ∧
      IsNullIn (J.interior M \ ((X ∪ A) ∪ ⋃ j, P.stage ε j)) (circleTorus
        (fun p => P.meridian ε δ (f i).1 (1 / 2 + (1 : ℝ) * I + p.1, -1 * p.2)) η) (1 / 2) I 0 := by
    intro i ε₀ hε₀
    obtain ⟨r, hr, hflat⟩ := exists_flat_union (fun _ : Unit => hB (f i)) (hXc.union hAc)
      (fun _ p => by rw [(hmer (f i)).2]; simp) (fun _ x => by
        show P.meridian ε δ (f i).1 (1 / 2 + (1 : ℝ) * I + (x : ℂ), -1 * 0) ∉ X ∪ A
        rw [mul_zero, show (1 / 2 : ℂ) + (1 : ℝ) * I + (x : ℂ) =
          ((1 / 2 + x : ℝ) : ℂ) + (1 : ℝ) * I by push_cast; ring]
        exact hline i _)
    obtain ⟨L, hL, hLper, hLp⟩ := hlift (f i)
    exact isNullIn_circleTorus (hB (f i)) hp hs
      (L := fun q => L (1 / 2 + (1 : ℝ) * I + q.1, -1 * q.2)) (hL.comp (by fun_prop))
      (fun z w => by simp [← add_assoc, hLper]) (fun q => by simp [hLp, socket_true]) hr (hflat ())
      hε₀
  refine P.exists_dualTori_longitude hε hεr (hXc.union hAc) (f := fun i => (f i).1)
    (Subtype.val_injective.comp hf) (fun i => (f i).2) hδ hδr (u := -1) (by simp) j 1
    (fun i => (hmer (f i)).1) (fun i => ?_) (fun i => (hmer (f i)).2) hline
    hX (fun i => by
      simpa [show P.turnedSocket ε δ (j i) false (f i) = fun p =>
          P.longitude ε δ (f i).1 (conj p.1, -(bandPhase (j i) p.1.re * p.2)) from
        funext fun p => by simp [turnedSocket, socket_false]] using hcollar i)
    (fun i ε₀ hε₀ => ?_) (fun i ε₀ hε₀ => ?_)
  · simpa [socket_true, socket_false] using
      ((hsock (f i) false).1.smul_fibre (u := -1) (by simp)).conj_fst
  · obtain ⟨η, hη, h1, -⟩ := hnull i ε₀ hε₀
    exact ⟨η, hη, h1⟩
  · obtain ⟨η, hη, -, h2⟩ := hnull i ε₀ hε₀
    exact ⟨η, hη, h2⟩

end PairedDiscs

end DiscEmbedding
