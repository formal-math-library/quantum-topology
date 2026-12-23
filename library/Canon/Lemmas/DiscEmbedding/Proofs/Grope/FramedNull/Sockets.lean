/-
Discs on the sockets of good stages.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FramedNull.SocketMeridian
import Canon.Lemmas.DiscEmbedding.Grope.GoodStage
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleStage
import Canon.Lemmas.DiscEmbedding.Grope.SocketOrientation
import Canon.Lemmas.DiscEmbedding.Grope.StoreyChildren
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.DualSource
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.General
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.FramedNull.Immersed

/-!
# Socket discs

Over a good stage a socket is null-homotopic, hence, as the stages and what was built on them are
negligible, so is its push off them. A dual torus low down gives a dual disc at a kept point of
the stage, which moved along the stage gives meridian discs at the socket. So the socket bounds
a plumbed disc off all of these, leaving it turned at most once.

## Main results

* `DiscEmbedding.TubedDiscs.IsGoodStage.exists_discs_socket`: the disc on a socket.
-/

open Set Metric Function Filter Complex Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace TubedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*} {T : TubedDiscs J M ι}

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [SecondCountableTopology M] [Finite ι] {X A : Set M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

/-- **A disc on a socket.** Over a good stage, off a compact set which meets the stages only in
other sockets and lies on the far side of this one over its whole turns, a socket bounds a
plumbed disc, leaving it turned. -/
theorem IsGoodStage.exists_discs_socket (hdim : finrank ℝ EM = 4) (hT : T.IsGoodStage X ν o)
    (s : Bool) (a : {pq // pq ∈ T.pairs}) (hA : IsCompact A) (hAint : A ⊆ J.interior M)
    (hAneg : IsNegligible ((J.interior M \ X) \ ⋃ i, T.stage i) A)
    (hAX : A ∩ (X ∪ ⋃ i, T.stage i) ⊆
      (⋃ pq : {pq // pq ∈ T.pairs}, range fun x : ℝ => T.socket (!s) pq ((x : ℂ), 0)) ∪
        (⋃ pq ∈ ({a} : Set {pq // pq ∈ T.pairs})ᶜ,
          range fun x : ℝ => T.socket s pq ((x : ℂ), 0)))
    (hside : ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → T.socket s a (z, w) ∈ A →
      w.re ≤ 0 ∧ ∃ m : ℤ, z.re = m) :
    ∃ (j : ℤ) (D : PlumbedDiscs J M Unit), D.AttachedTo ((X ∪ ⋃ i, T.stage i) ∪ A) ∧
      D.HasCollar () (turnCircle j (T.socket s a)) := by
  classical
  set P := ⋃ i, T.stage i with hP
  set Y := J.interior M \ X with hY
  set W := Y \ A with hW
  set i := a.1.1.1
  have hYo : IsOpen Y := (J.isOpen_interior (n := ∞) (by simp)).sdiff hT.isClosed
  have hWo : IsOpen W := hYo.sdiff hA.isClosed
  have hPc : IsClosed P := isClosed_iUnion_of_finite fun j => T.isClosed_stage j
  have hmemP : ∀ {pq : (ι × ℂ) × (ι × ℂ)}, pq ∈ T.pairs → ∀ {y : M},
      y ∈ T.tube pq ∪ T.punctured pq → y ∈ P := fun {pq} h y hy =>
    mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨pq, h, rfl, hy⟩)⟩
  -- what `A` has in the stages lies on other sockets
  have hAP : ∀ {y : M}, y ∈ A → y ∈ X ∪ P → ∃ (pq : {pq // pq ∈ T.pairs}) (b : Bool) (x : ℝ),
      (pq = a → b = !s) ∧ y = T.socket b pq ((x : ℂ), 0) := fun {y} hy hy' => by
    obtain h | h := hAX ⟨hy, hy'⟩
    · obtain ⟨pq, x, rfl⟩ := mem_iUnion.1 h
      exact ⟨pq, _, x, fun _ => rfl, rfl⟩
    · obtain ⟨pq, hpq, x, rfl⟩ := mem_iUnion₂.1 h
      exact ⟨pq, s, x, fun h => absurd h hpq, rfl⟩
  have hAX' : ∀ {y : M}, y ∈ A → y ∉ X := fun {y} hy hyX => by
    obtain ⟨pq, b, x, -, rfl⟩ := hAP hy (Or.inl hyX)
    exact disjoint_left.1 (hT.disjoint _ pq.2) (Or.inr (T.socket_zero_mem_punctured b pq x)) hyX
  have hkept : ∀ x ∈ T.kept i, ‖x‖ < 1 → T.toFun i (x, 0) ∈ W := fun x hx hx1 => by
    refine ⟨⟨T.mem_interior i _ (T.mk_mem_domain (mem_closedBall_zero_iff.2 hx1.le)
      (by simpa using T.radius_pos)), fun h => hx1.ne ((hT.stagesAttachedTo i x hx).1 h)⟩,
      fun h => ?_⟩
    obtain ⟨pq, b, t, -, he⟩ :=
      hAP h (Or.inr (mem_iUnion.2 ⟨i, T.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩)⟩))
    obtain ⟨z, hz, hz'⟩ := T.socket_zero_mem_punctured b pq t
    exact T.kept_ne_punctured pq.2 hx hz (he.trans hz'.symm)
  have hint : ∀ {y : M}, y ∈ P → y ∈ J.interior M := fun {y} hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact T.stage_subset_interior j hj
  have htube : T.tube a.1 ⊆ W := fun y hy => by
    refine ⟨⟨hint (hmemP a.2 (Or.inl hy)),
      fun h => disjoint_left.1 (hT.disjoint _ a.2) (Or.inl hy) h⟩, fun h => ?_⟩
    obtain ⟨pq, b, t, -, rfl⟩ := hAP h (Or.inr (hmemP a.2 (Or.inl hy)))
    obtain rfl : pq = a := Subtype.ext (T.eq_of_mem_tube_or_punctured pq.2 a.2
      (Or.inr (T.socket_zero_mem_punctured b pq t)) (Or.inl hy))
    exact T.socket_notMem_tube b pq t hy
  have htorus : ∀ z, (∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖z - l‖) →
      (∀ m : ℤ, (if s then z.re else z.im) ≠ 1 / 2 + m) → T.torus a.1 (z, 0) ∈ W :=
      fun z hz hm => by
    have hp : T.torus a.1 (z, 0) ∈ T.punctured a.1 := ⟨z, hz, rfl⟩
    refine ⟨⟨(T.isTube_torus _ a.2).mem_interior _,
      fun h => disjoint_left.1 (hT.disjoint _ a.2) (Or.inr hp) h⟩, fun h => ?_⟩
    obtain ⟨pq, b, t, hb, he⟩ := hAP h (Or.inr (hmemP a.2 (Or.inr hp)))
    obtain rfl : pq = a := Subtype.ext (T.eq_of_mem_tube_or_punctured pq.2 a.2
      (Or.inr (he ▸ T.socket_zero_mem_punctured b pq t)) (Or.inr hp))
    obtain rfl := hb rfl
    rw [T.socket_core_apply] at he
    obtain ⟨⟨m, hm'⟩, n, hn⟩ := mem_gaussLattice.1 (((T.isTube_torus _ pq.2).eq_iff _ _).1 he).2
    cases s
    · simp at hn hm
      exact hm (-n) (by push_cast; linarith)
    · simp at hm' hm
      exact hm (-m) (by push_cast; linarith)
  -- a dual disc at a kept point, from a low dual torus
  obtain ⟨DT⟩ := hT.dualTori
  obtain ⟨N₂, hN₂⟩ := DT.thin A (fun y hy => ⟨hAint hy, hAX' hy⟩) hA
  set N := min N₂ 0 with hN
  have hlt : ∀ {w : ℂ}, w.re < N → w.re < N₂ ∧ w.re ≤ 0 := fun {w} hw => by
    simp only [hN, lt_min_iff] at hw
    exact ⟨hw.1, hw.2.le⟩
  have hDTY : ∀ p, DT.torus i p ∈ Y := fun p => ⟨(DT.isTube i).mem_interior p, DT.notMem i p⟩
  have hmemW : ∀ z w, w.re < N → DT.torus i (z, w) ∈ W := fun z w hw =>
    ⟨hDTY _, hN₂ i z w (hlt hw).1⟩
  have hmemS : ∀ z w, w.re < N → (DT.torus i (z, w) ∈ P ↔ z ∈ gaussLattice) := by
    refine fun z w hw => ⟨DT.mem_support i z w (hlt hw).2, fun hz => ?_⟩
    rw [show DT.torus i (z, w) = DT.torus i (0, w) by
      simpa using ((DT.isTube i).apply_add hz 0 w)]
    exact mem_iUnion.2 ⟨i, DT.mem_disc i w (hlt hw).2⟩
  have hnullW : ∀ {c d w : ℂ}, IsNullIn Y (DT.torus i) c d w →
      (∀ t : ℝ, c + t * d ∉ gaussLattice) → w.re < N → IsNullIn (W \ P) (DT.torus i) c d w :=
    fun {c d w} h hoff hw => by
      refine ((h.of_isNegligible hT.negligible fun t ht => hoff t ((hmemS _ _ hw).1 ht))
        |>.of_isNegligible hAneg fun t ht => hN₂ i _ _ (hlt hw).1 ht).mono ?_
      exact fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩
  have hone : (1 : ℂ) ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hI : I ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hhalf : ∀ k : ℤ, (k : ℝ) ≠ 1 / 2 := fun k hk => by
    have h1 : (k : ℝ) * 2 = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have : k * 2 = 1 := by exact_mod_cast h1
    omega
  obtain ⟨x, hx1, hxs, -, -, hd⟩ := T.exists_hasDualDiscs_kept hdim o hT.disjoint DT i hWo
    (fun y hy => hy.1) hmemW hmemS fun w hw =>
      ⟨hnullW ((DT.null_fst i).translate (DT.isTube i) hDTY hone _ w) (fun t h => by
        obtain ⟨-, n, hn⟩ := mem_gaussLattice.1 h
        simp at hn
        exact hhalf n (by linarith)) hw,
      hnullW ((DT.null_snd i).translate (DT.isTube i) hDTY hI _ w) (fun t h => by
        obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 h
        simp at hm
        exact hhalf m (by linarith)) hw⟩
  -- the socket
  set C := T.socket s a
  have hC : IsTube J circlePeriods C := T.isTube_socket s a
  have hCP : ∀ z, C (z, 0) ∈ P := fun z =>
    hmemP a.2 (Or.inr (T.socket_zero_mem_punctured s a z))
  obtain ⟨r₁, hr₁, hX⟩ := hC.exists_circle_mem hT.isClosed.isOpen_compl fun t ht =>
    disjoint_left.1 (hT.disjoint _ a.2) (Or.inr (T.socket_zero_mem_punctured s a t)) ht
  obtain ⟨r₂, hr₂, hflat⟩ := T.exists_flat_socket s a
  obtain ⟨r₃, hr₃, hside⟩ := hside
  set r₀ := min r₁ (min r₂ r₃) / 2 with hr₀def
  have hr₀ : 0 < r₀ := half_pos (lt_min hr₁ (lt_min hr₂ hr₃))
  have hlt₀ : r₀ < r₁ ∧ r₀ < r₂ ∧ r₀ < r₃ := by
    have := half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃))
    rw [← hr₀def, lt_min_iff, lt_min_iff] at this
    exact this
  have hthin : ∀ z w : ℂ, |z.im| ≤ r₀ → w ≠ 0 → ‖w‖ ≤ r₀ →
      (∀ n : ℤ, |z.re - n| ≤ 0 → 0 < w.re ∧ |w.im| < w.re) → C (z, w) ∈ W \ P := by
    refine fun z w hz hw hwr hn => ⟨⟨⟨hC.mem_interior _,
      hX z w (hz.trans_lt hlt₀.1) (hwr.trans_lt hlt₀.1)⟩, fun h => ?_⟩,
      fun h => hw (hflat z w (hz.trans_lt hlt₀.2.1) (hwr.trans_lt hlt₀.2.1) h)⟩
    obtain ⟨hre, m, hm⟩ := hside z w (hz.trans_lt hlt₀.2.2) (hwr.trans_lt hlt₀.2.2) h
    linarith [(hn m (by simp [hm])).1]
  have hpush : ∀ t : ℝ, C ((t : ℂ), (r₀ : ℂ)) ∈ W \ P := fun t =>
    hthin _ _ (by simpa using hr₀.le) (by exact_mod_cast hr₀.ne')
      (by rw [norm_real, Real.norm_of_nonneg hr₀.le]) fun n _ => by simp [hr₀]
  have hnull : IsNullIn (W \ P) C 0 1 (r₀ : ℂ) := by
    have hpush' : ∀ t : ℝ, C ((0 : ℂ) + t * 1, (r₀ : ℂ)) ∈ W \ P := fun t => by
      simpa only [zero_add, mul_one] using hpush t
    have h₁ : IsNullIn Y C 0 1 (r₀ : ℂ) :=
      hC.isNullIn_pushOff (Y := Y) hr₁ (fun z w hz hw => ⟨hC.mem_interior _, hX z w hz hw⟩)
        (hT.null_core s a) (by rw [norm_real, Real.norm_of_nonneg hr₀.le]; exact hlt₀.1)
    exact ((h₁.of_isNegligible hT.negligible fun t => (hpush' t).2).of_isNegligible hAneg
      fun t => (hpush' t).1.2).mono fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩
  obtain ⟨j, h, -, hloc, hcol, hopen⟩ := exists_immersedDisc_turned hdim hC (hWo.sdiff hPc)
    (fun y hy => hy.1.1.1) hr₀ (by norm_num) hthin (fun z _ _ h => h.2 (hCP z)) hnull
    (z₁ := ⟨3 / 4, r₀ / 2⟩) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    ⟨half_pos hr₀, half_lt_self hr₀⟩
    (T.hasMeridianDiscs_socket hWo (fun y hy => hy.1.1) s a hkept htube htorus ⟨hx1, hxs⟩ hd _)
  obtain ⟨D, -, hDX, hDC, -⟩ := exists_plumbedDisc_turned hdim hC (ν := -ν) (o := o)
    (preservesAt_socket hT.preservesOrientation s a) (X := (X ∪ P) ∪ A) (hWo.sdiff hPc)
    (disjoint_left.2 fun y hy hy' => hy'.elim (fun h => h.elim hy.1.1.2 hy.2) hy.1.2)
    (fun t => Or.inl (Or.inr (hCP t))) hloc hcol hopen
  exact ⟨j, D, hDX, hDC⟩

end TubedDiscs

end DiscEmbedding
