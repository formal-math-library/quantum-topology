/-
Turned children discs leave their sockets in band phases.
-/
import Canon.Lemmas.DiscEmbedding.Good.CollarPhase
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.Grope.TorusTurn
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist

/-!
# Rephasing the collars on sockets

A child disc which leaves a socket turned any number of times leaves it, after one ambient move,
in the band phase of the same degree. The move fixes what lies below, also what was built before
over whole turns of the socket.

## Main results

* `DiscEmbedding.TubedDiscs.exists_collarRephase_socket`: the move.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The band phase which starts over the middle is the uniform turn up to a periodic angle which
vanishes over the whole turns. -/
theorem exists_bandPhase_eq_turn (j : ℤ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ s, β (s + 1) = β s) ∧ (∀ n : ℤ, β n = 0) ∧
      ∀ s, bandPhase j (1 / 2 + s) =
        exp (β s * I) * exp ((2 * Real.pi * (j * s) : ℝ) * I) := by
  obtain ⟨β, hβ, hper, he⟩ := exists_bandPhase_eq j (1 / 2)
  refine ⟨fun s => β s - β 0, hβ.sub contDiff_const, fun s => by simp [hper],
    fun n => sub_eq_zero.2 ?_, fun s => ?_⟩
  · simpa using (show Periodic β 1 from hper).int_mul n 0
  · have h0 : exp (β 0 * I) = 1 := by
      have := he 0
      rw [bandPhase_middle j (by norm_num)] at this
      simpa using this.symm
    rw [he s, ← mul_assoc (2 * Real.pi), ofReal_sub, sub_mul, Complex.exp_sub, h0, div_one]

/-- The middle lines keep away from the periods. -/
theorem half_le_norm_middle_sub {a : ℂ} (ha : a = 1 ∨ a = I) (t : ℝ) {l : ℂ}
    (hl : l ∈ gaussLattice) : (1 : ℝ) / 2 ≤ ‖(1 + I) / 2 + a * t - l‖ := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
  have key : ∀ k : ℤ, (1 : ℝ) / 2 ≤ |1 / 2 - (k : ℝ)| := fun k => by
    rcases le_or_gt k 0 with h | h
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
  rcases ha with rfl | rfl
  · refine le_trans ?_ (abs_im_le_norm _)
    simpa [hn] using key n
  · refine le_trans ?_ (abs_re_le_norm _)
    simpa [hm] using key m

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- **The rest of the stages.**  What the stages have besides the torus of a socket is closed
and misses the core of the socket. -/
theorem exists_closed_off_socket [T2Space M] [Finite ι] (s : Bool)
    (pq : {pq // pq ∈ T.pairs}) :
    ∃ S : Set M, IsClosed S ∧
      (⋃ i, T.stage i) ⊆ range (fun z => T.torus pq.1 (z, 0)) ∪ S ∧
      (∀ t : ℝ, T.socket s pq (t, 0) ∉ S) ∧
      ∀ pq' ∈ T.pairs, pq' ≠ pq.1 → T.punctured pq' ⊆ S := by
  classical
  refine ⟨(⋃ i, (fun y => T.toFun i (y, 0)) '' T.kept i) ∪
    ((⋃ pq' ∈ T.pairs, T.tube pq') ∪ ⋃ pq' ∈ T.pairs.erase pq.1, T.punctured pq'), ?_, ?_, ?_,
    fun pq' h hne y hy => Or.inr (Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨hne, h⟩) hy))⟩
  · refine (isClosed_iUnion_of_finite fun i =>
      ((T.isCompact_kept i).image_of_continuousOn ((T.continuousOn_toFun i).comp (by fun_prop)
        fun y hy => T.mk_mem_domain (T.kept_subset_closedBall i hy)
          (by simpa using T.radius_pos))).isClosed).union (IsClosed.union ?_ ?_)
    · exact isClosed_biUnion_finset fun pq' h => (T.isCompact_tube h).isClosed
    · exact isClosed_biUnion_finset fun pq' h =>
        (T.isCompact_punctured (Finset.mem_of_mem_erase h)).isClosed
  · refine iUnion_subset fun i y hy => ?_
    obtain ⟨y', hy', rfl⟩ | ⟨pq', h, -, ht | hp⟩ := T.mem_stage_iff.1 hy
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨i, y', hy', rfl⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_biUnion h ht)))
    · by_cases he : pq' = pq.1
      · obtain ⟨z, -, rfl⟩ := hp
        exact Or.inl ⟨z, by simp [he]⟩
      · exact Or.inr (Or.inr (Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨he, h⟩) hp)))
  · intro t
    have hr := T.tubeRadius_pos.2.2
    have hfar := fun l hl => half_le_norm_middle_sub
      (a := if s then 1 else I) (by cases s <;> simp) t (l := l) hl
    have hc : T.socket s pq (t, 0) =
        T.torus pq.1 ((1 + I) / 2 + (if s then 1 else I) * t, 0) := by simp [socket_apply]
    rw [hc]
    simp only [mem_union, mem_iUnion, not_or, not_exists]
    refine ⟨fun i ⟨y, hy, he⟩ =>
      T.kept_ne_punctured pq.2 hy (fun l hl => by linarith [hfar l hl]) he, ?_, ?_⟩
    · rintro pq' h ⟨⟨v, u⟩, ⟨hv, hu⟩, he⟩
      obtain ⟨-, -, l, hl, hvl⟩ := T.torus_mem_tube _ pq.2 pq' h _ v u hu
        (mem_sphere_zero_iff_norm.1 hv).le he.symm
      have h4 := hfar l hl
      rw [hvl, mem_sphere_zero_iff_norm.1 hv] at h4
      linarith
    · rintro pq' h ⟨z, -, he⟩
      exact T.torus_disjoint _ (Finset.mem_of_mem_erase h) _ pq.2 (Finset.ne_of_mem_erase h)
        z _ he

/-- **One socket.**  The collar of one disc on a socket, turned, becomes the band phase by a move
fixing `X`, the stages, what lies over the whole turns of the socket and the neighbourhoods of
the cores of the other sockets of the same kind. -/
theorem exists_collarRephase_socket [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [Finite ι]
    {κ : Type*} {X A : Set M} (hXc : IsClosed X) {s : Bool} {pq : {pq // pq ∈ T.pairs}}
    (hoff : Disjoint (T.punctured pq.1) X)
    (hA : ∃ r > (0 : ℝ), ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → T.socket s pq (z, w) ∈ A →
      w = 0 ∨ ∃ n : ℤ, z.re = n)
    (D : PlumbedDiscs J M κ) {k : κ} {j : ℤ}
    (hcol : D.HasCollar k (turnCircle j (T.socket s pq))) :
    ∃ (D' : PlumbedDiscs J M κ) (Φ : M ≃ₘ⟮J, J⟯ M),
      (∀ x ∈ (X ∪ ⋃ i, T.stage i) ∪ A, Φ x = x) ∧
      (∀ pq' : {pq // pq ∈ T.pairs}, pq' ≠ pq → ∀ s', ∃ η > (0 : ℝ), ∀ z w : ℂ, |z.im| < η →
        ‖w‖ < η → Φ (T.socket s' pq' (z, w)) = T.socket s' pq' (z, w)) ∧
      (∀ i p, D'.toFun i p = Φ (D.toFun i p)) ∧
      D'.radius = D.radius ∧ D'.pairs = D.pairs ∧ D'.sign = D.sign ∧
      D'.HasCollar k fun p => T.socket s pq (p.1, bandPhase j (1 / 2 + p.1.re) * p.2) := by
  obtain ⟨S, hS, hsub, hcore, hother⟩ := T.exists_closed_off_socket s pq
  obtain ⟨r, hr, hA⟩ := hA
  obtain ⟨β, hβ, hper, hint, hband⟩ := exists_bandPhase_eq_turn j
  set C := T.socket s pq
  have hC : IsTube J circlePeriods C := T.isTube_socket s pq
  set U : Set (ℂ × ℂ) := {p | |p.1.im| < r ∧ ‖p.2‖ < r}
  have hU : IsOpen U :=
    (isOpen_lt (f := fun p : ℂ × ℂ => |p.1.im|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun p : ℂ × ℂ => ‖p.2‖) (by fun_prop) continuous_const)
  have hCU : IsOpen (C '' U) :=
    (IsLocalDiffeomorph.isLocalHomeomorph hC.isLocalDiffeomorphAt).isOpenMap _ hU
  set W : Set M := C '' U ∩ (Xᶜ ∩ Sᶜ)
  have hW : IsOpen W := hCU.inter (hXc.isOpen_compl.inter hS.isOpen_compl)
  have hcW : ∀ t : ℝ, C (t, 0) ∈ W := fun t =>
    ⟨⟨((t : ℂ), 0), ⟨by simpa using hr, by simpa using hr⟩, rfl⟩,
      fun hx => disjoint_left.1 hoff (T.socket_core_mem_punctured s pq t) hx, hcore t⟩
  have hcol' : D.HasCollar k fun p =>
      C (p.1, exp ((2 * Real.pi * (j * p.1.re) : ℝ) * I) * p.2) := hcol
  obtain ⟨D', Φ, K, hK, hKW, hΦK, hmove, hD, hrad, hpairs, hsign, hD'⟩ :=
    D.exists_collarRephase hC (g := fun t => exp ((2 * Real.pi * (j * t) : ℝ) * I))
      (fun t => norm_exp_ofReal_mul_I _) hcol' (β := fun z => β z.re)
      (hβ.comp reCLM.contDiff)
      (fun z n => by simpa using (show Periodic β 1 from hper).int_mul n z.re) hW hcW
  have hΦC : ∀ z w, w = 0 ∨ β z.re = 0 → Φ (C (z, w)) = C (z, w) := fun z w h => by
    obtain ⟨t, -, ht⟩ := hmove z w
    rw [ht]
    rcases h with h | h <;> simp [h]
  refine ⟨D', Φ, fun x hx => ?_, fun pq' hne s' => ?_, hD, hrad, hpairs, hsign, ?_⟩
  · by_cases hxK : x ∈ K
    swap
    · exact hΦK x hxK
    obtain ⟨⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩, hxX, hxS⟩ := (hKW hxK).1
    rcases hx with (hx | hx) | hx
    · exact absurd hx hxX
    · obtain ⟨z', hz'⟩ := (hsub hx).resolve_right hxS
      dsimp only [C] at hz'
      rw [socket_apply] at hz'
      refine hΦC z w (Or.inl ((mul_eq_zero.1
        (((T.isTube_torus _ pq.2).eq_iff _ _).1 hz').1.symm).resolve_left ?_))
      cases s <;> simp
    · rcases hA z w hz hw hx with h | ⟨n, hn⟩
      · exact hΦC z w (Or.inl h)
      · exact hΦC z w (Or.inr (show β z.re = 0 by rw [hn, hint]))
  · obtain ⟨η, hη, hη0 : 0 < η⟩ := (((T.isTube_socket s' pq').eventually_mem
      hK.isClosed.isOpen_compl fun t hx => (hKW hx).1.2.2
        (hother _ pq'.2 (fun e => hne (Subtype.ext e))
          (T.socket_core_mem_punctured s' pq' t))).and self_mem_nhdsWithin).exists
    exact ⟨η, hη0, fun z w hz hw => hΦK _ (hη z w hz hw)⟩
  · refine hD'.congr one_pos fun z w _ _ => ?_
    rw [hband, mul_assoc]

end TubedDiscs

end DiscEmbedding
