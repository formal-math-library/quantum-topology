/-
The components of a storey: collapsible pieces whose loops die with those of the caps.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Storey
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Discs
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Stage
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected

/-!
# The components of a storey

A storey falls into one part for each of its circles: the stage on that circle with the parts of
the two sub-storeys on its sockets. The parts are disjoint, each meets what the storey is attached
to in its circle, and each squeezes onto an arc union through given points of the circle. When the
double point loops of the finitely many caps are null-homotopic in an open set holding the storey,
so are all loops of the parts: a child carries the line of its socket, so this dies, so the
stage below has null loops, and the two meet in the socket, which is path connected. The same
argument runs for a single path transport in place of homotopy, and is made in that form.

## Main definitions and results

* `DiscEmbedding.PlumbedDiscs.HasNullDoubleLoops`: the double point loops die in an open set.
* `DiscEmbedding.IsGraphCollapsible.iUnion`: collapsible sets meeting in prescribed points.
* `DiscEmbedding.IsStorey.exists_components`: the parts of a storey.
* `DiscEmbedding.IsStorey.exists_components_hung`: they stay collapsible when collapsible sets are
  hung on the caps.
* `DiscEmbedding.IsStorey.inter_eq_cores`: a storey meets what it is built on in its core circles.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The segments between the two points of every self crossing are null-homotopic loops in `W`. -/
def PlumbedDiscs.HasNullDoubleLoops {ι : Type*} (D : PlumbedDiscs J M ι) (W : Set M) : Prop :=
  ∀ pq ∈ D.pairs, pq.1.1 = pq.2.1 → ∀ (x : ↥W) (γ : Path x x),
    (∀ t : I, (γ t : M) = D.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) →
    γ.Homotopic (Path.refl x)

/-- The rim of a disc with a collar along a framed circle is the core of the circle. -/
theorem PlumbedDiscs.HasCollar.rim_eq {ι : Type*} {D : PlumbedDiscs J M ι} {i : ι}
    {C : ℂ × ℂ → M} (h : D.HasCollar i C) : D.rim i = (range fun s : ℝ => C ((s : ℂ), 0)) := by
  obtain ⟨δ, hδ, h⟩ := h
  have key : ∀ s : ℝ, D.toFun i (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) =
      C ((s : ℂ), 0) := fun s => by
    have e := h s 0 0 (by simpa using hδ) (by simpa using hδ)
    simpa [Complex.ext_iff, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl,
      show (⟨0, 0⟩ : ℂ) = 0 from rfl] using e
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := Circle.exp_surjective
      (⟨x, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hx)⟩ : Circle)
    refine ⟨a / (2 * Real.pi), ?_⟩
    have := congrArg Subtype.val ha
    rw [Circle.coe_exp] at this
    change C (((a / (2 * Real.pi) : ℝ) : ℂ), 0) = D.toFun i (x, 0)
    rw [← key, mul_div_cancel₀ a Real.two_pi_pos.ne', this]
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), key s⟩

/-- Finitely many closed collapsible sets which meet one another in finitely many points of their
edges make a collapsible set. -/
theorem IsGraphCollapsible.iUnion [T2Space M] {κ : Type*} [Finite κ] {K R : κ → Set M}
    (h : ∀ k, IsGraphCollapsible J (K k) (R k)) (hK : ∀ k, IsClosed (K k))
    (hmeet : Pairwise fun k l => K k ∩ K l ⊆ R k ∧ (K k ∩ K l).Finite) :
    IsGraphCollapsible J (⋃ k, K k) (⋃ k, R k) := by
  classical
  have := Fintype.ofFinite κ
  intro F hF hFR
  set P := F ∪ ⋃ (k) (l) (_ : k ≠ l), K k ∩ K l
  have hP : P.Finite := hF.union (finite_iUnion fun k => finite_iUnion fun l =>
    finite_iUnion fun hkl => (hmeet hkl).2)
  choose L hL hLK hPL hsq using fun k => h k (P ∩ R k) (hP.inter_of_left _) inter_subset_right
  have hdbl : ∀ k l, k ≠ l → K k ∩ K l ⊆ L k := fun k l hkl x hx => hPL k
    ⟨Or.inr (mem_iUnion₂.2 ⟨k, l, mem_iUnion.2 ⟨hkl, hx⟩⟩), (hmeet hkl).1 hx⟩
  refine ⟨⋃ k, L k, ?_, iUnion_mono hLK, fun x hx => ?_, ?_⟩
  · simpa using IsArcUnion.biUnion Finset.univ (fun k _ => hL k) fun k _ l _ hkl =>
      (hmeet hkl).2.subset (inter_subset_inter (hLK k) (hLK l))
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hFR hx)
    exact mem_iUnion.2 ⟨k, hPL k ⟨Or.inl hx, hk⟩⟩
  · simpa using SqueezesOnto.biUnion Finset.univ (fun k _ => hsq k) (fun k _ => hLK k)
      (fun k _ => hK k) fun k _ l _ hkl => disjoint_left.2 fun x hx hxl =>
        hx.2 (hdbl k l hkl ⟨hx.1, hxl⟩)

/-- A core circle is path connected. -/
private theorem IsTube.isPathConnected_core {C : ℂ × ℂ → M}
    (hC : IsTube J circlePeriods C) : IsPathConnected ((range fun s : ℝ => C ((s : ℂ), 0))) := by
  have : PathConnectedSpace ℝ := inferInstance
  exact isPathConnected_range (hC.contMDiff.continuous.comp (by fun_prop))

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι)

/-- The core of a socket is a middle line of its torus. -/
theorem socket_core_apply (s : Bool) (pq : {pq // pq ∈ T.pairs}) (t : ℝ) :
    T.socket s pq ((t : ℂ), 0) =
      T.torus pq.1 ((1 + Complex.I) / 2 + (if s then 1 else Complex.I) * t, 0) := by
  simp [socket, gridCircle]

/-- A socket lies on the punctured torus of its pair and in the grid. -/
theorem core_socket_subset (s : Bool) (pq : {pq // pq ∈ T.pairs}) :
    (range fun u : ℝ => T.socket s pq ((u : ℂ), 0)) ⊆ T.punctured pq.1 ∩ T.grid pq.1.1.1 := by
  rintro _ ⟨t, rfl⟩
  simp only [T.socket_core_apply]
  refine ⟨⟨_, fun l hl => ?_, rfl⟩, T.mem_grid pq.2 ?_⟩
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
    have h : ∀ j : ℤ, 1 / 2 ≤ |(1 / 2 : ℝ) - j| := fun j => by
      rcases le_or_gt j 0 with h0 | h0
      · have : (j : ℝ) ≤ 0 := by exact_mod_cast h0
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
        rw [abs_of_nonpos (by linarith)]; linarith
    refine T.tubeRadius_pos.2.2.le.trans ?_
    cases s
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      have e : ((1 + Complex.I) / 2 + (if false then 1 else Complex.I) * (t : ℂ) - l).re
          = 1 / 2 - m := by simp [hm]
      rw [e]
      linarith [h m]
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      have e : ((1 + Complex.I) / 2 + (if true then 1 else Complex.I) * (t : ℂ) - l).im
          = 1 / 2 - n := by simp [hn]
      rw [e]
      linarith [h n]
  · cases s
    · exact Or.inl ⟨0, by simp⟩
    · exact Or.inr ⟨0, by simp⟩

/-- The grid of a stage is covered by its sockets. -/
theorem grid_subset_iUnion_socket (i : ι) :
    T.grid i ⊆ ⋃ (pq : {pq // pq ∈ T.pairs}) (_ : pq.1.1.1 = i),
      (range fun s : ℝ => T.socket true pq ((s : ℂ), 0)) ∪ (range fun s : ℝ => T.socket false pq ((s : ℂ), 0)) := by
  intro y hy
  obtain ⟨pq, h, hy⟩ := mem_iUnion₂.1 hy
  obtain ⟨hi, z, ⟨-, -, hz⟩, rfl⟩ := mem_iUnion.1 hy
  refine mem_iUnion₂.2 ⟨⟨pq, h⟩, hi, ?_⟩
  have hper : ∀ w, w - z ∈ gaussLattice → T.torus pq (w, 0) = T.torus pq (z, 0) := fun w hw =>
    (((T.isTube_torus pq h).eq_iff (z, 0) (w, 0)).2 ⟨rfl, hw⟩).symm
  rcases hz with hz | hz
  · refine Or.inr ⟨z.im - 1 / 2, ?_⟩
    simp only [T.socket_core_apply]
    refine hper _ (mem_gaussLattice.2 ⟨?_, 0, by simp⟩)
    rcases (abs_eq (by norm_num)).1 hz with h' | h'
    · exact ⟨0, by simp [h']⟩
    · exact ⟨1, by simp [h']; norm_num⟩
  · refine Or.inl ⟨z.re - 1 / 2, ?_⟩
    simp only [T.socket_core_apply]
    refine hper _ (mem_gaussLattice.2 ⟨⟨0, by simp⟩, ?_⟩)
    rcases (abs_eq (by norm_num)).1 hz with h' | h'
    · exact ⟨0, by simp [h']⟩
    · exact ⟨1, by simp [h']; norm_num⟩

/-- The two sockets of a torus meet in one point. -/
theorem socket_inter (pq : {pq // pq ∈ T.pairs}) :
    ((range fun s : ℝ => T.socket true pq ((s : ℂ), 0)) ∩ (range fun s : ℝ => T.socket false pq ((s : ℂ), 0))).Finite := by
  refine (finite_singleton (T.torus pq.1 ((1 + Complex.I) / 2, 0))).subset ?_
  rintro _ ⟨⟨t, rfl⟩, u, hu⟩
  simp only [T.socket_core_apply] at hu ⊢
  obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1
    ((T.isTube_torus _ pq.2).eq_iff _ _ |>.1 hu).2
  have ht : (t : ℝ) = m := by simpa using hm
  have := (T.isTube_torus _ pq.2).apply_add (mem_gaussLattice.2 ⟨⟨m, by simp⟩, 0, by simp⟩ :
    ((m : ℂ)) ∈ gaussLattice) ((1 + Complex.I) / 2) 0
  simpa [ht] using this

end TubedDiscs

/-- A disc is not finite: its rim is embedded. -/
theorem PlumbedDiscs.infinite_disc {ι : Type*} (D : PlumbedDiscs J M ι) (i : ι) :
    (D.disc i).Infinite := by
  have hinj : InjOn (fun x : ℂ => D.toFun i (x, 0)) (sphere 0 1) := fun x hx y hy he => by
    have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
    obtain ⟨-, hxy, -⟩ | ⟨pq, hpq, ⟨-, -, h1, -⟩ | ⟨-, -, -, h1⟩⟩ :=
      PlumbedDiscs.eq_cases (sphere_subset_closedBall hx) (sphere_subset_closedBall hy) h0 h0 he
    · exact hxy
    · rw [sheetFlip_zero, add_zero] at h1
      linarith [(D.norm_pairs pq hpq).1, D.radius_pos, h1 ▸ mem_sphere_zero_iff_norm.1 hx]
    · rw [sheetFlip_zero, add_zero] at h1
      linarith [(D.norm_pairs pq hpq).2, D.radius_pos, h1 ▸ mem_sphere_zero_iff_norm.1 hx]
  have hs : (sphere (0 : ℂ) 1).Infinite := by
    refine ((isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one).isPreconnected
      |>.infinite_of_nontrivial ⟨1, by simp, -1, by simp, by norm_num⟩)
  exact (hs.image hinj).mono (image_mono sphere_subset_closedBall)

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **The parts of a storey with sets hung on its caps.**  One part on each circle: disjoint,
compact, meeting `X` in the circle, staying collapsible from it when sets collapsible together
with their discs are hung on the discs of the caps, with a potential of every path transport of
an open set which is trivial on the double point loops of the caps. -/
theorem IsStorey.exists_components_hung.{v} {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) :
    ∃ K : κ → Set M,
      S = ⋃ k, K k ∧ Pairwise (Disjoint on K) ∧ (∀ k, IsCompact (K k)) ∧
      (∀ k, K k ∩ X = (range fun s : ℝ => C k ((s : ℂ), 0))) ∧
      (∀ d ∈ P, Finite d.1 ∧ ∀ i, ∃ k, d.2.disc i ⊆ K k) ∧
      (∀ Z : (Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.1) → Set M,
        (∀ s, s.1 ∈ P → IsClosed (Z s) ∧ Z s ∩ (S ∪ X) ⊆ s.1.2.disc s.2 ∧
          IsGraphCollapsible J (s.1.2.disc s.2 ∪ Z s) (s.1.2.rim s.2)) →
        (∀ s t, s.1 ∈ P → t.1 ∈ P → s ≠ t → Disjoint (Z s) (Z t)) →
        ∀ k, IsGraphCollapsible J (K k ∪ ⋃ s ∈ {s | s.1 ∈ P ∧ s.1.2.disc s.2 ⊆ K k}, Z s)
          ((range fun s : ℝ => C k ((s : ℂ), 0)))) ∧
      P.Finite ∧ (∀ d ∈ P, d.2.IsBalancedSelf ∧ d.2.support ⊆ S) ∧
      ∀ W : Set M, (∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
          l.Homotopic (Path.refl a)) →
        S ⊆ W → ∀ (G : Type v) [Group G] (τ : PathTransport ↥W G),
        (∀ d ∈ P, ∀ pq ∈ d.2.pairs, pq.1.1 = pq.2.1 → ∀ (x : ↥W) (γ : Path x x),
          (∀ t : I, (γ t : M) = d.2.toFun pq.1.1
            ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) → τ.toFun γ = 1) →
        ∀ k, IsPotentialPiece τ (Subtype.val ⁻¹' K k : Set ↥W) := by
  induction h with
  | @caps X κ _ C D hX hC hD =>
    have hself : ∀ {i j : κ} {x y : ℂ}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        D.toFun i (x, 0) = D.toFun j (y, 0) → i = j := fun {i j x y} hx hy he => by
      have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
      obtain ⟨hij, -⟩ | ⟨pq, hpq, ⟨hi, hj, -⟩ | ⟨hi, hj, -⟩⟩ :=
        PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hy) h0 h0 he
      exacts [hij, hi.symm.trans ((hD.1 pq hpq).trans hj), hi.symm.trans ((hD.1 pq hpq).symm.trans hj)]
    refine ⟨D.disc, rfl, fun i j hij => ?_, fun i => ?_, fun i => ?_, ?_, fun Z hZ _ i => ?_,
      finite_singleton _, ?_, fun W hWX hSW G _ τ hcaps i => ?_⟩
    · exact disjoint_left.2 fun _ ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => hij
        (hself (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hy) (hx'.trans hy'.symm))
    · exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn fun x hx =>
        (D.contMDiffAt_disc i ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two)).1
          |>.continuousAt.continuousWithinAt
    · rw [← (hC i).rim_eq]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, hxX⟩
        exact ⟨x, mem_sphere_zero_iff_norm.2 ((hX i x hx).1 hxX), rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨⟨x, sphere_subset_closedBall hx, rfl⟩,
          (hX i x (sphere_subset_closedBall hx)).2 (mem_sphere_zero_iff_norm.1 hx)⟩
    · rintro d rfl
      exact ⟨inferInstanceAs (Finite κ), fun i => ⟨i, subset_rfl⟩⟩
    · have hslots : {s : Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.1 |
          s.1 ∈ ({⟨κ, D⟩} : Set (Σ ι : Type u, PlumbedDiscs J M ι)) ∧
            s.1.2.disc s.2 ⊆ D.disc i} = {⟨⟨κ, D⟩, i⟩} := by
        ext ⟨d, j⟩
        refine ⟨?_, fun h => by cases h; exact ⟨rfl, subset_rfl⟩⟩
        rintro ⟨rfl, hji⟩
        obtain ⟨_, hy⟩ := (D.infinite_disc j).nonempty
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨y, hy, he⟩ := hji (mem_image_of_mem _ hx)
        rw [hself (mem_closedBall_zero_iff.1 hy) (mem_closedBall_zero_iff.1 hx) he]
        rfl
      rw [hslots, biUnion_singleton, ← (hC i).rim_eq]
      exact (hZ ⟨⟨κ, D⟩, i⟩ rfl).2.2
    · rintro d rfl
      exact ⟨hD, subset_rfl⟩
    · refine D.isPotentialPiece_disc τ hWX i ((subset_iUnion D.disc i).trans hSW)
        fun pq hpq hi hj x γ hγ => hcaps _ rfl pq hpq (hi.trans hj.symm) x γ fun t => ?_
      rw [hγ t, hi]
  | @stage X κ _ C n A B capsA capsB T hX hC hoff _ hA hB ihA ihB =>
    obtain ⟨KA, rfl, hAd, hAc, hAX, hAslot, hAcol, hAfin, hAcaps, hAnull⟩ := ihA
    obtain ⟨KB, rfl, hBd, hBc, hBX, hBslot, hBcol, hBfin, hBcaps, hBnull⟩ := ihB
    classical
    set KC : Bool × {pq // pq ∈ T.pairs} → Set M := fun a => cond a.1 (KA a.2) (KB a.2) with hKC
    set core : Bool × {pq // pq ∈ T.pairs} → Set M := fun a => (range fun s : ℝ => T.socket a.1 a.2 ((s : ℂ), 0))
    have hcore_stage : ∀ a, core a ⊆ T.punctured a.2.1 ∧ core a ⊆ T.stage a.2.1.1.1 := fun a =>
      ⟨fun y hy => (T.core_socket_subset a.1 a.2 hy).1, fun y hy => T.mem_stage_iff.2
        (Or.inr ⟨_, a.2.2, rfl, Or.inr (T.core_socket_subset a.1 a.2 hy).1⟩)⟩
    have hcoreK : ∀ a, core a ⊆ KC a := by
      rintro ⟨_ | _, q⟩
      exacts [(hBX q).symm.subset.trans inter_subset_left,
        (hAX q).symm.subset.trans inter_subset_left]
    have hKC_base : ∀ a, KC a ∩ (X ∪ ⋃ k, T.stage k) ⊆ core a := by
      rintro ⟨_ | _, q⟩ y ⟨hy, hy'⟩
      exacts [(hBX q).subset ⟨hy, Or.inl hy'⟩, (hAX q).subset ⟨hy, hy'⟩]
    have hBA : ∀ q q', KB q ∩ KA q' ⊆ core (false, q) ∩ core (true, q') := fun q q' y hy => by
      have h1 : y ∈ core (false, q) := (hBX q).subset ⟨hy.1, Or.inr (mem_iUnion.2 ⟨q', hy.2⟩)⟩
      exact ⟨h1, (hAX q').subset ⟨hy.2,
        Or.inr (mem_iUnion.2 ⟨_, (hcore_stage (false, q)).2 h1⟩)⟩⟩
    have hcore_eq : ∀ a b {y}, y ∈ core a → y ∈ core b → a.2 = b.2 := fun a b y ha hb => Subtype.ext
      (T.eq_of_mem_tube_or_punctured a.2.2 b.2.2 (Or.inr ((hcore_stage a).1 ha))
        (Or.inr ((hcore_stage b).1 hb)))
    have hmeet : ∀ a b, a ≠ b →
        KC a ∩ KC b ⊆ core a ∩ core b ∧ (KC a ∩ KC b).Finite := by
      intro a b hab
      suffices hsub : KC a ∩ KC b ⊆ core a ∩ core b ∧ (core a ∩ core b).Finite from
        ⟨hsub.1, hsub.2.subset hsub.1⟩
      rcases a with ⟨_ | _, p⟩ <;> rcases b with ⟨_ | _, q⟩
      · have hne : p ≠ q := fun e => hab (by rw [e])
        have h0 : KB p ∩ KB q = ∅ := (hBd hne).inter_eq
        exact ⟨by simp [hKC, h0], finite_empty.subset fun y hy => hne (hcore_eq _ _ hy.1 hy.2)⟩
      · refine ⟨hBA p q, ?_⟩
        by_cases hpq : p = q
        · subst hpq
          exact (T.socket_inter p).subset fun y hy => ⟨hy.2, hy.1⟩
        · exact finite_empty.subset fun y hy => hpq (hcore_eq _ _ hy.1 hy.2)
      · refine ⟨fun y hy => (hBA q p ⟨hy.2, hy.1⟩).symm, ?_⟩
        by_cases hpq : p = q
        · subst hpq
          exact T.socket_inter p
        · exact finite_empty.subset fun y hy => hpq (hcore_eq _ _ hy.1 hy.2)
      · have hne : p ≠ q := fun e => hab (by rw [e])
        have h0 : KA p ∩ KA q = ∅ := (hAd hne).inter_eq
        exact ⟨by simp [hKC, h0], finite_empty.subset fun y hy => hne (hcore_eq _ _ hy.1 hy.2)⟩
    have hKCc : ∀ a, IsCompact (KC a) := by
      rintro ⟨_ | _, q⟩
      exacts [hBc q, hAc q]
    let ch : κ → Set (Bool × {pq // pq ∈ T.pairs}) := fun k => {a | a.2.1.1.1 = k}
    set K : κ → Set M := fun k => T.stage k ∪ ⋃ a : ch k, KC a with hKdef
    have hstageKC : ∀ k a, T.stage k ∩ KC a ⊆ core a ∧ ((T.stage k ∩ KC a).Nonempty → a ∈ ch k) := by
      refine fun k a => ⟨fun y hy => hKC_base a ⟨hy.2, Or.inr (mem_iUnion.2 ⟨k, hy.1⟩)⟩, ?_⟩
      rintro ⟨y, hy⟩
      by_contra hne
      exact disjoint_left.1 (T.disjoint_stage hne) ((hcore_stage a).2
        (hKC_base a ⟨hy.2, Or.inr (mem_iUnion.2 ⟨k, hy.1⟩)⟩)) hy.1
    have hKCX : ∀ a, Disjoint (KC a) X := fun a => disjoint_left.2 fun y hy hyX =>
      disjoint_left.1 (hoff _ a.2.2) (Or.inr ((hcore_stage a).1 (hKC_base a ⟨hy, Or.inl hyX⟩))) hyX
    have hKCsub : ∀ a, KC a ⊆ K a.2.1.1.1 := fun a y hy =>
      Or.inr (mem_iUnion.2 ⟨(⟨a, rfl⟩ : ch a.2.1.1.1), hy⟩)
    refine ⟨K, ?_, fun k l hkl => ?_, fun k => ?_, fun k => ?_, ?_, fun Z hZ hZd k => ?_,
      hAfin.union hBfin, ?_, fun W hWX hSW G _ τ hcaps k => ?_⟩
    · ext y
      constructor
      · rintro ((hy | hy) | hy) <;> obtain ⟨q, hq⟩ := mem_iUnion.1 hy
        · exact mem_iUnion.2 ⟨q, Or.inl hq⟩
        · exact mem_iUnion.2 ⟨q.1.1.1, Or.inr (mem_iUnion.2 ⟨⟨(true, q), rfl⟩, hq⟩)⟩
        · exact mem_iUnion.2 ⟨q.1.1.1, Or.inr (mem_iUnion.2 ⟨⟨(false, q), rfl⟩, hq⟩)⟩
      · intro hy
        obtain ⟨k, hy | hy⟩ := mem_iUnion.1 hy
        · exact Or.inl (Or.inl (mem_iUnion.2 ⟨k, hy⟩))
        · obtain ⟨⟨⟨s, q⟩, hs⟩, hyq⟩ := mem_iUnion.1 hy
          cases s
          · exact Or.inr (mem_iUnion.2 ⟨q, hyq⟩)
          · exact Or.inl (Or.inr (mem_iUnion.2 ⟨q, hyq⟩))
    · refine disjoint_left.2 ?_
      rintro y (hy | hy) (hy' | hy')
      · exact disjoint_left.1 (T.disjoint_stage hkl) hy hy'
      · obtain ⟨⟨a, ha⟩, hya⟩ := mem_iUnion.1 hy'
        exact hkl (((hstageKC k a).2 ⟨y, hy, hya⟩).symm.trans ha)
      · obtain ⟨⟨a, ha⟩, hya⟩ := mem_iUnion.1 hy
        exact hkl (ha.symm.trans ((hstageKC l a).2 ⟨y, hy', hya⟩))
      · obtain ⟨⟨a, ha⟩, hya⟩ := mem_iUnion.1 hy
        obtain ⟨⟨b, hb⟩, hyb⟩ := mem_iUnion.1 hy'
        have hab : a ≠ b := fun e => hkl (ha.symm.trans (e ▸ hb))
        have := (hmeet a b hab).1 ⟨hya, hyb⟩
        exact hkl (ha.symm.trans ((congrArg (fun q : {pq // pq ∈ T.pairs} => q.1.1.1)
          (hcore_eq a b this.1 this.2)).trans hb))
    · exact (T.isCompact_stage k).union (isCompact_iUnion fun a => hKCc a)
    · refine Subset.antisymm ?_ fun y hy => ?_
      · rintro y ⟨hy | hy, hyX⟩
        · rw [← (hC k).rim_eq, ← T.stage_inter_eq_rim hX hoff k]
          exact ⟨hy, hyX⟩
        · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
          exact absurd hyX (disjoint_left.1 (hKCX a) ha)
      · rw [← (hC k).rim_eq, ← T.stage_inter_eq_rim hX hoff k] at hy
        exact ⟨Or.inl hy.1, hy.2⟩
    · rintro d (hd | hd)
      · exact ⟨(hAslot d hd).1, fun i => ((hAslot d hd).2 i).elim
          fun q hq => ⟨_, hq.trans (hKCsub (true, q))⟩⟩
      · exact ⟨(hBslot d hd).1, fun i => ((hBslot d hd).2 i).elim
          fun q hq => ⟨_, hq.trans (hKCsub (false, q))⟩⟩
    · -- the part collapses: first the stage, then the children with what hangs on their caps
      let PC : Bool → Set (Σ ι : Type u, PlumbedDiscs J M ι) := fun b => cond b capsA capsB
      let sl : Bool × {pq // pq ∈ T.pairs} → Set (Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.1) :=
        fun a => {s | s.1 ∈ PC a.1 ∧ s.1.2.disc s.2 ⊆ KC a}
      have hPC : ∀ b, PC b ⊆ capsA ∪ capsB := by
        rintro ⟨_ | _⟩
        exacts [subset_union_right, subset_union_left]
      set KZ : Bool × {pq // pq ∈ T.pairs} → Set M := fun a => KC a ∪ ⋃ s ∈ sl a, Z s with hKZ
      have hPfin : (capsA ∪ capsB).Finite := hAfin.union hBfin
      have hslfin : ∀ a, (sl a).Finite := fun a => by
        have := hPfin.to_subtype
        have : ∀ d : ↥(capsA ∪ capsB), Finite d.1.1 := fun d =>
          d.2.elim (fun h => (hAslot _ h).1) fun h => (hBslot _ h).1
        exact (finite_range fun q : Σ d : ↥(capsA ∪ capsB), d.1.1 =>
          (⟨q.1.1, q.2⟩ : Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.1)).subset
          fun s hs => ⟨⟨⟨s.1, hPC _ hs.1⟩, s.2⟩, rfl⟩
      have hKZc : ∀ a, IsClosed (KZ a) := fun a => (hKCc a).isClosed.union
        ((hslfin a).isClosed_biUnion fun s hs => (hZ s (hPC _ hs.1)).1)
      have hin : ∀ a, KC a ⊆ ((⋃ k, T.stage k) ∪ ⋃ q, KA q) ∪ ⋃ q, KB q := by
        rintro ⟨_ | _, q⟩ y hy
        exacts [Or.inr (mem_iUnion.2 ⟨q, hy⟩), Or.inl (Or.inr (mem_iUnion.2 ⟨q, hy⟩))]
      have hdisc : ∀ {a s y}, s ∈ sl a → y ∈ Z s →
          y ∈ ((⋃ k, T.stage k) ∪ ⋃ q, KA q) ∪ (⋃ q, KB q) ∪ X → y ∈ KC a := fun hs hy hy' =>
        hs.2 ((hZ _ (hPC _ hs.1)).2.1 ⟨hy, hy'⟩)
      have hmeetZ : ∀ a b, a ≠ b → KZ a ∩ KZ b ⊆ KC a ∩ KC b := by
        rintro a b hab y ⟨hya, hyb⟩
        rcases hya with hya | hya <;> rcases hyb with hyb | hyb
        · exact ⟨hya, hyb⟩
        · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hyb
          exact ⟨hya, hdisc hs hys (Or.inl (hin a hya))⟩
        · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hya
          exact ⟨hdisc hs hys (Or.inl (hin b hyb)), hyb⟩
        · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hya
          obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hyb
          obtain rfl : s = t := by_contra fun hst =>
            disjoint_left.1 (hZd s t (hPC _ hs.1) (hPC _ ht.1) hst) hys hyt
          exact absurd ((hmeet a b hab).2.subset (subset_inter hs.2 ht.2))
            (s.1.2.infinite_disc s.2)
      have hchildren : IsGraphCollapsible J (⋃ a : ch k, KZ a) (⋃ a : ch k, core a) :=
        IsGraphCollapsible.iUnion (fun a => by
            rcases a with ⟨⟨_ | _, q⟩, -⟩
            · exact hBcol Z (fun s hs => ⟨(hZ s (Or.inr hs)).1, fun y hy => (hZ s (Or.inr hs)).2.1
                ⟨hy.1, hy.2.elim (fun h => Or.inl (Or.inr h)) fun h => h.elim
                  (fun h => h.elim Or.inr fun h => Or.inl (Or.inl (Or.inl h)))
                  fun h => Or.inl (Or.inl (Or.inr h))⟩, (hZ s (Or.inr hs)).2.2⟩)
                (fun s t hs ht => hZd s t (Or.inr hs) (Or.inr ht)) q
            · exact hAcol Z (fun s hs => ⟨(hZ s (Or.inl hs)).1, fun y hy => (hZ s (Or.inl hs)).2.1
                ⟨hy.1, hy.2.elim (fun h => Or.inl (Or.inl (Or.inr h))) fun h => h.elim Or.inr
                  fun h => Or.inl (Or.inl (Or.inl h))⟩, (hZ s (Or.inl hs)).2.2⟩)
                (fun s t hs ht => hZd s t (Or.inl hs) (Or.inl ht)) q)
          (fun a => hKZc a) fun a b hab => by
            have hne : (a : Bool × {pq // pq ∈ T.pairs}) ≠ b := fun e => hab (Subtype.ext e)
            have := hmeet a b hne
            exact ⟨(hmeetZ a b hne).trans (this.1.trans inter_subset_left),
              this.2.subset (hmeetZ a b hne)⟩
      have hgrid : (⋃ a : ch k, core a) = T.grid k := by
        refine Subset.antisymm (iUnion_subset fun a => ?_) fun y hy => ?_
        · have ha : a.1.2.1.1.1 = k := a.2
          exact fun y hy => ha ▸ (T.core_socket_subset _ _ hy).2
        · obtain ⟨q, hq, h1 | h1⟩ := mem_iUnion₂.1 (T.grid_subset_iUnion_socket k hy)
          exacts [mem_iUnion.2 ⟨⟨(true, q), hq⟩, h1⟩, mem_iUnion.2 ⟨⟨(false, q), hq⟩, h1⟩]
      rw [hgrid] at hchildren
      have heq : K k ∪ (⋃ s ∈ {s : Σ d : (Σ ι : Type u, PlumbedDiscs J M ι), d.1 |
          s.1 ∈ capsA ∪ capsB ∧ s.1.2.disc s.2 ⊆ K k}, Z s) = T.stage k ∪ ⋃ a : ch k, KZ a := by
        refine Subset.antisymm ?_ ?_
        · rintro y ((hy | hy) | hy)
          · exact Or.inl hy
          · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
            exact Or.inr (mem_iUnion.2 ⟨a, Or.inl ha⟩)
          · obtain ⟨s, ⟨hsP, hsK⟩, hys⟩ := mem_iUnion₂.1 hy
            have hchild : ∃ a, s ∈ sl a := by
              rcases hsP with h | h
              · obtain ⟨q, hq⟩ := (hAslot _ h).2 s.2
                exact ⟨(true, q), h, hq⟩
              · obtain ⟨q, hq⟩ := (hBslot _ h).2 s.2
                exact ⟨(false, q), h, hq⟩
            obtain ⟨a, ha⟩ := hchild
            obtain ⟨x, hx⟩ := (s.1.2.infinite_disc s.2).nonempty
            have hak : a ∈ ch k := by
              rcases hsK hx with hxs | hxs
              · exact (hstageKC k a).2 ⟨x, hxs, ha.2 hx⟩
              · obtain ⟨b, hb⟩ := mem_iUnion.1 hxs
                rcases eq_or_ne a b.1 with rfl | hne
                · exact b.2
                · have h' := (hmeet a b hne).1 ⟨ha.2 hx, hb⟩
                  exact (congrArg (fun q : {pq // pq ∈ T.pairs} => q.1.1.1)
                    (hcore_eq a b h'.1 h'.2)).trans b.2
            exact Or.inr (mem_iUnion.2 ⟨⟨a, hak⟩, Or.inr (mem_iUnion₂.2 ⟨s, ha, hys⟩)⟩)
        · rintro y (hy | hy)
          · exact Or.inl (Or.inl hy)
          · obtain ⟨a, hy | hy⟩ := mem_iUnion.1 hy
            · exact Or.inl (Or.inr (mem_iUnion.2 ⟨a, hy⟩))
            · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
              exact Or.inr (mem_iUnion₂.2 ⟨s, ⟨hPC _ hs.1,
                hs.2.trans fun z hz => Or.inr (mem_iUnion.2 ⟨a, hz⟩)⟩, hys⟩)
      rw [heq]
      refine hchildren.union (T.isClosed_stage k) (isClosed_iUnion_of_finite fun a => hKZc a)
        (T.grid_subset_stage k) ?_ ?_ fun F hF hFR => ?_
      · rw [← hgrid]
        exact iUnion_mono fun a => (hcoreK a).trans subset_union_left
      · rintro y ⟨hy, hy'⟩
        obtain ⟨a, ha⟩ := mem_iUnion.1 hy'
        rw [← hgrid]
        refine mem_iUnion.2 ⟨a, (hstageKC k a).1 ⟨hy, ?_⟩⟩
        refine ha.elim id fun ha => ?_
        obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 ha
        exact hdisc hs hys (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hy⟩))))
      · rw [← (hC k).rim_eq] at hFR
        obtain ⟨P, hPs, hPf, rfl⟩ := exists_subset_image_finite_and.1 ⟨F, hFR, hF, rfl⟩
        obtain ⟨L, hL, hLs, hLg, hLF, hsq⟩ := T.exists_squeezesOnto_stage k hPf.toFinset
        refine ⟨L, hL, hLs, ?_, hLg, hsq⟩
        rintro _ ⟨x, hx, rfl⟩
        exact hLF x (hPf.mem_toFinset.2 hx)
          (T.mem_kept_of_norm_eq_one (mem_sphere_zero_iff_norm.1 (hPs hx)))
    · rintro d (hd | hd)
      · exact ⟨(hAcaps d hd).1, (hAcaps d hd).2.trans
          (subset_union_right.trans subset_union_left)⟩
      · exact ⟨(hBcaps d hd).1, (hBcaps d hd).2.trans subset_union_right⟩
    · -- the loops die: children first
      have hWA : (⋃ q, KA q) ⊆ W := (subset_union_right.trans subset_union_left).trans hSW
      have hWB : (⋃ q, KB q) ⊆ W := subset_union_right.trans hSW
      have hpiece : ∀ a, IsPotentialPiece τ (Subtype.val ⁻¹' KC a : Set ↥W) := by
        rintro ⟨_ | _, q⟩
        exacts [hBnull W hWX hWB G τ (fun d hd => hcaps d (Or.inr hd)) q,
          hAnull W hWX hWA G τ (fun d hd => hcaps d (Or.inl hd)) q]
      have hstageW : T.stage k ⊆ W :=
        ((subset_iUnion T.stage k).trans (subset_union_left.trans subset_union_left)).trans hSW
      have hstage : IsPotentialPiece τ (Subtype.val ⁻¹' T.stage k : Set ↥W) := by
        refine T.isPotentialPiece_stage τ hWX k hstageW fun pq hpq hi x γ w hw hγ => ?_
        have hline : ∀ t, γ t ∈ (Subtype.val ⁻¹' KC (decide (w = 1), ⟨pq, hpq⟩) : Set ↥W) := by
          intro t
          refine hcoreK _ ⟨(t : ℝ), ?_⟩
          simp only [T.socket_core_apply, hγ t]
          refine ((T.isTube_torus pq hpq).eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ?_⟩
          have hI : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
          rcases hw with rfl | rfl
          · exact ⟨⟨-1, by simp; ring⟩, -1, by simp; ring⟩
          · exact ⟨⟨-1, by simp [hI]; ring⟩, -1, by simp [hI]; ring⟩
        exact (hpiece _).toFun_eq_one γ hline
      -- attach the children one after another
      have htube : ∀ a : ch k, IsPathConnected (Subtype.val ⁻¹' core a : Set ↥W) := fun a =>
        (T.isTube_socket a.1.1 a.1.2).isPathConnected_core.preimage_coe
          fun y hy => hstageW (((a.2 : a.1.2.1.1.1 = k)) ▸ (hcore_stage a).2 hy)
      have hall : ∀ s : Finset (ch k),
          IsPotentialPiece τ (Subtype.val ⁻¹' (T.stage k ∪ ⋃ a ∈ s, KC a) : Set ↥W) := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using hstage
        | insert a s has ih =>
          rw [Finset.set_biUnion_insert, union_left_comm, union_comm, preimage_union]
          refine ih.union hWX (hpiece a) ?_
          convert htube a using 1
          rw [← preimage_inter]
          refine congrArg _ (Subset.antisymm ?_ fun y hy => ?_)
          · rintro y ⟨hy | hy, hya⟩
            · exact (hstageKC k a).1 ⟨hy, hya⟩
            · obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
              exact ((hmeet b a fun e => has ((Subtype.ext e : b = a) ▸ hb)).1 ⟨hyb, hya⟩).2
          · exact ⟨Or.inl ((a.2 : a.1.2.1.1.1 = k) ▸ (hcore_stage a).2 hy), hcoreK a hy⟩
      have := Fintype.ofFinite (ch k)
      simpa [hKdef] using hall Finset.univ

/-- A plumbed disc squeezes from its rim onto graphs. -/
theorem PlumbedDiscs.isGraphCollapsible_disc {ι : Type*} (D : PlumbedDiscs J M ι) (i : ι) :
    IsGraphCollapsible J (D.disc i) (D.rim i) := by
  intro F hF hFR
  obtain ⟨P, hPs, hPf, rfl⟩ := exists_subset_image_finite_and.1 ⟨F, hFR, hF, rfl⟩
  obtain ⟨A, hA, hAD, hAF, hsq⟩ := D.exists_squeezesOnto_discImage i hPf.toFinset
  refine ⟨A, hA, hAD, ?_, hsq⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hAF x (hPf.mem_toFinset.2 hx) (mem_sphere_zero_iff_norm.1 (hPs hx)).le

/-- **The parts of a storey.**  One part on each circle: disjoint, compact, meeting `X` in the
circle, collapsible from it, with null loops in any open set in which the double point loops of
the caps die. -/
theorem IsStorey.exists_components {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) :
    ∃ K : κ → Set M,
      S = ⋃ k, K k ∧ Pairwise (Disjoint on K) ∧ (∀ k, IsCompact (K k)) ∧
      (∀ k, K k ∩ X = (range fun s : ℝ => C k ((s : ℂ), 0))) ∧
      (∀ k, IsGraphCollapsible J (K k) ((range fun s : ℝ => C k ((s : ℂ), 0)))) ∧
      P.Finite ∧ (∀ d ∈ P, d.2.IsBalancedSelf ∧ d.2.support ⊆ S) ∧
      ∀ W : Set M, (∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
          l.Homotopic (Path.refl a)) →
        S ⊆ W → (∀ d ∈ P, d.2.HasNullDoubleLoops W) →
        ∀ k, LoopNullPiece (Subtype.val ⁻¹' K k : Set ↥W) := by
  obtain ⟨K, hS, hd, hc, hX, -, hcol, hfin, hcaps, hnull⟩ := h.exists_components_hung
  refine ⟨K, hS, hd, hc, hX, fun k => ?_, hfin, hcaps, fun W hWX hSW hloops k =>
    LoopNullPiece.of_forall fun G _ τ => hnull W hWX hSW G τ (fun d hd pq hpq hij x γ hγ =>
      (τ.map_homotopic (hloops d hd pq hpq hij x γ hγ)).trans (PathTransport.map_refl τ _)) k⟩
  simpa using hcol (fun _ => ∅)
    (fun s _ => ⟨isClosed_empty, by simp, by simpa using s.1.2.isGraphCollapsible_disc s.2⟩)
    (fun _ _ _ _ _ => disjoint_empty _) k

/-- A storey meets what it is built on exactly in its core circles. -/
theorem IsStorey.inter_eq_cores {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ} {S : Set M}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} (h : IsStorey J X C n P S) : S ∩ X = ⋃ k, range fun s : ℝ => C k ((s : ℂ), 0) := by
  obtain ⟨K, rfl, -, -, hKX, -⟩ := h.exists_components
  rw [iUnion_inter]
  exact iUnion_congr hKX

end DiscEmbedding

end
