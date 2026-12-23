/-
Dual tori of the caps of a storey in thin open sets.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyChildren
import Canon.Lemmas.DiscEmbedding.Grope.StoreyUpper

/-!
# Dual tori of caps in thin sets

A family of caps leaves the sockets `s` of its top stage. The normal circle tori over parallels
of the other sockets, on that stage, meet it once and the other families not at all. In an open
set off the body which holds a neighbourhood of an upper part less the body their two curves are
null-homotopic: the parallel bounds, through the stage, a cap on the other socket, the small
circle shrinks, and the body is negligible.

## Main results

* `DiscEmbedding.IsTopStage.exists_dualTori`: the dual tori of a family of caps.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]

/-- **Dual tori of a family of caps in an open set off the body.** At no level do they meet a
cap of another family. -/
theorem IsTopStage.exists_dualTori {X S K L : Set M}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {κ' : Type u} {T : TubedDiscs J M κ'} {s : Bool}
    {D : PlumbedDiscs J M {pq // pq ∈ T.pairs}} (htop : IsTopStage J X P S T s D)
    (a : IsUpperPart J X P S (storeyBody P S) K L)
    (hp : ∀ pq ∈ T.pairs, T.punctured pq ⊆ K ∧ Disjoint (T.punctured pq) L)
    (hP : P.Finite) (hclosed : ∀ e ∈ P, IsClosed e.2.support) {N U : Set M} (hN : IsOpen N)
    (hKN : K ⊆ N) (hNi : N ⊆ J.interior M) (hU : IsOpen U) (hUi : U ⊆ J.interior M)
    (hUG : Disjoint U (storeyBody P S)) (hNU : N \ storeyBody P S ⊆ U) :
    ∃ T' : DualTori J Uᶜ D, ∀ e ∈ P, e ≠ ⟨_, D⟩ → ∀ i p, T'.torus i p ∉ e.2.support := by
  have := htop.finite
  set G := storeyBody P S with hG
  obtain ⟨R, hR, hRG, hGR, hRd⟩ := htop.rest
  set Z := (Uᶜ ∩ Nᶜ) ∪ R with hZdef
  have hZc : IsClosed Z := (hU.isClosed_compl.inter hN.isClosed_compl).union hR
  have hGU : G ⊆ Uᶜ := fun y hy hyU => disjoint_left.1 hUG hyU hy
  have hZeq : Z ∪ ⋃ i, T.stage i = Uᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro y ((h | h) | h)
      exacts [h.1, hGU (hRG h), hGU (htop.stage_subset h)]
    · by_cases hyN : y ∈ N
      · have hyG : y ∈ G := by
          by_contra h
          exact hy (hNU ⟨hyN, h⟩)
        exact (hGR hyG).symm.imp_left Or.inr
      · exact Or.inl (Or.inl ⟨hy, hyN⟩)
  -- the caps off the body, and the sockets
  have hopen : ∀ e ∈ P, ∀ i x, ‖x‖ < 1 → e.2.toFun i (x, 0) ∈ U := fun e he i x hx => by
    refine hNU ⟨hKN (a.caps e he (mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 hx.le, rfl⟩)),
      fun hb => hb.2 ?_⟩
    exact mem_iUnion₂.2 ⟨e, he, mem_iUnion.2 ⟨i, x, mem_ball_zero_iff.2 hx, rfl⟩⟩
  have hpG : ∀ q : {pq // pq ∈ T.pairs}, T.punctured q.1 ⊆ G := fun q y hy => htop.stage_subset
    (mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl, Or.inr hy⟩)⟩)
  have hX : D.AttachedTo (Z ∪ ⋃ i, T.stage i) := fun q x hx => by
    rw [hZeq]
    refine ⟨fun hm => ?_, fun h1 => ?_⟩
    · obtain h1 | h1 := (mem_closedBall_zero_iff.1 hx).lt_or_eq
      exacts [absurd (hopen _ htop.mem q x h1) hm, h1]
    · obtain ⟨t, ht⟩ := (htop.collar q).rim_eq.subset ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
      exact hGU (hpG q (by
        simpa [← ht] using (T.core_socket_subset s q ⟨t, rfl⟩).1))
  -- the parallels
  set ca : ℂ := if s then 1 else I with hca
  set cb : ℂ := if s then I else 1 with hcb
  set cu : ℂ := if s then 1 else -1 with hcu
  have hab : ca = 1 ∧ cb = I ∨ ca = I ∧ cb = 1 := by cases s <;> simp [ca, cb]
  have hu : cu ≠ 0 := by cases s <;> simp [cu]
  set p₀ : ℂ := (1 + I) / 2 + (-(1 / 4) : ℝ) * ca with hp₀
  have hpunct : ∀ (q : {pq // pq ∈ T.pairs}) (x : ℝ),
      T.torus q.1 (p₀ + cb * x, 0) ∈ T.punctured q.1 := fun q x =>
    ⟨_, fun l hl => T.tubeRadius_pos.2.2.le.trans
      (TubedDiscs.quarter_le_norm_parallel_sub hab x hl), rfl⟩
  have hline : ∀ (q : {pq // pq ∈ T.pairs}) (x : ℝ), T.torus q.1 (p₀ + cb * x, 0) ∉ Z :=
      fun q x => by
    rintro (h | h)
    exacts [h.2 (hKN ((hp q.1 q.2).1 (hpunct q x))),
      disjoint_left.1 (hRd q.1 q.2) (hpunct q x) h]
  set Y := U ∪ N \ L with hY
  have hneg : IsNegligible Y G := a.isNegligible_union hU hUi hUG hN hKN hNi
  have hYG : Y \ G ⊆ J.interior M \ (Z ∪ ⋃ i, T.stage i) := by
    rw [hZeq]
    rintro y ⟨hy | hy, hyG⟩
    exacts [⟨hUi hy, not_not.2 hy⟩, ⟨hNi hy.1, not_not.2 (hNU ⟨hy.1, hyG⟩)⟩]
  have hK : ∀ q : {pq // pq ∈ T.pairs}, IsTube J circlePeriods
      (gridCircle (fun p => T.torus q.1 (p.1, cu * p.2)) p₀ cb (1 / 4)) := fun q =>
    ((T.isTube_torus _ q.2).smul_fibre hu).gridCircle _
      (by cases s <;> simp [cb]) (by norm_num) (by norm_num)
  have hcurves : ∀ q : {pq // pq ∈ T.pairs}, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsNullIn (J.interior M \ (Z ∪ ⋃ i, T.stage i))
        (circleTorus (gridCircle (fun p => T.torus q.1 (p.1, cu * p.2)) p₀ cb (1 / 4)) η)
        (I / 2) 1 0 ∧
      IsNullIn (J.interior M \ (Z ∪ ⋃ i, T.stage i))
        (circleTorus (gridCircle (fun p => T.torus q.1 (p.1, cu * p.2)) p₀ cb (1 / 4)) η)
        (1 / 2) I 0 := fun q => by
    set C := gridCircle (fun p => T.torus q.1 (p.1, cu * p.2)) p₀ cb (1 / 4)
    obtain ⟨S', hS', hsub, hoff⟩ := T.exists_closed_parallel hZc q.2 hab (hline q)
    obtain ⟨r, hr, hmem⟩ := (hK q).exists_circle_mem
      (U := S'ᶜ ∩ (N \ L)) (hS'.isOpen_compl.inter (hN.sdiff a.isClosed)) fun x => by
        have := hpunct q x
        simpa [C, gridCircle, p₀] using And.intro
          (show T.torus q.1 (p₀ + cb * x, 0) ∉ S' from hoff x)
          (And.intro (hKN ((hp q.1 q.2).1 this)) (disjoint_left.1 (hp q.1 q.2).2 this))
    have hflat : ∀ z w : ℂ, |z.im| < r → ‖w‖ < r → C (z, w) ∈ G → w = 0 := fun z w hz hw hm => by
      rcases hsub ((hGR hm).symm.imp_left Or.inr) with ⟨z', he⟩ | h
      · obtain ⟨h0, -⟩ := ((T.isTube_torus _ q.2).eq_iff _ _).1 he
        exact (mul_eq_zero.1 h0.symm).resolve_left hu
      · exact absurd h (hmem z w hz hw).1
    have hnull : IsNullIn Y C 0 1 0 := by
      -- a cap on the other socket bounds it through the torus
      obtain ⟨D', hD', hcol⟩ := htop.partner
      obtain ⟨δ, hδ, hcore⟩ := (hcol q).isNullIn_core
      have hsock : ∀ t : ℝ, T.socket (!s) q ((t : ℂ), 0) ∈ Y := fun t => by
        have h := (T.core_socket_subset (!s) q ⟨t, rfl⟩).1
        exact Or.inr ⟨hKN ((hp q.1 q.2).1 h), disjoint_left.1 (hp q.1 q.2).2 h⟩
      have hmemD : ∀ x : closedBall (0 : ℂ) 1, D'.toFun q (x, 0) ∈ Y := fun x => by
        obtain h1 | h1 := (mem_closedBall_zero_iff.1 x.2).lt_or_eq
        · exact Or.inl (hopen _ hD' q x h1)
        · obtain ⟨t, ht⟩ := (hcol q).rim_eq.subset ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
          have := hsock t
          simpa [← ht] using this
      have hg := hcore 0 (by simpa using hδ) (Y := Y) ⟨fun x => ⟨D'.toFun q (x, 0), hmemD x⟩,
        ((D'.contMDiffOn q).continuousOn.comp_continuous (by fun_prop) fun x =>
          ⟨closedBall_subset_ball one_lt_two x.2, by simpa using D'.radius_pos⟩).subtype_mk _⟩
        (fun x => by simp)
      rw [show ((0 : ℝ) : ℂ) * I = 0 by simp] at hg
      refine hg.of_homotopy
        (fun v => T.torus q.1 ((1 + I) / 2 + (-(v.1 / 4) : ℝ) * ca + cb * v.2, 0)) ?_ ?_ ?_ ?_ ?_
      · exact ((T.isTube_torus _ q.2).contMDiff.continuous.comp (by fun_prop)).continuousOn
      · intro t ht x
        have h : T.torus q.1 ((1 + I) / 2 + (-(t / 4) : ℝ) * ca + cb * x, 0) ∈ T.punctured q.1 := by
          refine ⟨_, fun l hl => ?_, rfl⟩
          obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 hl
          have key : ∀ k : ℤ, (1 : ℝ) / 4 ≤ |1 / 2 - t / 4 - (k : ℝ)| := fun k => by
            rcases le_or_gt k 0 with h | h
            · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
              rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
            · have : (1 : ℝ) ≤ k := by exact_mod_cast h
              rw [abs_of_neg (by linarith [ht.1])]; linarith [ht.1]
          refine T.tubeRadius_pos.2.2.le.trans ?_
          obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hab
          · refine le_trans ?_ (abs_re_le_norm _)
            rw [show ((1 + I) / 2 + (-(t / 4) : ℝ) * ca + cb * x - l).re = 1 / 2 - t / 4 - (m : ℝ)
              by simp [h1, h2, hm]; ring]
            exact key m
          · refine le_trans ?_ (abs_im_le_norm _)
            rw [show ((1 + I) / 2 + (-(t / 4) : ℝ) * ca + cb * x - l).im = 1 / 2 - t / 4 - (n : ℝ)
              by simp [h1, h2, hn]; ring]
            exact key n
        exact Or.inr ⟨hKN ((hp q.1 q.2).1 h), disjoint_left.1 (hp q.1 q.2).2 h⟩
      · intro t _ x
        have hl : cb ∈ gaussLattice := by
          rcases hab with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
            exact AddSubgroup.subset_closure (by simp)
        have := (T.isTube_torus _ q.2).apply_add hl
          ((1 + I) / 2 + (-(t / 4) : ℝ) * ca + cb * x) 0
        simpa [mul_add, add_assoc] using this
      · intro x
        simp only [zero_div, neg_zero, ofReal_zero, zero_mul, add_zero, zero_add, mul_one]
        rw [T.socket_core_apply]
        cases s <;> simp [cb]
      · intro x
        simp [C, gridCircle, p₀]
    exact (eventually_isNullIn_circleTorus_of_isNegligible (hK q) hneg hr
      (fun z w hz hw => Or.inr (hmem z w hz hw).2) hflat hnull).mono
        fun η h => ⟨h.1.mono hYG, h.2.mono hYG⟩
  -- the other families miss the parallels
  set O := ⋃ e ∈ P \ {⟨_, D⟩}, e.2.support with hO
  have hOc : IsClosed O := (hP.subset sdiff_subset).isClosed_biUnion fun e he => hclosed e he.1
  obtain ⟨T', hT'⟩ := T.exists_dualToriOf hZc (D := D) (S := D.disc) (f := fun q => q.1)
    Subtype.val_injective (fun q => q.2) hab hu hline
    (fun j x hx _ h => (hX j x (mem_closedBall_zero_iff.2 hx)).1 (Or.inr h))
    (fun j => ((isCompact_closedBall 0 1).image_of_continuousOn
      ((D.contMDiffOn j).continuousOn.comp (by fun_prop) fun y hy =>
        ⟨closedBall_subset_ball one_lt_two hy, by simpa using D.radius_pos⟩)).isClosed)
    (fun _ => subset_union_left)
    (fun j => ⟨1, one_pos, fun y _ hy => ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩⟩)
    (fun q => ⟨1 / 4, htop.collar q⟩)
    (fun q ε₀ hε₀ => by
      obtain ⟨η, ⟨h1, -⟩, hη⟩ := ((hcurves q).and (Ioo_mem_nhdsGT hε₀)).exists
      exact ⟨η, hη, h1⟩)
    (fun q ε₀ hε₀ => by
      obtain ⟨η, ⟨-, h2⟩, hη⟩ := ((hcurves q).and (Ioo_mem_nhdsGT hε₀)).exists
      exact ⟨η, hη, h2⟩) hOc fun q x hm => by
    obtain ⟨e, ⟨he, hne⟩, hm⟩ := mem_iUnion₂.1 hm
    obtain ⟨t, ht⟩ := htop.others e he hne q ⟨hm, hpunct q x⟩
    simp only [T.socket_core_apply] at ht
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_gaussLattice.1 ((T.isTube_torus _ q.2).eq_iff _ _ |>.1 ht).2
    have key : ∀ k : ℤ, (k : ℝ) ≠ -(1 / 4) := fun k hk => by
      have h1 : (k : ℝ) * 4 = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : k * 4 = -1 := by exact_mod_cast h1
      omega
    cases s
    · simp [ca, cb] at hn
      exact key n (by linarith)
    · simp [ca, cb] at hm
      exact key m (by linarith)
  refine hZeq ▸ ⟨T', fun e he hne i p hm => hT' i p ?_⟩
  exact mem_iUnion₂.2 ⟨e, ⟨he, hne⟩, hm⟩

end DiscEmbedding
