/-
The orientation of a pushed triangulation over an oriented triangulation with a band.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.BandPushed
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.SurfaceOrientation
import Canon.Lemmas.Combinatorics.FinePattern.Band.EdgeSides
import Canon.Lemmas.Combinatorics.FinePattern.Band.Orientation

/-!
# Oriented triangulations at the spots

When the triangles of a triangulation with a band follow an orientation, so do those cut off along
the band, by the straight map of the truncation.  The spots go forward along the rim, and a trace
edge cut at a spot, with the germ below it, lies along the old one in the same direction.

## Main results

* `Manifold3.Pattern.Cut.BandTriangulation.followsOn_spot`: a step of the rim goes forward.
* `Manifold3.Pattern.Cut.BandTriangulation.nonempty_orientation`: **the orientation**.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace crossPoint)
open scoped Pointwise

namespace Manifold3.Pattern.Cut.BandTriangulation

attribute [local instance] Region.decEq Region.decEqColour Region.finite
  AbstractSimplicialComplex.Truncation.fintype AbstractSimplicialComplex.Truncation.decEq

section

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'} {c : Cut m m'} {P : Set X} (M : c.BandTriangulation P)

/-- **A step of the rim goes forward** in its edge of the band. -/
theorem followsOn_spot (s : M.collar.Spot) :
    FollowsOn (M.collar.stretch M.truncation) M.triangulation.R
      (range fun x => {M.cornerVertex x, M.cornerVertex (M.succ x)})
      (M.collar.spotVertex M.truncation s) (M.collar.spotVertex M.truncation (M.collar.spotSucc s))
      (M.cornerVertex s.1) (M.cornerVertex (M.succ s.1)) := by
  intro _
  refine ⟨⟨s.1, rfl⟩, ?_⟩
  have hne : M.cornerVertex (M.succ s.1) ≠ M.cornerVertex s.1 := fun e =>
    M.collar.induced.apply_ne s.1 (M.collar.induced.injective e)
  rw [M.collar.spotSucc_apply]
  set k := M.collar.spotVertex M.truncation s
  set l := M.collar.spotVertex M.truncation (M.collar.spotNext s)
  have hkl : k ≠ l := (M.collar.spot_pair_mem M.truncation s).2
  have hd := M.collar.spotTime_lt_stop s
  -- where a point of the step is stretched to
  have key : ∀ f : M.truncation.complex.stdRealization,
      (f : M.truncation.Vertex → ℝ) ∈ closedFace {k, l} →
      (M.collar.stretch M.truncation f : M.Base → ℝ) ∈
          closedFace {M.cornerVertex s.1, M.cornerVertex (M.succ s.1)} ∧
        (M.collar.stretch M.truncation f : M.Base → ℝ) (M.cornerVertex (M.succ s.1)) =
          (1 - (f : M.truncation.Vertex → ℝ) l) * M.collar.spotTime s +
            (f : M.truncation.Vertex → ℝ) l * M.collar.spotStop s := by
    intro f hf
    set r := (f : M.truncation.Vertex → ℝ) l
    have hr : r ∈ Icc (0 : ℝ) 1 :=
      mem_Icc_of_mem_stdSimplex (M.truncation.complex.realization_subset_stdSimplex f.2) l
    set t := (1 - r) * M.collar.spotTime s + r * M.collar.spotStop s
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      have h₀ := (M.collar.spotTime_mem s).1
      have h₁ := (M.collar.spotStop_mem s).2
      constructor <;> nlinarith [hr.1, hr.2]
    have hz : (t, (0 : ℝ)) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 := bottom_mem ht
    have e : (M.collar.stretch M.truncation f : M.Base → ℝ) = M.collar.square s.1 (t, 0) := by
      refine M.collar.stretch_eq M.truncation (M.collar.square_mem_body _ hz) ?_
      rw [M.collar.shrink_square hz, Collar.map_segment M.truncation hkl hf,
        M.collar.pos_spotVertex, M.collar.pos_spotVertex, M.collar.crossPoint_spotNext]
      simp only [pushLevel, add_zero]
      exact M.collar.square_step s.1 (Nat.lt_succ_iff.1 s.2.2) hr
    rw [e, M.collar.square_bottom _ ht]
    refine ⟨AbstractSimplicialComplex.convex_closedFace _
      (AbstractSimplicialComplex.single_mem_closedFace (by simp))
      (AbstractSimplicialComplex.single_mem_closedFace (by simp))
      (by linarith [ht.2]) ht.1 (by ring), ?_⟩
    simp [hne]
  refine fun f hf => ⟨(key f hf).1, fun f' hf' hlt => ?_⟩
  rw [(key f hf).2, (key f' hf').2]
  nlinarith

end

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  (M : c.BandTriangulation st.placeMarks)
  (S₁ : LiftedSurface c.C st.deck (cliqueComplex M.graph) M.e)
  (S : LiftedSurface c.C st.deck M.triangulation.K M.triangulation.e)
  (hp : Canon.IsUniversalCover p) [LocallyPathConnectedSpace W] [T2Space X] [T2Space W]
  [LocallyCompactSpace W] (hX : IsTopologicalManifold 3 X)
  {ι : Type} [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
  (e₀ : L.stdRealization ≃ₜ c.C.surface) {R T : Set (Finset ι)} {O : ι → ι → ι → Prop}
  {Q : M.Base → M.Base → M.Base → Prop}

/-- **The triangulation above the band is oriented in step with that of the cut**, when the one
with the band is, the corners in the positive sense. -/
theorem nonempty_orientation (hT : ∀ u ∈ T, u.card = 2)
    (hQ : FinePattern.IsOrientation (smallFaces (cliqueComplex M.graph)) Q)
    (hQco : ∀ a b d d', Q a b d → Q a b d' → d = d')
    (hσ : ∀ x, ∃ w, Q (M.cornerVertex x) (M.cornerVertex (M.succ x)) w)
    (hQr : IsRefinedOrientation (fun y => e₀.symm (M.e y))
      (range fun x => {M.cornerVertex x, M.cornerVertex (M.succ x)}) M.T R T Q O) :
    Nonempty ((M.pushed S₁ S hp hX).Orientation e₀ R T O) := by
  have hdim : ∀ s ∈ (cliqueComplex M.graph).faces, s.card ≤ 3 :=
    fun _ => card_le_three_cliqueComplex
  have hinj := M.truncation.injective
  have hstr := M.truncation.map_eq
  let h : (cliqueComplex M.graph).stdRealization → L.stdRealization := fun y => e₀.symm (M.e y)
  have hedge : ∀ {u : Finset M.Base}, u ∈ M.T → u.card = 2 := fun hu =>
    (Collar.edge_mem_faces M.mem_T hu).2
  -- the cut orientation refines the one of the band along the traces
  have href : IsRefinedOrientation (fun x => h (M.truncation.map x)) ∅ M.triangulation.T ∅ T
      (straightPositive M.truncation.map Q) O := by
    have h₁ : IsRefinedOrientation M.truncation.map ∅ M.triangulation.T
        (range fun x => {M.cornerVertex x, M.cornerVertex (M.succ x)}) M.T
        (straightPositive M.truncation.map Q) Q := by
      refine isRefinedOrientation_straightPositive hinj hstr hQ hdim disjoint_bot_left ?_
        (fun _ hs => hs.elim) fun s hs => hs.2.2
      rintro _ (⟨x, rfl⟩ | hu)
      · exact Finset.card_pair fun e =>
          M.collar.induced.apply_ne x (M.collar.induced.injective e).symm
      · exact hedge hu
    intro u v w huvw
    obtain ⟨i, j, k, hO, hin, -, hj⟩ := (h₁.comp hQr) u v w huvw
    exact ⟨i, j, k, hO, hin, fun h => h.elim, hj⟩
  refine ⟨{
    positive := straightPositive M.truncation.map Q
    isOrientation := isOrientation_straightPositive hinj hstr hQ hdim
    coherent := fun _ _ _ _ => eq_of_straightPositive hinj hstr hQ hdim hQco
    positive_next := fun s => ?_
    rim := fun s => ?_
    pushed := fun x => h (M.truncation.map x)
    pushed_eq := fun x z hz => ?_
    refines := href
    germ := fun y u hu => ?_ }⟩
  · -- a triangle on the step
    obtain ⟨d, hd⟩ := encard_eq_one.1
      ((M.triangulation.isSurfaceComplex M.isBoundary M.rim_spots hX).boundary s)
    obtain ⟨h₁, h₂, h₃⟩ := hd.symm.subset (mem_singleton d)
    refine ⟨d, M.collar.straightPositive_top hQ hQco hσ (by simp) M.truncation (by norm_num)
      (by norm_num) s.1 (Nat.lt_succ_iff.1 s.2.2) ?_ h₁.symm h₂.symm h₃.1
      (M.collar.pos_spotVertex M.truncation s) ?_⟩
    · exact (M.collar.spot_pair_mem M.truncation s).2
    · rw [M.collar.spotSucc_apply]
      exact (M.collar.pos_spotVertex M.truncation _).trans (M.collar.crossPoint_spotNext s)
  · -- forward along the rim
    obtain ⟨w, hw⟩ := hσ s.1
    obtain ⟨i, j, k, hO, -, hR, -⟩ := hQr _ _ _ hw
    exact ⟨i, j, k, hO, (hR ⟨s.1, rfl⟩).1, (M.followsOn_spot s).comp hR⟩
  · exact (M.proj_pushMap_truncation S₁ hp hz).trans
      (congrArg Subtype.val (e₀.apply_symm_apply _)).symm
  -- the germ below a trace edge
  obtain ⟨g, s⟩ := y
  have hpair := (M.collar.exists_mem_edgesWithin_iff M.truncation M.mem_T s).1
    ⟨_, hu, Finset.mem_insert_self _ _⟩
  have hle := M.collar.le_turnStep_of_mem M.start_le hpair
  have he : M.collar.spotEdge s = (M.cornerVertex s.1, M.collar.topVertex s.1 s.2.1) := if_pos hle
  rw [he] at hpair
  set a := M.cornerVertex s.1
  set d := M.collar.topVertex s.1 s.2.1
  have had : a ≠ d := fun e => (Collar.edge_mem_faces M.mem_T hpair).2.not_lt (by simp [e])
  -- the old edge runs from the far end to the corner
  obtain ⟨h₀, h₁⟩ := M.collar.start_mem s.1
  have hsn : M.collar.start s.1 + s.2.1 < (M.collar.fan s.1).len := by
    simp only [Collar.turnStep] at hle; omega
  have hd : (M.collar.fan s.1).vertex (M.collar.start s.1 + s.2.1) = d := (if_pos hle).symm
  have hsum : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {p q : κ} {v : κ → ℝ}, p ≠ q →
      v ∈ closedFace {p, q} → v p = 1 - v q := fun {κ _ _ p q v} hpq hv => by
    rw [← hv.1.2, ← Finset.sum_subset (Finset.subset_univ ({p, q} : Finset κ))
      (fun o _ ho => hv.2 o ho), Finset.sum_pair hpq]
    ring
  have hafter := M.collar.positive_fan hQ hQco hσ s.1 (i := M.collar.start s.1 + s.2.1) hsn
  rw [hd] at hafter
  obtain ⟨j, i, k, hOjik, hin, -, hf⟩ := hQr _ _ _ (hQ.rotate (hQ.rotate hafter))
  obtain ⟨hji, hf⟩ := hf (Finset.pair_comm a d ▸ hpair)
  rw [Finset.pair_comm d a] at hf
  have hij : j ≠ i := fun e => by simpa [e] using hT _ hji
  have hijT : ({i, j} : Finset ι) ∈ T := Finset.pair_comm j i ▸ hji
  have hmap : ∀ f : (cliqueComplex M.graph).stdRealization, (f : M.Base → ℝ) ∈ closedFace {a, d} →
      (h f : ι → ℝ) ∈ closedFace {i, j} ∧
        ∀ f' : (cliqueComplex M.graph).stdRealization, (f' : M.Base → ℝ) ∈ closedFace {a, d} →
          (f : M.Base → ℝ) d < (f' : M.Base → ℝ) d → (h f : ι → ℝ) j < (h f' : ι → ℝ) j :=
    fun f h1 => ⟨Finset.pair_comm j i ▸ (hf f h1).1, fun f' h1' hlt => by
      have := (hf f' h1').2 f h1 (by rw [hsum had h1, hsum had h1']; linarith)
      linarith [hsum hij (hf f h1).1, hsum hij (hf f' h1').1]⟩
  -- a point of the band beside the edge in a triangle
  have hbeside : ∀ {u v w : M.Base} {i' j' k' : ι} {r t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      ({u, v} : Finset M.Base) ∈ M.T →
      (∀ f : (cliqueComplex M.graph).stdRealization, (f : M.Base → ℝ) ∈ closedFace {u, v, w} →
        (h f : ι → ℝ) ∈ closedFace {i', j', k'} ∧
          (({u, v} : Finset M.Base) ∈
              (range fun x => {M.cornerVertex x, M.cornerVertex (M.succ x)}) ∪ M.T →
            (h f : ι → ℝ) k' = 0 → (f : M.Base → ℝ) w = 0)) →
      M.collar.strip s.1 (r, t / 2) ∈ weights {u, v, w} →
      M.collar.strip s.1 (r, t / 2) w ≠ 0 →
      ∃ z : L.stdRealization,
        p (M.liftedChart S₁ hp (M.liftedFoot S₁ S hp (g, s)) (r, t)) = e₀ z ∧
          (z : ι → ℝ) ∈ closedFace {i', j', k'} ∧ (z : ι → ℝ) k' ≠ 0 :=
    fun {u v w i' j' k' r t} ht huv hh hw hne => by
    let f : (cliqueComplex M.graph).stdRealization := ⟨M.collar.strip s.1 (r, t / 2),
      (stdRealization_cliqueComplex M.graph).symm.subset
        (M.collar.square_mem_body _ (Collar.fract_half_mem (z := (r, t)) ht))⟩
    obtain ⟨h₁, h₂⟩ := hh f (by rw [closedFace_eq_weights]; exact hw)
    exact ⟨h f, (S₁.proj_bandChart hp M.collar (M.liftedFoot S₁ S hp (g, s)) (r, t) ht).trans
      (congrArg Subtype.val (e₀.apply_symm_apply _)).symm, h₁, fun e => hne (h₂ (.inr huv) e)⟩
  have hafterO : ∃ k, O j i k ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ r in 𝓝[>] (t * M.collar.spotTime s), ∃ z : L.stdRealization,
        p (M.liftedChart S₁ hp (M.liftedFoot S₁ S hp (g, s)) (r, t)) = e₀ z ∧
          (z : ι → ℝ) ∈ closedFace {j, i, k} ∧ (z : ι → ℝ) k ≠ 0 :=
    ⟨k, hOjik, fun t ht => (M.collar.eventually_after_edge s.1 hle ht).mono fun r hr =>
      hbeside (Ioo_subset_Icc_self ht) (Finset.pair_comm a d ▸ hpair) hin
        (Finset.insert_comm a d _ ▸ hr.1) hr.2⟩
  -- and the triangle before it runs forward along that edge
  have hbefore := M.collar.positive_fan hQ hQco hσ s.1 (i := M.collar.start s.1 + s.2.1 - 1)
    (by omega)
  rw [Nat.sub_add_cancel (by omega), hd] at hbefore
  obtain ⟨i', j', k', hOijk, hin', -, hf'⟩ := hQr _ _ _ hbefore
  obtain ⟨hij', hf'⟩ := hf' hpair
  have hne' : i' ≠ j' := fun e => by simpa [e] using hT _ hij'
  have hend : ∀ o ∈ ({a, d} : Finset M.Base),
      ((cliqueComplex M.graph).vertex o : M.Base → ℝ) ∈ closedFace {a, d} := fun o ho => by
    rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace ho
  set f₀ := (cliqueComplex M.graph).vertex a
  set f₁ := (cliqueComplex M.graph).vertex d
  obtain ⟨m₀, hlt⟩ := hmap f₀ (hend a (by simp))
  obtain ⟨m₀', hlt'⟩ := hf' f₀ (hend a (by simp))
  have hd01 : (f₀ : M.Base → ℝ) d < (f₁ : M.Base → ℝ) d := by
    simp [f₀, f₁, AbstractSimplicialComplex.coe_vertex, had.symm]
  have hlt := hlt f₁ (hend d (by simp)) hd01
  have hlt' := hlt' f₁ (hend d (by simp)) hd01
  obtain ⟨m₁, -⟩ := hmap f₁ (hend d (by simp))
  obtain ⟨m₁', -⟩ := hf' f₁ (hend d (by simp))
  obtain ⟨rfl, rfl⟩ : i' = i ∧ j' = j := by
    have n₀ := m₀.1.1 j
    have n₁ := m₁.1.1 j
    have hj : j ∈ ({i', j'} : Finset ι) :=
      AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero m₁' (by linarith)
    have hi : i ∈ ({i', j'} : Finset ι) := by
      refine AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero m₀' ?_
      linarith [hsum hij.symm m₀, hsum hij.symm m₁, m₁.1.1 i]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hi
    rcases hj with rfl | rfl
    · rcases hi with rfl | rfl
      · exact absurd rfl hij
      · linarith [hsum hne' m₀', hsum hne' m₁']
    · rcases hi with rfl | rfl
      exacts [⟨rfl, rfl⟩, absurd rfl hij]
  have hbeforeO : ∃ k, O i' j' k ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ r in 𝓝[<] (t * M.collar.spotTime s), ∃ z : L.stdRealization,
        p (M.liftedChart S₁ hp (M.liftedFoot S₁ S hp (g, s)) (r, t)) = e₀ z ∧
          (z : ι → ℝ) ∈ closedFace {i', j', k} ∧ (z : ι → ℝ) k ≠ 0 :=
    ⟨k', hOijk, fun t ht => (M.collar.eventually_before_edge s.1 hle ht).mono fun r hr =>
      hbeside (Ioo_subset_Icc_self ht) hpair hin' hr.1 hr.2⟩
  have hface : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → crossPoint (1 - t / 4) (a, d) ∈ closedFace {a, d} :=
    fun t ht => AbstractSimplicialComplex.convex_closedFace _
      (AbstractSimplicialComplex.single_mem_closedFace (by simp))
      (AbstractSimplicialComplex.single_mem_closedFace (by simp))
      (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by ring)
  let Γ : Icc (0 : ℝ) 1 → (cliqueComplex M.graph).stdRealization := fun t =>
    ⟨_, AbstractSimplicialComplex.closedFace_subset_realization _
      (Collar.edge_mem_faces M.mem_T hpair).1 (hface t t.2)⟩
  have hΓd : ∀ t, (Γ t : M.Base → ℝ) d = t / 4 := fun t => by
    simp [Γ, AbstractSimplicialComplex.crossPoint_apply, had.symm]
  have hk : M.truncation.map (M.truncation.complex.vertex
      (M.collar.spotVertex M.truncation s)) = Γ ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
    Subtype.ext ((M.collar.pos_spotVertex M.truncation s).trans (by
      rw [he]; show _ = crossPoint (1 - 1 / 4) (a, d); norm_num))
  -- the trace edge above the spot lies in that edge
  obtain ⟨-, hcard, w, hw, hwu⟩ := hu
  obtain rfl : w = {a, d} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset ?_
      (Finset.singleton_subset_iff.2 ?_)) ((hedge hw).trans (Finset.card_pair had).symm).le).symm
    all_goals
      refine AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero
        (hwu _ (Finset.mem_insert_self _ _)) ?_
      rw [M.collar.pos_spotVertex, he, AbstractSimplicialComplex.crossPoint_apply]
      norm_num [had, had.symm]
  have hmem : ∀ x : M.truncation.complex.stdRealization, (x : M.truncation.Vertex → ℝ) ∈
      closedFace {M.collar.spotVertex M.truncation s, u} →
      (M.truncation.map x : M.Base → ℝ) ∈ closedFace {a, d} := fun x hx =>
    ⟨(cliqueComplex M.graph).realization_subset_stdSimplex (M.truncation.map x).2, fun o ho => by
      rw [M.truncation.map_eq]
      refine Finset.sum_eq_zero fun n _ => ?_
      by_cases hn : n ∈ ({M.collar.spotVertex M.truncation s, u} : Finset M.truncation.Vertex)
      · exact mul_eq_zero_of_right _ ((hwu n hn).2 o ho)
      · rw [hx.2 n hn, zero_mul]⟩
  have hu1 : M.truncation.pos u d = 1 := by
    have hu' := hwu u (by simp)
    have hw0 : AbstractSimplicialComplex.weightOn (Finset.univ.image M.cornerVertex)
        (M.truncation.pos u) = M.truncation.pos u a := by
      refine Finset.sum_eq_single a (fun o ho hne => hu'.2 o ?_)
        fun hn => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hn
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ho
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne, fun e => M.collar.notMem_range_topVertex s.1 (Nat.lt_succ_iff.1 s.2.2)
        ⟨x, e⟩⟩
    have h1 : M.truncation.pos u a + M.truncation.pos u d = 1 := by
      rw [← Finset.sum_pair had, Finset.sum_subset (Finset.subset_univ _)
        fun o _ ho => hu'.2 o ho]
      exact hu'.1.2
    rcases M.truncation.weightOn_pos u with h0 | h0 <;> rw [hw0] at h0
    · linarith
    refine absurd ?_ (fun e : M.collar.spotVertex M.truncation s = u => by simp [e] at hcard)
    refine M.truncation.pos_injective ((M.collar.pos_spotVertex M.truncation s).trans ?_)
    funext o
    rw [he, AbstractSimplicialComplex.crossPoint_apply]
    by_cases h₁ : o = a
    · subst h₁; simp [had, h0]
    by_cases h₂ : o = d
    · subst h₂; simp [had.symm]; linarith
    · simp [h₁, h₂, hu'.2 o (by simp [h₁, h₂])]
  have hv : ∀ o ∈ ({M.collar.spotVertex M.truncation s, u} : Finset M.truncation.Vertex),
      (M.truncation.complex.vertex o : M.truncation.Vertex → ℝ) ∈
        closedFace {M.collar.spotVertex M.truncation s, u} := fun o ho => by
    rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace ho
  refine ⟨i', j', hijT, fun x hx => (hmap _ (hmem x hx)).1, ?_, hbeforeO, hafterO,
    fun t => h (Γ (projIcc 0 1 zero_le_one t)),
    fun t ht => ⟨(hmap _ (hface _ (projIcc 0 1 _ t).2)).1, ?_⟩,
    fun t ht t' ht' hlt => ?_, ?_⟩
  · refine (hmap _ (hmem _ (hv _ (by simp)))).2 _ (hmem _ (hv u (by simp))) ?_
    show M.truncation.pos _ d < M.truncation.pos u d
    rw [hu1, M.collar.pos_spotVertex, he, AbstractSimplicialComplex.crossPoint_apply]
    norm_num [had.symm]
  · show p (M.liftedChart S₁ hp (M.liftedFoot S₁ S hp (g, s)) (t * M.collar.spotTime s, t)) = _
    rw [M.proj_liftedChart S₁ hp _ _
      ⟨mul_nonneg ht.1 (M.collar.spotTime_mem s).1,
        mul_le_one₀ ht.2 (M.collar.spotTime_mem s).1 (M.collar.spotTime_mem s).2.le⟩ ht]
    show _ = ((e₀ (e₀.symm (M.e (Γ (projIcc 0 1 zero_le_one t)))) : c.C.surface) : X)
    rw [projIcc_of_mem _ ht, e₀.apply_symm_apply]
    exact congrArg (fun z => (M.e z : X)) (Subtype.ext (M.collar.square_germ s.1 hle ht))
  · refine (hmap _ (hface _ (projIcc 0 1 _ t).2)).2 _ (hface _ (projIcc 0 1 _ t').2) ?_
    rw [hΓd, hΓd, projIcc_of_mem _ ht, projIcc_of_mem _ ht']
    show t / 4 < t' / 4
    linarith
  · show h (Γ (projIcc 0 1 zero_le_one 1)) = h (M.truncation.map _)
    rw [hk, projIcc_right]

end Manifold3.Pattern.Cut.BandTriangulation

end
