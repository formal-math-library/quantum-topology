/-
The walls inside a chart of a region made upright.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Regions
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.VerticalDiscs
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Traces

/-!
# Upright walls in a region

In the chart of a region as a product of a disc with the interval, a wall of the further surface
whose vertical sides are lines of the rim spans the product from the bottom to the top.  Such
walls are moved, leaving the rim fixed and keeping the two ends, to whole lines over proper arcs.

## Main results

* `SkeinStructure.Guts.exists_turn_levels`: a square with a line of the cylinder for a side runs
  from one end to the other.
* `SkeinStructure.Guts.Walls.exists_upright`: the walls in a region made upright.
* `SkeinStructure.Guts.Walls.exists_upright_charts`: the same in the regions of a component.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- **A square in the cylinder with a line of the cylinder for a side runs from one end to the
other**, up to turning it over. -/
theorem exists_turn_levels {Z : Type*} [TopologicalSpace Z] {d : I × I → Z × I}
    (hdc : Continuous d) (hdi : Function.Injective d)
    (hends : ∀ p, (d p).2 = 0 ∨ (d p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1) {a : I} {z : Z}
    (hz : ∀ u, (d (a, u)).1 = z) :
    ∃ f : Bool, ∀ p : I × I, ((d (p.1, turnHeight f p.2)).2 = 0 ↔ p.2 = 0) ∧
      ((d (p.1, turnHeight f p.2)).2 = 1 ↔ p.2 = 1) := by
  -- each horizontal side is in one end
  have hconst : ∀ e : I, e = 0 ∨ e = 1 → ∀ s, (d (s, e)).2 = (d (a, e)).2 := by
    intro e he s
    have hcont : Continuous fun s : I => ((d (s, e)).2 : ℝ) := by fun_prop
    by_contra hne
    obtain ⟨hs, ha⟩ := (hends (s, e)).2 he, (hends (a, e)).2 he
    obtain ⟨v, hv⟩ : ∃ v : I, ((d (v, e)).2 : ℝ) = 1 / 2 := by
      rcases hs with hs | hs <;> rcases ha with ha | ha
      · exact absurd (hs.trans ha.symm) hne
      · exact intermediate_value_univ s a hcont (by norm_num [hs, ha])
      · exact intermediate_value_univ a s hcont (by norm_num [hs, ha])
      · exact absurd (hs.trans ha.symm) hne
    rcases (hends (v, e)).2 he with h | h <;> norm_num [h] at hv
  have hne : (d (a, 0)).2 ≠ (d (a, 1)).2 := fun h =>
    zero_ne_one (α := I) (congrArg Prod.snd (hdi (Prod.ext ((hz 0).trans (hz 1).symm) h)))
  obtain ⟨f, h0, h1⟩ : ∃ f : Bool, (d (a, turnHeight f 0)).2 = 0 ∧
      (d (a, turnHeight f 1)).2 = 1 := by
    rcases (hends (a, 0)).2 (Or.inl rfl) with h0 | h0
    · refine ⟨false, h0, ?_⟩
      exact ((hends (a, 1)).2 (Or.inr rfl)).resolve_left fun h => hne (h0.trans h.symm)
    · refine ⟨true, ?_, by simpa [turnHeight] using h0⟩
      simpa [turnHeight] using
        ((hends (a, 1)).2 (Or.inr rfl)).resolve_right fun h => hne (h0.trans h.symm)
  refine ⟨f, fun (p : I × I) => ?_⟩
  have hp : (d (p.1, turnHeight f p.2)).2 = 0 ∨ (d (p.1, turnHeight f p.2)).2 = 1 ↔
      p.2 = 0 ∨ p.2 = 1 := (hends _).trans turnHeight_end_iff
  have e0 : p.2 = 0 → (d (p.1, turnHeight f p.2)).2 = 0 := fun h => by
    rw [h, hconst _ (turnHeight_end_iff.2 (Or.inl rfl)), h0]
  have e1 : p.2 = 1 → (d (p.1, turnHeight f p.2)).2 = 1 := fun h => by
    rw [h, hconst _ (turnHeight_end_iff.2 (Or.inr rfl)), h1]
  refine ⟨⟨fun h => ?_, e0⟩, ⟨fun h => ?_, e1⟩⟩
  · exact (hp.1 (Or.inl h)).resolve_right fun h' => zero_ne_one (h.symm.trans (e1 h'))
  · exact (hp.1 (Or.inr h)).resolve_left fun h' => zero_ne_one ((e0 h').symm.trans h)

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {C R : Set X}

namespace Walls

variable {K : Chords D (frontier C ∪ R)} (𝒲 : Walls K)

/-- **The walls of the further surface in a region are made upright.**  When their vertical sides
are lines of the chart of the region, a homeomorphism of the product fixing the rim and keeping
the ends makes them the lines over proper arcs. -/
theorem exists_upright (hR : IsClosed R) (hRC : R ⊆ interior C)
    {g : C(closedBall (0 : ℂ) 1 × I, X)} (hgi : Function.Injective g)
    (hgsub : range g ⊆ C ∩ D.cut)
    (hinA : ∀ {L : Set X}, IsPreconnected L → L ⊆ C ∩ D.cut → (L ∩ range g).Nonempty →
      L ⊆ range g)
    (hgP : ∀ p, g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hgrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∀ u,
      g (z, u) ∈ frontier C ∪ parabolic P ∪ ⋃ i, ⋃ b, range (D.side i b))
    (hline : ∀ k, range (𝒲.wall k) ⊆ R ∩ range g → ∀ a : I, a = 0 ∨ a = 1 →
      ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧
        range (fun u => 𝒲.wall k (a, u)) = range fun u => g (z, u)) :
    ∃ h : closedBall (0 : ℂ) 1 × I ≃ₜ closedBall (0 : ℂ) 1 × I,
      (∀ p, ‖(p.1 : ℂ)‖ = 1 → h p = p) ∧ (∀ p, ‖((h p).1 : ℂ)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      (∀ p, ((h p).2 = 0 ↔ p.2 = 0) ∧ ((h p).2 = 1 ↔ p.2 = 1)) ∧
      ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ i, IsProperArc (γ i)) ∧
        Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
        (fun p => g (h p)) ⁻¹' R = (⋃ i, range (γ i)) ×ˢ univ := by
  classical
  have hCR : Disjoint (frontier C) R := disjoint_left.2 fun y hy hyR => hy.2 (hRC hyR)
  have hge : IsEmbedding g := (g.continuous.isClosedEmbedding hgi).isEmbedding
  -- the walls of `R` in the region
  let ι := {k : Fin 𝒲.count // range (𝒲.wall k) ⊆ R ∩ range g}
  have hcover : ∀ y ∈ R ∩ range g, ∃ k : ι, y ∈ range (𝒲.wall k.1) := by
    rintro y ⟨hyR, hy⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (𝒲.iUnion_wall.symm.subset ⟨Or.inr hyR, (hgsub hy).2⟩)
    have hwS : range (𝒲.wall k) ⊆ frontier C ∪ R := fun v hv =>
      (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨k, hv⟩)).1
    have hpre := isPreconnected_range (𝒲.wall k).continuous
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre (frontier C) R
      isClosed_frontier hR hwS (by rw [hCR.inter_eq, inter_empty]) with h | h
    · exact absurd hyR (disjoint_left.1 hCR (h hk))
    · have hsub : range (𝒲.wall k) ⊆ C ∩ D.cut := fun v hv =>
        ⟨interior_subset (hRC (h hv)), (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨k, hv⟩)).2⟩
      exact ⟨⟨k, subset_inter h (hinA hpre hsub ⟨y, hk, hy⟩)⟩, hk⟩
  choose pre hpre using fun (k : ι) p => (k.2 (mem_range_self p)).2
  have hprec : ∀ k, Continuous (pre k) := fun k => hge.continuous_iff.2 (by
    rw [show ⇑g ∘ pre k = ⇑(𝒲.wall k.1) from funext (hpre k)]
    exact (𝒲.wall k.1).continuous)
  have hprei : ∀ k, Function.Injective (pre k) := fun k p p' h =>
    (𝒲.isEmbedding_wall k.1).injective (by rw [← hpre, ← hpre, h])
  have hends : ∀ k p, (pre k p).2 = 0 ∨ (pre k p).2 = 1 ↔ p.2 = 0 ∨ p.2 = 1 := fun k p => by
    rw [← hgP, hpre, 𝒲.wall_mem_iff]
  -- their vertical sides are lines of the rim
  have hvert : ∀ (k : ι) (a : I), a = 0 ∨ a = 1 →
      ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧ ∀ u, (pre k (a, u)).1 = z := by
    intro k a ha
    obtain ⟨z, hzn, hz⟩ := hline k.1 k.2 a ha
    refine ⟨z, hzn, fun u => ?_⟩
    obtain ⟨v, hv⟩ := hz.subset (mem_range_self u)
    rw [← hgi (hv.trans (hpre k (a, u)).symm)]
  have hturn : ∀ k : ι, ∃ f : Bool, ∀ p : I × I,
      ((pre k (p.1, turnHeight f p.2)).2 = 0 ↔ p.2 = 0) ∧
      ((pre k (p.1, turnHeight f p.2)).2 = 1 ↔ p.2 = 1) := fun k =>
    let ⟨_, _, hz⟩ := hvert k 0 (Or.inl rfl)
    exists_turn_levels (hprec k) (hprei k) (hends k) hz
  choose f hf using hturn
  let e := (Fintype.equivFin ι).symm
  let d : Fin (Fintype.card ι) → C(I × I, closedBall (0 : ℂ) 1 × I) := fun i =>
    ⟨fun p => pre (e i) (p.1, turnHeight (f (e i)) p.2),
      (hprec _).comp (continuous_fst.prodMk ((continuous_turnHeight _).comp continuous_snd))⟩
  have hgd : ∀ i p, g (d i p) = 𝒲.wall (e i).1 (p.1, turnHeight (f (e i)) p.2) :=
    fun i p => hpre _ _
  have hdr : ∀ i, g '' range (d i) = range (𝒲.wall (e i).1) := fun i => by
    rw [← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun p => ⟨_, (hgd i p).symm⟩) ?_
    rintro _ ⟨⟨a, u⟩, rfl⟩
    exact ⟨(a, turnHeight (f (e i)) u), (hgd i _).trans (by rw [turnHeight_turnHeight])⟩
  have hdemb : ∀ i, IsEmbedding (d i) := fun i =>
    ((d i).continuous.isClosedEmbedding fun p p' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj ((hprei _) h)
      exact Prod.ext h1 (by simpa using congrArg (turnHeight (f (e i))) h2)).isEmbedding
  have hddis : Pairwise fun i j => Disjoint (range (d i)) (range (d j)) := fun i j hij =>
    disjoint_left.2 fun q hq hq' =>
      disjoint_left.1 (𝒲.disjoint_wall fun h => hij (e.injective (Subtype.ext h)))
        ((hdr i).subset (mem_image_of_mem g hq)) ((hdr j).subset (mem_image_of_mem g hq'))
  have hP : ∀ i p, ((d i p).2 = 0 ↔ p.2 = 0) ∧ ((d i p).2 = 1 ↔ p.2 = 1) := fun i =>
    hf (e i)
  have hlines : ∀ i (a : I), a = 0 ∨ a = 1 → ∀ u, (d i (a, u)).1 = (d i (a, 0)).1 := by
    intro i a ha u
    obtain ⟨z, -, hz⟩ := hvert (e i) a ha
    exact (hz _).trans (hz _).symm
  have hrim : ∀ i p, ‖((d i p).1 : ℂ)‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 := by
    intro i p
    constructor
    · intro hn
      have hw := hgrim _ hn (d i p).2
      rw [hgd] at hw
      rcases hw with (h | h) | h
      · exact absurd ((e i).2 (mem_range_self _)).1 (disjoint_left.1 hCR h)
      · exact 𝒲.parabolic_end _ (p.1, turnHeight (f (e i)) p.2) h
      · obtain ⟨j, b, z, hz⟩ := mem_iUnion₂.1 h
        exact 𝒲.side_end _ (p.1, turnHeight (f (e i)) p.2) j b z hz.symm
    · intro ha
      obtain ⟨z, hzn, hz⟩ := hvert (e i) p.1 ha
      rw [show (d i p).1 = z from hz _]
      exact hzn
  have hcollar : ∀ i, ∃ c : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ) 1 × I,
      IsOpenEmbedding c ∧ (range fun z => c (z, 0)) = range (d i) := by
    intro i
    have hwR : range (𝒲.wall (e i).1) ⊆ R := fun v hv => ((e i).2 hv).1
    obtain ⟨c, hc, hsub, hopen, hmid, hoff⟩ := 𝒲.exists_collar_disjoint (e i).1
      isClosed_frontier (hCR.symm.mono_left hwR)
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
      (convex_closedBall (0 : ℂ) 1).isPreconnected
    have hcon : IsPreconnected (range c) := isPreconnected_range hc.continuous
    obtain ⟨z₀⟩ : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
    have hmem : c (z₀, 0) ∈ range (𝒲.wall (e i).1) := hmid.subset (mem_range_self z₀)
    have hint : range c ⊆ interior C := hcon.subset_left_of_subset_union isOpen_interior
      isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left (interior_subset.trans subset_closure))
      (fun v hv => or_iff_not_imp_left.2 fun h h' => disjoint_left.1 hoff hv ⟨h', h⟩)
      ⟨_, mem_range_self _, hRC (hwR hmem)⟩
    have hcA : range c ⊆ range g := hinA hcon
      (subset_inter (hint.trans interior_subset) hsub) ⟨_, mem_range_self _, ((e i).2 hmem).2⟩
    choose c' hc' using fun q => hcA (mem_range_self q)
    have hcomp : ⇑g ∘ c' = c := funext hc'
    have hc'e : IsEmbedding c' := (hge.of_comp_iff).1 (hcomp.symm ▸ hc)
    refine ⟨c', ⟨hc'e, ?_⟩, ?_⟩
    · obtain ⟨U, hU, hUc⟩ := isOpen_induced_iff.1 hopen
      rw [show range c' = ⇑g ⁻¹' U from ?_]
      · exact hU.preimage g.continuous
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        rw [mem_preimage, hc']
        exact (Set.ext_iff.1 hUc ⟨c q, hsub (mem_range_self q)⟩).2 (mem_range_self q)
      · intro hp
        obtain ⟨q, hq⟩ := (Set.ext_iff.1 hUc ⟨g p, (hgsub (mem_range_self p)).2⟩).1 hp
        exact ⟨q, hgi ((hc' q).trans hq)⟩
    · refine (hgi.image_injective ?_)
      rw [hdr, ← hmid, ← range_comp]
      exact congrArg range (funext fun z => hc' (z, 0))
  obtain ⟨h, hfix, hlev, himg⟩ := exists_homeomorph_vertical_discs d hdemb hddis hP hrim hlines
    hcollar
  have hnorm : ∀ p, ‖((h p).1 : ℂ)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1 := fun p =>
    ⟨fun hp => by rwa [h.injective (hfix _ hp)] at hp, fun hp => by rw [hfix p hp]; exact hp⟩
  -- the arcs are the bottom sides
  let γ : Fin (Fintype.card ι) → C(I, closedBall (0 : ℂ) 1) := fun i =>
    ⟨fun u => (h (d i (u, 0))).1, by fun_prop⟩
  have hbot : ∀ i u, h (d i (u, 0)) = (γ i u, 0) := fun i u =>
    Prod.ext rfl ((hlev _).1.2 ((hP i (u, 0)).1.2 rfl))
  have hbox : ∀ i, h '' range (d i) = range (γ i) ×ˢ univ := fun i => by
    rw [himg]
    congr 1
    refine Subset.antisymm (fun z hz => ?_) (range_subset_iff.2 fun u =>
      ((himg i).subset ⟨_, mem_range_self (u, 0), hbot i u⟩).1)
    obtain ⟨_, ⟨⟨u, t⟩, rfl⟩, hut⟩ := (himg i).symm.subset
      (show (z, (0 : I)) ∈ _ ×ˢ univ from ⟨hz, mem_univ _⟩)
    obtain rfl : t = 0 := (hP i (u, t)).1.1 ((hlev _).1.1 (congrArg Prod.snd hut))
    exact ⟨u, congrArg Prod.fst hut⟩
  refine ⟨h.symm, fun p hp => ?_, fun p => ?_, fun p => ?_, Fintype.card ι, γ,
    fun i => ⟨?_, fun u => ?_⟩, fun i j hij => ?_, ?_⟩
  · exact h.symm_apply_eq.2 (hfix p hp).symm
  · rw [← hnorm, h.apply_symm_apply]
  · obtain ⟨h0, h1⟩ := hlev (h.symm p)
    rw [h.apply_symm_apply] at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  · exact ((γ i).continuous.isClosedEmbedding fun u v huv => congrArg Prod.fst
      ((hdemb i).injective (h.injective
        ((hbot i u).trans ((congrArg (·, (0 : I)) huv).trans (hbot i v).symm))))).isEmbedding
  · rw [show γ i u = (h (d i (u, 0))).1 from rfl, hnorm, hrim]
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨q, hq, e1⟩ := (hbox i).symm.subset
      (show (z, (0 : I)) ∈ _ ×ˢ univ from ⟨hz, mem_univ _⟩)
    obtain ⟨q', hq', e2⟩ := (hbox j).symm.subset
      (show (z, (0 : I)) ∈ _ ×ˢ univ from ⟨hz', mem_univ _⟩)
    exact disjoint_left.1 (hddis hij) hq (h.injective (e1.trans e2.symm) ▸ hq')
  · rw [iUnion_prod_const]
    refine Subset.antisymm (fun p hp => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨k, hk⟩ := hcover _ ⟨hp, mem_range_self _⟩
      refine mem_iUnion.2 ⟨e.symm k, (hbox _).subset ⟨h.symm p, ?_, h.apply_symm_apply p⟩⟩
      rw [← e.apply_symm_apply k, ← hdr] at hk
      exact hgi.mem_set_image.1 hk
    · rw [← hbox]
      rintro _ ⟨q, hq, rfl⟩
      rw [mem_preimage, h.symm_apply_apply]
      exact ((e i).2 ((hdr i).subset (mem_image_of_mem g hq))).1

/-- **The walls of the further surface in the regions of a component are made upright**, in
charts of the regions in which their vertical sides are lines of the rim. -/
theorem exists_upright_charts (hR : IsClosed R) (hRC : R ⊆ interior C) {x : X}
    {N : ℕ} (di : Fin N → Fin m) (G : Fin N → C(I × I, closedBall (0 : ℂ) 1))
    {ρ : ℕ} (g : Fin ρ → C(closedBall (0 : ℂ) 1 × I, X)) (hgi : ∀ r, Function.Injective (g r))
    (hgd : Pairwise fun r r' => Disjoint (range (g r)) (range (g r')))
    (hgW : (⋃ r, range (g r)) = connectedComponentIn C x ∩ D.cut)
    (hgP : ∀ r p, g r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hgin : ∀ r p, ‖(p.1 : ℂ)‖ < 1 → g r p ∉ frontier C)
    (hgrim : ∀ r (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (∀ u, g r (z, u) ∈ frontier C) ∨ (∀ u, g r (z, u) ∈ parabolic P) ∨
        ∃ s b, ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧
          ∀ u, g r (z, u) ∈ range fun v => D.side (di s) b (G s (a, v)))
    (hgline : ∀ k (e : I), e = 0 ∨ e = 1 → 𝒲.wall k (0, 0) ∈ connectedComponentIn C x →
      ¬ range (𝒲.wall k) ⊆ frontier C →
      ∃ r, ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧
        range (fun u => 𝒲.wall k (e, u)) = range fun u => g r (z, u)) :
    ∃ g' : Fin ρ → C(closedBall (0 : ℂ) 1 × I, X), (∀ r, Function.Injective (g' r)) ∧
      (∀ r, range (g' r) = range (g r)) ∧
      (∀ r p, ‖(p.1 : ℂ)‖ = 1 → g' r p = g r p) ∧
      (∀ r p, g' r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ r p, ‖(p.1 : ℂ)‖ < 1 → g' r p ∉ frontier C) ∧
      ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)), (∀ i, IsProperArc (γ i)) ∧
        Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
        g' r ⁻¹' R = (⋃ i, range (γ i)) ×ˢ univ := by
  have hCR : Disjoint (frontier C) R := disjoint_left.2 fun y hy hyR => hy.2 (hRC hyR)
  have hgsub : ∀ r, range (g r) ⊆ connectedComponentIn C x ∩ D.cut := fun r =>
    hgW ▸ subset_iUnion (fun r => range (g r)) r
  have hinA : ∀ r {L : Set X}, IsPreconnected L → L ⊆ C ∩ D.cut → (L ∩ range (g r)).Nonempty →
      L ⊆ range (g r) := by
    intro r L hL hLsub hne
    obtain ⟨y, hyL, hy⟩ := hne
    have hLW : L ⊆ ⋃ r', range (g r') := hgW ▸ subset_inter
      (connectedComponentIn_eq (hgsub r hy).1 ▸
        hL.subset_connectedComponentIn hyL (hLsub.trans inter_subset_left))
      (hLsub.trans inter_subset_right)
    have hoff : IsClosed (⋃ r' : {r' // r' ≠ r}, range (g r')) :=
      isClosed_iUnion_of_finite fun r' => (isCompact_range (g r').continuous).isClosed
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hL (range (g r))
      (⋃ r' : {r' // r' ≠ r}, range (g r')) (isCompact_range (g r).continuous).isClosed hoff
      (fun v hv => by
        obtain ⟨r', hr'⟩ := mem_iUnion.1 (hLW hv)
        by_cases h : r' = r
        · exact Or.inl (h ▸ hr')
        · exact Or.inr (mem_iUnion.2 ⟨⟨r', h⟩, hr'⟩))
      (by
        refine eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨r', hr'⟩ := mem_iUnion.1 hv.2.2
        exact disjoint_left.1 (hgd r'.2) hr' hv.2.1) with h | h
    · exact h
    · obtain ⟨r', hr'⟩ := mem_iUnion.1 (h hyL)
      exact absurd hy (disjoint_left.1 (hgd r'.2) hr')
  have hrim : ∀ r (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ∀ u,
      g r (z, u) ∈ frontier C ∪ parabolic P ∪ ⋃ i, ⋃ b, range (D.side i b) := fun r z hz u => by
    rcases hgrim r z hz with h | h | ⟨s, b, a, -, -, h⟩
    · exact Or.inl (Or.inl (h u))
    · exact Or.inl (Or.inr (h u))
    · obtain ⟨v, hv⟩ := h u
      exact Or.inr (mem_iUnion₂.2 ⟨di s, b, _, hv⟩)
  have hline : ∀ r k, range (𝒲.wall k) ⊆ R ∩ range (g r) → ∀ a : I, a = 0 ∨ a = 1 →
      ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧
        range (fun u => 𝒲.wall k (a, u)) = range fun u => g r (z, u) := fun r k hk a ha => by
    have h0 := hk (mem_range_self ((0 : I), (0 : I)))
    obtain ⟨r', z, hz, he⟩ := hgline k a ha (hgsub r h0.2).1 fun h =>
      disjoint_left.1 hCR (h (mem_range_self _)) h0.1
    obtain rfl : r' = r := by
      by_contra hne
      obtain ⟨v, hv⟩ := he.subset (mem_range_self 0)
      exact disjoint_left.1 (hgd hne) ⟨_, hv⟩ (hk (mem_range_self _)).2
    exact ⟨z, hz, he⟩
  choose h hfix hnorm hlev hR' using fun r => 𝒲.exists_upright hR hRC (hgi r)
    (fun v hv => ⟨connectedComponentIn_subset _ _ (hgsub r hv).1, (hgsub r hv).2⟩) (hinA r)
    (hgP r) (hrim r) (hline r)
  refine ⟨fun r => (g r).comp (h r), fun r => (hgi r).comp (h r).injective,
    fun r => (h r).surjective.range_comp (g r), fun r p hp => congrArg (g r) (hfix r p hp),
    fun r p => (hgP r _).trans (or_congr (hlev r p).1 (hlev r p).2),
    fun r p hp => hgin r _ ?_, hR'⟩
  exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (h r p).1.2)
    fun e => hp.ne ((hnorm r p).1 e)

end Walls

end SkeinStructure.Guts

end
