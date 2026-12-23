/-
The squares on the spheres of the regions of a bundle piece.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Parabolic
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Regions
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Strips

/-!
# The squares round the regions

The part of a component of a saturated set in the balls has on the spheres of its regions, off
`P`, three kinds of squares: walls of the frontier, the sides of its strips and rectangles of the
parabolic part.  They have their horizontal sides on different faces and meet only along whole
vertical sides, each of which is a line of a chord, of a gap or of a wall.

## Main results

* `SkeinStructure.Guts.Walls.exists_squares`.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A connected subset of a set that meets a component of it lies in the component. -/
theorem subset_connectedComponentIn_of_nonempty {C L : Set X} {x : X} (hLC : L ⊆ C)
    (hL : IsPreconnected L) (hne : (L ∩ connectedComponentIn C x).Nonempty) :
    L ⊆ connectedComponentIn C x := by
  obtain ⟨y, hyL, hy⟩ := hne
  rw [connectedComponentIn_eq hy]
  exact hL.subset_connectedComponentIn hyL hLC

/-- A connected part of the parabolic part that meets a closed set with frontier off the parabolic
part lies in the set. -/
theorem subset_of_subset_parabolic {C L : Set X} (hC : IsClosed C)
    (hFA : Disjoint (frontier C) (parabolic P)) (hL : IsPreconnected L) (hLA : L ⊆ parabolic P)
    (hne : (L ∩ C).Nonempty) : L ⊆ C := by
  obtain ⟨y, hyL, hy⟩ := hne
  have hcov : L ⊆ interior C ∪ Cᶜ := fun v hv => by
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    exact disjoint_left.1 hFA ⟨subset_closure hn.2, hn.1⟩ (hLA hv)
  rcases isPreconnected_iff_subset_of_disjoint.1 hL (interior C) Cᶜ isOpen_interior
    hC.isOpen_compl hcov
    (by rw [(disjoint_compl_right.mono_left interior_subset).inter_eq, inter_empty]) with h | h
  · exact h.trans interior_subset
  · exact absurd hy (h hyL)

/-- In the slabs a component of a product is one. -/
theorem slab_mem_component_iff {C : Set X} {x : X}
    (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))
    (i : Fin m) (z : closedBall (0 : ℂ) 1) {t : ℝ} (ht : |t| ≤ 2) :
    D.slab i (z, t) ∈ connectedComponentIn C x ↔ D.slab i (z, 0) ∈ connectedComponentIn C x := by
  have key : ∀ t₁ t₂ : ℝ, |t₁| ≤ 2 → |t₂| ≤ 2 →
      D.slab i (z, t₁) ∈ connectedComponentIn C x →
      D.slab i (z, t₂) ∈ connectedComponentIn C x := fun t₁ t₂ h1 h2 h =>
    subset_connectedComponentIn_of_nonempty (L := (fun s => D.slab i (z, s)) '' Icc (-2) 2)
      (by
        rintro _ ⟨s, hs, rfl⟩
        exact (hprod i z s (abs_le.2 hs)).2
          ((hprod i z t₁ h1).1 (connectedComponentIn_subset _ _ h)))
      (isPreconnected_Icc.image _
        ((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)).continuousOn)
      ⟨_, ⟨t₁, abs_le.1 h1, rfl⟩, h⟩ ⟨t₂, abs_le.1 h2, rfl⟩
  exact ⟨key t 0 ht (by norm_num), key 0 t (by norm_num) ht⟩

omit [TopologicalSpace X] in
/-- Two lines that run along one line and start in one of two disjoint sets, ending in the
other, are equal. -/
theorem eq_of_along {F₀ F₁ : Set X} (hF : Disjoint F₀ F₁) {f g L : I → X}
    (hf : (∀ u, f u = L u) ∨ ∀ u, f u = L (unitInterval.symm u))
    (hg : (∀ u, g u = L u) ∨ ∀ u, g u = L (unitInterval.symm u))
    (hf0 : f 0 ∈ F₀) (hg1 : g 1 ∈ F₁) (u : I) : g u = f u := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · rw [hf, hg]
  · rw [hg, unitInterval.symm_one, ← hf] at hg1
    exact absurd hg1 (disjoint_left.1 hF hf0)
  · rw [hg] at hg1
    rw [hf, unitInterval.symm_zero] at hf0
    exact absurd hg1 (disjoint_left.1 hF hf0)
  · rw [hf, hg]

namespace Chords

variable {S : Set X} (K : Chords D S)

/-- A chord does not meet a gap. -/
theorem chord_ne_gapArc {i : Fin m} {l : Fin K.count} (hl : K.disc l = i) (w : I)
    (j : Fin (D.sides i)) (u : I) : K.chord l w ≠ D.gapArc i j u := by
  subst hl
  intro h
  have hn : ‖(K.chord l w : ℂ)‖ = 1 := by rw [h]; exact Circle.norm_coe _
  have hpos := K.im_pos l w ((K.norm_chord l w).1 hn)
  rw [h, show D.gapArc (K.disc l) j u =
    DiscSystem.rimPoint (π * (2 * (j : ℕ) + 1 + (u : ℝ)) / D.sides (K.disc l)) from rfl,
    DiscSystem.im_pow_rimPoint, DiscSystem.sin_gapArc] at hpos
  have : 0 ≤ Real.sin (π * (u : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le u.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le u.2.2)
  linarith

/-- The ends of a chord are on different faces at either side. -/
theorem face_side_end_ne (hD : D.IsPrime) (l : Fin K.count) (b : Bool) :
    D.face (D.side (K.disc l) b (K.chord l 0)) ≠ D.face (D.side (K.disc l) b (K.chord l 1)) := by
  have he : ∀ u, u = 0 ∨ u = 1 → K.chord l u ∈ D.edges (K.disc l) := fun u hu =>
    ⟨(K.norm_chord l u).2 hu, (K.im_pos l u hu).le⟩
  exact fun h => K.notMem_component l (hD.edge_eq _ b _ (he 0 (Or.inl rfl)) _ (he 1 (Or.inr rfl)) h)

end Chords

/-- The horizontal sides of a square in the balls each lie in one face. -/
theorem face_eq_of_square {c : C(I × I, X)} (hc : ∀ p, c p ∈ D.cut)
    (hP : ∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) {e : I} (he : e = 0 ∨ e = 1) (a a' : I) :
    D.face (c (a, e)) = D.face (c (a', e)) :=
  connectedComponentIn_eq (((isPreconnected_range (f := fun t => c (t, e)) (by fun_prop)
    ).subset_connectedComponentIn (mem_range_self a)
    (by rintro _ ⟨t, rfl⟩; exact ⟨(hP _).2 he, hc _⟩)) (mem_range_self a'))

section Gaps

variable {C R : Set X} {K : Chords D (frontier C ∪ R)} {x : X} (hC : IsClosed C)
  (hFA : Disjoint (frontier C) (parabolic P))
  {N : ℕ} {di : Fin N → Fin m} {G : Fin N → C(I × I, closedBall (0 : ℂ) 1)}
  (hGi : ∀ s, Function.Injective (G s))
  (hGd : Pairwise fun s s' => di s = di s' → Disjoint (range (G s)) (range (G s')))
  (hGW : ∀ i v, D.slab i (v, 0) ∈ connectedComponentIn C x ↔ ∃ s, di s = i ∧ v ∈ range (G s))
  (hGe : ∀ s p, G s p ∈ D.edges (di s) ↔ p.2 = 0 ∨ p.2 = 1)
  (hGn : ∀ s p, ‖(G s p : ℂ)‖ = 1 → (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1)
  (hGs : ∀ s e, e = 0 ∨ e = 1 →
    (∃ k, K.disc k = di s ∧ D.slab (di s) (K.chord k 0, 0) ∈ frontier C ∧
      ((∀ u, G s (e, u) = K.chord k u) ∨
        ∀ u, G s (e, u) = K.chord k (unitInterval.symm u))) ∨
    ∃ j, (∀ u, G s (e, u) = D.gapArc (di s) j u) ∨
      ∀ u, G s (e, u) = D.gapArc (di s) j (unitInterval.symm u))

include hC hFA hGi hGd hGW hGe hGn hGs in
/-- **A gap on a strip is one of its sides.** -/
theorem eq_side_of_eq_gapArc {s : Fin N} {q : I × I} {i : Fin m} (hi : di s = i)
    {j : Fin (D.sides i)} {w : I} (h : G s q = D.gapArc i j w) :
    (q.1 = 0 ∨ q.1 = 1) ∧ ((∀ u, G s (q.1, u) = D.gapArc i j u) ∨
      ∀ u, G s (q.1, u) = D.gapArc i j (unitInterval.symm u)) := by
  let o : I := ⟨1 / 2, by norm_num⟩
  have hL : IsPreconnected (range fun u => D.slab i (D.gapArc i j u, 0)) := isPreconnected_range
    ((D.isOpenEmbedding_slab i).continuous.comp
      ((DiscSystem.continuous_gapArc i j).prodMk continuous_const))
  have hwW : D.slab i (D.gapArc i j w, 0) ∈ connectedComponentIn C x :=
    h ▸ (hGW i _).2 ⟨s, hi, mem_range_self q⟩
  have hLW : range (fun u => D.slab i (D.gapArc i j u, 0)) ⊆ connectedComponentIn C x :=
    subset_connectedComponentIn_of_nonempty (subset_of_subset_parabolic hC hFA hL
      (range_subset_iff.2 fun u => (DiscSystem.slab_gapArc_mem i j u 0).1)
      ⟨_, mem_range_self w, connectedComponentIn_subset _ _ hwW⟩) hL ⟨_, mem_range_self w, hwW⟩
  obtain ⟨s', hs', ⟨e, v⟩, hq'⟩ := (hGW i _).1 (hLW (mem_range_self o))
  have he : e = 0 ∨ e = 1 := by
    refine (hGn s' (e, v) (by rw [hq']; exact Circle.norm_coe _)).resolve_right fun hv => ?_
    have hE := (hGe s' (e, v)).2 hv
    rw [hq', hs'] at hE
    rcases (DiscSystem.slab_gapArc_mem i j o 0).2.1 ((D.slab_mem_iff i _).2 hE) with h0 | h0 <;>
      exact absurd (congrArg Subtype.val h0) (by norm_num [o])
  have hgap : (∀ u, G s' (e, u) = D.gapArc i j u) ∨
      ∀ u, G s' (e, u) = D.gapArc i j (unitInterval.symm u) := by
    rcases hGs s' e he with ⟨l, hl, -, hl'⟩ | ⟨j', hj'⟩
    · rcases hl' with hl' | hl' <;>
        exact absurd ((hl' v).symm.trans hq') (K.chord_ne_gapArc (hl.trans hs') _ j o)
    · have key : ∀ {i' : Fin m} (j' : Fin (D.sides i')), i' = i → ∀ u', D.gapArc i' j' u' =
          D.gapArc i j o → D.gapArc i' j' = D.gapArc i j := by
        rintro i' j' rfl u' hu
        rw [(DiscSystem.eq_of_gapArc_eq hu).1]
      rcases hj' with hj' | hj'
      · exact Or.inl fun u => (hj' u).trans
          (congrFun (key j' hs' _ ((hj' v).symm.trans hq')) u)
      · exact Or.inr fun u => (hj' u).trans
          (congrFun (key j' hs' _ ((hj' v).symm.trans hq')) _)
  obtain ⟨v', hv'⟩ : ∃ v', G s' (e, v') = D.gapArc i j w := by
    rcases hgap with hg | hg
    exacts [⟨w, hg w⟩, ⟨unitInterval.symm w, by rw [hg, unitInterval.symm_symm]⟩]
  obtain rfl : s' = s := by
    by_contra hne
    exact disjoint_left.1 (hGd hne (hs'.trans hi.symm)) ⟨_, hv'⟩ ⟨q, h⟩
  obtain rfl : q = (e, v') := hGi s' (h.trans hv'.symm)
  exact ⟨he, hgap⟩

end Gaps

namespace Walls

variable {C R : Set X} {K : Chords D (frontier C ∪ R)} (𝒲 : Walls K) {x : X}

/-- **The squares round the regions** of a component of the set, with their meetings. -/
theorem exists_squares [T2Space X] (hX : IsPared P) (hD : D.IsPrime) (hR : IsClosed R)
    (hRC : R ⊆ interior C) (hC : IsClosed C) (hFA : Disjoint (frontier C) (parabolic P))
    (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))
    {N : ℕ} (di : Fin N → Fin m) (G : Fin N → C(I × I, closedBall (0 : ℂ) 1))
    (hGi : ∀ s, Function.Injective (G s))
    (hGd : Pairwise fun s s' => di s = di s' → Disjoint (range (G s)) (range (G s')))
    (hGW : ∀ i v, D.slab i (v, 0) ∈ connectedComponentIn C x ↔ ∃ s, di s = i ∧ v ∈ range (G s))
    (hGe : ∀ s p, G s p ∈ D.edges (di s) ↔ p.2 = 0 ∨ p.2 = 1)
    (hGj : ∀ s, ∃ j k : Fin (D.sides (di s)), j ≠ k ∧
      ∀ a, G s (a, 0) ∈ D.edgeArc (di s) j ∧ G s (a, 1) ∈ D.edgeArc (di s) k)
    (hGn : ∀ s p, ‖(G s p : ℂ)‖ = 1 → (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1)
    (hGf : ∀ s p, D.slab (di s) (G s p, 0) ∈ frontier C → p.1 = 0 ∨ p.1 = 1)
    (hGs : ∀ s e, e = 0 ∨ e = 1 →
      (∃ k, K.disc k = di s ∧ D.slab (di s) (K.chord k 0, 0) ∈ frontier C ∧
        ((∀ u, G s (e, u) = K.chord k u) ∨
          ∀ u, G s (e, u) = K.chord k (unitInterval.symm u))) ∨
      ∃ j, (∀ u, G s (e, u) = D.gapArc (di s) j u) ∨
        ∀ u, G s (e, u) = D.gapArc (di s) j (unitInterval.symm u))
    (hGc : ∀ s k, K.disc k = di s → (range (K.chord k) ∩ range (G s)).Nonempty →
      D.slab (di s) (K.chord k 0, 0) ∉ frontier C →
      ∃ a, a ≠ 0 ∧ a ≠ 1 ∧ range (K.chord k) = range fun u => G s (a, u)) :
    ∃ (n : ℕ) (S : Fin n → C(I × I, X)),
      (∀ i, Function.Injective (S i)) ∧
      (∀ i, range (S i) ⊆ connectedComponentIn C x ∩ D.cut ∩ (D.cutSphere ∪ frontier C)) ∧
      (∀ i p, S i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ i a a', D.face (S i (a, 0)) ≠ D.face (S i (a', 1))) ∧
      ((connectedComponentIn C x ∩ D.cut ∩ (D.cutSphere ∪ frontier C)) \ P ⊆ ⋃ i, range (S i)) ∧
      (∀ i j p p', S i p = S j p' → (i = j ∧ p = p') ∨
        ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1) ∧ ∃ L : I → X, Function.Injective L ∧
          ((∀ u, S i (p.1, u) = L u) ∨ ∀ u, S i (p.1, u) = L (unitInterval.symm u)) ∧
          ((∀ u, S j (p'.1, u) = L u) ∨ ∀ u, S j (p'.1, u) = L (unitInterval.symm u)))) ∧
      (∀ i a, (∀ u, S i (a, u) ∈ frontier C) ∨ (∀ u, S i (a, u) ∈ parabolic P) ∨
        ∃ s b, a ≠ 0 ∧ a ≠ 1 ∧ ∀ u, S i (a, u) = D.side (di s) b (G s (a, u))) ∧
      (∀ s b, ∃ i, ∀ p, S i p = D.side (di s) b (G s p)) ∧
      ∀ k e, e = 0 ∨ e = 1 → 𝒲.wall k (0, 0) ∈ connectedComponentIn C x →
        ¬ range (𝒲.wall k) ⊆ frontier C →
        ∃ i a, range (fun u => 𝒲.wall k (e, u)) = range fun u => S i (a, u) := by
  classical
  set W := connectedComponentIn C x with hW
  have hWC : W ⊆ C := connectedComponentIn_subset _ _
  have hCR : Disjoint (frontier C) R := disjoint_left.2 fun y hy hyR => hy.2 (hRC hyR)
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by have := hD.two_le_sides i; omega
  have hwallC : ∀ k, range (𝒲.wall k) ⊆ C := fun k y hy => by
    rcases (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨k, hy⟩)).1 with h | h
    exacts [hC.frontier_subset h, interior_subset (hRC h)]
  have hwallW : ∀ k {y}, y ∈ range (𝒲.wall k) → y ∈ W → range (𝒲.wall k) ⊆ W := fun k y hy hyW =>
    subset_connectedComponentIn_of_nonempty (hwallC k)
      (isPreconnected_range (𝒲.wall k).continuous) ⟨y, hy, hyW⟩
  have hsideW : ∀ i b z, D.side i b z ∈ W ↔ D.slab i (z, 0) ∈ W := fun i b z =>
    slab_mem_component_iff hprod i z (by cases b <;> simp [DiscSystem.height])
  -- the spanning ends of the walls on the parabolic part
  let κ := {o : Fin 𝒲.count × Bool // ¬ ∃ l b, K.IsEnd ((𝒲.wall o.1).comp
    ⟨fun u => ((cond o.2 1 0 : I), u), by fun_prop⟩) l b}
  let γ : κ → C(I, X) := fun o => (𝒲.wall o.1.1).comp
    ⟨fun u => ((cond o.1.2 1 0 : I), u), by fun_prop⟩
  have hγ : ∀ o u, (γ o u ∈ parabolic P ∧ ∀ i b z, γ o u ≠ D.side i b z) ∧
      ¬ JoinedIn (P ∩ parabolic P) (γ o 0) (γ o 1) := fun o u => by
    obtain ⟨h1, h2⟩ := (𝒲.vertical o.1.1 _ (by cases o.1.2 <;> simp)).resolve_left o.2
    exact ⟨h1 u, h2⟩
  have hγd : ∀ {o o' : κ} {u v : I}, γ o' v = γ o u → o' = o ∧ v = u := by
    rintro ⟨⟨k, b⟩, ho⟩ ⟨⟨k', b'⟩, ho'⟩ u v h
    change 𝒲.wall k' ((cond b' 1 0 : I), v) = 𝒲.wall k ((cond b 1 0 : I), u) at h
    obtain rfl : k' = k := by
      by_contra hne
      exact disjoint_left.1 (𝒲.disjoint_wall hne) ⟨_, h⟩ ⟨_, rfl⟩
    obtain ⟨h1, rfl⟩ := Prod.mk.inj ((𝒲.isEmbedding_wall _).injective h)
    cases b <;> cases b' <;> simp at h1 ⊢
  obtain ⟨n₀, Q, hQ, hQU, hQmeet⟩ := DiscSystem.IsPrime.exists_parabolic_rectangles hX hD γ
    (fun o => (((γ o).continuous.isClosedEmbedding fun u v h =>
      (Prod.ext_iff.1 ((𝒲.isEmbedding_wall _).injective h)).2)).isEmbedding)
    (fun o u => (hγ o u).1.1) (fun o u => 𝒲.wall_mem_iff _ _)
    (fun o u => ⟨(𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨_, mem_range_self _⟩)).2, (hγ o u).1.2⟩)
    (fun o => (hγ o 0).2) fun o o' hne => disjoint_left.2 (by
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact hne (hγd hv).1.symm)
  -- the three kinds of squares
  let ι := ({k : Fin 𝒲.count // range (𝒲.wall k) ⊆ frontier C ∧ 𝒲.wall k (0, 0) ∈ W} ⊕
    (Fin N × Bool)) ⊕ {r : Fin n₀ // Q r (0, 0) ∈ W}
  let S : ι → C(I × I, X) := Sum.elim (Sum.elim (fun k => 𝒲.wall k.1) fun o =>
    (⟨D.side (di o.1) o.2, DiscSystem.continuous_side _ _⟩ : C(closedBall (0 : ℂ) 1, X)).comp
      (G o.1))
    fun r => Q r.1
  have hQW : ∀ r {p}, Q r p ∈ W → range (Q r) ⊆ W := fun r p hp =>
    subset_connectedComponentIn_of_nonempty (subset_of_subset_parabolic hC hFA
      (isPreconnected_range (Q r).continuous) ((hQ r).2.1.trans inter_subset_left)
      ⟨_, mem_range_self p, hWC hp⟩) (isPreconnected_range (Q r).continuous)
      ⟨_, mem_range_self p, hp⟩
  have hi : ∀ i, Function.Injective (S i) := by
    rintro ((k | ⟨s, b⟩) | r) p q h
    exacts [(𝒲.isEmbedding_wall _).injective h, hGi s (DiscSystem.side_inj h).2,
      (hQ _).1.injective h]
  have hPiff : ∀ i p, S i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1 := by
    rintro ((k | ⟨s, b⟩) | r) p
    exacts [𝒲.wall_mem_iff _ _, (D.slab_mem_iff _ _).trans (hGe s p), (hQ _).2.2.1 p]
  have hsub : ∀ i, range (S i) ⊆ W ∩ D.cut ∩ (D.cutSphere ∪ frontier C) := by
    rintro i _ ⟨p, rfl⟩
    obtain (k | ⟨s, b⟩) | r := i
    · exact ⟨⟨hwallW k.1 (mem_range_self (0, 0)) k.2.2 (mem_range_self p),
        (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨_, mem_range_self p⟩)).2⟩,
        Or.inr (k.2.1 (mem_range_self p))⟩
    · exact ⟨⟨(hsideW _ _ _).2 ((hGW _ _).2 ⟨s, rfl, mem_range_self p⟩),
        DiscSystem.side_mem_cut _ _ _⟩,
        Or.inl (Or.inl (mem_iUnion.2 ⟨di s, mem_iUnion.2 ⟨b, mem_range_self _⟩⟩))⟩
    · have hp := (hQ r.1).2.1 (mem_range_self p)
      exact ⟨⟨hQW r.1 r.2 (mem_range_self p), hp.2⟩, Or.inl (Or.inr
        (closure_minimal sdiff_subset (TopManifold.isClosed_boundary_of_forall_exists_chart fun v =>
          hX.isManifold.exists_halfSpace_chart v) hp.1))⟩
  have hface : ∀ i a a', D.face (S i (a, 0)) ≠ D.face (S i (a', 1)) := by
    intro i a a'
    have hc : ∀ p, S i p ∈ D.cut := fun p => (hsub i (mem_range_self p)).1.2
    rw [face_eq_of_square hc (hPiff i) (Or.inl rfl) a 0,
      face_eq_of_square hc (hPiff i) (Or.inr rfl) a' 0]
    obtain (k | ⟨s, b⟩) | r := i
    · rcases 𝒲.vertical k.1 0 (Or.inl rfl) with ⟨l, b, h | h⟩ | ⟨h, -⟩
      · rw [show S (.inl (.inl k)) (0, 0) = _ from h 0, show S (.inl (.inl k)) (0, 1) = _ from h 1]
        exact K.face_side_end_ne hD l b
      · rw [show S (.inl (.inl k)) (0, 0) = _ from h 0, show S (.inl (.inl k)) (0, 1) = _ from h 1,
          unitInterval.symm_zero, unitInterval.symm_one]
        exact (K.face_side_end_ne hD l b).symm
      · exact absurd (h 0).1 (disjoint_left.1 hFA (k.2.1 (mem_range_self _)))
    · obtain ⟨j, j', hne, hj⟩ := hGj s
      obtain ⟨j₀, hj₀, -, hf⟩ := DiscSystem.exists_face_side_eq_edgeFace
        ((hGe s (0, 0)).2 (Or.inl rfl)) (hk _)
      obtain ⟨j₁, hj₁, -, hf'⟩ := DiscSystem.exists_face_side_eq_edgeFace
        ((hGe s (0, 1)).2 (Or.inr rfl)) (hk _)
      show D.face (D.side _ b _) ≠ D.face (D.side _ b _)
      rw [hf, hf', ← DiscSystem.eq_of_mem_edgeArc (hj 0).1 hj₀,
        ← DiscSystem.eq_of_mem_edgeArc (hj 0).2 hj₁]
      exact fun h => hne (DiscSystem.IsPrime.edgeFace_injective hD _ _ h)
    · exact (hQ r.1).2.2.2.2.1
  -- every spanning end and every side meets its squares along whole lines
  let M : ι → ι → I × I → I × I → Prop := fun i j p q =>
    (p.1 = 0 ∨ p.1 = 1) ∧ (q.1 = 0 ∨ q.1 = 1) ∧ ∃ L : I → X, Function.Injective L ∧
      ((∀ u, S i (p.1, u) = L u) ∨ ∀ u, S i (p.1, u) = L (unitInterval.symm u)) ∧
      ((∀ u, S j (q.1, u) = L u) ∨ ∀ u, S j (q.1, u) = L (unitInterval.symm u))
  have hM : ∀ {i j p q}, M i j p q → M j i q p := fun ⟨h1, h2, L, hL, h3, h4⟩ =>
    ⟨h2, h1, L, hL, h4, h3⟩
  have hkside : ∀ k s b p q, S (.inl (.inl k)) p = S (.inl (.inr (s, b))) q →
      M (.inl (.inl k)) (.inl (.inr (s, b))) p q := by
    intro k s b p q h
    have hp := 𝒲.side_end k.1 p _ _ _ h
    obtain ⟨l, b', hl⟩ := (𝒲.vertical k.1 p.1 hp).resolve_right fun hpar =>
      disjoint_left.1 hFA (k.2.1 (mem_range_self (p.1, (0 : I)))) (hpar.1 0).1
    obtain ⟨w, hw⟩ : ∃ w, 𝒲.wall k.1 p = D.side (K.disc l) b' (K.chord l w) :=
      hl.elim (fun hl => ⟨_, hl p.2⟩) fun hl => ⟨_, hl p.2⟩
    obtain ⟨hib, hz⟩ := DiscSystem.side_inj (hw.symm.trans h)
    obtain ⟨hi₀, rfl⟩ := Prod.mk.inj hib
    have hfr : D.slab (di s) (G s q, 0) ∈ frontier C := by
      rw [← hz, ← hi₀]
      refine (K.slab_chord_mem_frontier_iff hR hCR ⟨l, rfl⟩ w (by norm_num)).2
        ((K.slab_chord_mem_frontier_iff hR hCR ⟨l, rfl⟩ w (t := DiscSystem.height b')
          (by cases b' <;> simp [DiscSystem.height])).1 ?_)
      show D.side (K.disc l) b' (K.chord l w) ∈ _
      rw [← hw]
      exact k.2.1 (mem_range_self p)
    have hq := hGf s q hfr
    refine ⟨hp, hq, fun u => D.side (K.disc l) b' (K.chord l u), fun u v huv =>
      (K.isEmbedding_chord l).injective (DiscSystem.side_inj huv).2, hl, ?_⟩
    rcases hGs s q.1 hq with ⟨l', hl', -, h'⟩ | ⟨j, h'⟩
    · obtain rfl : l' = l := by
        by_contra hne
        refine disjoint_left.1 (K.disjoint_chord hne (hl'.trans hi₀.symm)) ?_ ⟨w, hz⟩
        rcases h' with h' | h' <;> exact ⟨_, (h' q.2).symm⟩
      rcases h' with h' | h'
      · exact Or.inl fun u => by show D.side _ _ _ = _; rw [hl', h' u]
      · exact Or.inr fun u => by show D.side _ _ _ = _; rw [hl', h' u]
    · rcases h' with h' | h' <;> exact absurd (hz.trans (h' q.2)) (K.chord_ne_gapArc hi₀ w j _)
  have hline : ∀ r p a, (a = 0 ∨ a = 1) → p.1 = a → ∃ L : C(I, X), ((∃ o, L = γ o) ∨
      ∃ i b, ∃ j : Fin (D.sides i), ∀ u : I, L u = D.side i b (D.gapArc i j u)) ∧
      ((∀ u, Q r (a, u) = L u) ∨ ∀ u, Q r (a, u) = L (unitInterval.symm u)) ∧
      ∃ w, Q r p = L w := by
    intro r p a ha hpa
    subst hpa
    obtain ⟨L, hL, hrL⟩ := (hQ r).2.2.2.2.2 p.1 ha
    exact ⟨L, hL, hrL, hrL.elim (fun h => ⟨_, h p.2⟩) fun h => ⟨_, h p.2⟩⟩
  have hsideQ : ∀ r s b p q, S (.inl (.inr (s, b))) q = S (.inr r) p →
      M (.inl (.inr (s, b))) (.inr r) q p := by
    intro r s b p q h
    have hp := (hQ r.1).2.2.2.1 p (Or.inl ⟨_, _, _, h.symm⟩)
    obtain ⟨L, hL, hrL, w, hw⟩ := hline r.1 p p.1 hp rfl
    obtain ⟨i, b', j, hLj⟩ := hL.resolve_left fun ⟨o, ho⟩ =>
      (hγ o w).1.2 _ _ _ (by rw [← ho]; exact hw.symm.trans h.symm)
    obtain ⟨hib, hz⟩ := DiscSystem.side_inj (((hLj w).symm.trans hw.symm).trans h.symm)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hib
    obtain ⟨hq, hq'⟩ := eq_side_of_eq_gapArc (K := K) hC hFA hGi hGd hGW hGe hGn hGs rfl hz.symm
    refine ⟨hq, hp, L, fun u v huv => ?_, ?_, hrL⟩
    · rw [hLj, hLj] at huv
      exact (DiscSystem.eq_of_gapArc_eq (DiscSystem.side_inj huv).2).2
    · refine hq'.imp (fun h' u => ?_) fun h' u => ?_ <;>
      · show D.side _ _ _ = _
        rw [h' u, hLj]
  have hmeet : ∀ i j p q, S i p = S j q → (i = j ∧ p = q) ∨ M i j p q := by
    rintro ((k | ⟨s, b⟩) | r) ((k' | ⟨s', b'⟩) | r') p q h
    · by_cases hkk : k = k'
      · subst hkk
        exact Or.inl ⟨rfl, (𝒲.isEmbedding_wall _).injective h⟩
      · exact absurd ⟨q, h.symm⟩ (disjoint_left.1 (𝒲.disjoint_wall fun e => hkk (Subtype.ext e))
          (mem_range_self p))
    · exact Or.inr (hkside k s' b' p q h)
    · exact absurd ((hQ r'.1).2.1 ⟨q, h.symm⟩).1 (disjoint_left.1 hFA (k.2.1 (mem_range_self p)))
    · exact Or.inr (hM (hkside k' s b q p h.symm))
    · obtain ⟨hib, hz⟩ := DiscSystem.side_inj h
      obtain ⟨hii, rfl⟩ := Prod.mk.inj hib
      obtain rfl : s = s' := by
        by_contra hne
        exact disjoint_left.1 (hGd hne hii) (mem_range_self p) ⟨q, hz.symm⟩
      exact Or.inl ⟨rfl, hGi s hz⟩
    · exact Or.inr (hsideQ r' s b q p h)
    · exact absurd ((hQ r.1).2.1 ⟨p, h⟩).1 (disjoint_left.1 hFA (k'.2.1 (mem_range_self q)))
    · exact Or.inr (hM (hsideQ r s' b' p q h.symm))
    · rcases hQmeet r.1 r'.1 p q h with ⟨h1, h2⟩ | ⟨hp, hq⟩
      · exact Or.inl ⟨congrArg Sum.inr (Subtype.ext h1), h2⟩
      obtain ⟨L, hL, hrL, w, hw⟩ := hline r.1 p p.1 hp rfl
      obtain ⟨L', hL', hrL', w', hw'⟩ := hline r'.1 q q.1 hq rfl
      have hww : L w = L' w' := hw.symm.trans (h.trans hw')
      refine Or.inr ⟨hp, hq, L, ?_, hrL, ?_⟩
      · rcases hL with ⟨o, rfl⟩ | ⟨i, b, j, hLj⟩
        · exact fun u v huv => (Prod.ext_iff.1 ((𝒲.isEmbedding_wall _).injective huv)).2
        · intro u v huv
          rw [hLj, hLj] at huv
          exact (DiscSystem.eq_of_gapArc_eq (DiscSystem.side_inj huv).2).2
      · suffices hLL : ∀ u, L' u = L u from
          hrL'.imp (fun h' u => (h' u).trans (hLL u)) fun h' u => (h' u).trans (hLL _)
        rcases hL with ⟨o, rfl⟩ | ⟨i, b, j, hLj⟩ <;> rcases hL' with ⟨o', rfl⟩ | ⟨i', b', j', hLj'⟩
        · rw [(hγd hww.symm).1]; exact fun u => rfl
        · exact absurd (hww.trans (hLj' w')) ((hγ o w).1.2 _ _ _)
        · exact absurd (hww.symm.trans (hLj w)) ((hγ o' w').1.2 _ _ _)
        · intro u
          rw [hLj, hLj'] at hww
          obtain ⟨hib, hz⟩ := DiscSystem.side_inj hww
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hib
          rw [hLj, hLj', (DiscSystem.eq_of_gapArc_eq hz).1]
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, fun i => S (e i), fun i => hi _, fun i => hsub _, fun i => hPiff _,
    fun i => hface _, ?_, fun i j p q h => ?_, fun i => ?_, fun s b => ?_, ?_⟩
  · rintro y ⟨⟨⟨hyW, hyc⟩, hyT⟩, hyP⟩
    suffices ∃ i, y ∈ range (S i) by
      obtain ⟨i, hi⟩ := this
      exact mem_iUnion.2 ⟨e.symm i, show y ∈ range (S (e (e.symm i))) by
        rw [e.apply_symm_apply]; exact hi⟩
    rcases hyT with (hy | hy) | hy
    · obtain ⟨i, hy⟩ := mem_iUnion.1 hy
      obtain ⟨b, z, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨s, rfl, q, rfl⟩ := (hGW i z).1 ((hsideW i b z).1 hyW)
      exact ⟨.inl (.inr (s, b)), q, rfl⟩
    · obtain ⟨r, p, rfl⟩ := mem_iUnion.1 (hQU.symm.subset ⟨subset_closure ⟨hy, hyP⟩, hyc⟩)
      exact ⟨.inr ⟨r, hQW r hyW (mem_range_self _)⟩, p, rfl⟩
    · obtain ⟨k, hk, hkF⟩ := 𝒲.exists_frontier_wall hR hCR ⟨hy, hyc⟩
      exact ⟨.inl (.inl ⟨k, hkF, hwallW k hk hyW (mem_range_self _)⟩), hk⟩
  · exact (hmeet _ _ p q h).imp_left fun ⟨h1, h2⟩ => ⟨e.injective h1, h2⟩
  · intro a
    show (∀ u, S (e i) (a, u) ∈ frontier C) ∨ (∀ u, S (e i) (a, u) ∈ parabolic P) ∨
      ∃ s b, a ≠ 0 ∧ a ≠ 1 ∧ ∀ u, S (e i) (a, u) = D.side (di s) b (G s (a, u))
    generalize e i = i'
    obtain (k | ⟨s, b⟩) | r := i'
    · exact Or.inl fun u => k.2.1 (mem_range_self _)
    · by_cases ha : a = 0 ∨ a = 1
      · rcases hGs s a ha with ⟨l, hl, hlF, h'⟩ | ⟨j, h'⟩
        · refine Or.inl fun u => ?_
          obtain ⟨w, hw⟩ : ∃ w, G s (a, u) = K.chord l w :=
            h'.elim (fun h' => ⟨_, h' u⟩) fun h' => ⟨_, h' u⟩
          have hlF' : D.slab (K.disc l) (K.chord l 0, 0) ∈ frontier C := by rwa [hl]
          show D.side _ _ _ ∈ _
          rw [hw, ← hl]
          exact (K.slab_chord_mem_frontier_iff hR hCR ⟨l, rfl⟩ w
            (by cases b <;> simp [DiscSystem.height])).2 (by
              show D.slab (K.disc l) (K.chord l 0, 0) ∈ frontier C
              exact hlF')
        · refine Or.inr (Or.inl fun u => ?_)
          show D.side _ _ _ ∈ _
          rcases h' with h' | h' <;> rw [h' u] <;> exact (DiscSystem.slab_gapArc_mem _ _ _ _).1
      · exact Or.inr (Or.inr ⟨s, b, (not_or.1 ha).1, (not_or.1 ha).2, fun u => rfl⟩)
    · exact Or.inr (Or.inl fun u => ((hQ r.1).2.1 (mem_range_self _)).1)
  · refine ⟨e.symm (.inl (.inr (s, b))), fun p => ?_⟩
    show S (e (e.symm _)) p = _
    rw [e.apply_symm_apply]
    rfl
  · intro k a ha hkW hkF
    suffices ∃ i a', range (fun u => 𝒲.wall k (a, u)) = range fun u => S i (a', u) by
      obtain ⟨i, a', h⟩ := this
      refine ⟨e.symm i, a', h.trans ?_⟩
      show _ = range fun u => S (e (e.symm i)) (a', u)
      rw [e.apply_symm_apply]
    have hrange : range (𝒲.wall k) ⊆ W := hwallW k (mem_range_self _) hkW
    by_cases hend : ∃ l b, K.IsEnd ((𝒲.wall k).comp ⟨fun u => (a, u), by fun_prop⟩) l b
    · obtain ⟨l, b, hl⟩ := hend
      have hsame : range (fun u => 𝒲.wall k (a, u)) =
          range fun u => D.side (K.disc l) b (K.chord l u) := by
        rcases hl with hl | hl
        · exact congrArg range (funext hl)
        · rw [← unitInterval.symmHomeomorph.surjective.range_comp
            (fun u => D.side (K.disc l) b (K.chord l u))]
          exact congrArg range (funext hl)
      obtain ⟨u₀, hu₀ : 𝒲.wall k (a, u₀) = D.side (K.disc l) b (K.chord l 0)⟩ :=
        hsame.symm.subset ⟨0, rfl⟩
      have h0 : D.slab (K.disc l) (K.chord l 0, 0) ∈ W :=
        (hsideW _ b _).1 (by rw [← hu₀]; exact hrange (mem_range_self _))
      obtain ⟨s, hs, q, hq⟩ := (hGW _ _).1 h0
      have hnot : D.slab (di s) (K.chord l 0, 0) ∉ frontier C := by
        rw [hs]
        intro hF
        refine hkF (𝒲.range_subset_frontier hR hCR (k := k) (p := (a, u₀)) ?_)
        show _ ∈ _
        rw [show 𝒲.wall k (a, u₀) = D.side (K.disc l) b (K.chord l 0) from hu₀]
        exact (K.slab_chord_mem_frontier_iff hR hCR ⟨l, rfl⟩ 0
          (by cases b <;> simp [DiscSystem.height])).2 hF
      obtain ⟨a', -, -, ha'⟩ := hGc s l hs.symm ⟨_, mem_range_self 0, q, hq⟩ hnot
      refine ⟨.inl (.inr (s, b)), a', hsame.trans ?_⟩
      show range (D.side (K.disc l) b ∘ K.chord l) = range (D.side (di s) b ∘ fun u => G s (a', u))
      rw [range_comp, range_comp, ha', hs]
    · obtain ⟨o, hoL⟩ : ∃ o : κ, ∀ u, γ o u = 𝒲.wall k (a, u) := by
        rcases ha with rfl | rfl
        exacts [⟨⟨(k, false), hend⟩, fun u => rfl⟩, ⟨⟨(k, true), hend⟩, fun u => rfl⟩]
      obtain ⟨r, p, hp⟩ := mem_iUnion.1 (hQU.symm.subset
        (show γ o 0 ∈ parabolic P ∩ D.cut from ⟨(hγ o 0).1.1,
          (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨_, mem_range_self _⟩)).2⟩))
      have hpe := (hQ r).2.2.2.1 p (Or.inr ⟨o, 0, hp.symm⟩)
      obtain ⟨L, hL, hrL, w, hw⟩ := hline r p p.1 hpe rfl
      rcases hL with ⟨o', rfl⟩ | ⟨i, b, j, hLj⟩
      · have ho : ∀ u, γ o' u = γ o u := by
          rw [(hγd (hw.symm.trans hp)).1]
          exact fun u => rfl
        refine ⟨.inr ⟨r, hQW r (p := p) (hp ▸ hoL 0 ▸ hrange (mem_range_self _))
          (mem_range_self _)⟩, p.1, ?_⟩
        rcases hrL with h' | h'
        · exact congrArg range (funext fun u => ((hoL u).symm.trans (ho u).symm).trans (h' u).symm)
        · refine Eq.symm ((congrArg range (funext h')).trans ?_)
          rw [show (fun u => γ o' (unitInterval.symm u)) =
            (fun u => 𝒲.wall k (a, u)) ∘ unitInterval.symm from
              funext fun u => (ho _).trans (hoL _)]
          exact unitInterval.symmHomeomorph.surjective.range_comp _
      · exact absurd ((hp.symm.trans hw).trans (hLj w)) ((hγ o 0).1.2 _ _ _)

end Walls

end SkeinStructure.Guts
