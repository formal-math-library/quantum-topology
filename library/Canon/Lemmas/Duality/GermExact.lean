/-
Closed cochains over the surroundings of a disc or of a sphere.
-/
import Canon.Lemmas.Duality.CompactSupportLow
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.Duality.MayerVietorisDuality

/-!
# Closed cochains over the surroundings of a disc or of a sphere

Let `π : E → M` be a continuous map and `K` a compact set of `M` whose points have arbitrarily small
open neighbourhoods `B` with contractible `π ⁻¹' B`.  If `K` is an embedded disc, or a union of two
embedded discs with connected intersection, then the 1-cochains of `E` that are closed over a
neighbourhood of `K` are exact over a smaller one.

A primitive over the surroundings of `K` and one over those of `L` differ near `K ∩ L` by a locally
constant function, so by one constant if `K ∩ L` is connected, and they can be glued.  A disc is cut
into small pieces.

## Main results

* `AlgebraicTopology.exists_cocyclesOn_le_union`: gluing.
* `AlgebraicTopology.exists_cocyclesOn_le_range`: embedded discs.
* `AlgebraicTopology.exists_cocyclesOn_le_range_union_range`: two embedded discs.
-/

open Filter Metric Set Topology
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

variable {E M : Type} [TopologicalSpace E] [TopologicalSpace M] [T2Space M] {π : E → M}

omit [T2Space M] in
/-- If the points of a connected set have arbitrarily small neighbourhoods with path connected
preimages, then near the set all points of the preimage are joined by paths near the set. -/
theorem exists_isOpen_forall_joinedIn {P W : Set M} (hP : IsPreconnected P) (hW : IsOpen W)
    (hPW : P ⊆ W) (hloc : ∀ x ∈ P, ∀ U, IsOpen U → x ∈ U →
      ∃ B ⊆ U, IsOpen B ∧ x ∈ B ∧ IsPathConnected (π ⁻¹' B)) :
    ∃ U, IsOpen U ∧ P ⊆ U ∧ ∀ x ∈ π ⁻¹' U, ∀ y ∈ π ⁻¹' U, JoinedIn (π ⁻¹' W) x y := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨∅, isOpen_empty, subset_rfl, fun x hx => hx.elim⟩
  obtain ⟨B₀, hB₀W, hB₀, hsB₀, hB₀c⟩ := hloc s₀ hs₀ W hW (hPW hs₀)
  obtain ⟨x₀, hx₀⟩ := hB₀c.nonempty
  -- the points near which the preimage is joined to `x₀`, and those near which it is not
  let O : Set M := {s | ∀ᶠ y in 𝓝 s, ∀ x, π x = y → JoinedIn (π ⁻¹' W) x₀ x}
  let O' : Set M := {s | ∀ᶠ y in 𝓝 s, ∀ x, π x = y → ¬JoinedIn (π ⁻¹' W) x₀ x}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hO' : IsOpen O' := isOpen_setOfPred_eventually_nhds
  have hs₀O : s₀ ∈ O := mem_of_superset (hB₀.mem_nhds hsB₀) <| by
    rintro _ hx x rfl
    exact (hB₀c.joinedIn x₀ hx₀ x hx).mono (preimage_mono hB₀W)
  refine ⟨O, hO, fun s hs => ?_, fun x hx y hy =>
    ((hx.self_of_nhds x rfl).symm.trans (hy.self_of_nhds y rfl))⟩
  have hcov : P ⊆ O ∪ O' := fun s hs => by
    obtain ⟨B, hBW, hB, hsB, hBc⟩ := hloc s hs W hW (hPW hs)
    obtain ⟨z, hz⟩ := hBc.nonempty
    by_cases h : JoinedIn (π ⁻¹' W) x₀ z
    · refine Or.inl (mem_of_superset (hB.mem_nhds hsB) ?_)
      rintro _ hx x rfl
      exact h.trans ((hBc.joinedIn z hz x hx).mono (preimage_mono hBW))
    · refine Or.inr (mem_of_superset (hB.mem_nhds hsB) ?_)
      rintro _ hx x rfl h'
      exact h (h'.trans ((hBc.joinedIn x hx z hz).mono (preimage_mono hBW)))
  refine (hcov hs).resolve_right fun hsO' => ?_
  obtain ⟨t, ht, h1, h2⟩ := hP O O' hO hO' hcov ⟨s₀, hs₀, hs₀O⟩ ⟨s, hs, hsO'⟩
  obtain ⟨B, hBO, -, -, hBc⟩ := hloc t ht (O ∩ O') (hO.inter hO') ⟨h1, h2⟩
  obtain ⟨x, hx⟩ := hBc.nonempty
  exact (hBO hx).2.self_of_nhds x rfl ((hBO hx).1.self_of_nhds x rfl)

/-- **Gluing.**  If the cochains that are closed over `N` are exact over the surroundings of two
compact sets with connected intersection, they are exact over those of the union. -/
theorem exists_cocyclesOn_le_union (hπ : Continuous π) {K L N : Set M} (hK : IsCompact K)
    (hL : IsCompact L) (hKL : IsPreconnected (K ∩ L)) (hN : N ∈ 𝓝ˢ (K ∪ L))
    (hloc : ∀ x ∈ K ∩ L, ∀ U, IsOpen U → x ∈ U →
      ∃ B ⊆ U, IsOpen B ∧ x ∈ B ∧ IsPathConnected (π ⁻¹' B))
    (h₁ : ∃ N' ∈ 𝓝ˢ K, cocyclesOn (π ⁻¹' N) 1 ≤ coboundariesOn (π ⁻¹' N') 1)
    (h₂ : ∃ N' ∈ 𝓝ˢ L, cocyclesOn (π ⁻¹' N) 1 ≤ coboundariesOn (π ⁻¹' N') 1) :
    ∃ N' ∈ 𝓝ˢ (K ∪ L), cocyclesOn (π ⁻¹' N) 1 ≤ coboundariesOn (π ⁻¹' N') 1 := by
  obtain ⟨N₁, hN₁, h₁⟩ := h₁
  obtain ⟨N₂, hN₂, h₂⟩ := h₂
  rw [← subset_interior_iff_mem_nhdsSet] at hN hN₁ hN₂
  obtain ⟨O, hO, hKLO, hjoin⟩ := exists_isOpen_forall_joinedIn hKL
    (isOpen_interior.inter isOpen_interior) (inter_subset_inter hN₁ hN₂) hloc
  obtain ⟨O₁, O₂, hO₁, hO₂, hKO, hLO, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK.diff hO) hL (disjoint_left.2 fun x hx hxL => hx.2 (hKLO ⟨hx.1, hxL⟩))
  set U₁ := interior N₁ ∩ interior N ∩ (O ∪ O₁)
  set U₂ := interior N₂ ∩ interior N ∩ O₂
  have hU₁ : IsOpen U₁ := (isOpen_interior.inter isOpen_interior).inter (hO.union hO₁)
  have hU₂ : IsOpen U₂ := (isOpen_interior.inter isOpen_interior).inter hO₂
  refine ⟨U₁ ∪ U₂, (hU₁.union hU₂).mem_nhdsSet.2 (union_subset_union
    (fun x hx => ⟨⟨hN₁ hx, hN (Or.inl hx)⟩, or_iff_not_imp_left.2 fun h => hKO ⟨hx, h⟩⟩)
    fun x hx => ⟨⟨hN₂ hx, hN (Or.inr hx)⟩, hLO hx⟩), fun ξ hξ => ?_⟩
  obtain ⟨a, ha⟩ := mem_coboundariesOn_succ.1 (h₁ hξ)
  obtain ⟨b, hb⟩ := mem_coboundariesOn_succ.1 (h₂ hξ)
  -- the difference of the two primitives is constant near the intersection
  obtain ⟨c, hc⟩ : ∃ c : ℚ, ∀ x ∈ π ⁻¹' O, (a - b) (SingularSimplex.vertexAt x) = c := by
    rcases (π ⁻¹' O).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => (h ▸ hx : x ∈ (∅ : Set E)).elim⟩
    refine ⟨(a - b) (SingularSimplex.vertexAt x₀), fun x hx => ?_⟩
    have h := hjoin x₀ hx₀ x hx
    have hp : ∀ t, SingularSimplex.toMap (SingularSimplex.ofPath h.somePath) t ∈
        π ⁻¹' (interior N₁ ∩ interior N₂) := fun t => by
      rw [SingularSimplex.toMap_ofPath]
      exact h.somePath_mem _
    have h0 := (hb _ fun t => mem_preimage.2 (interior_subset (hp t).2)).trans
      (ha _ fun t => mem_preimage.2 (interior_subset (hp t).1)).symm
    rw [Pi.sub_apply, Pi.sub_apply, sub_right_inj, singularCoboundary_zero_ofPath,
      singularCoboundary_zero_ofPath] at h0
    rw [Pi.sub_apply, Pi.sub_apply]
    linear_combination -h0
  have hconst : singularCoboundary ℚ E ℚ 0 (fun _ => c) = 0 :=
    funext fun τ => by rw [singularCoboundary_zero_apply, sub_self, Pi.zero_apply]
  refine mem_coboundariesOn_union_of_sub_mem_coboundariesOn (hU₁.preimage hπ) (hU₂.preimage hπ)
    (cocyclesOn_anti ?_ 1 hξ) (α := a) (β := b + fun _ => c) (ha.mono ?_) ?_ ?_
  · exact union_subset (preimage_mono fun x hx => interior_subset hx.1.2)
      (preimage_mono fun x hx => interior_subset hx.1.2)
  · exact preimage_mono fun x hx => interior_subset hx.1.1
  · rw [map_add, hconst, add_zero]
    exact hb.mono (preimage_mono fun x hx => interior_subset hx.1.1)
  · refine mem_coboundariesOn_zero.2 fun τ hτ => ?_
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt τ
    have hx : x ∈ π ⁻¹' U₁ ∩ π ⁻¹' U₂ := by
      have h' := hτ default
      rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h'
    rw [← sub_sub, Pi.sub_apply, hc x (hx.1.2.resolve_right fun h =>
      disjoint_left.1 hdisj h hx.2.2), sub_self]

/-- **Embedded discs.**  If the points of an embedded disc have arbitrarily small neighbourhoods
with contractible preimages, the cochains that are closed over a neighbourhood of the disc are exact
over a smaller one. -/
theorem exists_cocyclesOn_le_range (hπ : Continuous π)
    (j : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)) (hj : Function.Injective j)
    (hloc : ∀ x ∈ range j, ∀ U, IsOpen U → x ∈ U →
      ∃ B ⊆ U, IsOpen B ∧ x ∈ B ∧ ContractibleSpace (π ⁻¹' B))
    {N : Set M} (hN : N ∈ 𝓝ˢ (range j)) :
    ∃ N' ∈ 𝓝ˢ (range j), cocyclesOn (π ⁻¹' N) 1 ≤ coboundariesOn (π ⁻¹' N') 1 := by
  rw [← subset_interior_iff_mem_nhdsSet] at hN
  have := isCompact_iff_compactSpace.1
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  -- the coordinates of the disc, in the unit square
  have hI : ∀ (x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) i, (x.1 i + 1) / 2 ∈ I := by
    intro x i
    have h := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le x.1 i).trans (mem_closedBall_zero_iff.1 x.2)))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let g : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, I × I) :=
    ⟨fun x => (⟨_, hI x 0⟩, ⟨_, hI x 1⟩), by fun_prop⟩
  have hg : Function.Injective g := fun x y h => Subtype.ext <| PiLp.ext fun i => by
    have h0 := congrArg (fun p : I × I => (p.1 : ℝ)) h
    have h1 := congrArg (fun p : I × I => (p.2 : ℝ)) h
    change (x.1 0 + 1) / 2 = (y.1 0 + 1) / 2 at h0
    change (x.1 1 + 1) / 2 = (y.1 1 + 1) / 2 at h1
    fin_cases i
    · show x.1 0 = y.1 0
      linarith
    · show x.1 1 = y.1 1
      linarith
  have hrect : ∀ a b c d : I, IsPreconnected (g ⁻¹' (Icc a b ×ˢ Icc c d)) := by
    intro a b c d
    refine IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    have key : ∀ i (a b : I), (x.1 i + 1) / 2 ∈ Icc (a : ℝ) b → (y.1 i + 1) / 2 ∈ Icc (a : ℝ) b →
        ((s • x.1 + t • y.1) i + 1) / 2 ∈ Icc (a : ℝ) b := fun i a b hx hy => by
      have h := convex_Icc (a : ℝ) b hx hy hs ht hst
      rw [smul_eq_mul, smul_eq_mul] at h
      convert h using 1
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination -hst / 2
    exact ⟨⟨_, convex_closedBall _ _ x.2 y.2 hs ht hst⟩,
      ⟨key 0 a b hx.1 hy.1, key 1 c d hx.2 hy.2⟩, rfl⟩
  -- the parts of the square over whose surroundings the cochains are exact
  let P : Set (I × I) → Prop := fun A =>
    ∃ N' ∈ 𝓝ˢ (j '' (g ⁻¹' A)), cocyclesOn (π ⁻¹' N) 1 ≤ coboundariesOn (π ⁻¹' N') 1
  have hmono : ∀ {A B : Set (I × I)}, A ⊆ B → P B → P A := fun h ⟨N', hN', hle⟩ =>
    ⟨N', nhdsSet_mono (image_mono (preimage_mono h)) hN', hle⟩
  have hunion : ∀ {A B : Set (I × I)}, IsClosed A → IsClosed B → IsPreconnected (g ⁻¹' (A ∩ B)) →
      P A → P B → P (A ∪ B) := by
    intro A B hA hB hAB hPA hPB
    show ∃ N' ∈ 𝓝ˢ (j '' (g ⁻¹' (A ∪ B))), _
    rw [preimage_union, image_union]
    refine exists_cocyclesOn_le_union hπ
      ((hA.preimage g.continuous).isCompact.image j.continuous)
      ((hB.preimage g.continuous).isCompact.image j.continuous) ?_
      (subset_interior_iff_mem_nhdsSet.1 ((union_subset (image_subset_range _ _)
        (image_subset_range _ _)).trans hN)) (fun x hx U hU hxU => ?_) hPA hPB
    · rw [← image_inter hj, ← preimage_inter]
      exact hAB.image j j.continuous.continuousOn
    · obtain ⟨B, hBU, hB, hxB, hBc⟩ := hloc x (image_subset_range _ _ hx.1) U hU hxU
      exact ⟨B, hBU, hB, hxB, isPathConnected_iff_pathConnectedSpace.2 inferInstance⟩
  have hopen : ∀ z : I × I, ∃ u : Set (I × I), IsOpen u ∧ z ∈ u ∧ P u := by
    intro z
    by_cases hz : z ∈ range g
    · obtain ⟨x, rfl⟩ := hz
      obtain ⟨B, hBN, hB, hxB, hBc⟩ := hloc (j x) ⟨x, rfl⟩ _ isOpen_interior (hN ⟨x, rfl⟩)
      refine ⟨(g '' (j ⁻¹' B)ᶜ)ᶜ, ((hB.preimage j.continuous).isClosed_compl.isCompact.image
        g.continuous).isClosed.isOpen_compl, ?_, B, hB.mem_nhdsSet.2 ?_, ?_⟩
      · rintro ⟨y, hy, hyx⟩
        exact hy (hg hyx ▸ hxB)
      · rintro _ ⟨y, hy, rfl⟩
        by_contra h
        exact hy ⟨y, h, rfl⟩
      · intro ξ hξ
        obtain ⟨β, hβ⟩ := exists_cochain_eq_coboundary_on (W := π ⁻¹' B) ξ fun c hc hcyc => by
          obtain ⟨d, hd, rfl⟩ := exists_boundary_eq_of_contractibleSpace hc hcyc
          rw [← linearCombination_singularCoboundary_eq (R := ℚ)]
          exact (mem_cocyclesOn.1 (cocyclesOn_anti (preimage_mono (hBN.trans interior_subset)) 1
            hξ)).linearCombination_eq_zero hd
        exact mem_coboundariesOn_succ.2 ⟨β, fun τ hτ => by rw [Pi.sub_apply, hβ τ hτ, sub_self]⟩
    · refine ⟨(range g)ᶜ, (isCompact_range g.continuous).isClosed.isOpen_compl, hz, ∅, ?_, ?_⟩
      · simp
      · exact fun ξ _ => mem_coboundariesOn_of_isVanishingOn (isVanishingOn_empty _)
  choose u hu hzu hPu using hopen
  obtain ⟨t, ht0, htm, ⟨n₁, hn₁⟩, htu⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self (c := u) hu fun x _ =>
      mem_iUnion.2 ⟨x, hzu x⟩
  have hsq : ∀ n m, P (Icc (t n) (t (n + 1)) ×ˢ Icc (t m) (t (m + 1))) := fun n m =>
    let ⟨z, hz⟩ := htu n m
    hmono hz (hPu z)
  have hinter : ∀ a b c d a' b' c' d' : I,
      IsPreconnected (g ⁻¹' (Icc a b ×ˢ Icc c d ∩ Icc a' b' ×ˢ Icc c' d')) := by
    intro a b c d a' b' c' d'
    rw [prod_inter_prod, Icc_inter_Icc, Icc_inter_Icc]
    exact hrect _ _ _ _
  have hcl : ∀ a b c d : I, IsClosed (Icc a b ×ˢ Icc c d) := fun a b c d =>
    isClosed_Icc.prod isClosed_Icc
  have hrow : ∀ m n, P (Icc 0 (t n) ×ˢ Icc (t m) (t (m + 1))) := by
    intro m n
    induction n with
    | zero => exact hmono (prod_mono_left (Icc_subset_Icc ht0.le (htm (Nat.zero_le 1)))) (hsq 0 m)
    | succ n ih =>
      rw [← Icc_union_Icc_eq_Icc unitInterval.nonneg' (htm n.le_succ), union_prod]
      exact hunion (hcl _ _ _ _) (hcl _ _ _ _) (hinter _ _ _ _ _ _ _ _) ih (hsq n m)
  have hcol : ∀ m, P (Icc 0 (t n₁) ×ˢ Icc 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      exact hmono (prod_mono_right (Icc_subset_Icc ht0.le (htm (Nat.zero_le 1)))) (hrow 0 n₁)
    | succ m ih =>
      rw [← Icc_union_Icc_eq_Icc unitInterval.nonneg' (htm m.le_succ), prod_union]
      exact hunion (hcl _ _ _ _) (hcl _ _ _ _) (hinter _ _ _ _ _ _ _ _) ih (hrow m n₁)
  obtain ⟨N', hN', hle⟩ := hcol n₁
  rw [hn₁ n₁ le_rfl, show (Icc (0 : I) 1 ×ˢ Icc (0 : I) 1) = univ from
    eq_univ_of_forall fun p => ⟨⟨p.1.2.1, p.1.2.2⟩, p.2.2.1, p.2.2.2⟩, preimage_univ,
    image_univ] at hN'
  exact ⟨N', hN', hle⟩

/-- **Two embedded discs.**  If the points of two embedded discs with connected intersection have
arbitrarily small neighbourhoods with contractible preimages, the cochains that are closed over a
neighbourhood of both discs are exact over a smaller one. -/
theorem exists_cocyclesOn_le_range_union_range (hπ : Continuous π)
    (j k : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)) (hj : Function.Injective j)
    (hk : Function.Injective k) (hjk : IsPreconnected (range j ∩ range k))
    (hloc : ∀ x ∈ range j ∪ range k, ∀ U, IsOpen U → x ∈ U →
      ∃ B ⊆ U, IsOpen B ∧ x ∈ B ∧ ContractibleSpace (π ⁻¹' B))
    {N : Set M} (hN : N ∈ 𝓝ˢ (range j ∪ range k)) :
    ∃ N' ∈ 𝓝ˢ (range j ∪ range k), cocyclesOn (π ⁻¹' N) 1 ≤ coboundariesOn (π ⁻¹' N') 1 := by
  have := isCompact_iff_compactSpace.1
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  refine exists_cocyclesOn_le_union hπ (isCompact_range j.continuous)
    (isCompact_range k.continuous) hjk hN (fun x hx U hU hxU => ?_)
    (exists_cocyclesOn_le_range hπ j hj (fun x hx => hloc x (Or.inl hx))
      (nhdsSet_mono subset_union_left hN))
    (exists_cocyclesOn_le_range hπ k hk (fun x hx => hloc x (Or.inr hx))
      (nhdsSet_mono subset_union_right hN))
  obtain ⟨B, hBU, hB, hxB, hBc⟩ := hloc x (Or.inl hx.1) U hU hxU
  exact ⟨B, hBU, hB, hxB, isPathConnected_iff_pathConnectedSpace.2 inferInstance⟩

end AlgebraicTopology
