/-
The vertex-and-edge factor is unchanged by subdivision.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Nodes

/-!
# Subdivision invariance

Dual families at the edges of a complex give dual families at the pieces.  A new vertex pairs
neighbouring members, so only choices that are constant along every edge count, and for these the
vertices have their old values: the vertex-and-edge factor of a refinement with inherited
orientation and colours is that of the complex, for any frames.

## Main results

* `Geometry.SimplicialComplex.IsSurfaceRefinement.colour_eq_of_sameCorner`
* `Geometry.SimplicialComplex.vertexEdgeFactor_subdivision`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set Canon

noncomputable section

namespace Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T' T : SimplicialComplex ℝ E}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- Moving to equal legs keeps the pairing of opposite germs. -/
theorem multiplicityPairing_recast {x y z x' y' z' : ι × Bool} (hx : x' = x) (hy : y' = y)
    (hz : z' = z) (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V (recast V f : multiplicitySpace V x' y' z') (recast V g) =
      multiplicityPairing k θ V f g := by
  subst hx hy hz
  rw [recast_self, recast_self]

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  [Linear k C] in
/-- Moving to equal legs is onto. -/
theorem surjective_recast {x y z x' y' z' : ι × Bool} (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    Function.Surjective (recast V : multiplicitySpace V x y z → multiplicitySpace V x' y' z') := by
  subst hx hy hz
  exact fun f => ⟨f, recast_self V f⟩

/-- Inherited colours are constant on corners. -/
theorem IsSurfaceRefinement.colour_eq_of_sameCorner
    (h : IsSurfaceRefinement T' T) {col col' : Finset E → ι}
    (hcolour : ∀ t' ∈ T'.faces, t'.card = 3 → ∀ t ∈ T.faces,
      (t' : Set E) ⊆ convexHull ℝ (t : Set E) → col' t' = col t)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (w : E) (r r' : Finset E)
    (hr : T'.SameCorner w r r') : col' r = col' r' := by
  induction hr with
  | refl => rfl
  | @tail r₁ r₂ _ hst ih =>
    refine ih.trans ?_
    obtain ⟨h₁, h₂, c₁, c₂, z, hz, hwz, hns⟩ := hst
    obtain ⟨t₁, ⟨ht₁, s₁⟩, -⟩ := h.existsUnique_triangle h₁ c₁
    obtain ⟨t₂, ⟨ht₂, s₂⟩, -⟩ := h.existsUnique_triangle h₂ c₂
    rw [hcolour _ h₁ c₁ _ ht₁ s₁, hcolour _ h₂ c₂ _ ht₂ s₂]
    rcases eq_or_ne t₁ t₂ with rfl | hne
    · rfl
    have k₁ := h.card_triangle h₁ c₁ ht₁ s₁
    have k₂ := h.card_triangle h₂ c₂ ht₂ s₂
    have he : ({w, z} : Finset E) ∈ T'.faces :=
      T'.down_closed h₁ (hz ▸ Finset.inter_subset_left) (Finset.insert_nonempty _ _)
    obtain ⟨s, hs, hc, hiff⟩ := h.exists_carrier he
    rw [Finset.card_pair hwz] at hc
    have sub : ∀ {r t : Finset E}, ({w, z} : Finset E) ⊆ r → t ∈ T.faces →
        (r : Set E) ⊆ convexHull ℝ (t : Set E) → s ⊆ t := fun hwr ht hrt =>
      (hiff _ ht).1 ((Finset.coe_subset.2 hwr).trans hrt)
    have e₁ := sub (hz ▸ Finset.inter_subset_left) ht₁ s₁
    have e₂ := sub (hz ▸ Finset.inter_subset_right) ht₂ s₂
    have hs2 : s.card = 2 := by
      by_contra hne2
      have := h.card_le s hs
      exact hne ((Finset.eq_of_subset_of_card_le e₁ (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le e₂ (by omega)))
    have hint : t₁ ∩ t₂ = s := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter e₁ e₂) ?_).symm
      by_contra hlt
      refine hne ?_
      have i₁ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := t₁) (s₂ := t₂))
        (by omega)
      have i₂ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := t₁) (s₂ := t₂))
        (by omega)
      exact i₁.symm.trans i₂
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hs2
    refine hcol u _ _ (.single ⟨ht₁, ht₂, k₁, k₂, v, hint, huv, fun hsing => hns ?_⟩)
    have hm := (hiff _ hs).2 subset_rfl
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff] at hm
    exact h.isSingularEdge_iff.2 ⟨hwz, he, u, v, hsing, hm.1, hm.2⟩

variable (hθ : IsRibbon θ) (hr2 : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
  (hr0 : ∀ i, r i ≠ 0) (h : IsSurfaceRefinement T' T) {ε : T.RegionOrientation}
  {ε' : T'.RegionOrientation} (hε : IsInducedOrientation ε ε') {col col' : Finset E → ι}
  (hcolour : ∀ t' ∈ T'.faces, t'.card = 3 → ∀ t ∈ T.faces,
    (t' : Set E) ⊆ convexHull ℝ (t : Set E) → col' t' = col t)

include hθ hr2 hr0 h hε hcolour

/-- **The vertex-and-edge factor is unchanged by subdivision**, for any frames. -/
theorem vertexEdgeFactor_subdivision
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (F : T.GermFrame)
    (F' : T'.GermFrame) :
    vertexEdgeFactor k θ V r ε' F' col' = vertexEdgeFactor k θ V r ε F col := by
  classical
  have hval' := h.branches_ncard hval
  rw [vertexEdgeFactor_eq_of_frames hθ hr2 hr0 h.finite' hval'
    (h.colour_eq_of_sameCorner hcolour hcol) (h.subdividedFrame F) F']
  have := finite_nodes h.finite
  have := finite_nodes h.finite'
  have := finite_firstEnds h.finite F
  have := finite_firstEnds h.finite' (h.subdividedFrame F)
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (Nodes T')
  let _ := Fintype.ofFinite (FirstEnds F)
  let _ := Fintype.ofFinite (FirstEnds (h.subdividedFrame F))
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  choose b' hb hdual using fun e : FirstEnds F =>
    exists_dual_multiplicityPairing V k θ
      (Module.Free.chooseBasis k (firstSpace V ε F col e))
  let b := fun e : FirstEnds F => Module.Free.chooseBasis k (firstSpace V ε F col e)
  let π := h.pieceEdge F
  have legs := fun e i => h.germLeg_pieceEdge F hε hcolour e i
  have hdual' : ∀ e : FirstEnds (h.subdividedFrame F),
      IsDualPair (edgeForm k θ V ε' (h.subdividedFrame F) col' e)
        (fun i => recast V (b (π e) i)) fun i => recast V (b' (π e) i) := fun e => by
    refine isDualPair_of_surjective (hb (π e)) (isLinearMap_recast V).mk'
      (isLinearMap_recast V).mk' (surjective_recast (legs e 0) (legs e 1) (legs e 2))
      (surjective_recast (congrArg negLeg (legs e 2)) (congrArg negLeg (legs e 1))
        (congrArg negLeg (legs e 0))) fun f g => ?_
    simp only [edgeForm, ← multiplicityPairing_eq_pairForm, IsLinearMap.mk'_apply]
    exact multiplicityPairing_recast (legs e 0) (legs e 1) (legs e 2) f g
  rw [vertexEdgeFactor_eq_sum hval' (fun e i => recast V (b (π e) i))
      (fun e i => recast V (b' (π e) i)) hdual',
    vertexEdgeFactor_eq_sum hval (fun e => b e) b' fun e => hb e]
  -- the vertices of `T` among those of `T'`
  have hex : ∀ n : Nodes T, ∃ n' : Nodes T', nodePoint n' = nodePoint n := fun n => by
    obtain ⟨n', hn', -⟩ := h.exists_node_vertex F hε hcolour (k := k) (V := V) (r := r) (θ := θ)
      (fun _ => 0) (fun _ => 0) n
    exact ⟨n', hn'⟩
  choose up hup using hex
  -- a vertex that is not one of them
  have hinner : ∀ (p : ∀ e, Module.Free.ChooseBasisIndex k (firstSpace V ε F col (π e)))
      (e : FirstEnds (h.subdividedFrame F)), ({e.1.1} : Finset E) ∉ T.faces →
      ∃ (n : Nodes T') (e₀ : FirstEnds (h.subdividedFrame F)), nodePoint n = e.1.1 ∧
        e₀.1.2 = e.1.1 ∧ π e₀ = π e ∧
          nodeValue k θ V ε' (h.subdividedFrame F) col'
              (germVectorOf k V r ε' (h.subdividedFrame F) col'
                (fun e => recast V (b (π e) (p e))) fun e => recast V (b' (π e) (p e))) n =
            if (⟨π e, p e⟩ : Σ d, Module.Free.ChooseBasisIndex k (firstSpace V ε F col d)) =
              ⟨π e₀, p e₀⟩ then 1 else 0 := by
    intro p e he
    obtain ⟨n, e₀, h₁, h₂, hd, hv⟩ := h.exists_node_inner F hε hcolour (k := k) (r := r) (θ := θ)
      (fun e => b (π e) (p e)) (fun e => b' (π e) (p e)) e he
    refine ⟨n, e₀, h₁, h₂, hd, hv.trans ?_⟩
    have key : ∀ {d₀ d : FirstEnds F} (hd : d₀ = d) i j,
        multiplicityPairing k θ V (b d i) (hd ▸ b' d₀ j) =
          if (⟨d, i⟩ : Σ d, Module.Free.ChooseBasisIndex k (firstSpace V ε F col d)) = ⟨d₀, j⟩
            then 1 else 0 := by
      rintro d₀ _ rfl i j
      rw [(hdual d₀ j (b' d₀ j)).2 rfl i]
      simp
    exact key hd (p e) (p e₀)
  refine (Fintype.sum_of_injective (fun s e => s (π e)) (fun s s' e => funext fun d => ?_) _ _
    (fun p hp => ?_) fun s => ?_).symm
  · obtain ⟨e₁, rfl⟩ := h.pieceEdge_surjective F d
    exact congrFun e e₁
  · -- a choice that is not constant along some edge
    by_contra hne
    refine hp ?_
    let q := fun e : FirstEnds (h.subdividedFrame F) =>
      (⟨π e, p e⟩ : Σ d, Module.Free.ChooseBasisIndex k (firstSpace V ε F col d))
    have start : ∀ e, ∃ e₁, π e₁ = π e ∧ e₁.1.1 = (π e).1.1 ∧ q e = q e₁ := by
      by_contra! hcon
      obtain ⟨e, he, hmin⟩ := (Set.toFinite {e | ∀ e₁, π e₁ = π e → e₁.1.1 = (π e).1.1 →
        q e ≠ q e₁}).exists_minimalFor (fun e => bary T (π e).1.2 e.1.1) _ hcon
      have hp' : IsPiece T' T e.1.1 e.1.2 (π e).1.1 (π e).1.2 := h.isPiece_pieceEdge F e
      have hnotT : ({e.1.1} : Finset E) ∉ T.faces := by
        intro hmem
        rcases eq_or_eq_of_singleton_mem hmem hp'.edge_mem hp'.left_mem with hu | hv
        · exact he e rfl hu rfl
        · obtain ⟨hu0, -, h₁, -⟩ := bary_edge hp'.edge_mem hp'.ends_ne hp'.right_mem
          have hlt := hp'.lt
          rw [hv, bary_self (hv ▸ hmem)] at hlt
          linarith
      obtain ⟨n, e₀, -, h₂, hd, hv⟩ := hinner p e hnotT
      have hqe : q e = q e₀ := by
        by_contra hq
        refine hne (Finset.prod_eq_zero (Finset.mem_univ n) ?_)
        rw [hv, if_neg hq]
      have hlt : bary T (π e₀).1.2 e₀.1.1 < bary T (π e).1.2 e.1.1 := by
        rw [← h₂, ← hd]
        exact (h.isPiece_pieceEdge F e₀).lt
      refine hlt.not_ge (hmin (fun e₁ he₁ hs hq => ?_) hlt.le)
      exact he e₁ (he₁.trans hd) (hs.trans (congrArg (fun d => d.1.1) hd)) (hqe.trans hq)
    have const : ∀ d, ∃ c, ∀ e, π e = d → q e = ⟨d, c⟩ := by
      intro d
      obtain ⟨e', he'⟩ := h.pieceEdge_surjective F d
      subst he'
      refine ⟨p e', fun e he => ?_⟩
      obtain ⟨e₁, hd₁, hs₁, hq₁⟩ := start e
      obtain ⟨e₂, hd₂, hs₂, hq₂⟩ := start e'
      have : e₁ = e₂ := by
        have p₁ : IsPiece T' T e₁.1.1 e₁.1.2 (π e₁).1.1 (π e₁).1.2 := h.isPiece_pieceEdge F e₁
        have p₂ : IsPiece T' T e₂.1.1 e₂.1.2 (π e₂).1.1 (π e₂).1.2 := h.isPiece_pieceEdge F e₂
        rw [hd₁, he, hs₁, he] at p₁
        rw [hd₂, hs₂] at p₂
        refine Subtype.ext (Prod.ext ?_ ((h.eq_nextPoint p₁).trans (h.eq_nextPoint p₂).symm))
        rw [hs₁, he, hs₂]
      exact hq₁.trans (this ▸ hq₂.symm)
    choose s hs using const
    exact ⟨s, funext fun e => (eq_of_heq (Sigma.mk.inj (hs (π e) e rfl)).2).symm⟩
  · -- a constant choice
    refine Fintype.prod_of_injective up (fun n n' e => nodePoint_injective
      (by rw [← hup n, ← hup n', e])) _ _ (fun n' hn' => ?_) fun n => ?_
    · have hne : (T'.branches (nodePoint n')).Nonempty := by
        rcases n' with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
          exact Set.nonempty_of_ncard_ne_zero (show (T'.branches w).ncard ≠ 0 by omega)
      have hnotT : ({nodePoint n'} : Finset E) ∉ T.faces := by
        intro hmem
        obtain ⟨n, hn⟩ : ∃ n : Nodes T, nodePoint n = nodePoint n' := by
          rcases n' with ⟨w, hw⟩ | ⟨w, hw⟩
          · exact ⟨.inl ⟨w, (h.ncard_branches_vertex hmem).symm.trans hw⟩, rfl⟩
          · exact ⟨.inr ⟨w, (h.ncard_branches_vertex hmem).symm.trans hw⟩, rfl⟩
        exact hn' ⟨n, nodePoint_injective ((hup n).trans hn)⟩
      obtain ⟨u, v, huv, hF, -, -, hp₁, -, -, -⟩ := h.pieceNumbering_inner F hne hnotT
      have hF₁ : (h.subdividedFrame F).isFirst (nodePoint n')
          (nextPoint T' T u v (nodePoint n')) := by
        show F.isFirst _ _
        rw [hp₁.carrierEnds_eq]
        exact hF
      obtain ⟨n, e₀, hn, -, hd, hv⟩ := hinner (fun e => s (π e))
        ⟨(_, _), h.isSingularEdge_iff_piece.2 ⟨u, v, huv, hp₁⟩, hF₁⟩ hnotT
      rw [← nodePoint_injective hn, hv, if_pos]
      exact congrArg (fun d => (⟨d, s d⟩ :
        Σ d, Module.Free.ChooseBasisIndex k (firstSpace V ε F col d))) hd.symm
    · obtain ⟨n', hn', hv⟩ := h.exists_node_vertex F hε hcolour (k := k) (r := r) (θ := θ)
        (fun d => b d (s d)) (fun d => b' d (s d)) n
      rw [← hv, nodePoint_injective (hn'.trans (hup n).symm)]

end Geometry.SimplicialComplex

end
