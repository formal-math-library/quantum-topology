/-
The two sides of a torus that separates the two boundary tori of a piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SideWinding
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.TorusFamily

/-!
# The sides of a separating torus

A bounded inner torus of a piece in space with two boundary tori that separates them cuts the
piece into two bounded toral pieces, each the closure of one side, with frontier the torus and the
boundary torus on its side.

## Main results

* `LowDimensionalTopology.Tower.exists_torus_sides`.
-/

open Set Topology TopManifold Diagram
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **A separating torus has two sides**, bounded toral pieces that meet in it. -/
theorem exists_torus_sides {v s : ℕ} {P T A B : Set E3} (hP : IsPolyhedronWith v P)
    (hconn : IsConnected P) (hman : IsTopologicalManifold 3 P)
    (hirr : Manifold3.IsIrreducible P)
    (htor : ∀ z ∈ frontier P, Nonempty (connectedComponentIn (frontier P) z ≃ₜ Circle × Circle))
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAB : frontier P = A ∪ B)
    (hTP : T ⊆ interior P) (hT : IsPolyhedronWith s T)
    (hTi : IsInnerTorus (Subtype.val ⁻¹' T : Set P)) {a b : P} (ha : (a : E3) ∈ A)
    (hb : (b : E3) ∈ B)
    (hsep : connectedComponentIn (Subtype.val ⁻¹' T : Set P)ᶜ a ≠
      connectedComponentIn (Subtype.val ⁻¹' T : Set P)ᶜ b) :
    ∃ C W : Set E3, C ∪ W = P ∧ C ∩ W = T ∧ frontier C = A ∪ T ∧ frontier W = B ∪ T ∧
      ∀ S, S = C ∨ S = W →
        IsPolyhedronWith ((128 * (v + s) + 2) ^ 12) S ∧ IsConnected S ∧
          IsTopologicalManifold 3 S ∧ Manifold3.IsIrreducible S ∧
          (∀ z ∈ frontier S,
            Nonempty (connectedComponentIn (frontier S) z ≃ₜ Circle × Circle)) ∧
          IsToralPiece S := by
  classical
  have hc : IsCompact P := hP.isCompact
  obtain ⟨⟨d, hd, -, hdT⟩, hinj⟩ := id hTi
  set F : Set P := Subtype.val ⁻¹' T with hF
  have hfam : IsTorusFamily ({F} : Set (Set P)) := by
    refine ⟨finite_singleton _, pairwiseDisjoint_singleton _ _, ?_⟩
    rintro _ rfl
    rw [← hdT] at hinj ⊢
    exact torus_of_band hman hd hinj
  have hU : ⋃₀ ({F} : Set (Set P)) = F := sUnion_singleton F
  obtain ⟨c, hce, hcF, hcP⟩ := hfam.exists_band hc hman (mem_singleton F)
  have hcT : range (fun k => c (k, 0)) = T := hcF.trans (by
    rw [hF, Subtype.image_preimage_coe, inter_eq_right.2 (hTP.trans interior_subset)])
  have := hman.locallyPathConnectedSpace
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hconn
  have hFc : IsClosed F := hU ▸ hfam.isClosed_sUnion hc
  -- the halves of the band
  let half : ℝ → Set P := fun e => Subtype.val ⁻¹' (c '' {q | 0 < e * q.2})
  have hhalf : ∀ e : ℝ, e = 1 ∨ e = -1 → IsPreconnected (half e) ∧ half e ⊆ Fᶜ := by
    intro e he
    have hconv : IsPreconnected {q : (Circle × Circle) × ℝ | 0 < e * q.2} := by
      have : {q : (Circle × Circle) × ℝ | 0 < e * q.2} = univ ×ˢ {r | 0 < e * r} := by
        ext q
        simp
      rw [this]
      refine isPreconnected_univ.prod ?_
      rcases he with rfl | rfl
      · convert (ordConnected_Ioi (a := (0 : ℝ))).isPreconnected using 1
        ext; simp
      · convert (ordConnected_Iio (a := (0 : ℝ))).isPreconnected using 1
        ext; simp
    refine ⟨?_, ?_⟩
    · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 ((image_subset_range _ _).trans
        (hcP.trans interior_subset))]
      exact hconv.image _ hce.continuous.continuousOn
    · rintro z ⟨q, hq, hqz⟩ hz
      obtain ⟨k, hk⟩ := hcT.superset hz
      have := hce.injective (hqz.trans hk.symm)
      subst this
      simp at hq
  have hnear : ∀ z ∈ Fᶜ, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ half e ⊆ connectedComponentIn Fᶜ z := by
    intro z hz
    set O := connectedComponentIn Fᶜ z
    have hO : IsOpen O := hFc.isOpen_compl.connectedComponentIn
    obtain ⟨t, ht, htF⟩ : ∃ t ∈ closure O, t ∈ F := by
      by_contra hno
      push Not at hno
      have hcl : IsClosed O := isClosed_of_closure_subset fun t ht =>
        (connectedComponentIn_eq_of_mem_closure hz ht (hno t ht)).subset
          (mem_connectedComponentIn (hno t ht))
      have huniv := IsClopen.eq_univ ⟨hcl, hO⟩ ⟨z, mem_connectedComponentIn hz⟩
      have hab : ∀ w : P, connectedComponentIn Fᶜ w = O := fun w =>
        (connectedComponentIn_eq (huniv.symm ▸ mem_univ w : w ∈ O)).symm
      exact hsep ((hab a).trans (hab b).symm)
    obtain ⟨k, hk⟩ := hcT.superset htF
    obtain ⟨w, ⟨q, hqw⟩, hwO⟩ := mem_closure_iff.1 ht (Subtype.val ⁻¹' range c)
      (hce.isOpen_range.preimage continuous_subtype_val) ⟨(k, 0), hk⟩
    have hq : q.2 ≠ 0 := fun h => connectedComponentIn_subset _ _ hwO
      (show (w : E3) ∈ T from hqw ▸ hcT ▸ ⟨q.1, by rw [← h]⟩)
    rcases lt_or_gt_of_ne hq with h | h
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hw : w ∈ half (-1) := ⟨q, by simpa using h, hqw⟩
      exact ((hhalf _ (Or.inr rfl)).1.subset_connectedComponentIn hw
        (hhalf _ (Or.inr rfl)).2).trans_eq (connectedComponentIn_eq hwO).symm
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hw : w ∈ half 1 := ⟨q, by simpa using h, hqw⟩
      exact ((hhalf _ (Or.inl rfl)).1.subset_connectedComponentIn hw
        (hhalf _ (Or.inl rfl)).2).trans_eq (connectedComponentIn_eq hwO).symm
  have hne : ∀ e : ℝ, e = 1 ∨ e = -1 → (half e).Nonempty := fun e he =>
    ⟨⟨c ((1, 1), e), interior_subset (hcP ⟨_, rfl⟩)⟩, ((1, 1), e),
      by rcases he with rfl | rfl <;> simp, rfl⟩
  have hmem : ∀ {z : P}, ((z : E3) ∈ A ∨ (z : E3) ∈ B) → z ∈ Fᶜ := fun {z} hz hzT =>
    (hAB ▸ hz : (z : E3) ∈ frontier P).2 (hTP hzT)
  have haF := hmem (Or.inl ha : (a : E3) ∈ A ∨ (a : E3) ∈ B)
  have hbF := hmem (Or.inr hb : (b : E3) ∈ A ∨ (b : E3) ∈ B)
  -- the two components
  have key : ∀ {e e' : ℝ}, (e = 1 ∨ e = -1) → half e ⊆ connectedComponentIn Fᶜ a →
      half e' ⊆ connectedComponentIn Fᶜ b → e ≠ e' := fun {e e'} he h h' hee => by
    obtain ⟨w, hw⟩ := hne e he
    exact hsep ((connectedComponentIn_eq (h hw)).trans
      (connectedComponentIn_eq (h' (hee ▸ hw))).symm)
  have htwo : ∀ z ∈ Fᶜ, connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ a ∨
      connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ b := by
    intro z hz
    obtain ⟨ea, hea, hsa⟩ := hnear a haF
    obtain ⟨eb, heb, hsb⟩ := hnear b hbF
    obtain ⟨ez, hez, hsz⟩ := hnear z hz
    obtain ⟨w, hw⟩ := hne ez hez
    have hne' := key hea hsa hsb
    have : ez = ea ∨ ez = eb := by
      rcases hea with rfl | rfl <;> rcases heb with rfl | rfl <;>
        rcases hez with rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne'
    rcases this with rfl | rfl
    · exact Or.inl
        ((connectedComponentIn_eq (hsz hw)).trans (connectedComponentIn_eq (hsa hw)).symm)
    · exact Or.inr
        ((connectedComponentIn_eq (hsz hw)).trans (connectedComponentIn_eq (hsb hw)).symm)
  -- one closed side
  have side : ∀ (a' : P) (A' : Set E3), IsPreconnected A' → (a' : E3) ∈ A' → A' ⊆ frontier P →
      let S := closure (Subtype.val '' connectedComponentIn Fᶜ a')
      T ⊆ S ∧ A' ⊆ S ∧ (∀ z ∈ A', ∀ hz : z ∈ P, ⟨z, hz⟩ ∈ connectedComponentIn Fᶜ a') ∧
        (∀ z : P, (z : E3) ∈ S → z ∈ connectedComponentIn Fᶜ a' ∨ z ∈ F) ∧ S ⊆ P ∧
        Disjoint (interior S) (A' ∪ T) ∧
        (∀ z : P, z ∈ connectedComponentIn Fᶜ a' → (z : E3) ∈ interior P →
          (z : E3) ∈ interior S) ∧
        IsPolyhedronWith ((128 * (v + s) + 2) ^ 12) S ∧ IsConnected S ∧
          IsTopologicalManifold 3 S ∧ Manifold3.IsIrreducible S ∧
          (∀ z ∈ frontier S,
            Nonempty (connectedComponentIn (frontier S) z ≃ₜ Circle × Circle)) ∧
          IsToralPiece S := by
    intro a' A' hA' ha' hA'P S
    have hAF : ∀ z ∈ A', z ∉ T := fun z hz hzT => (hA'P hz).2 (hTP hzT)
    have ha'F : a' ∈ Fᶜ := hAF _ ha'
    set O := connectedComponentIn Fᶜ a'
    have hO : IsOpen O := hFc.isOpen_compl.connectedComponentIn
    have hSP : S ⊆ P := closure_minimal (Subtype.coe_image_subset _ _) hc.isClosed
    have hA'O : ∀ z ∈ A', ∀ hz : z ∈ P, (⟨z, hz⟩ : P) ∈ O := fun z hz hzP => by
      refine (IsInducing.subtypeVal.isPreconnected_image.1 (?_ : IsPreconnected
        (Subtype.val '' (Subtype.val ⁻¹' A' : Set P)))).subset_connectedComponentIn
          (ha' : a' ∈ Subtype.val ⁻¹' A') (fun w hw => hAF _ hw) hz
      rwa [Subtype.image_preimage_coe, inter_eq_right.2
        (fun w hw => hc.isClosed.frontier_subset (hA'P hw))]
    have hTS : T ⊆ S := by
      intro t ht
      obtain ⟨k, rfl⟩ := hcT.superset ht
      obtain ⟨e, he, hsub⟩ := hnear a' ha'F
      have hlim : Filter.Tendsto (fun r : ℝ => c (k, e * r)) (𝓝[>] 0) (𝓝 (c (k, 0))) := by
        have : Continuous fun r : ℝ => c (k, e * r) := hce.continuous.comp (by fun_prop)
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim (Filter.Eventually.mono self_mem_nhdsWithin fun r hr => ?_)
      refine ⟨⟨_, interior_subset (hcP ⟨_, rfl⟩)⟩, hsub ⟨(k, e * r), ?_, rfl⟩, rfl⟩
      show 0 < e * (e * r)
      rcases he with rfl | rfl <;> simpa using hr
    have hmemS : ∀ z : P, (z : E3) ∈ S → z ∈ O ∨ z ∈ F := fun z hz => by
      refine or_iff_not_imp_right.2 fun hzF => ?_
      have hzc : z ∈ closure O := by rwa [closure_subtype]
      exact (connectedComponentIn_eq_of_mem_closure ha'F hzc hzF).subset
        (mem_connectedComponentIn hzF)
    have hA'S : A' ⊆ S := fun z hz =>
      subset_closure ⟨_, hA'O z hz (hc.isClosed.frontier_subset (hA'P hz)), rfl⟩
    have hdis : Disjoint (interior S) (A' ∪ T) := by
      refine disjoint_union_right.2 ⟨disjoint_left.2 fun z hz hzA =>
        (hA'P hzA).2 (interior_mono hSP hz), ?_⟩
      rw [← hcT]
      refine disjoint_interior_closure_middle hce
        (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
        fun k => ?_
      rintro ⟨w, hw, hwk⟩
      exact connectedComponentIn_subset _ _ hw
        (show (w : E3) ∈ T from hwk ▸ hcT.subset (mem_range_self k))
    have hint : ∀ z : P, z ∈ O → (z : E3) ∈ interior P → (z : E3) ∈ interior S := by
      intro z hz hzi
      obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 hO
      exact interior_maximal (fun y hy => subset_closure (s := Subtype.val '' O)
        ⟨⟨y, interior_subset hy.2⟩,
        hUO.subset hy.1, rfl⟩) (hU.inter isOpen_interior) ⟨hUO.superset hz, hzi⟩
    obtain ⟨-, hSconn, hSirr, hSman, hStor, hStoral⟩ :=
      piece_closure_component hc hconn hman hirr htor hfam.1 hfam.2.1 hfam.2.2
        (x := a') (by rwa [hU]) (P := S) (by rw [hU])
    obtain ⟨n, Q, -, hQ, hQS⟩ := exists_closures_components_diff hP hT
    obtain ⟨i, hi⟩ := hQS a' ⟨a'.2, ha'F⟩
    have hcomp : Subtype.val '' O = connectedComponentIn (P \ T) (a' : E3) := by
      refine ((isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨a', mem_connectedComponentIn ha'F, rfl⟩ ?_).antisymm fun z hz => ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨w.2, connectedComponentIn_subset _ _ hw⟩
      · have hsub : connectedComponentIn (P \ T) (a' : E3) ⊆ P :=
          (connectedComponentIn_subset _ _).trans sdiff_subset
        refine ⟨⟨z, hsub hz⟩, (IsInducing.subtypeVal.isPreconnected_image.1 (?_ : IsPreconnected
          (Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn (P \ T) (a' : E3) : Set P)))
          ).subset_connectedComponentIn
            (mem_connectedComponentIn ⟨a'.2, ha'F⟩ :
              a' ∈ Subtype.val ⁻¹' connectedComponentIn (P \ T) (a' : E3))
            (fun w hw => (connectedComponentIn_subset _ _ hw).2) hz, rfl⟩
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
        exact isPreconnected_connectedComponentIn
    exact ⟨hTS, hA'S, hA'O, hmemS, hSP, hdis, hint,
      (show S = Q i by rw [hi, ← hcomp]) ▸ hQ i, hSconn, hSman, hSirr, hStor,
      hStoral ⟨F, rfl⟩⟩
  obtain ⟨hCT, hCA, hAO, hCm, hCP, hCd, hCi, hC⟩ :=
    side a A hA ha (hAB ▸ subset_union_left)
  obtain ⟨hWT, hWB, hBO, hWm, hWP, hWd, hWi, hW⟩ :=
    side b B hB hb (hAB ▸ subset_union_right)
  refine ⟨closure (Subtype.val '' connectedComponentIn Fᶜ a),
    closure (Subtype.val '' connectedComponentIn Fᶜ b), ?_, ?_, ?_, ?_, ?_⟩
  · refine (union_subset hCP hWP).antisymm fun z hz => ?_
    by_cases hzT : z ∈ T
    · exact Or.inl (hCT hzT)
    rcases htwo ⟨z, hz⟩ hzT with h | h
    · exact Or.inl (subset_closure ⟨_, h ▸ mem_connectedComponentIn (F := Fᶜ) hzT, rfl⟩)
    · exact Or.inr (subset_closure ⟨_, h ▸ mem_connectedComponentIn (F := Fᶜ) hzT, rfl⟩)
  · refine Subset.antisymm (fun z hz => ?_) (subset_inter hCT hWT)
    rcases hCm ⟨z, hCP hz.1⟩ hz.1 with h | h
    · rcases hWm ⟨z, hCP hz.1⟩ hz.2 with h' | h'
      · exact absurd ((connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm) hsep
      · exact h'
    · exact h
  · refine Subset.antisymm (fun z hz => ?_) fun z hz =>
      ⟨subset_closure (hz.elim (fun h => hCA h) fun h => hCT h), disjoint_right.1 hCd hz⟩
    have hzC : z ∈ _ := isClosed_closure.frontier_subset hz
    rcases hCm ⟨z, hCP hzC⟩ hzC with h | h
    · by_cases hzi : z ∈ interior P
      · exact absurd (hCi _ h hzi) hz.2
      · rcases (hAB ▸ ⟨subset_closure (hCP hzC), hzi⟩ : z ∈ A ∪ B) with h' | h'
        · exact Or.inl h'
        · exact absurd ((connectedComponentIn_eq h).trans
            (connectedComponentIn_eq (hBO z h' (hCP hzC))).symm) hsep
    · exact Or.inr h
  · refine Subset.antisymm (fun z hz => ?_) fun z hz =>
      ⟨subset_closure (hz.elim (fun h => hWB h) fun h => hWT h), disjoint_right.1 hWd hz⟩
    have hzC : z ∈ _ := isClosed_closure.frontier_subset hz
    rcases hWm ⟨z, hWP hzC⟩ hzC with h | h
    · by_cases hzi : z ∈ interior P
      · exact absurd (hWi _ h hzi) hz.2
      · rcases (hAB ▸ ⟨subset_closure (hWP hzC), hzi⟩ : z ∈ A ∪ B) with h' | h'
        · exact absurd ((connectedComponentIn_eq (hAO z h' (hWP hzC))).trans
            (connectedComponentIn_eq h).symm) hsep
        · exact Or.inl h'
    · exact Or.inr h
  · rintro S (rfl | rfl)
    exacts [hC, hW]

end LowDimensionalTopology.Tower
