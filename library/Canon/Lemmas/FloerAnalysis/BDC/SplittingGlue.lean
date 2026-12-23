/-
Homomorphisms of the groups of the two pieces of a Heegaard splitting glue.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.HandlebodyFrontierPush

/-!
# The theorem of van Kampen for a Heegaard splitting

A neighbourhood of each closed piece of a Heegaard splitting deforms into the piece, staying in
the other piece where it starts in it.  The component of the surface in the intersection of the
two neighbourhoods, added to either open piece, gives two open path-connected sets with
path-connected intersection.  So two homomorphisms of the fundamental groups of the pieces which
agree on the group of the surface come from a homomorphism of the group of the space.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Corollary 1.2, where the first homology is read off a Heegaard diagram.

## Main results

* `FloerAnalysis.BDC.exists_monoidHom_of_agree`.
-/

noncomputable section

open Set Topology Manifold3 FundamentalGroup
open scoped unitInterval

namespace FloerAnalysis.BDC

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- A neighbourhood of the first piece deforms into it relative to it, and points of the second
piece move inside the second piece. -/
theorem exists_deformation_fst (h : IsHeegaardSplitting g H₁ H₂) :
    ∃ (U : Set M) (D : C(I × U, M)), IsOpen U ∧ H₁ ⊆ U ∧ (∀ x : U, D (0, x) = x) ∧
      (∀ x : U, D (1, x) ∈ H₁) ∧ (∀ (t : I) (x : U), (x : M) ∈ H₁ → D (t, x) = x) ∧
      ∀ (t : I) (x : U), (x : M) ∈ H₂ → D (t, x) ∈ H₂ := by
  classical
  obtain ⟨e, he⟩ := h.exists_homeomorph_snd
  obtain ⟨N, G, hN, hfN, hG, hG0, hGfix, hGmem, hG1⟩ := exists_push_frontier_handlebody g
  let C : Set M := Subtype.val '' (e ⁻¹' {p : ↥(handlebody g) | (p : ℂ × ℝ) ∉ N})
  have hC : IsClosed C := h.isClosed_snd.isClosedEmbedding_subtypeVal.isClosedMap _
    (((hN.preimage continuous_subtype_val).isClosed_compl).preimage e.continuous)
  have hsub : H₁ ⊆ Cᶜ := fun x hx hxC => by
    obtain ⟨y, hy, rfl⟩ := hxC
    exact hy (hfN ((he y).1 hx))
  have hN' : ∀ x : ↥H₂, (x : M) ∈ Cᶜ → (e x : ℂ × ℝ) ∈ N := fun x hx => by
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  let T : Set (I × ↥Cᶜ) := {z | (z.2 : M) ∈ H₂}
  let K : T → ↥H₂ := fun z => e.symm ⟨G ((z.1.1 : ℝ), (e ⟨z.1.2, z.2⟩ : ℂ × ℝ)),
    hGmem _ z.1.1.2 _ ⟨(e _).2, hN' _ z.1.2.2⟩⟩
  have hK : Continuous K :=
    e.symm.continuous.comp ((hG.comp (by fun_prop :
      Continuous fun z : T => ((z.1.1 : ℝ), (e ⟨z.1.2, z.2⟩ : ℂ × ℝ)))).subtype_mk _)
  let f : I × ↥Cᶜ → M := fun z => if hz : z ∈ T then (K ⟨z, hz⟩ : M) else z.2
  have hfix : ∀ z : I × ↥Cᶜ, (z.2 : M) ∈ H₁ → f z = z.2 := fun z hz => by
    by_cases h2 : z ∈ T
    · simp only [f, dif_pos h2, K, hGfix _ _ ((he ⟨z.2, h2⟩).1 hz), Subtype.coe_eta,
        e.symm_apply_apply]
    · exact dif_neg h2
  have hf : Continuous f := by
    have hc : Continuous fun z : I × ↥Cᶜ => (z.2 : M) := by fun_prop
    have hcov : (univ : Set (I × ↥Cᶜ)) = {z | (z.2 : M) ∈ H₁} ∪ T :=
      (eq_univ_of_forall fun z : I × ↥Cᶜ => h.union_eq_univ.symm.subset (mem_univ (z.2 : M))).symm
    rw [← continuousOn_univ, hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (h.isClosed_fst.preimage hc)
      (h.isClosed_snd.preimage hc)
    · exact hc.continuousOn.congr hfix
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp hK).congr fun z => ?_
      show (K z : M) = f z.1
      simp only [f, dif_pos z.2]
  refine ⟨Cᶜ, ⟨f, hf⟩, hC.isOpen_compl, hsub, fun x => ?_, fun x => ?_, fun t x hx => hfix _ hx,
    fun t x hx => ?_⟩
  · show f (0, x) = x
    by_cases hx : (0, x) ∈ T
    · simp [f, dif_pos hx, K, hG0]
    · exact dif_neg hx
  · show f (1, x) ∈ H₁
    by_cases hx : ((1 : I), x) ∈ T
    · simp only [f, dif_pos hx]
      rw [he, e.apply_symm_apply]
      simpa [K] using hG1 _ ⟨(e _).2, hN' ⟨x, hx⟩ x.2⟩
    · rw [show f (1, x) = x from dif_neg hx]
      exact (h.union_eq_univ.symm.subset (mem_univ (x : M))).resolve_right hx
  · show f (t, x) ∈ H₂
    simp only [f, dif_pos (show (t, x) ∈ T from hx)]
    exact (K ⟨(t, x), hx⟩).2

/-- Two induced maps in succession are the map induced by any map equal to the composite. -/
theorem mapOfEq_map {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (k : C(Y, Z)) (l : C(X, Z)) {x : X} {z : Z} (he : ∀ a, k (f a) = l a)
    (hl : l x = z) (c : FundamentalGroup X x) :
    mapOfEq k ((he x).trans hl) (FundamentalGroup.map f x c) = mapOfEq l hl c := by
  obtain rfl : k.comp f = l := ContinuousMap.ext he
  subst hl
  exact (mapOfEq_rfl_apply k _).trans
    ((FundamentalGroup.map_comp_apply k f x c).symm.trans (mapOfEq_rfl_apply _ _).symm)

/-- **Gluing along the Heegaard surface.**  Two homomorphisms of the fundamental groups of the
pieces which agree on the group of the surface come from one of the group of the space. -/
theorem exists_monoidHom_of_agree {A : Type*} [Group A] (h : IsHeegaardSplitting g H₁ H₂) {x₀ : M}
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (f₁ : FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩ →* A)
    (f₂ : FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩ →* A)
    (hf : f₁.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) ⟨x₀, hx₀⟩) =
      f₂.comp (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) ⟨x₀, hx₀⟩)) :
    ∃ F : FundamentalGroup M x₀ →* A,
      F.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀.1⟩) = f₁ ∧
        F.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀.2⟩) = f₂ := by
  classical
  choose Ψ hΨ using h.exists_chart
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    { atlas := range Ψ
      chartAt := Ψ
      mem_chart_source := hΨ
      chart_mem_atlas := fun x => mem_range_self x }
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨U₁, D₁, hU₁, hH₁, hD₁0, hD₁1, hD₁fix, hD₁2⟩ := exists_deformation_fst h
  obtain ⟨U₂, D₂, hU₂, hH₂, hD₂0, hD₂1, hD₂fix, hD₂2⟩ := exists_deformation_fst h.symm
  -- the surface, its component and the two open sets
  have hSW : H₁ ∩ H₂ ⊆ U₁ ∩ U₂ := fun x hx => ⟨hH₁ hx.1, hH₂ hx.2⟩
  set W := pathComponentIn (U₁ ∩ U₂) x₀
  have hWo : IsOpen W := (hU₁.inter hU₂).pathComponentIn x₀
  have hWs : W ⊆ U₁ ∩ U₂ := pathComponentIn_subset
  have hWc : IsPathConnected W := isPathConnected_pathComponentIn (hSW hx₀)
  have hS : IsPathConnected (H₁ ∩ H₂) := by
    obtain ⟨eS⟩ := h.nonempty_homeomorph_inter_standard
    have : PathConnectedSpace (Surface.standard g) :=
      isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
    exact isPathConnected_iff_pathConnectedSpace.2
      (eS.symm.surjective.pathConnectedSpace eS.symm.continuous)
  have hS' : H₁ ∩ H₂ ⊆ W := hS.subset_pathComponentIn hx₀ hSW
  have hP : ∀ {K : Set M}, K ≃ₜ handlebody g → IsPathConnected K := fun {K} e => by
    have : PathConnectedSpace ↥(handlebody g) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
    exact isPathConnected_iff_pathConnectedSpace.2
      (e.symm.surjective.pathConnectedSpace e.symm.continuous)
  have hcov : ∀ x, x ∈ H₁ ∨ x ∈ H₂ := fun x => h.union_eq_univ.symm.subset (mem_univ x)
  set U := H₂ᶜ ∪ W
  set V := H₁ᶜ ∪ W
  have hUU : U ⊆ U₁ := union_subset (fun x hx => hH₁ ((hcov x).resolve_right hx))
    fun x hx => (hWs hx).1
  have hVV : V ⊆ U₂ := union_subset (fun x hx => hH₂ ((hcov x).resolve_left hx))
    fun x hx => (hWs hx).2
  have hH₁U : H₁ ⊆ U := fun x hx => by
    by_cases h2 : x ∈ H₂
    exacts [Or.inr (hS' ⟨hx, h2⟩), Or.inl h2]
  have hH₂V : H₂ ⊆ V := fun x hx => by
    by_cases h1 : x ∈ H₁
    exacts [Or.inr (hS' ⟨h1, hx⟩), Or.inl h1]
  have hUV : U ∩ V = W := by
    rw [← inter_union_distrib_right, ← compl_union, union_comm H₂ H₁, h.union_eq_univ, compl_univ,
      empty_union]
  have hUc : IsPathConnected U := by
    have : U = H₁ ∪ W := Subset.antisymm
      (union_subset (fun x hx => Or.inl ((hcov x).resolve_right hx)) subset_union_right)
      (union_subset hH₁U subset_union_right)
    rw [this]
    exact (hP h.exists_homeomorph_fst.choose).union hWc ⟨x₀, hx₀.1, hS' hx₀⟩
  have hVc : IsPathConnected V := by
    have : V = H₂ ∪ W := Subset.antisymm
      (union_subset (fun x hx => Or.inl ((hcov x).resolve_left hx)) subset_union_right)
      (union_subset hH₂V subset_union_right)
    rw [this]
    exact (hP h.exists_homeomorph_snd.choose).union hWc ⟨x₀, hx₀.2, hS' hx₀⟩
  -- the retractions
  let r₁ : C(↥U, ↥H₁) := ⟨fun x => ⟨D₁ (1, ⟨x, hUU x.2⟩), hD₁1 _⟩, by fun_prop⟩
  let r₂ : C(↥V, ↥H₂) := ⟨fun x => ⟨D₂ (1, ⟨x, hVV x.2⟩), hD₂1 _⟩, by fun_prop⟩
  have hr₁ : r₁ ⟨x₀, hH₁U hx₀.1⟩ = ⟨x₀, hx₀.1⟩ := Subtype.ext (hD₁fix _ _ hx₀.1)
  have hr₂ : r₂ ⟨x₀, hH₂V hx₀.2⟩ = ⟨x₀, hx₀.2⟩ := Subtype.ext (hD₂fix _ _ hx₀.2)
  let w : ↥(U ∩ V) := ⟨x₀, hH₁U hx₀.1, hH₂V hx₀.2⟩
  have hm₁ : ∀ x : ↥(U ∩ V), (x : M) ∈ U₁ ∧ (x : M) ∈ U₂ := fun x => ⟨hUU x.2.1, hVV x.2.2⟩
  let j₁ : C(↥(U ∩ V), ↥U₁) := ⟨fun x => ⟨x, (hm₁ x).1⟩, by fun_prop⟩
  let j₂ : C(↥(U ∩ V), ↥U₂) := ⟨fun x => ⟨x, (hm₁ x).2⟩, by fun_prop⟩
  -- the projection of the intersection to the surface
  let P : C((I × I) × ↥(U ∩ V), M) :=
    { toFun := fun z => if (z.2 : M) ∈ H₁ then D₂ (z.1.2, j₂ z.2) else D₁ (z.1.1, j₁ z.2)
      continuous_toFun := by
        have hc : Continuous fun z : (I × I) × ↥(U ∩ V) => (z.2 : M) := by fun_prop
        refine continuous_if (fun z hz => ?_) (by fun_prop) (by fun_prop)
        have h1 : (z.2 : M) ∈ H₁ :=
          (h.isClosed_fst.preimage hc).closure_subset (frontier_subset_closure hz)
        have h2 : (z.2 : M) ∈ H₂ := by
          rw [← frontier_compl] at hz
          exact closure_minimal (fun y hy => (hcov (y.2 : M)).resolve_left hy)
            (h.isClosed_snd.preimage hc) (frontier_subset_closure hz)
        rw [hD₂fix _ _ h2, hD₁fix _ _ h1]
        rfl }
  have hP1 : ∀ u x, P ((1, u), x) ∈ H₁ := fun u x => by
    show (if (x : M) ∈ H₁ then D₂ (u, j₂ x) else D₁ (1, j₁ x)) ∈ H₁
    split_ifs with hx
    exacts [hD₂2 _ _ hx, hD₁1 _]
  have hP2 : ∀ u x, P ((u, 1), x) ∈ H₂ := fun u x => by
    show (if (x : M) ∈ H₁ then D₂ (1, j₂ x) else D₁ (u, j₁ x)) ∈ H₂
    split_ifs with hx
    exacts [hD₂1 _, hD₁2 _ _ ((hcov _).resolve_left hx)]
  have hPw : ∀ u, P (u, w) = x₀ := fun u => by
    show (if x₀ ∈ H₁ then D₂ (u.2, j₂ w) else D₁ (u.1, j₁ w)) = x₀
    rw [if_pos hx₀.1, hD₂fix _ _ hx₀.2]
    rfl
  let p : C(↥(U ∩ V), ↥(H₁ ∩ H₂)) :=
    ⟨fun x => ⟨P ((1, 1), x), hP1 _ x, hP2 _ x⟩, by fun_prop⟩
  have hp : p w = ⟨x₀, hx₀⟩ := Subtype.ext (hPw _)
  let q₁ : C(↥(U ∩ V), ↥H₁) := r₁.comp (ContinuousMap.inclusion inter_subset_left)
  let q₂ : C(↥(U ∩ V), ↥H₂) := r₂.comp (ContinuousMap.inclusion inter_subset_right)
  let i₁ : C(↥(H₁ ∩ H₂), ↥H₁) := ContinuousMap.inclusion inter_subset_left
  let i₂ : C(↥(H₁ ∩ H₂), ↥H₂) := ContinuousMap.inclusion inter_subset_right
  have hq₁ : ∀ (hq : q₁ w = ⟨x₀, hx₀.1⟩) (hpi : (i₁.comp p) w = ⟨x₀, hx₀.1⟩),
      mapOfEq q₁ hq = mapOfEq (i₁.comp p) hpi := fun hq hpi => by
    refine mapOfEq_eq_of_homotopicRel ⟨
      { toFun := fun z => ⟨P ((1, z.1), z.2), hP1 _ _⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext ?_
        map_one_left := fun x => rfl
        prop' := fun u x hx => ?_ }⟩ hq hpi
    · show (if (x : M) ∈ H₁ then D₂ (0, j₂ x) else D₁ (1, j₁ x)) = D₁ (1, j₁ x)
      split_ifs with hx
      exacts [(hD₂0 _).trans (hD₁fix 1 (j₁ x) hx).symm, rfl]
    · obtain rfl : x = w := hx
      exact Subtype.ext ((hPw _).trans (congrArg Subtype.val hq).symm)
  have hq₂ : ∀ (hq : q₂ w = ⟨x₀, hx₀.2⟩) (hpi : (i₂.comp p) w = ⟨x₀, hx₀.2⟩),
      mapOfEq q₂ hq = mapOfEq (i₂.comp p) hpi := fun hq hpi => by
    refine mapOfEq_eq_of_homotopicRel ⟨
      { toFun := fun z => ⟨P ((z.1, 1), z.2), hP2 _ _⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext ?_
        map_one_left := fun x => rfl
        prop' := fun u x hx => ?_ }⟩ hq hpi
    · show (if (x : M) ∈ H₁ then D₂ (1, j₂ x) else D₁ (0, j₁ x)) = D₂ (1, j₂ x)
      split_ifs with hx
      exacts [rfl, (hD₁0 _).trans (hD₂fix 1 (j₂ x) ((hcov _).resolve_left hx)).symm]
    · obtain rfl : x = w := hx
      exact Subtype.ext ((hPw _).trans (congrArg Subtype.val hq).symm)
  obtain ⟨F, ⟨hF₁, hF₂⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union
    (h.isClosed_snd.isOpen_compl.union hWo) (h.isClosed_fst.isOpen_compl.union hWo)
    (eq_univ_of_univ_subset fun x _ => (hcov x).elim (fun hx => Or.inl (hH₁U hx))
      fun hx => Or.inr (hH₂V hx))
    hUc hVc (hUV.symm ▸ hWc :) (hH₁U hx₀.1) (hH₂V hx₀.2) (f₁.comp (mapOfEq r₁ hr₁))
    (f₂.comp (mapOfEq r₂ hr₂)) fun c => by
      have h1 : q₁ w = ⟨x₀, hx₀.1⟩ := hr₁
      have h2 : q₂ w = ⟨x₀, hx₀.2⟩ := hr₂
      have e1 : (i₁.comp p) w = ⟨x₀, hx₀.1⟩ := Subtype.ext (hPw _)
      have e2 : (i₂.comp p) w = ⟨x₀, hx₀.2⟩ := Subtype.ext (hPw _)
      refine (congrArg f₁ ?_).trans ((DFunLike.congr_fun hf (mapOfEq p hp c)).trans
        (congrArg f₂ ?_))
      · refine (mapOfEq_map (ContinuousMap.inclusion inter_subset_left) r₁ q₁ (fun _ => rfl) h1
          c).trans ?_
        rw [hq₁ h1 e1]
        exact (DFunLike.congr_fun (mapOfEq_comp p i₁ hp rfl e1).symm c).trans
          (mapOfEq_rfl_apply i₁ (mapOfEq p hp c))
      · refine .trans ?_ (mapOfEq_map (ContinuousMap.inclusion inter_subset_right) r₂ q₂
          (fun _ => rfl) h2 c).symm
        rw [hq₂ h2 e2]
        exact ((DFunLike.congr_fun (mapOfEq_comp p i₂ hp rfl e2).symm c).trans
          (mapOfEq_rfl_apply i₂ (mapOfEq p hp c))).symm
  -- restriction to the pieces
  refine ⟨F, ?_, ?_⟩
  · refine MonoidHom.ext fun c => ?_
    let j : C(↥H₁, ↥U) := ContinuousMap.inclusion hH₁U
    have e1 := FundamentalGroup.map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)) j ⟨x₀, hx₀.1⟩ c
    refine (congrArg F e1).trans ((DFunLike.congr_fun hF₁ _).trans (congrArg f₁ ?_))
    refine (mapOfEq_map j r₁ (ContinuousMap.id ↥H₁) (fun z => Subtype.ext (hD₁fix _ _ z.2)) rfl
      c).trans ?_
    exact (mapOfEq_rfl_apply _ _).trans (FundamentalGroup.map_id_apply _ c)
  · refine MonoidHom.ext fun c => ?_
    let j : C(↥H₂, ↥V) := ContinuousMap.inclusion hH₂V
    have e1 := FundamentalGroup.map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, M)) j ⟨x₀, hx₀.2⟩ c
    refine (congrArg F e1).trans ((DFunLike.congr_fun hF₂ _).trans (congrArg f₂ ?_))
    refine (mapOfEq_map j r₂ (ContinuousMap.id ↥H₂) (fun z => Subtype.ext (hD₂fix _ _ z.2)) rfl
      c).trans ?_
    exact (mapOfEq_rfl_apply _ _).trans (FundamentalGroup.map_id_apply _ c)

end FloerAnalysis.BDC
