/-
The end of the double covering branched along a conical plane.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedHomology
import Canon.Lemmas.CassonGordon.SliceCover.KnotEndHomology
import Canon.Lemmas.CassonGordon.SliceCover.SphereCover

/-!
# The end of the branched double covering

If outside the closed unit ball the plane is the cone on a knot, the part of the completion over
the outside is the product of the double root cover of the knot with a half-line.

## Main results

* `CassonGordon.exists_endCoverHomeomorph`: off the branch set.
* `CassonGordon.exists_endEmbedding`: with the branch set.
-/

open scoped Manifold
open Metric Set Topology TopManifold SingularHomology CategoryTheory AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (C : Knot.CutOut K)
  {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hcone : ∀ x : EuclideanSpace ℝ (Fin 4), 1 ≤ ‖x‖ →
    (x ∈ range f ↔ ∃ y ∈ K.carrier, (y : EuclideanSpace ℝ (Fin 4)) = ‖x‖⁻¹ • x))
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : E → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)

include K hf hflat hcone in
/-- The end carries the first homology of the complement of the plane. -/
theorem surjective_map_endSet :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(endSet f), ↥(range f)ᶜ)))).hom := by
  have : ContractibleSpace (EuclideanSpace ℝ (Fin 4)) := inferInstance
  obtain ⟨γ, -, hγ⟩ := exists_circle_map_range_eq_carrier K
  obtain ⟨q, hq⟩ := (smul_mem_range_iff K hcone (γ 1) one_le_two).2
    (hγ ▸ mem_range_self (1 : Circle))
  obtain ⟨e, r, hr, hsub, he⟩ := exists_tube_square hf hflat q
  have hq0 : (q, (0 : EuclideanSpace ℝ (Fin 2))) ∈ e.source :=
    hsub ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hnorm : (1 : ℝ) < ‖e (q, 0)‖ := by
    rw [(he (q, 0) hq0).2 rfl, hq, norm_smul, mem_sphere_zero_iff_norm.1 (γ 1).2]
    norm_num
  have hev : {z | z ∈ e.source ∧ (1 : ℝ) < ‖e z‖} ∈ 𝓝 (q, (0 : EuclideanSpace ℝ (Fin 2))) :=
    Filter.inter_mem (e.open_source.mem_nhds hq0)
      ((e.continuousAt hq0).norm.eventually (lt_mem_nhds hnorm))
  obtain ⟨s, hs, hsub'⟩ := Metric.mem_nhds_iff.1 hev
  rw [← ball_prod_same] at hsub'
  have hsube : ball q s ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) s ⊆ e.source :=
    fun z hz => (hsub' hz).1
  have hb := (bijective_incl_puncturedTube (ModuleCat.of ℤ ℤ) hf hflat
    isAcyclic_univ_of_contractibleSpace he hs hsube 1).2
  intro c
  obtain ⟨d, rfl⟩ := hb c
  let κ : C(↥(e '' (ball q s ×ˢ ball 0 s) \ range f), ↥(endSet f)) :=
    ⟨fun x => ⟨⟨x.1, x.2.2⟩, show (1 : ℝ) < ‖x.1‖ by
      obtain ⟨⟨z, hz, hzx⟩, -⟩ := x.2
      exact hzx ▸ (hsub' hz).2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom κ)).hom d, ?_⟩
  simp only [subspaceHomologyIncl_eq, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← Functor.map_comp]
  rfl

include hf hflat hcone hp h2 in
/-- **The end off the branch set** is the double root cover off the knot times a half-line. -/
theorem exists_endCoverHomeomorph :
    ∃ ψ : ↥(C.proj 2 ⁻¹' K.carrierᶜ) × ↥(Ioi (1 : ℝ)) ≃ₜ ↥(p ⁻¹' endSet f),
      ∀ a, ((p (ψ a).1) : EuclideanSpace ℝ (Fin 4)) =
        (a.2 : ℝ) • ((C.proj 2 a.1.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) := by
  have := pathConnectedSpace_rootCompl C
  have : PathConnectedSpace ↥(Ioi (1 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ioi 1).isPathConnected ⟨2, by norm_num⟩)
  have : PathConnectedSpace ↥(range f)ᶜ := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_compl_range_plane hf hflat isAcyclic_univ_of_contractibleSpace)
  have := pathConnectedSpace_end K hcone
  have : LocallyPathConnectedSpace ↥(range f)ᶜ :=
    hf.isClosed_range.isOpen_compl.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(endSet f) := isOpen_endSet.locallyPathConnectedSpace
  have hpre : IsPathConnected (p ⁻¹' endSet f) := by
    simpa using isPathConnected_preimage_range hp h2 _
      (surjective_map_endSet (K := K) hf hflat hcone)
  have : PathConnectedSpace ↥(p ⁻¹' endSet f) := isPathConnected_iff_pathConnectedSpace.1 hpre
  let θ := endHomeomorph K hcone
  let σ : ↥(C.proj 2 ⁻¹' K.carrierᶜ) × ↥(Ioi (1 : ℝ)) → ↥(K.carrierᶜ) × ↥(Ioi (1 : ℝ)) :=
    Prod.map ((K.carrierᶜ).restrictPreimage (C.proj 2)) id
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(endSet f))
  have hcard₁ : Nat.card ((θ ∘ σ) ⁻¹' {x}) = 2 := by
    refine Eq.trans ?_ (natCard_preimage_rootProj C (θ.symm x).1)
    exact Nat.card_congr
      { toFun := fun a => ⟨a.1.1, congrArg Prod.fst
          ((θ.symm_apply_apply (σ a.1)).symm.trans (congrArg θ.symm a.2))⟩
        invFun := fun b => ⟨(b.1, (θ.symm x).2), by
          show θ (_, _) = x
          rw [show (K.carrierᶜ).restrictPreimage (C.proj 2) b.1 = (θ.symm x).1 from b.2]
          exact θ.apply_symm_apply x⟩
        left_inv := fun a => Subtype.ext (Prod.ext rfl (congrArg Prod.snd
          ((θ.symm_apply_apply (σ a.1)).symm.trans (congrArg θ.symm a.2))).symm)
        right_inv := fun _ => rfl }
  have hcard₂ : Nat.card ((endSet f).restrictPreimage p ⁻¹' {x}) = 2 := by
    rw [← h2 x.1]
    exact Nat.card_congr ⟨fun a => ⟨a.1.1, congrArg Subtype.val a.2⟩,
      fun a => ⟨⟨a.1, by rw [mem_preimage, show p a.1 = x.1 from a.2]; exact x.2⟩,
        Subtype.ext a.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  obtain ⟨e₁⟩ := nonempty_homology_one_end_addEquiv K hcone
  obtain ⟨ψ, hψ⟩ := (((isCoveringMap_rootCompl C).prodMap IsCoveringMap.id).homeomorph_comp θ
    ).exists_homeomorph_of_card_fiber_eq_two (hp.restrictPreimage (endSet f)) hcard₁ hcard₂
    fun _ _ => monoidHom_zmod_two_eq_of_addEquiv_int x e₁
  exact ⟨ψ, fun a => congrArg (fun y : ↥(endSet f) => (y.1 : EuclideanSpace ℝ (Fin 4))) (hψ a)⟩

include hf hflat hcone hp h2 in
/-- **The end of the completion.**  The part of the completion over the outside of the closed
unit ball is the double root cover times a half-line. -/
theorem exists_endEmbedding :
    ∃ Φ : ↥(C.rootCover 2) × ↥(Ioi (1 : ℝ)) → Completion p, IsOpenEmbedding Φ ∧
      (∀ a, Completion.proj (Φ a) = (a.2 : ℝ) •
        ((C.proj 2 a.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) ∧
      range Φ = Completion.proj ⁻¹' {x : EuclideanSpace ℝ (Fin 4) | 1 < ‖x‖} := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_endCoverHomeomorph C hf hflat hcone hp h2
  let ι : ↥(C.proj 2 ⁻¹' K.carrierᶜ) × ↥(Ioi (1 : ℝ)) → ↥(C.rootCover 2) × ↥(Ioi (1 : ℝ)) :=
    Prod.map Subtype.val id
  let φ : ↥(C.proj 2 ⁻¹' K.carrierᶜ) × ↥(Ioi (1 : ℝ)) → E := fun a => (ψ a).1
  have hKo : IsOpen (C.proj 2 ⁻¹' K.carrierᶜ) :=
    K.isClosed_carrier.isOpen_compl.preimage (C.continuous_proj 2)
  have hιe : IsOpenEmbedding ι := hKo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hφe : IsOpenEmbedding φ :=
    ((isOpen_endSet.preimage hp.continuous).isOpenEmbedding_subtypeVal).comp ψ.isOpenEmbedding
  let P : ↥(C.rootCover 2) × ↥(Ioi (1 : ℝ)) → EuclideanSpace ℝ (Fin 4) := fun a =>
    (a.2 : ℝ) • ((C.proj 2 a.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))
  have hPc : Continuous P := (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp ((C.continuous_proj 2).comp continuous_fst))
  have hPn : ∀ a, ‖P a‖ = a.2 := fun a => by
    simp only [P]
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_of_lt a.2.2)),
      mem_sphere_zero_iff_norm.1 (C.proj 2 a.1).2, mul_one]
  let Φ : ↥(C.rootCover 2) × ↥(Ioi (1 : ℝ)) → Completion p := fun a =>
    if h : C.proj 2 a.1 ∈ K.carrier then
      Completion.ofBranch ⟨P a, (smul_mem_range_iff K hcone _ (le_of_lt a.2.2)).2 h⟩
    else Completion.ofCover (φ (⟨a.1, h⟩, a.2))
  have hoffι : ∀ b, Φ (ι b) = Completion.ofCover (φ b) := fun b => dif_neg b.1.2
  have hproj : ∀ a, Completion.proj (Φ a) = P a := fun a => by
    by_cases h : C.proj 2 a.1 ∈ K.carrier
    · simp only [Φ, dif_pos h]
      rfl
    · simp only [Φ, dif_neg h]
      exact hψ (⟨a.1, h⟩, a.2)
  have hcase : ∀ a, P a ∈ range f ∨ ∃ b, ι b = a := fun a => by
    by_cases h : C.proj 2 a.1 ∈ K.carrier
    · exact Or.inl ((smul_mem_range_iff K hcone _ (le_of_lt a.2.2)).2 h)
    · exact Or.inr ⟨(⟨a.1, h⟩, a.2), rfl⟩
  have honK : ∀ a, P a ∈ range f → C.proj 2 a.1 ∈ K.carrier := fun a h =>
    (smul_mem_range_iff K hcone _ (le_of_lt a.2.2)).1 h
  have hPeq : ∀ a b, P a = P b → (a.2 = b.2 ∧ C.proj 2 a.1 = C.proj 2 b.1) := fun a b h => by
    have h₂ : (a.2 : ℝ) = b.2 := (hPn a).symm.trans ((congrArg _ h).trans (hPn b))
    refine ⟨Subtype.ext h₂, Subtype.ext (smul_right_injective _
      (one_pos.trans (show (1 : ℝ) < a.2 from a.2.2)).ne' ?_)⟩
    simpa only [P, h₂] using h
  have hinj : Function.Injective Φ := by
    intro a b h
    have hP : P a = P b := by rw [← hproj, ← hproj, h]
    obtain ⟨h₂, h₁⟩ := hPeq a b hP
    rcases hcase a with ha | ⟨a, rfl⟩
    · exact Prod.ext (eq_of_rootProj_eq_of_mem C h₁ (honK a ha)) h₂
    · rcases hcase b with hb | ⟨b, rfl⟩
      · exact Prod.ext (eq_of_rootProj_eq_of_mem C h₁.symm (honK b hb)).symm h₂
      · rw [hoffι, hoffι] at h
        rw [hφe.injective (Completion.ofCover_injective h)]
  have hsurj : ∀ u : Completion p, 1 < ‖Completion.proj u‖ → ∃ a, Φ a = u := by
    intro u hu
    by_cases hZ : Completion.proj u ∈ range f
    · obtain ⟨y, hy, hyu⟩ := (hcone _ (le_of_lt hu)).1 hZ
      obtain ⟨m, rfl⟩ := surjective_rootProj C y
      refine ⟨(m, ⟨_, hu⟩), ?_⟩
      have hP : Completion.proj (Φ (m, ⟨_, hu⟩)) = Completion.proj u := by
        rw [hproj]
        show ‖Completion.proj u‖ • (C.proj 2 m : EuclideanSpace ℝ (Fin 4)) = _
        rw [hyu, smul_smul, mul_inv_cancel₀ (one_pos.trans hu).ne', one_smul]
      have hZ' : Completion.proj (Φ (m, ⟨_, hu⟩)) ∈ range f := by rw [hP]; exact hZ
      exact ((Completion.eq_ofBranch_of_proj_mem hZ').trans
        (congrArg Completion.ofBranch (Subtype.ext hP))).trans
          (Completion.eq_ofBranch_of_proj_mem hZ).symm
    · obtain ⟨b, rfl⟩ := Completion.exists_ofCover_of_proj_notMem hZ
      obtain ⟨a, ha⟩ := ψ.surjective ⟨b, hu⟩
      exact ⟨ι a, by rw [hoffι]; exact congrArg (fun z => Completion.ofCover z.1) ha⟩
  refine ⟨Φ, Completion.isOpenEmbedding_of_cover hinj (hPc.congr fun a => (hproj a).symm)
    (fun W hW => ?_) (fun O hO => ?_) (fun y hy O hO hyO => ?_), hproj, ?_⟩
  · have h : Φ ⁻¹' (Completion.ofCover '' W) = ι '' (φ ⁻¹' W) := by
      ext a
      constructor
      · rintro ⟨b, hb, hba⟩
        rcases hcase a with ha | ⟨a, rfl⟩
        · exact absurd (hproj a ▸ ha : Completion.proj (Φ a) ∈ range f) (hba ▸ (p b).2)
        · rw [hoffι] at hba
          exact ⟨a, show φ a ∈ W from Completion.ofCover_injective hba ▸ hb, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨φ a, ha, (hoffι a).symm⟩
    rw [h]
    exact hιe.isOpenMap _ (hW.preimage hφe.continuous)
  · have h : Φ '' O ∩ range Completion.ofCover = Completion.ofCover '' (φ '' (ι ⁻¹' O)) := by
      ext u
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, b, hb⟩
        rcases hcase a with hP | ⟨a, rfl⟩
        · exact absurd (hproj a ▸ hP : Completion.proj (Φ a) ∈ range f) (hb ▸ (p b).2)
        · exact ⟨φ a, ⟨a, ha, rfl⟩, (hoffι a).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨⟨ι a, ha, hoffι a⟩, mem_range_self _⟩
    rw [h]
    exact Completion.isOpen_image_ofCover (hφe.isOpenMap _ (hO.preimage hιe.continuous))
  · -- near a point of the knot the projection is a closed map with one point over it
    rw [hproj] at hy ⊢
    obtain ⟨O₁, O₂, hO₁, hO₂, hy₁, hy₂, hsubO⟩ := isOpen_prod_iff.1 hO y.1 y.2 hyO
    have hW : IsOpen (C.proj 2 '' O₁ᶜ)ᶜ :=
      ((hO₁.isClosed_compl.isCompact.image (C.continuous_proj 2)).isClosed).isOpen_compl
    have hyW : C.proj 2 y.1 ∈ (C.proj 2 '' O₁ᶜ)ᶜ := fun ⟨m, hm, hmy⟩ =>
      hm ((eq_of_rootProj_eq_of_mem C hmy (hmy ▸ honK y hy)).symm ▸ hy₁)
    have hIoi : IsOpen (Subtype.val '' O₂) := isOpen_Ioi.isOpenMap_subtype_val O₂ hO₂
    refine ⟨{x | ‖x‖ ∈ Subtype.val '' O₂ ∧ ∀ h : x ≠ 0,
      (⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        (C.proj 2 '' O₁ᶜ)ᶜ}, ?_, ?_⟩
    · have hne : P y ≠ 0 := norm_ne_zero_iff.1 (by
        rw [hPn]
        exact (one_pos.trans (show (1 : ℝ) < y.2 from y.2.2)).ne')
      refine Filter.inter_mem (continuous_norm.continuousAt.preimage_mem_nhds
        (hIoi.mem_nhds ⟨y.2, hy₂, (hPn y).symm⟩)) ?_
      have hdir : Continuous fun x : {x : EuclideanSpace ℝ (Fin 4) | x ≠ 0} =>
          (⟨‖x.1‖⁻¹ • x.1, by simp [norm_smul, show x.1 ≠ 0 from x.2]⟩ :
            sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        ((continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2).smul
          continuous_subtype_val).subtype_mk _
      obtain ⟨S, hS, hSeq⟩ := isOpen_induced_iff.1 (hW.preimage hdir)
      refine Filter.mem_of_superset ((hS.inter isOpen_compl_singleton).mem_nhds ⟨?_, hne⟩)
        fun x hx h => (hSeq.subset (show (⟨x, h⟩ : {x : EuclideanSpace ℝ (Fin 4) | x ≠ 0}) ∈
          Subtype.val ⁻¹' S from hx.1) :)
      have hmem : (⟨P y, hne⟩ : {x : EuclideanSpace ℝ (Fin 4) | x ≠ 0}) ∈
          Subtype.val ⁻¹' S := by
        rw [hSeq, mem_preimage]
        convert hyW using 1
        refine Subtype.ext ?_
        show ‖P y‖⁻¹ • P y = _
        rw [hPn]
        simp only [P, smul_smul,
          inv_mul_cancel₀ (one_pos.trans (show (1 : ℝ) < y.2 from y.2.2)).ne', one_smul]
      exact hmem
    · rintro u ⟨⟨t, ht, htu⟩, hdirmem⟩
      obtain ⟨a, rfl⟩ := hsurj u (htu ▸ t.2)
      rw [hproj] at htu hdirmem
      rw [hPn] at htu
      have ha : (1 : ℝ) < a.2 := a.2.2
      have h0 : P a ≠ 0 := norm_ne_zero_iff.1 (by rw [hPn]; exact (one_pos.trans ha).ne')
      refine ⟨a, hsubO ⟨?_, ?_⟩, rfl⟩
      · by_contra hnot
        refine hdirmem h0 ⟨a.1, hnot, Subtype.ext ?_⟩
        show _ = ‖P a‖⁻¹ • P a
        rw [hPn]
        simp only [P, smul_smul, inv_mul_cancel₀ (one_pos.trans ha).ne', one_smul]
      · exact (Subtype.ext htu : t = a.2) ▸ ht
  · refine subset_antisymm ?_ hsurj
    rintro _ ⟨a, rfl⟩
    show 1 < ‖Completion.proj (Φ a)‖
    rw [hproj, hPn]
    exact a.2.2

end CassonGordon
