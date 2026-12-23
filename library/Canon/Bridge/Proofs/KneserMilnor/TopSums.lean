/-
The algebra of connected sums of oriented topological three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopShrink

/-!
# Connected sums of oriented three-manifolds

Connected sums do not see the order of the summands or oriented homeomorphisms, are connected
exactly when both summands are, and can be bracketed again.

* `KneserMilnor.homeomorphic_refl`, `KneserMilnor.Homeomorphic.symm`,
  `KneserMilnor.Homeomorphic.trans`.
* `KneserMilnor.isConnectedSum_symm`, `KneserMilnor.isConnectedSum_congr_left`,
  `KneserMilnor.isConnectedSum_congr_right`, `KneserMilnor.isConnectedSum_congr_target`.
* `KneserMilnor.connectedSpace_of_isConnectedSum`,
  `KneserMilnor.connectedSpace_summands_of_isConnectedSum`.
* `KneserMilnor.exists_isConnectedSum_assoc`: `(A # B) # K = A # (B # K)`.
-/

open Set Filter Topology TopManifold Metric Function

noncomputable section

universe u

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {A A' B K N P P' : OrientedManifold.{u} 3}

/-- An oriented homeomorphism, point by point. -/
theorem carries_of_homeomorph {h : A.carrier ≃ₜ B.carrier}
    (hh : A.orientation.PreservesOn B.orientation h univ) {x : A.carrier}
    (hx : x ∈ manifoldInterior 3 A.carrier) :
    Carries (localClass A.orientation) (localClass B.orientation) h x :=
  (preservesOn_iff A.isTopologicalManifold B.isTopologicalManifold isOpen_univ
    (h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).1 hh x (mem_univ x) hx

/-- Every oriented manifold is homeomorphic to itself. -/
theorem homeomorphic_refl (A : OrientedManifold.{u} 3) : A.Homeomorphic A :=
  ⟨Homeomorph.refl _, (preservesOn_iff A.isTopologicalManifold A.isTopologicalManifold isOpen_univ
    isOpen_univ.isOpenEmbedding_subtypeVal).2 fun x _ _ => Carries.self _ x⟩

/-- Oriented homeomorphism is symmetric. -/
theorem Homeomorphic.symm (h : A.Homeomorphic B) : B.Homeomorphic A := by
  obtain ⟨h, hh⟩ := h
  have hA := A.isTopologicalManifold
  have hB := B.isTopologicalManifold
  have := hA.t2Space
  refine ⟨h.symm, (preservesOn_iff hB hA isOpen_univ
    (h.symm.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).2 fun y _ hy => ?_⟩
  obtain ⟨x, rfl⟩ := h.surjective y
  have he : IsOpenEmbedding ((univ : Set A.carrier).domRestrict h) :=
    h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have hx := (mem_manifoldInterior_iff_of_embedding isOpen_univ he (mem_univ x)).1 hy
  exact Carries.of_comp isOpen_univ (mem_univ x) he (carries_of_homeomorph hh hx)
    ((Carries.self _ x).congr (Eventually.of_forall fun z => (h.symm_apply_apply z).symm))

/-- Oriented homeomorphism is transitive. -/
theorem Homeomorphic.trans (h : A.Homeomorphic B) (g : B.Homeomorphic K) : A.Homeomorphic K := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨g, hg⟩ := g
  have hA := A.isTopologicalManifold
  have := hA.t2Space
  have := B.isTopologicalManifold.t2Space
  refine ⟨h.trans g, (preservesOn_iff hA K.isTopologicalManifold isOpen_univ
    ((h.trans g).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).2 fun x _ hx => ?_⟩
  exact (carries_of_homeomorph hh hx).comp (carries_of_homeomorph hg
    ((mem_manifoldInterior_iff_of_embedding isOpen_univ
      (h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mem_univ x)).2 hx))

/-- **Connected sums do not see the order.** -/
theorem isConnectedSum_symm (h : TopManifold.IsConnectedSum A B P) :
    TopManifold.IsConnectedSum B A P :=
  let ⟨_, _, _, _, hd⟩ := exists_isSumBy h
  hd.swap.isConnectedSum

/-- A connected sum followed by an oriented homeomorphism. -/
theorem isConnectedSum_congr_target (h : TopManifold.IsConnectedSum A B P)
    (hP : P.Homeomorphic P') : TopManifold.IsConnectedSum A B P' := by
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := exists_isSumBy h
  obtain ⟨φ, hφ⟩ := hP
  have := P.isTopologicalManifold.t2Space
  have piece : ∀ {A : OrientedManifold.{u} 3} {U : Set A.carrier} {j : A.carrier → P.carrier},
      IsOpen U → IsOpenEmbedding (U.domRestrict j) →
      A.orientation.PreservesOn P.orientation j U →
      IsOpenEmbedding (U.domRestrict (φ ∘ j)) ∧
        A.orientation.PreservesOn P'.orientation (φ ∘ j) U := by
    intro A U j hU hj hp
    have hA := A.isTopologicalManifold
    have := hA.t2Space
    have he : IsOpenEmbedding (U.domRestrict (φ ∘ j)) := φ.isOpenEmbedding.comp hj
    refine ⟨he, (preservesOn_iff hA P'.isTopologicalManifold hU he).2 fun a ha hai => ?_⟩
    exact ((preservesOn_iff hA P.isTopologicalManifold hU hj).1 hp a ha hai).comp
      (carries_of_homeomorph hφ ((mem_manifoldInterior_iff_of_embedding hU hj ha).2 hai))
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  obtain ⟨e₁, p₁⟩ := piece isOpen_compl_singleton hd.piece₁ hd.preserves₁
  obtain ⟨e₂, p₂⟩ := piece isOpen_compl_singleton hd.piece₂ hd.preserves₂
  refine ⟨i₁, i₂, φ ∘ j₁, φ ∘ j₂, hd.chart₁, hd.chart₂, e₁, e₂, p₁, p₂, ?_, ?_,
    fun x hx => congrArg φ (hd.glue x hx)⟩
  · rw [image_comp, image_comp, ← image_union, hd.cover, image_univ, φ.surjective.range_eq]
  · rw [image_comp, image_comp, ← image_inter φ.injective, hd.meet, ← image_comp φ j₁]

/-- An oriented homeomorphism of the first summand. -/
theorem isConnectedSum_congr_left (h : TopManifold.IsConnectedSum A B P)
    (hA : A.Homeomorphic A') : TopManifold.IsConnectedSum A' B P := by
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := exists_isSumBy h
  obtain ⟨φ, hφ'⟩ := Homeomorphic.symm hA
  have hA' := A'.isTopologicalManifold
  have := hA'.t2Space
  have := A.isTopologicalManifold.t2Space
  have hmem : ∀ a : ↥({φ.symm (i₁ 0)}ᶜ : Set A'.carrier), φ a ∈ ({i₁ 0}ᶜ : Set A.carrier) :=
    fun a e => a.2 (mem_singleton_iff.2
      ((φ.symm_apply_apply a.1).symm.trans (congrArg φ.symm e)))
  have hU : IsOpen ({φ.symm (i₁ 0)}ᶜ : Set A'.carrier) := isOpen_compl_singleton
  have he : IsOpenEmbedding (({φ.symm (i₁ 0)}ᶜ : Set A'.carrier).domRestrict (j₁ ∘ φ)) :=
    hd.piece₁.comp (IsOpenEmbedding.of_comp
      (fun a : ↥({φ.symm (i₁ 0)}ᶜ : Set A'.carrier) =>
        (⟨φ a, hmem a⟩ : ↥({i₁ 0}ᶜ : Set A.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (φ.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal))
  have him : (j₁ ∘ φ) '' {φ.symm (i₁ 0)}ᶜ = j₁ '' {i₁ 0}ᶜ := by
    rw [image_comp, image_compl_eq φ.bijective, image_singleton, φ.apply_symm_apply]
  refine ⟨φ.symm ∘ i₁, i₂, j₁ ∘ φ, j₂, φ.symm.isOpenEmbedding.comp hd.chart₁, hd.chart₂, he,
    hd.piece₂, (preservesOn_iff hA' P.isTopologicalManifold hU he).2 fun a ha hai => ?_,
    hd.preserves₂, him ▸ hd.cover, ?_, fun x hx => ?_⟩
  · exact (carries_of_homeomorph hφ' hai).comp (hd.carries₁ (hmem ⟨a, ha⟩)
      ((mem_manifoldInterior_iff_of_embedding isOpen_univ
        (φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) (mem_univ a)).2 hai))
  · show (j₁ ∘ φ) '' {φ.symm (i₁ 0)}ᶜ ∩ _ = _
    rw [him, hd.meet, image_comp φ.symm i₁, image_comp j₁ φ, ← image_comp φ φ.symm,
      φ.self_comp_symm, image_id]
  · show j₁ (φ (φ.symm (i₁ x))) = _
    rw [φ.apply_symm_apply]
    exact hd.glue x hx

/-- An oriented homeomorphism of the second summand. -/
theorem isConnectedSum_congr_right (h : TopManifold.IsConnectedSum B A P)
    (hA : A.Homeomorphic A') : TopManifold.IsConnectedSum B A' P :=
  isConnectedSum_symm (isConnectedSum_congr_left (isConnectedSum_symm h) hA)

/-- A sum of connected manifolds is connected. -/
theorem connectedSpace_of_isConnectedSum (h : TopManifold.IsConnectedSum A B P)
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] : ConnectedSpace P.carrier :=
  let ⟨_, _, _, _, hd⟩ := exists_isSumBy h
  connectedSpace_of_isSumBy hd

/-- The summands of a connected sum are connected. -/
theorem connectedSpace_summands_of_isConnectedSum (h : TopManifold.IsConnectedSum A B P)
    [ConnectedSpace P.carrier] : ConnectedSpace A.carrier ∧ ConnectedSpace B.carrier :=
  let ⟨_, _, _, _, hd⟩ := exists_isSumBy h
  ⟨connectedSpace_left_of_isSumBy hd, connectedSpace_left_of_isSumBy hd.swap⟩

/-- An injective map which is an open embedding read in two open embeddings is one on the union
of their images. -/
theorem isOpenEmbedding_domRestrict_of_cover {Q R S T : Type*} [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace T] {W : Set Q} (hW : IsOpen W)
    {u₁ : R → Q} {u₂ : S → Q} {U₁ : Set R} {U₂ : Set S}
    (h₁ : IsOpenEmbedding (U₁.domRestrict u₁)) (h₂ : IsOpenEmbedding (U₂.domRestrict u₂))
    (hcov : W ⊆ u₁ '' U₁ ∪ u₂ '' U₂) {f : Q → T}
    (hf₁ : IsOpenEmbedding (U₁.domRestrict (f ∘ u₁)))
    (hf₂ : IsOpenEmbedding (U₂.domRestrict (f ∘ u₂))) (hinj : InjOn f W) :
    IsOpenEmbedding (W.domRestrict f) := by
  refine .of_continuous_injective_isOpenMap ?_ hinj.injective fun O hO => ?_
  · refine continuousOn_iff_continuous_domRestrict.1 fun z hz => ContinuousAt.continuousWithinAt ?_
    rcases hcov hz with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact (h₁.continuousAt_iff (x := ⟨r, hr⟩)).1 hf₁.continuous.continuousAt
    · exact (h₂.continuousAt_iff (x := ⟨r, hr⟩)).1 hf₂.continuous.continuousAt
  · have hO' : IsOpen (Subtype.val '' O) := hW.isOpenMap_subtype_val _ hO
    have heq : W.domRestrict f '' O =
        U₁.domRestrict (f ∘ u₁) '' (U₁.domRestrict u₁ ⁻¹' (Subtype.val '' O)) ∪
          U₂.domRestrict (f ∘ u₂) '' (U₂.domRestrict u₂ ⁻¹' (Subtype.val '' O)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        rcases hcov p.2 with ⟨r, hr, hrp⟩ | ⟨r, hr, hrp⟩
        exacts [.inl ⟨⟨r, hr⟩, ⟨p, hp, hrp.symm⟩, congrArg f hrp⟩,
          .inr ⟨⟨r, hr⟩, ⟨p, hp, hrp.symm⟩, congrArg f hrp⟩]
      · rintro _ (⟨r, ⟨p, hp, hpr⟩, rfl⟩ | ⟨r, ⟨p, hp, hpr⟩, rfl⟩)
        exacts [⟨p, hp, congrArg f hpr⟩, ⟨p, hp, congrArg f hpr⟩]
    rw [heq]
    exact (hf₁.isOpenMap _ (hO'.preimage h₁.continuous)).union
      (hf₂.isOpenMap _ (hO'.preimage h₂.continuous))

/-- The sum `(A # B) # K` is `A # (B # K)` as soon as the ball of the second sum lies in the part
of `B` outside the first overlap. -/
theorem exists_assoc_aux {M : OrientedManifold.{u} 3} {i₁ : E3 → A.carrier}
    {i₂ : E3 → B.carrier} {j₁ : A.carrier → N.carrier} {j₂ : B.carrier → N.carrier}
    {k₁ : E3 → N.carrier} {k₂ : E3 → K.carrier} {l₁ : N.carrier → M.carrier}
    {l₂ : K.carrier → M.carrier} (hd : IsSumBy i₁ i₂ j₁ j₂) (he : IsSumBy k₁ k₂ l₁ l₂)
    (hsub : range k₁ ⊆ j₂ '' {i₂ 0}ᶜ) (hdisj : ∀ a, a ≠ i₁ 0 → j₁ a ∉ range k₁) :
    ∃ Q : OrientedManifold.{u} 3,
      TopManifold.IsConnectedSum B K Q ∧ TopManifold.IsConnectedSum A Q M := by
  have hA := A.isTopologicalManifold
  have hB := B.isTopologicalManifold
  have hK := K.isTopologicalManifold
  have hN := N.isTopologicalManifold
  have hM := M.isTopologicalManifold
  have := hA.t2Space
  have := hB.t2Space
  have := hK.t2Space
  have := hN.t2Space
  have := hM.t2Space
  have : Nonempty B.carrier := ⟨i₂ 0⟩
  obtain ⟨κ, hκj, hκe, -⟩ := exists_leftInverse isOpen_compl_singleton hd.piece₂
  let k : E3 → B.carrier := κ ∘ k₁
  have hjk : ∀ x, k x ≠ i₂ 0 ∧ j₂ (k x) = k₁ x := fun x => by
    obtain ⟨b, hb, hbx⟩ := hsub (mem_range_self x)
    show κ (k₁ x) ≠ _ ∧ j₂ (κ (k₁ x)) = _
    rw [← hbx, hκj b hb]
    exact ⟨hb, rfl⟩
  have hS : IsOpen (j₂ '' {i₂ 0}ᶜ) := range_domRestrict j₂ _ ▸ hd.piece₂.isOpen_range
  have hk : IsOpenEmbedding k :=
    hκe.comp (IsOpenEmbedding.of_comp
      (fun x : E3 => (⟨k₁ x, hsub (mem_range_self x)⟩ : ↥(j₂ '' {i₂ 0}ᶜ)))
      hS.isOpenEmbedding_subtypeVal he.chart₁)
  have hki : ∀ x y, k x ≠ i₂ y := fun x y h => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact (hjk x).1 h
    refine hdisj (i₁ (EuclideanGeometry.inversion 0 1 y))
      (fun e => inversion_ne_zero hy (hd.chart₁.injective e)) ⟨x, ?_⟩
    rw [← (hjk x).2, h, ← hd.swap.glue y hy]
  -- the signs of the two balls of the second sum
  have hback : ∀ x : Space3.{u},
      Carries (localClass N.orientation) (localClass B.orientation) κ (k₁ x.down) := fun x => by
    obtain ⟨hne, hj⟩ := hjk x.down
    rw [← hj]
    refine Carries.of_comp isOpen_compl_singleton hne hd.piece₂
      (hd.carries₂ hne (mem_manifoldInterior_of_chart hk _)) ((Carries.self _ _).congr ?_)
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with b hb
    exact (hκj b hb).symm
  have hsigns : IsPositive B.orientation k ∧ IsNegative K.orientation k₂ ∨
      IsNegative B.orientation k ∧ IsPositive K.orientation k₂ := by
    rcases opposite_of_glued he.chart₁ he.chart₂ he.piece₁ he.piece₂ he.preserves₁ he.preserves₂
      he.glue with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact .inl ⟨fun x => (h x).comp (hback x), h'⟩
    · exact .inr ⟨fun x => (h x).comp (hback x), h'⟩
  obtain ⟨Q, m₁, m₂, hm₁, hm₂, hmp₁, hmp₂, hmc, hmm, hmg⟩ :=
    exists_isConnectedSum B K hk he.chart₂ hsigns
  have hq : IsSumBy k k₂ m₁ m₂ := ⟨hk, he.chart₂, hm₁, hm₂, hmp₁, hmp₂, hmc, hmm, hmg⟩
  refine ⟨Q, hq.isConnectedSum, ?_⟩
  have hQ := Q.isTopologicalManifold
  have := hQ.t2Space
  -- the ball of the first sum in the new summand
  have hir : ∀ x, i₂ x ∈ ({k 0}ᶜ : Set B.carrier) := fun x h => hki 0 x h.symm
  let i : E3 → Q.carrier := m₁ ∘ i₂
  have hi : IsOpenEmbedding i := hm₁.comp (IsOpenEmbedding.of_comp
    (fun x : E3 => (⟨i₂ x, hir x⟩ : ↥({k 0}ᶜ : Set B.carrier)))
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal hd.chart₂)
  -- the map of the new summand
  classical
  have : Nonempty K.carrier := ⟨k₂ 0⟩
  obtain ⟨μ₁, hμ₁, -, -⟩ := exists_leftInverse isOpen_compl_singleton hm₁
  obtain ⟨μ₂, hμ₂, -, -⟩ := exists_leftInverse isOpen_compl_singleton hm₂
  let g : Q.carrier → M.carrier := fun z =>
    if z ∈ m₁ '' {k 0}ᶜ then l₁ (j₂ (μ₁ z)) else l₂ (μ₂ z)
  have hg₁ : ∀ b, b ≠ k 0 → g (m₁ b) = l₁ (j₂ b) := fun b hb => by
    show ite _ _ _ = _
    rw [if_pos (mem_image_of_mem m₁ hb), hμ₁ b hb]
  have hg₂ : ∀ c, c ≠ k₂ 0 → g (m₂ c) = l₂ c := fun c hc => by
    by_cases h : m₂ c ∈ m₁ '' {k 0}ᶜ
    · obtain ⟨b, hb, hbc⟩ := h
      obtain ⟨x, hx, rfl, rfl⟩ := hq.exists_of_eq hb hc hbc
      rw [← hbc, hg₁ _ hb, (hjk x).2]
      exact he.glue x hx
    · show ite _ _ _ = _
      rw [if_neg h, hμ₂ c hc]
  let U₁ : Set B.carrier := {k 0}ᶜ ∩ {i₂ 0}ᶜ
  have hU₁ : IsOpen U₁ := isOpen_compl_singleton.inter isOpen_compl_singleton
  have hj₂ne : ∀ b ∈ U₁, j₂ b ∈ ({k₁ 0}ᶜ : Set N.carrier) := fun b hb e =>
    hb.1 (hd.injOn₂ hb.2 (hjk 0).1 (e.trans (hjk 0).2.symm))
  have hW : ({i 0}ᶜ : Set Q.carrier) ⊆ m₁ '' U₁ ∪ m₂ '' {k₂ 0}ᶜ := fun z hz => by
    rcases hmc.ge (mem_univ z) with ⟨b, hb, rfl⟩ | h
    · exact .inl ⟨b, ⟨hb, fun e => hz (by rw [show b = i₂ 0 from e]; rfl)⟩, rfl⟩
    · exact .inr h
  have hm₂i : ∀ c, c ≠ k₂ 0 → m₂ c ≠ i 0 := fun c hc e => by
    obtain ⟨x, -, hx, -⟩ := hq.exists_of_eq (hir 0) hc e.symm
    exact hki x 0 hx.symm
  have hginj : InjOn g {i 0}ᶜ := by
    intro z hz w hw hzw
    rcases hW hz with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩ <;>
      rcases hW hw with ⟨b', hb', rfl⟩ | ⟨c', hc', rfl⟩
    · rw [hg₁ b hb.1, hg₁ b' hb'.1] at hzw
      rw [hd.injOn₂ hb.2 hb'.2 (he.injOn₁ (hj₂ne b hb) (hj₂ne b' hb') hzw)]
    · rw [hg₁ b hb.1, hg₂ c' hc'] at hzw
      obtain ⟨x, hx, hbx, rfl⟩ := he.exists_of_eq (hj₂ne b hb) hc' hzw
      rw [hd.injOn₂ hb.2 (hjk x).1 (hbx.trans (hjk x).2.symm)]
      exact hq.glue x hx
    · rw [hg₂ c hc, hg₁ b' hb'.1] at hzw
      obtain ⟨x, hx, hbx, rfl⟩ := he.exists_of_eq (hj₂ne b' hb') hc hzw.symm
      rw [hd.injOn₂ hb'.2 (hjk x).1 (hbx.trans (hjk x).2.symm)]
      exact (hq.glue x hx).symm
    · rw [hg₂ c hc, hg₂ c' hc'] at hzw
      rw [he.injOn₂ hc hc' hzw]
  have hf₁ : IsOpenEmbedding (U₁.domRestrict (g ∘ m₁)) := by
    have h : IsOpenEmbedding (U₁.domRestrict (l₁ ∘ j₂)) :=
      he.piece₁.comp (IsOpenEmbedding.of_comp
        (fun b : U₁ => (⟨j₂ b, hj₂ne b b.2⟩ : ↥({k₁ 0}ᶜ : Set N.carrier)))
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal
        (isOpenEmbedding_domRestrict_mono isOpen_compl_singleton hd.piece₂ hU₁ inter_subset_right))
    convert h using 1
    exact funext fun b => hg₁ b.1 b.2.1
  have hf₂ : IsOpenEmbedding (({k₂ 0}ᶜ : Set K.carrier).domRestrict (g ∘ m₂)) := by
    convert he.piece₂ using 1
    exact funext fun c => hg₂ c.1 c.2
  have hge : IsOpenEmbedding (({i 0}ᶜ : Set Q.carrier).domRestrict g) :=
    isOpenEmbedding_domRestrict_of_cover isOpen_compl_singleton
      (isOpenEmbedding_domRestrict_mono isOpen_compl_singleton hm₁ hU₁ inter_subset_left) hm₂ hW
      hf₁ hf₂ hginj
  have hgp : Q.orientation.PreservesOn M.orientation g {i 0}ᶜ := by
    refine (preservesOn_iff hQ hM isOpen_compl_singleton hge).2 fun z hz hzi => ?_
    rcases hW hz with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · have hbi := (mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hm₁ hb.1).1 hzi
      refine Carries.of_comp hU₁ hb (isOpenEmbedding_domRestrict_mono isOpen_compl_singleton hm₁ hU₁
        inter_subset_left) (hq.carries₁ hb.1 hbi) (((hd.carries₂ hb.2 hbi).comp
          (he.carries₁ (hj₂ne b hb) ((mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton
            hd.piece₂ hb.2).2 hbi))).congr ?_)
      filter_upwards [hU₁.mem_nhds hb] with b' hb'
      exact (hg₁ b' hb'.1).symm
    · have hci := (mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hm₂ hc).1 hzi
      refine Carries.of_comp isOpen_compl_singleton hc hm₂ (hq.carries₂ hc hci)
        ((he.carries₂ hc hci).congr ?_)
      filter_upwards [isOpen_compl_singleton.mem_nhds hc] with c' hc'
      exact (hg₂ c' hc').symm
  -- the map of the first summand
  have hj₁ne : ∀ a ∈ ({i₁ 0}ᶜ : Set A.carrier), j₁ a ∈ ({k₁ 0}ᶜ : Set N.carrier) := fun a ha e =>
    hdisj a ha ⟨0, (mem_singleton_iff.1 e).symm⟩
  have hje : IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict (l₁ ∘ j₁)) :=
    he.piece₁.comp (IsOpenEmbedding.of_comp
      (fun a : ↥({i₁ 0}ᶜ : Set A.carrier) =>
        (⟨j₁ a, hj₁ne a a.2⟩ : ↥({k₁ 0}ᶜ : Set N.carrier)))
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal hd.piece₁)
  have hglue : ∀ x : E3, x ≠ 0 →
      (l₁ ∘ j₁) (i₁ x) = g (i (EuclideanGeometry.inversion 0 1 x)) := fun x hx => by
    show l₁ (j₁ (i₁ x)) = g (m₁ (i₂ _))
    rw [hg₁ _ (hir _), hd.glue x hx]
  refine ⟨i₁, i, l₁ ∘ j₁, g, hd.chart₁, hi, hje, hge, ?_, hgp, ?_, ?_, hglue⟩
  · refine (preservesOn_iff hA hM isOpen_compl_singleton hje).2 fun a ha hai => ?_
    exact (hd.carries₁ ha hai).comp (he.carries₁ (hj₁ne a ha)
      ((mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hd.piece₁ ha).2 hai))
  · refine eq_univ_of_forall fun z => ?_
    rcases he.cover.ge (mem_univ z) with ⟨y, hy, rfl⟩ | ⟨c, hc, rfl⟩
    · rcases hd.cover.ge (mem_univ y) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact .inl ⟨a, ha, rfl⟩
      · have hb' : b ≠ k 0 := fun e => hy (by rw [e, (hjk 0).2]; rfl)
        exact .inr ⟨m₁ b, fun e => hb (hq.injOn₁ hb' (hir 0) e), hg₁ b hb'⟩
    · exact .inr ⟨m₂ c, hm₂i c hc, hg₂ c hc⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, w, hw, hwa⟩
      rcases hW hw with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · rw [hg₁ b hb.1] at hwa
        obtain ⟨x, hx, rfl, -⟩ := hd.exists_of_eq ha hb.2
          (he.injOn₁ (hj₁ne a ha) (hj₂ne b hb) hwa.symm)
        exact ⟨i₁ x, mem_image_of_mem i₁ hx, rfl⟩
      · rw [hg₂ c hc] at hwa
        obtain ⟨x, -, hax, -⟩ := he.exists_of_eq (hj₁ne a ha) hc hwa.symm
        exact absurd ⟨x, hax.symm⟩ (hdisj a ha)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem _ fun e => hx (hd.chart₁.injective e),
        i (EuclideanGeometry.inversion 0 1 x),
        fun e => inversion_ne_zero hx (hi.injective e), (hglue x hx).symm⟩

/-- **Connected sums can be bracketed again**: `(A # B) # K` is `A # (B # K)`. -/
theorem exists_isConnectedSum_assoc {M : OrientedManifold.{u} 3}
    (h : TopManifold.IsConnectedSum A B N) (h' : TopManifold.IsConnectedSum N K M)
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] :
    ∃ Q : OrientedManifold.{u} 3,
      TopManifold.IsConnectedSum B K Q ∧ TopManifold.IsConnectedSum A Q M := by
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := exists_isSumBy h
  obtain ⟨k₁, k₂, l₁, l₂, he⟩ := exists_isSumBy h'
  have hB := B.isTopologicalManifold
  have := hB.t2Space
  have := N.isTopologicalManifold.t2Space
  have := connectedSpace_of_isSumBy hd
  -- the first sum in thinner coordinates
  obtain ⟨j₁', j₂', hd'⟩ := hd.exists_shrink
  let p : E3 := (3 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let W : Set B.carrier := (i₂ '' closedBall 0 2)ᶜ
  have hW : IsOpen W := ((isCompact_closedBall (0 : E3) 2).image
    hd.chart₂.continuous).isClosed.isOpen_compl
  have hpW : i₂ p ∈ W := by
    rintro ⟨x, hx, hxp⟩
    rw [hd.chart₂.injective hxp, mem_closedBall_zero_iff] at hx
    norm_num [p, norm_smul] at hx
  have hW0 : W ⊆ {(i₂ ∘ shrinkBall) 0}ᶜ := fun b hb e => hb ⟨0, mem_closedBall_self two_pos.le,
    ((mem_singleton_iff.1 e).trans (congrArg i₂ shrinkBall_zero)).symm⟩
  have hWe : IsOpenEmbedding (W.domRestrict j₂') :=
    isOpenEmbedding_domRestrict_mono isOpen_compl_singleton hd'.piece₂ hW hW0
  have hO : IsOpen (j₂' '' W) := range_domRestrict j₂' W ▸ hWe.isOpen_range
  have hfree : ∀ a, a ≠ (i₁ ∘ shrinkBall) 0 → j₁' a ∉ j₂' '' W := fun a ha ⟨b, hb, hab⟩ => by
    obtain ⟨x, -, -, hbx⟩ := hd'.exists_of_eq ha (hW0 hb) hab.symm
    exact hb ⟨shrinkBall (EuclideanGeometry.inversion 0 1 x),
      mem_closedBall_zero_iff.2 (norm_shrinkBall_lt _).le, hbx.symm⟩
  -- the centre of the second sum there, then its ball
  obtain ⟨k₁', l₁', he', hk0⟩ := he.moveTo
    ((mem_manifoldInterior_iff_of_embedding hW hWe hpW).2
      (mem_manifoldInterior_of_chart hd.chart₂ p))
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 (hO.preimage he'.chart₁.continuous) 0
    (show k₁' 0 ∈ j₂' '' W from hk0 ▸ mem_image_of_mem j₂' hpW)
  obtain ⟨l₁'', l₂'', he''⟩ := (he'.scale (half_pos hr)).exists_shrink
  have hrange : range ((fun x => k₁' ((r / 2) • x)) ∘ shrinkBall) ⊆ j₂' '' W := by
    rintro _ ⟨x, rfl⟩
    refine hrsub (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := norm_shrinkBall_lt x
    calc r / 2 * ‖shrinkBall x‖ < r / 2 * 2 := by gcongr
      _ = r := by ring
  exact exists_assoc_aux hd' he'' (hrange.trans (image_mono hW0))
    fun a ha h => hfree a ha (hrange h)

end KneserMilnor
