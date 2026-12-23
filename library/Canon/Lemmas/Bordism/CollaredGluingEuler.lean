/-
The Euler characteristic of a gluing along a collared face.
-/
import Canon.Lemmas.Bordism.EulerCharGluing

/-!
# The Euler characteristic of a gluing along a collared face

If a compact space `X` is glued from two pieces `A` and `B` along a face `F` which has open
collars in both, then `χ(X) + χ(F) = χ(A) + χ(B)`.

## Main results

* `AlgebraicTopology.exists_isHomologyFinite_and_eulerCharacteristic_of_collars`: such a gluing
  is of finite type, with the formula;
* `AlgebraicTopology.eulerCharacteristic_add_of_collars`: the formula alone.
-/

open Set Function Manifold Topology AlgebraicTopology
open scoped unitInterval ContDiff

noncomputable section

namespace AlgebraicTopology

/-- **The Euler characteristic of a gluing along a collared face.**  Let `X` be covered by the
images of two compact spaces `A` and `B` under injective maps `j₁` and `j₂`, which meet exactly
in the common face `F`, and let `c₁` and `c₂` be open collars of the face in `A` and in `B`.
Then `X` is of finite type and `χ(X) + χ(F) = χ(A) + χ(B)`. -/
theorem exists_isHomologyFinite_and_eulerCharacteristic_of_collars {A B F X : Type}
    [TopologicalSpace A] [T2Space A] [CompactSpace A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace F]
    [T2Space F] [CompactSpace F] [TopologicalSpace X] [T2Space X]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂) {j₁ : A → X} {j₂ : B → X}
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hi₁ : Injective j₁) (hi₂ : Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (heq : ∀ a b, j₁ a = j₂ b ↔ ∃ y : F, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y))
    {n₁ n₂ n₃ : ℕ} (f₁ : IsHomologyFinite A n₁) (f₂ : IsHomologyFinite B n₂)
    (f₃ : IsHomologyFinite F n₃) :
    (∃ N, IsHomologyFinite X N) ∧ eulerCharacteristic X + eulerCharacteristic F =
      eulerCharacteristic A + eulerCharacteristic B := by
  have hx : ∀ x, x ∈ range j₁ ∪ range j₂ := fun x => hcov.symm ▸ mem_univ x
  -- the two collapses, glued
  set F₁ := collarCollapse hc₁
  set F₂ := collarCollapse hc₂
  let q : C(I × (A ⊕ B), I × X) :=
    ⟨Prod.map id (Sum.elim j₁ j₂), continuous_id.prodMap (hj₁.sumElim hj₂)⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun p => by
    rcases hx p.2 with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact ⟨(p.1, Sum.inl a), Prod.ext rfl ha⟩
    · exact ⟨(p.1, Sum.inr b), Prod.ext rfl hb⟩) q.continuous
  let g : C(I × (A ⊕ B), X) :=
    ⟨fun p => Sum.elim (fun a => j₁ (F₁ (p.1, a))) (fun b => j₂ (F₂ (p.1, b))) p.2, by
      have h : Continuous fun p : (I × A) ⊕ (I × B) =>
          Sum.elim (fun r => j₁ (F₁ r)) (fun r => j₂ (F₂ r)) p :=
        (hj₁.comp F₁.continuous).sumElim (hj₂.comp F₂.continuous)
      refine (h.comp (Homeomorph.prodSumDistrib (X := I) (Y := A) (Z := B)).continuous).congr ?_
      rintro ⟨τ, a | b⟩ <;> rfl⟩
  have hg : FactorsThrough g q := by
    rintro ⟨τ, u⟩ ⟨τ', v⟩ he
    obtain rfl : τ = τ' := congrArg Prod.fst he
    have h : Sum.elim j₁ j₂ u = Sum.elim j₁ j₂ v := congrArg Prod.snd he
    clear he
    have hmix : ∀ a b, j₁ a = j₂ b → j₁ (F₁ (τ, a)) = j₂ (F₂ (τ, b)) := fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (heq a b).1 hab
      rw [collarCollapse_apply_zero, collarCollapse_apply_zero]
      exact hab
    rcases u with a | b <;> rcases v with a' | b'
    · obtain rfl := hi₁ h
      rfl
    · exact hmix a b' h
    · exact (hmix a' b h.symm).symm
    · obtain rfl := hi₂ h
      rfl
  let G := hq.lift g hg
  have hG : G.comp q = g := hq.lift_comp g hg
  have hG₁ : ∀ τ a, G (τ, j₁ a) = j₁ (F₁ (τ, a)) := fun τ a =>
    DFunLike.congr_fun hG (τ, Sum.inl a)
  have hG₂ : ∀ τ b, G (τ, j₂ b) = j₂ (F₂ (τ, b)) := fun τ b =>
    DFunLike.congr_fun hG (τ, Sum.inr b)
  let K : (ContinuousMap.id X).Homotopy ⟨fun x => G (1, x),
      G.continuous.comp (Continuous.prodMk_right _)⟩ :=
    { toFun := G
      continuous_toFun := G.continuous
      map_zero_left := fun x => by
        rcases hx x with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact (hG₁ 0 a).trans (congrArg j₁ (F₁.apply_zero a))
        · exact (hG₂ 0 b).trans (congrArg j₂ (F₂.apply_zero b))
      map_one_left := fun _ => rfl }
  -- the two neighbourhoods
  set S₁ := c₁ '' {p | halfLineCoord p.1 < 1} with hS₁
  set S₂ := c₂ '' {p | halfLineCoord p.1 < 1} with hS₂
  have hop : IsOpen {p : EuclideanHalfSpace 1 × F | halfLineCoord p.1 < 1} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have h0 : ∀ y : F, (halfLineMk 0, y) ∈ {p : EuclideanHalfSpace 1 × F | halfLineCoord p.1 < 1} :=
    fun y => by simp [halfLineCoord_mk]
  set U := (j₂ '' S₂ᶜ)ᶜ with hU
  set V := (j₁ '' S₁ᶜ)ᶜ with hV
  have hUo : IsOpen U :=
    (hj₂.isClosedMap _ (hc₂.isOpenMap _ hop).isClosed_compl).isOpen_compl
  have hVo : IsOpen V :=
    (hj₁.isClosedMap _ (hc₁.isOpenMap _ hop).isClosed_compl).isOpen_compl
  have hU₁ : ∀ a, j₁ a ∈ U := by
    rintro a ⟨b, hb, he⟩
    obtain ⟨y, -, rfl⟩ := (heq a b).1 he.symm
    exact hb ⟨_, h0 y, rfl⟩
  have hV₂ : ∀ b, j₂ b ∈ V := by
    rintro b ⟨a, ha, he⟩
    obtain ⟨y, rfl, -⟩ := (heq a b).1 he
    exact ha ⟨_, h0 y, rfl⟩
  have hU₂ : ∀ b, j₂ b ∈ U ↔ b ∈ S₂ := fun b =>
    ⟨fun h => not_not.1 fun hb => h ⟨b, hb, rfl⟩,
      fun hb ⟨b', hb', he⟩ => hb' (hi₂ he ▸ hb)⟩
  have hV₁ : ∀ a, j₁ a ∈ V ↔ a ∈ S₁ := fun a =>
    ⟨fun h => not_not.1 fun ha => h ⟨a, ha, rfl⟩,
      fun ha ⟨a', ha', he⟩ => ha' (hi₁ he ▸ ha)⟩
  have hKU : ∀ τ, ∀ x ∈ U, K (τ, x) ∈ U := by
    intro τ x h
    rcases hx x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (hG₁ τ a).symm ▸ hU₁ _
    · exact (hG₂ τ b).symm ▸ (hU₂ _).2 (BordismB.collarCollapse_mem_image hc₂ τ ((hU₂ b).1 h))
  have hKV : ∀ τ, ∀ x ∈ V, K (τ, x) ∈ V := by
    intro τ x h
    rcases hx x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (hG₁ τ a).symm ▸ (hV₁ _).2 (BordismB.collarCollapse_mem_image hc₁ τ ((hV₁ a).1 h))
    · exact (hG₂ τ b).symm ▸ hV₂ _
  have hseam : ∀ y, j₁ (c₁ (halfLineMk 0, y)) = j₂ (c₂ (halfLineMk 0, y)) := fun y =>
    (heq _ _).2 ⟨y, rfl, rfl⟩
  have hend₁ : ∀ p : EuclideanHalfSpace 1 × F, halfLineCoord p.1 < 1 →
      G (1, j₁ (c₁ p)) = j₁ (c₁ (halfLineMk 0, p.2)) := fun p hp => by
    rw [hG₁, collarCollapse_one_apply_of_le hc₁ hp.le]
  have hend₂ : ∀ p : EuclideanHalfSpace 1 × F, halfLineCoord p.1 < 1 →
      G (1, j₂ (c₂ p)) = j₁ (c₁ (halfLineMk 0, p.2)) := fun p hp => by
    rw [hG₂, collarCollapse_one_apply_of_le hc₂ hp.le, ← hseam]
  -- the three homotopy equivalences
  have e₁ : ContinuousMap.HomotopyEquiv ↥U A :=
    K.equivOfEmbedding hKU (j := ⟨j₁, hj₁⟩) (hj₁.isClosedEmbedding hi₁).isEmbedding hU₁
      (fun x h => by
        rcases hx x with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact ⟨_, (hG₁ 1 a).symm⟩
        · obtain ⟨p, hp, rfl⟩ := (hU₂ b).1 h
          exact ⟨_, (hend₂ p hp).symm⟩)
      F₁ hG₁
  have e₂ : ContinuousMap.HomotopyEquiv ↥V B :=
    K.equivOfEmbedding hKV (j := ⟨j₂, hj₂⟩) (hj₂.isClosedEmbedding hi₂).isEmbedding hV₂
      (fun x h => by
        rcases hx x with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · obtain ⟨p, hp, rfl⟩ := (hV₁ a).1 h
          exact ⟨_, ((hend₁ p hp).trans (hseam _)).symm⟩
        · exact ⟨_, (hG₂ 1 b).symm⟩)
      F₂ hG₂
  have hface : Continuous fun y : F => j₁ (c₁ (halfLineMk 0, y)) :=
    hj₁.comp (hc₁.continuous.comp (Continuous.prodMk_right _))
  have e₃ : ContinuousMap.HomotopyEquiv ↥(U ∩ V) F :=
    K.equivOfEmbedding (fun τ x h => ⟨hKU τ x h.1, hKV τ x h.2⟩) (j := ⟨_, hface⟩)
      (hface.isClosedEmbedding fun y y' h =>
        (Prod.mk.inj (hc₁.injective (hi₁ h))).2).isEmbedding
      (fun y => ⟨hU₁ _, (hV₁ _).2 ⟨_, h0 y, rfl⟩⟩)
      (fun x h => by
        rcases hx x with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · obtain ⟨p, hp, rfl⟩ := (hV₁ a).1 h.2
          exact ⟨_, (hend₁ p hp).symm⟩
        · obtain ⟨p, hp, rfl⟩ := (hU₂ b).1 h.1
          exact ⟨_, (hend₂ p hp).symm⟩)
      (ContinuousMap.Homotopy.refl _)
      (fun τ y => (hG₁ τ _).trans (congrArg j₁ (collarCollapse_apply_zero hc₁ τ y)))
  -- Mayer–Vietoris
  have key := (IsHomologyFinite.union_of_isOpen hUo hVo (N := max n₁ (max n₂ n₃))
    ((f₁.mono (le_max_left _ _)).of_homotopyEquiv e₁)
    ((f₂.mono ((le_max_left _ _).trans (le_max_right _ _))).of_homotopyEquiv e₂)
    ((f₃.mono ((le_max_right _ _).trans (le_max_right _ _))).of_homotopyEquiv e₃))
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => by
    rcases hx x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl (hU₁ a)
    · exact Or.inr (hV₂ b)
  let eX : ↥(U ∪ V) ≃ₜ X := (Homeomorph.setCongr hUV).trans (Homeomorph.Set.univ X)
  refine ⟨⟨_, key.1.of_homeomorph eX⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph eX, key.2, eulerCharacteristic_eq_of_homotopyEquiv e₁,
    eulerCharacteristic_eq_of_homotopyEquiv e₂, eulerCharacteristic_eq_of_homotopyEquiv e₃]
  ring

/-- The formula alone. -/
theorem eulerCharacteristic_add_of_collars {A B F X : Type} [TopologicalSpace A] [T2Space A]
    [CompactSpace A] [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace F]
    [T2Space F] [CompactSpace F] [TopologicalSpace X] [T2Space X]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂) {j₁ : A → X} {j₂ : B → X}
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hi₁ : Injective j₁) (hi₂ : Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (heq : ∀ a b, j₁ a = j₂ b ↔ ∃ y : F, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y))
    {n₁ n₂ n₃ : ℕ} (f₁ : IsHomologyFinite A n₁) (f₂ : IsHomologyFinite B n₂)
    (f₃ : IsHomologyFinite F n₃) :
    eulerCharacteristic X + eulerCharacteristic F =
      eulerCharacteristic A + eulerCharacteristic B :=
  (exists_isHomologyFinite_and_eulerCharacteristic_of_collars hc₁ hc₂ hj₁ hj₂ hi₁ hi₂ hcov heq
    f₁ f₂ f₃).2

end AlgebraicTopology

end
