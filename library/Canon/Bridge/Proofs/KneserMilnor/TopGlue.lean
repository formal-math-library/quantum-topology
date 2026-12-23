/-
Gluing and capping of oriented topological three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopSigns

/-!
# Gluing oriented three-manifolds

Two spaces glued along open embeddings of a third form a manifold, and orientations of the two
which agree on the overlap give one of the result.  So connected sums exist for coordinates of
opposite signs, and an end with spherical cross-section of an open part of an oriented
three-manifold is capped by a ball, in one way only.

* `KneserMilnor.exists_glued`, `KneserMilnor.exists_orientation_of_cover`.
* `KneserMilnor.exists_isConnectedSum`.
* `KneserMilnor.exists_capped`, `KneserMilnor.compactSpace_of_capped`,
  `KneserMilnor.connectedSpace_of_capped`, `KneserMilnor.capped_unique`.
-/

open Set Filter Topology TopManifold Metric Function

noncomputable section

universe u

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Glued

variable {X Y : Type u} {E : Type*} (p : E → X) (q : E → Y)

/-- The identification of the two images of the overlap. -/
def GlueRel (a b : X ⊕ Y) : Prop :=
  ∃ e, a = .inl (p e) ∧ b = .inr (q e)

variable {p q}

/-- Equal classes of the glued space. -/
theorem glue_eq_iff (hp : Injective p) (hq : Injective q) {a b : X ⊕ Y} :
    Quot.mk (GlueRel p q) a = Quot.mk _ b ↔ a = b ∨ GlueRel p q a b ∨ GlueRel p q b a := by
  refine ⟨fun h => ?_, ?_⟩
  · replace h := Quot.eqvGen_exact h
    induction h with
    | rel x y h => exact .inr (.inl h)
    | refl x => exact .inl rfl
    | symm x y h ih =>
      rcases ih with ih | ih | ih
      exacts [.inl ih.symm, .inr (.inr ih), .inr (.inl ih)]
    | trans x y z h h' ih ih' =>
      rcases ih with rfl | ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact ih'
      · rcases ih' with rfl | ⟨e', h₁, -⟩ | ⟨e', rfl, h₂⟩
        · exact .inr (.inl ⟨e, rfl, rfl⟩)
        · exact absurd h₁ Sum.inr_ne_inl
        · obtain rfl := hq (Sum.inr_injective h₂)
          exact .inl rfl
      · rcases ih' with rfl | ⟨e', h₁, rfl⟩ | ⟨e', -, h₂⟩
        · exact .inr (.inr ⟨e, rfl, rfl⟩)
        · obtain rfl := hp (Sum.inl_injective h₁)
          exact .inl rfl
        · exact absurd h₂ Sum.inl_ne_inr
  · rintro (rfl | h | h)
    exacts [rfl, Quot.sound h, (Quot.sound h).symm]

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

/-- **Two spaces glued along open embeddings of a third.**  If points outside the overlap have
neighbourhoods which meet it in disjoint sets the result is Hausdorff. -/
theorem exists_glued [T2Space X] [T2Space Y] (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    (hsep : ∀ a ∉ range p, ∀ b ∉ range q, ∃ S ∈ 𝓝 a, ∃ T ∈ 𝓝 b, ∀ e, p e ∈ S → q e ∉ T) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (f : X → Z) (g : Y → Z), IsOpenEmbedding f ∧
      IsOpenEmbedding g ∧ range f ∪ range g = univ ∧ T2Space Z ∧
        ∀ a b, f a = g b ↔ ∃ e, p e = a ∧ q e = b := by
  let f : X → Quot (GlueRel p q) := fun a => Quot.mk _ (.inl a)
  let g : Y → Quot (GlueRel p q) := fun b => Quot.mk _ (.inr b)
  have hiff := @glue_eq_iff X Y E p q hp.injective hq.injective
  have hfi : Injective f := fun a a' h => by
    rcases hiff.1 h with h | ⟨e, -, h⟩ | ⟨e, -, h⟩
    exacts [Sum.inl_injective h, absurd h Sum.inl_ne_inr, absurd h Sum.inl_ne_inr]
  have hgi : Injective g := fun b b' h => by
    rcases hiff.1 h with h | ⟨e, h, -⟩ | ⟨e, h, -⟩
    exacts [Sum.inr_injective h, absurd h Sum.inr_ne_inl, absurd h Sum.inr_ne_inl]
  have hfg : ∀ a b, f a = g b ↔ ∃ e, p e = a ∧ q e = b := by
    refine fun a b => ⟨fun h => ?_, ?_⟩
    · rcases hiff.1 h with h | ⟨e, h₁, h₂⟩ | ⟨e, h, -⟩
      exacts [absurd h Sum.inl_ne_inr,
        ⟨e, (Sum.inl_injective h₁).symm, (Sum.inr_injective h₂).symm⟩, absurd h Sum.inr_ne_inl]
    · rintro ⟨e, rfl, rfl⟩
      exact Quot.sound ⟨e, rfl, rfl⟩
  have hfo : IsOpenMap f := fun S hS => by
    refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
    · show IsOpen (f ⁻¹' (f '' S))
      rwa [hfi.preimage_image]
    · show IsOpen (g ⁻¹' (f '' S))
      convert hq.isOpenMap _ (hS.preimage hp.continuous) using 1
      ext b
      constructor
      · rintro ⟨a, ha, h⟩
        obtain ⟨e, rfl, rfl⟩ := (hfg a b).1 h
        exact ⟨e, ha, rfl⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨p e, he, (hfg _ _).2 ⟨e, rfl, rfl⟩⟩
  have hgo : IsOpenMap g := fun S hS => by
    refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
    · show IsOpen (f ⁻¹' (g '' S))
      convert hp.isOpenMap _ (hS.preimage hq.continuous) using 1
      ext a
      constructor
      · rintro ⟨b, hb, h⟩
        obtain ⟨e, rfl, rfl⟩ := (hfg a b).1 h.symm
        exact ⟨e, hb, rfl⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨q e, he, ((hfg _ _).2 ⟨e, rfl, rfl⟩).symm⟩
    · show IsOpen (g ⁻¹' (g '' S))
      rwa [hgi.preimage_image]
  have hf : IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_inl) hfi hfo
  have hg : IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_inr) hgi hgo
  have hcov : range f ∪ range g = univ := eq_univ_of_forall fun z => z.inductionOn fun a => by
    rcases a with a | b
    exacts [.inl ⟨a, rfl⟩, .inr ⟨b, rfl⟩]
  refine ⟨Quot (GlueRel p q), inferInstance, f, g, hf, hg, hcov, ⟨fun z z' hne => ?_⟩, hfg⟩
  -- separation inside one of the two pieces
  have inside : ∀ {V : Type u} [TopologicalSpace V] [T2Space V] {h : V → Quot (GlueRel p q)}
      (_ : IsOpenEmbedding h) {v v' : V}, h v ≠ h v' →
      ∃ O O', IsOpen O ∧ IsOpen O' ∧ h v ∈ O ∧ h v' ∈ O' ∧ Disjoint O O' := by
    intro V _ _ h hh v v' hv
    obtain ⟨S, T, hS, hT, hvS, hvT, hST⟩ := t2_separation fun e => hv (congrArg h e)
    exact ⟨h '' S, h '' T, hh.isOpenMap _ hS, hh.isOpenMap _ hT, mem_image_of_mem h hvS,
      mem_image_of_mem h hvT, disjoint_image_of_injective hh.injective hST⟩
  have mixed : ∀ a b, f a ≠ g b →
      ∃ O O', IsOpen O ∧ IsOpen O' ∧ f a ∈ O ∧ g b ∈ O' ∧ Disjoint O O' := by
    intro a b hab
    by_cases ha : a ∈ range p
    · obtain ⟨e, rfl⟩ := ha
      rw [(hfg (p e) (q e)).2 ⟨e, rfl, rfl⟩] at hab ⊢
      exact inside hg hab
    by_cases hb : b ∈ range q
    · obtain ⟨e, rfl⟩ := hb
      rw [← (hfg (p e) (q e)).2 ⟨e, rfl, rfl⟩] at hab ⊢
      exact inside hf hab
    obtain ⟨S, hS, T, hT, hd⟩ := hsep a ha b hb
    obtain ⟨S', hS', hSo, haS⟩ := mem_nhds_iff.1 hS
    obtain ⟨T', hT', hTo, hbT⟩ := mem_nhds_iff.1 hT
    refine ⟨f '' S', g '' T', hfo _ hSo, hgo _ hTo, mem_image_of_mem f haS, mem_image_of_mem g hbT,
      disjoint_left.2 ?_⟩
    rintro _ ⟨a', ha', rfl⟩ ⟨b', hb', h⟩
    obtain ⟨e, rfl, rfl⟩ := (hfg a' b').1 h.symm
    exact hd e (hS' ha') (hT' hb')
  rcases hcov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases hcov.ge (mem_univ z') with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · exact inside hf hne
  · exact mixed a b' hne
  · obtain ⟨O, O', hO, hO', h, h', hd⟩ := mixed a' b (Ne.symm hne)
    exact ⟨O', O, hO', hO, h', h, hd.symm⟩
  · exact inside hg hne

/-- A Hausdorff space covered by the images of two manifolds under open embeddings is one. -/
theorem isTopologicalManifold_of_cover {n : ℕ} {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    (hX : IsTopologicalManifold n X) (hY : IsTopologicalManifold n Y) {f : X → Z} {g : Y → Z}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hcov : range f ∪ range g = univ) :
    IsTopologicalManifold n Z := by
  have sc : SecondCountableTopology Z := by
    let U : Bool → Set Z := fun b => cond b (range f) (range g)
    have := hX.secondCountableTopology
    have := hY.secondCountableTopology
    have : ∀ b, SecondCountableTopology (U b) := by
      rintro (_ | _)
      · exact hg.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
      · exact hf.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
    exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
      (by rintro (_ | _); exacts [hg.isOpen_range, hf.isOpen_range])
      (eq_univ_of_forall fun z => by
        rcases hcov.ge (mem_univ z) with h | h
        exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩])
  have push : ∀ {V : Type u} [TopologicalSpace V], IsTopologicalManifold n V →
      ∀ {h : V → Z}, IsOpenEmbedding h → ∀ v,
        (∃ Φ : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin n)), h v ∈ Φ.source) ∨
          ∃ (_ : NeZero n) (Φ : OpenPartialHomeomorph Z (EuclideanHalfSpace n)),
            h v ∈ Φ.source ∧ (Φ (h v)).1 0 = 0 := by
    intro V _ hV h hh v
    have : Nonempty V := ⟨v⟩
    rcases hV.2.2 v with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
    · exact .inl ⟨(hh.toOpenPartialHomeomorph h).symm.trans Φ, by
        simp [hh.toOpenPartialHomeomorph_left_inv, hΦ]⟩
    · exact .inr ⟨inferInstance, (hh.toOpenPartialHomeomorph h).symm.trans Φ, by
        simp [hh.toOpenPartialHomeomorph_left_inv, hΦ], by
        simp [hh.toOpenPartialHomeomorph_left_inv, h0]⟩
  refine ⟨sc, inferInstance, fun z => ?_⟩
  rcases hcov.ge (mem_univ z) with ⟨v, rfl⟩ | ⟨v, rfl⟩
  exacts [push hX hf v, push hY hg v]

end Glued

/-- An open embedding restricted to a smaller open set is one. -/
theorem isOpenEmbedding_domRestrict_mono {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} {U V : Set X} (hV : IsOpen V) (hf : IsOpenEmbedding (V.domRestrict f))
    (hU : IsOpen U) (hUV : U ⊆ V) : IsOpenEmbedding (U.domRestrict f) :=
  hf.comp (.of_comp (inclusion hUV) hV.isOpenEmbedding_subtypeVal hU.isOpenEmbedding_subtypeVal)

/-- A map on a subspace extended to the whole space is an open embedding of it. -/
theorem isOpenEmbedding_domRestrict_extend {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {U : Set X} {f : U → Z} (hf : IsOpenEmbedding f) (c : X → Z) :
    IsOpenEmbedding (U.domRestrict (extend Subtype.val f c)) := by
  convert hf using 1
  exact funext fun p => Subtype.val_injective.extend_apply _ _ p

/-- An inverse on an open set of an open embedding of it. -/
theorem exists_leftInverse {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [Nonempty X]
    {f : X → Z} {U : Set X} (hU : IsOpen U) (hf : IsOpenEmbedding (U.domRestrict f)) :
    ∃ k : Z → X, (∀ x ∈ U, k (f x) = x) ∧ IsOpenEmbedding ((f '' U).domRestrict k) ∧
      k '' (f '' U) = U := by
  have hinj : InjOn f U := fun a ha b hb h =>
    congrArg Subtype.val (hf.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  refine ⟨invFunOn f U, fun x hx => hinj.leftInvOn_invFunOn hx, ?_,
    hinj.leftInvOn_invFunOn.image_image⟩
  have hr : range (U.domRestrict f) = f '' U := range_domRestrict f U
  have hcomp : (f '' U).domRestrict (invFunOn f U) =
      Subtype.val ∘ ((Homeomorph.setCongr hr.symm).trans hf.isEmbedding.toHomeomorph.symm) := by
    funext ⟨z, x, hx, hxz⟩
    subst hxz
    show invFunOn f U (f x) = _
    rw [hinj.leftInvOn_invFunOn hx]
    have h := congrArg Subtype.val (hf.isEmbedding.toHomeomorph.symm_apply_apply ⟨x, hx⟩)
    exact h.symm
  rw [hcomp]
  exact hU.isOpenEmbedding_subtypeVal.comp (Homeomorph.isOpenEmbedding _)

/-- **An orientation of a glued manifold.**  Two families of generators, pushed forward, which
cover the interior and agree on the overlap give an orientation. -/
theorem exists_orientation_of_cover {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space X] [T2Space Y] (hZ : IsTopologicalManifold 3 Z)
    {μ : ClassFamily 3 X} {μ' : ClassFamily 3 Y} {U : Set X} {V : Set Y} (hμ : IsFamilyOn μ U)
    (hμ' : IsFamilyOn μ' V) {f : X → Z} {g : Y → Z} (hf : IsOpenEmbedding (U.domRestrict f))
    (hg : IsOpenEmbedding (V.domRestrict g)) (hI : manifoldInterior 3 Z = f '' U ∪ g '' V)
    (hcompat : ∀ ν ν', (∀ x ∈ U, Carries μ ν f x) → (∀ y ∈ V, Carries μ' ν' g y) →
      ∀ z ∈ f '' U, z ∈ g '' V → ν z = ν' z) :
    ∃ o : TopManifold.Orientation 3 Z, (∀ x ∈ U, Carries μ (localClass o) f x) ∧
      ∀ y ∈ V, Carries μ' (localClass o) g y := by
  classical
  have := hZ.t2Space
  obtain ⟨ν, hν⟩ := exists_carries hμ.1 hf μ
  obtain ⟨ν', hν'⟩ := exists_carries hμ'.1 hg μ'
  let ρ : ClassFamily 3 Z := fun z => if z ∈ f '' U then ν z else ν' z
  have h₁ : ∀ x ∈ U, Carries μ ρ f x := fun x hx => (hν x hx).congr_target (by
    simp only [ρ]
    rw [if_pos (mem_image_of_mem f hx)])
  have h₂ : ∀ y ∈ V, Carries μ' ρ g y := fun y hy => (hν' y hy).congr_target (by
    by_cases h : g y ∈ f '' U
    · simp only [ρ, if_pos h]
      exact (hcompat ν ν' hν hν' _ h (mem_image_of_mem g hy)).symm
    · simp only [ρ, if_neg h])
  have hfam : IsFamilyOn ρ (manifoldInterior 3 Z) := IsFamilyOn.of_local fun z hz => by
    rcases hI.subset hz with h | h
    · exact ⟨_, h, hI.symm.subset.trans' subset_union_left, hμ.image hf h₁⟩
    · exact ⟨_, h, hI.symm.subset.trans' subset_union_right, hμ'.image hg h₂⟩
  obtain ⟨o, ho⟩ := exists_orientation hZ hfam
  exact ⟨o, fun x hx => (h₁ x hx).congr_target (ho _ (hI.symm.subset
      (.inl (mem_image_of_mem f hx)))).symm, fun y hy => (h₂ y hy).congr_target (ho _
      (hI.symm.subset (.inr (mem_image_of_mem g hy)))).symm⟩

/-- **Connected sums exist** for coordinates of opposite signs. -/
theorem exists_isConnectedSum (A B : OrientedManifold.{u} 3) {i₁ : E3 → A.carrier}
    {i₂ : E3 → B.carrier} (h₁ : IsOpenEmbedding i₁) (h₂ : IsOpenEmbedding i₂)
    (hs : IsPositive A.orientation i₁ ∧ IsNegative B.orientation i₂ ∨
      IsNegative A.orientation i₁ ∧ IsPositive B.orientation i₂) :
    ∃ (P : OrientedManifold.{u} 3) (j₁ : A.carrier → P.carrier) (j₂ : B.carrier → P.carrier),
      IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁) ∧
      IsOpenEmbedding (({i₂ 0}ᶜ : Set B.carrier).domRestrict j₂) ∧
      A.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ ∧
      B.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ ∧
      j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ ∧
      j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) ∧
      ∀ x : E3, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)) := by
  have hA := A.isTopologicalManifold
  have hB := B.isTopologicalManifold
  have := hA.t2Space
  have := hB.t2Space
  set inv : E3 → E3 := EuclideanGeometry.inversion 0 1 with hinv
  have hinv0 : ∀ x : E3, x ≠ 0 → inv x ≠ 0 := fun x hx => by
    simpa [hinv, EuclideanGeometry.inversion_eq_center] using hx
  have hsA : IsOpen ({i₁ 0}ᶜ : Set A.carrier) := isOpen_compl_singleton
  have hsB : IsOpen ({i₂ 0}ᶜ : Set B.carrier) := isOpen_compl_singleton
  let p : ↥({0}ᶜ : Set E3) → ↥({i₁ 0}ᶜ : Set A.carrier) := fun e =>
    ⟨i₁ e, fun h => e.2 (h₁.injective h)⟩
  let q : ↥({0}ᶜ : Set E3) → ↥({i₂ 0}ᶜ : Set B.carrier) := fun e =>
    ⟨i₂ (inv e), fun h => hinv0 _ e.2 (h₂.injective h)⟩
  have hp : IsOpenEmbedding p := IsOpenEmbedding.of_comp _ hsA.isOpenEmbedding_subtypeVal
    (h₁.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
  have hq : IsOpenEmbedding q := IsOpenEmbedding.of_comp _ hsB.isOpenEmbedding_subtypeVal
    (h₂.comp isOpenEmbedding_inversion)
  obtain ⟨Z, _, f, g, hf, hg, hcov, hT2, hfg⟩ := exists_glued hp hq fun a ha b hb => by
    have hout : ∀ {V : Type u} [TopologicalSpace V] [T2Space V] {i : E3 → V}, IsOpenEmbedding i →
        ∀ a : ↥({i 0}ᶜ : Set V), (∀ x, x ≠ 0 → i x ≠ a) →
          Subtype.val ⁻¹' (i '' closedBall 0 1)ᶜ ∈ 𝓝 a := fun {V} _ _ {i} hi a ha =>
      (((isCompact_closedBall (0 : E3) 1).image hi.continuous).isClosed.isOpen_compl.preimage
        continuous_subtype_val).mem_nhds (by
          rintro ⟨x, -, hx⟩
          rcases eq_or_ne x 0 with rfl | h0
          exacts [a.2 hx.symm, ha x h0 hx])
    refine ⟨_, hout h₁ a (fun x hx h => ha ⟨⟨x, hx⟩, Subtype.ext h⟩), _, hout h₂ b
      (fun x hx h => hb ⟨⟨inv x, hinv0 x hx⟩, Subtype.ext (by
        rw [← h]; exact congrArg i₂ (EuclideanGeometry.inversion_inversion _ one_ne_zero x))⟩),
      fun e he he' => ?_⟩
    have n₁ : 1 < ‖(e : E3)‖ := not_le.1 fun h =>
      he (mem_image_of_mem i₁ (mem_closedBall_zero_iff.2 h))
    have n₂ : 1 < ‖inv e‖ := not_le.1 fun h =>
      he' (mem_image_of_mem i₂ (mem_closedBall_zero_iff.2 h))
    have hn : ‖inv e‖ = 1 / ‖(e : E3)‖ := by
      have h := EuclideanGeometry.dist_inversion_center (0 : E3) (e : E3) 1
      simpa [hinv] using h
    rw [hn, lt_div_iff₀ (by linarith)] at n₂
    linarith
  have hZ := isTopologicalManifold_of_cover (hA.of_isOpen hsA) (hB.of_isOpen hsB) hf hg hcov
  have : Nonempty Z := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E3)
    exact ⟨f (p ⟨x, hx⟩)⟩
  let j₁ : A.carrier → Z := extend Subtype.val f fun _ => Classical.arbitrary Z
  let j₂ : B.carrier → Z := extend Subtype.val g fun _ => Classical.arbitrary Z
  have hj₁ : ∀ a, j₁ a.1 = f a := fun a => Subtype.val_injective.extend_apply _ _ a
  have hj₂ : ∀ b, j₂ b.1 = g b := fun b => Subtype.val_injective.extend_apply _ _ b
  have he₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁) :=
    isOpenEmbedding_domRestrict_extend hf _
  have he₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set B.carrier).domRestrict j₂) :=
    isOpenEmbedding_domRestrict_extend hg _
  have hr₁ : j₁ '' {i₁ 0}ᶜ = range f := by
    rw [← range_domRestrict]; exact congrArg range (funext hj₁)
  have hr₂ : j₂ '' {i₂ 0}ᶜ = range g := by
    rw [← range_domRestrict]; exact congrArg range (funext hj₂)
  have hglue : ∀ x : E3, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (inv x)) := fun x hx => by
    have h := (hfg (p ⟨x, hx⟩) (q ⟨x, hx⟩)).2 ⟨_, rfl, rfl⟩
    rw [← hj₁, ← hj₂] at h
    exact h
  have hmeet : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, h⟩
      rw [hj₁ ⟨a, ha⟩, hj₂ ⟨b, hb⟩] at h
      obtain ⟨e, he, -⟩ := (hfg _ _).1 h.symm
      exact ⟨a, ⟨e, e.2, congrArg Subtype.val he⟩, rfl⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem j₁ fun h => hx (h₁.injective h), hglue x hx ▸
        mem_image_of_mem j₂ fun h => hinv0 x hx (h₂.injective h)⟩
  -- the interior
  have hI : manifoldInterior 3 Z = j₁ '' ({i₁ 0}ᶜ ∩ manifoldInterior 3 A.carrier) ∪
      j₂ '' ({i₂ 0}ᶜ ∩ manifoldInterior 3 B.carrier) := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · rcases (hr₁ ▸ hr₂ ▸ hcov).ge (mem_univ z) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      exacts [.inl ⟨a, ⟨ha, (mem_manifoldInterior_iff_of_embedding hsA he₁ ha).1 hz⟩, rfl⟩,
        .inr ⟨b, ⟨hb, (mem_manifoldInterior_iff_of_embedding hsB he₂ hb).1 hz⟩, rfl⟩]
    · rintro _ (⟨a, ⟨ha, hai⟩, rfl⟩ | ⟨b, ⟨hb, hbi⟩, rfl⟩)
      exacts [(mem_manifoldInterior_iff_of_embedding hsA he₁ ha).2 hai,
        (mem_manifoldInterior_iff_of_embedding hsB he₂ hb).2 hbi]
  have := regularSpace_of_manifold hA
  have := regularSpace_of_manifold hB
  have hUo := hsA.inter (isOpen_manifoldInterior hA)
  have hVo := hsB.inter (isOpen_manifoldInterior hB)
  obtain ⟨o, ho₁, ho₂⟩ := exists_orientation_of_cover hZ
    ((isFamilyOn_localClass A.orientation hA).mono hUo inter_subset_right)
    ((isFamilyOn_localClass B.orientation hB).mono hVo inter_subset_right)
    (isOpenEmbedding_domRestrict_mono hsA he₁ hUo inter_subset_left)
    (isOpenEmbedding_domRestrict_mono hsB he₂ hVo inter_subset_left) hI
      fun ν ν' hν hν' z hz hz' => by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hmeet.subset
      ⟨image_mono inter_subset_left hz, image_mono inter_subset_left hz'⟩
    have a₁ := hν _ ⟨fun h => hx (h₁.injective h), mem_manifoldInterior_of_chart h₁ x⟩
    have a₂ := hν' _ ⟨fun h => hinv0 x hx (h₂.injective h),
      mem_manifoldInterior_of_chart h₂ (inv x)⟩
    have hev : (j₂ ∘ i₂ ∘ ULift.down) ∘ liftMap.{u} inv =ᶠ[𝓝 ⟨x⟩] j₁ ∘ i₁ ∘ ULift.down := by
      filter_upwards [(isOpen_ne.preimage continuous_uliftDown).mem_nhds
        (show (⟨x⟩ : Space3.{u}).down ≠ 0 from hx)] with w hw
      exact (hglue w.down hw).symm
    have hι := carries_inversion (x := (⟨x⟩ : Space3.{u})) hx
    rcases hs with ⟨s₁, s₂⟩ | ⟨s₁, s₂⟩
    · exact ((s₁ ⟨x⟩).comp a₁).unique ((hι.comp ((s₂ _).comp a₂)).congr hev)
    · have hι' := hι.neg
      rw [neg_neg] at hι'
      exact ((s₁ ⟨x⟩).comp a₁).unique ((hι'.comp ((s₂ _).comp a₂)).congr hev)
  exact ⟨⟨Z, hZ, o⟩, j₁, j₂, he₁, he₂,
    (preservesOn_iff hA hZ hsA he₁).2 fun a ha hai => ho₁ a ⟨ha, hai⟩,
    (preservesOn_iff hB hZ hsB he₂).2 fun b hb hbi => ho₂ b ⟨hb, hbi⟩,
    hr₁ ▸ hr₂ ▸ hcov, hmeet, hglue⟩

section Capped

variable (M : OrientedManifold.{u} 3) {W : Set M.carrier} {κ : E3 → M.carrier}

/-- **An end with spherical cross-section is capped by a ball.** -/
theorem exists_capped (hW : IsOpen W) (hκ : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict κ))
    (hsub : κ '' {0}ᶜ ⊆ W)
    (hend : closure (κ '' (closedBall 0 1 \ {0})) ∩ W ⊆ κ '' (closedBall 0 1 \ {0})) :
    ∃ (A : OrientedManifold.{u} 3) (i : E3 → A.carrier) (j : A.carrier → M.carrier),
      IsOpenEmbedding i ∧ IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict j) ∧
      j '' {i 0}ᶜ = W ∧ (∀ x, x ≠ 0 → j (i x) = κ x) ∧
      A.orientation.PreservesOn M.orientation j {i 0}ᶜ := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  let up : E3 ≃ₜ Space3.{u} := Homeomorph.ulift.symm
  let p : ↥({0}ᶜ : Set E3) → W := fun e => ⟨κ e, hsub (mem_image_of_mem κ e.2)⟩
  let q : ↥({0}ᶜ : Set E3) → Space3.{u} := fun e => up e
  have hp : IsOpenEmbedding p := IsOpenEmbedding.of_comp _ hW.isOpenEmbedding_subtypeVal hκ
  have hq : IsOpenEmbedding q :=
    up.isOpenEmbedding.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  obtain ⟨Z, _, f, g, hf, hg, hcov, hT2, hfg⟩ := exists_glued hp hq fun a ha b hb => by
    have hb0 : b.down = 0 := by_contra fun h => hb ⟨⟨b.down, h⟩, rfl⟩
    have hacl : (a : M.carrier) ∉ closure (κ '' (closedBall 0 1 \ {0})) := fun h => by
      obtain ⟨x, hx, hxa⟩ := hend ⟨h, a.2⟩
      exact ha ⟨⟨x, hx.2⟩, Subtype.ext hxa⟩
    refine ⟨_, (isClosed_closure.isOpen_compl.preimage continuous_subtype_val).mem_nhds hacl, _,
      (isOpen_ball.preimage continuous_uliftDown).mem_nhds
        (show b.down ∈ ball (0 : E3) 1 by rw [hb0]; exact mem_ball_self one_pos),
      fun e he he' => ?_⟩
    exact he (subset_closure (mem_image_of_mem κ ⟨ball_subset_closedBall he', e.2⟩))
  have h3 : IsTopologicalManifold 3 E3 :=
    isTopologicalManifold_of_forall_exists_euclidean_chart fun x =>
      ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩
  have hZ := isTopologicalManifold_of_cover (hM.of_isOpen hW) (h3.of_homeomorph up) hf hg hcov
  let i : E3 → Z := g ∘ up
  have hi : IsOpenEmbedding i := hg.comp up.isOpenEmbedding
  have hi0 : ({i 0}ᶜ : Set Z) = range f := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · rcases hcov.ge (mem_univ z) with h | ⟨b, rfl⟩
      · exact h
      · have hb : b.down ≠ 0 := fun h => hz (by
          rw [show b = up 0 from congrArg up h]; rfl)
        exact ⟨p ⟨b.down, hb⟩, (hfg _ _).2 ⟨⟨b.down, hb⟩, rfl, rfl⟩⟩
    · rintro _ ⟨a, rfl⟩ h
      obtain ⟨e, -, he⟩ := (hfg a (up 0)).1 h
      exact e.2 (congrArg ULift.down he)
  let F : M.carrier → Z := extend Subtype.val f fun _ => i 0
  have hF : ∀ a : W, F a = f a := fun a => Subtype.val_injective.extend_apply _ _ a
  have hFe : IsOpenEmbedding (W.domRestrict F) := isOpenEmbedding_domRestrict_extend hf _
  have hFr : F '' W = range f := by rw [← range_domRestrict]; exact congrArg range (funext hF)
  have hFκ : ∀ x : E3, x ≠ 0 → F (κ x) = i x := fun x hx => by
    rw [show κ x = (p ⟨x, hx⟩ : M.carrier) from rfl, hF]
    exact (hfg _ _).2 ⟨⟨x, hx⟩, rfl, rfl⟩
  have : Nonempty M.carrier := ⟨κ 0⟩
  obtain ⟨j, hjF, hje, hjr⟩ := exists_leftInverse hW hFe
  rw [hFr, ← hi0] at hje hjr
  -- the sign of the end
  have hP : IsPreconnected (ULift.down ⁻¹' ({0}ᶜ : Set E3) : Set Space3.{u}) :=
    isPreconnected_compl_point 0
  have hPo : IsOpen (ULift.down ⁻¹' ({0}ᶜ : Set E3) : Set Space3.{u}) :=
    isOpen_compl_singleton.preimage continuous_uliftDown
  have hκi : ∀ x : E3, x ≠ 0 → κ x ∈ manifoldInterior 3 M.carrier := fun x hx {_} hb => by
    have h1 := (mem_boundary_iff_of_isOpenEmbedding
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal _).2
      ((mem_boundary_iff_of_isOpenEmbedding hκ ⟨x, hx⟩).1 hb)
    rwa [boundary_euclideanSpace] at h1
  obtain ⟨σ, hσ, hσκ⟩ : ∃ σ : ClassFamily 3 Space3.{u}, IsFamilyOn σ univ ∧
      ∀ x : Space3.{u}, x.down ≠ 0 →
        Carries σ (localClass M.orientation) (κ ∘ ULift.down) x := by
    rcases carries_or_carries_neg (isFamilyOn_stdClass_of_isOpen hPo)
      (isFamilyOn_localClass M.orientation hM) hP (isOpenEmbedding_domRestrict_down hκ)
      (fun x hx => hκi _ hx) with h | h
    · exact ⟨_, isFamilyOn_stdClass, fun x hx => h x hx⟩
    · refine ⟨_, isFamilyOn_stdClass.neg, fun x hx => ?_⟩
      have := (h x hx).neg
      rwa [neg_neg] at this
  have hUo := hW.inter (isOpen_manifoldInterior hM)
  have hI : manifoldInterior 3 Z = F '' (W ∩ manifoldInterior 3 M.carrier) ∪ g '' univ := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · rcases hcov.ge (mem_univ z) with h | h
      · obtain ⟨a, ha, rfl⟩ := hFr.symm.subset h
        exact .inl ⟨a, ⟨ha, (mem_manifoldInterior_iff_of_embedding hW hFe ha).1 hz⟩, rfl⟩
      · exact .inr (image_univ.symm ▸ h)
    · rintro _ (⟨a, ⟨ha, hai⟩, rfl⟩ | ⟨b, -, rfl⟩)
      exacts [(mem_manifoldInterior_iff_of_embedding hW hFe ha).2 hai,
        mem_manifoldInterior_of_chart hi b.down]
  obtain ⟨o, ho, -⟩ := exists_orientation_of_cover hZ
    ((isFamilyOn_localClass M.orientation hM).mono hUo inter_subset_right) hσ
    (isOpenEmbedding_domRestrict_mono hW hFe hUo inter_subset_left)
    (hg.comp isOpen_univ.isOpenEmbedding_subtypeVal) hI fun ν ν' hν hν' z hz hz' => by
    obtain ⟨a, ⟨ha, hai⟩, rfl⟩ := hz
    obtain ⟨b, -, hb⟩ := hz'
    obtain ⟨e, he, rfl⟩ := (hfg ⟨a, ha⟩ b).1 ((hF ⟨a, ha⟩).symm.trans hb.symm)
    obtain rfl : κ e = a := congrArg Subtype.val he
    have hev : F ∘ κ ∘ ULift.down =ᶠ[𝓝 (q e)] g := by
      filter_upwards [hPo.mem_nhds (show (q e).down ∈ ({0}ᶜ : Set E3) from e.2)] with w hw
      exact hFκ w.down hw
    have h₁ := (((hσκ (q e) e.2).comp (hν _ ⟨ha, hai⟩)).congr hev).unique (hν' _ (mem_univ _))
    rw [hb] at h₁
    exact h₁
  refine ⟨⟨Z, hZ, o⟩, i, j, hi, hje, hjr, fun x hx => ?_, ?_⟩
  · rw [← hFκ x hx]
    exact hjF _ (hsub (mem_image_of_mem κ hx))
  · refine (preservesOn_iff hZ hM isOpen_compl_singleton hje).2 fun z hz hzi => ?_
    rw [hi0, ← hFr] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    have hai := (mem_manifoldInterior_iff_of_embedding hW hFe ha).1 hzi
    refine Carries.of_comp (f := F) hW ha hFe (ho a ⟨ha, hai⟩) ?_
    refine (Carries.self _ a).congr ?_
    filter_upwards [hW.mem_nhds ha] with b hb
    exact (hjF b hb).symm

variable {M} {A A' : OrientedManifold.{u} 3} {i : E3 → A.carrier} {j : A.carrier → M.carrier}
  {i' : E3 → A'.carrier} {j' : A'.carrier → M.carrier}

/-- A cap over a part which is closed outside the ball is compact. -/
theorem compactSpace_of_capped [CompactSpace M.carrier] (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict j)) (hjW : j '' {i 0}ᶜ = W)
    (hjκ : ∀ x, x ≠ 0 → j (i x) = κ x) (hcl : IsClosed (W \ κ '' (ball 0 1 \ {0}))) :
    CompactSpace A.carrier := by
  let C := W \ κ '' (ball (0 : E3) 1 \ {0})
  let S : Set ↥({i 0}ᶜ : Set A.carrier) := ({i 0}ᶜ : Set A.carrier).domRestrict j ⁻¹' C
  have hS : IsCompact S := (hj.isEmbedding.isInducing.isCompact_preimage_iff (by
    rw [range_domRestrict, hjW]; exact sdiff_subset)).2 hcl.isCompact
  refine ⟨?_⟩
  rw [show (univ : Set A.carrier) = i '' closedBall 0 1 ∪ Subtype.val '' S from ?_]
  · exact ((isCompact_closedBall 0 1).image hi.continuous).union (hS.image continuous_subtype_val)
  refine (eq_univ_of_forall fun a => ?_).symm
  by_cases h0 : a = i 0
  · exact .inl ⟨0, mem_closedBall_self zero_le_one, h0.symm⟩
  by_cases hC : j a ∈ κ '' (ball (0 : E3) 1 \ {0})
  · obtain ⟨x, ⟨hx, hx0⟩, hxa⟩ := hC
    refine .inl ⟨x, ball_subset_closedBall hx, ?_⟩
    exact congrArg Subtype.val (hj.injective (a₁ := ⟨i x, fun h => hx0 (hi.injective h)⟩)
      (a₂ := ⟨a, h0⟩) ((hjκ x hx0).trans hxa))
  · exact .inr ⟨⟨a, h0⟩, ⟨hjW.subset (mem_image_of_mem j h0), hC⟩, rfl⟩

/-- A cap over a connected part is connected. -/
theorem connectedSpace_of_capped (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict j)) (hjW : j '' {i 0}ᶜ = W)
    (hWc : IsPreconnected W) : ConnectedSpace A.carrier := by
  have h1 : IsPreconnected ({i 0}ᶜ : Set A.carrier) := by
    have h : IsPreconnected (univ : Set ↥({i 0}ᶜ : Set A.carrier)) := by
      rw [← hj.isInducing.isPreconnected_image, image_univ, range_domRestrict, hjW]
      exact hWc
    have := h.image _ continuous_subtype_val.continuousOn
    rwa [image_univ, Subtype.range_coe] at this
  have h0 : i 0 ∈ closure ({i 0}ᶜ : Set A.carrier) := by
    have hc : (0 : E3) ∈ closure ({0}ᶜ : Set E3) := by
      rw [(dense_compl_singleton (0 : E3)).closure_eq]; exact mem_univ _
    refine closure_mono ?_ (image_closure_subset_closure_image hi.continuous
      (mem_image_of_mem i hc))
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx (hi.injective h)
  have hu : closure ({i 0}ᶜ : Set A.carrier) = univ := eq_univ_of_forall fun a => by
    by_cases ha : a = i 0
    · exact ha ▸ h0
    · exact subset_closure ha
  exact { toPreconnectedSpace := ⟨hu ▸ h1.closure⟩, toNonempty := ⟨i 0⟩ }

/-- **Caps of the same end are the same.** -/
theorem capped_unique (hi : IsOpenEmbedding i)
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict j)) (hjW : j '' {i 0}ᶜ = W)
    (hjκ : ∀ x, x ≠ 0 → j (i x) = κ x)
    (hp : A.orientation.PreservesOn M.orientation j {i 0}ᶜ) (hi' : IsOpenEmbedding i')
    (hj' : IsOpenEmbedding (({i' 0}ᶜ : Set A'.carrier).domRestrict j'))
    (hjW' : j' '' {i' 0}ᶜ = W) (hjκ' : ∀ x, x ≠ 0 → j' (i' x) = κ x)
    (hp' : A'.orientation.PreservesOn M.orientation j' {i' 0}ᶜ) :
    ∃ h : A.carrier ≃ₜ A'.carrier, (∀ x, h (i x) = i' x) ∧ (∀ a, a ≠ i 0 → j' (h a) = j a) ∧
      A.orientation.PreservesOn A'.orientation h univ := by
  classical
  -- one direction
  have build : ∀ {A A' : OrientedManifold.{u} 3} {i : E3 → A.carrier}
      {j : A.carrier → M.carrier} {i' : E3 → A'.carrier} {j' : A'.carrier → M.carrier},
      IsOpenEmbedding i → IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict j) →
      j '' {i 0}ᶜ = W → (∀ x, x ≠ 0 → j (i x) = κ x) → IsOpenEmbedding i' →
      IsOpenEmbedding (({i' 0}ᶜ : Set A'.carrier).domRestrict j') → j' '' {i' 0}ᶜ = W →
      (∀ x, x ≠ 0 → j' (i' x) = κ x) →
      ∃ h : A.carrier → A'.carrier, Continuous h ∧ (∀ x, h (i x) = i' x) ∧
        (∀ a, a ≠ i 0 → h a ≠ i' 0 ∧ j' (h a) = j a) ∧
        ∃ k : M.carrier → A'.carrier, (∀ a ∈ ({i' 0}ᶜ : Set A'.carrier), k (j' a) = a) ∧
          ∀ a, a ≠ i 0 → h a = k (j a) := by
    intro A A' i j i' j' hi hj hjW hjκ hi' hj' hjW' hjκ'
    have : Nonempty A'.carrier := ⟨i' 0⟩
    have := A.isTopologicalManifold.t2Space
    have := A'.isTopologicalManifold.t2Space
    obtain ⟨k, hk, hke, hkr⟩ := exists_leftInverse isOpen_compl_singleton hj'
    let h : A.carrier → A'.carrier := fun a => if a = i 0 then i' 0 else k (j a)
    have hne : ∀ a, a ≠ i 0 → h a = k (j a) := fun a ha => if_neg ha
    have hmem : ∀ a, a ≠ i 0 → h a ≠ i' 0 ∧ j' (h a) = j a := fun a ha => by
      obtain ⟨b, hb, hbj⟩ := hjW'.symm.subset (hjW.subset (mem_image_of_mem j ha))
      rw [hne a ha, ← hbj, hk b hb]
      exact ⟨hb, rfl⟩
    have hhi : ∀ x, h (i x) = i' x := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · exact if_pos rfl
      · rw [hne _ fun e => hx (hi.injective e), hjκ x hx, ← hjκ' x hx,
          hk _ fun e => hx (hi'.injective e)]
    refine ⟨h, continuous_iff_continuousAt.2 fun a => ?_, hhi, hmem, k, hk, hne⟩
    by_cases ha : a = i 0
    · subst ha
      rw [← hi.continuousAt_iff, show h ∘ i = i' from funext hhi]
      exact hi'.continuous.continuousAt
    · have hO : IsOpen ({i 0}ᶜ : Set A.carrier) := isOpen_compl_singleton
      refine ContinuousAt.congr ?_ (eventuallyEq_of_mem (hO.mem_nhds ha)
        fun b hb => (hne b hb).symm)
      refine ContinuousOn.continuousAt ?_ (hO.mem_nhds ha)
      refine (continuousOn_iff_continuous_domRestrict.2 hke.continuous).comp
        (continuousOn_iff_continuous_domRestrict.2 hj.continuous) fun b hb => ?_
      rw [hjW', ← hjW]
      exact mem_image_of_mem j hb
  obtain ⟨h, hc, hhi, hhj, k, hk, hhk⟩ := build hi hj hjW hjκ hi' hj' hjW' hjκ'
  obtain ⟨h', hc', hhi', hhj', -⟩ := build hi' hj' hjW' hjκ' hi hj hjW hjκ
  have back : ∀ {A A' : OrientedManifold.{u} 3} {i : E3 → A.carrier} {j : A.carrier → M.carrier}
      {i' : E3 → A'.carrier} {j' : A'.carrier → M.carrier} {h : A.carrier → A'.carrier}
      {h' : A'.carrier → A.carrier}, IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict j) →
      (∀ x, h (i x) = i' x) → (∀ a, a ≠ i 0 → h a ≠ i' 0 ∧ j' (h a) = j a) →
      (∀ x, h' (i' x) = i x) → (∀ a, a ≠ i' 0 → h' a ≠ i 0 ∧ j (h' a) = j' a) →
      ∀ a, h' (h a) = a := by
    intro A A' i j i' j' h h' hj h1 h2 h3 h4 a
    by_cases ha : a = i 0
    · subst ha; rw [h1, h3]
    · obtain ⟨hne, he⟩ := h2 a ha
      obtain ⟨hne', he'⟩ := h4 _ hne
      exact congrArg Subtype.val (hj.injective (a₁ := ⟨_, hne'⟩) (a₂ := ⟨a, ha⟩) (he'.trans he))
  let e : A.carrier ≃ₜ A'.carrier :=
    { toFun := h
      invFun := h'
      left_inv := back hj hhi hhj hhi' hhj'
      right_inv := back hj' hhi' hhj' hhi hhj
      continuous_toFun := hc
      continuous_invFun := hc' }
  have hA := A.isTopologicalManifold
  have hA' := A'.isTopologicalManifold
  have hM := M.isTopologicalManifold
  have := hA.t2Space
  have := hA'.t2Space
  have := hM.t2Space
  have := regularSpace_of_manifold hA
  have := regularSpace_of_manifold hA'
  have hoff : ∀ a, a ≠ i 0 → a ∈ manifoldInterior 3 A.carrier →
      Carries (localClass A.orientation) (localClass A'.orientation) h a := by
    intro a ha hai
    obtain ⟨hne, he⟩ := hhj a ha
    have hopen : IsOpenEmbedding (({i 0}ᶜ : Set A.carrier).domRestrict h) :=
      e.isOpenEmbedding.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    have hai' := (mem_manifoldInterior_iff_of_embedding isOpen_compl_singleton hopen ha).2 hai
    have c₁ := (preservesOn_iff hA hM isOpen_compl_singleton hj).1 hp a ha hai
    have c₂ := (preservesOn_iff hA' hM isOpen_compl_singleton hj').1 hp' _ hne hai'
    have c₃ : Carries (localClass M.orientation) (localClass A'.orientation) k (j' (h a)) :=
      Carries.of_comp isOpen_compl_singleton hne hj' c₂ ((Carries.self _ _).congr (by
        filter_upwards [isOpen_compl_singleton.mem_nhds hne] with b hb
        exact (hk b hb).symm))
    rw [he] at c₃
    exact (c₁.comp c₃).congr (by
      filter_upwards [isOpen_compl_singleton.mem_nhds ha] with b hb
      exact (hhk b hb).symm)
  refine ⟨e, hhi, fun a ha => (hhj a ha).2, (preservesOn_iff hA hA' isOpen_univ
    (e.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)).2 fun a _ hai => ?_⟩
  by_cases ha : a = i 0
  · obtain ⟨x, hx⟩ := exists_ne (0 : E3)
    have hsub : range i ⊆ manifoldInterior 3 A.carrier :=
      range_subset_iff.2 (mem_manifoldInterior_of_chart hi)
    have hxne : i x ≠ i 0 := fun h => hx (hi.injective h)
    refine carries_of_carries ((isFamilyOn_localClass A.orientation hA).mono hi.isOpen_range hsub)
      (isFamilyOn_localClass A'.orientation hA') (isPreconnected_range hi.continuous)
      (e.isOpenEmbedding.comp hi.isOpen_range.isOpenEmbedding_subtypeVal) ?_ (mem_range_self x)
      (hoff _ hxne (hsub (mem_range_self x))) (ha ▸ mem_range_self 0)
    rintro _ ⟨y, rfl⟩
    show h (i y) ∈ _
    rw [hhi]
    exact mem_manifoldInterior_of_chart hi' y
  · exact hoff a ha hai

end Capped

end KneserMilnor
