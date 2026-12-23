/-
Existence of prime decompositions from a bound on non-planar parts.
-/
import Canon.Bridge.Proofs.KneserMilnor.Families
import Canon.Bridge.Proofs.KneserMilnor.TopSums
import Canon.TopManifold.PrimeDecomposition

/-!
# Decompositions into as many summands as possible

The summands of a compact connected sum are compact and connected.  A list of summands other than
the sphere gives as many non-planar parts as it is long, so where these are bounded a longest
list exists; all its members are prime, by associativity.

* `KneserMilnor.compactSpace_connectedSpace_summands`
* `KneserMilnor.hasNonplanarParts_of_iterated`
* `KneserMilnor.exists_prime_decomposition`
-/

open Set Metric Topology Function TopManifold

noncomputable section

universe u

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S4 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Summand

variable {N K M : Type*} [TopologicalSpace N] [TopologicalSpace K] [TopologicalSpace M]
  [T2Space N] [T2Space K] [T2Space M] {i₁ : E3 → N} {i₂ : E3 → K} {j₁ : N → M} {j₂ : K → M}

omit [T2Space N] [T2Space M] in
/-- The first summand of a compact connected sum is compact. -/
theorem compactSpace_left [CompactSpace M]
    (hi₁ : IsOpenEmbedding i₁) (hi₂ : IsOpenEmbedding i₂)
    (hj₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set N).domRestrict j₁))
    (hj₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set K).domRestrict j₂))
    (hcover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ)
    (hinter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ))
    (hglue : ∀ x : E3, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))) :
    CompactSpace N := by
  have hj₁i : InjOn j₁ {i₁ 0}ᶜ := injOn_iff_injective.2 hj₁.injective
  have hsub : ∀ {r : ℝ}, 0 < r → (i₁ '' ball 0 r)ᶜ ⊆ ({i₁ 0}ᶜ : Set N) := fun hr x hx h ↦
    hx ⟨0, mem_ball_self hr, h.symm⟩
  -- the part outside the ball is a closed set of the sum
  have hsub₂ : (i₂ '' closedBall 0 1)ᶜ ⊆ ({i₂ 0}ᶜ : Set K) := fun x hx h ↦
    hx ⟨0, mem_closedBall_self zero_le_one, h.symm⟩
  have hcl : IsClosed (j₁ '' (i₁ '' ball 0 1)ᶜ) := by
    rw [← isOpen_compl_iff, show (j₁ '' (i₁ '' ball 0 1)ᶜ)ᶜ = j₂ '' (i₂ '' closedBall 0 1)ᶜ
      from ?_]
    · exact isOpen_image_of_domRestrict hj₂ hsub₂
        ((isCompact_closedBall 0 1).image hi₂.continuous).isClosed.isOpen_compl
    ext y
    constructor
    · intro hy
      rcases hcover.superset (mem_univ y) with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨x, hx, rfl⟩ : a ∈ i₁ '' ball 0 1 := by
          by_contra h
          exact hy ⟨a, h, rfl⟩
        have hx0 : x ≠ 0 := fun h ↦ ha (by rw [h]; rfl)
        refine ⟨_, fun ⟨z, hz, e⟩ ↦ ?_, (hglue x hx0).symm⟩
        rw [hi₂.injective e, mem_closedBall_zero_iff, Manifold3.norm_inversion_zero_one,
          div_le_iff₀ (norm_pos_iff.2 hx0)] at hz
        linarith [mem_ball_zero_iff.1 hx]
      · refine ⟨b, fun ⟨x, hx, e⟩ ↦ hy ?_, rfl⟩
        subst e
        have hx0 : x ≠ 0 := fun h ↦ hb (by rw [h]; rfl)
        refine ⟨i₁ (EuclideanGeometry.inversion 0 1 x), fun ⟨z, hz, e⟩ ↦ ?_, ?_⟩
        · rw [hi₁.injective e, mem_ball_zero_iff, Manifold3.norm_inversion_zero_one,
            div_lt_iff₀ (norm_pos_iff.2 hx0)] at hz
          linarith [mem_closedBall_zero_iff.1 hx]
        · rw [hglue _ (Manifold3.inversion_zero_one_ne_zero hx0),
            EuclideanGeometry.inversion_inversion _ one_ne_zero]
    · rintro ⟨b, hb, rfl⟩ ⟨a, ha, e⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hinter.subset
        ⟨⟨a, hsub one_pos ha, rfl⟩, b, hsub₂ hb, e.symm⟩
      obtain rfl := hj₁i (show i₁ x ∈ ({i₁ 0}ᶜ : Set N) from fun h ↦ hx (hi₁.injective h))
        (hsub one_pos ha) hxe
      rw [hglue x hx] at e
      obtain rfl := (injOn_iff_injective.2 hj₂.injective)
        (show i₂ _ ∈ ({i₂ 0}ᶜ : Set K) from fun h ↦
          Manifold3.inversion_zero_one_ne_zero hx (hi₂.injective h)) (hsub₂ hb) e
      refine hb ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rw [Manifold3.norm_inversion_zero_one, div_le_iff₀ (norm_pos_iff.2 hx)]
      linarith [not_lt.1 fun h ↦ ha ⟨x, mem_ball_zero_iff.2 h, rfl⟩]
  have hK : IsCompact (i₁ '' ball 0 1)ᶜ := by
    have h := (hj₁.isEmbedding.isInducing.isCompact_preimage' hcl.isCompact (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, hsub one_pos ha⟩, rfl⟩)).image continuous_subtype_val
    convert h using 1
    ext a
    constructor
    · exact fun ha ↦ ⟨⟨a, hsub one_pos ha⟩, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨⟨b, hb⟩, ⟨a', ha', e⟩, rfl⟩
      rwa [hj₁i (hsub one_pos ha') hb e] at ha'
  refine ⟨(hK.union ((isCompact_closedBall 0 1).image hi₁.continuous)).of_isClosed_subset
    isClosed_univ fun a _ ↦ ?_⟩
  by_cases h : a ∈ i₁ '' ball 0 1
  · exact Or.inr (image_mono ball_subset_closedBall h)
  · exact Or.inl h

end Summand

/-- The summands of a compact connected sum are compact and connected. -/
theorem compactSpace_connectedSpace_summands {N K M : OrientedManifold.{u} 3}
    [CompactSpace M.carrier] [ConnectedSpace M.carrier] (h : IsConnectedSum N K M) :
    (CompactSpace N.carrier ∧ ConnectedSpace N.carrier) ∧
      CompactSpace K.carrier ∧ ConnectedSpace K.carrier := by
  obtain ⟨hc₁, hc₂⟩ := connectedSpace_summands_of_isConnectedSum h
  obtain ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, -, -, hcover, hinter, hglue⟩ := h
  have := N.isTopologicalManifold.2.1
  have := K.isTopologicalManifold.2.1
  have := M.isTopologicalManifold.2.1
  have hglue' : ∀ x : E3, x ≠ 0 → j₂ (i₂ x) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 x)) :=
    fun x hx ↦ by rw [hglue _ (Manifold3.inversion_zero_one_ne_zero hx),
      EuclideanGeometry.inversion_inversion _ one_ne_zero]
  refine ⟨⟨compactSpace_left hi₁ hi₂ hj₁ hj₂ hcover hinter hglue, hc₁⟩,
    compactSpace_left hi₂ hi₁ hj₂ hj₁ (by rwa [union_comm]) ?_ hglue', hc₂⟩
  rw [inter_comm, hinter]
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, Manifold3.inversion_zero_one_ne_zero hx, rfl⟩, (hglue x hx).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, Manifold3.inversion_zero_one_ne_zero hx, rfl⟩, (hglue' x hx).symm⟩

/-- A list of summands other than the sphere gives as many non-planar parts. -/
theorem hasNonplanarParts_of_iterated : ∀ (L : List (OrientedManifold.{u} 3))
    (M : OrientedManifold.{u} 3), CompactSpace M.carrier → ConnectedSpace M.carrier → L ≠ [] →
      (∀ P ∈ L, ¬Nonempty (P.carrier ≃ₜ S4)) → IsIteratedConnectedSum L M →
      (∃ i : E3 → M.carrier, IsOpenEmbedding i) → HasNonplanarParts M.carrier L.length
  | [], _, _, _, h, _, _, _ => absurd rfl h
  | [N], M, hc, hcc, _, hns, ⟨e, _⟩, ⟨i, hi⟩ => by
    have := M.isTopologicalManifold.2.1
    exact hasNonplanarParts_one (fun ⟨φ⟩ ↦ hns N (by simp) ⟨e.trans φ⟩) hi
  | N :: N' :: L, M, hc, hcc, _, hns, ⟨K, hK, hsum⟩, _ => by
    obtain ⟨⟨hNc, hNcc⟩, hKc, hKcc⟩ := compactSpace_connectedSpace_summands hsum
    obtain ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, -, -, hcover, hinter, hglue⟩ := hsum
    have := N.isTopologicalManifold.2.1
    have := K.isTopologicalManifold.2.1
    have := K.isTopologicalManifold.1
    have := M.isTopologicalManifold.2.1
    exact (hasNonplanarParts_of_iterated (N' :: L) K hKc hKcc (List.cons_ne_nil _ _)
      (fun P hP ↦ hns P (List.mem_cons_of_mem _ hP)) hK ⟨i₂, hi₂⟩).sum
      (hns N (by simp)) hi₁ hi₂ hj₁ hj₂ hcover hinter hglue

/-- A summand which is itself a sum may be replaced in the list by its two summands. -/
theorem isIteratedConnectedSum_split {A B P : OrientedManifold.{u} 3} [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (hP : IsConnectedSum A B P) :
    ∀ (l l' : List (OrientedManifold.{u} 3)) (M : OrientedManifold.{u} 3),
      IsIteratedConnectedSum (l ++ P :: l') M → IsIteratedConnectedSum (l ++ A :: B :: l') M
  | [], [], _, h => ⟨B, homeomorphic_refl B, isConnectedSum_congr_target hP h⟩
  | [], N' :: l', _, ⟨K, hK, hsum⟩ => by
    obtain ⟨Q, hQ, hAQ⟩ := exists_isConnectedSum_assoc hP hsum
    exact ⟨Q, ⟨K, hK, hQ⟩, hAQ⟩
  | [N], l', M, ⟨K, hK, hsum⟩ => ⟨K, isIteratedConnectedSum_split hP [] l' K hK, hsum⟩
  | N :: N' :: l, l', M, ⟨K, hK, hsum⟩ =>
    ⟨K, isIteratedConnectedSum_split hP (N' :: l) l' K hK, hsum⟩

/-- Every member of a list for a compact connected manifold is compact and connected. -/
theorem compactSpace_connectedSpace_of_mem : ∀ (L : List (OrientedManifold.{u} 3))
    (M : OrientedManifold.{u} 3), CompactSpace M.carrier → ConnectedSpace M.carrier →
      IsIteratedConnectedSum L M → ∀ P ∈ L, CompactSpace P.carrier ∧ ConnectedSpace P.carrier
  | [], _, _, _, _, _, h => nomatch h
  | [N], M, _, _, ⟨e, _⟩, P, h => by
    obtain rfl := List.mem_singleton.1 h
    exact ⟨e.symm.compactSpace, e.symm.surjective.connectedSpace e.symm.continuous⟩
  | N :: N' :: L, M, hc, hcc, ⟨K, hK, hsum⟩, P, h => by
    obtain ⟨hN, hKc, hKcc⟩ := compactSpace_connectedSpace_summands hsum
    rcases List.mem_cons.1 h with rfl | h
    · exact hN
    · exact compactSpace_connectedSpace_of_mem (N' :: L) K hKc hKcc hK P h

/-- Where the non-planar parts are bounded, a decomposition into primes exists. -/
theorem exists_prime_decomposition
    (M : OrientedManifold.{u} 3) [CompactSpace M.carrier] [ConnectedSpace M.carrier]
    (hM : ¬Nonempty (M.carrier ≃ₜ S4))
    (hbound : ∃ B : ℕ, ∀ n, HasNonplanarParts M.carrier n → n ≤ B) :
    ∃ L : List (OrientedManifold.{u} 3), L ≠ [] ∧
      (∀ P ∈ L, CompactSpace P.carrier ∧ ConnectedSpace P.carrier ∧
        ¬Nonempty (P.carrier ≃ₜ S4) ∧ IsPrime P) ∧ IsIteratedConnectedSum L M := by
  obtain ⟨B, hB⟩ := hbound
  let S : Set ℕ := {n | ∃ L : List (OrientedManifold.{u} 3), L.length = n ∧ L ≠ [] ∧
    (∀ P ∈ L, ¬Nonempty (P.carrier ≃ₜ S4)) ∧ IsIteratedConnectedSum L M}
  have hne : S.Nonempty :=
    ⟨1, [M], rfl, List.cons_ne_nil _ _, by simpa using hM, homeomorphic_refl M⟩
  have hbdd : BddAbove S := ⟨max 1 B, by
    rintro n ⟨L, rfl, hL, hns, hit⟩
    match L, hit with
    | [], _ => exact absurd rfl hL
    | [_], _ => exact le_max_left _ _
    | N :: N' :: l, ⟨K, hK, hsum⟩ =>
      obtain ⟨i₁, -, j₁, -, hi₁, -, hj₁, -⟩ := id hsum
      refine (hB _ (hasNonplanarParts_of_iterated _ M inferInstance inferInstance hL hns
        ⟨K, hK, hsum⟩ ?_)).trans (le_max_right _ _)
      -- a coordinate ball of the sum
      obtain ⟨r, hr, hr0⟩ : ∃ r : E3 → E3, IsOpenEmbedding r ∧ ∀ x, r x ≠ 0 := by
        obtain ⟨e, he⟩ := exists_ne (0 : E3)
        refine ⟨(OpenPartialHomeomorph.univBall ((2 : ℝ) • e) ‖e‖), ?_, fun x h ↦ ?_⟩
        · exact OpenPartialHomeomorph.isOpenEmbedding _
            (OpenPartialHomeomorph.univBall_source _ _)
        · have hx := (OpenPartialHomeomorph.univBall ((2 : ℝ) • e) ‖e‖).map_source
            (x := x) (by simp)
          rw [OpenPartialHomeomorph.univBall_target _ (norm_pos_iff.2 he), h, mem_ball,
            dist_zero_left, norm_smul] at hx
          norm_num at hx
          linarith [norm_nonneg e]
      have hmem : ∀ x, i₁ (r x) ∈ ({i₁ 0}ᶜ : Set N.carrier) := fun x h ↦
        hr0 x (hi₁.injective h)
      have := N.isTopologicalManifold.2.1
      have hcod : IsOpenEmbedding (codRestrict (fun x ↦ i₁ (r x)) _ hmem) :=
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal.of_comp _ (hi₁.comp hr :)
      exact ⟨fun x ↦ j₁ (i₁ (r x)), (hj₁.comp hcod :)⟩⟩
  obtain ⟨L, hlen, hL, hns, hit⟩ := Nat.sSup_mem hne hbdd
  refine ⟨L, hL, fun P hP ↦ ?_, hit⟩
  obtain ⟨hPc, hPcc⟩ := compactSpace_connectedSpace_of_mem L M inferInstance inferInstance hit P hP
  refine ⟨hPc, hPcc, hns P hP, hPcc, fun A B hA hB hsum ↦ ?_⟩
  by_contra! hAB
  obtain ⟨l, l', rfl⟩ := List.append_of_mem hP
  have hmem : (l ++ A :: B :: l').length ∈ S := ⟨_, rfl, by simp, fun Q hQ ↦ by
    simp only [List.mem_append, List.mem_cons] at hQ
    rcases hQ with h | rfl | rfl | h
    · exact hns Q (List.mem_append_left _ h)
    · exact not_nonempty_iff.2 hAB.1
    · exact not_nonempty_iff.2 hAB.2
    · exact hns Q (List.mem_append_right _ (List.mem_cons_of_mem _ h)),
    isIteratedConnectedSum_split hsum l l' M hit⟩
  have := (le_csSup hbdd hmem).trans_eq hlen.symm
  simp at this

end KneserMilnor
