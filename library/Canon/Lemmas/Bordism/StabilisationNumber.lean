/-
Stably diffeomorphic bordisms which need two copies of S² × S².
-/
import Canon.Lemmas.Supplements.Bordism.StablyNotDiffeomorphic

/-!
# The number of copies in a stable diffeomorphism

Write `Vₖ` for the 4-sphere with `k` copies of `S² × S²`.  The closed manifolds `V₂ ⊔ V₂` and
`S⁴ ⊔ V₄` become diffeomorphic after two sums with `S² × S²`, and not after one: a sum changes the
difference of the Euler characteristics of the two components by two, and the differences are zero
and eight.

## Main results

* `BordismB.IsStabilisation.exists_isClopen`: the components of a stabilisation of a manifold with
  two components.
* `BordismB.exists_isStablyDiffeomorphic_two_le`: stably diffeomorphic closed manifolds for which
  one copy is not enough.
-/

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {A B : ClosedOrientedManifold 3}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' : BordismB A B}

/-- A set that is open and closed and its complement share out the Euler characteristic. -/
theorem eulerCharacteristic_eq_add_compl (W : BordismB A B) {C : Set W.carrier} (hC : IsClopen C) :
    eulerCharacteristic W.carrier = eulerCharacteristic C + eulerCharacteristic ↥Cᶜ := by
  obtain ⟨N, hN⟩ := W.exists_isHomologyFinite
  have : IsEmpty ↥(C ∩ Cᶜ) := ⟨fun z => z.2.2 z.2.1⟩
  have : IsEmpty ↥(Cᶜ ∩ C) := ⟨fun z => z.2.1 z.2.2⟩
  have h : interior C ∪ interior Cᶜ = univ := by
    rw [hC.isOpen.interior_eq, hC.compl.isOpen.interior_eq, union_compl_self]
  rw [(IsHomologyFinite.of_cover C Cᶜ h
    (.left_of_cover h hN (isHomologyFinite_of_isEmpty.mono N.zero_le))
    (.left_of_cover (union_comm _ _ ▸ h) hN (isHomologyFinite_of_isEmpty.mono N.zero_le))
    (isHomologyFinite_of_isEmpty.mono N.zero_le)).2,
    eulerCharacteristic_of_isEmpty (X := ↥(C ∩ Cᶜ)), sub_zero]

/-- A sum formed in one of the two components of a manifold has two components, and one of them
is the component which the ball does not meet. -/
theorem IsSumData.exists_isClopen {o : Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier} {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier}
    {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier} [ConnectedSpace S.carrier]
    (h : IsSumData o S W W' i₁ i₂ j₁ j₂) {C : Set W.carrier} (hC : IsClopen C)
    (h₁ : IsConnected C) (h₂ : IsConnected Cᶜ) (h0 : i₁ 0 ∈ C) :
    ∃ D : Set W'.carrier, IsClopen D ∧ IsConnected D ∧ IsConnected Dᶜ ∧ Nonempty (↥Cᶜ ≃ₜ ↥Dᶜ) := by
  have e₁ := isOpenEmbedding_off_point h.smooth₁ h.injOn₁
  have e₂ := isOpenEmbedding_off_point h.smooth₂ h.injOn₂
  have hi := IsOpenEmbedding.of_continuous_injective_isOpenMap h.left.contMDiff.continuous
    h.left_inj h.left.isOpenMap
  have hi' := IsOpenEmbedding.of_continuous_injective_isOpenMap h.right.contMDiff.continuous
    h.right_inj h.right.isOpenMap
  have hsub : ∀ v, i₁ v ∈ C := fun v =>
    (isPreconnected_range hi.continuous).subset_isClopen hC ⟨i₁ 0, ⟨0, rfl⟩, h0⟩ ⟨v, rfl⟩
  have hne : Cᶜ ⊆ {i₁ 0}ᶜ := fun x hx e => hx (e ▸ h0)
  have hj₁ : ContinuousOn j₁ {i₁ 0}ᶜ := continuousOn_iff_continuous_domRestrict.2 e₁.continuous
  have hj₂ : ContinuousOn j₂ {i₂ 0}ᶜ := continuousOn_iff_continuous_domRestrict.2 e₂.continuous
  have ho {O : Set W.carrier} (hO : IsOpen O) (hs : O ⊆ {i₁ 0}ᶜ) : IsOpen (j₁ '' O) := by
    have := e₁.isOpenMap _ (hO.preimage continuous_subtype_val)
    rwa [show (fun x : ↥({i₁ 0}ᶜ : Set W.carrier) => j₁ x) = j₁ ∘ Subtype.val from rfl,
      image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hs] at this
  have hD : (j₁ '' Cᶜ)ᶜ = j₁ '' (C \ {i₁ 0}) ∪ j₂ '' {i₂ 0}ᶜ := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ | hz' := h.cover.superset (mem_univ z)
      · exact .inl ⟨x, ⟨by_contra fun hC => hz ⟨x, hC, rfl⟩, hx⟩, rfl⟩
      · exact .inr hz'
    · rintro (⟨x, hx, rfl⟩ | hz) ⟨y, hy, e⟩
      · exact hy (h.injOn₁ (hne hy) hx.2 e ▸ hx.1)
      · obtain ⟨_, ⟨v, hv, rfl⟩, e'⟩ := h.inter.subset ⟨⟨y, hne hy, e⟩, hz⟩
        exact hy (h.injOn₁ (hne hy) (fun e => hv (h.left_inj e)) (e.trans e'.symm) ▸ hsub v)
  refine ⟨(j₁ '' Cᶜ)ᶜ, ⟨(ho hC.compl.isOpen hne).isClosed_compl, ?_⟩, ?_, ?_, ?_⟩
  · rw [hD]
    refine (ho (hC.isOpen.sdiff isClosed_singleton) fun x hx => hx.2).union ?_
    have := e₂.isOpen_range
    rwa [← image_eq_range] at this
  · have : ConnectedSpace C := Subtype.connectedSpace h₁
    let i : EuclideanSpace ℝ (Fin 4) → C := fun v => ⟨i₁ v, hsub v⟩
    have hic : IsOpenEmbedding i := .of_comp i hC.isOpen.isOpenEmbedding_subtypeVal hi
    have hp := (TopManifold.isPreconnected_compl_centre (by simp) hic).image Subtype.val
      continuous_subtype_val.continuousOn
    have hpe : Subtype.val '' ({i 0}ᶜ : Set C) = C \ {i₁ 0} := by
      ext x
      simp [i]
    have hm := h.inter.superset ⟨_, ⟨EuclideanSpace.single 0 1, by simp, rfl⟩, rfl⟩
    rw [hD]
    refine ⟨⟨_, .inr hm.2⟩, IsPreconnected.union _ ?_ hm.2
      ((hpe ▸ hp).image j₁ (hj₁.mono fun x hx => hx.2))
      ((TopManifold.isPreconnected_compl_centre (by simp) hi').image j₂ hj₂)⟩
    exact ⟨_, ⟨hsub _, fun e => by simpa using h.left_inj e⟩, rfl⟩
  · rw [compl_compl]
    exact h₂.image j₁ (hj₁.mono hne)
  · rw [compl_compl]
    have := (e₁.isEmbedding.comp (IsEmbedding.inclusion hne)).toHomeomorph
    refine ⟨this.trans (Homeomorph.setCongr ?_)⟩
    rw [image_eq_range]
    rfl

/-- A sum of a manifold with two components and `S² × S²` has two components, and the difference
of their Euler characteristics changes by two. -/
theorem IsSphereProductSum.exists_isClopen (h : W.IsSphereProductSum W') {C : Set W.carrier}
    (hC : IsClopen C) (h₁ : IsConnected C) (h₂ : IsConnected Cᶜ) :
    ∃ D : Set W'.carrier, IsClopen D ∧ IsConnected D ∧ IsConnected Dᶜ ∧
      |eulerCharacteristic D - eulerCharacteristic ↥Dᶜ -
        (eulerCharacteristic C - eulerCharacteristic ↥Cᶜ)| ≤ 2 := by
  have hW := W.eulerCharacteristic_eq_add_compl hC
  have hχ := h.eulerCharacteristic_eq
  obtain ⟨S, ψ, -, hs⟩ := h
  have := Manifold.connectedSpace_sphere 2
  have : ConnectedSpace S.carrier := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  by_cases h0 : i₁ 0 ∈ C
  · obtain ⟨D, hD, d₁, d₂, ⟨e⟩⟩ := hd.exists_isClopen hC h₁ h₂ h0
    have hW' := W'.eulerCharacteristic_eq_add_compl hD
    have he := eulerCharacteristic_eq_of_homeomorph e
    exact ⟨D, hD, d₁, d₂, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · obtain ⟨D, hD, d₁, d₂, ⟨e⟩⟩ := hd.exists_isClopen hC.compl h₂ (by rwa [compl_compl]) h0
    have hW' := W'.eulerCharacteristic_eq_add_compl hD
    have he := eulerCharacteristic_eq_of_homeomorph e
    refine ⟨Dᶜ, hD.compl, d₂, by rwa [compl_compl], ?_⟩
    rw [compl_compl] at he ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A stabilisation of a manifold with two components has two components, and each copy of
`S² × S²` changes the difference of their Euler characteristics by two. -/
theorem IsStabilisation.exists_isClopen {C : Set W.carrier} (hC : IsClopen C)
    (h₁ : IsConnected C) (h₂ : IsConnected Cᶜ) :
    ∀ {n : ℕ} {V : BordismB A B}, IsStabilisation n W V →
      ∃ D : Set V.carrier, IsClopen D ∧ IsConnected D ∧ IsConnected Dᶜ ∧
        |eulerCharacteristic D - eulerCharacteristic ↥Dᶜ -
          (eulerCharacteristic C - eulerCharacteristic ↥Cᶜ)| ≤ 2 * n
  | 0, V, ⟨ψ, _⟩ => by
    let φ : W.carrier ≃ₜ V.carrier := ψ.toHomeomorph
    have hc : φ '' Cᶜ = (φ '' C)ᶜ := image_compl_eq φ.bijective
    refine ⟨φ '' C, ⟨φ.isClosed_image.2 hC.1, φ.isOpen_image.2 hC.2⟩,
      h₁.image _ φ.continuous.continuousOn, hc ▸ h₂.image _ φ.continuous.continuousOn, ?_⟩
    rw [← hc, ← eulerCharacteristic_eq_of_homeomorph (φ.image C),
      ← eulerCharacteristic_eq_of_homeomorph (φ.image Cᶜ)]
    simp
  | n + 1, V, ⟨U, hU, hUV⟩ => by
    obtain ⟨E, hE, e₁, e₂, he⟩ := IsStabilisation.exists_isClopen hC h₁ h₂ hU
    obtain ⟨D, hD, d₁, d₂, hd⟩ := hUV.exists_isClopen hE e₁ e₂
    refine ⟨D, hD, d₁, d₂, (abs_sub_le _ _ _).trans ((add_le_add hd he).trans ?_)⟩
    push_cast
    linarith

/-- The two components of a stabilisation of a disjoint union of connected manifolds. -/
theorem IsStabilisation.exists_isClopen_sum {A' B' : ClosedOrientedManifold 3}
    {X : BordismB A B} {Y : BordismB A' B'} [ConnectedSpace X.carrier] [ConnectedSpace Y.carrier]
    {n : ℕ} {V : BordismB (A.sum A') (B.sum B')} (h : IsStabilisation n (X.sum Y) V) :
    ∃ D : Set V.carrier, IsClopen D ∧ IsConnected D ∧ IsConnected Dᶜ ∧
      |eulerCharacteristic D - eulerCharacteristic ↥Dᶜ -
        (eulerCharacteristic X.carrier - eulerCharacteristic Y.carrier)| ≤ 2 * n := by
  let C : Set (X.carrier ⊕ Y.carrier) := range Sum.inl
  have hc : range Sum.inr = Cᶜ := compl_range_inl.symm
  have e₁ : X.carrier ≃ₜ C := IsEmbedding.inl.toHomeomorph
  have e₂ : Y.carrier ≃ₜ ↥Cᶜ := IsEmbedding.inr.toHomeomorph.trans (Homeomorph.setCongr hc)
  rw [eulerCharacteristic_eq_of_homeomorph e₁, eulerCharacteristic_eq_of_homeomorph e₂]
  exact h.exists_isClopen isClopen_range_inl (isConnected_range continuous_inl)
    (hc ▸ isConnected_range continuous_inr)

/-- In a space with two components, a connected set that is open and closed is one of them. -/
theorem eq_or_eq_compl_of_isClopen {X : Type*} [TopologicalSpace X] {C D : Set X}
    (hC : IsClopen C) (h₁ : IsConnected C) (h₂ : IsConnected Cᶜ) (hD : IsClopen D)
    (d₁ : IsConnected D) : D = C ∨ D = Cᶜ := by
  by_cases h : (C ∩ D).Nonempty
  · exact .inl ((d₁.isPreconnected.subset_isClopen hC (inter_comm C D ▸ h)).antisymm
      (h₁.isPreconnected.subset_isClopen hD h))
  · have hs : D ⊆ Cᶜ := fun x hx hc => h ⟨x, hc, hx⟩
    obtain ⟨x, hx⟩ := d₁.nonempty
    exact .inr (hs.antisymm (h₂.isPreconnected.subset_isClopen hD ⟨x, hs hx, hx⟩))

/-- **One copy of `S² × S²` is not always enough**: some closed four-manifolds are stably
diffeomorphic, and all the stable diffeomorphisms between them use two copies or more. -/
theorem exists_isStablyDiffeomorphic_two_le :
    ∃ (A B : ClosedOrientedManifold 3) (W W' : BordismB A B), W.IsStablyDiffeomorphic W' ∧
      ∀ (n : ℕ) (V V' : BordismB A B), IsStabilisation n W V → IsStabilisation n W' V' →
        V.Equiv V' → 2 ≤ n := by
  have next (V : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
      [ConnectedSpace V.carrier] : ∃ V' : BordismB (ClosedOrientedManifold.empty 3)
        (ClosedOrientedManifold.empty 3), ConnectedSpace V'.carrier ∧ V.IsSphereProductSum V' := by
    obtain ⟨V', h⟩ := exists_isSphereProductSum V (x := Classical.arbitrary _)
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.2
        (notMem_boundary_of_closed V _))
    exact ⟨V', h.connectedSpace, h⟩
  have : ConnectedSpace (sphere 3).carrier := Manifold.connectedSpace_sphere 4
  obtain ⟨V₁, _, h₁⟩ := next (sphere 3)
  obtain ⟨V₂, _, h₂⟩ := next V₁
  obtain ⟨V₃, _, h₃⟩ := next V₂
  obtain ⟨V₄, _, h₄⟩ := next V₃
  refine ⟨_, _, V₂.sum V₂, (sphere 3).sum V₄, ⟨2, V₄.sum V₂, V₂.sum V₄,
    ⟨_, ⟨_, Equiv.refl _, h₃.sum_right V₂⟩, h₄.sum_right V₂⟩,
    ⟨_, ⟨_, Equiv.refl _, h₁.sum_right V₄⟩, h₂.sum_right V₄⟩, Diffeomorph.sumComm _ _ _ _,
      Manifold.Orientation.preserves_sumSwap _ _,
      ⟨1, one_pos, fun p => ?_⟩, ⟨1, one_pos, fun p => ?_⟩⟩, ?_⟩
  · rcases p.2 with a | a <;> exact isEmptyElim a
  · rcases p.2 with a | a <;> exact isEmptyElim a
  · intro n V V' hV hV' he
    obtain ⟨D, hD, d₁, d₂, hd⟩ := hV.exists_isClopen_sum
    obtain ⟨D', hD', d₁', d₂', hd'⟩ := hV'.exists_isClopen_sum
    obtain ⟨E, hE, e₁, e₂, hE'⟩ := IsStabilisation.exists_isClopen hD d₁ d₂ (n := 0) he
    have χ₁ := h₁.eulerCharacteristic_eq
    have χ₂ := h₂.eulerCharacteristic_eq
    have χ₃ := h₃.eulerCharacteristic_eq
    have χ₄ := h₄.eulerCharacteristic_eq
    rw [abs_le] at hd hd' hE'
    obtain rfl | rfl := eq_or_eq_compl_of_isClopen hD' d₁' d₂' hE e₁
    · push_cast at *
      omega
    · rw [compl_compl] at hE'
      push_cast at *
      omega

end BordismB
