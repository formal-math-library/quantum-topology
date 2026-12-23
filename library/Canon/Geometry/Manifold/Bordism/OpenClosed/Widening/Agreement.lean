import Canon.Geometry.Manifold.Bordism.OpenClosed

open Set

namespace OpenClosedCobAgreement

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant 2) X]

/-- On a 2-dimensional manifold with faces (each point on exactly as many connected faces as its
index), two faces `F₀, F₁` share no connected face if and only if every point of `F₀ ∩ F₁` has
index 2 and lies on exactly one connected face contained in `F₀` and exactly one contained in
`F₁`, that is, it is an endpoint of both. This recasts condition (2) of a `⟨2⟩`-manifold
(`JanichSurface` of `Canon.Geometry.Manifold.Bordism.OpenClosed`).
Catalogue: qt-def-2-manifold. -/
theorem not_subset_inter_iff
    (hX : ∀ x : X, {F ∈ ChartedSpace.connectedFaces (m := 2) X | x ∈ F}.encard =
      ChartedSpace.cornerIndex (m := 2) x)
    {F₀ F₁ : Set X} (h₀ : ChartedSpace.IsFace (m := 2) X F₀)
    (h₁ : ChartedSpace.IsFace (m := 2) X F₁) :
    (∀ F ∈ ChartedSpace.connectedFaces (m := 2) X, ¬F ⊆ F₀ ∩ F₁) ↔
      ∀ x ∈ F₀ ∩ F₁, ChartedSpace.cornerIndex (m := 2) x = 2 ∧
        {F ∈ ChartedSpace.connectedFaces (m := 2) X | x ∈ F ∧ F ⊆ F₀}.encard = 1 ∧
        {F ∈ ChartedSpace.connectedFaces (m := 2) X | x ∈ F ∧ F ⊆ F₁}.encard = 1 := by
  constructor
  · intro h x hx
    obtain ⟨𝓕₀, h𝓕₀, -, hF₀⟩ := h₀
    obtain ⟨𝓕₁, h𝓕₁, -, hF₁⟩ := h₁
    have hx₀ := hx.1
    have hx₁ := hx.2
    rw [hF₀] at hx₀
    rw [hF₁] at hx₁
    obtain ⟨A, hA, hxA⟩ := hx₀
    obtain ⟨B, hB, hxB⟩ := hx₁
    have hA₀ : A ⊆ F₀ := by rw [hF₀]; exact subset_sUnion_of_mem hA
    have hB₁ : B ⊆ F₁ := by rw [hF₁]; exact subset_sUnion_of_mem hB
    set S₀ := {F ∈ ChartedSpace.connectedFaces (m := 2) X | x ∈ F ∧ F ⊆ F₀}
    set S₁ := {F ∈ ChartedSpace.connectedFaces (m := 2) X | x ∈ F ∧ F ⊆ F₁}
    have hdisj : Disjoint S₀ S₁ :=
      Set.disjoint_left.2 fun C hC₀ hC₁ => h C hC₀.1 (subset_inter hC₀.2.2 hC₁.2.2)
    have hsub : S₀ ∪ S₁ ⊆ {F ∈ ChartedSpace.connectedFaces (m := 2) X | x ∈ F} :=
      union_subset (fun C hC => ⟨hC.1, hC.2.1⟩) (fun C hC => ⟨hC.1, hC.2.1⟩)
    have hle : S₀.encard + S₁.encard ≤ ChartedSpace.cornerIndex (m := 2) x := by
      rw [← encard_union_eq hdisj, ← hX x]
      exact encard_le_encard hsub
    have h2 : ChartedSpace.cornerIndex (m := 2) x ≤ 2 := by
      unfold ChartedSpace.cornerIndex OpenPartialHomeomorph.cornerIndex
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    have ha₁ : 1 ≤ S₀.encard := one_le_encard_iff_nonempty.2 ⟨A, h𝓕₀ hA, hxA, hA₀⟩
    have hb₁ : 1 ≤ S₁.encard := one_le_encard_iff_nonempty.2 ⟨B, h𝓕₁ hB, hxB, hB₁⟩
    have ha : S₀.encard ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (le_self_add.trans hle)
    have hb : S₁.encard ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (le_add_self.trans hle)
    generalize S₀.encard = a at *
    generalize S₁.encard = b at *
    generalize ChartedSpace.cornerIndex (m := 2) x = c at *
    lift a to ℕ using ha
    lift b to ℕ using hb
    norm_cast at *
    omega
  · intro h F hF hsub
    obtain ⟨y, hy, rfl⟩ := hF
    have hyF := hsub (subset_closure (mem_connectedComponentIn hy))
    have h2 := (h y hyF).1
    have hy1 : ChartedSpace.cornerIndex (m := 2) y = 1 := hy
    omega

end OpenClosedCobAgreement
