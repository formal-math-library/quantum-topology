import Canon.QuantumTeichmuller.InnerChekhovFock
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.FareySet.FlipUnique

/-!
# The edges that can be exchanged

An edge of an ideal triangulation can be exchanged exactly when it separates two different
faces: it is an inner edge, and no face has two of its sides on it, that is, there is no corner
of a face between the edge and itself. For the dual three-valent graph this says that the dual
edge has two distinct endpoints.

## Main results

* `FareySet.IdealTriangulation.exists_isFlip_of_isInnerEdge`: an inner edge with no corner
  between it and itself can be exchanged.
* `FareySet.IdealTriangulation.isInnerEdge_of_isFlip`,
  `FareySet.IdealTriangulation.cornerCount_self_of_isFlip`: an edge that can be exchanged is an
  inner edge with no corner between it and itself.
* `FareySet.IdealTriangulation.exists_isFlip_iff`: the two conditions are equivalent.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {C : Type*} [CircularOrder C] {G : Type*} [Group G]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- If no corner of a face lies between the edge `α` and itself, no triple of cusps is such a
corner. -/
theorem cornerSet_self_eq_empty (T : IdealTriangulation G p cusp ι) {α : ι}
    (h0 : T.cornerCount α α = 0) : T.cornerSet α α = ∅ := by
  have := T.isFareyAction
  have hfin := T.finite_image_cornerSet α α
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hpos : 0 < T.cornerCount α α :=
    (Set.ncard_pos hfin).mpr ⟨_, Set.mem_image_of_mem _ hx⟩
  omega

/-- An inner edge with no corner of a face between it and itself, that is, an edge that
separates two different faces, can be exchanged. -/
theorem exists_isFlip_of_isInnerEdge (T : IdealTriangulation G p cusp ι) {α : ι}
    (hi : T.IsInnerEdge α) (h0 : T.cornerCount α α = 0) :
    ∃ Tα : IdealTriangulation G p cusp ι, T.IsFlip Tα α := by
  have := T.isFareyAction
  have hempty := T.cornerSet_self_eq_empty h0
  obtain ⟨s, hs⟩ := T.exists_label_eq α
  induction s using Sym2.ind with
  | _ a b =>
    have hba : T.label s(b, a) = some α := by rw [Sym2.eq_swap]; exact hs
    have hedge : T.IsEdge s(a, b) := T.isEdge_of_label_eq_some hs
    obtain ⟨c, hc⟩ := hi a b hs
    obtain ⟨c', hc'⟩ := hi b a hba
    obtain ⟨v₃, f1, e23, e34⟩ := T.exists_face hedge hc
    obtain ⟨v₁, f2, e41, e12⟩ := T.exists_face (T.isEdge_comm.mp hedge) hc'
    have s13 : sbtw v₁ a v₃ := by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
      have := hbot v₁
      have := hbot v₃
      have := hbot b
      simp only [hL] at *
      grind
    have s31 : sbtw v₃ b v₁ := by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
      have := hbot v₁
      have := hbot v₃
      have := hbot b
      simp only [hL] at *
      grind
    have hnot : ∀ v x y : C, sbtw v x y → T.label s(v, x) = some α → T.label s(v, y) = some α →
        T.IsEdge s(x, y) → False := fun v x y h1 h2 h3 h4 => by
      have hmem : (v, x, y) ∈ T.cornerSet α α := ⟨h1, h2, h3, h4⟩
      rw [hempty] at hmem
      exact hmem
    have h₁ : T.label s(v₁, a) ≠ some α := fun h =>
      hnot a b v₁ (sbtw_cyclic_right f2) hs (by rw [Sym2.eq_swap]; exact h) e41
    have h₂ : T.label s(a, v₃) ≠ some α := fun h => hnot a v₃ b f1 h hs e34
    have h₃ : T.label s(v₃, b) ≠ some α := fun h =>
      hnot b a v₃ (sbtw_cyclic_right f1) hba (by rw [Sym2.eq_swap]; exact h) e23
    have h₄ : T.label s(b, v₁) ≠ some α := fun h => hnot b v₁ a f2 h hba e12
    obtain ⟨Tα, hf, -⟩ := IsLiftedSquare.exists_isFlip
      (T := T) (v₁ := v₁) (v₂ := a) (v₃ := v₃) (v₄ := b)
      ⟨s13, s31, e12, e23, e34, e41, hedge⟩ hs h₁ h₂ h₃ h₄
    exact ⟨Tα, hf⟩

/-- An edge that can be exchanged is an inner edge. -/
theorem isInnerEdge_of_isFlip {T T' : IdealTriangulation G p cusp ι} {α : ι} (hf : T.IsFlip T' α) :
    T.IsInnerEdge α := by
  have := T.isFareyAction
  intro a b hab
  obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare hab
  exact ⟨v₃, hq.sbtw_faces.1⟩

/-- No corner of a face lies between an edge that can be exchanged and itself: the two faces
along the edge are different. -/
theorem cornerCount_self_of_isFlip {T T' : IdealTriangulation G p cusp ι} {α : ι}
    (hf : T.IsFlip T' α) : T.cornerCount α α = 0 := by
  have := T.isFareyAction
  have hempty : T.cornerSet α α = ∅ := by
    ext ⟨v, x, y⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare h2
    obtain ⟨n1, -, -, -⟩ := hf.label_side_ne hq h2
    obtain ⟨-, f2⟩ := hq.sbtw_faces
    obtain ⟨-, -, e12, -, -, e41, hd⟩ := hq
    have hxv : T.IsEdge s(x, v) := by rw [Sym2.eq_swap]; exact hd
    have hyv : T.IsEdge s(y, v) := by
      rw [Sym2.eq_swap]; exact T.isEdge_of_label_eq_some h3
    have hy : y = v₁ := T.face_unique (sbtw_cyclic_left h1) f2 h4 hyv e41 e12
    subst hy
    exact n1 (by rw [Sym2.eq_swap]; exact h3)
  unfold cornerCount
  rw [hempty, Set.image_empty, Set.ncard_empty]

/-- An edge of an ideal triangulation can be exchanged exactly when it is an inner edge with no
corner of a face between it and itself, that is, when it separates two different faces. -/
theorem exists_isFlip_iff (T : IdealTriangulation G p cusp ι) (α : ι) :
    (∃ Tα : IdealTriangulation G p cusp ι, T.IsFlip Tα α) ↔
      T.IsInnerEdge α ∧ T.cornerCount α α = 0 :=
  ⟨fun ⟨_, hf⟩ => ⟨isInnerEdge_of_isFlip hf, cornerCount_self_of_isFlip hf⟩,
    fun ⟨hi, h0⟩ => T.exists_isFlip_of_isInnerEdge hi h0⟩

end IdealTriangulation

end FareySet
