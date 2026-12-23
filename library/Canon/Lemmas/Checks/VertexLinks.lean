/-
Vertex links are the connected normal surfaces without quadrilaterals.
-/
import Canon.Lemmas.ThreeDIndex.CuspLinkSurface

/-!
# Vertex links

Schleimer introduces the vertex links as the frontiers of small neighbourhoods of the vertices, the
connected normal surfaces without quadrilaterals.  The links of the library, with one triangle at
each vertex of a cusp, are exactly these.
-/

namespace Checks.VertexLinks

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.NormalSurface

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **A normal surface is a vertex link exactly when it is connected and has no
quadrilaterals.** -/
theorem exists_isVertexLink_iff (S : T.NormalSurface) :
    (∃ h, S.IsVertexLink h) ↔ S.IsConnected ∧ ∀ t j, S.quad t j = 0 := by
  classical
  refine ⟨fun ⟨h, hS⟩ => ⟨hS.isConnected, hS.2⟩, fun ⟨hc, hq⟩ => ?_⟩
  -- Without quadrilaterals the innermost triangles at a cusp are glued to each other only.
  let label : Disc T → Set (T.Cusp × ℕ) := fun x => {y | ∃ a, x.2 = (.inl a, y.2) ∧
    T.cuspAt x.1 a = y.1}
  have hdisc : ∀ x, S.HasDisc x → ∃ a, x.2.1 = .inl a ∧ x.2.2 < S.tri x.1 a := by
    rintro ⟨t, a | j, p⟩ hx
    · exact ⟨a, rfl, hx⟩
    · exact absurd hx (by simp [HasDisc, hq])
  obtain ⟨⟨t₀, k, p₀⟩, hx₀⟩ := hc.1
  obtain ⟨a₀, hk, hp₀⟩ := hdisc _ hx₀
  simp only at hk hp₀
  subst hk
  have hlabel : ∀ x, S.HasDisc x → label x = label (t₀, .inl a₀, p₀) := by
    refine fun x hx => S.label_eq_of_isConnected label (fun f c hcf p hp => ?_) hc hx hx₀
    have hcusp : T.cuspAt (T.side (f, false)).1 c = T.cuspAt (T.side (f, true)).1 (T.perm f c) :=
      Quot.sound (a := ((T.side (f, false)).1, c)) ⟨f, rfl, hcf, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.1 hi
    have key : ∀ t b u x, (S.arcDiscs t b u)[i]? = some x → x = (t, .inl u, i) := by
      intro t b u x hx
      simp only [arcDiscs, hq, List.range_zero, List.reverse_nil, ite_self, List.map_nil,
        List.append_nil, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨hv, rfl⟩ := List.getElem?_eq_some_iff.1 hv
      simp
    rw [key _ _ _ _ h₁, key _ _ _ _ h₂]
    ext y
    simp [label, hcusp]
  have hpos : ∀ t a, 0 < S.tri t a → S.tri t a = 1 ∧ T.cuspAt t a = T.cuspAt t₀ a₀ := by
    intro t a ha
    have key : ∀ p, p < S.tri t a → T.cuspAt t₀ a₀ = T.cuspAt t a ∧ p₀ = p := fun p hp => by
      have : ((T.cuspAt t a, p) : T.Cusp × ℕ) ∈ label (t₀, .inl a₀, p₀) :=
        hlabel (t, .inl a, p) hp ▸ ⟨a, rfl, rfl⟩
      simpa [label, and_comm] using this
    have h0 := key 0 ha
    have h1 := key (S.tri t a - 1) (by omega)
    exact ⟨by omega, h0.1.symm⟩
  -- The number of triangles is the same at all vertices of a cusp.
  let count : T.Cusp → ℕ := Quot.lift (fun x => S.tri x.1 x.2) fun x y ⟨f, ht, ha, hy⟩ => by
    obtain ⟨t, a⟩ := x
    simp only at ht ha
    subst ht hy
    have := S.matching f a ha
    simp only [faceArcs, hq, add_zero] at this
    exact this.symm
  refine ⟨T.cuspAt t₀ a₀, fun t a => ?_, hq⟩
  split_ifs with ha
  · have : S.tri t a = S.tri t₀ a₀ := congrArg count ha
    exact (hpos t a (by omega)).1
  · by_contra hne
    exact ha (hpos t a (Nat.pos_of_ne_zero hne)).2

end Checks.VertexLinks
