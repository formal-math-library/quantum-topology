import Canon.Lemmas.InfinityCat.TypeFamilies

/-!
# The coCartesian edges of the finite families of types

An edge of the nerve of the category of finite families of types is coCartesian over the nerve
of pointed finite sets exactly when its partial map is a bijection onto the disjoint union of
the target: such an edge is the morphism to the pushforward followed by an isomorphism.

* `InfinityCat.TypeFam.existsUnique_of_isCoCartesianEdge`: the partial map of a coCartesian
  edge is a bijection onto the disjoint union of the target.
* `InfinityCat.TypeFam.isCoCartesianEdge_mk₁_iff`: the characterisation.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace TypeFam

/-- The partial map of a coCartesian edge of the finite families of types is a bijection onto
the disjoint union of the target: the edge and the morphism to the pushforward along its
pointed map factor through each other by morphisms over the identity, inverse to each other. -/
theorem existsUnique_of_isCoCartesianEdge {X Y : TypeFam} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge proj (ComposableArrows.mk₁ f)) (y : Y.total) :
    ∃! x, f.1.2 x = some y := by
  have hf' := (isCoCartesianEdge_nerveMap_mk₁_iff index f).1 hf
  have ht := existsUnique_of_bijective (toPush f.1.1 X.mem) (existsUnique_toPushFun f.1.1 X.mem)
  obtain ⟨h, ⟨hh1, hh2⟩, -⟩ := hf' (toPush f.1.1 X.mem) (𝟙 (index.obj Y)) (Category.comp_id _)
  obtain ⟨h', ⟨hh1', hh2'⟩, -⟩ := ht f (𝟙 (index.obj Y)) (Category.comp_id _)
  have e1 : h ≫ h' = 𝟙 Y := by
    obtain ⟨k, -, hk⟩ := hf' f (𝟙 (index.obj Y)) (Category.comp_id _)
    have h1 := hk (h ≫ h') ⟨(index.map_comp h h').trans (by
      rw [hh1, hh1']
      exact Category.comp_id _), by rw [← Category.assoc, hh2, hh2']⟩
    have h2 := hk (𝟙 Y) ⟨index.map_id Y, Category.comp_id _⟩
    rw [h1, h2]
  have a1 : ∀ y : Y.total, (h.1.2 y).bind h'.1.2 = some y := fun y =>
    congrFun (congrArg (fun k : Y ⟶ Y => k.1.2) e1) y
  have a2 : ∀ x : X.total, (f.1.2 x).bind h.1.2 = toPushFun f.1.1 X.mem x := fun x =>
    congrFun (congrArg (fun k : X ⟶ push f.1.1 X.mem => k.1.2) hh2) x
  obtain ⟨z, hz⟩ : ∃ z, h.1.2 y = some z := by
    have := a1 y
    cases hy : h.1.2 y with
    | none => rw [hy] at this; exact absurd this (by simp)
    | some z => exact ⟨z, rfl⟩
  have hz' : h'.1.2 z = some y := by
    have := a1 y
    rwa [hz] at this
  obtain ⟨x, hx, hxu⟩ := existsUnique_toPushFun f.1.1 X.mem z
  refine ⟨x, ?_, fun x' hx' => hxu x' ?_⟩
  · have h3 := a2 x
    rw [hx] at h3
    cases hfx : f.1.2 x with
    | none => rw [hfx] at h3; exact absurd h3 (by simp)
    | some y' =>
      rw [hfx] at h3
      have h4 : h.1.2 y' = some z := h3
      have h5 := a1 y'
      rw [h4] at h5
      exact hfx.trans (h5.symm.trans hz')
  · exact (a2 x').symm.trans (by rw [hx']; exact hz)

/-- An edge of the finite families of types is coCartesian over the nerve of pointed finite
sets exactly when its partial map is a bijection onto the disjoint union of the target. -/
theorem isCoCartesianEdge_mk₁_iff {X Y : TypeFam} (f : X ⟶ Y) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ f) ↔
      ∀ y : Y.total, ∃! x, f.1.2 x = some y :=
  ⟨existsUnique_of_isCoCartesianEdge f, isCoCartesianEdge_of_bijective f⟩

end TypeFam

end InfinityCat
