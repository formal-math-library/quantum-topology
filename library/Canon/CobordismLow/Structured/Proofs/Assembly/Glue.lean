import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram

/-!
# Maps glued from subdiagrams

A map out of a union of subdiagrams is given by maps out of the members which agree at common
simplices.  Intersections of subdiagrams, maps between subdiagrams that are restrictions of maps
of diagrams, and glued maps are the tools for the locality of unions.

## Main definitions

* `CobordismLow.Local.Sub.inter`: the intersection of two subdiagrams.
* `CobordismLow.Local.Sub.glue`: the map glued from maps on the members of a union.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.Local.Sub

variable {N : ℕ} {F A : Diagram N}

/-- The intersection of two subdiagrams. -/
def inter (s t : Sub F) : Sub F :=
  ofMem (fun z ↦ s.Mem z ∧ t.Mem z) (fun f _ h ↦ ⟨s.mem_map f h.1, t.mem_map f h.2⟩)
    fun a _ _ h ↦ ⟨s.mem_app a h.1, t.mem_app a h.2⟩

/-- The intersection lies in the first subdiagram. -/
theorem inter_le_left (s t : Sub F) : inter s t ≤ s := fun _ _ _ h ↦ h.1

/-- The intersection lies in the second subdiagram. -/
theorem inter_le_right (s t : Sub F) : inter s t ≤ t := fun _ _ _ h ↦ h.2

/-- The value of a map out of a subdiagram at a simplex of it. -/
def val {s : Sub F} (f : s.toDiagram ⟶ A) {d : Index N} {l : SimplexCategoryᵒᵖ}
    (z : (F.obj d).obj l) (h : s.Mem z) : (A.obj d).obj l :=
  (f.app d).app l ⟨z, h⟩

/-- Two maps out of subdiagrams agree at the common simplices. -/
def Agree {s t : Sub F} (f : s.toDiagram ⟶ A) (g : t.toDiagram ⟶ A) : Prop :=
  ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l) (hs : s.Mem z) (ht : t.Mem z),
    val f z hs = val g z ht

/-- Maps out of a subdiagram with the same values are equal. -/
theorem hom_ext {s : Sub F} {f g : s.toDiagram ⟶ A}
    (h : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l) (hz : s.Mem z),
      val f z hz = val g z hz) : f = g := by
  ext d l z
  exact h z.1 z.2

variable {ι : Sort*} (t : ι → Sub F) (f : ∀ i, (t i).toDiagram ⟶ A)
  (hf : ∀ i j, Agree (f i) (f j))

/-- The map out of a union glued from maps on the members which agree at common simplices. -/
noncomputable def glue : (iUnion t).toDiagram ⟶ A where
  app d :=
    { app := fun l ↦ ↾fun z ↦ val (f z.2.choose) z.1 z.2.choose_spec
      naturality := fun l l' a ↦ by
        ext z
        refine (hf _ z.2.choose _ _ ((t z.2.choose).mem_map a z.2.choose_spec)).trans ?_
        exact NatTrans.naturality_apply ((f z.2.choose).app d) a ⟨z.1, z.2.choose_spec⟩ }
  naturality d d' a := by
    ext l z
    refine (hf _ z.2.choose _ _ ((t z.2.choose).mem_app a z.2.choose_spec)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((f z.2.choose).naturality a) l)
      ⟨z.1, z.2.choose_spec⟩

/-- A glued map has the values of the glued maps. -/
theorem val_glue (i : ι) {d : Index N} {l : SimplexCategoryᵒᵖ} {z : (F.obj d).obj l}
    (hz : (iUnion t).Mem z) (hi : (t i).Mem z) : val (glue t f hf) z hz = val (f i) z hi :=
  hf _ i z hz.choose_spec hi

end CobordismLow.Local.Sub
