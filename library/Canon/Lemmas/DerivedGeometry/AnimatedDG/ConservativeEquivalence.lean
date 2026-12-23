import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Maps bijective on homology are invertible between semifree algebras

Over a `ℚ`-algebra a map of semifree algebras that is bijective on homology has a right inverse up
to homotopy, and that inverse has one too.  So it gives an invertible edge of the
infinity-category of dg algebras.

* `DerivedGeometry.IsHomologyBijective.isInvertibleEdge`: the edge is invertible.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable {X Y : (semifreeAlgebras k).Obj}

/-- A homotopy of maps of dg algebras is an edge of the mapping space. -/
theorem exists_edge_of_homotopy {p q : X.1 ⟶ Y.1} (H : X.1 ⟶ (tensorForms Y.1).obj (op ⦋1⦌))
    (h₁ : H ≫ (tensorForms Y.1).map (SimplexCategory.δ 1).op = p ≫ constants Y.1 (op ⦋0⦌))
    (h₀ : H ≫ (tensorForms Y.1).map (SimplexCategory.δ 0).op = q ≫ constants Y.1 (op ⦋0⦌)) :
    ∃ r : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 r = homEquiv' X Y (homOfMap p) ∧
      (sHom X Y).δ 0 r = homEquiv' X Y (homOfMap q) := by
  refine ⟨(mapsUnderFormsEquiv X.1 Y.1 (op ⦋1⦌)).symm H, ?_, ?_⟩
  · apply (mapsUnderFormsEquiv X.1 Y.1 (op ⦋0⦌)).injective
    refine (mapsUnderFormsEquiv_map _ _).trans ?_
    rw [Equiv.apply_symm_apply, mapsUnderFormsEquiv_homOfMap]
    exact h₁
  · apply (mapsUnderFormsEquiv X.1 Y.1 (op ⦋0⦌)).injective
    refine (mapsUnderFormsEquiv_map _ _).trans ?_
    rw [Equiv.apply_symm_apply, mapsUnderFormsEquiv_homOfMap]
    exact h₀

variable [Algebra ℚ k]

/-- A map bijective on homology between semifree algebras has a right inverse up to an edge, again
bijective on homology. -/
theorem IsHomologyBijective.exists_rightInverse {f : X.1 ⟶ Y.1} (hf : IsHomologyBijective f) :
    ∃ g : Y.1 ⟶ X.1, IsHomologyBijective g ∧ ∃ r : (sHom Y Y) _⦋1⦌,
      (sHom Y Y).δ 1 r = homEquiv' Y Y (𝟙 Y) ∧
        (sHom Y Y).δ 0 r = homEquiv' Y Y (homOfMap g ≫ homOfMap f) := by
  obtain ⟨g, H, h₀, h₁⟩ := hf.exists_homotopy_lift Y.2 (𝟙 Y.1)
  refine ⟨g, hf.of_homotopy h₀ h₁, ?_⟩
  obtain ⟨r, hr₁, hr₀⟩ := exists_edge_of_homotopy H h₁ h₀
  exact ⟨r, hr₁.trans (congrArg _ homOfMap_id), hr₀.trans (congrArg _ (homOfMap_comp g f))⟩

variable (X Y) in
/-- The edge of the infinity-category of dg algebras given by a map. -/
def edgeOfHom (φ : X ⟶ Y) : SSet.Edge (X := DGAlgebra k)
    ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _ (nerveEquiv.symm X))
    ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _ (nerveEquiv.symm Y)) :=
  SSet.Edge.mk ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (1 : Fin 2)
      _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))
    ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (0 : Fin 2)
      _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

omit [Algebra ℚ k] in
/-- Maps that compose to the identity up to an edge of the mapping space bound a triangle. -/
theorem nonempty_compStruct_edgeOfHom (φ : X ⟶ Y) (ψ : Y ⟶ X) (r : (sHom X X) _⦋1⦌)
    (h₁ : (sHom X X).δ 1 r = homEquiv' X X (𝟙 X))
    (h₀ : (sHom X X).δ 0 r = homEquiv' X X (φ ≫ ψ)) :
    Nonempty (SSet.Edge.CompStruct (edgeOfHom X Y φ) (edgeOfHom Y X ψ) (SSet.Edge.id _)) := by
  refine ⟨SSet.Edge.CompStruct.mk (CoherentNerve.triangle φ ψ r h₀)
    (CoherentNerve.δ_two_triangle φ ψ r h₀) (CoherentNerve.δ_zero_triangle φ ψ r h₀) ?_⟩
  refine (CoherentNerve.δ_one_triangle φ ψ r h₀).trans ?_
  rw [h₁, Equiv.symm_apply_apply]
  exact (congrArg _ (nerve.σ_zero_nerveEquiv_symm X)).symm.trans
    (SSet.σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (0 : Fin 1)
      (nerveEquiv.symm X))

open SSet.Truncated in
/-- **Maps bijective on homology are invertible.** -/
theorem IsHomologyBijective.isInvertibleEdge {f : X.1 ⟶ Y.1} (hf : IsHomologyBijective f) :
    InfinityCat.IsInvertibleEdge (edgeOfHom X Y (homOfMap f)) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k) := this
  obtain ⟨g, hg, r, hr₁, hr₀⟩ := hf.exists_rightInverse
  obtain ⟨f', -, s, hs₁, hs₀⟩ := hg.exists_rightInverse
  obtain ⟨c⟩ := nonempty_compStruct_edgeOfHom _ _ r hr₁ hr₀
  obtain ⟨c'⟩ := nonempty_compStruct_edgeOfHom _ _ s hs₁ hs₀
  have hi : IsIso (HomotopyCategory.homMk (edgeOfHom Y X (homOfMap g)).toTruncated) :=
    (InfinityCat.isInvertibleEdge_iff_isIso_class _).1 ⟨_, _, ⟨c⟩, ⟨c'⟩⟩
  have h : HomotopyCategory.homMk (edgeOfHom Y X (homOfMap g)).toTruncated ≫
      HomotopyCategory.homMk (edgeOfHom X Y (homOfMap f)).toTruncated = 𝟙 _ :=
    (HomotopyCategory.homMk_comp_homMk c.toTruncated).trans (HomotopyCategory.homMk_id _)
  refine (InfinityCat.isInvertibleEdge_iff_isIso_class _).2 ?_
  have : IsIso (HomotopyCategory.homMk (edgeOfHom Y X (homOfMap g)).toTruncated ≫
      HomotopyCategory.homMk (edgeOfHom X Y (homOfMap f)).toTruncated) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (HomotopyCategory.homMk (edgeOfHom Y X (homOfMap g)).toTruncated) _

end DerivedGeometry

end
