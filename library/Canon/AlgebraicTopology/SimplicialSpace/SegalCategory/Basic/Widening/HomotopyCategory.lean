import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory.Basic

universe u

open CategoryTheory Simplicial SimplexCategory unitInterval

namespace SegalCategoryHomotopyCategoryWidening

/-- The Čech nerve of `ℝ`, `X_n = ℝ^{n+1}`, faces and degeneracies by precomposition. -/
def cech : SimplicialObject DeltaGenerated.{0} where
  obj n := DeltaGenerated.of (Fin (n.unop.len + 1) → ℝ)
  map f := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x => x ∘ f.unop.toOrderHom, continuous_pi fun _ => continuous_apply _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Čech nerve of `ℝ` is not a Segal category: its space of objects `X₀ = ℝ` is not
discrete. -/
theorem not_isSegalCategory_cech : ¬ cech.IsSegalCategory := by
  rintro ⟨hd, -⟩
  change DiscreteTopology (Fin 1 → ℝ) at hd
  have : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨γ⟩ := PathConnectedSpace.joined (0 : Fin 1 → ℝ) 1
  have h := PreconnectedSpace.constant (α := I) inferInstance γ.continuous (x := 0) (y := 1)
  have := congrFun (γ.source.symm.trans (h.trans γ.target)) 0
  simp at this

/-- The homotopy category of the Čech nerve of `ℝ` has at most one object: its levels are path
connected, so `π₀X` is a point in each degree. -/
theorem homotopyCategory_cech_subsingleton (a b : cech.homotopyCategory) : a = b := by
  apply (SSet.hoFunctor.obj.equiv cech.pathComponents).injective
  exact Subsingleton.elim (α := ZerothHomotopy (Fin 1 → ℝ)) _ _

/-- The objects of the homotopy category of the Čech nerve of `ℝ` are not in bijection with the
points of `X₀ = ℝ`. -/
theorem not_homotopyCategory_cech_equiv_obj :
    ¬ Nonempty (cech.homotopyCategory ≃ cech _⦋0⦌) := by
  rintro ⟨e⟩
  have h := e.symm.injective (homotopyCategory_cech_subsingleton
    (e.symm (show cech _⦋0⦌ from (0 : Fin 1 → ℝ))) (e.symm (show cech _⦋0⦌ from (1 : Fin 1 → ℝ))))
  have h0 := congrFun h 0
  change (0 : Fin 1 → ℝ) 0 = (1 : Fin 1 → ℝ) 0 at h0
  simp at h0

/-- For a Segal category the objects of the homotopy category are in bijection with the points of
`X₀`. -/
theorem homotopyCategory_equiv_obj (X : SimplicialObject DeltaGenerated.{u})
    (h : X.IsSegalCategory) : Nonempty (X.homotopyCategory ≃ X _⦋0⦌) := by
  obtain ⟨hd, -⟩ := h
  refine ⟨(SSet.hoFunctor.obj.equiv X.pathComponents).trans (Equiv.ofBijective
    (ZerothHomotopy.mk (X := X _⦋0⦌)) ⟨fun a b hab => ?_, ZerothHomotopy.mk_surjective⟩).symm⟩
  obtain ⟨γ⟩ := Quotient.exact hab
  have : PathConnectedSpace I :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have h := PreconnectedSpace.constant (α := I) inferInstance γ.continuous (x := 0) (y := 1)
  exact γ.source.symm.trans (h.trans γ.target)

end SegalCategoryHomotopyCategoryWidening
