import Canon.Lemmas.InfinityCat.LocalObjects.Cone

/-!
# Maps out of a cone

A map out of the cone on `K` is a map out of the cylinder on `K` that is constant at its end.

## Main results

* `ComparisonTheorems.CompositeAlgebra.cone_hom_ext`
* `ComparisonTheorems.CompositeAlgebra.coneDesc_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {C D K : SSet.{u}}

/-- The cone point as a vertex of the cone on `K`. -/
noncomputable abbrev coneVertex (K : SSet.{u}) : (cone K) _⦋0⦌ :=
  (conePoint K).app _ (stdSimplex.obj₀Equiv.symm 0)

/-- The inclusion of the cone point is constant. -/
theorem conePoint_eq_const : conePoint K = const (coneVertex K) := by
  have h : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← const_comp, h, Category.id_comp]

/-- The end of the cylinder is sent to the cone point. -/
@[reassoc]
theorem ι₁_inl : ι₁ ≫ pushout.inl (ι₁ : K ⟶ K ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from K) =
    const (coneVertex K) :=
  pushout.condition.trans ((congrArg (_ ≫ ·) conePoint_eq_const).trans (comp_const _ _))

/-- A vertex of the cone on `K` is a vertex of `K` or the cone point. -/
theorem eq_coneBase_or_eq_coneVertex (v : (cone K) _⦋0⦌) :
    (∃ k, (coneBase K).app _ k = v) ∨ v = coneVertex K := by
  obtain ⟨⟨k, i⟩, rfl⟩ | ⟨w, rfl⟩ := Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout
    (ι₁ : K ⟶ K ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from K)).map ((evaluation _ _).obj (op ⦋0⦌))) v
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    match i with
    | 0 => exact .inl ⟨k, rfl⟩
    | 1 => exact .inr ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (ι₁_inl (K := K)) (op ⦋0⦌)) k).trans (SSet.const_app_vertex _ _))
  · exact .inr ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (conePoint_eq_const (K := K)) (op ⦋0⦌)) w).trans
        (SSet.const_app_vertex _ _))

/-- Maps out of a cone that agree on the cylinder and at the cone point are equal. -/
theorem cone_hom_ext {f g : cone K ⟶ C} (h : pushout.inl _ _ ≫ f = pushout.inl _ _ ≫ g)
    (h' : f.app _ (coneVertex K) = g.app _ (coneVertex K)) : f = g := by
  refine pushout.hom_ext h ?_
  change conePoint K ≫ f = conePoint K ≫ g
  rw [conePoint_eq_const, const_comp, const_comp, h']

variable (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hx : ι₁ ≫ h = const x)

/-- The map out of the cone given by a map `h` out of the cylinder restricts to `h`. -/
@[reassoc (attr := simp)]
theorem inl_coneDesc : pushout.inl _ _ ≫ coneDesc h x hx = h :=
  pushout.inl_desc _ _ _

/-- The map out of the cone that is constant at `x` over the end sends the cone point to `x`. -/
@[simp]
theorem coneDesc_coneVertex : (coneDesc h x hx).app _ (coneVertex K) = x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inr_desc h (const x) _) (.op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)).trans (SSet.const_app_vertex _ _)

/-- The map out of the cone given by a map out of the cylinder, followed by a map. -/
theorem coneDesc_comp (g : C ⟶ D) : coneDesc h x hx ≫ g = coneDesc (h ≫ g) (g.app _ x)
    (by rw [← Category.assoc, hx, const_comp]) :=
  cone_hom_ext (by rw [inl_coneDesc_assoc, inl_coneDesc])
    ((congrArg (g.app _) (coneDesc_coneVertex h x hx)).trans (coneDesc_coneVertex _ _ _).symm)

end ComparisonTheorems.CompositeAlgebra
