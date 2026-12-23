import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Lemmas.InfinityCat.DiscreteNerve
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# Discrete mapping spaces give filled boundaries

Suppose that in every fibre of the projection of a slice `C_{/y} ⟶ C` of a quasicategory, that is
in every `Hom^R(x, y)`, spheres of dimension at least one fill. Then every boundary of dimension
at least three in `C` fills: it is a boundary in the slice over its last vertex, over the face
opposite to that vertex. So `C` is equivalent to the nerve of its homotopy category.

## Main results

* `InfinityCat.exists_boundary_extension_of_fibre_spheres`.
* `InfinityCat.exists_isEquivalence_toNerve_of_fibre_spheres`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- A boundary of dimension at least three fills as soon as spheres of dimension at least one in
the fibres of slices over vertices do. -/
theorem exists_boundary_extension_of_fibre_spheres
    (hfib : ∀ (x y : C _⦋0⦌) (m : ℕ) (f : (∂Δ[m + 2] : SSet.{u}) ⟶ overVertex y),
      f ≫ overVertex.forget y = SSet.const x →
        ∃ g : Δ[m + 2] ⟶ overVertex y,
          ∂Δ[m + 2].ι ≫ g = f ∧ g ≫ overVertex.forget y = SSet.const x)
    (n : ℕ) (β : (∂Δ[n + 3] : SSet.{u}) ⟶ C) :
    ∃ τ : Δ[n + 3] ⟶ C, ∂Δ[n + 3].ι ≫ τ = β := by
  let y : C _⦋0⦌ := β.app _ (boundaryVertex (n + 2) (Fin.last _))
  let F : Fin (n + 4) → C _⦋n + 2⦌ := fun i => SSet.yonedaEquiv (boundary.ι i ≫ β)
  have hFF : ∀ (j k : Fin (n + 4)) (hjk : j < k),
      C.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j) =
        C.δ (j.castPred (Fin.ne_last_of_lt hjk)) (F k) := by
    intro j k hjk
    rw [← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
    refine congrArg (fun φ => SSet.yonedaEquiv (φ ≫ β)) ?_
    rw [← cancel_mono ∂Δ[n + 3].ι, Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
    obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
    obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hjk)
    rw [Fin.pred_succ, Fin.castPred_castSucc]
    exact (CosimplicialObject.δ_comp_δ (X := SSet.stdSimplex)
      (Fin.castSucc_lt_succ_iff.1 hjk)).symm
  have hlast : ∀ j : Fin (n + 3),
      C.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _)).op (F j.castSucc) = y := fun j => by
    have h : (boundary.ι.{u} j.castSucc).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 2))) =
        boundaryVertex (n + 2) (Fin.last (n + 3)) := by
      rw [boundary_ι_app_vertex, Fin.succAbove_ne_last_last (Fin.castSucc_lt_last j).ne]
    refine Eq.trans ?_ (congrArg (β.app _) h)
    exact (SSet.yonedaEquiv_naturality _ _).trans ((SSet.yonedaEquiv_comp _ _).trans rfl)
  let G : Fin (n + 3) → (overVertex y) _⦋n + 1⦌ := fun j => ⟨F j.castSucc, hlast j⟩
  have hGG : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SSet.yonedaEquiv.symm (G j) =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SSet.yonedaEquiv.symm (G k) := by
    intro j k hjk
    refine SSet.yonedaEquiv.injective ?_
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine Subtype.ext ?_
    rw [overVertex.δ_val, overVertex.δ_val]
    have h := hFF j.castSucc k.castSucc (by simpa using hjk)
    exact h
  obtain ⟨f, hf⟩ := boundary.exists_desc (fun j => SSet.yonedaEquiv.symm (G j)) hGG
  let σ : Δ[n + 2] ⟶ C := boundary.ι (Fin.last (n + 3)) ≫ β
  have hw : f ≫ overVertex.forget y = ∂Δ[n + 2].ι ≫ σ := by
    refine boundary.hom_ext fun j => ?_
    rw [reassoc_of% (hf j), boundary.ι_ι_assoc]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_δ_comp,
      overVertex.forget_app_eq_δ]
    have h := hFF j.castSucc (Fin.last (n + 3)) (Fin.castSucc_lt_last j)
    exact h
  have : Quasicategory (overVertex y) := quasicategory_overVertex y
  obtain ⟨g, hg, hgσ⟩ := (altSliceOver.isRightFibration_overVertex (x := y)).exists_lift_boundary
    (fun t f' h' => hfib t y n f' h') f σ hw
  refine ⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv g).1, (boundary_ι_comp_eq_iff _ _).2 fun i => ?_⟩
  rw [Equiv.apply_symm_apply]
  induction i using Fin.lastCases with
  | last =>
    have h := congrArg SSet.yonedaEquiv hgσ
    rw [SSet.yonedaEquiv_comp, overVertex.forget_app_eq_δ] at h
    exact h
  | cast j =>
    have h := congrArg SSet.yonedaEquiv (congrArg (boundary.ι j ≫ ·) hg)
    rw [hf j, boundary.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h
    exact (overVertex.δ_val j _).symm.trans (congrArg Subtype.val h)

/-- **A quasicategory with discrete mapping spaces is the nerve of its homotopy category.** -/
theorem exists_isEquivalence_toNerve_of_fibre_spheres
    (hfib : ∀ (x y : C _⦋0⦌) (m : ℕ) (f : (∂Δ[m + 2] : SSet.{u}) ⟶ overVertex y),
      f ≫ overVertex.forget y = SSet.const x →
        ∃ g : Δ[m + 2] ⟶ overVertex y,
          ∂Δ[m + 2].ι ≫ g = f ∧ g ≫ overVertex.forget y = SSet.const x) :
    ∃ η : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory, IsEquivalence η ∧
      ∀ {x y : C _⦋0⦌} (e : Edge x y), Arrow.mk (nerve.homEquiv (e.map η)) =
        Arrow.mk (Truncated.HomotopyCategory.homMk e.toTruncated) :=
  exists_isEquivalence_toNerve_homotopyCategory
    (exists_boundary_extension_of_fibre_spheres hfib)

end InfinityCat
