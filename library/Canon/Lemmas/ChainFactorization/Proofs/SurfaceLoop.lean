import Canon.ChainFactorization.SurfaceLoop
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.BoundaryLoops

/-!
# The standard loops on a surface

The names `SurfaceLoop g` stand for loops on the surface of genus `g` with one disc removed: the
loops `a i` and `b i` are free generators of its fundamental group, and the boundary circle is the
product of their commutators.

## Main results

* `ChainFactorization.SurfaceLoop.exists_freeGenerators`: the loops on a surface.
-/

open Function

namespace ChainFactorization.SurfaceLoop

/-- **The standard loops on a surface.**  In the fundamental group of a surface of genus `g` with
one disc removed the names stand for elements, inverse to each other as their names say, such that
the loops `a i` and `b i` are free generators and the boundary circle, run through in a suitable
direction, is the product of their commutators. -/
theorem exists_freeGenerators {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) (x : S) :
    ∃ (loop : SurfaceLoop g → FundamentalGroup S x) (c : C(Circle, S)),
      (∀ l, loop l.inv = (loop l)⁻¹) ∧
      Bijective (FreeGroup.lift (Sum.elim (fun i => loop (.a i)) fun i => loop (.b i))) ∧
      Injective c ∧ Set.range c = {y | ¬ Surface.IsPlanarAt y} ∧
      FundamentalGroup.RepresentsLoop
        (List.ofFn fun i => loop (.a i) * loop (.b i) * loop (.aInv i) * loop (.bInv i)).prod c := by
  obtain ⟨c, hc, -, hrange, h⟩ := StatementNotions.OpenModuli.exists_boundary_circles_basis hS
  obtain ⟨ψ, hψ⟩ := h x
  obtain ⟨ε, hε⟩ := hψ 0
  let μ : FreeGroup (Fin g ⊕ Fin g) ≃* FundamentalGroup S x :=
    (FreeGroup.freeGroupCongr (Equiv.sumEmpty _ (Fin 0)).symm).trans ψ.symm
  let loop : SurfaceLoop g → FundamentalGroup S x
    | .a i => μ (.of (.inl i))
    | .b i => μ (.of (.inr i))
    | .aInv i => (μ (.of (.inl i)))⁻¹
    | .bInv i => (μ (.of (.inr i)))⁻¹
  have hlift : FreeGroup.lift (Sum.elim (fun i => loop (.a i)) fun i => loop (.b i)) =
      μ.toMonoidHom := by
    ext (i | i) <;> simp [loop]
  have hprod : (List.ofFn fun i =>
      loop (.a i) * loop (.b i) * loop (.aInv i) * loop (.bInv i)).prod =
        μ (Surface.surfaceRelator g) := by
    simp [Surface.surfaceRelator, map_list_prod, List.map_ofFn, comp_def, loop]
  have hword : ψ.symm (Surface.peripheralWord g 0 0) = (μ (Surface.surfaceRelator g))⁻¹ := by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Surface.peripheralWord_last, List.ofFn_zero,
      List.prod_nil, mul_one, map_inv]
    rfl
  have hinv (l : SurfaceLoop g) : loop l.inv = (loop l)⁻¹ := by cases l <;> simp [loop, inv]
  have hbij : Bijective
      (FreeGroup.lift (Sum.elim (fun i => loop (.a i)) fun i => loop (.b i))) :=
    hlift ▸ μ.bijective
  have hrange' : Set.range (c 0) = {y | ¬ Surface.IsPlanarAt y} :=
    (iSup_unique (ι := Fin 1) (f := fun k => Set.range (c k))).symm.trans hrange
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨loop, (c 0).comp ⟨fun z => z⁻¹, continuous_inv⟩, hinv, hbij,
      (hc 0).comp inv_injective, ?_, ?_⟩
    · rw [← hrange']
      exact inv_surjective.range_comp (c 0)
    · rw [hprod]
      have h1 := FundamentalGroup.RepresentsLoop.inv (γ' := (c 0).comp
        ⟨fun z => z⁻¹, continuous_inv⟩) hε fun _ => rfl
      simpa [hword] using h1
  · refine ⟨loop, c 0, hinv, hbij, hc 0, hrange', ?_⟩
    rw [hprod]
    simpa [hword] using hε

end ChainFactorization.SurfaceLoop
