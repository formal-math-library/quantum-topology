import Canon.Lemmas.AlgebraicTopology.SteenrodSquareBockstein

/-!
# The first Steenrod square and torsion modulo 4

The square `Sq¹` is the Bockstein homomorphism of the sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`.  So a
class `c` modulo 2 with `Sq¹ c = 0` is the reduction of a class `C` with coefficients in `ℤ/4`, and
if `2 C = 0` then `c` is itself a value of `Sq¹`.

## Main results

* `AlgebraicTopology.exists_mk_castHom_eq_of_steenrodSq_one_eq_zero`: a class that `Sq¹` sends to
  zero is the reduction of a class with coefficients in `ℤ/4`.
* `AlgebraicTopology.exists_steenrodSq_one_eq_of_two_smul_eq_zero`: it is a value of `Sq¹` if `2`
  kills the cohomology with coefficients in `ℤ/4`.
-/

universe u

open CategoryTheory Simplicial

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {S : Set X} {n : ℕ}

/-- A class modulo 2 that `Sq¹` sends to zero is the class of the reduction of a relative cocycle
with values in `ℤ/4`. -/
theorem exists_mk_castHom_eq_of_steenrodSq_one_eq_zero
    {c : relativeCohomology (ZMod 2) X (ZMod 2) S n} (hc : steenrodSq 1 S rfl c = 0) :
    ∃ (a : relativeCocycles (ZMod 4) X (ZMod 4) S n)
      (h : (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a.1 τ)) ∈
        relativeCocycles (ZMod 2) X (ZMod 2) S n),
      c = Submodule.Quotient.mk ⟨_, h⟩ := by
  obtain ⟨a, ha, y, h, rfl, hy⟩ := exists_steenrodSq_one_eq S n c
  have hy0 := (Submodule.Quotient.mk_eq_zero _).1 (hy.symm.trans hc)
  obtain ⟨z, hz, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 (Submodule.mem_comap.1 hy0)
  let f : ZMod 2 →+ ZMod 4 := ⟨⟨fun t => 2 * (t.cast : ZMod 4), by decide⟩, by decide⟩
  have hf : ∀ t : ZMod 2, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (f t) = 0 := by decide
  have hred : (fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ - f (z τ))) =
      fun τ => ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) (a τ) := funext fun τ => by
    rw [map_sub, hf, sub_zero]
  refine ⟨⟨fun τ => a τ - f (z τ), mem_relativeCocycles_iff.2
    ⟨mem_relativeCochains_iff_forall.2 fun τ hτ => ?_, funext fun σ => ?_⟩⟩,
    hred ▸ castHom_comp_mem_relativeCocycles ha h,
    congrArg Submodule.Quotient.mk (Subtype.ext hred.symm)⟩
  · rw [mem_relativeCochains_iff_forall.1 ha τ hτ, mem_relativeCochains_iff_forall.1 hz τ hτ,
      map_zero, sub_zero]
  · have e : singularCoboundary (ZMod 4) X (ZMod 4) n (fun τ => a τ - f (z τ)) σ =
        singularCoboundary (ZMod 4) X (ZMod 4) n a σ -
          singularCoboundary (ZMod 4) X (ZMod 4) n (fun τ => f (z τ)) σ :=
      congrFun (map_sub (singularCoboundary (ZMod 4) X (ZMod 4) n) a fun τ => f (z τ)) σ
    rw [e, h, singularCoboundary_map_apply (R := ZMod 2) f]
    exact sub_self _

/-- If `2` kills the cohomology with coefficients in `ℤ/4` in the degree `n + 1`, then every class
modulo 2 of this degree that `Sq¹` sends to zero is a value of `Sq¹`. -/
theorem exists_steenrodSq_one_eq_of_two_smul_eq_zero
    (hT : ∀ C : relativeCohomology (ZMod 4) X (ZMod 4) S (n + 1), (2 : ZMod 4) • C = 0)
    {c : relativeCohomology (ZMod 2) X (ZMod 2) S (n + 1)} (hc : steenrodSq 1 S rfl c = 0) :
    ∃ b : relativeCohomology (ZMod 2) X (ZMod 2) S n, steenrodSq 1 S rfl b = c := by
  obtain ⟨a, h, rfl⟩ := exists_mk_castHom_eq_of_steenrodSq_one_eq_zero hc
  have h0 := (Submodule.Quotient.mk_eq_zero _).1
    ((Submodule.Quotient.mk_smul _ (2 : ZMod 4) a).trans (hT (Submodule.Quotient.mk a)))
  obtain ⟨b, hb, hba⟩ := mem_relativeCoboundaries_succ_iff.1 (Submodule.mem_comap.1 h0)
  have hd : ∀ w : ZMod 4,
    2 * w = 2 * ((ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) w).cast : ZMod 4) := by decide
  exact ⟨_, steenrodSq_one_mk_castHom hb fun σ => (congrFun hba σ).trans (hd _)⟩

end AlgebraicTopology
