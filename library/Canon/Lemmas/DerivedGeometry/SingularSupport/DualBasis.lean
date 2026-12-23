import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A basis of a subquotient with dual functionals

Let `B ≤ Z` be subspaces of a vector space such that finitely many functionals together detect
`Z` modulo `B`.  Then `Z / B` has a basis with no more vectors than functionals, with dual
functionals on the whole space that vanish on `B`.

* `Submodule.exists_dual_basis_subquotient`.
-/

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Representatives of a basis of a subquotient detected by finitely many functionals, and dual
functionals on the whole space. -/
theorem exists_dual_basis_subquotient {B Z : Submodule K V} (hBZ : B ≤ Z) {ι : Type*} [Fintype ι]
    (f : ι → (V →ₗ[K] K)) (hdet : ∀ z ∈ Z, (∀ t, f t z = 0) → z ∈ B) :
    ∃ (r : ℕ) (b : Fin r → V) (φ : Fin r → (V →ₗ[K] K)), r ≤ Fintype.card ι ∧ (∀ j, b j ∈ Z) ∧
      (∀ j, B ≤ LinearMap.ker (φ j)) ∧ (∀ j l, φ j (b l) = if j = l then 1 else 0) ∧
      ∀ z ∈ Z, z - ∑ l, φ l z • b l ∈ B := by
  obtain ⟨C₀, hC₀⟩ := exists_isCompl (B.comap Z.subtype)
  let C : Submodule K V := C₀.map Z.subtype
  have hCZ : C ≤ Z := fun x hx => by
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hCB : Disjoint C B := disjoint_def.2 fun x hx hB => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (disjoint_def.1 hC₀.disjoint y hB hy).symm ▸ rfl
  have hZ : Z ≤ B ⊔ C := fun x hx => by
    have hmem : (⟨x, hx⟩ : Z) ∈ B.comap Z.subtype ⊔ C₀ := hC₀.sup_eq_top ▸ mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.1 hmem
    exact mem_sup.2 ⟨u.1, hu, v.1, mem_map_of_mem hv, congrArg Subtype.val huv⟩
  obtain ⟨E, hE⟩ := exists_isCompl Z
  have hcompl : IsCompl C (B ⊔ E) := by
    refine ⟨disjoint_def.2 fun x hx hxD => ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 hxD
      have hv0 : v = 0 := disjoint_def.1 hE.disjoint v
        (by simpa using sub_mem (hCZ hx) (hBZ hu)) hv
      rw [hv0, add_zero] at hx ⊢
      exact disjoint_def.1 hCB u hx hu
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 (hE.sup_eq_top ▸ mem_top (x := x))
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_sup.1 (hZ hu)
      exact mem_sup.2 ⟨u₂, hu₂, u₁ + v, add_mem_sup hu₁ hv, by abel⟩
  have hinj : Function.Injective ((LinearMap.pi f).comp C.subtype) :=
    (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext
      (disjoint_def.1 hCB x.1 x.2 (hdet x.1 (hCZ x.2) fun t => congrFun hx t))
  have : FiniteDimensional K C := FiniteDimensional.of_injective _ hinj
  let bC := Module.finBasis K C
  let π : V →ₗ[K] C := C.projectionOnto (B ⊔ E) hcompl
  refine ⟨Module.finrank K C, fun l => (bC l).1, fun j => (bC.coord j).comp π, ?_,
    fun j => hCZ (bC j).2, fun j x hx => ?_, fun j l => ?_, fun z hz => ?_⟩
  · exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
  · rw [LinearMap.mem_ker, LinearMap.comp_apply,
      projectionOnto_apply_right hcompl ⟨x, mem_sup_left hx⟩, map_zero]
  · rw [LinearMap.comp_apply, projectionOnto_apply_left hcompl, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 (hZ hz)
    have hπ : π (u + v) = ⟨v, hv⟩ := by
      rw [map_add, projectionOnto_apply_right hcompl ⟨u, mem_sup_left hu⟩, zero_add]
      exact projectionOnto_apply_left hcompl ⟨v, hv⟩
    have hsum : ∑ l, ((bC.coord l).comp π) (u + v) • (bC l).1 = v := by
      simp only [LinearMap.comp_apply, hπ, Module.Basis.coord_apply]
      exact ((map_sum C.subtype (fun l => bC.repr ⟨v, hv⟩ l • bC l) _).symm.trans
        (congrArg C.subtype (bC.sum_repr ⟨v, hv⟩)) :)
    rwa [hsum, add_sub_cancel_right]

end Submodule
