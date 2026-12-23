/-
Existence and finite presentation of universal targets of crossed homomorphisms.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Universal crossed homomorphisms

For a homomorphism `pr` of a group `G` to a commutative group `H` there is a module over `ℤ[H]`
with a universal crossed homomorphism over `pr` (for the group of a space, the homology of the
covering of `H` relative to a fibre).  When `G` and `H` are finitely generated, every module
spanned by the values of a crossed homomorphism has a finite relation matrix.  The fundamental
group of a compact connected manifold with boundary is finitely generated.

* `Alexander.McMullen.exists_universalCrossed`: existence.
* `Alexander.McMullen.exists_relationMatrix`: finite relation matrices.
* `ChartedSpace.fundamentalGroup_fg_of_modelWithCorners`: finite generation.
-/

universe u v

namespace Alexander.McMullen

variable {H : Type v} [AddCommGroup H]

/-- The group ring of a finitely generated commutative group is Noetherian. -/
theorem isNoetherianRing_addMonoidAlgebra [AddGroup.FG H] :
    IsNoetherianRing (AddMonoidAlgebra ℤ H) :=
  have : AddMonoid.FG H := AddGroup.fg_iff_addMonoid_fg.1 inferInstance
  Algebra.FiniteType.isNoetherianRing ℤ _

variable {G : Type u} [Group G] (pr : G →* Multiplicative H)

/-- **Existence.**  Some module over `ℤ[H]` has a universal crossed homomorphism over `pr`. -/
theorem exists_universalCrossed :
    ∃ (A : Type (max u v)) (_ : AddCommGroup A) (_ : Module (AddMonoidAlgebra ℤ H) A) (c : G → A),
      (∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h) ∧
      Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤ ∧
      ∀ (M : Type u) [AddCommGroup M] [Module (AddMonoidAlgebra ℤ H) M] (f : G → M),
        (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
        ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] M, ∀ g, L (c g) = f g := by
  let rel : G × G → (G →₀ AddMonoidAlgebra ℤ H) := fun x =>
    Finsupp.single (x.1 * x.2) 1 - Finsupp.single x.1 1 -
      AddMonoidAlgebra.single (pr x.1).toAdd (1 : ℤ) • Finsupp.single x.2 1
  let N := Submodule.span (AddMonoidAlgebra ℤ H) (Set.range rel)
  refine ⟨(G →₀ AddMonoidAlgebra ℤ H) ⧸ N, inferInstance, inferInstance,
    fun g => N.mkQ (Finsupp.single g 1), fun g h => ?_, ?_, fun M _ _ f hf => ?_⟩
  · have h0 : N.mkQ (rel (g, h)) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨(g, h), rfl⟩)
    simp only [rel, map_sub, sub_sub, sub_eq_zero] at h0
    exact h0
  · rw [show (Set.range fun g => N.mkQ (Finsupp.single g 1)) =
      N.mkQ '' Set.range (fun g => Finsupp.single g (1 : AddMonoidAlgebra ℤ H)) from
        Set.range_comp _ _]
    rw [← Submodule.map_span, ← Finsupp.range_linearCombination,
      show Finsupp.linearCombination (AddMonoidAlgebra ℤ H)
        (fun g => Finsupp.single g (1 : AddMonoidAlgebra ℤ H)) = LinearMap.id from
          Finsupp.lhom_ext fun g a => by simp,
      LinearMap.range_id, Submodule.map_top, Submodule.range_mkQ]
  · have hN : N ≤ LinearMap.ker (Finsupp.linearCombination (AddMonoidAlgebra ℤ H) f) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨g, h⟩, rfl⟩
      simp [rel, hf g h]
    refine ⟨N.liftQ _ hN, fun g => ?_⟩
    change N.liftQ _ hN (Submodule.Quotient.mk _) = f g
    rw [Submodule.liftQ_apply]
    simp

variable {A : Type*} [AddCommGroup A] [Module (AddMonoidAlgebra ℤ H) A] {c : G → A}

/-- The values of a crossed homomorphism at a generating set span all its values. -/
theorem mem_span_image_of_closure_eq_top
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h) {S : Set G}
    (hS : Subgroup.closure S = ⊤) (g : G) :
    c g ∈ Submodule.span (AddMonoidAlgebra ℤ H) (c '' S) := by
  have h1 : c 1 = 0 := by
    have h := hc 1 1
    rw [mul_one, map_one, toAdd_one, ← AddMonoidAlgebra.one_def, one_smul] at h
    simpa using h
  have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | one => rw [h1]; exact zero_mem _
  | mul x y _ _ hx hy =>
    rw [hc]
    exact add_mem hx (Submodule.smul_mem _ _ hy)
  | inv x _ hx =>
    have h := hc x⁻¹ x
    rw [inv_mul_cancel, h1] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact neg_mem (Submodule.smul_mem _ _ hx)

/-- **Finite relation matrices.**  For finitely generated `G` and `H`, a module spanned by the
values of a crossed homomorphism is presented by a finite matrix. -/
theorem exists_relationMatrix [AddGroup.FG H] (hG : Group.FG G)
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤) :
    ∃ (r s : ℕ) (B : Matrix (Fin r) (Fin s) (AddMonoidAlgebra ℤ H))
      (p : (Fin s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A),
      Function.Surjective p ∧
        LinearMap.ker p = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B) := by
  have := isNoetherianRing_addMonoidAlgebra (H := H)
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 hG
  have := hfin.fintype
  let e := Fintype.equivFin S
  let p : (Fin (Fintype.card S) → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A :=
    Fintype.linearCombination (AddMonoidAlgebra ℤ H) fun i => c (e.symm i)
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    refine (Submodule.span_le.2 ?_) (mem_span_image_of_closure_eq_top pr hc hS g)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Pi.single (e ⟨x, hx⟩) 1, ?_⟩
    rw [Fintype.linearCombination_apply_single, one_smul, Equiv.symm_apply_apply]
  obtain ⟨r, B, hB⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker p))
  exact ⟨r, _, B, p, hp, hB.symm⟩

end Alexander.McMullen

/-- A compact connected Hausdorff manifold, possibly with boundary, has a finitely generated
fundamental group. -/
theorem ChartedSpace.fundamentalGroup_fg_of_modelWithCorners {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [LocallyPathConnectedSpace H] [CompactSpace M]
    [T2Space M] [ConnectedSpace M] (x : M) : Group.FG (FundamentalGroup M x) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M).fundamentalGroup_fg x
