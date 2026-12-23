/-
Functions with prescribed polar parts on a surface of genus zero.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Blocks

/-!
# Functions on a surface without holomorphic forms

On a compact connected Riemann surface without holomorphic forms, a surface of genus zero, any
polar parts at marked points are those of a function holomorphic off them.  So the expansions at
any number of points, one included, satisfy the hypotheses of the algebraic part of propagation.

## Main results

* `CFT.InsertionData.expansions_sup_powerTuples_eq_top`.
* `CFT.InsertionData.isExpansionSpace_expansions_of_forms_eq_bot`.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace CFT.InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (P : InsertionData X ι)

/-- **Without holomorphic forms every family of polar parts is that of a function.** -/
theorem expansions_sup_powerTuples_eq_top (hX : RiemannSurface.holomorphicOneForms X = ⊥) :
    P.expansions ⊔ powerTuples ι = ⊤ := by
  refine top_unique (monomialTuples_sup_powerTuples.ge.trans (sup_le ?_ le_sup_right))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨f, -, hf, hfp⟩ := (exists_principalParts_iff P.point_injective
    (p := fun i => P.polarFunction i (Finsupp.single p 1))
    fun i => P.meromorphicAt_polarFunction i _).2 fun θ hθ => by
      rw [(Submodule.eq_bot_iff _).1 hX θ hθ]
      exact Eventually.of_forall fun r => by simp [circleIntegral]
  choose h hh hfe using hfp
  choose d hd hexp using fun i => P.exists_expansion_of_principalPart i (hh i) (hfe i)
  rw [SetLike.mem_coe, show polarMonomial p =
    (fun i => Finsupp.linearCombination ℂ polarMonomial (Finsupp.single p 1) i + d i) - d by
      funext i; simp]
  exact sub_mem (Submodule.mem_sup_left ⟨f, hf, hexp⟩) (Submodule.mem_sup_right hd)

/-- A family of polar parts at the points is that of a function. -/
theorem exists_expansions_polar (hX : RiemannSurface.holomorphicOneForms X = ⊥)
    (a : ι → LaurentSeries ℂ) :
    ∃ c ∈ P.expansions, ∀ i, Propagation.VanishesBelow 0 (c i - a i) := by
  obtain ⟨c, hc, q, hq, hcq⟩ := Submodule.mem_sup.1
    ((P.expansions_sup_powerTuples_eq_top hX).ge (Submodule.mem_top : a ∈ ⊤))
  refine ⟨c, hc, fun i n hn => ?_⟩
  rw [← hcq, Pi.add_apply, HahnSeries.coeff_sub, HahnSeries.coeff_add, hq i n hn, add_zero,
    sub_self]

variable [ConnectedSpace X]

/-- Without holomorphic forms the expansions at any number of points satisfy what propagation
needs. -/
theorem isExpansionSpace_expansions_of_forms_eq_bot {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : InsertionData X (Option κ)) (hX : RiemannSurface.holomorphicOneForms X = ⊥) :
    Propagation.IsExpansionSpace P.expansions where
  mul_mem _ hc _ hd := P.mul_mem_expansions hc hd
  const_mem := P.one_mem_expansions
  residue _ hc _ hd := P.sum_residuePairing_eq_zero hc hd
  eq_zero _ hc h := P.eq_zero_of_apply_eq_zero hc h
  approx a := by
    obtain ⟨c, hc, hca⟩ := P.exists_expansions_polar hX (Pi.single none a)
    exact ⟨c, hc, by simpa using hca none⟩

end CFT.InsertionData
