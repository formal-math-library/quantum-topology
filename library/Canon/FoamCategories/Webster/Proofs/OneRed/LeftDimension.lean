/-
The projective dimension of the quotient of one red strand as a left module.
-/
import Canon.FoamCategories.Webster.Proofs.FirstRed.Flip
import Canon.FoamCategories.Webster.Proofs.OneRed.ResolvedDimension
import Canon.FoamCategories.Webster.Proofs.OneRed.Setting
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedCorner
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The kernels turned upside down

Turning diagrams upside down reads the resolved kernels at the triples with the red strand
leftmost as left ideals of bounded projective dimension. At the other triples the kernel is the
ideal of the idempotent. So the quotient has finite projective dimension as a left module over
the diagrams.

## Main results

* `FloerLinks.Webster.OneRed.exists_hasProjectiveDimensionLT_of_redFirst`
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite

open scoped Classical

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {lam : Fin 1 → I → ℕ} {ν : I →₀ ℕ}

/-- The reflection fixes each generator. -/
theorem stendhalFlip_mk (g : Gen ν 1) :
    stendhalFlip (StendhalAlgebra.mk P lam ν (FreeAlgebra.ι k g)) =
      op (StendhalAlgebra.mk P lam ν (FreeAlgebra.ι k g)) := by
  rw [stendhalFlip, StendhalAlgebra.lift_mk, flipGen]

/-- The reflection is its own inverse. -/
theorem stendhalFlip_stendhalFlip (a : StendhalAlgebra P lam ν) :
    (stendhalFlip (stendhalFlip a).unop).unop = a := by
  induction a using StendhalAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, algebraMap_apply, unop_op, AlgHom.commutes, algebraMap_apply, unop_op]
  | e w => rw [StendhalAlgebra.e, stendhalFlip_mk, unop_op, stendhalFlip_mk, unop_op]
  | x a => rw [StendhalAlgebra.x, stendhalFlip_mk, unop_op, stendhalFlip_mk, unop_op]
  | tau a => rw [StendhalAlgebra.tau, stendhalFlip_mk, unop_op, stendhalFlip_mk, unop_op]
  | add a b ha hb =>
    rw [map_add, MulOpposite.unop_add (stendhalFlip a) (stendhalFlip b), map_add]
    exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => simp only [map_mul, unop_mul, ha, hb]

/-- The reflection keeps the kernel of the quotient. -/
theorem ofStendhal_stendhalFlip_eq_zero {a : StendhalAlgebra P lam ν}
    (h : ofStendhal P lam ν a = 0) : ofStendhal P lam ν (stendhalFlip a).unop = 0 := by
  have h' : tensorFlip (ofStendhal P lam ν a) = op (ofStendhal P lam ν (stendhalFlip a).unop) := by
    rw [tensorFlip, TensorProductAlgebra.descend_ofStendhal]
    rfl
  rw [h, map_zero] at h'
  exact op_injective h'.symm

/-- **The quotient has finite projective dimension as a left module**, given that its kernels
at the triples with the red strand leftmost are resolved. -/
theorem exists_hasProjectiveDimensionLT_of_redFirst
    (hc : ∀ z : Triple ν 1, z.1.head? = some none → ∃ n S,
      IsResolved (StendhalAlgebra.e P lam) (StendhalAlgebra.degreePiece P lam ν) n S
        (fun _ : Unit => 0)
        (asColumn {r | StendhalAlgebra.e P lam z * r = r ∧ ofStendhal P lam ν r = 0})) :
    ∃ d, HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (ofStendhal P lam ν : StendhalAlgebra P lam ν →+* TensorProductAlgebra P lam ν)).obj
      (ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P lam ν))) (d + 1) := by
  set e := StendhalAlgebra.e P lam (ν := ν)
  set φ := ofStendhal P lam ν
  have he : ∀ w, e w * e w = e w := StendhalAlgebra.e_mul_self P lam
  -- every kernel is resolved
  have hall : ∀ z, ∃ n S, IsResolved e (StendhalAlgebra.degreePiece P lam ν) n S
      (fun _ : Unit => 0) (asColumn {r | e z * r = r ∧ φ r = 0}) := fun z => by
    by_cases hz : z.1.head? = some none
    · exact hc z hz
    have hv : z.IsViolated := by
      rcases h : z.1 with - | ⟨_ | i, l⟩
      · exact absurd (congrArg List.length h) (by simp)
      · exact absurd (by rw [h]; rfl) hz
      · exact ⟨i, l, h⟩
    have hset : {r | e z * r = r ∧ φ r = 0} = {r | e z * r = r} := Set.ext fun r =>
      ⟨fun h => h.1, fun h => ⟨h, by
        rw [← show e z * r = r from h, map_mul,
          show φ (e z) = 0 from TensorProductAlgebra.e_eq_zero_of_isViolated P lam hv, zero_mul]⟩⟩
    rw [hset]
    exact ⟨1, fun _ _ _ => True, isResolved_cut he
      (fun w => (Submodule.subset_span (Stendhal.HasDegree.e w) :
        StendhalAlgebra.e P lam w ∈ StendhalAlgebra.degreePiece P lam ν 0)) trivial⟩
  choose m S hS using hall
  let ψ : StendhalAlgebra P lam ν ≃ₐ[k] (StendhalAlgebra P lam ν)ᵐᵒᵖ :=
    AlgEquiv.ofBijective stendhalFlip
      ⟨fun a b h => (stendhalFlip_stendhalFlip a).symm.trans
          ((congrArg (fun c => (stendhalFlip (unop c)).unop) h).trans
            (stendhalFlip_stendhalFlip b)),
        fun b => ⟨(stendhalFlip b.unop).unop, unop_injective (stendhalFlip_stendhalFlip _)⟩⟩
  have hψe : ∀ w, ψ (e w) = op (e w) := fun w => stendhalFlip_mk _
  have hψ : ∀ a, ψ.symm (op a) = (stendhalFlip a).unop := fun a =>
    ψ.symm_apply_eq.2 (unop_injective (stendhalFlip_stendhalFlip a).symm)
  let K : Submodule (StendhalAlgebra P lam ν) (StendhalAlgebra P lam ν) :=
    RingHom.ker (φ : StendhalAlgebra P lam ν →+* TensorProductAlgebra P lam ν)
  let d := Finset.univ.sup m
  -- the kernel, one triple after another
  have hK : HasProjectiveDimensionLT (ModuleCat.of (StendhalAlgebra P lam ν) K) d := by
    refine hasProjectiveDimensionLT_of_parts he
      (fun s t hst => StendhalAlgebra.e_mul_of_ne P lam hst) (StendhalAlgebra.sum_e P lam) K
      (fun r hr s => RingHom.mem_ker.2 (by
        show φ (r * e s) = 0
        rw [map_mul, show φ r = 0 from RingHom.mem_ker.1 hr, zero_mul])) fun z => ?_
    let Kz : Submodule (StendhalAlgebra P lam ν) (StendhalAlgebra P lam ν) :=
      K ⊓ LinearMap.range (LinearMap.toSpanSingleton _ _ (e z))
    let N : Submodule (StendhalAlgebra P lam ν) (Unit → StendhalAlgebra P lam ν) :=
      Kz.comap (LinearMap.proj ())
    let iso : N ≃ₗ[StendhalAlgebra P lam ν] Kz :=
      LinearEquiv.ofSubmodule' (LinearEquiv.funUnique Unit _ _) Kz
    have := hasProjectiveDimensionLT_of_isResolved ψ he hψe (hS z) N fun v => by
      show v () ∈ Kz ↔ e z * ψ.symm (op (v ())) = ψ.symm (op (v ())) ∧
        φ (ψ.symm (op (v ()))) = 0
      have hcut : e z * ψ.symm (op (v ())) = ψ.symm (op (v ())) ↔ v () * e z = v () := by
        rw [← ψ.injective.eq_iff, map_mul, hψe, ψ.apply_symm_apply, ← op_mul, op_inj]
      have hker : φ (ψ.symm (op (v ()))) = 0 ↔ φ (v ()) = 0 := by
        rw [hψ]
        refine ⟨fun h => ?_, ofStendhal_stendhalFlip_eq_zero⟩
        simpa only [stendhalFlip_stendhalFlip] using ofStendhal_stendhalFlip_eq_zero h
      rw [hcut, hker, Submodule.mem_inf, LinearMap.mem_range]
      refine ⟨fun ⟨h0, r, hr⟩ => ⟨?_, h0⟩, fun ⟨h1, h0⟩ => ⟨h0, v (), h1⟩⟩
      rw [← hr, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_assoc, he]
    have := hasProjectiveDimensionLT_of_iso iso.toModuleIso (m z)
    exact hasProjectiveDimensionLT_of_ge _ (m z) d (Finset.le_sup (Finset.mem_univ z))
  -- the quotient of the algebra by it
  let : Module (StendhalAlgebra P lam ν) (TensorProductAlgebra P lam ν) :=
    Module.compHom _ (φ : StendhalAlgebra P lam ν →+* TensorProductAlgebra P lam ν)
  let g : StendhalAlgebra P lam ν →ₗ[StendhalAlgebra P lam ν] TensorProductAlgebra P lam ν :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun a b => map_mul φ a b }
  have hseq := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero K.subtype g (LinearMap.ext fun x => x.2))
    (fun y => ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩)
    (Submodule.subtype_injective _)
    (RingQuot.mkAlgHom_surjective k (StendhalAlgebra.violatedRel P lam ν))
  have : Projective (ModuleCat.of (StendhalAlgebra P lam ν) (StendhalAlgebra P lam ν)) :=
    (IsProjective.iff_projective (R := StendhalAlgebra P lam ν) _).1 inferInstance
  have : HasProjectiveDimensionLT (ModuleCat.of (StendhalAlgebra P lam ν)
      (StendhalAlgebra P lam ν)) (d + 1) := hasProjectiveDimensionLT_of_ge _ 1 (d + 1) (by omega)
  exact ⟨d, hseq.hasProjectiveDimensionLT_X₃ d hK this⟩

end FloerLinks.Webster.OneRed

end
