import Canon.Lemmas.Hopf.ReductivePoints.Matrices
import Canon.Lemmas.Links3.CharacterStack.RepresentationRings
import Canon.Skein.CharacterVariety.Framed

/-!
# Good representations by matrices

An affine complex algebraic group is a Zariski closed group of matrices.  The representations of a
closed surface in the group are the homomorphisms from the surface group to these matrices, and the
good ones are the homomorphisms whose orbit under conjugation is Zariski closed and whose image has
the centre as its centraliser.

## Main results

* `Checks.GoodMatrices.exists_equiv_isGood_iff`
-/

noncomputable section

open AffineGroup ChainFactorization ClassicalCharacterVariety HopfPoint Published3.CharacterStack
open Matrix.GeneralLinearGroup

universe u

namespace Checks.GoodMatrices

variable {H : Type u} [CommRing H] [HopfAlgebra ℂ H] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {c : Matrix ι ι H} (hc : IsPointMatrix c) {g : ℕ}

/-- The complex points of a group, as matrices. -/
def pointEquiv : Points ℂ H ℂ ≃* hc.pointGroup :=
  MonoidHom.ofInjective (f := hc.pointHom) hc.pointHom_injective

/-- The representations of a closed surface, as homomorphisms to the matrices. -/
def repEquiv : Representation H g ≃ (SurfaceGroup g →* hc.pointGroup) where
  toFun σ := (pointEquiv hc).toMonoidHom.comp (PresentedGroup.toGroup (f := σ.1) (by
    rintro _ rfl
    exact (SharedLemmasB.lift_relator g _).trans σ.2))
  invFun ρ := ⟨fun i => (pointEquiv hc).symm (ρ (.of i)), by
    have h := map_commutatorProduct ((pointEquiv hc).symm.toMonoidHom.comp ρ) PresentedGroup.of
    rw [SharedLemmasB.commutatorProduct_of, map_one] at h
    exact h.symm⟩
  left_inv σ := Subtype.ext (funext fun i => by simp)
  right_inv ρ := PresentedGroup.ext fun i => by simp

theorem repEquiv_of (σ : Representation H g) (i : Loops g) :
    repEquiv hc σ (.of i) = pointEquiv hc (σ.1 i) := by
  simp [repEquiv]

theorem repEquiv_conj (h : Points ℂ H ℂ) (σ : Representation H g) :
    repEquiv hc (σ.conj h) = repConj (pointEquiv hc h) (repEquiv hc σ) :=
  PresentedGroup.ext fun i => by
    rw [repConj_apply, repEquiv_of, repEquiv_of]
    simp [Representation.conj]

/-- The value of the tautological representation at a representation. -/
theorem eval_surfaceRep (σ : Representation H g) (γ : SurfaceGroup g) (i j : ι) :
    σ.eval ((surfaceRep H g γ).hom (c i j)) = repCoord γ i j (repEquiv hc σ) := by
  have h : (pointEquiv hc).toMonoidHom.comp ((Points.map σ.eval).comp (surfaceRep H g)) =
      repEquiv hc σ := PresentedGroup.ext fun l => by
    rw [repEquiv_of]
    refine congrArg (pointEquiv hc) ?_
    rw [MonoidHom.comp_apply, surfaceRep, PresentedGroup.toGroup.of]
    exact map_framedLift_universalPoint σ.1 l
  rw [← h]
  rfl

/-- A polynomial in the matrix entries is a function on the representations. -/
theorem exists_eval_eq {F : (SurfaceGroup g →* hc.pointGroup) → ℂ}
    (hF : F ∈ repCoordinateRing (SurfaceGroup g) hc.pointGroup) :
    ∃ f : RepRing H g, ∀ σ : Representation H g, σ.eval f = F (repEquiv hc σ) := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨⟨γ, i, j⟩, rfl⟩ := hF
    exact ⟨_, fun σ => eval_surfaceRep hc σ γ i j⟩
  | algebraMap r => exact ⟨algebraMap ℂ _ r, fun σ => σ.eval.commutes r⟩
  | add F F' _ _ h h' =>
    obtain ⟨f, hf⟩ := h
    obtain ⟨f', hf'⟩ := h'
    exact ⟨f + f', fun σ => by rw [map_add, hf, hf', Pi.add_apply]⟩
  | mul F F' _ _ h h' =>
    obtain ⟨f, hf⟩ := h
    obtain ⟨f', hf'⟩ := h'
    exact ⟨f * f', fun σ => by rw [map_mul, hf, hf', Pi.mul_apply]⟩

/-- A function on the representations is a polynomial in the matrix entries. -/
theorem eval_symm_mem (f : RepRing H g) :
    (fun ρ => ((repEquiv hc).symm ρ).eval f) ∈
      repCoordinateRing (SurfaceGroup g) hc.pointGroup := by
  let E : RepRing H g →ₐ[ℂ] ((SurfaceGroup g →* hc.pointGroup) → ℂ) :=
    AlgHom.pi fun ρ => ((repEquiv hc).symm ρ).eval
  let S := (repCoordinateRing (SurfaceGroup g) hc.pointGroup).comap (E.comp (RepRing.mk H g))
  have hS (i : Loops g) (x : H) : (universalPoint H g i).hom x ∈ S := by
    have h : Algebra.adjoin ℂ (Set.range fun p : ι × ι => c p.1 p.2) ≤
        S.comap (universalPoint H g i).hom := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨a, b⟩, rfl⟩
      refine Algebra.subset_adjoin ⟨(.of i, a, b), funext fun ρ => ?_⟩
      obtain ⟨σ, rfl⟩ := (repEquiv hc).surjective ρ
      refine (eval_surfaceRep hc σ (.of i) a b).symm.trans (Eq.trans ?_ (congrArg
        (fun τ => τ.eval ((repPoint H g i).hom (c a b)))
          ((repEquiv hc).symm_apply_apply σ)).symm)
      rw [surfaceRep, PresentedGroup.toGroup.of]
    exact h (hc.adjoin_eq_top ▸ Algebra.mem_top)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective f
  change z ∈ S
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    have h := map_prod (PiTensorProduct.tprodMonoidHom ℂ (A := fun _ : Loops g => H))
      (fun i => Pi.mulSingle i (x i)) Finset.univ
    rw [Finset.univ_prod_mulSingle] at h
    exact S.smul_mem (h ▸ prod_mem fun i _ => hS i (x i) :) r
  | add x y hx hy => exact add_mem hx hy

/-- **Good representations by matrices.**  Let a complex algebraic group be given as a Zariski
closed group of matrices.  The representations of the closed surface of genus `g` are the
homomorphisms from the surface group to these matrices, by the values on the generators, and the
good ones are those of `Matrix.GeneralLinearGroup.framedGoodLocus`: their orbit is Zariski closed
and the centraliser of their image is the centre. -/
theorem exists_equiv_isGood_iff :
    ∃ e : Representation H g ≃ (SurfaceGroup g →* hc.pointGroup),
      (∀ σ i, (e σ (.of i) : GL ι ℂ) = hc.pointHom (σ.1 i)) ∧
        ∀ σ, σ.IsGood ↔ e σ ∈ framedGoodLocus (SurfaceGroup g) hc.pointGroup := by
  refine ⟨repEquiv hc, fun σ i => congrArg Subtype.val (repEquiv_of hc σ i), fun σ => ?_⟩
  have horb (τ : Representation H g) :
      repEquiv hc τ ∈ repOrbit (repEquiv hc σ) ↔ τ ∈ Set.range fun h => σ.conj h := by
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨h, rfl⟩ := (pointEquiv hc).surjective k
      exact ⟨h, (repEquiv hc).injective ((repEquiv_conj hc h σ).trans hk)⟩
    · rintro ⟨h, rfl⟩
      exact ⟨_, (repEquiv_conj hc h σ).symm⟩
  refine and_congr ⟨?_, ?_⟩ ?_
  · rintro ⟨S, hS⟩
    refine ⟨(fun f ρ => ((repEquiv hc).symm ρ).eval f) '' S, ?_, Set.ext fun ρ => ?_⟩
    · rintro _ ⟨f, -, rfl⟩
      exact eval_symm_mem hc f
    · obtain ⟨τ, rfl⟩ := (repEquiv hc).surjective ρ
      rw [horb, hS]
      simp
  · rintro ⟨S, hS, h⟩
    refine ⟨{f | (fun ρ => ((repEquiv hc).symm ρ).eval f) ∈ S}, Set.ext fun τ => ?_⟩
    rw [← horb, h]
    refine ⟨fun hτ f hf => by simpa using hτ _ hf, fun hτ F hF => ?_⟩
    obtain ⟨f, hf⟩ := exists_eval_eq hc (hS hF)
    have hfS : (fun ρ => ((repEquiv hc).symm ρ).eval f) ∈ S :=
      Set.mem_of_eq_of_mem (funext fun ρ => by simp [hf]) hF
    exact (hf τ).symm.trans (hτ f hfS)
  · rw [SetLike.ext_iff, (pointEquiv hc).surjective.forall]
    refine forall_congr' fun h => iff_congr ?_ ?_
    · rw [← (repEquiv hc).apply_eq_iff_eq, repEquiv_conj, DFunLike.ext_iff]
      exact ⟨fun hh => Subgroup.mem_centralizer_iff.2 (Set.forall_mem_range.2 fun γ =>
        (mul_inv_eq_iff_eq_mul.1 (hh γ)).symm), fun hh γ => mul_inv_eq_iff_eq_mul.2
          (Subgroup.mem_centralizer_iff.1 hh _ ⟨γ, rfl⟩).symm⟩
    · exact (MulEquivClass.apply_mem_center_iff (pointEquiv hc)).symm

end Checks.GoodMatrices

end
