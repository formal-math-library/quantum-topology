/-
The values in space of the closed idempotents with parallel strands around them.
-/
import Canon.Lemmas.BareCurves.Value.HookContent
import Canon.Lemmas.LowDimensionalTopology.OoguriVafa.UnknotCauchy
import Canon.Lemmas.Homfly.FramedSkein.Spanning.IdempotentClosure
import Canon.Lemmas.Homfly.TorusPlethysm.BraidCharacter

/-!
# The values of the closed idempotents

In space the closed idempotent of the diagram `μ` has the value `H_μ`, a product over the hooks and
contents of `μ` and a Laurent polynomial in the framing variable `a = v⁻¹`.  Each parallel strand
around it multiplies the value by the eigenvalue `Homfly.circleEigen` of the meridian.

## Main results

* `BareCurves.apply_matUnit_eq_hookContent`: the value of a diagonal matrix unit.
* `BareCurves.linkingFunctional_idempotentClosure`: the values with parallel strands around.
-/

open Homfly LaurentPolynomial SymmetricFunction YoungDiagram

noncomputable section

namespace BareCurves

open FramedAnnulus HeckeAlgebraB HeckeAlgebraB.ContentRep SkeinStructure

variable {K : Type} [Field K] {v s : Kˣ} (hs : Transcendental ℤ (s : K))

include hs in
/-- **The value of a diagonal matrix unit** is the product over the hooks and contents of its
shape. -/
theorem apply_matUnit_eq_hookContent [Algebra ℚ K] (hv : (v : K) ^ 2 ≠ 1) (ht : Admissible (s * s))
    {n : ℕ} (U : Std n) {f : SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹) n →ₗ[K] K}
    (hf : ∀ β, f (SkeinAlgebra.ofBraid _ _ β) = skeinTrace 1 v s n (SkeinAlgebra.ofBraid _ _ β)) :
    f (heckeToSkein (1 : Kˣ) s rfl n (matUnit ht U U)) =
      LowDimensionalTopology.hookContent s v⁻¹ U.shape := by
  have : CharZero K := algebraRat.charZero K
  have hs' (m : ℤ) (hm : m ≠ 0) (h : s ^ m = 1) : False := by
    obtain ⟨j, hj, hj'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩)
    refine hs.pow hj ?_
    rw [← Units.val_pow_eq_pow_val, hj', Units.val_one]
    exact isAlgebraic_one
  obtain ⟨ι, -, hι, -⟩ := exists_algHom_schur s v hs
  have hid (μ : YoungDiagram) : IsIdempotentClosure v s μ (ι (schur K μ)) := by
    obtain ⟨Q, hQ⟩ := exists_isIdempotentClosure s v hs μ
    exact hι μ Q hQ ▸ hQ
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨⟨ev, hev, -⟩, hclos⟩ := UnknotEvaluation.existsUnique_isUnknotEvaluation (v := v)
    (by simpa using sub_inv_ne_zero hs : (s : K) - ↑s⁻¹ ≠ 0) hv
  have h1 (μ : YoungDiagram) (m : ℕ) (hm : μ.cells.card = m) (P : Std m) (hP : P.shape = μ) :
      ι (schur K μ) = τ m (heckeToSkein (1 : Kˣ) s rfl m (matUnit ht P P)) := by
    subst hm
    obtain ⟨α, hα, hsq, hQ⟩ := exists_smul_eq_apply_of_isIdempotentClosure _ (hτ _) (hid μ)
    rw [aistonMortonElement, mkAlgHom_eq_skeinClass, ← aistonMortonAt_self] at hsq hQ
    exact eq_apply_matUnit_of_smul_eq (x := (1 : Kˣ)) rfl hs ht τ htr rfl hα hsq hQ hP
  have h2 : f = ev.comp (τ n) := SkeinAlgebra.linearMap_ext _ _ fun β => by
    obtain ⟨w, rfl⟩ := exists_braidWord β
    rw [hf, LinearMap.comp_apply, hτ, hclos ev hev]
  rw [h2, LinearMap.comp_apply, ← h1 _ n U.card_shape U rfl]
  exact LowDimensionalTopology.OoguriVafa.apply_schur_eq_hookContent hev
    (fun k hk => UnknotEvaluation.apply_powerSum_of_skeinTrace hs' hv (hclos ev hev) hk) ι
    (SkeinStructure.map_powerSum τ hτ htr hblock ι hid hs) hs' U.shape

/-- The diagonal matrix units in the two coordinates of the skein algebra of braids. -/
theorem exists_skeinToHecke_matUnit (ht : Admissible (s * s)) (n : ℕ) :
    ∃ ψ : SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹) n →ₐ[K]
        SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((s : K) - (s : K)⁻¹) n,
      (∀ β, ψ (SkeinAlgebra.ofBraid _ _ β) = SkeinAlgebra.ofBraid _ _ β) ∧
      ∀ U : Std n, skeinToHecke 1 s n (ψ (heckeToSkeinHom (1 : Kˣ) s rfl n (matUnit ht U U))) =
        matUnit (admissible_sq hs) U U := by
  have hψ : ∀ a z : K, a = ((1 : Kˣ) : K)⁻¹ → z = (s : K) - (s : K)⁻¹ →
      ∃ ψ : SkeinAlgebra K a z n →ₐ[K] SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((s : K) - (s : K)⁻¹) n,
        ∀ β, ψ (SkeinAlgebra.ofBraid _ _ β) = SkeinAlgebra.ofBraid _ _ β := by
    rintro _ _ rfl rfl
    exact ⟨AlgHom.id K _, fun β => rfl⟩
  obtain ⟨ψ, hψ⟩ := hψ _ _ (Units.val_inv_eq_inv_val 1)
    (congrArg ((s : K) - ·) (Units.val_inv_eq_inv_val s))
  refine ⟨ψ, hψ, fun U => ?_⟩
  have key (t : Kˣ) (h : t = s * s) (ht' : Admissible t)
      (F : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n →ₐ[K]
        HeckeAlgebraB K ((t : K) - 1) t n)
      (hF : ∀ i, F (HeckeAlgebraB.T _ _ i) = HeckeAlgebraB.T _ _ i) :
      F (matUnit ht U U) = matUnit ht' U U := by
    subst h
    rw [show F = AlgHom.id K _ from HeckeAlgebraB.algHom_ext _ _ hF, AlgHom.id_apply]
  refine key (s ^ 2) (pow_two s) _
    ((skeinToHecke 1 s n).comp (ψ.comp (heckeToSkeinHom (1 : Kˣ) s rfl n))) fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, heckeToSkeinHom_T, map_smul, map_smul, hψ,
    skeinToHecke_ofBraid, skeinBraidHom_σ, smul_smul]
  simp

include hs in
/-- **The values of the closed idempotents** with `j` parallel strands around them. -/
theorem linkingFunctional_idempotentClosure [Algebra ℚ K] (hv : (v : K) ^ 2 ≠ 1)
    {g : ℕ → ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)) →ₗ[K] K}
    (hg0 : ∀ j, g j (ClosedSkein.mk 1 v _ (ClosedLink.empty Annulus.region)) = circleValue v s ^ j)
    (hg : ∀ (m j : ℕ) (β : Braid.BraidGroup (m + 1)), g j (Annulus.braidClosure 1 v _ β) =
      skeinTrace 1 v s (m + j + 1) (SkeinAlgebra.ofBraid _ _
        (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β * linkingBraid m j)))
    {μ : YoungDiagram} {W : ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K))}
    (hW : Annulus.IsIdempotentClosure 1 v s μ W) (j : ℕ) :
    g j W = eval₂ (RingHom.id K) v⁻¹ (hookContent s μ) * circleEigen 1 v s μ ^ j := by
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  obtain ⟨U, hU, -⟩ := exists_std_rowReading μ (rfl : μ.cells.card = _)
  have hWU := hW.eq_closure_matUnit ht hU
  rw [eval₂_hookContent]
  generalize μ.cells.card = n at U hU hWU
  subst hU
  cases n with
  | zero =>
    have h1 := sum_matUnit_self ht 0
    rw [Fintype.sum_eq_single U fun V _ => absurd (Std.ext fun j => j.elim0) ‹V ≠ U›] at h1
    rw [hWU, h1, map_one (heckeToSkeinHom (1 : Kˣ) s rfl 0), ← map_one (SkeinAlgebra.ofBraid _ _),
      Annulus.closure_ofBraid, Annulus.braidClosure_zero, hg0,
      YoungDiagram.eq_bot_of_card_eq_zero U.card_shape, circleEigen_bot]
    simp [LowDimensionalTopology.hookContent]
  | succ m =>
    obtain ⟨ψ, hψ, hψU⟩ := exists_skeinToHecke_matUnit hs ht (m + 1)
    have hgψ (j : ℕ) : (g j).comp (Annulus.closure 1 v _ (m + 1)) =
        (skeinTrace 1 v s (m + j + 1)).comp
          ((LinearMap.mulRight K (SkeinAlgebra.ofBraid _ _ (linkingBraid m j))).comp
            ((SkeinAlgebra.incl _ _ (by omega)).comp ψ).toLinearMap) :=
      SkeinAlgebra.linearMap_ext _ _ fun β => by
        rw [LinearMap.comp_apply, Annulus.closure_ofBraid, hg, map_mul]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, hψ,
          LinearMap.mulRight_apply]
        rw [SkeinAlgebra.incl, SkeinAlgebra.lift_ofBraid]
        rfl
    have hval (j : ℕ) := (congrArg (g j) hWU).trans ((LinearMap.congr_fun (hgψ j) _).trans
      (value_matUnit hs (sub_ne_zero.2 hv.symm) U (hψU U) j))
    have h0 := apply_matUnit_eq_hookContent hs hv ht U
      (f := (g 0).comp (Annulus.closure 1 v _ (m + 1))) fun β => by
        refine (LinearMap.congr_fun (hgψ 0) _).trans
          ((skeinTrace_mul_linkingBraid 1 v s m 0 _).trans ?_)
        rw [RingHom.coe_coe, hψ, pow_zero, pow_zero, mul_one, mul_one, skeinTrace_apply]
        rfl
    rw [heckeToSkein_apply, LinearMap.comp_apply, ← hWU, hval 0, pow_zero, mul_one] at h0
    rw [hval, h0]

end BareCurves
