/-
Knots threaded with `T_r` are transparent at a root of unity of order `2r` with `r` odd.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourNullSkein
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadedKauffman
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadingHom
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Degree
import Canon.Other.Proofs.Lemmas.Skein.Threading.SignTransparency
import Canon.Other.Proofs.Lemmas.Skein.Threading.UnionMapThreading

/-!
# The transparent colour at order `2r`

Let `A` be a primitive `2r`-th root of unity with `r` odd.  Threading `T_r` carries the skein
relation at `A ^ (r ^ 2) = -1` to that at `A`, and at `-1` the bracket of a link is `(-2)` to the
number of components.  Strands pass through a knot threaded with `T_r` without a factor.  So a
simple closed curve satisfies `T_r + 2 = 0` modulo the null skeins.

## Main results

* `Canon.Skein.SpaceBracket.spaceBracket_threadEach_chebyshev_of_odd`: the bracket of a link
  threaded with `T_r`.
* `Canon.QuantumRep.aeval_chebyshevC_add_two_mem_nullSkeinIdeal`: the null skein.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {A : ℂˣ} {r : ℕ}

/-- At a root of unity of order twice an odd number the power with that number is `-1`. -/
theorem pow_eq_neg_one_of_primitiveRoot (hr : 0 < r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    (A : ℂ) ^ r = -1 := by
  have h : ((A : ℂ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hA.pow_eq_one
  exact (sq_eq_one_iff.1 h).resolve_left (hA.pow_ne_one_of_pos_of_lt hr.ne' (by omega))

/-- The fourth power of a primitive root of order twice an odd number. -/
theorem isPrimitiveRoot_pow_four_of_odd (hr : Odd r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    IsPrimitiveRoot ((A : ℂ) ^ 4) r := by
  have h := (hA.pow (by have := hr.pos; omega) rfl).pow_of_coprime 2 (Nat.coprime_two_left.2 hr)
  rwa [← pow_mul] at h

namespace Skein.SpaceBracket

/-- A linear form on the skeins of space at `-1` with value one on the empty link counts
components. -/
private theorem eq_componentWeight {ε : ℂˣ} (hε : ε = -1)
    (f : SkeinModule (standardOrientation 3) ℂ ε →ₗ[ℂ] ℂ)
    (h0 : f (SkeinModule.mk _ ℂ ε (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) = 1)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    f (SkeinModule.mk _ ℂ ε L) = componentWeight L := by
  subst hε
  let Φ : SkeinModule (standardOrientation 3) ℂ (-1) →ₗ[ℂ] ℂ :=
    SkeinModule.lift componentWeight
      (fun L L' hs =>
        (modTwoDegree_of_isIsotopic (x₀ := (0 : EuclideanSpace ℝ (Fin 3))) (.rel _ _ hs)).2)
      (fun L LA LB hT => by
        have := (modTwoDegree_of_isKauffmanTriple (x₀ := (0 : EuclideanSpace ℝ (Fin 3))) hT).2.2
        simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, smul_eq_mul]
        linear_combination this)
      fun L L' hC => by
        rw [(modTwoDegree_of_isTrivialCircleExtension (x₀ := (0 : EuclideanSpace ℝ (Fin 3))) hC).2]
        norm_num
  obtain ⟨t, ht⟩ := Skein.PlanarCircle.exists_mk_eq_smul_empty ℂ (-1 : ℂˣ) L
  have hΦ : componentWeight L = t := by
    have h := congrArg Φ ht
    rwa [map_smul, SkeinModule.lift_mk, SkeinModule.lift_mk, componentWeight_empty, smul_eq_mul,
      mul_one] at h
  rw [hΦ, ht, map_smul, h0, smul_eq_mul, mul_one]

/-- **The bracket of a link threaded with `T_r`** at a primitive `2r`-th root of unity with `r`
odd is `(-2)` to the number of components. -/
theorem spaceBracket_threadEach_chebyshev_of_odd (hr : Odd r)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    spaceBracket A (SkeinModule.threadEach (standardOrientation 3) A L fun _ =>
      Chebyshev.C ℂ (r : ℤ)) = (-2) ^ L.numComponents := by
  have h4 := isPrimitiveRoot_pow_four_of_odd hr hA
  obtain ⟨Ch, hCh⟩ := SkeinModule.exists_linearMap_isThreading (o := standardOrientation 3) hr.pos
    h4 fun L LA LB x xA xB =>
      SkeinModule.threaded_kauffmanTriple hr.pos h4 L LA LB x xA xB
  have hε : A ^ r ^ 2 = -1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, pow_two, pow_mul,
      pow_eq_neg_one_of_primitiveRoot hr.pos hA, hr.neg_one_pow, Units.val_neg, Units.val_one])
  have h := eq_componentWeight hε ((spaceBracket A).comp Ch) (by
    rw [LinearMap.comp_apply, (hCh (FramedLink.emptyLink _ _)).unique
      (SkeinModule.isThreading_of_numComponents_eq_zero rfl), spaceBracket_empty]) L
  rw [LinearMap.comp_apply, SkeinModule.isThreading_iff_eq_threadEach.1 (hCh L)] at h
  exact h

open SkeinModule (threadEach threadBeside) in
/-- At `A ^ (2r) = 1` the bracket of a link beside a knot threaded with `T_r` is the product of
the two brackets. -/
theorem spaceBracket_threadBeside_chebyshev (hA : (A : ℂ) ^ (2 * r) = 1)
    (L K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hd : Disjoint L.image K.image)
    (hK : K.numComponents = 1) :
    spaceBracket A (threadBeside (standardOrientation 3) A (Chebyshev.C ℂ (r : ℤ)) L K hd) =
      spaceBracket A (threadEach (standardOrientation 3) A K fun _ => Chebyshev.C ℂ (r : ℤ)) *
        spaceBracket A (SkeinModule.mk (standardOrientation 3) ℂ A L) := by
  have h4 : (A : ℂ) ^ (4 * r) = 1 := by
    rw [show 4 * r = 2 * r * 2 by omega, pow_mul, hA, one_pow]
  set f : ∀ L K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), Disjoint L.image K.image → ℂ :=
    fun L K hd => if K.numComponents = 1 then
      spaceBracket A (threadBeside (standardOrientation 3) A (Chebyshev.C ℂ (r : ℤ)) L K hd) else 0
    with hf
  have hinv : IsPairInvariant (standardOrientation 3) f := {
    involutive := fun _ => rfl
    family := fun n m Γ Δ hΓ hΔ hd _ => by
      simp only [hf]
      show (if m = 1 then _ else _) = if m = 1 then _ else _
      rw [SkeinModule.threadBeside_eq_of_family (Chebyshev.C ℂ (r : ℤ)) hΓ hΔ hd 0 1]
    support := fun hd hd' e => by
      simp only [hf]
      rw [SkeinModule.threadBeside_eq_of_support_eq (Chebyshev.C ℂ (r : ℤ)) hd hd' e]
    crossing := fun hd hd' hφ h₁ h₂ a b c => by
      simp only [hf, id]
      split_ifs with hK'
      · rw [canPassThrough_chebyshev _ h4 hd hd' hK' hφ h₁ h₂ a b c, hA, one_smul]
      · rfl }
  obtain ⟨R₀, hR₀⟩ := K.isCompact_image.isBounded.subset_closedBall 0
  set c : ℝ := max R₀ 0 + 1 with hc_def
  have hc : 0 < c := by positivity
  have hsmall : ∀ x ∈ K.image, ∀ i, |x i| < c := fun x hx i => by
    have h := mem_closedBall_zero_iff.1 (hR₀ hx)
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i
      _ < c := by rw [hc_def]; linarith [le_max_left R₀ 0]
  obtain ⟨L', hiso, hfar⟩ := exists_isIsotopic_far L (4 * c)
  have hd' : Disjoint L'.image K.image := disjoint_left.2 fun x hx hxK => by
    linarith [hfar x hx, (abs_lt.1 (hsmall x hxK 0)).2]
  have h := hinv.eq_of_isIsotopic finrank_euclideanSpace_fin hiso K hd hd'
  simp only [hf, if_pos hK] at h
  rw [h, threadBeside_eq_smul_of_far _ L' K hd' hc hfar hsmall, map_smul, smul_eq_mul,
    SkeinModule.mk_eq_mk_of_isIsotopic hiso]

end Skein.SpaceBracket

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} [Fact (Module.finrank ℝ E = 2)]

open Skein.SpaceBracket in
/-- **`T_r + 2` of a curve is null** at a primitive `2r`-th root of unity with `r` odd. -/
theorem aeval_chebyshevC_add_two_mem_nullSkeinIdeal (hr : Odd r)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) (γ : SimpleClosedCurve I F) :
    aeval (SkeinAlgebra.mk o ℂ A γ.flatLift) (Chebyshev.C ℂ (r : ℤ) + 2) ∈
      nullSkeinIdeal o ℂ A := by
  refine mem_nullSkeinIdeal_of_forall_pairing fun f hf hinj ho => mem_pairingRadical.2
    fun K hK => eq_zero_of_spaceBracket_eq_zero ?_
  have hthread : (SkeinModule.threadEach (Skein.thickeningOrientation o) A γ.flatLift
      fun _ => Chebyshev.C ℂ (r : ℤ) : SkeinAlgebra o ℂ A) =
        aeval (SkeinAlgebra.mk o ℂ A γ.flatLift) (Chebyshev.C ℂ (r : ℤ)) :=
    (SkeinModule.isThreading_iff_eq_threadEach.1
      ((isThreading_flatBand_iff o ℂ A (fun _ : Fin 1 => γ)
        (fun a b hab => absurd (Subsingleton.elim a b) hab) _ _).2 (by simp))).symm
  have hone : (2 : SkeinAlgebra o ℂ A) =
      (2 : ℂ) • SkeinAlgebra.mk o ℂ A (FramedLink.emptyLink _ _) := by
    rw [show SkeinAlgebra.mk o ℂ A (FramedLink.emptyLink _ _) = 1 from rfl,
      ← Algebra.algebraMap_eq_smul_one, map_ofNat]
  rw [map_add, map_ofNat, ← hthread, hone]
  set U := FramedLink.map γ.flatLift hf hinj ho.injective_mfderiv
  have hd : Disjoint K.image U.image :=
    (γ.flatLift.disjoint_image_map hf hinj ho.injective_mfderiv hK).symm
  have e0 : SkeinModule.unionMap ℂ A hf hinj ho K hK
      (SkeinModule.mk _ ℂ A (FramedLink.emptyLink _ _)) =
        SkeinModule.mk (standardOrientation 3) ℂ A K := by
    rw [SkeinModule.unionMap_mk]
    exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.empty_union _ _ rfl _)
  let y₁ : SkeinModule (Skein.thickeningOrientation o) ℂ A :=
    SkeinModule.threadEach (Skein.thickeningOrientation o) A γ.flatLift
      fun _ => Chebyshev.C ℂ (r : ℤ)
  let y₂ : SkeinModule (Skein.thickeningOrientation o) ℂ A :=
    SkeinModule.mk _ ℂ A (FramedLink.emptyLink _ _)
  show spaceBracket A (SkeinModule.unionMap ℂ A hf hinj ho K hK (y₁ + (2 : ℂ) • y₂)) = 0
  have e1 : SkeinModule.unionMap ℂ A hf hinj ho K hK y₁ =
      SkeinModule.threadBeside (standardOrientation 3) A (Chebyshev.C ℂ (r : ℤ)) K U hd :=
    (SkeinModule.unionMap_threadEach hf hinj ho K hK γ.flatLift _).trans
      (SkeinModule.threadBeside_comm (Chebyshev.C ℂ (r : ℤ)) K U hd.symm)
  rw [map_add, map_smul, e0, e1, map_add, map_smul,
    spaceBracket_threadBeside_chebyshev hA.pow_eq_one K U hd rfl,
    spaceBracket_threadEach_chebyshev_of_odd hr hA U]
  show (-2 : ℂ) ^ 1 * _ + _ = 0
  rw [pow_one, smul_eq_mul]
  ring

end QuantumRep

end Canon

end
