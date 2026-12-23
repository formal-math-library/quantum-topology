/-
Implementers of mapping classes in an orthonormal basis of the Hermitian form.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.Implementer
import Canon.Lemmas.QuantumRep.SUnCentraliser
import Canon.Lemmas.Skein.HeightMirror
import Canon.WRT.BHMVSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Unitary implementers

Where a positive form makes the operator of a framed link adjoint to that of its mirror image, an
implementer of a mapping class is a scalar multiple of a unitary one: its adjoint moves the
operators backwards, as mirror images commute with `f × id`, so the product with the adjoint
commutes with all operators.  The unitary implementers give a homomorphism to the projective
unitary group.

## Main results

* `WRT.HeegaardSplitting.IsMirrorForm`: Hermitian forms with adjoint mirror images.
* `WRT.HeegaardSplitting.toMatrix_adjoint`: adjoint maps have conjugate transposed matrices.
* `WRT.HeegaardSplitting.isHermitian_toMatrix_curveClass`: curves give Hermitian matrices.
* `WRT.HeegaardSplitting.exists_unitary_implementer`: a unitary implementer.
* `WRT.HeegaardSplitting.exists_projectiveUnitary_hom`: the homomorphism.
-/

noncomputable section

open Set Function Matrix
open scoped Manifold ContDiff
open Skein

namespace WRT.HeegaardSplitting

/-- The form is Hermitian and makes the operator of every framed link adjoint to that of its
mirror image. -/
def IsMirrorForm {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
    {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
    {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) (A : ℂˣ)
    (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ) : Prop :=
  (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧
    ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)) →
        ∀ v w, B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
          B v (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') w)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} {s : HeegaardSplitting o g} {A : ℂˣ} {n : ℕ}
  {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
  (hB : IsMirrorForm s A B) {b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A)}
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

omit [T2Space S] in
include hb in
/-- The coordinates in an orthonormal basis are the pairings with it. -/
theorem repr_eq_form (v : BHMVSpace s ℂ A) (i : Fin n) : b.repr v i = B v (b i) := by
  have h := congrArg (fun w => B w (b i)) (b.sum_repr v)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h

omit [T2Space S] in
include hB hb in
/-- Maps that are adjoint for the form have conjugate transposed matrices. -/
theorem toMatrix_adjoint {X Y : Module.End ℂ (BHMVSpace s ℂ A)}
    (h : ∀ v w, B (X v) w = B v (Y w)) :
    LinearMap.toMatrix b b Y = (LinearMap.toMatrix b b X)ᴴ := by
  ext i j
  rw [conjTranspose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    repr_eq_form hb, repr_eq_form hb, h]
  exact hB.1 (b i) (Y (b j))

include hB hb in
/-- The operators of a link and of its mirror image have conjugate transposed matrices. -/
theorem toMatrix_mirror (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    LinearMap.toMatrix b b (skeinOperator s ℂ A
        (SkeinModule.mk (thickenedOrientation o) ℂ A (L.map heightMirror))) =
      (LinearMap.toMatrix b b (skeinOperator s ℂ A
        (SkeinModule.mk (thickenedOrientation o) ℂ A L)))ᴴ :=
  toMatrix_adjoint hB hb (hB.2 L _ (SkeinAlgebra.coe_map_heightMirror o L))

include hB hb in
/-- The operator of a curve has a Hermitian matrix: its band is its own mirror image. -/
theorem isHermitian_toMatrix_curveClass (a : Canon.SimpleClosedCurve (𝓡 2) S) :
    (LinearMap.toMatrix b b (skeinOperator s ℂ A (curveClass o ℂ A a.range))).IsHermitian := by
  obtain ⟨L, hL⟩ := exists_framedLink_curve a
  rw [curveClass_eq_mk_of_coe_eq (o := o) (R := ℂ) (A := A) hL]
  refine ((toMatrix_adjoint hB hb (hB.2 L L ?_)).symm :)
  rw [hL]
  ext ⟨x, t⟩
  simp only [mem_image, mem_prod, mem_Icc, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq]
  exact ⟨fun h => ⟨x, -t, ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩, rfl, neg_neg t⟩,
    fun ⟨y, u, ⟨hy, h1, h2⟩, hyx, hut⟩ => ⟨hyx ▸ hy, by linarith, by linarith⟩⟩

variable {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}
  (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) (hsurj : Surjective ρ)

include hρ hsurj in
/-- A matrix that commutes with those of all links is a scalar. -/
theorem exists_eq_smul_one_of_commute_links {N : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      Commute N (LinearMap.toMatrix b b (skeinOperator s ℂ A
        (SkeinModule.mk (thickenedOrientation o) ℂ A L)))) :
    ∃ c : ℂ, N = c • 1 := by
  have hall : ∀ x : Skein.SkeinAlgebra o ℂ A, Commute N (LinearMap.toMatrixAlgEquiv b (ρ x)) := by
    intro x
    induction x using SkeinModule.induction_on with
    | hmk L => rw [hρ]; exact h L
    | hadd x y hx hy => rw [map_add, map_add]; exact hx.add_right hy
    | hsmul r x hx => rw [map_smul, map_smul]; exact hx.smul_right r
  have hcen : N ∈ Subalgebra.center ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    Subalgebra.mem_center_iff.2 fun X => by
      obtain ⟨x, hx⟩ := hsurj ((LinearMap.toMatrixAlgEquiv b).symm X)
      have := hall x
      rw [hx, AlgEquiv.apply_symm_apply] at this
      exact this.symm
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hcen
  obtain ⟨c, rfl⟩ := hcen
  exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩

include hB hb hρ hsurj in
/-- **A unitary implementer** is a scalar multiple of a given one. -/
theorem exists_unitary_implementer (f : Surface.diffeoGroup o (∅ : Set S))
    {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} (hT : Intertwines s A f T) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
      Intertwines s A f T' ∧ LinearMap.toMatrix b b T'.toLinearMap = U := by
  set M := LinearMap.toMatrix b b T.toLinearMap with hMdef
  have hmove : ∀ L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (L' : Set (S × ℝ)) = Prod.map (f : S ≃ₜ S) id '' (L : Set (S × ℝ)) →
      M * LinearMap.toMatrix b b (skeinOperator s ℂ A
          (SkeinModule.mk (thickenedOrientation o) ℂ A L)) =
        LinearMap.toMatrix b b (skeinOperator s ℂ A
          (SkeinModule.mk (thickenedOrientation o) ℂ A L')) * M := fun L L' h => by
    rw [hMdef, ← LinearMap.toMatrix_comp b b b, ← LinearMap.toMatrix_comp b b b, hT L L' h]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_links hρ hsurj (b := b) (N := Mᴴ * M) fun L => by
    let L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := L.map (Prod.map (f : S ≃ₜ S) id)
    have hL' : (L' : Set (S × ℝ)) = Prod.map (f : S ≃ₜ S) id '' (L : Set (S × ℝ)) :=
      FramedLink.coe_map_prodMap_id (Surface.contMDiff_of_mem_diffeoGroup f.2)
        (f : S ≃ₜ S).injective f.2.1.1.2.2 L
    have hm := congrArg conjTranspose (hmove (L.map heightMirror) (L'.map heightMirror) (by
      rw [SkeinAlgebra.coe_map_heightMirror o, SkeinAlgebra.coe_map_heightMirror o, hL',
        image_image, image_image]
      rfl))
    rw [toMatrix_mirror hB hb, toMatrix_mirror hB hb, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_conjTranspose] at hm
    show _ = _
    rw [mul_assoc, hmove L L' hL', ← mul_assoc, ← hm, mul_assoc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, T, hT, Subsingleton.elim _ _⟩
  let z : Fin n := ⟨0, hn⟩
  have hcr : (c : ℂ) = ((∑ k, Complex.normSq (M k z) : ℝ) : ℂ) := by
    have h := congrFun (congrFun hc z) z
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one] at h
    rw [← h, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => (Complex.normSq_eq_conj_mul_self).symm
  set r : ℝ := ∑ k, Complex.normSq (M k z) with hr
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _) fun h => ?_
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).1 h.symm
    refine b.ne_zero z (T.injective ((map_zero T).symm ▸ b.repr.injective (Finsupp.ext fun k => ?_)))
    rw [map_zero, Finsupp.zero_apply]
    have := Complex.normSq_eq_zero.1 (hk k (Finset.mem_univ k))
    rwa [hMdef, LinearMap.toMatrix_apply] at this
  let u : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 hr0).ne')
  let T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A :=
    T.trans (LinearEquiv.smulOfNeZero ℂ _ u hu)
  have hT'l : T'.toLinearMap = u • T.toLinearMap := rfl
  have hmat : LinearMap.toMatrix b b T'.toLinearMap = u • M := by rw [hT'l, map_smul]
  have hU : u • M ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm, hc,
      smul_smul, hcr]
    have : star u * u * (r : ℂ) = 1 := by
      rw [show star u = u from Complex.conj_ofReal _, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one]
    rw [this, one_smul]
  refine ⟨⟨_, hU⟩, T', fun L L' h => ?_, hmat⟩
  rw [hT'l, LinearMap.smul_comp, LinearMap.comp_smul, hT L L' h]

include hρ hsurj in
/-- Unitary implementers of one class agree in the projective unitary group, and conversely every
unitary representative of their class is one. -/
theorem implementer_iff_mk_eq {f : Surface.diffeoGroup o (∅ : Set S)}
    {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} (hT : Intertwines s A f T)
    {U : unitaryGroup (Fin n) ℂ} (hU : LinearMap.toMatrix b b T.toLinearMap = U)
    (V : unitaryGroup (Fin n) ℂ) :
    (∃ T', Intertwines s A f T' ∧ LinearMap.toMatrix b b T'.toLinearMap = V) ↔
      (QuotientGroup.mk V : unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ)) =
        QuotientGroup.mk U := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨T', hT', hV⟩
    obtain ⟨c, hc⟩ := s.eq_smul_of_implementer hρ hsurj hT' hT
    have hUV : (U : Matrix (Fin n) (Fin n) ℂ) = c • (V : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← hU, ← hV, ← map_smul]
      exact congrArg _ (LinearMap.ext hc)
    have hk : ((V⁻¹ * U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = c • 1 := by
      rw [Submonoid.coe_mul, hUV, mul_smul_comm, ← Submonoid.coe_mul, inv_mul_cancel,
        Submonoid.coe_one]
    refine Subgroup.mem_center_iff.2 fun W => Subtype.ext ?_
    simp only [Submonoid.coe_mul] at hk ⊢
    rw [hk, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · intro hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨T, hT, Subsingleton.elim _ _⟩
    have hz' := QuantumRep.SUn.eq_smul_one_of_commute_unitary hn
      (P := ((V⁻¹ * U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) fun W hW =>
        congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨W, hW⟩)
    set c := ((V⁻¹ * U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn⟩ ⟨0, hn⟩
    have hUV : (U : Matrix (Fin n) (Fin n) ℂ) = c • (V : Matrix (Fin n) (Fin n) ℂ) := by
      calc (U : Matrix (Fin n) (Fin n) ℂ)
          = ((V * (V⁻¹ * U) : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
            rw [mul_inv_cancel_left]
        _ = c • (V : Matrix (Fin n) (Fin n) ℂ) := by
            rw [Submonoid.coe_mul, hz', mul_smul_comm, mul_one]
    have hc : c ≠ 0 := fun h0 => by
      have h1 := congrArg (fun X => star (U : Matrix (Fin n) (Fin n) ℂ) * X) hUV
      simp only [mem_unitaryGroup_iff'.1 U.2, h0, zero_smul, mul_zero] at h1
      exact one_ne_zero (congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩)
    let T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A :=
      T.trans (LinearEquiv.smulOfNeZero ℂ _ c⁻¹ (inv_ne_zero hc))
    have hT'l : T'.toLinearMap = c⁻¹ • T.toLinearMap := rfl
    refine ⟨T', fun L L' h => ?_, ?_⟩
    · rw [hT'l, LinearMap.smul_comp, LinearMap.comp_smul, hT L L' h]
    · rw [hT'l, map_smul, hU, hUV, inv_smul_smul₀ hc]

include hB hb hρ hsurj in
/-- **The projective unitary representation** of the mapping class group: a unitary implements `f`
exactly when its class is the value at the class of `f`. -/
theorem exists_projectiveUnitary_hom
    (hex : ∀ f : Surface.diffeoGroup o (∅ : Set S), ∃ T, Intertwines s A f T) :
    ∃ φ : Surface.Mod o (∅ : Set S) →*
        unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ),
      ∀ f (U : unitaryGroup (Fin n) ℂ),
        (∃ T, Intertwines s A f T ∧ LinearMap.toMatrix b b T.toLinearMap = U) ↔
          (QuotientGroup.mk U : _ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ)) =
            φ (QuotientGroup.mk f) := by
  choose T₀ hT₀ using hex
  choose U T hT hU using fun f => exists_unitary_implementer hB hb hρ hsurj f (hT₀ f)
  have hiff := fun f => implementer_iff_mk_eq hρ hsurj (hT f) (hU f)
  have hclass : ∀ f f' : Surface.diffeoGroup o (∅ : Set S),
      (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f' →
      (QuotientGroup.mk (U f) : _ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ)) =
        QuotientGroup.mk (U f') := fun f f' he =>
    (hiff f' (U f)).1 ⟨T f, (s.intertwines_iff hρ f' _).2 fun x => by
      rw [← diffeoAct_eq_of_mk_eq he]
      exact (s.intertwines_iff hρ f _).1 (hT f) x, hU f⟩
  let φ : Surface.Mod o (∅ : Set S) →
      unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (unitaryGroup (Fin n) ℂ) :=
    fun x => QuotientGroup.mk (U (Quotient.out x))
  have hφ : ∀ f, φ (QuotientGroup.mk f) = QuotientGroup.mk (U f) := fun f =>
    hclass _ f (QuotientGroup.out_eq' _)
  refine ⟨MonoidHom.mk' φ fun x y => ?_, fun f V => ?_⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨f', rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, hφ, hφ, hφ, ← QuotientGroup.mk_mul]
    refine ((hiff (f * f') _).1 ⟨(T f').trans (T f),
      (s.intertwines_iff hρ _ _).2 fun x => ?_, ?_⟩).symm
    · rw [diffeoAct_mul, show ((T f').trans (T f)).toLinearMap =
          (T f).toLinearMap * (T f').toLinearMap from rfl, mul_assoc,
        (s.intertwines_iff hρ f' _).1 (hT f') x, ← mul_assoc,
        (s.intertwines_iff hρ f _).1 (hT f), mul_assoc]
    · rw [LinearEquiv.coe_trans, LinearMap.toMatrix_comp b b b, hU, hU, Submonoid.coe_mul]
  · rw [hiff f V]
    exact (iff_of_eq (congrArg _ (hφ f).symm))

end WRT.HeegaardSplitting

end
