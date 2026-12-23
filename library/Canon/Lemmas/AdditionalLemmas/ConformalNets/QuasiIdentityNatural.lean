/-
The quasi-identities of sectors of defects are natural, and on vacuum sectors they are given by the
`1 ⊠ 1` isomorphism.
-/
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.IdentityCells
import Canon.Lemmas.AdditionalLemmas.ConformalNets.OrientedHom
import Canon.Lemmas.ConformalNet.DefectCentre
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.VonNeumann.NormalHom.Kernel
import Canon.Lemmas.Supplements.ConformalNets.QuasiVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumFusion.Unique

/-!
# The quasi-identities of conformal nets are natural

The left and the right quasi-identity of a sector are the unit isomorphisms of Connes fusion, moved
by a unitary of the net. We show that they commute with the maps into a vacuum sector, and that on
vacuum sectors they are the `1 ⊠ 1` isomorphism followed by the closing of the gap.

The two maps that are to be compared agree up to a unitary that commutes with the upper half circle
and carries a total part of the positive cone, cut down to the support of the given sector, into the
cone. Such a unitary is the identity there.

## Main results

* `AdditionalLemmas.ConformalNets.eq_rep_of_mem_cone`: an operator that commutes with the representation
  and keeps a total part of the cone is the projection onto its support, if this is central.
* `AdditionalLemmas.ConformalNets.eq_upper_of_generators`: two readings of a composite agree on the image
  of a sector.
* `AdditionalLemmas.ConformalNets.exists_left_natural`, `AdditionalLemmas.ConformalNets.exists_right_natural`:
  the quasi-identities are natural, with the `1 ⊠ 1` isomorphism as their value on vacuum sectors.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults FieldTheoryResults.ConformalNets FurtherTheory.ConformalNets
open Supplements Supplements.ConformalNets
open BiInterval (standard isUpper_standard)
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace AdditionalLemmas.ConformalNets

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra L} (S : StandardForm M)

/-- A central projection keeps the cone. -/
theorem rep_mem_cone {p : M.toStarSubalgebra} (hp : IsStarProjection p)
    (hpc : ∀ x, Commute p x) {ξ : S.space} (hξ : ξ ∈ S.cone) : S.rep p ξ ∈ S.cone := by
  have h := S.rep_right_mem_cone hp.isSelfAdjoint hξ
  rwa [S.right_of_mem_center p (mem_commutant_iff.2 fun g hg =>
    congrArg Subtype.val (hpc ⟨g, hg⟩).eq.symm), ← S.rep_mul_apply, hp.isIdempotentElem.eq] at h

/-- **A partial isometry that commutes with the representation and keeps a total part of the cone is
the projection onto its support**, if this support is a central projection `p`. -/
theorem eq_rep_of_mem_cone {p : M.toStarSubalgebra} (hp : IsStarProjection p)
    (hpc : ∀ x, Commute p x) {z : S.space →L[ℂ] S.space}
    (hz : ∀ x v, z (S.rep x v) = S.rep x (z v)) (hzp : ∀ v w, ⟪z v, z w⟫_ℂ = ⟪v, S.rep p w⟫_ℂ)
    {P : Set S.space} (hP : ∀ ξ ∈ P, ξ ∈ S.cone ∧ z ξ ∈ S.cone)
    (hd : Dense (Submodule.span ℂ P : Set S.space)) (v : S.space) : z v = S.rep p v := by
  obtain ⟨y, hy⟩ := (S.mem_commutant z).1 fun g hg => by
    obtain ⟨x, rfl⟩ := hg
    exact ContinuousLinearMap.ext fun v => (hz x v).symm
  have hy' : ∀ v, z v = S.J (S.rep (star y) (S.J v)) := fun v => by
    rw [← S.right_apply, hy]
  -- `z` commutes with the conjugation, so it is central and self-adjoint
  have hJ : ∀ v, S.rep (star y) v = z v := fun v => by
    refine DFunLike.congr_fun (ContinuousLinearMap.ext_on (f := S.rep (star y)) (g := z) hd
      fun ξ hξ => ?_) v
    obtain ⟨h, h'⟩ := hP ξ hξ
    have e := congrArg S.J (hy' ξ)
    rw [S.J_J, S.J_of_mem_cone ξ h, S.J_of_mem_cone _ h'] at e
    exact e.symm
  have hzJ : ∀ w, S.J (z w) = z (S.J w) := fun w => by
    conv_lhs => rw [hy', S.J_J, hJ]
  have hc : ((star y : M.toStarSubalgebra) : L →L[ℂ] L) ∈ M.commutant :=
    S.mem_commutant_of_rep (mem_commutant_iff.2 fun g hg => by
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hg
      refine ContinuousLinearMap.ext fun v => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hJ, hJ]
      exact (hz x v).symm)
  have hy'' : ∀ w, S.rep y w = z w := fun w => by
    have e := DFunLike.congr_fun (S.right_of_mem_center (star y) hc) (S.J w)
    rw [S.right_apply, star_star, hJ, S.J_J, ← hzJ] at e
    exact S.J.injective e
  have hs : star y = y :=
    S.rep_injective (ContinuousLinearMap.ext fun w => (hJ w).trans (hy'' w).symm)
  have hyy : y * y = p := S.rep_injective (ContinuousLinearMap.ext fun w =>
    ext_inner_left ℂ fun u => by
      rw [map_mul, mul_apply_eq_comp, hy'', ← hzp, ← hy'' u,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hs, hz])
  have hpy : p * y = y := by
    have h : S.rep (y - y * p) = 0 := ContinuousLinearMap.ext fun w => by
      have e : ⟪z (w - S.rep p w), z (w - S.rep p w)⟫_ℂ = 0 := by
        rw [hzp, map_sub, ← S.rep_mul_apply, hp.isIdempotentElem.eq, sub_self, inner_zero_right]
      rw [map_sub, map_mul, sub_apply, mul_apply_eq_comp, ← map_sub, hy'']
      exact inner_self_eq_zero.1 e
    rw [(hpc y).eq]
    exact (sub_eq_zero.1 (S.rep_injective (h.trans (map_zero S.rep).symm))).symm
  -- the part on which `z` is `-1` vanishes on the cone
  let e : M.toStarSubalgebra := (2⁻¹ : ℂ) • (p - y)
  have he : IsStarProjection e := by
    refine ⟨?_, ?_⟩
    · show e * e = e
      have h : (p - y) * (p - y) = (2 : ℂ) • (p - y) := by
        rw [mul_sub, sub_mul, sub_mul, hp.isIdempotentElem.eq, hpy, ← (hpc y).eq, hpy, hyy,
          two_smul]
        abel
      rw [smul_mul_smul_comm, h, smul_smul]
      congr 1
      norm_num
    · show star e = e
      rw [star_smul, star_sub, hs, hp.isSelfAdjoint.star_eq]
      congr 1
      simp
  have hyc : ∀ x, Commute y x := fun x => Subtype.ext (by
    rw [hs] at hc
    exact (mem_commutant_iff.1 hc _ x.2).symm)
  have hec : ∀ x, Commute e x := fun x => ((hpc x).sub_left (hyc x)).smul_left _
  have h0 : S.rep e = 0 := ContinuousLinearMap.ext_on hd fun ξ hξ => by
    obtain ⟨h, h'⟩ := hP ξ hξ
    have h₁ := rep_mem_cone S he hec h
    have h₂ := rep_mem_cone S he hec h'
    have hey : e * y = -e := by
      rw [smul_mul_assoc, sub_mul, hpy, hyy, ← smul_neg, neg_sub]
    rw [← hy'', ← S.rep_mul_apply, hey, map_neg, neg_apply] at h₂
    have key : ∀ v ∈ S.cone, ∀ w ∈ S.cone, 0 ≤ ⟪v, w⟫_ℂ := fun v hv => by
      rw [S.cone_eq] at hv
      exact hv
    have h₃ := key _ h₂ _ h₁
    rw [inner_neg_left, Left.nonneg_neg_iff] at h₃
    exact inner_self_eq_zero.1 (le_antisymm h₃ (key _ h₁ _ h₁))
  have hpy' : p = y := sub_eq_zero.1 ((smul_eq_zero.1 (S.rep_injective
    (h0.trans (map_zero S.rep).symm))).resolve_left (by norm_num))
  rw [← hy'', hpy']


attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

section Comparison

variable {O : FieldTheoryResults.ConformalNets.Operations} {A B : FiniteNet} {D E : Defect A B}

/-- **Two readings of a composite agree on the image of a sector.** Let `H` be a sector, on which
the generators `f₁ x` and `f₂ y` of an algebra act through elements `t₁ x` and `t₂ y` of the algebra
of an interval `I`, moved by a unitary `b` of this algebra, as their images under `σ` do. If a
unitary `V` of the vacuum sector does the same there and is positive, then it is `b` on the image of
`H`. -/
theorem eq_upper_of_generators (H : DefectSector D E) {I : BiInterval} (hI : I.IsUpper)
    (h₁ : I.lo ≤ standard.lo) (h₂ : standard.hi ≤ I.hi) {F F₁ F₂ : VonNeumannAlgCat.{0}}
    {f₁ : F₁.Elements → F.Elements} {f₂ : F₂.Elements → F.Elements}
    (hs₁ : ∀ x, f₁ (star x) = star (f₁ x)) (hs₂ : ∀ x, f₂ (star x) = star (f₂ x))
    (hgen : F.alg.IsGeneratedBy (Set.range (fun x => (f₁ x).1) ∪ Set.range fun y => (f₂ y).1))
    {σ : NormalStarAlgHom F.alg (D.net.alg standard).alg} (hσ : Function.Surjective σ.toStarAlgHom)
    {b : (D.net.alg I).Elements} (hb : b ∈ unitary (D.net.alg I).Elements)
    {t₁ : F₁.Elements → (D.net.alg I).Elements} {t₂ : F₂.Elements → (D.net.alg I).Elements}
    (hH₁ : ∀ x, H.sector.upper I hI (b * t₁ x) =
      H.sector.upper I hI (D.net.map (BiInterval.Emb.incl h₁ h₂) (σ (f₁ x)) * b))
    (hH₂ : ∀ x, H.sector.upper I hI (b * t₂ x) =
      H.sector.upper I hI (D.net.map (BiInterval.Emb.incl h₁ h₂) (σ (f₂ x)) * b))
    {V : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.vacuum D).sector.space}
    (hV₁ : ∀ x ξ, V ((O.vacuum D).sector.upper I hI (t₁ x) ξ) =
      (O.vacuum D).sector.upper _ isUpper_standard (σ (f₁ x)) (V ξ))
    (hV₂ : ∀ x ξ, V ((O.vacuum D).sector.upper I hI (t₂ x) ξ) =
      (O.vacuum D).sector.upper _ isUpper_standard (σ (f₂ x)) (V ξ))
    {P : Set (O.standard D).space} (hd : Dense (Submodule.span ℂ P : Set (O.standard D).space))
    (hP : ∀ k ∈ P, (O.vacuumIso D).symm ((O.vacuum D).sector.upper I hI b (O.vacuumIso D k)) ∈
      (O.standard D).cone ∧ ∀ p : FurtherNotions.ConformalNets.DefectProjections D.net,
        (O.vacuumIso D).symm (V (O.vacuumIso D ((O.standard D).rep (p.proj standard) k))) ∈
          (O.standard D).cone)
    {a : H.sector.space →L[ℂ] (O.vacuum D).sector.space}
    (ha : ∀ x, a ∘L H.sector.upper I hI x = (O.vacuum D).sector.upper I hI x ∘L a) (η) :
    V (a η) = (O.vacuum D).sector.upper I hI b (a η) := by
  obtain ⟨z, hz, hzc, hz1, hker, -⟩ := IsNormalMap.exists_central_projection_ker
    (H.sector.upper I hI) (H.sector.upper_normal I hI)
  obtain ⟨Q, rfl⟩ := D.isDefect.exists_defectProjections A.isConformal.toSatisfiesAxioms
    B.isConformal.toSatisfiesAxioms hz fun y => (hzc y).symm
  let ι := BiInterval.Emb.incl (I := standard) (J := I) h₁ h₂
  let K := (O.vacuum D).sector
  have hK : ∀ x, K.upper I hI (D.net.map ι x) = K.upper _ isUpper_standard x :=
    K.upper_incl _ _ _ _
  have hbb : star b * b = 1 := Unitary.star_mul_self_of_mem hb
  have hbb' : b * star b = 1 := Unitary.mul_star_self_of_mem hb
  -- on the support `p` of `H` the moved generators act as their images
  have hmove : ∀ {s t : (D.net.alg I).Elements},
      H.sector.upper I hI (b * t) = H.sector.upper I hI (s * b) →
        star b * (Q.proj I * s) = t * (star b * Q.proj I) := fun {s t} h => by
    have e : (b * t - s * b) * Q.proj I = 0 := (hker _).1 (by rw [map_sub, h, sub_self])
    rw [sub_mul, sub_eq_zero] at e
    calc star b * (Q.proj I * s) = star b * (s * b * Q.proj I) * star b := by
          rw [(Q.commute I s).eq, mul_assoc s b, ← (Q.commute I b).eq, ← mul_assoc s, mul_assoc,
            mul_assoc (s * Q.proj I), hbb', mul_one]
      _ = t * (star b * Q.proj I) := by
          rw [← e, ← mul_assoc, ← mul_assoc, hbb, one_mul, mul_assoc, (Q.commute I (star b)).eq]
  let z : K.space →L[ℂ] K.space := (V : K.space →L[ℂ] K.space) ∘L K.upper I hI (star b * Q.proj I)
  have hzσ : ∀ {x : (D.net.alg standard).Elements} {t : (D.net.alg I).Elements},
      H.sector.upper I hI (b * t) = H.sector.upper I hI (D.net.map ι x * b) →
        (∀ ξ, V (K.upper I hI t ξ) = K.upper _ isUpper_standard x (V ξ)) →
          z ∘L K.upper _ isUpper_standard x = K.upper _ isUpper_standard x ∘L z :=
    fun {x t} h hV => ContinuousLinearMap.ext fun ξ => by
      show V (K.upper I hI (star b * Q.proj I) (K.upper _ isUpper_standard x ξ)) =
        K.upper _ isUpper_standard x (V (K.upper I hI (star b * Q.proj I) ξ))
      rw [← hV, ← hK, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, mul_assoc,
        hmove h]
  have hzF := Sector.comp_eq_of_generated
    (π := (K.upper _ isUpper_standard).comp σ.toStarAlgHom)
    (π' := (K.upper _ isUpper_standard).comp σ.toStarAlgHom)
    (isNormalMap_comp (φ := fun x => σ.toStarAlgHom x) σ.isNormal (K.upper_normal _ _))
    (isNormalMap_comp (φ := fun x => σ.toStarAlgHom x) σ.isNormal (K.upper_normal _ _)) hs₁ hs₂ hgen
    z (fun x => hzσ (hH₁ x) (hV₁ x)) fun x => hzσ (hH₂ x) (hV₂ x)
  let e := O.vacuumIso D
  have he : ∀ x v, e ((O.standard D).rep x v) = K.upper _ isUpper_standard x (e v) :=
    (O.isBimoduleUnitary_vacuumIso D).1
  let p := Q.proj standard
  have hp : ∀ ξ, K.upper I hI (Q.proj I) ξ = K.upper _ isUpper_standard p ξ := fun ξ => by
    rw [← hK, Q.map_proj]
  have hbi : ∀ v w : K.space, ⟪K.upper I hI (star b) v, K.upper I hI (star b) w⟫_ℂ = ⟪v, w⟫_ℂ :=
    fun v w => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, star_star, ← mul_apply_eq_comp, ← map_mul, hbb', map_one, one_apply_eq_self]
  let z' : (O.standard D).space →L[ℂ] (O.standard D).space :=
    (e.symm : K.space →L[ℂ] (O.standard D).space) ∘L z ∘L (e : (O.standard D).space →L[ℂ] K.space)
  have hz' : ∀ v, z' v = e.symm (V (K.upper I hI (star b) (e ((O.standard D).rep p v)))) :=
    fun v => by
    show e.symm (V (K.upper I hI (star b * Q.proj I) (e v))) = _
    rw [map_mul, mul_apply_eq_comp, hp, he]
  have hcomm : ∀ x v, z' ((O.standard D).rep x v) = (O.standard D).rep x (z' v) := fun x v => by
    obtain ⟨y, rfl⟩ := hσ x
    refine e.injective ?_
    rw [he]
    show e (e.symm (z (e ((O.standard D).rep _ v)))) = K.upper _ isUpper_standard _ (e (e.symm _))
    rw [e.apply_symm_apply, e.apply_symm_apply, he]
    exact DFunLike.congr_fun (hzF y) (e v)
  have hinner : ∀ v w, ⟪z' v, z' w⟫_ℂ = ⟪v, (O.standard D).rep p w⟫_ℂ := fun v w => by
    rw [hz', hz', e.symm.inner_map_map, V.inner_map_map, hbi, e.inner_map_map,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      (Q.isStarProjection standard).isSelfAdjoint.star_eq, ← (O.standard D).rep_mul_apply,
      (Q.isStarProjection standard).isIdempotentElem.eq]
  have hbK : ∀ v, K.upper I hI (star b) (K.upper I hI b v) = v := fun v => by
    rw [← mul_apply_eq_comp, ← map_mul, hbb, map_one, one_apply_eq_self]
  have hbK' : ∀ v, K.upper I hI b (K.upper I hI (star b) v) = v := fun v => by
    rw [← mul_apply_eq_comp, ← map_mul, hbb', map_one, one_apply_eq_self]
  let f : (O.standard D).space →L[ℂ] (O.standard D).space :=
    (e.symm : K.space →L[ℂ] (O.standard D).space) ∘L K.upper I hI b ∘L
      (e : (O.standard D).space →L[ℂ] K.space)
  have hf : Function.Surjective f := fun v => ⟨e.symm (K.upper I hI (star b) (e v)), by
    show e.symm (K.upper I hI b (e (e.symm _))) = v
    rw [e.apply_symm_apply, hbK', e.symm_apply_apply]⟩
  have hd' : Dense (Submodule.span ℂ (f '' P) : Set (O.standard D).space) := by
    rw [← ContinuousLinearMap.coe_coe, ← Submodule.map_span]
    exact hf.denseRange.dense_image f.continuous hd
  have hfp : ∀ k, z' (f k) = e.symm (V (e ((O.standard D).rep p k))) := fun k => by
    show e.symm (V (K.upper I hI (star b * Q.proj I) (e (e.symm (K.upper I hI b (e k)))))) = _
    rw [e.apply_symm_apply, ← (Q.commute I (star b)).eq, map_mul, mul_apply_eq_comp, hbK, hp, he]
  have key := eq_rep_of_mem_cone (O.standard D) (Q.isStarProjection standard) (Q.commute standard)
    hcomm hinner (P := f '' P) (by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨(hP k hk).1, (hfp k).symm ▸ (hP k hk).2 Q⟩) hd'
  -- the image of `H` lies in the support
  have ha' : K.upper _ isUpper_standard p (K.upper I hI b (a η)) = K.upper I hI b (a η) := by
    have h := fun x y => DFunLike.congr_fun (ha x) y
    rw [← hp]
    show K.upper I hI _ (K.upper I hI b (a η)) = K.upper I hI b (a η)
    refine (congrArg _ (h b η).symm).trans ((h _ _).symm.trans ?_)
    rw [hz1]
    exact h b η
  obtain ⟨v, hv⟩ := e.surjective (K.upper I hI b (a η))
  have h := congrArg e (key v)
  rw [hz', e.apply_symm_apply, he, hv, ha', ← mul_apply_eq_comp, ← map_mul, hbb, map_one] at h
  exact h

/-- What commutes with the right action on a standard space is a left action. -/
theorem exists_rep_eq {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {M : VonNeumannAlgebra L} (S : StandardForm M) {z : S.space →L[ℂ] S.space}
    (hz : ∀ y v, z ((S.right y).unop v) = (S.right y).unop (z v)) : ∃ n, S.rep n = z :=
  S.mem_range_rep z fun g hg => by
    obtain ⟨y, rfl⟩ := (S.mem_commutant g).1 hg
    exact ContinuousLinearMap.ext fun v => (hz y v).symm

section Left

variable {U : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space}
  (hU : ∀ y w, U (((O.middle A).right y).unop w) =
    ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U w))

include hU in
/-- The white part of the vacuum sector of the identity defect acts on the standard space over which
it is fused, read as this sector by `U`, from the left. -/
theorem exists_leftCoord (n) :
    ∃ t, ∀ v, U ((O.middle A).rep t v) = (O.vacuum (Defect.identity A)).sector.upper _
      BiInterval.isUpper_leftPart n (U v) := by
  obtain ⟨t, ht⟩ := exists_rep_eq (O.middle A) (z :=
    (U.symm : (O.vacuum (Defect.identity A)).sector.space →L[ℂ] (O.middle A).space) ∘L
      (O.vacuum (Defect.identity A)).sector.upper _ BiInterval.isUpper_leftPart n ∘L
      (U : (O.middle A).space →L[ℂ] (O.vacuum (Defect.identity A)).sector.space)) fun y v => by
    refine U.injective ?_
    show U (U.symm ((O.vacuum (Defect.identity A)).sector.upper _ BiInterval.isUpper_leftPart n
      (U (((O.middle A).right y).unop v)))) = U (((O.middle A).right y).unop (U.symm
        ((O.vacuum (Defect.identity A)).sector.upper _ BiInterval.isUpper_leftPart n (U v))))
    rw [U.apply_symm_apply, hU, hU, U.apply_symm_apply]
    exact DFunLike.congr_fun (upper_leftPart_comp_right (O.vacuum (Defect.identity A)).sector
      isUpper_standard n y) (U v)
  exact ⟨t, fun v => by
    rw [ht]
    exact U.apply_symm_apply _⟩

include hU in
/-- The two parts of the composite with the identity defect act on a left whisker, read as the
sector by the unit isomorphism, through the left action and through the sector. -/
theorem leftUnit_act {H : DefectSector D E}
    {Q : H.sector.space ≃ₗᵢ[ℂ] (O.whiskerLeft (Defect.identity A) H).sector.space}
    (hQ : IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
      (Y := H.sector.secondBimodule) U (O.leftFusion _ H).product (O.leftFusion _ H).iso Q) :
    (∀ n t, (∀ v, U ((O.middle A).rep t v) = (O.vacuum (Defect.identity A)).sector.upper _
        BiInterval.isUpper_leftPart n (U v)) → ∀ η,
      (O.whiskerLeft (Defect.identity A) H).sector.upper _ isUpper_standard
        ((O.fusion (Defect.identity A) D).left standard n) (Q η) =
          Q (H.sector.secondBimodule.left t η)) ∧
      ∀ d η, (O.whiskerLeft (Defect.identity A) H).sector.upper _ isUpper_standard
        ((O.fusion (Defect.identity A) D).right standard d) (Q η) =
          Q (H.sector.upper _ BiInterval.isUpper_rightPart d η) := by
  obtain ⟨h₁, h₂, -, -⟩ := (O.leftFusion (Defect.identity A) H).isHorizontalFusionUnitary.halves
  refine ⟨fun n t ht η => hQ.apply_first hU ?_ ht (fun ξ ξ' η' he => h₁ n ξ ξ' η' he) η,
    fun d η => hQ.apply_second hU (fun ξ η' => h₂ d ξ η') η⟩
  refine StandardForm.mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => ?_
  exact (congrArg _ (hU y v)).trans (DFunLike.congr_fun (upper_leftPart_comp_right
    (O.vacuum (Defect.identity A)).sector isUpper_standard n y) (U v))

end Left

/-- An element of the upper white quarter that acts from above and, reflected, from below acts as
one white element, on all sectors alike. -/
theorem exists_white {K : Interval} (j : BiInterval.WhiteEmb K standard)
    {m : (A.net.alg K).Elements} (hm : m ∈ unitary (A.net.alg K).Elements) :
    ∃ (J : Interval) (hJ : J.IsWhite) (w : (A.net.alg J).Elements),
      (J.lo ≤ gluingWhite.lo ∧ gluingWhite.hi ≤ J.hi) ∧ w ∈ unitary (A.net.alg J).Elements ∧
        ∀ {B : FiniteNet} {D E : Defect A B} (H : DefectSector D E) (η : H.sector.space),
          H.sector.upper _ isUpper_standard (D.net.white j m)
            ((H.sector.toBimodule.right (E.net.white j (star m))).unop η) =
              H.sector.white J hJ w η := by
  obtain ⟨c, d, hc, hcd, hd, hr⟩ := j.toEmb.range_eq_Icc
  have hd0 : d < 0 := by
    obtain ⟨t, ht⟩ := hr.ge (Set.right_mem_Icc.2 hcd.le)
    exact ht ▸ j.neg t
  have hc1 : -1 ≤ c := hc
  -- a white interval that is its own reflection
  let ε : ℝ := min (1 / 3) (-d)
  have hε : 0 < ε := lt_min (by norm_num) (neg_pos.2 hd0)
  have hε₁ : ε ≤ 1 / 3 := min_le_left _ _
  have hε₂ : ε ≤ -d := min_le_right _ _
  let J : Interval := ⟨-2 + ε, -ε, by linarith⟩
  have hJ : J.IsWhite := ⟨show -2 < -2 + ε by linarith, show -ε < 0 by linarith⟩
  let s : Interval.Emb K J := j.toEmb.corestrict J (hr.subset.trans fun x hx =>
    ⟨show -2 + ε ≤ x by linarith [hx.1], show x ≤ -ε by linarith [hx.2]⟩)
  let r : Interval.Emb K J := (Interval.Emb.reflect (I := J) (J := J) (-2)
    (show -2 + ε ≤ -2 - -ε by linarith) (show -2 - (-2 + ε) ≤ -ε by linarith)).comp s
  let I : BiInterval := ⟨⟨-2 + ε, 1, by linarith⟩, show -2 + ε < 0 by linarith, one_pos, true⟩
  have hI : I.IsUpper := ⟨rfl, hJ.1, show (1 : ℝ) < 2 by norm_num⟩
  let I' : BiInterval := ⟨⟨-2 + ε, 1, by linarith⟩, show -2 + ε < 0 by linarith, one_pos, false⟩
  have hI' : I'.IsLower := ⟨rfl, hJ.1, show (1 : ℝ) < 2 by norm_num⟩
  have hlo : -2 + ε ≤ -1 := by linarith
  refine ⟨J, hJ, A.net.map s m * A.net.map r (star m), ⟨show -2 + ε ≤ -5 / 3 by linarith,
    show -1 / 3 ≤ -ε by linarith⟩, mul_mem (mem_unitary_of_isOrientedHom (A.net.isOrientedHom s) hm)
      (mem_unitary_of_isOrientedHom (A.net.isOrientedHom r) (Unitary.star_mem hm)),
    fun {B D E} H η => ?_⟩
  have h₁ : H.sector.upper _ isUpper_standard (D.net.white j m) =
      H.sector.white J hJ (A.net.map s m) := by
    rw [← H.sector.upper_incl isUpper_standard hI hlo le_rfl, ← D.net.map_white,
      ← H.sector.upper_white hJ hI le_rfl, ← D.net.white_comp]
    rfl
  have h₂ : (H.sector.toBimodule.right (E.net.white j (star m))).unop =
      H.sector.white J hJ (A.net.map r (star m)) := by
    show H.sector.lower _ BiInterval.isLower_standard_reverse
      (E.net.map standard.flip (E.net.white j (star m))) = _
    rw [← H.sector.lower_incl BiInterval.isLower_standard_reverse hI' hlo le_rfl, ← E.net.map_white,
      ← E.net.map_white, ← H.sector.lower_white hJ hI' (show -2 + ε ≤ -2 - -ε by linarith),
      ← E.net.white_comp]
    refine congrArg (fun g => H.sector.lower I' hI' (E.net.white g (star m)))
      (BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext ?_))
    show (j.toFun t : ℝ) = -2 - (-2 - (j.toFun t : ℝ))
    ring
  rw [map_mul, h₁]
  exact congrArg _ (DFunLike.congr_fun h₂ η)

/-- **The map of vacuum sectors over an isomorphism** is a unitary that lies over it and keeps the
cone. -/
theorem exists_vacuumMap {F D : Defect A B}
    {σ : NormalStarAlgHom (F.net.alg standard).alg (D.net.alg standard).alg}
    (hσ : Function.Bijective σ.toStarAlgHom) :
    ∃ W : (O.vacuum F).sector.space ≃ₗᵢ[ℂ] (O.vacuum D).sector.space,
      IsVacuumMap (X := (O.vacuum F).sector.toBimodule) (X' := (O.vacuum D).sector.toBimodule) σ
        (O.vacuumIso F) (O.vacuumIso D)
        (W : (O.vacuum F).sector.space →L[ℂ] (O.vacuum D).sector.space) ∧
      (∀ x v, W ((O.vacuum F).sector.upper _ isUpper_standard x v) =
        (O.vacuum D).sector.upper _ isUpper_standard (σ x) (W v)) ∧
      ∀ v, (O.vacuumIso F).symm v ∈ (O.standard F).cone →
        (O.vacuumIso D).symm (W v) ∈ (O.standard D).cone := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard F) (O.standard D) σ hσ
  let T := (O.vacuumIso F).symm.trans (W.trans (O.vacuumIso D))
  have e : ∀ w, T (O.vacuumIso F w) = O.vacuumIso D (W w) := fun w =>
    congrArg (fun w => O.vacuumIso D (W w)) ((O.vacuumIso F).symm_apply_apply w)
  refine ⟨T, ⟨hσ, O.isBimoduleUnitary_vacuumIso F, O.isBimoduleUnitary_vacuumIso D, W, hW, e⟩,
    fun x v => ?_, fun v hv => ?_⟩
  · obtain ⟨v, rfl⟩ := (O.vacuumIso F).surjective v
    exact (congrArg T ((O.isBimoduleUnitary_vacuumIso F).1 x v).symm).trans ((e _).trans
      ((congrArg (O.vacuumIso D) (hW.1 x v)).trans (((O.isBimoduleUnitary_vacuumIso D).1 _ _).trans
        (congrArg _ (e v).symm))))
  · show (O.vacuumIso D).symm (O.vacuumIso D _) ∈ _
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact (hW.2 _).1 hv

/-- The `1 ⊠ 1` isomorphism commutes with the upper half circle. -/
theorem hom_upper (Ω : VacuumFusion O) {C : FiniteNet} (D : Defect A B) (E : Defect B C) (x v) :
    (Ω.hom D E).toCLM ((O.horizontal (O.vacuum D) (O.vacuum E)).sector.upper _ isUpper_standard x
      v) = (O.vacuum (O.comp D E)).sector.upper _ isUpper_standard x ((Ω.hom D E).toCLM v) :=
  DFunLike.congr_fun (((Ω.hom D E).comm_upper _ isUpper_standard x).trans
    (congrArg (fun y => (O.vacuum (O.comp D E)).sector.upper _ isUpper_standard y ∘L
      (Ω.hom D E).toCLM) (congrArg (fun q : DefectHom _ _ => q.iso.hom standard x)
        (Ω.hom_boundary D E).1 :))) v

/-- The reading of the vacuum sector of the identity defect is completely positive for the quarter
turn. -/
theorem exists_isPositiveVector {U : (O.middle A).space ≃ₗᵢ[ℂ]
      (O.vacuum (Defect.identity A)).sector.space} (hU : IsTurnedVacuum O U) :
    ∃ R, IsQuarterRotation (O.middle A) (O.standard (Defect.identity A)) R ∧
      (∀ ξ : (O.middle A).boundedVectors (O.vacuum (Defect.identity A)).sector.firstBimodule,
        (∀ v, ξ.1 v = U v) → IsPositiveVector R (O.vacuumIso (Defect.identity A)) ξ) ∧
      ∀ v, (O.vacuumIso (Defect.identity A)).symm (U v) ∈ (O.standard (Defect.identity A)).cone ↔
        R v ∈ (O.standard (Defect.identity A)).cone := by
  obtain ⟨R, τ, T, hR, ⟨hτ, -, -, W, hW, hT⟩, hUT⟩ := hU
  have e : ∀ v, (O.vacuumIso (Defect.identity A)).symm (U v) = W (R v) := fun v =>
    (O.vacuumIso (Defect.identity A)).symm_apply_eq.2 ((hUT v).trans (hT _))
  refine ⟨R, hR, fun ξ hξ => ?_, fun v => ?_⟩
  · refine (isPositiveVector_congr hτ hW (V := R.trans W) (fun _ => rfl) _ ξ).1
      (isConeMap_id _ fun v => ?_)
    show (O.vacuumIso (Defect.identity A)).symm (ξ.1 ((R.trans W).symm v)) = v
    rw [hξ, e]
    exact (R.trans W).apply_symm_apply v
  · rw [e]
    exact (hW.2 _).symm

variable {Φ : ℝ → ℝ}

/-- **The left quasi-identity is natural and on vacuum sectors it is the `1 ⊠ 1` isomorphism
followed by the closing of the gap**, for maps into a vacuum sector that are linear for a certain
interval around the upper defect point. -/
theorem exists_left_natural {H : DefectSector D E} {q} (h : IsLeftQuasiIdentity O Φ H q)
    (Ω : VacuumFusion O) :
    ∃ σ c, IsLeftCollapseIso O Φ D σ ∧
      IsVacuumMap (X := (O.vacuum _).sector.toBimodule) (X' := (O.vacuum D).sector.toBimodule) σ
        (O.vacuumIso _) (O.vacuumIso D) c ∧ ∃ (I : BiInterval) (hI : I.IsUpper), ∀ a P,
      (∀ x, a ∘L H.sector.upper I hI x = (O.vacuum D).sector.upper I hI x ∘L a) →
        IsFusedMap (O.leftFusion _ H) (O.leftFusion _ (O.vacuum D)) (ContinuousLinearMap.id ℂ _) a
          P → a ∘L (q : _ →L[ℂ] H.sector.space) =
            c ∘L (Ω.hom (Defect.identity A) D).toCLM ∘L P := by
  obtain ⟨-, ⟨σ, -, hσ, -, hup, -⟩, U, K, j, m, ⟨hUt, hU⟩, hm, hq⟩ := h
  obtain ⟨W, hW, hWup, hWc⟩ := exists_vacuumMap (O := O) hσ.1
  obtain ⟨J, hJ, w, ⟨hJ₁, hJ₂⟩, hw, hwH⟩ := exists_white j hm
  obtain ⟨R, hR, hRU, -⟩ := exists_isPositiveVector hUt
  obtain ⟨T, hT⟩ := Ω.exists_unitary (Defect.identity A) D
  choose t ht using exists_leftCoord hU
  have hlo : J.lo ≤ -1 := hJ₁.trans (show -5 / 3 ≤ (-1 : ℝ) by norm_num)
  let I : BiInterval := ⟨⟨J.lo, 1, by linarith⟩, show J.lo < 0 by linarith, one_pos, true⟩
  have hI : I.IsUpper := ⟨rfl, hJ.1, show (1 : ℝ) < 2 by norm_num⟩
  have hQ : ∀ {G : Defect A B} (Y : DefectSector D G),
      ∃ Q : Y.sector.space ≃ₗᵢ[ℂ] (O.whiskerLeft (Defect.identity A) Y).sector.space,
        IsFirstUnit (X := (O.vacuum (Defect.identity A)).sector.firstBimodule)
          (Y := Y.sector.secondBimodule) U (O.leftFusion _ Y).product (O.leftFusion _ Y).iso Q :=
    fun Y => exists_isFirstUnit (Y := Y.sector.secondBimodule) hU _ _
  obtain ⟨QH, hQH⟩ := hQ H
  obtain ⟨QD, hQD⟩ := hQ (O.vacuum D)
  refine ⟨σ, _, hσ, hW, I, hI, fun a P ha hP => ?_⟩
  let b := D.net.white (BiInterval.WhiteEmb.incl (I := I) (le_refl J.lo) hJ.2) w
  have hb : b ∈ unitary (D.net.alg I).Elements :=
    mem_unitary_of_isOrientedHom (D.net.white_oriented _) hw
  let t₁ : ((Defect.identity A).net.alg standard.leftPart).Elements → (D.net.alg I).Elements :=
    fun n => D.net.white (BiInterval.WhiteEmb.incl (I := I) (le_refl J.lo) hJ.2)
      (A.net.map (Interval.Emb.incl hJ₁ hJ₂) (A.net.map toGluingWhite (t n)))
  let t₂ : (D.net.alg standard.rightPart).Elements → (D.net.alg I).Elements :=
    fun d => D.net.map (BiInterval.Emb.incl (hJ₁.trans (show -5 / 3 ≤ -(1 / 3 : ℝ) by norm_num))
      (le_refl (1 : ℝ))) d
  have hY₁ : ∀ {G : Defect A B} (Y : DefectSector D G) n (η : Y.sector.space),
      Y.sector.upper I hI (t₁ n) η = Y.sector.secondBimodule.left (t n) η := fun Y n η => by
    rw [Y.sector.upper_white hJ hI le_rfl, Y.sector.white_incl isWhite_gluingWhite hJ]
    rfl
  have hY₂ : ∀ {G : Defect A B} (Y : DefectSector D G) d (η : Y.sector.space),
      Y.sector.upper I hI (t₂ d) η = Y.sector.upper _ BiInterval.isUpper_rightPart d η :=
    fun Y d η => DFunLike.congr_fun (Y.sector.upper_incl BiInterval.isUpper_rightPart hI _ _ d) η
  let φ := O.fusion (Defect.identity A) D
  obtain ⟨hH₁, hH₂⟩ := leftUnit_act hU hQH
  obtain ⟨hD₁, hD₂⟩ := leftUnit_act hU hQD
  have hIs : I.lo ≤ standard.lo := hlo
  have hIs' : standard.hi ≤ I.hi := le_refl (1 : ℝ)
  -- the quasi-identity, read on `H`
  have hqQ : ∀ η : H.sector.space, q (QH η) = H.sector.upper I hI b η := fun η =>
    (congrArg q (hQH.apply hU η)).trans ((hq _ η fun _ => rfl).trans ((hwH H η).trans
      (DFunLike.congr_fun (H.sector.upper_white hJ hI le_rfl w) η).symm))
  have hqx : ∀ x (η : H.sector.space), q ((O.whiskerLeft (Defect.identity A) H).sector.upper _
      isUpper_standard x (QH η)) =
        H.sector.upper I hI (D.net.map (BiInterval.Emb.incl hIs hIs') (σ x) * b) η := fun x η => by
    rw [map_mul, mul_apply_eq_comp, H.sector.upper_incl isUpper_standard hI, ← hqQ]
    exact hup x (QH η)
  -- the `1 ⊠ 1` isomorphism, followed by the closing of the gap
  let V : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.vacuum D).sector.space := QD.trans (T.trans W)
  have hVx : ∀ x ξ, W (T ((O.whiskerLeft (Defect.identity A) (O.vacuum D)).sector.upper _
      isUpper_standard x (QD ξ))) = (O.vacuum D).sector.upper _ isUpper_standard (σ x) (V ξ) :=
    fun x ξ => by
    refine Eq.trans ?_ (hWup x (T (QD ξ)))
    rw [← hT, ← hT]
    exact congrArg W (hom_upper Ω _ D x (QD ξ))
  have key := eq_upper_of_generators H hI hIs hIs' (f₁ := fun x => φ.left standard x)
    (f₂ := fun x => φ.right standard x) (fun x => map_star (φ.left standard).toStarAlgHom x)
    (fun x => map_star (φ.right standard).toStarAlgHom x) (φ.generate standard) hσ.1.2 hb
    (t₁ := t₁) (t₂ := t₂)
    (fun x => ContinuousLinearMap.ext fun η => by
      rw [map_mul, mul_apply_eq_comp, hY₁]
      exact (hqQ _).symm.trans ((congrArg q (hH₁ x _ (ht x) η).symm).trans (hqx _ η)))
    (fun x => ContinuousLinearMap.ext fun η => by
      rw [map_mul, mul_apply_eq_comp, hY₂]
      exact (hqQ _).symm.trans ((congrArg q (hH₂ x η).symm).trans (hqx _ η)))
    (V := V) (fun x ξ => by
      rw [hY₁]
      exact (congrArg (fun v => W (T v)) (hD₁ x _ (ht x) ξ).symm).trans (hVx _ ξ))
    (fun x ξ => by
      rw [hY₂]
      exact (congrArg (fun v => W (T v)) (hD₂ x ξ).symm).trans (hVx _ ξ))
    (O.standard D).dense_span_cone (fun k hk => ⟨?_, fun p => ?_⟩) ha
  · refine ContinuousLinearMap.ext fun ζ => ?_
    obtain ⟨η, rfl⟩ := QH.surjective ζ
    have e : P (QH η) = QD (a η) := (congrArg P (hQH.apply hU η)).trans
      (((O.leftFusion _ (O.vacuum D)).iso.symm_apply_eq.1 (hP.map_tmul (unitVector U hU)
        (unitVector U hU) η fun _ => rfl)).trans (hQD.apply hU (a η)).symm)
    exact (congrArg a (hqQ η)).trans ((DFunLike.congr_fun (ha b) η).trans ((key η).symm.trans
      (congrArg W ((hT _).symm.trans
        (congrArg (SectorHom.toCLM (Ω.hom (Defect.identity A) D)) e.symm)))))
  · have e := (hwH (O.vacuum D) (O.vacuumIso D k)).symm
    obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso D
    have h := (O.standard D).mul_right_mem_cone (D.net.white j m) k hk
    rw [(O.vacuum D).sector.upper_white hJ hI le_rfl, e, (D.net.white_oriented j).map_star]
    refine (congrArg (· ∈ (O.standard D).cone) ?_).mpr h
    exact (O.vacuumIso D).symm_apply_eq.2 ((congrArg _ (hr _ k).symm).trans (hl _ _).symm)
  · have h := (Ω.isPositiveUnitary (Defect.identity A) D).2.2 R (unitVector U hU)
      (O.vacuumIso D ((O.standard D).rep (p.proj standard) k)) hR (hRU _ fun _ => rfl) (by
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact rep_mem_cone _ (p.isStarProjection _) (p.commute _) hk)
    exact hWc _ ((congrArg (fun v => (O.vacuumIso _).symm v ∈
      (O.standard (O.comp (Defect.identity A) D)).cone) ((hT _).symm.trans
        (congrArg (SectorHom.toCLM (Ω.hom (Defect.identity A) D)) (hQD.apply hU _)))).mpr h)

/-! ### The right quasi-identity -/

/-- An element of the upper black quarter that acts from above and, reflected, from below acts as
one black element, on all sectors alike. -/
theorem exists_black {K : Interval} (j : BiInterval.BlackEmb K standard)
    {m : (B.net.alg K).Elements} (hm : m ∈ unitary (B.net.alg K).Elements) :
    ∃ (J : Interval) (hJ : J.IsBlack) (w : (B.net.alg J).Elements),
      (J.lo ≤ gluingBlack.lo ∧ gluingBlack.hi ≤ J.hi) ∧ w ∈ unitary (B.net.alg J).Elements ∧
        ∀ {A : FiniteNet} {D E : Defect A B} (H : DefectSector D E) (η : H.sector.space),
          H.sector.upper _ isUpper_standard (D.net.black j m)
            ((H.sector.toBimodule.right (E.net.black j (star m))).unop η) =
              H.sector.black J hJ w η := by
  obtain ⟨c, d, hc, hcd, hd, hr⟩ := j.toEmb.range_eq_Icc
  have hc0 : 0 < c := by
    obtain ⟨t, ht⟩ := hr.ge (Set.left_mem_Icc.2 hcd.le)
    exact ht ▸ j.pos t
  have hd1 : d ≤ 1 := hd
  -- a black interval that is its own reflection
  let ε : ℝ := min (1 / 3) c
  have hε : 0 < ε := lt_min (by norm_num) hc0
  have hε₁ : ε ≤ 1 / 3 := min_le_left _ _
  have hε₂ : ε ≤ c := min_le_right _ _
  let J : Interval := ⟨ε, 2 - ε, by linarith⟩
  have hJ : J.IsBlack := ⟨hε, show 2 - ε < 2 by linarith⟩
  let s : Interval.Emb K J := j.toEmb.corestrict J (hr.subset.trans fun x hx =>
    ⟨show ε ≤ x by linarith [hx.1], show x ≤ 2 - ε by linarith [hx.2]⟩)
  let r : Interval.Emb K J := (Interval.Emb.reflect (I := J) (J := J) 2
    (show ε ≤ 2 - (2 - ε) by linarith) (show 2 - ε ≤ 2 - ε by linarith)).comp s
  let I : BiInterval := ⟨⟨-1, 2 - ε, by linarith⟩, by norm_num, show 0 < 2 - ε by linarith, true⟩
  have hI : I.IsUpper := ⟨rfl, show (-2 : ℝ) < -1 by norm_num, hJ.2⟩
  let I' : BiInterval := ⟨⟨-1, 2 - ε, by linarith⟩, by norm_num, show 0 < 2 - ε by linarith, false⟩
  have hI' : I'.IsLower := ⟨rfl, show (-2 : ℝ) < -1 by norm_num, hJ.2⟩
  have hhi : 1 ≤ 2 - ε := by linarith
  refine ⟨J, hJ, B.net.map s m * B.net.map r (star m), ⟨hε₁, show 5 / 3 ≤ 2 - ε by linarith⟩,
    mul_mem (mem_unitary_of_isOrientedHom (B.net.isOrientedHom s) hm)
      (mem_unitary_of_isOrientedHom (B.net.isOrientedHom r) (Unitary.star_mem hm)),
    fun {A D E} H η => ?_⟩
  have h₁ : H.sector.upper _ isUpper_standard (D.net.black j m) =
      H.sector.black J hJ (B.net.map s m) := by
    rw [← H.sector.upper_incl isUpper_standard hI le_rfl hhi, ← D.net.map_black,
      ← H.sector.upper_black hJ hI le_rfl, ← D.net.black_comp]
    rfl
  have h₂ : (H.sector.toBimodule.right (E.net.black j (star m))).unop =
      H.sector.black J hJ (B.net.map r (star m)) := by
    show H.sector.lower _ BiInterval.isLower_standard_reverse
      (E.net.map standard.flip (E.net.black j (star m))) = _
    rw [← H.sector.lower_incl BiInterval.isLower_standard_reverse hI' le_rfl hhi, ← E.net.map_black,
      ← E.net.map_black, ← H.sector.lower_black hJ hI' (show 2 - ε ≤ 2 - ε from le_rfl),
      ← E.net.black_comp]
    refine congrArg (fun g => H.sector.lower I' hI' (E.net.black g (star m)))
      (BiInterval.BlackEmb.ext (funext fun t => Subtype.ext ?_))
    show (j.toFun t : ℝ) = 2 - (2 - (j.toFun t : ℝ))
    ring
  rw [map_mul, h₁]
  exact congrArg _ (DFunLike.congr_fun h₂ η)

section Right

variable {U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space}
  (hU : ∀ n w, U ((O.middle B).rep n w) =
    (O.vacuum (Defect.identity B)).sector.secondBimodule.left n (U w))

include hU in
/-- The black part of the vacuum sector of the identity defect acts on the standard space over which
it is fused, read as this sector by `U`, from the right. -/
theorem exists_rightCoord (d) :
    ∃ t, ∀ v, U (((O.middle B).right t).unop v) = (O.vacuum (Defect.identity B)).sector.upper _
      BiInterval.isUpper_rightPart d (U v) := by
  obtain ⟨t, ht⟩ := ((O.middle B).mem_commutant
    ((U.symm : (O.vacuum (Defect.identity B)).sector.space →L[ℂ] (O.middle B).space) ∘L
      (O.vacuum (Defect.identity B)).sector.upper _ BiInterval.isUpper_rightPart d ∘L
      (U : (O.middle B).space →L[ℂ] (O.vacuum (Defect.identity B)).sector.space))).1 <| by
    rintro _ ⟨n, rfl⟩
    refine ContinuousLinearMap.ext fun v => U.injective ?_
    show U ((O.middle B).rep n (U.symm ((O.vacuum (Defect.identity B)).sector.upper _
      BiInterval.isUpper_rightPart d (U v)))) = U (U.symm ((O.vacuum
        (Defect.identity B)).sector.upper _ BiInterval.isUpper_rightPart d
          (U ((O.middle B).rep n v))))
    rw [U.apply_symm_apply, hU, hU, U.apply_symm_apply]
    exact (DFunLike.congr_fun (upper_rightPart_comp_left (O.vacuum (Defect.identity B)).sector
      isUpper_standard d n) (U v)).symm
  exact ⟨t, fun v => by
    rw [ht]
    exact U.apply_symm_apply _⟩

/-- The two parts of the composite with the identity defect act on a right whisker, read as the
sector by the unit isomorphism, through the sector and through the right action. -/
theorem rightUnit_act {H : DefectSector D E}
    {Q : H.sector.space ≃ₗᵢ[ℂ] (O.whiskerRight H (Defect.identity B)).sector.space}
    (hQ : IsSecondUnit (X := H.sector.firstBimodule)
      (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U (O.rightFusion H _).product
      (O.rightFusion H _).iso Q) :
    (∀ n ξ, (O.whiskerRight H (Defect.identity B)).sector.upper _ isUpper_standard
        ((O.fusion D (Defect.identity B)).left standard n) (Q ξ) =
          Q (H.sector.upper _ BiInterval.isUpper_leftPart n ξ)) ∧
      ∀ d t, (∀ v, U (((O.middle B).right t).unop v) = (O.vacuum (Defect.identity B)).sector.upper _
        BiInterval.isUpper_rightPart d (U v)) → ∀ ξ,
        (O.whiskerRight H (Defect.identity B)).sector.upper _ isUpper_standard
          ((O.fusion D (Defect.identity B)).right standard d) (Q ξ) =
            Q ((H.sector.firstBimodule.right t).unop ξ) := by
  obtain ⟨h₁, h₂, -, -⟩ := (O.rightFusion H (Defect.identity B)).isHorizontalFusionUnitary.halves
  refine ⟨fun n ξ => hQ.apply_first (fun ζ => ?_) (fun ξ ξ' η' he => h₁ n ξ ξ' η' he) ξ,
    fun d t ht ξ => hQ.apply_second ht (fun ξ η' => h₂ d ξ η') ξ⟩
  exact ((O.middle B).boundedVectorsComp (H.sector.firstBimodule.left n)
    (ConnesFusion.left_comp_right H.sector.firstBimodule n) ζ).2

end Right
/-- A completely positive map stays so after a central projection. -/
theorem isConeMap_rep {L K : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra L} {N : VonNeumannAlgebra K} {S : StandardForm M} {T : StandardForm N}
    {f g : S.space →L[ℂ] T.space} (hf : IsConeMap S T f) {p : N.toStarSubalgebra}
    (hp : IsStarProjection p) (hpc : ∀ x, Commute p x) (hg : ∀ v, g v = T.rep p (f v)) :
    IsConeMap S T g := by
  intro P _ y z v hv w hw
  have hr : ∀ v, T.J (T.rep p v) = T.rep p (T.J v) := fun v => by
    have h := DFunLike.congr_fun (T.right_of_mem_center p (mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (hpc ⟨g, hg⟩).eq.symm)) (T.J v)
    rw [T.right_apply_of_isSelfAdjoint hp.isSelfAdjoint, T.J_J] at h
    exact h
  have hc : ∀ z v, T.rep z (T.rep p v) = T.rep p (T.rep z v) := fun z v => by
    rw [← T.rep_mul_apply, ← (hpc z).eq, T.rep_mul_apply]
  have hs : ∀ u v, ⟪T.rep p u, v⟫_ℂ = ⟪u, T.rep p v⟫_ℂ := fun u v => by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, hp.isSelfAdjoint.star_eq]
  refine (hf y z v hv _ (rep_mem_cone T hp hpc hw)).trans_eq
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  simp only [hg, hr, hc, hs]

/-- **The right quasi-identity is natural and on vacuum sectors it is the `1 ⊠ 1` isomorphism
followed by the closing of the gap**, for maps into a vacuum sector that are linear for a certain
interval around the upper defect point. -/
theorem exists_right_natural {H : DefectSector D E} {q} (h : IsRightQuasiIdentity O Φ H q)
    (Ω : VacuumFusion O) :
    ∃ σ c, IsRightCollapseIso O Φ D σ ∧
      IsVacuumMap (X := (O.vacuum _).sector.toBimodule) (X' := (O.vacuum D).sector.toBimodule) σ
        (O.vacuumIso _) (O.vacuumIso D) c ∧ ∃ (I : BiInterval) (hI : I.IsUpper), ∀ a P,
      (∀ x, a ∘L H.sector.upper I hI x = (O.vacuum D).sector.upper I hI x ∘L a) →
        IsFusedMap (O.rightFusion H _) (O.rightFusion (O.vacuum D) _) a (ContinuousLinearMap.id ℂ _)
          P → a ∘L (q : _ →L[ℂ] H.sector.space) =
            c ∘L (Ω.hom D (Defect.identity B)).toCLM ∘L P := by
  obtain ⟨-, ⟨σ, -, hσ, -, hup, -⟩, U, K, j, m, ⟨hUt, hU⟩, hm, hq⟩ := h
  obtain ⟨W, hW, hWup, hWc⟩ := exists_vacuumMap (O := O) hσ.1
  obtain ⟨J, hJ, w, ⟨hJ₁, hJ₂⟩, hw, hwH⟩ := exists_black j hm
  obtain ⟨R, hR, -, hRU⟩ := exists_isPositiveVector hUt
  obtain ⟨T, hT⟩ := Ω.exists_unitary D (Defect.identity B)
  choose t ht using exists_rightCoord hU
  have hhi : 1 ≤ J.hi := (show (1 : ℝ) ≤ 5 / 3 by norm_num).trans hJ₂
  let I : BiInterval := ⟨⟨-1, J.hi, by linarith⟩, by norm_num, show 0 < J.hi by linarith, true⟩
  have hI : I.IsUpper := ⟨rfl, show (-2 : ℝ) < -1 by norm_num, hJ.2⟩
  have hQ : ∀ {G : Defect A B} (Y : DefectSector D G),
      ∃ Q : Y.sector.space ≃ₗᵢ[ℂ] (O.whiskerRight Y (Defect.identity B)).sector.space,
        IsSecondUnit (X := Y.sector.firstBimodule)
          (Y := (O.vacuum (Defect.identity B)).sector.secondBimodule) U (O.rightFusion Y _).product
          (O.rightFusion Y _).iso Q :=
    fun Y => exists_isSecondUnit (X := Y.sector.firstBimodule) hU _ _
  obtain ⟨QH, hQH⟩ := hQ H
  obtain ⟨QD, hQD⟩ := hQ (O.vacuum D)
  refine ⟨σ, _, hσ, hW, I, hI, fun a P ha hP => ?_⟩
  let b := D.net.black (BiInterval.BlackEmb.incl (I := I) hJ.1 (le_refl J.hi)) w
  have hb : b ∈ unitary (D.net.alg I).Elements :=
    mem_unitary_of_isOrientedHom (D.net.black_oriented _) hw
  let t₁ : (D.net.alg standard.leftPart).Elements → (D.net.alg I).Elements :=
    fun n => D.net.map (BiInterval.Emb.incl (le_refl (-1 : ℝ))
      ((show 1 / 3 ≤ (5 / 3 : ℝ) by norm_num).trans hJ₂)) n
  let t₂ : (B.net.alg gluingInterval).Elements → (D.net.alg I).Elements :=
    fun y => D.net.black (BiInterval.BlackEmb.incl (I := I) hJ.1 (le_refl J.hi))
      (B.net.map (Interval.Emb.incl hJ₁ hJ₂) (B.net.map toGluingBlack y))
  have hY₁ : ∀ {G : Defect A B} (Y : DefectSector D G) n (η : Y.sector.space),
      Y.sector.upper I hI (t₁ n) η = Y.sector.upper _ BiInterval.isUpper_leftPart n η :=
    fun Y n η => DFunLike.congr_fun (Y.sector.upper_incl BiInterval.isUpper_leftPart hI _ _ n) η
  have hY₂ : ∀ {G : Defect A B} (Y : DefectSector D G) y (η : Y.sector.space),
      Y.sector.upper I hI (t₂ y) η = (Y.sector.firstBimodule.right y).unop η := fun Y y η => by
    rw [Y.sector.upper_black hJ hI le_rfl, Y.sector.black_incl isBlack_gluingBlack hJ]
    rfl
  let φ := O.fusion D (Defect.identity B)
  obtain ⟨hH₁, hH₂⟩ := rightUnit_act hQH
  obtain ⟨hD₁, hD₂⟩ := rightUnit_act hQD
  have hIs : I.lo ≤ standard.lo := le_refl (-1 : ℝ)
  have hIs' : standard.hi ≤ I.hi := hhi
  -- the quasi-identity, read on `H`
  have hqQ : ∀ η : H.sector.space, q (QH η) = H.sector.upper I hI b η := fun η => by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.middle B)
      (X := H.sector.firstBimodule) (A := (QH.trans q : H.sector.space →L[ℂ] H.sector.space))
      (B := H.sector.upper I hI b) fun ξ w => ?_) η
    exact (congrArg q (hQH ξ w)).trans ((hq ξ w).trans ((hwH H (ξ.1 w)).trans
      (DFunLike.congr_fun (H.sector.upper_black hJ hI le_rfl _) (ξ.1 w)).symm))
  have hqx : ∀ x (η : H.sector.space), q ((O.whiskerRight H (Defect.identity B)).sector.upper _
      isUpper_standard x (QH η)) =
        H.sector.upper I hI (D.net.map (BiInterval.Emb.incl hIs hIs') (σ x) * b) η := fun x η => by
    rw [map_mul, mul_apply_eq_comp, H.sector.upper_incl isUpper_standard hI, ← hqQ]
    exact hup x (QH η)
  -- the `1 ⊠ 1` isomorphism, followed by the closing of the gap
  let V : (O.vacuum D).sector.space ≃ₗᵢ[ℂ] (O.vacuum D).sector.space := QD.trans (T.trans W)
  have hVx : ∀ x ξ, W (T ((O.whiskerRight (O.vacuum D) (Defect.identity B)).sector.upper _
      isUpper_standard x (QD ξ))) = (O.vacuum D).sector.upper _ isUpper_standard (σ x) (V ξ) :=
    fun x ξ => by
    refine Eq.trans ?_ (hWup x (T (QD ξ)))
    rw [← hT, ← hT]
    exact congrArg W (hom_upper Ω D _ x (QD ξ))
  -- the products of positive vectors
  let P₀ : Set (O.standard D).space := {k | ∃ (ξ : (O.middle B).boundedVectors
    (O.vacuum D).sector.firstBimodule) (w : (O.middle B).space),
      IsPositiveVector R (O.vacuumIso D) ξ ∧ (O.vacuumIso (Defect.identity B)).symm (U w) ∈
        (O.standard (Defect.identity B)).cone ∧ k = (O.vacuumIso D).symm (ξ.1 w)}
  have hd : Dense (Submodule.span ℂ P₀ : Set (O.standard D).space) := by
    obtain ⟨-, -, -, hd, -⟩ := Operations.exists_turnedPresentation D (Defect.identity B) hR
      (O.rightFusion (O.vacuum D) (Defect.identity B)).product
    let e := (O.rightFusion (O.vacuum D) (Defect.identity B)).iso.trans
      (QD.symm.trans (O.vacuumIso D).symm)
    let g : (O.rightFusion (O.vacuum D) (Defect.identity B)).product.toBimodule.space →L[ℂ]
      (O.standard D).space := e
    have h : Dense (Submodule.span ℂ (g '' positiveTensors R (O.vacuumIso D)
        (O.vacuumIso (Defect.identity B)) _) : Set (O.standard D).space) := by
      rw [← ContinuousLinearMap.coe_coe, ← Submodule.map_span]
      exact e.surjective.denseRange.dense_image e.continuous hd
    refine h.mono (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨ξ, k, hξ, hk, rfl⟩, rfl⟩
    exact ⟨ξ, U.symm k, hξ, by rwa [U.apply_symm_apply], congrArg (O.vacuumIso D).symm
      (QD.symm_apply_eq.2 ((hQD ξ (U.symm k)).trans (congrArg (fun v => (O.rightFusion _ _).iso
        ((O.rightFusion _ _).product.tmul ξ v)) (U.apply_symm_apply k))).symm)⟩
  have key := eq_upper_of_generators H hI hIs hIs' (f₁ := fun x => φ.left standard x)
    (f₂ := fun x => φ.right standard x) (fun x => map_star (φ.left standard).toStarAlgHom x)
    (fun x => map_star (φ.right standard).toStarAlgHom x) (φ.generate standard) hσ.1.2 hb
    (t₁ := t₁) (t₂ := fun d => t₂ (t d))
    (fun x => ContinuousLinearMap.ext fun η => by
      rw [map_mul, mul_apply_eq_comp, hY₁]
      exact (hqQ _).symm.trans ((congrArg q (hH₁ x η).symm).trans (hqx _ η)))
    (fun x => ContinuousLinearMap.ext fun η => by
      rw [map_mul, mul_apply_eq_comp, hY₂]
      exact (hqQ _).symm.trans ((congrArg q (hH₂ x _ (ht x) η).symm).trans (hqx _ η)))
    (V := V) (fun x ξ => by
      rw [hY₁]
      exact (congrArg (fun v => W (T v)) (hD₁ x ξ).symm).trans (hVx _ ξ))
    (fun x ξ => by
      rw [hY₂]
      exact (congrArg (fun v => W (T v)) (hD₂ x _ (ht x) ξ).symm).trans (hVx _ ξ))
    hd (by
      rintro _ ⟨ξ, v, hξ, hv, rfl⟩
      refine ⟨?_, fun p => ?_⟩
      · have hk : (O.vacuumIso D).symm (ξ.1 v) ∈ (O.standard D).cone := by
          have h := IsConeMap.mem_cone (S := O.standard (Defect.identity B)) hξ ((hRU v).1 hv)
          exact (congrArg (fun v => (O.vacuumIso D).symm (ξ.1 v) ∈ (O.standard D).cone)
            (R.symm_apply_apply v)).mp h
        have e := (hwH (O.vacuum D) (O.vacuumIso D ((O.vacuumIso D).symm (ξ.1 v)))).symm
        obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso D
        have h := (O.standard D).mul_right_mem_cone (D.net.black j m) _ hk
        rw [(O.vacuum D).sector.upper_black hJ hI le_rfl, e, (D.net.black_oriented j).map_star]
        refine (congrArg (· ∈ (O.standard D).cone) ?_).mpr h
        exact (O.vacuumIso D).symm_apply_eq.2 ((congrArg _ (hr _ _).symm).trans (hl _ _).symm)
      · let K := (O.vacuum D).sector
        have hp : K.upper _ isUpper_standard (p.proj standard) =
            K.firstBimodule.left (p.proj standard.leftPart) := by
          have h := K.upper_incl BiInterval.isUpper_leftPart isUpper_standard (le_refl (-1 : ℝ))
            (show 1 / 3 ≤ (1 : ℝ) by norm_num) (p.proj standard.leftPart)
          rwa [p.map_proj] at h
        let ξ' := (O.middle B).boundedVectorsComp (K.firstBimodule.left (p.proj standard.leftPart))
          (ConnesFusion.left_comp_right K.firstBimodule _) ξ
        have he : ∀ v, ξ'.1 v = O.vacuumIso D ((O.standard D).rep (p.proj standard)
            ((O.vacuumIso D).symm (ξ.1 v))) := fun v => by
          refine (DFunLike.congr_fun hp (ξ.1 v)).symm.trans ?_
          refine Eq.trans ?_ ((O.isBimoduleUnitary_vacuumIso D).1 _ _).symm
          exact congrArg _ ((O.vacuumIso D).apply_symm_apply _).symm
        have hξ' : IsPositiveVector R (O.vacuumIso D) ξ' :=
          isConeMap_rep hξ (p.isStarProjection standard) (p.commute standard) fun v =>
            (O.vacuumIso D).symm_apply_eq.2 (he (R.symm v))
        have h := (Ω.isPositiveUnitary D (Defect.identity B)).2.2 R ξ' (U v) hR hξ' hv
        rw [← he]
        exact hWc _ ((congrArg (fun v => (O.vacuumIso _).symm v ∈
          (O.standard (O.comp D (Defect.identity B))).cone) ((hT _).symm.trans
            (congrArg (SectorHom.toCLM (Ω.hom D (Defect.identity B))) (hQD ξ' v)))).mpr h)) ha
  refine ContinuousLinearMap.ext fun ζ => ?_
  obtain ⟨η, rfl⟩ := QH.surjective ζ
  have e : P (QH η) = QD (a η) := by
    refine DFunLike.congr_fun (StandardForm.ext_boundedRange (T := O.middle B)
      (X := H.sector.firstBimodule) (A := P ∘L (QH : H.sector.space →L[ℂ] _))
      (B := (QD : (O.vacuum D).sector.space →L[ℂ] _) ∘L a) fun ξ v => ?_) η
    let ξ' := (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
      (X' := (O.vacuum D).sector.firstBimodule) a (fun y => ContinuousLinearMap.ext fun η =>
        (congrArg a (hY₂ H y η).symm).trans ((DFunLike.congr_fun (ha _) η).trans
          (hY₂ (O.vacuum D) y (a η)))) ξ
    exact (congrArg P (hQH ξ v)).trans ((((O.rightFusion (O.vacuum D) _).iso.symm_apply_eq.1
      (hP.map_tmul ξ ξ' (U v) fun _ => rfl))).trans (hQD ξ' v).symm)
  exact (congrArg a (hqQ η)).trans ((DFunLike.congr_fun (ha b) η).trans ((key η).symm.trans
    (congrArg W ((hT _).symm.trans
      (congrArg (SectorHom.toCLM (Ω.hom D (Defect.identity B))) e.symm)))))

end Comparison

end AdditionalLemmas.ConformalNets

end
