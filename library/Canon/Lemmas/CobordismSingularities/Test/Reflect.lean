import Canon.Bordism.Higher.FramedBoundary
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.CobordismProgram.Fold.Family
import Canon.Lemmas.CobordismProgram.Fold.Graph

/-!
# Framing a symmetric double

A family that is symmetric in the hyperplane `x₀ = 0` and is framed on its half, with the unit
vector of `x₀` as the last vector of the frame at the hyperplane and the others tangent to it, is
framed as a whole: on the other half the frame is reflected and its last coordinate negated.

## Main results

* `CobordismSingularities.Test.exists_strSimplex_reflect`: the framed double.
-/

open Bundle HigherBord
open scoped ContDiff

namespace CobordismSingularities.Test

open CobordismProgram.Fold (FrGraph vecCoord vecUnit foldPoint multiplier vertMap
  mem_verticalSpace_foldPoint_preimage)

noncomputable section

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The reflection of a vector in the hyperplane of the first coordinate. -/
def reflVec (r d : ℕ) : ((Fin (r + 1) → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin (r + 1) → ℝ) × (Fin d → ℝ) :=
  LinearMap.id - ((2 : ℝ) • vecCoord r d).smulRight (vecUnit r d)

/-- The reflected vector. -/
theorem reflVec_apply (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    reflVec r d u = u - (2 * vecCoord r d u) • vecUnit r d := rfl

/-- The reflection is an involution. -/
theorem reflVec_reflVec (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    reflVec r d (reflVec r d u) = u := by
  simp only [reflVec_apply, map_sub, map_smul, CobordismProgram.Fold.vecCoord_vecUnit,
    mul_one]
  match_scalars <;> ring

/-- The reflection of a point in the hyperplane of the first coordinate. -/
def reflPoint (x : Total (r + 1) d l) : Total (r + 1) d l :=
  (Function.update x.1 0 (-(x.1 0)), x.2)

/-- The reflection of a point is continuous. -/
theorem continuous_reflPoint : Continuous (reflPoint (r := r) (d := d) (l := l)) :=
  ((continuous_fst.update 0 ((continuous_apply 0).comp continuous_fst).neg)).prodMk continuous_snd

/-- The reflection of a point changes the sign of its first coordinate. -/
theorem reflPoint_fst_zero (x : Total (r + 1) d l) : (reflPoint x).1 0 = -(x.1 0) := by
  simp [reflPoint]

/-- The reflection is an involution. -/
theorem reflPoint_reflPoint (x : Total (r + 1) d l) : reflPoint (reflPoint x) = x := by
  refine Prod.ext ?_ rfl
  show Function.update (Function.update x.1 0 (-(x.1 0))) 0 (-(reflPoint x).1 0) = x.1
  rw [reflPoint_fst_zero, neg_neg, Function.update_idem, Function.update_eq_self]

/-- The reflection fixes the hyperplane. -/
theorem reflPoint_of_eq_zero {x : Total (r + 1) d l} (h : x.1 0 = 0) : reflPoint x = x := by
  refine Prod.ext ?_ rfl
  show Function.update x.1 0 (-(x.1 0)) = x.1
  rw [h, neg_zero, ← h, Function.update_eq_self]

/-- A symmetric family has reflected vertical spaces. -/
theorem reflVec_mem_verticalSpace (σ : PBordSimplex (r + 1) n d k l)
    (hsym : ∀ x ∈ σ.M, reflPoint x ∈ σ.M) {x : Total (r + 1) d l} (hx : x ∈ σ.M)
    {u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)} (hu : u ∈ verticalSpace σ.M x) :
    reflVec r d u ∈ verticalSpace σ.M (reflPoint x) := by
  let X : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ := fun p => -p.1
  have hfd : ∀ p, fderiv ℝ X p =
      -(ContinuousLinearMap.fst ℝ ℝ ((Fin d → ℝ) × (Fin (l + 1) → ℝ))) := fun p =>
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg).fderiv
  have hfold : ∀ y : Total (r + 1) d l, foldPoint X y = reflPoint y := fun y =>
    CobordismProgram.Fold.foldPoint_eq X y
  have hpre : foldPoint X ⁻¹' σ.M = σ.M := by
    ext y
    show foldPoint X y ∈ σ.M ↔ _
    rw [hfold]
    exact ⟨fun h => reflPoint_reflPoint y ▸ hsym _ h, hsym y⟩
  have hm : multiplier X x = -1 := by simp [multiplier, hfd]
  have h := (mem_verticalSpace_foldPoint_preimage σ isOpen_univ
    (X := X) contDiff_fst.neg.contDiffOn (fun _ _ => trivial) (x := x) (hpre.symm ▸ hx)
    (Or.inl (by rw [hm]; norm_num)) u).1 (hpre.symm ▸ hu)
  rw [hfold] at h
  have hv : vertMap X x u = reflVec r d u := by
    have hs : ∀ w, CobordismProgram.Fold.slope X x w = 0 := fun w => by
      simp [CobordismProgram.Fold.slope, hfd]
    simp only [vertMap, CobordismProgram.Fold.shear, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.snd_apply,
      hs, hm, zero_smul, add_zero, reflVec_apply, smul_eq_mul]
    match_scalars <;> ring
  exact hv ▸ h

/-- Negating the last coordinate of a value. -/
def negLast (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.id -
    ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n) :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ)).smulRight (EuclideanSpace.single (Fin.last n) 1)

/-- The value with negated last coordinate. -/
theorem negLast_apply (a : EuclideanSpace ℝ (Fin (n + 1))) :
    negLast n a = a - (2 * a (Fin.last n)) • EuclideanSpace.single (Fin.last n) 1 := rfl

/-- Negating the last coordinate twice changes nothing. -/
theorem negLast_negLast (a : EuclideanSpace ℝ (Fin (n + 1))) : negLast n (negLast n a) = a := by
  simp only [negLast_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_pos,
    smul_eq_mul, mul_one]
  match_scalars <;> ring

/-- The vertical vectors of a family at the points with nonnegative first coordinate. -/
def halfBundle (M : Set (Total (r + 1) d l)) :
    Set (Total (r + 1) d l × ((Fin (r + 1) → ℝ) × (Fin d → ℝ))) :=
  {q | q ∈ verticalBundle M ∧ 0 ≤ q.1.1 0}

/-- The triples of a framing `F` of the half of a family. -/
def halfGraph {M : Set (Total (r + 1) d l)} (F : halfBundle M → EuclideanSpace ℝ (Fin (n + 1))) :
    Set (FrGraph n d l) :=
  Set.range fun q : halfBundle M =>
    ((q.1.1.toInf, (extendZero (r + 1) q.1.2.1, q.1.2.2)),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) PUnit.unit (F q))

/-- **The framed double.** A family symmetric in the hyperplane, with a continuous framing of its
half whose last vector at the hyperplane is the unit vector of `x₀`, the others being tangent to
it, is a framed family that crosses the hyperplane transversally, inward framed, and whose part
over the half-space is the given one. -/
theorem exists_strSimplex_reflect (σ : PBordSimplex (r + 1) (n + 1) d k l)
    (hsym : ∀ x ∈ σ.M, reflPoint x ∈ σ.M)
    (F : halfBundle σ.M → EuclideanSpace ℝ (Fin (n + 1))) (hF : Continuous F)
    (hlin : ∀ x ∈ σ.M, 0 ≤ x.1 0 →
      ∃ e : verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        ∀ q : halfBundle σ.M, ∀ hq : q.1.1 = x, F q = e ⟨q.1.2, hq ▸ q.2.1.2⟩)
    (hwall : ∀ q : halfBundle σ.M, q.1.1.1 0 = 0 →
      F q (Fin.last n) = vecCoord r d q.1.2 ∧ vecUnit r d ∈ verticalSpace σ.M q.1.1 ∧
        (q.1.2 = vecUnit r d → F q = EuclideanSpace.single (Fin.last n) 1)) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      τ.toPBordSimplex = σ ∧
      τ.graphInf ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) d l = halfGraph F ∧
      GraphInf.IsTransverse σ.I τ.graphInf ∧ GraphInf.IsInwardFramed τ.graphInf := by
  classical
  choose e he using hlin
  have hR : ∀ x : σ.M, ∀ u : verticalSpace σ.M x.1,
      reflVec r d u.1 ∈ verticalSpace σ.M (reflPoint x.1) := fun x u =>
    reflVec_mem_verticalSpace σ hsym x.2 u.2
  have hneg : ∀ x : Total (r + 1) d l, ¬ 0 ≤ x.1 0 → 0 ≤ (reflPoint x).1 0 := fun x h => by
    rw [reflPoint_fst_zero]
    exact neg_nonneg.2 (not_le.1 h).le
  let R : ∀ x : σ.M, verticalSpace σ.M x.1 ≃ₗ[ℝ] verticalSpace σ.M (reflPoint x.1) := fun x =>
    LinearEquiv.ofLinearMap ((reflVec r d).restrict fun u hu => hR x ⟨u, hu⟩)
      ((reflVec r d).restrict fun u hu => by
        have := reflVec_mem_verticalSpace σ hsym (hsym _ x.2) hu
        rwa [reflPoint_reflPoint] at this)
      (LinearMap.ext fun u => Subtype.ext (reflVec_reflVec u.1))
      (LinearMap.ext fun u => Subtype.ext (reflVec_reflVec u.1))
  let D : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearEquiv.ofLinearMap (negLast n) (negLast n) (LinearMap.ext negLast_negLast)
      (LinearMap.ext negLast_negLast)
  let triv : ∀ x : σ.M, verticalSpace σ.M x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun x =>
    if h : 0 ≤ x.1.1 0 then e x.1 x.2 h
    else (R x).trans ((e _ (hsym _ x.2) (hneg _ h)).trans D)
  let G : verticalBundle σ.M → EuclideanSpace ℝ (Fin (n + 1)) := fun q =>
    triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩
  have hpos : ∀ (q : verticalBundle σ.M) (h : 0 ≤ q.1.1.1 0), G q = F ⟨q.1, q.2, h⟩ :=
    fun q h => by
      simp only [G, triv, h, dite_true]
      exact (he _ q.2.1 h ⟨q.1, q.2, h⟩ rfl).symm
  let Q : verticalBundle σ.M → verticalBundle σ.M := fun q =>
    ⟨(reflPoint q.1.1, reflVec r d q.1.2), hsym _ q.2.1, hR ⟨_, q.2.1⟩ ⟨_, q.2.2⟩⟩
  have hnp : ∀ (q : verticalBundle σ.M) (h : q.1.1.1 0 ≤ 0),
      G q = negLast n (F ⟨(Q q).1, (Q q).2, by
        show 0 ≤ (reflPoint q.1.1).1 0
        rw [reflPoint_fst_zero]; exact neg_nonneg.2 h⟩) := by
    intro q h
    rcases h.eq_or_lt with h0 | h0
    · have hle : 0 ≤ q.1.1.1 0 := h0.ge
      let p : halfBundle σ.M := ⟨q.1, q.2, hle⟩
      obtain ⟨hlast, hun, hval⟩ := hwall p h0
      have hQ : reflPoint q.1.1 = q.1.1 := reflPoint_of_eq_zero h0
      have hF1 : e _ q.2.1 hle ⟨vecUnit r d, hun⟩ = EuclideanSpace.single (Fin.last n) 1 :=
        (he _ q.2.1 hle ⟨(q.1.1, vecUnit r d), ⟨q.2.1, hun⟩, hle⟩ rfl).symm.trans
          ((hwall ⟨(q.1.1, vecUnit r d), ⟨q.2.1, hun⟩, hle⟩ h0).2.2 rfl)
      have hu : (⟨reflVec r d q.1.2, hQ ▸ (Q q).2.2⟩ : verticalSpace σ.M q.1.1) =
          ⟨q.1.2, q.2.2⟩ - (2 * vecCoord r d q.1.2) • ⟨vecUnit r d, hun⟩ :=
        Subtype.ext (reflVec_apply _)
      have hFQ := he q.1.1 q.2.1 hle ⟨(Q q).1, (Q q).2, (show 0 ≤ (reflPoint q.1.1).1 0 by
        rw [hQ]; exact hle)⟩ hQ
      rw [hpos q hle, hFQ]
      show F p = _
      have hFp : F p = e _ q.2.1 hle ⟨q.1.2, q.2.2⟩ := he _ q.2.1 hle p rfl
      rw [show (⟨(Q q).1.2, hQ ▸ (Q q).2.2⟩ : verticalSpace σ.M q.1.1) = _ from hu, map_sub,
        map_smul, hF1, ← hFp, negLast_apply]
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_pos, smul_eq_mul, mul_one,
        hlast]
      match_scalars <;> ring
    · simp only [G, triv, not_le.2 h0, dite_false, LinearEquiv.trans_apply]
      show negLast n _ = _
      exact congrArg (negLast n) (he _ (hsym _ q.2.1) (hneg _ (not_le.2 h0))
        ⟨(Q q).1, (Q q).2, hneg _ (not_le.2 h0)⟩ rfl).symm
  have hy : Continuous fun q : verticalBundle σ.M => q.1.1.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have hGc : Continuous G := by
    have hcov : {q : verticalBundle σ.M | 0 ≤ q.1.1.1 0} ∪ {q | q.1.1.1 0 ≤ 0} = Set.univ :=
      Set.eq_univ_of_forall fun q => le_total 0 (q.1.1.1 0)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hy)
      (isClosed_le hy continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hF.comp (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _)).congr
          fun q => (hpos q.1 q.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (((negLast n).continuous_of_finiteDimensional.comp hF).comp
        (Continuous.subtype_mk (((continuous_reflPoint.comp continuous_fst).prodMk
          ((reflVec r d).continuous_of_finiteDimensional.comp continuous_snd)).comp
            (continuous_subtype_val.comp continuous_subtype_val)) _)).congr
          fun q => (hnp q.1 q.2).symm
  let τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l :=
    StrSimplex.ofContinuous σ (fun _ => PUnit.unit) continuous_const triv
      ((Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin (n + 1)))).continuous_iff.2
        (continuous_const.prodMk hGc))
  have hzero : ∀ q : verticalBundle σ.M,
      ((q.1.1.toInf, (extendZero (r + 1) q.1.2.1, q.1.2.2)) :
        TotalInf d l × ((ℕ → ℝ) × (Fin d → ℝ))).1.1 0 = q.1.1.1 0 := fun q => by
    simp [Total.toInf, extendZero]
  have hunit : ∀ z ∈ τ.graphInf, z.1.1.1 0 = 0 →
      ∃ z' ∈ τ.graphInf, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0 ∧ ∀ i, z'.1.2.2 i = 0 := by
    rintro _ ⟨q, rfl⟩ h0
    have h0' : q.1.1.1 0 = 0 := (hzero q).symm.trans h0
    refine ⟨_, ⟨⟨(q.1.1, vecUnit r d), q.2.1, (hwall ⟨q.1, q.2, h0'.ge⟩ h0').2.1⟩, rfl⟩, rfl, ?_,
      fun i => rfl⟩
    simp [extendZero, vecUnit]
  refine ⟨τ, rfl, ?_, ⟨fun z hz h0 => ?_, fun i j z hz h0 _ _ => ?_⟩, ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨q, rfl⟩, h0⟩
      have h0' : 0 ≤ q.1.1.1 0 := (hzero q).le.trans' h0
      exact ⟨⟨q.1, q.2, h0'⟩, Prod.ext rfl
        (TotalSpace.ext rfl (heq_of_eq (hpos q h0').symm))⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨⟨q.1, q.2.1⟩, Prod.ext rfl
        (TotalSpace.ext rfl (heq_of_eq (hpos ⟨q.1, q.2.1⟩ q.2.2)))⟩,
        q.2.2.trans (hzero ⟨q.1, q.2.1⟩).ge⟩
  · obtain ⟨z', hz', hp, hne, -⟩ := hunit z hz h0
    exact ⟨z', hz', hp, hne⟩
  · obtain ⟨z', hz', hp, hne, hv⟩ := hunit z hz h0
    exact ⟨z', hz', hp, hne, fun i' _ => hv i'⟩
  · rintro _ ⟨q, rfl⟩ h0
    have h0' : q.1.1.1 0 = 0 := (hzero q).symm.trans h0
    show SignType.sign (G q (Fin.last n)) = _
    rw [hpos q h0'.ge, (hwall ⟨q.1, q.2, h0'.ge⟩ h0').1]
    simp [extendZero, vecCoord]

end

end CobordismSingularities.Test
