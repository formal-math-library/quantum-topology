/-
The completed hyperboloid of a system of sites as the half-space with the parabolic fixed points.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Separation
import Canon.Lemmas.Hyperbolic.SiteCells.Gluing
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres

/-!
# The glued tetrahedra and the cusp compactification

When a group of isometries acts on a system of sites through its action on the half-space and its
null sites lie over the parabolic fixed points, the completed hyperboloid maps equivariantly and
bijectively onto the half-space with these points. The glued orbits of tetrahedra then map
continuously and bijectively onto the cusp compactification.

## Main results

* `Hyperbolic.SiteCells.Sites.Action.IsModelOf`
* `Hyperbolic.SiteCells.Sites.Action.IsModelOf.gluedMap`, `gluedMap_bijective`
-/

noncomputable section

open Set
open SingularSubdivision (Splx)
open scoped MatrixGroups OnePoint

namespace Hyperbolic.SiteCells.Sites.Action

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {ι : Type*} [MulAction Γ ι]
  {S : Sites ι}

/-- The action on the sites is that of the group on the half-space, and the null sites are
horoball vectors over exactly the parabolic fixed points. -/
structure IsModelOf (ρ : S.Action Γ) : Prop where
  rep_ofPoint : ∀ (γ : Γ) p,
    ρ.rep γ (ofPoint p) = ofPoint ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)
  exists_horoballVector : ∀ a : ρ.idealSites, ∃ h : SL(2, ℂ), S.site a = horoballVector h
  isParabolicFixedPoint_iff : ∀ p,
    IsParabolicFixedPoint Γ p ↔ ∃ a : ρ.idealSites, nullPoint (S.site a) = p

namespace IsModelOf

variable {ρ : S.Action Γ} (hM : ρ.IsModelOf)

/-- The parabolic fixed point of a null site. -/
def idealCusp (a : ρ.idealSites) : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p} :=
  ⟨nullPoint (S.site a), (hM.isParabolicFixedPoint_iff _).2 ⟨a, rfl⟩⟩

/-- The completed hyperboloid in the half-space with the parabolic fixed points. -/
def toCuspidalFun (z : ρ.ballSystem.Hat) : CuspidalHalfSpace Γ :=
  Sum.elim (fun x => CuspidalHalfSpace.ofPoint (rayPoint x.vec x.vec_mem_future))
    (fun a => CuspidalHalfSpace.ofCusp (hM.idealCusp a)) z

/-- The vector of the point on the ray of a point of the hyperboloid. -/
theorem ofPoint_rayPoint_vec (x : ρ.Point) : ofPoint (rayPoint x.vec x.vec_mem_future) = x.vec := by
  have h := smul_ofPoint_rayPoint x.vec_mem_future
  rwa [x.quad_vec, Real.sqrt_one, one_smul] at h

/-- The linear map of an element is the congruence of a matrix of it. -/
theorem rep_eq_congruence (hM : ρ.IsModelOf) {γ : Γ} {A : SL(2, ℂ)} (hA : moebius A = γ.1) :
    ρ.rep γ = congruence A :=
  ext_ofPoint fun p => by
    rw [hM.rep_ofPoint, congruence_ofPoint, ← hA]
    rfl

include hM in
/-- The action preserves orientation. -/
theorem det_rep_pos (hΓ : Γ ≤ orientationPreserving) (γ : Γ) : 0 < LinearMap.det (ρ.rep γ) := by
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
  rw [hM.rep_eq_congruence hA]
  exact det_congruence_pos A

/-- The parabolic fixed point of a translated null site. -/
theorem idealCusp_smul {γ : Γ} {A : SL(2, ℂ)} (hA : moebius A = γ.1) (a : ρ.idealSites) :
    (hM.idealCusp (γ • a)).1 = moebiusAtInfinity A (hM.idealCusp a).1 := by
  obtain ⟨h, hh⟩ := hM.exists_horoballVector a
  show nullPoint (S.site (γ • a.1)) = moebiusAtInfinity A (nullPoint (S.site a))
  rw [← ρ.rep_site, hM.rep_eq_congruence hA, hh, horoballVector, ← Module.End.mul_apply,
    ← map_mul, ← horoballVector, ← horoballVector, nullPoint_horoballVector,
    nullPoint_horoballVector, moebiusAtInfinity_mul]

/-- Different null sites lie over different parabolic fixed points. -/
theorem idealCusp_injective : Function.Injective hM.idealCusp := fun a b hab => by
  by_contra hne
  have hlt := S.polar_lt fun e => hne (Subtype.ext e)
  rw [polar_self, show quad (S.site a) = 0 from a.2,
    polar_eq_zero_of_nullPoint_eq a.2 b.2 (congrArg Subtype.val hab)] at hlt
  simp at hlt

/-- The map is bijective. -/
theorem toCuspidalFun_bijective : Function.Bijective hM.toCuspidalFun := by
  refine ⟨?_, ?_⟩
  · rintro (x | a) (y | b) h
    · refine congrArg Sum.inl (Point.vec_injective ?_)
      rw [← ofPoint_rayPoint_vec x, ← ofPoint_rayPoint_vec y]
      exact congrArg ofPoint (Sum.inl_injective h)
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (hM.idealCusp_injective (Sum.inr_injective h))
  · rintro (p | p)
    · refine ⟨ρ.ballSystem.incl ⟨ofPoint p, ofPoint_mem_future p, quad_ofPoint p⟩,
        congrArg Sum.inl (ofPoint_injective ?_)⟩
      exact ofPoint_rayPoint_vec _
    · obtain ⟨a, ha⟩ := (hM.isParabolicFixedPoint_iff _).1 p.2
      exact ⟨ρ.ballSystem.ideal a, congrArg Sum.inr (Subtype.ext ha)⟩

/-- The map is continuous: every horoball at the point of a null site contains the points at
which the value of the site is small. -/
theorem continuous_toCuspidalFun : Continuous hM.toCuspidalFun := by
  have hray : Continuous fun x : ρ.Point => rayPoint x.vec x.vec_mem_future :=
    continuous_rayPoint.comp (Point.continuous_vec.subtype_mk fun x => x.vec_mem_future)
  refine continuous_generateFrom_iff.2 ?_
  rintro _ (⟨V, hV, rfl⟩ | ⟨A, p, hA, rfl⟩)
  · refine ⟨?_, fun a ha => ?_⟩
    · convert hV.preimage hray using 1
      ext x
      refine ⟨fun ⟨y, hy, e⟩ => ?_, fun hx => ⟨_, hx, rfl⟩⟩
      obtain rfl := Sum.inl_injective e
      exact hy
    · obtain ⟨y, -, e⟩ := ha
      exact (Sum.inl_ne_inr e).elim
  · refine ⟨?_, fun a ha => ?_⟩
    · have ho : IsOpen {q : UpperHalfSpace | 1 < q.t} :=
        isOpen_lt continuous_const (continuous_snd.comp UpperHalfSpace.continuous_coords)
      have hA' : IsOpen (horoball A) :=
        (IsometryEquiv.constSMul (X := UpperHalfSpace) A).toHomeomorph.isOpenMap _ ho
      convert hA'.preimage hray using 1
      ext x
      constructor
      · rintro (e | ⟨y, hy, e⟩)
        · exact (Sum.inl_ne_inr e).elim
        · obtain rfl := Sum.inl_injective e
          exact hy
      · exact fun hx => Or.inr ⟨_, hx, rfl⟩
    · have hap : nullPoint (S.site a) = p.1 := by
        rcases ha with e | ⟨y, -, e⟩
        exacts [congrArg Subtype.val (Sum.inr_injective e), (Sum.inl_ne_inr e).elim]
      obtain ⟨h, hh⟩ := hM.exists_horoballVector a
      obtain ⟨c, hc, hball⟩ := exists_horoball_eq_of_infty_eq
        (A := A) (B := h) (by rw [hA, ← hap, hh, nullPoint_horoballVector])
      refine Filter.mem_comap.2 ⟨Iio (1 / c), Iio_mem_nhds (one_div_pos.2 hc), fun x hx =>
        Or.inr ⟨_, ?_, rfl⟩⟩
      rw [hball]
      refine ⟨h⁻¹ • rayPoint x.vec x.vec_mem_future, ?_, smul_inv_smul h _⟩
      simp only [mem_preimage, mem_Iio, Sites.value] at hx
      rw [← ofPoint_rayPoint_vec x, hh,
        ← smul_inv_smul h (rayPoint x.vec x.vec_mem_future)] at hx
      change polar (horoballVector h) (ofPoint _) < _ at hx
      rw [polar_horoballVector,
        one_div_lt_one_div (UpperHalfSpace.t_pos _) hc] at hx
      exact hx

/-- The completed hyperboloid maps to the half-space with the parabolic fixed points. -/
def toCuspidal : C(ρ.ballSystem.Hat, CuspidalHalfSpace Γ) :=
  ⟨hM.toCuspidalFun, hM.continuous_toCuspidalFun⟩

/-- The map is equivariant. -/
theorem toCuspidal_smul {γ : Γ} {A : SL(2, ℂ)} (hA : moebius A = γ.1) (z : ρ.ballSystem.Hat) :
    hM.toCuspidal (γ • z) = CuspidalHalfSpace.translate A (hA ▸ γ.2) (hM.toCuspidal z) := by
  rcases z with x | a
  · refine congrArg Sum.inl (ofPoint_injective ?_)
    rw [ofPoint_rayPoint_vec, Point.vec_smul, hM.rep_eq_congruence hA]
    conv_lhs => rw [← ofPoint_rayPoint_vec x, congruence_ofPoint]
    rfl
  · exact congrArg Sum.inr (Subtype.ext (hM.idealCusp_smul hA a))

include hM in
/-- Two points lie over one point of the compactification exactly when they are translates. -/
theorem mk_toCuspidal_eq_iff (hΓ : Γ ≤ orientationPreserving) (z w : ρ.ballSystem.Hat) :
    CuspCompactification.mk (hM.toCuspidal z) = CuspCompactification.mk (hM.toCuspidal w) ↔
      ∃ γ : Γ, γ • z = w := by
  constructor
  · intro h
    obtain ⟨A, hA, he⟩ := (CuspCompactification.mk_eq_mk_iff hΓ).1 h
    refine ⟨⟨moebius A, hA⟩, hM.toCuspidalFun_bijective.1 ?_⟩
    exact (hM.toCuspidal_smul (γ := ⟨moebius A, hA⟩) rfl z).trans he
  · rintro ⟨γ, rfl⟩
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
    rw [hM.toCuspidal_smul hA, CuspidalHalfSpace.mk_translate]

variable [DecidableEq ι] {C : S.Centres} (hC : ρ.IsEquivariant C) (hΓ : Γ ≤ orientationPreserving)

/-- The lift of a numbered tetrahedron. -/
def liftSimplex (t : Fin (ρ.gluing C hC (hM.det_rep_pos hΓ)).numTet) :
    C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace Γ) :=
  hM.toCuspidal.comp (ρ.realise C (ρ.gluingRep C hC (hM.det_rep_pos hΓ) t))

/-- The glued tetrahedra in the cusp compactification. -/
def gluedMap : (ρ.gluing C hC (hM.det_rep_pos hΓ)).Space → CuspCompactification Γ :=
  Quot.lift (fun x => CuspCompactification.mk (hM.liftSimplex hC hΓ x.1 x.2)) fun x y h => by
    obtain ⟨g, hg⟩ := ρ.exists_smul_eq_of_glueStep C hC _ h
    exact ((hM.mk_toCuspidal_eq_iff hΓ _ _).2 ⟨g, hg⟩).symm

/-- The map is continuous. -/
theorem continuous_gluedMap : Continuous (hM.gluedMap hC hΓ) := by
  refine continuous_quot_lift _ ?_
  refine continuous_prod_of_discrete_left.2 fun t => ?_
  exact continuous_quot_mk.comp (hM.liftSimplex hC hΓ t).continuous

/-- **The glued tetrahedra are the cusp compactification.** -/
theorem gluedMap_bijective : Function.Bijective (hM.gluedMap hC hΓ) := by
  refine ⟨?_, fun q => ?_⟩
  · rintro ⟨t, x⟩ ⟨u, y⟩ h
    obtain ⟨g, hg⟩ := (hM.mk_toCuspidal_eq_iff hΓ _ _).1 h
    exact ρ.toSpace_eq_of_smul_realise_eq C hC _ hg
  · obtain ⟨w, rfl⟩ := CuspCompactification.surjective_mk q
    obtain ⟨z, rfl⟩ := hM.toCuspidalFun_bijective.2 w
    obtain ⟨t, x, g, rfl⟩ := ρ.exists_smul_realise_gluingRep_eq C hC (hM.det_rep_pos hΓ) z
    refine ⟨(ρ.gluing C hC (hM.det_rep_pos hΓ)).toSpace t x, ?_⟩
    exact (hM.mk_toCuspidal_eq_iff hΓ _ _).2 ⟨g, rfl⟩

end IsModelOf

end Hyperbolic.SiteCells.Sites.Action
