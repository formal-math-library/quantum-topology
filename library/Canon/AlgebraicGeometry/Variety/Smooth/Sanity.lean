import Canon.AlgebraicGeometry.Variety.Smooth
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID

noncomputable section

universe u

open IsLocalRing AlgebraicGeometry CategoryTheory

namespace SmoothSanity

section LocalDimension

variable {T : Type*} [TopologicalSpace T]

/-- A subspace containing a point has dimension `≥ 0`. -/
theorem zero_le_topologicalKrullDim_of_mem {U : Set T} {x : T} (hx : x ∈ U) :
    0 ≤ topologicalKrullDim U := by
  have : Nonempty (TopologicalSpace.IrreducibleCloseds U) :=
    ⟨⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- The local dimension at a point is at most the dimension of the space. -/
theorem topologicalKrullDimAt_le (x : T) : localTopologicalKrullDim x ≤ topologicalKrullDim T :=
  (iInf₂_le Set.univ isOpen_univ).trans ((iInf_le _ (Set.mem_univ x)).trans
    (topologicalKrullDim_subspace_le _ _))

/-- Dimension zero: in a space with at most one point the local dimension is `0`.
Catalogue: rt-not-local-dimension-point. -/
theorem topologicalKrullDimAt_of_subsingleton [Subsingleton T] (x : T) :
    localTopologicalKrullDim x = 0 := by
  refine le_antisymm ((topologicalKrullDimAt_le x).trans
    (topologicalKrullDim_zero_of_discreteTopology T)) ?_
  exact le_iInf₂ fun U _ ↦ le_iInf fun hx ↦ zero_le_topologicalKrullDim_of_mem hx

/-- At the open point `True` of the Sierpiński space the local dimension is `0`, although the
space has dimension `1`: the open neighbourhood `{True}` is a point.
Catalogue: rt-not-local-dimension-point. -/
theorem topologicalKrullDimAt_true : localTopologicalKrullDim True = 0 := by
  refine le_antisymm ?_ (le_iInf₂ fun U _ ↦ le_iInf fun hx ↦ zero_le_topologicalKrullDim_of_mem hx)
  refine (iInf₂_le {True} isOpen_singleton_true).trans ((iInf_le _ (Set.mem_singleton _)).trans ?_)
  exact topologicalKrullDim_zero_of_discreteTopology _

/-- At the closed point `False` of the Sierpiński space the local dimension is the dimension of the
whole space: its only open neighbourhood is the space itself.
Catalogue: rt-not-local-dimension-point. -/
theorem topologicalKrullDimAt_false : localTopologicalKrullDim False = topologicalKrullDim Prop := by
  refine le_antisymm (topologicalKrullDimAt_le False) (le_iInf₂ fun U hU ↦ le_iInf fun h ↦ ?_)
  have hU' : U = Set.univ := by
    have := hU.mem_nhds h
    rwa [nhds_false, Filter.mem_top] at this
  subst hU'
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Prop).isHomeomorph).ge

/-- Along a single point `{x}`, `dim_{x} T = dim_x T`.
Catalogue: rt-not-dimension-variety-along-closed-subset. -/
theorem topologicalKrullDimAlong_singleton (x : T) :
    topologicalKrullDimAlong ({x} : Set T) = localTopologicalKrullDim x :=
  iSup_singleton

/-- The empty subset: `dim_∅ T = ⊥` (the empty supremum).
Catalogue: rt-not-dimension-variety-along-closed-subset. -/
theorem topologicalKrullDimAlong_empty : topologicalKrullDimAlong (∅ : Set T) = ⊥ :=
  iSup_emptyset

/-- Along the whole Sierpiński space the dimension is attained at the closed point: `dim_{Prop}
Prop = max(dim_True, dim_False) = dim Prop`.
Catalogue: rt-not-dimension-variety-along-closed-subset. -/
theorem topologicalKrullDimAlong_univ_prop :
    topologicalKrullDimAlong (Set.univ : Set Prop) = topologicalKrullDim Prop :=
  le_antisymm (iSup₂_le fun x _ ↦ topologicalKrullDimAt_le x)
    (le_iSup₂_of_le False (Set.mem_univ _) topologicalKrullDimAt_false.ge)

end LocalDimension

section Differential

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]

/-- `f - a ∈ 𝔪` when `a ∈ k` is the value of `f`. -/
theorem sub_algebraMap_mem {f : R} {a : k} (ha : residue R f = algebraMap k _ a) :
    f - algebraMap k R a ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_sub, ha, ← ResidueField.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, sub_self]

/-- `df(x)` is the class of `f - a` in `𝔪ₓ/𝔪ₓ²` for any `a ∈ k` with `f(x) = a` (the value is
unique, so the choice made by the definition is immaterial).
Catalogue: rt-def-differential-function-point. -/
theorem differential_eq (hR : Function.Surjective (algebraMap k (ResidueField R))) (f : R) (a : k)
    (ha : residue R f = algebraMap k _ a) :
    differential hR f = (maximalIdeal R).toCotangent ⟨_, sub_algebraMap_mem ha⟩ := by
  have h : Function.surjInv hR (residue R f) = a :=
    (algebraMap k (ResidueField R)).injective ((Function.surjInv_eq hR _).trans ha)
  rw [differential, Ideal.toCotangent_eq]
  show f - algebraMap k R (Function.surjInv hR (residue R f)) - (f - algebraMap k R a) ∈ _
  rw [h, sub_self]
  exact zero_mem _

/-- For `f ∈ 𝔪ₓ` (a function vanishing at `x`), `df(x)` is the class of `f` in `𝔪ₓ/𝔪ₓ²`.
Catalogue: rt-def-differential-function-point. -/
theorem differential_of_mem (hR : Function.Surjective (algebraMap k (ResidueField R))) {f : R}
    (hf : f ∈ maximalIdeal R) : differential hR f = (maximalIdeal R).toCotangent ⟨f, hf⟩ := by
  rw [differential_eq hR f 0 (by rw [map_zero]; exact (residue_eq_zero_iff f).mpr hf),
    Ideal.toCotangent_eq]
  simp

/-- Additivity: `d(f + g)(x) = df(x) + dg(x)`.
Catalogue: rt-def-differential-function-point. -/
theorem differential_add (hR : Function.Surjective (algebraMap k (ResidueField R))) {f g : R}
    {a b : k} (ha : residue R f = algebraMap k _ a) (hb : residue R g = algebraMap k _ b) :
    differential hR (f + g) = differential hR f + differential hR g := by
  have hab : residue R (f + g) = algebraMap k _ (a + b) := by rw [map_add, ha, hb, map_add]
  rw [differential_eq hR _ _ hab, differential_eq hR _ _ ha, differential_eq hR _ _ hb, ← map_add,
    Ideal.toCotangent_eq]
  convert zero_mem ((maximalIdeal R) ^ 2) using 1
  simp only [Submodule.coe_add, map_add]
  ring

/-- The Leibniz rule: `d(fg)(x) = f(x) dg(x) + g(x) df(x)`.
Catalogue: rt-def-differential-function-point. -/
theorem differential_mul (hR : Function.Surjective (algebraMap k (ResidueField R))) {f g : R}
    {a b : k} (ha : residue R f = algebraMap k _ a) (hb : residue R g = algebraMap k _ b) :
    differential hR (f * g) = a • differential hR g + b • differential hR f := by
  have hab : residue R (f * g) = algebraMap k _ (a * b) := by rw [map_mul, ha, hb, map_mul]
  rw [differential_eq hR _ _ hab, differential_eq hR _ _ ha, differential_eq hR _ _ hb,
    ← LinearMap.map_smul_of_tower, ← LinearMap.map_smul_of_tower, ← map_add, Ideal.toCotangent_eq,
    pow_two]
  convert Ideal.mul_mem_mul (sub_algebraMap_mem ha) (sub_algebraMap_mem hb) using 1
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul]
  ring

/-- The maximal ideal `(X)` of `k[X]`. -/
instance isMaximal_span_X : (Ideal.span {Polynomial.X} : Ideal (Polynomial k)).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X

variable (k) in
/-- The local ring `𝒪_{𝔸¹,0} = k[X]_(X)` of the affine line at the origin. -/
abbrev AffineLineGerm : Type u :=
  Localization.AtPrime (Ideal.span {Polynomial.X} : Ideal (Polynomial k))

/-- The value at the origin of a polynomial `p` is `p(0)`. -/
theorem residue_algebraMap_affineLineGerm (p : Polynomial k) :
    residue (AffineLineGerm k) (algebraMap (Polynomial k) _ p) =
      algebraMap k (ResidueField (AffineLineGerm k)) (p.coeff 0) := by
  rw [IsScalarTower.algebraMap_apply k (AffineLineGerm k) (ResidueField _),
    ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    IsScalarTower.algebraMap_apply k (Polynomial k) (AffineLineGerm k), ← map_sub,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (AffineLineGerm k) (Ideal.span {Polynomial.X})]
  exact Ideal.mem_span_singleton.mpr
    (by rw [Polynomial.algebraMap_eq]; exact Polynomial.X_dvd_sub_C)

/-- The origin is a `k`-rational point of `𝔸¹`. -/
theorem surjective_algebraMap_affineLineGerm :
    Function.Surjective (algebraMap k (ResidueField (AffineLineGerm k))) := by
  intro y
  obtain ⟨z, rfl⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdeal
    (Ideal.span {Polynomial.X} : Ideal (Polynomial k)) (AffineLineGerm k)).surjective y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨p.coeff 0, (residue_algebraMap_affineLineGerm p).symm⟩

variable (k) in
/-- Dimension zero: the tangent space of the point `Spec k` (the local ring `k`) is `0`.
Catalogue: rt-def-zariski-tangent-space-2. -/
theorem subsingleton_zariskiTangentSpace_self : Subsingleton (ZariskiTangentSpace k k) := by
  have : Subsingleton (CotangentSpace k) := subsingleton_cotangentSpace_iff.mpr (Field.toIsField k)
  exact ⟨fun f g ↦ LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩

variable (k) in
/-- For `n = 1`, the tangent space of `𝔸¹ = k¹` at the origin is `k`, i.e. has
dimension `1` over `k`.
Catalogue: rt-def-zariski-tangent-space-2. -/
theorem finrank_zariskiTangentSpace_affineLineGerm :
    Module.finrank k (ZariskiTangentSpace k (AffineLineGerm k)) = 1 := by
  have hP : (Ideal.span {Polynomial.X} : Ideal (Polynomial k)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have : IsDiscreteValuationRing (AffineLineGerm k) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial k) hP _
  have h1 := IsLocalRing.finrank_CotangentSpace_eq_one (AffineLineGerm k)
  have hbij : Function.Bijective (algebraMap k (ResidueField (AffineLineGerm k))) :=
    ⟨(algebraMap k _).injective, surjective_algebraMap_affineLineGerm⟩
  have : IsScalarTower k (ResidueField (AffineLineGerm k)) (CotangentSpace (AffineLineGerm k)) :=
    IsScalarTower.of_algebraMap_smul fun r v ↦ by
      rw [IsScalarTower.algebraMap_apply k (AffineLineGerm k) (ResidueField _), algebraMap_smul,
        algebraMap_smul]
  have hk : Module.finrank k (ResidueField (AffineLineGerm k)) = 1 :=
    (LinearEquiv.ofBijective (Algebra.linearMap k _) hbij).finrank_eq.symm.trans
      (Module.finrank_self k)
  rw [Subspace.dual_finrank_eq, ← Module.finrank_mul_finrank k (ResidueField (AffineLineGerm k)),
    hk, h1]

/-- For `n = 1`: on `𝔸¹` at `0`, `df(0) = f'(0) dX(0)` for every polynomial `f`.
Catalogue: rt-def-differential-function-point. -/
theorem differential_affineLineGerm (p : Polynomial k) :
    differential surjective_algebraMap_affineLineGerm (algebraMap (Polynomial k) _ p) =
      (Polynomial.derivative p).coeff 0 • differential surjective_algebraMap_affineLineGerm
        (algebraMap (Polynomial k) (AffineLineGerm k) Polynomial.X) := by
  refine Polynomial.induction_on p (fun a ↦ ?_) (fun p q hp hq ↦ ?_) (fun n a _ ↦ ?_)
  · rw [Polynomial.derivative_C, Polynomial.coeff_zero, zero_smul,
      differential_eq _ _ a (by rw [residue_algebraMap_affineLineGerm, Polynomial.coeff_C_zero]),
      Ideal.toCotangent_eq_zero]
    show algebraMap (Polynomial k) (AffineLineGerm k) (Polynomial.C a) -
      algebraMap k (AffineLineGerm k) a ∈ _
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) (AffineLineGerm k),
      Polynomial.algebraMap_eq, sub_self]
    exact zero_mem _
  · rw [map_add, differential_add _ (residue_algebraMap_affineLineGerm p)
      (residue_algebraMap_affineLineGerm q), hp, hq, Polynomial.derivative_add,
      Polynomial.coeff_add, add_smul]
  · rw [pow_succ, ← mul_assoc, map_mul, differential_mul _ (residue_algebraMap_affineLineGerm _)
      (residue_algebraMap_affineLineGerm _), Polynomial.coeff_X_zero, zero_smul, add_zero]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, Polynomial.coeff_add,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero, zero_add]

variable {S : Type u} [CommRing S] [IsLocalRing S] [Algebra k S]

/-- The identity `k`-algebra map is local. -/
instance isLocalHom_algHomId : IsLocalHom (AlgHom.id k R) := ⟨fun _ h ↦ h⟩

/-- Functoriality for the identity: `T_x(id) = id`.
Catalogue: rt-def-differential-morphism-varieties. -/
theorem tangentMap_id : tangentMap (AlgHom.id k R) = LinearMap.id := by
  refine LinearMap.ext fun ξ ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  rfl

/-- The defining identity `T_x(φ)(ξ)(df(φ(x))) = ξ(d(f ∘ φ)(x))`, for `φ = φ_x : 𝒪_{Y,φ(x)} →
𝒪_{X,x}` and `f ∈ 𝒪_{Y,φ(x)}`.
Catalogue: rt-def-differential-morphism-varieties. -/
theorem tangentMap_apply_differential (hR : Function.Surjective (algebraMap k (ResidueField R)))
    (hS : Function.Surjective (algebraMap k (ResidueField S))) (φ : R →ₐ[k] S) [IsLocalHom φ]
    (ξ : ZariskiTangentSpace k S) (f : R) :
    tangentMap φ ξ (differential hR f) = ξ (differential hS (φ f)) := by
  set a := Function.surjInv hR (residue R f)
  have ha : residue R f = algebraMap k _ a := (Function.surjInv_eq hR _).symm
  have hb : residue S (φ f) = algebraMap k _ a := by
    have hm : φ (f - algebraMap k R a) ∈ maximalIdeal S :=
      (mem_maximalIdeal _).2 (mem_nonunits_iff.2 fun hu ↦ mem_nonunits_iff.1
        ((mem_maximalIdeal _).1 (sub_algebraMap_mem ha)) (isUnit_of_map_unit φ _ hu))
    rw [map_sub, AlgHom.commutes, ← residue_eq_zero_iff, map_sub, sub_eq_zero] at hm
    rw [hm, ← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [differential_eq hR f a ha, differential_eq hS (φ f) a hb, tangentMap,
    LinearMap.dualMap_apply]
  congr 1
  rw [cotangentMap, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq]
  show φ (f - algebraMap k R a) - (φ f - algebraMap k S a) ∈ _
  rw [map_sub, AlgHom.commutes, sub_self]
  exact zero_mem _

end Differential

section Varieties

variable {k : Type u} [Field k]

/-- `k[ε]` is finite over `k`. -/
theorem finite_dualNumber : Module.Finite k (DualNumber k) :=
  Module.Finite.of_surjective
    (((TrivSqZeroExt.inlAlgHom k k k).toLinearMap).coprod (TrivSqZeroExt.inrHom k k))
    fun x ↦ ⟨(x.fst, x.snd), TrivSqZeroExt.inl_fst_add_inr_snd_eq x⟩

/-- The prime spectrum of `k[ε]` is a point. -/
theorem subsingleton_spec_dualNumber : Subsingleton (Spec (.of (DualNumber k))) := by
  suffices h : ∀ p : PrimeSpectrum (DualNumber k), p.asIdeal = maximalIdeal _ from
    ⟨fun p q ↦ PrimeSpectrum.ext ((h p).trans (h q).symm)⟩
  intro p
  refine le_antisymm (le_maximalIdeal p.2.ne_top) fun a ha ↦ p.2.mem_of_pow_mem 2 ?_
  have h0 : a.fst = 0 := by
    rw [mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
      isUnit_iff_ne_zero, not_not] at ha
    exact ha
  have : a ^ 2 = 0 := by
    ext <;> simp [pow_two, h0]
  rw [this]
  exact p.asIdeal.zero_mem

/-- The stalk of `Spec k` at its point is a field. -/
theorem isField_stalk_spec (x : Spec (.of k)) : IsField ((Spec (.of k)).presheaf.stalk x) := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain rfl : x = closedPoint k := Subsingleton.elim _ _
  exact MulEquiv.isField (Field.toIsField k)
    (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv

/-- The point `Spec k` is an (irreducible) variety over `k`.
Catalogue: rt-def-standing-convention-variety-map-coefficients. -/
theorem isIrreducibleVariety_id : IsIrreducibleVariety (𝟙 (Spec (.of k))) :=
  { toIsIntegral := inferInstance, toLocallyOfFiniteType := inferInstance,
    toQuasiCompact := inferInstance, toIsSeparated := inferInstance }

/-- The empty scheme is not a variety: varieties are irreducible, hence nonempty.
Catalogue: rt-def-standing-convention-variety-map-coefficients. -/
theorem not_isIrreducibleVariety_empty (f : Spec (.of PUnit.{u + 1}) ⟶ Spec (.of k)) :
    ¬ IsIrreducibleVariety f := fun h ↦ by
  obtain ⟨x⟩ := h.toIsIntegral.nonempty
  exact isEmptyElim x

/-- Two reduced points `Spec (k × k)` do not form a variety: the space is reducible.
Catalogue: rt-def-standing-convention-variety-map-coefficients. -/
theorem not_isIrreducibleVariety_prod :
    ¬ IsIrreducibleVariety (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) := fun h ↦ by
  have := h.toIsIntegral
  let e := (Scheme.ΓSpecIso (CommRingCat.of (k × k))).commRingCatIsoToRingEquiv
  have h1 : e.symm ((1, 0) : k × k) * e.symm (0, 1) = 0 := by
    rw [← map_mul]; simp
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have := (map_eq_zero_iff _ e.symm.injective).mp h2
    simp [Prod.ext_iff] at this
  · have := (map_eq_zero_iff _ e.symm.injective).mp h2
    simp [Prod.ext_iff] at this

/-- For `n = 0`: `k⁰ = Spec k` is a smooth variety (tangent space and local dimension
both `0`).
Catalogue: rt-def-smooth-variety-2. -/
theorem isSmoothVariety_id : IsSmoothVariety (𝟙 (Spec (.of k))) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun x _ ↦ ?_⟩
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hF := isField_stalk_spec x
  have : IsNoetherianRing ((Spec (.of k)).presheaf.stalk x) := by
    let := hF.toField
    infer_instance
  rw [finrank_cotangentSpace_eq_zero_iff.mpr hF, Nat.cast_zero,
    topologicalKrullDimAt_of_subsingleton]

/-- The fat point `Spec k[ε]` is not smooth: at its closed point the tangent space has dimension
`1` and the local dimension is `0`.
Catalogue: rt-def-smooth-variety-2. -/
theorem not_isSmoothVariety_dualNumber :
    ¬ IsSmoothVariety (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) := by
  intro h
  have := finite_dualNumber (k := k)
  have := IsArtinianRing.of_finite k (DualNumber k)
  have := subsingleton_spec_dualNumber (k := k)
  obtain ⟨x, hx⟩ : ∃ x : Spec (.of (DualNumber k)), IsClosed ({x} : Set _) :=
    ⟨closedPoint _, isClosed_singleton_closedPoint _⟩
  have h0 := h.finrank_eq x hx
  rw [topologicalKrullDimAt_of_subsingleton x, ← Nat.cast_zero, Nat.cast_inj,
    finrank_cotangentSpace_eq_zero_iff] at h0
  obtain rfl : x = closedPoint (DualNumber k) := Subsingleton.elim _ _
  have hF : IsField (DualNumber k) := MulEquiv.isField h0
    (stalkClosedPointIso (.of (DualNumber k))).commRingCatIsoToRingEquiv.symm.toMulEquiv
  have hε : (DualNumber.eps : DualNumber k) ≠ 0 := fun h ↦ by
    have h1 := congrArg TrivSqZeroExt.snd h
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h1
    exact one_ne_zero h1
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel hε
  have := congrArg (DualNumber.eps * ·) hb
  simp only [← mul_assoc, DualNumber.eps_mul_eps, zero_mul, mul_one] at this
  exact hε this.symm

/-- The ideal of the empty boundary is the unit ideal: for the identity `Y ⟶ Y`, `J_p = 𝒪_{Y,p}`.
Catalogue: rt-def-regular-extension. -/
theorem complementIdeal_id (Y : Scheme.{u}) (p : Y) : Scheme.Hom.complementIdeal (𝟙 Y) p = ⊤ :=
  eq_top_iff.mpr (le_iInf₂ fun q hq ↦ (hq ⟨Y.fromSpecStalk p q, by simp⟩).elim)

/-- A smooth variety is a regular extension of itself (empty boundary).
Catalogue: rt-def-regular-extension. -/
theorem isRegularExtension_id :
    IsRegularExtension (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) :=
  ⟨inferInstance, isSmoothVariety_id, fun p _ hp ↦ (hp ⟨p, by simp⟩).elim⟩

/-- The empty open subscheme of the point is not regularly extended by the point: the boundary is
the whole point, of codimension `0`, not a divisor.
Catalogue: rt-def-regular-extension. -/
theorem not_isRegularExtension_empty (ι : Spec (.of PUnit.{u + 1}) ⟶ Spec (.of k)) :
    ¬ IsRegularExtension ι (𝟙 (Spec (.of k))) := by
  intro h
  obtain ⟨p, hpc⟩ : ∃ p : Spec (.of k), IsClosed ({p} : Set _) :=
    ⟨closedPoint k, isClosed_singleton_closedPoint k⟩
  have hp : p ∉ Set.range ι := fun ⟨y, _⟩ ↦ isEmptyElim y
  obtain ⟨n, t, s, -, hn, hJ⟩ := h.normalCrossings p hpc hp
  have hF := isField_stalk_spec p
  have hdim : ringKrullDim ((Spec (.of k)).presheaf.stalk p) = 0 := by
    let := hF.toField
    exact ringKrullDim_eq_zero_of_field _
  rw [hdim] at hn
  obtain rfl : n = 0 := by exact_mod_cast hn
  obtain rfl : s = ∅ := Subsingleton.elim _ _
  rw [Finset.prod_empty, Ideal.span_singleton_one] at hJ
  have hle : ι.complementIdeal p ≤ (closedPoint _).asIdeal :=
    iInf₂_le (closedPoint _) fun ⟨y, _⟩ ↦ isEmptyElim y
  rw [hJ] at hle
  exact (closedPoint _).isPrime.ne_top (top_le_iff.mp hle)

section AffineLine

open Polynomial

variable (k) in
/-- The affine line `𝔸¹_k = Spec k[X] ⟶ Spec k`. -/
abbrev affineLine : Spec (.of k[X]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

variable (k) in
/-- The inclusion `𝔾ₘ = Spec k[X, X⁻¹] ⟶ 𝔸¹_k` of the punctured line. -/
abbrev puncturedLine : Spec (.of (Localization.Away (X : k[X]))) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (X : k[X]))))

/-- `k[X]` is not a field. -/
theorem not_isField_polynomial : ¬ IsField k[X] := Polynomial.not_isField k

/-- A closed point of `𝔸¹` is a nonzero maximal ideal. -/
theorem isMaximal_of_isClosed {x : Spec (.of k[X])} (hx : IsClosed ({x} : Set _)) :
    x.asIdeal.IsMaximal :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx

/-- A closed point of `𝔸¹` is not the generic point `(0)`. -/
theorem ne_bot_of_isClosed {x : Spec (.of k[X])} (hx : IsClosed ({x} : Set _)) :
    x.asIdeal ≠ ⊥ := fun h ↦
  not_isField_polynomial (k := k) (Ring.isField_iff_maximal_bot.mpr (h ▸ isMaximal_of_isClosed hx))

/-- The stalk of `𝔸¹` at `x` as a `k[X]`-algebra. -/
instance algebraStalk (x : Spec (.of k[X])) :
    Algebra k[X] ((Spec (.of k[X])).presheaf.stalk x) :=
  StructureSheaf.stalkAlgebra k[X] x

/-- The ideal of a point of `𝔸¹` is prime. -/
instance isPrime_asIdeal (x : Spec (.of k[X])) : x.asIdeal.IsPrime := PrimeSpectrum.isPrime x

/-- The stalk of `𝔸¹` at `x` is the localization `k[X]_x`. -/
instance isLocalization_stalk (x : Spec (.of k[X])) :
    IsLocalization.AtPrime ((Spec (.of k[X])).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk k[X] x

/-- The local ring of `𝔸¹` at a closed point is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk {x : Spec (.of k[X])} (hx : IsClosed ({x} : Set _)) :
    IsDiscreteValuationRing ((Spec (.of k[X])).presheaf.stalk x) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (ne_bot_of_isClosed hx) _

/-- The dimension of `𝔸¹` is `1`. -/
theorem topologicalKrullDim_affineLine : topologicalKrullDim (Spec (.of k[X])) = 1 :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k[X]).trans
    (IsPrincipalIdealRing.ringKrullDim_eq_one _ not_isField_polynomial)

/-- At a closed point `x` of the irreducible variety `𝔸¹` the local
dimension is `dim 𝔸¹ = 1`, since every open neighbourhood of `x` contains the generic point, which
specialises to `x`.
Catalogue: rt-not-local-dimension-point. -/
theorem topologicalKrullDimAt_affineLine {x : Spec (.of k[X])} (hx : IsClosed ({x} : Set _)) :
    localTopologicalKrullDim x = 1 := by
  refine le_antisymm ((topologicalKrullDimAt_le x).trans
    topologicalKrullDim_affineLine.le) (le_iInf₂ fun U hU ↦ le_iInf fun hxU ↦ ?_)
  let η : Spec (.of k[X]) := ⟨⊥, Ideal.isPrime_bot⟩
  have hηx : η ⤳ x := (PrimeSpectrum.le_iff_specializes η x).mp bot_le
  have hηU : η ∈ U := hηx.mem_open hU hxU
  have hs : (⟨η, hηU⟩ : U) ⤳ ⟨x, hxU⟩ := (subtype_specializes_iff _ _).mpr hηx
  refine Order.one_le_krullDim_iff.mpr ⟨⟨closure {⟨x, hxU⟩}, isIrreducible_singleton.closure,
    isClosed_closure⟩, ⟨closure {⟨η, hηU⟩}, isIrreducible_singleton.closure, isClosed_closure⟩,
    lt_of_le_of_ne ?_ fun h ↦ ?_⟩
  · exact (specializes_iff_closure_subset.mp hs)
  · have h' : (⟨η, hηU⟩ : U) ∈ closure {⟨x, hxU⟩} := by
      have := congrArg (fun Z : TopologicalSpace.IrreducibleCloseds U ↦ (Z : Set U)) h
      exact (Set.ext_iff.mp this _).mpr (subset_closure rfl)
    have hxη : x ⤳ η := (specializes_iff_mem_closure.mpr h').map continuous_subtype_val
    exact ne_bot_of_isClosed hx (le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes x η).mpr hxη))

variable (k) in
/-- For `n = 1`: `k¹ = 𝔸¹_k` is a smooth variety; at every closed point the cotangent
space and the local dimension are both `1`.
Catalogue: rt-def-smooth-variety-2. -/
theorem isSmoothVariety_affineLine : IsSmoothVariety (affineLine k) := by
  refine ⟨HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance),
    inferInstance, inferInstance, fun x hx ↦ ?_⟩
  have := isDiscreteValuationRing_stalk hx
  rw [topologicalKrullDimAt_affineLine hx, finrank_CotangentSpace_eq_one, Nat.cast_one]

/-- A point of `𝔸¹` lies on `𝔾ₘ` iff `X` does not vanish there. -/
theorem mem_range_puncturedLine {p : Spec (.of k[X])} :
    p ∈ Set.range (puncturedLine k) ↔ (X : k[X]) ∉ p.asIdeal := by
  have h := PrimeSpectrum.localization_away_comap_range (Localization.Away (X : k[X])) (X : k[X])
  exact (Set.ext_iff.mp h p).trans (PrimeSpectrum.mem_basicOpen _ _)

variable (k) in
/-- A nonempty boundary: the punctured line `𝔾ₘ ⊆ 𝔸¹` is a regular extension; `𝔸¹` is a smooth
variety and the boundary `{0}` is a normal-crossings divisor, cut out in `𝒪_{𝔸¹,0}` by the
parameter `X` (so `J_0 = (X)`).
Catalogue: rt-def-regular-extension. -/
theorem isRegularExtension_puncturedLine :
    IsRegularExtension (puncturedLine k) (affineLine k) := by
  refine ⟨inferInstance, isSmoothVariety_affineLine k, fun p hpc hp ↦ ?_⟩
  have hX : (X : k[X]) ∈ p.asIdeal := not_not.mp (mt mem_range_puncturedLine.mpr hp)
  have := isDiscreteValuationRing_stalk hpc
  have hp' : p.asIdeal = Ideal.span {X} :=
    (isMaximal_span_X.eq_of_le (isMaximal_of_isClosed hpc).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX))).symm
  have hm : maximalIdeal ((Spec (.of k[X])).presheaf.stalk p) =
      Ideal.span {algebraMap k[X] _ X} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal, hp', Ideal.map_span,
      Set.image_singleton]
  refine ⟨1, fun _ ↦ algebraMap k[X] _ X, Finset.univ, ?_, ?_, ?_⟩
  · rw [Set.range_const, hm]
  · rw [IsDiscreteValuationRing.ringKrullDim_eq_one]
    rfl
  · rw [Fin.prod_univ_one, ← hm]
    refine le_antisymm (iInf₂_le (closedPoint _) (by simpa using hp)) (le_iInf₂ fun q hq ↦ ?_)
    by_cases hq0 : q.asIdeal = ⊥
    · refine (hq (mem_range_puncturedLine.mpr fun h ↦ X_ne_zero (R := k) ?_)).elim
      rw [Spec.fromSpecStalk_eq'] at h
      replace h : algebraMap k[X] ((Spec (.of k[X])).presheaf.stalk p) X ∈ q.asIdeal := h
      rw [hq0, Ideal.mem_bot, ← map_zero (algebraMap k[X] _)] at h
      exact IsLocalization.injective ((Spec (.of k[X])).presheaf.stalk p)
        p.asIdeal.primeCompl_le_nonZeroDivisors h
    · exact (eq_maximalIdeal (q.isPrime.isMaximal hq0)).ge

end AffineLine

end Varieties

end SmoothSanity

namespace Given_6704b184

namespace GivenExample

def target : Prop :=
    (∃ (k : Type)
      (inst1 : Field.{0} k)
      (X : AlgebraicGeometry.Scheme.{0})
      (f : Quiver.Hom.{0, 1} X (AlgebraicGeometry.Spec.{0} (CommRingCat.of.{0} k))),
      Nontrivial.{0} k ∧
      AlgebraicGeometry.IsIrreducibleVariety.{0} f ∧
      (∃ (x : ↥X) (y : ↥X), x ≠ y)) ∧
    (∃ (k : Type)
      (inst1 : Field.{0} k)
      (X : AlgebraicGeometry.Scheme.{0})
      (f : Quiver.Hom.{0, 1} X (AlgebraicGeometry.Spec.{0} (CommRingCat.of.{0} k))),
      Nontrivial.{0} k ∧
      ¬ (AlgebraicGeometry.IsIrreducibleVariety.{0} f))

end GivenExample

namespace GivenExample

open AlgebraicGeometry CategoryTheory Polynomial

/-- The structure morphism `Spec ℚ[X] ⟶ Spec ℚ` makes the affine line over `ℚ` an irreducible
variety: `ℚ[X]` is a domain, it is a finitely generated `ℚ`-algebra, and a morphism between
affine schemes is separated. -/
theorem affineLine_isIrreducibleVariety :
    IsIrreducibleVariety (k := ℚ) (X := Spec (.of ℚ[X]))
      (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X]))) := by
  have h1 : IsIntegral (Spec (.of ℚ[X])) := inferInstance
  have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X]))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap (A := ℚ) (B := ℚ[X])).mpr inferInstance
  have h3 : QuasiCompact (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X]))) :=
    inferInstance
  have h4 : IsSeparated (Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X]))) :=
    inferInstance
  exact { }

/-- The affine line over `ℚ` has two distinct points: the generic point `(0)` and the origin
`(X)`. -/
theorem affineLine_two_points :
    ∃ (x : ↥(Spec (.of ℚ[X]))) (y : ↥(Spec (.of ℚ[X]))), x ≠ y := by
  refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X]),
    (⟨Ideal.span {X}, ?_⟩ : PrimeSpectrum ℚ[X]), ?_⟩
  · exact (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  · intro h
    have h' := congrArg PrimeSpectrum.asIdeal h
    exact Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h'.symm)

/-- The empty scheme is not an irreducible variety over `ℚ`, because an integral scheme is
nonempty. -/
theorem empty_not_isIrreducibleVariety :
    ¬ IsIrreducibleVariety (k := ℚ) (X := (∅ : Scheme.{0})) (Scheme.emptyTo _) := by
  intro h
  have h0 : IsIntegral (∅ : Scheme.{0}) := h.toIsIntegral
  have h1 : Nonempty (∅ : Scheme.{0}) := h0.nonempty
  exact (not_isEmpty_iff.mpr h1) inferInstance

theorem solution : GivenExample.target :=
  ⟨⟨ℚ, inferInstance, Spec (.of ℚ[X]), Spec.map (CommRingCat.ofHom (Polynomial.C : ℚ →+* ℚ[X])),
      inferInstance, affineLine_isIrreducibleVariety, affineLine_two_points⟩,
    ⟨ℚ, inferInstance, ∅, Scheme.emptyTo _, inferInstance, empty_not_isIrreducibleVariety⟩⟩

end GivenExample

end Given_6704b184

namespace Given_69e8dd67

namespace GivenExample

def target : Prop :=
    (∃ (k : Type)
      (inst1 : Field.{0} k)
      (X : AlgebraicGeometry.Scheme.{0})
      (Y : AlgebraicGeometry.Scheme.{0})
      (ι : Quiver.Hom.{0, 1} X Y)
      (g : Quiver.Hom.{0, 1} Y (AlgebraicGeometry.Spec.{0} (CommRingCat.of.{0} k))),
      Nontrivial.{0} k ∧
      AlgebraicGeometry.IsRegularExtension.{0} ι g) ∧
    (∃ (k : Type)
      (inst1 : Field.{0} k)
      (X : AlgebraicGeometry.Scheme.{0})
      (Y : AlgebraicGeometry.Scheme.{0})
      (ι : Quiver.Hom.{0, 1} X Y)
      (g : Quiver.Hom.{0, 1} Y (AlgebraicGeometry.Spec.{0} (CommRingCat.of.{0} k))),
      Nontrivial.{0} k ∧
      ¬ (AlgebraicGeometry.IsRegularExtension.{0} ι g))

end GivenExample

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial

namespace GivenExampleProof

noncomputable section

section Stalk

variable (R : Type) [CommRing R] (x : Spec (CommRingCat.of R))

/-- A point of `Spec R`, viewed as a prime ideal of `R`. -/
def pt : PrimeSpectrum R := x

/-- The stalk of `Spec R` at a point is an `R`-algebra. -/
instance stalkAlg : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk x) :=
  (StructureSheaf.toStalk R x).hom.toAlgebra

/-- The stalk of `Spec R` at a point is the localisation of `R` at the corresponding prime. -/
instance stalkLoc :
    IsLocalization.AtPrime ((Spec (CommRingCat.of R)).presheaf.stalk x) (pt R x).asIdeal :=
  StructureSheaf.IsLocalization.to_stalk R x

end Stalk

/-- The affine line over `ℚ`. -/
abbrev A1 : Scheme.{0} := Spec (CommRingCat.of ℚ[X])

/-- The structure morphism of the affine line over `ℚ`. -/
abbrev gA1 : A1 ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- The punctured affine line, as an open subscheme of the affine line. -/
def Gm : A1.Opens := PrimeSpectrum.basicOpen (X : ℚ[X])

/-- The generic point of the affine line. -/
def genericPt : A1 := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℚ[X])

theorem isMaximal_of_isClosed (x : A1) (hx : IsClosed ({x} : Set A1)) :
    (pt ℚ[X] x).asIdeal.IsMaximal :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (pt ℚ[X] x)).mp hx

theorem ne_bot_of_isClosed (x : A1) (hx : IsClosed ({x} : Set A1)) :
    (pt ℚ[X] x).asIdeal ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField (isMaximal_of_isClosed x hx) (Polynomial.not_isField ℚ)

instance isDomain_stalk (x : A1) : IsDomain (A1.presheaf.stalk x) :=
  IsLocalization.isDomain_of_atPrime _ (pt ℚ[X] x).asIdeal

theorem isDVR_stalk (x : A1) (hx : IsClosed ({x} : Set A1)) :
    IsDiscreteValuationRing (A1.presheaf.stalk x) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℚ[X]
    (ne_bot_of_isClosed x hx) _

/-- The cotangent space at a closed point of the affine line is one-dimensional. -/
theorem finrank_stalk_A1 (x : A1) (hx : IsClosed ({x} : Set A1)) :
    Module.finrank (ResidueField (A1.presheaf.stalk x))
      (CotangentSpace (A1.presheaf.stalk x)) = 1 := by
  have := isDVR_stalk x hx
  exact IsLocalRing.finrank_CotangentSpace_eq_one _

/-- The local ring at a closed point of the affine line has Krull dimension one. -/
theorem ringKrullDim_stalk_A1 (x : A1) (hx : IsClosed ({x} : Set A1)) :
    ringKrullDim (A1.presheaf.stalk x) = 1 := by
  have := isDVR_stalk x hx
  exact IsDiscreteValuationRing.ringKrullDim_eq_one _

theorem ringKrullDim_polynomial_le : ringKrullDim ℚ[X] ≤ 1 := by
  have : Ring.KrullDimLE 1 ℚ[X] := inferInstance
  exact Ring.krullDimLE_iff.mp this

theorem topDim_A1_le : topologicalKrullDim A1 ≤ 1 :=
  (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℚ[X]).trans_le ringKrullDim_polynomial_le

theorem genericPt_mem_of_isOpen (x : A1) (U : Set A1) (hU : IsOpen U) (hxU : x ∈ U) :
    genericPt ∈ U := by
  have h : (genericPt : A1) ⤳ x :=
    (PrimeSpectrum.le_iff_specializes (pt ℚ[X] genericPt) (pt ℚ[X] x)).mp
      (bot_le (a := (pt ℚ[X] x).asIdeal))
  exact h.mem_open hU hxU

theorem genericPt_ne (x : A1) (hx : IsClosed ({x} : Set A1)) : genericPt ≠ x := by
  intro h
  apply ne_bot_of_isClosed x hx
  rw [← h]
  rfl

/-- Every open neighbourhood of a closed point of the affine line has Krull dimension one. -/
theorem topDim_open_A1 (x : A1) (hx : IsClosed ({x} : Set A1)) (U : Set A1) (hU : IsOpen U)
    (hxU : x ∈ U) : topologicalKrullDim U = 1 := by
  apply le_antisymm
  · exact (topologicalKrullDim_subspace_le A1 U).trans topDim_A1_le
  · rw [topologicalKrullDim, Order.one_le_krullDim_iff]
    have hirr : IsIrreducible (Set.univ : Set A1) :=
      (inferInstance : IrreducibleSpace (PrimeSpectrum ℚ[X])).isIrreducible_univ
    have hirrU : IsIrreducible (Set.univ : Set U) := by
      have := hirr.preimage (f := (Subtype.val : U → A1)) hU.isOpenEmbedding_subtypeVal
        ⟨x, trivial, ⟨⟨x, hxU⟩, rfl⟩⟩
      simpa using this
    have hcl : IsClosed ({⟨x, hxU⟩} : Set U) := by
      have := hx.preimage (continuous_subtype_val (p := (· ∈ U)))
      convert this using 1
      ext ⟨y, hy⟩
      simp
    refine ⟨⟨{⟨x, hxU⟩}, isIrreducible_singleton, hcl⟩, ⟨Set.univ, hirrU, isClosed_univ⟩, ?_⟩
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨fun _ _ => trivial, ⟨genericPt, genericPt_mem_of_isOpen x U hU hxU⟩, trivial, ?_⟩
    intro h
    exact genericPt_ne x hx (congrArg Subtype.val h)

theorem localDim_A1 (x : A1) (hx : IsClosed ({x} : Set A1)) : localTopologicalKrullDim x = 1 := by
  unfold localTopologicalKrullDim
  apply le_antisymm
  · refine iInf_le_of_le Set.univ (iInf_le_of_le isOpen_univ (iInf_le_of_le (Set.mem_univ x) ?_))
    exact (topDim_open_A1 x hx Set.univ isOpen_univ (Set.mem_univ x)).le
  · refine le_iInf fun U => le_iInf fun hU => le_iInf fun hxU => ?_
    exact (topDim_open_A1 x hx U hU hxU).ge

theorem locallyOfFiniteType_gA1 : LocallyOfFiniteType gA1 := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem isSmoothVariety_gA1 : IsSmoothVariety (k := ℚ) gA1 :=
  ⟨locallyOfFiniteType_gA1, inferInstance, inferInstance, fun x hx => by
    rw [finrank_stalk_A1 x hx, localDim_A1 x hx]; rfl⟩

theorem not_mem_range_iff (p : A1) :
    p ∉ Set.range Gm.ι ↔ (X : ℚ[X]) ∈ (pt ℚ[X] p).asIdeal := by
  rw [Scheme.Opens.range_ι]
  exact not_not

theorem asIdeal_eq_span_X (p : A1) (hp : (X : ℚ[X]) ∈ (pt ℚ[X] p).asIdeal) :
    (pt ℚ[X] p).asIdeal = Ideal.span {(X : ℚ[X])} := by
  have hmax : (Ideal.span {(X : ℚ[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  exact (hmax.eq_of_le (pt ℚ[X] p).isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hp)).symm

/-- At the origin, the maximal ideal of the stalk is generated by (the germ of) `X`. -/
theorem maximalIdeal_stalk_eq (p : A1) (hp : (X : ℚ[X]) ∈ (pt ℚ[X] p).asIdeal) :
    maximalIdeal (A1.presheaf.stalk p) =
      Ideal.span {algebraMap ℚ[X] (A1.presheaf.stalk p) X} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (pt ℚ[X] p).asIdeal (A1.presheaf.stalk p),
    asIdeal_eq_span_X p hp, Ideal.map_span, Set.image_singleton]

/-- A prime of the stalk at `p` whose point of the affine line lies on the boundary
contains (the germ of) `X`. -/
theorem mem_of_fromSpecStalk_not_mem (p : A1) (q : PrimeSpectrum (A1.presheaf.stalk p))
    (hq : A1.fromSpecStalk p q ∉ Set.range Gm.ι) :
    algebraMap ℚ[X] (A1.presheaf.stalk p) X ∈ q.asIdeal := by
  rw [not_mem_range_iff, Spec.fromSpecStalk_eq'] at hq
  exact hq

/-- At a boundary point, the ideal of the boundary is the maximal ideal of the stalk. -/
theorem complementIdeal_eq (p : A1) (hp : p ∉ Set.range Gm.ι) :
    Gm.ι.complementIdeal p = maximalIdeal (A1.presheaf.stalk p) := by
  have hp' := (not_mem_range_iff p).mp hp
  apply le_antisymm
  · refine iInf_le_of_le (closedPoint (A1.presheaf.stalk p)) (iInf_le_of_le ?_ le_rfl)
    rw [Scheme.fromSpecStalk_closedPoint]
    exact hp
  · refine le_iInf fun q => le_iInf fun hq => ?_
    rw [maximalIdeal_stalk_eq p hp', Ideal.span_singleton_le_iff_mem]
    exact mem_of_fromSpecStalk_not_mem p q hq

/-- Positive witness: the punctured affine line inside the affine line over `ℚ`. -/
theorem pos_part : IsRegularExtension (k := ℚ) Gm.ι gA1 :=
  ⟨inferInstance, isSmoothVariety_gA1, fun p hpc hp => by
    have hp' := (not_mem_range_iff p).mp hp
    refine ⟨1, fun _ => algebraMap ℚ[X] (A1.presheaf.stalk p) X, Finset.univ, ?_, ?_, ?_⟩
    · rw [maximalIdeal_stalk_eq p hp']
      congr 1
      ext y
      simp
    · rw [ringKrullDim_stalk_A1 p hpc]
      rfl
    · rw [complementIdeal_eq p hp, maximalIdeal_stalk_eq p hp']
      simp⟩

/-- Negative witness: `Spec (ℚ × ℚ) ⟶ Spec ℚ` is not injective on points,
hence it is not an open immersion. -/
theorem neg_part :
    ¬ IsRegularExtension (k := ℚ)
      (Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id ℚ) (RingHom.id ℚ))))
      (𝟙 (Spec (CommRingCat.of ℚ))) := by
  intro h
  have hoi := h.isOpenImmersion
  have hinj := (Scheme.Hom.isOpenEmbedding (H := hoi) _).injective
  let p1 : PrimeSpectrum (ℚ × ℚ) := ⟨Ideal.prod ⊥ ⊤, Ideal.isPrime_ideal_prod_top⟩
  let p2 : PrimeSpectrum (ℚ × ℚ) := ⟨Ideal.prod ⊤ ⊥, Ideal.isPrime_ideal_prod_top'⟩
  have h12 : p1 = p2 := by
    apply hinj
    exact Subsingleton.elim (α := PrimeSpectrum ℚ) _ _
  have h3 : ((1 : ℚ), (0 : ℚ)) ∈ p2.asIdeal := by
    simp [p2, Ideal.mem_prod]
  rw [← h12] at h3
  simp [p1, Ideal.mem_prod] at h3

end

end GivenExampleProof

theorem GivenExample.solution : GivenExample.target :=
  ⟨⟨ℚ, inferInstance, _, _, _, _, inferInstance, GivenExampleProof.pos_part⟩,
   ⟨ℚ, inferInstance, _, _, _, _, inferInstance, GivenExampleProof.neg_part⟩⟩

end Given_69e8dd67

