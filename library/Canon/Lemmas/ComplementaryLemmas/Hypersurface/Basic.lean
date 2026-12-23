import Canon.AlgebraicGeometry.Conic.Basic

/-!
# Hypersurfaces in projective space

For a homogeneous polynomial `s` over any commutative ring `R`, the morphism
`Proj R[x₀, …, xₙ]/(s) ⟶ ℙⁿ_R` is the zero locus of `s`.
-/

universe u

open CategoryTheory Limits MvPolynomial HomogeneousLocalization AlgebraicGeometry
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace ComplementaryLemmas.Hypersurface

variable {R : Type u} [CommRing R] {n d : ℕ} {s : MvPolynomial (Fin (n + 1)) R}

variable (s) in
/-- The degree `i` part of `R[x]/(s)`. -/
def piece (i : ℕ) : Submodule R (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {s}) :=
  (homogeneousSubmodule (Fin (n + 1)) R i).map
    (Ideal.Quotient.mkₐ R (Ideal.span {s})).toLinearMap

/-- The class of a form of degree `i` lies in the degree `i` part. -/
theorem mk_mem_piece {i : ℕ} {a : MvPolynomial (Fin (n + 1)) R} (ha : a.IsHomogeneous i) :
    Ideal.Quotient.mk (Ideal.span {s}) a ∈ piece s i :=
  ⟨a, (mem_homogeneousSubmodule _ _).2 ha, rfl⟩

instance : SetLike.GradedMonoid (piece s) where
  one_mem := mk_mem_piece (isHomogeneous_one _ _)
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact mk_mem_piece (((mem_homogeneousSubmodule _ _).1 ha).mul
      ((mem_homogeneousSubmodule _ _).1 hb))

/-- `R[x]_i → (R[x]/(s))_i`. -/
def toPiece (s : MvPolynomial (Fin (n + 1)) R) (i : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) R i →ₗ[R] piece s i :=
  (Ideal.Quotient.mkₐ R (Ideal.span {s})).toLinearMap.restrict fun a ha => ⟨a, ha, rfl⟩

/-- The homogeneous parts of a polynomial, modulo `s`. -/
def parts (s : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial (Fin (n + 1)) R →ₗ[R] ⨁ i, piece s i :=
  (DFinsupp.mapRange.linearMap (toPiece s)) ∘ₗ
    (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (Fin (n + 1)) R)).toLinearMap

/-- The `i`-th part is the class of the `i`-th homogeneous component. -/
theorem parts_apply (a : MvPolynomial (Fin (n + 1)) R) (i : ℕ) :
    (parts s a i : MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {s}) = Ideal.Quotient.mk _
      (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) R) a i :
        MvPolynomial (Fin (n + 1)) R) :=
  rfl

/-- The ideal `(s)` is homogeneous. -/
theorem parts_eq_zero (hs : s.IsHomogeneous d) {a : MvPolynomial (Fin (n + 1)) R}
    (ha : a ∈ Ideal.span {s}) : parts s a = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
  refine DFinsupp.ext fun i => Subtype.ext ?_
  rw [parts_apply, DirectSum.coe_decompose_mul_of_left_mem _ i
    ((mem_homogeneousSubmodule d s).2 hs)]
  split_ifs
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  · exact map_zero _

/-- Classes with the same residue have the same parts. -/
theorem parts_eq_of_mk_eq (hs : s.IsHomogeneous d) {a b : MvPolynomial (Fin (n + 1)) R}
    (h : Ideal.Quotient.mk (Ideal.span {s}) a = Ideal.Quotient.mk _ b) :
    parts s a = parts s b :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans (parts_eq_zero hs (Ideal.Quotient.eq.1 h)))

/-- The parts of a form. -/
theorem parts_of_mem {i : ℕ} {a : MvPolynomial (Fin (n + 1)) R} (ha : a.IsHomogeneous i) :
    parts s a = DirectSum.of (fun i => piece s i) i ⟨Ideal.Quotient.mk _ a, mk_mem_piece ha⟩ := by
  refine DFinsupp.ext fun j => Subtype.ext ?_
  rw [parts_apply]
  by_cases hj : i = j
  · subst hj
    rw [DirectSum.decompose_of_mem_same _ ((mem_homogeneousSubmodule _ _).2 ha),
      DirectSum.of_eq_same]
  · rw [DirectSum.decompose_of_mem_ne _ ((mem_homogeneousSubmodule _ _).2 ha) hj, map_zero,
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)]
    rfl

/-- The parts of a class add up to it. -/
theorem coe_parts (a : MvPolynomial (Fin (n + 1)) R) :
    DirectSum.coeAddMonoidHom (piece s) (parts s a) = Ideal.Quotient.mk _ a := by
  induction a using DirectSum.Decomposition.inductionOn
    (homogeneousSubmodule (Fin (n + 1)) R) with
  | zero => rw [map_zero, map_zero, map_zero]
  | homogeneous a =>
    rw [parts_of_mem ((mem_homogeneousSubmodule _ _).1 a.2), DirectSum.coeAddMonoidHom_of]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- A chosen representative of a class modulo `s`. -/
def lift (x : MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {s}) : MvPolynomial (Fin (n + 1)) R :=
  (Ideal.Quotient.mk_surjective x).choose

/-- The chosen representative represents the class. -/
theorem mk_lift (x : MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span {s}) :
    Ideal.Quotient.mk _ (lift x) = x :=
  (Ideal.Quotient.mk_surjective x).choose_spec

/-- The grading of `R[x]/(s)`, `s` homogeneous. -/
abbrev gradedAlgebra (hs : s.IsHomogeneous d) : GradedAlgebra (piece s) where
  decompose' x := parts s (lift x)
  left_inv x := (coe_parts _).trans (mk_lift x)
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => exact parts_eq_zero hs (Ideal.Quotient.eq_zero_iff_mem.1
        ((mk_lift _).trans (map_zero _)))
    | of i x =>
      obtain ⟨_, a, ha, rfl⟩ := x
      refine (parts_eq_of_mk_eq hs (b := a) ?_).trans
        (parts_of_mem ((mem_homogeneousSubmodule _ _).1 ha))
      rw [mk_lift]
      exact DirectSum.coeAddMonoidHom_of _ _ _
    | add x y hx hy =>
      refine (parts_eq_of_mk_eq hs ?_).trans ((map_add (parts s) _ _).trans (congrArg₂ _ hx hy))
      rw [mk_lift, map_add, map_add, mk_lift, mk_lift]

/-- `ℙⁿ_R = Proj R[x₀, …, xₙ]`. -/
abbrev space (n : ℕ) (R : Type u) [CommRing R] : Scheme.{u} :=
  Proj (homogeneousSubmodule (Fin (n + 1)) R)

/-- The projection `R[x] → R[x]/(s)` as a graded map. -/
def quotientMap (hs : s.IsHomogeneous d) :
    letI := gradedAlgebra hs
    homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ piece s :=
  letI := gradedAlgebra hs
  { toRingHom := Ideal.Quotient.mk _
    map_mem := fun ha => mk_mem_piece ((mem_homogeneousSubmodule _ _).1 ha) }

/-- `R[x]₊` generates `(R[x]/(s))₊`. -/
theorem irrelevant_le (hs : s.IsHomogeneous d) :
    letI := gradedAlgebra hs
    HomogeneousIdeal.irrelevant (piece s) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) R)).map
        (quotientMap hs) := by
  let := gradedAlgebra hs
  rw [HomogeneousIdeal.irrelevant_le]
  rintro i hi _ ⟨a, ha, rfl⟩
  exact Ideal.mem_map_of_mem (quotientMap hs)
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hi ha)

/-- The hypersurface `Proj R[x]/(s)`. -/
def scheme (hs : s.IsHomogeneous d) : Scheme.{u} :=
  letI := gradedAlgebra hs
  Proj (piece s)

/-- The inclusion of the hypersurface in `ℙⁿ_R`. -/
def inclusion (hs : s.IsHomogeneous d) : scheme hs ⟶ space n R :=
  letI := gradedAlgebra hs
  Proj.map (quotientMap hs) (irrelevant_le hs)

/-- The functions on the chart `D₊(xⱼ)` of `ℙⁿ_R` that vanish on the hypersurface are the
multiples of `s/xⱼᵈ`. -/
theorem ker_away (hs : s.IsHomogeneous d) (j : Fin (n + 1))
    (hX : X j ∈ homogeneousSubmodule (Fin (n + 1)) R 1)
    (hd : s ∈ homogeneousSubmodule (Fin (n + 1)) R (d • 1)) :
    letI := gradedAlgebra hs
    RingHom.ker (Away.map (quotientMap hs) (X j)) =
      Ideal.span {Away.mk (homogeneousSubmodule (Fin (n + 1)) R) hX d s hd} := by
  let := gradedAlgebra hs
  refine le_antisymm (fun z hz => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  · obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective _ hX z
    rw [RingHom.mem_ker, Away.map_mk] at hz
    replace hz := congrArg HomogeneousLocalization.val hz
    rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk'_apply,
      IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hz
    have hk' : X j ^ k * a ∈ Ideal.span {s} := by
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      rw [map_mul, map_pow]
      exact hk
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 hk'
    let c := DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) R) (X j ^ d * b) (k + m)
    have hc : X j ^ (d + k) * a = s * (c : MvPolynomial (Fin (n + 1)) R) := by
      have h1 : X j ^ (d + k) * a ∈ homogeneousSubmodule (Fin (n + 1)) R (d + (k + m)) := by
        have := (isHomogeneous_X_pow (R := R) j (d + k)).mul ((mem_homogeneousSubmodule _ _).1 ha)
        rwa [smul_eq_mul, mul_one, add_assoc] at this
      rw [← DirectSum.coe_decompose_mul_add_of_left_mem _ ((mem_homogeneousSubmodule d s).2 hs),
        ← DirectSum.decompose_of_mem_same _ h1, mul_left_comm, ← hb, pow_add, mul_assoc]
    refine Ideal.mem_span_singleton'.2 ⟨Away.mk _ hX (k + m) c (by
      rw [smul_eq_mul, mul_one]; exact c.2), ?_⟩
    ext
    rw [HomogeneousLocalization.val_mul, Away.val_mk, Away.val_mk, Away.val_mk,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
    linear_combination (-X j ^ m) * hc
  · rw [RingHom.mem_ker, Away.map_mk]
    ext
    rw [Away.val_mk, HomogeneousLocalization.val_zero]
    have h0 : quotientMap hs s = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [h0, Localization.mk_zero]

/-- `Proj R[x]/(s) ⟶ ℙⁿ_R` is the zero locus of `s`, for every homogeneous `s`. -/
theorem isZeroLocus_inclusion (hs : s.IsHomogeneous d) : (inclusion hs).IsZeroLocus d s := by
  let := gradedAlgebra hs
  refine ⟨hs, fun j => ?_⟩
  have hX : X j ∈ homogeneousSubmodule (Fin (n + 1)) R 1 :=
    (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X R j)
  have hd : s ∈ homogeneousSubmodule (Fin (n + 1)) R (d • 1) :=
    (mem_homogeneousSubmodule _ _).2 (by simpa only [smul_eq_mul, mul_one] using hs)
  have hpb : IsPullback (Spec.map (CommRingCat.ofHom (Away.map (quotientMap hs) (X j))))
      (Proj.awayι (piece s) (quotientMap hs (X j)) ((quotientMap hs).2 hX) one_pos)
      (Proj.awayι (homogeneousSubmodule (Fin (n + 1)) R) (X j) hX one_pos) (inclusion hs) := by
    refine IsOpenImmersion.isPullback _ _ _ _ (Proj.awayι_comp_map _ _ one_pos _ hX) ?_
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
    exact Proj.map_preimage_basicOpen _ _ _
  have hsurj : Function.Surjective (Away.map (quotientMap hs) (X j)) := by
    intro z
    obtain ⟨m, _, ⟨a, ha, rfl⟩, rfl⟩ := Away.mk_surjective (piece s) ((quotientMap hs).2 hX) z
    exact ⟨Away.mk _ hX m a ha, Away.map_mk _ _ _ _ _ _⟩
  let q := (Ideal.quotEquivOfEq (ker_away hs j hX hd).symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)
  refine ⟨hpb.flip.isoPullback.symm ≪≫ Scheme.Spec.mapIso q.toCommRingCatIso.op, ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (hpb.flip.isoPullback.inv ≫ ·)
    (Spec.map_comp _ _).symm).trans hpb.flip.isoPullback_inv_snd)

end ComplementaryLemmas.Hypersurface
