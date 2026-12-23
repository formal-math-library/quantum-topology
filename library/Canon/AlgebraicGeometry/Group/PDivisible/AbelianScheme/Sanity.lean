import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.Lemmas.ComplementaryLemmas.ProjectiveScheme.ConicFibre
import Canon.Lemmas.ComplementaryLemmas.RegularRing.Etale
import Canon.Lemmas.ComplementaryLemmas.SemistableModel.Charts
import Canon.Lemmas.ComplementaryLemmas.SemistableModel.Hypersurface
import Canon.Lemmas.ComplementaryLemmas.SemistableModel.Ramified
import Canon.Lemmas.ComplementaryLemmas.SemistableModel.Regular
import Canon.Lemmas.ComplementaryLemmas.SemistableReduction.Node
import Canon.Lemmas.ComplementaryLemmas.SemistableReduction.WeierstrassModel
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MvPolynomial

namespace AlgebraicGeometry

/-- The trivial group scheme (an abelian scheme of relative dimension `0`) over every scheme `S`,
connected or not. -/
theorem isAbelianScheme_tensorUnit (S : Scheme.{u}) : IsAbelianScheme (𝟙_ (Over S)) := by
  have hc : GeometricallyConnected (𝟙 S) := by
    refine ⟨fun K _ y Z fst snd h => ?_⟩
    have : IsIso snd := h.isIso_snd_of_isIso
    exact (Homeomorph.connectedSpace_iff (Scheme.homeoOfIso (asIso snd))).2 inferInstance
  have hs : Smooth (𝟙 S) := inferInstance
  have hp : IsProper (𝟙 S) := inferInstance
  exact { toSmooth := hs, toIsProper := hp, toGeometricallyConnected := hc }

/-- Degenerate witness: the trivial group scheme `Spec ℤ ⟶ Spec ℤ` is an abelian scheme of
relative dimension `0` over `Spec ℤ`. -/
theorem isAbelianScheme_tensorUnit_specInt : IsAbelianScheme (𝟙_ (Over (Spec (.of ℤ)))) :=
  isAbelianScheme_tensorUnit _

/-- An abelian scheme over a field is connected (as an abelian variety is). -/
theorem IsAbelianScheme.connectedSpace {k : Type u} [Field k] (A : Over (Spec (.of k)))
    [GrpObj A] [IsAbelianScheme A] : ConnectedSpace A.left :=
  GeometricallyConnected.connectedSpace_of_subsingleton A.hom

/-- The group algebra `ℚ[ℤ/2]`, whose spectrum is the constant group scheme `ℤ/2` over
`ℚ`. -/
private abbrev QC2 : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

/-- The generator `g` of `ℤ/2` in `ℚ[ℤ/2]`. -/
private noncomputable abbrev gen : QC2 := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The scalar `1/2` in `ℚ[ℤ/2]`. -/
private noncomputable abbrev half : QC2 := algebraMap ℚ QC2 2⁻¹

private lemma half_mul_two : half * 2 = 1 := by
  rw [half, ← map_ofNat (algebraMap ℚ QC2) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

private lemma gen_mul_gen : gen * gen = 1 := by
  rw [gen, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  congr 1
  all_goals first | rfl | decide | simp

/-- The idempotent `(1 + g)/2` of `ℚ[ℤ/2]`. -/
private noncomputable def signIdem : QC2 := half * (1 + gen)

private lemma signIdem_isIdempotentElem : IsIdempotentElem signIdem := by
  unfold IsIdempotentElem signIdem
  linear_combination half ^ 2 * gen_mul_gen + half * (1 + gen) * half_mul_two

private lemma signIdem_ne_zero : signIdem ≠ 0 := by
  intro h
  have := congrArg (Bialgebra.counitAlgHom ℚ QC2) h
  simp [signIdem] at this

private lemma signIdem_ne_one : signIdem ≠ 1 := by
  intro h
  have h2 : gen = MonoidAlgebra.single 1 1 := by
    rw [← MonoidAlgebra.one_def]
    unfold signIdem at h
    linear_combination (2 : QC2) * h - (1 + gen) * half_mul_two
  have := MonoidAlgebra.single_left_injective (one_ne_zero (α := ℚ)) h2
  revert this; decide

/-- Non-example: the constant group scheme `ℤ/2` over `ℚ`, `Spec ℚ[ℤ/2] ⟶ Spec ℚ`, is a smooth
proper group scheme that is not an abelian scheme: it is disconnected (two points, split by the
idempotent `(1 + g)/2`). -/
theorem not_isAbelianScheme_spec_monoidAlgebra_zmod_two :
    ¬ IsAbelianScheme
      ((Spec (.of (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))).asOver (Spec (.of ℚ))) := by
  intro h
  have hc : ConnectedSpace (Spec (.of QC2)) :=
    @GeometricallyConnected.connectedSpace_of_subsingleton _ _ _ h.toGeometricallyConnected _ _
  have hc' : ConnectedSpace (PrimeSpectrum QC2) := hc
  set e := signIdem
  have he := signIdem_isIdempotentElem
  have hmul : e * (1 - e) = 0 := by rw [mul_sub, _root_.mul_one, he.eq, sub_self]
  have hcl := PrimeSpectrum.isClopen_basicOpen_of_mul_add e (1 - e) hmul (by ring)
  rcases isClopen_iff.mp hcl with h0 | h1
  · have : PrimeSpectrum.basicOpen e = ⊥ := SetLike.coe_injective
      (h0.trans TopologicalSpace.Opens.coe_bot.symm)
    exact signIdem_ne_zero
      (he.eq_zero_of_isNilpotent ((PrimeSpectrum.basicOpen_eq_bot_iff e).mp this))
  · have hf : PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
      refine eq_bot_iff.2 fun p hp => ?_
      have hp' : p ∈ (PrimeSpectrum.basicOpen e : Set _) := h1 ▸ Set.mem_univ p
      have h0 : e * (1 - e) ∈ p.asIdeal := hmul ▸ p.asIdeal.zero_mem
      exact absurd
        ((p.isPrime.mem_or_mem h0).resolve_left ((PrimeSpectrum.mem_basicOpen _ _).1 hp'))
        ((PrimeSpectrum.mem_basicOpen _ _).1 hp)
    have hn := (PrimeSpectrum.basicOpen_eq_bot_iff _).mp hf
    have := he.one_sub.eq_zero_of_isNilpotent hn
    exact signIdem_ne_one (sub_eq_zero.mp this).symm

section IntegralModel

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {M : Type u} [AddCommGroup M]
  [DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M]

/-- If the integral model is the trivial group scheme, the module is trivial. -/
theorem GroupScheme.IntegralModel.subsingleton_of_isTerminal
    (𝓜 : GroupScheme.IntegralModel R K M) (h : IsTerminal 𝓜.model) : Subsingleton M :=
  ⟨fun _ _ => 𝓜.pointsEquiv.injective (Additive.toMul.injective (h.hom_ext _ _))⟩

/-- A module with an integral model whose underlying scheme is a constant group scheme `A_R` has
trivial Galois action (the `K̄`-points of `A_R` are `A`, fixed by `G_K`). -/
theorem GroupScheme.IntegralModel.smul_eq_of_iso_constant (𝓜 : GroupScheme.IntegralModel R K M)
    (A : Type u) [CommGroup A] [Finite A] (e : 𝓜.model ≅ (GroupScheme.constant (Spec (.of R)) A).X)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (m : M) : σ • m = m := by
  have : Subsingleton (geometricGenericPoint R K).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (AlgebraicClosure K)))
  have key : ∀ g : geometricGenericPoint R K ⟶ Over.mk (Sigma.desc fun _ : A => 𝟙 (Spec (.of R))),
      galoisPointMap σ ≫ g = g := by
    intro g
    apply (GroupScheme.constantRepresentableBy (Spec (.of R)) A).homEquiv.injective
    exact LocallyConstant.ext fun y =>
      congrArg (fun z => GroupScheme.sigmaIndex (Spec (.of R)) A (g.left z))
        (Subsingleton.elim ((galoisPointMap σ).left y) y)
  apply 𝓜.pointsEquiv.injective
  apply Additive.toMul.injective
  rw [𝓜.pointsEquiv_smul, ← cancel_mono e.hom, Category.assoc]
  exact key _

end IntegralModel

/-- `uv = q` over `R`, `q` in the maximal ideal, reduces modulo the maximal ideal to
`uv = 0`, the normal-crossings model of two coordinate hyperplanes in `𝔸²_k`. -/
theorem map_residue_span_uv_sub {R : Type u} [CommRing R] [IsLocalRing R] (q : R)
    (hq : q ∈ IsLocalRing.maximalIdeal R) :
    Ideal.map (MvPolynomial.map (IsLocalRing.residue R))
        (Ideal.span {X 0 * X 1 - C q} : Ideal (MvPolynomial (Fin 2) R)) =
      normalCrossingIdeal (IsLocalRing.ResidueField R) 2 Finset.univ := by
  rw [normalCrossingIdeal, Ideal.map_span, Set.image_singleton, map_sub, map_mul,
    MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_C,
    (IsLocalRing.residue_eq_zero_iff q).2 hq, map_zero, sub_zero, Fin.prod_univ_two]

/-- The crossing `k[u, v]/(uv)` of two coordinate lines is not a domain (it is the union of two
lines, not one). -/
theorem not_isDomain_normalCrossingModel (k : Type u) [Field k] :
    ¬ IsDomain (NormalCrossingModel k 2 Finset.univ) := by
  intro hD
  have hmem : ∀ i : Fin 2,
      (X i : MvPolynomial (Fin 2) k) ∉ normalCrossingIdeal k 2 Finset.univ := by
    intro i hi
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hi
    have := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = i then (1 : k) else 0)) ha
    fin_cases i <;> simp [Fin.prod_univ_two] at this
  have h0 : (Ideal.Quotient.mk _ (X 0) : NormalCrossingModel k 2 Finset.univ) *
      Ideal.Quotient.mk _ (X 1) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      ← Fin.prod_univ_two (f := fun i => (X i : MvPolynomial (Fin 2) k))]
    exact Ideal.subset_span rfl
  rcases mul_eq_zero.1 h0 with h | h
  · exact hmem 0 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  · exact hmem 1 (Ideal.Quotient.eq_zero_iff_mem.1 h)

/-- Non-vacuity: the normal-crossings local model `Spec k[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i)` has
normal crossings over `k` for `s ≠ ∅` (`U` the model itself, `φ` and `ψ` identities). -/
theorem hasNormalCrossings_normalCrossingModel (k : Type u) [Field k] (n : ℕ)
    (s : Finset (Fin n)) (hs : s.Nonempty) :
    Scheme.HasNormalCrossings
      (Spec.map (CommRingCat.ofHom (algebraMap k (NormalCrossingModel k n s)))) :=
  fun y => ⟨_, 𝟙 _, n, s, 𝟙 _, inferInstance, inferInstance, hs, ⟨y, rfl⟩, rfl⟩

end AlgebraicGeometry

namespace ComplementaryLemmas

open AlgebraicGeometry

section Semistable

variable {R : Type u} [CommRing R]

/-- The local model `Spec R[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i - π)` is semistable. -/
theorem isSemistable_semistableModel {π : R} (hπ : Irreducible π) (n : ℕ) (s : Finset (Fin n)) :
    IsSemistable (Spec.map (CommRingCat.ofHom (algebraMap R (SemistableModel π n s)))) :=
  fun x ↦ ⟨_, 𝟙 _, π, n, s, 𝟙 _, hπ, inferInstance, inferInstance, ⟨x, rfl⟩, rfl⟩

/-- The conic `xy = πz²` over a discrete valuation ring, two lines that cross over the residue
field, is semistable. -/
theorem isSemistable_conic {π : R} (hπ : Irreducible π) :
    IsSemistable (ProjectiveScheme.hom (ProjectiveScheme.conicIdeal π)) := by
  intro x
  obtain ⟨s, f, -, hf, hx, h⟩ := ProjectiveScheme.exists_conic_chart π x
  exact ⟨_, f, π, 2, s, 𝟙 _, hπ, inferInstance, inferInstance, hx,
    (Category.id_comp _).trans h.symm⟩

variable [IsDomain R] [IsDiscreteValuationRing R] {𝒳 : Scheme.{u}} {g : 𝒳 ⟶ Spec (.of R)}

/-- A semistable scheme is regular: all its local rings are regular. -/
theorem IsSemistable.isRegularLocalRing_stalk [LocallyOfFiniteType g] (h : IsSemistable g)
    (x : 𝒳) : IsRegularLocalRing (𝒳.presheaf.stalk x) := by
  have : IsLocallyNoetherian 𝒳 := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨U, φ, π, n, s, ψ, hπ, hφ, hψ, ⟨y, rfl⟩, -⟩ := h x
  have := isRegularRing_semistableModel R hπ n s
  have : IsLocallyNoetherian (Spec (.of (SemistableModel π n s))) := by
    have : IsNoetherianRing (CommRingCat.of (SemistableModel π n s)) :=
      inferInstanceAs (IsNoetherianRing (SemistableModel π n s))
    infer_instance
  rw [← isRegularLocalRing_stalk_iff φ, isRegularLocalRing_stalk_iff ψ]
  exact isRegularLocalRing_stalk_spec _ _

/-- A semistable scheme is flat. -/
theorem IsSemistable.flat (h : IsSemistable g) : Flat g := by
  refine flat_of_forall_exists_etale g fun x ↦ ?_
  obtain ⟨U, φ, π, n, s, ψ, hπ, hφ, hψ, hx, hg⟩ := h x
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R (SemistableModel π n s)))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    refine flat_quotient_mvPolynomial _ ?_
    rw [map_residue_prod_sub hπ.not_isUnit]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ X_ne_zero i
  exact ⟨U, φ, hφ, hx, hg ▸ inferInstance⟩

/-- The special fibre of a semistable scheme has normal crossings. -/
theorem IsSemistable.hasNormalCrossings (h : IsSemistable g) :
    Scheme.HasNormalCrossings (pullback.snd g
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
  intro y
  obtain ⟨U, φ, π, n, s, ψ, hπ, hφ, hψ, hx, hg⟩ := h (pullback.fst g _ y)
  obtain ⟨m, hm⟩ := isPushout_hypersurface _ (map_residue_prod_sub hπ.not_isUnit s)
  obtain ⟨V, φ', ψ', h1, h2, h3, h4⟩ := exists_etale_baseChange g _ φ ψ hg
    (isPullback_SpecMap_of_isPushout _ _ _ _ hm) y hx
  refine ⟨V, φ', n, s, ψ', h1, h2, ?_, h3, h4⟩
  by_contra hs
  rw [Finset.not_nonempty_iff_eq_empty] at hs
  subst hs
  obtain ⟨v, -⟩ := h3
  refine (ψ' v).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have : (1 : NormalCrossingModel (IsLocalRing.ResidueField R) n ∅) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Finset.prod_empty (f := X)).symm)
  exact this ▸ Ideal.zero_mem _

/-- A smooth scheme is semistable. -/
theorem isSemistable_of_smooth [Smooth g] : IsSemistable g := by
  intro x
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨U, φ, n, ψ, h1, h2, h3, h4⟩ := exists_etale_affineSpace_of_smooth g x
  refine ⟨U, φ, π, n + 1, {0}, ψ ≫ Spec.map
    (smoothModelEquiv π n).toRingEquiv.toCommRingCatIso.hom, hπ, h1, inferInstance, h3, ?_⟩
  rw [← h4, Category.assoc, ← Spec.map_comp]
  congr 2
  exact CommRingCat.hom_ext (smoothModelEquiv π n).toAlgHom.comp_algebraMap

/-- The surface `uv = π²` is flat with special fibre `uv = 0`, but it is not semistable: it is not
regular at the origin of the special fibre. -/
theorem not_isSemistable_uv_sub_sq {π : R} (hπ : Irreducible π) :
    ¬ IsSemistable (Spec.map (CommRingCat.ofHom (algebraMap R
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 * X 1 - C π ^ 2})))) := by
  intro h
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {X 0 * X 1 - C π ^ 2})))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    infer_instance
  have := isRegularRing_of_forall_stalk _ h.isRegularLocalRing_stalk
  let q : Ideal (MvPolynomial (Fin 2) R) := RingHom.ker (eval₂Hom (IsLocalRing.residue R) 0)
  have hq : q.IsPrime := RingHom.ker_isPrime _
  have hX (i : Fin 2) : (X i : MvPolynomial (Fin 2) R) ∈ q := by
    rw [RingHom.mem_ker, coe_eval₂Hom, eval₂_X, Pi.zero_apply]
  have hC : C π ∈ q := by
    rw [RingHom.mem_ker, coe_eval₂Hom, eval₂_C, IsLocalRing.residue_eq_zero_iff]
    exact hπ.not_isUnit
  have hF : X 0 * X 1 - C π ^ 2 ∈ q ^ 2 := by
    rw [pow_two]
    exact sub_mem (Ideal.mul_mem_mul (hX 0) (hX 1)) (pow_two (C π) ▸ Ideal.mul_mem_mul hC hC)
  have h0 : (X 0 * X 1 - C π ^ 2 : MvPolynomial (Fin 2) R) ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp [hπ.ne_zero] at this
  refine notMem_sq_of_isRegularRing_quotient h0 q (Ideal.pow_le_self two_ne_zero hF) ?_
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hF

/-- The conic `xy = πz²` over the fraction field has semistable reduction. -/
theorem hasSemistableReduction_conic (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ : Irreducible π) :
    HasSemistableReduction R (pullback.snd (ProjectiveScheme.hom (ProjectiveScheme.conicIdeal π))
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) :=
  ⟨ProjectiveScheme.smooth_conic (IsUnit.mk0 _ ((map_ne_zero_iff _
    (IsFractionRing.injective R K)).2 hπ.ne_zero)),
    ⟨_, ProjectiveScheme.hom _, inferInstance, Iso.refl _, Category.id_comp _⟩,
    isSemistable_conic hπ⟩

open FurtherNotions.WeierstrassScheme SemistableReduction WeierstrassCurve.Projective in
/-- The elliptic curve `y² + xy = x³ + π`, whose reduction is a curve with a node, has semistable
reduction. -/
theorem hasSemistableReduction_nodalCurve (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] {π : R} (hπ : Irreducible π) :
    HasSemistableReduction R (structureMap ((nodalCurve π)⁄K)) := by
  have := isElliptic_nodalCurve K hπ.ne_zero hπ.not_isUnit
  refine ⟨inferInstance, weierstrassModel (nodalCurve π) K, fun x ↦ ?_⟩
  obtain ⟨U, φ, hφ, ⟨u, rfl⟩, h | ⟨ψ, hψ, h⟩⟩ :=
    exists_etale_neighbourhood π (isUnit_one_add hπ.not_isUnit) x
  · obtain ⟨U', φ', ϖ, n, s, ψ, h1, h2, h3, ⟨u', rfl⟩, h4⟩ :=
      isSemistable_of_smooth (g := φ ≫ structureMap (nodalCurve π)) u
    exact ⟨U', φ' ≫ φ, ϖ, n, s, ψ, h1, Etale.etale_comp φ' φ, h3, ⟨u', rfl⟩,
      h4.trans (Category.assoc _ _ _).symm⟩
  · let e : SemistableModel π 2 Finset.univ ≃ₐ[R] NodeRing π :=
      Ideal.quotientEquivAlgOfEq R (by rw [Fin.prod_univ_two])
    refine ⟨U, φ, π, 2, Finset.univ, ψ ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom, hπ, hφ,
      inferInstance, ⟨u, rfl⟩, ?_⟩
    rw [Category.assoc, ← Spec.map_comp]
    exact h

/-- The field `L` generated by the square root of a uniformizer, as a `K`-scheme, has no semistable
reduction. -/
theorem not_hasSemistableReduction_ramified {K L : Type u} [Field K] [Algebra R K]
    [IsFractionRing R K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] {π : R}
    (hπ : Irreducible π) {b : L} (hb : b ^ 2 = algebraMap K L (algebraMap R K π)) :
    ¬ HasSemistableReduction R (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  not_hasSemistableReduction_of_sq_eq R hπ hb

end Semistable

end ComplementaryLemmas

namespace AlgebraicGeometry

section Semistable

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}

/-- A `K`-scheme with semistable reduction is smooth and proper over `K`. -/
theorem HasSemistableReduction.smooth_isProper (h : HasSemistableReduction R f) :
    Smooth f ∧ IsProper f := by
  obtain ⟨hs, 𝒳, -⟩ := h
  refine ⟨hs, ?_⟩
  have := 𝒳.isProper
  have e : f = 𝒳.genericFiberIso.inv ≫ pullback.snd _ _ := by
    rw [← 𝒳.genericFiberIso_hom_comp, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- Good reduction is semistable reduction. -/
theorem HasGoodReduction.hasSemistableReduction (h : HasGoodReduction R f) :
    HasSemistableReduction R f := by
  obtain ⟨𝒳, h𝒳⟩ := h
  refine ⟨?_, 𝒳, ComplementaryLemmas.isSemistable_of_smooth⟩
  have e : f = 𝒳.genericFiberIso.inv ≫ pullback.snd _ _ := by
    rw [← 𝒳.genericFiberIso_hom_comp, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

end Semistable

end AlgebraicGeometry
