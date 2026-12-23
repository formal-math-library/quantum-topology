import Canon.AlgebraicGeometry.Shimura.BailyBorel.Proj
import Canon.AlgebraicGeometry.Shimura.Variety.Sanity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Sheaf.LocallyRingedSpace

open CategoryTheory Opposite TopologicalSpace Asymptotics AlgebraicGeometry
open scoped Manifold DirectSum ContDiff

noncomputable section

set_option hygiene false in
/-- `ℂⁿ` with its sheaf of holomorphic functions. -/
local notation "𝒪" n => smoothSheafCommRing 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) 𝓘(ℂ)
  (EuclideanSpace ℂ (Fin n)) ℂ

namespace AlgebraicGeometry

/-- `ℂⁿ` with its sheaf of holomorphic functions, as a ringed space. -/
abbrev euclideanModel (n : ℕ) : RingedSpace.{0, 0} :=
  (ChartedSpace.locallyRingedSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
    (EuclideanSpace ℂ (Fin n))).toSheafedSpace

/-- `Spec 𝔽₂` as a ringed space. -/
abbrev specZModTwo : RingedSpace.{0, 0} :=
  (Spec (CommRingCat.of (ZMod 2))).toLocallyRingedSpace.toSheafedSpace

/-- The identity chart of `ℂⁿ` at `x` (`W = U = ℂⁿ`, no equations, `ι = id`, `ι^♯` the
restriction of holomorphic functions). -/
def ComplexSpaceChart.euclidean (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    ComplexSpaceChart (euclideanModel n) x where
  nbhd := ⊤
  mem_nbhd := trivial
  dim := n
  ambient := ⊤
  isConnected_ambient := by
    rw [Opens.coe_top]
    exact convex_univ.isConnected Set.univ_nonempty
  numEqns := 0
  eqn := Fin.elim0
  embedding := id
  isEmbedding := Topology.IsEmbedding.subtypeVal
  image_eq := by ext z; simp
  comap V U eU := ((𝒪 n).presheaf.map (homOfLE fun y hy => (eU.le hy).2 : U ⟶ V).op).hom
  comap_res _ _ _ _ _ _ _ _ _ := rfl
  germ_surjective y _ s := by
    obtain ⟨V, hy, g, rfl⟩ := (euclideanModel n).presheaf.exists_germ_eq s
    exact ⟨V, V, by simp, hy, g, TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩
  germ_eq_zero_iff V U eU y hy hV hz g := by
    rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot]
    exact Iff.of_eq (congrArg (fun s => s = 0) (TopCat.Presheaf.germ_res_apply
      (euclideanModel n).presheaf (homOfLE fun y hy => (eU.le hy).2 : U ⟶ V) y hy g))

/-- Helper (inhabitant): the identity chart of `ℂ` at `0`. -/
def ComplexSpaceChart.lineAtZero :
    ComplexSpaceChart (euclideanModel 1) (0 : EuclideanSpace ℂ (Fin 1)) :=
  .euclidean 1 0

/-- Helper (inhabitant): the complex line `ℂ` as a complex analytic space. -/
def ComplexAnalyticSpace.line : ComplexAnalyticSpace.{0} where
  toRingedSpace := euclideanModel 1
  exists_chart x := ⟨.euclidean 1 x⟩

/-- Helper (degenerate inhabitant): `Spec 0 = ∅` as a complex analytic space. -/
def ComplexAnalyticSpace.empty : ComplexAnalyticSpace.{0} where
  toRingedSpace := (Spec (CommRingCat.of PUnit)).toLocallyRingedSpace.toSheafedSpace
  exists_chart x := isEmptyElim (α := PrimeSpectrum PUnit) x

/-- Nondegenerate: `ℂⁿ` with its sheaf of holomorphic functions has a chart at every point. The
stalk-kernel condition of the identity chart (no equations, kernel `0`) is proved here, so an
inverted kernel condition (every chart type empty) fails in this theorem.
Catalogue: nt-def-complex-analytic-space. -/
theorem ComplexSpaceChart.nonempty_euclidean (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    Nonempty (ComplexSpaceChart (euclideanModel n) x) :=
  ⟨{ ComplexSpaceChart.euclidean n x with
      germ_eq_zero_iff := fun V U eU y hy hV hz g => by
        have : IsEmpty (Fin (ComplexSpaceChart.euclidean n x).numEqns) := Fin.isEmpty'
        rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot]
        exact Iff.of_eq (congrArg (fun s => s = 0) (TopCat.Presheaf.germ_res_apply
          (euclideanModel n).presheaf (homOfLE fun y hy => (eU.le hy).2 : U ⟶ V) y hy g)) }⟩

/-- Degenerate: every empty ringed space is a complex analytic space.
Catalogue: nt-def-complex-analytic-space. -/
theorem ComplexAnalyticSpace.exists_of_isEmpty (X : RingedSpace.{0, 0}) [IsEmpty X] :
    ∃ Y : ComplexAnalyticSpace.{0}, Y.toRingedSpace = X :=
  ⟨⟨X, fun x => isEmptyElim x⟩, rfl⟩

/-- Non-instance: `Spec 𝔽₂` has no complex chart (its stalk receives no ring map from a ring of
holomorphic functions, which contains `ℂ`), though it is homeomorphic to `V(z) ⊆ ℂ`.
Catalogue: nt-def-complex-analytic-space. -/
theorem ComplexSpaceChart.isEmpty_specZModTwo (x : specZModTwo) :
    IsEmpty (ComplexSpaceChart specZModTwo x) := by
  refine ⟨fun c => ?_⟩
  have : IsLocalRing (specZModTwo.presheaf.stalk x) :=
    (Spec (CommRingCat.of (ZMod 2))).toLocallyRingedSpace.isLocalRing x
  have e : (c.nbhd : Set specZModTwo) = ↑c.nbhd ∩
      c.embedding ⁻¹' (⊤ : Opens (TopCat.of (EuclideanSpace ℂ (Fin c.dim)))) := by
    simp
  let φ : ℂ →+* specZModTwo.presheaf.stalk x :=
    (specZModTwo.presheaf.germ c.nbhd x c.mem_nbhd).hom.comp ((c.comap ⊤ c.nbhd e).comp
      (algebraMap ℂ C^∞⟮𝓘(ℂ, EuclideanSpace ℂ (Fin c.dim)),
        (⊤ : Opens (TopCat.of (EuclideanSpace ℂ (Fin c.dim)))); 𝓘(ℂ), ℂ⟯))
  let ψ : ZMod 2 →+* specZModTwo.presheaf.stalk x :=
    (specZModTwo.presheaf.germ ⊤ x trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).inv.hom
  have h2 : (2 : specZModTwo.presheaf.stalk x) = 0 := by
    rw [← map_ofNat ψ 2]
    exact (congrArg ψ (by decide : (2 : ZMod 2) = 0)).trans (map_zero ψ)
  have h : φ 2 = φ 0 := by rw [map_ofNat, map_zero, h2]
  exact two_ne_zero (φ.injective h)

end AlgebraicGeometry

namespace LocallySymmetricVariety

/-- For the degenerate locally symmetric variety `D = ℂ⁰`, `Γ = 1`, every function is an
automorphic form of every weight (`A_n = ℂ`, so `⨁ A_n = ℂ[T]`).
Catalogue: nt-con-baily-borel-compactification-as-proj-of-the-ring-of-automorp. -/
theorem automorphicForms_point (n : ℕ) :
    LocallySymmetricVariety.point.automorphicForms n = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have x₀ : (⟨LocallySymmetricVariety.point.domain,
      LocallySymmetricVariety.point.isBounded.1.isOpen⟩ : Opens (Fin 0 → ℂ)) := ⟨0, trivial⟩
  have hf : f = fun _ => f x₀ := funext fun x => congrArg f (Subsingleton.elim x x₀)
  refine ⟨?_, fun γ _ x => ?_, 0, ?_⟩
  · rw [hf]
    exact mdifferentiable_const
  · rw [LinearMap.det_eq_one_of_subsingleton, one_pow, mul_one]
    exact congrArg f (Subsingleton.elim _ _)
  · rw [hf]
    simp only [pow_zero]
    exact isBigO_const_const (f x₀) one_ne_zero ⊤

/-- Convention: a form of weight `n` satisfies the source's `f(γx) = j(γ, x)ⁿ f(x)` for the
canonical automorphy factor `j(γ, x) = det(dγ_x)⁻¹` (so `f · (dz)^{⊗n}` is `Γ`-invariant).
Catalogue: nt-con-baily-borel-compactification-as-proj-of-the-ring-of-automorp. -/
theorem automorphicForms_apply_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {L : LocallySymmetricVariety E} {n : ℕ}
    {f : (⟨L.domain, L.isBounded.1.isOpen⟩ : Opens E) → ℂ} (hf : f ∈ L.automorphicForms n)
    {γ : Equiv.Perm (⟨L.domain, L.isBounded.1.isOpen⟩ : Opens E)} (hγ : γ ∈ L.group)
    (x : (⟨L.domain, L.isBounded.1.isOpen⟩ : Opens E))
    (hdet : LinearMap.det (show E →L[ℂ] E from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) γ x).toLinearMap ≠ 0) :
    f (γ x) =
      (LinearMap.det (show E →L[ℂ] E from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) γ x).toLinearMap)⁻¹ ^ n *
        f x := by
  obtain ⟨-, h, -⟩ := hf
  rw [← h γ hγ x, inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero n hdet), mul_one]

/-- The point of `D = ℂ⁰`. -/
def pointBase : (⟨point.domain, point.isBounded.1.isOpen⟩ : Opens (Fin 0 → ℂ)) :=
  ⟨0, trivial⟩

/-- At the point every function lies in every `A_k`. -/
theorem mem_automorphicForms_point (k : ℕ)
    (f : (⟨point.domain, point.isBounded.1.isOpen⟩ : Opens (Fin 0 → ℂ)) → ℂ) :
    f ∈ point.automorphicForms k := by
  rw [automorphicForms_point]; trivial

/-- `T`, the constant `1` in `A_1`. -/
def pointT : ⨁ n, point.automorphicForms n :=
  DirectSum.of _ 1 ⟨fun _ => 1, mem_automorphicForms_point 1 _⟩

/-- `⨁ A_n → ℂ[X]`, `f ∈ A_n ↦ f(pt) Xⁿ`. -/
def pointToPolynomial : (⨁ n, point.automorphicForms n) →+* Polynomial ℂ :=
  DirectSum.toSemiring
    (fun n => AddMonoidHom.mk' (fun f : point.automorphicForms n =>
      Polynomial.monomial n ((f : _ → ℂ) pointBase)) fun f g => by
        rw [Submodule.coe_add, Pi.add_apply, map_add])
    (by simp only [AddMonoidHom.mk'_apply]; rfl)
    fun {i j} f g => by
      simp only [AddMonoidHom.mk'_apply, Polynomial.monomial_mul_monomial]
      rfl

/-- The `n`-th coefficient of the image of `x` is the value of `x n`. -/
theorem coeff_pointToPolynomial (x : ⨁ n, point.automorphicForms n) (n : ℕ) :
    (pointToPolynomial x).coeff n = ((x n : point.automorphicForms n) : _ → ℂ) pointBase := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, Polynomial.coeff_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply]
  | of i f =>
    rw [pointToPolynomial, DirectSum.toSemiring_of, AddMonoidHom.mk'_apply,
      Polynomial.coeff_monomial, DirectSum.of_apply]
    by_cases h : i = n
    · subst h; simp only [↓reduceIte, ↓reduceDIte]
    · simp only [h, ↓reduceIte, ↓reduceDIte, ZeroMemClass.coe_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Polynomial.coeff_add, hx, hy, DirectSum.add_apply,
      Submodule.coe_add, Pi.add_apply]

/-- An element of `A_k` at the point is zero iff its value is. -/
theorem eq_zero_of_apply_pointBase {k : ℕ} (f : point.automorphicForms k)
    (h : (f : _ → ℂ) pointBase = 0) : f = 0 :=
  Subtype.ext <| funext fun y => (congrArg (f : _ → ℂ) (Subsingleton.elim y pointBase)).trans h

/-- `⨁ A_n → ℂ[X]` is injective. -/
theorem pointToPolynomial_injective : Function.Injective pointToPolynomial := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun n => ?_
  refine eq_zero_of_apply_pointBase _ ?_
  rw [← coeff_pointToPolynomial, hx, Polynomial.coeff_zero]

/-- `T ↦ X`. -/
theorem pointToPolynomial_pointT : pointToPolynomial pointT = Polynomial.X := by
  rw [pointT, pointToPolynomial, DirectSum.toSemiring_of, AddMonoidHom.mk'_apply]
  exact Polynomial.monomial_one_one_eq_X

/-- `⨁ A_n ⊆ ℂ[X]` at the point is a domain. -/
instance : IsDomain (⨁ n, point.automorphicForms n) :=
  pointToPolynomial_injective.isDomain _

/-- The grading of `⨁ A_n` at the point (the one of `bailyBorelProj`). -/
abbrev pointGrading (n : ℕ) : Submodule ℂ (⨁ n, point.automorphicForms n) :=
  LinearMap.range (DirectSum.lof ℂ ℕ (fun k => point.automorphicForms k) n)

/-- `of n f` is homogeneous of degree `n`. -/
theorem of_mem_pointGrading (n : ℕ) (f : point.automorphicForms n) :
    DirectSum.of _ n f ∈ pointGrading n :=
  LinearMap.mem_range.2 ⟨f, by rw [DirectSum.lof_eq_of]⟩

/-- The degree-`j` component of `x` is `of j (x j)`. -/
theorem decompose_pointGrading (x : ⨁ n, point.automorphicForms n) (j : ℕ) :
    ((DirectSum.decompose pointGrading x j : pointGrading j) : ⨁ n, point.automorphicForms n) =
      DirectSum.of _ j (x j) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
      map_zero]
  | of i f =>
    by_cases h : i = j
    · subst h
      rw [DirectSum.decompose_of_mem_same _ (of_mem_pointGrading i f), DirectSum.of_eq_same]
    · have h0 : (DirectSum.of (fun n => point.automorphicForms n) i f) j = 0 :=
        DirectSum.of_eq_of_ne (β := fun n => point.automorphicForms n) i j f (Ne.symm h)
      rw [DirectSum.decompose_of_mem_ne _ (of_mem_pointGrading i f) h, h0, map_zero]
  | add x y hx hy =>
    simp only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hx, hy,
      map_add]

/-- A form of degree `k + 1` is a form of degree `k` times `T`. -/
theorem of_succ_eq_mul_pointT (k : ℕ) (f : point.automorphicForms (k + 1)) :
    DirectSum.of _ (k + 1) f =
      DirectSum.of _ k ⟨(f : _ → ℂ), mem_automorphicForms_point k _⟩ * pointT := by
  rw [pointT, DirectSum.of_mul_of]
  congr 1
  exact Subtype.ext (funext fun _ => (mul_one _).symm)

/-- `T ≠ 0`. -/
theorem pointT_ne_zero : pointT ≠ 0 := fun h => Polynomial.X_ne_zero (R := ℂ) <| by
  rw [← pointToPolynomial_pointT, h, map_zero]

/-- `T` is irrelevant. -/
theorem pointT_mem_irrelevant : pointT ∈ HomogeneousIdeal.irrelevant pointGrading :=
  HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (of_mem_pointGrading 1 _)

/-- An ideal containing `T` contains the irrelevant ideal `(T)`. -/
theorem irrelevant_le_of_pointT_mem (I : Ideal (⨁ n, point.automorphicForms n))
    (hT : pointT ∈ I) : (HomogeneousIdeal.irrelevant pointGrading).toIdeal ≤ I := by
  intro x hx
  have h0 : x 0 = 0 := by
    have := (HomogeneousIdeal.mem_irrelevant_iff _ x).1 hx
    rw [GradedRing.proj_apply, decompose_pointGrading] at this
    exact DirectSum.of_injective 0 (this.trans (map_zero _).symm)
  classical
  rw [← DirectSum.sum_support_of x]
  refine Ideal.sum_mem _ fun j _ => ?_
  cases j with
  | zero => rw [h0, map_zero]; exact I.zero_mem
  | succ k => rw [of_succ_eq_mul_pointT]; exact I.mul_mem_left _ hT

/-- A relevant homogeneous prime contains no nonzero homogeneous element. -/
theorem eq_zero_of_of_mem (P : ProjectiveSpectrum pointGrading) :
    ∀ (k : ℕ) (f : point.automorphicForms k),
      DirectSum.of _ k f ∈ P.asHomogeneousIdeal → f = 0
  | 0, f, hf => by
    by_contra hne
    have hc : (f : _ → ℂ) pointBase ≠ 0 := fun h => hne (eq_zero_of_apply_pointBase f h)
    refine P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have : (1 : ⨁ n, point.automorphicForms n) = DirectSum.of _ 0
        ⟨fun _ => ((f : _ → ℂ) pointBase)⁻¹, mem_automorphicForms_point 0 _⟩ *
        DirectSum.of _ 0 f := by
      rw [DirectSum.of_mul_of, DirectSum.one_def]
      congr 1
      refine Subtype.ext (funext fun y => ?_)
      rw [Subsingleton.elim y pointBase]
      exact (inv_mul_cancel₀ hc).symm
    rw [this]
    exact Ideal.mul_mem_left _ _ hf
  | k + 1, f, hf => by
    rw [of_succ_eq_mul_pointT] at hf
    rcases P.isPrime.mem_or_mem hf with h | h
    · have := congrArg Subtype.val (eq_zero_of_of_mem P k _ h)
      exact Subtype.ext this
    · exact absurd (irrelevant_le_of_pointT_mem _ h) P.not_irrelevant_le

/-- The only relevant homogeneous prime of `ℂ[T]` is `(0)`. -/
theorem projectiveSpectrum_point_eq_bot (P : ProjectiveSpectrum pointGrading) :
    P.asHomogeneousIdeal = ⊥ := by
  refine HomogeneousIdeal.toIdeal_injective (eq_bot_iff.2 fun x hx => ?_)
  refine (Ideal.mem_bot).2 (DFinsupp.ext fun j => ?_)
  refine eq_zero_of_of_mem P j _ ?_
  rw [← decompose_pointGrading]
  exact P.asHomogeneousIdeal.isHomogeneous j hx

/-- The point `(0)` of `Proj ℂ[T]`. -/
def projectiveSpectrumPointBot : ProjectiveSpectrum pointGrading where
  asHomogeneousIdeal := ⊥
  isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot
  not_irrelevant_le h := pointT_ne_zero ((Ideal.mem_bot).1 (h pointT_mem_irrelevant))

/-- Agreement at the point: `bailyBorelProj` is Mathlib's `Proj` of `⨁_n A_n` graded by degree
(not the affine cone `Spec ⨁_n A_n`).
Catalogue: nt-con-baily-borel-compactification-as-proj-of-the-ring-of-automorp. -/
theorem bailyBorelProj_point : LocallySymmetricVariety.point.bailyBorelProj =
    @AlgebraicGeometry.Proj _ _ _ _
      (automorphicFormsAddSubgroupClass LocallySymmetricVariety.point)
      (fun n => LinearMap.range
        (DirectSum.lof ℂ ℕ (fun k => LocallySymmetricVariety.point.automorphicForms k) n))
      (automorphicFormsGradedAlgebra LocallySymmetricVariety.point) :=
  rfl

/-- Agreement: for every `L`, `bailyBorelProj L` is Mathlib's `Proj` of `⨁_n A_n`.
Catalogue: nt-con-baily-borel-compactification-as-proj-of-the-ring-of-automorp. -/
theorem bailyBorelProj_eq_proj {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (L : LocallySymmetricVariety E) :
    L.bailyBorelProj = @AlgebraicGeometry.Proj _ _ _ _ (automorphicFormsAddSubgroupClass L)
      (fun n => LinearMap.range (DirectSum.lof ℂ ℕ (fun k => L.automorphicForms k) n))
      (automorphicFormsGradedAlgebra L) :=
  rfl

/-- At the point `⨁ A_n ≅ ℂ[T]` (`T` in degree `1`), and `Proj ℂ[T]` is one point: its
only relevant homogeneous prime is `(0)`. Fails for the affine cone `Spec ℂ[T] = 𝔸¹`.
Catalogue: nt-con-baily-borel-compactification-as-proj-of-the-ring-of-automorp. -/
theorem nonempty_unique_bailyBorelProj_point :
    Nonempty (Unique LocallySymmetricVariety.point.bailyBorelProj) :=
  ⟨{ default := projectiveSpectrumPointBot
     uniq := fun P => ProjectiveSpectrum.ext ((projectiveSpectrum_point_eq_bot P).trans
       (projectiveSpectrum_point_eq_bot projectiveSpectrumPointBot).symm) }⟩

/-- Non-instance: at the point, `bailyBorelProj` is not the affine cone `Spec ⨁ A_n = 𝔸¹` (which
has the two distinct points `(0)` and `(T)`, the kernel of `T ↦ 0`).
Catalogue: nt-con-baily-borel-compactification-as-proj-of-the-ring-of-automorp. -/
theorem not_nonempty_bailyBorelProj_point_iso_spec :
    ¬ Nonempty (LocallySymmetricVariety.point.bailyBorelProj ≅
      Spec (CommRingCat.of (⨁ n, LocallySymmetricVariety.point.automorphicForms n))) := by
  rintro ⟨e⟩
  let ε := (Polynomial.evalRingHom (0 : ℂ)).comp pointToPolynomial
  let p : PrimeSpectrum (⨁ n, point.automorphicForms n) := ⟨⊥, Ideal.isPrime_bot⟩
  let q : PrimeSpectrum (⨁ n, point.automorphicForms n) := ⟨RingHom.ker ε, RingHom.ker_isPrime ε⟩
  have hT : pointT ∈ q.asIdeal := by
    change ε pointT = 0
    simp only [ε, RingHom.coe_comp, Function.comp_apply, pointToPolynomial_pointT,
      Polynomial.coe_evalRingHom, Polynomial.eval_X]
  have hpq : p ≠ q := fun h => pointT_ne_zero <| (Ideal.mem_bot).1 <| by
    rw [show (⊥ : Ideal _) = q.asIdeal from congrArg PrimeSpectrum.asIdeal h]
    exact hT
  have hP : Subsingleton (ProjectiveSpectrum pointGrading) :=
    ⟨fun P Q => (projectiveSpectrum_point_eq_bot P).trans
      (projectiveSpectrum_point_eq_bot Q).symm |> ProjectiveSpectrum.ext⟩
  exact hpq ((Scheme.homeoOfIso e).symm.injective (Subsingleton.elim (α :=
    ProjectiveSpectrum pointGrading) _ _))

end LocallySymmetricVariety

