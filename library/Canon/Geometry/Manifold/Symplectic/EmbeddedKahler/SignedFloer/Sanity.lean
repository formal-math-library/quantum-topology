/-
Tests of Floer cohomology with signs.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData.Sanity
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.Homology.EulerPoincare
import Canon.Lemmas.FurtherNotions.KahlerFloer.CylinderOrientations
import Canon.Lemmas.FurtherNotions.KahlerFloer.DifferenceClass
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Signs
import Canon.Lemmas.FurtherNotions.KahlerFloer.OrientationSigns
import Canon.Lemmas.FurtherNotions.KahlerFloer.SignedSum
import Canon.Lemmas.FurtherNotions.KahlerFloer.TwoSphere
import Canon.Lemmas.FurtherNotions.KahlerFloer.UniversalCoefficients
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.GeneratorSigns
import Canon.Lemmas.Symplectic.PointFloerData

/-!
# Tests of Floer cohomology with signs

* Systems of orientations exist for products of two-spheres, where any two differ by signs of the
  generators, and for two circles, whose one rigid strip has both signs; submanifolds without common
  points have exactly one.
* Two systems differ by a sign of the classes of strips that multiplies when classes are juxtaposed,
  and by signs of the generators exactly if they agree on the periodic classes, of the strips from a
  generator to itself.  Two circles that go once round a cylinder have two systems up to signs of
  the generators.
* For all data, rings and orientations: every rigid strip has a sign, the coefficients of the
  differential are the sums of the signs, and it raises the degree by one.  Modulo two it is the
  differential without signs, over the integers the transpose of that of Heegaard Floer homology.
* The cohomology over a noetherian ring is finitely generated, it commutes with flat base change,
  and integers added to the gradings shift it.
* Changing the orientations of the generators multiplies the coefficients by their signs and does
  not change the cohomology.
* Products of two-spheres, the source's submanifolds: there are orientations, the square of the
  differential is zero, the cohomology does not depend on the orientations and satisfies the
  universal coefficient theorem, and its Euler characteristic over every field is the number of
  common points, counted with the signs of their degrees.
* Two circles that meet in two points, of the degrees zero and one: the differential carries one to
  a sign times the other, where both signs occur, and the cohomology vanishes over every ring.
* A two-sphere with itself: the cohomology over every ring is that of the sphere, free of rank one
  in the degrees zero and two.
* A point: there is no differential, and the cohomology is the ring in the degree of the point.
-/

namespace EmbeddedKahler.SignedFloerSanity

open Set HeegaardFloer Manifold FloerAnalysis.Orientation FurtherNotions.KahlerFloer
open scoped ContDiff TensorProduct

/-! ### All data -/

/-- The cohomology in a degree sees the pieces of this degree and of the one before. -/
theorem gradedCohomology_congr {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (δ : V →ₗ[R] V) {C C' : ℤ → Submodule R V} {k k' : ℤ} (h : C k = C' k')
    (h' : C (k - 1) = C' (k' - 1)) :
    Nonempty (gradedCohomology δ C k ≃ₗ[R] gradedCohomology δ C' k') := by
  have key : ∀ A A' B B' : Submodule R V, A = A' → B = B' →
      Nonempty ((↥(A ⊓ LinearMap.ker δ) ⧸ (B.map δ).comap (A ⊓ LinearMap.ker δ).subtype) ≃ₗ[R]
        ↥(A' ⊓ LinearMap.ker δ) ⧸ (B'.map δ).comap (A' ⊓ LinearMap.ker δ).subtype) := by
    rintro A _ B _ rfl rfl
    exact ⟨LinearEquiv.refl R _⟩
  exact key _ _ _ _ h h'

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  (D : FloerData Y η L₀ θ₀ L₁ θ₁) (R : Type) [CommRing R]
  (o : CoherentOrientation {D.J} D.firstSet D.secondSet)

/-- The differential of a generator is the finite sum over the generators, with the signed numbers
of rigid strips as coefficients. -/
theorem differentialOver_single_apply (x y : D.Generator) (a : R) :
    D.differentialOver R o (Finsupp.single y a) x =
      a * (o.signedCount D.J x y fun _ => True : ℤ) := by
  have := finite_generator D
  have := Fintype.ofFinite D.Generator
  rw [FloerData.differentialOver, Finsupp.linearCombination_single, finsum_eq_sum_of_fintype,
    Finsupp.smul_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_single x (fun z _ hz => Finsupp.single_eq_of_ne hz.symm) (by simp),
    Finsupp.single_eq_same, smul_eq_mul]

/-- **The rigid strips between two generators are finite in number, each has the sign `1` or `-1`,
and the coefficients are the sums of the signs**, over every ring. -/
theorem exists_signs (x y : D.Generator) :
    (rigidStrips D.J D.firstSet D.secondSet x.1 y.1).Finite ∧
      ∃ ε : Set C(Metric.closedBall (0 : ℂ) 1, D.M) → ℤ,
        (∀ O ∈ rigidStrips D.J D.firstSet D.secondSet x.1 y.1, ε O = 1 ∨ ε O = -1) ∧
          ∀ (R : Type) [CommRing R] (a : R), D.differentialOver R o (Finsupp.single y a) x =
            a * (∑ᶠ O ∈ rigidStrips D.J D.firstSet D.secondSet x.1 y.1, ε O : ℤ) := by
  obtain ⟨ε, hε, h⟩ := exists_signedCount_eq_sum o x y
  exact ⟨FurtherNotions.KahlerFloer.finite_rigidStrips D x.2 y.2, ε, hε, fun R _ a => by
    rw [differentialOver_single_apply, h]⟩

/-- Over the integers it is the transpose of the signed differential of Heegaard Floer homology, for
the same strips. -/
theorem differentialOver_int_apply (x y : D.Generator) :
    D.differentialOver ℤ o (Finsupp.single y 1) x =
      o.signedDifferential D.J (fun _ _ _ => True) univ (Finsupp.single ⟨x, mem_univ x⟩ 1)
        ⟨y, mem_univ y⟩ := by
  classical
  have := finite_generator D
  have := Fintype.ofFinite ↥(univ : Set D.Generator)
  have h : ∀ n : ↥(univ : Set D.Generator) → ℤ,
      (∑ z, Finsupp.single z (n z)) ⟨y, mem_univ y⟩ = n ⟨y, mem_univ y⟩ := fun n => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [differentialOver_single_apply, CoherentOrientation.signedDifferential,
    Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, h, one_mul, Int.cast_id]

/-- The differential raises the degree by one. -/
theorem map_differentialOver_le (k : ℤ) :
    (Finsupp.supported R R {x | D.HasDegree x k}).map (D.differentialOver R o) ≤
      Finsupp.supported R R {x | D.HasDegree x (k + 1)} :=
  FurtherNotions.KahlerFloer.map_differentialOver_le o R k

/-- Modulo two the signs disappear. -/
theorem differentialOver_zmod_two : D.differentialOver (ZMod 2) o = D.differential :=
  FurtherNotions.KahlerFloer.differentialOver_zmod_two o

/-- Over the field with two elements the cohomology is that without signs. -/
theorem cohomologyOver_zmod_two (k : ℤ) :
    Nonempty (D.cohomologyOver (ZMod 2) o k ≃ₗ[ZMod 2] D.cohomology k) :=
  nonempty_cohomologyOver_zmod_two o k

/-- **The index of a strip is the difference of the degrees of its ends**, so that indices add up
along consecutive strips. -/
theorem index_eq_sub {x y : D.Generator} {i j : ℤ} (hi : D.HasDegree x i) (hj : D.HasDegree y j)
    {φ : WhitneyClass D.firstSet D.secondSet (x : D.M) y} {u : C(Metric.closedBall (0 : ℂ) 1, D.M)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) D.J D.firstSet D.secondSet (x : D.M) y φ) {n : ℕ}
    (h : IsCutOutWithIndex D.J φ u n) : (n : ℤ) = i - j := by
  obtain ⟨deg, hdeg, hind⟩ := exists_degree D
  rw [← (hdeg x i).1 hi, ← (hdeg y j).1 hj]
  exact (hind x x.2 y y.2 φ u hu).2 n h

open FloerDataSanity in
/-- **Integers added to the gradings shift the cohomology.** -/
theorem cohomologyOver_shifted (a b : ℤ) : ∃ o' : CoherentOrientation {(shifted D a b).J}
    (shifted D a b).firstSet (shifted D a b).secondSet, ∀ k,
      Nonempty ((shifted D a b).cohomologyOver R o' (k - a + b) ≃ₗ[R] D.cohomologyOver R o k) := by
  have hs : ∀ i j, j = i - a + b →
      {x : D.Generator | (shifted D a b).HasDegree x j} = {x | D.HasDegree x i} := fun i j h =>
    Set.ext fun x => h ▸ hasDegree_shifted D a b i x
  exact ⟨o, fun k => gradedCohomology_congr (D.differentialOver R o)
    (congrArg (Finsupp.supported R R) (hs k _ rfl))
    (congrArg (Finsupp.supported R R) (hs (k - 1) (k - a + b - 1) (by ring)))⟩

/-- Over a noetherian ring the cohomology is finitely generated. -/
theorem finite_cohomologyOver [IsNoetherianRing R] (k : ℤ) :
    Module.Finite R (D.cohomologyOver R o k) :=
  FurtherNotions.KahlerFloer.finite_cohomologyOver o R k

/-- **Flat base change**: the cohomology over the rational numbers, say, is that over the integers
tensored with them. -/
theorem cohomologyOver_baseChange (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (k : ℤ) :
    Nonempty (S ⊗[R] D.cohomologyOver R o k ≃ₗ[S] D.cohomologyOver S o k) :=
  nonempty_cohomologyOver_baseChange o R S k

/-- Signs of the generators change a system of orientations into another one. -/
theorem exists_orientation_of_signs (f : D.Generator → ℤˣ) :
    ∃ o' : CoherentOrientation {D.J} D.firstSet D.secondSet, ∀ x y : D.Generator,
      o'.signedCount D.J x y (fun _ => True) =
        ((f x * f y : ℤˣ) : ℤ) * o.signedCount D.J x y fun _ => True :=
  have h : DiffersAtGenerators o (changeAtGenerators o f) f := fun _ _ _ _ _ _ _ _ _ => rfl
  ⟨changeAtGenerators o f, fun x y => h.signedCount_eq D.J x y _⟩

/-- **Submanifolds without common points have exactly one system of orientations**: there are no
strips between them. -/
theorem nonempty_unique_orientation (h : IsEmpty D.Generator) :
    Nonempty (Unique (CoherentOrientation {D.J} D.firstSet D.secondSet)) := by
  refine ⟨⟨⟨⟨h.elim, h.elim, h.elim, h.elim, h.elim, h.elim, h.elim⟩⟩, fun o => ?_⟩⟩
  cases o
  exact (CoherentOrientation.mk.injEq ..).mpr (funext h.elim)

/-- Changing the orientations of the generators multiplies the coefficients of the differential by
their signs. -/
theorem differentialOver_changeAtGenerators (f : D.Generator → ℤˣ) (x y : D.Generator) (a : R) :
    D.differentialOver R (changeAtGenerators o f) (Finsupp.single y a) x =
      ((f x * f y : ℤˣ) : ℤ) * D.differentialOver R o (Finsupp.single y a) x := by
  have h : DiffersAtGenerators o (changeAtGenerators o f) f := fun _ _ _ _ _ _ _ _ _ => rfl
  rw [differentialOver_single_apply, differentialOver_single_apply, h.signedCount_eq, Int.cast_mul,
    mul_left_comm]

/-- So it does not change the cohomology. -/
theorem cohomologyOver_changeAtGenerators (f : D.Generator → ℤˣ) (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] D.cohomologyOver R (changeAtGenerators o f) k) := by
  have h : DiffersAtGenerators o (changeAtGenerators o f) f := fun _ _ _ _ _ _ _ _ _ => rfl
  obtain ⟨deg, hdeg, -⟩ := exists_degree D
  have hs : (fun i => {x : D.Generator | deg x.1 = i}) = fun i => {x | D.HasDegree x i} :=
    funext fun i => Set.ext fun x => (hdeg x i).symm
  have key := (SeidelSmith.nonempty_signedCohomology_equiv (J := D.J) h R deg k).1
  change Nonempty (gradedCohomology (D.differentialOver R o) (fun i => Finsupp.supported R R
    ((fun i => {x : D.Generator | deg x.1 = i}) i)) k ≃ₗ[R] gradedCohomology
      (D.differentialOver R (changeAtGenerators o f)) (fun i => Finsupp.supported R R
    ((fun i => {x : D.Generator | deg x.1 = i}) i)) k) at key
  rwa [hs] at key

/-- In a degree that no generator has the cohomology is zero. -/
theorem subsingleton_cohomologyOver_of_no_degree (k : ℤ) (h : ∀ x, ¬ D.HasDegree x k) :
    Subsingleton (D.cohomologyOver R o k) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun ⟨v, hv, _⟩ _ => ?_)
  obtain rfl : v = 0 := Finsupp.ext fun x => by
    by_contra hx
    exact h x ((Finsupp.mem_supported _ v).1 hv (Finsupp.mem_support_iff.2 hx))
  exact Submodule.zero_mem _

variable {D R o}

/-- If the differential is zero, the cohomology in a degree is free on the generators of that
degree. -/
theorem cohomologyOver_of_differentialOver_eq_zero (h : D.differentialOver R o = 0) (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] ({x // D.HasDegree x k} →₀ R)) := by
  have h1 : ∀ f : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R), f = 0 →
      Nonempty (gradedCohomology f (fun i => Finsupp.supported R R {x | D.HasDegree x i}) k ≃ₗ[R]
        Finsupp.supported R R {x | D.HasDegree x k}) := by
    rintro _ rfl
    exact ⟨(Submodule.quotEquivOfEqBot _ (by simp)).trans (LinearEquiv.ofEq _ _ (by simp))⟩
  exact (h1 _ h).map fun e => e.trans (Finsupp.supportedEquivFinsupp _)

end General

/-! ### The difference of two systems of orientations -/

section Difference

open HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricTransport
open FarFloer.Sutured SeidelSmith
open FloerAnalysis (juxtapose classEquiv_juxtapose)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  {D : FloerData Y η L₀ θ₀ L₁ θ₁}

/-- **Two systems of orientations differ by a sign of each class of strips**, which multiplies when
classes are juxtaposed. -/
theorem exists_difference (o o' : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    ∃ δ : ∀ ⦃x y : D.Generator⦄, WhitneyClass D.firstSet D.secondSet (x : D.M) y → ℤˣ,
      (∀ ⦃x y : D.Generator⦄ (φ : WhitneyClass D.firstSet D.secondSet (x : D.M) y)
        (r : StripRep d D.M) (b : StripBorder d), r.IsOver φ →
        b.IsFraming (r.operator D.J) (stripSections d) (stripTargets d) (stripForms d) →
          o'.sign φ D.J r b = δ φ * o.sign φ D.J r b) ∧
      ∀ ⦃x y z : D.Generator⦄ (φ : WhitneyClass D.firstSet D.secondSet (x : D.M) y)
        (φ' : WhitneyClass D.firstSet D.secondSet (y : D.M) z),
        δ (juxtapose φ φ') = δ φ * δ φ' :=
  exists_differenceClass o o'

/-- Over every class of strips there is an operator with a framing. -/
theorem exists_framing {x y : D.Generator}
    (φ : WhitneyClass D.firstSet D.secondSet (x : D.M) y) :
    ∃ (r : StripRep d D.M) (b : StripBorder d), r.IsOver φ ∧
      b.IsFraming (r.operator D.J) (stripSections d) (stripTargets d) (stripForms d) := by
  have := D.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨N, _, _, _, e, J, K, θ, hκ, -, hJ, hJD, hη, h₀, h₁⟩ := exists_complexModel D
  have : T2Space N := hκ.1.isEmbedding.t2Space
  have hI : Intertwines e (transport e.symm D.J) D.J := (intertwines_transport e.symm _).symm
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, transport e.symm D.J s = J s := fun s hs => funext fun z =>
    ContinuousLinearMap.ext fun v => mfderiv_injective e z <|
      (hI s z v).trans (hJD s hs z trivial v)
  have hT : IsTamedPath (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) (transport e.symm D.J) := by
    obtain ⟨h1, h2⟩ := hJ.isTamedPath_preimage hκ h₀ h₁
    refine ⟨isAlmostComplexPath_congr (fun s hs => (hK s hs).symm) h1, fun x => ?_⟩
    obtain ⟨β, hβ, hpos, h3⟩ := h2 x
    refine ⟨β, hβ, fun s hs v hv => ?_, h3⟩
    rw [FloerAnalysis.GLUB.flatPath, hK s hs]
    exact hpos s hs v hv
  have h := isStraightPair_preimage (ι := D.ι ∘ e) hκ h₀.2.1 h₁.2.1 h₀.1 h₁.1 D.isRegularPath.2.1
  have hα := image_preimage_eq D.firstSet e.surjective
  have hβ := image_preimage_eq D.secondSet e.surjective
  obtain ⟨x, rfl⟩ := (intersectionImage hα hβ).surjective x
  obtain ⟨y, rfl⟩ := (intersectionImage hα hβ).surjective y
  obtain ⟨φ, rfl⟩ := (classImage hα hβ rfl rfl).surjective φ
  obtain ⟨r, R, -, hr, -⟩ := h.exists_isOver_still
    (D.isCompact_fst.isClosed.preimage hκ.1.isEmbedding.continuous)
    ((exists_isGradedLagrangian D).1.isClosed.preimage hκ.1.isEmbedding.continuous) hT x.2 y.2 φ
  obtain ⟨b, hb⟩ := h.exists_framing (isAlmostComplexPath_complexStructurePath hκ) hT hr
  exact ⟨pushRep e r, b, isOver_pushRep hα hβ rfl rfl hr, (operator_pushRep hI r).symm ▸ hb⟩

/-- **Periodic classes:** two systems of orientations differ only by signs of the generators exactly
if they agree on the strips from a generator to itself. -/
theorem exists_differsAtGenerators_iff
    (o o' : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    (∃ f, DiffersAtGenerators o o' f) ↔ ∀ (x : D.Generator)
      (φ : WhitneyClass D.firstSet D.secondSet (x : D.M) x), HasSignRatio o o' φ 1 := by
  refine ⟨fun ⟨f, hf⟩ x φ J r hJ hr b hb => ?_, fun h => ?_⟩
  · rw [hf φ J r b hJ hr hb, Int.units_mul_self]
  obtain ⟨δ, hδ, hm⟩ := exists_difference o o'
  let Cls (x y : D.Generator) : Type := WhitneyClass D.firstSet D.secondSet (x : D.M) y
  have hloop : ∀ x (φ : Cls x x), δ φ = 1 := fun x φ => by
    obtain ⟨r, b, hr, hb⟩ := exists_framing φ
    have hne : o.sign φ D.J r b ≠ 0 := by
      rcases o.sign_eq_one_or φ D.J r b rfl hr hb with h | h <;> simp [h]
    exact Units.ext (mul_right_cancel₀ hne ((hδ φ r b hr hb).symm.trans (h x φ D.J r rfl hr b hb)))
  have hinv : ∀ x y, Cls x y → Cls y x := fun x y φ =>
    (WhitneyPath.classEquiv y.2 x.2).symm (WhitneyPath.classEquiv x.2 y.2 φ).symm
  have hends : ∀ x y (φ φ' : Cls x y), δ φ = δ φ' := fun x y φ φ' => by
    have h1 := hloop x (juxtapose φ (hinv x y φ))
    have h2 := hloop x (juxtapose φ' (hinv x y φ))
    rw [hm] at h1 h2
    exact mul_right_cancel (h1.trans h2.symm)
  let s : Setoid D.Generator := ⟨fun x y => Nonempty (Cls x y), fun x =>
    ⟨(WhitneyPath.classEquiv x.2 x.2).symm (.refl _)⟩, fun ⟨φ⟩ => ⟨hinv _ _ φ⟩,
    fun ⟨φ⟩ ⟨ψ⟩ => ⟨juxtapose φ ψ⟩⟩
  let a : D.Generator → D.Generator := fun x => (Quotient.mk s x).out
  classical
  let g : D.Generator → D.Generator → ℤˣ := fun a x =>
    if h : Nonempty (Cls a x) then δ h.some else 1
  have hg : ∀ {a x} (φ : Cls a x), g a x = δ φ := fun φ => (dif_pos ⟨φ⟩).trans (hends _ _ _ _)
  refine ⟨fun x => g (a x) x, fun x y φ J r b hJ hr hb => ?_⟩
  obtain rfl := hJ
  obtain ⟨ψ⟩ : Nonempty (Cls (a x) x) := Quotient.mk_out x
  have hxy : a y = a x :=
    congrArg Quotient.out (Quotient.sound (s := s) (show Nonempty (Cls x y) from ⟨φ⟩)).symm
  change _ = ((g (a x) x * g (a y) y : ℤˣ) : ℤ) * _
  rw [hδ φ r b hr hb, hxy, hg ψ, hg (juxtapose ψ φ), hm, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **Two circles that go once round a cylinder** and meet in two points have two systems of
orientations up to signs of the generators. -/
theorem exists_orientations_cylinder : ∃ o o' : CoherentOrientation {Cylinder.data.J}
      Cylinder.data.firstSet Cylinder.data.secondSet, (¬ ∃ f, DiffersAtGenerators o o' f) ∧
    ∀ p, (∃ f, DiffersAtGenerators o p f) ∨ ∃ f, DiffersAtGenerators o' p f :=
  Cylinder.exists_orientationSystems

end Difference

/-! ### Products of two-spheres -/

/-- The Euler characteristic of the cohomology of a square-zero endomorphism that raises the degree
by one is that of the pieces. -/
theorem finsum_finrank_gradedCohomology {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (f : V →ₗ[F] V) (hf : f ∘ₗ f = 0) (C : ℤ → Submodule F V)
    (hC : ∀ k, (C k).map f ≤ C (k + 1)) (hfin : {k | C k ≠ ⊥}.Finite) :
    ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Module.finrank F (gradedCohomology f C k) : ℤ) =
      ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Module.finrank F (C k) : ℤ) := by
  have h := EulerPoincare.finsum_negOnePow_finrank_subquotient f (fun k (_ : Unit) => C k)
    (fun _ _ x _ => LinearMap.congr_fun hf x)
    (fun k _ x hx => hC k (Submodule.mem_map_of_mem hx))
    ((hfin.prod finite_univ).subset fun p hp =>
      ⟨fun h => hp (by simp [h]), mem_univ _⟩) fun _ => (1 : ℤ)
  have key : ∀ A B S : Submodule F V, A = B →
      Module.finrank F (A ⧸ S.comap A.subtype) = Module.finrank F (B ⧸ S.comap B.subtype) := by
    rintro A _ S rfl
    rfl
  have hH : ∀ k, Module.finrank F (gradedCohomology f C k) = Module.finrank F
      (EulerPoincare.cycles f (C k) ⧸ EulerPoincare.boundaries f (C k) (C (k - 1))) := fun k =>
    key _ _ _ (inf_comm _ _)
  simp only [smul_eq_mul, mul_one] at h
  rw [← finsum_comp_equiv (Equiv.prodUnique ℤ Unit), ← finsum_comp_equiv (Equiv.prodUnique ℤ Unit)]
  exact (finsum_congr fun p => by rw [hH]; rfl).trans h

section Spheres

open SymplecticKhovanov (IsSpherePower)
open FurtherTheory.SymplecticKhovanov (simplyConnected_of_isSpherePower)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
  {Y : Set E} {η : E → E [⋀^Fin (2 * n)]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  {D : FloerData Y η L₀ θ₀ L₁ θ₁} (h₀ : IsSpherePower n L₀) (h₁ : IsSpherePower n L₁)
include h₀ h₁

/-- **Any two systems of orientations** for products of two-spheres **differ by signs of the
generators**. -/
theorem exists_signs_spheres (o o' : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    ∃ f : D.Generator → ℤˣ, ∀ x y : D.Generator, o'.signedCount D.J x y (fun _ => True) =
      ((f x * f y : ℤˣ) : ℤ) * o.signedCount D.J x y fun _ => True :=
  have := (simplyConnected_of_isSpherePower h₀).1
  have := (simplyConnected_of_isSpherePower h₁).1
  FurtherNotions.KahlerFloer.exists_signs o o'

/-- **Products of two-spheres**, the source's submanifolds, have coherent orientations, and **the
cohomology does not depend on them**. -/
theorem cohomologyOver_spheres : Nonempty (CoherentOrientation {D.J} D.firstSet D.secondSet) ∧
    ∀ (R : Type) [CommRing R] (o o' : CoherentOrientation {D.J} D.firstSet D.secondSet) (k : ℤ),
      Nonempty (D.cohomologyOver R o k ≃ₗ[R] D.cohomologyOver R o' k) :=
  have := (simplyConnected_of_isSpherePower h₀).1
  have := (simplyConnected_of_isSpherePower h₁).1
  ⟨nonempty_orientations D (SeidelSmith.isStablyFramed_of_isSpherePower h₀)
    (SeidelSmith.isStablyFramed_of_isSpherePower h₁),
    fun R _ o o' k => nonempty_cohomologyOver_equiv o o' R k⟩

variable (R : Type) [CommRing R] (o : CoherentOrientation {D.J} D.firstSet D.secondSet)

/-- **The square of the differential is zero** for all of them, over every ring. -/
theorem differentialOver_comp_self : D.differentialOver R o ∘ₗ D.differentialOver R o = 0 :=
  have := (simplyConnected_of_isSpherePower h₀).1
  have := (simplyConnected_of_isSpherePower h₁).1
  FurtherNotions.KahlerFloer.differentialOver_comp_self
    (SeidelSmith.isStablyFramed_of_isSpherePower h₀)
    (SeidelSmith.isStablyFramed_of_isSpherePower h₁) o R

/-- **The Euler characteristic**, over every field, is the number of the points in which the
submanifolds meet, each counted with the sign of its degree. -/
theorem finsum_finrank_cohomologyOver (F : Type) [Field F]
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Module.finrank F (D.cohomologyOver F o k) : ℤ) =
      ∑ᶠ k : ℤ, (k.negOnePow : ℤ) * (Nat.card {x // D.HasDegree x k} : ℤ) := by
  have := finite_generator D
  have hC : ∀ k, Nat.card {x // D.HasDegree x k} =
      Module.finrank F (Finsupp.supported F F {x | D.HasDegree x k}) := fun k => by
    have := Fintype.ofFinite {x | D.HasDegree x k}
    rw [(Finsupp.supportedEquivFinsupp {x | D.HasDegree x k}).finrank_eq,
      Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
    rfl
  simp only [hC]
  refine finsum_finrank_gradedCohomology _ (differentialOver_comp_self h₀ h₁ F o) _
    (map_differentialOver_le D F o)
    ((finite_range fun x => (existsUnique_hasDegree D x).choose).subset fun k hk => ?_)
  obtain ⟨x, hx⟩ : {x | D.HasDegree x k}.Nonempty := by
    by_contra h
    exact hk (by rw [not_nonempty_iff_eq_empty.1 h, Finsupp.supported_empty])
  exact ⟨x, ((existsUnique_hasDegree D x).choose_spec.2 k hx).symm⟩

/-- **Universal coefficients**: the cohomology modulo `m` consists of that over the integers modulo
`m` and of the elements of the next degree that `m` kills. -/
theorem cohomologyOver_universalCoefficients {m : ℕ} (hm : m ≠ 0) (k : ℤ) :
    ∃ (ρ : D.cohomologyOver ℤ o k →+ D.cohomologyOver (ZMod m) o k)
      (β : D.cohomologyOver (ZMod m) o k →+ D.cohomologyOver ℤ o (k + 1)),
      Function.Exact (fun x : D.cohomologyOver ℤ o k => (m : ℤ) • x) ρ ∧ Function.Exact ρ β ∧
        Function.Exact β fun x : D.cohomologyOver ℤ o (k + 1) => (m : ℤ) • x :=
  exists_exact_cohomologyOver o (by simpa using hm) ZMod.intCast_surjective
    (ZMod.ker_intCastRingHom m) (differentialOver_comp_self h₀ h₁ ℤ o) k

end Spheres

/-! ### Two circles that meet in two points -/

section Circles

open FurtherNotions.KahlerFloer.Lens

variable (R : Type) [CommRing R] (o : CoherentOrientation {data.J} data.firstSet data.secondSet)

/-- The corner of degree zero goes to a multiple of the one of degree one, from which the one rigid
strip leads to it. -/
theorem differentialOver_single_topCorner (a : R) :
    data.differentialOver R o (Finsupp.single topCorner a) = Finsupp.single bottomCorner
      (a * (o.signedCount data.J bottomCorner topCorner fun _ => True : ℤ)) := by
  refine Finsupp.ext fun x => ?_
  rw [differentialOver_single_apply]
  obtain rfl | rfl := eq_corner x
  · rw [Finsupp.single_eq_same]
  · rw [signedCount_eq_zero o fun h => bottomCorner_ne_topCorner h.1.symm, Int.cast_zero, mul_zero,
      Finsupp.single_eq_of_ne bottomCorner_ne_topCorner.symm]

/-- **The multiple is a sign.** -/
theorem differentialOver_topCorner : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ a : R,
    data.differentialOver R o (Finsupp.single topCorner a) =
      Finsupp.single bottomCorner (a * ε) :=
  ⟨_, signedCount_bottomCorner_topCorner o, differentialOver_single_topCorner R o⟩

/-- **The circles have orientations, and both signs occur.** -/
theorem exists_differentialOver_topCorner (ε : ℤˣ) :
    ∃ o : CoherentOrientation {data.J} data.firstSet data.secondSet, ∀ (R : Type) [CommRing R]
      (a : R), data.differentialOver R o (Finsupp.single topCorner a) =
        Finsupp.single bottomCorner (a * (ε : ℤ)) := by
  classical
  obtain ⟨o⟩ := nonempty_coherentOrientation
  obtain ⟨s, hs⟩ := Int.isUnit_iff.2 (signedCount_bottomCorner_topCorner o)
  let f : data.Generator → ℤˣ := fun z => if z = topCorner then ε * s else 1
  have h : DiffersAtGenerators o (changeAtGenerators o f) f := fun _ _ _ _ _ _ _ _ _ => rfl
  refine ⟨changeAtGenerators o f, fun R _ a => ?_⟩
  rw [differentialOver_single_topCorner, h.signedCount_eq, ← hs, ← Units.val_mul]
  simp [f, bottomCorner_ne_topCorner, mul_assoc]

/-- The other corner is closed. -/
theorem differentialOver_bottomCorner (a : R) :
    data.differentialOver R o (Finsupp.single bottomCorner a) = 0 := by
  refine Finsupp.ext fun x => ?_
  rw [differentialOver_single_apply, signedCount_eq_zero o fun h => bottomCorner_ne_topCorner h.2,
    Int.cast_zero, mul_zero, Finsupp.zero_apply]

/-- **The cohomology of the two circles vanishes** in every degree, over every ring: the sign is a
unit. -/
theorem subsingleton_cohomologyOver_circles (k : ℤ) :
    Subsingleton (data.cohomologyOver R o k) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun ⟨v, hv, hker⟩ _ => ?_)
  obtain ⟨ε, hε, hd⟩ := differentialOver_topCorner R o
  have hu : (ε : R) * (ε : R) = 1 := by rcases hε with rfl | rfl <;> simp
  have hv2 : v = Finsupp.single bottomCorner (v bottomCorner) +
      Finsupp.single topCorner (v topCorner) := Finsupp.ext fun x => by
    rcases eq_corner x with rfl | rfl <;>
      simp [bottomCorner_ne_topCorner, bottomCorner_ne_topCorner.symm]
  have htop : v topCorner = 0 := by
    have h : data.differentialOver R o v = 0 := hker
    rw [hv2, map_add, differentialOver_bottomCorner, hd, zero_add] at h
    have h' : v topCorner * (ε : R) = 0 := by simpa using DFunLike.congr_fun h bottomCorner
    simpa [mul_assoc, hu] using congrArg (· * (ε : R)) h'
  refine Submodule.mem_comap.2 (Submodule.mem_map.2 ?_)
  by_cases hk : k = 1
  · refine ⟨Finsupp.single topCorner (v bottomCorner * ε), Finsupp.single_mem_supported _ _
      ((hasDegree_topCorner _).2 (by omega)), ?_⟩
    show data.differentialOver R o _ = v
    rw [hd, mul_assoc, hu, mul_one]
    conv_rhs => rw [hv2, htop, Finsupp.single_zero, add_zero]
  · refine ⟨0, zero_mem _, ?_⟩
    have hm : v bottomCorner = 0 := by
      by_contra h
      exact hk ((hasDegree_bottomCorner k).1
        ((Finsupp.mem_supported _ v).1 hv (Finsupp.mem_support_iff.2 h)))
    show data.differentialOver R o 0 = v
    rw [map_zero, hv2, htop, hm]
    simp

end Circles

/-! ### The two-sphere -/

open FurtherTheory.SymplecticKhovanov FurtherNotions.AbouzaidSmith.Sphere SymplecticKhovanov in
/-- **The cohomology of a two-sphere with itself is that of the sphere**: there are orientations,
and for all of them it is free of rank one in the degrees zero and two, over every ring. -/
theorem exists_floerData_sphere : ∃ (θ₀ : ℝ)
    (D : FloerData sphereFibre (fibreVolume 1) roundSphere (fun _ => θ₀) roundSphere fun _ => θ₀),
    Nonempty (CoherentOrientation {D.J} D.firstSet D.secondSet) ∧
      ∀ (R : Type) [CommRing R] (o : CoherentOrientation {D.J} D.firstSet D.secondSet),
        Nonempty (D.cohomologyOver R o 0 ≃ₗ[R] R) ∧ Nonempty (D.cohomologyOver R o 2 ≃ₗ[R] R) ∧
          ∀ k, k ≠ 0 → k ≠ 2 → Subsingleton (D.cohomologyOver R o k) := by
  obtain ⟨θ₀, D, -, -, hb, hdeg, -⟩ := exists_floerData_roundSphere
  have hS := isSpherePower_of_isNested isNestedMatchingLagrangian_roundSphere
  refine ⟨θ₀, D, (cohomologyOver_spheres hS hS).1, fun R _ o => ?_⟩
  have hpole : ∀ z : D.Generator, D.ι z = pole 1 ∨ D.ι z = pole (-1) := fun z => hb.mapsTo z.2
  have hd : ∀ (z : D.Generator) k, D.HasDegree z k → k = 0 ∨ k = 2 := fun z k h => by
    rw [hdeg] at h
    obtain e | e := hpole z <;> rw [e] at h
    · exact .inl (h.symm.trans poleDegree_one)
    · exact .inr (h.symm.trans poleDegree_neg_one)
  have hne : pole 1 ≠ pole (-1) := fun h => by
    simpa [poleDegree_one, poleDegree_neg_one] using congrArg poleDegree h
  have h0 : D.differentialOver R o = 0 := by
    refine Finsupp.lhom_ext fun y a => Finsupp.ext fun x => ?_
    rw [differentialOver_single_apply, LinearMap.zero_apply, Finsupp.zero_apply]
    by_contra h
    obtain ⟨k, hk, -⟩ := existsUnique_hasDegree D y
    have h1 := hasDegree_add_one_of_signedCount_ne_zero hk (x := x) (o := o) fun h' => by
      simp [h'] at h
    have := hd _ _ hk
    have := hd _ _ h1
    omega
  have key : ∀ (k : ℤ) (p : Slice 1), p ∈ ({pole 1, pole (-1)} : Set (Slice 1)) →
      (∀ z : D.Generator, D.HasDegree z k ↔ D.ι z = p) →
        Nonempty (D.cohomologyOver R o k ≃ₗ[R] R) := fun k p hp h => by
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hp
    have : Unique {z // D.HasDegree z k} :=
      { default := ⟨⟨x, hx⟩, (h _).2 rfl⟩
        uniq := fun z => Subtype.ext (Subtype.ext (hb.injOn z.1.2 hx ((h _).1 z.2))) }
    exact (cohomologyOver_of_differentialOver_eq_zero h0 k).map fun e =>
      e.trans (Finsupp.uniqueLinearEquiv R R default)
  refine ⟨key 0 _ (.inl rfl) fun z => ?_, key 2 _ (.inr rfl) fun z => ?_, fun k h0' h2 => ?_⟩
  · rw [hdeg]
    obtain e | e := hpole z <;> rw [e]
    · simp [poleDegree_one]
    · simp [poleDegree_neg_one, hne.symm]
  · rw [hdeg]
    obtain e | e := hpole z <;> rw [e]
    · simp [poleDegree_one, hne]
    · simp [poleDegree_neg_one]
  · exact subsingleton_cohomologyOver_of_no_degree D R o k fun z hz => (hd z k hz).elim h0' h2

/-! ### Dimension zero -/

/-- In dimension zero there is no differential. -/
theorem differentialOver_dimensionZero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Set E} {η : E → E [⋀^Fin 0]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
    (D : FloerData Y η L₀ θ₀ L₁ θ₁) (R : Type) [CommRing R]
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) : D.differentialOver R o = 0 :=
  Finsupp.lhom_ext fun y a => Finsupp.ext fun x => by
    rw [differentialOver_single_apply, PointOrientation.signedCount_zeroDim rfl o, Int.cast_zero,
      mul_zero, LinearMap.zero_apply, Finsupp.zero_apply]

open Models in
/-- **A point with the gradings zero and one**: it has orientations, and the cohomology is the ring
in degree one and zero in the others. -/
theorem cohomologyOver_point :
    Nonempty (CoherentOrientation {unitPointData.J} unitPointData.firstSet
      unitPointData.secondSet) ∧
    ∀ (R : Type) [CommRing R] (o : CoherentOrientation {unitPointData.J} unitPointData.firstSet
      unitPointData.secondSet), Nonempty (unitPointData.cohomologyOver R o 1 ≃ₗ[R] R) ∧
        ∀ k, k ≠ 1 → Subsingleton (unitPointData.cohomologyOver R o k) := by
  refine ⟨PointOrientation.nonempty_coherentOrientation_zeroDim rfl _ _ _, fun R _ o => ⟨?_,
    fun k hk => subsingleton_cohomologyOver_of_no_degree _ R o k fun z hz =>
      hk ((hasDegree_unitPointData z k).1 hz)⟩⟩
  have : Unique {z // unitPointData.HasDegree z 1} :=
    { default := ⟨unitGenerator, (hasDegree_unitPointData _ _).2 rfl⟩
      uniq := fun z => Subtype.ext (Subtype.ext (Subsingleton.elim (α := Point) _ _)) }
  exact (cohomologyOver_of_differentialOver_eq_zero (differentialOver_dimensionZero _ R o) 1).map
    fun e => e.trans (Finsupp.uniqueLinearEquiv R R default)

end EmbeddedKahler.SignedFloerSanity
