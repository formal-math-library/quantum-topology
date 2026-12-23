import Canon.Lemmas.ComplementaryLemmas.MicroSupport.ClosedSubscheme
import Canon.Lemmas.ComplementaryLemmas.MicroSupport.Homeomorph
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Singular support of constructible complexes on affine space

## Main results

* `ComplementaryLemmas.AffineScheme.singSupp_constantComplex`
* `ComplementaryLemmas.AffineScheme.exists_forall_singSupp_subset`
* `ComplementaryLemmas.AffineScheme.singSupp_eq_empty_or_eq_zero`
* `ComplementaryLemmas.AffineScheme.singSupp_skyscraperComplex`
-/

universe w u

open CategoryTheory Limits MicrolocalSheaf DerivedCategory MvPolynomial
open AlgebraicGeometry (conormal EmbeddedSingularSupport)
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.AffineScheme

variable {e : Type u} [Field e]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} e) X)]
  {σ : Type u}

/-- A complex covector is determined by its real part. -/
theorem realCovector_injective [Fintype σ] : Function.Injective (realCovector (τ := σ)) := by
  classical
  refine fun ξ ξ' h => funext fun t => Complex.ext ?_ ?_
  · simpa [realCovector_apply, Pi.single_apply] using DFunLike.congr_fun h (Pi.single t 1)
  · simpa [realCovector_apply, Pi.single_apply] using DFunLike.congr_fun h (Pi.single t Complex.I)

/-- Every real covector is the real part of a complex one. -/
theorem realCovector_surjective [Fintype σ] : Function.Surjective (realCovector (τ := σ)) := by
  classical
  intro L
  refine ⟨fun t => ⟨L (Pi.single t 1), -L (Pi.single t Complex.I)⟩, ?_⟩
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext fun t z => ?_)
  have hz : (Pi.single t z : σ → ℂ) =
      z.re • (Pi.single t 1 : σ → ℂ) + z.im • (Pi.single t Complex.I : σ → ℂ) := by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    congr 1
    simp [Complex.re_add_im]
  have h := congrArg L hz
  rw [map_add, map_smul, map_smul] at h
  simp [realCovector_apply, Pi.single_apply, h, mul_comm]

/-- The given embedding is the inclusion. -/
theorem pointMap_X (I : Ideal (MvPolynomial σ ℂ)) (y : zeroLocus ℂ I) : pointMap I X y = y.1 :=
  funext fun i => eval_X i

/-- Every point of the affine space is a complex point. -/
theorem surjective_pointMap_bot :
    Function.Surjective (pointMap (⊥ : Ideal (MvPolynomial σ ℂ)) X) := fun v =>
  ⟨⟨v, fun p hp => by rw [(Submodule.mem_bot _).1 hp, map_zero]⟩, by ext i; simp [pointMap]⟩

/-- A constructible complex is bounded. -/
theorem hasBoundedStalks {I : Ideal (MvPolynomial σ ℂ)} (F : ConstructibleComplex.{w} I e) :
    HasBoundedStalks F.obj :=
  (hasBoundedStalks_iff F.obj).2 F.property.1

/-- The constant sheaf on `Y(ℂ)` with values in a finite vector space. -/
def constantComplex (I : Ideal (MvPolynomial σ ℂ)) (A : ModuleCat.{u} e) [Module.Finite e A] :
    ConstructibleComplex.{w} I e :=
  ⟨(singleFunctor _ 0).obj (constantSheafObj e (complexPoints I) A),
    isAnalyticConstructible_constantSheafObj (alg := zariskiLocallyClosed I)
      ⟨⊥, ⊤, (Set.eq_univ_of_forall fun y => by simp).symm⟩ A⟩

variable [Fintype σ] {F : ConstructibleComplex.{w} (⊥ : Ideal (MvPolynomial σ ℂ)) e}

/-- Where the cohomology is locally constant, the singular support has only zero covectors. -/
theorem eq_zero_of_mem_singSupp (S : EmbeddedSingularSupport F) {W : Set (σ → ℂ)} (hW : IsOpen W)
    (h : ∀ n, IsLocallyConstantOn (pointMap ⊥ X ⁻¹' W) ((homologyFunctor _ n).obj F.obj))
    {y : zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))} (hy : pointMap ⊥ X y ∈ W)
    {η : (σ → ℂ) ⧸ conormal ⊥ y.1} (hη : η ∈ S.singSupp y) : η = 0 := by
  obtain ⟨ξ, rfl⟩ := (conormal ⊥ y.1).mkQ_surjective η
  rw [mkQ_mem_singSupp_iff] at hη
  have hξ : realCovector ξ = 0 := eq_zero_of_mem_microSupport_pushforward _ surjective_pointMap_bot
    (hasBoundedStalks F) hW h hy hη
  obtain rfl : ξ = 0 := realCovector_injective (hξ.trans realCovector_zero.symm)
  exact map_zero _

/-- The zero covector at a point lies in the singular support when the point is in the support. -/
theorem zero_mem_singSupp_iff {I : Ideal (MvPolynomial σ ℂ)} {F : ConstructibleComplex.{w} I e}
    (S : EmbeddedSingularSupport F) (y : zeroLocus ℂ I) :
    0 ∈ S.singSupp y ↔ y ∈ closure {z : complexPoints I |
      ∃ n, ¬ IsZero ((moduleStalk e z).obj ((homologyFunctor _ n).obj F.obj))} := by
  rw [← map_zero (conormal I y.1).mkQ, mkQ_mem_singSupp_iff,
    realCovector_zero]
  exact zero_mem_microSupport_pushforward_iff (F := F.obj) _ y

/-- The points under the covectors in the singular support lie in the support. -/
theorem zero_mem_singSupp {I : Ideal (MvPolynomial σ ℂ)} {F : ConstructibleComplex.{w} I e}
    (S : EmbeddedSingularSupport F) {y : zeroLocus ℂ I} (hy : (S.singSupp y).Nonempty) :
    0 ∈ S.singSupp y := by
  obtain ⟨η, hη⟩ := hy
  obtain ⟨ξ, rfl⟩ := (conormal I y.1).mkQ_surjective η
  rw [mkQ_mem_singSupp_iff] at hη
  exact (zero_mem_singSupp_iff S y).2 (mem_closure_of_mem_microSupport_pushforward _ hη)

/-- The singular support of a constant sheaf on an affine space is the zero section. -/
theorem singSupp_constantComplex {A : ModuleCat.{u} e} [Module.Finite e A] [Nontrivial A]
    (S : EmbeddedSingularSupport (constantComplex.{w} (⊥ : Ideal (MvPolynomial σ ℂ)) A))
    (y : zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) : S.singSupp y = {0} := by
  exact Set.eq_singleton_iff_unique_mem.2 ⟨(zero_mem_singSupp_iff S y).2 (subset_closure ⟨0,
    not_isZero_stalk_constantSheafObj (X := complexPoints ⊥) A y⟩), fun η hη =>
      eq_zero_of_mem_singSupp S isOpen_univ
        (fun n => isLocallyConstantOn_homology_constantSheafObj _ A n) trivial hη⟩

omit [Fintype σ] in
/-- One of finitely many Zariski-locally closed subsets that cover an affine space contains the
complement of a hypersurface. -/
theorem exists_forall_eval_ne_zero_mem
    {P : Set (Set (complexPoints (⊥ : Ideal (MvPolynomial σ ℂ))))}
    (hP : P.Finite) (hPa : P ⊆ zariskiLocallyClosed ⊥) (hPu : ⋃₀ P = Set.univ) :
    ∃ T ∈ P, ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧
      ∀ y : zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ)), eval y.1 p ≠ 0 → y ∈ T := by
  classical
  choose! J K hJK using fun T (hT : T ∈ P) => hPa hT
  have ha (T) : ∃ a : MvPolynomial σ ℂ, a ≠ 0 ∧ (J T ≠ ⊥ → a ∈ J T) := by
    by_cases h : J T = ⊥
    · exact ⟨1, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨a, ha, ha0⟩ := (J T).ne_bot_iff.1 h
      exact ⟨a, ha0, fun _ => ha⟩
  choose a ha0 haJ using ha
  obtain ⟨v, hv⟩ : ∃ v, eval v (∏ T ∈ hP.toFinset, a T) ≠ 0 := by
    by_contra! h
    exact (Finset.prod_ne_zero_iff (s := hP.toFinset)).2 (fun T _ => ha0 T)
      (MvPolynomial.funext fun v => (h v).trans (map_zero _).symm)
  rw [map_prod, Finset.prod_ne_zero_iff] at hv
  have hv0 : v ∈ zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ)) := fun p hp => by
    rw [(Submodule.mem_bot _).1 hp, map_zero]
  obtain ⟨T, hT, hvT⟩ : (⟨v, hv0⟩ : zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) ∈ ⋃₀ P :=
    hPu ▸ Set.mem_univ _
  rw [hJK T hT] at hvT
  have hJT : J T = ⊥ := by
    by_contra h
    exact hv T (hP.mem_toFinset.2 hT) (hvT.1 _ (haJ T h))
  obtain ⟨p, hp, hpv⟩ : ∃ p ∈ K T, eval v p ≠ 0 := by
    by_contra! h
    exact hvT.2 h
  refine ⟨T, hT, p, fun h => hpv (h ▸ map_zero _), fun y hy => ?_⟩
  rw [hJK T hT, hJT]
  exact ⟨y.2, fun h => hy (h p hp)⟩

omit [Fintype σ] in
/-- On an affine space the cohomology of a constructible complex is locally constant off a
hypersurface. -/
theorem exists_forall_isLocallyConstantOn
    (F : ConstructibleComplex.{w} (⊥ : Ideal (MvPolynomial σ ℂ)) e) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ n : ℤ, IsLocallyConstantOn
      {y : complexPoints (⊥ : Ideal (MvPolynomial σ ℂ)) | eval y.1 p ≠ 0}
        ((homologyFunctor _ n).obj F.obj) := by
  obtain ⟨-, -, P, hP, hPa, -, hPu, hl⟩ := isAnalyticConstructible_iff.1 F.property
  obtain ⟨T, hT, p, hp, hpT⟩ := exists_forall_eval_ne_zero_mem hP hPa hPu
  exact ⟨p, hp, fun n => IsLocallyConstantOn.mono (hl n T hT) hpT⟩

/-- On an affine space the singular support of a constructible complex has only zero covectors off a
hypersurface. -/
theorem exists_forall_singSupp_subset (S : EmbeddedSingularSupport F) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ y : zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ)),
      eval y.1 p ≠ 0 → S.singSupp y ⊆ {0} := by
  obtain ⟨p, hp, h⟩ := exists_forall_isLocallyConstantOn F
  have hX (y : zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) :
      eval (pointMap ⊥ X y) p = eval y.1 p := by rw [pointMap_X]
  refine ⟨p, hp, fun y hy η hη => eq_zero_of_mem_singSupp S (W := {v | eval v p ≠ 0})
    (isOpen_ne.preimage (continuous_eval p)) (fun n => IsLocallyConstantOn.mono (h n)
      fun z hz => ?_) (y := y) ((hX y).trans_ne hy) hη⟩
  exact (hX z).symm.trans_ne hz

omit [Fintype σ] in
/-- The ideal of a point of `Y` contains that of `Y`. -/
theorem le_vanishingIdeal_singleton {I : Ideal (MvPolynomial σ ℂ)} (y : zeroLocus ℂ I) :
    I ≤ vanishingIdeal ℂ {y.1} := fun p hp => by
  rw [mem_vanishingIdeal_singleton_iff]
  exact y.2 p hp

/-- The cotangent space of a point is zero. -/
theorem conormal_vanishingIdeal_singleton (y : σ → ℂ) : conormal (vanishingIdeal ℂ {y}) y = ⊤ := by
  classical
  refine eq_top_iff.2 fun ξ _ => Submodule.subset_span ⟨∑ i, C (ξ i) * (X i - C (y i)), ?_, ?_⟩
  · simp
  · ext i
    simp [pderiv_X, Pi.single_apply, apply_ite]

/-- On an affine space a constructible complex whose singular support has only zero covectors is
zero, or its singular support is the zero section. -/
theorem singSupp_eq_empty_or_eq_zero (S : EmbeddedSingularSupport F)
    (h : ∀ y, S.singSupp y ⊆ {0}) : (∀ y, S.singSupp y = ∅) ∨ ∀ y, S.singSupp y = {0} := by
  by_contra! hc
  obtain ⟨⟨y, hy⟩, z, hz⟩ := hc
  have hb := HasBoundedStalks.derivedClosedPushforward (isAffineEmbedding_X (I :=
    (⊥ : Ideal (MvPolynomial σ ℂ)))).isClosedEmbedding (hasBoundedStalks F)
  have hl (n : ℤ) := isLocallyConstant_homology (I := 𝓘(ℝ, σ → ℂ)) ⟨hb, fun q hq => .inr ?_⟩ n
  · obtain ⟨x, -, n, hn⟩ := mem_closure_iff_nhds.1 ((zero_mem_singSupp_iff S y).1
      (zero_mem_singSupp S hy)) _ Filter.univ_mem
    refine hz (Set.Subset.antisymm (h z) (Set.singleton_subset_iff.2
      ((zero_mem_singSupp_iff S z).2 (subset_closure ⟨n, fun h0 => hn ?_⟩))))
    have : PreconnectedSpace (TopCat.of (σ → ℂ)) :=
      inferInstanceAs (PreconnectedSpace (σ → ℂ))
    obtain ⟨i⟩ := (hl n).nonempty_stalk_equiv (pointMap ⊥ X x) (pointMap ⊥ X z)
    exact h0.of_iso ((homologyPushforwardStalkIso _ F.obj n x).symm ≪≫ i.toModuleIso ≪≫
      homologyPushforwardStalkIso _ F.obj n z)
  · obtain ⟨x, hx⟩ := surjective_pointMap_bot q.proj
    obtain ⟨ξ, hξ⟩ := realCovector_surjective q.2
    have hq' : (⟨pointMap ⊥ X x, realCovector ξ⟩ :
        Manifold.CotangentBundle 𝓘(ℝ, σ → ℂ) (σ → ℂ)) = q := cotangent_ext hx hξ
    have h0 := h x ((mkQ_mem_singSupp_iff S x ξ).2 (hq' ▸ hq))
    obtain ⟨P, hP, rfl⟩ := exists_of_mem_conormal ((Submodule.Quotient.mk_eq_zero _).1 h0)
    rw [Set.mem_ofPred_eq, ← hq', (Submodule.mem_bot _).1 hP]
    simp only [map_zero]
    exact realCovector_zero

/-- The skyscraper sheaf with finite stalk `A` at a complex point of `Y`. -/
def skyscraperComplex {I : Ideal (MvPolynomial σ ℂ)} (y : zeroLocus ℂ I) (A : ModuleCat.{u} e)
    [Module.Finite e A] : ConstructibleComplex.{w} I e :=
  pushforward (le_vanishingIdeal_singleton y) (constantComplex _ A)

/-- The singular support of a skyscraper sheaf is the cotangent space at the point. -/
theorem singSupp_skyscraperComplex {I : Ideal (MvPolynomial σ ℂ)} {y : zeroLocus ℂ I}
    {A : ModuleCat.{u} e} [Module.Finite e A] [Nontrivial A]
    (S : EmbeddedSingularSupport (skyscraperComplex.{w} y A)) :
    S.singSupp y = Set.univ ∧ ∀ z ≠ y, S.singSupp z = ∅ := by
  have hy : y.1 ∈ zeroLocus ℂ (vanishingIdeal ℂ {y.1}) := fun p hp => by
    rwa [mem_vanishingIdeal_singleton_iff] at hp
  refine ⟨?_, fun z hz => singSupp_pushforward_eq_empty _ S fun hz' => hz (Subtype.ext ?_)⟩
  · let S' := singularSupport (constantComplex.{w} (vanishingIdeal ℂ {y.1}) A)
    rw [singSupp_pushforward _ S' S y hy]
    refine Set.eq_univ_of_forall fun η => ?_
    have : Subsingleton ((σ → ℂ) ⧸ conormal (vanishingIdeal ℂ {y.1}) y.1) :=
      Submodule.Quotient.subsingleton_iff.2 (conormal_vanishingIdeal_singleton y.1)
    rw [Set.mem_preimage, Subsingleton.elim (Submodule.factor _ η) 0]
    exact (zero_mem_singSupp_iff S' ⟨y.1, hy⟩).2
      (subset_closure ⟨0, not_isZero_stalk_constantSheafObj (X := complexPoints _) A _⟩)
  · ext i
    have := hz' (X i - C (y.1 i)) (by simp)
    simpa [sub_eq_zero] using this

end ComplementaryLemmas.AffineScheme
