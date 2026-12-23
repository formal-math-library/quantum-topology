import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.LineLoops
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.ReachedPoints
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.SplitPairLoops
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.SquareZeroSquares
import Canon.Lemmas.InfinityCat.KanNerveConstColimit

/-!
# The component of zero in the affine line is not infinitesimally cohesive

The points of the affine line that are homotopic to zero form a prestack over `ℚ`.  It is not
infinitesimally cohesive: its points over the square-zero extension of `ℚ` by `ℚ` are connected, but
the fibre product of its points over `ℚ` along those over `ℚ ⊕ ℚ[1]` has the loops at zero for its
components.

## Main results

* `ComplementaryLemmas.DeformationTheory.exists_subsingleton_loops_of_takesToPullback`
* `ComplementaryLemmas.DeformationTheory.exists_isWeakEquivalence_lineFibre`: the points of the line.
* `ComplementaryLemmas.DeformationTheory.not_isInfinitesimallyCohesive_reached_lineZero`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat Limits DerivedGeometry FurtherNotions
open CoherentNerve (vertexOf nerveToCoherent_objVertex)
open FurtherTheory.AnimatedEquivalence (animatedValue)

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {k : Type u} [CommRing k]

/-- Let `Y` have no loops over `B`, and let the points that are reached from `o` take a square-zero
extension of `B` by `I` to a pullback.  Then `Y` has a point without loops over `B ⊕ I[1]`. -/
theorem exists_subsingleton_loops_of_takesToPullback {Y : Prestack k} {o : Y.points _⦋0⦌}
    (ho : IsStronglyInitial (Y.proj.app _ o)) {B : (animatedAlgebras k) _⦋0⦌}
    (E : SquareZeroExtension B)
    (h : TakesToPullback (reached Y o) E.square)
    (hB : ∀ y : (pullback Y.proj (SSet.const (X := Δ[0]) B)) _⦋0⦌,
      Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y)) :
    ∃ y : (pullback Y.proj (SSet.const (X := Δ[0])
      ((animatedModules.trivialSquareZero k).app _ E.shiftedIdeal.1))) _⦋0⦌,
        Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y) := by
  have hγ : ∀ i : Fin 2, E.square.app _ (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm i) =
      (SSet.yonedaEquiv.symm ((animatedAlgebras k).δ 2 E.derivation)).app _
        (stdSimplex.obj₀Equiv.symm i) := fun i =>
    congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm i)) E.square_derivation
  have hζ : ∀ i : Fin 2, E.square.app _ (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm 1) =
      (evalAt _ (stdSimplex.obj₀Equiv.symm i)).app _ ((zeroSection k).app _ E.shiftedIdeal.1) :=
    fun i => (congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm i)) E.square_zeroSection).trans
      (evalAt_app_eq_homOfVertex_app _ _).symm
  have hv₁ : E.square.app _ (unitSquareVertex 1 0) = B := by
    refine (hγ 0).trans ((yonedaEquiv_symm_app_zero _).trans ?_)
    refine (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl E.derivation).trans ?_
    exact (congrArg _ E.derivation_comp).trans (SSet.δ_comp_σ_succ_apply 0 B)
  have hv₂ : E.square.app _ (unitSquareVertex 0 1) = B :=
    (hζ 0).trans ((congrArg (fun φ => φ.app _ E.shiftedIdeal.1) (zeroSection_source k)).trans
      ((vertex_mem_fibre_iff _ _ _).1 E.shiftedIdeal.2))
  have hv₃ : E.square.app _ (unitSquareVertex 1 1) =
      (animatedModules.trivialSquareZero k).app _ E.shiftedIdeal.1 :=
    (hζ 1).trans (congrArg (fun φ => φ.app _ E.shiftedIdeal.1) (zeroSection_target k))
  have hY := fun b => kanComplex_fibre_of_leftFibration Y.property b
  have hR := fun b => kanComplex_fibre_of_leftFibration (reached Y o).property b
  have hl := fun b => subsingleton_loops_iff_of_isFullInclusion
    (isFullInclusion_overFibreMap (isFullInclusion_reachedMap Y o) b)
  have hB' : ∀ b, b = B → ∀ y : (pullback (reached Y o).proj (SSet.const (X := Δ[0]) b)) _⦋0⦌,
      Subsingleton (HigherCat.hoVertex y ⟶ HigherCat.hoVertex y) := by
    rintro b rfl y
    exact (hl b y).1 (hB _)
  obtain ⟨⟨x⟩, hx⟩ := connected_reached ho (E.square.app _ (unitSquareVertex 0 0))
  obtain ⟨y, hy⟩ := exists_subsingleton_loops (reached Y o).property h x hx (hB' _ hv₁) (hB' _ hv₂)
  rw [← hv₃]
  exact ⟨_, (hl _ y).2 hy⟩

/-- The points of the affine line over an animated algebra are weakly its value at one variable. -/
theorem exists_isWeakEquivalence_lineFibre {A : (animatedAlgebras k) _⦋0⦌} {X : Spaces.{u}}
    (hX : CoherentNerve.vertexOf X = (animatedValue k ⟨1⟩).app _ A) :
    ∃ f : SSet.uliftFunctor.{u + 1, u}.obj X.obj ⟶
      pullback (affineLine k).proj (SSet.const (X := Δ[0]) A), HigherCat.IsWeakEquivalence f := by
  let T : Discrete PUnit.{u + 2} ⥤ Spaces.{u} := (Functor.const _).obj X
  have sq := (IsPullback.of_hasPullback (affineLine k).proj
    (SSet.const (X := Δ[0]) A)).paste_horiz (affineLine.isPullback k)
  rw [const_comp A (animatedValue k ⟨1⟩)] at sq
  have h := isWeakEquivalence_pointsMap T ⟨⟨⟩⟩ hX (by
    rw [Category.assoc, pointsMap_projection, ← Category.assoc, Monadicity.valueIncl_proj,
      const_comp, comp_const]
    exact congrArg SSet.const ((nerveToCoherent_objVertex _ _).trans hX))
  exact ⟨_, h.comp (HigherCat.isWeakEquivalence_of_isIso sq.isoPullback.inv)⟩

/-- The value at one variable of an animated algebra that comes from a functor to Kan complexes. -/
theorem vertexOf_eq_animatedValue {A : (animatedAlgebras k) _⦋0⦌}
    {F : PolynomialAlgebraCat k ⥤ PolynomialModuleCat k}
    {G : (PolynomialModuleCat k)ᵒᵖ ⥤ Spaces.{u}}
    (h : homOfVertex A.1 = opIndexMap F ≫ spacesOfFunctor G) :
    vertexOf (G.obj (op (F.obj ⟨1⟩))) = (animatedValue k ⟨1⟩).app _ A := by
  refine Eq.trans ?_ (evalAt_app_eq_homOfVertex_app A.1 (opVertex ⟨1⟩)).symm
  rw [h]
  exact (KanNerveConstColimit.eq_vertexOf
    ((opIndexMap F ≫ spacesOfFunctor G).app _ (opVertex ⟨1⟩))).symm

end

open DGExamples in
/-- **The component of zero in the affine line** over `ℚ` is not infinitesimally cohesive. -/
theorem not_isInfinitesimallyCohesive_reached_lineZero :
    ¬ IsInfinitesimallyCohesive (reached (affineLine ℚ) lineZero) := by
  intro h
  let i := fromGround closedOddDual
  let M := splitPairVertex i oddAugmentation
  have hM : Subsingleton ((animatedModules.components M).obj (op ⟨⟨0⟩, 1⟩)) :=
    subsingleton_components_splitPairVertex _ _ fun x hx hx₀ =>
      TrivSqZeroExt.ext hx₀ (mem_oddGrading_zero.1 hx)
  let I : (modulesOver ((animatedModules.toAlgebra ℚ).app _ M) : SSet.{1}) _⦋0⦌ :=
    ⟨M, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  obtain ⟨E, hE, -⟩ := exists_squareZeroExtension_zero I hM
  have ho : IsStronglyInitial ((affineLine ℚ).proj.app _ lineZero) := by
    rw [proj_linePoint]
    exact MainEquivalence.isStronglyInitial_pointVertex_ground ℚ
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_lineFibre (vertexOf_eq_animatedValue
    ((animatedModules.homOfVertex_toAlgebra ℚ M).trans
      (congrArg (_ ≫ ·) (homOfVertex_splitPairVertex _ _))))
  obtain ⟨g, hg⟩ := exists_isWeakEquivalence_lineFibre (vertexOf_eq_animatedValue
    ((animatedModules.homOfVertex_trivialSquareZero ℚ M).trans
      (congrArg (_ ≫ ·) (homOfVertex_splitPairVertex _ _))))
  have hL := fun a => kanComplex_fibre_of_leftFibration (affineLine ℚ).property a
  have hK := fun P : PolynomialModuleCat ℚ => (Ulift.kanComplex_iff.{1} _).2
    ((splitPairPoints i oddAugmentation).obj (op P)).property
  have key := exists_subsingleton_loops_of_takesToPullback ho E (h _ E)
    (subsingleton_loops_of_isWeakEquivalence hf (subsingleton_loops_splitPair _ _ rfl))
  rw [hE] at key
  obtain ⟨y, hy⟩ := key
  obtain ⟨x, hx⟩ := exists_subsingleton_loops_source hg hy
  let c : CommDGAlgCat.homogeneousCycles closedOddDual ((1 : ℕ) : ℤ) :=
    ⟨(DualNumber.eps : DualNumber ℚ), oddEps_mem, rfl⟩
  exact not_subsingleton_loops_splitPair (c := c) DualNumber.fst_eps (fun b hb => one_ne_zero
    ((congrArg TrivSqZeroExt.snd hb).symm : (1 : ℚ) = 0)) (0 : Fin 1) x hx

end ComplementaryLemmas.DeformationTheory

end
