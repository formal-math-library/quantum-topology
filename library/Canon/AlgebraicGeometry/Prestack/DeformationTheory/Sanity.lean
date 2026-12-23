import Canon.AlgebraicGeometry.Prestack.DeformationTheory
import Canon.DerivedGeometry.ArtinStack.Sanity
import Canon.DerivedGeometry.LocallyAlmostFiniteType.Sanity
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.AffineConvergence
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.LineComponent
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.ProCotangentSpaces
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.RestrictedModules
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.SquareZeroComponents
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.SuspendedModules
import Canon.Lemmas.DerivedGeometry.CotangentSpace.HomotopyInvariance
import Canon.Lemmas.DerivedGeometry.CotangentSpace.LineSelfIntersection
import Canon.Lemmas.DerivedGeometry.FunctorPrestackVertices
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FunctorPrestackLaft

/-!
# Tests for the deformation theory of prestacks
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet Simplicial

namespace ComplementaryLemmas.DeformationTheory

open DerivedGeometry InfinityCat FurtherNotions

variable {k : Type u} [CommRing k]

/-! ### Cotangent spaces at points with values in fields -/

/-- A larger bound is weaker. -/
theorem HasCotangentAmplitude.mono {Y : Prestack k} {m n : ℕ} (h : HasCotangentAmplitude Y m)
    (hmn : m ≤ n) : HasCotangentAmplitude Y n := fun K hK σ hσ =>
  let ⟨L, hL, h₀⟩ := h K hK σ hσ
  ⟨L, hL, fun i hi => h₀ i fun h => hi ⟨h.1, h.2.trans (by exact_mod_cast hmn)⟩⟩

/-- The cotangent spaces of the affine line lie in degree zero. -/
theorem hasCotangentAmplitude_affineLine : HasCotangentAmplitude (affineLine k) 0 :=
  fun K _ _ hσ => ⟨groundComplex K, MainEquivalence.isCotangentSpace_affineLine hσ, fun i hi =>
    HomologicalComplex.isZero_single_obj_homology _ 0 _ i fun h => hi (by simp [h])⟩

/-- **The derived loop space of the affine line**: its cotangent space at the constant loop lies in
degree `-1`, so it is not the point, and it is not smooth. -/
theorem not_hasCotangentAmplitude_loopSpace (hk : IsField k)
    (z : Prestack.point k ⟶ affineLine k) : ¬ HasCotangentAmplitude (loopSpace z) 0 := by
  intro h
  let K := CommAlgCat.of k k
  have hL := MainEquivalence.isCotangentSpace_affineLine_selfIntersection (K := K) z
  obtain ⟨L, hL', h₀⟩ := h K hk _ hL.1
  obtain ⟨e⟩ := MainEquivalence.nonempty_homotopyEquiv_of_isCotangentSpace hL hL'
  have : Nontrivial k := hk.nontrivial
  exact not_subsingleton k (ModuleCat.subsingleton_of_isZero (M := ModuleCat.of K K)
    ((h₀ 1 (by simp)).of_iso ((HomologicalComplex.singleObjHomologySelfIso _ _ _).symm ≪≫
      e.toHomologyIso 1)))

/-- The cotangent spaces of the derived loops of the affine line lie in degree `-1`. -/
theorem hasCotangentAmplitude_loopSpace (z : Prestack.point k ⟶ affineLine k) :
    HasCotangentAmplitude (loopSpace z) 1 :=
  fun K _ _ hσ => ⟨MainEquivalence.shiftedGroundComplex K, isCotangentSpace_lineLoops z hσ,
    fun i hi => HomologicalComplex.isZero_single_obj_homology _ 1 _ i fun h => hi (by simp [h])⟩

/-- A prestack with an initial point is quasi-quasi-smooth if its cotangent spaces lie in degrees
`-2` to `0`. -/
theorem isQuasiQuasiSmooth_of_isStronglyInitial {Y : Prestack k} {y : Y.points _⦋0⦌}
    (hy : IsStronglyInitial y) (h : HasCotangentAmplitude Y 2) : IsQuasiQuasiSmooth Y := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  refine ⟨y, ArtinStackSanity.isSmoothAtlas_of_isStronglyInitial Y hy, fun K hK σ hσ => ?_⟩
  obtain ⟨τ, hτ, hc⟩ := exists_isCotangentSpace_of_spec hy hσ
  obtain ⟨L, hL, h₀⟩ := h K hK τ hτ
  exact ⟨L, hc L hL, h₀⟩

/-- Example: the affine line. -/
theorem isQuasiQuasiSmooth_affineLine : IsQuasiQuasiSmooth (affineLine k) :=
  let ⟨_, hy⟩ := exists_isStronglyInitial_affineLine k
  isQuasiQuasiSmooth_of_isStronglyInitial hy
    (hasCotangentAmplitude_affineLine.mono (Nat.zero_le 2))

/-- The constant functor with two points. -/
abbrev twoPoints (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ Type u :=
  (Functor.const _).obj (ULift.{u} Bool)

/-- Edges keep the label of a point. -/
theorem label_eq_of_edge {y y' : (functorPrestack (twoPoints k)).points _⦋0⦌} (e : Edge y y') :
    ((y.1.1 : ComposableArrows (twoPoints k).Elements 0).obj 0).2 =
      ((y'.1.1 : ComposableArrows (twoPoints k).Elements 0).obj 0).2 := by
  obtain ⟨s, rfl, rfl⟩ := e
  exact (s.1.1 : ComposableArrows (twoPoints k).Elements 1).hom.2

/-- Non-example: the constant prestack with two points has no smooth cover by an affine. -/
theorem not_isQuasiQuasiSmooth_twoPoints : ¬ IsQuasiQuasiSmooth
    (functorPrestack ((Functor.const (CommAlgCat.{u} k)).obj (ULift.{u} Bool))) :=
  fun ⟨y, hy, _⟩ => by
    let b : ULift.{u} Bool := ((y.1.1 : ComposableArrows (twoPoints k).Elements 0).obj 0).2
    refine ArtinStackSanity.not_isSmoothPoint_of_separate _ y
      (functorPoint (twoPoints k) ((functorPrestack (twoPoints k)).proj.app _ y) ⟨!b.down⟩)
      (fun x => ?_) (hy.1 PUnit.unit)
    by_contra! h
    obtain ⟨⟨e⟩, ⟨e'⟩⟩ := h
    have h' : b.down = !b.down :=
      congrArg ULift.down ((label_eq_of_edge e).trans (label_eq_of_edge e').symm)
    simp at h'

/-! ### Deformation theory -/

/-- Example: every affine prestack is convergent, has a connective cotangent complex and is
infinitesimally cohesive. -/
theorem hasDeformationTheory_spec (A : (animatedAlgebras k) _⦋0⦌) :
    HasCorepresentableDeformationTheory (Prestack.Spec A) 0 ∧
      HasDeformationTheory (Prestack.Spec A) 0 :=
  ⟨hasCorepresentableDeformationTheory_spec A,
    (hasCorepresentableDeformationTheory_spec A).hasDeformationTheory⟩

/-- Every module has the Cartesian maps that `HasBaseChange` is about, one over each map into its
algebra. -/
theorem exists_restriction {g : (animatedAlgebras k) _⦋1⦌}
    (M : (modulesOver ((animatedAlgebras k).δ 0 g) : SSet.{u + 1}) _⦋0⦌) :
    ∃ c, SSet.IsCartesianEdge (animatedModules.toAlgebra k) c ∧
      (animatedModules.toAlgebra k).app _ c = g ∧ (animatedModules k).δ 0 c = M.1 :=
  exists_isCartesianEdge_toAlgebra g ((vertex_mem_fibre_iff _ _ _).1 M.2)

/-- Example: the point has a `(-n)`-connective deformation theory for every `n`. -/
theorem hasDeformationTheory_point (n : ℕ) : HasDeformationTheory (Prestack.point k) n :=
  (hasCorepresentableDeformationTheory_point n).hasDeformationTheory

/-- Non-example: the union of the axes of the plane, `A ↦ {(a, b) | a = 0 or b = 0}`, has no
cotangent space at the origin, and no pro-cotangent space either. -/
theorem not_hasCotangentSpaces_axes [Nontrivial k] :
    ¬ HasCotangentSpaces (functorPrestack (axes k)) 0 ∧
      ¬ HasProCotangentSpaces (functorPrestack (axes k)) 0 :=
  ⟨fun h => not_hasProCotangentSpaces_axes h.hasProCotangentSpaces, not_hasProCotangentSpaces_axes⟩

/-- It is convergent, but has no deformation theory, corepresentable or not. -/
theorem not_hasDeformationTheory_axes [Nontrivial k] :
    (functorPrestack (axes k)).IsConvergent ∧
      ¬ HasDeformationTheory (functorPrestack (axes k)) 0 ∧
        ¬ HasCorepresentableDeformationTheory (functorPrestack (axes k)) 0 :=
  ⟨DerivedAlgebras.isConvergent_functorPrestack _, fun h => not_hasCotangentSpaces_axes.2 h.2.1.1,
    fun h => not_hasCotangentSpaces_axes.1 h.2.1.1⟩

/-- Non-example: the component of zero in the affine line over `ℚ` is not infinitesimally
cohesive. -/
theorem not_isInfinitesimallyCohesive_component :
    ¬ IsInfinitesimallyCohesive (reached (affineLine ℚ) lineZero) :=
  not_isInfinitesimallyCohesive_reached_lineZero

/-- So it has no deformation theory, corepresentable or not. -/
theorem not_hasDeformationTheory_component (n : ℕ) :
    ¬ HasDeformationTheory (reached (affineLine ℚ) lineZero) n ∧
      ¬ HasCorepresentableDeformationTheory (reached (affineLine ℚ) lineZero) n :=
  ⟨fun h => not_isInfinitesimallyCohesive_component h.2.2,
    fun h => not_isInfinitesimallyCohesive_component h.2.2⟩

/-- A prestack that is not convergent has no deformation theory, corepresentable or not. -/
theorem not_hasDeformationTheory_germPrestack (n : ℕ) :
    ¬ HasDeformationTheory (germPrestack CocycleAlgebra.F₂) n ∧
      ¬ HasCorepresentableDeformationTheory (germPrestack CocycleAlgebra.F₂) n :=
  ⟨fun h => LocallyAlmostFiniteTypeSanity.germPrestack_not_isConvergent h.1,
    fun h => LocallyAlmostFiniteTypeSanity.germPrestack_not_isConvergent h.1⟩

/-- There is a square-zero extension by the zero module, and each one is an equivalence `B' ⟶ B`. -/
theorem squareZeroExtension_isZero {B : (animatedAlgebras k) _⦋0⦌}
    (I : (modulesOver B : SSet.{u + 1}) _⦋0⦌) (hI : animatedModules.IsZero I.1) :
    (∃ E : SquareZeroExtension B, E.shiftedIdeal = I) ∧
      ∀ E : SquareZeroExtension B, E.shiftedIdeal = I →
        (animatedAlgebras k : SSet.{u + 1}).IsInvertibleEdge
          (E.square.app _ (unitSquareEdge 0 0 0 1 le_rfl (by decide)).edge) :=
  ⟨(exists_squareZeroExtension_zero I (Cotangent.subsingleton_components_of_isZeroVertex
    (Z := animatedModules.overSelf I.1) hI 1)).imp fun _ h => h.1, fun E h =>
      E.isInvertibleEdge (h ▸ hI)⟩

/-- A square-zero extension `B' ⟶ B` is onto on `π₀`. -/
theorem squareZeroExtension_surjective {B : (animatedAlgebras k) _⦋0⦌} (E : SquareZeroExtension B) :
    Function.Surjective (animatedAlgebras.piZeroMap
      (E.square.app _ (unitSquareEdge 0 0 0 1 le_rfl (by decide)).edge)) :=
  E.surjective_piZeroMap

end ComplementaryLemmas.DeformationTheory

namespace AlgebraicGeometry

/-- Agreement: `(X ×_S ⋯ ×_S X)^` is the formal completion along the diagonal `X → X^n_S`. -/
theorem formalNeighborhoodDiagonal_eq {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) :
    formalNeighborhoodDiagonal f n = AffineScheme.formalCompletion
      (Functor.whiskerLeft AffineScheme.forgetToScheme.op
        (yoneda.map (WidePullback.lift f (fun _ => 𝟙 X) fun _ => Category.id_comp f))) :=
  rfl

/-- Agreement: `p_j` is the `j`-th projection `Subfunctor.ι ≫ π_j` of the fibre product. -/
theorem formalNeighborhoodDiagonal_proj_eq {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) (j : Fin n) :
    formalNeighborhoodDiagonal.proj f n j = Subfunctor.ι _ ≫
      Functor.whiskerLeft _ (yoneda.map (WidePullback.π (fun _ : Fin n => f) j)) :=
  rfl

/-- The diagonal point `(g, …, g)` of `X ×_S ⋯ ×_S X` lies in the formal neighbourhood. -/
theorem diagonal_mem_formalNeighborhoodDiagonal {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    (U : AffineScheme.{u}) (g : AffineScheme.forgetToScheme.obj U ⟶ X) :
    WidePullback.lift (g ≫ f) (fun _ => g) (fun _ => rfl) ∈
      (formalNeighborhoodDiagonal f n).obj (op U) := by
  intro T g' _
  refine ⟨AffineScheme.forgetToScheme.map g' ≫ g, ?_⟩
  change (AffineScheme.forgetToScheme.map g' ≫ g) ≫ WidePullback.lift f (fun _ => 𝟙 X) _ =
    AffineScheme.forgetToScheme.map g' ≫ WidePullback.lift (g ≫ f) (fun _ => g) _
  apply WidePullback.hom_ext
  · intro j
    simp only [Category.assoc, WidePullback.lift_π, Category.comp_id]
  · simp only [Category.assoc, WidePullback.lift_base]

/-- `p_j` composed with the diagonal is the identity: `p_j(g, …, g) = g`. -/
theorem formalNeighborhoodDiagonal_proj_diagonal {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ)
    (j : Fin n) (U : AffineScheme.{u}) (g : AffineScheme.forgetToScheme.obj U ⟶ X) :
    (formalNeighborhoodDiagonal.proj f n j).app (op U)
      ⟨_, diagonal_mem_formalNeighborhoodDiagonal f n U g⟩ = g := by
  change WidePullback.lift (g ≫ f) (fun _ => g) (fun _ => rfl) ≫
    WidePullback.π (fun _ : Fin n => f) j = g
  exact WidePullback.lift_π _ _ _ _ j

/-- For `n = 1` the formal neighbourhood of the diagonal `X → X` is all of `X`. -/
theorem formalNeighborhoodDiagonal_one {X S : Scheme.{u}} (f : X ⟶ S) :
    formalNeighborhoodDiagonal f 1 = ⊤ := by
  ext U x
  simp only [formalNeighborhoodDiagonal, AffineScheme.formalCompletion, Subfunctor.top_obj]
  refine iff_of_true ?_ (Set.mem_univ x)
  intro T g' _
  have key : ∀ y : AffineScheme.forgetToScheme.obj T ⟶ widePullback S (fun _ : Fin 1 => X)
      (fun _ => f),
      (y ≫ WidePullback.π _ 0) ≫ WidePullback.lift f (fun _ => 𝟙 X) (fun _ => Category.id_comp f)
        = y := by
    intro y
    apply WidePullback.hom_ext
    · intro j
      rw [Subsingleton.elim j 0]
      simp only [Category.assoc, WidePullback.lift_π, Category.comp_id]
    · simp only [Category.assoc, WidePullback.lift_base, WidePullback.π_arrow]
  rw [Set.mem_range]
  exact ⟨_, key _⟩

end AlgebraicGeometry

/-- Odd degrees vanish. -/
theorem Submodule.doubledGrading_one {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (V : Submodule R A) : V.doubledGrading 1 = ⊥ := by
  simp only [Submodule.doubledGrading, Nat.not_even_one, if_false]

/-- `V` sits in degree `2`. -/
theorem Submodule.doubledGrading_two {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (V : Submodule R A) : V.doubledGrading 2 = V := by
  simp only [Submodule.doubledGrading, even_two, if_true, Nat.div_self two_pos, pow_one]

/-- Agreement: degree `2` of `Sym^[](ǧ)` is `ǧ = LinearMap.range ι`. -/
theorem SymmetricAlgebra.dgGrading_two (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    SymmetricAlgebra.dgGrading R L 2 = LinearMap.range (SymmetricAlgebra.ι R L) :=
  Submodule.doubledGrading_two _

/-- `Sym^[](ǧ)` vanishes in degree `1`. -/
theorem SymmetricAlgebra.dgGrading_one (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    SymmetricAlgebra.dgGrading R L 1 = ⊥ :=
  Submodule.doubledGrading_one _

/-- In `U_ℏ(ǧ)`, `xy - yx = ℏ [x, y]` (sign: `[x, y]`, not `[y, x]`). -/
theorem UniversalEnvelopingAlgebra.asymptotic_bracket (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] (x y : L) :
    RingQuot.mkAlgHom R (AsymptoticRel R L) (TensorAlgebra.ι R (0, x) * TensorAlgebra.ι R (0, y)) =
      RingQuot.mkAlgHom R (AsymptoticRel R L) (TensorAlgebra.ι R (0, y) * TensorAlgebra.ι R (0, x) +
        TensorAlgebra.ι R (1, 0) * TensorAlgebra.ι R (0, ⁅x, y⁆)) :=
  RingQuot.mkAlgHom_rel R (AsymptoticRel.bracket x y)

/-- Agreement: degree `2` of `U_ℏ^[](ǧ)` is the span `LinearMap.range` of `ℏ` and `ǧ`. -/
theorem UniversalEnvelopingAlgebra.asymptoticDGGrading_two (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] : asymptoticDGGrading R L 2 = LinearMap.range
      ((RingQuot.mkAlgHom R (AsymptoticRel R L)).toLinearMap ∘ₗ TensorAlgebra.ι R) :=
  Submodule.doubledGrading_two _

/-- `ℏ` has degree `2` in `U_ℏ^[](ǧ)`. -/
theorem UniversalEnvelopingAlgebra.hbar_mem_asymptoticDGGrading_two (R L : Type*) [CommRing R]
    [LieRing L] [LieAlgebra R L] :
    RingQuot.mkAlgHom R (AsymptoticRel R L) (TensorAlgebra.ι R (1, 0)) ∈
      asymptoticDGGrading R L 2 := by
  rw [asymptoticDGGrading_two]
  exact ⟨(1, 0), rfl⟩

end
