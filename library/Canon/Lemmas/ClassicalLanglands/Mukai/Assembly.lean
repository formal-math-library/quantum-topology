import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelBoundedCoherent
import Canon.Lemmas.ClassicalLanglands.Mukai.Packaging
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.KernelInversion

/-!
# The integral functors of a biextension in a family of derived categories

Let pullbacks, pushforwards and tensor products of a family of derived categories satisfy the
axioms of a kernel theory, and let `c` be a kernel on `X × Y` for group objects `X` and `Y` that is
multiplicative in both and whose pushforwards are invertible objects at the origins.  Then the
integral functor of `c` is an equivalence, its composite with the reverse one is inversion and a
shift, it turns convolution into the tensor product, and it detects bounded coherent cohomology if
the functors involved keep it.

## Main results

* `AlgebraicGeometry.Scheme.exists_integralFunctors`: the integral functors and their properties.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
  SSet InfinityCat FourierMukai

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P} {L : nerve (KFlatTuple P) ⟶ E}
  [CartesianMonoidalCategory P.FullSubcategory]
  [∀ X : P.FullSubcategory, Quasicategory (familyValue q X : SSet.{u + 1})]
  {W : MorphismProperty P.FullSubcategory}
  (T : KernelFunctors W fun X : P.FullSubcategory => (familyValue q X : SSet.{u + 1}))
  (hpull : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), IsFamilyPullback q f (T.pull f))
  (hpush : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), IsFamilyPushforward q f (T.push f))
  (htensor : ∀ X : P.FullSubcategory, IsFamilyTensor q X (T.tensor X))

/-- The shape of the functor `Φ` followed by the reverse one: inversion and tensoring with an
object pulled back from the base. -/
abbrev inversionTwist (X : P.FullSubcategory) [GrpObj X]
    (e : (familyValue q (𝟙_ P.FullSubcategory) : SSet.{u + 1}) _⦋0⦌) :
    (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X :=
  T.pull ι[X] ≫ lift (𝟙 _) (SSet.const ((T.pull (toUnit X)).app _ e)) ≫ T.tensor X

omit [CartesianMonoidalCategory P.FullSubcategory] in
/-- A functor that detects bounded coherent cohomology after an inverse. -/
theorem hasBoundedCoherentCohomology_of_comp {X : P.FullSubcategory}
    {F G : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (h : AreNaturallyEquivalent (F ≫ G) (𝟙 _))
    (hG : ∀ x, HasBoundedCoherentModel q L x → HasBoundedCoherentModel q L (G.app _ x))
    {x : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    (hx : HasBoundedCoherentModel q L (F.app _ x)) : HasBoundedCoherentModel q L x := by
  obtain ⟨e, he⟩ := h.symm.exists_edge x
  exact HasBoundedCoherentModel.of_edge he (hG _ hx)

variable {X Y : P.FullSubcategory} [GrpObj X] [GrpObj Y] (hW : ProjectionsIn W) (hX : W μ[X])
  (hY : W μ[Y]) {c : (familyValue q (X ⊗ Y) : SSet.{u + 1}) _⦋0⦌}
  {eX eX' eY eY' : (familyValue q (𝟙_ P.FullSubcategory) : SSet.{u + 1}) _⦋0⦌}
  (hXe : ∃ a : SSet.Edge ((T.tensor (𝟙_ P.FullSubcategory)).app _ (eX, eX'))
    (T.unit (𝟙_ P.FullSubcategory)), InfinityCat.IsInvertibleEdge a)
  (hYe : ∃ a : SSet.Edge ((T.tensor (𝟙_ P.FullSubcategory)).app _ (eY, eY'))
    (T.unit (𝟙_ P.FullSubcategory)), InfinityCat.IsInvertibleEdge a)
  (bxX : ∃ a : SSet.Edge ((T.pull (μ[X] ▷ Y)).app _ c) ((T.tensor _).app _
    ((T.pull (fst X X ▷ Y)).app _ c, (T.pull (snd X X ▷ Y)).app _ c)),
    InfinityCat.IsInvertibleEdge a)
  (sigmaX : ∃ a : SSet.Edge ((T.push (fst X Y)).app _ c) ((T.push η[X]).app _ eX),
    InfinityCat.IsInvertibleEdge a)
  (bxY : ∃ a : SSet.Edge ((T.pull (X ◁ μ[Y])).app _ c) ((T.tensor _).app _
    ((T.pull (X ◁ fst Y Y)).app _ c, (T.pull (X ◁ snd Y Y)).app _ c)),
    InfinityCat.IsInvertibleEdge a)
  (sigmaY : ∃ a : SSet.Edge ((T.push (snd X Y)).app _ c) ((T.push η[Y]).app _ eY),
    InfinityCat.IsInvertibleEdge a)
  {n : ℤ}
  (hn : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) (-n)
    ((T.pull (toUnit X)).app _ eX))

include hpull hpush htensor hW hX hY hXe hYe bxX sigmaX bxY sigmaY hn in
/-- **The integral functors of a biextension and their properties.**  The last hypotheses say
that the two functors, inversion and tensoring with the inverse of the pushforward of the kernel
keep bounded coherent cohomology. -/
theorem exists_integralFunctors
    (hΦ : ∀ x, HasBoundedCoherentModel q L x →
      HasBoundedCoherentModel q L ((T.kernelFunctor X Y c).app _ x))
    (hΨ : ∀ y, HasBoundedCoherentModel q L y →
      HasBoundedCoherentModel q L ((T.kernelFunctorBack X Y c).app _ y))
    (hι : ∀ x, HasBoundedCoherentModel q L x →
      HasBoundedCoherentModel q L ((T.pull ι[X]).app _ x))
    (htw : ∀ x, HasBoundedCoherentModel q L x → HasBoundedCoherentModel q L
      ((lift (𝟙 _) (SSet.const ((T.pull (toUnit X)).app _ eX')) ≫ T.tensor X).app _ x)) :
    ∃ (Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y)
      (Ψ : (familyValue q Y : SSet.{u + 1}) ⟶ familyValue q X),
      Φ = T.kernelFunctor X Y c ∧
      IsFamilyIntegral q (fst X Y) (snd X Y) c Φ ∧
      IsFamilyIntegral q (snd X Y) (fst X Y) c Ψ ∧
      InfinityCat.IsEquivalence Φ ∧
      (∃ N T', IsFamilyPullback q ι[X] N ∧ IsFamilyShift q L n T' ∧
        InfinityCat.AreNaturallyEquivalentOver
          (SSet.stdSimplex.isTerminalObj₀.from (familyValue q X : SSet.{u + 1}))
          (Φ ≫ Ψ) (N ≫ T')) ∧
      (∀ x, HasBoundedCoherentModel q L x ↔
        HasBoundedCoherentModel q L (Φ.app _ x)) ∧
      ∃ (G : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶
          familyValue q (X ⊗ X))
        (R : (familyValue q (X ⊗ X) : SSet.{u + 1}) ⟶ familyValue q X)
        (U : (familyValue q Y : SSet.{u + 1}) ⊗ (familyValue q Y : SSet.{u + 1}) ⟶
          familyValue q Y),
        IsFamilyExternalTensor q (fst X X) (snd X X) G ∧ IsFamilyPushforward q μ[X] R ∧
          IsFamilyTensor q Y U ∧
          InfinityCat.AreNaturallyEquivalentOver
            (SSet.stdSimplex.isTerminalObj₀.from (familyValue q Y : SSet.{u + 1}))
            (G ≫ R ≫ Φ) ((Φ ⊗ₘ Φ) ≫ U) := by
  have hinv := T.inversion hW hX c eX bxX sigmaX
  have hN := T.pullComp ι[X] ι[X]
  rw [GrpObj.inv_comp_inv] at hN
  refine ⟨T.kernelFunctor X Y c, T.kernelFunctorBack X Y c, rfl,
    isIntegralFunctor_lift (hpull _) c (htensor _) (hpush _),
    isIntegralFunctor_lift (hpull _) c (htensor _) (hpush _),
    T.isEquivalence_kernelFunctor hW hX hY c hXe hYe bxX sigmaX bxY sigmaY,
    ⟨T.pull ι[X], _, hpull _, isShiftFunctor_lift hn (htensor X),
      CatTransfer.areNaturallyEquivalentOver_from hinv⟩,
    fun x => ⟨hΦ x, fun h => ?_⟩,
    _, T.push μ[X], T.tensor Y, isExternalTensor_tensorHom (hpull _) (hpull _) (htensor _),
    hpush _, htensor Y,
    CatTransfer.areNaturallyEquivalentOver_from (T.transformPushMul hW c bxX)⟩
  obtain ⟨e, he⟩ := hinv.symm.exists_edge x
  have h₁ : HasBoundedCoherentModel q L ((inversionTwist T X eX).app _ x) :=
    HasBoundedCoherentModel.of_edge he (hΨ _ h)
  exact hasBoundedCoherentCohomology_of_comp (hN.trans (T.pullId X)) hι
    (hasBoundedCoherentCohomology_of_comp
      (F := lift (𝟙 _) (SSet.const ((T.pull (toUnit X)).app _ eX)) ≫ T.tensor X)
      (T.areNaturallyEquivalent_tensor_pull_comp X
        (areNaturallyEquivalent_const_of_edge hXe.choose hXe.choose_spec)) htw h₁)

end AlgebraicGeometry.Scheme
