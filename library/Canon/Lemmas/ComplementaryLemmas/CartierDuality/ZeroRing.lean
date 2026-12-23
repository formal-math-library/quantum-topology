import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.Lemmas.ComplementaryLemmas.CartierDuality.ZeroModules
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.Quasicategory.ReducedPointwise
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowNerve
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Lemmas.StatementNotions.Yoneda.PointFibration

/-!
# The zero ring

The zero category is the ∞-category of modules over the zero ring. It has one commutative algebra,
and its spaces of maps and of units are points.

## Main definitions

* `ComplementaryLemmas.CartierDuality.zeroRing`
-/

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet InfinityCat InfinityFoundations AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.CartierDuality

/-! ### The point in the ∞-category of spaces -/

/-- The point is final in the ∞-category of spaces. -/
theorem isHomTerminal_of_eq {x : infinityCategoryOfSpaces.{w} _⦋0⦌}
    (hx : x = kanComplexNerve.point) : IsHomTerminal infinityCategoryOfSpaces.{w} x :=
  hx ▸ isHomTerminal_pt.{w}

/-- Final objects are final in the homotopy category. -/
theorem isTerminal_hoObj {X : SSet.{u}} [Quasicategory X] {t : X _⦋0⦌} (ht : IsHomTerminal X t) :
    Nonempty (IsTerminal (SSet.hoObj t)) := by
  have ht' := (isStronglyFinal_iff_isHomTerminal _).2 ht
  refine ⟨IsTerminal.ofUniqueHom (fun y => Truncated.HomotopyCategory.homMk
    (ht'.nonempty_edge (hoFunctor.obj.equiv X y)).some.toTruncated) fun y f => ?_⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  exact homMk_eq_of_isStronglyFinal ht' _ _

/-- A left fibration with an initial object over an initial object is classified by the constant
functor at the point. -/
theorem isClassifiedBySpaces_const_point {B X : SSet.{w + 1}} [Quasicategory B] {p : X ⟶ B}
    (hp : leftFibrations p) {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    (hpx : IsStronglyInitial (p.app _ x)) :
    IsClassifiedBySpaces p (SSet.const kanComplexNerve.point.{w}) := by
  have : IsIso (classifiedFibration.proj (SSet.const kanComplexNerve.point.{w} : B ⟶ _)) :=
    StatementNotions.Yoneda.isIso_fst_const_point B
  exact ⟨hp, (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff hp
    (SatakeTheory.ClassifiedFibration.leftFibrations_proj _) hx).2
    ⟨_, app_app_inv _ _, (isEquivalence_of_isIso (inv _)).isStronglyInitial_app hpx⟩⟩

/-! ### The trivial commutative group -/

/-- Constant diagrams at the point are final. -/
theorem isTerminal_const_point (K : SSet.{w + 1}) (n : FinBasedSet.Skel) :
    Nonempty (IsTerminal ((hoFunctor.map (curry (snd K infinityCategoryOfSpaces.{w}))).toFunctor.obj
      ((segalDiagram (SSet.const kanComplexNerve.point)).obj n))) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have h (x : infinityCategoryOfSpaces.{w} _⦋0⦌) (hx : x = kanComplexNerve.point) :
      IsHomTerminal ((ihom K).obj infinityCategoryOfSpaces.{w})
        ((curry (snd K infinityCategoryOfSpaces.{w})).app _ x) := by
    rw [hx, curry_snd_app_eq_diagramVertex_const, isHomTerminal_ihom_iff (isHomTerminal_pt.{w})]
    intro k
    rw [homOfVertex_diagramVertex_eq, SSet.const_app_vertex]
    exact isHomTerminal_pt.{w}
  exact isTerminal_hoObj (h _ (SSet.const_app_vertex _ (finPointedVertex n)))

/-- The values of a diagram that is constant at the point are final. -/
theorem isTerminal_segalDiagram {M : finPointed.{w + 1} ⟶ infinityCategoryOfSpaces.{w}}
    (hM : M = SSet.const kanComplexNerve.point) (n : FinBasedSet.Skel) :
    Nonempty (IsTerminal ((segalDiagram M).obj n)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have e : M.app _ (finPointedVertex n) = kanComplexNerve.point := by
    rw [hM, SSet.const_app_vertex]
  exact isTerminal_hoObj (isHomTerminal_of_eq e)

/-- The point is a commutative group. -/
theorem isSegalCommGroup_const_point :
    IsSegalCommGroup (SSet.const kanComplexNerve.point.{w} : _ ⟶ infinityCategoryOfSpaces.{w}) := by
  have key {J : Type} [Category.{0} J] {H : Type (w + 1)} [Category.{w + 1} H] {F : J ⥤ H}
      (c : Cone F) (hpt : Nonempty (IsTerminal c.pt)) (hF : ∀ j, Nonempty (IsTerminal (F.obj j))) :
      Nonempty (IsLimit c) :=
    ⟨{  lift := fun s => hpt.some.from s.pt
        fac := fun _ j => (hF j).some.hom_ext _ _
        uniq := fun _ _ _ => hpt.some.hom_ext _ _ }⟩
  exact ⟨fun n K => key _ (isTerminal_const_point K _) fun _ => isTerminal_const_point K _,
    key _ (isTerminal_segalDiagram rfl _)
      (by rintro ⟨_ | _⟩ <;> exact isTerminal_segalDiagram rfl _)⟩

/-- The trivial commutative group in spaces. -/
def trivialGroup : (commGroupObjects infinityCategoryOfSpaces.{w} : SSet.{w + 1}) _⦋0⦌ :=
  ⟨diagramVertex (SSet.const kanComplexNerve.point), (vertex_mem_fullSubcomplex_iff_pred _ _).2
    (by rw [homOfVertex_diagramVertex_eq]; exact isSegalCommGroup_const_point)⟩

/-- Every map between trivial monoids exhibits its source as the units of its target. -/
theorem isUnits_of_eq {U M : ((ihom finPointed.{w + 1}).obj infinityCategoryOfSpaces.{w}) _⦋0⦌}
    (hU : U = diagramVertex (SSet.const kanComplexNerve.point))
    (hM : M = diagramVertex (SSet.const kanComplexNerve.point)) (j : SSet.Edge U M) :
    IsUnits j := by
  have h {V : ((ihom finPointed.{w + 1}).obj infinityCategoryOfSpaces.{w}) _⦋0⦌}
      (hV : V = diagramVertex (SSet.const kanComplexNerve.point)) (n : FinBasedSet.Skel) :
      Nonempty (IsTerminal ((segalDiagram (homOfVertex V)).obj n)) :=
    isTerminal_segalDiagram (by rw [hV, homOfVertex_diagramVertex_eq]) n
  exact fun T => ⟨fun g _ => ⟨(h hM _).some.from T, (h hM _).some.from T,
    (h hM _).some.hom_ext _ _, (h hM _).some.hom_ext _ _⟩, fun g _ g' _ _ =>
      (h hU _).some.hom_ext g g', fun f _ => ⟨(h hU _).some.from T, trivial,
        (h hM _).some.hom_ext _ _⟩⟩

/-! ### The zero category -/

/-- Commutative algebras in the zero category are sections of the identity. -/
theorem commutativeAlgebras_zeroModules_le :
    operadAlgebras (𝟙 NFin.{u}) (𝟙 NFin.{u}) ≤
      fibre ((ihom NFin.{u}).map (𝟙 NFin.{u})) (homVertexEquiv _ _ (𝟙 NFin.{u})) :=
  inf_le_left

/-- The zero category has one commutative algebra. -/
def isTerminalAlgebras : IsTerminal (commutativeAlgebras zeroModules.{u}.proj : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun _ => SSet.const (unitAlgebra zeroModules)) fun _ _ =>
    (cancel_mono (Subcomplex.homOfLE commutativeAlgebras_zeroModules_le)).1
      (fibre_iso_hom_ext _ _ _ _ _)

/-- The zero category is the category of modules over an `E∞`-ring. -/
theorem isModuleCategory_zeroModules : IsModuleCategory.{w} zeroModules.{w + 1} :=
  ⟨FurtherTheory.ZeroTensor.isPresentablyStableSymmetricMonoidal_id,
    exists_isCompactGenerator_zeroModules⟩

/-- The object of a one-point category is initial. -/
theorem isStronglyInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (x : X _⦋0⦌) :
    IsStronglyInitial x :=
  have := (isStableCategory_of_isTerminal hX).quasicategory
  isStronglyInitial_of_isHomInitial (isZeroVertex_of_isTerminal hX x).1

/-- The maps between the objects of a one-point category form the point. -/
theorem isClassifiedBySpaces_twistedDiagonal {T : SSet.{w + 1}} (hT : IsTerminal T) :
    IsClassifiedBySpaces T.twistedDiagonal (SSet.const kanComplexNerve.point.{w}) := by
  have h (m : SimplexCategoryᵒᵖ) (a b : T.obj m) : a = b :=
    SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
  have hX {X : SSet.{w + 1}} (h : ∀ n, Subsingleton (X.obj n)) (x : X _⦋0⦌) : IsTerminal X :=
    IsTerminal.ofUniqueHom (fun _ => SSet.const x) fun _ _ => by
      ext n y
      exact (h n).elim _ _
  let t : T _⦋1⦌ := SSet.yonedaEquiv (hT.from _)
  have h₁ : IsTerminal (edgewiseSubdivision.obj T) := hX (fun n => ⟨h _⟩) t
  have h₂ : IsTerminal (T.op ⊗ T : SSet.{w + 1}) :=
    hX (fun n => ⟨fun a b => Prod.ext (h _ a.1 b.1) (h _ a.2 b.2)⟩) (T.twistedDiagonal.app _ t)
  have := (isStableCategory_of_isTerminal hT).quasicategory
  have := (isStableCategory_of_isTerminal h₂).quasicategory
  exact isClassifiedBySpaces_const_point (SatakeTheory.leftFibrations_twistedDiagonal T)
    (isStronglyInitial_of_isTerminal h₁ t) (isStronglyInitial_of_isTerminal h₂ _)

/-- The maps out of the empty family in the zero category form the point. -/
theorem isClassifiedBySpaces_forget_zeroModules :
    IsClassifiedBySpaces (altSlice.forget (SSet.const ((evalVertex NFin.{w + 1} (NFin.pt 0)).app _
      (unitAlgebra zeroModules.{w + 1}).1) : Δ[0] ⟶ NFin.{w + 1}))
      (SSet.const kanComplexNerve.point.{w}) := by
  have : Quasicategory NFin.{w + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{w + 1}))
  have h := SatakeTheory.ClassifiedFibration.isStronglyInitial_id
    ((evalVertex NFin.{w + 1} (NFin.pt 0)).app _ (unitAlgebra zeroModules.{w + 1}).1)
  refine isClassifiedBySpaces_const_point (altSlice.leftFibrations_forget _) h.2 ?_
  rw [h.1]
  have h₀ := (vertex_mem_fibre_iff _ _ _).1 (range_evalVertex_le (𝟙 NFin.{w + 1}) (𝟙 NFin.{w + 1})
    (NFin.pt 0) commutativeAlgebras_zeroModules_le _ ⟨unitAlgebra zeroModules.{w + 1}, rfl⟩)
  change IsStronglyInitial ((𝟙 NFin.{w + 1} : NFin.{w + 1} ⟶ _).app _ _)
  exact h₀ ▸ isStronglyInitial_of_isHomInitial
    ((isHomInitial_nerve_iff_isInitial _).2 ⟨FinPtd.isInitialZero⟩)

/-- The multiplicative monoid of the commutative algebra in the zero category is trivial. -/
theorem algebraMonoid_zeroModules
    (B : (commutativeAlgebras zeroModules.{w + 1}.proj : SSet.{w + 1}) _⦋0⦌) :
    (algebraMonoid zeroModules.{w + 1}.proj (SSet.const kanComplexNerve.point.{w})).app _ B =
      diagramVertex (SSet.const kanComplexNerve.point) := by
  change ((pre toNFin.{w + 1}).app _).app _ (((ihom NFin.{w + 1}).map _).app _ B.1) = _
  rw [← diagramVertex_homOfVertex_eq B.1, ihom_map_app_diagramVertex, pre_app_diagramVertex,
    SSet.comp_const, SSet.comp_const]

/-- **The zero ring.** -/
def zeroRing : AlgebrasOver.{w} where
  modules := zeroModules
  isModuleCategory := isModuleCategory_zeroModules
  mapping := SSet.const kanComplexNerve.point
  isClassified_mapping := isClassifiedBySpaces_twistedDiagonal isTerminalAlgebras
  points := SSet.const kanComplexNerve.point
  isClassified_points := isClassifiedBySpaces_forget_zeroModules
  units := diagramVertex (SSet.const trivialGroup)
  unitsInclusion := (SSet.Edge.id _).ofEq rfl (by
    rw [ihom_map_app_diagramVertex, SSet.const_comp]
    refine congrArg diagramVertex ?_
    rw [← Category.id_comp (algebraMonoid _ _), isTerminalAlgebras.hom_ext (𝟙 _)
      (SSet.const (unitAlgebra zeroModules)), SSet.const_comp, algebraMonoid_zeroModules]
    rfl)
  isUnits_unitsInclusion B := by
    refine isUnits_of_eq ?_ ?_ _
    · rw [ihom_map_app_diagramVertex, SSet.const_comp, evalAt_app_diagramVertex,
        SSet.const_app_vertex]
      rfl
    · rw [evalAt_app_diagramVertex]
      exact algebraMonoid_zeroModules B

end ComplementaryLemmas.CartierDuality
