import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CurveMap
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapPullback
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoreflectiveReindex
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.OneDimensionalLocal

/-!
# Theories without critical points are one-dimensional theories

Surfaces without critical points are constant in the last direction up to weak equivalence, and
so are their orbits paired with a free space.  So theories on them are, by restriction to the last
index zero, theories in one direction.  At that index every surface projects submersively to the
last time, so the orbits of minima are those of the surfaces without critical points there and
map locally to all of the surfaces with classes meeting their upper cuts.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_reindex_rotNoCritical`: restriction to last index
  zero of theories on the orbits of surfaces without critical points.
* `CobordismProgram.Oriented.isLocal_appendLast_regularOrbits`,
  `isLocal_appendLast_rotMinimumToClasses`: at last index zero these orbits are, up to local maps,
  those of minima and all the surfaces with classes meeting their upper cuts.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Generation (minimumSub noCriticalSub noCriticalSub_le)
open CobordismLow.Slices (appendLast forgetLast appendLastAdjunction curveMap
  isWeakEquivalence_curveMap_app)
open CobordismProgram.Noncompact (upperSub)

noncomputable section

namespace CobordismProgram.Oriented

/-- The unit of appending a last index zero is invertible. -/
theorem isIso_appendLastAdjunction_unit : IsIso appendLastAdjunction.unit := by
  have : ∀ e, IsIso (appendLastAdjunction.unit.app e) := fun e ↦ by
    have : IsIso (CobordismLow.Slices.initAppendAdjunction 1).counit := by
      show IsIso (eqToHom (appendZeroFunctor_comp_initFunctor 1))
      infer_instance
    show IsIso (Prod.mkHom (𝟙 e.1)
      ((CobordismLow.Slices.initAppendAdjunction 1).counit.app e.2.unop).op)
    exact (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 e.1)), inferInstanceAs
      (IsIso ((CobordismLow.Slices.initAppendAdjunction 1).counit.app e.2.unop).op)⟩
  exact NatIso.isIso_of_isIso_app _

/-- **At last index zero every family projects submersively to the last time.** -/
theorem isRegular_appendLast {m l : ℕ} {k : Fin 2 → ℕ} (hk : k 1 = 0)
    (σ : BordismFamily 2 m k l) : CobordismLow.Slices.IsRegular σ := fun p hp w ↦ by
  have hb := σ.isBordismFamily_total.mem_box p hp 1
  refine σ.isBordismFamily_total.submersive p hp 1 0 ⟨hb.1.le, ?_⟩ w
  rw [show (0 : Fin (k 1 + 1)) = Fin.last (k 1) from Fin.ext (by simp [hk])]
  exact hb.2.le

/-- **Surfaces without critical points are constant in the last direction**, up to weak
equivalence. -/
theorem isWeakEquivalence_noCritical_counit (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence
      (noCriticalSub.toDiagram.map (appendLastAdjunction.counit.app d)) := by
  have := isIso_appendLastAdjunction_unit
  have : IsIso (forgetLast.map (appendLastAdjunction.counit.app d)) := by
    have : IsIso (appendLastAdjunction.unit.app (forgetLast.obj d) ≫
        forgetLast.map (appendLastAdjunction.counit.app d)) :=
      Eq.mpr (congrArg (fun t ↦ IsIso t) (appendLastAdjunction.right_triangle_components d))
        (IsIso.id _)
    exact IsIso.of_isIso_comp_left (appendLastAdjunction.unit.app (forgetLast.obj d)) _
  have hw : ∀ e, HigherCat.IsWeakEquivalence (curveMap.app e) := fun e ↦
    (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_curveMap_app e)
  refine (hw _).of_comp_left ?_
  rw [← curveMap.naturality]
  have : IsIso ((forgetLast ⋙ Opens.fieldBord (CobordismLow.Slices.colouredFrameType
      CobordismLow.Slices.Directions)).map (appendLastAdjunction.counit.app d)) :=
    inferInstanceAs (IsIso ((Opens.fieldBord (CobordismLow.Slices.colouredFrameType
      CobordismLow.Slices.Directions)).map (forgetLast.map (appendLastAdjunction.counit.app d))))
  exact (isWeakEquivalence_of_isIso _).comp (hw _)

/-- Inclusions of classes which contain the surfaces without critical points are bijective at last
index zero. -/
theorem bijective_homOfLE_appendLast {e : Local.Index 1} {L : SimplexCategoryᵒᵖ}
    {A B : Local.Sub (Opens.fieldBord Framed.labelType)} (hA : noCriticalSub ≤ A) (h : A ≤ B) :
    Function.Bijective (((Local.Sub.homOfLE h).app (appendLast.obj e)).app L) := by
  refine ⟨fun x y hxy ↦ Subtype.ext (congrArg Subtype.val hxy :), fun z ↦ ⟨⟨z.1, ?_⟩, rfl⟩⟩
  refine hA _ ?_
  exact CobordismLow.Slices.criticalSub_false_eq.ge z.1 (isRegular_appendLast rfl _)

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  minimumModObj minimumIsModHom upperModObj upperIsModHom noCriticalModObj noCriticalIsModHom
  rotMinimumModObj rotMinimumIsModHom rotNoCriticalModObj rotNoCriticalIsModHom

attribute [local instance] isModHom_noCriticalToMinimum

section Regular

variable {P : SSet.{0}} [ModObj (extComplex SO₂) P] [IsModHom (extComplex SO₂) (𝟙 P)]

/-- **Theories on the orbits of surfaces without critical points are theories in one direction**,
by restriction to last index zero. -/
theorem isWeakEquivalence_reindex_rotNoCritical [SSet.KanComplex (orbitSSet (extComplex SO₂) P)]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c), Function.Injective
      fun g : (extComplex SO₂).obj c ↦ smulApp (extComplex SO₂) P g p)
    {G : Local.Diagram 2} (hG : ∀ d, SSet.KanComplex (G.obj d)) :
    HigherCat.IsWeakEquivalence (coherentNat.reindex appendLast
      (PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram P) G) := by
  have := isIso_appendLastAdjunction_unit
  let F : Local.Diagram 2 := (forgetLast ⋙ appendLast) ⋙ noCriticalSub.toDiagram
  let _ : ∀ d, ModObj (extComplex SO₂) (F.obj d) := fun d ↦
    rotNoCriticalModObj ((forgetLast ⋙ appendLast).obj d)
  have : ∀ (d d' : Local.Index 2) (f : d ⟶ d'), IsModHom (extComplex SO₂) (F.map f) :=
    fun _ _ f ↦ rotNoCriticalIsModHom _ _ _
  let t : F ⟶ noCriticalSub.toDiagram :=
    Functor.whiskerRight appendLastAdjunction.counit noCriticalSub.toDiagram
  have : ∀ d, IsModHom (extComplex SO₂) (t.app d) := fun d ↦ rotNoCriticalIsModHom _ _ _
  refine CobordismProgram.isWeakEquivalence_reindex_coreflective appendLastAdjunction _ G ?_ hG
  have key := PairOrbit.isWeakEquivalence_precomp_map (G := extComplex SO₂) (F := F) t
    (𝟙 P) G hfree hG
    (Bridge.isWeakEquivalence_precomp isWeakEquivalence_noCritical_counit hG) (by
      rw [show orbitMap (G := extComplex SO₂) (𝟙 P) = 𝟙 _ from ?_]
      · exact isWeakEquivalence_of_isIso _
      · ext c u
        induction u using Quot.ind with
        | _ p => rfl)
  refine Eq.subst (motive := fun a ↦ HigherCat.IsWeakEquivalence (coherentNat.precomp a G))
    ?_ key
  ext d L z
  induction z using Quot.ind with
  | _ z => rfl

end Regular

variable {P X Q : Type} [TopologicalSpace P] [MulAction O₂ P] [ContinuousSMul O₂ P]
  [TopologicalSpace X] [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
  {pr : Q → X} {π : C(P, X)}

variable (φ : C(Q, P))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)

/-- A map of orbits which is bijective at last index zero is invertible there. -/
theorem isLocal_appendLast_pairOrbitMap {G S : SSet.{0}} [GrpObj G] [ModObj G S]
    [IsModHom G (𝟙 S)] {F F₁ : Local.Diagram 2} [∀ d, ModObj G (F.obj d)]
    [∀ d, ModObj G (F₁.obj d)] [∀ (d d' : Local.Index 2) (f : d ⟶ d'), IsModHom G (F.map f)]
    [∀ (d d' : Local.Index 2) (f : d ⟶ d'), IsModHom G (F₁.map f)] (t : F ⟶ F₁)
    [∀ d, IsModHom G (t.app d)]
    (ht : ∀ e L, Function.Bijective ((t.app (appendLast.obj e)).app L)) :
    Local.IsLocal
      (Functor.whiskerLeft appendLast (PairOrbit.map (G := G) t (𝟙 S))) := by
  refine Local.isLocal_of_levelwise fun e ↦ ?_
  have : ∀ L, IsIso ((t.app (appendLast.obj e)).app L) := fun L ↦
    (isIso_iff_bijective _).2 (ht e L)
  have : IsIso (t.app (appendLast.obj e)) := NatIso.isIso_of_isIso_app _
  have : ∀ L, IsIso (((PairOrbit.map (G := G) t (𝟙 S)).app (appendLast.obj e)).app L) := fun L ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun z w h ↦ ?_, fun z ↦ ?_⟩
    · induction z using Quot.ind with
      | _ z =>
        induction w using Quot.ind with
        | _ w =>
          obtain ⟨g, hg⟩ := PairOrbit.rel_of_mk_eq (G := G) (F := F₁) (S := S)
            (z := ((t.app (appendLast.obj e)).app L z.1, z.2))
            (w := ((t.app (appendLast.obj e)).app L w.1, w.2)) h
          refine Quot.sound ⟨g, Prod.ext ((ht e L).1 ?_) (congrArg Prod.snd hg :)⟩
          exact (congrArg Prod.fst hg :).trans (app_smulApp (t.app (appendLast.obj e)) g z.1).symm
    · induction z using Quot.ind with
      | _ z =>
        obtain ⟨x, hx⟩ := (ht e L).2 z.1
        exact ⟨Quot.mk _ (x, z.2), congrArg (Quot.mk _) (Prod.ext hx rfl)⟩
  have : IsIso ((PairOrbit.map (G := G) t (𝟙 S)).app (appendLast.obj e)) :=
    NatIso.isIso_of_isIso_app _
  exact isWeakEquivalence_of_isIso ((PairOrbit.map (G := G) t (𝟙 S)).app (appendLast.obj e))

/-- **At last index zero the orbits without critical points are the orbits of minima.** -/
theorem isLocal_appendLast_regularOrbits (S : SSet.{0}) [ModObj (extComplex SO₂) S]
    [IsModHom (extComplex SO₂) (𝟙 S)] :
    Local.IsLocal (Functor.whiskerLeft appendLast (regularOrbits S)) :=
  isLocal_appendLast_pairOrbitMap _ fun _ _ ↦
    bijective_homOfLE_appendLast le_rfl noCriticalSub_le

variable [T2Space X] [CWComplex (univ : Set X)]

/-- **At last index zero the orbits of minima are, up to a local map, all the surfaces with
classes meeting their upper cuts.** -/
theorem isLocal_appendLast_rotMinimumToClasses (h : IsPrincipalBundle O₂ π)
    (hpr : IsPrincipalBundle SO₂ pr) (hproj : ∀ q, π (φ q) = pr q) :
    Local.IsLocal (Functor.whiskerLeft appendLast (rotMinimumToClasses φ hφ)) := by
  have : IsModHom (extComplex O₂) (𝟙 (extComplex P)) := isModHom_id
  have := isIso_inducedOrbits_map (F := minimumSub.toDiagram)
    (Matrix.rotationGroup.inclusion 2) φ hφ hpr h hproj (fun _ _ _ _ ↦ rfl)
  have : ∀ d, IsModHom (extComplex O₂) (minimumToLabelledUpper.app d) :=
    isModHom_minimumToLabelledUpper
  simp only [rotMinimumToClasses, minimumOrbitsToClasses, minimumOrbitsToUpper,
    Functor.whiskerLeft_comp]
  refine (isLocal_whiskerLeft_appendLast (Local.isLocal_of_isIso _)).comp ?_
  refine ((isLocal_appendLast_pairOrbitMap minimumToLabelledUpper fun e L ↦
    bijective_homOfLE_appendLast noCriticalSub_le minimumSub_le_upperSub).comp
      (isLocal_whiskerLeft_appendLast (isLocal_upperFieldMap h))).comp ?_
  exact isLocal_whiskerLeft_appendLast
    (Local.isLocal_of_levelwise (isWeakEquivalence_forgetUpper_app P))

end CobordismProgram.Oriented
