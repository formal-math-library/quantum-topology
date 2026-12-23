import Canon.CobordismProgram.BaseChange.Proofs.ClassMap
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ClassMaps

/-!
# Forgetting the labels of classes

Let the labels be fixed by the matrices and contract to one of them.  Forgetting the labels is a
weak equivalence between classes of bordisms with a point, a label and a frame and classes of
bordisms with a point and a frame which giving that label and contracting the labels keep, with
homotopy inverse the giving of that label.

## Main definitions

* `CobordismProgram.forgetClassLabels`, `giveClassLabel`: forgetting and giving the label.
* `CobordismProgram.forgetSubMap`: forgetting, between two classes of bordisms.

## Main results

* `CobordismProgram.isWeakEquivalence_forgetSubMap_app`: the weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow
open CobordismLow.Opens (fieldBord fieldBordMap value atTime deformMap)
open CobordismProgram.BaseChange (classMap classMap_isAdmissible)
open scoped unitInterval

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {P L : Type} [TopologicalSpace P] [TopologicalSpace L]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L] in
/-- Points are moved with their labels. -/
theorem labelFst_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : P × L) :
    (ContinuousMap.fst : C(P × L, P)) (g • z) = g • (ContinuousMap.fst : C(P × L, P)) z :=
  rfl

variable (P L) in
/-- The classes without their labels. -/
abbrev forgetLabelValue :
    C((labelledClassType (n := n) P L).Value, (structureClassType n P).Value) :=
  classMap ContinuousMap.fst labelFst_smul

variable (P L) in
/-- Forgetting the labels of classes. -/
def forgetClassLabels :
    fieldBord (labelledClassType (n := n) P L) ⟶ fieldBord (structureClassType n P) :=
  fieldBordMap (forgetLabelValue P L) (classMap_isAdmissible _ _)

variable (hfix : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) (l : L), g • l = l)

omit [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L] in
include hfix in
/-- A fixed label is given equivariantly. -/
theorem prodMk_label_smul (w : C(L, L)) (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : P × L) :
    (ContinuousMap.id P).prodMap w (g • z) = g • (ContinuousMap.id P).prodMap w z :=
  Prod.ext rfl ((congrArg w (hfix g z.2)).trans (hfix g (w z.2)).symm)

variable (P) in
/-- The classes with one label. -/
abbrev giveLabelValue (l₀ : L) :
    C((structureClassType n P).Value, (labelledClassType (n := n) P L).Value) :=
  classMap ((ContinuousMap.id P).prodMk (ContinuousMap.const P l₀))
    fun g _ ↦ Prod.ext rfl (hfix g l₀).symm

variable (P) in
/-- Giving every class one label. -/
def giveClassLabel (l₀ : L) :
    fieldBord (structureClassType n P) ⟶ fieldBord (labelledClassType (n := n) P L) :=
  fieldBordMap (giveLabelValue P hfix l₀) (classMap_isAdmissible _ _)

variable {S : Local.Sub (fieldBord (labelledClassType (n := n) P L))}
  {T : Local.Sub (fieldBord (structureClassType n P))}

/-- Forgetting, between two classes. -/
abbrev forgetSubMap (hST : Local.Sub.MapsInto (forgetClassLabels P L) S T) :
    S.toDiagram ⟶ T.toDiagram :=
  Local.Sub.restrictMap (forgetClassLabels P L) S T hST

variable (l₀ : L) (hc : C(I × L, L))

/-- The labels contracted, as a family of maps of classes. -/
def contractLabels : C(I × (labelledClassType (n := n) P L).Value,
    (labelledClassType (n := n) P L).Value) where
  toFun x := classMap ((ContinuousMap.id P).prodMap
      (hc.comp ((ContinuousMap.const L x.1).prodMk (ContinuousMap.id L))))
    (prodMk_label_smul hfix _) x.2
  continuous_toFun := by
    refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_class).continuous_comp_iff.1 ?_
    exact continuous_quotient_mk'.comp (((continuous_fst.comp (continuous_fst.comp
      continuous_snd)).prodMk (hc.continuous.comp (continuous_fst.prodMk (continuous_snd.comp
        (continuous_fst.comp continuous_snd))))).prodMk (continuous_snd.comp continuous_snd))

/-- Contracting the labels keeps admissibility. -/
theorem contractLabels_isAdmissible (t : I) (W : Submodule ℝ (Ambient n))
    (q : (labelledClassType (n := n) P L).Value)
    (hq : (labelledClassType (n := n) P L).IsAdmissible W q) :
    (labelledClassType (n := n) P L).IsAdmissible W (atTime (contractLabels hfix hc) t q) :=
  classMap_isAdmissible ((ContinuousMap.id P).prodMap
    (hc.comp ((ContinuousMap.const L t).prodMk (ContinuousMap.id L))))
    (prodMk_label_smul hfix _) W q hq

variable (h₀ : ∀ l, hc (0, l) = l₀) (h₁ : ∀ l, hc (1, l) = l)
  (hST : Local.Sub.MapsInto (forgetClassLabels P L) S T)
  (hTS : Local.Sub.MapsInto (giveClassLabel P hfix l₀) T S)
  (hS : ∀ {d : Local.Index n} {c : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (labelledClassType P L)).obj d ⊗ Δ[1]).obj c), S.Mem z.1 →
      S.Mem ((deformMap (contractLabels hfix hc) (contractLabels_isAdmissible hfix hc) d).app c z))

include hTS hS h₀ h₁ in
/-- **Forgetting the labels is a weak equivalence** between classes which giving the label and
contracting the labels keep. -/
theorem isWeakEquivalence_forgetSubMap_app (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((forgetSubMap hST).app d) := by
  let v := contractLabels (P := P) hfix hc
  let g := Local.Sub.restrictMap (giveClassLabel P hfix l₀) T S hTS
  let H : S.toDiagram.obj d ⊗ Δ[1] ⟶ S.toDiagram.obj d :=
    { app := fun c ↦ ↾fun z ↦ ⟨((S.ι.app d ▷ Δ[1]) ≫
        deformMap v (contractLabels_isAdmissible hfix hc) d).app c z, hS (z.1.1, z.2) z.1.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
        (NatTrans.naturality_apply ((S.ι.app d ▷ Δ[1]) ≫
          deformMap v (contractLabels_isAdmissible hfix hc) d) f z) }
  refine isWeakEquivalence_of_homotopyInverse ((forgetSubMap hST).app d)
    (g.app d) (HomotopyClass.mk_eq_of_homotopy { h := H, h₀ := ?_, h₁ := ?_, rel := ?_ }) ?_
  · refine SSet.hom_ext fun c ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
    refine (congrArg (fun t : I ↦ v (t, _))
      (show _ = (0 : I) from Subtype.ext (edgeParam_ι₀ z p.2))).trans ?_
    exact (Quotient.inductionOn (value (z.1 : StructuredFamily _ _ _ _) ⟨p, hp'⟩)
      (motive := fun q ↦ v ((0 : I), q) = giveLabelValue P hfix l₀ (forgetLabelValue P L q))
      fun y ↦ congrArg (Quotient.mk _) (Prod.ext (Prod.ext rfl (h₀ y.1.2)) rfl) :)
  · refine SSet.hom_ext fun c ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
    refine (congrArg (fun t : I ↦ v (t, _))
      (show _ = (1 : I) from Subtype.ext (edgeParam_ι₁ z p.2))).trans ?_
    exact (Quotient.inductionOn (value (z.1 : StructuredFamily _ _ _ _) ⟨p, hp'⟩)
      (motive := fun q ↦ v ((1 : I), q) = q)
      fun y ↦ congrArg (Quotient.mk _) (Prod.ext (Prod.ext rfl (h₁ y.1.2)) rfl) :)
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · refine congrArg HomotopyClass.mk (SSet.hom_ext fun c ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
    refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
    exact (Quotient.inductionOn (value (z.1 : StructuredFamily _ _ _ _) ⟨p, hp'⟩)
      (motive := fun q ↦ forgetLabelValue P L (giveLabelValue P hfix l₀ q) = q) fun y ↦ rfl :)

end CobordismProgram
