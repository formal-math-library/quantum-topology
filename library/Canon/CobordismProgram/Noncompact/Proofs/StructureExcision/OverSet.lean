import Canon.CobordismLow.Structured.Proofs.Assembly.BaseCases
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ClassMaps
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Over
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.Retract

/-!
# The comparison over the empty set and over contractible sets with a section

Over a subset of the base both sides of the comparison are those of the part of the bundle over
the subset.  So it is a levelwise weak equivalence over a contractible set with a section, where
that part retracts equivariantly onto one orbit, and local over the empty set.

## Main results

* `CobordismProgram.isPointProperty_classProperty_comap`: conditions pull back along maps of
  points.
* `CobordismProgram.isLocal_classOverMap_of_contractible`, `isLocal_classOverMap_empty`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow CobordismGeneral
open CobordismLow.Opens (fieldBord fieldBordMap mapValue value valueSub)

noncomputable section

namespace CobordismProgram

attribute [local instance] labelledModObj labelledIsModHom

variable {n : ℕ} {L P X : Type} [TopologicalSpace L] [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]

/-- The pullback of a condition at points along a map of values is one. -/
theorem isPointProperty_comap {D E : FieldType n} (v : C(D.Value, E.Value))
    (hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x)) {Q : Tower.PointProperty E}
    (hQ : Tower.IsPointProperty Q) {Q' : Tower.PointProperty D}
    (h : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total),
      Q' σ p ↔ Q (mapValue v σ fun q ↦ hv _ _ ((σ.str : TangentField D _).isAdmissible q)) p) :
    Tower.IsPointProperty Q' where
  congr {m m' k k' a b σ τ p q} hp := by
    rw [h, h]
    exact hQ.congr ⟨hp.fst_eq, hp.mem_iff, fun z hz hz' ↦ congrArg v (hp.value_eq z hz hz')⟩
  isOpen {m k a} σ := by
    simp only [h]
    exact hQ.isOpen (mapValue v σ fun q ↦ hv _ _ ((σ.str : TangentField D _).isAdmissible q))

variable {R : FrameCondition n L} (hR : IsRotationStable R)
  (hF : Tower.IsPointProperty (frameProperty R))
  (hC : Tower.IsPointProperty (classProperty (P := P) R))
  {P' : Type} [TopologicalSpace P'] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P']
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P'] (c : C(P', P))
  (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) x, c (g • x) = g • c x)

include hR hC hc in
/-- A stable condition on classes over a space gives one over a space mapping to it. -/
theorem isPointProperty_classProperty_comap :
    Tower.IsPointProperty (classProperty (P := P') R) :=
  isPointProperty_comap (classValueMap L c hc) (isAdmissible_classValueMap c hc) hC
    fun σ p ↦ (classProperty_mapValue c hc hR σ _ p).symm

variable {π : C(P, X)} (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)
  (S : Set X)

/-- The orbits of the part over a subset, among all orbits. -/
def partOrbitsMap :
    labelledOrbits (overSet π hπ S) hR hF ⟶ labelledOrbits P hR hF :=
  letI := frameSubModObj hR hF
  haveI := frameSubIsModHom hR hF
  haveI : ∀ d, IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((𝟙 (Tower.pointSub hF).toDiagram : _ ⟶ _).app d) := fun _ ↦ isModHom_id
  haveI : IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      (extSing.map (inclPoint (overSet π hπ S))) :=
    (isModHom_iff_smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ _ _).2
      fun _ _ _ ↦ rfl
  PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
    (𝟙 (Tower.pointSub hF).toDiagram) (extSing.map (inclPoint (overSet π hπ S)))

/-- The orbits of the part over a subset lie over it. -/
theorem mem_labelledOrbitsOver_partOrbitsMap {d : Local.Index n} {l : SimplexCategoryᵒᵖ}
    (z : ((labelledOrbits (overSet π hπ S) hR hF).obj d).obj l) :
    (labelledOrbitsOver π hR hF (extSub S)).Mem
      (((partOrbitsMap hR hF hπ S).app d).app l z) := by
  induction z using Quot.ind with
  | _ w => exact ⟨w.1, _, rfl, fun s ↦
      ((show C(extSimplexTop.obj l.unop, overSet π hπ S) from w.2) s).2⟩

/-- The orbits over a subset are the orbits of the part over it. -/
theorem isIso_lift_partOrbitsMap :
    IsIso (Local.Sub.lift (partOrbitsMap hR hF hπ S) (labelledOrbitsOver π hR hF (extSub S))
      (mem_labelledOrbitsOver_partOrbitsMap hR hF hπ S)) := by
  let _ := frameSubModObj hR hF
  have := frameSubIsModHom hR hF
  refine Local.Sub.isIso_lift _ _ _ (fun {d l} z w h ↦ ?_) fun {d l} v hv ↦ ?_
  · induction z using Quot.ind with
    | _ z => induction w using Quot.ind with
      | _ w =>
        obtain ⟨x, u⟩ := z
        obtain ⟨y, u'⟩ := w
        let a : C(extSimplexTop.obj l.unop, overSet π hπ S) := u
        let b : C(extSimplexTop.obj l.unop, overSet π hπ S) := u'
        obtain ⟨g, hg⟩ : ∃ g, ((y, (inclPoint (overSet π hπ S)).comp b) :
            ((Tower.pointSub hF).toDiagram.obj d).obj l × (extComplex P).obj l) =
            (smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) _ g x,
              smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (extComplex P) g
                ((inclPoint (overSet π hπ S)).comp a)) :=
          PairOrbit.rel_of_mk_eq h
        refine Quot.sound ⟨g, Prod.ext (Prod.ext_iff.1 hg).1 ?_⟩
        exact ContinuousMap.ext fun s ↦ Subtype.ext
          (DFunLike.congr_fun (show (inclPoint (overSet π hπ S)).comp b =
            (⟨fun s ↦
              ((show C(extSimplexTop.obj l.unop, Matrix.orthogonalGroup (Fin n) ℝ) from g) s) •
              (inclPoint (overSet π hπ S)) (a s),
              (show C(extSimplexTop.obj l.unop, Matrix.orthogonalGroup (Fin n) ℝ) from
                g).continuous.smul
                ((inclPoint (overSet π hπ S)).comp a).continuous⟩ :
              C(extSimplexTop.obj l.unop, P)) from (Prod.ext_iff.1 hg).2) s)
  · obtain ⟨x, u, rfl, hu⟩ := hv
    refine ⟨Quot.mk _ (x, (⟨fun s ↦ ⟨(show C(extSimplexTop.obj l.unop, P) from u) s, hu s⟩,
      Continuous.subtype_mk (show C(extSimplexTop.obj l.unop, P) from u).continuous _⟩ :
        C(extSimplexTop.obj l.unop, overSet π hπ S))), rfl⟩

/-- The property of lying over the subset, on classes. -/
abbrev liesOver (y : (labelledClassType (n := n) P L).Value) : Prop :=
  classBase (labelBase L π) (labelBase_smul hπ) y ∈ S

/-- Classes of the part over the subset lie over it. -/
theorem liesOver_classValueMap (x : (labelledClassType (n := n) (overSet π hπ S) L).Value) :
    liesOver hπ S (classValueMap L (inclPoint (overSet π hπ S))
      (inclPoint_smul (overSet π hπ S)) x) := by
  induction x using Quotient.inductionOn with | _ z =>
  exact z.1.1.2

/-- Classes over the subset come from the part over it. -/
theorem mem_range_of_liesOver (y : (labelledClassType (n := n) P L).Value)
    (hy : liesOver hπ S y) : y ∈ range (classValueMap L (inclPoint (overSet π hπ S))
      (inclPoint_smul (overSet π hπ S))) := by
  induction y using Quotient.inductionOn with | _ z =>
  exact ⟨Quotient.mk _ ((⟨z.1.1, hy⟩, z.1.2), z.2), rfl⟩

include hR in
/-- **The comparison over a subset is that of the part over it**, up to isomorphisms. -/
theorem exists_isIso_comp_classWholeMap (d : Local.Index n) :
    ∃ (hA : Tower.IsPointProperty (classProperty (P := overSet π hπ S) R))
      (u : (labelledOrbits (overSet π hπ S) hR hF).obj d ⟶
        (labelledOrbitsOver π hR hF (extSub S)).toDiagram.obj d)
      (v : (Tower.pointSub hA).toDiagram.obj d ⟶ (classesOverSub hπ hC S).toDiagram.obj d),
      IsIso u ∧ IsIso v ∧ u ≫ (classOverMap hπ hR hF hC S).app d =
        (classWholeMap hR hF hA).app d ≫ v := by
  let c := inclPoint (overSet π hπ S)
  let hc := inclPoint_smul (overSet π hπ S)
  have hA := isPointProperty_classProperty_comap hR hC c hc
  let all := Local.Sub.inter (Tower.pointSub hA)
    (valueSub _ fun x ↦ liesOver hπ S (classValueMap L c hc x))
  let toAll : (Tower.pointSub hA).toDiagram ⟶ all.toDiagram :=
    Local.Sub.lift (Tower.pointSub hA).ι all fun z ↦
      ⟨z.2, fun p ↦ liesOver_classValueMap hπ S _⟩
  have : IsIso toAll := ⟨Local.Sub.homOfLE (Local.Sub.inter_le_left _ _), rfl, rfl⟩
  have := isIso_classLift c hc hR hA hC (liesOver hπ S) IsEmbedding.subtypeVal
    (mem_range_of_liesOver hπ S)
  have := isIso_lift_partOrbitsMap hR hF hπ S
  have hv : IsIso ((toAll ≫ classLift c hc hR hA hC (liesOver hπ S)).app d) := inferInstance
  refine ⟨hA, (Local.Sub.lift (partOrbitsMap hR hF hπ S) _
      (mem_labelledOrbitsOver_partOrbitsMap hR hF hπ S)).app d,
    (toAll ≫ classLift c hc hR hA hC (liesOver hπ S)).app d, inferInstance, hv, ?_⟩
  ext l z
  induction z using Quot.ind with
  | _ z => rfl

/-- **Over a contractible set with a section** the comparison is local. -/
theorem isLocal_classOverMap_of_contractible
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) (hS : ContractibleSpace S)
    (hsec : ∃ s : S → P, Continuous s ∧ ∀ x, π (s x) = x) :
    Local.IsLocal (classOverMap h.map_smul hR hF hC S) := by
  obtain ⟨s, hs, hsπ⟩ := hsec
  obtain ⟨p₀, φ, H, hφ, h₁, hH, hH₀, hH₁⟩ :=
    exists_retraction_of_contractible (overSet π h.map_smul S) h (fun _ ↦ Iff.rfl) hs hsπ
  refine Local.isLocal_of_levelwise fun d ↦ ?_
  obtain ⟨hA, u, v, hu, hv, e⟩ := exists_isIso_comp_classWholeMap hR hF hC h.map_smul S d
  refine (isWeakEquivalence_of_isIso u).of_comp_left ?_
  rw [e]
  exact (isWeakEquivalence_classWholeMap_of_retraction hR hF hA φ hφ h₁ H hH hH₀ hH₁ d).comp
    (isWeakEquivalence_of_isIso v)

/-- **Over the empty set** the comparison is local. -/
theorem isLocal_classOverMap_empty : Local.IsLocal (classOverMap hπ hR hF hC (∅ : Set X)) := by
  let c := inclPoint (overSet π hπ (∅ : Set X))
  let hc := inclPoint_smul (overSet π hπ (∅ : Set X))
  have hA := isPointProperty_classProperty_comap hR hC c hc
  let all := Local.Sub.inter (Tower.pointSub hA)
    (valueSub _ fun x ↦ liesOver hπ ∅ (classValueMap L c hc x))
  have : IsEmpty (labelledClassType (n := n) (overSet π hπ (∅ : Set X)) L).Value :=
    ⟨fun v ↦ Quotient.inductionOn (motive := fun _ ↦ False) v fun z ↦ z.1.1.2⟩
  have : IsIso all.ι :=
    ⟨Local.Sub.lift (𝟙 _) all fun z ↦ ⟨fun p ↦ isEmptyElim (value
        (z : StructuredFamily (fieldStructure
          (labelledClassType (n := n) (overSet π hπ (∅ : Set X)) L)) _ _ _) p),
      fun p ↦ liesOver_classValueMap hπ ∅ _⟩, rfl, rfl⟩
  have := isIso_classLift c hc hR hA hC (liesOver hπ ∅) IsEmbedding.subtypeVal
    (mem_range_of_liesOver hπ ∅)
  let Z : all.toDiagram ⟶ (classesOverSub hπ hC (∅ : Set X)).toDiagram :=
    classLift c hc hR hA hC (liesOver hπ ∅)
  have : IsIso Z := this
  let α := classOverMap hπ hR hF hC (∅ : Set X)
  have hL : ∀ d l, IsEmpty
      (((labelledOrbitsOver π hR hF (extSub (∅ : Set X))).toDiagram.obj d).obj l) :=
    fun d l ↦ ⟨fun ⟨_, _, _, _, hu⟩ ↦ hu (ExtSimplex.vertex 0)⟩
  have e : α = (α ≫ inv Z ≫ all.ι) ≫ inv all.ι ≫ Z := by simp
  show Local.IsLocal α
  rw [e]
  exact (isLocal_fieldBord_of_isEmpty _ hL).comp (Local.isLocal_of_isIso _)

end CobordismProgram
