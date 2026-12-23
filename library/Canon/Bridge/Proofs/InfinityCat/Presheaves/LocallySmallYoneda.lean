import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LeftFibrationClassifier
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Representing
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy

/-!
# The Yoneda embedding of a quasicategory with few simplices on given vertices

A quasicategory `X` in which the simplices with prescribed vertices form small sets has twisted
arrows with small fibres, so it has a Yoneda embedding, whatever the size of its set of objects.
The value of this embedding at `a` has a universal element at `a`, in both variables, and a
functor to spaces is determined up to natural equivalence by having one.

See more: Lurie, *Higher topos theory*, Proposition 4.4.4.5 and Section 5.1.3.

## Main results

* `InfinityFoundations.exists_isYonedaEmbedding_of_hasSmallSimplices`
* `InfinityFoundations.IsYonedaEmbedding.exists_elements`
* `InfinityCat.areNaturallyEquivalent_of_isUniversalArrow_point`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

universe w

noncomputable section

namespace InfinityCat

variable {X : SSet.{w + 1}}

/-- In twisted arrows over fixed ends every vertex of a simplex is one of the two ends. -/
theorem HasSmallSimplices.small_fibre_twistedDiagonal (hX : HasSmallSimplices.{w} X)
    (b : (X.op ⊗ X) _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Small.{w} ((fibre (SSet.twistedDiagonal X) b : SSet.{w + 1}).obj n) := by
  obtain ⟨n⟩ := n
  let v : (Fin ((SimplexCategory.edgewise.obj n).len + 1) → Bool) →
      Fin ((SimplexCategory.edgewise.obj n).len + 1) → X _⦋0⦌ :=
    fun c i ↦ bif c i then SSet.opObjEquiv b.1 else b.2
  have := fun c ↦ hX (op (SimplexCategory.edgewise.obj n)) (v c)
  have hc : ∀ (z : (fibre (SSet.twistedDiagonal X) b : SSet.{w + 1}).obj (op n))
      (i : Fin ((SimplexCategory.edgewise.obj n).len + 1)), ∃ t : Bool,
      X.map (SimplexCategory.const ⦋0⦌ (SimplexCategory.edgewise.obj n) i).op z.1 =
        bif t then SSet.opObjEquiv b.1 else b.2 := by
    intro z i
    obtain ⟨f, hf⟩ := z.2
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := SimplexCategory.exists_copy i
    · refine ⟨true, ?_⟩
      have h := congrArg Prod.fst hf
      change X.map _ z.1 = SSet.opObjEquiv b.1
      refine Eq.trans (?_ : _ = X.map (SimplexCategory.const ⦋0⦌ n a.rev).op
        (SSet.opObjEquiv ((SSet.twistedDiagonal X).app _ z.1).1)) ?_
      · refine Eq.trans ?_ (X.map_comp_apply _ _ _)
        rfl
      · rw [← h]
        refine ((X.map_comp_apply _ _ _).symm.trans ?_)
        refine Eq.trans (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map φ.op (SSet.opObjEquiv b.1))
          (Subsingleton.elim _ (𝟙 _))) ?_
        rw [op_id, Functor.map_id_apply]
    · refine ⟨false, ?_⟩
      have h := congrArg Prod.snd hf
      change X.map _ z.1 = b.2
      refine Eq.trans (?_ : _ = X.map (SimplexCategory.const ⦋0⦌ n a).op
        ((SSet.twistedDiagonal X).app _ z.1).2) ?_
      · refine Eq.trans ?_ (X.map_comp_apply _ _ _)
        rfl
      · rw [← h]
        refine ((X.map_comp_apply _ _ _).symm.trans ?_)
        refine Eq.trans (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map φ.op b.2)
          (Subsingleton.elim _ (𝟙 _))) ?_
        rw [op_id, Functor.map_id_apply]
  choose c hc using hc
  exact small_of_injective (β := Σ c, {σ : X.obj (op (SimplexCategory.edgewise.obj n)) //
      ∀ i, X.map (SimplexCategory.const ⦋0⦌ (SimplexCategory.edgewise.obj n) i).op σ = v c i})
    (f := fun z ↦ ⟨c z, z.1, hc z⟩) fun z z' h ↦ Subtype.ext (congrArg (fun s ↦ s.2.1) h)

/-- Diagrams of spaces have colimits along a vertex of a simplicial set with few simplices on
prescribed vertices. -/
theorem HasSmallSimplices.hasColimitsAlong_point (hX : HasSmallSimplices.{w} X) (x : X _⦋0⦌)
    (F : (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w}) :
    KanExtensions.HasColimitsAlong (SSet.const x) F := fun d ↦ by
  have : ∀ n, Small.{w} ((Δ[0] : SSet.{w + 1}).obj n) := fun n ↦
    small_map SSet.stdSimplex.objEquiv
  obtain ⟨k, e, hk, he⟩ := hasColimitsOfShape_kanComplexNerve
    (small_baseChange_slice (SSet.const x) hX d) (KanExtensions.commaProj (SSet.const x) d ≫ F)
  exact ⟨k, e, hk.trans (Category.assoc _ _ _), isColimitCocone_iff_isColimitCylinder.1 he⟩

/-- **Corepresented functors are unique.**  Two functors to spaces with universal elements at the
same object are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isUniversalArrow_point [SSet.Quasicategory X]
    (hX : HasSmallSimplices.{w} X) {f g : X ⟶ SSet.kanComplexNerve.{w}} {a : X _⦋0⦌}
    {η : SSet.Edge SSet.kanComplexNerve.point (f.app _ a)} (hη : IsUniversalArrow f η)
    {θ : SSet.Edge SSet.kanComplexNerve.point (g.app _ a)} (hθ : IsUniversalArrow g θ) :
    AreNaturallyEquivalent f g := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} := SSet.quasicategory_kanComplexNerve
  obtain ⟨_, -, hψ⟩ := exists_universalArrow_evalAt_of_isUniversalArrow a f η hη
    (hX.hasColimitsAlong_point a) fun d χ hχ ↦ isColimitCylinder_of_isWeakEquivalence_points _ _
      χ rfl ((HigherCat.Bridge.isWeakEquivalence_iff χ).1 hχ)
  obtain ⟨_, -, hψ'⟩ := exists_universalArrow_evalAt_of_isUniversalArrow a g θ hθ
    (hX.hasColimitsAlong_point a) fun d χ hχ ↦ isColimitCylinder_of_isWeakEquivalence_points _ _
      χ rfl ((HigherCat.Bridge.isWeakEquivalence_iff χ).1 hχ)
  obtain ⟨γ, hγ⟩ := hψ.exists_isInvertibleEdge hψ'
  have hi := (CoreKan.isInvertibleEdge_iff_isIso γ).1 hγ
  exact areNaturallyEquivalent_iff_natEquiv.2
    ⟨@asIso _ _ _ _ (SSet.Truncated.HomotopyCategory.homMk γ.toTruncated) hi⟩

end InfinityCat

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} [SSet.Quasicategory C]

/-- A quasicategory with few simplices on prescribed vertices has a Yoneda embedding. -/
theorem exists_isYonedaEmbedding_of_hasSmallSimplices (hC : HasSmallSimplices.{w} C) :
    ∃ j : C ⟶ SSet.presheaves.{w} C, IsYonedaEmbedding j := by
  have : SSet.Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : SSet.Quasicategory (C.op ⊗ C) := SSet.quasicategory_tensor
  have : ∀ b n, Small.{w} ((fibre (SSet.twistedDiagonal C) b : SSet.{w + 1}).obj n) :=
    hC.small_fibre_twistedDiagonal
  obtain ⟨F, hF⟩ := exists_isClassifiedBySpaces_of_small_fibre (SSet.twistedDiagonal C)
    (SSet.leftFibrations_twistedDiagonal C)
  refine ⟨curry F, ?_⟩
  rwa [IsYonedaEmbedding, adjointFunctor, evaluation, ← uncurry_eq, uncurry_curry]

/-- A Yoneda embedding gives every twisted arrow `t` an element of the value of its adjoint at
the ends of `t`, naturally in `t`; that of the identity of `a` is universal both for the functor
corepresented by `a` and for the presheaf of `a`. -/
theorem IsYonedaEmbedding.exists_elements {j : C ⟶ SSet.presheaves.{w} C}
    (hj : IsYonedaEmbedding j) :
    ∃ el : ∀ t : (SSet.edgewiseSubdivision.obj C) _⦋0⦌, SSet.Edge SSet.kanComplexNerve.point
        ((adjointFunctor j).app _ ((SSet.twistedDiagonal C).app _ t)),
      (∀ {t t' : (SSet.edgewiseSubdivision.obj C) _⦋0⦌} (e : SSet.Edge t t'),
        SSet.Truncated.HomotopyCategory.homMk (el t).toTruncated ≫
            SSet.Truncated.HomotopyCategory.homMk
              ((e.map (SSet.twistedDiagonal C)).map (adjointFunctor j)).toTruncated =
          SSet.Truncated.HomotopyCategory.homMk (el t').toTruncated) ∧
      ∀ a : C.op _⦋0⦌,
        (∃ η : SSet.Edge SSet.kanComplexNerve.point
            ((j ≫ SSet.evalAt SSet.kanComplexNerve.{w} a).app _ (SSet.opObjEquiv a)),
          η.edge = (el (SSet.TwistedArrow.idArrow (SSet.opObjEquiv a))).edge ∧
            IsUniversalArrow (j ≫ SSet.evalAt SSet.kanComplexNerve.{w} a) η) ∧
        ∃ θ : SSet.Edge SSet.kanComplexNerve.point
            ((SSet.homOfVertex (j.app _ (SSet.opObjEquiv a))).app _ a),
          θ.edge = (el (SSet.TwistedArrow.idArrow (SSet.opObjEquiv a))).edge ∧
            IsUniversalArrow (SSet.homOfVertex (j.app _ (SSet.opObjEquiv a))) θ := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} := SSet.quasicategory_kanComplexNerve
  have : SSet.Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨hl, χ, hχ⟩ := hj
  let V : SSet.edgewiseSubdivision.obj C ⟶ altSliceUnder SSet.kanComplexNerve.point.{w} :=
    χ ≫ Limits.pullback.snd _ _
  have hV : V ≫ altSlice.forget _ = SSet.twistedDiagonal C ≫ adjointFunctor j := by
    rw [← hχ.1]
    exact (Category.assoc _ _ _).trans
      ((congrArg (χ ≫ ·) Limits.pullback.condition.symm).trans (Category.assoc _ _ _).symm)
  let el : ∀ t : (SSet.edgewiseSubdivision.obj C) _⦋0⦌, SSet.Edge SSet.kanComplexNerve.point
      ((adjointFunctor j).app _ ((SSet.twistedDiagonal C).app _ t)) := fun t ↦
    SSet.Edge.mk (SSet.yonedaEquiv (altSliceUnder.edge (V.app _ t)))
      ((δ_yonedaEquiv_eq_app _ 1).trans (altSliceUnder.edge_app_zero _))
      (((δ_yonedaEquiv_eq_app _ 0).trans (altSliceUnder.forget_app _).symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hV _) t))
  refine ⟨el, fun {t t'} e ↦ ?_, fun a ↦ ?_⟩
  · let E := altSlice.eval SSet.kanComplexNerve.point.{w}
    let τ := e.map V
    have key : ∀ {q₀ q₁ : altSliceUnder SSet.kanComplexNerve.point.{w} ⟶
        SSet.kanComplexNerve.{w}} (h₀ : SSet.ι₀ ≫ E = q₀) (h₁ : SSet.ι₁ ≫ E = q₁),
        SSet.Truncated.HomotopyCategory.homMk (componentEdge E h₀ h₁ (V.app _ t)).toTruncated ≫
            SSet.Truncated.HomotopyCategory.homMk (τ.map q₁).toTruncated =
          SSet.Truncated.HomotopyCategory.homMk (τ.map q₀).toTruncated ≫
            SSet.Truncated.HomotopyCategory.homMk
              (componentEdge E h₀ h₁ (V.app _ t')).toTruncated := by
      rintro q₀ q₁ rfl rfl
      exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨homotopyLower E τ⟩).trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨homotopyUpper E τ⟩).symm
    have hel : ∀ t, (el t).edge =
        (componentEdge E altSlice.ι₀_eval altSlice.ι₁_eval (V.app _ t)).edge := fun t ↦
      (congrArg SSet.yonedaEquiv (altSliceUnder.edge_eq_eval _)).trans (component_eq_app_σ E _)
    refine (homMk_comp_eq_of_edge_eq (key altSlice.ι₀_eval altSlice.ι₁_eval) (hel t) ?_
      (c₁ := SSet.Edge.id _) ?_ (hel t')).trans ((congrArg (· ≫ _)
        (SSet.Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hV (op ⦋1⦌)) e.edge).symm
    · exact congrArg (fun φ ↦ SSet.kanComplexNerve.{w}.map φ SSet.kanComplexNerve.point.{w})
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · have key : ∀ {D : SSet.{w + 1}} [SSet.Quasicategory D] (f : D ⟶ SSet.kanComplexNerve.{w})
        (d : D _⦋0⦌) (t : (SSet.edgewiseSubdivision.obj C) _⦋0⦌)
        (h : (d, V.app _ t) ∈ (SSet.baseChange.complex (altSlice.forget
          (SSet.const SSet.kanComplexNerve.point.{w} :
            (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w})) f).obj (op ⦋0⦌)),
        IsStronglyInitial (X := SSet.baseChange.complex (altSlice.forget _) f) ⟨_, h⟩ →
        ∃ η : SSet.Edge SSet.kanComplexNerve.point (f.app _ d),
          η.edge = (el t).edge ∧ IsUniversalArrow f η := by
      intro D _ f d t h hd
      exact ⟨SSet.Edge.mk (SSet.yonedaEquiv (altSliceUnder.edge (V.app _ t)))
          ((δ_yonedaEquiv_eq_app _ 1).trans (altSliceUnder.edge_app_zero _))
          (((δ_yonedaEquiv_eq_app _ 0).trans (altSliceUnder.forget_app _).symm).trans h.symm),
        rfl, isUniversalArrow_of_isStronglyInitial (SSet.baseChange.isPullback _ f) hd
          (altSliceUnder.yonedaEquiv_edge_snd f ⟨_, h⟩)⟩
    obtain ⟨hm, hi⟩ := isStronglyInitial_classified_source hl hχ a
    obtain ⟨hm', hi'⟩ := isStronglyInitial_classified_target hl hχ a
    exact ⟨key _ _ _ hm hi, key _ _ _ hm' hi'⟩

end InfinityFoundations
