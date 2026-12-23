import Canon.CobordismLurie.AnyUniverse.Proofs.Semilinear
import Canon.CobordismLurie.Equivariant.Proofs.Invariance
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.HomotopyInverse
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.PulledAction
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.RestrictionFibration

/-!
# Passage to singular complexes on standard simplices

For a principal bundle `P → X` over a CW complex, continuous equivariant families on standard
simplices and equivariant maps of the singular complexes on standard simplices agree. The latter
are compared with the equivariant maps out of the extended singular complex: both are the
equivariant maps out of the pullback of `Sing P` to the extended singular complex of `X`.

## Main results

* `CobordismLurie.TopEq.isWeakEquivalence_of_forall_toSSetObjEquiv`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord CobordismGeneral

noncomputable section

namespace CobordismLurie.TopEq

attribute [local instance] singModObj

variable {G P X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G P]
  [ContinuousSMul G P] [MulAction G Y] [ContinuousSMul G Y]
  [GrpObj (sing G)] [ModObj (sing G) (sing P)] [ModObj (sing G) (sing Y)]

omit [IsTopologicalGroup G] [MulAction G P] [ContinuousSMul G P] [MulAction G Y]
  [ContinuousSMul G Y] [TopologicalSpace Y] [GrpObj (sing G)] [ModObj (sing G) (sing P)] in
/-- The values of a singular simplex of the image under a continuous map. -/
theorem toSSetObjEquiv_map (f : C(P, X)) (c : SimplexCategoryᵒᵖ) (x : (sing P).obj c)
    (z : Simplex c.unop.len) :
    (TopCat.of X).toSSetObjEquiv c ((TopCat.toSSet.map (TopCat.ofHom f)).app c x) z =
      f ((TopCat.of P).toSSetObjEquiv c x z) :=
  rfl

/-- The singular simplices of the bundle over the extended singular simplices of the base. -/
abbrev Lifts (p : C(P, X)) : SSet.{0} :=
  pulled (TopCat.toSSet.map (TopCat.ofHom p)) (extSing.toSing X)

/-- Restriction to standard simplices commutes with a continuous map. -/
theorem toSing_map_app (p : C(P, X)) (c : SimplexCategoryᵒᵖ) (σ : C(ExtSimplex c.unop.len, P)) :
    (TopCat.toSSet.map (TopCat.ofHom p)).app c ((extSing.toSing P).app c σ) =
      (extSing.toSing X).app c (p.comp σ) := by
  refine ((TopCat.of X).toSSetObjEquiv c).injective (ContinuousMap.ext fun z => ?_)
  have e₁ := toSSetObjEquiv_map p c ((extSing.toSing P).app c σ) z
  have e₂ := congrArg p (extSing.toSing_app_apply c σ z)
  have e₃ := extSing.toSing_app_apply c (p.comp σ) z
  exact (e₁.trans e₂).trans e₃.symm

/-- An extended singular simplex of the bundle gives a pair over its image. -/
def toLifts (p : C(P, X)) : ext P ⟶ Lifts p :=
  pulledLift _ _ (extSing.toSing P) (extSing.map p)
    (NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ (toSing_map_app p c)))

variable {π : P → X} (h : IsPrincipalBundle G π)
  (hP : ∀ (c : SimplexCategoryᵒᵖ) (g : (sing G).obj c) (x : (sing P).obj c) z,
    (TopCat.of P).toSSetObjEquiv c (smulApp (sing G) (sing P) g x) z =
      (TopCat.of G).toSSetObjEquiv c g z • (TopCat.of P).toSSetObjEquiv c x z)
  (hY : ∀ (c : SimplexCategoryᵒᵖ) (g : (sing G).obj c) (x : (sing Y).obj c) z,
    (TopCat.of Y).toSSetObjEquiv c (smulApp (sing G) (sing Y) g x) z =
      (TopCat.of G).toSSetObjEquiv c g z • (TopCat.of Y).toSSetObjEquiv c x z)

include h hP in
omit [IsTopologicalGroup G] [ContinuousSMul G P] in
/-- The pointwise action on the singular simplices of a principal bundle is free. -/
theorem isLevelwiseFree_sing : IsLevelwiseFree (sing G) (sing P) := fun c x g g' e => by
  refine ((TopCat.of G).toSSetObjEquiv c).injective (ContinuousMap.ext fun z => ?_)
  have ez := ((hP c g x z).symm.trans
    (congrArg (fun v => (TopCat.of P).toSSetObjEquiv c v z) e)).trans (hP c g' x z)
  have e' : (((TopCat.of G).toSSetObjEquiv c g' z)⁻¹ * (TopCat.of G).toSSetObjEquiv c g z) •
      (TopCat.of P).toSSetObjEquiv c x z = (TopCat.of P).toSSetObjEquiv c x z := by
    rw [mul_smul, ez, inv_smul_smul]
  exact (inv_mul_eq_one.1 (h.eq_one_of_smul_eq e')).symm

include h hP in
omit [IsTopologicalGroup G] [ContinuousSMul G P] in
/-- The pointwise action preserves the image in the base. -/
theorem sing_map_smulApp (c : SimplexCategoryᵒᵖ) (g : (sing G).obj c) (x : (sing P).obj c) :
    (TopCat.toSSet.map (TopCat.ofHom ⟨π, h.continuous⟩)).app c (smulApp (sing G) (sing P) g x) =
      (TopCat.toSSet.map (TopCat.ofHom ⟨π, h.continuous⟩)).app c x :=
  ((TopCat.of X).toSSetObjEquiv c).injective (ContinuousMap.ext fun z =>
    (congrArg π (hP c g x z)).trans (h.map_smul _ _))

/-- The action on the pairs. -/
@[reducible]
def liftsAction : ModObj (sing G) (Lifts ⟨π, h.continuous⟩) :=
  pulledAction _ _ (sing_map_smulApp h hP)

/-- The passage to pairs is semilinear along restriction to standard simplices. -/
theorem isSemilinear_toLifts :
    letI := liftsAction h hP
    IsSemilinear (extSing.toSing G) (toLifts ⟨π, h.continuous⟩) := fun c g σ => by
  refine Subtype.ext (Prod.ext (((TopCat.of P).toSSetObjEquiv c).injective
    (ContinuousMap.ext fun z => ?_)) (ContinuousMap.ext fun t => ?_))
  · refine (extSing.toSing_app_apply c _ z).trans (Eq.trans ?_ (hP c _ _ z).symm)
    exact (congrArg₂ (fun a b => a • b) (extSing.toSing_app_apply c g z)
      (extSing.toSing_app_apply c σ z)).symm
  · exact h.map_smul _ _

omit [ContinuousSMul G P] in
/-- Every pair is a translate of the pair of an extended simplex. -/
theorem exists_translate_toLifts (c : SimplexCategoryᵒᵖ)
    (q : (Lifts ⟨π, h.continuous⟩).obj c) :
    letI := liftsAction h hP
    ∃ (g : (sing G).obj c) (σ : (ext P).obj c),
      smulApp (sing G) (Lifts ⟨π, h.continuous⟩) g ((toLifts ⟨π, h.continuous⟩).app c σ) = q := by
  obtain ⟨σ, hσ⟩ := CobordismLow.exists_extSimplex_lift
    (fun b => let ⟨t, ht, _⟩ := h b; ⟨t, ht⟩) (show C(ExtSimplex c.unop.len, X) from q.1.2)
  obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq h
    (σ.comp (stdSimplexIncl c.unop.len)) ((TopCat.of P).toSSetObjEquiv c q.1.1) fun z => by
      refine (hσ _).trans ?_
      exact ((congrArg (fun v => (TopCat.of X).toSSetObjEquiv c v z) q.2).trans
        (extSing.toSing_app_apply c _ z)).symm
  refine ⟨((TopCat.of G).toSSetObjEquiv c).symm g, σ, Subtype.ext (Prod.ext
    (((TopCat.of P).toSSetObjEquiv c).injective (ContinuousMap.ext fun z => ?_))
    (ContinuousMap.ext hσ))⟩
  refine (hP c _ _ z).trans (Eq.trans ?_ (hg z))
  exact congrArg₂ (fun a b => a • b)
    (congrArg (fun v : C(Simplex c.unop.len, G) => v z) (Equiv.apply_symm_apply _ g))
    (extSing.toSing_app_apply c σ z)

/-- A pair is a translate in a way unique up to the extended singular group. -/
theorem eq_of_translate_toLifts_eq (c : SimplexCategoryᵒᵖ) (g g' : (sing G).obj c)
    (σ σ' : (ext P).obj c) :
    letI := liftsAction h hP
    smulApp (sing G) (Lifts ⟨π, h.continuous⟩) g ((toLifts ⟨π, h.continuous⟩).app c σ) =
        smulApp (sing G) (Lifts ⟨π, h.continuous⟩) g' ((toLifts ⟨π, h.continuous⟩).app c σ') →
      ∃ d : (ext G).obj c, σ' = smulApp (ext G) (ext P) d σ ∧
        g = mulApp (sing G) g' ((extSing.toSing G).app c d) := by
  let := liftsAction h hP
  intro e
  let a : C(ExtSimplex c.unop.len, P) := σ
  let a' : C(ExtSimplex c.unop.len, P) := σ'
  obtain ⟨d, hd⟩ := CobordismLow.exists_continuous_smul_eq h a a' fun t =>
    congrArg (fun v : C(ExtSimplex c.unop.len, X) => v t)
      (congrArg (fun v : (Lifts ⟨π, h.continuous⟩).obj c => v.1.2) e)
  have hd' : σ' = smulApp (ext G) (ext P) d σ := ContinuousMap.ext fun t => (hd t).symm
  refine ⟨d, hd', isLevelwiseFree_sing h hP c ((extSing.toSing P).app c σ) ?_⟩
  have e₁ := congrArg (fun v : (Lifts ⟨π, h.continuous⟩).obj c => v.1.1)
    (e.trans (congrArg (smulApp (sing G) _ g')
      ((congrArg ((toLifts ⟨π, h.continuous⟩).app c) hd').trans
        (isSemilinear_toLifts h hP c d σ))))
  exact e₁.trans (mulApp_smulApp (sing G) (sing P) _ _ _).symm

include hY in
omit [ContinuousSMul G P] [ModObj (sing G) (sing P)] in
/-- The extended singular group acts on the singular simplices through restriction. -/
theorem isSemilinear_sing_id : IsSemilinear (extSing.toSing G) (𝟙 (sing Y)) := fun c g y => by
  refine ((TopCat.of Y).toSSetObjEquiv c).injective (ContinuousMap.ext fun z => ?_)
  refine (toSSetObjEquiv_smulSing G Y c g y z).trans (Eq.trans ?_ (hY c _ y z).symm)
  exact congrArg (fun a => a • _) (extSing.toSing_app_apply c g z).symm

include h hP hY in
/-- **Passage to singular complexes on standard simplices is a weak equivalence**, for a group
and actions on singular simplices that are pointwise and any map with the values of the passage. -/
theorem isWeakEquivalence_of_forall_toSSetObjEquiv [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)]
    (S : stdHom G P Y ⟶ (equivariantHom (sing G) (sing P) (sing Y)).toSSet)
    (hS : ∀ (n : SimplexCategoryᵒᵖ) (f : (stdHom G P Y).obj n) c (b : n ⟶ c)
      (σ : (sing P).obj c) z,
      (TopCat.of Y).toSSetObjEquiv c ((S.app n f).1.app c b σ) z =
        f.1 ((TopCat.of P).toSSetObjEquiv c σ z, simplexMap b.unop z)) :
    IsWeakEquivalence S := by
  let := liftsAction h hP
  let p : C(P, X) := ⟨π, h.continuous⟩
  let fst : Lifts p ⟶ sing P := pulledFst (TopCat.toSSet.map (TopCat.ofHom p)) (extSing.toSing X)
  have : IsModHom (sing G) fst := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl
  have hfree := isLevelwiseFree_sing h hP
  have hpre : IsWeakEquivalence (equivariantPrecompose (G := sing G) fst (sing Y)) :=
    Equivariant.isWeakEquivalence_precompose_of_free hfree
      (fun c (q : (Lifts p).obj c) g g' e =>
        hfree c q.1.1 (congrArg (fun v : (Lifts p).obj c => v.1.1) e)) fst
      (isWeakEquivalence_pulledFst _ _ fun i _ =>
        rlp_monomorphisms_toSing X i (MorphismProperty.monomorphisms.infer_property i))
  have := isIso_restrictAlong_of_translates (toLifts p) (isSemilinear_toLifts h hP)
    (isSemilinear_sing_id hY) (exists_translate_toLifts h hP) (eq_of_translate_toLifts_eq h hP)
  have e : S ≫ equivariantPrecompose (G := sing G) fst (sing Y) ≫
      restrictAlong (toLifts p) (isSemilinear_toLifts h hP) (isSemilinear_sing_id hY) =
        stdSingularMap G P Y := by
    ext n f
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext σ
    refine ((TopCat.of Y).toSSetObjEquiv c).injective (ContinuousMap.ext fun z => ?_)
    refine (hS n f c b ((extSing.toSing P).app c σ) z).trans (Eq.trans ?_
      (stdSingularMap_apply f c b σ z).symm)
    exact congrArg (fun a => f.1 (a, simplexMap b.unop z)) (extSing.toSing_app_apply c σ z)
  exact (hpre.comp (isWeakEquivalence_of_isIso _)).of_comp_right
    (e ▸ isWeakEquivalence_stdSingularMap h)

end CobordismLurie.TopEq
