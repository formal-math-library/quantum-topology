import Canon.CobordismLurie.TopologicalEquivariant.Proofs.CellSection
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.Comparisons
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.DiscExtension
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.Hat
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.PathLift
import Canon.Lemmas.CobordismProgram.Realization.ChainWeights
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Passage to singular complexes on equivariant maps has a homotopy inverse

For a principal bundle over a CW complex, an equivariant section of the paths that end over the
realisation of the singular complex of the base turns simplicial equivariant maps into continuous
ones. The motion along the paths, and along an equivariant homotopy between the constant paths of
the simplices and those of the section, show that this is a homotopy inverse of the passage to
singular complexes.

## Main results

* `CobordismLurie.TopEq.isWeakEquivalence_singularEquivariantMap_of_isPrincipalBundle`
* `CobordismLurie.TopEq.isWeakEquivalence_stdSingularMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismLurie.TopEq

attribute [local instance] singModObj isModHom_toSing

/-- The time of a parameter in a simplex of the interval. -/
def timeOf {n : SimplexCategoryᵒᵖ} (i : (Δ[1] : SSet.{0}).obj n) :
    C(Simplex n.unop.len, unitInterval) :=
  (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval)).comp
    (simplexMap (SSet.stdSimplex.objEquiv i))

/-- The times are natural. -/
theorem timeOf_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (i : (Δ[1] : SSet.{0}).obj n)
    (x : Simplex m.unop.len) :
    timeOf ((Δ[1] : SSet.{0}).map θ i) x = timeOf i (simplexMap θ.unop x) :=
  congrArg stdSimplexHomeomorphUnitInterval (simplexMap_comp θ.unop (SSet.stdSimplex.objEquiv i) x)

/-- The time at the start is zero. -/
theorem timeOf_zero {n : SimplexCategoryᵒᵖ} (x : Simplex n.unop.len) :
    timeOf (SSet.stdSimplex.const 1 0 n : (Δ[1] : SSet.{0}).obj n) x = 0 := by
  refine Subtype.ext ?_
  exact CobordismProgram.Realization.map_apply_eq_zero (fun _ ↦ (0 : Fin 2)) x
    fun _ h ↦ absurd h (by decide)

/-- The time at the end is one. -/
theorem timeOf_one {n : SimplexCategoryᵒᵖ} (x : Simplex n.unop.len) :
    timeOf (SSet.stdSimplex.const 1 1 n : (Δ[1] : SSet.{0}).obj n) x = 1 := by
  refine Subtype.ext ?_
  change stdSimplex.map (fun _ ↦ (1 : Fin 2)) x 1 = 1
  rw [CobordismProgram.Realization.map_apply_eq_sum, ← stdSimplex.sum_eq_one x]
  simp

section Assembly

variable {G P X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G P] [ContinuousSMul G P] [MulAction G Y]
  [ContinuousSMul G Y] {π : P → X} (h : IsPrincipalBundle G π)

/-- The continuous extension of a simplex of simplicial equivariant maps. -/
def hat {n : SimplexCategoryᵒᵖ} (a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n) :
    C(Pulled π × Simplex n.unop.len, Y) :=
  (exists_isHat h a).choose

/-- Its values. -/
theorem isHat_hat {n : SimplexCategoryᵒᵖ}
    (a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n) :
    IsHat h.continuous a (hat h a) :=
  (exists_isHat h a).choose_spec.1

/-- It is equivariant. -/
theorem hat_smul {n : SimplexCategoryᵒᵖ}
    (a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n) (g : G) (q q' : Pulled π)
    (t : Simplex n.unop.len) (h₁ : q'.1.1 = q.1.1) (h₂ : q'.1.2 = g • q.1.2) :
    hat h a (q', t) = g • hat h a (q, t) :=
  (exists_isHat h a).choose_spec.2 g q q' t h₁ h₂

/-- It is natural. -/
theorem hat_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n) :
    hat h ((equivariantHom (ext G) (ext P) (sing Y)).toSSet.map θ a) =
      (hat h a).comp ((ContinuousMap.id _).prodMap (simplexMap θ.unop)) := by
  refine hat_ext h (fun g q q' t h₁ h₂ => hat_smul h _ g q q' t h₁ h₂)
    (fun g q q' t h₁ h₂ => hat_smul h a g q q' _ h₁ h₂) (isHat_hat h _) ?_
  intro c b σ z q h₁ h₂
  refine Eq.trans ?_ (isHat_hat h a c (θ ≫ b) σ z q h₁ h₂)
  exact congrArg (fun t => hat h a (q, t)) (simplexMap_comp b.unop θ.unop z).symm

omit h in
/-- The values of the passage to singular complexes on standard simplices. -/
theorem stdSingularMap_apply {n : SimplexCategoryᵒᵖ} (f : (stdHom G P Y).obj n)
    (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (σ : C(ExtSimplex c.unop.len, P))
    (z : Simplex c.unop.len) :
    (TopCat.of Y).toSSetObjEquiv c (((stdSingularMap G P Y).app n f).1.app c b σ) z =
      f.1 (σ (ExtSimplex.ofStdSimplex z), simplexMap b.unop z) :=
  congrArg (fun k : C(Simplex c.unop.len, Y) => k z)
    (((TopCat.of Y).toSSetObjEquiv c).apply_symm_apply
      (f.1.comp ((σ.comp (stdSimplexIncl c.unop.len)).prodMk (simplexMap b.unop))))

/-- The continuous extension of a family that comes from a continuous one. -/
theorem hat_stdSingularMap {n : SimplexCategoryᵒᵖ} (f : (stdHom G P Y).obj n) (q : Pulled π)
    (t : Simplex n.unop.len) :
    hat h ((stdSingularMap G P Y).app n f) (q, t) = f.1 (q.1.2, t) := by
  let f' : C(Pulled π × Simplex n.unop.len, Y) :=
    f.1.comp (((⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩ :
      C(Pulled π, P))).prodMap (ContinuousMap.id _))
  have e : hat h ((stdSingularMap G P Y).app n f) = f' := by
    refine hat_ext h (fun g q q' t h₁ h₂ => hat_smul h _ g q q' t h₁ h₂)
      (fun g q q' t _ h₂ => ?_) (isHat_hat h _) fun c b σ z q _ h₂ => ?_
    · exact (congrArg (fun p => f.1 (p, t)) h₂).trans (f.2 g _ t)
    · refine (congrArg (fun p => f.1 (p, simplexMap b.unop z)) h₂).trans ?_
      exact (stdSingularMap_apply f c b σ z).symm
  exact congrArg (fun k : C(Pulled π × Simplex n.unop.len, Y) => k (q, t)) e

/-- The translate of a path over a marked point. -/
def smulPath (g : G) (w : PathsOver π) : PathsOver π :=
  ⟨(w.1.1, ⟨fun t => g • w.1.2 t, w.1.2.continuous.const_smul g⟩),
    (h.map_smul g _).trans w.2⟩

/-- The group acts on the paths over marked points. -/
@[reducible]
def pathsOverAction : MulAction G (PathsOver π) where
  smul := smulPath h
  one_smul _ := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => one_smul G _))
  mul_smul g g' _ := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => mul_smul g g' _))

omit [IsTopologicalGroup G] in
/-- The action on the paths is continuous. -/
theorem continuousSMul_pathsOver :
    letI := pathsOverAction h
    ContinuousSMul G (PathsOver π) := by
  let := pathsOverAction h
  refine ⟨Continuous.subtype_mk ((continuous_fst.comp
    (continuous_subtype_val.comp continuous_snd)).prodMk ?_) _⟩
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact (continuous_fst.comp continuous_fst).smul (continuous_eval.comp
    (((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst))).prodMk continuous_snd)))

include h in
/-- The start of a path is a weak equivalence of singular complexes. -/
theorem isWeakEquivalence_sing_start :
    IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom (PathsOver.start π))) := by
  obtain ⟨g, hg, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary
    (TopCat.toSSet.map (TopCat.ofHom (PathsOver.start π)))
    fun k => hasLiftingProperty_boundary_of_disc_lift _ (fun _ p w hw =>
      exists_pathsOver_extension h p w hw) k
  exact isWeakEquivalence_of_homotopyInverse _ g (HomotopyClass.mk_eq_of_homotopy H)
    (congrArg HomotopyClass.mk hg)

/-- The path at a simplex of the bundle with the characteristic marked point, constant at the
simplex. -/
def charPath {c : SimplexCategoryᵒᵖ} (σ : C(ExtSimplex c.unop.len, P)) :
    C(Simplex c.unop.len, PathsOver π) :=
  ⟨fun z => ⟨(SSet.toTopSimplexMap (X := ext X) (n := c.unop)
      ((⟨π, h.continuous⟩ : C(P, X)).comp σ) z,
      ContinuousMap.const unitInterval (σ (ExtSimplex.ofStdSimplex z))),
      (realisationMap_simplex X ((⟨π, h.continuous⟩ : C(P, X)).comp σ) z).symm⟩,
    Continuous.subtype_mk ((SSet.toTopSimplexMap (X := ext X) (n := c.unop) _).continuous.prodMk
      (ContinuousMap.continuous_const'.comp (σ.continuous.comp
        (stdSimplexIncl c.unop.len).continuous))) _⟩

omit [IsTopologicalGroup G] [ContinuousSMul G P] in
/-- The paths are natural in the simplex. -/
theorem charPath_map {c d : SimplexCategoryᵒᵖ} (θ : c ⟶ d) (σ : C(ExtSimplex c.unop.len, P))
    (z : Simplex d.unop.len) :
    charPath h (σ.comp (extSimplexMap θ.unop)) z = charPath h σ (simplexMap θ.unop z) :=
  Subtype.ext (Prod.ext
    (SSet.toTopSimplexMap_map (X := ext X) θ.unop ((⟨π, h.continuous⟩ : C(P, X)).comp σ) z)
    (ContinuousMap.ext fun _ => congrArg σ (extSimplexMap_ofStdSimplex θ.unop z)))

omit [IsTopologicalGroup G] in
/-- The paths are equivariant. -/
theorem charPath_smul {c : SimplexCategoryᵒᵖ} (g : C(ExtSimplex c.unop.len, G))
    (σ : C(ExtSimplex c.unop.len, P)) (z : Simplex c.unop.len) :
    charPath h (extSing.smulSimplex G P g σ) z =
      smulPath h (g (ExtSimplex.ofStdSimplex z)) (charPath h σ z) :=
  Subtype.ext (Prod.ext
    (congrArg (fun τ => SSet.toTopSimplexMap (X := ext X) (n := c.unop) τ z)
      (ContinuousMap.ext fun s => h.map_smul (g s) (σ s)))
    rfl)

/-- The family of these paths, as a simplicial equivariant map. -/
def charVertex :
    letI := pathsOverAction h
    letI := continuousSMul_pathsOver h
    (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋0⦌ :=
  letI := pathsOverAction h
  letI := continuousSMul_pathsOver h
  ⟨{ app := fun c _ => ↾fun σ => ((TopCat.of (PathsOver π)).toSSetObjEquiv c).symm (charPath h σ)
     naturality := fun {c d} θ b => by
      apply ConcreteCategory.hom_ext
      intro σ
      apply ((TopCat.of (PathsOver π)).toSSetObjEquiv d).injective
      refine ContinuousMap.ext fun z => ?_
      exact (congrArg (fun k : C(Simplex d.unop.len, PathsOver π) => k z)
        (((TopCat.of (PathsOver π)).toSSetObjEquiv d).apply_symm_apply
          (charPath h ((σ : C(ExtSimplex c.unop.len, P)).comp (extSimplexMap θ.unop))))).trans
        ((charPath_map h θ σ z).trans ((congrArg
          (fun k : C(Simplex c.unop.len, PathsOver π) => k (simplexMap θ.unop z))
          (((TopCat.of (PathsOver π)).toSSetObjEquiv c).apply_symm_apply (charPath h σ))).symm.trans
            (toSSet_map_apply (TopCat.of (PathsOver π)) θ
              (((TopCat.of (PathsOver π)).toSSetObjEquiv c).symm (charPath h σ)) z).symm)) },
    fun c b g σ => by
      apply ((TopCat.of (PathsOver π)).toSSetObjEquiv c).injective
      refine ContinuousMap.ext fun z => ?_
      exact (congrArg (fun k : C(Simplex c.unop.len, PathsOver π) => k z)
        (((TopCat.of (PathsOver π)).toSSetObjEquiv c).apply_symm_apply
          (charPath h (extSing.smulSimplex G P g σ)))).trans
        ((charPath_smul h g σ z).trans ((congrArg
          (fun k : C(Simplex c.unop.len, PathsOver π) =>
            smulPath h ((show C(ExtSimplex c.unop.len, G) from g) (ExtSimplex.ofStdSimplex z))
              (k z))
          (((TopCat.of (PathsOver π)).toSSetObjEquiv c).apply_symm_apply (charPath h σ))).symm.trans
            (toSSetObjEquiv_smulSing G (PathsOver π) c g
              (((TopCat.of (PathsOver π)).toSSetObjEquiv c).symm (charPath h σ)) z).symm))⟩

/-- An equivariant map into the paths, as a simplicial equivariant map. -/
def pathVertex (J : C(P, PathsOver π)) (hJ : ∀ (g : G) p, J (g • p) = smulPath h g (J p)) :
    letI := pathsOverAction h
    letI := continuousSMul_pathsOver h
    (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋0⦌ :=
  letI := pathsOverAction h
  letI := continuousSMul_pathsOver h
  (stdSingularMap G P (PathsOver π)).app (op ⦋0⦌)
    ⟨J.comp ContinuousMap.fst, fun g p _ => hJ g p⟩

section Inverse

variable (J : C(P, PathsOver π)) (hJ : ∀ (g : G) p, J (g • p) = smulPath h g (J p))

/-- The continuous equivariant maps made from simplicial ones. -/
def inverse : (equivariantHom (ext G) (ext P) (sing Y)).toSSet ⟶ stdHom G P Y where
  app n := ↾fun a =>
    ⟨(hat h a).comp (((PathsOver.finish π).comp J).prodMap (ContinuousMap.id _)),
      fun g p t => hat_smul h a g (PathsOver.finish π (J p)) (PathsOver.finish π (J (g • p))) t
        (Eq.trans (congrArg (fun w : PathsOver π => w.1.1) (hJ g p)) rfl)
        (Eq.trans (congrArg (fun w : PathsOver π => w.1.2 1) (hJ g p)) rfl)⟩
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    exact congrArg (fun k : C(Pulled π × Simplex m.unop.len, Y) =>
      k (PathsOver.finish π (J x.1), x.2)) (hat_map h θ a)

include h in
/-- The family moved along the paths, at the times of a simplex of the interval. -/
def moveFamily {n : SimplexCategoryᵒᵖ} (f : (stdHom G P Y).obj n)
    (i : (Δ[1] : SSet.{0}).obj n) : (stdHom G P Y).obj n :=
  ⟨f.1.comp (ContinuousMap.prodMk
    ⟨fun x : P × Simplex n.unop.len => (J x.1).1.2 (timeOf i x.2),
      continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp
        (J.continuous.comp continuous_fst)))).prodMk ((timeOf i).continuous.comp continuous_snd))⟩
    ContinuousMap.snd),
    fun g p t => (congrArg (fun w : PathsOver π => f.1 (w.1.2 (timeOf i t), t)) (hJ g p)).trans
      (f.2 g _ t)⟩

/-- The motion, natural in the simplex. -/
def move : stdHom G P Y ⊗ Δ[1] ⟶ stdHom G P Y where
  app n := ↾fun x => moveFamily h J hJ x.1 x.2
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Subtype.ext (ContinuousMap.ext fun y => ?_)
    exact congrArg (fun t => (x.1 : (stdHom G P Y).obj n).1 ((J y.1).1.2 t, simplexMap θ.unop y.2))
      (timeOf_map θ x.2 y.2)

/-- The round trip on continuous families is homotopic to the identity. -/
theorem mk_stdSingularMap_inverse (hst : ∀ p, PathsOver.start π (J p) = p) :
    HomotopyClass.mk (stdSingularMap G P Y ≫ inverse h J hJ) =
      HomotopyClass.mk (𝟙 (stdHom G P Y)) := by
  refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _)
    (g := stdSingularMap G P Y ≫ inverse h J hJ) ⟨move h J hJ, ?_, ?_, ?_⟩).symm
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    refine congrArg (fun p => f.1 (p, x.2)) ?_
    exact (congrArg (J x.1).1.2 (timeOf_zero x.2)).trans (hst x.1)
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    refine Eq.trans ?_ (hat_stdSingularMap h f (PathsOver.finish π (J x.1)) x.2).symm
    exact congrArg (fun p => f.1 (p, x.2)) (congrArg (J x.1).1.2 (timeOf_one x.2))
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    exact absurd z.1.2 (by simp)

/-- The paths of an edge of families, at a simplex of the interval. -/
def edgePaths
    (e : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋1⦌)
    {n c : SimplexCategoryᵒᵖ} (i : (Δ[1] : SSet.{0}).obj n) (b : n ⟶ c)
    (σ : C(ExtSimplex c.unop.len, P)) : C(Simplex c.unop.len, PathsOver π) :=
  (TopCat.of (PathsOver π)).toSSetObjEquiv c
    (e.1.app c ((SSet.stdSimplex.objEquiv i).op ≫ b) σ)

/-- The paths of an edge are natural. -/
theorem edgePaths_map
    (e : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋1⦌)
    {n c d : SimplexCategoryᵒᵖ} (i : (Δ[1] : SSet.{0}).obj n) (b : n ⟶ c) (θ : c ⟶ d)
    (σ : C(ExtSimplex c.unop.len, P)) (z : Simplex d.unop.len) :
    edgePaths h e i (b ≫ θ) (σ.comp (extSimplexMap θ.unop)) z =
      edgePaths h e i b σ (simplexMap θ.unop z) := by
  let := pathsOverAction h
  have := continuousSMul_pathsOver h
  have hn := ConcreteCategory.congr_hom (e.1.naturality θ ((SSet.stdSimplex.objEquiv i).op ≫ b)) σ
  have hb : (SSet.stdSimplex.objEquiv i).op ≫ b ≫ θ =
      ((SSet.stdSimplex.objEquiv i).op ≫ b) ≫ θ := (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (toSSet_map_apply (TopCat.of (PathsOver π)) θ
    (e.1.app c ((SSet.stdSimplex.objEquiv i).op ≫ b) σ) z)
  exact congrArg (fun k => (TopCat.of (PathsOver π)).toSSetObjEquiv d k z)
    ((congrArg (fun k => e.1.app d k ((ext P).map θ σ)) hb).trans hn)

/-- The paths of an edge are equivariant. -/
theorem edgePaths_smul
    (e : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋1⦌)
    {n c : SimplexCategoryᵒᵖ} (i : (Δ[1] : SSet.{0}).obj n) (b : n ⟶ c)
    (g : C(ExtSimplex c.unop.len, G)) (σ : C(ExtSimplex c.unop.len, P)) (z : Simplex c.unop.len) :
    edgePaths h e i b (extSing.smulSimplex G P g σ) z =
      smulPath h (g (ExtSimplex.ofStdSimplex z)) (edgePaths h e i b σ z) := by
  let := pathsOverAction h
  have := continuousSMul_pathsOver h
  refine Eq.trans ?_ (toSSetObjEquiv_smulSing G (PathsOver π) c g
    (e.1.app c ((SSet.stdSimplex.objEquiv i).op ≫ b) σ) z)
  exact congrArg (fun k => (TopCat.of (PathsOver π)).toSSetObjEquiv c k z)
    (e.2 c ((SSet.stdSimplex.objEquiv i).op ≫ b) g σ)

/-- The extension of a simplex of maps moved along the paths of an edge. -/
def alongEdge
    (e : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋1⦌)
    {n : SimplexCategoryᵒᵖ} (a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n)
    (i : (Δ[1] : SSet.{0}).obj n) {c : SimplexCategoryᵒᵖ} (b : n ⟶ c)
    (σ : C(ExtSimplex c.unop.len, P)) : C(Simplex c.unop.len, Y) :=
  (hat h a).comp (((PathsOver.finish π).comp (edgePaths h e i b σ)).prodMk (simplexMap b.unop))

/-- The motion along an edge of a simplex of maps. -/
def edgeFamily
    (e : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋1⦌)
    {n : SimplexCategoryᵒᵖ} (a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n)
    (i : (Δ[1] : SSet.{0}).obj n) : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n :=
  ⟨{ app := fun c b => ↾fun σ => ((TopCat.of Y).toSSetObjEquiv c).symm (alongEdge h e a i b σ)
     naturality := fun {c d} θ b => by
      apply ConcreteCategory.hom_ext
      intro σ
      apply ((TopCat.of Y).toSSetObjEquiv d).injective
      refine ContinuousMap.ext fun z => ?_
      refine (congrArg (fun k : C(Simplex d.unop.len, Y) => k z)
        (((TopCat.of Y).toSSetObjEquiv d).apply_symm_apply
          (alongEdge h e a i (b ≫ θ)
            ((σ : C(ExtSimplex c.unop.len, P)).comp (extSimplexMap θ.unop))))).trans ?_
      refine Eq.trans ?_ ((congrArg (fun k : C(Simplex c.unop.len, Y) => k (simplexMap θ.unop z))
        (((TopCat.of Y).toSSetObjEquiv c).apply_symm_apply (alongEdge h e a i b σ))).symm.trans
          (toSSet_map_apply (TopCat.of Y) θ
            (((TopCat.of Y).toSSetObjEquiv c).symm (alongEdge h e a i b σ)) z).symm)
      exact congrArg₂ (fun (w : PathsOver π) t => hat h a (PathsOver.finish π w, t))
        (edgePaths_map h e i b θ σ z) (simplexMap_comp θ.unop b.unop z) },
    fun c b g σ => by
      apply ((TopCat.of Y).toSSetObjEquiv c).injective
      refine ContinuousMap.ext fun z => ?_
      refine (congrArg (fun k : C(Simplex c.unop.len, Y) => k z)
        (((TopCat.of Y).toSSetObjEquiv c).apply_symm_apply
          (alongEdge h e a i b (extSing.smulSimplex G P g σ)))).trans ?_
      refine Eq.trans ?_ ((congrArg (fun k : C(Simplex c.unop.len, Y) =>
        (show C(ExtSimplex c.unop.len, G) from g) (ExtSimplex.ofStdSimplex z) • k z)
        (((TopCat.of Y).toSSetObjEquiv c).apply_symm_apply (alongEdge h e a i b σ))).symm.trans
          (toSSetObjEquiv_smulSing G Y c g
            (((TopCat.of Y).toSSetObjEquiv c).symm (alongEdge h e a i b σ)) z).symm)
      exact hat_smul h a _ _ _ _
        ((congrArg (fun w : PathsOver π => w.1.1) (edgePaths_smul h e i b g σ z)).trans rfl)
        ((congrArg (fun w : PathsOver π => w.1.2 1) (edgePaths_smul h e i b g σ z)).trans rfl)⟩

/-- The motion along an edge, natural in the simplex. -/
def edgeMove
    (e : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋1⦌) :
    (equivariantHom (ext G) (ext P) (sing Y)).toSSet ⊗ Δ[1] ⟶
      (equivariantHom (ext G) (ext P) (sing Y)).toSSet where
  app n := ↾fun x => edgeFamily h e x.1 x.2
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    apply ConcreteCategory.hom_ext
    intro σ
    refine congrArg ((TopCat.of Y).toSSetObjEquiv c).symm (ContinuousMap.ext fun z => ?_)
    refine (congrArg (fun k : C(Pulled π × Simplex m.unop.len, Y) =>
      k (PathsOver.finish π (edgePaths h e ((Δ[1] : SSet.{0}).map θ x.2) b σ z),
        simplexMap b.unop z))
      (hat_map h θ x.1)).trans ?_
    have hb : (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map θ x.2)).op ≫ b =
        (SSet.stdSimplex.objEquiv x.2).op ≫ θ ≫ b := by
      have hi : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map θ x.2) =
          θ.unop ≫ SSet.stdSimplex.objEquiv x.2 := rfl
      rw [hi, op_comp, Quiver.Hom.op_unop, Category.assoc]
    exact congrArg₂ (fun w t => hat h x.1 (PathsOver.finish π w, t))
      (congrArg (fun k => (TopCat.of (PathsOver π)).toSSetObjEquiv c (e.1.app c k σ) z) hb)
      (simplexMap_comp b.unop θ.unop z).symm

/-- An edge with constant end is that end at every constant simplex of the interval. -/
theorem edgePaths_const
    (e : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋1⦌)
    (U : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet _⦋0⦌)
    (j : Fin 2) (hU : letI := pathsOverAction h
      letI := continuousSMul_pathsOver h
      SimplicialObject.δ (equivariantHom (ext G) (ext P) (sing (PathsOver π))).toSSet j.rev e = U)
    {n c : SimplexCategoryᵒᵖ} (b : n ⟶ c) (σ : C(ExtSimplex c.unop.len, P)) :
    edgePaths h e (SSet.stdSimplex.const 1 j n) b σ =
      (TopCat.of (PathsOver π)).toSSetObjEquiv c (U.1.app c ((n.unop.const ⦋0⦌ 0).op ≫ b) σ) := by
  subst hU
  refine congrArg (fun k => (TopCat.of (PathsOver π)).toSSetObjEquiv c (e.1.app c k σ)) ?_
  have hc : SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 j n : (Δ[1] : SSet.{0}).obj n) =
      n.unop.const ⦋0⦌ 0 ≫ SimplexCategory.δ j.rev := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
    fin_cases j <;> rfl
  change (SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 j n : (Δ[1] : SSet.{0}).obj n)).op ≫ b =
    (SimplexCategory.δ j.rev).op ≫ (n.unop.const ⦋0⦌ 0).op ≫ b
  rw [hc, op_comp, Category.assoc]

include h in
/-- The round trip on simplicial families is homotopic to the identity. -/
theorem mk_inverse_stdSingularMap (hst : ∀ p, PathsOver.start π (J p) = p) :
    HomotopyClass.mk (inverse h J hJ ≫ stdSingularMap G P Y) =
      HomotopyClass.mk (𝟙 ((equivariantHom (ext G) (ext P) (sing Y)).toSSet)) := by
  let := pathsOverAction h
  have := continuousSMul_pathsOver h
  obtain ⟨e, he, he'⟩ := exists_equivariant_homotopy h (PathsOver.start π) (fun g w => rfl)
    (isWeakEquivalence_sing_start h) (charVertex h) (pathVertex h J hJ) fun c b σ z => by
      refine (congrArg (fun k : C(Simplex c.unop.len, PathsOver π) => PathsOver.start π (k z))
        (((TopCat.of (PathsOver π)).toSSetObjEquiv c).apply_symm_apply (charPath h σ))).trans
          (Eq.trans ?_ (congrArg (PathsOver.start π) (stdSingularMap_apply _ c b σ z)).symm)
      exact (hst _).symm
  refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _)
    (g := inverse h J hJ ≫ stdSingularMap G P Y) ⟨edgeMove h e, ?_, ?_, ?_⟩).symm
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    apply ConcreteCategory.hom_ext
    intro σ
    refine ((TopCat.of Y).toSSetObjEquiv c).symm_apply_eq.2 (ContinuousMap.ext fun z => ?_)
    let q := PathsOver.finish π (charPath h σ z)
    refine Eq.trans ?_ (isHat_hat h a c b σ z q rfl rfl)
    refine congrArg (fun w => hat h a (PathsOver.finish π w, simplexMap b.unop z)) ?_
    exact (congrArg (fun k : C(Simplex c.unop.len, PathsOver π) => k z)
      (edgePaths_const h e _ 0 he b σ)).trans
        (congrArg (fun k : C(Simplex c.unop.len, PathsOver π) => k z)
          (((TopCat.of (PathsOver π)).toSSetObjEquiv c).apply_symm_apply (charPath h σ)))
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    apply ConcreteCategory.hom_ext
    intro σ
    refine ((TopCat.of Y).toSSetObjEquiv c).symm_apply_eq.2 (ContinuousMap.ext fun z => ?_)
    refine Eq.trans ?_ (stdSingularMap_apply ((inverse h J hJ).app n a) c b σ z).symm
    refine congrArg (fun w => hat h a (PathsOver.finish π w, simplexMap b.unop z)) ?_
    exact (congrArg (fun k : C(Simplex c.unop.len, PathsOver π) => k z)
      (edgePaths_const h e _ 1 he' b σ)).trans
        (stdSingularMap_apply _ c ((n.unop.const ⦋0⦌ 0).op ≫ b) σ z)
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    exact absurd z.1.2 (by simp)

end Inverse

end Assembly

/-- **Continuous families on standard simplices and equivariant maps of singular complexes out
of a principal bundle over a CW complex agree.** -/
theorem isWeakEquivalence_stdSingularMap {G P X Y : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Y] [MulAction G P]
    [ContinuousSMul G P] [MulAction G Y] [ContinuousSMul G Y] {π : P → X}
    (h : IsPrincipalBundle G π) : IsWeakEquivalence (stdSingularMap G P Y) := by
  let := pathsOverAction h
  have := continuousSMul_pathsOver h
  obtain ⟨J, hst, hJ⟩ := exists_equivariant_section h (PathsOver.start π) (fun g w => rfl)
    fun k p w hw => exists_pathsOver_extension h p w hw
  exact isWeakEquivalence_of_homotopyInverse _ (inverse h J hJ)
    (mk_stdSingularMap_inverse h J hJ hst) (mk_inverse_stdSingularMap h J hJ hst)

/-- **Continuous and simplicial equivariant maps out of a principal bundle over a CW complex
agree.** -/
theorem isWeakEquivalence_singularEquivariantMap_of_isPrincipalBundle {G P X Y : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P] [TopologicalSpace X]
    [T2Space X] [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Y] [MulAction G P]
    [ContinuousSMul G P] [MulAction G Y] [ContinuousSMul G Y] {π : P → X}
    (h : IsPrincipalBundle G π) : IsWeakEquivalence (singularEquivariantMap G P Y) := by
  refine (isWeakEquivalence_postcomp_toSing (Y := Y) h).of_comp_right ?_
  rw [singularEquivariantMap_toSing]
  exact (isWeakEquivalence_restrict (G := G) (P := P) (Y := Y)).comp
    (isWeakEquivalence_stdSingularMap h)

end CobordismLurie.TopEq
