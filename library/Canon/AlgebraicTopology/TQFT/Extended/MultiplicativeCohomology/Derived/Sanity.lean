import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology.Derived

noncomputable section

namespace DerivedCohomologySanity

open CategoryTheory Limits DeltaGenerated

/-- A space with at most one point has trivial homotopy groups. -/
theorem homotopyGroup_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X] (N : Type*)
    (x : X) : Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => congrArg _ (Subtype.ext
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- Zero coefficients: the only derived section of `𝟙 C` is the augmentation `QC → C` itself. -/
theorem derivedSectionSpace_id_subsingleton {J : Type} [SmallCategory J]
    (C : J ⥤ DeltaGenerated.{0}) : Subsingleton (DerivedSectionSpace (𝟙 C)) :=
  ⟨fun s t => Subtype.ext
    ((Category.comp_id s.1).symm.trans (s.2.trans (t.2.symm.trans (Category.comp_id t.1))))⟩

/-- A strict section `s` is the derived section `s ∘ ε`. -/
theorem derivedSectionSpace_ofSection_val {J : Type} [SmallCategory J]
    {C K : J ⥤ DeltaGenerated.{0}} {q : K ⟶ C} (s : SectionSpace q) :
    (DerivedSectionSpace.ofSection s).1 = barAugmentation C ≫ s.1 :=
  rfl

/-- The bar replacement at `j` is Dugger's `(QX)_j` of the underlying diagram of spaces. -/
theorem barReplacement_obj {J : Type} [SmallCategory J] (C : J ⥤ DeltaGenerated.{0}) (j : J) :
    (barReplacement C).obj j =
      TopCat.toDeltaGenerated.obj ((barDiagram C).overHocolim.obj (AsSmall.up.obj j)) :=
  rfl

/-- The augmentation at `j` is Dugger's `(QX)_j → X_j` on points. -/
theorem barAugmentation_app_apply {J : Type} [SmallCategory J] (C : J ⥤ DeltaGenerated.{0})
    (j : J) (p : ((barDiagram C).overHocolim.obj (AsSmall.up.obj j))) :
    ((barAugmentation C).app j).hom.hom p =
      ((barDiagram C).overHocolimToSelf.app (AsSmall.up.obj j)).hom p :=
  rfl

/-- Cohomology below `n` of an Eilenberg–MacLane (∞,n)-category whose derived sections form at
most one point is trivial. -/
theorem derivedLowDegreeCohomology_subsingleton {n : ℕ} {C : InftyNCategory.{0} n}
    (E : C.EilenbergMacLane n) (m : ℕ) (hm : m < n)
    (h : Subsingleton (DerivedSectionSpace E.proj)) :
    Subsingleton (E.DerivedLowDegreeCohomology m hm) :=
  DerivedCohomologySanity.homotopyGroup_subsingleton _ _

/-- The group law of `H^m(C; A)`, `m < n`, has the class of the zero section as unit. -/
theorem derivedLowDegreeCohomology_one_mul {n : ℕ} {C : InftyNCategory.{0} n}
    (E : C.EilenbergMacLane n) (m : ℕ) (hm : m < n) (a : E.DerivedLowDegreeCohomology m hm) :
    1 * a = a :=
  one_mul a

/-- Multiplicative cohomology of coefficients whose derived sections form at most one point has
at most one class. -/
theorem derivedMultiplicativeCohomology_subsingleton {n : ℕ}
    {C : InducedCategory Pointed (fun l : ℕ => Pointed.of (none : Option (Fin l))) ⥤
      NFoldSimplicialObject n DeltaGenerated.{0}} {m : ℕ}
    (M : NFoldSimplicialObject.MultiplicativeCoefficients C m)
    (h : Subsingleton (DerivedSectionSpace (Functor.uncurry.map M.proj))) :
    Subsingleton M.DerivedMultiplicativeCohomology :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound ⟨Path.refl _ |>.cast
    (Subsingleton.elim _ _) rfl⟩⟩

/-- `H^m(C; A)`, `m + 2 ≤ n`, is abelian. -/
theorem derivedLowDegreeCohomology_mul_comm {n : ℕ} {C : InftyNCategory.{0} n}
    (E : C.EilenbergMacLane n) (m : ℕ) (hm : m < n) [Fact (m + 2 ≤ n)]
    (a b : E.DerivedLowDegreeCohomology m hm) : a * b = b * a :=
  mul_comm a b

/-- The small extension by the zero class (`s = s'` the zero section of `K(A, m + 1)`) has a point
over every point of `C`: the constant path at the zero section. -/
theorem smallExtensionOfSections_zero_nonempty {n : ℕ} {C : InftyNCategory.{0} n} {m : ℕ}
    (F : C.EilenbergMacLane (m + 1)) (hm : n ≤ m) (j : Fin n → SimplexCategoryᵒᵖ)
    (x : C.obj.obj j) :
    Nonempty ((F.smallExtensionOfSections hm F.zeroSection F.zeroSection).obj j) :=
  ⟨(⟨(ContinuousMap.const unitInterval ((F.zeroSection.1.app j).hom.hom x), x, x), rfl, rfl⟩ :
    ContinuousMap.HomotopyPullback (F.zeroSection.1.app j).hom.hom
      (F.zeroSection.1.app j).hom.hom)⟩

open Opposite Simplicial MonoidalCategory

/-- On `Z_n × Δ^n`, the affine map `(z, t) ↦ ∑ᵢ tᵢ h(zᵢ)`, `zᵢ` the `i`-th vertex of `z`. -/
def affLeg (Z : SimplicialObject TopCat.{0}) (h : Z _⦋0⦌ ⟶ TopCat.of ℝ) (n : SimplexCategory) :
    Z.obj (op n) ⊗ SimplexCategory.toTop.{0}.obj n ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨fun p => ∑ i : Fin (n.len + 1),
      (show stdSimplex ℝ (Fin (n.len + 1)) from p.2.down) i *
        h (Z.map (SimplexCategory.const ⦋0⦌ n i).op p.1),
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_uliftDown.comp continuous_snd))).mul
        (h.hom.continuous.comp ((Z.map _).hom.continuous.comp continuous_fst))⟩

/-- Pushing barycentric coordinates forward along `f` does not change an affine sum. -/
theorem affSum_map {k l : ℕ} (f : Fin (k + 1) → Fin (l + 1)) (s : stdSimplex ℝ (Fin (k + 1)))
    (F : Fin (l + 1) → ℝ) :
    ∑ j, s j * F (f j) = ∑ i, (stdSimplex.map f s) i * F i := by
  classical
  have hm : ∀ i, (stdSimplex.map f s) i = ∑ j with f j = i, s j := fun i => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp only [hm, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

/-- The affine map `|Z| → ℝ` extending `h : Z₀ → ℝ` linearly over each simplex. -/
def affDesc (Z : SimplicialObject TopCat.{0}) (h : Z _⦋0⦌ ⟶ TopCat.of ℝ) :
    SimplicialObject.geometricRealization.obj Z ⟶ TopCat.of ℝ :=
  coend.desc (F := (SimplexCategory.realizationBifunctor (𝟭 _)).obj Z)
    (fun n ↦ DerivedCohomologySanity.affLeg Z h n) (by
    intro m n g
    ext ⟨z, t⟩
    change ∑ j : Fin (m.len + 1), (show stdSimplex ℝ (Fin (m.len + 1)) from t.down) j *
        h (Z.map (SimplexCategory.const ⦋0⦌ m j).op (Z.map g.op z)) =
      ∑ i : Fin (n.len + 1), (show stdSimplex ℝ (Fin (n.len + 1)) from
        (SimplexCategory.toTop.{0}.map g t).down) i *
          h (Z.map (SimplexCategory.const ⦋0⦌ n i).op z)
    have hc : ∀ j, Z.map (SimplexCategory.const ⦋0⦌ m j).op (Z.map g.op z) =
        Z.map (SimplexCategory.const ⦋0⦌ n (g.toOrderHom j)).op z := by
      intro j
      rw [← ConcreteCategory.comp_apply, ← Z.map_comp, ← op_comp, SimplexCategory.const_comp]
    simp only [hc]
    exact DerivedCohomologySanity.affSum_map g.toOrderHom t.down
      (fun i => h (Z.map (SimplexCategory.const ⦋0⦌ n i).op z)))

/-- The affine map commutes with realized simplicial maps. -/
theorem affDesc_map {Z Z' : SimplicialObject TopCat.{0}} (φ : Z' ⟶ Z)
    (h : Z _⦋0⦌ ⟶ TopCat.of ℝ) :
    SimplicialObject.geometricRealization.map φ ≫ DerivedCohomologySanity.affDesc Z h =
      DerivedCohomologySanity.affDesc Z' (φ.app (op ⦋0⦌) ≫ h) := by
  refine coend.hom_ext fun n => ?_
  erw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc]
  ext ⟨z, t⟩
  change ∑ i : Fin (n.len + 1), (show stdSimplex ℝ (Fin (n.len + 1)) from t.down) i *
        h (Z.map (SimplexCategory.const ⦋0⦌ n i).op (φ.app (op n) z)) =
      ∑ i : Fin (n.len + 1), (show stdSimplex ℝ (Fin (n.len + 1)) from t.down) i *
        h (φ.app (op ⦋0⦌) (Z'.map (SimplexCategory.const ⦋0⦌ n i).op z))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact congrArg (_ * ·) (by rw [← Category.assoc, ← φ.naturality]; rfl)

/-- The affine extension of a constant is that constant. -/
theorem affDesc_const (Z : SimplicialObject TopCat.{0}) (c : ℝ) :
    DerivedCohomologySanity.affDesc Z (TopCat.ofHom (ContinuousMap.const _ c)) =
      TopCat.ofHom (ContinuousMap.const _ c) := by
  refine coend.hom_ext fun n => ?_
  erw [coend.ι_desc]
  ext ⟨z, t⟩
  change ∑ i : Fin (n.len + 1), (show stdSimplex ℝ (Fin (n.len + 1)) from t.down) i * c = c
  rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

/-- The height of a map into `one` of the parallel pair: `left ↦ 0`, `right ↦ 1`, `id ↦ 1/2`. -/
def parallelHeightAux {X : WalkingParallelPair}
    (f : WalkingParallelPairHom X WalkingParallelPair.one) : ℝ :=
  match X, f with
  | _, WalkingParallelPairHom.left => 0
  | _, WalkingParallelPairHom.right => 1
  | _, WalkingParallelPairHom.id _ => 1 / 2

/-- The height of an object of the over category of `one`. -/
def parallelHeight (X : Over (AsSmall.up.{0}.obj WalkingParallelPair.one)) : ℝ :=
  DerivedCohomologySanity.parallelHeightAux X.hom.down

/-- Objects over `zero`, pushed along `left`, have height `0`. -/
theorem parallelHeight_left (X : Over (AsSmall.up.{0}.obj WalkingParallelPair.zero)) :
    DerivedCohomologySanity.parallelHeight
      ((Over.map (AsSmall.up.map WalkingParallelPairHom.left)).obj X) = 0 := by
  obtain ⟨⟨Y⟩, ⟨⟩, ⟨g⟩⟩ := X
  cases g
  rfl

/-- Objects over `zero`, pushed along `right`, have height `1`. -/
theorem parallelHeight_right (X : Over (AsSmall.up.{0}.obj WalkingParallelPair.zero)) :
    DerivedCohomologySanity.parallelHeight
      ((Over.map (AsSmall.up.map WalkingParallelPairHom.right)).obj X) = 1 := by
  obtain ⟨⟨Y⟩, ⟨⟩, ⟨g⟩⟩ := X
  cases g
  rfl

/-- The one-point space. -/
abbrev ptTop : TopCat.{0} := TopCat.of PUnit.{1}

/-- The parallel pair `pt ⇉ ℝ` by the points `0` and `1`, in spaces. -/
def twoPointsTop : WalkingParallelPair ⥤ TopCat.{0} :=
  parallelPair (X := DerivedCohomologySanity.ptTop) (Y := TopCat.of ℝ)
    (TopCat.ofHom (ContinuousMap.const _ 0)) (TopCat.ofHom (ContinuousMap.const _ 1))

/-- The parallel pair `pt ⇉ ℝ` by `0` and `1`, in Delta-generated spaces. -/
def twoPoints : WalkingParallelPair ⥤ DeltaGenerated.{0} :=
  DerivedCohomologySanity.twoPointsTop ⋙ TopCat.toDeltaGenerated

/-- The point, as a diagram on the parallel pair. -/
def pointDiagram : WalkingParallelPair ⥤ DeltaGenerated.{0} :=
  (Functor.const _).obj (TopCat.toDeltaGenerated.obj DerivedCohomologySanity.ptTop)

/-- The map of `twoPoints` to the point. -/
def twoPointsProj : DerivedCohomologySanity.twoPoints ⟶ DerivedCohomologySanity.pointDiagram where
  app _ := TopCat.toDeltaGenerated.map (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
  naturality _ _ _ := ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))

/-- No strict section: it would take the value `0` and `1` at the same point. -/
theorem twoPointsProj_sections_isEmpty :
    IsEmpty (SectionSpace DerivedCohomologySanity.twoPointsProj) := by
  refine ⟨fun s => ?_⟩
  let x : DerivedCohomologySanity.pointDiagram.obj WalkingParallelPair.zero :=
    (PUnit.unit : PUnit.{1})
  have h0 := congrArg (fun φ : DerivedCohomologySanity.pointDiagram.obj WalkingParallelPair.zero ⟶
      DerivedCohomologySanity.twoPoints.obj WalkingParallelPair.one => φ.hom.hom x)
    (s.1.naturality WalkingParallelPairHom.left)
  have h1 := congrArg (fun φ : DerivedCohomologySanity.pointDiagram.obj WalkingParallelPair.zero ⟶
      DerivedCohomologySanity.twoPoints.obj WalkingParallelPair.one => φ.hom.hom x)
    (s.1.naturality WalkingParallelPairHom.right)
  have e : (0 : ℝ) = 1 := h0.symm.trans h1
  norm_num at e

/-- The simplicial replacement of the point over `(J ↓ j)`. -/
abbrev pointReplacement (j : WalkingParallelPair) : SimplicialObject TopCat.{0} :=
  (Over.forget (AsSmall.up.{0}.obj j) ⋙
    barDiagram DerivedCohomologySanity.pointDiagram).topSimplicialReplacement

/-- The height on the vertices of the bar replacement at `one`. -/
def heightOne : (DerivedCohomologySanity.pointReplacement WalkingParallelPair.one) _⦋0⦌ ⟶
    TopCat.of ℝ :=
  Limits.Sigma.desc (f := fun τ : ComposableArrows
      (Over (AsSmall.up.{0}.obj WalkingParallelPair.one))ᵒᵖ 0 =>
    (Over.forget _ ⋙ barDiagram DerivedCohomologySanity.pointDiagram).obj
      (τ.obj (Fin.last _)).unop)
    fun σ => TopCat.ofHom (ContinuousMap.const _
      (DerivedCohomologySanity.parallelHeight (σ.obj (Fin.last 0)).unop))

/-- Along `left`, the vertices of the bar replacement at `zero` have height `0`. -/
theorem heightOne_left :
    (Functor.simplicialReplacementMap (Over.map (AsSmall.up.map WalkingParallelPairHom.left))
      (Over.forget (AsSmall.up.{0}.obj WalkingParallelPair.one) ⋙
        barDiagram DerivedCohomologySanity.pointDiagram)).app (op ⦋0⦌) ≫
      DerivedCohomologySanity.heightOne = TopCat.ofHom (ContinuousMap.const _ 0) := by
  refine Limits.Sigma.hom_ext _ _ fun σ => ?_
  erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc]
  ext x
  exact DerivedCohomologySanity.parallelHeight_left _

/-- Along `right`, the vertices of the bar replacement at `zero` have height `1`. -/
theorem heightOne_right :
    (Functor.simplicialReplacementMap (Over.map (AsSmall.up.map WalkingParallelPairHom.right))
      (Over.forget (AsSmall.up.{0}.obj WalkingParallelPair.one) ⋙
        barDiagram DerivedCohomologySanity.pointDiagram)).app (op ⦋0⦌) ≫
      DerivedCohomologySanity.heightOne = TopCat.ofHom (ContinuousMap.const _ 1) := by
  refine Limits.Sigma.hom_ext _ _ fun σ => ?_
  erw [Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc]
  ext x
  exact DerivedCohomologySanity.parallelHeight_right _

/-- The derived section in spaces: the point at `zero`, the affine height map at `one`. -/
def derivedSectionTop :
    AsSmall.up ⋙ (barDiagram DerivedCohomologySanity.pointDiagram).overHocolim ⟶
      DerivedCohomologySanity.twoPointsTop where
  app j := match j with
    | WalkingParallelPair.zero => TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    | WalkingParallelPair.one => DerivedCohomologySanity.affDesc
        (DerivedCohomologySanity.pointReplacement WalkingParallelPair.one)
        DerivedCohomologySanity.heightOne
  naturality j k f := by
    cases f with
    | left =>
      change SimplicialObject.geometricRealization.map (Functor.simplicialReplacementMap _ _) ≫
        DerivedCohomologySanity.affDesc _ DerivedCohomologySanity.heightOne = _
      rw [DerivedCohomologySanity.affDesc_map, DerivedCohomologySanity.heightOne_left]
      refine (DerivedCohomologySanity.affDesc_const _ 0).trans ?_
      rfl
    | right =>
      change SimplicialObject.geometricRealization.map (Functor.simplicialReplacementMap _ _) ≫
        DerivedCohomologySanity.affDesc _ DerivedCohomologySanity.heightOne = _
      rw [DerivedCohomologySanity.affDesc_map, DerivedCohomologySanity.heightOne_right]
      refine (DerivedCohomologySanity.affDesc_const _ 1).trans ?_
      rfl
    | id =>
      change (AsSmall.up ⋙ (barDiagram DerivedCohomologySanity.pointDiagram).overHocolim).map
        (𝟙 j) ≫ _ = _ ≫ DerivedCohomologySanity.twoPointsTop.map (𝟙 j)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Derived sections are not strict sections: there is a map `q` of diagrams of spaces with no
strict section and a derived section (on the parallel pair, `q : (pt ⇉ ℝ by 0, 1) → pt`; the
derived section is the point at `zero` and the affine height map at `one`). -/
theorem sectionSpace_isEmpty_derivedSectionSpace_nonempty :
    ∃ (C K : WalkingParallelPair ⥤ DeltaGenerated.{0}) (q : K ⟶ C),
      IsEmpty (SectionSpace q) ∧ Nonempty (DerivedSectionSpace q) :=
  ⟨_, _, DerivedCohomologySanity.twoPointsProj,
    DerivedCohomologySanity.twoPointsProj_sections_isEmpty,
    ⟨⟨Functor.whiskerRight DerivedCohomologySanity.derivedSectionTop TopCat.toDeltaGenerated,
      NatTrans.ext (funext fun _ =>
        ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)))⟩⟩⟩

end DerivedCohomologySanity

