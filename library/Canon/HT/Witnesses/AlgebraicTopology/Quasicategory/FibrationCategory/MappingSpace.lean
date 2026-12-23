import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.MappingSpace
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.MappingSpace.Sanity

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  SSet

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.MappingSpace

open HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic ThinTools Model

theorem vtx_id_top2 (j : Fin 2) : vtx (Edge.id top2).edge j = top2 := by
  rw [Edge.id_edge, SimplicialObject.σ, vtx_map, vtx_zero]

theorem hornCospan_id_top2 (k : (Λ[2, 2] : SSet.{0}) _⦋0⦌) :
    (hornCospan (Edge.id top2) (Edge.id top2)).app _ k = top2 := by
  rcases horn₂₂_vertex k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [hornCospan_ι₀₂, vtx_id_top2]
  · rw [hornCospan_ι₁₂, vtx_id_top2]

theorem le_top2 (w : (nerve (Fin 2)) _⦋0⦌) : (thinNerve (Fin 2)).R w top2 :=
  show nerveEquiv w ≤ nerveEquiv (nerveEquiv.symm (1 : Fin 2)) by
    rw [Equiv.apply_symm_apply]; exact Fin.le_last _

/-- The cone with apex `1` over the cospan `1 ⟶ 1 ⟵ 1` of `N(Fin 2)`. -/
def loopCone2 : (coneSpace (hornCospan (Edge.id top2) (Edge.id top2))) _⦋0⦌ :=
  mkCone _ (thinNerve (Fin 2)) top2 fun k => by
    rw [hornCospan_id_top2]; exact (thinNerve (Fin 2)).refl _

theorem coneApex_loopCone2 : coneApex loopCone2 = top2 := coneApex_mkCone _ _ _ _

theorem squareTriangle_loopCone2 (e : Δ[1] ⟶ (Λ[2, 2] : SSet.{0})) (i : Fin 2) :
    squareTriangle (coneSquare loopCone2 e) i = (nerve (Fin 2)).σ 0 (Edge.id top2).edge := by
  refine (thinNerve (Fin 2)).sep.ext fun j => ?_
  rw [vtx_squareTriangle, SimplicialObject.σ, vtx_map, vtx_id_top2]
  obtain ⟨a, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective
    (vtx (stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _) : Δ[1] _⦋2⦌) j)
  rw [← ha]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [coneSquare_app_zero, coneApex_loopCone2]
  · rw [coneSquare_app_one, hornCospan_id_top2]

/-- The loop space `Ω(1, 1_1)` of the final object of `N(Fin 2)`: the pull-back `1 ×_1 1 = 1`,
a limit cone with apex `1`; its point is the identity of `1`. (`N(Fin 2)` is the nerve of a
poset, so every loop space in it is of this form: the only point of `1` is `1_1`.)
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Proposition 7.10.1.
See more: Riehl and Verity, The 2-category theory of quasi-categories, arXiv:1306.5144; Barnes and
Roitzheim, Stable left and right Bousfield localisations, arXiv:1204.5384. -/
def loopSpaceTop2 : LoopSpace (Edge.id top2) where
  isHomTerminal := isHomTerminal_top2
  cone := loopCone2
  isLimitCone := isLimitCone_of_thin _ (thinNerve (Fin 2)) loopCone2 fun w => by
    rw [coneApex_loopCone2]; exact le_top2 _
  pointCone := loopCone2
  coneApex_pointCone := coneApex_loopCone2
  squareTriangle_pointCone i := ⟨squareTriangle_loopCone2 _ i, squareTriangle_loopCone2 _ i⟩
  pointEdge := Edge.id loopCone2

/-- `δ₂ ≫ σ₀ : Δ[1] ⟶ Δ[2] ⟶ Δ[1]` is constant at `0`. -/
theorem δ₂_comp_σ₀ : (stdSimplex.δ (2 : Fin 3) : Δ[1] ⟶ Δ[2]) ≫ stdSimplex.{u}.σ 0 =
    const (stdSimplex.obj₀Equiv.symm 0) := by
  have h := CosimplicialObject.δ_comp_σ_of_gt (X := stdSimplex.{u}) (n := 0) (i := 1) (j := 0)
    (by decide)
  refine h.trans ?_
  rw [stdSimplex.δ_one_eq_const, comp_const]

/-- Restricting `uncurry g : Δ[1] ⊗ H ⟶ X` along the constant map at `v` is evaluation at `v`. -/
theorem const_whiskerRight_uncurry {H X : SSet.{u}} (v : (Δ[1] : SSet.{u}) _⦋0⦌)
    (g : H ⟶ (ihom Δ[1]).obj X) :
    ((const v : Δ[1] ⟶ Δ[1]) ▷ H) ≫ uncurry g =
      snd _ _ ≫ g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
  have e : (Δ[1] ◁ g) ≫ ((const v : Δ[1] ⟶ Δ[1]) ▷ _) = snd _ _ ≫ g ≫ lift (const v) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [uncurry_eq, ← whisker_exchange_assoc, reassoc_of% e]

/-- The source of every path in `Hom_X(x, y)` is `x`. -/
theorem const_whiskerRight_uncurry_fst {X : SSet.{u}} (x y : X _⦋0⦌) :
    ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[1]) ▷ X.homSpace x y) ≫
      uncurry (pullback.fst _ _ : X.homSpace x y ⟶ _) = const x := by
  have h := (pullback.condition (f := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X) (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X)) (g := lift (const (X := Δ[0]) x) (const y))) =≫ fst _ _
  simp only [Category.assoc, lift_fst, comp_const] at h
  exact (const_whiskerRight_uncurry _ _).trans ((snd _ _ ≫= h).trans (comp_const _ _))

/-- `uncurry` turns a square `m ≫ g' = g ≫ F^{Δ¹}` into
`uncurry g ≫ F = (Δ[1] ◁ m) ≫ uncurry g'`. -/
theorem uncurry_comp_eq {A B X Y : SSet.{u}} {g : A ⟶ (ihom Δ[1]).obj X}
    {g' : B ⟶ (ihom Δ[1]).obj Y} {m : A ⟶ B} {F : X ⟶ Y}
    (hm : m ≫ g' = g ≫ (ihom Δ[1]).map F) : uncurry g ≫ F = (Δ[1] ◁ m) ≫ uncurry g' := by
  rw [← uncurry_natural_right, ← uncurry_natural_left, hm]

/-- The degenerate edge at `a`, as a map `Δ[1] ⟶ X`, is constant. -/
theorem yonedaEquiv_symm_σ_zero {X : SSet.{u}} (a : X _⦋0⦌) :
    yonedaEquiv.symm (X.σ 0 a) = (const a : Δ[1] ⟶ X) := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SimplicialObject.σ,
    SimplexCategory.eq_const_to_zero (SimplexCategory.σ 0)]
  rfl

/-- The Yoneda comparison of a functor `R` at the identity point `1_{R x}`: `R` on mapping
spaces, with the degenerate 2-simplices `s₀ (R f)`. -/
def yonedaComparisonId {L S : QCat.{u}} (R : L ⟶ S) (x : L.obj _⦋0⦌) :
    QCat.YonedaComparison R (Edge.id (R.hom.app _ x)) where
  map y := homSpace.map R.hom x y
  witness y := (stdSimplex.{u}.σ 0 ▷ _) ≫ uncurry (pullback.fst _ _) ≫ R.hom
  witness_δ₂ y := by
    rw [← comp_whiskerRight_assoc, δ₂_comp_σ₀, reassoc_of% const_whiskerRight_uncurry_fst,
      const_comp, Edge.id_edge, yonedaEquiv_symm_σ_zero, comp_const]
  witness_δ₀ y := by
    rw [← comp_whiskerRight_assoc, show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl,
      CosimplicialObject.δ_comp_σ_self, id_whiskerRight, Category.id_comp]
    rfl
  witness_δ₁ y := by
    rw [← comp_whiskerRight_assoc, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      CosimplicialObject.δ_comp_σ_succ, id_whiskerRight, Category.id_comp]
    exact uncurry_comp_eq (pullback.lift_fst _ _ _)

/-- The ∞-category `N(Fin n)`. -/
abbrev qFin (n : ℕ) : QCat.{0} := ⟨nerve (Fin n), inferInstance⟩

/-- The clamp `i ↦ min(i, 1)`, `N(Fin 3) ⟶ N(Fin 2)`, as a functor of ∞-categories. -/
abbrev clampQ : qFin 3 ⟶ qFin 2 := ObjectProperty.homMk clampNerve

/-- The Yoneda comparison (7.10.12.2) of the clamp `R : N(Fin 3) ⟶ N(Fin 2)` at `x = 2`, whose
image `R x = 1` is the final object of `N(Fin 2)`, and the point `u = 1_{R x}`: for each `y`,
`Hom(2, y) ⟶ Hom(R 2, R y)` is `R` on mapping spaces, and `R(f) ∘ u = R(f)` is witnessed by the
degenerate 2-simplices `s₀ (R f)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Lurie, Kerodon, Proposition 8.3.1.3. -/
def yonedaComparisonClamp :
    QCat.YonedaComparison clampQ (Edge.id (clampQ.hom.app _ top3)) :=
  yonedaComparisonId clampQ top3

open HomotopicalAlgebra

/-- The one-object, one-morphism category on a carrier in `Type 1`. -/
def PtOne : Type 1 := PUnit.{2}

instance : Category.{0} PtOne where
  Hom _ _ := PUnit.{1}
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

instance (X Y : PtOne) : Subsingleton (X ⟶ Y) := inferInstanceAs (Subsingleton PUnit)

/-- The point of `PtOne`. -/
def ptOne : PtOne := PUnit.unit

instance : CategoryWithWeakEquivalences PtOne := ⟨⊤⟩
instance : CategoryWithCofibrations PtOne := ⟨⊤⟩
instance : CategoryWithFibrations PtOne := ⟨⊤⟩

/-- The limit cone of a diagram in `PtOne`. -/
def ptOneCone {J : Type} [SmallCategory J] (F : J ⥤ PtOne) : LimitCone F where
  cone := ⟨ptOne, ⟨fun _ ↦ ⟨⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  isLimit := ⟨fun _ ↦ ⟨⟩, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The colimit cocone of a diagram in `PtOne`. -/
def ptOneCocone {J : Type} [SmallCategory J] (F : J ⥤ PtOne) : ColimitCocone F where
  cocone := ⟨ptOne, ⟨fun _ ↦ ⟨⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  isColimit := ⟨fun _ ↦ ⟨⟩, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩

instance : HasFiniteLimits PtOne := ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨ptOneCone F⟩⟩⟩⟩
instance : HasFiniteColimits PtOne := ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨ptOneCocone F⟩⟩⟩⟩

/-- The lift in a square of `PtOne`. -/
def ptOneLift {A B X Y : PtOne} {i : A ⟶ B} {p : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f i p g) : sq.LiftStruct where
  l := ⟨⟩
  fac_left := Subsingleton.elim _ _
  fac_right := Subsingleton.elim _ _

instance {A B X Y : PtOne} (i : A ⟶ B) (p : X ⟶ Y) : HasLiftingProperty i p where
  sq_hasLift sq := ⟨⟨ptOneLift sq⟩⟩

/-- The factorisation `f = f ≫ 𝟙` in `PtOne`. -/
def ptOneFact (W₁ W₂ : MorphismProperty PtOne) (h₁ : ∀ {X Y : PtOne} (f : X ⟶ Y), W₁ f)
    (h₂ : ∀ {X Y : PtOne} (f : X ⟶ Y), W₂ f) {X Y : PtOne} (f : X ⟶ Y) :
    W₁.MapFactorizationData W₂ f where
  Z := Y
  i := f
  p := 𝟙 Y
  hi := h₁ f
  hp := h₂ _

instance : (trivialCofibrations PtOne).HasFactorization (fibrations PtOne) :=
  ⟨fun f ↦ ⟨ptOneFact _ _ (fun _ ↦ ⟨trivial, trivial⟩) (fun _ ↦ trivial) f⟩⟩

instance : (cofibrations PtOne).HasFactorization (trivialFibrations PtOne) :=
  ⟨fun f ↦ ⟨ptOneFact _ _ (fun _ ↦ trivial) (fun _ ↦ ⟨trivial, trivial⟩) f⟩⟩

instance : ModelCategory PtOne where
  cm2 := by
    change (⊤ : MorphismProperty PtOne).HasTwoOutOfThreeProperty
    exact { comp_mem := fun _ _ _ _ ↦ trivial, of_postcomp := fun _ _ _ _ ↦ trivial
            of_precomp := fun _ _ _ _ ↦ trivial }
  cm3a := ⟨fun _ _ ↦ by constructor⟩
  cm3b := ⟨fun _ _ ↦ by constructor⟩
  cm3c := ⟨fun _ _ ↦ by constructor⟩

/-- `Δ[0]` as a Kan complex. -/
def kanPt : ObjectProperty.FullSubcategory fun Y : SSet.{0} => SSet.KanComplex Y :=
  ⟨Δ[0], by
    open SSet.modelCategoryQuillen in
    exact (isFibrant_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2 inferInstance⟩

/-- The constant functor `Map(∗, -) = Δ[0]`. -/
def ptMap : FibrantObject PtOne ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{0} =>
    SSet.KanComplex Y :=
  (Functor.const _).obj kanPt

instance (A B : (weakEquivalences PtOne).Localization) : Subsingleton (A ⟶ B) := by
  have : (𝟭 PtOne).IsLocalization (weakEquivalences PtOne) :=
    Functor.IsLocalization.for_id _ fun _ _ f _ ↦ ⟨⟨⟨⟩, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩⟩
  let E := Localization.uniq (weakEquivalences PtOne).Q (𝟭 PtOne) (weakEquivalences PtOne)
  exact ⟨fun f g ↦ E.functor.map_injective (Subsingleton.elim _ _)⟩

instance : Subsingleton (SSet.π₀ (Δ[0] : SSet.{0})) :=
  ⟨fun a b ↦ by
    induction a
    induction b
    exact congrArg _ ((ThinTools.eq_pt _).trans (ThinTools.eq_pt _).symm)⟩

/-- `π₀ Δ[0] ≃ Hom_{ho}(∗, Y)`: both are points. -/
def ptπ₀Equiv (Y : FibrantObject PtOne) : SSet.π₀ (ptMap.obj Y).obj ≃
    ((weakEquivalences PtOne).Q.obj ptOne ⟶ (weakEquivalences PtOne).Q.obj Y.obj) :=
  haveI : Subsingleton (SSet.π₀ (ptMap.obj Y).obj) :=
    inferInstanceAs (Subsingleton (SSet.π₀ (Δ[0] : SSet.{0})))
  Equiv.ofBijective (fun _ ↦ (weakEquivalences PtOne).Q.map ⟨⟩)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0),
      Subsingleton.elim _ _⟩⟩

/-- Every map `Δ[0] ⟶ Δ[0]` is a weak equivalence. -/
theorem ptWeq (f : (Δ[0] : SSet.{0}) ⟶ Δ[0]) : SSet.IsWeakEquivalence f := by
  obtain rfl : f = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  intro K _
  exact ⟨fun g => ⟨g, by rw [Category.id_comp]; exact Relation.EqvGen.refl _⟩,
    fun h h' e => by rwa [Category.id_comp, Category.id_comp] at e⟩

/-- Left exactness of `N(Map(∗, -))`, fibrations: their images are Kan fibrations. -/
theorem ptMap_map_mem_fibrations ⦃x y : (nerve (FibrantObject PtOne)) _⦋0⦌⦄ (p : Edge x y) :
    (nerveMap ptMap).app _ p.edge ∈ SSet.kanQuillenFibrationData.fibrations := by
  have e : ∀ f : (Δ[0] : SSet.{0}) ⟶ Δ[0], SSet.modelCategoryQuillen.J.rlp f := fun f => by
    obtain rfl : f = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    exact MorphismProperty.rlp_of_isIso _ _
  exact e _

/-- Left exactness of `N(Map(∗, -))`, weak equivalences: every image is one. -/
theorem ptMap_map_mem_weakEquivalences ⦃x y : (nerve (FibrantObject PtOne)) _⦋0⦌⦄
    (p : Edge x y) :
    (nerveMap ptMap).app _ p.edge ∈ SSet.kanQuillenFibrationData.weakEquivalences :=
  ptWeq _

/-- The mapping space `Map(∗, -) = Δ[0]` of the point of `PtOne`, from condition (a). Not an inhabitant: it takes (a) as a hypothesis. -/
def mappingSpacePtOfContinuous (h : SSet.FibrationData.IsHomotopyContinuous.{0}
    (fibrantObjectsFibrationData PtOne) SSet.kanQuillenFibrationData (nerveMap ptMap)) :
    MappingSpace PtOne ptOne where
  functor := ptMap
  isHomotopyContinuous := h
  π₀Equiv := ptπ₀Equiv
  π₀Equiv_naturality _ _ := Subsingleton.elim _ _

end HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.MappingSpace
