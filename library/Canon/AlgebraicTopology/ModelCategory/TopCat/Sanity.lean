import Canon.AlgebraicTopology.ModelCategory.Equivariant.Basic
import Canon.AlgebraicTopology.ModelCategory.TopCat

universe u w v u'

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Topology Topology.Homotopy
  unitInterval

open scoped TopCat.modelCategoryQuillen SSet.modelCategoryQuillen

namespace ModelCategoryTopCat.Sanity

/-- An isomorphism of Delta-generated spaces is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_of_isIso {X Y : DeltaGenerated.{w}} (φ : X ⟶ Y) [IsIso φ] :
    DeltaGenerated.weakHomotopyEquivalences φ := by
  have h1 : ∀ x, (inv φ).hom.hom (φ.hom.hom x) = x := fun x =>
    congrArg (fun g : X ⟶ X => g.hom.hom x) (IsIso.hom_inv_id φ)
  have h2 : ∀ y, φ.hom.hom ((inv φ).hom.hom y) = y := fun y =>
    congrArg (fun g : Y ⟶ Y => g.hom.hom y) (IsIso.inv_hom_id φ)
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨ZerothHomotopy.lift
      (ZerothHomotopy.mk ∘ (inv φ).hom.hom)
      (fun _ _ p => ZerothHomotopy.sound (p.map (inv φ).hom.hom.continuous)), fun a => ?_,
      fun b => ?_⟩, fun n x => Function.bijective_iff_has_inverse.2 ⟨Quotient.map'
      (s₁ := GenLoop.Homotopic.setoid (Fin n) (φ.hom.hom x))
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x)
      (fun q => (⟨(inv φ).hom.hom.comp q.1, fun t ht =>
        (congrArg (inv φ).hom.hom (q.2 t ht)).trans (h1 x)⟩ : Ω^ (Fin n) X x))
      (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap (inv φ).hom.hom⟩), fun a => ?_, fun b => ?_⟩⟩
  · induction a with | mk x => exact congrArg ZerothHomotopy.mk (h1 x)
  · induction b with | mk y => exact congrArg ZerothHomotopy.mk (h2 y)
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun γ =>
      congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => h1 (γ.1 t)))
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) (φ.hom.hom x)) b fun γ =>
      congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => h2 (γ.1 t)))

/-- Degenerate case: the pointed realization of the one-point pointed simplicial set `∗` is a
one-point space (realization preserves the zero object).
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
theorem subsingleton_toTop_point :
    Subsingleton (PointedSSet.toTop.{0}.obj (Under.mk (𝟙 (𝟙_ SSet.{0})))).right :=
  ⟨fun a b => (Iso.hom_inv_id_apply SSet.toTopTensorUnitIso a).symm.trans
    ((congrArg (fun p => SSet.toTopTensorUnitIso.inv p) (Subsingleton.elim _ _)).trans
      (Iso.hom_inv_id_apply SSet.toTopTensorUnitIso b))⟩

/-- The `n`-simplices of `Sing Y` for `(Y, y)` in `T*` are the continuous maps `Δⁿ → Y`, and the
basepoint `n`-simplex is the constant map at `y`.
Catalogue: ht-def-pointed-geometric-realization-and-singular-complex-adjunctio. -/
theorem toPointedSSet_basepoint (Y : PointedCGWHTop.{u, w}) (n : SimplexCategoryᵒᵖ) :
    TopCat.toSSetObjEquiv Y.right.obj.toTop n
        ((PointedCGWHTop.toPointedSSet.obj Y).hom.app n PUnit.unit) =
      ContinuousMap.const _ (Y.hom.hom PUnit.unit) :=
  ContinuousMap.ext fun _ => rfl

/-- The `0`-sphere `S⁰ = {true, false}` in `Top*`, based at `true`. -/
def sphereZero : Under (TopCat.of PUnit.{1}) :=
  Under.mk (TopCat.ofHom ⟨fun _ => true, continuous_const⟩ : TopCat.of PUnit.{1} ⟶ TopCat.of Bool)

/-- The one-point pointed space. -/
def point : Under (TopCat.of PUnit.{1}) := Under.mk (𝟙 _)

/-- The collapse `S⁰ → ∗`. -/
def sphereZeroToPoint : sphereZero ⟶ point :=
  Under.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩) (by ext; rfl)

/-- Non-instance: the collapse `S⁰ → ∗` is not a weak equivalence of `Top*` (it is not injective on
`π₀`), although it is a Serre fibration.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
theorem not_weakEquivalence_sphereZeroToPoint :
    ¬ weakEquivalences (Under (TopCat.of PUnit.{1})) sphereZeroToPoint := by
  intro h
  have key := (h.1.1.eq_iff (a := ZerothHomotopy.mk true) (b := ZerothHomotopy.mk false)).1 rfl
  obtain ⟨γ⟩ : Joined (X := WithGeneratedByTopology (fun n : ℕ => Fin n → ℝ) Bool) true false :=
    Quotient.exact key
  have h01 := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (WithGeneratedByTopology.continuous_equiv.comp γ.continuous) (x := 0) (y := 1)
  have hft : WithGeneratedByTopology.equiv (X := fun n : ℕ => Fin n → ℝ) (Y := Bool) false =
      WithGeneratedByTopology.equiv (X := fun n : ℕ => Fin n → ℝ) (Y := Bool) true :=
    (congrArg (fun z => WithGeneratedByTopology.equiv z) γ.target).symm.trans
      (h01.symm.trans (congrArg (fun z => WithGeneratedByTopology.equiv z) γ.source))
  exact Bool.false_ne_true hft

/-- Degenerate case: an isomorphism of `T*` is a weak equivalence, a fibration and a cofibration.
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
theorem isIso_mem_quillen {X Y : PointedCGWHTop.{u, w}} (f : X ⟶ Y) [IsIso f] :
    weakEquivalences PointedCGWHTop.{u, w} f ∧ fibrations PointedCGWHTop.{u, w} f ∧
      cofibrations PointedCGWHTop.{u, w} f :=
  ⟨weakHomotopyEquivalences_of_isIso
      (((PointedCGWHTop.toPointedTop ⋙ Under.forget _) ⋙ TopCat.toDeltaGenerated).map f),
    SSet.modelCategoryQuillen.J.rlp_of_isIso
      (((PointedCGWHTop.toPointedTop ⋙ Under.forget _) ⋙ TopCat.toSSet).map f),
    MorphismProperty.llp_of_isIso _ f⟩

/-- The real line `(ℝ, 0)` in `Top*`, based at the origin. -/
def realLine : Under (TopCat.of PUnit.{1}) :=
  Under.mk (TopCat.ofHom ⟨fun _ => (0 : ℝ), continuous_const⟩ : TopCat.of PUnit.{1} ⟶ TopCat.of ℝ)

/-- The basepoint inclusion `∗ → (ℝ, 0)`. -/
def originToReal : point ⟶ realLine :=
  Under.homMk (TopCat.ofHom ⟨fun _ => (0 : ℝ), continuous_const⟩) (by ext; rfl)

/-- The singular `1`-simplex `t ↦ t` of `ℝ` (the barycentric coordinate of vertex `1`). -/
noncomputable def pathSimplex : TopCat.toSSet.obj (TopCat.of ℝ) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm
    ⟨fun x => x.1 1, (continuous_apply 1).comp continuous_subtype_val⟩

/-- Non-instance: the basepoint inclusion `∗ → (ℝ, 0)` is not a fibration of `Top*`: the horn
`Λ[1, 0] → Δ[1]` does not lift against its `Sing`, taking the path `t ↦ t` (which would have to
factor through the point).
Catalogue: ht-def-quillen-model-structure-on-topological-spaces. -/
theorem not_fibration_originToReal :
    ¬ fibrations (Under (TopCat.of PUnit.{1})) originToReal := by
  intro h
  have hl := h _ (SSet.modelCategoryQuillen.horn_ι_mem_J 1 0)
  have sq : CommSq (SSet.const (TopCat.toSSetObj₀Equiv.symm PUnit.unit))
      Λ[1, 0].ι ((Under.forget (TopCat.of PUnit.{1}) ⋙ TopCat.toSSet).map originToReal)
      (SSet.yonedaEquiv.symm pathSimplex) := ⟨by
    apply SSet.horn.hom_ext
    intro j hj
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext z
    change (0 : ℝ) = (stdSimplex.map (SimplexCategory.δ (n := 0) 1) z : Fin 2 → ℝ) 1
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, eq_comm]
    refine Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 ?_
    fin_cases x
    decide⟩
  have hl2 := sq.fac_right
  have := congrArg (fun g => TopCat.toSSetObjEquiv (TopCat.of ℝ) (Opposite.op ⦋1⦌)
    (SSet.yonedaEquiv g) (stdSimplex.vertex 1)) hl2
  change (0 : ℝ) = _ at this
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  simp at this

variable {C : Type u'} [Category.{v} C] [ModelCategory C]

/-- A strict pullback square whose cospan `Y → Y' ← X'` has fibrant corner and fibration legs is
homotopy Cartesian.
Catalogue: ht-def-homotopy-pullback-square. -/
theorem isHomotopyPullback_of_isPullback {X X' Y Y' : C} {x : X ⟶ X'} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {y : Y ⟶ Y'} (h : IsPullback f x y f') [IsFibrant Y'] [Fibration y]
    [Fibration f'] : IsHomotopyPullback x f f' y := by
  refine ⟨h.w, Y, X', Y', 𝟙 _, 𝟙 _, 𝟙 _, y, f', by simp only [Category.id_comp, Category.comp_id],
    by simp only [Category.id_comp, Category.comp_id], inferInstance, Fibration.mem, Fibration.mem,
    WeakEquivalence.mem, WeakEquivalence.mem, WeakEquivalence.mem, ?_⟩
  convert (WeakEquivalence.mem : weakEquivalences C h.isoPullback.hom) using 1
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id f).trans h.isoPullback_hom_fst.symm)
  · exact (pullback.lift_snd _ _ _).trans ((Category.comp_id x).trans h.isoPullback_hom_snd.symm)

/-- Precomposing a homotopy Cartesian square with a weak equivalence `X₀ → X` gives a homotopy
Cartesian square; so the comparison map need only be a weak equivalence, not an isomorphism.
Catalogue: ht-def-homotopy-pullback-square. -/
theorem isHomotopyPullback_precomp {X X' Y Y' X₀ : C} {x : X ⟶ X'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {y : Y ⟶ Y'} (hsq : IsHomotopyPullback x f f' y) (e : X₀ ⟶ X) (he : weakEquivalences C e) :
    IsHomotopyPullback (e ≫ x) (e ≫ f) f' y := by
  obtain ⟨w, Z, Z', W, a, b, c, z, z', ha, hb, h1, h2, h3, h4, h5, h6, h7⟩ := hsq
  refine ⟨by simp only [Category.assoc, w], Z, Z', W, a, b, c, z, z', ha, hb, h1, h2, h3, h4, h5,
    h6, ?_⟩
  convert (weakEquivalences C).comp_mem _ _ he h7 using 1
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (e ≫ ·) (pullback.lift_fst _ _ _).symm).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (e ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm))

/-- Agreement: `IsHomotopyPullback x f f' y` is `IsHomotopyCartesian f x y f'` of
`Canon.AlgebraicTopology.ModelCategory.Equivariant.Basic`: the same replacement data, reordered.
Catalogue: ht-def-homotopy-pullback-square. -/
theorem isHomotopyPullback_iff_isHomotopyCartesian {X X' Y Y' : C} (x : X ⟶ X') (f : X ⟶ Y)
    (f' : X' ⟶ Y') (y : Y ⟶ Y') : IsHomotopyPullback x f f' y ↔ IsHomotopyCartesian f x y f' := by
  constructor
  · rintro ⟨w, Z, Z', W, a, b, c, z, z', ha, hb, hW, hz, hz', hwa, hwb, hwc, hl⟩
    have := (fibration_iff z).2 hz
    have := (fibration_iff z').2 hz'
    have := (weakEquivalence_iff a).2 hwa
    have := (weakEquivalence_iff b).2 hwb
    have := (weakEquivalence_iff c).2 hwc
    exact ⟨w, W, Z, Z', c, a, b, z, z', ha, hb, _, hW, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, (weakEquivalence_iff _).2 hl⟩
  · rintro ⟨w, W, Z, Z', c, a, b, z, z', ha, hb, hw, hW, hc, hwa, hwb, hz, hz', hl⟩
    exact ⟨w, Z, Z', W, a, b, c, z, z', ha, hb, hW, hz.mem, hz'.mem, hwa.mem, hwb.mem, hc.mem,
      hl.mem⟩

/-- The model structure on `Type` whose weak equivalences are the isomorphisms and in
which every map is a fibration and a cofibration. -/
abbrev isoModelType : ModelCategory (Type u) where
  categoryWithFibrations := ⟨⊤⟩
  categoryWithCofibrations := ⟨⊤⟩
  categoryWithWeakEquivalences := ⟨MorphismProperty.isomorphisms _⟩
  cm2 := by dsimp [weakEquivalences]; infer_instance
  cm3a := by dsimp [weakEquivalences]; infer_instance
  cm3b := ⟨fun _ _ ↦ trivial⟩
  cm3c := ⟨fun _ _ ↦ trivial⟩
  cm4a i p _ hi _ := by
    have : IsIso i := hi.mem
    infer_instance
  cm4b i p _ _ hp := by
    have : IsIso p := hp.mem
    infer_instance
  cm5a := ⟨fun f ↦ ⟨⟨_, 𝟙 _, f, by simp, ⟨trivial, MorphismProperty.isomorphisms.infer_property _⟩,
    trivial⟩⟩⟩
  cm5b := ⟨fun f ↦ ⟨⟨_, f, 𝟙 _, by simp, trivial,
    ⟨trivial, MorphismProperty.isomorphisms.infer_property _⟩⟩⟩⟩

/-- The collapse `Bool ⟶ PUnit` in `Type`. -/
def boolToPUnit : Bool ⟶ PUnit.{1} := ↾fun _ => PUnit.unit

section IsoModelType

attribute [local instance] isoModelType

/-- Non-instance: in the isomorphism model structure on `Type` (every object fibrant, every map a
fibration), the commuting square `Bool → ∗`, `Bool → ∗` over `∗ = ∗` is not homotopy Cartesian:
its comparison map `Bool → ∗ ×_∗ ∗` is not a bijection.
Catalogue: ht-def-homotopy-pullback-square. -/
theorem not_isHomotopyPullback_bool :
    ¬ IsHomotopyPullback boolToPUnit boolToPUnit (𝟙 PUnit) (𝟙 PUnit) := by
  rintro ⟨w, Z, Z', W, a, b, c, z, z', ha, hb, -, -, -, -, -, -, hl⟩
  set L := pullback.lift (f := z) (g := z') (boolToPUnit ≫ a) (boolToPUnit ≫ b)
    (by simp only [Category.assoc, ha, hb]) with hL
  have : IsIso L := hl
  have h := (cancel_mono L).1 (show (↾fun _ => false : PUnit.{1} ⟶ Bool) ≫ L =
      (↾fun _ => true) ≫ L by
    apply pullback.hom_ext <;>
      simp only [hL, Category.assoc, pullback.lift_fst, pullback.lift_snd] <;> rfl)
  exact Bool.false_ne_true (congrArg (fun g => g PUnit.unit) h)

end IsoModelType

/-- A strict pullback square of spaces with Serre-fibration verticals is a homotopy
pullback, its comparison map being a homeomorphism.
Catalogue: ht-def-homotopy-pullback-3. -/
theorem isHomotopyPullback_of_isPullback_top {D E A B : TopCat.{w}} {g : D ⟶ E} {p : D ⟶ A}
    {q : E ⟶ B} {f : A ⟶ B} (h : IsPullback p g f q) (hp : TopCat.IsSerreFibration p)
    (hq : TopCat.IsSerreFibration q) : TopCat.IsHomotopyPullback g p q f := by
  refine ⟨hp, hq, h.w, ?_⟩
  convert weakHomotopyEquivalences_of_isIso (TopCat.toDeltaGenerated.map h.isoPullback.hom)
    using 2
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm
  · exact (pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm

/-- The inclusion of the origin `∗ → ℝ¹`. -/
def origin : TopCat.of PUnit.{1} ⟶ TopCat.of (Fin 1 → ℝ) :=
  TopCat.ofHom ⟨fun _ => 0, continuous_const⟩

/-- Non-instance: the strict pullback `∗ = ∗ ×_{ℝ¹} ∗` of the origin along itself is not a homotopy
pullback, since `∗ → ℝ¹` is not a Serre fibration (the path `t ↦ t` does not lift).
Catalogue: ht-def-homotopy-pullback-3. -/
theorem not_isHomotopyPullback_origin :
    ¬ TopCat.IsHomotopyPullback (𝟙 (TopCat.of PUnit.{1})) (𝟙 _) origin origin := by
  rintro ⟨-, hq, -⟩
  obtain ⟨G, -, hG⟩ := hq 0 (ContinuousMap.const _ PUnit.unit)
    (⟨fun ct _ => (ct.2 : ℝ), by fun_prop⟩ : C((I^(Fin 0)) × I, Fin 1 → ℝ)) (fun _ => rfl)
  have h1 := congrFun (DFunLike.congr_fun hG ((isEmptyElim : Fin 0 → I), 1)) 0
  change (0 : ℝ) = 1 at h1
  exact zero_ne_one h1

end ModelCategoryTopCat.Sanity
