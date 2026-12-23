import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Space.Sanity
import Canon.Models.FinalPoint.Vertex
import Canon.Lemmas.InfinityCat.KanNerveIntervalColimit
import Canon.Lemmas.SSet.SpacesNerve.IntervalApex
import Canon.Lemmas.SSet.SpacesNerve.TwoPoints
import Canon.Lemmas.Quasicategory.ShapeIso

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  EnrichedCategory Limits Simplicial

namespace SSet

namespace GeometricRealizationSanity

open ExactFunctorSanity SpaceSanity

/-- Morphisms between paths of a simplicial thickening are unique. -/
instance subsingleton_pathHom {J : Type*} [LinearOrder J] (A B : SimplicialThickening J)
    (I I' : A ⟶ B) : Subsingleton (I ⟶ I') :=
  ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- A path from a point to itself is the singleton. -/
theorem path_self_eq {J : Type*} [LinearOrder J] {A : SimplicialThickening J} (I I' : A ⟶ A) :
    I = I' :=
  SimplicialThickening.hom_ext A A I I' fun t =>
    ⟨fun h => by rw [le_antisymm (I.le_right t h) (I.left_le t h)]; exact I'.left,
      fun h => by rw [le_antisymm (I'.le_right t h) (I'.left_le t h)]; exact I.left⟩

/-- The hom-object `A ⟶ A` of a simplicial thickening is subterminal. -/
theorem sub_nerve_path_self {J : Type u} [LinearOrder J] (A : SimplicialThickening J)
    {Z : SSet.{u}} (f g : Z ⟶ (A ⟶[SSet.{u}] A)) : f = g :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => path_self_eq _ _) (fun _ _ _ => Subsingleton.elim _ _))

/-- The component of a simplicial functor on the paths `A → A` is the identity family. -/
theorem map_self_eq {J : Type u} [LinearOrder J]
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening J) KanComplexCat.{u})
    (A : SimplicialThickening J) : F.map A A = toUnit _ ≫ eId SSet (F.obj A) := by
  rw [← Category.id_comp (F.map A A),
    ← sub_nerve_path_self (Z := A ⟶[SSet.{u}] A) A (toUnit _ ≫ eId SSet A) (𝟙 _),
    Category.assoc, F.map_id]

/-- Two simplicial functors on a thickening whose restrictions along `F` agree have equal
components on every pair `a ≤ b` fixed, with everything above `a`, by `F`. -/
theorem heq_map_of_heq_comp {J : Type u} [LinearOrder J]
    (x x' : EnrichedFunctor SSet.{u} (SimplicialThickening J) KanComplexCat.{u}) (F : J →o J)
    (a b : J) (ha : F a = a) (hb : F b = b) (hfix : ∀ k, a ≤ k → F k = k)
    (h : HEq (((SimplicialThickening.functor F).comp SSet x).map ⟨a⟩ ⟨b⟩)
      (((SimplicialThickening.functor F).comp SSet x').map ⟨a⟩ ⟨b⟩)) :
    HEq (x.map ⟨a⟩ ⟨b⟩) (x'.map ⟨a⟩ ⟨b⟩) := by
  have key : ∀ (a' b' : J) (_ : a' = a) (_ : b' = b)
      (Φ : ((⟨a⟩ : SimplicialThickening J) ⟶ ⟨b⟩) ⥤ ((⟨a'⟩ : SimplicialThickening J) ⟶ ⟨b'⟩)),
      (∀ I, (Φ.obj I).I = I.I) →
      HEq (nerveMap Φ ≫ x.map ⟨a'⟩ ⟨b'⟩) (nerveMap Φ ≫ x'.map ⟨a'⟩ ⟨b'⟩) →
      HEq (x.map ⟨a⟩ ⟨b⟩) (x'.map ⟨a⟩ ⟨b⟩) := by
    rintro a' b' rfl rfl Φ hΦ hh
    obtain rfl : Φ = 𝟭 _ :=
      CategoryTheory.Functor.ext (fun I => SimplicialThickening.Path.ext (hΦ I))
      (fun _ _ _ => Subsingleton.elim _ _)
    have e : nerveMap (𝟭 ((⟨a'⟩ : SimplicialThickening J) ⟶ ⟨b'⟩)) = 𝟙 _ := rfl
    rw [e, Category.id_comp, Category.id_comp] at hh
    exact hh
  exact key (F a) (F b) ha hb (SimplicialThickening.functorMap F ⟨a⟩ ⟨b⟩)
    (fun I => Set.ext fun k =>
      ⟨fun ⟨k', hk', hkk'⟩ => by rw [← hkk', hfix k' (I.left_le k' hk')]; exact hk',
        fun hk => ⟨k, hk, hfix k (I.left_le k hk)⟩⟩) h

/-- Exponentials out of a simplicial set without vertices are terminal. -/
noncomputable def isTerminalIhomOfIsEmpty {K : SSet.{u}} (hK : IsEmpty (K _⦋0⦌)) (Y : SSet.{u}) :
    IsTerminal ((ihom K).obj Y) :=
  IsTerminal.ofIso isTerminalTensorUnit
    (powZero (C := SSet.{u}) (B := Y) (isInitialOfIsEmpty hK)).symm

/-- A cocone of a diagram with initial domain is just its apex. -/
theorem isIso_coconeSpace_snd {K S : SSet.{u}} (hK : IsInitial K) (p : K ⟶ S) :
    IsIso (pullback.snd _ _ : coconeSpace p ⟶ S) := by
  have hT (Y : SSet.{u}) : IsTerminal ((ihom K).obj Y) :=
    IsTerminal.ofIso isTerminalTensorUnit (powZero (C := SSet.{u}) (B := Y) hK).symm
  have : IsIso (lift ((ihom K).map (S.evVertex 0)) ((ihom K).map (S.evVertex 1))) :=
    isIso_of_isTerminal (hT _) (isTerminalTensor (hT _) (hT _)) _
  infer_instance

/-- The lift of the empty simplicial set to the next universe is initial. -/
noncomputable def isInitialUliftEmpty : IsInitial (uliftFunctor.{u + 1}.obj emptySSet.{u}) :=
  isInitialOfIsEmpty ⟨fun x => isEmptyElim (ULift.down x : emptySSet.{u}.obj _)⟩

/-- An edge of `Spc` from a Kan complex with a vertex to a Kan complex without one is
impossible: its underlying map would send the vertex somewhere. -/
theorem false_of_edge_to_empty {a b : kanComplexNerve.{u} _⦋0⦌} (ε : kanComplexNerve.{u} _⦋1⦌)
    (h1 : kanComplexNerve.{u}.δ 1 ε = a) (h0 : kanComplexNerve.{u}.δ 0 ε = b)
    (ha : (a.obj ⟨⟨0⟩⟩).obj _⦋0⦌) (hb : IsEmpty ((b.obj ⟨⟨0⟩⟩).obj _⦋0⦌)) : False := by
  subst h1 h0
  exact hb.false ((kanComplexNerve.edgeMap ε).app _ ha)

/-- Evaluation `Q^{Δ¹} ⟶ Q` at a vertex `v` of `Δ¹`, after uncurrying. -/
theorem lift_const_uncurry {Z Q : SSet.{u}} (F : Z ⟶ (ihom Δ[1]).obj Q)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (const v) (𝟙 Z) ≫ uncurry F = F ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app Q := by
  rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Restricting `φ : Δ¹ × Z ⟶ Q` along a face on which the `Δ¹`-coordinate is constant `v`. -/
theorem map_app_of_const {Z Q : SSet.{u}} (φ : Δ[1] ⊗ Z ⟶ Q) {m q : ℕ}
    (p : (Δ[1] ⊗ Z) _⦋m⦌) (g : ⦋q⦌ ⟶ ⦋m⦌) (v : Fin 2) (hv : ∀ t, p.1 (g.toOrderHom t) = v) :
    Q.map g.op (φ.app _ p) =
      (lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 Z) ≫ φ).app _ (Z.map g.op p.2) := by
  rw [← NatTrans.naturality_apply]
  have ha : (Δ[1] : SSet.{u}).map g.op p.1 =
      (const (stdSimplex.obj₀Equiv.symm v) : Z ⟶ Δ[1]).app _ (Z.map g.op p.2) := by
    refine stdSimplex.ext _ _ fun t => ?_
    exact hv t
  change φ.app _ ((Δ[1] : SSet.{u}).map g.op p.1, Z.map g.op p.2) = _
  rw [ha]
  rfl

/-- The point of `homSpace Q x y` given by an edge `ε` from `x` to `y`. -/
noncomputable def homSpacePointOfEdge {Q : SSet.{u}} {x y : Q _⦋0⦌} (ε : Q _⦋1⦌)
    (h1 : Q.δ 1 ε = x) (h0 : Q.δ 0 ε = y) : Δ[0] ⟶ homSpace Q x y := by
  unfold homSpace
  refine pullback.lift (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm ε)) (𝟙 _) ?_
  have key (v : Fin 2) (z : Q _⦋0⦌)
      (hz : (const (stdSimplex.obj₀Equiv.symm v) : Δ[0] ⟶ Δ[1]) ≫ yonedaEquiv.symm ε = const z) :
      curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm ε) ≫
        lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Q = const z := by
    rw [← lift_const_uncurry, uncurry_curry, lift_fst_assoc, hz]
  have e1 : (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ yonedaEquiv.symm ε =
      const x := by
    apply yonedaEquiv.injective
    rw [← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h1,
      yonedaEquiv_const]
  have e0 : (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ yonedaEquiv.symm ε =
      const y := by
    apply yonedaEquiv.injective
    rw [← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, h0,
      yonedaEquiv_const]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, Category.id_comp]
    exact key 0 x e1
  · simp only [Category.assoc, lift_snd, Category.id_comp]
    exact key 1 y e0

/-- Restriction of exponentials is precomposition. -/
theorem curry_eHomWhiskerRight' {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The constant map `B ⟶ B^{Δ⁰}` is `curry snd`. -/
theorem toEHomStdSimplexZero_eq' (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

/-- The endpoint `i` of a transformation `ℓ : K ⟶ X^{Δ¹}`, uncurried, given as `q`. -/
theorem evVertex_cond' {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X))
    (q : K ⊗ W ⟶ X) (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = curry (q ≫ X.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ q := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight', curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  rw [← uncurry_natural_right, h, uncurry_curry, toEHomStdSimplexZero_eq']
  exact (curry_natural_left _ _).symm.trans (congrArg curry (whiskerLeft_snd _ _))

/-- The legs of a cocone `c` under `p : K ⟶ X` as one map `Δ¹ × K ⟶ X`. -/
noncomputable def legsMap {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    Δ[1] ⊗ K ⟶ X :=
  (Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
    uncurry (yonedaEquiv.symm (coconeLegs c)) : K ⟶ (ihom Δ[1]).obj X)) ≫ (ihom.ev Δ[1]).app X

/-- The legs map of a cocone restricted to `{i} × K`. -/
theorem legsMap_restrict {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (i : Fin 2) (q : K ⊗ Δ[0] ⟶ X)
    (h : yonedaEquiv.symm c ≫ pullback.fst _ _ ≫ (ihom K).map (X.evVertex i) =
      curry (q ≫ X.toEHomStdSimplexZero)) :
    lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ legsMap c =
      lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ q := by
  let ℓ := yonedaEquiv.symm c ≫ pullback.fst _ _
  have hℓ : yonedaEquiv.symm (coconeLegs c) = ℓ := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have key := evVertex_cond' ℓ q i (by rw [← h]; simp only [ℓ, Category.assoc])
  let G : K ⟶ K ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have e : lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ Δ[1] ◁ G =
      G ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, lift_fst, whiskerRight_fst, comp_const]
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, whiskerRight_snd, lift_snd,
        Category.id_comp, Category.comp_id]
  have hU₀ : Δ[1] ◁ (G ≫ uncurry (yonedaEquiv.symm (coconeLegs c))) ≫ (ihom.ev Δ[1]).app X =
      Δ[1] ◁ G ≫ uncurry (uncurry ℓ) := by
    rw [hℓ, MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).trans (congrArg _ (uncurry_eq (uncurry ℓ)).symm)
  have hU : legsMap c = Δ[1] ◁ G ≫ uncurry (uncurry ℓ) := hU₀
  rw [hU, ← Category.assoc, e]
  simp only [Category.assoc, key, lift_snd_assoc]
  rfl

/-- The legs of a cocone at `{0} × K` are the diagram. -/
theorem legsMap_zero {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ legsMap c = p := by
  rw [legsMap_restrict c 0 (fst K Δ[0] ≫ p) ?_]
  · simp only [lift_fst_assoc, Category.id_comp]
  · have := congrArg (fun t ↦ yonedaEquiv.symm c ≫ t ≫ fst _ _) (pullback.condition
      (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
      (g := lift (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))
        (curry (snd K X ≫ X.toEHomStdSimplexZero))))
    simp only [Category.assoc, lift_fst, comp_const] at this
    rw [this, ← yonedaEquiv_symm_zero, diagramVertex, Equiv.symm_apply_apply, Category.assoc]

/-- The legs of a cocone at `{1} × K` are constant at the apex. -/
theorem legsMap_one {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 K) ≫ legsMap c = const (coconeApex c) := by
  rw [legsMap_restrict c 1 (snd K Δ[0] ≫ yonedaEquiv.symm c ≫ pullback.snd _ _) ?_]
  · have hc : yonedaEquiv.symm c ≫ pullback.snd _ _ = const (coconeApex c) := by
      rw [← yonedaEquiv_symm_zero]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [lift_snd_assoc, hc, comp_const]
  · have := congrArg (fun t ↦ yonedaEquiv.symm c ≫ t ≫ snd _ _) (pullback.condition
      (f := lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))
      (g := lift (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)))
        (curry (snd K X ≫ X.toEHomStdSimplexZero))))
    simp only [Category.assoc, lift_snd] at this
    rw [this, ← Category.assoc (yonedaEquiv.symm c),
      ← curry_natural_left (yonedaEquiv.symm c ≫ pullback.snd _ _)
        (snd K X ≫ X.toEHomStdSimplexZero), whiskerLeft_snd_assoc]
    simp only [Category.assoc]

/-- The empty Kan complex. -/
noncomputable def emptyKan : KanComplexCat.{u} := ⟨emptySSet, kanComplex_of_isEmpty inferInstance⟩

/-- The empty space `∅`, as a vertex of `Spc`. -/
noncomputable def emptyVertex : kanComplexNerve.{u} _⦋0⦌ :=
  kanComplexNerve.ofKanComplex emptyKan

/-- The edge of `Spc` from `∅` to a Kan complex `W`: the simplicial functor on the thickening of
`[1]` with `0 ↦ ∅`, `1 ↦ W`, the unique maps out of `∅` and the identity on paths `1 → 1`. -/
noncomputable def emptyEdge (W : KanComplexCat.{u}) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{u} (Fin 2))) KanComplexCat.{u} where
  obj i := ![emptyKan, W] i.as.down
  map
    | ⟨⟨0⟩⟩, _ => (isTerminalIhomEmpty _).from _
    | ⟨⟨1⟩⟩, ⟨⟨1⟩⟩ => toUnit _ ≫ eId SSet W
    | ⟨⟨1⟩⟩, ⟨⟨0⟩⟩ => (isInitialOfIsEmpty isEmpty_path_one_zero).to _
  map_id := by
    rintro ⟨⟨i⟩⟩
    fin_cases i
    · exact (isTerminalIhomEmpty _).hom_ext _ _
    · change eId SSet _ ≫ toUnit _ ≫ eId SSet W = eId SSet W
      rw [← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _), Category.id_comp]
  map_comp := by
    rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨k⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first
      | exact (isTerminalIhomEmpty _).hom_ext _ _
      | (change eComp SSet _ _ _ ≫ toUnit _ ≫ eId SSet W =
            (toUnit _ ≫ eId SSet W ⊗ₘ toUnit _ ≫ eId SSet W) ≫ eComp SSet W W W
         rw [tensorHom_eComp_const, ← Category.assoc, toUnit_unique (_ ≫ _) (toUnit _)])
      | (refine (isInitialOfIsEmpty ?_).hom_ext _ _
         exact ⟨fun p => isEmpty_path_one_zero.false p.1⟩)
      | (refine (isInitialOfIsEmpty ?_).hom_ext _ _
         exact ⟨fun p => isEmpty_path_one_zero.false p.2⟩)

/-- The vertex of `Spc` at a Kan complex `K` has the value `K`. -/
theorem ofKanComplex_obj
    (K : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    (kanComplexNerve.ofKanComplex K).obj ⟨⟨0⟩⟩ = K :=
  rfl

/-- The value of the point of `Spc` is the simplicial set `Δ⁰`. -/
theorem point_obj : ((kanComplexNerve.point.{u}).obj ⟨⟨0⟩⟩).obj = Δ[0] :=
  rfl

/-- Every vertex of `Spc` is the vertex at its Kan complex. -/
theorem eq_ofKanComplex (w : kanComplexNerve.{u} _⦋0⦌) :
    w = kanComplexNerve.ofKanComplex (w.obj ⟨⟨0⟩⟩) := by
  refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ => by fin_cases i; rfl) fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ => ?_
  fin_cases i; fin_cases j
  exact eq_of_heq ((comp_eqToHom_heq _ _).trans (heq_of_eq (map_self_eq w _)))

/-- The vertex at a Kan complex remembers it: `∅` and the point are different vertices. -/
theorem emptyVertex_ne_point : emptyVertex.{u} ≠ kanComplexNerve.point := fun h => by
  have h' : emptySSet.{u} = Δ[0] :=
    congrArg (fun σ : kanComplexNerve.{u} _⦋0⦌ => (σ.obj ⟨⟨0⟩⟩).obj) h
  have : IsEmpty ((Δ[0] : SSet.{u}) _⦋0⦌) := by rw [← h']; infer_instance
  exact this.false (stdSimplex.obj₀Equiv.symm 0)

/-- The source of the edge from `∅` is `∅`. -/
theorem δ_one_emptyEdge (W : KanComplexCat.{u}) :
    kanComplexNerve.{u}.δ 1 (emptyEdge W) = emptyVertex :=
  EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ => by fin_cases i; rfl)
    (fun _ _ => (isTerminalIhomEmpty _).hom_ext _ _)

/-- The target of the edge from `∅` to `W` is `W`. -/
theorem δ_zero_emptyEdge (W : KanComplexCat.{u}) :
    kanComplexNerve.{u}.δ 0 (emptyEdge W) = kanComplexNerve.ofKanComplex W := by
  refine EnrichedFunctor.ext _ (fun ⟨⟨i⟩⟩ => by fin_cases i; rfl) fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ => ?_
  fin_cases i; fin_cases j
  exact eq_of_heq ((comp_eqToHom_heq _ _).trans (heq_of_eq (map_self_eq _ _)))

/-- Two maps `Δ¹ × Z ⟶ Spc`, constant at `∅` on `{0} × Z` and agreeing on `{1} × Z`, are equal:
each simplex of `Δ¹ × Z` splits into a part over `0`, whose hom-objects out of `∅` are points,
and a part over `1`, a face on which the two maps agree. -/
theorem eq_of_restrict {Z : SSet.{u + 1}} (φ φ' : Δ[1] ⊗ Z ⟶ kanComplexNerve.{u})
    (h0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ φ = const emptyVertex)
    (h0' : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ φ' = const emptyVertex)
    (h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ φ =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ φ') : φ = φ' := by
  have hv (v : Fin 2) : lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 Z) ≫ φ =
      lift (const (stdSimplex.obj₀Equiv.symm v)) (𝟙 Z) ≫ φ' := by
    fin_cases v
    · exact h0.trans h0'.symm
    · exact h1
  refine NatTrans.ext (funext fun ⟨⟨m⟩⟩ => ConcreteCategory.hom_ext _ _ fun p => ?_)
  have face (q : ℕ) (g : ⦋q⦌ ⟶ ⦋m⦌) (v : Fin 2) (hg : ∀ t, p.1 (g.toOrderHom t) = v) :
      kanComplexNerve.{u}.map g.op (φ.app _ p) = kanComplexNerve.{u}.map g.op (φ'.app _ p) := by
    rw [map_app_of_const φ p g v hg, map_app_of_const φ' p g v hg, hv v]
  have val : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  have hobj : ∀ X, (φ.app _ p).obj X = (φ'.app _ p).obj X := by
    rintro ⟨⟨i⟩⟩
    exact congrArg (fun σ : kanComplexNerve.{u} _⦋0⦌ => σ.obj ⟨⟨0⟩⟩)
      (face 0 (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) (p.1 i) fun _ => rfl)
  refine EnrichedFunctor.ext _ hobj fun X Y => ?_
  rcases X with ⟨⟨i⟩⟩
  rcases Y with ⟨⟨j⟩⟩
  by_cases hij : i ≤ j
  · rcases val (p.1 i) with hi | hi
    · have hx := map_app_of_const φ' p (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) 0 fun _ => hi
      rw [h0'] at hx
      have hemp : (φ'.app _ p).obj ⟨⟨i⟩⟩ = emptyKan :=
        congrArg (fun σ : kanComplexNerve.{u} _⦋0⦌ => σ.obj ⟨⟨0⟩⟩) hx
      have hE : IsEmpty (((φ'.app _ p).obj ⟨⟨i⟩⟩).obj _⦋0⦌) := by
        rw [hemp]; exact (inferInstance : IsEmpty (emptySSet.{u}.obj _))
      exact (isTerminalIhomOfIsEmpty hE _).hom_ext _ _
    · apply eq_of_heq
      refine (comp_eqToHom_heq _ _).trans ?_
      let r : ⦋m⦌ ⟶ ⦋m⦌ :=
        SimplexCategory.mkHom ⟨fun t => max t i, fun _ _ h => max_le_max h le_rfl⟩
      have hr := face m r 1 fun t => by
        have : p.1 i ≤ p.1 (max t i) := stdSimplex.monotone_apply p.1 (le_max_right t i)
        rw [hi] at this
        exact le_antisymm (Fin.le_last _) this
      exact heq_map_of_heq_comp (φ.app _ p) (φ'.app _ p) r.toOrderHom.uliftMap ⟨i⟩ ⟨j⟩
        (congrArg ULift.up (max_self i)) (congrArg ULift.up (max_eq_left hij))
        (fun k hk => congrArg ULift.up (max_eq_left hk))
        (congr_arg_heq (fun σ : kanComplexNerve.{u} _⦋m⦌ => σ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩) hr)
  · refine (isInitialOfIsEmpty ?_).hom_ext _ _
    exact ⟨fun F => hij (show ULift.up i ≤ ULift.up j from SimplicialThickening.Path.le (F.obj 0))⟩

/-- Mapping spaces of `Spc` out of `∅` are subterminal. -/
theorem sub_homSpace_emptyVertex (y : kanComplexNerve.{u} _⦋0⦌) {Z : SSet.{u + 1}}
    (f g : Z ⟶ homSpace kanComplexNerve.{u} emptyVertex y) : f = g := by
  unfold homSpace at f g ⊢
  have hf := f ≫= pullback.condition
  have hg := g ≫= pullback.condition
  have f0 := hf =≫ fst _ _
  have f1 := hf =≫ snd _ _
  have g0 := hg =≫ fst _ _
  have g1 := hg =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const, Functor.id_obj] at f0 f1 g0 g1
  have f0' : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ uncurry (f ≫ pullback.fst _ _) =
      const emptyVertex := by rw [lift_const_uncurry, Category.assoc]; exact f0
  have g0' : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ uncurry (g ≫ pullback.fst _ _) =
      const emptyVertex := by rw [lift_const_uncurry, Category.assoc]; exact g0
  have f1' : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ uncurry (f ≫ pullback.fst _ _) =
      const y := by rw [lift_const_uncurry, Category.assoc]; exact f1
  have g1' : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) ≫ uncurry (g ≫ pullback.fst _ _) =
      const y := by rw [lift_const_uncurry, Category.assoc]; exact g1
  exact pullback.hom_ext (uncurry_injective (eq_of_restrict _ _ f0' g0' (f1'.trans g1'.symm)))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Characterisation, easiest instance: a cocone of the empty diagram is just its apex, so `X`
is `|∅|` exactly when `X` is an initial vertex of `Spc`. -/
theorem isGeometricRealization_empty_iff (X : kanComplexNerve.{u} _⦋0⦌) :
    IsGeometricRealization emptySSet.{u} X ↔ IsHomInitial kanComplexNerve.{u} X := by
  have := isIso_coconeSpace_snd isInitialUliftEmpty (constPointSpc emptySSet.{u})
  let φ := asIso
    (pullback.snd _ _ : coconeSpace (constPointSpc emptySSet.{u}) ⟶ kanComplexNerve.{u})
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ExactFunctorSanity.IsHomInitial.of_iso φ hc
  · intro hX
    exact ⟨φ.inv.app _ X, ExactFunctorSanity.IsHomInitial.of_iso φ.symm hX,
      φ.inv_hom_id_app_apply _ X⟩

/-- The empty Kan complex is initial in `Spc`: every mapping space out of `∅` is a
point (the edge `emptyEdge`, and no other simplex). -/
theorem isHomInitial_emptyVertex : IsHomInitial kanComplexNerve.{u} emptyVertex := by
  intro w
  obtain ⟨W, rfl⟩ : ∃ W, w = kanComplexNerve.ofKanComplex W := ⟨_, eq_ofKanComplex w⟩
  let pt := homSpacePointOfEdge (Q := kanComplexNerve.{u}) (emptyEdge W) (δ_one_emptyEdge W)
    (δ_zero_emptyEdge W)
  exact trivialFibrations_toUnit_of_isTerminal (IsTerminal.ofUniqueHom
    (fun Z => stdSimplex.isTerminalObj₀.from Z ≫ pt) fun _ _ => sub_homSpace_emptyVertex _ _ _)

/-- Test (node): `|∅|` is the empty space. -/
theorem isGeometricRealization_empty_empty :
    IsGeometricRealization emptySSet.{u} emptyVertex :=
  (isGeometricRealization_empty_iff _).2 isHomInitial_emptyVertex

/-- The point is not initial in `Spc`: there is no edge `∗ ⟶ ∅`. -/
theorem not_isHomInitial_point : ¬ IsHomInitial kanComplexNerve.{u} kanComplexNerve.point :=
  fun h =>
    let ⟨ε, h1, h0⟩ := exists_edge_of_isHomInitial h emptyVertex
    false_of_edge_to_empty ε h1 h0 (stdSimplex.obj₀Equiv.symm 0)
      (inferInstanceAs (IsEmpty (emptySSet.{u}.obj _)))

/-- Test (node): `|∅|` is not the point. -/
theorem not_isGeometricRealization_empty_point :
    ¬ IsGeometricRealization emptySSet.{u} kanComplexNerve.point := fun h =>
  not_isHomInitial_point ((isGeometricRealization_empty_iff _).1 h)

/-- Non-instance: no cocone of `∗` over `Δ⁰` has apex `∅`; its leg is an edge `∗ ⟶ ∅`. -/
theorem coconeApex_ne_emptyVertex (c : (coconeSpace (constPointSpc (Δ[0] : SSet.{u}))) _⦋0⦌) :
    coconeApex c ≠ emptyVertex := by
  intro hapex
  let k : (uliftFunctor.{u + 1}.obj (Δ[0] : SSet.{u})) _⦋0⦌ :=
    ULift.up (stdSimplex.obj₀Equiv.symm 0)
  have hE (i : Fin 2) : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      lift (𝟙 Δ[1]) (const k) ≫ legsMap c =
      const k ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ legsMap c := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  refine false_of_edge_to_empty (a := kanComplexNerve.point) (b := emptyVertex)
    (yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ legsMap c)) ?_ ?_
    (stdSimplex.obj₀Equiv.symm 0) (inferInstanceAs (IsEmpty (emptySSet.{u}.obj _)))
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, hE, legsMap_zero]
    exact yonedaEquiv_const kanComplexNerve.point
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, hE, legsMap_one, hapex]
    exact yonedaEquiv_const emptyVertex

/-- Non-instance: `|Δ⁰|` is not the empty space. -/
theorem not_isGeometricRealization_point_empty :
    ¬ IsGeometricRealization (Δ[0] : SSet.{u}) emptyVertex := fun ⟨c, _, hapex⟩ =>
  coconeApex_ne_emptyVertex c hapex

/-- The point is the geometric realization of `Δ⁰`: the colimit of the diagram with one vertex
is its value. -/
theorem isGeometricRealization_stdSimplex_zero :
    IsGeometricRealization (Δ[0] : SSet.{u}) kanComplexNerve.point := by
  let hK : IsTerminal (uliftFunctor.{u + 1}.obj (Δ[0] : SSet.{u})) :=
    IsTerminal.ofUniqueHom (fun _ => const (ULift.up (stdSimplex.obj₀Equiv.symm 0)))
      fun _ f => by
        ext n x
        exact ULift.ext _ _ (stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  have e : CoherentNerve.vertexOf (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩) = kanComplexNerve.point :=
    (eq_ofKanComplex _).trans (eq_ofKanComplex _).symm
  obtain ⟨c, hc, ha⟩ := KanNerveConstColimit.exists_isColimitCocone hK
    (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩)
  have key : ∀ (v : kanComplexNerve.{u} _⦋0⦌), v = kanComplexNerve.point →
      ∀ c : (coconeSpace (const v : uliftFunctor.{u + 1}.obj (Δ[0] : SSet.{u}) ⟶
        kanComplexNerve.{u})) _⦋0⦌, IsColimitCocone c → coconeApex c = v →
      IsGeometricRealization (Δ[0] : SSet.{u}) kanComplexNerve.point := by
    rintro v rfl c hc ha
    exact ⟨c, hc, ha⟩
  exact key _ e c hc ha

/-- The walking arrow is realized by the point: its realization inverts the arrow. -/
theorem isGeometricRealization_interval :
    IsGeometricRealization (Δ[1] : SSet.{u}) kanComplexNerve.point := by
  let X := kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩
  have e : CoherentNerve.vertexOf X = kanComplexNerve.point :=
    (eq_ofKanComplex _).trans (eq_ofKanComplex _).symm
  obtain ⟨c, hc, ha⟩ := KanNerveConstColimit.exists_isColimitCocone_interval X
  let i : uliftFunctor.{u + 1}.obj (Δ[1] : SSet.{u}) ≅ (Δ[1] : SSet.{u + 1}) :=
    NatIso.ofComponents fun _ ↦ Equiv.toIso
      (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm))
  obtain ⟨c', ha', hc'⟩ := ShapeIso.exists_cocone_iso_comp i _ c
  have hd : i.hom ≫ (const (CoherentNerve.vertexOf X) : (Δ[1] : SSet.{u + 1}) ⟶
      kanComplexNerve.{u}) = constPointSpc (Δ[1] : SSet.{u}) := by
    rw [comp_const, e]
    rfl
  unfold IsGeometricRealization
  rw [← hd]
  exact ⟨c', hc'.2 hc, ha'.trans (ha.trans e)⟩

/-- The simplicial set with two vertices and no other nondegenerate simplices. -/
abbrev twoVertices : SSet.{u} := InfinityCat.DiscreteDiagram.sset (ULift.{u} (Fin 2))

/-- The discrete space with two points. -/
noncomputable def twoPointVertex : kanComplexNerve.{u} _⦋0⦌ :=
  kanComplexNerve.ofKanComplex ⟨twoVertices, kanComplex_const _⟩

/-- The geometric realization of two vertices is the space with two points. -/
theorem isGeometricRealization_twoVertices :
    IsGeometricRealization twoVertices.{u} twoPointVertex := by
  obtain ⟨c, hc, h⟩ := SpacesTwoPoints.exists_isColimitCocone_twoPoints.{u}
  let σ := SpacesNerve.iso.{u}.inv
  let c₁ := (coconeSpaceMap σ SpacesTwoPoints.pairDiagram).app _ c
  have h₁ : IsColimitCocone c₁ := (mapsToColimit_iff σ c).1 (mapsToColimit_of_isIso σ h)
  let e : uliftFunctor.{u + 1}.obj twoVertices.{u} ≅ SpacesTwoPoints.Shape.{u} :=
    NatIso.ofComponents (fun _ => Equiv.toIso
      { toFun := fun x => ⟨x.down.down⟩
        invFun := fun x => ⟨⟨x.down⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) fun _ => rfl
  obtain ⟨c₂, ha₂, h₂⟩ := ShapeIso.exists_cocone_iso_comp e _ c₁
  have hp : σ.app _ SpacesNerve.point = kanComplexNerve.point :=
    SpacesNerve.iso.hom_inv_id_app_apply _ _
  have hd : e.hom ≫ SpacesTwoPoints.pairDiagram ≫ σ = constPointSpc twoVertices.{u} := by
    rw [const_comp, hp, comp_const]
    rfl
  have ha : coconeApex c₂ = twoPointVertex := by
    rw [ha₂, coconeApex_coconeSpaceMap, hc,
      show SpacesTwoPoints.two = SpacesNerve.iso.hom.app _ twoPointVertex from Subtype.ext
        ((NerveComponents.eq_vertexOf _).trans (NerveComponents.eq_vertexOf _).symm)]
    exact SpacesNerve.iso.hom_inv_id_app_apply _ _
  unfold IsGeometricRealization
  rw [← hd]
  exact ⟨c₂, h₂.2 h₁, ha⟩

/-- The walking arrow is not realized by two points: the arrow joins its two ends, so the
realization is not the discrete space on the vertices. -/
theorem not_isGeometricRealization_interval_twoPoints :
    ¬ IsGeometricRealization (Δ[1] : SSet.{u}) twoPointVertex := by
  rintro ⟨c, hc, hapex⟩
  let σ := SpacesNerve.iso.{u}.hom
  let i : (Δ[1] : SSet.{u + 1}) ≅ uliftFunctor.{u + 1}.obj (Δ[1] : SSet.{u}) :=
    NatIso.ofComponents fun _ ↦ Equiv.toIso
      (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm)).symm
  obtain ⟨c', ha', hc'⟩ := ShapeIso.exists_cocone_iso_comp i _ c
  let c₁ := (coconeSpaceMap σ (i.hom ≫ constPointSpc (Δ[1] : SSet.{u}))).app _ c'
  have h₁ : IsColimitCocone c₁ :=
    (mapsToColimit_iff σ c').1 (mapsToColimit_of_isIso σ (hc'.2 hc))
  have ha : coconeApex c₁ = σ.app _ twoPointVertex := by
    rw [coconeApex_coconeSpaceMap, ha', hapex]
  have hd : (i.hom ≫ constPointSpc (Δ[1] : SSet.{u})) ≫ σ = const SpacesNerve.point := by
    rw [show i.hom ≫ constPointSpc (Δ[1] : SSet.{u}) = const kanComplexNerve.point from
      comp_const _ _, const_comp]
    rfl
  have key : ∀ (q : (Δ[1] : SSet.{u + 1}) ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}))
      (c₂ : (coconeSpace q) _⦋0⦌), q = const SpacesNerve.point → IsColimitCocone c₂ →
        Subsingleton (π₀ (NerveComponents.value (coconeApex c₂))) := by
    rintro q c₂ rfl h₂
    have : Subsingleton ((NerveComponents.value SpacesNerve.point.{u}) _⦋0⦌) :=
      ⟨fun a b => (SpacesTwoPoints.eq_ptSimplex a).trans (SpacesTwoPoints.eq_ptSimplex b).symm⟩
    have : Subsingleton (π₀ (NerveComponents.value SpacesNerve.point.{u})) :=
      π₀.mk_surjective.subsingleton
    exact NerveComponents.subsingleton_π₀_coconeApex_interval c₂ h₂
  have h := key _ c₁ hd h₁
  rw [ha] at h
  have h' : Subsingleton (π₀ twoVertices.{u}) := h
  exact zero_ne_one (α := Fin 2) (congrArg ULift.down
    (InfinityCat.π₀_mk_const_injective (ULift.{u} (Fin 2)) (Subsingleton.elim _ _)
      : ULift.up.{u} (0 : Fin 2) = ULift.up 1))

/-- Defining property: the point is a terminal object of `Spc`; the mapping space of `Spc` from
any space `w` into it is contractible (its map to `Δ⁰` is a trivial fibration). -/
theorem trivialFibrations_toUnit_homSpace_point (w : kanComplexNerve.{u} _⦋0⦌) :
    trivialFibrations (toUnit (homSpace kanComplexNerve.{u} w kanComplexNerve.point)) :=
  isHomTerminal_pt w

/-- The same, with the library's name for terminal vertices. -/
theorem isHomTerminal_point : IsHomTerminal kanComplexNerve.{u} kanComplexNerve.point :=
  isHomTerminal_pt

/-- Terminality separates the point from the empty space: `∅` is not terminal in `Spc`, because
the mapping space from the point to `∅` has no vertex. -/
theorem not_isHomTerminal_emptyVertex : ¬ IsHomTerminal kanComplexNerve.{u} emptyVertex := by
  intro h
  obtain ⟨v⟩ := nonempty_of_trivialFibrations (h kanComplexNerve.point)
  obtain ⟨ε, h1, h0⟩ := exists_edge_of_homSpace v
  exact false_of_edge_to_empty ε h1 h0 (stdSimplex.obj₀Equiv.symm 0)
    (inferInstanceAs (IsEmpty (emptySSet.{u}.obj _)))

/-- The point is determined up to equivalence in `Spc` by terminality: there is an edge of `Spc`
from every terminal vertex to the point and back. -/
theorem exists_edges_of_isHomTerminal {t : kanComplexNerve.{u} _⦋0⦌}
    (ht : IsHomTerminal kanComplexNerve.{u} t) :
    (∃ ε : kanComplexNerve.{u} _⦋1⦌, kanComplexNerve.{u}.δ 1 ε = t ∧
        kanComplexNerve.{u}.δ 0 ε = kanComplexNerve.point) ∧
      ∃ ε : kanComplexNerve.{u} _⦋1⦌, kanComplexNerve.{u}.δ 1 ε = kanComplexNerve.point ∧
        kanComplexNerve.{u}.δ 0 ε = t := by
  constructor
  · obtain ⟨v⟩ := nonempty_of_trivialFibrations (isHomTerminal_pt t)
    exact exists_edge_of_homSpace v
  · obtain ⟨v⟩ := nonempty_of_trivialFibrations (ht kanComplexNerve.point)
    exact exists_edge_of_homSpace v

/-- Value: the functor `∗ : C → Spc` takes the value `∗`, the point, at every vertex of `C`. -/
theorem constPointSpc_app (C : SSet.{u}) (x : (uliftFunctor.{u + 1}.obj C) _⦋0⦌) :
    (constPointSpc C).app _ x = kanComplexNerve.point :=
  rfl

/-- Uniqueness: two geometric realizations of `C` are joined by edges of `Spc` in both
directions, those of the two initial cocones. -/
theorem exists_edges_of_isGeometricRealization {C : SSet.{u}}
    {X X' : kanComplexNerve.{u} _⦋0⦌} (h : IsGeometricRealization C X)
    (h' : IsGeometricRealization C X') : Nonempty (Edge X X') ∧ Nonempty (Edge X' X) := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  constructor
  · obtain ⟨ε, h1, h0⟩ := exists_edge_of_isHomInitial hc c'
    exact ⟨(Edge.mk ε h1 h0).map (pullback.snd _ _)⟩
  · obtain ⟨ε, h1, h0⟩ := exists_edge_of_isHomInitial hc' c
    exact ⟨(Edge.mk ε h1 h0).map (pullback.snd _ _)⟩

/-- Isomorphic simplicial sets have the same geometric realizations. -/
theorem isGeometricRealization_of_iso {C C' : SSet.{u}} (i : C' ≅ C)
    {X : kanComplexNerve.{u} _⦋0⦌} (h : IsGeometricRealization C X) :
    IsGeometricRealization C' X := by
  obtain ⟨c, hc, ha⟩ := h
  obtain ⟨c', ha', hc'⟩ := ShapeIso.exists_cocone_iso_comp (uliftFunctor.{u + 1}.mapIso i) _ c
  have hd : (uliftFunctor.{u + 1}.mapIso i).hom ≫ constPointSpc C = constPointSpc C' :=
    comp_const _ _
  unfold IsGeometricRealization
  rw [← hd]
  exact ⟨c', hc'.2 hc, ha'.trans ha⟩

end GeometricRealizationSanity

end SSet
