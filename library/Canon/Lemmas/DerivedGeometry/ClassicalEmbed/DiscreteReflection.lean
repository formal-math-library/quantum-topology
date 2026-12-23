import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SpacesDiscreteReflection

/-!
# The reflection of animated algebras onto the discrete ones

Applying the discretisation of spaces to all values reflects animated algebras onto those with
constant values, by a homotopy stationary on these whose tracks it inverts.

## Main definitions and results

* `DerivedGeometry.animatedAlgebras.discretePart k`: animated algebras with constant values.
* `DerivedGeometry.animatedAlgebras.reflection`, `reflectionHomotopy`: the reflection, with the
  hypotheses of `InfinityCat.LeftLocalization.restricts_preimage`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite
  SSet InfinityCat CoherentNerve

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable (k : Type u) [CommRing k]

/-- The object of spaces at a vertex. -/
abbrev spaceObj (x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) : InfinityCat.Kan.{u} :=
  (show EnrichedFunctor SSet (SimplicialThickening (ULift (Fin 1))) InfinityCat.Kan.{u} from x).obj
    ⟨⟨0⟩⟩

/-- The evaluation of animated algebras at polynomial algebras. -/
abbrev evaluation :
    opIndex (PolynomialAlgebraCat k) ⊗ animatedAlgebras k ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  uncurry (animatedAlgebras.ι k)

/-- The animated algebras all whose values are constant spaces. -/
def discretePart : (animatedAlgebras k).Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | ∀ o : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌,
    IsConstantSpace (spaceObj ((evaluation k).app _ (o, v)))}

/-- Discretisation of all values, as a homotopy in all functors. -/
def valuesHomotopy : Δ[1] ⊗ animatedAlgebras k ⟶
    (ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
  curry (lift ((opIndex (PolynomialAlgebraCat k) ◁ snd _ _) ≫ evaluation k)
    (snd _ _ ≫ fst _ _) ≫ discretiseHomotopy.{u})

/-- An end of the homotopy. -/
theorem lift_valuesHomotopy (ε : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ valuesHomotopy k =
      curry (evaluation k ≫
        lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm ε)) ≫ discretiseHomotopy.{u}) := by
  rw [valuesHomotopy, ← curry_natural_left]
  refine congrArg curry ?_
  ext d x
  rfl

/-- The homotopy starts at the inclusion. -/
theorem lift_zero_valuesHomotopy :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ valuesHomotopy k = animatedAlgebras.ι k := by
  rw [lift_valuesHomotopy]
  exact (congrArg (fun φ => curry (evaluation k ≫ φ)) ι₀_discretiseHomotopy.{u}).trans
    ((congrArg curry (Category.comp_id _)).trans (curry_uncurry _))

/-- The homotopy ends at the discretisation of all values. -/
theorem lift_one_valuesHomotopy :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ valuesHomotopy k =
      curry (evaluation k ≫ mapOfEnriched discretise.{u}) := by
  rw [lift_valuesHomotopy]
  exact congrArg (fun φ => curry (evaluation k ≫ φ)) ι₁_discretiseHomotopy.{u}

variable {k}

/-- A conjugate by equalities, read on the underlying simplicial sets. -/
theorem conj_hom {A A' B' B : InfinityCat.Kan.{u}} (hA : A = A') (g : A' ⟶ B') (hB : B' = B)
    (a : A.obj = A'.obj) (b : B'.obj = B.obj) :
    eqToHom a ≫ g.hom ≫ eqToHom b = (eqToHom hA ≫ g ≫ eqToHom hB).hom := by
  subst hA hB
  simp

/-- A functor carries a conjugate by equalities to one. -/
theorem map_conj {D : Type*} [Category D] (F : InfinityCat.Kan.{u} ⥤ D)
    {A A' B' B : InfinityCat.Kan.{u}}
    (hA : A = A') (g : A' ⟶ B') (hB : B' = B) :
    F.map (eqToHom hA ≫ g ≫ eqToHom hB) =
      eqToHom (congrArg F.obj hA) ≫ F.map g ≫ eqToHom (congrArg F.obj hB) := by
  subst hA hB
  simp

/-- The map of an edge of spaces is that of the shortest path. -/
theorem edgeMap_eq (σ : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌) :
    SSet.infinityCategoryOfSpaces.edgeMap σ =
      ((underlying (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
        InfinityCat.Kan.{u} from σ)).map
        (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).hom := by
  rw [SSet.infinityCategoryOfSpaces.edgeMap, underlying_map]
  refine congrArg (fun q => ((homEquiv' _ _).symm
    (((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      InfinityCat.Kan.{u} from σ).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) q)).hom) ?_
  exact congrArg _ (path_eq_edgePath _)

/-- Evaluation at a vertex is the map of the vertex. -/
theorem lift_const_evaluation (v : (animatedAlgebras k) _⦋0⦌) :
    lift (𝟙 _) (const v) ≫ evaluation k = homOfVertex ((animatedAlgebras.ι k).app _ v) := by
  rw [← homOfVertex_curry, curry_uncurry]

/-- Discretised values preserve finite products. -/
theorem isProductPreservingAlgebra_discretise
    {p : opIndex (PolynomialAlgebraCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hp : IsProductPreservingAlgebra k p) :
    IsProductPreservingAlgebra k (p ≫ mapOfEnriched discretise.{u}) := by
  let X : PolynomialAlgebraCat k → InfinityCat.Kan.{u} := fun a => spaceObj (p.app _ (opVertex a))
  refine ⟨?_, fun R S => ?_⟩
  · have hb := hp.1.bijective_mapπ₀
    have : IsIso (toUnit (discretise.obj (X ⟨0⟩)).obj) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      have : IsIso ((discretiseIso (X ⟨0⟩)).inv.hom) :=
        inferInstanceAs (IsIso ((ObjectProperty.ι _).map (discretiseIso (X ⟨0⟩)).inv))
      obtain ⟨h₁, h₂⟩ := (isIso_iff_bijective ((discretiseIso (X ⟨0⟩)).inv.hom.app d)).1
        inferInstance
      rw [isIso_iff_bijective]
      refine ⟨fun a b _ => h₁ ?_, fun t => ?_⟩
      · exact hb.1 (Subsingleton.elim (α := π₀ (𝟙_ SSet.{u})) (h := ⟨fun c c' => by
          induction c using π₀.rec with
          | mk a => induction c' using π₀.rec with
            | mk b => rfl⟩) _ _)
      · obtain ⟨c, -⟩ := hb.2 (π₀.mk (PUnit.unit : (𝟙_ SSet.{u}) _⦋0⦌))
        obtain ⟨a, -⟩ := h₂ c
        exact ⟨a, Subsingleton.elim (α := PUnit) _ _⟩
    exact @isHomotopyEquivalence_of_isIso _ _ _ this
  · have key : ∀ {a b : PolynomialAlgebraCat k} (f : a ⟶ b), ∃ g : X b ⟶ X a,
        spaceMap p f = g.hom ∧
          spaceMap (p ≫ mapOfEnriched discretise.{u}) f = ((underlying discretise).map g).hom := by
      intro a b f
      let σ := p.app _ (opEdge f)
      let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
        InfinityCat.Kan.{u} := σ
      have eb : X b = S.obj ⟨⟨0⟩⟩ := by
        change spaceObj (p.app _ (opVertex b)) = _
        rw [show opVertex b = (opIndex (PolynomialAlgebraCat k)).δ 1 (opEdge f) from
          ComposableArrows.ext₀ rfl, δ_naturality_apply]
        rfl
      have ea : S.obj ⟨⟨1⟩⟩ = X a := by
        change _ = spaceObj (p.app _ (opVertex a))
        rw [show opVertex a = (opIndex (PolynomialAlgebraCat k)).δ 0 (opEdge f) from
          ComposableArrows.ext₀ rfl, δ_naturality_apply]
        rfl
      let g := (underlying S).map (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
      refine ⟨eqToHom eb ≫ g ≫ eqToHom ea, ?_, ?_⟩
      · rw [spaceMap, edgeMap_eq σ]
        exact conj_hom eb g ea _ _
      · rw [spaceMap, edgeMap_eq, map_conj (underlying discretise.{u}) eb g ea]
        refine (congrArg (fun φ => eqToHom _ ≫ φ ≫ eqToHom _) (congrArg InducedCategory.Hom.hom
          (underlying_comp_map S discretise.{u} (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
            (Fin.zero_le (1 : Fin 2)))))).trans ?_
        exact conj_hom _ ((underlying discretise).map g) _ _ _
    obtain ⟨i, hi, hi'⟩ := key (R.inl S)
    obtain ⟨j, hj, hj'⟩ := key (R.inr S)
    have h : IsHomotopyEquivalence (lift i.hom j.hom) := by
      rw [← hi, ← hj]
      exact hp.2 R S
    have := isIso_lift_discretise i j h
    rw [TakesToProduct, hi', hj']
    exact @isHomotopyEquivalence_of_isIso _ _ _ this

variable (k) in
/-- All values of the homotopy are animated algebras. -/
theorem range_valuesHomotopy_le :
    Subcomplex.range (valuesHomotopy k) ≤ InfinityCat.fullSubcomplex _
      {F | IsProductPreservingAlgebra k (homOfVertex F)} := by
  rintro d _ ⟨z, rfl⟩ v
  rw [← NatTrans.naturality_apply]
  change IsProductPreservingAlgebra k (homOfVertex
    ((valuesHomotopy k).app _ ((Δ[1] ⊗ animatedAlgebras k).map v.op z)))
  generalize (Δ[1] ⊗ animatedAlgebras k).map v.op z = w
  obtain ⟨τ, a⟩ := w
  obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective τ
  rw [show (valuesHomotopy k).app _ (stdSimplex.obj₀Equiv.symm ε, a) =
    (lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ valuesHomotopy k).app _ a by
      rw [NatTrans.comp_app_apply]
      exact congrArg (fun t => (valuesHomotopy k).app _ (t, a))
        ((congrArg (fun h => (Δ[1] : SSet.{u + 1}).map h _) (Quiver.Hom.unop_inj
          (Subsingleton.elim _ _) : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _)).trans
            (Functor.map_id_apply (Δ[1] : SSet.{u + 1}) _ _)).symm]
  have ha : IsProductPreservingAlgebra k (homOfVertex ((animatedAlgebras.ι k).app _ a)) :=
    InfinityCat.vertex_mem_fullSubcomplex_iff _ |>.1 a.2
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := by fin_cases ε <;> simp
  · rw [lift_zero_valuesHomotopy]
    exact ha
  · rw [lift_one_valuesHomotopy]
    exact cast (congrArg (IsProductPreservingAlgebra k) ((homOfVertex_curry _ a).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ mapOfEnriched discretise.{u}) (lift_const_evaluation a)))).symm)
      (isProductPreservingAlgebra_discretise ha)

variable (k) in
/-- The homotopy from the identity of animated algebras to the reflection. -/
def reflectionHomotopy : Δ[1] ⊗ animatedAlgebras k ⟶ animatedAlgebras k :=
  Subcomplex.lift (valuesHomotopy k) (range_valuesHomotopy_le k)

/-- Values of the homotopy are values of the homotopy of spaces. -/
theorem evaluation_reflectionHomotopy {d : SimplexCategoryᵒᵖ}
    (o : (opIndex (PolynomialAlgebraCat k)).obj d) (τ : (Δ[1] : SSet.{u + 1}).obj d)
    (a : (animatedAlgebras k).obj d) :
    (evaluation k).app d (o, (reflectionHomotopy k).app d (τ, a)) =
      discretiseHomotopy.app d ((evaluation k).app d (o, a), τ) := by
  have e : (opIndex (PolynomialAlgebraCat k) ◁ reflectionHomotopy k) ≫ evaluation k =
      lift ((opIndex (PolynomialAlgebraCat k) ◁ snd _ _) ≫ evaluation k) (snd _ _ ≫ fst _ _) ≫
        discretiseHomotopy.{u} := by
    rw [evaluation, ← uncurry_natural_left]
    exact uncurry_curry _
  exact congrArg (fun φ => φ.app d (o, (τ, a))) e

/-- The homotopy is stationary on the discrete part. -/
theorem whiskerLeft_ι_reflectionHomotopy :
    Δ[1] ◁ (discretePart k).ι ≫ reflectionHomotopy k = snd _ _ ≫ (discretePart k).ι := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  rw [← cancel_mono (animatedAlgebras.ι k)]
  apply uncurry_injective
  rw [Category.assoc, Category.assoc, uncurry_natural_left, uncurry_natural_left,
    uncurry_natural_left, uncurry_natural_left]
  ext d ⟨o, τ, a, ha⟩
  refine (evaluation_reflectionHomotopy o τ a).trans ?_
  refine discretiseHomotopy_app_of_constant _ τ fun ⟨i⟩ => ?_
  have h := ha (SimplexCategory.const ⦋0⦌ d.unop i.down)
    ((opIndex (PolynomialAlgebraCat k)).map (SimplexCategory.const ⦋0⦌ d.unop i.down).op o)
  have e := NatTrans.naturality_apply (evaluation k) (SimplexCategory.const ⦋0⦌ d.unop i.down).op
    ((o, a) : (opIndex (PolynomialAlgebraCat k) ⊗ animatedAlgebras k).obj d)
  exact cast (congrArg (fun z => IsConstantSpace (spaceObj z)) e) h

/-- The values at the end of the homotopy are constant. -/
theorem range_lift_one_le :
    Subcomplex.range (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ reflectionHomotopy k) ≤
      discretePart k := by
  rintro d _ ⟨a, rfl⟩ v o
  rw [← NatTrans.naturality_apply]
  change IsConstantSpace (spaceObj ((evaluation k).app _ (o, (lift (const
    (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ reflectionHomotopy k).app _
      ((animatedAlgebras k).map v.op a))))
  generalize (animatedAlgebras k).map v.op a = b
  have e : (evaluation k).app _ (o, (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      reflectionHomotopy k).app _ b) =
      (mapOfEnriched discretise.{u}).app _ ((evaluation k).app _ (o, b)) :=
    (evaluation_reflectionHomotopy o _ b).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) ((evaluation k).app _ (o, b))) ι₁_discretiseHomotopy.{u})
  exact cast (congrArg (fun z => IsConstantSpace (spaceObj z)) e.symm)
    (isConstantSpace_discretise _)

variable (k) in
/-- The reflection of animated algebras onto the discrete part. -/
def reflection : animatedAlgebras k ⟶ (discretePart k : SSet.{u + 1}) :=
  Subcomplex.lift (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ reflectionHomotopy k)
    range_lift_one_le

/-- The homotopy starts at the identity. -/
theorem lift_zero_reflectionHomotopy :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ reflectionHomotopy k = 𝟙 _ := by
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subcomplex.ι _))
  rw [← cancel_mono (animatedAlgebras.ι k), Category.assoc, Category.id_comp]
  exact lift_zero_valuesHomotopy k

/-- The homotopy ends at the reflection. -/
@[reassoc]
theorem lift_one_reflectionHomotopy :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ reflectionHomotopy k =
      reflection k ≫ (discretePart k).ι :=
  rfl

/-- The discrete part is a quasicategory. -/
theorem quasicategory_discretePart (k : Type u) [CommRing k] :
    SSet.Quasicategory (discretePart k : SSet.{u + 1}) :=
  have := animatedAlgebras.quasicategory k
  InfinityCat.quasicategory_fullSubcomplex _

/-- A simplicial endofunctor carries the edge of a morphism that it inverts to an invertible
edge. -/
theorem isInvertibleEdge_mapOfEnriched_ofNerve
    (G : EnrichedFunctor SSet.{u} InfinityCat.Kan.{u} InfinityCat.Kan.{u})
    {A B : InfinityCat.Kan.{u}} (f : A ⟶ B) [IsIso ((underlying G).map f)] :
    (SimplicialNerve InfinityCat.Kan.{u} : SSet.{u + 1}).IsInvertibleEdge
      ((mapOfEnriched G).app (op ⦋1⦌)
        ((ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  refine cast (congrArg _ (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (ofNerve_comp_mapOfEnriched G)).symm) ?_
  refine InfinityCat.LocalizationExistence.isInvertibleEdge_app (ofNerve InfinityCat.Kan.{u}) ?_
  refine cast (congrArg (nerve InfinityCat.Kan.{u}).IsInvertibleEdge ?_)
    (SSet.isInvertibleEdge_nerve_mk₁ ((underlying G).map f))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (k) in
/-- The homotopy as a map of values, before discretising them. -/
abbrev trackValues (a : (animatedAlgebras k) _⦋0⦌) :
    opIndex (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u} :=
  (opIndex (PolynomialAlgebraCat k) ◁ (lift (𝟙 Δ[1]) (const a) ≫ reflectionHomotopy k ≫
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ reflectionHomotopy k)) ≫ evaluation k

/-- A component of a discretised track is the discretised edge of the map to the
discretisation. -/
theorem lift_const_trackValues (a : (animatedAlgebras k) _⦋0⦌)
    (o : (opIndex (PolynomialAlgebraCat k)) _⦋0⦌) :
    SSet.yonedaEquiv (lift (const o) (𝟙 Δ[1]) ≫ trackValues k a) =
      (mapOfEnriched discretise.{u}).app (op ⦋1⦌) ((ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (discretiseUnit (spaceObj ((evaluation k).app _ (o, a)))))) := by
  let S := (evaluation k).app _ (o, a)
  refine Eq.trans ?_ (congrArg ((mapOfEnriched discretise.{u}).app (op ⦋1⦌))
    (transformation_app_edge (C := InfinityCat.Kan.{u}) (D := InfinityCat.Kan.{u})
      (F₀ := EnrichedFunctor.id SSet.{u} InfinityCat.Kan.{u}) (F₁ := discretise.{u})
      (discretiseUnit.{u})
      (isNatural_stationaryUnit _ isNatural_componentsUnit)
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) InfinityCat.Kan.{u}
        from S)))
  let t : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let o₁ : (opIndex (PolynomialAlgebraCat k)) _⦋1⦌ :=
    (opIndex (PolynomialAlgebraCat k)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op o
  let a₁ : (animatedAlgebras k) _⦋1⦌ :=
    (animatedAlgebras k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a
  change (evaluation k).app _ (o₁, (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
    reflectionHomotopy k).app _ ((reflectionHomotopy k).app _ (t, a₁))) = _
  refine (evaluation_reflectionHomotopy o₁ _ _).trans ?_
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) ((evaluation k).app _
    (o₁, (reflectionHomotopy k).app _ (t, a₁)))) ι₁_discretiseHomotopy.{u}).trans ?_
  refine congrArg ((mapOfEnriched discretise.{u}).app _) ?_
  refine (evaluation_reflectionHomotopy o₁ t a₁).trans ?_
  refine congrArg₂ (fun x y => discretiseHomotopy.app (op ⦋1⦌) (x, y)) ?_ ?_
  · exact (NatTrans.naturality_apply (evaluation k) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      ((o, a) : (opIndex (PolynomialAlgebraCat k) ⊗ animatedAlgebras k) _⦋0⦌)).trans
        (congrArg (fun h => SSet.infinityCategoryOfSpaces.{u}.map h S)
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    fin_cases i <;> rfl

/-- The reflection inverts every track of the homotopy. -/
theorem isInvertibleEdge_reflection_track (a : (animatedAlgebras k) _⦋0⦌) :
    (discretePart k : SSet.{u + 1}).IsInvertibleEdge
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const a) ≫ reflectionHomotopy k ≫ reflection k)) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  let b := SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const a) ≫ reflectionHomotopy k ≫ reflection k)
  have h : ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
        (SSet.yonedaEquiv (curry (trackValues k a))) :=
    InfinityCat.isInvertibleEdge_curry_of_components _ fun o => by
      rw [lift_const_trackValues]
      have := isIso_discretise_discretiseUnit (spaceObj ((evaluation k).app _ (o, a)))
      exact isInvertibleEdge_mapOfEnriched_ofNerve discretise.{u} _
  have e : curry (trackValues k a) = lift (𝟙 Δ[1]) (const a) ≫ reflectionHomotopy k ≫
      reflection k ≫ (discretePart k).ι ≫ animatedAlgebras.ι k := by
    rw [trackValues, curry_natural_left, evaluation, curry_uncurry, Category.assoc, Category.assoc,
      Category.assoc, lift_one_reflectionHomotopy_assoc]
  rw [e, ← Category.assoc, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_comp, Category.assoc] at h
  have := animatedAlgebras.quasicategory k
  have := quasicategory_discretePart k
  obtain ⟨I⟩ := h
  have h₁ := InfinityCat.isInvertibleEdge_fullSubcomplex (b.1 : (animatedAlgebras k) _⦋1⦌)
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  have h₂ := InfinityCat.isInvertibleEdge_fullSubcomplex b h₁
  obtain ⟨J⟩ := h₂.nonempty_invStruct
  exact ⟨J⟩

end DerivedGeometry.animatedAlgebras
