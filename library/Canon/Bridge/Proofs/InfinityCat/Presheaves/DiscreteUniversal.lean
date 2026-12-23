import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Universal elements of corepresentable functors to discrete spaces

In the nerve of a category a map into a mapping space is determined by its values at vertices, so
a morphism `x ⟶ R z` composition with which is bijective is a universal arrow of nerves.  As sets
embed fully faithfully in spaces, a functor to Kan complexes isomorphic to a corepresentable
functor to discrete spaces has a universal element in the infinity-category of spaces, the
corepresenting one.

## Main results

* `InfinityCat.isUniversalArrow_of_bijective`
* `InfinityCat.isFullyFaithful_discreteMap`
* `InfinityCat.isUniversalArrow_of_corepresentable`
-/

universe u v

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

namespace MapSpace

variable {E : Type u} [Category.{v} E] {a b : (nerve E) _⦋0⦌}

/-- Maps into a mapping space of a nerve that give the same edge at every vertex are equal. -/
theorem hom_ext_of_vertexEdge {M : SSet.{max u v}} {g g' : M ⟶ SSet.mapSpace (nerve E) a b}
    (h : ∀ m : M _⦋0⦌, vertexEdge (g.app _ m) = vertexEdge (g'.app _ m)) : g = g' := by
  refine family_injective (cylinder_hom_ext ?_ ?_ fun m => ?_)
  · rw [ι₀_family, ι₀_family]
  · rw [ι₁_family, ι₁_family]
  · have key : ∀ χ : M ⟶ SSet.mapSpace (nerve E) a b,
        SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ family χ) =
          (vertexEdge (χ.app _ m)).edge := fun χ => by
      refine congrArg SSet.yonedaEquiv ?_
      rw [family, lift_whiskerRight_assoc, const_comp]
    have hσ : M.σ 0 m = M.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op m :=
      congrArg (fun θ => M.map θ m)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    rw [hσ]
    exact (TwoCells.component_eq_app _ _).symm.trans ((key g).trans
      ((congrArg Edge.edge (h m)).trans ((key g').symm.trans (TwoCells.component_eq_app _ _))))

/-- The two ends of an edge of a mapping space of a nerve are one edge of the nerve. -/
theorem vertexEdge_δ_eq (e : (SSet.mapSpace (nerve E) a b) _⦋1⦌) :
    vertexEdge ((SSet.mapSpace (nerve E) a b).δ 1 e) =
      vertexEdge ((SSet.mapSpace (nerve E) a b).δ 0 e) := by
  let M := SSet.mapSpace (nerve E) a b
  let H : (Δ[0] : SSet.{max u v}) ⊗ Δ[1] ⟶ M := snd _ _ ≫ SSet.yonedaEquiv.symm e
  have h : Nonempty (SSet.Homotopy (SSet.const (M.δ 1 e) : Δ[0] ⟶ M) (SSet.const (M.δ 0 e))) :=
    ⟨{ h := H
       h₀ := ι₀_snd_edge (Edge.mk' e) _
       h₁ := ι₁_snd_edge (Edge.mk' e) _
       rel := by ext _ ⟨⟨_, h⟩, _⟩; simp at h }⟩
  have := homMk_vertexEdge_eq ((nonempty_homotopy_iff _ _).1 h) (stdSimplex.obj₀Equiv.symm 0)
  rw [SSet.const_app_vertex, SSet.const_app_vertex] at this
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (vertexEdge (M.δ 1 e)) (Edge.id b)
    (vertexEdge (M.δ 0 e))).2 (by
      rw [show HomotopyCategory.homMk (Edge.id b).toTruncated = 𝟙 _ from
        HomotopyCategory.homMk_id _, Category.comp_id]
      exact this)
  refine nerve.homEquiv.injective ?_
  have := nerve.homEquiv_comp s
  exact ((congrArg (_ ≫ ·) (nerve.homEquiv_id _)).trans (Category.comp_id _)).symm.trans this

/-- All the vertices of a simplex of a mapping space of a nerve give one edge of the nerve. -/
theorem vertexEdge_map_eq {m : SimplexCategory} (σ : (SSet.mapSpace (nerve E) a b).obj (op m))
    (φ ψ : ⦋0⦌ ⟶ m) :
    vertexEdge ((SSet.mapSpace (nerve E) a b).map φ.op σ) =
      vertexEdge ((SSet.mapSpace (nerve E) a b).map ψ.op σ) := by
  let M := SSet.mapSpace (nerve E) a b
  have key : ∀ i j : Fin (m.len + 1), i ≤ j →
      vertexEdge (M.map (SimplexCategory.const ⦋0⦌ m i).op σ) =
        vertexEdge (M.map (SimplexCategory.const ⦋0⦌ m j).op σ) := by
    intro i j hij
    have e₁ : M.δ 1 (M.map (SimplexCategory.mkOfLe i j hij).op σ) =
        M.map (SimplexCategory.const ⦋0⦌ m i).op σ := by
      refine (M.map_comp_apply _ _ σ).symm.trans
        (congrArg (fun θ => M.map θ σ) (Quiver.Hom.unop_inj ?_))
      ext t : 3
      fin_cases t
      rfl
    have e₀ : M.δ 0 (M.map (SimplexCategory.mkOfLe i j hij).op σ) =
        M.map (SimplexCategory.const ⦋0⦌ m j).op σ := by
      refine (M.map_comp_apply _ _ σ).symm.trans
        (congrArg (fun θ => M.map θ σ) (Quiver.Hom.unop_inj ?_))
      ext t : 3
      fin_cases t
      rfl
    rw [← e₁, ← e₀]
    exact vertexEdge_δ_eq _
  rw [SimplexCategory.eq_const_of_zero φ, SimplexCategory.eq_const_of_zero ψ]
  rcases le_total (φ.toOrderHom 0) (ψ.toOrderHom 0) with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

end MapSpace

section Nerve

variable {D : Type (max (u + 1) v)} [Category.{v} D] {E : Type (max (u + 1) v)} [Category.{u} E]
  {P : (nerve D : SSet.{max (u + 1) v}) ⟶ nerve E} {x : (nerve E) _⦋0⦌} {z : (nerve D) _⦋0⦌}

/-- An arrow to a value of a map of nerves composition with which is bijective is a universal
arrow. -/
theorem isUniversalArrow_of_bijective (e : Edge x (P.app _ z))
    (h : ∀ y : (nerve D) _⦋0⦌, Function.Bijective
      fun f : Edge z y => nerve.homEquiv e ≫ nerve.homEquiv (f.map P)) :
    IsUniversalArrow P e := by
  intro y
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap (G := P) e y
  refine ⟨φ, hφ, ?_⟩
  have key : ∀ v, nerve.homEquiv e ≫ nerve.homEquiv ((MapSpace.vertexEdge v).map P) =
      nerve.homEquiv (MapSpace.vertexEdge (φ.app _ v)) := fun v => by
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 (hφ.homMk_comp v)
    exact nerve.homEquiv_comp s
  have hinj : ∀ v w, φ.app _ v = φ.app _ w → MapSpace.vertexEdge v = MapSpace.vertexEdge w :=
    fun v w hvw => (h y).1 (by
      show nerve.homEquiv e ≫ _ = nerve.homEquiv e ≫ _
      rw [key v, key w, hvw])
  have : IsIso φ := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ φ fun n => ?_
    rw [isIso_iff_bijective]
    obtain ⟨⟨n⟩⟩ := n
    refine ⟨fun σ τ hστ => SSet.yonedaEquiv.symm.injective (MapSpace.hom_ext_of_vertexEdge fun m => ?_),
      fun ρ => ?_⟩
    · refine hinj _ _ ?_
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_comp, hστ]
    · let ρ₀ := (SSet.mapSpace (nerve E) x (P.app _ y)).map
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op ρ
      obtain ⟨f, hf⟩ := (h y).2 (nerve.homEquiv (MapSpace.vertexEdge ρ₀))
      obtain ⟨v, hv⟩ := MapSpace.exists_vertexEdge_eq f
      refine ⟨SSet.yonedaEquiv (SSet.const v : Δ[n] ⟶ _), ?_⟩
      refine SSet.yonedaEquiv.symm.injective (MapSpace.hom_ext_of_vertexEdge fun m => ?_)
      rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, const_comp,
        SSet.const_app_vertex]
      refine Eq.trans (nerve.homEquiv.injective ?_)
        (MapSpace.vertexEdge_map_eq ρ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
          (stdSimplex.objEquiv m))
      rw [← key v, hv]
      exact hf
  exact DerivedGeometry.isHomotopyEquivalence_of_isIso φ

end Nerve

/-- Sets embed fully faithfully in spaces as the discrete spaces. -/
theorem isFullyFaithful_discreteMap : IsFullyFaithful discreteMap.{u} := by
  refine componentsAdjunction.{u}.isFullyFaithful_of_counit ?_
  exact (isInvertibleTransformation_nerveHomotopy_iff componentsConstantIso.hom).2
    fun j => inferInstance

open FunctorNerve

/-- The map of nerves of the edge of a morphism is the image of the morphism. -/
theorem homEquiv_map_mapOfFunctor {A : Type} [Category.{u} A] {E : Type (u + 1)}
    [Category.{u} E] (F : A ⥤ E) {a b : A} (g : a ⟶ b) :
    nerve.homEquiv ((nerve.edgeMk ((AsSmall.up (C := A)).map g)).map (mapOfFunctor F)) =
      F.map g :=
  (nerve.homEquiv_apply _).trans ((Category.id_comp _).trans (Category.comp_id _))

section Natural

variable {A : Type} [Category.{u} A] {E : Type (u + 1)} [Category.{u} E] {F F' : A ⥤ E}

/-- The cylinder of a natural transformation between functors out of a small category. -/
def smallNerveHomotopy (α : F ⟶ F') : smallNerve.{u} A ⊗ Δ[1] ⟶ nerve E :=
  joinMap A 1 ≫ mapOfFunctor (Functor.uncurry.obj (ComposableArrows.mk₁ α))

theorem ι₀_smallNerveHomotopy (α : F ⟶ F') : ι₀ ≫ smallNerveHomotopy α = mapOfFunctor F := by
  ext n σ
  exact CategoryTheory.Functor.hext (fun _ => rfl)
    (fun a b f => heq_of_eq (Category.id_comp _))

theorem ι₁_smallNerveHomotopy (α : F ⟶ F') : ι₁ ≫ smallNerveHomotopy α = mapOfFunctor F' := by
  ext n σ
  exact CategoryTheory.Functor.hext (fun _ => rfl)
    (fun a b f => heq_of_eq (Category.id_comp _))

/-- At an object the cylinder is the component. -/
theorem component_smallNerveHomotopy (α : F ⟶ F') (a : A) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm ((AsSmall.up (C := A)).obj a)))
      (𝟙 Δ[1]) ≫ smallNerveHomotopy α) = ComposableArrows.mk₁ (α.app a) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (Functor.uncurry.obj (ComposableArrows.mk₁ α)).map (X := ((0 : Fin 2), a))
    (Y := ((1 : Fin 2), a)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 a) = α.app a
  simp

end Natural

/-- A point of a set, as a map of the one-point space to the discrete space. -/
def pointHom {T : Type u} (t : T) :
    (SSet.kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ : Kan.{u}) ⟶
      DerivedGeometry.discreteKanComplex.obj T :=
  ObjectProperty.homMk { app := fun _ => ↾fun _ => t }

/-- Edges of morphisms of Kan complexes compose as the morphisms do. -/
theorem homMk_comp_ofNerve {X Y Z : Kan.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {x y z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (ha : a.edge = (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (hb : b.edge = (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (hc : c.edge = (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g))) :
    HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  let s' := s.map (CoherentNerve.ofNerve Kan.{u})
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1
    ⟨Edge.CompStruct.mk s'.simplex (s'.d₂.trans ha.symm) (s'.d₀.trans hb.symm)
      (s'.d₁.trans hc.symm)⟩

/-- The point is the discrete space of one element. -/
theorem exists_isInvertibleEdge_point :
    ∃ ε : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
        (discreteMap.app _ (nerveEquiv.symm PUnit.{u + 1})),
      ε.edge = (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (pointHom PUnit.unit.{u + 1})) ∧ IsInvertibleEdge ε := by
  let p := pointHom PUnit.unit.{u + 1}
  have hp : IsHomotopyEquivalence p.hom := by
    have : IsIso p.hom := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro n
      rw [isIso_iff_bijective]
      exact ⟨fun a b _ => stdSimplex.objEquiv.injective
          (SimplexCategory.isTerminalZero.hom_ext _ _),
        fun _ => ⟨stdSimplex.const 0 0 n, rfl⟩⟩
    exact DerivedGeometry.isHomotopyEquivalence_of_isIso _
  exact ⟨Edge.mk ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ p))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl), rfl,
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      (isInvertibleEdge_mk'_of_isInvertibleEdge (isInvertibleEdge_ofNerve p hp))⟩

/-- A universal element of a functor to sets gives one of the functor to discrete spaces. -/
theorem exists_isUniversalArrow_comp_discreteMap {D : SSet.{u + 1}} [Quasicategory D]
    {P : D ⟶ (nerve (Type u) : SSet.{u + 1})} {z : D _⦋0⦌}
    {e : Edge (nerveEquiv.symm PUnit.{u + 1}) (P.app _ z)} (he : IsUniversalArrow P e) :
    ∃ η : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
        ((P ≫ discreteMap).app _ z), IsUniversalArrow (P ≫ discreteMap) η := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨ε, -, hε⟩ := exists_isInvertibleEdge_point.{u}
  have h : IsUniversalArrow (P ≫ discreteMap) (d := z) (e.map discreteMap) :=
    IsUniversalArrow.comp_of_compStruct
      (isUniversalArrow_id_of_isHomotopyEquivalence discreteMap
        (isFullyFaithful_iff.1 isFullyFaithful_discreteMap _)) he (Edge.CompStruct.idComp _)
  let e' : Edge (X := SSet.infinityCategoryOfSpaces.{u})
      (discreteMap.app _ (nerveEquiv.symm PUnit.{u + 1})) ((P ≫ discreteMap).app _ z) :=
    e.map discreteMap
  obtain ⟨η, hη⟩ := TwoCells.exists_homMk_eq (E := SSet.infinityCategoryOfSpaces.{u})
    (HomotopyCategory.homMk ε.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated)
  exact ⟨η, IsUniversalArrow.comp_left hε (e := e') h hη.symm⟩

/-- If a functor to Kan complexes receives, by homotopy equivalences, the discrete spaces of a
corepresentable functor, the corepresenting element is universal in the infinity-category of
spaces. -/
theorem isUniversalArrow_of_corepresentable {A : Type} [Category.{u} A]
    (G : A ⥤ Kan.{u}) (R : A ⥤ Type u) (α : R ⋙ DerivedGeometry.discreteKanComplex ⟶ G)
    (hα : ∀ a, IsHomotopyEquivalence (α.app a).hom) (d : A) (t : R.obj d)
    (h : ∀ y, Function.Bijective fun g : d ⟶ y => R.map g t)
    (η : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      ((mapOfFunctor G ≫ CoherentNerve.ofNerve Kan.{u}).app _
        (nerveEquiv.symm ((AsSmall.up (C := A)).obj d))))
    (hη : η.edge = (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (pointHom t ≫ α.app d))) :
    IsUniversalArrow (mapOfFunctor G ≫ CoherentNerve.ofNerve Kan.{u}) η := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let Pr : smallNerve.{u} A ⟶ (nerve (Type u) : SSet.{u + 1}) := mapOfFunctor R
  let d₀ : (smallNerve.{u} A) _⦋0⦌ := nerveEquiv.symm ((AsSmall.up (C := A)).obj d)
  let x₀ : (nerve (Type u) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm PUnit.{u + 1}
  let e₀ : Edge x₀ (Pr.app _ d₀) :=
    Edge.mk (ComposableArrows.mk₁ (↾fun (_ : PUnit.{u + 1}) => t))
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have he₀ : IsUniversalArrow Pr e₀ := by
    refine isUniversalArrow_of_bijective e₀ fun y => ?_
    obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨b, rfl⟩ : ∃ b, (AsSmall.up (C := A)).obj b = b' := ⟨_, rfl⟩
    let E₁ : (d ⟶ b) ≃ Edge d₀ (nerveEquiv.symm ((AsSmall.up (C := A)).obj b)) :=
      Equiv.ofBijective (fun g => nerve.edgeMk ((AsSmall.up (C := A)).map g))
        ⟨fun g g' hg => by
          have := congrArg nerve.homEquiv hg
          rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at this
          exact congrArg ULift.down this,
        fun f => by
          obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
          exact ⟨AsSmall.down.map g, rfl⟩⟩
    refine (Function.Bijective.of_comp_iff _ E₁.bijective).1 ?_
    let E₂ : R.obj b ≃ (PUnit.{u + 1} ⟶ R.obj b) :=
      { toFun := fun s => ↾fun _ => s
        invFun := fun φ => φ PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfun : (fun g : d ⟶ b => nerve.homEquiv e₀ ≫ nerve.homEquiv ((E₁ g).map Pr)) =
        fun g => E₂ (R.map g t) := funext fun g => by
      refine (congrArg₂ (· ≫ ·) ((nerve.homEquiv_apply e₀).trans
        ((Category.id_comp _).trans (Category.comp_id _))) (homEquiv_map_mapOfFunctor R g)).trans ?_
      rfl
    show Function.Bijective (fun g : d ⟶ b => _)
    exact (congrArg Function.Bijective hfun).mpr (E₂.bijective.comp (h b))
  let e₁ : Edge (X := SSet.infinityCategoryOfSpaces.{u}) (discreteMap.app _ x₀)
      ((Pr ≫ discreteMap).app _ d₀) := e₀.map discreteMap
  have hη₁ : IsUniversalArrow (Pr ≫ discreteMap) (d := d₀) e₁ :=
    IsUniversalArrow.comp_of_compStruct (e₁ := Edge.id (discreteMap.app _ x₀))
      (isUniversalArrow_id_of_isHomotopyEquivalence discreteMap
        (isFullyFaithful_iff.1 isFullyFaithful_discreteMap x₀))
      he₀ (Edge.CompStruct.idComp _)
  -- the point is the discrete space of one point
  let p := pointHom PUnit.unit.{u + 1}
  obtain ⟨ε, hεp, hε⟩ := exists_isInvertibleEdge_point.{u}
  let η₂ : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      ((Pr ≫ discreteMap).app _ d₀) :=
    Edge.mk ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (pointHom t)))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)
  have hη₂ : IsUniversalArrow (Pr ≫ discreteMap) (d := d₀) η₂ :=
    IsUniversalArrow.comp_left hε hη₁ (homMk_comp_ofNerve p
      (DerivedGeometry.discreteKanComplex.map (↾fun (_ : PUnit.{u + 1}) => t))
      (z := (Pr ≫ discreteMap).app _ d₀) hεp
      (congrArg ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)) rfl)
  -- and the discrete spaces are the values of the functor
  let H : smallNerve.{u} A ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    smallNerveHomotopy α ≫ CoherentNerve.ofNerve Kan.{u}
  have hH₀ : ι₀ ≫ H = Pr ≫ discreteMap := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ι₀_smallNerveHomotopy α)).trans ?_)
    rfl
  have hH₁ : ι₁ ≫ H = mapOfFunctor G ≫ CoherentNerve.ofNerve Kan.{u} := by
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι₁_smallNerveHomotopy α))
  have hcomp : ∀ a, SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm ((AsSmall.up (C := A)).obj a))) (𝟙 Δ[1]) ≫ H) =
      (CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (α.app a)) :=
    fun a => ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
      (SSet.yonedaEquiv_comp _ _)).trans
      (congrArg _ (component_smallNerveHomotopy α a))
  have hH : IsInvertibleTransformation H := fun v => by
    obtain ⟨a', rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨a, rfl⟩ : ∃ a, (AsSmall.up (C := A)).obj a = a' := ⟨_, rfl⟩
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (hcomp a).symm
      (isInvertibleEdge_mk'_of_isInvertibleEdge (isInvertibleEdge_ofNerve _ (hα a)))
  let c : Edge ((Pr ≫ discreteMap).app _ d₀)
      ((mapOfFunctor G ≫ CoherentNerve.ofNerve Kan.{u}).app _ d₀) :=
    Edge.mk ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (α.app d)))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)
  exact IsUniversalArrow.of_isInvertibleTransformation hH₀ hH₁ hH hη₂ (η := c) (hcomp d).symm
    (homMk_comp_ofNerve (pointHom t) (α.app d) rfl rfl hη)

end InfinityCat

end
