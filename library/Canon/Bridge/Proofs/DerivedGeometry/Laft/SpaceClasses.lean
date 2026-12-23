import Canon.Bridge.Proofs.InfinityCat.Filtered.SpacesPointCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointColimit
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.DerivedGeometry.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.InvariantProducts
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.CompactObjects.HomotopyCocone
import Canon.Lemmas.InfinityCat.Filtered.NerveCardinal
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.Transport.UliftCocone
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Classes of maps from a finite simplicial set into a filtered colimit of spaces

Let `R` be a Kan replacement of a finite simplicial set `S`.  The classes of maps from `S` to a
space are its morphisms from `R` in the homotopy category, and `R`, a finite colimit of points, is
a compact space.  So classes of maps from `S` commute with filtered colimits of spaces: a class at
the colimit comes from a stage, and two classes at a stage with one image at the colimit have one
image at a later stage.

See more: Lurie, *Higher topos theory*, Corollary 5.3.4.15.

## Main results

* `DerivedGeometry.exists_stage_class`: classes come from stages.
* `DerivedGeometry.exists_class_eq_later`: equal classes are equal at a later stage.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite Limits SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open InfinityCat.SpacesProduct (edgeOfHom exists_edgeOfHom_eq homotopyHom_edgeOfHom_comp
  exists_vertexOf_eq)

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- The value of an invariant at the edge of a map is the value at the map. -/
theorem homEquiv_edgeOfHom_map_invariantMap {P : InfinityCat.Kan.{u} ⥤ Type u}
    (hP : CoherentNerve.IsConstantOnEdges P) {X Y : InfinityCat.Kan.{u}} (f : X ⟶ Y) :
    nerve.homEquiv ((edgeOfHom f).map (invariantMap hP)) ≍ P.map f := by
  refine HEq.trans (congr_arg_heq (fun z : ComposableArrows (Type u) 1 => z.map' 0 1)
    (FunctorNerve.edge_eq_mk₁ ((edgeOfHom f).map (invariantMap hP))).symm) ?_
  refine congr_arg_heq P.map (?_ : _ = f)
  exact CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ f) (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
    (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)

variable (S : SSet.{u})

/-- The map from spaces to sets given by the classes of maps from `S`. -/
abbrev classesMap : SSet.infinityCategoryOfSpaces.{u} ⟶ (nerve (Type u) : SSet.{u + 1}) :=
  invariantMap (isConstantOnEdges_homotopyClassesFunctor S)

variable {S}

/-- A simplicial set has an anodyne map to a Kan complex. -/
theorem exists_kanReplacement (S : SSet.{u}) :
    ∃ (R : InfinityCat.Kan.{u}) (η : S ⟶ R.obj), anodyneExtensions η := by
  obtain ⟨F, η, hF, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
  exact ⟨⟨F.obj S, hF S⟩, η.app S, hη S⟩

/-- A Kan replacement of a finite simplicial set is a compact space. -/
theorem isCardinalCompact_vertexOf_of_anodyne [S.Finite] {R : InfinityCat.Kan.{u}}
    {η : S ⟶ R.obj} (hη : anodyneExtensions η) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0
      (CoherentNerve.vertexOf R : kanComplexNerve.{u} _⦋0⦌) := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  let Z : InfinityCat.Kan.{u} := kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩
  have : ∀ c, Unique (Z.obj.obj c) := fun _ => SSet.stdSimplex.objEquiv.unique
  obtain ⟨ν, hν, -⟩ := KanExtensions.exists_isColimitCocone_points
    (KanExtensions.detectsByPoints_fullSubcategory Z) R
  let θ : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ SSet.mapSpace kanComplexNerve.{u}
      (CoherentNerve.vertexOf Z) (CoherentNerve.vertexOf R) :=
    SSet.uliftFunctor.{u + 1, u}.map η ≫
      (SSet.uliftFunctor.{u + 1, u}.mapIso (SSet.pointsIso Z.obj R.obj).symm).hom ≫ ν
  have hθ : HigherCat.IsWeakEquivalence θ :=
    (HigherCat.IsWeakEquivalence.of_anodyneExtensions (Ulift.anodyneExtensions_map hη)).comp
      ((HigherCat.isWeakEquivalence_of_isIso _).comp
        ((HigherCat.Bridge.isWeakEquivalence_iff ν).1 hν))
  have hpt : kanComplexNerve.point.{u} = CoherentNerve.vertexOf Z :=
    KanNerveConstColimit.eq_vertexOf _
  obtain ⟨θ', hθ'⟩ : ∃ θ' : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ SSet.mapSpace
      kanComplexNerve.{u} kanComplexNerve.point (CoherentNerve.vertexOf R),
      HigherCat.IsWeakEquivalence θ' := by
    rw [hpt]
    exact ⟨θ, hθ⟩
  have hfin : (SSet.uliftFunctor.{u + 1, u}.obj S).Finite :=
    ⟨Finite.of_surjective (fun x : S.N => SSet.N.mk (X := SSet.uliftFunctor.{u + 1, u}.obj S)
      (ULift.up x.simplex) ((mem_nonDegenerate_ulift_iff _).2 x.nonDegenerate))
      fun y => ⟨SSet.N.mk y.simplex.down ((mem_nonDegenerate_ulift_iff _).1 y.nonDegenerate), rfl⟩⟩
  refine IsColimitCocone.isCardinalCompact Cardinal.isRegular_aleph0 (lift_mk_lt_of_finite _)
    (isColimitCocone_iff_isColimitCylinder.2
      (isColimitCylinder_of_isWeakEquivalence_points _ _ θ' rfl hθ')) fun j => ?_
  · rw [MapSpace.ι₀_family, SSet.const_app_vertex]
    exact isCardinalCompact_point le_rfl

/-- Every class of maps from `S` to a space is the image of that of its replacement under an
edge. -/
theorem exists_edge_classesMap {R : InfinityCat.Kan.{u}} {η : S ⟶ R.obj}
    (hη : anodyneExtensions η) (z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌)
    (c : nerveEquiv ((classesMap S).app _ z)) :
    ∃ e : SSet.Edge (CoherentNerve.vertexOf R) z,
      nerve.homEquiv (e.map (classesMap S)) (classOf S η) = c := by
  obtain ⟨Z, rfl⟩ := exists_vertexOf_eq z
  have : SSet.KanComplex Z.obj := Z.property
  obtain ⟨g, hg⟩ := classOf_surjective S (X := Z.obj) c
  obtain ⟨g', hg'⟩ := HigherCat.exists_extension_of_anodyneExtensions hη g
  refine ⟨edgeOfHom (ObjectProperty.homMk g'), ?_⟩
  refine (ConcreteCategory.congr_hom (eq_of_heq (homEquiv_edgeOfHom_map_invariantMap
    (isConstantOnEdges_homotopyClassesFunctor S) (ObjectProperty.homMk g' : R ⟶ Z)))
    (classOf S η)).trans ?_
  exact ((classMap_classOf S g' η).trans (congrArg (classOf S) hg')).trans hg

/-- Edges out of a replacement of `S` take one value at its class exactly when their morphisms
in the homotopy category are equal. -/
theorem homotopyHom_eq_iff_classesMap {R : InfinityCat.Kan.{u}} {η : S ⟶ R.obj}
    (hη : anodyneExtensions η) {z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    (e e' : SSet.Edge (CoherentNerve.vertexOf R) z) :
    homotopyHom e = homotopyHom e' ↔ nerve.homEquiv (e.map (classesMap S)) (classOf S η) =
      nerve.homEquiv (e'.map (classesMap S)) (classOf S η) := by
  obtain ⟨Z, rfl⟩ := exists_vertexOf_eq z
  have : SSet.KanComplex Z.obj := Z.property
  obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq e
  obtain ⟨f', rfl⟩ := exists_edgeOfHom_eq e'
  have key : ∀ g : R ⟶ Z,
      nerve.homEquiv ((edgeOfHom g).map (classesMap S)) (classOf S η) = classOf S (η ≫ g.hom) :=
    fun g => (ConcreteCategory.congr_hom (eq_of_heq (homEquiv_edgeOfHom_map_invariantMap
      (isConstantOnEdges_homotopyClassesFunctor S) g)) (classOf S η)).trans
        (classMap_classOf S g.hom η)
  rw [key f, key f']
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨H⟩ := (homotopyHom_edgeOfHom_eq_iff f f').1 h
    exact classOf_comp_eq_of_homotopy S η H
  · obtain ⟨H⟩ := nonempty_homotopy_of_classOf_eq h
    have hmk : HigherCat.HomotopyClass.mk f.hom = HigherCat.HomotopyClass.mk f'.hom :=
      (HigherCat.IsWeakEquivalence.of_anodyneExtensions hη Z.obj).1
        (HigherCat.HomotopyClass.mk_eq_of_homotopy H)
    suffices ∀ a b : R.obj ⟶ Z.obj,
        Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) a b →
        homotopyHom (edgeOfHom (ObjectProperty.homMk a : R ⟶ Z)) =
          homotopyHom (edgeOfHom (ObjectProperty.homMk b : R ⟶ Z)) from
      this _ _ (HigherCat.HomotopyClass.mk_eq_mk_iff.1 hmk)
    intro a b hab
    induction hab with
    | rel a b h => exact homotopyHom_edgeOfHom_eq_of_homotopy h.some
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Values along a composite in the homotopy category of spaces compose. -/
theorem classesMap_comp {x y z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    {a : SSet.Edge x y} {b : SSet.Edge y z} {e : SSet.Edge x z}
    (h : homotopyHom a ≫ homotopyHom b = homotopyHom e)
    (c : nerveEquiv ((classesMap S).app _ x)) :
    nerve.homEquiv (b.map (classesMap S)) (nerve.homEquiv (a.map (classesMap S)) c) =
      nerve.homEquiv (e.map (classesMap S)) c := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b e).2 h
  exact (ConcreteCategory.congr_hom (nerve.homEquiv_comp (s.map (classesMap S))) c :)

/-- The class carried along the image of an edge of the diagram. -/
abbrev stageMap {C : Type (u + 1)} [Category.{u + 1} C]
    (p : nerve C ⟶ SSet.infinityCategoryOfSpaces.{u}) {a b : C} (f : a ⟶ b)
    (d : nerveEquiv ((classesMap S).app _ (p.app (op ⦋0⦌) (nerveEquiv.symm a)))) :
    nerveEquiv ((classesMap S).app _ (p.app (op ⦋0⦌) (nerveEquiv.symm b))) :=
  nerve.homEquiv (((nerve.edgeMk f).map p).map (classesMap S)) d

/-- Classes are carried along composites. -/
theorem stageMap_comp {C : Type (u + 1)} [Category.{u + 1} C]
    (p : nerve C ⟶ SSet.infinityCategoryOfSpaces.{u}) {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (d : nerveEquiv ((classesMap S).app _ (p.app (op ⦋0⦌) (nerveEquiv.symm a)))) :
    stageMap p g (stageMap p f d) = stageMap p (f ≫ g) d :=
  classesMap_comp (Truncated.HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.map p).toTruncated) d

section colimit

variable [S.Finite] {C : Type (u + 1)} [Category.{u + 1} C] [IsFiltered C]
  [∀ n, Small.{u} ((nerve C).obj n)]
  {h : nerve C ⊗ Δ[1] ⟶ SSet.infinityCategoryOfSpaces.{u}}
  {x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x)

include hh

/-- **A class of maps into a filtered colimit of spaces comes from a stage.** -/
theorem exists_stage_class (c : nerveEquiv ((classesMap S).app _ x)) :
    ∃ (v : (nerve C) _⦋0⦌) (d : nerveEquiv ((classesMap S).app _ ((ι₀ ≫ h).app _ v))),
      nerve.homEquiv ((cylinderLeg h hh.1 v).map (classesMap S)) d = c := by
  obtain ⟨R, η, hη⟩ := exists_kanReplacement S
  obtain ⟨e, rfl⟩ := exists_edge_classesMap hη x c
  obtain ⟨v, g, ℓ, hℓ, hgl⟩ := hh.exists_factor_of_isCardinalCompact
    (isCardinalCompact_vertexOf_of_anodyne hη) inferInstance
    isCardinalFiltered_aleph0_nerve ⟨nerveEquiv.symm IsFiltered.nonempty.some⟩ e
  obtain rfl : ℓ = cylinderLeg h hh.1 v := SSet.Edge.ext (hℓ.trans rfl)
  exact ⟨v, nerve.homEquiv (g.map (classesMap S)) (classOf S η), classesMap_comp hgl _⟩

/-- **Classes of maps into a stage with one image in a filtered colimit of spaces have one image
at a later stage.** -/
theorem exists_class_eq_later {a : C}
    (d d' : nerveEquiv ((classesMap S).app _ ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a))))
    (hd : nerve.homEquiv ((cylinderLeg h hh.1 (nerveEquiv.symm a)).map (classesMap S)) d =
      nerve.homEquiv ((cylinderLeg h hh.1 (nerveEquiv.symm a)).map (classesMap S)) d') :
    ∃ (b : C) (f : a ⟶ b),
      stageMap (ι₀ ≫ h) f d = stageMap (ι₀ ≫ h) f d' := by
  obtain ⟨R, η, hη⟩ := exists_kanReplacement S
  obtain ⟨e, rfl⟩ := exists_edge_classesMap hη _ d
  obtain ⟨e', rfl⟩ := exists_edge_classesMap hη _ d'
  obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  have hcol : SSet.IsColimitCocone c := IsColimitCocone.sset (by rw [hc]; exact hh)
  have hleg : ∀ v, coconeLeg c v = cylinderLeg h hh.1 v := fun v => SSet.Edge.ext
    ((coconeLeg_edge_eq_component c v).trans (by rw [hc]; rfl))
  obtain ⟨σ, hσ⟩ := TwoCells.exists_homMk_eq
    (homotopyHom e ≫ homotopyHom (cylinderLeg h hh.1 (nerveEquiv.symm a)))
  obtain ⟨σ', hσ'⟩ := TwoCells.exists_homMk_eq
    (homotopyHom e' ≫ homotopyHom (cylinderLeg h hh.1 (nerveEquiv.symm a)))
  rw [classesMap_comp (S := S) hσ.symm (classOf S η),
    classesMap_comp (S := S) hσ'.symm (classOf S η),
    ← homotopyHom_eq_iff_classesMap hη] at hd
  have hrel := IsCardinalCompact.eqvGen_of_coconeLeg_eq (c := c)
    (isCardinalCompact_vertexOf_of_anodyne hη) isCardinalFiltered_aleph0_nerve hcol
    (IsCardinalFiltered.exists_join (κ := Cardinal.aleph0.{u}) le_rfl
      isCardinalFiltered_aleph0_nerve)
    (k := nerveEquiv.symm a) (k' := nerveEquiv.symm a) (α := homotopyHom e) (β := homotopyHom e')
    ((congrArg (fun l => homotopyHom e ≫ homotopyHom l) (hleg _)).trans (hσ.symm.trans
      (hd.trans (hσ'.trans (congrArg (fun l => homotopyHom e' ≫ homotopyHom l) (hleg _)).symm))))
  -- in a filtered category, related factorisations are equal at one later stage
  let P := ι₀ ≫ h
  let val : ∀ {b : C},
      (homotopyObj (CoherentNerve.vertexOf R : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) ⟶
      homotopyObj (P.app (op ⦋0⦌) (nerveEquiv.symm b))) →
        nerveEquiv ((classesMap S).app _ (P.app (op ⦋0⦌) (nerveEquiv.symm b))) := fun γ =>
    nerve.homEquiv ((TwoCells.exists_homMk_eq γ).choose.map (classesMap S)) (classOf S η)
  suffices ∀ {A B}, Relation.EqvGen (LegStep P (CoherentNerve.vertexOf R)) A B →
      ∀ {a b : C} (α β), (⟨nerveEquiv.symm a, α⟩ : Σ v : (nerve C) _⦋0⦌, _) = A →
        (⟨nerveEquiv.symm b, β⟩ : Σ v : (nerve C) _⦋0⦌, _) = B →
          ∃ (m : C) (f : a ⟶ m) (g : b ⟶ m), stageMap P f (val α) = stageMap P g (val β) by
    obtain ⟨m, f, g, hfg⟩ := this hrel (homotopyHom e) (homotopyHom e') rfl rfl
    have hval : ∀ ε : SSet.Edge (CoherentNerve.vertexOf R) (P.app (op ⦋0⦌) (nerveEquiv.symm a)),
        val (homotopyHom ε) = nerve.homEquiv (ε.map (classesMap S)) (classOf S η) := fun ε =>
      (homotopyHom_eq_iff_classesMap hη _ ε).1 (TwoCells.exists_homMk_eq _).choose_spec
    rw [hval, hval] at hfg
    refine ⟨IsFiltered.coeq f g, f ≫ IsFiltered.coeqHom f g,
      (stageMap_comp P f _ _).symm.trans ((congrArg _ hfg).trans
        ((stageMap_comp P g _ _).trans ?_))⟩
    rw [IsFiltered.coeq_condition]
  intro A B hAB
  induction hAB with
  | rel A B hst =>
    intro a b α β hA hB
    subst hA hB
    obtain ⟨ε, hε⟩ := hst
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective ε
    refine ⟨b, f, 𝟙 b, ?_⟩
    have hid : stageMap P (𝟙 b) (val β) = val β :=
      classesMap_comp ((congrArg (_ ≫ ·) ((congrArg homotopyHom (SSet.Edge.ext
        ((congrArg (fun z => P.app (op ⦋1⦌) z) (congrArg SSet.Edge.edge (nerve.edgeMk_id b))).trans
          (SSet.σ_naturality_apply P 0 _)) : ((nerve.edgeMk (𝟙 b)).map P) = SSet.Edge.id _)).trans
          (Truncated.HomotopyCategory.homMk_id _))).trans (Category.comp_id _)) _
    refine (classesMap_comp ?_ _).trans hid.symm
    exact ((congrArg (· ≫ _) (TwoCells.exists_homMk_eq α).choose_spec).trans
      (hε.trans (TwoCells.exists_homMk_eq β).choose_spec.symm))
  | refl A =>
    intro a b α β hA hB
    obtain ⟨hab, hαβ⟩ := Sigma.mk.inj (hA.trans hB.symm)
    obtain rfl := nerveEquiv.symm.injective hab
    obtain rfl := eq_of_heq hαβ
    exact ⟨a, 𝟙 a, 𝟙 a, rfl⟩
  | symm A B _ ih =>
    intro a b α β hA hB
    obtain ⟨m, f, g, hfg⟩ := ih β α hB hA
    exact ⟨m, g, f, hfg.symm⟩
  | trans A B D _ _ ih₁ ih₂ =>
    intro a b α β hA hB
    obtain ⟨v, γ⟩ := B
    obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective v
    obtain ⟨c₁, f₁, g₁, h₁⟩ := ih₁ α γ hA rfl
    obtain ⟨c₂, f₂, g₂, h₂⟩ := ih₂ γ β rfl hB
    obtain ⟨k, u₁, u₂, hk⟩ := IsFiltered.span g₁ f₂
    refine ⟨k, f₁ ≫ u₁, g₂ ≫ u₂, ?_⟩
    rw [← stageMap_comp, ← stageMap_comp, h₁, ← h₂, stageMap_comp, stageMap_comp, hk]

end colimit

end DerivedGeometry

end
