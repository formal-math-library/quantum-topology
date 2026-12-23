import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.Postnikov.CoverLift
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Descent cones for the families of Postnikov cones

Let `W` be a derived stack and `C` a functor of cones of semifree algebras under `S₀` whose levels
have units from the underlying algebra that keep flat maps flat and give pushouts on `H₀`.  A point
of `W` at a level of the cone of `S` whose unit has a retraction on `H₀` with nilpotent kernel,
lying étale locally in a set of points closed under targets, becomes a member of the set on the conerve of an extension of `S`,
along whose image at every level `W` is local.

* `DerivedGeometry.exists_descentCone_trivialising`: the result.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat CommDGAlgCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

variable {S₀ : StrictSemifree k}

/-- The augmentation arrow of the cone of copowers is the map from the base. -/
theorem underCopowers_map_augmentation {c : Under S₀} (E : CellExtension c.right.obj)
    (m : FintypeCat.Skeleton.mk.{u + 1} 0 ⟶ FintypeCat.Skeleton.mk 1) :
    (underCopowers E).map m = eqToHom (underCopowers_obj_zero E) ≫
      (Under.homMk (ObjectProperty.homMk (E.copowerBase 1)) rfl :
        c ⟶ (underCopowers E).obj (FintypeCat.Skeleton.mk 1)) := by
  refine Under.UnderMorphism.ext ?_
  rw [Under.comp_right, Under.eqToHom_right]
  exact (ObjectProperty.hom_ext _ (E.copower_hom_ext (n := 0)
    ((E.copowerBase_copowerMap _).trans (Category.id_comp _).symm) fun i => i.elim0)).trans
      (Category.id_comp _).symm

variable {J : Type} [SmallCategory J]

/-- **Descent cones that trivialise a point.** -/
theorem exists_descentCone_trivialising (hT : InfinityCat.IsEquivalence (toAnimated k))
    (C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k))
    (unit : ∀ l : WithInitial J, underInclusion S₀ ⟶ C.flip.obj l)
    (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥)
    (hpush : ∀ l {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom →
      IsPushout (zeroRingMap ((unit l).app c)) (zeroRingMap f.right.hom)
        (zeroRingMap ((C.flip.obj l).map f)) (zeroRingMap ((unit l).app c')))
    (hflat : ∀ l {c c' : Under S₀} (f : c ⟶ c'),
      IsFlatMap f.right.hom → IsFlatMap ((C.flip.obj l).map f))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : IsDerivedStack W)
    (Tr : Set (W.left _⦋0⦌)) (hTr : ∀ x y, Edge x y → x ∈ Tr → y ∈ Tr)
    (S : Under S₀) (l : WithInitial J)
    (hl : ∃ π : ((C.flip.obj l).obj S).homologyZero →+* S.right.obj.homologyZero,
      π.comp (homologyZeroMap ((unit l).app S)) = RingHom.id _ ∧ IsNilpotent (RingHom.ker π))
    (x : W.left _⦋0⦌)
    (hxW : W.hom.app _ x = (coneFamily C).app (op ⦋0⦌)
      ((ComposableArrows.mk₀ (AsSmall.up.obj l) :
          (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌),
        (ComposableArrows.mk₀ (AsSmall.up.obj S) : (semifreeIndex S₀) _⦋0⦌)))
    (hx : x ∈ locallyIn (etaleCoverings k) W Tr) :
    ∃ (K K' : Over (semifreeIndex S₀)) (g : K ⟶ K') (_ : Mono g.left) (a : K'.left _⦋0⦌),
      SSet.leftAnodyne (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ K'.left) ∧
        K'.hom.app _ a = ComposableArrows.mk₀ (AsSmall.up.obj S) ∧
        (∀ l', LeftLocalization.Restricts (Over.homMk g.left rfl :
          Over.mk (g.left ≫ lift (SSet.const l') K'.hom ≫ coneFamily C) ⟶
            Over.mk (lift (SSet.const l') K'.hom ≫ coneFamily C)) W) ∧
        ∀ β : K'.left ⟶ W.left, β ≫ W.hom = lift
            (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj l) :
              (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌)) K'.hom ≫ coneFamily C →
          β.app _ a = x → ∀ j, (g.left ≫ β).app _ j ∈ Tr := by
  obtain ⟨y, d, hd, hy⟩ := hx
  let F := C.flip.obj l
  have hA : W.hom.app _ x = (toAnimated k).app _ (algebraVertex (resolvedAlgebra (F.obj S))) := by
    have h : (coneFamily C).app (op ⦋0⦌)
        ((ComposableArrows.mk₀ (AsSmall.up.obj l) :
            (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌),
          (ComposableArrows.mk₀ (AsSmall.up.obj S) : (semifreeIndex S₀) _⦋0⦌)) =
        (valueDiagram F).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj S)) := by
      rw [← valueDiagram_eq_section C l]
      exact (congrArg (fun v => (coneFamily C).app (op ⦋0⦌) (v, _))
        (SSet.const_app_vertex (Z := semifreeIndex S₀) _
          (ComposableArrows.mk₀ (AsSmall.up.obj S)))).symm
    refine (hxW.trans h).trans (congrArg ((toAnimated k).app _) ?_)
    exact CoherentNerve.eq_vertexOf_obj _
  let e : Edge ((toAnimated k).app _ (algebraVertex (resolvedAlgebra (F.obj S)))) (W.hom.app _ y) :=
    Edge.mk (W.hom.app _ d.edge) ((d.map W.hom).src_eq.trans hA) (d.map W.hom).tgt_eq
  obtain ⟨E, hE, het, hff, hr⟩ := exists_cellExtension_dominating hT S.right.property (hconn l S)
    ((unit l).app S) hl e hd.1 hd.2
  let T : Under S₀ := (underCopowers E).obj (FintypeCat.Skeleton.mk 1)
  let b : S ⟶ T := Under.homMk (ObjectProperty.homMk (E.copowerBase 1)) rfl
  obtain ⟨r, ⟨s⟩⟩ := hr ((unit l).app T) (F.map b) (hconn l T)
    (hpush l b (CellExtension.isFlatMap_copowerBase S.right.property hE _))
  let K' : Over (semifreeIndex S₀) := Over.mk (nerveMap (conerveCone E))
  let K : Over (semifreeIndex S₀) := Over.mk (cosimplicialInclusion ≫ K'.hom)
  have hlev : ∀ o : WithInitial J,
      lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj o) :
          (nerve (AsSmall.{u + 1} (WithInitial J))) _⦋0⦌)) K'.hom ≫ coneFamily C =
        nerveMap (conerveCone E) ≫ valueDiagram (C.flip.obj o) := fun o => by
    rw [← valueDiagram_eq_section C o, ← Category.assoc]
    exact congrArg (· ≫ coneFamily C) (CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans ((SSet.comp_const _ _).symm.trans
        ((congrArg (K'.hom ≫ ·) (lift_fst _ _)).symm.trans (Category.assoc _ _ _).symm)))
      (by simp [K']))
  refine ⟨K, K', Over.homMk cosimplicialInclusion rfl, inferInstanceAs (Mono cosimplicialInclusion),
    ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star),
    leftAnodyne_const_asSmall WithInitial.starInitial, ?_, fun l' => ?_, fun β hβ hβa j => ?_⟩
  · exact ComposableArrows.ext₀ (congrArg AsSmall.up.obj (underCopowers_obj_zero E))
  · obtain ⟨⟨o⟩, rfl⟩ := ComposableArrows.mk₀_surjective l'
    obtain ⟨a, b, f, hf, hf', hX⟩ := exists_isAugmentedCechConerve_valueDiagram E hT
      (C.flip.obj o) (unit o) (hconn o) (hpush o) (hflat o) hE het hff
    rw [← hlev o] at hX
    exact (restricts_iff_isLocalAlong hW.1 _).2 (hW.2.2 a b f hf hf' _ hX)
  · let z₀ : AsSmall.{u + 1} AugmentedSimplexCategory := AsSmall.up.obj (WithInitial.of ⦋0⦌)
    let aug := augmentationEdge z₀
    let v₀ : K'.left _⦋0⦌ := ComposableArrows.mk₀ z₀
    let e' : Edge x (β.app (op ⦋0⦌) v₀) :=
      Edge.mk (β.app _ aug.edge) ((aug.map β).src_eq.trans hβa) (aug.map β).tgt_eq
    have he' : W.hom.app _ e'.edge = ((algebraEdge (R := resolvedAlgebra (F.obj S))
          (S := resolvedAlgebra (F.obj T))
          (resolutionMap (F.map b))).map (toAnimated k)).edge := by
      change (β ≫ W.hom).app _ aug.edge = _
      rw [hβ, hlev l]
      refine congrArg ((toAnimated k).app (op ⦋1⦌)) ?_
      show (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) _ = _
      refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)) ?_
      refine ComposableArrows.ext₁ (congrArg (fun c => (resolveFunctor (k := k)).obj (F.obj c))
        (underCopowers_obj_zero E)) rfl ?_
      refine (congrArg (fun m => (resolveFunctor (k := k)).map (F.map m))
        (underCopowers_map_augmentation E _)).trans ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm
    have h₀ : β.app (op ⦋0⦌) v₀ ∈ Tr :=
      mem_of_cover hW.1 hTr d e' s.simplex s.d₂ (s.d₁.trans he'.symm) hy
    obtain ⟨⟨n⟩, rfl⟩ := ComposableArrows.mk₀_surjective j
    let m : z₀ ⟶ AsSmall.up.obj (WithInitial.of n) :=
      AsSmall.up.map (AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ n 0))
    have h₁ := hTr _ _ ((nerve.edgeMk m).map β) h₀
    let j₀ : K.left _⦋0⦌ := ComposableArrows.mk₀ (AsSmall.up.obj n)
    have ej : cosimplicialInclusion.app (op ⦋0⦌) j₀ =
        nerveEquiv.symm (AsSmall.up.obj (WithInitial.of n)) :=
      ComposableArrows.ext₀ rfl
    show β.app (op ⦋0⦌) (cosimplicialInclusion.app (op ⦋0⦌) j₀) ∈ Tr
    rw [ej]
    exact h₁

end DerivedGeometry

end
