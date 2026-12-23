import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ConerveComponents
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteStackProducts
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# Elements of sheaves on algebras satisfy derived descent

Along a functor to commutative algebras that is equivalent to components, the elements of a
functor on commutative algebras that preserves finite products and is a sheaf for étale coverings
form a derived stack.

## Main results

* `DerivedGeometry.exists_isEtaleConerve_comp`: components of conerves, along equivalent functors.
* `DerivedGeometry.hasEtaleDescent_nerveElements`: étale descent of elements.
* `DerivedGeometry.isDerivedStack_nerveElements`: elements of a sheaf form a derived stack.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Being the Čech conerve of an étale covering is invariant under isomorphism. -/
theorem IsEtaleConerve.of_iso {G G' : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k} (e : G ≅ G')
    (hG : IsEtaleConerve G) : IsEtaleConerve G' := by
  let i : Arrow.mk (underlyingRing.map (conerveAugmentation G)) ≅
      Arrow.mk (underlyingRing.map (conerveAugmentation G')) :=
    underlyingRing.mapArrow.mapIso (Arrow.isoMk (f := Arrow.mk (conerveAugmentation G))
      (g := Arrow.mk (conerveAugmentation G')) (e.app WithInitial.star)
      (e.app (WithInitial.of ⦋0⦌)) (e.hom.naturality _).symm)
  refine ⟨?_, ?_, fun n T g hg => ?_⟩
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.Etale.isStableUnderBaseChange
    exact ((RingHom.toMorphismProperty RingHom.Etale).arrow_mk_iso_iff i).1 hG.etale
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.FaithfullyFlat.isStableUnderBaseChange
    exact ((RingHom.toMorphismProperty RingHom.FaithfullyFlat).arrow_mk_iso_iff i).1
      hG.faithfullyFlat
  · have hn : ∀ {x : AugmentedSimplexCategory} {S : CommAlgCat.{u} k} (v : WithInitial.star ⟶ x)
        (m : G'.obj x ⟶ S), G.map v ≫ e.hom.app x ≫ m = e.hom.app _ ≫ G'.map v ≫ m :=
      fun v m => e.hom.naturality_assoc v m
    obtain ⟨h, hh, hu⟩ := hG.existsUnique_desc n T (fun i => e.hom.app _ ≫ g i) fun i j =>
      (hn _ (g i)).trans ((congrArg (e.hom.app _ ≫ ·) (hg i j)).trans (hn _ (g j)).symm)
    let v := fun i => WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    have nat : ∀ i (m : G'.obj (WithInitial.of ⦋n⦌) ⟶ T),
        G.map (v i) ≫ e.hom.app (WithInitial.of ⦋n⦌) ≫ m =
          e.hom.app (WithInitial.of ⦋0⦌) ≫ G'.map (v i) ≫ m :=
      fun i m => e.hom.naturality_assoc (v i) m
    refine ⟨e.inv.app _ ≫ h, fun i => ?_, fun m hm => ?_⟩
    · refine (cancel_epi (e.hom.app (WithInitial.of ⦋0⦌))).1 ?_
      refine ((nat i _).symm.trans ?_).trans (hh i)
      exact congrArg (G.map (v i) ≫ ·) (e.hom_inv_id_app_assoc (WithInitial.of ⦋n⦌) h)
    · refine (cancel_epi (e.hom.app (WithInitial.of ⦋n⦌))).1 ?_
      refine (hu _ fun i => (nat i m).trans (congrArg (_ ≫ ·) (hm i))).trans ?_
      exact (e.hom_inv_id_app_assoc (WithInitial.of ⦋n⦌) h).symm

/-- Along a functor equivalent to components, an augmented Čech conerve of an étale covering of
animated algebras gives the Čech conerve of an étale covering of algebras. -/
theorem exists_isEtaleConerve_comp
    {r : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    (hr : AreNaturallyEquivalent r (animatedAlgebras.piZero k))
    {A B : (animatedAlgebras k) _⦋0⦌} {f : SSet.Edge A B}
    (he : animatedAlgebras.IsEtale f.edge) (hf : animatedAlgebras.IsFaithfullyFlat f.edge)
    {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k}
    (hX : IsAugmentedCechConerve f X) :
    ∃ G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k,
      conerveDiagram G = X ≫ r ∧ IsEtaleConerve G := by
  obtain ⟨G', hG'⟩ := exists_conerveDiagram_eq (X ≫ animatedAlgebras.piZero k)
  obtain ⟨G, hG⟩ := exists_conerveDiagram_eq (X ≫ r)
  refine ⟨G, hG, ?_⟩
  have h := (hr.comp_left X).comp_right (nerveToAsSmall (CommAlgCat.{u} k))
  rw [← hG, ← hG', conerveDiagram_comp_toAsSmall, conerveDiagram_comp_toAsSmall] at h
  obtain ⟨e⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap h
  exact IsEtaleConerve.of_iso
    (NatIso.ofComponents (fun x => AsSmall.down.mapIso (e.app (AsSmall.up.obj x)).symm)
      fun v => congrArg ULift.down (e.inv.naturality (AsSmall.up.map v)))
    (isEtaleConerve_piZero he hf hX hG')

/-- The edge from the added initial vertex. -/
abbrev starEdge (x : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌) :
    SSet.Edge (nerveEquiv.symm (AsSmall.up.obj (WithInitial.star : AugmentedSimplexCategory))) x :=
  (nerve.edgeMk (AsSmall.up.map
    (WithInitial.starInitial.to (AsSmall.down.obj (nerveEquiv x))))).ofEq rfl
      (nerveEquiv.symm_apply_apply x)

/-- Reading an edge of the small category in the category. -/
theorem homEquiv_map_nerveOfAsSmall {a b : (nerve (AsSmall.{u + 1} (CommAlgCat.{u} k))) _⦋0⦌}
    (e : SSet.Edge a b) :
    nerve.homEquiv (e.map (nerveOfAsSmall (CommAlgCat.{u} k))) = (nerve.homEquiv e).down := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  simp [nerve.homEquiv, nerveOfAsSmall]
  rfl

/-- The morphism of a diagram of algebras at an edge of the index. -/
theorem baseHom_conerveDiagram (G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k)
    {x y : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge x y) : baseHom (conerveDiagram G) e = G.map (nerve.homEquiv e).down := by
  have h := (homEquiv_map_nerveOfAsSmall (e.map (nerveMap (AsSmall.down ⋙ G ⋙
    (AsSmall.up : CommAlgCat.{u} k ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k)))))).trans
      (congrArg ULift.down (homEquiv_map_nerveMap _ e))
  exact h

/-- The descent condition at the added vertex, from the one at the first two terms. -/
theorem existsUnique_tip {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
    {b : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ nerve (CommAlgCat.{u} k)}
    {G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k} (hb : conerveDiagram G = b)
    (hF : ∀ a : F.obj (G.obj (WithInitial.of ⦋0⦌)),
      F.map (G.map (WithInitial.incl.map (SimplexCategory.δ 0))) a =
        F.map (G.map (WithInitial.incl.map (SimplexCategory.δ 1))) a →
      ∃! x, F.map (conerveAugmentation G) x = a)
    (s : ∀ l, F.obj (baseObject b (cosimplicialInclusion.app _ l)))
    (hs : ∀ l l' (v : SSet.Edge l l'),
      F.map (baseHom b (v.map cosimplicialInclusion)) (s l) = s l') :
    ∃! a : F.obj (baseObject b
        (nerveEquiv.symm (AsSmall.up.obj (WithInitial.star : AugmentedSimplexCategory)))),
      ∀ l, F.map (baseHom b (starEdge (cosimplicialInclusion.app _ l))) a = s l := by
  subst hb
  let pt : SimplexCategory → (nerve (AsSmall.{u + 1} SimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    fun n => nerveEquiv.symm (AsSmall.up.obj n)
  have hs' : ∀ {n m : SimplexCategory} (v : n ⟶ m),
      F.map (G.map (WithInitial.incl.map v)) (s (pt n)) = s (pt m) := fun {n m} v => by
    have h := hs _ _ (nerve.edgeMk (AsSmall.up.map v))
    rw [baseHom_conerveDiagram, homEquiv_map_nerveMap, nerve.homEquiv_edgeMk] at h
    exact h
  obtain ⟨x, hx, hu⟩ := hF (s (pt ⦋0⦌)) ((hs' _).trans (hs' _).symm)
  refine ⟨x, fun l => ?_, fun y hy => hu y ?_⟩
  · obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective l
    refine Eq.trans (congrArg (fun φ => F.map φ x)
      (baseHom_conerveDiagram G (starEdge (cosimplicialInclusion.app _ (pt n))))) ?_
    refine Eq.trans ?_ (hs' (SimplexCategory.const ⦋0⦌ n 0))
    rw [← hx]
    refine Eq.trans ?_ (Functor.map_comp_apply F _ _ x)
    refine congrArg (fun φ => F.map φ x) ?_
    refine Eq.trans (congrArg G.map (WithInitial.starInitial.hom_ext _ _)) (G.map_comp _ _)
  · refine Eq.trans ?_ (hy (pt ⦋0⦌))
    exact congrArg (fun φ => F.map φ y) ((congrArg G.map
      (WithInitial.starInitial.hom_ext _ _)).trans
      (baseHom_conerveDiagram G (starEdge (cosimplicialInclusion.app _ (pt ⦋0⦌)))).symm)

/-- **Étale descent for the elements of a sheaf.** -/
theorem hasEtaleDescent_nerveElements
    {r : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    (hr : AreNaturallyEquivalent r (animatedAlgebras.piZero k))
    {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
    (hF : ∀ G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve G →
      ∀ a : F.obj (G.obj (WithInitial.of ⦋0⦌)),
        F.map (G.map (WithInitial.incl.map (SimplexCategory.δ 0))) a =
          F.map (G.map (WithInitial.incl.map (SimplexCategory.δ 1))) a →
        ∃! x, F.map (conerveAugmentation G) x = a) :
    HasEtaleDescent (nerveElements r F) := by
  intro A B f he hf X hX
  obtain ⟨G, hG, hG'⟩ := exists_isEtaleConerve_comp hr he hf hX
  rw [isLocalAlong_iff_isEquivalence_precomp]
  refine isEquivalence_precomp_elementsOver_of_cone r F cosimplicialInclusion X rfl
    (nerveEquiv.symm (AsSmall.up.obj (WithInitial.star : AugmentedSimplexCategory))) starEdge
    (fun x x' v => ?_) fun s hs => existsUnique_tip hG (hF G hG') s hs
  obtain ⟨⟨a⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨⟨a'⟩, rfl⟩ := nerveEquiv.symm.surjective x'
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective v
  refine (nonempty_compStruct_iff_homEquiv _ _ _).2 ?_
  exact ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)

/-- **The elements of a sheaf that preserves products form a derived stack.** -/
theorem isDerivedStack_nerveElements
    {r : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1})}
    (hr : AreNaturallyEquivalent r (animatedAlgebras.piZero k))
    {F : CommAlgCat.{u} k ⥤ Type (u + 1)} (hP : PreservesFiniteAlgebraProducts F)
    (hF : ∀ G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve G →
      ∀ a : F.obj (G.obj (WithInitial.of ⦋0⦌)),
        F.map (G.map (WithInitial.incl.map (SimplexCategory.δ 0))) a =
          F.map (G.map (WithInitial.incl.map (SimplexCategory.δ 1))) a →
        ∃! x, F.map (conerveAugmentation G) x = a) :
    IsDerivedStack (nerveElements r F) :=
  ⟨leftFibrations_elementsOver r F, preservesFiniteProductsOfPoints_elementsOver hr hP,
    hasEtaleDescent_nerveElements hr hF⟩

end DerivedGeometry

end
