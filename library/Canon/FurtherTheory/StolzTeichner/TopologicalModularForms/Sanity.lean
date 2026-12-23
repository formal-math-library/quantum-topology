import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.Sanity
import Canon.FurtherTheory.StolzTeichner.CohomologyRing.Sanity
import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Sanity
import Canon.FurtherTheory.StolzTeichner.SpectrumCohomology.Sanity
import Canon.FurtherTheory.StolzTeichner.TopologicalModularForms
import Canon.Lemmas.FurtherTheory.StolzTeichner.EtaleSite
import Canon.Lemmas.FurtherTheory.StolzTeichner.FirstCoefficient
import Canon.Lemmas.FurtherTheory.StolzTeichner.ProductZero
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereLoops
import Canon.Lemmas.FurtherNotions.EllipticCurve.EtaleFamily
import Canon.Lemmas.FurtherNotions.EllipticCurve.FormalGroup
import Canon.Lemmas.FurtherNotions.EllipticCurve.Weierstrass
import Canon.Models.FurtherNotions.CohomologyEquivalence
import Canon.Topology.CWComplex.Classical.Neighborhood.Sanity
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Tests for topological modular forms

Homotopy sheaves are sheaves when the weak equivalences are isomorphisms. Homotopy limits are unique
and invariant under weak equivalences; they are limits when the weak equivalences are isomorphisms,
and values at terminal objects. Weak periodicity is a condition on the graded ring of homotopy
groups, and the sphere spectrum is not weakly periodic. The formal completion of the additive group
consists of the nilpotent elements, and that of an elliptic curve is its formal group, with the
coordinate `x / y` for a curve in Weierstrass form. A formal group of a functor on spaces is unique
when the functor satisfies a Künneth formula.

Elliptic cohomology theories and derived structure sheaves are invariant under equivalences. An
elliptic cohomology theory has no odd coefficients and no maps to the sphere, and over a nonzero
ring it is not connective. A derived structure sheaf has descent for surjective étale maps. In it
the pullback of a curve to an algebra over its base ring has an elliptic cohomology theory if and
only if the algebra is étale, and the automorphism `-1` of a curve acts on its theory by the
inversion of the formal group. The spectrum `TMF` is unique up to equivalence, its homotopy groups
map compatibly to those of all elliptic cohomology theories, and the elements of its coefficient
ring are modular functions.
-/

namespace FurtherTheory

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.EllipticCurve FurtherNotions

namespace TopologicalModularForms

universe w v u v' u'

section HomotopySheaf

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {J : Type u'} [Category.{v'} J]

theorem isEquivalence_Q (hW : W ≤ .isomorphisms C) : W.Q.IsEquivalence := by
  have := Functor.IsLocalization.for_id W hW
  exact Functor.isEquivalence_of_iso (Localization.compUniqFunctor (𝟭 C) W.Q W)

/-- A map into the tip of a cone gives the class of the composite cone. -/
theorem map_classOfCone {F : J ⥤ C} (c : Cone F) {X : C} (g : X ⟶ c.pt) :
    (homotopyCones W F).map (W.Q.map g).op (classOfCone W c) = classOfCone W (c.extend g) := by
  let k : W.Q ⋙ constantDiagram W J ≅ Functor.const J ⋙ (W.functorCategory J).Q :=
    Localization.fac _ _ _
  have h1 : (constantDiagram W J).map (W.Q.map g) ≫ k.hom.app c.pt =
      k.hom.app X ≫ (W.functorCategory J).Q.map ((Functor.const J).map g) := k.hom.naturality g
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (k.hom.app X ≫ ·) ?_)
  exact ((W.functorCategory J).Q.map_comp _ _).symm

/-- When the weak equivalences are isomorphisms, the universal cones up to homotopy are the limit
cones. -/
theorem isRepresentedBy_classOfCone_isomorphisms_iff {F : J ⥤ C} (c : Cone F) :
    (homotopyCones (.isomorphisms C) F).IsRepresentedBy (classOfCone _ c) ↔
      Nonempty (IsLimit c) := by
  let W : MorphismProperty C := .isomorphisms C
  have : W.Q.IsEquivalence := isEquivalence_Q le_rfl
  have : (W.functorCategory J).Q.IsEquivalence := isEquivalence_Q fun _ _ f hf =>
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ f hf
  let k : W.Q ⋙ constantDiagram W J ≅ Functor.const J ⋙ (W.functorCategory J).Q :=
    Localization.fac _ _ _
  have inj {X : C} {a b : (Functor.const J).obj X ⟶ F} :
      classOfCone W ⟨X, a⟩ = classOfCone W ⟨X, b⟩ ↔ a = b :=
    (cancel_epi (k.hom.app X)).trans (W.functorCategory J).Q.map_injective.eq_iff
  have key {X : C} (g : X ⟶ c.pt) (a : (Functor.const J).obj X ⟶ F) :
      (homotopyCones W F).map (W.Q.map g).op (classOfCone W c) = classOfCone W ⟨X, a⟩ ↔
        ∀ j, g ≫ c.π.app j = a.app j := by
    rw [map_classOfCone]
    exact inj.trans ⟨fun h j => congrArg (fun a => a.app j) h, fun h => NatTrans.ext (funext h)⟩
  refine ⟨fun h => ⟨IsLimit.ofExistsUnique fun s => ?_⟩, fun ⟨l⟩ => ⟨fun {Y} => ?_⟩⟩
  · obtain ⟨f, hf⟩ := h.map_bijective.2 (classOfCone W s)
    obtain ⟨g, rfl⟩ := W.Q.map_surjective f
    refine ⟨g, (key g s.π).1 hf, fun g' hg' => W.Q.map_injective (h.map_bijective.1 ?_)⟩
    exact ((key g' s.π).2 hg').trans hf.symm
  · obtain ⟨X, rfl⟩ := (Localization.Construction.objEquiv W).surjective Y
    refine ⟨fun f f' hf => ?_, fun y => ?_⟩
    · obtain ⟨g, rfl⟩ := W.Q.map_surjective f
      obtain ⟨g', rfl⟩ := W.Q.map_surjective f'
      refine congrArg W.Q.map (l.hom_ext fun j => ?_)
      refine (key g ((Functor.const J).map g' ≫ c.π)).1 (hf.trans ?_) j
      exact map_classOfCone c g'
    · obtain ⟨a, ha⟩ := (W.functorCategory J).Q.map_surjective (k.inv.app X ≫ y)
      refine ⟨W.Q.map (l.lift ⟨X, a⟩), ((key _ a).2 (l.fac _)).trans ?_⟩
      exact (congrArg (k.hom.app X ≫ ·) ha).trans (Iso.hom_inv_id_app_assoc k X y)

/-- When the weak equivalences are isomorphisms, homotopy sheaves are sheaves. -/
theorem isHomotopySheaf_isomorphisms_iff {T : GrothendieckTopology J} {F : Jᵒᵖ ⥤ C} :
    IsHomotopySheaf (.isomorphisms C) T F ↔ Presheaf.IsSheaf T F := by
  rw [Presheaf.isSheaf_iff_isLimit]
  exact forall₃_congr fun _ _ _ => isRepresentedBy_classOfCone_isomorphisms_iff _

/-- Let `R` be right adjoint to constant diagrams and preserve weak equivalences. A cone over `F`
whose tip is weakly equivalent to `R(F)` is universal up to homotopy. -/
theorem isRepresentedBy_classOfCone_of_adjunction {R : (J ⥤ C) ⥤ C} (adj : Functor.const J ⊣ R)
    (hR : W.functorCategory J ≤ W.inverseImage R) {F : J ⥤ C} (c : Cone F)
    (hc : IsIso (W.Q.map (adj.homEquiv c.pt F c.π))) :
    (homotopyCones W F).IsRepresentedBy (classOfCone W c) := by
  let R' : (W.functorCategory J).Localization ⥤ W.Localization :=
    Localization.lift (R ⋙ W.Q) (fun _ _ f hf => Localization.inverts W.Q W _ (hR f hf))
      (W.functorCategory J).Q
  let : CatCommSq (Functor.const J) W.Q (W.functorCategory J).Q (constantDiagram W J) :=
    ⟨(Localization.fac _ _ _).symm⟩
  let : CatCommSq R (W.functorCategory J).Q W.Q R' := ⟨(Localization.fac _ _ _).symm⟩
  let adj' := adj.localization W.Q W (W.functorCategory J).Q (W.functorCategory J)
    (constantDiagram W J) R'
  let e : W.Q.obj (R.obj F) ≅ R'.obj ((W.functorCategory J).Q.obj F) :=
    (CatCommSq.iso R (W.functorCategory J).Q W.Q R').app F
  let t : c.pt ⟶ R.obj F := adj.homEquiv c.pt F c.π
  let i : W.Q.obj c.pt ≅ R'.obj ((W.functorCategory J).Q.obj F) :=
    asIso (W.Q.map t) ≪≫ e
  have h0 : (Functor.const J).map t ≫ adj.counit.app F = c.π :=
    (adj.homEquiv_counit (g := t)).symm.trans ((adj.homEquiv _ _).symm_apply_apply c.π)
  let k : W.Q ⋙ constantDiagram W J ≅ Functor.const J ⋙ (W.functorCategory J).Q :=
    Localization.fac _ _ _
  have h1 : (constantDiagram W J).map e.hom ≫ adj'.counit.app _ =
      k.hom.app (R.obj F) ≫ (W.functorCategory J).Q.map (adj.counit.app F) := by
    refine (congrArg (_ ≫ ·) (adj.localization_counit_app W.Q W (W.functorCategory J).Q
      (W.functorCategory J) (constantDiagram W J) R' F)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← Functor.map_comp]
    refine (congrArg (fun a => (constantDiagram W J).map a ≫ _) e.hom_inv_id).trans ?_
    exact (congrArg (· ≫ _) ((constantDiagram W J).map_id _)).trans (Category.id_comp _)
  have h : (constantDiagram W J).map i.hom ≫ adj'.counit.app _ = classOfCone W c := by
    refine (congrArg (· ≫ _) ((constantDiagram W J).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (k.hom.naturality t)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (k.hom.app c.pt ≫ ·) ?_)
    exact ((W.functorCategory J).Q.map_comp _ _).symm.trans
      (congrArg (W.functorCategory J).Q.map h0)
  refine ⟨fun {Y} => ?_⟩
  have h2 : (fun f : Y ⟶ W.Q.obj c.pt => (homotopyCones W F).map f.op (classOfCone W c)) =
      (i.homToEquiv.trans (adj'.homEquiv Y _).symm) := funext fun f => by
    refine (congrArg (_ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) ((constantDiagram W J).map_comp f i.hom).symm).trans ?_
    exact (adj'.homEquiv_counit _ _ _).symm
  rw [h2]
  exact Equiv.bijective _

/-- Example: every presheaf is a homotopy sheaf for the trivial topology. -/
theorem isHomotopySheaf_bot (F : Jᵒᵖ ⥤ C) : IsHomotopySheaf W ⊥ F := fun X S hS => by
  obtain rfl : S = ⊤ := GrothendieckTopology.bot_covering.1 hS
  let t : (⊤ : Sieve X).arrows.category := ⟨Over.mk (𝟙 X), trivial⟩
  let ht : IsTerminal t := IsTerminal.ofUniqueHom
    (fun Y => ObjectProperty.homMk (Over.homMk Y.obj.hom (Category.comp_id _)))
    fun Y m => ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Category.comp_id _).symm.trans (Over.w m.hom)))
  refine isRepresentedBy_classOfCone_of_adjunction (constantPresheafAdj C ht)
    (fun _ _ _ hf => hf (op t)) _ ?_
  have h : (constantPresheafAdj C ht).homEquiv _ _ (F.mapCone (⊤ : Sieve X).arrows.cocone.op).π =
      𝟙 (F.obj (op X)) := by
    rw [Adjunction.homEquiv_unit]
    exact (Category.id_comp _).trans (F.map_id _)
  rw [h]
  exact (W.Q.mapIso (Iso.refl (F.obj (op X)))).isIso_hom

/-- The value of a homotopy sheaf at an object that is covered by the empty family is terminal in
the homotopy category. -/
theorem IsHomotopySheaf.nonempty_isTerminal {T : GrothendieckTopology J} {F : Jᵒᵖ ⥤ C}
    (hF : IsHomotopySheaf W T F) {X : J} (hX : ⊥ ∈ T X) :
    Nonempty (IsTerminal (W.Q.obj (F.obj (op X)))) := by
  let S : Sieve X := ⊥
  let G : S.arrows.categoryᵒᵖ ⥤ C := S.arrows.diagram.op ⋙ F
  have hS : IsEmpty S.arrows.categoryᵒᵖ := ⟨fun j => j.unop.property⟩
  have : (W.functorCategory S.arrows.categoryᵒᵖ).Q.IsEquivalence := isEquivalence_Q fun _ _ f _ =>
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ f hS.elim
  let Q := (W.functorCategory S.arrows.categoryᵒᵖ).Q
  have hu {Y Z : S.arrows.categoryᵒᵖ ⥤ C} (f g : Q.obj Y ⟶ Q.obj Z) : f = g := by
    obtain ⟨f, rfl⟩ := Q.map_surjective f
    obtain ⟨g, rfl⟩ := Q.map_surjective g
    exact congrArg Q.map (NatTrans.ext (funext hS.elim))
  have h (Y : W.Localization) := (hF X S hX).map_bijective (Y := Y)
  have e (Y : W.Localization) := Q.objObjPreimageIso ((constantDiagram W _).obj Y)
  refine ⟨IsTerminal.ofUniqueHom (fun Y => ((h Y).2 ((e Y).inv ≫
    Q.map ⟨hS.elim, fun j => hS.elim j⟩)).choose) fun Y m => (h Y).1 ?_⟩
  exact (cancel_epi (e Y).hom).1 (hu _ _)

/-- Weakly equivalent cones are both universal up to homotopy or both not. -/
theorem isRepresentedBy_classOfCone_congr {F F' : J ⥤ C} {c : Cone F} {c' : Cone F'} (a : F ⟶ F')
    (ha : ∀ j, W (a.app j)) (t : c.pt ⟶ c'.pt) (ht : W t)
    (h : ∀ j, t ≫ c'.π.app j = c.π.app j ≫ a.app j) :
    (homotopyCones W F).IsRepresentedBy (classOfCone W c) ↔
      (homotopyCones W F').IsRepresentedBy (classOfCone W c') := by
  have := (W.functorCategory J).Q_inverts a ha
  have := W.Q_inverts t ht
  have h1 : (constantDiagram W J).map (W.Q.map t) ≫ classOfCone W c' =
      classOfCone W c ≫ (W.functorCategory J).Q.map a := by
    refine (map_classOfCone c' t).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) (Eq.trans ?_ ((W.functorCategory J).Q.map_comp _ _))
    exact congrArg _ (NatTrans.ext (funext h))
  rw [Functor.isRepresentedBy_iff, Functor.isRepresentedBy_iff]
  refine forall_congr' fun Y => ?_
  let e : (Y ⟶ W.Q.obj c.pt) ≃ (Y ⟶ W.Q.obj c'.pt) := (asIso (W.Q.map t)).homToEquiv
  let e' : ((constantDiagram W J).obj Y ⟶ _) ≃ ((constantDiagram W J).obj Y ⟶ _) :=
    (asIso ((W.functorCategory J).Q.map a)).homToEquiv
  have h2 : e' ∘ (fun f => (homotopyCones W F).map f.op (classOfCone W c)) =
      (fun f => (homotopyCones W F').map f.op (classOfCone W c')) ∘ e := funext fun f => by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact ((constantDiagram W J).map_comp f (W.Q.map t)).symm
  exact (e'.bijective.of_comp_iff' _).symm.trans ((iff_of_eq
    (congrArg Function.Bijective h2)).trans (Function.Bijective.of_comp_iff _ e.bijective))

/-- Being a homotopy sheaf is invariant under objectwise weak equivalences. -/
theorem isHomotopySheaf_congr {T : GrothendieckTopology J} {F F' : Jᵒᵖ ⥤ C} (a : F ⟶ F')
    (ha : ∀ X, W (a.app X)) : IsHomotopySheaf W T F ↔ IsHomotopySheaf W T F' :=
  forall₃_congr fun X S _ => isRepresentedBy_classOfCone_congr
    (Functor.whiskerLeft S.arrows.diagram.op a) (fun _ => ha _) (a.app (op X)) (ha _)
    fun _ => (a.naturality _).symm

end HomotopySheaf

section HomotopyLimit

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} {J : Type u'} [Category.{v'} J]

/-- Two homotopy limits of a diagram are isomorphic in the homotopy category. -/
theorem IsHomotopyLimit.nonempty_iso {F : J ⥤ C} {L L' : C} (h : IsHomotopyLimit W F L)
    (h' : IsHomotopyLimit W F L') : Nonempty (W.Q.obj L ≅ W.Q.obj L') :=
  ⟨h.some.uniqueUpToIso h'.some⟩

/-- An object isomorphic to a homotopy limit in the homotopy category is a homotopy limit. -/
theorem IsHomotopyLimit.of_iso {F : J ⥤ C} {L L' : C} (h : IsHomotopyLimit W F L)
    (e : W.Q.obj L ≅ W.Q.obj L') : IsHomotopyLimit W F L' :=
  ⟨{ homEquiv := e.symm.homToEquiv.trans h.some.homEquiv
     homEquiv_comp f g := (congrArg h.some.homEquiv (Category.assoc f g e.inv)).trans
       (h.some.homEquiv_comp f _) }⟩

/-- A functor `R` that is right adjoint to constant diagrams and preserves weak equivalences
computes homotopy limits. -/
theorem isHomotopyLimit_of_adjunction {R : (J ⥤ C) ⥤ C} (adj : Functor.const J ⊣ R)
    (hR : W.functorCategory J ≤ W.inverseImage R) (F : J ⥤ C) : IsHomotopyLimit W F (R.obj F) := by
  refine ⟨(isRepresentedBy_classOfCone_of_adjunction adj hR ⟨R.obj F, adj.counit.app F⟩
    ?_).representableBy⟩
  have h : adj.homEquiv (R.obj F) F (adj.counit.app F) = 𝟙 _ :=
    (adj.homEquiv_unit _ _ _).trans (adj.right_triangle_components F)
  exact (congrArg (fun f => IsIso (W.Q.map f)) h).mpr (W.Q.mapIso (Iso.refl (R.obj F))).isIso_hom

/-- Example: the homotopy limit of a presheaf on a category with a terminal object `T` is its value
at `T`. -/
theorem isHomotopyLimit_of_isTerminal {T : J} (hT : IsTerminal T) (F : Jᵒᵖ ⥤ C) :
    IsHomotopyLimit W F (F.obj (op T)) :=
  isHomotopyLimit_of_adjunction (constantPresheafAdj C hT) (fun _ _ _ hf => hf (op T)) F

/-- Example: when the weak equivalences are the isomorphisms, homotopy limits are limits. -/
theorem isHomotopyLimit_isomorphisms_iff {F : J ⥤ C} {c : Cone F} (hc : IsLimit c) (L : C) :
    IsHomotopyLimit (.isomorphisms C) F L ↔ Nonempty (L ≅ c.pt) := by
  have h : IsHomotopyLimit (.isomorphisms C) F c.pt :=
    ⟨((isRepresentedBy_classOfCone_isomorphisms_iff c).2 ⟨hc⟩).representableBy⟩
  refine ⟨fun hL => ?_, fun ⟨e⟩ => h.of_iso ((MorphismProperty.isomorphisms C).Q.mapIso e.symm)⟩
  obtain ⟨e⟩ := hL.nonempty_iso h
  exact ⟨(Localization.Construction.lift (W := .isomorphisms C) (𝟭 C) fun _ _ _ hf => hf).mapIso e⟩

/-- When the constant diagrams have a right adjoint on homotopy categories, homotopy limits are its
values. -/
theorem isHomotopyLimit_iff_nonempty_iso {R : (W.functorCategory J).Localization ⥤ W.Localization}
    (adj : constantDiagram W J ⊣ R) (F : J ⥤ C) (L : C) :
    IsHomotopyLimit W F L ↔ Nonempty (W.Q.obj L ≅ R.obj ((W.functorCategory J).Q.obj F)) := by
  let r := adj.representableBy ((W.functorCategory J).Q.obj F)
  refine ⟨fun h => ⟨h.some.uniqueUpToIso r⟩, fun ⟨e⟩ => ⟨?_⟩⟩
  exact {
    homEquiv := e.homToEquiv.trans r.homEquiv
    homEquiv_comp f g := (congrArg r.homEquiv (Category.assoc f g _)).trans (r.homEquiv_comp f _) }

/-- Diagrams that are isomorphic in the homotopy category have the same homotopy limits. -/
theorem IsHomotopyLimit.congr {F F' : J ⥤ C} {L : C} (h : IsHomotopyLimit W F L)
    (e : (W.functorCategory J).Q.obj F ≅ (W.functorCategory J).Q.obj F') :
    IsHomotopyLimit W F' L :=
  ⟨h.some.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso e))⟩

/-- Homotopy limits are invariant under objectwise weak equivalences of diagrams. -/
theorem IsHomotopyLimit.of_weakEquivalence {F F' : J ⥤ C} {L : C} (h : IsHomotopyLimit W F L)
    (a : F ⟶ F') (ha : ∀ j, W (a.app j)) : IsHomotopyLimit W F' L := by
  have := (W.functorCategory J).Q_inverts a ha
  exact h.congr (asIso ((W.functorCategory J).Q.map a))

/-- A homotopy limit has compatible maps to the values of the diagram, in the homotopy category, and
every cone over the diagram factors through them. -/
theorem IsHomotopyLimit.exists_proj {F : J ⥤ C} {L : C} (h : IsHomotopyLimit W F L) :
    ∃ p : ∀ j, W.Q.obj L ⟶ W.Q.obj (F.obj j),
      (∀ (i j : J) (f : i ⟶ j), p i ≫ W.Q.map (F.map f) = p j) ∧
      ∀ c : Cone F, ∃ g : W.Q.obj c.pt ⟶ W.Q.obj L, ∀ j, g ≫ p j = W.Q.map (c.π.app j) := by
  obtain ⟨r⟩ := h
  have hE (j : J) : (W.functorCategory J).IsInvertedBy ((evaluation J C).obj j ⋙ W.Q) :=
    fun _ _ f hf => Localization.inverts W.Q W (f.app j) (hf j)
  let E (j : J) := Localization.lift _ (hE j) (W.functorCategory J).Q
  let e (j : J) : (W.functorCategory J).Q ⋙ E j ≅ _ := Localization.fac _ (hE j) _
  let k : W.Q ⋙ constantDiagram W J ≅ Functor.const J ⋙ (W.functorCategory J).Q :=
    Localization.fac _ _ _
  let (j : J) : Localization.Lifting W.Q W W.Q (constantDiagram W J ⋙ E j) :=
    ⟨Functor.isoWhiskerRight k (E j) ≪≫ Functor.isoWhiskerLeft (Functor.const J) (e j)⟩
  let c (j : J) : constantDiagram W J ⋙ E j ≅ 𝟭 _ :=
    Localization.liftNatIso W.Q W W.Q W.Q _ _ (Iso.refl _)
  have hc (j : J) (Z : C) : (c j).inv.app (W.Q.obj Z) =
      (e j).inv.app ((Functor.const J).obj Z) ≫ (E j).map (k.inv.app Z) := by
    refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ _).trans ?_
    exact (Category.id_comp _).trans (Category.id_comp _)
  let u : (constantDiagram W J).obj (W.Q.obj L) ⟶ (W.functorCategory J).Q.obj F :=
    r.homEquiv (𝟙 (W.Q.obj L))
  refine ⟨fun j => (c j).inv.app (W.Q.obj L) ≫ (E j).map u ≫ (e j).hom.app F,
    fun i j f => ?_, fun s => ⟨r.homEquiv.symm (k.hom.app s.pt ≫ (W.functorCategory J).Q.map s.π),
      fun j => ?_⟩⟩
  · let (j : J) : Localization.Lifting (W.functorCategory J).Q (W.functorCategory J)
      ((evaluation J C).obj j ⋙ W.Q) (E j) := ⟨e j⟩
    let a : E i ⟶ E j := Localization.liftNatTrans (W.functorCategory J).Q (W.functorCategory J)
      ((evaluation J C).obj i ⋙ W.Q) ((evaluation J C).obj j ⋙ W.Q) (E i) (E j)
      (Functor.whiskerRight ((evaluation J C).map f) W.Q)
    have ha (G : J ⥤ C) : a.app ((W.functorCategory J).Q.obj G) =
        (e i).hom.app G ≫ W.Q.map (G.map f) ≫ (e j).inv.app G :=
      Localization.liftNatTrans_app _ _ _ _ _ _ _ _
    have h1 : (e i).hom.app F ≫ W.Q.map (F.map f) =
        a.app ((W.functorCategory J).Q.obj F) ≫ (e j).hom.app F := by
      rw [ha, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
      exact congrArg ((e i).hom.app F ≫ ·) (Category.comp_id (W.Q.map (F.map f))).symm
    have h2 : (c i).inv.app (W.Q.obj L) ≫ a.app ((constantDiagram W J).obj (W.Q.obj L)) =
        (c j).inv.app (W.Q.obj L) := by
      have n1 : (E i).map (k.inv.app L) ≫ a.app ((constantDiagram W J).obj (W.Q.obj L)) =
          a.app ((W.functorCategory J).Q.obj ((Functor.const J).obj L)) ≫ (E j).map (k.inv.app L) :=
        a.naturality (k.inv.app L)
      have n2 : (e i).inv.app ((Functor.const J).obj L) ≫
          a.app ((W.functorCategory J).Q.obj ((Functor.const J).obj L)) =
            (e j).inv.app ((Functor.const J).obj L) := by
        rw [ha, Iso.inv_hom_id_app_assoc]
        exact (congrArg (· ≫ _) (W.Q.map_id L)).trans (Category.id_comp _)
      rw [hc, hc]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n1).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) n2)
    have h3 : (E i).map u ≫ a.app ((W.functorCategory J).Q.obj F) =
        a.app ((constantDiagram W J).obj (W.Q.obj L)) ≫ (E j).map u := a.naturality u
    have key {D : Type _} [Category D] {X Y Z V Y' Z' V' : D} {A : X ⟶ Y} {B : Y ⟶ Z} {C : Z ⟶ V}
        {M : V ⟶ V'} {a₁ : Y ⟶ Y'} {a₂ : Z ⟶ Z'} {A' : X ⟶ Y'} {B' : Y' ⟶ Z'} {C' : Z' ⟶ V'}
        (h₁ : C ≫ M = a₂ ≫ C') (h₂ : A ≫ a₁ = A') (h₃ : B ≫ a₂ = a₁ ≫ B') :
        (A ≫ B ≫ C) ≫ M = A' ≫ B' ≫ C' := by
      rw [Category.assoc, Category.assoc, h₁, ← h₂, Category.assoc, reassoc_of% h₃]
    exact key h1 h2 h3
  · let y : (constantDiagram W J).obj (W.Q.obj s.pt) ⟶ (W.functorCategory J).Q.obj F :=
      k.hom.app s.pt ≫ (W.functorCategory J).Q.map s.π
    let g : W.Q.obj s.pt ⟶ W.Q.obj L := r.homEquiv.symm y
    have h1 : (constantDiagram W J).map g ≫ u = y :=
      (r.homEquiv_eq (r.homEquiv.symm y)).symm.trans (r.homEquiv.apply_symm_apply y)
    have h2 : g ≫ (c j).inv.app (W.Q.obj L) =
      (c j).inv.app (W.Q.obj s.pt) ≫ (E j).map ((constantDiagram W J).map g) :=
        (c j).inv.naturality g
    have h3 : (E j).map ((W.functorCategory J).Q.map s.π) ≫ (e j).hom.app F =
      (e j).hom.app ((Functor.const J).obj s.pt) ≫ W.Q.map (s.π.app j) := (e j).hom.naturality s.π
    have h4 : (E j).map ((constantDiagram W J).map g) ≫ (E j).map u =
        (E j).map (k.hom.app s.pt) ≫ (E j).map ((W.functorCategory J).Q.map s.π) := by
      rw [← Functor.map_comp, h1]
      exact (E j).map_comp _ _
    have h5 : (E j).map (k.inv.app s.pt) ≫ (E j).map (k.hom.app s.pt) = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id_app]
      exact (E j).map_id _
    have key {D : Type _} [Category D] {P L V F S A B : D} {g : P ⟶ L} {cl : L ⟶ V} {u : V ⟶ F}
        {ef : F ⟶ S} {cp : P ⟶ A} {cg : A ⟶ V} {ei : P ⟶ B} {k' : B ⟶ A} {k : A ⟶ B} {q : B ⟶ F}
        {eh : B ⟶ P} {M : P ⟶ S} (h₂ : g ≫ cl = cp ≫ cg) (h₀ : cp = ei ≫ k')
        (h₄ : cg ≫ u = k ≫ q) (h₅ : k' ≫ k = 𝟙 _) (h₃ : q ≫ ef = eh ≫ M) (h₆ : ei ≫ eh = 𝟙 _) :
        g ≫ cl ≫ u ≫ ef = M := by
      rw [reassoc_of% h₂, reassoc_of% h₄, h₃, h₀, Category.assoc, reassoc_of% h₅, reassoc_of% h₆]
    exact key h2 (hc j s.pt) h4 h5 h3 ((e j).inv_hom_id_app _)

/-- A functor that inverts the weak equivalences maps a homotopy limit compatibly to the values of
the diagram. -/
theorem IsHomotopyLimit.exists_hom {F : J ⥤ C} {L : C} (h : IsHomotopyLimit W F L) {D : Type*}
    [Category* D] {P : C ⥤ D} (hP : W.IsInvertedBy P) : ∃ φ : ∀ j, P.obj L ⟶ P.obj (F.obj j),
      ∀ (i j : J) (f : i ⟶ j), φ i ≫ P.map (F.map f) = φ j := by
  obtain ⟨p, hp, -⟩ := h.exists_proj
  let H := Localization.Construction.lift P hP
  have hH {A B : C} (f : A ⟶ B) : H.map (W.Q.map f) = P.map f :=
    (Functor.congr_hom (Localization.Construction.fac P hP) f).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨fun j => H.map (p j), fun i j f => (congrArg (_ ≫ ·) (hH _).symm).trans
    ((H.map_comp _ _).symm.trans (congrArg H.map (hp i j f)))⟩

end HomotopyLimit

section Periodicity

/-- Example: a ring spectrum with `π₀ = 0` is weakly periodic. -/
theorem isWeaklyPeriodic_of_subsingleton {A : CommutativeRingSpectrum}
    [Subsingleton (homotopyRing.obj A)] : IsWeaklyPeriodic A := by
  rw [IsWeaklyPeriodic, Subsingleton.elim (1 : homotopyRing.obj A) 0]
  exact zero_mem _

open DirectSum HomotopyPiece StableConjugation in
/-- The products of elements of `π₂A` and `π₋₂A` are the classes of the products of loops. -/
theorem exists_incl_eq_mul_iff {A : CommutativeRingSpectrum} (z : homotopyRing.obj A) :
    (∃ (x : HomotopyPiece A.obj 2) (y : HomotopyPiece A.obj (-2)),
      HomotopyRing.incl z = of (HomotopyPiece A.obj) 2 x * of (HomotopyPiece A.obj) (-2) y) ↔
    ∃ (m n : ℕ) (x : GenLoop (Fin (m + 2)) (A.obj.X m) (A.obj.base m))
      (y : GenLoop (Fin n) (A.obj.X (n + 2)) (A.obj.base (n + 2))),
      z = .ofLoop (by omega) (by omega) (A.obj.mulLoop x y) := by
  let X : OrthogonalSpectrum.{0} := A.obj.toMatrixGroupSpectrum
  have h1 {d n : ℕ} (hd : d = n) (hn : 2 ≤ n) (p : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)) :
      HomotopyRing.incl (HomotopyRing.ofLoop hd hn p) =
        of (HomotopyPiece A.obj) 0 (ofLoop (by omega) (by simpa) p) := by
    subst hd
    exact HomotopyRing.incl_mk ⟨⟨d, hn⟩, p⟩
  have h2 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
      (x : GenLoop (Fin (m + 2)) (A.obj.X m) (A.obj.base m))
      (y : GenLoop (Fin n) (A.obj.X (n + 2)) (A.obj.base (n + 2))) :
      of (HomotopyPiece A.obj) 2 (ofLoop (by omega) (by simpa) x) *
        of (HomotopyPiece A.obj) (-2) (ofLoop (by omega) (by simpa) y) =
          HomotopyRing.incl (.ofLoop (by omega) (by omega) (A.obj.mulLoop x y)) := by
    rw [h1]
    refine (of_mul_of (A := HomotopyPiece A.obj) _ _).trans (of_eq_of_gradedMonoid_eq ?_)
    refine (congrArg (GradedMonoid.mk _) (pairing_ofLoop _ _ _ _ x y)).trans ?_
    rw [Int.negOnePow_even _ ⟨-m, by ring⟩, one_smul]
    exact mk_ofLoop (add_neg_cancel 2) _ _ _
  constructor
  · rintro ⟨x, y, hz⟩
    obtain ⟨d, m, hd, hm, x, rfl⟩ := exists_ofLoop x
    obtain ⟨e, n, he, hn, y, rfl⟩ := exists_ofLoop y
    obtain rfl : d = m + 2 := by omega
    obtain rfl : n = e + 2 := by omega
    exact ⟨m, e, x, y, HomotopyRing.incl_injective
      (hz.trans (h2 (by simpa using hm) (by simpa using hn) x y))⟩
  · rintro ⟨m, n, x, y, rfl⟩
    let y' := stabilize X (stabilize X y)
    refine ⟨ofLoop (by omega) (by simp) (stabilize X (stabilize X x)),
      ofLoop (by omega) (by simp) y', Eq.trans ?_ (h2 (by omega) (by omega) _ y').symm⟩
    have h3 := mulLeft_stabilize (R := A.obj) (l := -2) (r := 0) (stabilize X x) (by omega)
      (ofLoop (k := -2) (by omega) (by simp) y')
    rw [mulLeft_stabilize x (by omega), smul_smul, ← Int.negOnePow_add,
      Int.negOnePow_even _ ⟨-2, rfl⟩, one_smul, mulLeft_ofLoop, mulLeft_ofLoop] at h3
    rw [h1, h1]
    refine congrArg (of (HomotopyPiece A.obj) 0) (Eq.trans ?_ h3.symm)
    rw [mulLoop_stabilize, mulLoop_stabilize]
    exact ((ofLoop_stabilize _ _ _).trans (ofLoop_stabilize _ _ _)).symm

open DirectSum in
/-- A ring spectrum `A` is weakly periodic if and only if the products of elements of `π₂A` and
`π₋₂A` in the graded ring of its homotopy groups generate the unit ideal of `π₀A`. One product need
not be enough: `π₂A` may be an invertible module that is not free. -/
theorem isWeaklyPeriodic_iff {A : CommutativeRingSpectrum} : IsWeaklyPeriodic A ↔
    Ideal.span {z : homotopyRing.obj A | ∃ (x : HomotopyPiece A.obj 2)
      (y : HomotopyPiece A.obj (-2)), HomotopyRing.incl z =
        of (HomotopyPiece A.obj) 2 x * of (HomotopyPiece A.obj) (-2) y} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simp only [exists_incl_eq_mul_iff]
  refine ⟨fun h => (AddSubgroup.closure_le (K := (Ideal.span _).toAddSubgroup)).2
    Ideal.subset_span h, fun h => ?_⟩
  simp only [← exists_incl_eq_mul_iff] at h
  rw [IsWeaklyPeriodic]
  simp only [← exists_incl_eq_mul_iff]
  refine Submodule.span_induction (fun z hz => AddSubgroup.subset_closure hz) (zero_mem _)
    (fun _ _ _ _ => add_mem) (fun a z _ hz => ?_) h
  clear * - hz
  rw [smul_eq_mul]
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, y, hz⟩ := hz
    let x' : HomotopyPiece A.obj 2 := HomotopyPiece.pairing A.obj 0 2 (homotopyGroupEquiv A 0 a) x
    have h1 : of (HomotopyPiece A.obj) 0 (homotopyGroupEquiv A 0 a) * of (HomotopyPiece A.obj) 2 x =
        of (HomotopyPiece A.obj) 2 x' := of_mul_of (A := HomotopyPiece A.obj) _ _
    refine AddSubgroup.subset_closure ⟨x', y, ?_⟩
    rw [← h1, mul_assoc, ← hz]
    exact HomotopyRing.incl_mul a z
  | zero => exact (mul_zero a).symm ▸ zero_mem _
  | add z w _ _ hz hw => exact mul_add a z w ▸ add_mem hz hw
  | neg z _ hz => exact mul_neg a z ▸ neg_mem hz

/-- A map of ring spectra preserves weak periodicity. -/
theorem IsWeaklyPeriodic.map {A B : CommutativeRingSpectrum} (φ : A ⟶ B)
    (h : IsWeaklyPeriodic A) : IsWeaklyPeriodic B := by
  let f := (homotopyRing.map φ).hom.toAddMonoidHom
  have h1 := AddSubgroup.mem_map_of_mem f h
  rw [AddMonoidHom.map_closure, show f 1 = 1 from map_one (homotopyRing.map φ).hom] at h1
  refine AddSubgroup.closure_mono ?_ h1
  rintro _ ⟨_, ⟨m, n, x, y, rfl⟩, rfl⟩
  refine ⟨m, n, (underlyingSpectrum.map φ).mapLoop m x,
    (underlyingSpectrum.map φ).mapLoop (n + 2) y, ?_⟩
  refine (HomotopyRing.map_ofLoop _ _ φ _).trans (congrArg (HomotopyRing.ofLoop _ _) ?_)
  exact GenLoop.ext _ _ fun t => φ.hom.f_μ _ _ _ rfl _ _

/-- The sphere spectrum is not weakly periodic: it has no homotopy in degree `-2`. -/
theorem not_isWeaklyPeriodic_sphereRing : ¬ IsWeaklyPeriodic sphereRing := by
  intro h
  obtain ⟨e⟩ := HomotopyRing.nonempty_sphere_ringEquiv_int
  have h0 : (1 : homotopyRing.obj sphereRing) = 0 := by
    refine (AddSubgroup.closure_le (K := ⊥)).2 ?_ h
    rintro _ ⟨m, n, x, y, rfl⟩
    have hxy := mulLoop_homotopic sphereRing.obj (GenLoop.Homotopic.refl x) (Quotient.exact
      ((subsingleton_homotopyGroup_sphere (show n < n + 2 by omega)).elim ⟦y⟧ ⟦GenLoop.const⟧))
    have h1 : sphereRing.obj.mulLoop x (GenLoop.const (N := Fin n)) = GenLoop.const :=
      GenLoop.ext _ _ fun t =>
      (sphereRing.obj.μ_base _ _ _ _ _ (sphereRing.obj.base (n + 2))).2
    rw [h1] at hxy
    exact (HomotopyRing.ofLoop_eq_of_homotopic _ _ hxy).trans (HomotopyRing.ofLoop_const _ _)
  exact one_ne_zero ((map_one e).symm.trans ((congrArg e h0).trans (map_zero e)))

/-- A weakly periodic ring spectrum with `π₀ ≠ 0` has homotopy in degree `-2`, so it is not
connective. -/
theorem IsWeaklyPeriodic.nontrivial_homotopyGroup {A : CommutativeRingSpectrum}
    [Nontrivial (homotopyRing.obj A)] (h : IsWeaklyPeriodic A) :
    Nontrivial ((underlyingSpectrum.obj A).homotopyGroup (-2)) := by
  by_contra h0
  rw [not_nontrivial_iff_subsingleton] at h0
  have h1 := (homotopyGroupEquiv A (-2)).symm.injective.subsingleton
  have h2 {d n : ℕ} (hd : d = n) (hn : 2 ≤ n) (p : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)) :
      homotopyGroupEquiv A 0 (HomotopyRing.ofLoop hd hn p) =
        OrthogonalSpectrum.naiveClass A.obj.toMatrixGroupSpectrum 0 (by omega) (by simpa) ⟦p⟧ := by
    subst hd
    exact HomotopyRing.homotopyGroupEquiv_ofLoop hn p
  refine zero_ne_one (α := homotopyRing.obj A) (Eq.symm ?_)
  refine (AddSubgroup.closure_le (K := ⊥)).2 ?_ h
  rintro _ ⟨m, n, x, y, rfl⟩
  refine (homotopyGroupEquiv A 0).injective ((h2 _ _ _).trans (Eq.trans ?_ (map_zero _).symm))
  let X : OrthogonalSpectrum.{0} := A.obj.toMatrixGroupSpectrum
  have h3 := naiveClass_mulLoop_eq_zero (R := A.obj) (k := 2) (l := -2) (by omega) (by omega)
    (by omega) (by omega) x (StableConjugation.stabilize X (StableConjugation.stabilize X y))
    (Subsingleton.elim _ _)
  rw [mulLoop_stabilize, mulLoop_stabilize] at h3
  exact ((StableConjugation.naiveClass_stabilize X 0 (by omega) (by omega) _).trans
    (StableConjugation.naiveClass_stabilize X 0 (by omega) (by omega) _)).symm.trans h3

end Periodicity

section FormalCompletion

variable {R : CommRingCat.{0}}

/-- Example: the formal completion of the additive group `S ↦ (S, +)` consists of the nilpotent
elements. -/
theorem mem_formalCompletion_additive {S : Under R} (x : S.right) :
    Multiplicative.ofAdd x ∈ formalCompletion (Under.forget R ⋙ forget₂ CommRingCat RingCat ⋙
      forget₂ RingCat AddCommGrpCat ⋙ AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat) S ↔
        IsNilpotent x := by
  refine ⟨fun h => nilpotent_iff_mem_prime.2 fun P hP => ?_, fun hx K θ hK => ?_⟩
  · let i : S.right →+* FractionRing (S.right ⧸ P) :=
      (algebraMap (S.right ⧸ P) _).comp (Ideal.Quotient.mk P)
    have h1 : i x = 0 := h (.mk (S.hom ≫ CommRingCat.ofHom i)) (Under.homMk (CommRingCat.ofHom i))
      (Field.toIsField (FractionRing (S.right ⧸ P)))
    exact Ideal.Quotient.eq_zero_iff_mem.1
      ((IsFractionRing.injective (S.right ⧸ P) _) (h1.trans (map_zero (algebraMap _ _)).symm))
  · have := hK.isDomain
    exact (hx.map θ.right.hom).eq_zero

/-- Example: the formal completion of the multiplicative group `S ↦ Sˣ` consists of the units `x`
for which `x - 1` is nilpotent. -/
theorem mem_formalCompletion_units {S : Under R} (x : S.rightˣ) :
    x ∈ formalCompletion (Under.forget R ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
      forget₂ CommGrpCat GrpCat) S ↔ IsNilpotent (x - 1 : S.right) := by
  refine Iff.trans (forall₃_congr fun K θ hK => ?_) (mem_formalCompletion_additive _)
  have h : θ.right.hom (x - 1) = θ.right.hom x - 1 := by rw [map_sub, map_one]
  exact Units.ext_iff.trans ((sub_eq_zero (G := K.right)).symm.trans (Eq.congr_left h.symm))

/-- The formal completion of an elliptic curve is its formal group. -/
theorem formalCompletion_eq_formalPoints (E : EllipticCurve R) (S : Under R) :
    let := E.grpObj
    formalCompletion (algebraPoints E.obj.right) S = E.formalPoints (Over.mk (Spec.map S.hom)) := by
  intro _
  ext x
  refine ⟨fun h K _ s k => ?_, fun h K θ hK => ?_⟩
  · obtain ⟨f, rfl⟩ := Spec.map_surjective s
    obtain ⟨g, hg⟩ := Spec.map_surjective k.left
    have hfg : S.hom ≫ g = f := Spec.map_injective ((Spec.map_comp _ _).trans
      ((congrArg (· ≫ _) hg).trans (Over.w k)))
    refine Eq.trans ?_ (h (.mk f) (Under.homMk g hfg) (Field.toIsField K))
    exact congrArg (· ≫ x) (Over.OverMorphism.ext hg.symm)
  · let := hK.toField
    exact h K.right (Spec.map K.hom) (Over.homMk (Spec.map θ.right)
      ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (Under.w θ))))

open WeierstrassScheme in
open scoped WeierstrassCurve.Projective MonObj in
/-- Example: the formal completion of an elliptic curve in Weierstrass form has the coordinate
`x / y`. Its points with values in an algebra `S` correspond to the nilpotent elements of `S`. -/
theorem exists_equiv_formalCompletion {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve.Projective R) [W.IsElliptic] [GrpObj (curve W)]
    (h : η[curve W] = zeroSection W) :
    ∃ e : formalCompletion (algebraPoints (R := .of R) (curve W))
        (.mk (CommRingCat.ofHom (algebraMap R S))) ≃ {t : S // IsNilpotent t},
      ∀ p, ∃ z, HasCoord W p.1.left ![(e p : S), 1, z] := by
  have h1 {K : Type} [CommRing K] [Algebra R K]
      {q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶ curve W} :
      q = 1 ↔ HasCoord W q.left ![0, 1, 0] := by
    have h2 : HasCoord W (1 : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⟶
        curve W).left ![0, 1, 0] := by
      rw [Hom.one_def, h]
      refine ((hasCoord_zeroSection W).map (Algebra.ofId R K)).congr_coord (funext fun k => ?_)
      fin_cases k
      · exact map_zero _
      · exact map_one _
      · exact map_zero _
    exact ⟨fun hq => hq ▸ h2, fun hq => Over.OverMorphism.ext (hq.unique h2)⟩
  have key (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶ curve W) :
      p ∈ formalCompletion (algebraPoints (R := .of R) (curve W))
        (.mk (CommRingCat.ofHom (algebraMap R S))) ↔
        ∃ t z, IsNilpotent t ∧ IsNilpotent z ∧ HasCoord W p.left ![t, 1, z] := by
    rw [exists_hasCoord_isNilpotent_iff W (Over.w p)]
    refine ⟨fun hp K _ _ θ => ?_, fun hp K θ hK => ?_⟩
    · exact h1.1 (hp (.mk (CommRingCat.ofHom (algebraMap R K)))
        (Under.homMk (CommRingCat.ofHom θ.toRingHom) (CommRingCat.hom_ext θ.comp_algebraMap))
        (Field.toIsField K))
    · let := hK.toField
      let := K.hom.hom.toAlgebra
      exact h1.2 (hp K.right ⟨θ.right.hom, fun r => congrArg (fun f => f.hom r) (Under.w θ)⟩)
  choose t z ht hz hc using fun p : formalCompletion (algebraPoints (R := .of R) (curve W))
    (.mk (CommRingCat.ofHom (algebraMap R S))) => (key p.1).1 p.2
  refine ⟨.ofBijective (fun p => ⟨t p, ht p⟩) ⟨fun p q hpq => ?_, fun s => ?_⟩,
    fun p => ⟨z p, hc p⟩⟩
  · have e : t p = t q := congrArg Subtype.val hpq
    have e' : z p = z q := (existsUnique_equation_of_isNilpotent W (ht q)).unique
      ⟨hz p, e ▸ (hc p).equation⟩ ⟨hz q, (hc q).equation⟩
    exact Subtype.ext (Over.OverMorphism.ext
      ((hc p).unique ((hc q).congr_coord (by rw [e, e']))))
  · obtain ⟨w, ⟨hw, he⟩, -⟩ := existsUnique_equation_of_isNilpotent W s.2
    obtain ⟨p, hp⟩ := exists_hasCoord he (i := 0) isUnit_one
    let q : formalCompletion (algebraPoints (R := .of R) (curve W))
        (.mk (CommRingCat.ofHom (algebraMap R S))) :=
      ⟨Over.homMk p hp.comp_structureMap, (key _).2 ⟨s, w, s.2, hw, hp⟩⟩
    obtain ⟨b, -, hb⟩ := (hc q).exists_smul hp
    have hb1 : 1 = b := (congrFun hb 1).trans (mul_one b)
    exact ⟨q, Subtype.ext ((congrFun hb 0).trans (hb1 ▸ one_mul _)).symm⟩

end FormalCompletion

section FormalGroup

variable {D : Type u} [Category.{v} D] {h h' : CompHaus.{0}ᵒᵖ ⥤ D} {G G' : D ⥤ GrpCat.{w}}
  {N : ∀ S, Subgroup (G.obj S)} {N' : ∀ S, Subgroup (G'.obj S)}
  {x : ∀ m, G.obj (h.obj (op (.of (ProjectiveSpace m))))}
  {x' : ∀ m, G'.obj (h.obj (op (.of (ProjectiveSpace m))))}

/-- The point `ℂP⁰ → ℂP^∞` corresponds to the unit of the formal group. -/
theorem IsFormalGroup.eq_one (hN : IsFormalGroup h N x) : x 0 = 1 := by
  let f : (.of (ProjectiveSpace 0 × ProjectiveSpace 0) : CompHaus.{0}) ⟶ .of (ProjectiveSpace 0) :=
    CompHausLike.ofHom _ ContinuousMap.fst
  let d : (.of (ProjectiveSpace 0) : CompHaus.{0}) ⟶ .of (ProjectiveSpace 0 × ProjectiveSpace 0) :=
    CompHausLike.ofHom _ ((ContinuousMap.id _).prodMk (ContinuousMap.id _))
  have hf (g : C(ProjectiveSpace 0 × ProjectiveSpace 0, ProjectiveSpace 0)) :
      CompHausLike.ofHom _ g = f :=
    congrArg (CompHausLike.ofHom _) (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  have h1 := hN.2.2.2 0 0
  rw [hf (ProjectiveSpace.mul 0 0), hf ContinuousMap.snd] at h1
  have h2 : G.map (h.map f.op) (x 0) = 1 := left_eq_mul.1 h1
  have h3 : G.map (h.map f.op) ≫ G.map (h.map d.op) = 𝟙 _ := by
    rw [← G.map_comp, ← h.map_comp, ← op_comp]
    exact (congrArg (fun g => G.map (h.map (Quiver.Hom.op g))) (show d ≫ f = 𝟙 _ from rfl)).trans
      (by rw [op_id, h.map_id, G.map_id])
  refine (ConcreteCategory.congr_hom h3 (x 0)).symm.trans ?_
  exact (congrArg (G.map (h.map d.op)) h2).trans (map_one _)

/-- Example: a functor with constant value an initial object has the trivial formal group. -/
theorem isFormalGroup_const {Z : D} (hZ : IsInitial Z) :
    IsFormalGroup (G := G) ((Functor.const _).obj Z) (fun _ => ⊥) (fun _ => 1) :=
  ⟨fun _ => map_one _, fun S _ => Subgroup.mem_bot.trans
    ⟨fun hy => ⟨0, hZ.to S, (map_one _).trans hy.symm⟩,
      fun ⟨_, _, hy⟩ => hy.symm.trans (map_one _)⟩,
    fun _ _ _ _ _ => hZ.hom_ext _ _, fun _ _ => by simp⟩

/-- Isomorphisms on projective spaces transport formal groups. -/
theorem IsFormalGroup.map (hN : IsFormalGroup h N x) (a : h ⟶ h')
    (ha : ∀ m, IsIso (a.app (op (.of (ProjectiveSpace m))))) :
    IsFormalGroup h' N fun m => G.map (a.app _) (x m) := by
  have key {K L : CompHaus.{0}ᵒᵖ} (f : K ⟶ L) (y : G.obj (h.obj K)) :
      G.map (h'.map f) (G.map (a.app K) y) = G.map (a.app L) (G.map (h.map f) y) := by
    simp only [← ConcreteCategory.comp_apply, ← G.map_comp, a.naturality]
  refine ⟨fun m => ?_, fun S y => ?_, fun S m θ θ' e => ?_, fun m n => ?_⟩
  · rw [key, hN.1]
  · rw [hN.2.1]
    refine exists_congr fun m => ⟨fun ⟨θ, hθ⟩ => ⟨inv (a.app _) ≫ θ, ?_⟩, fun ⟨θ, hθ⟩ =>
      ⟨a.app _ ≫ θ, ?_⟩⟩
    · rw [← ConcreteCategory.comp_apply, ← G.map_comp, IsIso.hom_inv_id_assoc, hθ]
    · rw [G.map_comp, ConcreteCategory.comp_apply, hθ]
  · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G.map_comp,
      ← G.map_comp] at e
    exact (cancel_epi (a.app _)).1 (hN.2.2.1 S m _ _ e)
  · rw [key, key, key, hN.2.2.2, _root_.map_mul]

theorem IsFormalGroup.exists_le (hN : IsFormalGroup h N x) (hN' : IsFormalGroup h N' x') {m k : ℕ}
    (hk : m ≤ k) :
    ∃ t : h.obj (op (.of (ProjectiveSpace k))) ⟶ h.obj (op (.of (ProjectiveSpace m))),
      G.map t (x k) = x m ∧ G'.map t (x' k) = x' m := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨𝟙 _, by simp, by simp⟩
  | succ k hk ih =>
    obtain ⟨t, ht, ht'⟩ := ih
    refine ⟨h.map (CompHausLike.ofHom _ (ProjectiveSpace.inclusion k)).op ≫ t, ?_, ?_⟩
    · rw [G.map_comp, ConcreteCategory.comp_apply, hN.1, ht]
    · rw [G'.map_comp, ConcreteCategory.comp_apply, hN'.1, ht']

/-- The elements of two formal groups of `h` that come from the same maps correspond. -/
theorem IsFormalGroup.congr (hN : IsFormalGroup h N x) (hN' : IsFormalGroup h N' x') {S : D}
    {m n : ℕ} {θ : h.obj (op (.of (ProjectiveSpace m))) ⟶ S}
    {θ' : h.obj (op (.of (ProjectiveSpace n))) ⟶ S} (e : G.map θ (x m) = G.map θ' (x n)) :
    G'.map θ (x' m) = G'.map θ' (x' n) := by
  obtain ⟨t, ht, ht'⟩ := hN.exists_le hN' (le_max_left m n)
  obtain ⟨s, hs, hs'⟩ := hN.exists_le hN' (le_max_right m n)
  have h1 : t ≫ θ = s ≫ θ' := hN.2.2.1 S _ _ _ (by
    rw [G.map_comp, G.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ht, hs,
      e])
  rw [← ht', ← hs', ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← G'.map_comp,
    ← G'.map_comp, h1]

theorem IsFormalGroup.map_mul (hN : IsFormalGroup h N x) {S : D} {m n : ℕ}
    (l : h.obj (op (.of (ProjectiveSpace m × ProjectiveSpace n))) ⟶ S) :
    G.map (h.map (CompHausLike.ofHom _ (ProjectiveSpace.mul m n)).op ≫ l) (x (m + n)) =
      G.map (h.map (CompHausLike.ofHom _ .fst).op ≫ l) (x m) *
        G.map (h.map (CompHausLike.ofHom _ .snd).op ≫ l) (x n) := by
  simp only [G.map_comp, ConcreteCategory.comp_apply, hN.2.2.2, _root_.map_mul]

/-- When `h` satisfies a Künneth formula, its formal group is unique. -/
theorem IsFormalGroup.nonempty_mulEquiv (hN : IsFormalGroup h N x) (hN' : IsFormalGroup h N' x')
    (hk : ∀ m n, Nonempty (IsColimit (BinaryCofan.mk
      (h.map (CompHausLike.ofHom _ (X := ProjectiveSpace m × ProjectiveSpace n) .fst).op)
      (h.map (CompHausLike.ofHom _ (X := ProjectiveSpace m × ProjectiveSpace n) .snd).op))))
    (S : D) : Nonempty (N S ≃* N' S) := by
  have key (y : N S) : ∃ m θ, G.map θ (x m) = y.1 := (hN.2.1 S y.1).1 y.2
  choose m θ hθ using key
  let e : N S →* N' S := MonoidHom.mk'
    (fun y => ⟨G'.map (θ y) (x' (m y)), (hN'.2.1 S _).2 ⟨_, _, rfl⟩⟩)
    fun y z => Subtype.ext (by
      obtain ⟨c⟩ := hk (m y) (m z)
      obtain ⟨l, hy, hz⟩ :
          ∃ l : h.obj (op (.of (ProjectiveSpace (m y) × ProjectiveSpace (m z)))) ⟶ S,
          h.map (CompHausLike.ofHom _ .fst).op ≫ l = θ y ∧
            h.map (CompHausLike.ofHom _ .snd).op ≫ l = θ z :=
        ⟨c.desc (BinaryCofan.mk _ _), c.fac _ ⟨.left⟩, c.fac _ ⟨.right⟩⟩
      have h1 := hN.map_mul l
      have h2 := hN'.map_mul l
      rw [hy, hz] at h1 h2
      refine (hN.congr hN' ((hθ (y * z)).trans ?_)).trans h2
      exact (congrArg₂ (· * ·) (hθ y) (hθ z)).symm.trans h1.symm)
  refine ⟨MulEquiv.ofBijective e ⟨fun y z hyz => ?_, fun z => ?_⟩⟩
  · refine Subtype.ext ((hθ y).symm.trans (Eq.trans ?_ (hθ z)))
    exact hN'.congr hN (congrArg Subtype.val hyz)
  · obtain ⟨k, ψ, hψ⟩ := (hN'.2.1 S z.1).1 z.2
    let y : N S := ⟨G.map ψ (x k), (hN.2.1 S _).2 ⟨k, ψ, rfl⟩⟩
    exact ⟨y, Subtype.ext ((hN.congr hN' (hθ y)).trans hψ)⟩

/-- The lines of polynomials have no inverses: the functor that sends a space to itself has no
formal group. -/
theorem not_isFormalGroup_forget {G : Typeᵒᵖ ⥤ GrpCat.{w}} {N : ∀ S, Subgroup (G.obj S)}
    {x : ∀ m, G.obj ((forget CompHaus.{0}).op.obj (op (.of (ProjectiveSpace m))))} :
    ¬ IsFormalGroup (forget CompHaus.{0}).op N x := by
  intro hN
  let θ {m : ℕ} (a : ProjectiveSpace m) :
      (forget CompHaus.{0}).op.obj (op (.of (ProjectiveSpace m))) ⟶ op PUnit :=
    (TypeCat.ofHom fun _ => a).op
  let P {m : ℕ} (a : ProjectiveSpace m) : G.obj (op PUnit) := G.map (θ a) (x m)
  have h1 {m : ℕ} (a : ProjectiveSpace m) : P (ProjectiveSpace.inclusion m a) = P a := by
    rw [show P a = G.map (θ a) (x m) from rfl, ← hN.1 m, ← ConcreteCategory.comp_apply,
      ← G.map_comp]
    rfl
  have h2 {m k : ℕ} (hk : m ≤ k) (a : ProjectiveSpace m) :
      ∃ a' : ProjectiveSpace k, P a' = P a ∧ (a'.rep 0 = 0 ↔ a.rep 0 = 0) := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨a, rfl, Iff.rfl⟩
    | succ k hk ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      exact ⟨_, (h1 b).trans hb, (ProjectiveSpace.inclusion_rep_zero_iff b).trans hb'⟩
  have h3 {m n : ℕ} {a : ProjectiveSpace m} {b : ProjectiveSpace n} (e : P a = P b) :
      a.rep 0 = 0 ↔ b.rep 0 = 0 := by
    obtain ⟨a', ha, ha'⟩ := h2 (le_max_left m n) a
    obtain ⟨b', hb, hb'⟩ := h2 (le_max_right m n) b
    have h4 := hN.2.2.1 _ _ (θ a') (θ b') (ha.trans (e.trans hb.symm))
    have h5 : a' = b' := congrArg (fun f => f.unop PUnit.unit) h4
    rw [← ha', h5, hb']
  have hv : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  let p : ProjectiveSpace 1 := .mk ℂ ![0, 1] hv
  obtain ⟨n, ψ, hψ⟩ := (hN.2.1 _ _).1 (inv_mem ((hN.2.1 _ _).2 ⟨1, θ p, rfl⟩))
  let b : ProjectiveSpace n := ψ.unop PUnit.unit
  let o : ProjectiveSpace 0 := .mk ℂ 1 one_ne_zero
  have h6 : P (ProjectiveSpace.mul 1 n (p, b)) = P o := by
    refine (hN.map_mul (m := 1) (n := n) (TypeCat.ofHom fun _ => (p, b)).op).trans ?_
    refine (congrArg (P p * ·) hψ).trans ((mul_inv_cancel (P p)).trans ?_)
    exact ((congrArg (G.map (θ o)) hN.eq_one).trans (map_one _)).symm
  have h7 : p.rep 0 = 0 := (ProjectiveSpace.rep_zero_eq_zero_iff hv).2 rfl
  exact one_ne_zero ((ProjectiveSpace.rep_zero_eq_zero_iff one_ne_zero).1
    ((h3 h6).1 ((ProjectiveSpace.mul_rep_zero_iff p b).2 (Or.inl h7))))

end FormalGroup

section EllipticCohomology

variable {R : CommRingCat.{0}} {E : EllipticCurve R} {A B : CommutativeRingSpectrum}
  {i : R ≅ (cohomologyRing.obj A).obj (op (.of PUnit))}
  {x : ∀ m, Over.mk (Spec.map (i.hom ≫ (cohomologyRing.obj A).map (CompHausLike.ofHom _
    (.const (ProjectiveSpace m) PUnit.unit)).op)) ⟶ E.obj.right}

/-- The map `Spec A⁰(ℂP⁰) → E` is the zero section. -/
theorem IsEllipticCohomology.apply_zero (h : IsEllipticCohomology E A i x) :
    x 0 = SemiCartesianMonoidalCategory.toUnit _ ≫ E.obj.hom := by
  obtain ⟨g, hg⟩ := E.property.2.2.2
  exact (h.2.2 hg).eq_one.trans (congrArg (_ ≫ ·) hg)

/-- The elliptic cohomology of a point vanishes in odd degrees. -/
theorem IsEllipticCohomology.subsingleton_cohomology (h : IsEllipticCohomology E A i x) {n : ℤ}
    (hn : Odd n) :
    Subsingleton ((spectrumCohomology (underlyingSpectrum.obj A) n).obj (op (.of PUnit))) := by
  obtain ⟨e⟩ := nonempty_spectrumCohomology_punit (underlyingSpectrum.obj A) n
  have := h.1 (-n) hn.neg
  exact (e.toEquiv.trans Additive.toMul).subsingleton

/-- The elliptic cohomology theory of a curve over a nonzero ring has homotopy in degree `-2`: it is
periodic. Its connective cover has the same formal group, but is no elliptic cohomology theory. -/
theorem IsEllipticCohomology.nontrivial_homotopyGroup [Nontrivial R]
    (h : IsEllipticCohomology E A i x) :
    Nontrivial ((underlyingSpectrum.obj A).homotopyGroup (-2)) := by
  have : Nontrivial (homotopyRing.obj A) :=
    (i ≪≫ homotopyRing.mapIso
      (FunctionRing.commutativePointIso A)).symm.commRingCatIsoToRingEquiv.nontrivial
  exact h.2.1.nontrivial_homotopyGroup

/-- An elliptic cohomology theory has no map of ring spectra to the sphere. -/
theorem IsEllipticCohomology.isEmpty_hom_sphereRing (h : IsEllipticCohomology E A i x) :
    IsEmpty (A ⟶ sphereRing) :=
  ⟨fun φ => not_isWeaklyPeriodic_sphereRing (h.2.1.map φ)⟩

/-- Elliptic cohomology theories are invariant under equivalences of ring spectra. -/
theorem IsEllipticCohomology.of_stableEquivalence (h : IsEllipticCohomology E A i x) {φ : A ⟶ B}
    (hφ : stableEquivalences φ) {i' : R ≅ (cohomologyRing.obj B).obj (op (.of PUnit))} {x'}
    (hi : i'.hom = i.hom ≫ (cohomologyRing.map φ).app _)
    (hx : ∀ m, (x' m).left = Spec.map ((cohomologyRing.map φ).app _) ≫ (x m).left) :
    IsEllipticCohomology E B i' x' := by
  have h2 (K : CompHaus.{0}ᵒᵖ) : (i.hom ≫ (cohomologyRing.obj A).map (CompHausLike.ofHom _
      (.const K.unop PUnit.unit)).op) ≫ (cohomologyRing.map φ).app K =
      i'.hom ≫ (cohomologyRing.obj B).map (CompHausLike.ofHom _
      (.const K.unop PUnit.unit)).op := by
    simp [hi]
  let a : cohomologyAlgebra A i.hom ⟶ cohomologyAlgebra B i'.hom :=
    { app K := Under.homMk ((cohomologyRing.map φ).app K) (h2 K)
      naturality K L f := by
        ext1
        exact (cohomologyRing.map φ).naturality f }
  refine ⟨fun k hk => ?_, h.2.1.map φ, fun hη => ?_⟩
  · have := h.1 k hk
    exact (hφ k).2.subsingleton
  · obtain rfl : x' = fun m => (((Over.opEquivOpUnder R).inverse ⋙
        Over.post Scheme.Spec).rightOp.map (a.app (op (.of (ProjectiveSpace m))))).unop ≫ x m :=
      funext fun m => Over.OverMorphism.ext (hx m)
    refine (h.2.2 hη).map a fun m => ?_
    have : IsIso ((Under.forget R).map (a.app (op (.of (ProjectiveSpace m))))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_cohomologyRing_map_projectiveSpace hφ m)
    exact isIso_of_reflects_iso _ (Under.forget R)

end EllipticCohomology

/-- Let the coefficient rings of the values of `F` be the base rings of the curves. Then so are the
homotopy rings. -/
theorem nonempty_homotopyRing_iso {F : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum}
    (i : structurePresheaf ≅ F ⋙ cohomologyRing ⋙ (evaluation _ _).obj (op (.of PUnit))) :
    Nonempty (structurePresheaf ≅ F ⋙ homotopyRing) := by
  refine ⟨i ≪≫ NatIso.ofComponents
    (fun X => homotopyRing.mapIso (FunctionRing.commutativePointIso _)) fun {X Y} f => ?_⟩
  have h : (commutativeFunctionRing.map (F.map f)).app _ ≫
      (FunctionRing.commutativePointIso (F.obj Y)).hom =
        (FunctionRing.commutativePointIso (F.obj X)).hom ≫ F.map f :=
    ringSpectrum_hom_ext fun _ _ => rfl
  exact (homotopyRing.map_comp _ _).symm.trans
    ((congrArg homotopyRing.map h).trans (homotopyRing.map_comp _ _))

section EllipticPresheaf

variable {F F' : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum}
  {i : structurePresheaf ≅ F ⋙ cohomologyRing ⋙ (evaluation _ _).obj (op (.of PUnit))}
  {x : ∀ (X : EtaleSite.{0}) (m : ℕ), Over.mk (Spec.map ((i.app (op X)).hom ≫
    (cohomologyRing.obj (F.obj (op X))).map (CompHausLike.ofHom _
      (.const (ProjectiveSpace m) PUnit.unit)).op)) ⟶ X.obj.E.obj.right}
  (h : IsEllipticPresheaf F i x) {X : EtaleSite.{0}}

include h

/-- The pullback of a curve to an algebra over its base ring has an elliptic cohomology theory in
the presheaf if and only if the algebra is étale. -/
theorem IsEllipticPresheaf.exists_isEllipticCohomology_iff_etale (S : Type) [CommRing S]
    [Algebra X.obj.R S] : (∃ (Y : EtaleSite.{0}) (f : Y ⟶ X)
      (e : (cohomologyRing.obj (F.obj (op Y))).obj (op (.of PUnit)) ≅ .of S),
      i.hom.app (op X) ≫ (cohomologyRing.map (F.map f.op)).app _ ≫ e.hom =
        CommRingCat.ofHom (algebraMap X.obj.R S) ∧
      IsEllipticCohomology (R := Y.obj.R) Y.obj.E (F.obj (op Y)) (i.app (op Y)) (x Y)) ↔
        Algebra.Etale X.obj.R S := by
  rw [← RingHom.etale_algebraMap]
  refine ⟨fun ⟨Y, f, e, h1, _⟩ => ?_, fun h1 => ?_⟩
  · refine (congrArg (fun φ => φ.hom.Etale) h1).mp ?_
    refine (congrArg (fun φ => φ.hom.Etale) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ e.hom) (i.hom.naturality f.op)))).mp ?_
    exact (RingHom.Etale.respectsIso.cancel_right_isIso _ _).2 (X.property.etale Y.property f.hom)
  · obtain ⟨E, f, hf⟩ := X.obj.exists_baseChange (CommRingCat.ofHom (algebraMap X.obj.R S))
    let Y : EtaleSite.{0} := ⟨_, X.property.of_etale f (hf ▸ h1)⟩
    let g : Y ⟶ X := ⟨f⟩
    refine ⟨Y, g, (i.app (op Y)).symm, ?_, h.1 Y⟩
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (i.hom.naturality g.op).symm).trans ?_
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) (i.hom_inv_id_app (op Y))).trans ?_
    exact (Category.comp_id _).trans hf

/-- The pullback of a curve to a polynomial ring has no elliptic cohomology theory in the
presheaf. -/
theorem IsEllipticPresheaf.not_exists_isEllipticCohomology_polynomial [Nontrivial X.obj.R] :
    ¬ ∃ (Y : EtaleSite.{0}) (f : Y ⟶ X) (e : (cohomologyRing.obj (F.obj (op Y))).obj
        (op (.of PUnit)) ≅ .of (Polynomial X.obj.R)),
      i.hom.app (op X) ≫ (cohomologyRing.map (F.map f.op)).app _ ≫ e.hom =
        CommRingCat.ofHom Polynomial.C ∧
      IsEllipticCohomology (R := Y.obj.R) Y.obj.E (F.obj (op Y)) (i.app (op Y)) (x Y) := by
  intro h1
  have := (h.exists_isEllipticCohomology_iff_etale _).1 h1
  have := (KaehlerDifferential.polynomialEquiv X.obj.R).symm.injective.subsingleton
  exact not_subsingleton (Polynomial X.obj.R) this

/-- Lifts of the presheaf of elliptic cohomology theories are invariant under equivalences. -/
theorem IsEllipticPresheaf.of_stableEquivalence (a : F ⟶ F')
    (ha : ∀ X, stableEquivalences (a.app X)) : ∃ i' x', IsEllipticPresheaf F' i' x' := by
  let V := cohomologyRing ⋙ (evaluation _ _).obj (op (.of PUnit))
  have hV (X : EtaleSite.{0}ᵒᵖ) : IsIso ((Functor.whiskerRight a V).app X) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_cohomologyRing_map (ha X) Topology.isEuclideanNeighborhoodRetract_unit)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight a V)
  let i' := i ≪≫ asIso (Functor.whiskerRight a V)
  refine ⟨i', fun X m => Over.homMk
    (Spec.map ((cohomologyRing.map (a.app (op X))).app _) ≫ (x X m).left) ?_,
    fun X => (h.1 X).of_stableEquivalence (ha _) rfl fun _ => rfl, fun X Y f m => ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (x X m))).trans
      ((Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((cohomologyRing.map (a.app (op X))).naturality _)).trans (Category.assoc _ _ _).symm)
  · have h1 : (cohomologyRing.map (a.app (op Y))).app (op (.of (ProjectiveSpace m))) ≫
        (cohomologyRing.map (F'.map f.op)).app _ = (cohomologyRing.map (F.map f.op)).app _ ≫
          (cohomologyRing.map (a.app (op X))).app _ := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
        a.naturality]
    have h2 := (Spec.map_comp _ _).symm.trans ((congrArg Spec.map h1).trans (Spec.map_comp _ _))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (x Y m).left) h2).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h.2 X Y f m)).trans
      (Category.assoc _ _ _).symm)

end EllipticPresheaf

/-- Stable equivalences induce isomorphisms of homotopy rings. -/
theorem isInvertedBy_homotopyRing : stableEquivalences.IsInvertedBy homotopyRing := fun _ _ φ h =>
  (ConcreteCategory.isIso_iff_bijective (homotopyRing.map φ)).2 (h 0)

end TopologicalModularForms

open TopologicalModularForms

namespace IsDerivedStructureSheaf

/-- The constant presheaf with value the sphere is no derived structure sheaf. -/
theorem not_const :
    ¬ IsDerivedStructureSheaf ((Functor.const EtaleSite.{0}ᵒᵖ).obj sphereRing) :=
  fun ⟨⟨_, _, h⟩, _⟩ =>
    (h.1 ⟨_, isEtaleClassified_zeroRing⟩).isEmpty_hom_sphereRing.false (𝟙 sphereRing)

variable {F F' : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum} (h : IsDerivedStructureSheaf F)
  {X Y : EtaleSite.{0}}

include h

/-- Derived structure sheaves are invariant under equivalences. -/
theorem of_stableEquivalence (a : F ⟶ F') (ha : ∀ X, stableEquivalences (a.app X)) :
    IsDerivedStructureSheaf F' := by
  obtain ⟨⟨i, x, h1⟩, h2⟩ := h
  exact ⟨h1.of_stableEquivalence a ha, (isHomotopySheaf_congr a ha).1 h2⟩

/-- The value at a curve over the zero ring is the zero ring spectrum, up to equivalence. -/
theorem nonempty_isTerminal [Subsingleton X.obj.R] :
    Nonempty (IsTerminal (stableEquivalences.Q.obj (F.obj (op X)))) := by
  refine h.2.nonempty_isTerminal ?_
  have h1 : (⊥ : Presieve X) ∈ etalePrecoverage X := fun p =>
    isEmptyElim (α := PrimeSpectrum X.obj.R) p
  exact (Sieve.generate_bot (X := X)) ▸ Precoverage.generate_mem_toGrothendieck h1

/-- The site has a curve over the zero ring, so the zero ring spectrum is a value of the sheaf. -/
theorem exists_isTerminal : ∃ X : EtaleSite.{0}, Subsingleton X.obj.R ∧
    Nonempty (IsTerminal (stableEquivalences.Q.obj (F.obj (op X)))) := by
  let X : EtaleSite.{0} := ⟨_, isEtaleClassified_zeroRing⟩
  have : Subsingleton X.obj.R := inferInstanceAs (Subsingleton PUnit)
  exact ⟨X, this, h.nonempty_isTerminal⟩

/-- Étale descent: for a map of curves `Y → X` that is surjective on the base schemes, the value at
`X` is the homotopy limit of the values on the sieve of the maps that factor through `Y`. -/
theorem isRepresentedBy_of_surjective (f : Y ⟶ X)
    (hf : Function.Surjective (Spec.map f.hom.ring)) :
    let S := Sieve.generate (Presieve.singleton f)
    (homotopyCones stableEquivalences (S.arrows.diagram.op ⋙ F)).IsRepresentedBy
      (classOfCone stableEquivalences (F.mapCone S.arrows.cocone.op)) :=
  h.2 X _ (generate_mem_etaleTopology X _ fun p => ⟨Y, f, .mk, hf p⟩)

/-- Maps of curves that induce the same map of elliptic cohomology theories agree on the formal
groups of the curves. -/
theorem comp_map_eq {f f' : X ⟶ Y} (hf : F.map f.op = F.map f'.op)
    {S : Under X.obj.R} {y : Over.mk (Spec.map S.hom) ⟶ X.obj.E.obj.right}
    (hy : y ∈ X.obj.E.formalPoints (.mk (Spec.map S.hom))) :
    y.left ≫ f.hom.map = y.left ≫ f'.hom.map := by
  obtain ⟨⟨i, x, h⟩, -⟩ := h
  let := X.obj.E.grpObj
  rw [← formalCompletion_eq_formalPoints] at hy
  have hX : IsFormalGroup _ _ _ := (h.1 X).2.2 X.obj.E.property.2.2.2.choose_spec
  obtain ⟨m, θ, rfl⟩ := (hX.2.1 S y).1 hy
  have h1 (g : X ⟶ Y) : (Spec.map θ.right ≫ (x X m).left) ≫ g.hom.map =
      Spec.map θ.right ≫ Spec.map ((cohomologyRing.map (F.map g.op)).app _) ≫ (x Y m).left :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h.2 X Y g m).symm)
  exact (h1 f).trans ((hf ▸ rfl : _ = _).trans (h1 f').symm)

open scoped MonObj in
/-- The automorphism `-1` of a curve acts trivially on its elliptic cohomology theory only if the
formal group of the curve has exponent two. -/
theorem exists_neg : let := X.obj.E.grpObj
    ∃ f : X ⟶ X, f.hom.map = ι[X.obj.E.obj.right].left ∧ (F.map f.op = 𝟙 _ →
      ∀ S : Under X.obj.R, ∀ y ∈ X.obj.E.formalPoints (.mk (Spec.map S.hom)), y * y = 1) := by
  let := X.obj.E.grpObj
  have h0 : η[X.obj.E.obj.right] = X.obj.E.obj.hom := X.obj.E.property.2.2.2.choose_spec
  have : IsIso ι[X.obj.E.obj.right].left := (Over.forget _).map_isIso _
  let f : X ⟶ X := ⟨𝟙 _, ι[X.obj.E.obj.right].left, by
    rw [Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨(Over.w _).trans (Category.comp_id _).symm⟩, by
    rw [Spec.map_id, ← h0]
    exact (congrArg (fun g : _ ⟶ X.obj.E.obj.right => g.left) GrpObj.one_inv).trans
      (Category.id_comp _).symm⟩
  refine ⟨f, rfl, fun hf S y hy => ?_⟩
  have h1 := h.comp_map_eq (f := f) (f' := 𝟙 X) (hf.trans (F.map_id _).symm) hy
  have h2 : y⁻¹ = y := Over.OverMorphism.ext ((congrArg (fun g : _ ⟶ X.obj.E.obj.right => g.left)
    (Hom.inv_def y)).trans (h1.trans (Category.comp_id _)))
  exact (congrArg (· * y) h2).symm.trans (inv_mul_cancel y)

end IsDerivedStructureSheaf

namespace IsTopologicalModularForms

variable {A : CommutativeRingSpectrum} (h : IsTopologicalModularForms A)

include h

/-- A ring spectrum is `TMF` if and only if it is equivalent to `TMF`: the spectrum is unique up to
equivalence, and every equivalent one will do. -/
theorem iff_nonempty_iso {B : CommutativeRingSpectrum} : IsTopologicalModularForms B ↔
    Nonempty (stableEquivalences.Q.obj A ≅ stableEquivalences.Q.obj B) := by
  obtain ⟨O, hO, h1, h2⟩ := h
  refine ⟨fun ⟨O', hO', h1', h2'⟩ => ?_, fun ⟨e⟩ => ⟨O, hO, h1, h2.of_iso e⟩⟩
  obtain ⟨e⟩ := h1' _ hO
  exact (h2.congr e).nonempty_iso h2'

/-- The ring spectrum of global sections of every derived structure sheaf is `TMF`. -/
theorem of_isHomotopyLimit {F : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum}
    (hF : IsDerivedStructureSheaf F) {B : CommutativeRingSpectrum}
    (hB : IsHomotopyLimit stableEquivalences F B) : IsTopologicalModularForms B := by
  obtain ⟨O, hO, h1, h2⟩ := id h
  obtain ⟨e⟩ := h1 F hF
  exact h.iff_nonempty_iso.2 (h2.nonempty_iso (hB.congr e))

/-- Up to homotopy, `TMF` has compatible maps to the elliptic cohomology theories of all curves, and
every ring spectrum with compatible maps to them has a map to `TMF`. -/
theorem exists_proj {F : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum}
    (hF : IsDerivedStructureSheaf F) :
    ∃ p : ∀ X, stableEquivalences.Q.obj A ⟶ stableEquivalences.Q.obj (F.obj X),
      (∀ X Y (f : X ⟶ Y), p X ≫ stableEquivalences.Q.map (F.map f) = p Y) ∧
      ∀ c : Cone F, ∃ g : stableEquivalences.Q.obj c.pt ⟶ stableEquivalences.Q.obj A,
        ∀ X, g ≫ p X = stableEquivalences.Q.map (c.π.app X) := by
  obtain ⟨O, hO, h1, h2⟩ := h
  obtain ⟨e⟩ := h1 F hF
  exact (h2.congr e.symm).exists_proj

/-- The elements of `π₀TMF` give modular functions: compatible elements of the base rings of all
curves of the site. -/
theorem exists_ringHom : ∃ φ : ∀ X : EtaleSite.{0}, homotopyRing.obj A ⟶ X.obj.R,
    ∀ (X Y : EtaleSite.{0}) (f : X ⟶ Y), φ Y ≫ f.hom.ring = φ X := by
  obtain ⟨F, ⟨⟨i, -, -⟩, -⟩, -, h2⟩ := h
  obtain ⟨j⟩ := nonempty_homotopyRing_iso i
  obtain ⟨φ, hφ⟩ := h2.exists_hom isInvertedBy_homotopyRing
  refine ⟨fun X => φ (op X) ≫ j.inv.app (op X), fun X Y f => ?_⟩
  have h1 : j.inv.app (op Y) ≫ f.hom.ring =
      homotopyRing.map (F.map f.op) ≫ j.inv.app (op X) := (j.inv.naturality f.op).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hφ _ _ f.op))))

/-- The elements of `π_k TMF` give compatible elements of the homotopy groups `π_k` of the elliptic
cohomology theories of all curves of the site. -/
theorem exists_monoidHom {F : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum}
    (hF : IsDerivedStructureSheaf F) (k : ℤ) :
    ∃ φ : ∀ X, (underlyingSpectrum.obj A).homotopyGroup k →*
      (underlyingSpectrum.obj (F.obj X)).homotopyGroup k, ∀ X Y (f : X ⟶ Y) z,
        (underlyingSpectrum.map (F.map f)).homotopyGroupMap k (φ X z) = φ Y z := by
  let P : CommutativeRingSpectrum ⥤ GrpCat.{0} :=
    { obj A := .of ((underlyingSpectrum.obj A).homotopyGroup k)
      map φ := GrpCat.ofHom ((underlyingSpectrum.map φ).homotopyGroupMap k)
      map_id A := GrpCat.ext fun z => homotopyGroupMap_id k z
      map_comp φ ψ := GrpCat.ext fun z =>
        (homotopyGroupMap_comp (underlyingSpectrum.map φ) (underlyingSpectrum.map ψ) k z).symm }
  have hP : stableEquivalences.IsInvertedBy P := fun _ _ φ hφ =>
    (ConcreteCategory.isIso_iff_bijective (P.map φ)).2 (hφ k)
  obtain ⟨O, hO, h1, h2⟩ := h
  obtain ⟨e⟩ := h1 F hF
  obtain ⟨φ, hφ⟩ := (h2.congr e.symm).exists_hom hP
  exact ⟨fun X => (φ X).hom, fun X Y f z => ConcreteCategory.congr_hom (hφ X Y f) z⟩

/-- The ring `π₀TMF` has characteristic zero: it maps to the base ring of the elliptic curve
`y² + 3bxy + y = x³` over `ℤ[b][1 / 3(b³ - 1)]`, which belongs to the étale site. -/
theorem charZero_homotopyRing : CharZero (homotopyRing.obj A) := by
  let X : EtaleSite.{0} := ⟨_, WeierstrassScheme.Deuring.isEtaleClassified_family⟩
  have : CharZero X.obj.R := inferInstanceAs (CharZero WeierstrassScheme.Deuring.ParameterRing)
  exact (h.exists_ringHom.choose X).hom.charZero

omit h in
/-- Non-example: the zero ring spectrum, that of maps from the empty space, is not `TMF`. -/
theorem not_empty (A : CommutativeRingSpectrum) :
    ¬ IsTopologicalModularForms ((commutativeFunctionRing.obj A).obj (op (.of PEmpty))) :=
  fun h => by
    have := h.charZero_homotopyRing
    have := FunctionRing.subsingleton_cohomologyRing_empty A
    exact not_subsingleton (homotopyRing.obj
      ((commutativeFunctionRing.obj A).obj (op (.of PEmpty)))) this

end IsTopologicalModularForms

namespace TopologicalModularForms

variable (M : TopologicalModularForms)

/-- The ring spectra `TMF` are all ring spectra with this property. -/
theorem range_globalSections : Set.range globalSections = {A | IsTopologicalModularForms A} :=
  Set.ext fun A => ⟨fun ⟨M, hM⟩ => hM ▸ M.isTopologicalModularForms, fun h => ⟨⟨A, h⟩, rfl⟩⟩

/-- The ring spectrum `TMF` is unique up to equivalence. -/
theorem nonempty_iso (M' : TopologicalModularForms) :
    Nonempty (stableEquivalences.Q.obj M.globalSections ≅
      stableEquivalences.Q.obj M'.globalSections) :=
  M.isTopologicalModularForms.iff_nonempty_iso.1 M'.isTopologicalModularForms

/-- The ring `π₀TMF` has characteristic zero. -/
theorem charZero_homotopyRing : CharZero (homotopyRing.obj M.globalSections) :=
  M.isTopologicalModularForms.charZero_homotopyRing

end TopologicalModularForms

end FurtherTheory
