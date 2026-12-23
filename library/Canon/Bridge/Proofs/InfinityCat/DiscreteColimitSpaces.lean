import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.DiscreteMapSpaces
import Canon.Bridge.Proofs.InfinityCat.Presheaves.TotalSpaceColimit
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.NervePrism

/-!
# Colimits of discrete spaces

A cocone of sets is a colimit cocone of discrete spaces in the infinity-category of spaces as soon
as the nerve of the category of elements of the diagram maps by a weak equivalence to the discrete
simplicial set of the vertex (Lurie, *Higher topos theory*, Corollary 3.3.4.6).

## Main results

* `InfinityCat.elementsApex`: the map from the nerve of the category of elements.
* `InfinityCat.isColimitCocone_discrete`.
* `InfinityCat.isWeakEquivalence_elementsApex`: the hypothesis holds when every point of the
  vertex comes from an element that maps uniquely to all others with the same image.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
  DerivedGeometry

noncomputable section

namespace InfinityCat

open DiscreteMapSpaces

variable {J : Type (u + 1)} [Category.{u} J] {F : J ⥤ Type u} (c : Cocone F)

/-- An element goes to its image in the vertex of the cocone. -/
def elementImage (e : (F ⋙ uliftFunctor.{u + 1}).Elements) : c.pt :=
  c.ι.app e.1 e.2.down

theorem elementImage_eq {e e' : (F ⋙ uliftFunctor.{u + 1}).Elements} (g : e ⟶ e') :
    elementImage c e = elementImage c e' := by
  have h : F.map g.1 e.2.down = e'.2.down := congrArg ULift.down g.2
  exact (ConcreteCategory.congr_hom (c.w g.1) e.2.down).symm.trans (congrArg (c.ι.app e'.1) h)

/-- The nerve of the category of elements of a diagram of sets maps to the vertex of a cocone. -/
def elementsApex : nerve (F ⋙ uliftFunctor.{u + 1}).Elements ⟶
    HigherCat.discrete.obj (ULift.{u + 1} c.pt) :=
  HigherCat.discreteHomEquiv.symm (π₀.lift (fun x => ULift.up (elementImage c (x.obj 0)))
    fun x y e => congrArg ULift.up (by
      obtain ⟨a, b, g, he⟩ := ComposableArrows.mk₁_surjective e.edge
      rw [← show _ = x from (congrArg ((nerve _).δ 1) he).symm.trans e.src_eq,
        ← show _ = y from (congrArg ((nerve _).δ 0) he).symm.trans e.tgt_eq]
      exact elementImage_eq c g))

theorem elementsApex_app (x : (nerve (F ⋙ uliftFunctor.{u + 1}).Elements) _⦋0⦌) :
    (elementsApex c).app _ x = ULift.up (elementImage c (x.obj 0)) :=
  HigherCat.discreteHomEquiv_symm_app _ x

/-- The elements, as maps out of the point. -/
def pointTransformation : (Functor.const (F ⋙ uliftFunctor.{u + 1}).Elements).obj
      (kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩ : Kan.{u}) ⟶
    CategoryOfElements.π (F ⋙ uliftFunctor.{u + 1}) ⋙ F ⋙ discreteKanComplex where
  app e := pointMap _ e.2.down
  naturality e e' g := by
    refine (Category.id_comp _).trans ?_
    ext m z
    exact (congrArg ULift.down g.2).symm

/-- The arrow of a natural transformation at a vertex is its component. -/
theorem edgeAt_nerveHomotopy {E : Type (u + 1)} [Category.{u} E] {G G' : E ⥤ Kan.{u}}
    (β : G ⟶ G') (x : (nerve E) _⦋0⦌) :
    edgeAt ((nerveHomotopy β ≫ CoherentNerve.ofNerve Kan.{u}) ≫ componentsMap) x =
      ComposableArrows.mk₁ (componentsFunctor.map (β.app (x.obj 0))) := by
  refine (componentsMap_app_ofNerve _).trans (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine congrArg componentsFunctor.map ?_
  change β.app (x.obj 0) ≫ G'.map _ = β.app (x.obj 0)
  exact (congrArg (β.app (x.obj 0) ≫ ·)
    ((congrArg G'.map (x.map_id 0)).trans (G'.map_id _))).trans (Category.comp_id _)

/-- **Colimits of discrete spaces.** -/
theorem isColimitCocone_discrete (h : HigherCat.IsWeakEquivalence (elementsApex c)) :
    IsColimitCocone (nerveCocone (discreteKanComplex.mapCocone c) ≫
      CoherentNerve.ofNerve Kan.{u}) (discreteVertex c.pt) := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have hv : ∀ P : Kan.{u}, (CoherentNerve.ofNerve Kan.{u}).app (op ⦋0⦌) (nerveEquiv.symm P) =
      CoherentNerve.vertexOf P := fun P => KanNerveConstColimit.eq_vertexOf _
  let F' := F ⋙ uliftFunctor.{u + 1}
  let p : nerve F'.Elements ⟶ nerve J := nerveMap (CategoryOfElements.π F')
  let D := discreteKanComplex.mapCocone c
  let C := nerveCocone D ≫ CoherentNerve.ofNerve Kan.{u}
  let α := pointTransformation (F := F)
  let a := nerveHomotopy α ≫ CoherentNerve.ofNerve Kan.{u}
  let β := α ≫ Functor.whiskerLeft (CategoryOfElements.π F') D.ι
  let b := nerveHomotopy (Functor.whiskerLeft (CategoryOfElements.π F') D.ι) ≫
    CoherentNerve.ofNerve Kan.{u}
  have hC₁ : ι₁ ≫ C = SSet.const (discreteVertex c.pt) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ι₁_nerveCocone D)).trans ?_)
    exact (const_comp _ _).trans (congrArg SSet.const (hv _))
  have ha₀ : ι₀ ≫ a = SSet.const kanComplexNerve.point := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((ι₀_nerveHomotopy α).trans (nerveMap_const _))).trans ?_)
    exact (const_comp _ _).trans (congrArg SSet.const
      ((hv _).trans (KanNerveConstColimit.eq_vertexOf _).symm))
  have ha₁ : ι₁ ≫ a = p ≫ ι₀ ≫ C := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ι₁_nerveHomotopy α)).trans ?_)
    refine Eq.trans ?_ (congrArg (p ≫ ·) (ι₀_nerveCocone_assoc D _)).symm
    rfl
  have hpC : p ▷ Δ[1] ≫ C = b := by
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (whiskerRight_nerveMap_comp_nerveHomotopy _ D.ι)
  -- the composite family and its map to the mapping space
  have hβ₀ : ι₀ ≫ nerveHomotopy β ≫ CoherentNerve.ofNerve Kan.{u} =
      SSet.const kanComplexNerve.point := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((ι₀_nerveHomotopy β).trans (ι₀_nerveHomotopy α).symm)).trans
        ((Category.assoc _ _ _).trans ha₀))
  have hβ₁ : ι₁ ≫ nerveHomotopy β ≫ CoherentNerve.ofNerve Kan.{u} =
      SSet.const (discreteVertex c.pt) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((ι₁_nerveHomotopy β).trans (nerveMap_const D.pt))).trans ?_)
    exact (const_comp _ _).trans (congrArg SSet.const (hv _))
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq _ hβ₀ hβ₁
  obtain ⟨R, hR, hRv⟩ := exists_toDiscrete c.pt
  have hθR : θ ≫ R = elementsApex c := by
    refine HigherCat.discrete_hom_ext fun x => ?_
    refine (hRv θ x (elementImage c (x.obj 0)) ?_).trans (elementsApex_app c x).symm
    rw [hθ]
    refine (edgeAt_nerveHomotopy β x).trans (congrArg (fun f => ComposableArrows.mk₁
      (componentsFunctor.map f)) ?_)
    ext m z
    rfl
  refine isColimitCocone_iff_isColimitCylinder.2 (isColimitCylinder_of_totalSpace
    (leftFibrations_nerveMap_π F') hC₁ ha₀ ha₁ ?_ θ (hR.of_comp_right (hθR ▸ h)) ?_)
  · intro v
    obtain ⟨j, rfl⟩ : ∃ j, v = nerveEquiv.symm j := ⟨_, (nerveEquiv.symm_apply_apply v).symm⟩
    have hj : (ι₀ ≫ C).app (op ⦋0⦌) (nerveEquiv.symm j : (nerve J) _⦋0⦌) =
        discreteVertex (F.obj j) :=
      (congrArg (fun φ : nerve J ⟶ SimplicialNerve Kan.{u} =>
          φ.app (op ⦋0⦌) (nerveEquiv.symm j : (nerve J) _⦋0⦌))
        (ι₀_nerveCocone_assoc D (CoherentNerve.ofNerve Kan.{u}))).trans
        ((congrArg ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋0⦌))
          (show (nerveMap (F ⋙ discreteKanComplex)).app (op ⦋0⦌)
              (nerveEquiv.symm j : (nerve J) _⦋0⦌) =
              nerveEquiv.symm (discreteKanComplex.obj (F.obj j))
            from ComposableArrows.ext₀ rfl)).trans (hv (discreteKanComplex.obj (F.obj j))))
    rw [hj]
    let i := (fibre p (nerveEquiv.symm j)).ι
    obtain ⟨θj, hθj⟩ := MapSpace.exists_family_eq (a := kanComplexNerve.point)
      (b := discreteVertex (F.obj j)) (i ▷ Δ[1] ≫ a)
      (by rw [ι₀_comp_assoc, ha₀, comp_const])
      (by
        rw [ι₁_comp_assoc, ha₁, reassoc_of% fibre_ι_comp p (nerveEquiv.symm j)]
        exact (const_comp _ _).trans (congrArg SSet.const hj))
    obtain ⟨R', hR', hRv'⟩ := exists_toDiscrete (F.obj j)
    refine ⟨θj, hθj, hR'.of_comp_right ?_⟩
    let el := fibreElementsEquiv F' j
    let g : (fibre p (nerveEquiv.symm j) : SSet.{u + 1}) ⟶
        HigherCat.discrete.obj (ULift.{u + 1} (F.obj j)) :=
      { app := fun d => ↾(el d)
        naturality := fun d d' φ => by
          ext z
          obtain ⟨t, rfl⟩ := (el d).symm.surjective z
          exact (congrArg (el d') (map_fibreElementsEquiv_symm F' j φ t)).trans
            (((el d').apply_symm_apply t).trans ((el d).apply_symm_apply t).symm) }
    have : IsIso g := by
      have : ∀ d, IsIso (g.app d) := fun d => (isIso_iff_bijective _).2 (el d).bijective
      exact NatIso.isIso_of_isIso_app g
    refine (?_ : θj ≫ R' = g) ▸ HigherCat.isWeakEquivalence_of_isIso g
    refine HigherCat.discrete_hom_ext fun z => ?_
    obtain ⟨t, rfl⟩ := (el (op ⦋0⦌)).symm.surjective z
    refine (hRv' θj _ t.down ?_).trans (((el (op ⦋0⦌)).apply_symm_apply t).symm)
    rw [hθj]
    refine (edgeAt_whiskerRight i (a ≫ componentsMap) _).trans ?_
    refine (congrArg (edgeAt (a ≫ componentsMap)) (show i.app (op ⦋0⦌) ((el (op ⦋0⦌)).symm t) =
      nerveEquiv.symm (F'.elementsMk j t) from fibreElementsEquiv_symm_zero_val F' j t)).trans ?_
    exact edgeAt_nerveHomotopy α _
  · refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨nervePrism α (Functor.whiskerLeft (CategoryOfElements.π F') D.ι) ≫
        CoherentNerve.ofNerve Kan.{u}, ?_, ?_, ?_⟩
    · rw [← Category.assoc, δ_two_nervePrism]
    · rw [← Category.assoc, δ_zero_nervePrism]; exact hpC.symm
    · rw [← Category.assoc, δ_one_nervePrism]; exact hθ.symm

/-- The criterion for a cocone in a category carried to discrete spaces by a functor to sets. -/
theorem isColimitCocone_nerveMap_discrete {B : Type (u + 1)} [Category.{u} B] {H : J ⥤ B}
    (d : Cocone H) (G : B ⥤ Type u)
    (h : HigherCat.IsWeakEquivalence (elementsApex (G.mapCocone d))) :
    IsColimitCocone (nerveCocone d ≫ nerveMap (G ⋙ discreteKanComplex) ≫
        CoherentNerve.ofNerve Kan.{u})
      ((nerveMap (G ⋙ discreteKanComplex) ≫ CoherentNerve.ofNerve Kan.{u}).app _
        (nerveEquiv.symm d.pt)) := by
  have e : nerveCocone d ≫ nerveMap (G ⋙ discreteKanComplex) =
      nerveCocone (discreteKanComplex.mapCocone (G.mapCocone d)) :=
    (congrArg (nerveCocone d ≫ ·) (HigherCat.nerveMap_comp G discreteKanComplex)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (nerveCocone_comp_nerveMap d G)).trans
        (nerveCocone_comp_nerveMap (G.mapCocone d) discreteKanComplex)))
  refine (iff_of_eq (congrArg₂ IsColimitCocone ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) e)) ?_)).2 (isColimitCocone_discrete (G.mapCocone d) h)
  exact (congrArg ((CoherentNerve.ofNerve Kan.{u}).app (op ⦋0⦌))
    (show (nerveMap (G ⋙ discreteKanComplex)).app (op ⦋0⦌) (nerveEquiv.symm d.pt) =
        nerveEquiv.symm (discreteKanComplex.obj (G.obj d.pt)) from
      ComposableArrows.ext₀ rfl)).trans (KanNerveConstColimit.eq_vertexOf _)

/-- If every point of the vertex is the image of an element that maps uniquely to every element
with the same image, the nerve of the category of elements is weakly equivalent to the vertex. -/
theorem isWeakEquivalence_elementsApex (h : ∀ t : c.pt, ∃ e, elementImage c e = t ∧
    ∀ e', elementImage c e' = t → Nonempty (Unique (e ⟶ e'))) :
    HigherCat.IsWeakEquivalence (elementsApex c) := by
  let E := (F ⋙ uliftFunctor.{u + 1}).Elements
  choose rep hrep huniq using h
  let s : HigherCat.discrete.obj (ULift.{u + 1} c.pt) ⟶ nerve E :=
    { app := fun d => ↾fun t => (nerve E).map (d.unop.const ⦋0⦌ 0).op (nerveEquiv.symm (rep t.down))
      naturality := fun d d' φ => by
        ext t
        refine Eq.trans ?_ (ConcreteCategory.congr_hom ((nerve E).map_comp
          (d.unop.const ⦋0⦌ 0).op φ) (nerveEquiv.symm (rep t.down)))
        exact congrArg (fun ψ => (nerve E).map ψ
            (show (nerve E).obj (op ⦋0⦌) from nerveEquiv.symm (rep t.down)))
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
  have hsub : ∀ {a b : E} (t : c.pt), a = rep t → elementImage c b = t →
      Subsingleton (a ⟶ b) := by
    rintro a b t rfl hb
    let := (huniq t b hb).some
    infer_instance
  let Q : E ⥤ E :=
    { obj := fun e => rep (elementImage c e)
      map := fun g => eqToHom (congrArg rep (elementImage_eq c g))
      map_id := fun _ => rfl
      map_comp := fun f g => (eqToHom_trans _ _).symm }
  let ν : Q ⟶ 𝟭 E :=
    { app := fun e => (huniq _ e rfl).some.default
      naturality := fun e e' g => by
        have := hsub (elementImage c e) (a := Q.obj e) (b := e') rfl (elementImage_eq c g).symm
        exact Subsingleton.elim (α := Q.obj e ⟶ e') _ _ }
  have hQ : elementsApex c ≫ s = nerveMap Q := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : ∀ i : Fin (d.unop.len + 1),
        elementImage c (x.obj i) = elementImage c (x.obj 0) := fun i =>
      (elementImage_eq c (x.map (homOfLE (Fin.zero_le i)))).symm
    have h₀ : ((elementsApex c).app d x).down = elementImage c (x.obj 0) :=
      congrArg ULift.down ((HigherCat.discrete_app_map (elementsApex c)
        (SimplexCategory.const ⦋0⦌ d.unop 0).op x).symm.trans (elementsApex_app c _))
    refine CategoryTheory.Functor.ext (fun i => congrArg rep (h₀.trans (hx i).symm)) fun i j g => ?_
    let y := (elementsApex c ≫ s).app d x
    exact @Subsingleton.elim (y.obj i ⟶ y.obj j) (hsub _ rfl (hrep _)) _ _
  refine HigherCat.isWeakEquivalence_of_homotopyInverse (elementsApex c) s ?_ ?_
  · rw [hQ, ← HigherCat.nerveMap_id]
    exact HigherCat.homotopyClass_nerveMap_eq ν
  · refine congrArg HigherCat.HomotopyClass.mk (HigherCat.discrete_hom_ext fun t => ?_)
    refine (elementsApex_app c _).trans (ULift.ext _ _ ?_)
    exact hrep t.down

end InfinityCat

end
