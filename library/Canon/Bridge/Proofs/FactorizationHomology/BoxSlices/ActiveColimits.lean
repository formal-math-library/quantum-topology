/-
Colimits of diagrams on disjoint boxes inside the members of a family, kept by all pushes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Cocones
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Sifted
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Transformations
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.SiftedShapes

/-!
# Colimits on the disjoint boxes inside the members of a family

The choices of disjoint boxes of a set `L` inside the members of a family of opens of `ℝⁿ` form a
product over the members. If a partial section on families of boxes inverts the forgetting of boxes,
the coordinate of its diagram at one member is that of the boxes inside this member alone. If it
also inverts the renumberings that keep flats, its diagram factors through a cofinal map to a small
sifted simplicial set. So the diagram has a colimit that all maps of finite pointed sets keep.

## Main definitions

* `FactorizationHomology.activeParts`
* `FactorizationHomology.InvertsBoxes`

## Main results

* `FactorizationHomology.exists_isColimitCylinder_activeDiagram`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace Limits
open InfinityCat InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)}

/-- A morphism of families of boxes selects some of the boxes if each box of the target is the
image of one box, equal to it. -/
def BoxTuple.IsSelection : MorphismProperty (BoxTuple n) := fun U V f ↦
  (∀ b, ∃! a, f.1 a = some b) ∧ ∀ a b, f.1 a = some b → U.box a = V.box b

namespace ActiveBoxes

variable {x : OpenFam (ULift.{u} (Fin n → ℝ))}

/-- The part of a choice at one member, as a functor. -/
def component (b : Fin x.card) : ActiveBoxes L x ⥤ BoxesIn (boxesInside L (boundSet (x.mem b))) :=
  Monotone.functor (f := fun s ↦ s b) fun _ _ h ↦ le_def.1 h b

/-- The place in one member of a box of a choice. -/
def placeIn (s : ActiveBoxes L x) (b : Fin x.card) (z : Σ b : Fin x.card, Fin (cards s b)) :
    Option (Fin (cards s b)) :=
  if h : z.1 = b then some (Fin.cast (congrArg (cards s) h) z.2) else none

/-- A box in a member has its place there. -/
theorem placeIn_self (s : ActiveBoxes L x) (b : Fin x.card) (c : Fin (cards s b)) :
    placeIn s b ⟨b, c⟩ = some c :=
  dif_pos rfl

/-- A box with a place in a member lies in it. -/
theorem eq_of_placeIn_eq_some {s : ActiveBoxes L x} {b : Fin x.card}
    {z : Σ b : Fin x.card, Fin (cards s b)} {c : Fin (cards s b)} (h : placeIn s b z = some c) :
    z = ⟨b, c⟩ := by
  obtain ⟨b', c'⟩ := z
  by_cases e : b' = b
  · subst e
    rw [placeIn_self] at h
    exact congrArg (Sigma.mk b') (Option.some_injective _ h)
  · exact absurd ((dif_neg e).symm.trans h) (Option.some_ne_none c).symm

/-- Forgetting the boxes outside one member. -/
def select (s : ActiveBoxes L x) (b : Fin x.card) : tuple s ⟶ (s b).tuple :=
  ⟨fun a ↦ placeIn s b ((place s).symm a), fun a c h ↦ by
      have e := ((place s).apply_symm_apply a).symm.trans
        (congrArg (place s) (eq_of_placeIn_eq_some (s := s) h))
      exact e ▸ (box_place s ⟨b, c⟩).le,
    fun a a' c h h' hne ↦ absurd ((place s).symm.injective
      ((eq_of_placeIn_eq_some (s := s) h).trans (eq_of_placeIn_eq_some (s := s) h').symm)) hne⟩

/-- Forgetting the boxes outside one member selects. -/
theorem isSelection_select (s : ActiveBoxes L x) (b : Fin x.card) :
    BoxTuple.IsSelection (select s b) := by
  refine ⟨fun c ↦ ⟨place s ⟨b, c⟩, ?_, fun a h ↦ ?_⟩, fun a c h ↦ ?_⟩
  · exact (congrArg (placeIn s b) ((place s).symm_apply_apply ⟨b, c⟩)).trans (placeIn_self s b c)
  · exact ((place s).apply_symm_apply a).symm.trans
      (congrArg (place s) (eq_of_placeIn_eq_some (s := s) h))
  · exact (congrArg (tuple s).box (((place s).apply_symm_apply a).symm.trans
      (congrArg (place s) (eq_of_placeIn_eq_some (s := s) h)))).trans (box_place s ⟨b, c⟩)

/-- Forgetting the boxes outside one member is natural in the choice. -/
def selectHom (b : Fin x.card) :
    toComma L x ⋙ CostructuredArrow.proj _ _ ⋙ (BoxTuple.allIn L).ι ⟶
      component b ⋙ BoxesIn.toBoxTuple (boxesInside L (boundSet (x.mem b))) where
  app s := select s b
  naturality s t f := BoxTuple.hom_ext (funext fun a ↦ by
    obtain ⟨⟨b', c⟩, rfl⟩ := (place s).surjective a
    refine ((congrArg (fun i ↦ placeIn t b ((place t).symm i))
      (indexMap_place (leOfHom f) ⟨b', c⟩)).trans
        (congrArg (placeIn t b) ((place t).symm_apply_apply _))).trans ?_
    refine Eq.trans ?_ (congrArg (fun o : Option (Fin (cards s b)) ↦
      o.bind fun i ↦ some (BoxesIn.index (leOfHom ((component b).map f)) i))
      (congrArg (placeIn s b) ((place s).symm_apply_apply ⟨b', c⟩)).symm)
    by_cases e : b' = b
    · subst e
      exact (placeIn_self t b' _).trans (congrArg (fun o : Option (Fin (cards s b')) ↦
        o.bind fun i ↦ some (BoxesIn.index (leOfHom ((component b').map f)) i))
        (placeIn_self s b' c)).symm
    · exact (dif_neg e).trans (congrArg (fun o : Option (Fin (cards s b)) ↦
        o.bind fun i ↦ some (BoxesIn.index (leOfHom ((component b).map f)) i))
        (dif_neg e : placeIn s b ⟨b', c⟩ = none)).symm)

end ActiveBoxes

variable {x : OpenFam (ULift.{u + 1} (Fin n → ℝ))}

variable (L) in
/-- The shapes of the parts of the choices at the members. -/
abbrev boxesInShapes (x : OpenFam (ULift.{u + 1} (Fin n → ℝ))) (b : Fin x.card) : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, 0}.obj (nerve (BoxesIn (boxesInside L (boundSet (x.mem b)))))

variable (L x) in
/-- The parts of the choices at all members. -/
def activeParts : SSet.uliftFunctor.{u + 1, 0}.obj (nerve (ActiveBoxes L x)) ⟶
    ∏ᶜ boxesInShapes L x :=
  Pi.lift fun b ↦ SSet.uliftFunctor.{u + 1, 0}.map (nerveMap (ActiveBoxes.component b))

/-- The part of the choices at one member. -/
theorem activeParts_π (b : Fin x.card) : activeParts L x ≫ Pi.π _ b =
    SSet.uliftFunctor.{u + 1, 0}.map (nerveMap (ActiveBoxes.component b)) :=
  Pi.lift_π _ _

/-- The choices are the product of their parts at the members. -/
instance : IsIso (activeParts L x) := by
  have ext {m} {y z : (∏ᶜ boxesInShapes L x).obj m}
      (h : ∀ b, (Pi.π (boxesInShapes L x) b).app m y = (Pi.π (boxesInShapes L x) b).app m z) :
      y = z :=
    Concrete.isLimit_ext _ (isLimitOfPreserves ((evaluation _ _).obj m)
      (productIsProduct (boxesInShapes L x))) y z fun ⟨b⟩ ↦ h b
  have hπ {m} (b) (y) : (Pi.π (boxesInShapes L x) b).app m ((activeParts L x).app m y) =
      ⟨y.down ⋙ ActiveBoxes.component b⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (activeParts_π b) m) y
  have (m : SimplexCategoryᵒᵖ) : IsIso ((activeParts L x).app m) := by
    refine (isIso_iff_bijective _).2 ⟨fun y z h ↦ ?_, fun z ↦ ?_⟩
    · exact ULift.ext _ _ (functor_ext_of_obj_thin fun i ↦ funext fun b ↦ Functor.congr_obj
        (congrArg ULift.down ((hπ b y).symm.trans ((congrArg _ h).trans (hπ b z)))) i)
    · let c (b) := ((Pi.π (boxesInShapes L x) b).app m z).down
      exact ⟨⟨Monotone.functor (f := fun i b ↦ (c b).obj i) fun _ _ h ↦
        ActiveBoxes.le_def.2 fun b ↦ leOfHom ((c b).map (homOfLE h))⟩,
        ext fun b ↦ (hπ b _).trans (ULift.ext _ _ (functor_ext_of_obj_thin fun _ ↦ rfl))⟩
  exact NatIso.isIso_of_isIso_app _

section Diagram

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  (Φ : PartialSection (nerveProj (openFamIndex (ULift.{u + 1} (Fin n → ℝ))))
    (FinPtd.ofSegal.{u + 1} ⋙ straighten q) fun {m} σ ↦
      σ ∈ ((nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}).fullSubcomplex_o
        (IsBoxVertex L)).obj m)

/-- A partial section on families of boxes inverts a class of morphisms of families of boxes if its
value at each of them is invertible. -/
def InvertsBoxes (W : MorphismProperty (BoxTuple n)) : Prop :=
  ∀ ⦃U V : (BoxTuple.allIn L).FullSubcategory⦄ (f : U ⟶ V), W f.hom →
    ∀ (c : SegalGamma) (k : (openFamIndex _).obj ((BoxTuple.toOpens.{u + 1} L).obj V) ⟶ c),
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
      (mk (nerveProj (openFamIndex (ULift.{u + 1} (Fin n → ℝ)))) (m := op ⦋1⦌)
        (ComposableArrows.mk₁ ((BoxTuple.toOpens.{u + 1} L).map f)) k)
      (mk₁_mem_part _ (isBoxVertex_toOpens U) (isBoxVertex_toOpens V))))

variable (x) in
/-- The diagram of a partial section on the disjoint boxes inside the members of a family. -/
def activeDiagram :
    SSet.uliftFunctor.{u + 1, 0}.obj (nerve (ActiveBoxes L x)) ⟶
      (FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj ((openFamIndex _).obj x) :=
  partialDiagram (openFamIndex _) Φ
    (ActiveBoxes.toComma L x ⋙ CostructuredArrow.proj _ _ ⋙ BoxTuple.toOpens L)
    (Functor.whiskerLeft (ActiveBoxes.toComma L x)
      (commaArrowsLeg (BoxTuple.toOpens L) x (openFamIndex _) (𝟙 _)))
    fun _ ↦ isBoxVertex_toOpens _

/-- The arrows of the boxes of a set to one point. -/
def boxesToPoint (L : Set (RnBox n)) :
    (BoxesIn.toBoxTuple L ⋙ BoxTuple.toOpenFam.{u + 1} n) ⋙ openFamIndex _ ⟶
      (Functor.const _).obj (SegalGamma.mk 1) where
  app _ := ⟨fun _ ↦ some (0 : Fin 1)⟩
  naturality _ _ _ := SegalGamma.Hom.ext (funext fun _ ↦ rfl)

variable (x) in
/-- The diagram of a partial section on the disjoint boxes inside one member. -/
def memberDiagram (b : Fin x.card) :
    SSet.uliftFunctor.{u + 1, 0}.obj (nerve (BoxesIn (boxesInside L (boundSet (x.mem b))))) ⟶
      (FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj (SegalGamma.mk 1) :=
  partialDiagram (openFamIndex _) Φ (BoxesIn.toBoxTuple _ ⋙ BoxTuple.toOpenFam n) (boxesToPoint _)
    fun s ↦ isBoxVertex_toOpenFam fun a ↦ (s.mem a).1

/-- The coordinate at one member is the diagram on the boxes inside this member. -/
theorem areEquivalentMaps_activeDiagram_proj (hΦ : InvertsBoxes Φ BoxTuple.IsSelection)
    (b : Fin x.card) :
    SSet.AreEquivalentMaps
      (activeDiagram x Φ ≫ (FinPtd.ofSegal.{u + 1} ⋙ straighten q).map (SegalGamma.proj x.card b))
      (SSet.uliftFunctor.{u + 1, 0}.map (nerveMap (ActiveBoxes.component b)) ≫
        memberDiagram x Φ b) := by
  refine (SSet.AreEquivalentMaps.of_eq (partialDiagram_comp (openFamIndex _) Φ _ _ _ _)).trans ?_
  refine areEquivalentMaps_partialDiagram_of_natTrans (openFamIndex _) Φ
    (Functor.whiskerRight (ActiveBoxes.selectHom b) (BoxTuple.toOpenFam n)) _
    (Functor.whiskerLeft (ActiveBoxes.component b) (boxesToPoint _))
    (fun s ↦ SegalGamma.Hom.ext (funext fun a ↦ ?_)) (fun _ ↦ isBoxVertex_toOpens _)
    (fun s ↦ isBoxVertex_toOpenFam fun a ↦ ((s b).mem a).1) fun s ↦ hΦ
      (U := ⟨ActiveBoxes.tuple s, ActiveBoxes.tuple_mem s⟩) (V := ⟨_, fun a ↦ ((s b).mem a).1⟩)
      (ObjectProperty.homMk (ActiveBoxes.select s b)) (ActiveBoxes.isSelection_select s b) _ _
  obtain ⟨⟨b', c⟩, rfl⟩ := (ActiveBoxes.place s).surjective a
  show (ActiveBoxes.placeIn s b ((ActiveBoxes.place s).symm _)).bind (fun _ ↦ some (0 : Fin 1)) =
    ((some ((ActiveBoxes.place s).symm _).1).bind some).bind (SegalGamma.proj x.card b).toFun
  rw [Equiv.symm_apply_apply]
  by_cases e : b' = b
  · subst e; simp [ActiveBoxes.placeIn_self, SegalGamma.proj]
  · simp [ActiveBoxes.placeIn, e, SegalGamma.proj]

variable {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))}

/-- The diagram inside one member inverts the renumberings that keep flats if the partial section
does. -/
theorem invertsFlats_memberDiagram (hΦ : InvertsBoxes Φ (BoxTuple.keepsFlats S 𝒯))
    (b : Fin x.card) : BoxesIn.InvertsFlats S 𝒯 (memberDiagram x Φ b) := fun s t f hf ↦ by
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (partialDiagram_app_mk₁ _ Φ _ _ _ f).symm ?_
  exact hΦ (U := ⟨s.tuple, fun a ↦ (s.mem a).1⟩) (V := ⟨t.tuple, fun a ↦ (t.mem a).1⟩)
    (ObjectProperty.homMk ((BoxesIn.toBoxTuple _).map f)) hf _ _

variable (x) in
/-- **The diagram on the disjoint boxes inside the members of a family has a colimit that all maps
of finite pointed sets keep**, as it is a small sifted colimit. -/
theorem exists_isColimitCylinder_activeDiagram (hq : IsGood q) (hL : IsBoxBasis L)
    (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯) (hΦ : InvertsBoxes Φ BoxTuple.IsSelection)
    (hΦ' : InvertsBoxes Φ (BoxTuple.keepsFlats S 𝒯)) :
    ∃ (k : SSet.uliftFunctor.{u + 1, 0}.obj (nerve (ActiveBoxes L x)) ⊗ Δ[1] ⟶
        (FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj ((openFamIndex _).obj x))
      (z : ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj ((openFamIndex _).obj x)) _⦋0⦌),
      SSet.ι₀ ≫ k = activeDiagram x Φ ∧ SSet.ι₁ ≫ k = SSet.const z ∧
        ∀ (c : SegalGamma) (h : (openFamIndex _).obj x ⟶ c),
          SSet.IsColimitCylinder (k ≫ (FinPtd.ofSegal.{u + 1} ⋙ straighten q).map h)
            (((FinPtd.ofSegal.{u + 1} ⋙ straighten q).map h).app _ z) := by
  let C := symmetricMonoidal hq.isSymmetricMonoidal
  have hC : ∀ c, SSet.Quasicategory ((FinPtd.ofSegal.{u + 1} ⋙ straighten q).obj c) :=
    C.isQuasicategory
  have := C.isQuasicategory
  choose Λ ℓ hs hΛ hℓ hfac using fun b : Fin x.card ↦
    BoxesIn.exists_siftedLocalization.{u} hL honce (isOpen_boundSet (x.mem b))
  choose a ha using fun b ↦ hfac b (invertsFlats_memberDiagram Φ hΦ' b)
  have hΛ : IsSmallSiftedShape (∏ᶜ Λ) := .pi Λ fun b ↦ ⟨Λ b, 𝟙 _, hs b, hΛ b,
    SSet.rightAnodyne.of_isIso _⟩
  obtain ⟨d, hd⟩ := C.exists_proj_equivalent fun b ↦ Pi.π Λ b ≫ a b
  let p := activeParts L x ≫ Limits.Pi.map ℓ
  have hp : SSet.IsCofinal p :=
    (SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)).comp (.piMap ℓ hℓ)
  have hpd : SSet.AreEquivalentMaps (p ≫ d) (activeDiagram x Φ) :=
    C.areEquivalentMaps_of_proj fun b ↦ by
      have e : p ≫ Pi.π Λ b ≫ a b = SSet.uliftFunctor.{u + 1, 0}.map
          (nerveMap (ActiveBoxes.component b)) ≫ memberDiagram x Φ b := by
        rw [Category.assoc, Limits.Pi.map_π_assoc, reassoc_of% activeParts_π, ha]
      exact ((SSet.AreEquivalentMaps.of_eq (Category.assoc _ _ _)).trans ((hd b).precomp p)).trans
        ((SSet.AreEquivalentMaps.of_eq e).trans (areEquivalentMaps_activeDiagram_proj Φ hΦ b).symm)
  have hd' := exists_isColimitCylinder_straighten hq.isSymmetricMonoidal (hΛ.compatible hq) d
  obtain ⟨k', z', hk₀', hk'⟩ := hp.exists_isColimitCylinder_comp hd'
  obtain ⟨k, z, hk₀, hk⟩ := exists_isColimitCylinder_congr hpd hk₀' hk'
  exact ⟨k, z, hk₀, (isColimitCocone_iff_isColimitCylinder.2 hk).1, fun c h ↦
    ((preservesColimitOf_straighten_map _ (hΛ.compatible hq) hΛ.isSifted h d).precomp_cofinal
      hp hd').congr_diagram hpd k z hk₀ hk⟩

end Diagram

end FactorizationHomology

end
