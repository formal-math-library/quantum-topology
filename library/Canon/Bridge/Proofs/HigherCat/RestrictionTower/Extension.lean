import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Basic
import Canon.Bridge.Proofs.HigherCat.RestrictionTower.MapHolim
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda

/-!
# Restriction towers are determined by the corepresentable diagrams

When the restrictions out of every corepresentable diagram give a weak equivalence to the
homotopy limit of the tower, so do those out of every diagram: the bar resolution of a diagram is
made of corepresentable ones.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_toRestrictionTower`.
* `HigherCat.Bridge.isWeakEquivalence_toRestrictionTower_of_corep`: the same with corepresentable
  diagrams in the universe of the shapes.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat.Bridge

variable {E : Type} [SmallCategory E] {D : ℕ → Type} [∀ m, SmallCategory (D m)]
  (Φ : ∀ m, D m ⥤ E) (ι : ∀ m, D m ⥤ D (m + 1)) (hι : ∀ m, ι m ⋙ Φ (m + 1) = Φ m)
  {F F' : E ⥤ SSet.{u}} (G : E ⥤ SSet.{u})

/-- The transitions commute with restriction along maps of sources. -/
theorem precomp_restrictionStep (α : F' ⟶ F) (m : ℕ) :
    coherentNat.precomp (Functor.whiskerLeft (Φ (m + 1)) α) (Φ (m + 1) ⋙ G) ≫
        restrictionStep Φ ι hι F' G m =
      restrictionStep Φ ι hι F G m ≫
        coherentNat.precomp (Functor.whiskerLeft (Φ m) α) (Φ m ⋙ G) := by
  have key : ∀ (Ψ : D m ⥤ E) (e : ι m ⋙ Φ (m + 1) = Ψ),
      coherentNat.precomp (Functor.whiskerLeft (Φ (m + 1)) α) (Φ (m + 1) ⋙ G) ≫
          coherentNat.reindex (ι m) _ _ ≫
            coherentNat.precomp (eqToHom (congrArg (· ⋙ F') e).symm) _ ≫
              coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) e)) =
        (coherentNat.reindex (ι m) _ _ ≫
            coherentNat.precomp (eqToHom (congrArg (· ⋙ F) e).symm) _ ≫
              coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) e))) ≫
          coherentNat.precomp (Functor.whiskerLeft Ψ α) (Ψ ⋙ G) := by
    rintro _ rfl
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    rfl
  exact key _ (hι m)

/-- The map of towers given by a map of sources. -/
def restrictionTowerPrecomp (α : F' ⟶ F) :
    restrictionTower Φ ι hι F G ⟶ restrictionTower Φ ι hι F' G :=
  NatTrans.ofOpSequence (fun m => coherentNat.precomp (Functor.whiskerLeft (Φ m) α) _) fun m => by
    rw [restrictionTower_map_succ, restrictionTower_map_succ]
    exact (precomp_restrictionStep Φ ι hι G α m).symm

/-- The restrictions commute with maps of sources. -/
theorem precomp_toRestrictionTower (α : F' ⟶ F) :
    coherentNat.precomp α G ≫ toRestrictionTower Φ ι hι F' G =
      toRestrictionTower Φ ι hι F G ≫
        coherentNat.postcomp _ (restrictionTowerPrecomp Φ ι hι G α) := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
  funext n σ
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_
  exact congrArg ((coherentNat.reindex (Φ σ.right.unop) F' G).app Δ)
    (NatTrans.naturality_apply (coherentNat.precomp α G)
      (SSet.stdSimplex.objEquiv p.2.2).op z).symm

/-- The restrictions of coherent transformations out of the corepresentable diagrams, as a tower
of diagrams. -/
def ranTower : ℕᵒᵖ ⥤ E ⥤ SSet.{u} where
  obj j := coherentRan (Φ j.unop) (Φ j.unop ⋙ G)
  map {j j'} a :=
    { app := fun d => (restrictionTower Φ ι hι (corepresented.{u} d ⋙ discrete) G).map a
      naturality := fun _ _ h => ((restrictionTowerPrecomp Φ ι hι G
        (Functor.whiskerRight (corepresented.map h) discrete)).naturality a).symm }
  map_id j := by
    ext d : 2
    exact (restrictionTower Φ ι hι (corepresented.{u} d ⋙ discrete) G).map_id j
  map_comp a b := by
    ext d : 2
    exact (restrictionTower Φ ι hι (corepresented.{u} d ⋙ discrete) G).map_comp a b

/-- A transition of the tower of diagrams. -/
theorem ranTower_map_succ_app (m : ℕ) (d : E) :
    ((ranTower Φ ι hι G).map (homOfLE (Nat.le_succ m)).op).app d =
      restrictionStep Φ ι hι (corepresented.{u} d ⋙ discrete) G m :=
  restrictionTower_map_succ Φ ι hι _ G m

/-- The restrictions, as a cone over the tower of diagrams. -/
def ranCone : (Functor.const ℕᵒᵖ).obj (cobar G) ⟶ ranTower Φ ι hι G :=
  NatTrans.ofOpSequence (fun m => ranReindex (Φ m) G) fun m => by
    refine NatTrans.ext (funext fun d => ?_)
    exact (Category.id_comp _).trans
      ((congrArg (coherentNat.reindex (Φ (m + 1)) (corepresented.{u} d ⋙ discrete) G ≫ ·)
        (ranTower_map_succ_app Φ ι hι G m d)).trans
          (reindex_restrictionStep Φ ι hι _ G m)).symm

/-- The map to the homotopy limit of the tower of diagrams is, at every index, the map to the
tower of restrictions. -/
theorem isWeakEquivalence_toHolimDiagram_app (d : E)
    (h : IsWeakEquivalence (toRestrictionTower Φ ι hι (corepresented.{u} d ⋙ discrete) G)) :
    IsWeakEquivalence ((toHolimDiagram (ranCone Φ ι hι G)).app d) :=
  h

/-- The transitions commute with the identification of strict maps. -/
theorem ranMapIso_restrictionStep (P : E ⥤ SSet.{u}) (m : ℕ) :
    (ranMapIso (Φ (m + 1)) P (Φ (m + 1) ⋙ G)).hom ≫ restrictionStep Φ ι hι P G m =
      Canon.mapSpace.postcomp P ((ranTower Φ ι hι G).map (homOfLE (Nat.le_succ m)).op) ≫
        (ranMapIso (Φ m) P (Φ m ⋙ G)).hom := by
  have key : ∀ (Ψ : D m ⥤ E) (e : ι m ⋙ Φ (m + 1) = Ψ)
      (s : coherentRan (Φ (m + 1)) (Φ (m + 1) ⋙ G) ⟶ coherentRan Ψ (Ψ ⋙ G)),
      (∀ d, s.app d = coherentNat.reindex (ι m) _ _ ≫
        coherentNat.precomp
          (eqToHom (congrArg (· ⋙ (corepresented.{u} d ⋙ discrete)) e).symm) _ ≫
            coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) e))) →
      (ranMapIso (Φ (m + 1)) P (Φ (m + 1) ⋙ G)).hom ≫ coherentNat.reindex (ι m) _ _ ≫
          coherentNat.precomp (eqToHom (congrArg (· ⋙ P) e).symm) _ ≫
            coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) e)) =
        Canon.mapSpace.postcomp P s ≫ (ranMapIso Ψ P (Ψ ⋙ G)).hom := by
    rintro _ rfl s hs
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ψ => Subtype.ext ?_
    funext n τ
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hs ((ι m ⋙ Φ (m + 1)).obj τ.left)) Δ)
      ((ψ.app ((ι m ⋙ Φ (m + 1)).obj τ.left)).app Δ ⟨p.1, p.2.2⟩)
    exact (congrArg (fun r => (r.1 n τ).app Δ
      (⟨ULift.up (𝟙 ((ι m ⋙ Φ (m + 1)).obj τ.left)), p.2.1, genericSimplex Δ⟩ :
        (((ι m ⋙ Φ (m + 1)) ⋙ corepresented.{u} ((ι m ⋙ Φ (m + 1)).obj τ.left) ⋙ discrete).obj
          τ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj Δ.unop).obj Δ)) h).symm
  exact key _ (hι m) _ (ranTower_map_succ_app Φ ι hι G m)

/-- The tower of strict maps is the tower of restrictions. -/
def ranMapTowerIso (P : E ⥤ SSet.{u}) :
    ranTower Φ ι hι G ⋙ mapSpaceOut P ≅ restrictionTower Φ ι hι P G :=
  NatIso.ofComponents (fun j => ranMapIso (Φ j.unop) P (Φ j.unop ⋙ G)) fun {j j'} a => by
    refine (NatTrans.ofOpSequence (F := ranTower Φ ι hι G ⋙ mapSpaceOut P)
      (G := restrictionTower Φ ι hι P G) (fun m => (ranMapIso (Φ m) P (Φ m ⋙ G)).hom)
        fun m => ?_).naturality a
    rw [restrictionTower_map_succ]
    exact (ranMapIso_restrictionStep Φ ι hι G P m).symm

/-- The map to the transformations into the constant diagram is natural. -/
theorem constToCoherentNat_naturality {J : Type} [SmallCategory J] {W W' : SSet.{u}}
    (f : W ⟶ W') :
    constToCoherentNat (J := J) W ≫ coherentNat.postcomp _ ((Functor.const J).map f) =
      f ≫ constToCoherentNat W' := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
  funext n σ
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun p => ?_
  exact NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv p.2.2).op z

/-- The levels of the tower of restrictions are Kan complexes. -/
theorem kanComplex_restrictionTower_obj (hG : ∀ e, SSet.KanComplex (G.obj e))
    (P : E ⥤ SSet.{u}) (j : ℕᵒᵖ) : SSet.KanComplex ((restrictionTower Φ ι hι P G).obj j) :=
  kanComplex_coherentNat (G := Φ j.unop ⋙ G) (Φ j.unop ⋙ P) fun d => hG ((Φ j.unop).obj d)

/-- The restrictions out of a diagram are, through strict maps, the map to the homotopy limit of
the tower of diagrams. -/
theorem ranMapIso_toRestrictionTower (P : E ⥤ SSet.{u}) :
    (ranMapIso (𝟭 E) P G).hom ≫ toRestrictionTower Φ ι hι P G =
      Canon.mapSpace.postcomp P (toHolimDiagram (ranCone Φ ι hι G)) ≫
        (mapHolimIso P (ranTower Φ ι hι G)).hom ≫
          coherentNat.postcomp _ (ranMapTowerIso Φ ι hι G P).hom := by
  have hc : (Functor.const ℕᵒᵖ).map (ranMapIso (𝟭 E) P G).hom ≫ restrictionCone Φ ι hι P G =
      Functor.whiskerRight (ranCone Φ ι hι G) (mapSpaceOut P) ≫
        (ranMapTowerIso Φ ι hι G P).hom :=
    NatTrans.ext (funext fun j => ranMapIso_reindex (Φ j.unop) P G)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ coherentNat.postcomp _ (ranMapTowerIso Φ ι hι G P).hom)
    (toHolimDiagram_mapHolimIso (P := P) (ranCone Φ ι hι G)).symm)
  refine Eq.trans ?_ ((congrArg (constToCoherentNat _ ≫ ·)
    ((congrArg (coherentNat.postcomp _) hc).symm.trans
      (coherentNat.postcomp_comp _ _ _))).symm.trans ?_)
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ coherentNat.postcomp _ (restrictionCone Φ ι hι P G))
        (constToCoherentNat_naturality _).symm).trans (Category.assoc _ _ _))
  · exact ((congrArg (constToCoherentNat _ ≫ ·) (coherentNat.postcomp_comp _ _ _)).trans
      (Category.assoc _ _ _).symm)

/-- Strict maps out of a bar resolution preserve the weak equivalence to the homotopy limit of
the tower of diagrams. -/
theorem isWeakEquivalence_postcomp_toHolimDiagram (hG : ∀ e, SSet.KanComplex (G.obj e))
    (h : ∀ e, IsWeakEquivalence (toRestrictionTower Φ ι hι (corepresented.{u} e ⋙ discrete) G))
    (F : E ⥤ SSet.{u}) :
    IsWeakEquivalence
      (Canon.mapSpace.postcomp (coherentBar F) (toHolimDiagram (ranCone Φ ι hι G))) := by
  have hk : ∀ d, SSet.KanComplex ((holimDiagram (ranTower Φ ι hι G)).obj d) := fun d =>
    kanComplex_coherentNat (G := (ranTower Φ ι hι G).flip.obj d) _ fun j =>
      kanComplex_restrictionTower_obj Φ ι hι G hG (corepresented.{u} d ⋙ discrete) j
  have hw : IsWeakEquivalence (coherentNat.postcomp F (toHolimDiagram (ranCone Φ ι hι G))) :=
    isWeakEquivalence_postcomp F (fun d => isWeakEquivalence_toHolimDiagram_app Φ ι hι G d (h d))
      (fun d => kanComplex_coherentNat (G := G) _ hG) hk
  rw [← (Iso.inv_comp_eq _).2 (postcomp_barMapIso F (toHolimDiagram (ranCone Φ ι hι G)))]
  exact (isWeakEquivalence_of_isIso _).comp (hw.comp (isWeakEquivalence_of_isIso _))

/-- Out of a bar resolution the restrictions give a weak equivalence when they do out of every
corepresentable diagram. -/
theorem isWeakEquivalence_toRestrictionTower_bar (hG : ∀ e, SSet.KanComplex (G.obj e))
    (h : ∀ e, IsWeakEquivalence (toRestrictionTower Φ ι hι (corepresented.{u} e ⋙ discrete) G))
    (F : E ⥤ SSet.{u}) : IsWeakEquivalence (toRestrictionTower Φ ι hι (coherentBar F) G) := by
  have : IsIso (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u}))
      (ranMapTowerIso Φ ι hι G (coherentBar F)).hom) :=
    ⟨coherentNat.postcomp _ (ranMapTowerIso Φ ι hι G (coherentBar F)).inv,
      by rw [← coherentNat.postcomp_comp, Iso.hom_inv_id, coherentNat.postcomp_id],
      by rw [← coherentNat.postcomp_comp, Iso.inv_hom_id, coherentNat.postcomp_id]⟩
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
    (ranMapIso (𝟭 E) (coherentBar F) G).hom) ?_
  rw [ranMapIso_toRestrictionTower]
  exact (isWeakEquivalence_postcomp_toHolimDiagram Φ ι hι G hG h F).comp
    ((isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_of_isIso _))

/-- The restrictions give a weak equivalence out of every diagram when they do out of every
corepresentable one. -/
theorem isWeakEquivalence_toRestrictionTower (hG : ∀ e, SSet.KanComplex (G.obj e))
    (h : ∀ e, IsWeakEquivalence (toRestrictionTower Φ ι hι (corepresented.{u} e ⋙ discrete) G))
    (F : E ⥤ SSet.{u}) : IsWeakEquivalence (toRestrictionTower Φ ι hι F G) := by
  have hm : IsWeakEquivalence (coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{u}))
      (restrictionTowerPrecomp Φ ι hι G (coherentBar.counit F))) :=
    isWeakEquivalence_postcomp _
      (fun j => isWeakEquivalence_precomp (fun d => coherentBar.isWeakEquivalence_counit_app F _)
        fun d => hG _)
      (kanComplex_restrictionTower_obj Φ ι hι G hG F)
      (kanComplex_restrictionTower_obj Φ ι hι G hG (coherentBar F))
  refine hm.of_comp_right ?_
  rw [← precomp_toRestrictionTower]
  exact (isWeakEquivalence_precomp (coherentBar.isWeakEquivalence_counit_app F) hG).comp
    (isWeakEquivalence_toRestrictionTower_bar Φ ι hι G hG h F)

/-- The restrictions give a weak equivalence out of every diagram when they do out of every
corepresentable one, in the universe of the shapes. -/
theorem isWeakEquivalence_toRestrictionTower_of_corep (G : E ⥤ SSet.{0})
    (hG : ∀ e, SSet.KanComplex (G.obj e))
    (h : ∀ e, IsWeakEquivalence (toRestrictionTower Φ ι hι (Canon.mapSpace.corep e) G))
    (F : E ⥤ SSet.{0}) : IsWeakEquivalence (toRestrictionTower Φ ι hι F G) := by
  refine isWeakEquivalence_toRestrictionTower Φ ι hι G hG (fun e => ?_) F
  have hα : ∀ d, IsWeakEquivalence ((Canon.mapSpace.corepIso e).hom.app d) :=
    fun d => isWeakEquivalence_of_isIso _
  have h1 := (isWeakEquivalence_precomp hα hG).comp (h e)
  rw [precomp_toRestrictionTower] at h1
  exact (isWeakEquivalence_postcomp _
    (fun j => isWeakEquivalence_precomp (G := Φ j.unop ⋙ G)
      (α := Functor.whiskerLeft (Φ j.unop) (Canon.mapSpace.corepIso e).hom) (fun d => hα _)
        fun d => hG _)
    (kanComplex_restrictionTower_obj Φ ι hι G hG _)
    (kanComplex_restrictionTower_obj Φ ι hι G hG _)).of_comp_right h1

end HigherCat.Bridge
