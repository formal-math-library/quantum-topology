import Canon.InfinityCat.CommutativeModule
import Canon.InfinityCat.Dualisable
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.Lemmas.Checks.HeckeAction.ActingPoints
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLiftsFibre
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Modules as families over the operad of Hecke actions

A module `(s, r)` over `q` gives families over the operad of Hecke actions and over that of its
colours, whatever the labels: an object over a tuple is an object over the set of its colours.  Each
property of the module is one of the families.

## Main definitions

* `LanglandsStatement.ConstantAction.colours q` and `LanglandsStatement.ConstantAction.objects s`,
  with the map `toColours`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

variable {V M : SSet.{u + 1}}

/-- The positions of the colours, as a map of nerves. -/
abbrev colourPositions : nerve FactorisationOperad.{u + 1} ⟶ NFin.{u + 1} :=
  nerveMap FactorisationOperad.toFinPtd

/-- The colours that act, as a map of nerves. -/
abbrev actingPositions : nerve HeckeActionOperad.{u + 1} ⟶ NMarked.{u + 1} Unit :=
  nerveMap actingPoints

theorem actingPositions_collapse : actingPositions.{u} ≫ NMarked.collapse =
    nerveMap algebraPart ≫ colourPositions :=
  congrArg (fun F : HeckeActionOperad.{u + 1} ⥤ FinPtd.{u + 1} => nerveMap F) actingPoints_collapse

/-- The colours of a module, whatever their labels. -/
abbrev colours (q : V ⟶ NFin.{u + 1}) : SSet.{u + 1} :=
  pullback q colourPositions

/-- The colours lie over their positions and labels. -/
abbrev coloursBase (q : V ⟶ NFin.{u + 1}) : colours q ⟶ nerve FactorisationOperad.{u + 1} :=
  pullback.snd q colourPositions

/-- The objects of a module, whatever the labels. -/
abbrev objects (s : M ⟶ NMarked.{u + 1} Unit) : SSet.{u + 1} :=
  pullback s actingPositions

/-- The objects lie over the operad of Hecke actions. -/
abbrev objectsBase (s : M ⟶ NMarked.{u + 1} Unit) : objects s ⟶ nerve HeckeActionOperad.{u + 1} :=
  pullback.snd s actingPositions

variable {q : V ⟶ NFin.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit} {r : M ⟶ V}
  (h : r ≫ q = s ≫ NMarked.collapse)

/-- The colours of an object. -/
def toColours : objects s ⟶ colours q :=
  pullback.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _ ≫ nerveMap algebraPart) (by
    rw [Category.assoc, Category.assoc, h, ← actingPositions_collapse, pullback.condition_assoc])

theorem toColours_comp : toColours h ≫ coloursBase q = objectsBase s ≫ nerveMap algebraPart :=
  pullback.lift_snd _ _ _

/-- The comparison of the two bases. -/
abbrev baseMap (q : V ⟶ NFin.{u + 1}) :
    pullback (coloursBase q) (nerveMap algebraPart.{u + 1}) ⟶
      pullback q (NMarked.collapse.{u + 1} (ι := Unit)) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ actingPositions) (by
    rw [Category.assoc, Category.assoc, actingPositions_collapse, pullback.condition,
      pullback.condition_assoc])

theorem isPullback_baseMap : IsPullback (baseMap q)
    (pullback.snd (coloursBase q) (nerveMap algebraPart.{u + 1}))
    (pullback.snd q NMarked.collapse) actingPositions := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback q NMarked.collapse)
  rw [pullback.lift_fst, actingPositions_collapse]
  exact (IsPullback.of_hasPullback (coloursBase q)
    (nerveMap algebraPart.{u + 1})).paste_horiz (IsPullback.of_hasPullback q colourPositions)

theorem isPullback_objects : IsPullback (pullback.fst s actingPositions)
    (pullback.lift (toColours h) (objectsBase s) (toColours_comp h)) (pullback.lift r s h)
    (baseMap q) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd _ _) (v₂₂ := pullback.snd q NMarked.collapse)
    (h₃₁ := actingPositions) ?_ ?_ isPullback_baseMap
  · rw [pullback.lift_snd, pullback.lift_snd]
    exact IsPullback.of_hasPullback s actingPositions
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, toColours, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        pullback.lift_snd_assoc, pullback.condition]

/-- The map to the fibre product of the bases is an isofibration if that of the module is. -/
theorem isIsofibration_lift (hq : InnerFibration q)
    (hr : InfinityCat.IsIsofibration (pullback.lift r s h : M ⟶ pullback q NMarked.collapse)) :
    InfinityCat.IsIsofibration (pullback.lift (toColours h) (objectsBase s) (toColours_comp h) :
      objects s ⟶ pullback (coloursBase q) (nerveMap algebraPart)) := by
  have := Straightening.innerFibration_of_isPullback
    (IsPullback.of_hasPullback (coloursBase q) (nerveMap algebraPart.{u + 1}))
    (Straightening.innerFibration_of_isPullback
      (IsPullback.of_hasPullback q colourPositions.{u}) hq)
  have : Quasicategory (pullback (coloursBase q) (nerveMap algebraPart.{u + 1})) :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  exact hr.of_isPullback (isPullback_objects h)

theorem isCoCartesianFibration_colours (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (coloursBase q) :=
  hq.of_isPullback (IsPullback.of_hasPullback q colourPositions.{u})

theorem isCoCartesianFibration_objects (hs : IsCoCartesianFibration s) :
    IsCoCartesianFibration (objectsBase s) :=
  hs.of_isPullback (IsPullback.of_hasPullback s actingPositions.{u})

/-- The image of a morphism that lies over `f` is `f`. -/
theorem mk₁_map_eq_of_isHomLift {E B : Type*} [Category E] [Category B] (p : E ⥤ B) {R S : B}
    {a b : E} (f : R ⟶ S) (φ : a ⟶ b) (h : p.IsHomLift f φ) :
    ComposableArrows.mk₁ (p.map φ) = ComposableArrows.mk₁ f := by
  subst_hom_lift p f φ
  rfl

/-- The Segal condition for colours follows from that of the monoidal infinity-category. -/
theorem segal_colours (hq : ∀ n : ℕ, ∃ F : ∀ _ : Fin n,
      (fibre q (NFin.pt n) : SSet.{u + 1}) ⟶ fibre q (NFin.pt 1),
    (∀ i, IsAssociatedFunctor q (NFin.rho n i) (F i)) ∧ IsEquivalence (Pi.lift F))
    {P : FactorisationOperad.{u + 1}} {Y : Fin P.index.card → FactorisationOperad.{u + 1}}
    (f : ∀ i, P ⟶ Y i) (hf : IsOperatorTuple FactorisationOperad.toFinPtd f) :
    ∃ F : ∀ i, (fibre (coloursBase q) (nerveEquiv.symm P) : SSet.{u + 1}) ⟶
        fibre (coloursBase q) (nerveEquiv.symm (Y i)),
      (∀ i, IsAssociatedFunctor (coloursBase q) (nerve.edgeMk (f i)) (F i)) ∧
        IsEquivalence (Pi.lift F) := by
  obtain ⟨F, hF, hE⟩ := hq P.index.card
  have hY : ∀ i, (Y i).index = FinPtd.of 1 := fun i =>
    @IsHomLift.codomain_eq _ _ _ _ FactorisationOperad.toFinPtd _ _ _ _
      (FinPtd.rho.{u + 1} P.index.card i) (f i) (hf i).toIsHomLift
  refine exists_isAssociatedFunctor_of_isPullback_of_eq
    (IsPullback.of_hasPullback q colourPositions.{u}) (fun i => nerve.edgeMk (f i))
    (fun i => NFin.rho P.index.card i) (fun i => ?_) (ComposableArrows.ext₀ rfl)
    (fun i => ComposableArrows.ext₀ (hY i)) F hF hE
  exact (nerveMap_app_mk₁ _ _).trans (mk₁_map_eq_of_isHomLift _ _ _ (hf i).toIsHomLift)

/-- The colours of a value are the value of the colours if this holds for the module. -/
theorem isCoCartesianEdge_toColours (hs : IsCoCartesianFibration s)
    (hr : ∀ e : M _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge q (r.app _ e))
    (e : (objects s) _⦋1⦌) (he : IsCoCartesianEdge (objectsBase s) e) :
    IsCoCartesianEdge (coloursBase q) ((toColours h).app _ e) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q colourPositions.{u}) ?_
  have := hr _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback
    hs (IsPullback.of_hasPullback s actingPositions.{u}) e).2 he)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    toColours h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r) (op ⦋1⦌)) e).symm ▸ this

/-- A map into a product is not changed by a further factor with one point. -/
theorem isEquivalence_lift_lift_of_subsingleton {X Y Z T : SSet.{u}} {a : X ⟶ Y} {b : X ⟶ Z}
    (h : IsEquivalence (lift a b)) (c : X ⟶ T) (t : Z ⟶ T)
    (hT : ∀ {W : SSet.{u}} (f g : W ⟶ T), f = g) : IsEquivalence (lift a (lift c b)) := by
  let e : Y ⊗ Z ≅ Y ⊗ T ⊗ Z :=
    { hom := Y ◁ lift t (𝟙 Z)
      inv := Y ◁ snd T Z
      hom_inv_id := by
        rw [← MonoidalCategory.whiskerLeft_comp, lift_snd, MonoidalCategory.whiskerLeft_id]
      inv_hom_id := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_id]
        congr 1
        exact CartesianMonoidalCategory.hom_ext _ _ (hT _ _) (by simp) }
  have := h.iso_comp_iso (Iso.refl X) e
  rw [Iso.refl_hom, Category.id_comp] at this
  rwa [show lift a b ≫ e.hom = lift a (lift c b) from
    CartesianMonoidalCategory.hom_ext _ _ (by simp [e])
      (CartesianMonoidalCategory.hom_ext _ _ (hT _ _) (by simp [e]))] at this

/-- The Segal condition for the objects follows from that of the module; the scalars are trivial. -/
theorem segal_objects (seg : ∀ n : ℕ, ∃ F : (fibre s (NMarked.pt n) : SSet.{u + 1}) ⟶
      fibre s (NMarked.pt 0), IsAssociatedFunctor s (NMarked.forgetEdge Unit n) F ∧
        IsEquivalence (lift (fibreMapOver NMarked.collapse r h (NMarked.pt n)) F)) :
    ∃ (C : SSet.{u + 1}) (qC : C ⟶ NFin.{u + 1}) (scalars : objects s ⟶ C)
      (hC : scalars ≫ qC = objectsBase s ≫ nerveMap scalarPart), IsSymmetricMonoidal qC ∧
      (∀ e : (objects s) _⦋1⦌, IsCoCartesianEdge (objectsBase s) e →
        IsCoCartesianEdge qC (scalars.app _ e)) ∧
      ∀ {X : HeckeActionOperad.{u + 1}} {n : ℕ} (f : X ⟶ moduleObject n),
        (∀ a, f.act a = none) → (∀ i, f.scalars i ≠ .marked ()) → Function.Bijective f.label →
          ∃ F : (fibre (objectsBase s) (nerveEquiv.symm X) : SSet.{u + 1}) ⟶
              fibre (objectsBase s) (nerveEquiv.symm (moduleObject n)),
            IsAssociatedFunctor (objectsBase s) (nerve.edgeMk f) F ∧ IsEquivalence
              (lift (fibreMapOver (nerveMap algebraPart) (toColours h) (toColours_comp h) _)
                (lift (fibreMapOver (nerveMap scalarPart) scalars hC _) F)) := by
  refine ⟨NFin, 𝟙 _, objectsBase s ≫ nerveMap scalarPart, Category.comp_id _,
    inferInstance, fun e _ => isCoCartesianEdge_id _, fun {X n} f hact _ _ => ?_⟩
  obtain ⟨F, hF, hE⟩ := seg X.points.index.card
  have sq := IsPullback.of_hasPullback s actingPositions.{u}
  obtain ⟨e, e', he, -, hF'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq
    (nerve.edgeMk f) (NMarked.forgetEdge Unit X.points.index.card) (ComposableArrows.ext₀ rfl)
    (ComposableArrows.ext₀ rfl) ((nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (by
      funext (a : Fin X.points.index.card)
      refine (if_neg fun h => by simp [hact a] at h : (if (f.act a).isSome then
        MarkedPos.marked () else (f.points.index a).map Sum.inr) = _).trans ?_
      rcases f.points.index a with _ | b
      · rfl
      · exact Fin.elim0 b))) hF
  refine ⟨_, hF', ?_⟩
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback q colourPositions.{u})
    (s := (nerveMap algebraPart).app _ (nerveEquiv.symm X))
    (v := NMarked.collapse.app _ (NMarked.pt X.points.index.card)) (ComposableArrows.ext₀ rfl)
  have key : fibreMapOver (nerveMap algebraPart) (toColours h) (toColours_comp h)
      (nerveEquiv.symm X) = e.hom ≫ fibreMapOver NMarked.collapse r h _ ≫ e₁.inv := by
    refine Eq.trans ((Iso.eq_comp_inv e₁).2 ((cancel_mono (fibre q _).ι).1 ?_))
      (Category.assoc _ _ _)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
        (fibreMapOver_ι _ _ _ _)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)))))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) he.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (fibreMapOver_ι _ _ _ _).symm).trans
        (Category.assoc _ _ _).symm)))
  have := hE.iso_comp_iso e (tensorIso e₁.symm e'.symm)
  refine isEquivalence_lift_lift_of_subsingleton ?_ _
    (const ⟨(nerveMap scalarPart).app _ (nerveEquiv.symm X), (vertex_mem_fibre_iff _ _ _).2 rfl⟩)
    (hom_ext_ofSimplex_vertex _)
  refine Eq.mpr (congrArg IsEquivalence
    ((congrArg (fun φ => lift φ (e.hom ≫ F ≫ e'.inv)) key).trans ?_)) this
  exact ((congrArg (e.hom ≫ ·) (lift_map _ _ _ _)).trans (comp_lift _ _ _)).symm

end LanglandsStatement.ConstantAction

end
