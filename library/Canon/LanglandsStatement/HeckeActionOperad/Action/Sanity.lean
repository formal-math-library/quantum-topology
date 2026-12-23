import Canon.InfinityCat.CommutativeModule.Sanity
import Canon.LanglandsStatement.GlobalAutomorphicFamily.Sanity
import Canon.LanglandsStatement.HeckeActionOperad.Action
import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad.Sanity
import Canon.Lemmas.Checks.HeckeAction.Labels
import Canon.Lemmas.Checks.HeckeAction.OneObject
import Canon.Lemmas.Checks.HeckeAction.Rigid
import Canon.Lemmas.Checks.HeckeAction.Scalars
import Canon.Lemmas.Checks.HeckeAction.Section
import Canon.Lemmas.Checks.HeckeAction.Sets
import Canon.Lemmas.Checks.HeckeAction.SplitPositions
import Canon.Lemmas.Checks.HeckeAction.UnitColours
import Canon.Lemmas.LanglandsSpectral.CF.EmptyColours
import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.SatakeTheory.HeckeAction.Laws

/-!
# Tests of Hecke actions

In a Hecke action an object over a colour beside the module is a colour and an object over the
module, so colours act, and acting twice is acting by the convolution.

Families in which the labels play no part give a notion known elsewhere back: they are Hecke
actions exactly when they come from modules over a symmetric monoidal infinity-category, whose units
act by pullback.  So every symmetric monoidal infinity-category and every ordered commutative monoid
acts on itself, and the one point acts on every partial order.  The labels of the module are an
action of one point in which the labels do play a part, and modules over scalars alone are actions
of one point too.  Colours that act on anything also act on one object.

No actions are families in which tuples of colours, of scalars or of a colour and an object are not
the tuples of their members, also if only the colours with several labels or the modules with labels
fail, in which colours can be forgotten but cannot act, or in which objects do not follow
isomorphisms of their colours; nor may elements of a monoid other than `1` be called units, nor
colours with another number of labels.

What is acted on are the half-twisted crystals on the stack of bundles, and the functor of a colour
is pull-back to the Hecke stack, tensor product with its crystal and push-forward.  Nothing acts
without colours, and a single sheaf does not act either.
-/

noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement.HeckeActionSanity

universe u

/-! ### Tuples of colours -/

section

open FactorisationOperad FactorisationOperad.Sanity ConstantAction

variable {P Q : FactorisationOperad.{u}}

/-- One input is not ordered. -/
theorem not_before_of_forall (f : P ⟶ Q) {i : Fin P.index.card}
    (h : ∀ {a b}, f.index a = some b → a = i) {b j a a'} : ¬ f.before b j a a' := fun hb => by
  obtain ⟨⟨-, h₁, -⟩, -, h₂, -⟩ := f.meets_of_before b j a a' hb
  obtain rfl := h h₁
  obtain rfl := h h₂
  exact f.before_irrefl b j _ hb

/-- The members of a tuple of colours are found by universal operations. -/
theorem isOperatorTuple_inert (P : FactorisationOperad.{u}) :
    IsOperatorTuple toFinPtd fun i : Fin P.index.card => inert P i := by
  intro i
  have hi : (inert P i).index i = some (0 : Fin 1) := inert_index_eq_some.2 rfl
  refine @Functor.IsStronglyCocartesian.mk _ _ _ _ _ _ _ _ _ _ _
    (IsHomLift.map toFinPtd (inert P i)) ?_
  intro Z g ψ hψ
  have hg : (inert P i).index ≫ g = ψ.index :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ toFinPtd _ _ _ ψ hψ
  have only : ∀ {χ : one (P.colour i) ⟶ Z} {a b}, (inert P i ≫ χ).index a = some b → a = i :=
    fun h => by
      obtain ⟨c, hc, -⟩ := exists_of_comp_eq_some h
      exact inert_index_eq_some.1 hc
  have honly : ∀ {a b}, ψ.index a = some b → a = i := fun h => by
    rw [← hg] at h
    obtain ⟨c, hc, -⟩ := exists_of_comp_eq_some h
    exact inert_index_eq_some.1 hc
  have hψi : ∀ {a : Fin 1} {b}, g a = some b → ψ.index i = some b := fun {a b} hb => by
    rw [← hg]
    exact comp_eq_some hi (Subsingleton.elim a 0 ▸ hb)
  let χ : one (P.colour i) ⟶ Z :=
    { index := g
      label := fun a b h => ψ.label i b (hψi h)
      reflects := fun a b h => ψ.reflects i b (hψi h)
      isHecke_eq_false := fun a b h => ψ.isHecke_eq_false i b (hψi h)
      exists_eq_label := fun b hb j => by
        obtain ⟨a, h, l, ha, e⟩ := ψ.exists_eq_label b hb j
        obtain ⟨c, -, hc⟩ := exists_of_comp_eq_some ((congrFun hg a).trans h)
        obtain rfl := honly h
        exact ⟨c, hc, l, ha, e⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h => (Relation.TransGen.head'_iff.1 h).elim fun _ hs =>
        hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ a a' _ _ h => absurd (Subsingleton.elim (α := Fin 1) a a') h }
  have key : ∀ (χ : one (P.colour i) ⟶ Z) {b} (h : (inert P i ≫ χ).index i = some b)
      (h' : χ.index (0 : Fin 1) = some b) (l : (P.colour i).Label),
      (inert P i ≫ χ).label i b h l = χ.label (0 : Fin 1) b h' l := fun χ b h h' l =>
    compLabel_eq (inert P i) χ hi h' l
  refine ⟨χ, ⟨IsHomLift.map toFinPtd χ, Hom.ext_of hg (fun a b h h' l => ?_) fun b j a a' =>
    ⟨fun h => (not_before_of_forall _ only h).elim,
      fun h => (not_before_of_forall _ honly h).elim⟩⟩, ?_⟩
  · obtain ⟨c, -, hc⟩ := exists_of_comp_eq_some h
    obtain rfl := honly h'
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact key χ h hc l
  · rintro χ' ⟨h₁, rfl⟩
    have hχ : g = χ'.index := @IsHomLift.eq_of_isHomLift _ _ _ _ toFinPtd _ _ _ χ' h₁
    refine Hom.ext_of hχ.symm (fun a b h h' l => ?_) fun b j a a' =>
      ⟨fun h => ?_, fun h => h.elim⟩
    · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (key χ' (comp_eq_some hi h) h l).symm
    · exact (not_before_of_forall χ' (i := (0 : Fin 1))
        (fun _ => Subsingleton.elim (α := Fin 1) _ _) h).elim

/-- A pair of colours with two clusters is not known by its members. -/
theorem not_surjective_splitPositions :
    ¬ Function.Surjective fun (x : splitPositions.{u}.toFunctor.obj
      ⟨FinPtd.of 2, fun _ => apart true⟩) i => splitPositions.toFunctor.map (inert _ i) x := by
  intro H
  obtain ⟨x, hx⟩ := H fun _ => ⟨⟨fun _ => some (0 : Fin 1)⟩, fun _ _ =>
    ⟨(0 : Fin 2), (1 : Fin 2), fun h : (0 : Fin 2) = 1 => absurd h (by decide)⟩⟩
  have key : ∀ i : Fin 2, x.1.down (0 : Fin 1) = some i := fun i => by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1
      (congrFun (congrArg (fun z => ULift.down (Subtype.val z)) (congrFun hx i)) (0 : Fin 1))
    obtain rfl : a = i := (inert_index_eq_some (Y := ⟨FinPtd.of.{u} 2, fun _ => apart true⟩)).1 h
    exact ha
  exact absurd (Option.some_injective (Fin 2) ((key 0).symm.trans (key 1))) (by decide)

end

open HeckeActionOperad ConstantAction OrderedMonoidModule

/-! ### What an action does -/

section

variable {A R : SSet.{u + 1}} {p : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qR : R ⟶ nerve FactorisationOperad.{u + 1}} {c : A ⟶ R} {U : ℕ → R _⦋0⦌ → Prop}

/-- An object over a tuple of colours is a tuple of objects over its colours. -/
theorem exists_isEquivalence_members (H : IsHeckeAction.Laws p qR c U)
    (P : FactorisationOperad.{u + 1}) :
    ∃ F : ∀ i, (fibre qR (nerveEquiv.symm P) : SSet.{u + 1}) ⟶
        fibre qR (nerveEquiv.symm (FactorisationOperad.Sanity.one (P.colour i))),
      (∀ i, IsAssociatedFunctor qR
        (nerve.edgeMk (FactorisationOperad.Sanity.inert P i)) (F i)) ∧ IsEquivalence (Pi.lift F) :=
  H.segal_colours _ (isOperatorTuple_inert P)

/-- The colour is forgotten and does not act. -/
abbrev forgetHecke (n : ℕ) : heckeObject.{u + 1} n ⟶ moduleObject 0 :=
  ofPoints (forgetColour n) id

/-- An object over a Hecke colour beside the module is a colour and an object over the module. -/
theorem exists_isEquivalence_pair (H : IsHeckeAction.Laws p qR c U) (n : ℕ) :
    ∃ F : (fibre p (nerveEquiv.symm (heckeObject.{u + 1} n)) : SSet.{u + 1}) ⟶
        fibre p (nerveEquiv.symm (moduleObject.{u + 1} 0)),
      IsAssociatedFunctor p (nerve.edgeMk (forgetHecke n)) F ∧
        IsEquivalence (lift (fibreMapOver (nerveMap algebraPart) c H.colours_comp _) F) := by
  obtain ⟨C, qC, scalars, h, hC, -, seg⟩ := H.segal
  obtain ⟨F, hF, hE⟩ := seg (forgetHecke n) (fun _ => rfl) (fun i => Fin.elim0 i)
    Function.bijective_id
  have := H.isCoCartesianFibration.1
  have := H.isCoCartesianFibration_colours.1
  have := quasicategory_fibre p (nerveEquiv.symm (moduleObject.{u + 1} 0))
  have := quasicategory_fibre qR ((nerveMap algebraPart).app _
    (nerveEquiv.symm (heckeObject.{u + 1} n)))
  obtain ⟨t, hT⟩ := exists_vertex_fibre_zero hC (v := (nerveMap scalarPart).app _
    (nerveEquiv.symm (heckeObject.{u + 1} n))) (ComposableArrows.ext₀ rfl)
  exact ⟨F, hF, isEquivalence_lift_of_forall hE t hT⟩

/-- **Colours act**: there is a functor that takes a colour with `n + 1` labels and an object over
the module to an object over the module with these labels, and it is the functor of `heckeMap n`. -/
theorem exists_action (H : IsHeckeAction.Laws p qR c U) (n : ℕ) :
    ∃ (act : (fibre qR ((nerveMap algebraPart).app _ (nerveEquiv.symm (heckeObject.{u + 1} n))) :
          SSet.{u + 1}) ⊗ (fibre p (nerveEquiv.symm (moduleObject.{u + 1} 0)) : SSet.{u + 1}) ⟶
        fibre p (nerveEquiv.symm (moduleObject.{u + 1} (n + 1))))
      (F : (fibre p (nerveEquiv.symm (heckeObject.{u + 1} n)) : SSet.{u + 1}) ⟶
        fibre p (nerveEquiv.symm (moduleObject.{u + 1} 0))),
      IsAssociatedFunctor p (nerve.edgeMk (forgetHecke n)) F ∧
        ∀ T, IsAssociatedFunctor p (nerve.edgeMk (heckeMap.{u + 1} n)) T →
          AreNaturallyEquivalent
            (lift (fibreMapOver (nerveMap algebraPart) c H.colours_comp _) F ≫ act) T := by
  obtain ⟨F, hF, -, -, r, h, -⟩ := exists_isEquivalence_pair H n
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration H.isCoCartesianFibration
    (nerve.edgeMk (heckeMap.{u + 1} n))
  have := H.isCoCartesianFibration.1
  have := quasicategory_fibre p (nerveEquiv.symm (moduleObject.{u + 1} (n + 1)))
  refine ⟨r ≫ T, F, hF, fun T' hT' => ?_⟩
  have h' := h.comp_right T
  rw [Category.assoc, Category.id_comp] at h'
  exact h'.symm.trans (hT.areNaturallyEquivalent H.isCoCartesianFibration rfl hT')

/-- The colours with `n + 1` labels. -/
def coloursWith (qR : R ⟶ nerve FactorisationOperad.{u + 1}) (n : ℕ) : SSet.{u + 1} :=
  fibre qR ((nerveMap algebraPart).app _ (nerveEquiv.symm (heckeObject n)))

/-- The objects over the module with `n` labels. -/
def objectsWith (p : A ⟶ nerve HeckeActionOperad.{u + 1}) (n : ℕ) : SSet.{u + 1} :=
  fibre p (nerveEquiv.symm (moduleObject n))

/-- The functor `act` acts as the operations do: at the colour and the object over the module that
make up an object over `heckeObject n`, it is the value of `heckeMap n` at that object. -/
def ActsByHeckeMap (h : c ≫ qR = p ≫ nerveMap algebraPart) {n : ℕ}
    (act : coloursWith qR n ⊗ objectsWith p 0 ⟶ objectsWith p (n + 1)) : Prop :=
  ∀ F T, IsAssociatedFunctor p (nerve.edgeMk (forgetHecke n)) F →
    IsAssociatedFunctor p (nerve.edgeMk (heckeMap n)) T →
      AreNaturallyEquivalent (lift (fibreMapOver (nerveMap algebraPart) c h _) F ≫ act) T

/-- Colours with `n + 1` labels act on objects over the module, and in one way only. -/
theorem exists_actsByHeckeMap (H : IsHeckeAction.Laws p qR c U) (n : ℕ) :
    ∃ act, ActsByHeckeMap H.colours_comp (n := n) act ∧
      ∀ act', ActsByHeckeMap H.colours_comp act' → AreNaturallyEquivalent act act' := by
  obtain ⟨act, F, hF, h⟩ := exists_action H n
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_pair H n
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration H.isCoCartesianFibration
    (nerve.edgeMk (heckeMap.{u + 1} n))
  have := H.isCoCartesianFibration.1
  have := quasicategory_fibre p (nerveEquiv.symm (moduleObject.{u + 1} 0))
  have := quasicategory_fibre p (nerveEquiv.symm (moduleObject.{u + 1} (n + 1)))
  have : (objectsWith p (n + 1)).Quasicategory := this
  have acts : ActsByHeckeMap H.colours_comp act := fun F' T' hF' hT' =>
    (((hF'.areNaturallyEquivalent H.isCoCartesianFibration rfl hF).lift _).comp_right act).trans
      (h T' hT')
  exact ⟨act, acts, fun act' acts' =>
    hE'.cancel_left ((acts E T hE hT).trans (acts' E T hE hT).symm)⟩

/-- **Acting twice is acting by the convolution.** -/
theorem associatedFunctorsCommute_convolve (H : IsHeckeAction.Laws p qR c U) (n m : ℕ) :
    AssociatedFunctorsCommute p (nerve.edgeMk (convolveMap n m))
      (nerve.edgeMk (heckeMap (n + m + 1))) (nerve.edgeMk (actFirstMap n m))
      (nerve.edgeMk (actSecondMap n m)) :=
  LanglandsSpectral.associatedFunctorsCommute_convolve H.isCoCartesianFibration n m

end

/-! ### Modules over a symmetric monoidal infinity-category -/

variable {V M : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit} {r : M ⟶ V}

/-- A module over a symmetric monoidal infinity-category is a Hecke action, whatever the labels. -/
theorem isHeckeAction_of_isCommutativeModule (H : IsCommutativeModule q s r)
    {U : ℕ → (colours q) _⦋0⦌ → Prop}
    (hU : ∀ (n : ℕ) (v : (colours q) _⦋0⦌), U n v →
      (coloursBase q).app _ v = nerveEquiv.symm (heckeObject.{u + 1} n).points)
    (hU' : IsUnitalAt (objectsBase s) (toColours H.comp_eq) U) :
    IsHeckeAction.Laws (objectsBase s) (coloursBase q) (toColours H.comp_eq) U :=
  have hV := H.isSymmetricMonoidal
  ⟨toColours_comp H.comp_eq,
    isIsofibration_lift H.comp_eq hV.isCoCartesianFibration.1 H.isIsofibration,
    isCoCartesianFibration_colours hV.isCoCartesianFibration, segal_colours hV.segal,
    isCoCartesianFibration_objects H.isCoCartesianFibration,
    isCoCartesianEdge_toColours H.comp_eq H.isCoCartesianFibration H.isCoCartesianEdge_map,
    segal_objects H.comp_eq H.segal, hU, hU'⟩

/-- A family in which the labels play no part is a Hecke action only if it is a module. -/
theorem isCommutativeModule_of_isHeckeAction (h : r ≫ q = s ≫ NMarked.collapse)
    {U : ℕ → (colours q) _⦋0⦌ → Prop}
    (H : IsHeckeAction.Laws (objectsBase s) (coloursBase q) (toColours h) U) :
    IsCommutativeModule q s r := by
  have sqV := isPullback_liftSection q colourPositions _ nerveMap_baseColours_comp.{u}
  have sqM := isPullback_liftSection s actingPositions _ nerveMap_baseActions_comp.{u}
  have hq : IsCoCartesianFibration q := H.isCoCartesianFibration_colours.of_isPullback sqV
  have hs : IsCoCartesianFibration s := H.isCoCartesianFibration.of_isPullback sqM
  refine ⟨⟨hq, fun n => ?_⟩, h, ?_, hs, fun e he => ?_, fun n => ?_⟩
  · obtain ⟨F, hF, hE⟩ := H.segal_colours (P := baseColours.obj (FinPtd.of.{u + 1} n))
      (fun i => baseColours.map (FinPtd.rho.{u + 1} n i)) (isOperatorTuple_baseColours n)
    exact exists_isAssociatedFunctor_of_isPullback_of_eq sqV (fun i => NFin.rho n i)
      (fun i => nerve.edgeMk (baseColours.map (FinPtd.rho n i)))
      (fun i => CategoryTheory.nerveMap_app_mk₁ _ _)
      (ComposableArrows.ext₀ rfl) (fun i => ComposableArrows.ext₀ rfl) F hF hE
  · have := (hq.of_isPullback
      (IsPullback.of_hasPullback q (NMarked.collapse.{u + 1} (ι := Unit)))).1
    have : Quasicategory (NMarked.{u + 1} Unit) :=
      inferInstanceAs (Quasicategory (nerve (MarkedFin.{u + 1} Unit)))
    have : Quasicategory (pullback q (NMarked.collapse.{u + 1} (ι := Unit))) :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    exact H.isIsofibration.of_isPullback (isPullback_liftSection_lift h)
  · have h₁ := H.isCoCartesianEdge_colours _ (IsCoCartesianEdge.of_isPullback
      (IsPullback.of_hasPullback s actingPositions.{u}) ((fst_app_liftSection s actingPositions _
        nerveMap_baseActions_comp.{u} e).symm ▸ he))
    have h₂ := (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
      (IsPullback.of_hasPullback q colourPositions.{u}) _).2 h₁
    refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_) h₂
    exact (congrArg ((pullback.fst q colourPositions).app _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (liftSection_toColours h) (op ⦋1⦌)) e)).trans
        (fst_app_liftSection _ _ _ _ _)
  · obtain ⟨C, qC, c, hc, hC, -, seg⟩ := H.segal
    have seg' : ∀ {X Y : HeckeActionOperad.{u + 1}} (_ : Y = moduleObject 1) (f : X ⟶ Y),
        (∀ a, f.act a = none) → (∀ i, f.scalars i ≠ .marked ()) → Function.Bijective f.label →
        ∃ F : (fibre (objectsBase s) (nerveEquiv.symm X) : SSet.{u + 1}) ⟶
            fibre (objectsBase s) (nerveEquiv.symm Y),
          IsAssociatedFunctor (objectsBase s) (nerve.edgeMk f) F ∧ IsEquivalence
            (lift (fibreMapOver (nerveMap algebraPart) (toColours h)
              H.colours_comp _) (lift (fibreMapOver (nerveMap scalarPart) c hc _) F)) := by
      rintro X _ rfl f h₁ h₂ h₃
      exact seg f h₁ h₂ h₃
    let b : MarkedFin.of.{u + 1} (ι := Unit) n ⟶ MarkedFin.of 0 := fun _ => MarkedPos.base
    have h₀ : baseTuple.{u + 1} (MarkedFin.of 0) = moduleObject 1 :=
      congrArg (fun c : Fin 0 → FactorisationColour.{u + 1} =>
        (⟨⟨FinPtd.of 0, c⟩, MarkedFin.of 0, 1⟩ : HeckeActionOperad.{u + 1}))
          (funext fun a => a.elim0)
    obtain ⟨F, hF, hE⟩ := seg' h₀ (baseOperation b) (fun _ => rfl) (fun i => Fin.elim0 i)
      Function.bijective_id
    obtain ⟨e, e', he, he', hF'⟩ := exists_isAssociatedFunctor_of_isPullback_named sqM
      (NMarked.forgetEdge Unit n) (nerve.edgeMk (baseOperation b)) (ComposableArrows.ext₀ rfl)
      (ComposableArrows.ext₀ rfl) (CategoryTheory.nerveMap_app_mk₁ _ _) hF
    refine ⟨_, hF', ?_⟩
    obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sqV
      (s := NMarked.collapse.app _ (NMarked.pt.{u + 1} (ι := Unit) n))
      (v := (nerveMap algebraPart).app _ (nerveEquiv.symm (baseTuple.{u + 1} (MarkedFin.of n))))
      (ComposableArrows.ext₀ rfl)
    have := H.isCoCartesianFibration.1
    have := H.isCoCartesianFibration_colours.1
    have := quasicategory_fibre (objectsBase s)
      (nerveEquiv.symm (baseTuple.{u + 1} (MarkedFin.of 0)))
    have := quasicategory_fibre (coloursBase q)
      ((nerveMap algebraPart).app _ (nerveEquiv.symm (baseTuple.{u + 1} (MarkedFin.of n))))
    obtain ⟨t, hT⟩ : ∃ _ : (fibre qC ((nerveMap scalarPart).app _ (nerveEquiv.symm
        (baseTuple.{u + 1} (MarkedFin.of n)))) : SSet.{u + 1}) _⦋0⦌,
        ∀ {W : SSet.{u + 1}} (f g : W ⟶ fibre qC ((nerveMap scalarPart).app _ (nerveEquiv.symm
          (baseTuple.{u + 1} (MarkedFin.of n))))), AreNaturallyEquivalent f g :=
      exists_vertex_fibre_zero hC (ComposableArrows.ext₀ rfl)
    have hE' := isEquivalence_lift_of_forall hE t hT
    have key : fibreMapOver NMarked.collapse r h (NMarked.pt n) =
        e.hom ≫ fibreMapOver (nerveMap algebraPart) (toColours h) H.colours_comp _ ≫ e₁.inv := by
      refine Eq.trans ((Iso.eq_comp_inv e₁).2 ((cancel_mono (fibre _ _).ι).1 ?_))
        (Category.assoc _ _ _)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he₁).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fibreMapOver_ι _ _ _ _)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (liftSection_toColours h).symm).trans
            ?_)))))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toColours h)
        he.symm).trans ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·)
          (fibreMapOver_ι _ _ _ _).symm).trans (Category.assoc _ _ _).symm)))
    have := hE'.iso_comp_iso e (tensorIso e₁.symm e'.symm)
    refine Eq.mpr (congrArg IsEquivalence
      ((congrArg (fun φ => lift φ (e.hom ≫ F ≫ e'.inv)) key).trans ?_)) this
    exact ((congrArg (e.hom ≫ ·) (lift_map _ _ _ _)).trans (comp_lift _ _ _)).symm

/-- **Back to modules.**  A family in which the labels play no part is a Hecke action exactly when
it is a module over a symmetric monoidal infinity-category, whose units act by pullback. -/
theorem isHeckeAction_iff_isCommutativeModule (h : r ≫ q = s ≫ NMarked.collapse) :
    IsHeckeAction.Laws (objectsBase s) (coloursBase q) (toColours h) (IsUnitColour q) ↔
      IsCommutativeModule q s r :=
  ⟨isCommutativeModule_of_isHeckeAction h, fun H =>
    isHeckeAction_of_isCommutativeModule H (fun _ _ hv => hv.1) (isUnitalAt_isUnitColour H)⟩

/-- The same without named units. -/
theorem isHeckeAction_iff_isCommutativeModule_of_noUnits (h : r ≫ q = s ≫ NMarked.collapse) :
    IsHeckeAction.Laws (objectsBase s) (coloursBase q) (toColours h) (fun _ _ => False) ↔
      IsCommutativeModule q s r :=
  ⟨isCommutativeModule_of_isHeckeAction h, fun H =>
    isHeckeAction_of_isCommutativeModule H (fun _ _ hv => hv.elim) fun _ _ hv => hv.elim⟩

/-! ### Examples -/

/-- Every symmetric monoidal infinity-category acts on itself. -/
theorem isHeckeAction_selfModule (hq : IsSymmetricMonoidal q) :
    IsHeckeAction.Laws (objectsBase (selfModule.toBase q)) (coloursBase q)
      (toColours (CommutativeModuleSanity.selfModule_comp q)) (IsUnitColour q) :=
  (isHeckeAction_iff_isCommutativeModule _).2
    (CommutativeModuleSanity.isCommutativeModule_selfModule hq)

/-- An ordered commutative monoid acts on itself by multiplication. -/
theorem isHeckeAction_monoid (G : Type (u + 1)) [CommMonoid G] [PartialOrder G] [MulLeftMono G] :
    IsHeckeAction.Laws (objectsBase (toBase G)) (coloursBase (proj G))
      (toColours (OrderedElementsModule.nerveMap_toOrdered_comp (forgetMap G)))
      (IsUnitColour (proj G)) :=
  (isHeckeAction_iff_isCommutativeModule _).2 (isCommutativeModule G)

/-- The one point acts trivially on every partial order. -/
theorem isHeckeAction_trivialAction (L : Type (u + 1)) [PartialOrder L] :
    IsHeckeAction.Laws
      (objectsBase (nerveMap (OrderedElements.π (FurtherNotions.TrivialAction.families L))))
      (coloursBase (nerveMap (OrderedElements.π FurtherNotions.TrivialAction.points.{u + 1})))
      (toColours
        (OrderedElementsModule.nerveMap_toOrdered_comp (FurtherNotions.TrivialAction.toPoints L)))
      (IsUnitColour (nerveMap (OrderedElements.π FurtherNotions.TrivialAction.points.{u + 1}))) :=
  (isHeckeAction_iff_isCommutativeModule _).2
    (CommutativeModuleSanity.isCommutativeModule_trivialAction L)

/-- Colours that act on anything also act on one object. -/
theorem isHeckeAction_oneObject {A R : SSet.{u + 1}} {p : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {qR : R ⟶ nerve FactorisationOperad.{u + 1}} {c : A ⟶ R} {U : ℕ → R _⦋0⦌ → Prop}
    (H : IsHeckeAction.Laws p qR c U) :
    IsHeckeAction.Laws (oneObject qR) qR (pullback.fst _ _) U := by
  have hR := H.isCoCartesianFibration_colours
  obtain ⟨F, -, hE⟩ := H.segal_colours (P := (moduleObject.{u + 1} 0).points)
    (fun i : Fin 0 => i.elim0) fun i : Fin 0 => i.elim0
  have h₀ := fun {W : SSet.{u + 1}} f g => areNaturallyEquivalent_fibre_empty (W := W) hE f g
  have hc := fun e => Straightening.isCoCartesianEdge_app_iff_of_isPullback hR
    (IsPullback.of_hasPullback qR (nerveMap algebraPart)) e
  exact ⟨pullback.condition, isIsofibration_oneObject hR, hR, H.segal_colours,
    hR.of_isPullback (IsPullback.of_hasPullback _ _), fun e he => (hc e).2 he,
    ⟨NFin, 𝟙 _, _, Category.comp_id _, inferInstance, fun _ _ => isCoCartesianEdge_id _,
      fun f _ _ _ => segal_oneObject hR h₀ f⟩, H.colour_of_units, isUnitalAt_oneObject hR h₀ U⟩

/-- The labels of the module are sets on which colours and scalars act trivially. -/
theorem isHeckeAction_labels :
    IsHeckeAction.Laws (nerveMap (CategoryOfElements.π labels.{u + 1}))
      (𝟙 (nerve FactorisationOperad.{u + 1}))
      (nerveMap (CategoryOfElements.π labels) ≫ nerveMap algebraPart) fun _ _ => False := by
  refine ⟨Category.comp_id _, isIsofibration_lift_id (isCoCartesianFibration_nerveMap_π _),
    isCoCartesianFibration_id _, fun f _ => segal_id f, isCoCartesianFibration_nerveMap_π _,
    fun _ _ => isCoCartesianEdge_id _,
    ⟨NFin, 𝟙 _, nerveMap (CategoryOfElements.π labels) ≫ nerveMap scalarPart,
      Category.comp_id _, inferInstance, fun _ _ => isCoCartesianEdge_id _,
      fun {X n} f _ _ hf => ⟨_, isAssociatedFunctor_fibreElementsMap labels f, ?_⟩⟩,
    fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  have := (isCoCartesianFibration_nerveMap_π labels.{u + 1}).1
  have := quasicategory_fibre (nerveMap (CategoryOfElements.π labels.{u + 1}))
    (nerveEquiv.symm X)
  have := isIso_fibreElementsMap labels f
    ((Equiv.ulift.symm.bijective.comp hf).comp Equiv.ulift.bijective)
  have : Mono (𝟙 NFin.{u + 1}) := inferInstance
  exact isEquivalence_lift_lift _ _ _ (hom_fibre_ext_of_mono (𝟙 _))
    (hom_fibre_ext_of_mono (𝟙 NFin.{u + 1}))

/-- A module over scalars alone is an action in which no colour has an effect. -/
theorem isHeckeAction_scalars (H : IsCommutativeModule q s r) :
    IsHeckeAction.Laws (scaledBase s) (𝟙 (nerve FactorisationOperad.{u + 1}))
      (scaledBase s ≫ nerveMap algebraPart) fun _ _ => False :=
  ⟨Category.comp_id _,
    isIsofibration_lift_id (isCoCartesianFibration_scaled H.isCoCartesianFibration),
    isCoCartesianFibration_id _, fun f _ => segal_id f,
    isCoCartesianFibration_scaled H.isCoCartesianFibration, fun _ _ => isCoCartesianEdge_id _,
    ⟨V, q, _, toScalars_comp H.comp_eq, H.isSymmetricMonoidal,
      isCoCartesianEdge_toScalars H.isCoCartesianFibration H.isCoCartesianEdge_map,
      fun f _ hf _ => segal_scaled H.comp_eq H.segal f hf⟩,
    fun _ _ h => h.elim, fun _ _ h => h.elim⟩

/-! ### Actions on sets -/

/-- Sets on which no colour acts are a Hecke action only if an element over a tuple is a tuple of
scalars and an element over the module. -/
theorem exists_scalars_of_isHeckeAction (E : HeckeActionOperad.{u + 1} ⥤ Type (u + 1))
    {U : ℕ → (nerve FactorisationOperad.{u + 1}) _⦋0⦌ → Prop}
    (H : IsHeckeAction.Laws (nerveMap (CategoryOfElements.π E))
      (𝟙 (nerve FactorisationOperad.{u + 1}))
      (nerveMap (CategoryOfElements.π E) ≫ nerveMap algebraPart) U) :
    ∃ S : Type (u + 1), ∀ {X : HeckeActionOperad.{u + 1}} {n : ℕ} (f : X ⟶ moduleObject n),
      (∀ a, f.act a = none) → (∀ i, f.scalars i ≠ .marked ()) → Function.Bijective f.label →
        ∃ e : E.obj X → Fin X.scalars.card → S, Function.Bijective fun x => (e x, E.map f x) := by
  obtain ⟨C, qC, sc, h, hC, -, seg⟩ := H.segal
  have := hC.isCoCartesianFibration.1
  have := quasicategory_fibre qC (NFin.pt 1)
  refine ⟨Quotient (pointClasses (fibre qC (NFin.pt 1) : SSet.{u + 1})),
    fun {X n} f hact hs hl => ?_⟩
  obtain ⟨F, hF, hE⟩ := seg f hact hs hl
  refine exists_scalars E hC h f ?_ (hom_fibre_ext_of_mono _) hF hE
  exact ⟨(nerveMap algebraPart).app _ (nerveEquiv.symm X), (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-! ### Families that are no actions -/

/-- The colours are monoidal: pointed maps out of `{*, 1}`, whose squares do not decompose, do not
act, not even on one object. -/
theorem not_isHeckeAction_points :
    ¬ IsHeckeAction.Laws
      (objectsBase (nerveMap (CategoryOfElements.π
        (MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u + 1}))))
      (coloursBase (nerveMap (CategoryOfElements.π ElementsModule.pointMaps.{u + 1})))
      (toColours (ElementsModule.nerveMap_toElements_comp
        (𝟙 (MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u + 1})))) fun _ _ => False := fun h =>
  CommutativeModuleSanity.not_isCommutativeModule_points
    (isCommutativeModule_of_isHeckeAction _ h)

/-- Colours with several labels are monoidal too: a choice of at most one colour with several
clusters, which is none among colours with one label, does not act. -/
theorem not_isHeckeAction_splitPositions {A : SSet.{u + 1}}
    {p : A ⟶ nerve HeckeActionOperad.{u + 1}} {c : A ⟶ _} {U : ℕ → _ → Prop} :
    ¬ IsHeckeAction.Laws p (nerveMap (CategoryOfElements.π splitPositions.{u + 1}.toFunctor)) c U :=
  fun H => by
    obtain ⟨F, hF, hE⟩ := exists_isEquivalence_members H
      ⟨FinPtd.of 2, fun _ => FactorisationOperad.Sanity.apart true⟩
    exact not_surjective_splitPositions (bijective_of_isEquivalence_pi_lift _ _ F hF hE).2

/-- An object over a tuple is one over its colours and one over the module: pointed maps out of
`{*, 1}` are not acted on by the one point. -/
theorem not_isHeckeAction_pointMapsOverPoint :
    ¬ IsHeckeAction.Laws
      (objectsBase (nerveMap (CategoryOfElements.π
        (MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u + 1}))))
      (coloursBase (nerveMap (CategoryOfElements.π
        ((Functor.const FinPtd.{u + 1}).obj PUnit.{u + 2}))))
      (toColours (ElementsModule.nerveMap_toElements_comp
        (ElementsModule.toPoint (MarkedFin.collapse ⋙ ElementsModule.pointMaps.{u + 1}))))
      fun _ _ => False := fun h =>
  CommutativeModuleSanity.not_isCommutativeModule_pointMapsOverPoint
    (isCommutativeModule_of_isHeckeAction _ h)

/-- Labels of the module with a colour or none are no action: they are not known by the label and
the colours. -/
theorem not_isHeckeAction_labelledPoints :
    ¬ IsHeckeAction.Laws (nerveMap (CategoryOfElements.π (FunctorToTypes.prod labels.{u + 1}
        (algebraPart ⋙ FactorisationOperad.toFinPtd ⋙ ElementsModule.pointMaps))))
      (𝟙 (nerve FactorisationOperad.{u + 1}))
      (nerveMap (CategoryOfElements.π _) ≫ nerveMap algebraPart) fun _ _ => False := fun H => by
  obtain ⟨S, hS⟩ := exists_scalars_of_isHeckeAction _ H
  let X : HeckeActionOperad.{u + 1} := ⟨(heckeObject 0).points, MarkedFin.of 0, 1⟩
  let f : X ⟶ moduleObject 1 := ofPoints (forgetColour 0) id
  obtain ⟨e, he, -⟩ := hS f (fun _ => rfl) (fun i => Fin.elim0 i) Function.bijective_id
  let x (c : Option (Fin 1)) : (FunctorToTypes.prod labels.{u + 1}
      (algebraPart ⋙ FactorisationOperad.toFinPtd ⋙ ElementsModule.pointMaps)).obj X :=
    ⟨⟨(0 : Fin 1)⟩, ⟨fun _ => c⟩⟩
  have h : x none = x (some 0) := he (Prod.ext (funext fun i : Fin 0 => i.elim0) rfl)
  exact nomatch congrFun (congrArg (fun z => ULift.down (Prod.snd z)) h) 0

/-- Scalars with a chosen one or none are no action: pairs of scalars are not known by their
members. -/
theorem not_isHeckeAction_scalarPoints :
    ¬ IsHeckeAction.Laws
      (nerveMap (CategoryOfElements.π (scalarPart.{u + 1} ⋙ ElementsModule.pointMaps)))
      (𝟙 (nerve FactorisationOperad.{u + 1}))
      (nerveMap (CategoryOfElements.π _) ≫ nerveMap algebraPart) fun _ _ => False := fun H => by
  obtain ⟨S, hS⟩ := exists_scalars_of_isHeckeAction _ H
  have card : ∀ n : ℕ, Nat.card S ^ n = n + 1 := fun n => by
    obtain ⟨e, he⟩ := hS (forgetScalars n) (fun a : Fin 0 => a.elim0) (fun _ h => nomatch h)
      Function.bijective_id
    have h := Nat.card_congr (Equiv.ofBijective _ he)
    change Nat.card (ULift.{u + 1} (Fin 1 → Option (Fin n))) =
      Nat.card ((Fin n → S) × ULift.{u + 1} (Fin 1 → Option (Fin 0))) at h
    simpa [Nat.card_fun] using h.symm
  have h₁ := card 1
  have h₂ := card 2
  rw [pow_one] at h₁
  rw [h₁] at h₂
  exact absurd h₂ (by decide)

/-- Every operation has a functor, also the Hecke operation: a family in which colours can be
forgotten but none can act is no action. -/
theorem not_isHeckeAction_idle :
    ¬ IsHeckeAction.Laws (objectsBase idle.{u + 1}) (coloursBase (𝟙 NFin.{u + 1}))
      (toColours idle_comp) fun _ _ => False := fun h =>
  not_isCoCartesianFibration_idle (isCommutativeModule_of_isHeckeAction _ h).isCoCartesianFibration

/-- Objects can be carried along isomorphisms of their colours: a module with one object whose
colours have other isomorphic ones is no action. -/
theorem not_isHeckeAction_rigid :
    ¬ IsHeckeAction.Laws (objectsBase (𝟙 (NMarked.{u + 1} Unit)))
      (coloursBase (FurtherTheory.CodiscreteTarget.proj (ULift.{u + 1} Bool)))
      (toColours rigid_comp) fun _ _ => False := fun h =>
  not_isIsofibration_lift_rigid (isCommutativeModule_of_isHeckeAction _ h).isIsofibration

/-! ### Units -/

/-- The value of an object of a family in partial orders is its image. -/
theorem fst_app_of_isTransportAlong {A : MarkedFin.{u + 1} Unit ⥤ PartOrd.{u + 1}}
    {D : SSet.{u + 1}} {i : D ⟶ objects (nerveMap (OrderedElements.π A))}
    {X Y : HeckeActionOperad.{u + 1}} {f : X ⟶ Y}
    {F : D ⟶ fibre (objectsBase (nerveMap (OrderedElements.π A))) (nerveEquiv.symm Y)}
    (hF : IsTransportAlong (objectsBase (nerveMap (OrderedElements.π A))) i
      (ComposableArrows.mk₁ f) F) (x : D _⦋0⦌) (a : A.obj (actingPoints.obj X))
    (hx : (pullback.fst _ actingPositions).app _ (i.app _ x) =
      nerveEquiv.symm (⟨_, a⟩ : OrderedElements A)) :
    (pullback.fst _ actingPositions).app _ (F.app _ x).1 =
      nerveEquiv.symm (⟨_, A.map (actingPoints.map f) a⟩ : OrderedElements A) := by
  obtain ⟨h, h₁, hc, h₂, h₃⟩ := hF
  let s := nerveMap (OrderedElements.π A)
  have hs := OrderedElements.isCoCartesianFibration_nerveMap_π A
  have sq := IsPullback.of_hasPullback s actingPositions.{u}
  let e : (objects s) _⦋1⦌ := SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h)
  have he : (objectsBase s).app _ e = ComposableArrows.mk₁ f := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, h₁, lift_snd_assoc, Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  have d₁ : (objects s).δ 1 e = i.app _ x :=
    (δ_one_component h x).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) x)
  have d₀ : (objects s).δ 0 e = (F.app _ x).1 :=
    (δ_zero_component h x).trans (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ _) x)
  let e' : (nerve (OrderedElements A)) _⦋1⦌ := (pullback.fst s actingPositions).app _ e
  have hb : s.app _ e' = ComposableArrows.mk₁ (actingPoints.map f) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := s) (g := actingPositions)) _) e).trans
        ((congrArg (actingPositions.app _) he).trans (CategoryTheory.nerveMap_app_mk₁ _ _))
  have h0 : (nerve (OrderedElements A)).δ 1 e' = nerveEquiv.symm ⟨_, a⟩ :=
    (δ_naturality_apply (pullback.fst s actingPositions) 1 e).symm.trans
      ((congrArg ((pullback.fst s actingPositions).app _) d₁).trans hx)
  have he' : IsCoCartesianEdge s e' :=
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hs sq e).2
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_objects hs) _).2
        (hc x))
  refine (congrArg ((pullback.fst s actingPositions).app _) d₀.symm).trans
    ((δ_naturality_apply (pullback.fst s actingPositions) 0 e).trans ?_)
  change (nerve (OrderedElements A)).δ 0 e' = _
  generalize e' = w at hb h0 he'
  obtain ⟨⟨b, a'⟩, ⟨b', y⟩, k, rfl⟩ := ComposableArrows.mk₁_surjective w
  have hk := (OrderedElements.isCoCartesianEdge_iff A k).1 he'
  replace hb := (CategoryTheory.nerveMap_app_mk₁ (OrderedElements.π A) k).symm.trans hb
  replace h0 : (⟨b, a'⟩ : OrderedElements A) = ⟨_, a⟩ :=
    congrArg (fun w : ComposableArrows (OrderedElements A) 0 => w.obj 0) h0
  cases h0
  obtain rfl : b' = actingPoints.obj Y :=
    congrArg (fun w : ComposableArrows (MarkedFin.{u + 1} Unit) 1 => w.obj 1) hb
  obtain ⟨k, hk'⟩ := k
  obtain rfl : k = actingPoints.map f := eq_of_heq (congr_arg_heq
    (fun w : ComposableArrows (MarkedFin.{u + 1} Unit) 1 => w.hom) hb)
  obtain rfl : A.map (actingPoints.map f) a = y := hk
  exact ComposableArrows.ext₀ rfl

/-- A colour acts as it is multiplied: only the unit of a monoid is a unit.  With all elements
called units, a monoid with another element is no action. -/
theorem not_isHeckeAction_allUnits (G : Type (u + 1)) [CommMonoid G] [PartialOrder G]
    [MulLeftMono G] [Nontrivial G] :
    ¬ IsHeckeAction.Laws (objectsBase (toBase G)) (coloursBase (proj G))
      (toColours (OrderedElementsModule.nerveMap_toOrdered_comp (forgetMap G))) fun n v =>
        (coloursBase (proj G)).app _ v = nerveEquiv.symm (heckeObject.{u + 1} n).points := by
  intro H
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let A := actionFunctor G
  let a : A.obj (actingPoints.obj (heckeObject.{u + 1} 0)) :=
    fun i : Fin 2 => if i = 0 then g else 1
  have sq := IsPullback.of_hasPullback (toBase G) actingPositions.{u}
  obtain ⟨x, hx₁, hx₂⟩ : ∃ x : (objects (toBase G)) _⦋0⦌, (pullback.fst _ actingPositions).app _ x =
      nerveEquiv.symm (⟨_, a⟩ : OrderedElements A) ∧
        (objectsBase (toBase G)).app _ x = nerveEquiv.symm (heckeObject.{u + 1} 0) :=
    exists_app_of_isPullback sq _ _ (ComposableArrows.ext₀ rfl)
  let c := toColours (OrderedElementsModule.nerveMap_toOrdered_comp (forgetMap G))
  have hv : (coloursBase (proj G)).app _ (c.app _ x) =
      nerveEquiv.symm (heckeObject.{u + 1} 0).points := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toColours_comp
      (OrderedElementsModule.nerveMap_toOrdered_comp (forgetMap G))) (op ⦋0⦌)) x).trans ?_
    exact (congrArg ((nerveMap algebraPart).app (op ⦋0⦌)) hx₂).trans (ComposableArrows.ext₀ rfl)
  obtain ⟨F, F', hF, hF', hFF'⟩ := H.unit 0 _ hv
  let x' : (fibre ((fibre (objectsBase (toBase G))
      (ComposableArrows.mk₀ (heckeObject.{u + 1} 0))).ι ≫ c) (c.app _ x) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨⟨x, (vertex_mem_fibre_iff _ _ _).2 (hx₂.trans (ComposableArrows.ext₀ rfl))⟩,
      (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  have h := fst_app_of_isTransportAlong (Y := moduleObject 1) hF x' a hx₁
  have h' := fst_app_of_isTransportAlong (Y := moduleObject 1) hF' x' a hx₁
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq
    (s := nerveEquiv.symm (moduleObject.{u + 1} 1)) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  have hE : ∀ z : (fibre (objectsBase (toBase G)) (nerveEquiv.symm (moduleObject.{u + 1} 1)) :
      SSet.{u + 1}) _⦋0⦌, ((e.hom ≫ (fibre (toBase G) (NMarked.pt 0)).ι).app (op ⦋0⦌)) z =
        (pullback.fst (toBase G) actingPositions).app _ z.1 := fun z =>
    congrArg (fun φ => φ.app (op ⦋0⦌) z) he
  have hx : F ≫ e.hom = F' ≫ e.hom := by
    refine (cancel_mono (OrderedElements.fibreIso A (MarkedFin.of 0)).inv).1 ?_
    exact eq_of_areNaturallyEquivalent_nerve (J := OrderedElements.Fibre A (MarkedFin.of 0))
      (fun _ _ i => OrderedElements.Fibre.ext (le_antisymm i.hom.down i.inv.down))
      ((hFF'.comp_right e.hom).comp_right _)
  have key := (h.symm.trans ((hE _).symm.trans ((congrArg (fun φ => (φ.app (op ⦋0⦌) x').1) hx).trans
    (hE _)))).trans h'
  have key₁ : (⟨_, A.map (actingPoints.map (heckeMap.{u + 1} 0)) a⟩ : OrderedElements A) =
      ⟨_, A.map (actingPoints.map (projectionMap.{u + 1} 0)) a⟩ :=
    nerveEquiv.symm.injective key
  have h₁ : A.map (actingPoints.map (heckeMap.{u + 1} 0)) a (0 : Fin 1) = g := by
    have h : ∀ i : Fin (1 + 1), MarkedPos.keepMap (fun _ : Fin 1 => (MarkedPos.marked () :
        MarkedPos Unit 0)) i = some (0 : Fin 1) := fun i => by
      induction i using Fin.lastCases with
      | last => exact Fin.lastCases_last (motive := fun _ => Option (Fin 1))
      | cast i => exact Fin.lastCases_castSucc (motive := fun _ => Option (Fin 1)) i
    change ∏ i : Fin 2 with MarkedPos.keepMap (fun _ : Fin 1 => (MarkedPos.marked () :
      MarkedPos Unit 0)) i = some (0 : Fin 1), a i = g
    rw [Finset.filter_true_of_mem fun i _ => h i]
    exact (Fin.prod_univ_two _).trans (mul_one g)
  have key₂ : A.map (actingPoints.map (heckeMap.{u + 1} 0)) a =
      A.map (actingPoints.map (projectionMap.{u + 1} 0)) a :=
    eq_of_heq (OrderedElements.mk.inj key₁).2
  exact hg (h₁.symm.trans ((congrFun key₂ (0 : Fin 1)).trans (map_keepLast G 1 a)))

/-- A unit for `n` is a Hecke colour with `n + 1` labels: no other colours may be called one. -/
theorem not_isHeckeAction_misplacedUnits (G : Type (u + 1)) [CommMonoid G] [PartialOrder G]
    [MulLeftMono G] :
    ¬ IsHeckeAction.Laws (objectsBase (toBase G)) (coloursBase (proj G))
      (toColours (OrderedElementsModule.nerveMap_toOrdered_comp (forgetMap G))) fun n v =>
        (coloursBase (proj G)).app _ v ≠ nerveEquiv.symm (heckeObject.{u + 1} n).points := by
  intro H
  obtain ⟨v, -, hv⟩ := exists_app_of_isPullback (Δ := op ⦋0⦌)
    (IsPullback.of_hasPullback (proj G) colourPositions.{u})
    (nerveEquiv.symm (⟨FinPtd.of 0, fun i => i.elim0⟩ : OrderedElements (monoidFunctor G)))
    (nerveEquiv.symm (moduleObject.{u + 1} 0).points) (ComposableArrows.ext₀ rfl)
  have h : (coloursBase (proj G)).app _ v ≠ nerveEquiv.symm (heckeObject.{u + 1} 0).points :=
    fun h => Nat.zero_ne_one (congrArg (fun P : FactorisationOperad.{u + 1} => P.index.card)
      (nerveEquiv.symm.injective (hv.symm.trans h)))
  exact h (H.colour_of_units 0 v h)

/-! ### Actions on crystals on bundles -/

section HeckeFunctors

open DerivedGeometry GlobalFamilySanity

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ}
  {R : SSet.{u + 1}} {S : R ⟶ (automorphicFamily k H X : SSet.{u + 1})} {m n : ℕ}

variable (hχ S) in
/-- A simplex of objects on which the colours in `R` act. -/
abbrev Acted (m : ℕ) : Type (u + 1) :=
  (pullback (globalAutomorphicFamily.keepColours @χ hχ) S) _⦋m⦌

/-- The half-twisted crystals in it. -/
abbrev Acted.crystals (x : Acted hχ S m) : Simplex hχ m :=
  (pullback.fst (globalAutomorphicFamily.keepColours @χ hχ) S).app _ x

/-- At every bundle with a modification the map is one from the tensor product of two modules, which
restrict to those of the inputs, to a module that restricts to that of the output. -/
def IsFromPairs (f : SheafMap hχ) : Prop :=
  ∀ r (z : DgPoint hχ 0), z.operations = ComposableArrows.mk₀ (f.operation r) →
    ∃ (a b : (moduleFamily k) _⦋0⦌) (t : SSet.Edge a b),
      IsFromProduct t z.algebras 2 ∧ f.RestrictsToInputs r z a ∧ f.RestrictsToOutput r z b

/-- The Hecke map has two inputs, the colour and the module. -/
theorem card_inputsOver_heckeMap {σ : ComposableArrows HeckeActionOperad.{u + 1} 1}
    (hσ : σ = ComposableArrows.mk₁ (heckeMap n)) (r : Fin (toFinPtd.obj (σ.obj 1)).card) :
    (inputsOver (π := toFinPtd) σ r).card = 2 := by
  subst hσ
  obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

variable
  {q : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ nerve HeckeActionOperad.{u + 1}}
  {qR : R ⟶ nerve FactorisationOperad.{u + 1}}
  {colours : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ R}
  {units : ℕ → R _⦋0⦌ → Prop}

/-- **`S` fixes the action**: the family, its colours and their operations. -/
theorem eq_of_isHeckeAction
    {q' : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ nerve HeckeActionOperad.{u + 1}}
    {qR' : R ⟶ nerve FactorisationOperad.{u + 1}}
    {colours' : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ R}
    {units' : ℕ → R _⦋0⦌ → Prop} (h : IsHeckeAction q qR colours units)
    (h' : IsHeckeAction q' qR' colours' units') : q = q' ∧ qR = qR' ∧ colours = colours' :=
  ⟨h.1.trans h'.1.symm, h.2.2.1.symm.trans h'.2.2.1, h.2.1.trans h'.2.1.symm⟩

/-- **A colour acts through its crystal on the local Hecke stacks**, the one that `S` gives. -/
theorem crystals_colours (h : IsHeckeAction q qR colours units) (x : Acted hχ S m) :
    x.crystals.colours = S.app _ (colours.app _ x) := by
  obtain ⟨-, rfl, -⟩ := h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := globalAutomorphicFamily.keepColours @χ hχ) (g := S)) _) x

/-- **The Hecke functors of an action are those of the Hecke stack.** A colour `F` and a crystal `M`
on bundles have a value `G`, a crystal on bundles with `n + 1` points: at every bundle with a
modification at these points there is a map `h^*M ⊗ r^*F ⟶ h'^*G`, and `G` is universal with such
maps. -/
theorem exists_heckeFunctor (h : IsHeckeAction q qR colours units) {x : Acted hχ S 0}
    (hx : q.app _ x = nerveEquiv.symm (heckeObject n)) :
    ∃ (y : Acted hχ S 0) (e : SSet.Edge x y),
      q.app _ e.edge = ComposableArrows.mk₁ (heckeMap n) ∧ IsCoCartesianEdge q e.edge ∧
        IsFromPairs (Acted.crystals e.edge).toAny := by
  obtain ⟨e, hx', hq, he⟩ := h.isCoCartesianFibration.2 x (nerve.edgeMk (heckeMap n)).edge
    (Eq.trans (b := nerveEquiv.symm (heckeObject n)) (ComposableArrows.ext₀ rfl) hx.symm)
  refine ⟨_, SSet.Edge.mk e hx' rfl, hq, he, fun r z hz => ?_⟩
  rw [h.1] at hq
  obtain ⟨a, b, t, ht, h₁, h₂⟩ := exists_map_at (Acted.crystals e).toAny r z hz
  exact ⟨a, b, t, (card_inputsOver_heckeMap hq r) ▸ ht, h₁, h₂⟩

/-- **What is acted on are the half-twisted crystals on the stack of bundles**, for a connected
reductive group on a smooth projective curve. -/
theorem exists_isEquivalence_halfTwisted {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} {R : SSet.{u + 1}}
    {S : R ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {q : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ nerve HeckeActionOperad.{u + 1}}
    {qR : R ⟶ nerve FactorisationOperad.{u + 1}}
    {c : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ R} {U : ℕ → R _⦋0⦌ → Prop}
    (h : IsHeckeAction q qR c U) :
    ∃ F : (halfTwisted L : SSet.{u + 1}) ⟶ fibre q moduleVertex, IsEquivalence F := by
  obtain ⟨rfl, rfl, rfl, -, h⟩ := h
  have hE := isEquivalence_fromBunSheaves hH χ hχ
  let κ := globalAutomorphicFamily.keepColours χ hχ
  let p := globalAutomorphicFamily.proj χ hχ
  let p' := S ≫ automorphicFamily.proj k H X
  let w := (nerveMap algebraPart.{u + 1}).app _ moduleVertex
  have hw : w = nerveEquiv.symm (moduleObject.{u + 1} 0).points := ComposableArrows.ext₀ rfl
  have hW : Quasicategory (fibre (pullback.fst κ S ≫ p) moduleVertex : SSet.{u + 1}) :=
    have := h.isCoCartesianFibration.1
    quasicategory_fibre _ _
  have hY : Quasicategory (fibre p moduleVertex : SSet.{u + 1}) := hE.2.1
  obtain ⟨t, hT⟩ : ∃ _ : (fibre p' w : SSet.{u + 1}) _⦋0⦌,
      ∀ {V : SSet.{u + 1}} (f g : V ⟶ fibre p' w), AreNaturallyEquivalent f g := by
    rw [hw]
    obtain ⟨F, -, hF⟩ := h.segal_colours (P := (moduleObject.{u + 1} 0).points)
      (Y := fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) fun i : Fin 0 => i.elim0
    obtain ⟨-, -, r, -⟩ := id hF
    exact ⟨r.app (op ⦋0⦌) ((Pi.lift fun i : Fin 0 => i.elim0 :
      (Δ[0] : SSet.{u + 1}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0)),
      fun f g => areNaturallyEquivalent_fibre_empty hF f g⟩
  let Y : SSet.{u + 1} := fibre p moduleVertex
  let T : SSet.{u + 1} := fibre p' w
  let a : Y ⊗ T ⟶ globalAutomorphicFamily χ hχ := fst Y T ≫ (fibre p moduleVertex).ι
  let b : Y ⊗ T ⟶ R := snd Y T ≫ (fibre p' w).ι
  have ha : a ≫ p = SSet.const moduleVertex := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  have hb : b ≫ p' = SSet.const w := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  have hab : a ≫ κ = b ≫ S := by
    rw [← cancel_mono (automorphicFamily k H X).ι]
    refine LanglandsSpectral.hom_ext_of_card_eq_zero
      (LanglandsSpectral.card_algebraPart_moduleObject.{u} 0) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact (a ≫= globalAutomorphicFamily.keepColours_proj χ hχ).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap algebraPart) ha).trans
          (SSet.const_comp _ _)))
    · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hb)
  let J : Y ⊗ T ⟶ fibre (pullback.fst κ S ≫ p) moduleVertex :=
    Subcomplex.lift (pullback.lift a b hab)
      (range_le_fibre _ _ _ ((pullback.lift_fst_assoc _ _ _ _).trans ha))
  let G : (fibre (pullback.fst κ S ≫ p) moduleVertex : SSet.{u + 1}) ⟶ Y :=
    fibreMap (pullback.fst κ S) rfl moduleVertex
  let c : (fibre (pullback.fst κ S ≫ p) moduleVertex : SSet.{u + 1}) ⟶ T :=
    fibreMapOver (nerveMap algebraPart) (pullback.snd κ S) h.colours_comp moduleVertex
  have hJ : lift G c ≫ J = 𝟙 _ := by
    rw [← cancel_mono (fibre _ _).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, lift_fst_assoc]
      exact Subcomplex.lift_ι _ _
    · rw [Category.assoc, pullback.lift_snd, lift_snd_assoc]
      exact Subcomplex.lift_ι _ _
  have hG : (lift (𝟙 Y) (SSet.const t) ≫ J) ≫ G = 𝟙 _ := by
    rw [← cancel_mono (fibre _ _).ι, Category.assoc, Category.assoc, Category.id_comp]
    refine (_ ≫= _ ≫= Subcomplex.lift_ι _ _).trans ?_
    rw [Subcomplex.lift_ι_assoc, pullback.lift_fst, lift_fst_assoc, Category.id_comp]
  refine ⟨_, hE.comp (F' := lift (𝟙 Y) (SSet.const t) ≫ J) ⟨hY, hW, G, ?_, ?_⟩⟩
  · exact Eq.mpr (congrArg (AreNaturallyEquivalent (𝟙 Y)) hG) (areNaturallyEquivalent_refl _)
  · have e : G ≫ lift (𝟙 Y) (SSet.const t) ≫ J = lift G (SSet.const t) ≫ J :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ J) ((comp_lift _ _ _).trans
        (congrArg₂ lift (Category.comp_id G) (SSet.comp_const _ _))))
    exact Eq.mpr (congrArg₂ AreNaturallyEquivalent e hJ.symm)
      (((areNaturallyEquivalent_refl G).prod_lift (hT _ _)).comp_right J)

/-- **`S` carries the convolution of two colours to that of their crystals** on the local Hecke
stacks: it lies over the same operation and is universal there too. -/
theorem exists_convolution (h : IsHeckeAction q qR colours units) {V : R _⦋0⦌}
    (hV : qR.app _ V = nerveEquiv.symm (pairObject n m).points) :
    ∃ (W : R _⦋0⦌) (e : SSet.Edge V W),
      qR.app _ e.edge = ComposableArrows.mk₁ (convolveMap n m).points ∧
        IsCoCartesianEdge qR e.edge ∧
          (automorphicFamily.proj k H X).app _ (S.app _ e.edge) =
            ComposableArrows.mk₁ (convolveMap n m).points ∧
          IsCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e.edge) := by
  obtain ⟨e, hV', hq, he⟩ := h.laws.isCoCartesianFibration_colours.2 V
    (nerve.edgeMk (convolveMap n m).points).edge
    (Eq.trans (b := nerveEquiv.symm (pairObject n m).points) (ComposableArrows.ext₀ rfl) hV.symm)
  obtain ⟨-, -, rfl, hS, -⟩ := h
  exact ⟨_, SSet.Edge.mk e hV' rfl, hq, he, hq, hS e he⟩

/-- **Without colours there is no action**: the empty tuple of colours is missing. -/
theorem not_isHeckeAction_of_isEmpty {R : SSet.{u + 1}} (hR : IsEmpty (R _⦋0⦌))
    {S : R ⟶ automorphicFamily k H X}
    (q : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ nerve HeckeActionOperad.{u + 1})
    (qR : R ⟶ nerve FactorisationOperad.{u + 1})
    (c : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ R) (U : ℕ → R _⦋0⦌ → Prop) :
    ¬ IsHeckeAction q qR c U := fun h => by
  obtain ⟨F, -, -, -, r, -⟩ := h.laws.segal_colours (P := (moduleObject.{u + 1} 0).points)
    (Y := fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) fun i : Fin 0 => i.elim0
  exact hR.elim (r.app (op ⦋0⦌) ((Pi.lift fun i : Fin 0 => i.elim0 :
    (Δ[0] : SSet.{u + 1}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0))).1

/-- There is a map from every tuple of colours to another one: all are forgotten and as many base
colours as there were, and one more, are the output. -/
theorem exists_hom_ne (P : FactorisationOperad.{u}) :
    ∃ Q : FactorisationOperad.{u}, Nonempty (P ⟶ Q) ∧ Q ≠ P := by
  let Q : FactorisationOperad.{u} := ⟨FinPtd.of (P.index.card + 1), fun _ => .whole 0 false⟩
  refine ⟨Q, ⟨?_⟩, fun h => ?_⟩
  · exact {
      index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun _ h => nomatch h
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h => (Relation.TransGen.head'_iff.1 h).elim fun _ hs =>
        hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ _ _ h => nomatch h.2.1 }
  · exact absurd (congrArg (fun Z : FactorisationOperad.{u} => Z.index.card) h) (Nat.succ_ne_self _)

/-- **A single sheaf does not act**: colours with other labels are missing. -/
theorem not_isHeckeAction_of_point {S : (Δ[0] : SSet.{u + 1}) ⟶ automorphicFamily k H X}
    (q : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ nerve HeckeActionOperad.{u + 1})
    (qR : Δ[0] ⟶ nerve FactorisationOperad.{u + 1})
    (c : pullback (globalAutomorphicFamily.keepColours @χ hχ) S ⟶ Δ[0])
    (U : ℕ → (Δ[0] : SSet.{u + 1}) _⦋0⦌ → Prop) : ¬ IsHeckeAction q qR c U := by
  intro h
  let v : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨Q, ⟨f⟩, hQ⟩ := exists_hom_ne (nerveEquiv (qR.app _ v))
  obtain ⟨e, -, he, -⟩ := h.laws.isCoCartesianFibration_colours.2 v (nerve.edgeMk f).edge
    (ComposableArrows.ext₀ rfl)
  have he' : qR.app _ ((Δ[0] : SSet.{u + 1}).δ 0 e) = (nerve FactorisationOperad).δ 0
    (nerve.edgeMk f).edge := (SSet.δ_naturality_apply qR 0 e).trans (congrArg _ he)
  rw [show (Δ[0] : SSet.{u + 1}).δ 0 e = v from
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)] at he'
  exact hQ (congrArg nerveEquiv he').symm

end HeckeFunctors

end LanglandsStatement.HeckeActionSanity

end
