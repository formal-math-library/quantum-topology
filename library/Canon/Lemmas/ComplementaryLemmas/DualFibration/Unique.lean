import Canon.Lemmas.ComplementaryLemmas.DualFibration.SectionMap
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Strictification
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Transport
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFaces
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange

/-!
# Uniqueness of the dual fibration

The dual of a coCartesian fibration is made from a strict diagram whose relative nerve is the
fibration.  It does not depend on the diagram: if the relative nerves of `F` and `G` are equivalent
over the base, both diagrams are pointwise equivalent to the coCartesian sections of the second
relative nerve, naturally in the index, and so are the diagrams of the opposite values.

## Main results

* `ComplementaryLemmas.isEquivalenceOver_nerveMapNat`: pointwise equivalences give equivalences over the
  base.
* `ComplementaryLemmas.exists_isEquivalenceOver_comp_opFunctor`: the relative nerves of the opposite values
  are equivalent.
* `ComplementaryLemmas.exists_isEquivalenceOver_of_duals`: any two duals are equivalent.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.Monadicity
open Export (relativeNerve)

attribute [local instance] uliftCategory

noncomputable section

namespace ComplementaryLemmas

variable {C : Type} [SmallCategory C] {F G : AsSmall.{u} C ⥤ SSet.{u}}

variable (G) in
/-- The coCartesian sections of a relative nerve on the arrows out of the objects. -/
abbrev nerveSections [InnerFibration (relativeNerve.proj G ≫ (nerveSmallIso C).hom)] :
    AsSmall.{u} C ⥤ SSet.{u} :=
  smallValues (sectionDiagram (relativeNerve.proj G ≫ (nerveSmallIso C).hom))

/-- An equivalence of relative nerves over the base gives a pointwise equivalence from the first
diagram to the coCartesian sections of the second. -/
theorem exists_toNerveSections [InnerFibration (relativeNerve.proj G ≫ (nerveSmallIso C).hom)]
    (hF : ∀ i, Quasicategory (F.obj i)) (hG : ∀ i, Quasicategory (G.obj i))
    {φ : relativeNerve F ⟶ relativeNerve G}
    (h : IsEquivalenceOver (relativeNerve.proj F ≫ (nerveSmallIso C).hom)
      (relativeNerve.proj G ≫ (nerveSmallIso C).hom) φ) :
    ∃ α : F ⟶ nerveSections G, ∀ i, IsEquivalence (α.app i) := by
  let e := (nerveSmallIso.{u} C).hom
  let U := liftedToSmall.{u} C
  have he : ∀ {n : ℕ} (c : ComposableArrows (ULift.{u} C) n), e.app (op ⦋n⦌) (c ⋙ U) = c :=
    fun _ => rfl
  have hp := isCoCartesianFibration_proj_comp hF e
  have hq := isCoCartesianFibration_proj_comp hG e
  have := hp.1
  have : Quasicategory (relativeNerve F) :=
    quasicategory_of_innerFibration (relativeNerve.proj F ≫ e)
  have : Quasicategory (relativeNerve G) :=
    quasicategory_of_innerFibration (relativeNerve.proj G ≫ e)
  let τ (i : ULift.{u} C) : F.obj (U.obj i) ⊗ nerve (Under i) ⟶ relativeNerve G :=
    outPush U F i ≫ φ
  have hτq (i : ULift.{u} C) : τ i ≫ relativeNerve.proj G ≫ e =
      snd _ _ ≫ nerveMap (Under.forget i) := by
    rw [Category.assoc, h.1]
    exact outPush_proj F he i
  have hτ {i j : ULift.{u} C} (f : i ⟶ j) : F.map (U.map f) ▷ nerve (Under j) ≫ τ j =
      F.obj (U.obj i) ◁ nerveMap (Under.map f) ≫ τ i := by
    rw [← Category.assoc, outPush_natural, Category.assoc]
  have hτc (i : ULift.{u} C) (x : (F.obj (U.obj i)) _⦋1⦌) (v : (nerve (Under i)) _⦋1⦌)
      (hx : (F.obj (U.obj i)).IsInvertibleEdge x) :
      IsCoCartesianEdge (relativeNerve.proj G ≫ e) ((τ i).app _ (x, v)) := by
    have : InnerFibration (φ ≫ relativeNerve.proj G ≫ e) := by rw [h.1]; infer_instance
    refine (FoundationalLemmas.isCoCartesianEdge_app_iff h.isEquivalence _).2 ?_
    rw [h.1]
    exact isCoCartesianEdge_outPush U F hF e i x v hx
  obtain ⟨α, hα⟩ := exists_toSections (q := relativeNerve.proj G ≫ e) (G := valuesAlong U F hF)
    τ hτq hτ hτc
  refine ⟨{ app := fun i => α.app _, naturality := fun i j f => α.naturality _ }, fun i => ?_⟩
  refine isEquivalence_toSections hq (hα _) ?_
  obtain ⟨K, hK, hKv⟩ := exists_isEquivalence_outPush F hF he ((smallToLifted C).obj i)
  refine ⟨K ≫ fibreMap φ h.1 _, hK.comp (h.isEquivalence_fibreMap _), ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (K ≫ ·) (Subcomplex.lift_ι _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) hKv).trans (Category.assoc _ _ _))))

/-- The relative nerve of a pointwise equivalence of diagrams of infinity-categories is an
equivalence over the base. -/
theorem isEquivalenceOver_nerveMapNat {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}
    (hF : ∀ i, Quasicategory (F.obj i)) (hG : ∀ i, Quasicategory (G.obj i)) {α : F ⟶ G}
    (hα : ∀ i, IsEquivalence (α.app i)) {S : SSet.{u}} (e : nerve I ⟶ S) [IsIso e] :
    IsEquivalenceOver (relativeNerve.proj F ≫ e) (relativeNerve.proj G ≫ e) (nerveMapNat α) := by
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  refine isEquivalenceOver_of_fibreMap (isCoCartesianFibration_proj_comp hG e)
    (isCoCartesianFibration_proj_comp hF e) (by rw [← Category.assoc, nerveMapNat_proj])
    (fun c hc => ?_) fun s => ?_
  · have := isCoCartesianEdge_comp_iso (inv e) hc
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this
    exact isCoCartesianEdge_comp_iso e (mapsCoCartesianEdges_nerveMapNat hF hG α c this)
  · obtain ⟨c, rfl⟩ : ∃ c, e.app _ c = s :=
      ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e) _) s⟩
    obtain ⟨i, rfl⟩ : ∃ i, objVertex i = c :=
      ⟨ComposableArrows.left (show ComposableArrows I 0 from c), ComposableArrows.ext₀ rfl⟩
    have := hF i
    have := hG i
    refine (isEquivalence_of_isIso (fibreValueIso F e i).hom).of_comp_left ?_
    have h : (fibreValueIso F e i).hom ≫ fibreMap (nerveMapNat α)
        (by rw [← Category.assoc, nerveMapNat_proj]) (e.app _ (objVertex i)) =
        α.app i ≫ (fibreValueIso G e i).hom := by
      rw [← cancel_mono (fibre _ _).ι]
      exact valueIncl_nerveMapNat α i
    rw [h]
    exact (hα i).comp (isEquivalence_of_isIso _)

/-- **Duals are unique**: equivalent coCartesian fibrations have equivalent duals. -/
theorem exists_isEquivalenceOver_comp_opFunctor (hF : ∀ i, Quasicategory (F.obj i))
    (hG : ∀ i, Quasicategory (G.obj i)) {S : SSet.{u}} (e : nerve (AsSmall.{u} C) ⟶ S) [IsIso e]
    {φ : relativeNerve F ⟶ relativeNerve G}
    (h : IsEquivalenceOver (relativeNerve.proj F ≫ e) (relativeNerve.proj G ≫ e) φ) :
    ∃ ψ : relativeNerve (F ⋙ opFunctor) ⟶ relativeNerve (G ⋙ opFunctor),
      IsEquivalenceOver (relativeNerve.proj (F ⋙ opFunctor) ≫ e)
        (relativeNerve.proj (G ⋙ opFunctor) ≫ e) ψ := by
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  let e₀ := (nerveSmallIso.{u} C).hom
  have hq := isCoCartesianFibration_proj_comp hG e₀
  have := hq.1
  have := innerFibration_left h
  have := innerFibration_right h
  have : Quasicategory (relativeNerve F) :=
    quasicategory_of_innerFibration (relativeNerve.proj F ≫ e)
  have : Quasicategory (relativeNerve G) :=
    quasicategory_of_innerFibration (relativeNerve.proj G ≫ e)
  have hφ : φ ≫ relativeNerve.proj G = relativeNerve.proj F := by
    rw [← cancel_mono e, Category.assoc, h.1]
  obtain ⟨α, hα⟩ := exists_toNerveSections hF hG
    (h.isEquivalence.isEquivalenceOver (isCoCartesianFibration_proj_comp hF e₀) hq
      (by rw [← Category.assoc, hφ]))
  obtain ⟨β, hβ⟩ := exists_toNerveSections hG hG (φ := 𝟙 _)
    ((isEquivalence_of_isIso _).isEquivalenceOver hq hq (Category.id_comp _))
  have hop {K : AsSmall.{u} C ⥤ SSet.{u}} (hK : ∀ i, Quasicategory (K.obj i))
      (i : AsSmall.{u} C) : Quasicategory ((K ⋙ opFunctor).obj i) :=
    have := hK i
    SSet.JoyalHorn.quasicategory_op
  have hH (i : AsSmall.{u} C) : Quasicategory ((nerveSections G).obj i) := (hα i).2.1
  have h₁ := isEquivalenceOver_nerveMapNat (hop hF) (hop hH)
    (α := Functor.whiskerRight α opFunctor) (fun i => (hα i).op) e
  obtain ⟨γ, hγ, -⟩ := exists_inverse_over (isEquivalenceOver_nerveMapNat (hop hG) (hop hH)
    (α := Functor.whiskerRight β opFunctor) (fun i => (hβ i).op) e)
  exact ⟨_, h₁.comp hγ (isCoCartesianFibration_proj_comp (hop hF) e)⟩

section Base

variable {S X Y Z : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S} {a : X ⟶ Y}
  {b : Y ⟶ Z}

/-- Equivalences over a quasicategory compose. -/
theorem isEquivalenceOver_comp_over (ha : IsEquivalenceOver p q a) (hb : IsEquivalenceOver q r b) :
    IsEquivalenceOver p r (a ≫ b) :=
  have := innerFibration_left ha
  have := innerFibration_right hb
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Z := quasicategory_of_innerFibration r
  LanglandsTheory.isEquivalenceOver_comp ha hb

/-- The opposite of an equivalence over the base of coCartesian fibrations. -/
theorem isEquivalenceOver_op_over (hp : IsCoCartesianFibration p)
    (ha : IsEquivalenceOver p q a) :
    IsEquivalenceOver (opFunctor.map p) (opFunctor.map q) (opFunctor.map a) :=
  have := innerFibration_left ha
  have := innerFibration_right ha
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration q
  ha.isEquivalence.op.isEquivalenceOver_of_isIsofibration
    (isIsofibration_of_isCoCartesianFibration hp).op
    (isIsofibration_of_isCoCartesianFibration (ha.isCoCartesianFibration hp)).op
    ((opFunctor.map_comp _ _).symm.trans (congrArg opFunctor.map ha.1))

end Base

/-- **Any two duals of a fibration are equivalent over the opposite base.** -/
theorem exists_isEquivalenceOver_of_duals {S V T T' : SSet.{u}} (e : nerve (AsSmall.{u} C) ⟶ S)
    [IsIso e] {q : V ⟶ S} {r : T ⟶ S.op} {r' : T' ⟶ S.op} {a : V ⟶ relativeNerve F}
    {a' : V ⟶ relativeNerve G} {b : T ⟶ (relativeNerve (F ⋙ opFunctor)).op}
    {b' : T' ⟶ (relativeNerve (G ⋙ opFunctor)).op}
    (ha : IsEquivalenceOver q (relativeNerve.proj F ≫ e) a)
    (ha' : IsEquivalenceOver q (relativeNerve.proj G ≫ e) a')
    (hb : IsEquivalenceOver r (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e)) b)
    (hb' : IsEquivalenceOver r' (opFunctor.map (relativeNerve.proj (G ⋙ opFunctor) ≫ e)) b') :
    ∃ ψ : T ⟶ T', IsEquivalenceOver r r' ψ := by
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have hF := quasicategory_value e (innerFibration_right ha)
  obtain ⟨g, hg, -⟩ := exists_inverse_over ha
  obtain ⟨g', hg', -⟩ := exists_inverse_over hb'
  obtain ⟨ψ, hψ⟩ := exists_isEquivalenceOver_comp_opFunctor hF
    (quasicategory_value e (innerFibration_right ha')) e (isEquivalenceOver_comp_over hg ha')
  have hF' : IsCoCartesianFibration (relativeNerve.proj (F ⋙ opFunctor) ≫ e) :=
    isCoCartesianFibration_proj_comp (fun i =>
      have := hF i
      SSet.JoyalHorn.quasicategory_op) e
  exact ⟨_, isEquivalenceOver_comp_over hb
    (isEquivalenceOver_comp_over (isEquivalenceOver_op_over hF' hψ) hg')⟩

end ComplementaryLemmas

end
