/-
Final families on two simplicial subsets glue over final ones on their intersection.
-/
import Canon.Lemmas.InfinityCat.CartesianBaseChange
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.FinalOverCalculus
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.StrictFinalColimit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ClassEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictionExtension

/-!
# Gluing final families

Restriction of families with given values at a chosen vertex to a simplicial subset is an inner
fibration and lifts invertible edges.  If the parameters are the union of two simplicial subsets
and all families on their intersection are final, a family is final when both restrictions are,
there is one when both parts have one, and then the restrictions of every final family are final
(compare Lurie, *Higher topos theory*, 4.3.1.5).

## Main results

* `FieldTheoryResults.DefectTriple.innerFibration_classRestrict`.
* `FieldTheoryResults.DefectTriple.exists_invertible_classRestrict_lift`.
* `FieldTheoryResults.DefectTriple.isStronglyFinal_of_pieces`, `exists_isStronglyFinal_of_pieces`,
  `isStronglyFinal_pieces`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

open Squares (classSections pointedParams const_app_eq const_app_mem)

variable {P₀ D X S L L' T : SSet.{u}} {u : P₀ ⊗ D ⟶ S} {q : X ⟶ S} {m : P₀ _⦋0⦌} {B : D ⟶ X}
  {t : L ⟶ D} {t' : L' ⟶ D} {P : (P₀ ⊗ L ⟶ X) → Prop} {P' : (P₀ ⊗ L' ⟶ X) → Prop}

/-! ### Families of members of a class -/

/-- Families of members of a class are their maps. -/
theorem classSections_hom_ext {x y : T ⟶ (classSections u q m B t P : SSet.{u})}
    (h : uncurry (x ≫ Subcomplex.ι _) = uncurry (y ≫ Subcomplex.ι _)) : x = y :=
  (cancel_mono _).1 (uncurry_injective h)

/-- The map of a restricted family. -/
theorem uncurry_comp_classRestrict (e : L' ⟶ L) (he : e ≫ t = t')
    (hP : ∀ g, g ≫ q = P₀ ◁ t ≫ u → P g → P' (P₀ ◁ e ≫ g))
    (x : T ⟶ (classSections u q m B t P : SSet.{u})) :
    uncurry ((x ≫ classRestrict e he hP) ≫ Subcomplex.ι _) =
      (P₀ ◁ e) ▷ T ≫ uncurry (x ≫ Subcomplex.ι _) := by
  rw [Category.assoc, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left]
  refine (congrArg (_ ◁ x ≫ ·) (whiskerLeft_restrictSections _ _ _ _ _ _)).trans ?_
  exact whisker_exchange_assoc _ _ _

/-- The members of a family. -/
theorem lift_uncurry_vertex (x : T ⟶ (classSections u q m B t P : SSet.{u})) (z : T _⦋0⦌) :
    lift (𝟙 _) (SSet.const (x.app _ z)) ≫ uncurry (classSections u q m B t P).ι =
      lift (𝟙 _) (SSet.const z) ≫ uncurry (x ≫ Subcomplex.ι _) := by
  rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]

/-- A family of maps with the members in a class. -/
def familyOf (f : (P₀ ⊗ L) ⊗ T ⟶ X) (hv : f ≫ q = fst _ T ≫ P₀ ◁ t ≫ u)
    (hm : lift (SSet.const m) (𝟙 L) ▷ T ≫ f = fst L T ≫ t ≫ B)
    (hP : ∀ z, P (lift (𝟙 _) (SSet.const z) ≫ f)) :
    T ⟶ (classSections u q m B t P : SSet.{u}) :=
  Subcomplex.lift (curry f) (range_curry_le_relativeSections f hv hm hP)

/-- The map of a family of maps. -/
theorem uncurry_familyOf (f : (P₀ ⊗ L) ⊗ T ⟶ X) (hv : f ≫ q = fst _ T ≫ P₀ ◁ t ≫ u)
    (hm : lift (SSet.const m) (𝟙 L) ▷ T ≫ f = fst L T ≫ t ≫ B)
    (hP : ∀ z, P (lift (𝟙 _) (SSet.const z) ≫ f)) :
    uncurry (familyOf f hv hm hP ≫ Subcomplex.ι _) = f := by
  rw [familyOf, Subcomplex.lift_ι, uncurry_curry]

/-- A family on a simplicial subset and given values at the chosen vertex glue. -/
theorem exists_glue_pointed (e : L' ⟶ L) [Mono e] (f : (P₀ ⊗ L') ⊗ T ⟶ X) (b : L ⟶ X)
    (h : lift (SSet.const m) (𝟙 L') ▷ T ≫ f = fst _ _ ≫ e ≫ b) :
    ∃ g : (pointedParams m (Subcomplex.range e) : SSet.{u}) ⊗ T ⟶ X,
      (∀ d (p : P₀.obj d) (l : L'.obj d) (s : T.obj d) hx,
        g.app d (⟨(p, e.app d l), hx⟩, s) = f.app d ((p, l), s)) ∧
      ∀ d (l : L.obj d) (s : T.obj d) hx,
        g.app d (⟨((SSet.const m : L ⟶ P₀).app d l, l), hx⟩, s) = b.app d l := by
  let L₁ := Subcomplex.range e
  let U := pointedParams m L₁
  let e' : (L₁ : SSet.{u}) ⟶ L' := inv (Subcomplex.toRange e)
  have he' : e' ≫ e = L₁.ι := (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι e).symm
  have hinj : ∀ d, Function.Injective (e.app d) := fun d =>
    (mono_iff_injective (e.app d)).1 inferInstance
  have he : ∀ d (l : L'.obj d) (hl : e.app d l ∈ L₁.obj d), e'.app d ⟨e.app d l, hl⟩ = l :=
    fun d l hl => hinj d (ConcreteCategory.congr_hom (NatTrans.congr_app he' d) ⟨e.app d l, hl⟩ :)
  let A₁ : ((U : SSet.{u}) ⊗ T).Subcomplex := L₁.preimage (fst _ _ ≫ U.ι ≫ snd _ _)
  let A₂ : ((U : SSet.{u}) ⊗ T).Subcomplex :=
    (Subcomplex.range (SSet.const m : (Δ[0] : SSet.{u}) ⟶ P₀)).preimage (fst _ _ ≫ U.ι ≫ fst _ _)
  obtain ⟨g, hg₁, hg₂⟩ := InfinityCat.exists_glue A₁ A₂ ⊤
    (fun d ⟨⟨x, hx⟩, s⟩ _ => (Subcomplex.mem_unionProd_iff _ _ _).1 hx)
    (lift (lift (A₁.ι ≫ fst _ _ ≫ U.ι ≫ fst _ _)
      (Subcomplex.lift (A₁.ι ≫ fst _ _ ≫ U.ι ≫ snd _ _) (by
        rintro d _ ⟨y, rfl⟩
        exact y.2) ≫ e')) (A₁.ι ≫ snd _ _) ≫ f)
    (A₂.ι ≫ fst _ _ ≫ U.ι ≫ snd _ _ ≫ b)
    (fun d ⟨⟨⟨p, l⟩, hx⟩, s⟩ hA hB => by
      obtain ⟨l', rfl⟩ := (id hA : l ∈ (Subcomplex.range e).obj d)
      obtain rfl : p = (SSet.const m : L' ⟶ P₀).app d l' := const_app_eq hB l'
      refine Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app h d) ((l', s) : (L' ⊗ T).obj d) :)
      exact congrArg (fun w => f.app d ((_, w), s)) (he d l' _))
  refine ⟨Subcomplex.lift (𝟙 _) le_top ≫ g, fun d p l s hx => ?_, fun d l s hx => ?_⟩
  · refine (hg₁ d (⟨(p, e.app d l), hx⟩, s) trivial ⟨l, rfl⟩).trans ?_
    exact congrArg (fun w => f.app d ((p, w), s)) (he d l _)
  · exact hg₂ d (⟨(_, l), hx⟩, s) trivial (const_app_mem d l)

/-! ### Restriction to a simplicial subset -/

variable (e : L' ⟶ L) [Mono e] (he : e ≫ t = t')
  (hP : ∀ g, g ≫ q = P₀ ◁ t ≫ u → P g → P' (P₀ ◁ e ≫ g))

/-- **Restriction to a simplicial subset is an inner fibration.** -/
theorem innerFibration_classRestrict [InnerFibration q]
    (hB : B ≫ q = lift (SSet.const m) (𝟙 D) ≫ u) :
    InnerFibration (classRestrict (m := m) (B := B) e he hP) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨n, j, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  subst he
  let U := pointedParams m (Subcomplex.range e)
  let J : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, j]
  let f₁ := uncurry (τ ≫ Subcomplex.ι _)
  let f₀ := uncurry (σ ≫ Subcomplex.ι _)
  have hj₁ : f₁ ≫ q = fst _ _ ≫ P₀ ◁ (e ≫ t) ≫ u := by
    rw [show f₁ = _ from uncurry_natural_left _ _, Category.assoc, uncurry_relativeSections_comp,
      whiskerLeft_fst_assoc]
  have hj₀ : f₀ ≫ q = fst _ _ ≫ P₀ ◁ t ≫ u := by
    rw [show f₀ = _ from uncurry_natural_left _ _, Category.assoc, uncurry_relativeSections_comp,
      whiskerLeft_fst_assoc]
  have hm₁ : lift (SSet.const m) (𝟙 _) ▷ _ ≫ f₁ = fst _ _ ≫ e ≫ t ≫ B := by
    rw [show f₁ = _ from uncurry_natural_left _ _, ← whisker_exchange_assoc,
      whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc, Category.assoc]
  have hm₀ : lift (SSet.const m) (𝟙 _) ▷ _ ≫ f₀ = fst _ _ ≫ t ≫ B := by
    rw [show f₀ = _ from uncurry_natural_left _ _, ← whisker_exchange_assoc,
      whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc]
  obtain ⟨g, hgL, hgm⟩ := exists_glue_pointed e f₁ (t ≫ B) hm₁
  have hres : (P₀ ◁ e) ▷ _ ≫ f₀ = (P₀ ⊗ L') ◁ J.ι ≫ f₁ := by
    rw [← uncurry_comp_classRestrict e rfl hP σ, sq.w, Category.assoc, uncurry_natural_left]
  let A₁ : ((P₀ ⊗ L) ⊗ Δ[n + 2]).Subcomplex := U.preimage (fst _ _)
  let A₂ : ((P₀ ⊗ L) ⊗ Δ[n + 2]).Subcomplex := J.preimage (snd _ _)
  obtain ⟨f, hf₁, hf₂⟩ := InfinityCat.exists_glue A₁ A₂ (U.unionProd J)
    (fun d x hx => ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).symm)
    (lift (Subcomplex.lift (A₁.ι ≫ fst _ _) (by
      rintro d _ ⟨y, rfl⟩
      exact y.2)) (A₁.ι ≫ snd _ _) ≫ g)
    (lift (A₂.ι ≫ fst _ _) (Subcomplex.lift (A₂.ι ≫ snd _ _) (by
      rintro d _ ⟨y, rfl⟩
      exact y.2)) ≫ f₀)
    (fun d ⟨⟨p, l⟩, s⟩ hA hA' => by
      change g.app d (⟨(p, l), hA⟩, s) = f₀.app d ((p, l), ⟨s, hA'⟩)
      obtain ⟨l, rfl⟩ | hp := (Subcomplex.mem_unionProd_iff _ _ _).1 hA
      · refine (hgL d p l s hA).trans ?_
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hres d)
          (((p, l), (⟨s, hA'⟩ : (J : SSet.{u}).obj d)) :
            ((P₀ ⊗ L') ⊗ (J : SSet.{u})).obj d) :).symm
      · obtain rfl : p = (SSet.const m : L ⟶ P₀).app d l := const_app_eq hp l
        refine (hgm d l s hA).trans ?_
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm₀ d)
          ((l, (⟨s, hA'⟩ : (J : SSet.{u}).obj d)) : (L ⊗ (J : SSet.{u})).obj d) :).symm)
  have hU : ∀ d (x : (U : SSet.{u}).obj d) (s : (Δ[n + 2] : SSet.{u}).obj d),
      q.app d (g.app d (x, s)) = u.app d (x.1.1, t.app d x.1.2) := fun d ⟨⟨p, l⟩, hx⟩ s => by
    obtain ⟨l, rfl⟩ | hp := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · refine (congrArg (q.app d) (hgL d p l s hx)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj₁ d)
        (((p, l), s) :
          ((P₀ ⊗ L') ⊗ Δ[n + 2]).obj d) :)
    · obtain rfl : p = (SSet.const m : L ⟶ P₀).app d l := const_app_eq hp l
      refine (congrArg (q.app d) (hgm d l s hx)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hB d) (t.app d l) :)
  have hfq : f ≫ q = (U.unionProd J).ι ≫ fst _ _ ≫ P₀ ◁ t ≫ u := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, s⟩, hx⟩ => ?_
    change q.app d (f.app d _) = u.app d (x.1, t.app d x.2)
    obtain hs | hxU := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · refine (congrArg (q.app d) (hf₂ d (x, s) hx hs)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj₀ d)
        ((x, (⟨s, hs⟩ : (J : SSet.{u}).obj d)) : ((P₀ ⊗ L) ⊗ (J : SSet.{u})).obj d) :)
    · exact (congrArg (q.app d) (hf₁ d (x, s) hx hxU)).trans (hU d ⟨x, hxU⟩ s)
  have := (innerAnodyneExtensions_unionProd_ι U J
    (innerAnodyneExtensions.horn_ι h0 hn)
      q (‹InnerFibration q›.mem))
  have sqf : CommSq f (U.unionProd J).ι q (fst _ _ ≫ P₀ ◁ t ≫ u) := ⟨hfq⟩
  have hfac : ∀ d (x : ((P₀ ⊗ L) ⊗ Δ[n + 2]).obj d) hx,
      sqf.lift.app d x = f.app d ⟨x, hx⟩ := fun d x hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sqf.fac_left d) ⟨x, hx⟩
  have hedge : ∀ z : (Δ[n + 2] : SSet.{u}) _⦋0⦌, z ∈ J.obj _ := fun z => by
    rw [SSet.horn_obj_zero]
    trivial
  refine ⟨⟨⟨familyOf sqf.lift sqf.fac_right ?_ fun z => ?_, ?_, ?_⟩⟩⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨l, s⟩ => ?_
    have hx : ((SSet.const m : L ⟶ P₀).app d l, l) ∈ U.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (const_app_mem d l))
    refine (hfac d ((_, l), s) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx))).trans ?_
    exact (hf₁ d _ _ hx).trans (hgm d l s hx)
  · have e : lift (𝟙 _) (SSet.const z) ≫ sqf.lift =
        lift (𝟙 _) (SSet.const (⟨z, hedge z⟩ : (J : SSet.{u}) _⦋0⦌)) ≫ f₀ := by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      have hs : (SSet.const z : P₀ ⊗ L ⟶ Δ[n + 2]).app d x ∈ J.obj d := J.map _ (hedge z)
      exact (hfac d (x, _) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hs))).trans
        (hf₂ d _ _ hs)
    rw [e, ← lift_uncurry_vertex σ ⟨z, hedge z⟩]
    exact (relativeSections_vertex _).1
  · refine classSections_hom_ext ?_
    rw [Category.assoc, uncurry_natural_left, uncurry_familyOf]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ => ?_
    exact (hfac d (x, s.1) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl s.2))).trans
      (hf₂ d _ _ s.2)
  · refine classSections_hom_ext ?_
    rw [uncurry_comp_classRestrict, uncurry_familyOf]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, l⟩, s⟩ => ?_
    have hx : (p, e.app d l) ∈ U.obj d := (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨l, rfl⟩)
    refine (hfac d ((p, e.app d l), s)
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx))).trans ?_
    exact (hf₁ d _ _ hx).trans (hgL d p l s hx)

/-- **Restriction lifts invertible edges**, when natural equivalences keep the class. -/
theorem exists_invertible_classRestrict_lift [InnerFibration q] [Quasicategory S]
    (hB : B ≫ q = lift (SSet.const m) (𝟙 D) ≫ u)
    (hinv : ∀ g g', AreNaturallyEquivalent g g' → P g → P g')
    (x : (classSections u q m B t P : SSet.{u}) _⦋0⦌)
    {y : (classSections u q m B t' P' : SSet.{u}) _⦋0⦌}
    (f : Edge ((classRestrict e he hP).app _ x) y) (hf : IsInvertibleEdge f) :
    ∃ (x' : (classSections u q m B t P : SSet.{u}) _⦋0⦌) (j : Edge x x'), IsInvertibleEdge j ∧
      (classRestrict e he hP).app _ x' = y := by
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory (classSections u q m B (e ≫ t) P' : SSet.{u}) :=
    quasicategory_relativeSections
  have : Mono (lift (SSet.const m) (𝟙 L)) := SplitMono.mono ⟨snd _ _, lift_snd _ _⟩
  subst he
  let U := pointedParams m (Subcomplex.range e)
  let Y₁ := classSections u q m B (e ≫ t) P'
  let F : (Δ[1] : SSet.{u}) ⟶ (Y₁ : SSet.{u}) := SSet.yonedaEquiv.symm f.edge
  let f₁ := uncurry (F ≫ Y₁.ι)
  let a := lift (𝟙 _) (SSet.const x) ≫ uncurry (classSections u q m B t P).ι
  have haq : a ≫ q = P₀ ◁ t ≫ u := (relativeSections_vertex x).2
  have ham : lift (SSet.const m) (𝟙 L) ≫ a = t ≫ B := by
    have e : lift (SSet.const m) (𝟙 L) ≫ lift (𝟙 _) (SSet.const x) =
        lift (𝟙 L) (SSet.const x) ≫ lift (SSet.const m) (𝟙 L) ▷ _ := by
      rw [comp_lift, Category.comp_id, comp_const, lift_whiskerRight, Category.id_comp]
    rw [show a = lift (𝟙 _) (SSet.const x) ≫ _ from rfl, reassoc_of% e,
      whiskerRight_uncurry_relativeSections, lift_fst_assoc, Category.id_comp]
  have hj₁ : f₁ ≫ q = fst _ _ ≫ P₀ ◁ (e ≫ t) ≫ u := by
    rw [show f₁ = _ from uncurry_natural_left _ _, Category.assoc, uncurry_relativeSections_comp,
      whiskerLeft_fst_assoc]
  have hm₁ : lift (SSet.const m) (𝟙 _) ▷ _ ≫ f₁ = fst _ _ ≫ e ≫ t ≫ B := by
    rw [show f₁ = _ from uncurry_natural_left _ _, ← whisker_exchange_assoc,
      whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc, Category.assoc]
  obtain ⟨g, hgL, hgm⟩ := exists_glue_pointed e f₁ (t ≫ B) hm₁
  have hend : ∀ i : Fin 2, F.app _ (stdSimplex.obj₀Equiv.symm i) = (Y₁ : SSet.{u}).δ i.rev f.edge :=
    fun i => endpoint f.edge i
  have hf₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ f₁ =
      P₀ ◁ e ≫ a := by
    rw [← lift_uncurry_vertex F, hend 0]
    exact (congrArg (fun w => lift (𝟙 _) (SSet.const w) ≫ uncurry Y₁.ι) f.src_eq).trans
      (lift_classRestrict e rfl hP x)
  have hg₀ : ι₀ ≫ g = U.ι ≫ a := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, l⟩, hx⟩ => ?_
    change g.app d (⟨(p, l), hx⟩, _) = a.app d (p, l)
    obtain ⟨l, rfl⟩ | hp := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · refine (hgL d p l _ hx).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ d)
        ((p, l) : (P₀ ⊗ L').obj d) :)
    · obtain rfl : p = (SSet.const m : L ⟶ P₀).app d l := const_app_eq hp l
      refine (hgm d l _ hx).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app ham d) l :).symm
  have hgv : g ≫ q = U.ι ▷ _ ≫ fst _ _ ≫ P₀ ◁ t ≫ u := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨p, l⟩, hx⟩, s⟩ => ?_
    change q.app d (g.app d _) = u.app d (p, t.app d l)
    obtain ⟨l, rfl⟩ | hp := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · refine (congrArg (q.app d) (hgL d p l s hx)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj₁ d)
        (((p, l), s) :
          ((P₀ ⊗ L') ⊗ Δ[1]).obj d) :)
    · obtain rfl : p = (SSet.const m : L ⟶ P₀).app d l := const_app_eq hp l
      refine (congrArg (q.app d) (hgm d l s hx)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hB d) (t.app d l) :)
  have hedge : ∀ k : (U : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) := by
    rintro ⟨⟨p, l⟩, hx⟩
    obtain ⟨l, rfl⟩ | hp := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · have h' : lift (SSet.const (⟨(p, e.app _ l), hx⟩ : (U : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ g =
          lift (SSet.const ((p, l) : (P₀ ⊗ L') _⦋0⦌)) (𝟙 Δ[1]) ≫ f₁ := by
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
        let l₁ : L'.obj d := (SSet.const (l : L' _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ _).app d s
        have hl : e.app d l₁ = (SSet.const (e.app _ l) : (Δ[1] : SSet.{u}) ⟶ L).app d s :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app (const_comp l e) d) s :)
        let p₁ : P₀.obj d := (SSet.const p : (Δ[1] : SSet.{u}) ⟶ P₀).app d s
        have hx₁ : (p₁, e.app d l₁) ∈ U.obj d :=
          (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨l₁, rfl⟩)
        have h₂ : (lift (SSet.const (⟨(p, e.app _ l), hx⟩ : (U : SSet.{u}) _⦋0⦌))
            (𝟙 Δ[1])).app d s = ((⟨(p₁, e.app d l₁), hx₁⟩, s) : ((U : SSet.{u}) ⊗ Δ[1]).obj d) :=
          Prod.ext (Subtype.ext (Prod.ext rfl hl.symm)) rfl
        exact (congrArg (g.app d) h₂).trans (hgL d p₁ l₁ s hx₁)
      rw [h', show f₁ = uncurry (F ≫ Y₁.ι) from rfl,
        show F ≫ Y₁.ι = SSet.yonedaEquiv.symm f.edge.1 from yonedaEquiv_symm_comp _ _]
      refine (congrArg (IsCoCartesianEdge q) (component_uncurry _ _)).mpr ?_
      obtain ⟨I⟩ := hf.nonempty_invStruct
      exact isCoCartesianEdge_of_isInvertibleEdge inferInstance
        (Edge.mk' ((SSet.evalAt X _).app _ f.edge.1))
        (LocalizationExistence.isInvertibleEdge_app (Y₁.ι ≫ SSet.evalAt X _) (e := f.edge)
          ⟨I.ofEq rfl⟩)
    · have hp' : p = m := const_app_eq hp l |>.trans (by
        change P₀.map _ m = m
        exact (congrArg (fun φ => P₀.map φ m) (Subsingleton.elim _ (𝟙 _))).trans
          (P₀.map_id_apply _ m))
      subst hp'
      have e : lift (SSet.const (⟨(p, l), hx⟩ : (U : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ g =
          SSet.const ((t ≫ B).app _ l) := by
        rw [← const_comp]
        refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
        exact hgm d ((SSet.const l : (Δ[1] : SSet.{u}) ⟶ L).app d s) s
          ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (const_app_mem d _)))
      rw [e]
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr
        (isCoCartesianEdge_σ inferInstance ((t ≫ B).app _ l))
      exact (congrArg SSet.yonedaEquiv (Category.id_comp _)).symm.trans
        ((SSet.yonedaEquiv_comp (𝟙 (Δ[1] : SSet.{u})) _).trans (const_app_one _ _))
  obtain ⟨G, hG, hG₀, hGq, hGc⟩ := exists_coCartesian_homotopy_extension (p := q) U g a
    (fst _ _ ≫ P₀ ◁ t ≫ u) hg₀ hgv (by rw [haq, ι₀_fst_assoc]) hedge fun b _ =>
      ⟨X.σ 0 (a.app _ b), δ_comp_σ_succ_apply (0 : Fin 1) _, by
        rw [σ_naturality_apply, component_fst_comp]
        exact congrArg (S.σ 0) (ConcreteCategory.congr_hom (NatTrans.congr_app haq _) b),
        isCoCartesianEdge_σ inferInstance _⟩
  have hGi : IsInvertibleTransformation G := fun k => by
    obtain ⟨J⟩ := (hGc k).invStruct_of_degenerate (s := (P₀ ◁ t ≫ u).app _ k) (by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hGq, component_fst_comp])
    exact CoreKan.isInvertibleEdge_of_invStruct J
  have hGm : lift (SSet.const m) (𝟙 L) ▷ _ ≫ G = fst _ _ ≫ t ≫ B := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨l, s⟩ => ?_
    have hx : ((SSet.const m : L ⟶ P₀).app d l, l) ∈ U.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (const_app_mem d l))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG d)
      (((⟨_, hx⟩ : (U : SSet.{u}).obj d), s) : ((U : SSet.{u}) ⊗ Δ[1]).obj d) :).trans
      (hgm d l s hx)
  have hside : ∀ i : Fin 2, P (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G) := by
    intro i
    fin_cases i
    · exact (congrArg P hG₀).mpr (relativeSections_vertex x).1
    · exact hinv a _ ⟨G, hG₀, rfl, hGi⟩ (relativeSections_vertex x).1
  let E := familyOf (P := P) G hGq hGm fun z => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    exact hside i
  let s := SSet.yonedaEquiv E
  have hEx : E.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = x := by
    refine relativeSections_ext ?_
    rw [lift_uncurry_vertex, uncurry_familyOf]
    exact hG₀
  have hs : ∀ i : Fin 2, E.app _ (stdSimplex.obj₀Equiv.symm i) =
      (classSections u q m B t P : SSet.{u}).δ i.rev s := fun i => by
    rw [← endpoint s i, Equiv.symm_apply_apply]
  refine ⟨_, Edge.mk s ((hs 0).symm.trans hEx) rfl, ?_, ?_⟩
  · refine isInvertibleEdge_of_edge_eq (f := Edge.mk' s) rfl
      (isInvertibleEdge_relativeSections ?_ s G ?_ hGi)
    · rw [Category.assoc, hB, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc t,
        comp_lift, comp_const, Category.comp_id]
    · exact (SSet.yonedaEquiv_comp E (classSections u q m B t P).ι).symm.trans
        (congrArg SSet.yonedaEquiv (Subcomplex.lift_ι _ _))
  · refine Eq.trans (congrArg _ (hs 1).symm) (Eq.trans ?_ ((hend 1).trans f.tgt_eq))
    refine relativeSections_ext ?_
    rw [lift_classRestrict, lift_uncurry_vertex, uncurry_familyOf, lift_uncurry_vertex]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨p, l⟩ => ?_
    have hx : (p, e.app d l) ∈ U.obj d := (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨l, rfl⟩)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG d)
      (((⟨_, hx⟩ : (U : SSet.{u}).obj d), _) : ((U : SSet.{u}) ⊗ Δ[1]).obj d) :).trans
      (hgL d p l _ hx)

omit [Mono e] in
/-- **Restriction is a trivial fibration when families extend.** -/
theorem trivialFibrations_classRestrict
    (h : HasExtensions q (P₀ ◁ t ≫ u) (P₀ ◁ e) P P' (lift (SSet.const m) (𝟙 L))
      (lift (SSet.const m) (𝟙 L')) e (t ≫ B)) :
    SSet.trivialFibrations (classRestrict (m := m) (B := B) e he hP) := by
  subst he
  obtain ⟨r, hr, hrt⟩ := h.exists_trivialFibration
    (by rw [lift_whiskerLeft, Category.id_comp, comp_lift, comp_const, Category.comp_id])
    fun g hg _ h => hP g hg h
  have hv : P₀ ◁ e ≫ P₀ ◁ t ≫ u = P₀ ◁ (e ≫ t) ≫ u := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc]
  have hY : relativeSections q (P₀ ◁ e ≫ P₀ ◁ t ≫ u) P' (lift (SSet.const m) (𝟙 L')) (e ≫ t ≫ B) =
      classSections u q m B (e ≫ t) P' := by
    rw [hv, ← Category.assoc e]
  have e' : r ≫ (Subcomplex.eqToIso hY).hom = classRestrict (m := m) (B := B) e rfl hP := by
    refine (cancel_mono (classSections u q m B (e ≫ t) P').ι).1 ?_
    rw [Category.assoc, show (Subcomplex.eqToIso hY).hom ≫ Subcomplex.ι _ = Subcomplex.ι _ from rfl,
      hr]
    refine uncurry_injective ?_
    rw [SectionKan.uncurry_pre, uncurry_natural_left]
    exact (whiskerLeft_restrictSections _ _ _ _ _ _).symm
  exact e' ▸ SSet.trivialFibrations_comp hrt (SSet.trivialFibrations_of_isIso _)

/-! ### Two parts -/

section Pieces

variable {K : SSet.{u}} {A₁ A₂ : K.Subcomplex} {π : K ⟶ D}
  {Q : (P₀ ⊗ ((A₁ ⊔ A₂ : K.Subcomplex) : SSet.{u}) ⟶ X) → Prop}
  {Q₁ : (P₀ ⊗ (A₁ : SSet.{u}) ⟶ X) → Prop} {Q₂ : (P₀ ⊗ (A₂ : SSet.{u}) ⟶ X) → Prop}
  {Q₀ : (P₀ ⊗ ((A₁ ⊓ A₂ : K.Subcomplex) : SSet.{u}) ⟶ X) → Prop}
  (h₁ : ∀ g, g ≫ q = P₀ ◁ ((A₁ ⊔ A₂).ι ≫ π) ≫ u → Q g →
    Q₁ (P₀ ◁ Subcomplex.homOfLE le_sup_left ≫ g))
  (h₂ : ∀ g, g ≫ q = P₀ ◁ ((A₁ ⊔ A₂).ι ≫ π) ≫ u → Q g →
    Q₂ (P₀ ◁ Subcomplex.homOfLE le_sup_right ≫ g))
  (h₁₀ : ∀ g, g ≫ q = P₀ ◁ (A₁.ι ≫ π) ≫ u → Q₁ g →
    Q₀ (P₀ ◁ Subcomplex.homOfLE inf_le_left ≫ g))
  (h₂₀ : ∀ g, g ≫ q = P₀ ◁ (A₂.ι ≫ π) ≫ u → Q₂ g →
    Q₀ (P₀ ◁ Subcomplex.homOfLE inf_le_right ≫ g))
  (hQ : ∀ g, Q₁ (P₀ ◁ Subcomplex.homOfLE le_sup_left ≫ g) →
    Q₂ (P₀ ◁ Subcomplex.homOfLE le_sup_right ≫ g) → Q g)

/-- The restriction to the first part. -/
abbrev toFirst : (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u}) ⟶
    (classSections u q m B (A₁.ι ≫ π) Q₁ : SSet.{u}) :=
  classRestrict (Subcomplex.homOfLE le_sup_left) rfl h₁

/-- The restriction to the second part. -/
abbrev toSecond : (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u}) ⟶
    (classSections u q m B (A₂.ι ≫ π) Q₂ : SSet.{u}) :=
  classRestrict (Subcomplex.homOfLE le_sup_right) rfl h₂

/-- The restriction from the first part to the intersection. -/
abbrev firstToMeet : (classSections u q m B (A₁.ι ≫ π) Q₁ : SSet.{u}) ⟶
    (classSections u q m B ((A₁ ⊓ A₂).ι ≫ π) Q₀ : SSet.{u}) :=
  classRestrict (Subcomplex.homOfLE inf_le_left) rfl h₁₀

/-- The restriction from the second part to the intersection. -/
abbrev secondToMeet : (classSections u q m B (A₂.ι ≫ π) Q₂ : SSet.{u}) ⟶
    (classSections u q m B ((A₁ ⊓ A₂).ι ≫ π) Q₀ : SSet.{u}) :=
  classRestrict (Subcomplex.homOfLE inf_le_right) rfl h₂₀

/-- The map of a family restricted by `toFirst`. -/
theorem uncurry_comp_toFirst (x : T ⟶ (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u})) :
    uncurry ((x ≫ toFirst h₁) ≫ Subcomplex.ι _) =
      (P₀ ◁ Subcomplex.homOfLE le_sup_left) ▷ T ≫ uncurry (x ≫ Subcomplex.ι _) :=
  uncurry_comp_classRestrict _ _ _ x

/-- The map of a family restricted by `toSecond`. -/
theorem uncurry_comp_toSecond (x : T ⟶ (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u})) :
    uncurry ((x ≫ toSecond h₂) ≫ Subcomplex.ι _) =
      (P₀ ◁ Subcomplex.homOfLE le_sup_right) ▷ T ≫ uncurry (x ≫ Subcomplex.ι _) :=
  uncurry_comp_classRestrict _ _ _ x

/-- The map of a family restricted by `firstToMeet`. -/
theorem uncurry_comp_firstToMeet (x : T ⟶ (classSections u q m B (A₁.ι ≫ π) Q₁ : SSet.{u})) :
    uncurry ((x ≫ firstToMeet h₁₀) ≫ Subcomplex.ι _) =
      (P₀ ◁ Subcomplex.homOfLE inf_le_left) ▷ T ≫ uncurry (x ≫ Subcomplex.ι _) :=
  uncurry_comp_classRestrict _ _ _ x

/-- The map of a family restricted by `secondToMeet`. -/
theorem uncurry_comp_secondToMeet (x : T ⟶ (classSections u q m B (A₂.ι ≫ π) Q₂ : SSet.{u})) :
    uncurry ((x ≫ secondToMeet h₂₀) ≫ Subcomplex.ι _) =
      (P₀ ◁ Subcomplex.homOfLE inf_le_right) ▷ T ≫ uncurry (x ≫ Subcomplex.ι _) :=
  uncurry_comp_classRestrict _ _ _ x

/-- The two ways to the intersection agree. -/
theorem toFirst_firstToMeet :
    (toFirst h₁ : (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u}) ⟶ _) ≫
        firstToMeet h₁₀ = toSecond h₂ ≫ secondToMeet h₂₀ := by
  refine classSections_hom_ext ?_
  rw [uncurry_comp_firstToMeet, uncurry_comp_secondToMeet,
    ← Category.id_comp (toFirst h₁), ← Category.id_comp (toSecond h₂),
    uncurry_comp_toFirst, uncurry_comp_toSecond, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp]
  rfl

/-- Families are determined by their parts. -/
theorem pieces_hom_ext {x y : T ⟶ (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u})}
    (e₁ : x ≫ toFirst h₁ = y ≫ toFirst h₁) (e₂ : x ≫ toSecond h₂ = y ≫ toSecond h₂) : x = y := by
  refine classSections_hom_ext (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _
    fun ⟨⟨p, l, hl⟩, s⟩ => ?_)
  obtain hl | hl := hl
  · have e := congrArg (fun z => uncurry (z ≫ Subcomplex.ι _)) e₁
    simp only [uncurry_comp_toFirst] at e
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e d)
      (((p, (⟨l, hl⟩ : (A₁ : SSet.{u}).obj d)), s) : ((P₀ ⊗ (A₁ : SSet.{u})) ⊗ T).obj d) :)
  · have e := congrArg (fun z => uncurry (z ≫ Subcomplex.ι _)) e₂
    simp only [uncurry_comp_toSecond] at e
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e d)
      (((p, (⟨l, hl⟩ : (A₂ : SSet.{u}).obj d)), s) : ((P₀ ⊗ (A₂ : SSet.{u})) ⊗ T).obj d) :)

include hQ in
/-- Families on the parts that agree on the intersection glue. -/
theorem exists_pieces (x₁ : T ⟶ (classSections u q m B (A₁.ι ≫ π) Q₁ : SSet.{u}))
    (x₂ : T ⟶ (classSections u q m B (A₂.ι ≫ π) Q₂ : SSet.{u}))
    (h : x₁ ≫ firstToMeet h₁₀ = x₂ ≫ secondToMeet h₂₀) :
    ∃ x : T ⟶ (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u}),
      x ≫ toFirst h₁ = x₁ ∧ x ≫ toSecond h₂ = x₂ := by
  let C := A₁ ⊔ A₂
  let f₁ := uncurry (x₁ ≫ Subcomplex.ι _)
  let f₂ := uncurry (x₂ ≫ Subcomplex.ι _)
  have hagree := congrArg (fun z => uncurry (z ≫ Subcomplex.ι _)) h
  simp only [uncurry_comp_firstToMeet, uncurry_comp_secondToMeet] at hagree
  let W₁ : ((P₀ ⊗ (C : SSet.{u})) ⊗ T).Subcomplex := A₁.preimage (fst _ _ ≫ snd _ _ ≫ C.ι)
  let W₂ : ((P₀ ⊗ (C : SSet.{u})) ⊗ T).Subcomplex := A₂.preimage (fst _ _ ≫ snd _ _ ≫ C.ι)
  obtain ⟨f, hf₁, hf₂⟩ := InfinityCat.exists_glue W₁ W₂ ⊤
    (fun d ⟨⟨p, l⟩, s⟩ _ => l.2)
    (lift (lift (W₁.ι ≫ fst _ _ ≫ fst _ _) (Subcomplex.lift (W₁.ι ≫ fst _ _ ≫ snd _ _ ≫ C.ι) (by
      rintro d _ ⟨y, rfl⟩
      exact y.2))) (W₁.ι ≫ snd _ _) ≫ f₁)
    (lift (lift (W₂.ι ≫ fst _ _ ≫ fst _ _) (Subcomplex.lift (W₂.ι ≫ fst _ _ ≫ snd _ _ ≫ C.ι) (by
      rintro d _ ⟨y, rfl⟩
      exact y.2))) (W₂.ι ≫ snd _ _) ≫ f₂)
    (fun d ⟨⟨p, l, hl⟩, s⟩ hA hB =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app hagree d)
        (((p, (⟨l, hA, hB⟩ : ((A₁ ⊓ A₂ : K.Subcomplex) : SSet.{u}).obj d)), s) :
          ((P₀ ⊗ ((A₁ ⊓ A₂ : K.Subcomplex) : SSet.{u})) ⊗ T).obj d) :))
  let g := Subcomplex.lift (𝟙 _) le_top ≫ f
  have hg₁ : (P₀ ◁ Subcomplex.homOfLE (le_sup_left : A₁ ≤ C)) ▷ T ≫ g = f₁ :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, l⟩, s⟩ =>
      hf₁ d _ trivial l.2
  have hg₂ : (P₀ ◁ Subcomplex.homOfLE (le_sup_right : A₂ ≤ C)) ▷ T ≫ g = f₂ :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, l⟩, s⟩ =>
      hf₂ d _ trivial l.2
  have hv₁ : f₁ ≫ q = fst _ _ ≫ P₀ ◁ (A₁.ι ≫ π) ≫ u := by
    rw [show f₁ = _ from uncurry_natural_left _ _, Category.assoc, uncurry_relativeSections_comp,
      whiskerLeft_fst_assoc]
  have hv₂ : f₂ ≫ q = fst _ _ ≫ P₀ ◁ (A₂.ι ≫ π) ≫ u := by
    rw [show f₂ = _ from uncurry_natural_left _ _, Category.assoc, uncurry_relativeSections_comp,
      whiskerLeft_fst_assoc]
  have hm₁ : lift (SSet.const m) (𝟙 _) ▷ _ ≫ f₁ = fst _ _ ≫ A₁.ι ≫ π ≫ B := by
    rw [show f₁ = _ from uncurry_natural_left _ _, ← whisker_exchange_assoc,
      whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc, Category.assoc]
  have hm₂ : lift (SSet.const m) (𝟙 _) ▷ _ ≫ f₂ = fst _ _ ≫ A₂.ι ≫ π ≫ B := by
    rw [show f₂ = _ from uncurry_natural_left _ _, ← whisker_exchange_assoc,
      whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc, Category.assoc]
  refine ⟨familyOf g ?_ ?_ fun z => ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨p, l, hl⟩, s⟩ => ?_
    change q.app d (g.app d _) = _
    obtain hl | hl := hl
    · exact (congrArg (q.app d) (hf₁ d _ trivial hl)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app hv₁ d) (((p, (⟨l, hl⟩ : (A₁ : SSet.{u}).obj d)), s) :
          ((P₀ ⊗ (A₁ : SSet.{u})) ⊗ T).obj d) :)
    · exact (congrArg (q.app d) (hf₂ d _ trivial hl)).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app hv₂ d) (((p, (⟨l, hl⟩ : (A₂ : SSet.{u}).obj d)), s) :
          ((P₀ ⊗ (A₂ : SSet.{u})) ⊗ T).obj d) :)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨l, hl⟩, s⟩ => ?_
    obtain hl | hl := hl
    · exact (hf₁ d _ trivial hl).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ d)
        (((⟨l, hl⟩ : (A₁ : SSet.{u}).obj d), s) : ((A₁ : SSet.{u}) ⊗ T).obj d) :)
    · exact (hf₂ d _ trivial hl).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ d)
        (((⟨l, hl⟩ : (A₂ : SSet.{u}).obj d), s) : ((A₂ : SSet.{u}) ⊗ T).obj d) :)
  · refine hQ _ ((congrArg Q₁ ?_).mp (relativeSections_vertex (x₁.app _ z)).1)
      ((congrArg Q₂ ?_).mp (relativeSections_vertex (x₂.app _ z)).1)
    · rw [lift_uncurry_vertex, show uncurry _ = _ from hg₁.symm]
      rfl
    · rw [lift_uncurry_vertex, show uncurry _ = _ from hg₂.symm]
      rfl
  · exact classSections_hom_ext (by rw [uncurry_comp_toFirst, uncurry_familyOf, hg₁])
  · exact classSections_hom_ext (by rw [uncurry_comp_toSecond, uncurry_familyOf, hg₂])

variable [InnerFibration q] [Quasicategory S] (hB : B ≫ q = lift (SSet.const m) (𝟙 D) ≫ u)
  (hzero : ∀ v : (classSections u q m B ((A₁ ⊓ A₂).ι ≫ π) Q₀ : SSet.{u}) _⦋0⦌, IsStronglyFinal v)

include hB hzero h₁₀ h₂₀ hQ in
/-- **A family is final when its parts are.** -/
theorem isStronglyFinal_of_pieces
    (w : (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u}) _⦋0⦌)
    (hw₁ : IsStronglyFinal ((toFirst h₁).app _ w))
    (hw₂ : IsStronglyFinal ((toSecond h₂).app _ w)) : IsStronglyFinal w := by
  have : InnerFibration (secondToMeet (m := m) (B := B) h₂₀) :=
    innerFibration_classRestrict _ rfl h₂₀ hB
  have : Quasicategory (classSections u q m B ((A₁ ⊓ A₂).ι ≫ π) Q₀ : SSet.{u}) :=
    quasicategory_relativeSections
  let pt := stdSimplex.isTerminalObj₀.from
    (classSections u q m B ((A₁ ⊓ A₂).ι ≫ π) Q₀ : SSet.{u})
  have hover : IsFinalOver (secondToMeet h₂₀) ((toSecond h₂).app _ w) :=
    IsFinalOver.of_comp (ρ := pt)
      (by
        rw [stdSimplex.isTerminalObj₀.hom_ext (secondToMeet h₂₀ ≫ pt)
          (stdSimplex.isTerminalObj₀.from _)]
        exact hw₂.isFinalOver_point)
      (hzero _).isFinalOver_point
  intro n σ hσ
  obtain ⟨x₁, hx₁⟩ := hw₁ n (σ ≫ toFirst h₁) (congrArg ((toFirst h₁).app _) hσ)
  obtain ⟨x₂, hx₂, hx₂₀⟩ := hover n (σ ≫ toSecond h₂) (x₁ ≫ firstToMeet h₁₀)
    (by rw [Category.assoc, ← toFirst_firstToMeet h₁ h₂ h₁₀ h₂₀, ← Category.assoc, ← hx₁,
      Category.assoc])
    (congrArg ((toSecond h₂).app _) hσ)
  obtain ⟨x, hxa, hxb⟩ := exists_pieces h₁ h₂ h₁₀ h₂₀ hQ x₁ x₂ hx₂₀.symm
  exact ⟨x, pieces_hom_ext h₁ h₂ (by rw [Category.assoc, hxa, hx₁])
    (by rw [Category.assoc, hxb, hx₂])⟩

variable (hinv : ∀ g g', AreNaturallyEquivalent g g' → Q₂ g → Q₂ g')

include hB hzero hinv h₁₀ h₂₀ hQ h₁ h₂ in
/-- **There is a final family with final parts when both parts have final families.** -/
theorem exists_isStronglyFinal_of_pieces
    (h : ∃ w : (classSections u q m B (A₁.ι ≫ π) Q₁ : SSet.{u}) _⦋0⦌, IsStronglyFinal w)
    (h' : ∃ w : (classSections u q m B (A₂.ι ≫ π) Q₂ : SSet.{u}) _⦋0⦌, IsStronglyFinal w) :
    ∃ w : (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u}) _⦋0⦌, IsStronglyFinal w ∧
      IsStronglyFinal ((toFirst h₁).app _ w) ∧ IsStronglyFinal ((toSecond h₂).app _ w) := by
  obtain ⟨w₁, hw₁⟩ := h
  obtain ⟨w₂, hw₂⟩ := h'
  have : Quasicategory (classSections u q m B (A₂.ι ≫ π) Q₂ : SSet.{u}) :=
    quasicategory_relativeSections
  obtain ⟨f⟩ := (hzero ((firstToMeet h₁₀).app _ w₁)).nonempty_edge
    ((secondToMeet h₂₀).app _ w₂)
  obtain ⟨w₂', e, he, hew⟩ := exists_invertible_classRestrict_lift _ rfl h₂₀ hB hinv w₂ f
    ((hzero _).isInvertibleEdge (hzero _) f)
  obtain ⟨x, hxa, hxb⟩ := exists_pieces h₁ h₂ h₁₀ h₂₀ hQ (T := Δ[0])
    (SSet.yonedaEquiv.symm w₁) (SSet.yonedaEquiv.symm w₂') (by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hew.symm)
  have hx₁ : IsStronglyFinal ((toFirst h₁).app _ (SSet.yonedaEquiv x)) := by
    rw [← SSet.yonedaEquiv_comp, hxa, Equiv.apply_symm_apply]
    exact hw₁
  have hx₂ : IsStronglyFinal ((toSecond h₂).app _ (SSet.yonedaEquiv x)) := by
    rw [← SSet.yonedaEquiv_comp, hxb, Equiv.apply_symm_apply]
    exact isStronglyFinal_of_isInvertibleEdge hw₂ he
  exact ⟨_, isStronglyFinal_of_pieces h₁ h₂ h₁₀ h₂₀ hQ hB hzero _ hx₁ hx₂, hx₁, hx₂⟩

include hB hzero hinv h₁₀ h₂₀ hQ in
/-- **The parts of a final family are final**, when both parts have final families. -/
theorem isStronglyFinal_pieces
    (h : ∃ w : (classSections u q m B (A₁.ι ≫ π) Q₁ : SSet.{u}) _⦋0⦌, IsStronglyFinal w)
    (h' : ∃ w : (classSections u q m B (A₂.ι ≫ π) Q₂ : SSet.{u}) _⦋0⦌, IsStronglyFinal w)
    {w : (classSections u q m B ((A₁ ⊔ A₂).ι ≫ π) Q : SSet.{u}) _⦋0⦌} (hw : IsStronglyFinal w) :
    IsStronglyFinal ((toFirst h₁).app _ w) ∧ IsStronglyFinal ((toSecond h₂).app _ w) := by
  obtain ⟨x, hx, hx₁, hx₂⟩ := exists_isStronglyFinal_of_pieces h₁ h₂ h₁₀ h₂₀ hQ hB hzero hinv h h'
  have : Quasicategory (classSections u q m B (A₁.ι ≫ π) Q₁ : SSet.{u}) :=
    quasicategory_relativeSections
  have : Quasicategory (classSections u q m B (A₂.ι ≫ π) Q₂ : SSet.{u}) :=
    quasicategory_relativeSections
  obtain ⟨j⟩ := hw.nonempty_edge x
  have hj := hx.isInvertibleEdge hw j
  exact ⟨isStronglyFinal_of_isInvertibleEdge hx₁ (hj.map (toFirst h₁)),
    isStronglyFinal_of_isInvertibleEdge hx₂ (hj.map (toSecond h₂))⟩

end Pieces

end FieldTheoryResults.DefectTriple

end
