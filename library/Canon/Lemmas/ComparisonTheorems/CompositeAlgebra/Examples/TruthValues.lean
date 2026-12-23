/-
The truth values with n compatible tensor products, and active morphisms to them.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.ActiveCones
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.ActiveValues
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ActiveMaps
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.LineFactorisations
import Canon.Lemmas.InfinityCat.TruthValuesComposite
import Canon.Lemmas.InfinityCat.TruthValuesValuation
import Mathlib.Order.ULift

/-!
# Active morphisms under a diagram of truth values

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be the infinity-category of truth values with `n` compatible tensor
products, all of them disjunction.  The active morphisms from an object of `C` to objects of the
underlying infinity-category are determined by the disjunction of the members of the object.  So
restriction from a cone to its base is an equivalence of the active morphisms under the two exactly
when the value of the cone point implies some value of the base.

## Main results

* `ComparisonTheorems.CompositeAlgebra.IsTruthValued`: the truth values with `n` tensor products.
* `ComparisonTheorems.CompositeAlgebra.IsTruthValued.hasActiveValues`: disjunctions are active values.
* `ComparisonTheorems.CompositeAlgebra.isEquivalence_coneBase_iff`: restriction to the base of a cone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {C L Y : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}}

/-- The map of nerves of a functor from the opposite of `Δⁿ` to pointed finite sets. -/
def pointsMap (Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}) : NDelta.{u} n ⟶ NFin.{u} :=
  PropFam.baseMap Φ

/-- The infinity-category `C` is the pullback of the truth values along the nerve of a functor `Φ`
from the opposite of `Δⁿ` to pointed finite sets that has one point at the corolla and does not send
a point to the base point along an active morphism. -/
structure IsTruthValued (t : C ⟶ nerve PropFam.{u}) (p : C ⟶ NDelta.{u} n)
    (Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}) : Prop where
  isPullback : IsPullback t p PropFam.proj.{u} (pointsMap Φ)
  card_corolla : (Φ.obj (op (DeltaN.corolla n))).card = 1
  map_ne_none : ∀ {b b' : (DeltaN.{u} n)ᵒᵖ} (f : b ⟶ b'), DeltaN.IsActive f.unop →
    ∀ a, Φ.map f a ≠ none

/-- The truth values with `n` compatible tensor products, all of them disjunction. -/
theorem IsTruthValued.of_cut (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) :
    IsTruthValued t p (DeltaN.cut n) where
  isPullback := sq
  card_corolla := DeltaN.numCells_corolla.{u} n
  map_ne_none _ hf a := DeltaN.cut_map_ne_none_of_isActive hf a

/-- The pullback along an axis of the truth values with `n` compatible tensor products. -/
theorem IsTruthValued.of_incl (sq : IsPullback t p PropFam.proj.{u} (NDelta.cut.{u} n)) {k : Fin n}
    {D : SSet.{u}} {t' : D ⟶ C} {r : D ⟶ NDelta.{u} 1} (sq' : IsPullback t' r p (NDelta.incl k)) :
    IsTruthValued (t' ≫ t) r ((DeltaN.incl.{u} k).op ⋙ DeltaN.cut n) where
  isPullback := PropFam.isPullback_comp_incl sq sq'
  card_corolla := PropFam.card_cut_incl_corolla.{u} k
  map_ne_none _ hf a := DeltaN.cut_map_ne_none_of_isActive (isActive_incl_map k hf) a

/-- The truth value of an object of `C`: the disjunction of the members of its family. -/
def disjunction (t : C ⟶ nerve PropFam.{u}) (x : C _⦋0⦌) : Prop :=
  (nerveEquiv (t.app _ x)).any

/-- In a family with one member, the disjunction of the members is this member. -/
theorem lt_and_any_iff {X : PropFam.{u}} {a m : ℕ} (h : X.card = m) (hm : m = 1) :
    a < m ∧ X.any ↔ ∃ h : a < X.card, X.mem ⟨a, h⟩ := by
  obtain ⟨⟨k, q⟩⟩ := X
  obtain rfl : k = 1 := h.trans hm
  subst h
  refine ⟨fun ⟨ha, b, hb⟩ => ⟨ha, ?_⟩, fun ⟨ha, hb⟩ => ⟨ha, _, hb⟩⟩
  rwa [Subsingleton.elim (α := Fin 1) ⟨a, ha⟩ b]

/-- The underlying infinity-category is the poset of truth values. -/
theorem isThin_deltaUnderlying (hΦ : IsTruthValued t p Φ) :
    IsThin (deltaUnderlying n p : SSet.{u}) (fun z => disjunction t z.1) fun _ => True :=
  PropFam.isThin_fibre (Φ := Φ) hΦ.isPullback (op (DeltaN.corolla.{u} n))
    hΦ.card_corolla

/-- Two natural transformations with active components that end in the underlying infinity-category
are equal when their ends agree. -/
theorem activeCylinder_ext (hΦ : IsTruthValued t p Φ)
    {G G' : Y ⊗ Δ[1] ⟶ C} (hG : ∀ e, NDelta.IsActiveEdge (p.app _ (G.app _ e)))
    (hG' : ∀ e, NDelta.IsActiveEdge (p.app _ (G'.app _ e))) (h₀ : ι₀ ≫ G = ι₀ ≫ G')
    (h₁ : ι₁ ≫ G = ι₁ ≫ G') (hp : ι₁ ≫ G ≫ p = const (NDelta.corolla n)) : G = G' := by
  have hp' : ι₁ ≫ G' ≫ p = const (NDelta.corolla n) := by
    rw [← Category.assoc, ← h₁, Category.assoc, hp]
  refine PropFam.pull_hom_ext (Φ := Φ) hΦ.isPullback (cylinder_ext_of_isActiveEdge (f := G ≫ p)
    (g := G' ≫ p) hG hG' ?_ ?_ ?_) fun w => ?_
  · rw [← Category.assoc, h₀, Category.assoc]
  · exact fun k => by rw [hp, InfinityCat.const_app_vertex]
  · exact fun k => by rw [hp', InfinityCat.const_app_vertex]
  · rcases cylinder_vertex_cases w with hw | hw
    · rw [hw]
      exact congrArg (fun φ : Y ⟶ C => φ.app _ w.1) h₀
    · rw [hw]
      exact congrArg (fun φ : Y ⟶ C => φ.app _ w.1) h₁

/-- Between a map `f` to `C` with active edges and a map `g` to the underlying infinity-category
there is a natural transformation with active components if the values of `f` imply those of
`g`. -/
theorem exists_activeCylinder (hΦ : IsTruthValued t p Φ) {f : Y ⟶ C}
    (hf : ∀ e, NDelta.IsActiveEdge (p.app _ (f.app _ e)))
    (g : Y ⟶ (deltaUnderlying n p : SSet.{u}))
    (hfg : ∀ y, disjunction t (f.app _ y) → disjunction t (g.app _ y).1) :
    ∃ G : Y ⊗ Δ[1] ⟶ C, ι₀ ≫ G = f ∧ ι₁ ≫ G = g ≫ (deltaUnderlying n p).ι ∧
      ∀ e, NDelta.IsActiveEdge (p.app _ (G.app _ e)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_activeHomotopy (f ≫ p) hf
  have hmono : ∀ e : Y _⦋1⦌, disjunction t (g.app _ (Y.δ 1 e)).1 →
      disjunction t (g.app _ (Y.δ 0 e)).1 := fun e => by
    have := (isThin_deltaUnderlying hΦ).2.1 (g.app _ e)
    rw [← δ_naturality_apply, ← δ_naturality_apply] at this
    exact this
  have hs : f ≫ t ≫ PropFam.proj = ι₀ ≫ H ≫ pointsMap Φ := by
    rw [hΦ.isPullback.w, ← Category.assoc ι₀, h₀, Category.assoc]
  let v : (Y ⊗ Δ[1] : SSet.{u}) _⦋0⦌ → ℕ → Prop := fun w a =>
    (stdSimplex.obj₀Equiv w.2 = 0 ∧ PropFam.valOf (f ≫ t) w.1 a) ∨
      (stdSimplex.obj₀Equiv w.2 = 1 ∧ disjunction t (g.app _ w.1).1)
  have hv₀ : ∀ y a, v (ι₀.app _ y) a ↔ PropFam.valOf (f ≫ t) y a := fun y a =>
    ⟨fun h => h.elim And.right fun h => absurd (show (0 : Fin 2) = 1 from h.1) (by decide),
      fun h => Or.inl ⟨rfl, h⟩⟩
  have hv₁ : ∀ y a, v (ι₁.app _ y) a ↔ disjunction t (g.app _ y).1 := fun y a =>
    ⟨fun h => h.elim (fun h => absurd (show (1 : Fin 2) = 0 from h.1) (by decide)) And.right,
      fun h => Or.inr ⟨rfl, h⟩⟩
  have hv : PropFam.IsMonotoneValuation (H ≫ pointsMap Φ) v := by
    intro e a c hac ha
    rcases cylinder_vertex_cases ((Y ⊗ Δ[1] : SSet.{u}).δ 0 e) with he | he
    · obtain ⟨y, rfl⟩ : ∃ y, e = ι₀.app _ y := ⟨_, cylinder_edge_eq he⟩
      rw [← δ_naturality_apply] at ha ⊢
      refine (hv₀ _ _).2 (PropFam.isMonotoneValuation_valOf (f ≫ t) (Category.assoc _ _ _) y a c ?_
        ((hv₀ _ _).1 ha))
      rw [hs]
      exact hac
    · rw [he]
      refine (hv₁ _ _).2 (hmono e.1 ?_)
      rcases cylinder_vertex_cases ((Y ⊗ Δ[1] : SSet.{u}).δ 1 e) with he' | he'
      · rw [he'] at ha
        obtain ⟨h, hm⟩ := (hv₀ _ _).1 ha
        exact hfg _ ⟨_, hm⟩
      · rw [he'] at ha
        exact (hv₁ _ _).1 ha
  have hg : (g ≫ (deltaUnderlying n p).ι) ≫ p = ι₁ ≫ H := by
    rw [h₁, deltaUnderlying_comp]
  refine ⟨hΦ.isPullback.lift (PropFam.valuationMap _ v hv) H (PropFam.valuationMap_comp_proj v hv),
    hΦ.isPullback.hom_ext ?_ ?_, hΦ.isPullback.hom_ext ?_ ?_, fun e => ?_⟩
  · rw [Category.assoc, hΦ.isPullback.lift_fst]
    refine PropFam.hom_ext_valOf ?_ fun y a => ?_
    · rw [Category.assoc, PropFam.valuationMap_comp_proj, Category.assoc, hs]
    · refine (PropFam.valOf_valuationMap v hv (ι₀.app _ y) a).trans
        ⟨fun h => (hv₀ _ _).1 h.2, fun h => ⟨?_, (hv₀ _ _).2 h⟩⟩
      have := congrArg (fun φ : Y ⟶ NFin.{u} => ((φ.app _ y).obj 0).card) hs
      exact h.1.trans_eq this
  · rw [Category.assoc, hΦ.isPullback.lift_snd, h₀]
  · rw [Category.assoc, hΦ.isPullback.lift_fst]
    have hc : (ι₁ ≫ PropFam.valuationMap _ v hv) ≫ PropFam.proj =
        ((g ≫ (deltaUnderlying n p).ι) ≫ t) ≫ PropFam.proj := by
      rw [Category.assoc, PropFam.valuationMap_comp_proj, Category.assoc, hΦ.isPullback.w,
        ← Category.assoc, ← Category.assoc _ p, hg]
    refine PropFam.hom_ext_valOf hc fun y a => ?_
    · refine (PropFam.valOf_valuationMap v hv (ι₁.app _ y) a).trans
        ((and_congr_right' (hv₁ y a)).trans (lt_and_any_iff ?_ ?_))
      · exact (congrArg (fun φ : Y ⟶ NFin.{u} => ((φ.app _ y).obj 0).card) hc).symm
      · have := congrArg (fun φ : Y ⟶ NDelta.{u} n => φ.app _ y) h₁
        have h' := (congrArg (fun x => (((pointsMap Φ).app (op ⦋0⦌) x).obj 0).card)
          (this.trans (InfinityCat.const_app_vertex _ y)))
        exact h'.trans hΦ.card_corolla
  · rw [Category.assoc, hΦ.isPullback.lift_snd, hg]
  · rw [← NatTrans.comp_app_apply, hΦ.isPullback.lift_snd]
    exact hH e

/-- The truth value of the object given by a family. -/
theorem disjunction_iff_of_eq (hΦ : IsTruthValued t p Φ) {x : C _⦋0⦌} {b : (DeltaN.{u} n)ᵒᵖ}
    {q : Fin (Φ.obj b).card → Prop}
    (hx : x = PropFam.pullVertex (Φ := Φ) hΦ.isPullback b q) : disjunction t x ↔ ∃ a, q a :=
  (iff_of_eq (congrArg (disjunction t) hx)).trans
    (PropFam.fibreVal_fibreVertex (Φ := Φ) hΦ.isPullback _ _)

/-- Along an active morphism of `C` no truth value is lost. -/
theorem disjunction_of_isActiveEdge (hΦ : IsTruthValued t p Φ)
    {e : C _⦋1⦌} (he : NDelta.IsActiveEdge (p.app _ e)) :
    disjunction t (C.δ 1 e) → disjunction t (C.δ 0 e) := by
  obtain ⟨b, b', f, q, q', h, rfl⟩ := PropFam.exists_eq_pullEdge (Φ := Φ) hΦ.isPullback e
  have hf : DeltaN.IsActive f.unop :=
    (congrArg NDelta.IsActiveEdge (PropFam.snd_pullEdge (Φ := Φ) hΦ.isPullback f q q' h)).mp he
  rw [disjunction_iff_of_eq hΦ (PropFam.δ_one_pullEdge (Φ := Φ) hΦ.isPullback f q q' h),
    disjunction_iff_of_eq hΦ (PropFam.δ_zero_pullEdge (Φ := Φ) hΦ.isPullback f q q' h)]
  rintro ⟨a, ha⟩
  obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 (hΦ.map_ne_none f hf a)
  exact ⟨a', h a a' ha' ha⟩

/-- The disjunction of the members of an object of the truth values determines the active morphisms
from the object to objects of the underlying infinity-category. -/
theorem IsTruthValued.hasActiveValues (hΦ : IsTruthValued t p Φ) :
    HasActiveValues p fun x => ULift.up.{u} (disjunction t x) where
  underlying :=
    { mem := fun _ => trivial
      mono := (isThin_deltaUnderlying hΦ).2.1
      ext := fun h => (isThin_deltaUnderlying hΦ).2.2.1 _ _ _ fun x =>
        iff_of_eq (congrArg ULift.down (h x))
      exists_map := fun X φ _ hφ => by
        obtain ⟨f, hf⟩ := (isThin_deltaUnderlying hΦ).2.2.2 X (fun x => (φ x).down)
          (fun _ => trivial) hφ
        exact ⟨f, fun x => congrArg ULift.up (propext (hf x))⟩ }
  mono _ he := disjunction_of_isActiveEdge hΦ he
  ext hG hG' h₀ h₁ hp := activeCylinder_ext hΦ hG hG' h₀ h₁ hp
  exists_cylinder hf g hfg := exists_activeCylinder hΦ hf g hfg

/-- Restriction to the base of a cone is an equivalence of the active morphisms, into objects of the
underlying infinity-category, exactly when the value of the cone point implies some value of the
base. -/
theorem isEquivalence_coneBase_iff (hΦ : IsTruthValued t p Φ)
    (F : cone L ⟶ (activeMorphisms p : SSet.{u}))
    {R : (activeCocones p F : SSet.{u}) ⟶ activeCocones p (coneBase L ≫ F)}
    (hR : R ≫ (activeCocones p (coneBase L ≫ F)).ι =
      (activeCocones p F).ι ≫ altSlice.restrict (coneBase L) F) :
    IsEquivalence R ↔ (disjunction t (F.app _ (coneVertex L)).1 →
      ∃ l, disjunction t (F.app _ ((coneBase L).app _ l)).1) := by
  rw [hΦ.hasActiveValues.isEquivalence_iff (coneBase L) F hR]
  constructor
  · exact fun h => h ⟨∃ l, disjunction t (F.app _ ((coneBase L).app _ l)).1⟩
      (fun l hl => ⟨l, hl⟩) _
  · intro h z hz l hl
    obtain ⟨k, rfl⟩ | rfl := eq_coneBase_or_eq_coneVertex l
    · exact hz k hl
    · obtain ⟨k, hk⟩ := h hl
      exact hz k hk

end ComparisonTheorems.CompositeAlgebra
