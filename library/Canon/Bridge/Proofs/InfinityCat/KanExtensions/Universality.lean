import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Span.Shape
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Collage
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.ProductSlice
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitUniqueness
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Families of pointwise left Kan extensions and their universality

For a map `f : C ⟶ D` of quasicategories a family of maps from the collage of `f` is left extended
if at each vertex of `D` it is given by colimit cocones on the slices `C ×_D D_{/d}`.  Such a family
exists for given values on `C` when these colimits do; a further one maps, by transformations
constant on `C`, to any two families with the same values on `C`; and transformations constant on
`C` between left extended families are invertible.

See more: Lurie, *Higher topos theory*, Propositions 4.3.2.15 and 4.3.2.17.

## Main definitions

* `InfinityCat.KanExtensions.IsLeftExtended`, `InfinityCat.KanExtensions.HasColimitsAlong`

## Main results

* `InfinityCat.KanExtensions.exists_isLeftExtended`
* `InfinityCat.KanExtensions.exists_isLeftExtended_span`
* `InfinityCat.KanExtensions.isInvertibleTransformation_of_isLeftExtended`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase sourceIso)
open Canon.RelativeExtension.Span (upSpan lastPlace spanChain_eq_zero eq_or_eq_zero)
open Canon.RelativeExtension (slice)

universe u

noncomputable section

namespace InfinityCat.KanExtensions

variable {C D Y E : SSet.{u}} (f : C ⟶ D) [SSet.Quasicategory E]

/-- A family of maps from the collage is left extended if each is given at the vertices of the
base by colimit cocones. -/
def IsLeftExtended (G : mapCollage f ⊗ Y ⟶ E) : Prop :=
  ∀ (d : D _⦋0⦌) (y : Y _⦋0⦌),
    IsExtendedAt (IsSource f) (fibreIncl y ≫ G) ((inclBase f).app _ d)

/-- The diagrams on the slices `C ×_D D_{/d}` of a map out of `C` have colimits. -/
def HasColimitsAlong (F : C ⟶ E) : Prop :=
  ∀ d : D _⦋0⦌,
    ∃ (k : (SSet.baseChange.complex f (SSet.overVertex.forget d) : SSet.{u}) ⊗ Δ[1] ⟶ E)
      (e : E _⦋0⦌),
      SSet.ι₀ ≫ k = (SSet.baseChange.complex f (SSet.overVertex.forget d)).ι ≫ snd _ _ ≫ F ∧
        SSet.IsColimitCylinder k e

theorem exists_eq_inclBase (v : (mapCollage f) _⦋0⦌) (hv : ¬ IsSource f v) :
    (inclBase f).app _ v.base = v := by
  refine SSet.mapCollage.Simplex.eq_of rfl (SSet.stdSimplex.ext _ _ fun i ↦ ?_)
    fun _ _ h ↦ (SSet.mapCollage.false_of_time_one h).elim
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left hv).symm

theorem not_isSource_inclBase (d : D _⦋0⦌) : ¬ IsSource f ((inclBase f).app _ d) :=
  show (1 : Fin 2) ≠ 0 by decide

variable {f} in
theorem HasColimitsAlong.exists_colimit {F : C ⟶ E} (hF : HasColimitsAlong f F) (d : D _⦋0⦌) :
    ∃ (k : (slice (IsSource f) ((inclBase f).app _ d) : SSet.{u}) ⊗ Δ[1] ⟶ E) (e : E _⦋0⦌),
      SSet.ι₀ ≫ k = sliceProj (IsSource f) _ ≫ (sourceIso f).inv ≫ F ∧
        SSet.IsColimitCylinder k e := by
  obtain ⟨k, e, hk₀, hk⟩ := hF d
  refine ⟨inv (SSet.mapCollage.toSlice f d) ▷ Δ[1] ≫ k, e, ?_,
    Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _ hk⟩
  rw [SSet.ι₀_comp_assoc, hk₀, IsIso.inv_comp_eq]
  simp only [← Category.assoc]
  congr 1
  refine (cancel_mono (inclSource f)).1 ?_
  simp only [Category.assoc, ← SSet.mapCollage.sourceIso_hom_ι, Iso.inv_hom_id_assoc]
  exact (SSet.mapCollage.toSlice_forget f d).symm

/-- The property of lying over a vertex at time `0` in a family. -/
abbrev SourcePair (v : (mapCollage f ⊗ Y) _⦋0⦌) : Prop :=
  IsSource f v.1

/-- The simplices of a family at time `0`, as a family on the source. -/
def toSourceFamily :
    ((mapCollage f ⊗ Y).fullSubcomplex_o (SourcePair f) : SSet.{u}) ⟶ C ⊗ Y :=
  lift (SSet.Subcomplex.lift (((mapCollage f ⊗ Y).fullSubcomplex_o (SourcePair f)).ι ≫ fst _ _)
      (by rintro m - ⟨σ, rfl⟩; exact σ.2) ≫ (sourceIso f).inv)
    (((mapCollage f ⊗ Y).fullSubcomplex_o (SourcePair f)).ι ≫ snd _ _)

/-- The source of a family. -/
def ofSourceFamily :
    C ⊗ Y ⟶ ((mapCollage f ⊗ Y).fullSubcomplex_o (SourcePair f) : SSet.{u}) :=
  SSet.Subcomplex.lift (inclSource f ▷ Y) (by
    rintro m - ⟨σ, rfl⟩
    exact SSet.mapCollage.inclSource_mem f σ.1)

theorem ofSourceFamily_toSourceFamily : ofSourceFamily f ≫ toSourceFamily (Y := Y) f = 𝟙 _ :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine Prod.ext ?_ ?_
    · exact C.map_id_apply _ σ.1
    · rfl

variable [SSet.Quasicategory C] [SSet.Quasicategory D] [SSet.Quasicategory Y]

/-- A family on the source whose diagrams on the slices have colimits extends to a left extended
family. -/
theorem exists_isLeftExtended (F : C ⊗ Y ⟶ E)
    (hF : ∀ y, HasColimitsAlong f (fibreIncl y ≫ F)) :
    ∃ G : mapCollage f ⊗ Y ⟶ E, inclSource f ▷ Y ≫ G = F ∧ IsLeftExtended f G := by
  have := SSet.mapCollage.quasicategory f
  obtain ⟨G, hG, hGc⟩ := exists_family_extension (IsSource f) (SourcePair f)
    (fun _ _ _ _ _ ↦ Iff.rfl) (toSourceFamily f ≫ F) fun x y hx ↦ by
      obtain ⟨k, e, hk₀, hk⟩ := (hF y).exists_colimit x.base
      rw [exists_eq_inclBase f x hx] at k
      obtain ⟨d, rfl⟩ : ∃ d, (inclBase f).app _ d = x := ⟨_, exists_eq_inclBase f x hx⟩
      obtain ⟨k, e, hk₀, hk⟩ := (hF y).exists_colimit d
      refine ⟨k, e, hk₀.trans ?_, hk⟩
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
      refine congrArg (F.app m) (Prod.ext rfl ?_)
      show Y.map _ y = Y.map _ (Y.map _ (Y.map (SimplexCategory.σ 0).op y))
      rw [← Y.map_comp_apply, ← Y.map_comp_apply]
      exact congrArg (fun g ↦ Y.map g y)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  refine ⟨G, ?_, fun d y ↦ hGc _ y (not_isSource_inclBase f d)⟩
  rw [show inclSource f ▷ Y = ofSourceFamily f ≫
    ((mapCollage f ⊗ Y).fullSubcomplex_o (SourcePair f)).ι from rfl, Category.assoc, hG,
    ← Category.assoc, ofSourceFamily_toSourceFamily, Category.id_comp]

/-- The vertices of a family over the span at time `0` or at an end of the span. -/
abbrev SpanPair (v : (mapCollage f ⊗ (Y ⊗ upSpan.{u})) _⦋0⦌) : Prop :=
  IsSource f v.1 ∨ v.2.2.down.obj 0 ≠ WalkingSpan.zero

variable {f} in
omit [SSet.Quasicategory E] [SSet.Quasicategory C] [SSet.Quasicategory D]
  [SSet.Quasicategory Y] in
/-- Two families with the same values on the source, on the simplices at time `0` or at an end
of the span. -/
theorem exists_spanStart {G H : mapCollage f ⊗ Y ⟶ E}
    (hGH : inclSource f ▷ Y ≫ G = inclSource f ▷ Y ≫ H) :
    ∃ u₀ : ((mapCollage f ⊗ (Y ⊗ upSpan.{u})).fullSubcomplex_o (SpanPair f) : SSet.{u}) ⟶ E,
      ∀ (m : SimplexCategoryᵒᵖ)
        (σ : ((mapCollage f ⊗ (Y ⊗ upSpan.{u})).fullSubcomplex_o (SpanPair f) : SSet.{u}).obj m),
        (σ.1.2.2.down.obj (Fin.last _) ≠ WalkingSpan.right →
          u₀.app m σ = G.app m (σ.1.1, σ.1.2.1)) ∧
        (σ.1.2.2.down.obj (Fin.last _) ≠ WalkingSpan.left →
          u₀.app m σ = H.app m (σ.1.1, σ.1.2.1)) := by
  classical
  have hagree : ∀ (m : SimplexCategoryᵒᵖ) (σ : ((mapCollage f ⊗ (Y ⊗ upSpan.{u})).fullSubcomplex_o
      (SpanPair f) : SSet.{u}).obj m), σ.1.2.2.down.obj (Fin.last _) = WalkingSpan.zero →
        G.app m (σ.1.1, σ.1.2.1) = H.app m (σ.1.1, σ.1.2.1) := fun m σ h ↦ by
    have hs : ∀ i, SSet.stdSimplex.asOrderHom σ.1.1.time i = 0 := fun i ↦
      (σ.2 i).resolve_right fun hn ↦ hn (spanChain_eq_zero h i)
    rw [← SSet.mapCollage.inclSource_source f σ.1.1 hs]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hGH m)
      ((σ.1.1.source (𝟙 m) (SSet.mapCollage.time_id f hs), σ.1.2.1) : (C ⊗ Y).obj m)
  let val : ∀ m : SimplexCategoryᵒᵖ, ((mapCollage f ⊗ (Y ⊗ upSpan.{u})).fullSubcomplex_o
      (SpanPair f) : SSet.{u}).obj m → E.obj m := fun m σ ↦
    if σ.1.2.2.down.obj (Fin.last _) = WalkingSpan.right then H.app m (σ.1.1, σ.1.2.1)
    else G.app m (σ.1.1, σ.1.2.1)
  refine ⟨{ app := fun m ↦ ↾(val m)
            naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_ }, fun m σ ↦ ⟨?_, ?_⟩⟩
  · let τ := ((mapCollage f ⊗ (Y ⊗ upSpan.{u})).fullSubcomplex_o (SpanPair f) : SSet.{u}).map g σ
    let a := τ.1.2.2.down.obj (Fin.last _)
    have e : a = σ.1.2.2.down.obj (g.unop.toOrderHom (Fin.last _)) := rfl
    have φ : a ⟶ σ.1.2.2.down.obj (Fin.last _) :=
      eqToHom e ≫ σ.1.2.2.down.map (homOfLE (Fin.le_last _))
    show (if a = WalkingSpan.right then H.app m' (τ.1.1, τ.1.2.1)
      else G.app m' (τ.1.1, τ.1.2.1)) = E.map g _
    by_cases hx : σ.1.2.2.down.obj (Fin.last _) = WalkingSpan.right
    · show _ = E.map g (if _ then _ else _)
      rw [if_pos hx]
      by_cases hy : a = WalkingSpan.right
      · rw [if_pos hy]
        exact NatTrans.naturality_apply H g ((σ.1.1, σ.1.2.1) : (mapCollage f ⊗ Y).obj m)
      · rw [if_neg hy]
        exact (hagree m' τ ((eq_or_eq_zero φ).resolve_left fun e ↦ hy (e.trans hx))).trans
          (NatTrans.naturality_apply H g ((σ.1.1, σ.1.2.1) : (mapCollage f ⊗ Y).obj m))
    · show _ = E.map g (if _ then _ else _)
      rw [if_neg hx, if_neg fun hy ↦ hx (((eq_or_eq_zero φ).resolve_right fun h₀ ↦
        nomatch hy.symm.trans h₀).symm.trans hy)]
      exact NatTrans.naturality_apply G g ((σ.1.1, σ.1.2.1) : (mapCollage f ⊗ Y).obj m)
  · exact fun h ↦ if_neg h
  · intro h
    by_cases hr : σ.1.2.2.down.obj (Fin.last _) = WalkingSpan.right
    · exact if_pos hr
    · refine (if_neg hr).trans (hagree m σ ?_)
      match hv : σ.1.2.2.down.obj (Fin.last _) with
      | none => rfl
      | some WalkingPair.left => exact absurd hv h
      | some WalkingPair.right => exact absurd hv hr

/-- A leg of the span as an edge. -/
def legMap {b : WalkingSpan} (j : WalkingSpan.zero ⟶ b) : (Δ[1] : SSet.{u}) ⟶ upSpan.{u} :=
  SSet.yonedaEquiv.symm ⟨ComposableArrows.mk₁ j⟩

theorem legMap_obj {b : WalkingSpan} (j : WalkingSpan.zero ⟶ b) {m : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj m) (i : Fin (m.unop.len + 1)) :
    ((legMap j).app m t).down.obj i = WalkingSpan.zero ∨ ((legMap j).app m t).down.obj i = b :=
  match h : (SSet.stdSimplex.asOrderHom t) i with
  | 0 => Or.inl (congrArg (ComposableArrows.mk₁ j).obj h)
  | 1 => Or.inr (congrArg (ComposableArrows.mk₁ j).obj h)

/-- A family over the span, restricted to a leg. -/
def alongLeg {b : WalkingSpan} (j : WalkingSpan.zero ⟶ b) :
    (mapCollage f ⊗ Y) ⊗ Δ[1] ⟶ mapCollage f ⊗ (Y ⊗ upSpan.{u}) :=
  (α_ _ _ _).hom ≫ mapCollage f ◁ (Y ◁ legMap j)

variable {f} in
/-- Two families with the same values on the source receive transformations, constant on the
source, from one left extended family. -/
theorem exists_isLeftExtended_span {G H : mapCollage f ⊗ Y ⟶ E}
    (hGH : inclSource f ▷ Y ≫ G = inclSource f ▷ Y ≫ H)
    (hG : ∀ y, HasColimitsAlong f (inclSource f ≫ fibreIncl y ≫ G)) :
    ∃ (G₀ : mapCollage f ⊗ Y ⟶ E) (a b : (mapCollage f ⊗ Y) ⊗ Δ[1] ⟶ E),
      IsLeftExtended f G₀ ∧ SSet.ι₀ ≫ a = G₀ ∧ SSet.ι₁ ≫ a = G ∧ SSet.ι₀ ≫ b = G₀ ∧
        SSet.ι₁ ≫ b = H ∧
        (inclSource f ▷ Y) ▷ Δ[1] ≫ a = fst _ _ ≫ inclSource f ▷ Y ≫ G ∧
        (inclSource f ▷ Y) ▷ Δ[1] ≫ b = fst _ _ ≫ inclSource f ▷ Y ≫ G := by
  have := SSet.mapCollage.quasicategory f
  have : SSet.Quasicategory upSpan.{u} := SSet.quasicategory_uliftFunctor _
  have : SSet.Quasicategory (Y ⊗ upSpan.{u}) := SSet.quasicategory_tensor
  obtain ⟨u₀, hu₀⟩ := exists_spanStart hGH
  obtain ⟨K, hK, hKc⟩ := exists_family_extension (IsSource f) (SpanPair f)
    (fun x z h v w ↦ by
      refine or_iff_left fun hn ↦ hn ?_
      have hz : z.2.down.obj 0 = WalkingSpan.zero := not_not.1 fun h' ↦ h (Or.inr h')
      exact spanChain_eq_zero (s := w.1.2.down) ((congrArg (fun z ↦ z.2.down.obj 0) w.2).trans hz) _)
    u₀ fun x z hx ↦ by
      obtain ⟨d, rfl⟩ : ∃ d, (inclBase f).app _ d = x :=
        ⟨_, exists_eq_inclBase f x fun h ↦ hx (Or.inl h)⟩
      obtain ⟨k, e, hk₀, hk⟩ := (hG z.1).exists_colimit d
      refine ⟨k, e, hk₀.trans ?_, hk⟩
      have hz : z.2.down.obj 0 = WalkingSpan.zero := not_not.1 fun h' ↦ hx (Or.inr h')
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
      refine Eq.trans ?_ ((hu₀ m _).1 fun h' ↦ ?_).symm
      swap
      · change z.2.down.obj _ = WalkingSpan.right at h'
        have hl : ∀ i : Fin 1, z.2.down.obj i = WalkingSpan.zero := fun i ↦
          (congrArg _ (Subsingleton.elim i 0)).trans hz
        exact nomatch ((hl _).symm.trans h' : WalkingSpan.zero = WalkingSpan.right)
      refine congrArg (G.app m) (Prod.ext ?_ ?_)
      · exact SSet.mapCollage.inclSource_source f _
          (SSet.mapCollage.time_eq_zero f ((sliceProj (IsSource f) _).app m σ).2)
      show Y.map _ z.1 = Y.map _ (Y.map _ (Y.map (SimplexCategory.σ 0).op z.1))
      rw [← Y.map_comp_apply, ← Y.map_comp_apply]
      exact congrArg (fun g ↦ Y.map g z.1)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  let ℓ : ∀ {b : WalkingSpan}, (WalkingSpan.zero ⟶ b) → ((mapCollage f ⊗ Y) ⊗ Δ[1] ⟶ E) :=
    fun j ↦ alongLeg f j ≫ K
  have hstart : SSet.ι₀ ≫ ℓ WalkingSpan.Hom.fst = SSet.ι₀ ≫ ℓ WalkingSpan.Hom.snd :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ congrArg (K.app m)
      (Prod.ext rfl (Prod.ext rfl (ULift.ext _ _
        (Canon.RelativeExtension.Span.spanChain_ext fun _ ↦ rfl))))
  have hmem : ∀ {m : SimplexCategoryᵒᵖ} {σ : (mapCollage f ⊗ (Y ⊗ upSpan.{u})).obj m} (h),
      K.app m σ = u₀.app m ⟨σ, h⟩ := fun {m σ} h ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hK m) ⟨σ, h⟩
  refine ⟨SSet.ι₀ ≫ ℓ WalkingSpan.Hom.fst, ℓ WalkingSpan.Hom.fst, ℓ WalkingSpan.Hom.snd,
    fun d y ↦ ?_, rfl, ?_, hstart.symm, ?_, ?_, ?_⟩
  · have h := hKc ((inclBase f).app _ d) (y, ⟨ComposableArrows.mk₀ WalkingSpan.zero⟩)
      fun h ↦ h.elim (not_isSource_inclBase f d) fun hn ↦ hn rfl
    have e : fibreIncl (M := mapCollage f) y ≫ SSet.ι₀ ≫ alongLeg f WalkingSpan.Hom.fst =
        fibreIncl (M := mapCollage f) (Z := Y ⊗ upSpan.{u})
          (y, ⟨ComposableArrows.mk₀ WalkingSpan.zero⟩) :=
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rfl
        · rfl
        · exact ULift.ext _ _ (Canon.RelativeExtension.Span.spanChain_ext fun _ ↦ rfl)
    show IsExtendedAt _ (fibreIncl y ≫ SSet.ι₀ ≫ alongLeg f WalkingSpan.Hom.fst ≫ K) _
    rwa [reassoc_of% e]
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine (hmem (σ := (alongLeg f WalkingSpan.Hom.fst).app m (SSet.ι₁.app m σ))
      fun i ↦ Or.inr (nomatch ·)).trans ((hu₀ m _).1 (nomatch ·))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine (hmem (σ := (alongLeg f WalkingSpan.Hom.snd).app m (SSet.ι₁.app m σ))
      fun i ↦ Or.inr (nomatch ·)).trans ((hu₀ m _).2 (nomatch ·))
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine (hmem (σ := (alongLeg f WalkingSpan.Hom.fst).app m
      (((inclSource f ▷ Y) ▷ Δ[1]).app m σ)) fun i ↦ Or.inl rfl).trans ((hu₀ m _).1 fun h ↦ ?_)
    rcases legMap_obj WalkingSpan.Hom.fst σ.2 (Fin.last _) with e | e <;>
      exact absurd (e.symm.trans h) (nomatch ·)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine ((hmem (σ := (alongLeg f WalkingSpan.Hom.snd).app m
      (((inclSource f ▷ Y) ▷ Δ[1]).app m σ)) fun i ↦ Or.inl rfl).trans
        ((hu₀ m _).2 fun h ↦ ?_)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hGH m) σ.1).symm
    rcases legMap_obj WalkingSpan.Hom.snd σ.2 (Fin.last _) with e | e <;>
      exact absurd (e.symm.trans h) (nomatch ·)

omit [SSet.Quasicategory E] [SSet.Quasicategory C] [SSet.Quasicategory D]
  [SSet.Quasicategory Y] in
/-- The cylinder at a vertex in a transformation. -/
theorem const_whiskerRight_comp {K X : SSet.{u}} (x : X _⦋0⦌) (a : X ⊗ Δ[1] ⟶ E) :
    (SSet.const x : K ⟶ X) ▷ Δ[1] ≫ a =
      snd K Δ[1] ≫ lift (SSet.const x) (𝟙 _) ≫ a := by
  rw [← Category.assoc (snd K Δ[1])]
  congr 1

variable {f} in
omit [SSet.Quasicategory C] [SSet.Quasicategory D] [SSet.Quasicategory Y] in
/-- A transformation, constant on the source, between left extended families is invertible. -/
theorem isInvertibleTransformation_of_isLeftExtended {F : C ⊗ Y ⟶ E}
    (a : (mapCollage f ⊗ Y) ⊗ Δ[1] ⟶ E) (hsrc : (inclSource f ▷ Y) ▷ Δ[1] ≫ a = fst _ _ ≫ F)
    (h₀ : IsLeftExtended f (SSet.ι₀ ≫ a)) (h₁ : IsLeftExtended f (SSet.ι₁ ≫ a)) :
    IsInvertibleTransformation a := by
  rintro ⟨x, y⟩
  by_cases hx : IsSource f x
  · obtain ⟨c, rfl⟩ : ∃ c, (inclSource f).app _ c = x :=
      ⟨_, SSet.mapCollage.inclSource_source f x fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact hx⟩
    let v : (C ⊗ Y) _⦋0⦌ := (c, y)
    let w : (mapCollage f ⊗ Y) _⦋0⦌ := (inclSource f ▷ Y).app _ v
    show IsInvertibleEdge (SSet.Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (X := (Δ[1] : SSet.{u})) w) (𝟙 _) ≫ a)))
    have e : lift (SSet.const (X := (Δ[1] : SSet.{u})) w) (𝟙 _) ≫ a =
        SSet.const (F.app _ v) := by
      have h : lift (SSet.const (X := (Δ[1] : SSet.{u})) w) (𝟙 _) =
          lift (SSet.const v) (𝟙 _) ≫ (inclSource f ▷ Y) ▷ Δ[1] := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
            CartesianMonoidalCategory.whiskerRight_fst,
            CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
        · simp
      rw [h, Category.assoc, hsrc, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (E.σ 0 (F.app _ v))) ?_
      ((isInvertibleEdge_iff_isEquivalenceEdge _).2 (SSet.isEquivalenceEdge_σ _))
    show E.σ 0 (F.app _ v) = SSet.yonedaEquiv _
    rw [e]
    exact congrArg (fun g ↦ E.map g (F.app _ v))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · obtain ⟨d, rfl⟩ : ∃ d, (inclBase f).app _ d = x := ⟨_, exists_eq_inclBase f x hx⟩
    let v : (mapCollage f ⊗ Y) _⦋0⦌ := ((inclBase f).app _ d, y)
    let S := slice (IsSource f) ((inclBase f).app _ d)
    let w := SSet.yonedaEquiv (lift (SSet.const (X := (Δ[1] : SSet.{u})) v) (𝟙 _) ≫ a)
    let p : (S : SSet.{u}) ⊗ Δ[1] ⟶ mapCollage f ⊗ Y :=
      sliceCylinder (IsSource f) ((inclBase f).app _ d) ≫ fibreIncl y
    let g : (S : SSet.{u}) ⟶ C ⊗ Y :=
      sliceProj (IsSource f) _ ≫ (sourceIso f).inv ≫ fibreIncl y
    have hv : (fibreIncl y).app _ ((inclBase f).app _ d) = v := fibreIncl_app y _
    have he₀ : E.δ 1 w = (SSet.ι₀ ≫ a).app _ ((fibreIncl y).app _ ((inclBase f).app _ d)) :=
      (InfinityCat.δ_one_component a v).trans (congrArg _ hv.symm)
    have he₁ : E.δ 0 w = (SSet.ι₁ ≫ a).app _ ((fibreIncl y).app _ ((inclBase f).app _ d)) :=
      (InfinityCat.δ_zero_component a v).trans (congrArg _ hv.symm)
    have hp₁ : SSet.ι₁ ≫ p = SSet.const v := by
      refine ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fibreIncl y) (ι₁_sliceCylinder (IsSource f) _)).trans ?_))
      rw [SSet.const_comp, hv]
    have hp₀ : SSet.ι₀ ≫ p = g ≫ inclSource f ▷ Y := by
      refine ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fibreIncl y) (ι₀_sliceCylinder (IsSource f) _)).trans ?_))
      simp only [g, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp [fibreIncl, SSet.mapCollage.sourceIso_hom_ι]
      · simp [fibreIncl, SSet.comp_const]
    refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk w he₀ he₁) rfl
      ((isInvertibleEdge_iff_isEquivalenceEdge _).2 ?_)
    refine SSet.IsColimitCylinder.isEquivalenceEdge (F := g ≫ F)
      (h₀ d y) (h₁ d y)
      (SSet.Homotopy.ofCylinder (p ▷ Δ[1] ≫ a)
        (by rw [SSet.ι₀_comp_assoc, Category.assoc])
        (by rw [SSet.ι₁_comp_assoc, Category.assoc]))
      _ ?_ ?_
    · show SSet.ι₀ ▷ Δ[1] ≫ p ▷ Δ[1] ≫ a = _
      rw [← comp_whiskerRight_assoc, hp₀, comp_whiskerRight_assoc, hsrc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
    · show SSet.ι₁ ▷ Δ[1] ≫ p ▷ Δ[1] ≫ a = _
      rw [← comp_whiskerRight_assoc, hp₁, const_whiskerRight_comp]
      exact congrArg (snd _ _ ≫ ·) (Equiv.symm_apply_apply _ _).symm

end InfinityCat.KanExtensions
