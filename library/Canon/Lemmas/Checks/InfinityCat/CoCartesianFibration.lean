import Canon.InfinityCat.Cofinal
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.Quasicategory.ChainColimit
import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# CoCartesian fibrations of categories, and those with Kan complexes as fibres

The nerve of a functor is a coCartesian fibration exactly when the opposite functor is a fibered
category in the sense of Grothendieck, and a map of simplicial sets is a left fibration exactly
when it is a coCartesian fibration whose fibres are Kan complexes (Lurie, *Higher topos theory*,
Remark 2.4.2.2 and Proposition 2.4.2.4).

## Main results

* `Checks.CoCartesianFibration.isCoCartesianFibration_nerveMap_iff_isFibered`
* `Checks.CoCartesianFibration.leftFibrations_iff_isCoCartesianFibration`
* `Checks.CoCartesianFibration.isRightFibration_iff_isCoCartesianFibration`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat SSet.modelCategoryQuillen

namespace Checks.CoCartesianFibration

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)

/-- The edge of a morphism is coCartesian for the nerve of a functor exactly when the opposite
morphism is strongly Cartesian for the opposite functor. -/
theorem isCoCartesianEdge_nerveMap_iff_isStronglyCartesian {x y : C} (f : x ⟶ y) :
    IsCoCartesianEdge (nerveMap F) (ComposableArrows.mk₁ f) ↔
      F.op.IsStronglyCartesian (F.map f).op f.op := by
  have lift {a b : Cᵒᵖ} (w : F.op.obj a ⟶ F.op.obj b) (h : a ⟶ b) :
      F.op.IsHomLift w h ↔ F.op.map h = w :=
    ⟨fun _ => (IsHomLift.eq_of_isHomLift F.op w h).symm, fun e => e ▸ inferInstance⟩
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  refine ⟨fun H => { toIsHomLift := (lift _ _).2 rfl, universal_property' := fun {a} g φ' _ => ?_ },
    fun H z g w hw => ?_⟩
  · obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := H φ'.unop g.unop (congrArg Quiver.Hom.unop
      (IsHomLift.eq_of_isHomLift F.op (g ≫ (F.map f).op) φ'))
    refine ⟨h.op, ⟨(lift _ _).2 (congrArg Quiver.Hom.op h₁), congrArg Quiver.Hom.op h₂⟩,
      fun χ hχ => congrArg Quiver.Hom.op (hu χ.unop
        ⟨congrArg Quiver.Hom.unop ((lift _ _).1 hχ.1), congrArg Quiver.Hom.unop hχ.2⟩)⟩
  · have : F.op.IsHomLift (w.op ≫ (F.map f).op) g.op :=
      (lift _ _).2 (congrArg Quiver.Hom.op hw.symm)
    obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := H.universal_property' w.op g.op
    exact ⟨h.unop, ⟨congrArg Quiver.Hom.unop ((lift _ _).1 h₁), congrArg Quiver.Hom.unop h₂⟩,
      fun χ hχ => congrArg Quiver.Hom.unop (hu χ.op
        ⟨(lift _ _).2 (congrArg Quiver.Hom.op hχ.1), congrArg Quiver.Hom.op hχ.2⟩)⟩

/-- The nerve of a functor is a coCartesian fibration exactly when the opposite functor is a
fibered category. -/
theorem isCoCartesianFibration_nerveMap_iff_isFibered :
    IsCoCartesianFibration (nerveMap F) ↔ F.op.IsFibered := by
  constructor
  · refine fun h => .of_exists_isStronglyCartesian fun a R f => ?_
    obtain ⟨e, he₁, he₂, he⟩ := h.2 (ComposableArrows.mk₀ a.unop) (ComposableArrows.mk₁ f.unop)
      (ComposableArrows.ext₀ rfl)
    obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain rfl : x = a.unop := congrArg (fun s : ComposableArrows C 0 => s.obj 0) he₁
    have key : ∀ {Y : D} (g : F.obj a.unop ⟶ Y),
        ComposableArrows.mk₁ (F.map φ) = ComposableArrows.mk₁ g →
          F.op.IsStronglyCartesian g.op φ.op := fun {Y} g hg => by
      obtain ⟨h₁, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1 hg
      subst h₂
      obtain rfl : F.map φ = g := by simpa using h₃
      exact (isCoCartesianEdge_nerveMap_iff_isStronglyCartesian F φ).1 he
    exact ⟨op y, φ.op, key f.unop ((nerveMap_app_mk₁ F φ).symm.trans he₂)⟩
  · refine fun h => ⟨innerFibration_nerveMap F, fun x f hxf => ?_⟩
    obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective f
    obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
    have hX : X = F.obj a := congrArg (fun s : ComposableArrows D 0 => s.obj 0) hxf
    subst hX
    obtain ⟨b, ψ, hψ⟩ := h.exists_isCartesian' (a := op a) φ.op
    obtain rfl : F.obj b.unop = Y := congrArg unop (IsHomLift.domain_eq F.op φ.op ψ)
    obtain rfl : F.map ψ.unop = φ := congrArg Quiver.Hom.unop
      (IsHomLift.eq_of_isHomLift F.op φ.op ψ).symm
    have : F.op.IsStronglyCartesian (F.map ψ.unop).op ψ := inferInstance
    exact ⟨ComposableArrows.mk₁ ψ.unop, ComposableArrows.ext₀ rfl, nerveMap_app_mk₁ F ψ.unop,
      (isCoCartesianEdge_nerveMap_iff_isStronglyCartesian F ψ.unop).2 this⟩

end Nerve

section Fibres

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Over a quasicategory, every edge of a coCartesian fibration with Kan complexes as fibres is
coCartesian: it differs from a coCartesian edge by an edge of a fibre. -/
theorem isCoCartesianEdge_of_kanComplex [Quasicategory S] (hp : IsCoCartesianFibration p)
    (h : ∀ s, KanComplex (fibre p s : SSet.{u})) (f : X _⦋1⦌) : IsCoCartesianEdge p f := by
  have := hp.1
  obtain ⟨e, he₁, heq, he⟩ := hp.2 (X.δ 1 f) (p.app _ f) (δ_naturality_apply p 1 f).symm
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex f he₁.symm (S.σ 1 (p.app _ f))
    ((δ_comp_σ_succ_apply 1 _).trans heq.symm) (δ_comp_σ_self_apply 1 _)
  have hu : p.app _ (X.δ 0 σ) = S.σ 0 (S.δ 0 (p.app _ f)) := by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
  let F := fibre p (S.δ 0 (p.app _ f))
  have := h (S.δ 0 (p.app _ f))
  let v : (F : SSet.{u}) _⦋1⦌ := ⟨X.δ 0 σ, mem_fibre_of_app_eq (SimplexCategory.σ 0) hu⟩
  obtain ⟨I⟩ := (isInvertibleEdge_of_kanComplex (Edge.mk' v)).nonempty_invStruct
  exact hσ₁ ▸ IsCoCartesianEdge.long_of_triangle hp.1 σ (hσ₂ ▸ he)
    (isCoCartesianEdge_of_invStruct p ⟨(I.map F.ι).ofEq rfl⟩)

/-- A map is a left fibration exactly when it is a coCartesian fibration whose fibres are Kan
complexes. -/
theorem leftFibrations_iff_isCoCartesianFibration :
    leftFibrations p ↔ IsCoCartesianFibration p ∧ ∀ s, KanComplex (fibre p s : SSet.{u}) := by
  constructor
  · refine fun h => ⟨⟨h.innerFibration, fun x f hf => ?_⟩, fun s => ?_⟩
    · have := h _ (leftHornInclusions.intro (n := 0) 0 (by decide))
      have sq : CommSq (SSet.const x : (Λ[1, 0] : SSet.{u}) ⟶ X) Λ[1, 0].ι p
          (SSet.yonedaEquiv.symm f) := ⟨by
        rw [const_comp, horn_one_zero_ι, const_comp, yonedaEquiv_symm_app_zero, hf]⟩
      refine ⟨SSet.yonedaEquiv sq.lift, ?_, ?_, fun n σ₀ τ h₀ _ => ?_⟩
      · rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left (op ⦋0⦌))
          hornZeroVertex).trans (const_app_zero x hornZeroVertex :)
      · rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
      · have := h _ (leftHornInclusions.intro (n := n + 1) 0 Fin.last_pos)
        have sq : CommSq σ₀ Λ[n + 2, 0].ι p τ := ⟨h₀⟩
        exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    · have hs : leftFibrations (stdSimplex.isTerminalObj₀.from (fibre p s : SSet.{u})) := by
        rintro _ _ _ ⟨i, hi⟩
        have := h _ (leftHornInclusions.intro i hi)
        refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
        have sq' : CommSq (u ≫ (fibre p s).ι) Λ[_, i].ι p (SSet.const s) := ⟨by
          rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]⟩
        exact ⟨Subcomplex.lift sq'.lift (range_le_fibre p s _ sq'.fac_right),
          (cancel_mono (fibre p s).ι).1
            (by rw [Category.assoc, Subcomplex.lift_ι, sq'.fac_left]),
          stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      have : KanComplex (Δ[0] : SSet.{u}) :=
        (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
          inferInstance
      exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).2
        hs.fibration_of_kanComplex
  · rintro ⟨hp, h⟩ _ _ _ ⟨i, hi⟩
    refine ⟨fun {u v} sq => ⟨?_⟩⟩
    have hp' := hp.of_isPullback (IsPullback.of_hasPullback p v)
    have := fun n => ChainColimit.quasicategory_stdSimplex.{u} n
    obtain ⟨σ, hσ₁, hσ₂⟩ := hp'.exists_horn_filler _ i hi.ne (pullback.lift u _ sq.w) (𝟙 _)
      (by rw [pullback.lift_snd, Category.comp_id])
      fun _ x _ _ => isCoCartesianEdge_of_kanComplex hp' (fun s => by
        obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback p v) (s := s) rfl
        have := h (v.app _ s)
        exact HigherCat.kanComplex_of_isIso e.hom) _
    exact ⟨σ ≫ pullback.fst p v, by rw [reassoc_of% hσ₁, pullback.lift_fst],
      by rw [Category.assoc, pullback.condition, reassoc_of% hσ₂]⟩

/-- A map is a right fibration exactly when its opposite is a coCartesian fibration whose fibres are
Kan complexes, that is, when it is a Cartesian fibration with such fibres. -/
theorem isRightFibration_iff_isCoCartesianFibration :
    IsRightFibration p ↔ IsCoCartesianFibration (opFunctor.map p) ∧
      ∀ s, KanComplex (fibre (opFunctor.map p) s : SSet.{u}) := by
  rw [← leftFibrations_iff_isCoCartesianFibration]
  constructor
  · rintro h _ _ _ ⟨i, hi⟩
    refine (opEquivalence.toAdjunction.hasLiftingProperty_iff _ p).1
      ((HasLiftingProperty.iff_of_arrow_iso_left (JoyalHorn.opHornArrowIso i) p).2
        ⟨fun {a b} sq => ?_⟩)
    obtain ⟨σ, h₁, h₂⟩ := h _ i.rev (by simpa [← Fin.rev_last] using Fin.rev_lt_rev.2 hi) a b sq.w
    exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩
  · intro h n i hi σ₀ τ w
    have := h _ ⟨i.rev, by simpa [← Fin.rev_zero] using Fin.rev_lt_rev.2 hi⟩
    have := (HasLiftingProperty.iff_of_arrow_iso_left (JoyalHorn.opHornArrowIso i.rev) p).1
      ((opEquivalence.toAdjunction.hasLiftingProperty_iff _ p).2 this)
    rw [Fin.rev_rev] at this
    have sq : CommSq σ₀ Λ[n + 1, i].ι p τ := ⟨w⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end Fibres

end Checks.CoCartesianFibration
