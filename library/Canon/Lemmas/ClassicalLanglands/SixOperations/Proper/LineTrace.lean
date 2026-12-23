import Canon.Lemmas.CategoryTheory.Triangulated.SplitTransformation
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SectionTriangle

/-!
# The trace from a section with a contractible complement

Let `s` be a section of `p : X ⟶ Y` with complement `U`, let `q : U ⟶ Y` be the projection, let
`q^*` be fully faithful and let `p^!` be a shift of `p^*`, as for a projective line over `Y`. The
unit then splits the triangle of the section at `p^! N`, so there is a natural trace
`p_* p^! N ⟶ N`. The map `p_* ⟶ p_!` it gives is invertible at the points.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.sectionTrace`
* `ClassicalLanglands.ProperComparison.Operations.isIso_traceComparison_app_push_point`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {X Y : SmoothVariety k}

namespace Operations

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  (hpull : ∀ {Z : SmoothVariety k} (M : H Z),
    (∀ x : point ⟶ Z, IsZero ((O.pull x).obj M)) → IsZero M)
  {p : X ⟶ Y} {n : ℤ} (e : shiftFunctor (H Y) n ⋙ O.star p ≅ O.pull p)

section Trace

variable {s : Y ⟶ X} {U : X.obj.left.Opens} (h : IsSectionComplement p s U)
  [(O.star (openInclusion X U ≫ p)).Full] [(O.star (openInclusion X U ≫ p)).Faithful]

/-- The counit of the section, after `p_*`, at `p^! N`. -/
def sectionPart : O.pull p ⋙ O.pull s ⋙ O.push s ⋙ O.push p ⟶ O.pull p ⋙ O.push p :=
  Functor.whiskerLeft (O.pull p) (Functor.whiskerRight (O.sectionAdj h).counit (O.push p))

/-- The unit of the complement, after `p_*`, at `p^! N`. -/
def complementPart (U : X.obj.left.Opens) :
    O.pull p ⋙ O.push p ⟶
      O.pull p ⋙ O.pull (openInclusion X U) ⋙ O.push (openInclusion X U) ⋙ O.push p :=
  Functor.whiskerLeft (O.pull p)
    (Functor.whiskerRight (O.openAdj (openInclusion X U)).unit (O.push p))

/-- The unit of `p^*`, read in `p_* p^!`. -/
def shiftedUnit : shiftFunctor (H Y) n ⟶ O.pull p ⋙ O.push p :=
  Functor.whiskerLeft (shiftFunctor (H Y) n) (O.starAdj p).unit ≫
    Functor.whiskerRight e.hom (O.push p)

/-- The unit is invertible on the complement. -/
instance isIso_shiftedUnit_comp (N : H Y) :
    IsIso ((O.shiftedUnit e).app N ≫ (O.complementPart U).app N) := by
  let adj := (O.starAdj p).comp (O.openAdj (openInclusion X U))
  let i : O.star p ⋙ O.pull (openInclusion X U) ≅ O.star (openInclusion X U ≫ p) :=
    (adj.ofNatIsoRight (O.pushComp (openInclusion X U) p).some).leftAdjointUniq (O.starAdj _)
  have : (O.star p ⋙ O.pull (openInclusion X U)).Full := Functor.Full.of_iso i.symm
  have : (O.star p ⋙ O.pull (openInclusion X U)).Faithful := Functor.Faithful.of_iso i.symm
  have h₀ : (O.shiftedUnit e).app N ≫ (O.complementPart U).app N =
      adj.unit.app (N⟦n⟧) ≫ (O.push (openInclusion X U) ⋙ O.push p).map
        ((O.pull (openInclusion X U)).map (e.hom.app N)) := by
    have hn := (O.openAdj (openInclusion X U)).unit.naturality (e.hom.app N)
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hn ⊢
    rw [shiftedUnit, complementPart, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Adjunction.comp_unit_app, Category.assoc, Category.assoc, ← Functor.map_comp, hn,
      ← Functor.map_comp]
  rw [h₀]
  infer_instance

omit [(O.star (openInclusion X U ≫ p)).Full] [(O.star (openInclusion X U ≫ p)).Faithful] in
include hpull in
theorem exists_split_triangle (N : H Y) : ∃ d,
    Triangle.mk ((O.sectionPart h).app N) ((O.complementPart U).app N) d ∈ distTriang (H Y) := by
  obtain ⟨d, hd⟩ := O.exists_section_triangle hpull h ((O.pull p).obj N)
  exact ⟨_, (O.push p).map_distinguished _ hd⟩

include hpull e in
theorem mono_sectionPart_app (N : H Y) : Mono ((O.sectionPart h).app N) :=
  NatTrans.mono_app_of_section _ (O.complementPart U) (O.shiftedUnit e)
    (O.exists_split_triangle hpull h) N

/-- `p_* s_* s^! p^!` is the identity. -/
def sectionPartIso (h : IsSectionComplement p s U) :
    O.pull p ⋙ O.pull s ⋙ O.push s ⋙ O.push p ≅ 𝟭 (H Y) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((O.nonempty_pullComp_eq s p h.comp).some ≪≫ (O.pull_id Y).some) _ ≪≫
      Functor.leftUnitor _ ≪≫ (O.nonempty_pushComp_eq s p h.comp).some ≪≫ (O.push_id Y).some

/-- The trace `p_* p^! N ⟶ N`. -/
def sectionTrace : O.pull p ⋙ O.push p ⟶ 𝟭 (H Y) :=
  NatTrans.splitRetraction (O.sectionPart h) (O.complementPart U) (O.shiftedUnit e)
      (O.exists_split_triangle hpull h) ≫ (O.sectionPartIso h).hom

/-- A map killed by the trace and on the complement is zero. -/
theorem eq_zero_of_comp_sectionTrace {Z N : H Y} (v : Z ⟶ (O.pull p ⋙ O.push p).obj N)
    (h₁ : v ≫ (O.sectionTrace hpull e h).app N = 0)
    (h₂ : v ≫ (O.complementPart U).app N = 0) : v = 0 := by
  refine NatTrans.eq_zero_of_comp_splitRetraction (O.sectionPart h) (O.complementPart U)
    (O.shiftedUnit e) (O.exists_split_triangle hpull h) v ?_ h₂
  rw [sectionTrace, NatTrans.comp_app, ← Category.assoc] at h₁
  exact (cancel_mono ((O.sectionPartIso h).hom.app N)).1 (h₁.trans zero_comp.symm)

/-- The comparison `p_* ⟶ p_!` given by the trace. -/
def traceComparison : O.push p ⟶ O.bang p where
  app M := (O.push p).map ((O.bangAdj p).unit.app M) ≫
    (O.sectionTrace hpull e h).app ((O.bang p).obj M)
  naturality M M' f := by
    have h₁ := (O.bangAdj p).unit.naturality f
    have h₂ := (O.sectionTrace hpull e h).naturality ((O.bang p).map f)
    dsimp at h₁ h₂
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp, Category.assoc, Category.assoc, h₂]

include hpull e h in
/-- A map from a point of the section to some `p^! W` vanishes if its direct image does. -/
theorem eq_zero_of_push_map_eq_zero (x : point ⟶ X) (hx : (x ≫ p) ≫ s = x) {A : H point}
    {W : H Y} (φ : (O.push x).obj A ⟶ (O.pull p).obj W) (hφ : (O.push p).map φ = 0) : φ = 0 := by
  let e₀ : (O.push x).obj A ≅ (O.push s).obj ((O.push (x ≫ p)).obj A) :=
    ((O.nonempty_pushComp_eq (x ≫ p) s hx).some.app A).symm
  let ψ := (O.sectionAdj h).homEquiv _ _ (e₀.inv ≫ φ)
  have hψ : e₀.inv ≫ φ = (O.push s).map ψ ≫ (O.sectionAdj h).counit.app _ :=
    ((Equiv.symm_apply_apply _ _).symm).trans ((O.sectionAdj h).homEquiv_counit _ _ _)
  have := O.mono_sectionPart_app hpull e h W
  have h₁ : (O.push s ⋙ O.push p).map ψ = 0 := by
    rw [← cancel_mono ((O.sectionPart h).app W), zero_comp]
    have := congrArg (O.push p).map hψ
    rw [Functor.map_comp, Functor.map_comp, hφ, comp_zero] at this
    exact this.symm
  have : (O.push s ⋙ O.push p).Faithful := Functor.Faithful.of_iso
    ((O.nonempty_pushComp_eq s p h.comp).some ≪≫ (O.push_id Y).some).symm
  have h₂ : ψ = 0 := (O.push s ⋙ O.push p).map_injective (h₁.trans (Functor.map_zero _ _ _).symm)
  rw [h₂, Functor.map_zero, zero_comp] at hψ
  exact (cancel_epi e₀.inv).1 (hψ.trans comp_zero.symm)

/-- `p_! x_*` is the direct image of the image point. -/
def bangPointIso (x : point ⟶ X) : O.push x ⋙ O.bang p ≅ O.push (x ≫ p) :=
  Functor.isoWhiskerRight (O.bangIsoPush_of_isClosedImmersion x).some.symm _ ≪≫
    (O.bangComp x p).some ≪≫ (O.bangIsoPush_of_isClosedImmersion (x ≫ p)).some

variable (hn : n ≠ 0)
  (hpt : ∀ m : ℤ, m ≠ 0 → ∀ g : O.unitObject ⟶ O.unitObject⟦m⟧, g = 0)

include hn hpt e in
/-- At a point there are no maps to the complement part. -/
theorem eq_zero_to_complementPart (x : point ⟶ X) (m : ℤ)
    (v : (O.push p).obj ((O.push x).obj (O.unitObject⟦m⟧)) ⟶
      (O.pull p ⋙ O.pull (openInclusion X U) ⋙ O.push (openInclusion X U) ⋙ O.push p).obj
        ((O.bang p).obj ((O.push x).obj (O.unitObject⟦m⟧)))) : v = 0 := by
  have : (O.push (x ≫ p)).Full := (O.pushFullyFaithful_of_isClosedImmersion (x ≫ p)).full
  let A := O.unitObject⟦m⟧
  let W := (O.bang p).obj ((O.push x).obj A)
  let e₁ := (O.pushComp x p).some.app A
  let e₂ : (O.pull p ⋙ O.pull (openInclusion X U) ⋙ O.push (openInclusion X U) ⋙ O.push p).obj W ≅
      (O.push (x ≫ p)).obj (A⟦n⟧) :=
    (asIso ((O.shiftedUnit e).app W ≫ (O.complementPart U).app W)).symm ≪≫
      (shiftFunctor (H Y) n).mapIso ((O.bangPointIso x).app A) ≪≫
        (((O.push (x ≫ p)).commShiftIso n).app A).symm
  obtain ⟨g, hg⟩ := (O.push (x ≫ p)).map_surjective (e₁.inv ≫ v ≫ e₂.hom)
  let i := shiftComm O.unitObject m n
  obtain ⟨g₀, hg₀⟩ := (shiftFunctor (H point) m).map_surjective (g ≫ i.hom)
  have : g = 0 := by
    rw [← cancel_mono i.hom, zero_comp, ← hg₀, hpt n hn g₀, Functor.map_zero]
  rw [this, Functor.map_zero] at hg
  exact (cancel_mono e₂.hom).1 ((cancel_epi e₁.inv).1 (hg.symm.trans (by simp)))

include hn hpt in
/-- The comparison given by the trace is invertible at the points lying on some section with
contractible complement. -/
theorem isIso_traceComparison_app_push_point (x : point ⟶ X)
    (hx : ∃ (s' : Y ⟶ X) (U' : X.obj.left.Opens), IsSectionComplement p s' U' ∧
      (O.star (openInclusion X U' ≫ p)).Full ∧ (O.star (openInclusion X U' ≫ p)).Faithful ∧
        (x ≫ p) ≫ s' = x) (N : H point) :
    IsIso ((O.traceComparison hpull e h).app ((O.push x).obj N)) := by
  refine O.isIso_app_push_point _ x (fun m => ?_) N
  let A := O.unitObject⟦m⟧
  let M := (O.push x).obj A
  have hfy := O.pushFullyFaithful_of_isClosedImmersion (x ≫ p)
  have := hfy.full
  have := hfy.faithful
  let e₁ : (O.push p).obj M ≅ (O.push (x ≫ p)).obj A := (O.pushComp x p).some.app A
  let e₂ : (O.bang p).obj M ≅ (O.push (x ≫ p)).obj A := (O.bangPointIso x).app A
  by_cases hA : IsZero A
  · have hM : IsZero M := (O.push x).map_isZero hA
    exact ⟨0, ((O.push p).map_isZero hM).eq_of_src _ _, ((O.bang p).map_isZero hM).eq_of_src _ _⟩
  have hne : (O.traceComparison hpull e h).app M ≠ 0 := fun h₀ => by
    obtain ⟨s', U', h', hfull, hfaith, hx'⟩ := hx
    have hv := O.eq_zero_of_comp_sectionTrace hpull e h _ h₀
      (O.eq_zero_to_complementPart e hn hpt x m _)
    have hu := O.eq_zero_of_push_map_eq_zero hpull e h' x hx' _ hv
    have h₁ := (O.bangAdj p).left_triangle_components M
    rw [hu, Functor.map_zero, zero_comp] at h₁
    exact hA ((IsZero.iff_id_eq_zero A).2 ((O.push (x ≫ p)).map_injective (by
      rw [Functor.map_zero, CategoryTheory.Functor.map_id]
      exact ((IsZero.iff_id_eq_zero _).1 (((IsZero.iff_id_eq_zero _).2 h₁.symm).of_iso e₂.symm)))))
  obtain ⟨g, hg⟩ := (O.push (x ≫ p)).map_surjective
    (e₁.inv ≫ (O.traceComparison hpull e h).app M ≫ e₂.hom)
  have hg₀ : g ≠ 0 := fun hg₀ => hne (by
    rw [hg₀, Functor.map_zero] at hg
    exact (cancel_mono e₂.hom).1 ((cancel_epi e₁.inv).1 (hg.symm.trans (by simp))))
  have := O.isIso_of_ne_zero m g hg₀
  have : IsIso (e₁.inv ≫ (O.traceComparison hpull e h).app M ≫ e₂.hom) := hg ▸ inferInstance
  have := IsIso.of_isIso_comp_left e₁.inv ((O.traceComparison hpull e h).app M ≫ e₂.hom)
  exact IsIso.of_isIso_comp_right ((O.traceComparison hpull e h).app M) e₂.hom

end Trace

end Operations

end ClassicalLanglands.ProperComparison
