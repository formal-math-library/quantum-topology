import Canon.HigherCat.Adjoints.Proofs.FixedEnds
import Canon.HigherCat.DualizableObject

/-!
# Chains of adjoints with fixed ends

`HigherCat.IsTwoDualizableObject.HasAdjointChain` reads adjunctions in the homotopy categories of
the levels, whose arrows may move the ends of a 1-morphism along invertible 1-morphisms. In the
pinned space every vertex carries a mark, an object of `Y`, with a path to it, and arrows keep the
marks. The same 1-morphisms lie in chains of adjoints with and without fixed ends.

## Main result

* `HigherCat.IsTwoDualizableObject.hasAdjointChain_pinned_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace HigherCat.IsTwoDualizableObject

open AdmitsAdjoints

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- A 1-morphism lies in a chain of adjoints when it has a property such that every 1-morphism with
this property has a left and a right adjoint with it. -/
theorem hasAdjointChain_of_forall_mem {P : levelPoint Y 1 → Prop}
    (hP : ∀ f, P f → (∃ l, P l ∧ IsAdjointPair Y l f) ∧ ∃ r, P r ∧ IsAdjointPair Y f r)
    {f : levelPoint Y 1} (hf : P f) : HasAdjointChain Y f := by
  choose L hL hL' using fun f : {f // P f} => (hP f.1 f.2).1
  choose R hR hR' using fun f : {f // P f} => (hP f.1 f.2).2
  let L' : {f // P f} → {f // P f} := fun f => ⟨L f, hL f⟩
  let R' : {f // P f} → {f // P f} := fun f => ⟨R f, hR f⟩
  have named : ∀ {l r : levelPoint Y 1}, IsAdjointPair Y l r →
      ∃ η ε, IsAdjointPairOf Y l r η ε :=
    fun ⟨ω, ⟨T, T', η, ε, h⟩, h'⟩ => ⟨η, ε, ω, ⟨T, T', h⟩, h'⟩
  refine ⟨fun n => match n with
    | Int.ofNat k => (R'^[k] ⟨f, hf⟩).1
    | Int.negSucc k => (L'^[k + 1] ⟨f, hf⟩).1, rfl, fun n => named ?_⟩
  match n with
  | Int.ofNat k =>
    change IsAdjointPair Y (R'^[k] ⟨f, hf⟩).1 (R'^[k + 1] ⟨f, hf⟩).1
    rw [Function.iterate_succ_apply']
    exact hR' _
  | Int.negSucc 0 => exact hL' ⟨f, hf⟩
  | Int.negSucc (k + 1) =>
    change IsAdjointPair Y (L'^[k + 1 + 1] ⟨f, hf⟩).1 (L'^[k + 1] ⟨f, hf⟩).1
    rw [Function.iterate_succ_apply' (n := k + 1)]
    exact hL' _

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))

include hrows hcols hc₁ hc₂

/-- **Fixed ends change nothing.** A pinned 1-morphism lies in a chain of adjoints with fixed ends
exactly when the 1-morphism under it lies in a chain of adjoints. -/
theorem hasAdjointChain_pinned_iff (c : levelPoint (HigherCat.Bridge.pinned Y) 1) :
    HasAdjointChain (HigherCat.Bridge.pinned Y) c ↔
      HasAdjointChain Y (mapPoint (pinnedι Y) c) := by
  have unnamed : ∀ {Z : SimplicialObject (SimplicialObject SSet.{u})} {l r : levelPoint Z 1} {η ε},
      IsAdjointPairOf Z l r η ε → IsAdjointPair Z l r :=
    fun ⟨ω, ⟨T, T', h⟩, h'⟩ => ⟨ω, ⟨T, T', _, _, h⟩, h'⟩
  constructor
  · rintro ⟨g, rfl, hg⟩
    refine ⟨fun n => mapPoint (pinnedι Y) (g n), rfl, fun n => ?_⟩
    obtain ⟨η, ε, h⟩ := hg n
    obtain ⟨ω, ⟨T, T', η, ε, h⟩, h'⟩ := CobordismLow.DualLink.isAdjointPair_map (pinnedι Y) (unnamed h)
    exact ⟨η, ε, ω, ⟨T, T', h⟩, h'⟩
  · rintro ⟨g, hg₀, hg⟩
    refine hasAdjointChain_of_forall_mem (P := fun c => ∃ n : ℤ,
      SSet.π₀.mk (mapPoint (pinnedι Y) c) = SSet.π₀.mk (g n)) ?_ ⟨0, by rw [hg₀]⟩
    rintro c ⟨n, hn⟩
    let c' : (⟨markOf _ (startOf c)⟩ : MarkedBicat (isMarked_pinned hrows hcols)) ⟶
        ⟨markOf _ (endOf c)⟩ := ⟨c, rfl, rfl⟩
    constructor
    · obtain ⟨η, ε, h⟩ := hg (n - 1)
      rw [sub_add_cancel] at h
      obtain ⟨z, hz, ⟨e₁, he₁, hs₁, ht₁⟩, e₂, he₂, hs₂, ht₂⟩ := unnamed h
      have k₁ := (congrArg SSet.π₀.mk hs₁).symm.trans ((π₀_eq_of_isIso_arrow hc₁ e₁ he₁).trans
        (congrArg SSet.π₀.mk ht₁))
      have k₂ := (congrArg SSet.π₀.mk hs₂).symm.trans ((π₀_eq_of_isIso_arrow hc₁ e₂ he₂).trans
        (congrArg SSet.π₀.mk ht₂))
      obtain ⟨f, f', hf', hf, ⟨adj⟩⟩ := exists_adjunction_of_edge hrows hcols hc₂ c' hz
        (k₂.symm.trans hn.symm)
      obtain ⟨-, -, hi⟩ := CobordismGeneral.Algebras.exists_iso_of_π₀_eq f' c' hf'
      obtain ⟨i⟩ := hi c' rfl
      exact ⟨MarkedArr.edge f, ⟨n - 1, hf.trans k₁.symm⟩,
        isAdjointPair_pinned hrows hcols (adj.ofIsoRight i)⟩
    · obtain ⟨η, ε, h⟩ := hg n
      obtain ⟨z, hz, ⟨e₁, he₁, hs₁, ht₁⟩, e₂, he₂, hs₂, ht₂⟩ := unnamed h
      have k₁ := (congrArg SSet.π₀.mk hs₁).symm.trans ((π₀_eq_of_isIso_arrow hc₁ e₁ he₁).trans
        (congrArg SSet.π₀.mk ht₁))
      have k₂ := (congrArg SSet.π₀.mk hs₂).symm.trans ((π₀_eq_of_isIso_arrow hc₁ e₂ he₂).trans
        (congrArg SSet.π₀.mk ht₂))
      obtain ⟨ω, α, β, _, _, η, ε, hω, hω', hd⟩ :=
        CobordismGeneral.Algebras.exists_pinned_adjunction_left hrows hcols hc₂ hz c (hn.trans k₁)
      obtain ⟨f, hf, ⟨adj⟩⟩ := CobordismGeneral.Algebras.exists_adjunction_left c' hω hd
      exact ⟨MarkedArr.edge f, ⟨n + 1, by rw [hf]; exact hω'.trans k₂.symm⟩,
        isAdjointPair_pinned hrows hcols adj⟩

end HigherCat.IsTwoDualizableObject
