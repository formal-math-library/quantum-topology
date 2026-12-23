/-
Tests for good infinity-categories with several compatible tensor products.
-/
import Canon.InfinityCat.GoodDeltaMonoidal
import Canon.InfinityCat.DeltaRestriction.Sanity
import Canon.InfinityCat.GoodMonoidal.Sanity
import Canon.Lemmas.FoundationalLemmas.GoodDelta.AxesNotEnough
import Canon.Lemmas.FoundationalLemmas.GoodDelta.OneAxisSuffices
import Canon.Lemmas.FoundationalLemmas.GoodDelta.PushoutsNotAsked
import Canon.Lemmas.InfinityCat.AxisCut
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Mathlib.SetTheory.Ordinal.Family

/-!
# Tests of good `E_n`-monoidal infinity-categories

For one tensor product we get back the good monoidal infinity-categories, and for none the
infinity-categories with an object and colimits of the small sifted shapes; so the empty one is
not good. A good `E_n`-monoidal
infinity-category has these colimits for every `n`, and the tensor product of each axis
preserves them. Keeping any of the tensor products, also none, gives a good one again.  For
`n > 0` it is enough that one chosen axis is good, so the kept tensor product does not matter.

A frame with the meet as each of `n` tensor products is good. The filters on the natural numbers
with the meet have all colimits and are good for `n = 0` only. The natural numbers with the
maximum are good for no `n`, also none: the sequence of all of them has no colimit. The natural
numbers as a discrete infinity-category are good for `n = 0` although there is no colimit of
the empty diagram: only sifted shapes are asked. The ordinals of the small universe with the
maximum are good for `n = 0` although the chain of all of them has no colimit: only small shapes
are asked. The types with an involution without fixed point, with disjoint union as tensor
products, have an object and the colimits of all small filtered categories and are good for no
`n`, zero included: sifted shapes cannot be replaced by filtered ones. A meet semilattice without
some pushout is good for `n = 0`: sifted shapes cannot be replaced by connected ones. A
coCartesian fibration over `N((Δ²)ᵒᵖ)` with two good axes is not good, as it is not monoidal.
-/

namespace InfinityCat

namespace GoodDeltaMonoidalSanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

open DeltaMonoidalSanity MonoidalTensorSanity MonoidNerve GoodMonoidalSanity

/-! ### The cases of one and of no tensor product -/

section General

variable {n : ℕ} {V : SSet.{u + 1}}

/-- A good `E_n`-monoidal infinity-category has the colimits of every small sifted shape. -/
theorem hasColimitsOfShape_of_isGoodDeltaMonoidal {p : V ⟶ NDelta.{u + 1} n}
    (h : IsGoodDeltaMonoidal n p) (K : SSet.{u + 1}) (hK : ∀ m, Small.{u} (K.obj m))
    (hs : IsSifted K) : HasColimitsOfShape K (deltaUnderlying n p : SSet.{u + 1}) := by
  rcases n with - | n
  · exact (h.2.2 rfl).2 K hK hs
  · let σ : Fin 1 ↪ Fin (n + 1) := DeltaRestrictionSanity.axis 0
    have hq := DeltaRestrictionSanity.isDeltaRestriction_pullback_snd σ p
    obtain ⟨_, e, -⟩ :=
      DeltaRestrictionSanity.exists_deltaUnderlying_iso_of_isDeltaRestriction hq
    exact (((h.2.1 σ _ _ hq).2 K hK hs).1).of_iso e

/-- Without tensor products good means: there is an object, which can serve as unit, and the
colimits of the small sifted shapes exist. -/
theorem isGoodDeltaMonoidal_zero_iff {p : V ⟶ NDelta.{u + 1} 0} :
    IsGoodDeltaMonoidal 0 p ↔ IsDeltaMonoidal 0 p ∧
      Nonempty ((deltaUnderlying 0 p : SSet.{u + 1}) _⦋0⦌) ∧
      ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (deltaUnderlying 0 p : SSet.{u + 1}) :=
  ⟨fun h => ⟨h.1, h.2.2 rfl⟩, fun h => ⟨h.1, fun σ => (σ 0).elim0, fun _ => h.2⟩⟩

/-- With one tensor product we get back the good monoidal infinity-categories. -/
theorem isGoodDeltaMonoidal_one_iff {p : V ⟶ NDelta.{u + 1} 1} :
    IsGoodDeltaMonoidal 1 p ↔ IsGoodMonoidal p := by
  refine ⟨fun h => h.2.1 (Function.Embedding.refl (Fin 1)) V p
    ((DeltaRestrictionSanity.isDeltaRestriction_refl_iff p p).2
      ⟨Iso.refl V, Category.id_comp p⟩), fun h => ⟨h.1, fun σ W q hq => ?_,
        fun h0 => absurd h0 Nat.one_ne_zero⟩⟩
  obtain rfl : σ = Function.Embedding.refl (Fin 1) :=
    Function.Embedding.ext fun i => Subsingleton.elim _ _
  obtain ⟨e, he⟩ := (DeltaRestrictionSanity.isDeltaRestriction_refl_iff p q).1 hq
  exact h.of_iso_over e.symm (by rw [Iso.symm_hom, ← he, e.inv_hom_id_assoc])

/-- Keeping some of the tensor products, or none, of a good `E_n`-monoidal infinity-category
gives a good one: for none the unit of one axis is the object. -/
theorem isGoodDeltaMonoidal_of_isDeltaRestriction {m : ℕ} {p : V ⟶ NDelta.{u + 1} n}
    (hp : IsGoodDeltaMonoidal n p) {σ : Fin m ↪ Fin n} {W : SSet.{u + 1}}
    {q : W ⟶ NDelta.{u + 1} m} (h : IsDeltaRestriction σ p q) : IsGoodDeltaMonoidal m q := by
  obtain ⟨_, e, -⟩ := DeltaRestrictionSanity.exists_deltaUnderlying_iso_of_isDeltaRestriction h
  refine ⟨DeltaRestrictionSanity.isDeltaMonoidal_of_isDeltaRestriction hp.1 h,
    fun τ U r hr => hp.2.1 (τ.trans σ) U r (DeltaRestrictionSanity.isDeltaRestriction_trans h hr),
    fun _ => ⟨?_, fun K hK hs =>
      (hasColimitsOfShape_of_isGoodDeltaMonoidal hp K hK hs).of_iso e.symm⟩⟩
  obtain ⟨x⟩ : Nonempty ((deltaUnderlying n p : SSet.{u + 1}) _⦋0⦌) := by
    rcases n with - | n
    · exact (hp.2.2 rfl).1
    · have hq := DeltaRestrictionSanity.isDeltaRestriction_pullback_snd
        (DeltaRestrictionSanity.axis (0 : Fin (n + 1))) p
      obtain ⟨_, e', -⟩ :=
        DeltaRestrictionSanity.exists_deltaUnderlying_iso_of_isDeltaRestriction hq
      have := (hp.2.1 _ _ _ hq).1
      obtain ⟨x, -⟩ := MonoidalTensorSanity.exists_isMonoidalUnit
        (pullback.snd p (NDelta.axes.{u + 1} (DeltaRestrictionSanity.axis (0 : Fin (n + 1)))))
      exact ⟨e'.hom.app _ x⟩
  exact ⟨e.inv.app _ x⟩

/-- The source keeps one tensor product: for `n > 0` goodness is goodness of the monoidal
infinity-category of one chosen axis, whichever it is. -/
theorem isGoodDeltaMonoidal_iff_one_axis (hn : 0 < n) {p : V ⟶ NDelta.{u + 1} n}
    {σ : Fin 1 ↪ Fin n} {W : SSet.{u + 1}} {q : W ⟶ NDelta.{u + 1} 1}
    (h : IsDeltaRestriction σ p q) :
    IsGoodDeltaMonoidal n p ↔ IsDeltaMonoidal n p ∧ IsGoodMonoidal q :=
  FoundationalLemmas.GoodDelta.isGoodDeltaMonoidal_iff_one_axis hn h

end General

/-! ### Frames, filters, natural numbers -/

section Examples

variable {n : ℕ} {V : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} n}

/-- The nerve of a complete lattice has all colimits, also as the underlying infinity-category
of the meet as `n` tensor products. -/
theorem hasColimitsOfShape_meetFam {L : Type (u + 1)} [CompleteLattice L]
    (h : IsDeltaOfSymmetric (MeetFam.proj L) p) (K : SSet.{u + 1}) :
    HasColimitsOfShape K (deltaUnderlying n p : SSet.{u + 1}) := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨t₁, sq₁⟩ :=
    DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd (MeetFam.proj L) 1
  obtain ⟨e₁, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq₁
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  exact ((MeetFam.hasColimitsOfShape_deltaUnderlying sq₁ (NDelta.cut_corolla 1) K).of_iso
    e₁).of_iso e.symm

/-- An infinity-category that has a colimit of the empty diagram has an object. -/
theorem nonempty_of_hasColimitsOfShape_initial {C : SSet.{u + 1}}
    (h : HasColimitsOfShape (⊥_ SSet.{u + 1}) C) : Nonempty (C _⦋0⦌) :=
  let ⟨_, x, _⟩ := h (initial.to C)
  ⟨x⟩

/-- A frame with the meet as each of `n` tensor products is good, for every `n`. -/
theorem isGoodDeltaMonoidal_of_isDeltaOfSymmetric_meetFam {L : Type (u + 1)} [Order.Frame L]
    (h : IsDeltaOfSymmetric (MeetFam.proj L) p) : IsGoodDeltaMonoidal n p := by
  have hp : IsDeltaMonoidal n p := by
    obtain ⟨t, sq⟩ := h
    exact isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj L)
  refine ⟨hp, fun σ W q hq => ?_, fun _ => ⟨nonempty_of_hasColimitsOfShape_initial
    (hasColimitsOfShape_meetFam h _), fun K _ _ => hasColimitsOfShape_meetFam h K⟩⟩
  obtain ⟨t, sq⟩ := exists_isPullback_axes_cut h hq
  obtain ⟨m, i₀, i₁, hg⟩ := NDelta.exists_cutsTwo_axes_cut σ
  exact MeetFam.isGoodMonoidal_of_isPullback sq hg
    (DeltaRestrictionSanity.isDeltaMonoidal_of_isDeltaRestriction hp hq)

/-- Some good `E_2`-monoidal infinity-category is not a point: the two truth values with
the conjunction. -/
theorem exists_isGoodDeltaMonoidal_two :
    ∃ (W : SSet.{u + 1}) (q : W ⟶ NDelta.{u + 1} 2), IsGoodDeltaMonoidal 2 q ∧
      IsDeltaOfSymmetric (MeetFam.proj (Set PUnit.{u + 2})) q :=
  ⟨_, _, isGoodDeltaMonoidal_of_isDeltaOfSymmetric_meetFam
    (DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd _ 2),
    DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd _ 2⟩

/-- The filters on the natural numbers with the meet as each of `n > 0` tensor products have all
colimits and are not good: the tensor products do not preserve a sifted colimit. -/
theorem not_isGoodDeltaMonoidal_meetFam_filter (hn : 0 < n)
    (h : IsDeltaOfSymmetric (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) p) :
    (∀ K : SSet.{u + 1}, HasColimitsOfShape K (deltaUnderlying n p : SSet.{u + 1})) ∧
      ¬ IsGoodDeltaMonoidal n p := by
  refine ⟨hasColimitsOfShape_meetFam h, fun hg => ?_⟩
  let σ : Fin 1 ↪ Fin n := DeltaRestrictionSanity.axis ⟨0, hn⟩
  have hq := DeltaRestrictionSanity.isDeltaRestriction_pullback_snd σ p
  obtain ⟨t, sq⟩ := exists_isPullback_axes_cut h hq
  obtain ⟨m, i₀, i₁, hcut⟩ := NDelta.exists_cutsTwo_axes_cut σ
  exact MeetFam.not_isGoodMonoidal_of_isPullback_filter sq hcut
    (DeltaRestrictionSanity.isDeltaMonoidal_of_isDeltaRestriction hg.1 hq) (hg.2.1 σ _ _ hq)

/-- The same filters without tensor product are good. -/
theorem isGoodDeltaMonoidal_zero_meetFam_filter {W : SSet.{u + 1}} {q : W ⟶ NDelta.{u + 1} 0}
    (h : IsDeltaOfSymmetric (MeetFam.proj (Filter (ULift.{u + 1} ℕ))) q) :
    IsGoodDeltaMonoidal 0 q := by
  refine isGoodDeltaMonoidal_zero_iff.2 ⟨?_, nonempty_of_hasColimitsOfShape_initial
    (hasColimitsOfShape_meetFam h _), fun K _ _ => hasColimitsOfShape_meetFam h K⟩
  obtain ⟨t, sq⟩ := h
  exact isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj _)

/-- The natural numbers with the maximum are good for no number of tensor products, zero
included: the sequence of all natural numbers has no colimit. -/
theorem not_isGoodDeltaMonoidal_joinFam_nat
    (h : IsDeltaOfSymmetric (JoinFam.proj (ULift.{u + 1} ℕ)) p) :
    IsDeltaMonoidal n p ∧ ¬ IsGoodDeltaMonoidal n p := by
  obtain ⟨t, sq⟩ := h
  refine ⟨isDeltaMonoidal_of_isPullback_cut sq (JoinFam.isSymmetricMonoidal_proj _),
    fun hg => ?_⟩
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  refine JoinFam.not_hasColimitsOfShape_nerve (L := ULift.{u + 1} ℕ)
    (fun y => ⟨⟨y.down + 1⟩, fun hle =>
      absurd (show y.down + 1 ≤ y.down from hle) (by omega)⟩) ?_
  exact (hasColimitsOfShape_of_isGoodDeltaMonoidal hg _ small_nerve_nat_obj
    (isSifted_nerve_of_semilatticeSup _)).of_iso e

/-- Some infinity-category, with no tensor product to consider, is not good. -/
theorem exists_not_isGoodDeltaMonoidal_zero :
    ∃ (W : SSet.{u + 1}) (q : W ⟶ NDelta.{u + 1} 0),
      IsDeltaMonoidal 0 q ∧ ¬ IsGoodDeltaMonoidal 0 q :=
  ⟨_, _, not_isGoodDeltaMonoidal_joinFam_nat
    (DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd _ 0)⟩

/-- The discrete infinity-category of the natural numbers is good for `n = 0` and has no
colimit of the empty diagram. -/
theorem isGoodDeltaMonoidal_zero_discrete_nat {W : SSet.{u + 1}} {q : W ⟶ NDelta.{u + 1} 0}
    {σ : Fin 0 ↪ Fin 1} (h : IsDeltaRestriction σ (proj (ULift.{u + 1} ℕ)) q) :
    IsGoodDeltaMonoidal 0 q ∧
      ¬ HasColimitsOfShape ((SimplicialObject.const (Type (u + 1))).obj PEmpty)
        (deltaUnderlying 0 q : SSet.{u + 1}) := by
  have hg := isGoodMonoidal_proj (ULift.{u + 1} ℕ)
  obtain ⟨_, e, -⟩ := DeltaRestrictionSanity.exists_deltaUnderlying_iso_of_isDeltaRestriction h
  exact ⟨isGoodDeltaMonoidal_zero_iff.2
      ⟨DeltaRestrictionSanity.isDeltaMonoidal_of_isDeltaRestriction hg.1 h,
        ⟨e.inv.app _ ((fibreElementsEquiv (barFunctor (ULift.{u + 1} ℕ))
          (op (DeltaN.corolla 1)) (op ⦋0⦌)).symm fun _ => 1)⟩,
        fun K hK hs => ((hg.2 K hK hs).1).of_iso e.symm⟩,
    fun hc => not_hasColimitsOfShape_empty_proj (hc.of_iso e)⟩

/-- The ordinals of the small universe with the maximum are good for `n = 0`, since a small set
of them has a supremum, and some sifted shape that is not small, the chain of all of them, has
no colimit. -/
theorem isGoodDeltaMonoidal_zero_joinFam_ordinal {W : SSet.{u + 1}} {q : W ⟶ NDelta.{u + 1} 0}
    (h : IsDeltaOfSymmetric (JoinFam.proj Ordinal.{u}) q) :
    IsGoodDeltaMonoidal 0 q ∧
      ∃ K : SSet.{u + 1}, IsSifted K ∧
        ¬ HasColimitsOfShape K (deltaUnderlying 0 q : SSet.{u + 1}) := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  let e' := e ≪≫ (JoinFam.fibreIso 1).symm ≪≫ JoinFam.fibreOneIso
  refine ⟨isGoodDeltaMonoidal_zero_iff.2
    ⟨isDeltaMonoidal_of_isPullback_cut sq (JoinFam.isSymmetricMonoidal_proj _),
      ⟨e'.inv.app _ (nerveEquiv.symm 0)⟩, fun K hK _ => ?_⟩,
    nerve Ordinal.{u}, isSifted_nerve_of_semilatticeSup _, fun hc => ?_⟩
  · exact HasColimitsOfShape.of_iso e'.symm ((InfinityCat.hasColimitsOfShape_nerve_iff K).2
      fun p => haveI := hK (op ⦋0⦌); ⟨_, isLUB_csSup' Ordinal.bddAbove_of_small⟩)
  · exact JoinFam.not_hasColimitsOfShape_nerve
      (fun y => ⟨Order.succ y, (Order.lt_succ y).not_ge⟩) (hc.of_iso e)

/-- The empty infinity-category is a `Δ⁰`-monoidal infinity-category and is not good, as it has
no object to be the unit. -/
theorem not_isGoodDeltaMonoidal_zero_empty :
    let F := (Functor.const (DeltaN.{u + 1} 0)ᵒᵖ).obj PEmpty.{u + 2}
    IsDeltaMonoidal 0 (C := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) ∧
      ¬ IsGoodDeltaMonoidal 0 (V := nerve F.Elements) (nerveMap (CategoryOfElements.π F)) := by
  intro F
  refine ⟨(DeltaMonoidalSanity.isDeltaMonoidal_nerveMap_π_iff 0 F).2 fun I =>
    ⟨fun a => PEmpty.elim a, fun b => PEmpty.elim (b fun k => k.elim0)⟩, fun h => ?_⟩
  obtain ⟨x⟩ := (h.2.2 rfl).1
  exact PEmpty.elim (nerveEquiv x.1).2

/-- The small types with the cartesian product as each of `n` tensor products are good, for every
`n`, with an underlying infinity-category that is no partial order. -/
theorem isGoodDeltaMonoidal_types {W : SSet.{1}} {q : W ⟶ NDelta.{1} n}
    (h : IsDeltaOfSymmetric TypeProd.proj q) : IsGoodDeltaMonoidal.{0} n q :=
  FoundationalLemmas.GoodTypes.isGoodDeltaMonoidal_of_isDeltaOfSymmetric_typeProd h

/-- The types with an involution without fixed point, with disjoint union as each of `n` tensor
products, have an object and the colimits of all small filtered categories and are not good, for
`n = 0` too: colimits of filtered categories do not give those of the sifted shapes. -/
theorem not_isGoodDeltaMonoidal_invol {W : SSet.{1}} {q : W ⟶ NDelta.{1} n}
    (h : IsDeltaOfSymmetric FoundationalLemmas.GoodTypes.InvolFam.proj q) :
    IsDeltaMonoidal n q ∧ Nonempty ((deltaUnderlying n q : SSet.{1}) _⦋0⦌) ∧
      (∀ (J : Type 1) [Category.{0} J] [Small.{0} J] [IsFiltered J],
        HasColimitsOfShape (nerve J) (deltaUnderlying n q : SSet.{1})) ∧
      ¬ IsGoodDeltaMonoidal.{0} n q :=
  FoundationalLemmas.GoodTypes.filtered_and_not_isGoodDeltaMonoidal_of_isDeltaOfSymmetric_invol h

/-- Some coCartesian fibration over `N((Δ²)ᵒᵖ)` has good axes and is not good: the `E_2`-monoidal
structure is asked beside the axes. -/
theorem exists_axes_good_not_isGoodDeltaMonoidal :
    ∃ (W : SSet.{u + 1}) (q : W ⟶ NDelta.{u + 1} 2), IsCoCartesianFibration q ∧
      (∀ (σ : Fin 1 ↪ Fin 2) (U : SSet.{u + 1}) (r : U ⟶ NDelta.{u + 1} 1),
        IsDeltaRestriction σ q r → IsGoodMonoidal r) ∧ ¬ IsGoodDeltaMonoidal 2 q := by
  obtain ⟨h₁, h₂, h₃⟩ := FoundationalLemmas.GoodDelta.axes_good_and_not_isDeltaMonoidal_corner.{u}
  exact ⟨_, _, h₁, h₂, fun hg => h₃ hg.1⟩

/-- A meet semilattice without some pushout is good for `n = 0`: only sifted shapes are asked,
not all connected ones. -/
theorem exists_isGoodDeltaMonoidal_zero_not_connected :
    ∃ (W : SSet.{u + 1}) (q : W ⟶ NDelta.{u + 1} 0), IsGoodDeltaMonoidal 0 q ∧
      ∃ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) ∧ K.IsConnected ∧
        ¬ HasColimitsOfShape K (deltaUnderlying 0 q : SSet.{u + 1}) :=
  ⟨_, _, FoundationalLemmas.GoodDelta.good_and_no_pushout_fork
    (DeltaOfSymmetricSanity.isDeltaOfSymmetric_pullback_snd _ 0)⟩

end Examples

end GoodDeltaMonoidalSanity

end InfinityCat
