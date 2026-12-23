import Canon.InfinityCat.TStructure
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Suspensions
import Canon.Lemmas.FurtherTheory.TStructure.Limits
import Canon.Lemmas.FurtherTheory.TStructure.Suspension
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.DerivedCategory.SingleVertices
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.RightComplete.TruncationEdge
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.FurtherNotions.StableExample.DerivedExact
import Canon.Lemmas.FurtherNotions.StableExample.ExactTruncation
import Canon.Lemmas.FurtherNotions.StableExample.FilteredColimits
import Canon.Lemmas.Quasicategory.InitialVertex
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts
import Canon.Lemmas.SatakeTheory.DerivedFoundations.SpectrumShifts
import Canon.Models.ChaoticNerve.Cocones
import Mathlib.Order.Nat
import Canon.Lemmas.InfinityCat.DerivedCategory.SingleMaps
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Tests: t-structures on stable infinity-categories
-/

noncomputable section

namespace InfinityCat.TStructureSanity

open CategoryTheory MonoidalCategory SSet Simplicial Opposite Limits NerveSquare NerveCofiberAb
  FurtherTheory SatakeTheory.DerivedFoundations

universe w w' v u

/-! ### Shifts -/

variable {C : SSet.{u}} {x y z : C _⦋0⦌}

/-- The zeroth shift is equivalence. -/
theorem isShift_zero_iff : IsShift C 0 x y ↔ Nonempty (hoObj x ≅ hoObj y) :=
  Iff.rfl

/-- A suspension is a first shift. -/
theorem isShift_one_of_isSuspension (h : IsSuspension C x y) : IsShift C 1 x y :=
  ⟨y, h, ⟨Iso.refl _⟩⟩

/-- Shifting by `-1` undoes shifting by `1`. -/
theorem isShift_neg_one_iff : IsShift C (-1) x y ↔ IsShift C 1 y x :=
  Iff.rfl

/-- A suspension of a suspension is a second shift. -/
theorem isShift_two_of_isSuspension (h : IsSuspension C x y) (h' : IsSuspension C y z) :
    IsShift C 2 x z :=
  ⟨y, h, z, h', ⟨Iso.refl _⟩⟩

/-- The parts of degree at least `n` and at most `n` are made in the same way, by shifting: they
differ in the half of the t-structure from which they start. -/
theorem connectiveFrom_eq_coconnectiveUpTo (P : Set (C _⦋0⦌)) (n : ℤ) :
    connectiveFrom C P n = coconnectiveUpTo C P n :=
  rfl

/-! ### Suspensions and shifts in stable categories -/

section Stable

/-- In a quasicategory, objects equivalent to an object and to its suspension are again an object
and its suspension. -/
theorem isSuspension_congr [Quasicategory C] {x' y' : C _⦋0⦌} (i : hoObj x ≅ hoObj x')
    (j : hoObj y ≅ hoObj y') : IsSuspension C x y ↔ IsSuspension C x' y' :=
  ⟨fun h => isSuspension_of_iso h i j, fun h => isSuspension_of_iso h i.symm j.symm⟩

variable (hC : IsStableCategory C)
include hC

/-- In a stable category suspensions are loops: `y` is a suspension of `x` exactly when `x` is the
first corner of a pullback square `0 → y`, `0' → y`. -/
theorem isSuspension_iff_loop : IsSuspension C x y ↔
    ∃ F ∈ (loopDiagrams C).obj (op ⦋0⦌), squareCorner C F 0 0 = x ∧ squareCorner C F 1 1 = y := by
  rw [IsSuspension, SuspensionSquareSanity.suspensionDiagrams_eq_loopDiagrams hC]

/-- Suspension and loops are inverse to each other: up to equivalence, each object `x` of a stable
category has exactly one suspension and is the suspension of exactly one object. -/
theorem exists_suspension_and_loop (x : C _⦋0⦌) :
    (∃ y, ∀ z, IsSuspension C x z ↔ Nonempty (hoObj y ≅ hoObj z)) ∧
      ∃ y, ∀ z, IsSuspension C z x ↔ Nonempty (hoObj y ≅ hoObj z) := by
  have := hC.quasicategory
  let := suspensionHasShift hC
  obtain ⟨y, hy⟩ := exists_isSuspension hC x
  obtain ⟨v, hv⟩ := exists_isSuspension_to hC x
  refine ⟨⟨y, fun z => ⟨fun hz => nonempty_iso_of_isSuspension hy hz,
    fun ⟨e⟩ => isSuspension_of_iso hy (Iso.refl _) e⟩⟩, v, fun z => ⟨fun hz => ?_,
      fun ⟨e⟩ => isSuspension_of_iso hv e (Iso.refl _)⟩⟩
  obtain ⟨a⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hv
  obtain ⟨b⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hz
  exact ⟨(shiftFunctor _ (1 : ℤ)).preimageIso (a ≪≫ b.symm)⟩

/-- Suspension is left adjoint to loops: the maps from a suspension of `x` to `y` are the maps from
`x` to a loop of `y`. -/
theorem nonempty_hom_equiv_of_isSuspension {x' y' : C _⦋0⦌}
    (h : IsSuspension C x x') (h' : IsSuspension C y' y) :
    Nonempty ((hoObj x' ⟶ hoObj y) ≃ (hoObj x ⟶ hoObj y')) := by
  let := suspensionHasShift hC
  obtain ⟨a⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) h
  obtain ⟨a'⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) h'
  exact ⟨(Iso.homCongr a.symm a'.symm).trans (Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (hoFunctor.obj C) (1 : ℤ))).homEquiv.symm⟩

/-- Up to equivalence, each object `x` of a stable category has exactly one shift `x[n]`. -/
theorem exists_isShift (n : ℤ) (x : C _⦋0⦌) :
    ∃ y, ∀ z, IsShift C n x z ↔ Nonempty (hoObj y ≅ hoObj z) :=
  SatakeTheory.DerivedFoundations.exists_isShift hC n x

/-- Shifts add up: `x[m][n] = x[m + n]`. -/
theorem isShift_add {m n : ℤ} (h : IsShift C m x y) (h' : IsShift C n y z) :
    IsShift C (m + n) x z :=
  SatakeTheory.DerivedFoundations.isShift_add hC h h'

/-- Let `S` and `L` be the suspension and the loop functor of a stable category. Then `x[m]` is the
`m`-th power of `S` at `x` and `x[-m]` the `m`-th power of `L`. -/
theorem isShift_iterate {S L : C ⟶ C} (h : AreShiftFunctors C S L) (m : ℕ) (x : C _⦋0⦌) :
    IsShift C m x ((S.app _)^[m] x) ∧ IsShift C (-m) x ((L.app _)^[m] x) :=
  ⟨isShift_iterate_suspension h m x, isShift_iterate_loop hC h m x⟩

end Stable

/-! ### Spectra -/

/-- In the stable category of spectra the shift `E[n]` is the delay of `E` by `n`: its term `k` is
the term `k + n` of `E`. -/
theorem nonempty_iso_term_of_isShift (n : ℕ) {E F : InfinityFoundations.spectra.{u} _⦋0⦌}
    (h : IsShift InfinityFoundations.spectra.{u} n E F) (k : ℕ) :
    Nonempty (hoObj ((term (pointedObjectCategory infinityCategoryOfSpaces.{u}) k).app _ F) ≅
      hoObj ((term (pointedObjectCategory infinityCategoryOfSpaces.{u}) (k + n)).app _ E)) :=
  SatakeTheory.DerivedFoundations.nonempty_iso_term_of_isShift n h k

/-- Some spectrum, the Eilenberg–MacLane spectrum of a group with two elements, is its own shift by
`n` only for `n = 0`. -/
theorem exists_spectrum_isShift_self_iff : ∃ E : InfinityFoundations.spectra.{u} _⦋0⦌,
    ∀ n : ℤ, IsShift InfinityFoundations.spectra.{u} n E E ↔ n = 0 :=
  SatakeTheory.DerivedFoundations.exists_spectrum_isShift_self_iff

/-- Some spectrum `E` has a suspension `F` that is neither zero nor equivalent to `E`. -/
theorem exists_spectrum_isSuspension : ∃ E F : InfinityFoundations.spectra.{u} _⦋0⦌,
    IsSuspension InfinityFoundations.spectra.{u} E F ∧
      ¬ IsZeroVertex InfinityFoundations.spectra.{u} F ∧ ¬ Nonempty (hoObj E ≅ hoObj F) := by
  have hC := FoundationalLemmas.StableSpectra.isStableCategory.{u}
  have := hC.quasicategory
  obtain ⟨E, hE⟩ := exists_spectrum_isShift_self_iff.{u}
  obtain ⟨S, L, h⟩ := exists_areShiftFunctors hC
  have hS := isSuspension_app_of_areShiftFunctors h E
  have hne : ¬ Nonempty (hoObj E ≅ hoObj (S.app _ E)) := fun ⟨e⟩ =>
    one_ne_zero ((hE 1).1 ⟨_, hS, ⟨e.symm⟩⟩)
  exact ⟨E, _, hS, fun hF => hne (nonempty_iso_of_isZeroVertex
    ((isZeroVertex_suspension_iff hC h E).1 hF) hF), hne⟩

/-! ### Consequences of the axioms -/

variable {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

/-- The coconnective part lies in the one that the connective part determines. -/
theorem subset_rightOrthogonal : Q ⊆ rightOrthogonal C P :=
  fun _ hy _ hx _ hy' => h.hom_subsingleton hx hy hy'

/-- Degrees at least zero are the connective part. -/
theorem connectiveFrom_zero : connectiveFrom C P 0 = P :=
  Set.ext fun x => ⟨fun ⟨_, hy, ⟨e⟩⟩ => h.connective_of_iso ⟨e⟩ hy,
    fun hx => ⟨x, hx, ⟨Iso.refl _⟩⟩⟩

/-- Degrees at most zero are the coconnective part. -/
theorem coconnectiveUpTo_zero : coconnectiveUpTo C Q 0 = Q :=
  Set.ext fun x => ⟨fun ⟨_, hy, ⟨e⟩⟩ => h.coconnective_of_iso ⟨e⟩ hy,
    fun hx => ⟨x, hx, ⟨Iso.refl _⟩⟩⟩

/-- Degrees at least one are inside degrees at least zero. -/
theorem connectiveFrom_one_subset : connectiveFrom C P 1 ⊆ P :=
  fun _ ⟨_, hy, _, hz, ⟨e⟩⟩ => h.connective_of_iso ⟨e⟩ (h.connective_suspension hz hy)

/-- Degrees at most minus one are inside degrees at most zero. -/
theorem coconnectiveUpTo_neg_one_subset : coconnectiveUpTo C Q (-1) ⊆ Q :=
  fun _ ⟨_, hy, _, hz, ⟨e⟩⟩ => h.coconnective_loop hz (h.coconnective_of_iso ⟨e.symm⟩ hy)

/-- A suspension of a connective object has degree at least one, and the object itself has degree
at least minus one. -/
theorem mem_connectiveFrom_one (hxy : IsSuspension C x y) (hx : x ∈ P) :
    y ∈ connectiveFrom C P 1 ∧ x ∈ connectiveFrom C P (-1) :=
  ⟨⟨x, hx, isShift_one_of_isSuspension hxy⟩, y, h.connective_suspension hxy hx,
    isShift_one_of_isSuspension hxy⟩

/-- An object that is connective and a loop of a coconnective one has only the zero
endomorphism. -/
theorem subsingleton_end (hxy : IsSuspension C x y) (hx : x ∈ P) (hy : y ∈ Q) :
    Subsingleton (hoObj x ⟶ hoObj x) :=
  h.hom_subsingleton hx hy hxy

/-- Every object receives a map from a connective one. -/
theorem exists_connective_edge (x : C _⦋0⦌) : ∃ w ∈ P, Nonempty (Edge w x) := by
  obtain ⟨F, -, rfl, hw, -⟩ := h.exists_triangle x
  exact ⟨_, hw, ⟨(unitSquareEdge 0 0 1 0).map (homOfVertex F)⟩⟩

/-! ### The degrees of a t-structure -/

/-- The coconnective part is determined by the connective part. -/
theorem rightOrthogonal_eq : rightOrthogonal C P = Q :=
  SatakeTheory.DerivedFoundations.rightOrthogonal_eq h

/-- The objects of degree at least `n` and those of degree at most `n` form a t-structure. -/
theorem isTStructure_degree (n : ℤ) :
    IsTStructure C (connectiveFrom C P n) (coconnectiveUpTo C Q n) :=
  FurtherTheory.isTStructure_degree h n

/-- The objects of degree at least `n` become fewer as `n` grows, those of degree at most `n`
more. -/
theorem antitone_connectiveFrom_monotone_coconnectiveUpTo :
    Antitone (connectiveFrom C P) ∧ Monotone (coconnectiveUpTo C Q) :=
  ⟨connectiveFrom_antitone h, coconnectiveUpTo_monotone h⟩

/-- An object has degree at least `n + 1` exactly when it has only the zero map to each object of
degree at most `n`. -/
theorem mem_connectiveFrom_iff (n : ℤ) (x : C _⦋0⦌) : x ∈ connectiveFrom C P (n + 1) ↔
    ∀ y ∈ coconnectiveUpTo C Q n, Subsingleton (hoObj x ⟶ hoObj y) :=
  FurtherTheory.mem_connectiveFrom_iff h n x

/-- An object has degree at most `n` exactly when it has only the zero map from each object of
degree at least `n + 1`. -/
theorem mem_coconnectiveUpTo_iff (n : ℤ) (y : C _⦋0⦌) : y ∈ coconnectiveUpTo C Q n ↔
    ∀ x ∈ connectiveFrom C P (n + 1), Subsingleton (hoObj x ⟶ hoObj y) :=
  SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h n y

/-- An object is strictly coconnective, of degree at most `-1`, exactly when it receives only the
zero map from each connective object. -/
theorem mem_coconnectiveUpTo_neg_one_iff (y : C _⦋0⦌) : y ∈ coconnectiveUpTo C Q (-1) ↔
    ∀ x ∈ P, Subsingleton (hoObj x ⟶ hoObj y) := by
  rw [mem_coconnectiveUpTo_iff h, neg_add_cancel, connectiveFrom_zero h]

/-- The truncation of `x`: a map to an object of degree at most `n` through which all such maps
factor uniquely. -/
theorem exists_truncation (n : ℤ) (x : C _⦋0⦌) :
    ∃ y ∈ coconnectiveUpTo C Q n, ∃ f : hoObj x ⟶ hoObj y,
      ∀ z ∈ coconnectiveUpTo C Q n, Function.Bijective fun g : hoObj y ⟶ hoObj z => f ≫ g :=
  exists_reflection h n x

/-- The cover of `x`: a map from an object of degree at least `n` through which all such maps factor
uniquely. -/
theorem exists_cover (n : ℤ) (x : C _⦋0⦌) :
    ∃ y ∈ connectiveFrom C P n, ∃ f : hoObj y ⟶ hoObj x,
      ∀ z ∈ connectiveFrom C P n, Function.Bijective fun g : hoObj z ⟶ hoObj y => g ≫ f :=
  exists_coreflection h n x

/-- The truncation of an object of degree at most `m` to degrees at most `n` has degree at most
`m`. -/
theorem truncation_mem_coconnectiveUpTo {m n : ℤ} (hx : x ∈ coconnectiveUpTo C Q m)
    (hy : y ∈ coconnectiveUpTo C Q n) (f : hoObj x ⟶ hoObj y)
    (hf : ∀ z ∈ coconnectiveUpTo C Q n, Function.Bijective fun g : hoObj y ⟶ hoObj z => f ≫ g) :
    y ∈ coconnectiveUpTo C Q m := by
  rcases le_total n m with hnm | hmn
  · exact coconnectiveUpTo_monotone h hnm hy
  · obtain ⟨g, hg⟩ := (hf x (coconnectiveUpTo_monotone h hmn hx)).2 (𝟙 _)
    have hg' : g ≫ f = 𝟙 _ := (hf y hy).1 (by
      change f ≫ g ≫ f = f ≫ 𝟙 _
      rw [← Category.assoc, show f ≫ g = 𝟙 _ from hg, Category.id_comp, Category.comp_id])
    exact (isTStructure_degree h m).coconnective_of_iso ⟨⟨f, g, hg, hg'⟩⟩ hx

/-- The cover of an object of degree at most `m` by one of degree at least `n` has degree at most
`m`. -/
theorem cover_mem_coconnectiveUpTo {m n : ℤ} (hx : x ∈ coconnectiveUpTo C Q m)
    (hy : y ∈ connectiveFrom C P n) (f : hoObj y ⟶ hoObj x)
    (hf : ∀ z ∈ connectiveFrom C P n, Function.Bijective fun g : hoObj z ⟶ hoObj y => g ≫ f) :
    y ∈ coconnectiveUpTo C Q m := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  have hx' := (mem_coconnectiveUpTo_iff h m x).1 hx
  refine (mem_coconnectiveUpTo_iff h m y).2 fun w hw => ?_
  rcases le_total n (m + 1) with hn | hn
  · have := hx' w hw
    exact (hf w (connectiveFrom_antitone h hn hw)).1.subsingleton
  · have := hx' y (connectiveFrom_antitone h hn hy)
    have : Subsingleton (hoObj y ⟶ hoObj y) := (hf y hy).1.subsingleton
    obtain ⟨o, ho⟩ := hC.exists_zero
    have ho := isZero_hoObj ho
    refine ⟨fun a b => ?_⟩
    rw [← Category.comp_id a, ← Category.comp_id b,
      Subsingleton.elim (𝟙 (hoObj y)) (ho.from_ _ ≫ ho.to_ _), ← Category.assoc, ← Category.assoc,
      ho.eq_of_tgt (a ≫ _) (b ≫ _)]

/-- The objects of `rightOrthogonal C P` form a localisation: every object has a map to one of them
through which all such maps factor uniquely. -/
theorem exists_reflection_rightOrthogonal (x : C _⦋0⦌) :
    ∃ y ∈ rightOrthogonal C P, ∃ f : hoObj x ⟶ hoObj y,
      ∀ z ∈ rightOrthogonal C P, Function.Bijective fun g : hoObj y ⟶ hoObj z => f ≫ g := by
  rw [rightOrthogonal_eq h, ← coconnectiveUpTo_zero h]
  exact exists_truncation h 0 x

/-- A limit of objects of degree at most `n` has degree at most `n`. -/
theorem coneApex_mem_coconnectiveUpTo (n : ℤ) {K : SSet.{u}} {p : K ⟶ C}
    {c : (coneSpace p) _⦋0⦌} (hc : IsLimitCone c)
    (hp : ∀ k : K _⦋0⦌, p.app _ k ∈ coconnectiveUpTo C Q n) :
    coneApex c ∈ coconnectiveUpTo C Q n :=
  FurtherTheory.coneApex_mem_coconnectiveUpTo h n hc hp

/-- A colimit of objects of degree at least `n` has degree at least `n`. -/
theorem coconeApex_mem_connectiveFrom (n : ℤ) {K : SSet.{u}} {p : K ⟶ C}
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    (hp : ∀ k : K _⦋0⦌, p.app _ k ∈ connectiveFrom C P n) :
    coconeApex c ∈ connectiveFrom C P n :=
  FurtherTheory.coconeApex_mem_connectiveFrom h n hc hp

omit h

/-! ### The coconnective part of a class in a stable category -/

/-- In a stable category it is enough to test one loop `y'` of `y`: the object `y` lies in
`rightOrthogonal C P` exactly when `y'` receives only zero maps from the objects of `P`. -/
theorem mem_rightOrthogonal_iff_of_isSuspension (hC : IsStableCategory C) {y' : C _⦋0⦌}
    (h : IsSuspension C y' y) :
    y ∈ rightOrthogonal C P ↔ ∀ x ∈ P, Subsingleton (hoObj x ⟶ hoObj y') := by
  refine ⟨fun hy x hx => hy x hx y' h, fun hy x hx z hz => ?_⟩
  obtain ⟨x', hx'⟩ := exists_isSuspension hC x
  obtain ⟨a⟩ := nonempty_hom_equiv_of_isSuspension hC hx' h
  obtain ⟨b⟩ := nonempty_hom_equiv_of_isSuspension hC hx' hz
  have := hy x hx
  exact (b.symm.trans a).subsingleton

/-- In a stable category the objects that are right orthogonal to `P` in Mathlib's sense, receiving
only zero maps from the objects of `P`, are the part of degree at most `-1` of
`rightOrthogonal C P`. -/
theorem coconnectiveUpTo_rightOrthogonal [HasZeroMorphisms (hoFunctor.obj C)]
    (hC : IsStableCategory C) (P : ObjectProperty (hoFunctor.obj C)) :
    coconnectiveUpTo C (rightOrthogonal C {x | P (hoObj x)}) (-1) =
      {y | P.rightOrthogonal (hoObj y)} := by
  have := hC.quasicategory
  ext y
  constructor
  · rintro ⟨z, hz, w, hw, ⟨e⟩⟩ X f hX
    exact @Subsingleton.elim _
      (hz X.as.as hX y ((isSuspension_congr (Iso.refl _) e).1 hw)) f 0
  · intro hy
    obtain ⟨z, hz⟩ := exists_isSuspension hC y
    exact ⟨z, (mem_rightOrthogonal_iff_of_isSuspension hC hz).2 fun x hx =>
      ⟨fun f g => (hy f hx).trans (hy g hx).symm⟩, isShift_one_of_isSuspension hz⟩

/-- For a class `P` that is closed under shifts the loops make no difference: `rightOrthogonal C P`
consists of the objects that receive only zero maps from `P`. -/
theorem rightOrthogonal_of_shifts (hC : IsStableCategory C)
    (hP : ∀ x y, IsSuspension C x y → (x ∈ P ↔ y ∈ P)) :
    rightOrthogonal C P = {y | ∀ x ∈ P, Subsingleton (hoObj x ⟶ hoObj y)} := by
  ext y
  constructor
  · intro hy x hx
    obtain ⟨x', hx'⟩ := exists_isSuspension_to hC x
    obtain ⟨y', hy'⟩ := exists_isSuspension_to hC y
    obtain ⟨e⟩ := nonempty_hom_equiv_of_isSuspension hC hx' hy'
    have := hy x' ((hP _ _ hx').2 hx) y' hy'
    exact e.subsingleton
  · intro hy x hx y' hy'
    obtain ⟨x', hx'⟩ := exists_isSuspension hC x
    obtain ⟨e⟩ := nonempty_hom_equiv_of_isSuspension hC hx' hy'
    have := hy x' ((hP _ _ hx').1 hx)
    exact e.symm.subsingleton

/-- A small set of compact objects of a presentable stable category generates it exactly when only
zero objects are right orthogonal to all its shifts. -/
theorem isCompactlyGeneratedBy_iff_rightOrthogonal [Quasicategory C] (hC : IsStableCategory C)
    (hpr : IsPresentable.{w} C) (S : Set (C _⦋0⦌)) :
    IsCompactlyGeneratedBy.{w} C S ↔
      Small.{w} S ∧ (∀ x ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) ∧
        ∀ y ∈ rightOrthogonal C {y | ∃ x ∈ S, ∃ n, IsShift C n x y}, IsZeroVertex C y := by
  rw [FurtherNotions.Generation.isCompactlyGeneratedBy_iff hC hpr, rightOrthogonal_of_shifts hC]
  · refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h y hy => ?_, fun h c hc => ?_⟩
    · exact h.isZeroVertex hC fun x hx n z hz => hy z ⟨x, hx, n, hz⟩
    · refine h c ?_
      rintro y ⟨x, hx, n, hn⟩
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact FurtherNotions.Generation.subsingleton_hom_of_isIteratedSuspension hC hn
          (hc x hx 0 x ⟨Iso.refl _⟩)
      · exact FurtherNotions.Generation.subsingleton_hom_of_contractible (hc x hx m y hn)
  · intro a b hab
    have h₁ := isShift_one_of_isSuspension hab
    exact ⟨fun ⟨x, hx, n, hn⟩ => ⟨x, hx, n + 1, isShift_add hC hn h₁⟩,
      fun ⟨x, hx, n, hn⟩ => ⟨x, hx, n + -1, isShift_add hC hn (isShift_neg_one_iff.2 h₁)⟩⟩

/-- The coconnective part determined by a class of compact objects of a stable category is closed
under filtered colimits. -/
theorem isClosedUnderFilteredColimits_rightOrthogonal (hC : IsStableCategory C)
    (hP : ∀ x ∈ P, SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) :
    IsClosedUnderFilteredColimits.{w} C (rightOrthogonal C P) := by
  have := hC.quasicategory
  convert isClosedUnderFilteredColimits_of_compact.{w} {x' | ∃ x ∈ P, IsSuspension C x x'}
    (by
      rintro x' ⟨x, hx, hx'⟩
      exact (FurtherNotions.Generation.isCardinalCompact_iff_of_isShift hC _
        (isShift_one_of_isSuspension hx')).1 (hP x hx)) using 1
  ext y
  constructor
  · rintro hy x' ⟨x, hx, hx'⟩
    obtain ⟨y', hy'⟩ := exists_isSuspension_to hC y
    obtain ⟨e⟩ := nonempty_hom_equiv_of_isSuspension hC hx' hy'
    have := hy x hx y' hy'
    exact e.subsingleton
  · intro hy x hx y' hy'
    obtain ⟨x', hx'⟩ := exists_isSuspension hC x
    obtain ⟨e⟩ := nonempty_hom_equiv_of_isSuspension hC hx' hy'
    have := hy x' ⟨x, hx, hx'⟩
    exact e.symm.subsingleton

/-! ### Classes and maps -/

/-- All objects cannot be both connective and coconnective once a suspension has a nonzero
endomorphism of its source. -/
theorem not_isTStructure_univ (hxy : IsSuspension C x y) (f g : hoObj x ⟶ hoObj x) (hfg : f ≠ g) :
    ¬ IsTStructure C Set.univ Set.univ :=
  fun h => hfg ((h.hom_subsingleton (Set.mem_univ x) (Set.mem_univ y) hxy).elim f g)

/-- The class of all objects is closed under filtered colimits. -/
theorem isClosedUnderFilteredColimits_univ :
    IsClosedUnderFilteredColimits.{u} C Set.univ :=
  fun _ _ _ _ _ _ _ => Set.mem_univ _

/-- The identity is t-exact. -/
theorem isTExact_id (P Q : Set (C _⦋0⦌)) : IsTExact (𝟙 C) P Q P Q :=
  ⟨fun _ hx => hx, fun _ hx => hx⟩

/-- t-exact maps compose. -/
theorem IsTExact.comp {D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E} {P' Q' : Set (D _⦋0⦌)}
    {P'' Q'' : Set (E _⦋0⦌)} (hF : IsTExact F P Q P' Q') (hG : IsTExact G P' Q' P'' Q'') :
    IsTExact (F ≫ G) P Q P'' Q'' :=
  ⟨fun x hx => hG.1 _ (hF.1 x hx), fun x hx => hG.2 _ (hF.2 x hx)⟩

/-- Suspension is t-exact from a t-structure to its shift by one. -/
theorem isTExact_suspension {S L : C ⟶ C} (hS : AreShiftFunctors C S L) :
    IsTExact S P Q (connectiveFrom C P 1) (coconnectiveUpTo C Q 1) :=
  ⟨fun x hx => ⟨x, hx, isShift_one_of_isSuspension (isSuspension_app_of_areShiftFunctors hS x)⟩,
    fun x hx => ⟨x, hx, isShift_one_of_isSuspension (isSuspension_app_of_areShiftFunctors hS x)⟩⟩

/-- An exact functor between stable categories with t-structures is t-exact exactly when it carries
the covers `τ_{≥ -k} x → x` to such covers. -/
theorem isTExact_iff_isTruncationEdge [Quasicategory C] {D : SSet.{u}} [Quasicategory D]
    {F : C ⟶ D} {P' Q' : Set (D _⦋0⦌)} (h : IsTStructure C P Q) (h' : IsTStructure D P' Q')
    (hF : InfinityCat.IsRightExact F) :
    IsTExact F P Q P' Q' ↔ ∀ (k : ℤ) (e : Δ[1] ⟶ C),
      IsTruncationEdge C P Q k e → IsTruncationEdge D P' Q' k (e ≫ F) :=
  FurtherNotions.StableExample.isTExact_iff_isTruncationEdge h h' hF

/-- A restriction to an equivalence carries the source class into the target class. -/
theorem IsEquivalenceBetween.mem {D : SSet.{u}} {F : C ⟶ D} {T : Set (D _⦋0⦌)}
    (hF : IsEquivalenceBetween F P T) (hx : x ∈ P) : F.app _ x ∈ T := by
  obtain ⟨G, hG, -⟩ := hF
  have hx' : x ∈ (InfinityCat.fullSubcomplex C P).obj (op ⦋0⦌) := fun v => by
    rw [Subsingleton.elim v (𝟙 _), op_id, Functor.map_id_apply]
    exact hx
  have := (G.app _ ⟨x, hx'⟩).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at this
  have e := congrArg (fun f => f.app (op ⦋0⦌) ⟨x, hx'⟩) hG
  rwa [← show (G.app _ ⟨x, hx'⟩).1 = F.app _ x from e]

/-- A map does not restrict to an equivalence to an empty class from a nonempty one. -/
theorem not_isEquivalenceBetween_empty {D : SSet.{u}} (F : C ⟶ D) (hx : x ∈ P) :
    ¬ IsEquivalenceBetween F P ∅ :=
  fun hF => IsEquivalenceBetween.mem hF hx

/-- The identity restricts to an equivalence from a class to itself. -/
theorem isEquivalenceBetween_id
    [Quasicategory (InfinityCat.fullSubcomplex C P : SSet.{u})] :
    IsEquivalenceBetween (𝟙 C) P P :=
  ⟨𝟙 _, by simp, EquivalenceSanity.isEquivalence_id _⟩

open CartesianMonoidalCategory in
/-- The projection from `C × D` to `C` restricts to an equivalence from the pairs of an object of
`S` and a zero object of `D` to `S`. -/
theorem isEquivalenceBetween_fst {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (hD : ∃ z, IsZeroVertex D z) (S : Set (C _⦋0⦌)) :
    IsEquivalenceBetween (fst C D)
      {v | (fst C D).app _ v ∈ S ∧ IsZeroVertex D ((snd C D).app _ v)} S := by
  set T : Set ((C ⊗ D) _⦋0⦌) := {v | (fst C D).app _ v ∈ S ∧ IsZeroVertex D ((snd C D).app _ v)}
  have h₁ : Subcomplex.range ((InfinityCat.fullSubcomplex (C ⊗ D) T).ι ≫ fst C D) ≤
      InfinityCat.fullSubcomplex C S :=
    range_le_fullSubcomplex _ fun v => ((vertex_mem_fullSubcomplex_iff _).1 v.2).1
  have := quasicategory_tensorObj C D
  refine ⟨Subcomplex.lift _ h₁, Subcomplex.lift_ι _ h₁,
    isEquivalence_of_trivialFibration _ fun n => ⟨fun {f g} sq => ?_⟩⟩
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ : Δ[n] ⟶ D,
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ τ =
        f ≫ (InfinityCat.fullSubcomplex (C ⊗ D) T).ι ≫ snd C D ∧
      ∀ y, IsZeroVertex D (τ.app (op ⦋0⦌) y) := by
    have hf := fun y => ((vertex_mem_fullSubcomplex_iff _).1 (f.app (op ⦋0⦌) y).2).2
    cases n with
    | zero =>
      obtain ⟨z, hz⟩ := hD
      refine ⟨SSet.const z, by ext, fun y => ?_⟩
      rwa [InitialVertex.const_app_zero]
    | succ n =>
      obtain ⟨τ, hτ⟩ := isStronglyInitial_of_isHomInitial (hf (boundaryVertex n 0)).1 n
        (f ≫ (InfinityCat.fullSubcomplex (C ⊗ D) T).ι ≫ snd C D) rfl
      refine ⟨τ, hτ, fun y => ?_⟩
      have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        simp [SSet.boundary_obj_eq_univ]
      rw [show τ.app _ y = _ from
        ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) ⟨y, hy⟩]
      exact hf ⟨y, hy⟩
  have hr : Subcomplex.range (lift (g ≫ (InfinityCat.fullSubcomplex C S).ι) τ) ≤
      InfinityCat.fullSubcomplex (C ⊗ D) T :=
    range_le_fullSubcomplex _ fun y =>
      ⟨(vertex_mem_fullSubcomplex_iff _).1 (g.app (op ⦋0⦌) y).2, hτ' y⟩
  refine ⟨⟨⟨Subcomplex.lift _ hr, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (InfinityCat.fullSubcomplex (C ⊗ D) T).ι, Category.assoc, Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← Category.assoc, ← sq.w, Category.assoc, Subcomplex.lift_ι,
        Category.assoc]
    · rw [Category.assoc, lift_snd, hτ, Category.assoc]
  · rw [← cancel_mono (InfinityCat.fullSubcomplex C S).ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, Subcomplex.lift_ι, lift_fst]

open CartesianMonoidalCategory in
/-- This projection is no equivalence as soon as `D` has an object that is not zero. -/
theorem not_isEquivalence_fst {C D : SSet.{u}} [Quasicategory D] (c : C _⦋0⦌) {z x : D _⦋0⦌}
    (hz : IsZeroVertex D z) (hx : ¬ IsZeroVertex D x) : ¬ IsEquivalence (fst C D) := by
  intro h
  have := isEquivalence_hoFunctor_map h
  let v : (C ⊗ D) _⦋0⦌ := (c, z)
  let v' : (C ⊗ D) _⦋0⦌ := (c, x)
  let e : hoObj v ≅ hoObj v' :=
    (hoFunctor.map (fst C D)).toFunctor.preimageIso (Iso.refl (hoObj c))
  exact hx (isZeroVertex_of_iso ((hoFunctor.map (snd C D)).toFunctor.mapIso e) hz)

/-! ### The trivial t-structure of a stable category -/

/-- On every stable category the zero objects are the connective part of a t-structure whose
coconnective part is everything. -/
theorem isTStructure_zeros (hC : IsStableCategory C) :
    IsTStructure C {v | IsZeroVertex C v} Set.univ where
  isStableCategory := hC
  connective_of_iso := fun ⟨e⟩ hx => by
    have := hC.quasicategory
    exact isZeroVertex_of_iso e hx
  coconnective_of_iso _ _ := Set.mem_univ _
  connective_suspension := fun h hx => by
    have := hC.quasicategory
    exact isZeroVertex_of_isSuspension hx h
  coconnective_loop _ _ := Set.mem_univ _
  hom_subsingleton := fun hx _ _ => by
    have := hC.quasicategory
    exact subsingleton_hom_of_isHomInitial hx.1 _
  exists_triangle x := by
    have := hC.quasicategory
    obtain ⟨o, ho⟩ := hC.exists_zero
    obtain ⟨g⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge x
    obtain ⟨w, htop, h₀₁, hpo⟩ := exists_nullPushout hC g
    refine ⟨diagramVertex w, ?_, ?_, ?_⟩
    · simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
      exact ⟨h₀₁, hpo⟩
    · rw [squareCorner, homOfVertex_diagramVertex_eq]
      exact ((unitSquareEdge 0 0 1 0).map w).tgt_eq.symm.trans
        ((congrArg (C.δ 0) htop).trans g.tgt_eq)
    · refine ⟨?_, ?_⟩
      · rw [Set.mem_ofPred_eq, squareCorner, homOfVertex_diagramVertex_eq,
          ← ((unitSquareEdge 0 0 1 0).map w).src_eq, show ((unitSquareEdge 0 0 1 0).map w).edge =
            g.edge from htop, g.src_eq]
        exact ho
      · obtain ⟨y, hy⟩ :=
          exists_isSuspension hC (squareCorner C (diagramVertex w) 1 1)
        exact ⟨y, Set.mem_univ _, hy⟩

/-- In a stable category every object has every shift, so all objects have every degree for the
class of all objects. -/
theorem connectiveFrom_univ (hC : IsStableCategory C) (n : ℤ) :
    connectiveFrom C Set.univ n = Set.univ ∧ coconnectiveUpTo C Set.univ n = Set.univ := by
  have h : ∀ (m : ℕ) (x : C _⦋0⦌),
      (∃ y, IsIteratedSuspension C m x y) ∧ ∃ y, IsIteratedSuspension C m y x := by
    intro m
    induction m with
    | zero => exact fun x => ⟨⟨x, ⟨Iso.refl _⟩⟩, x, ⟨Iso.refl _⟩⟩
    | succ m ih =>
      intro x
      obtain ⟨z, hz⟩ := exists_isSuspension hC x
      obtain ⟨y, hy⟩ := (ih z).1
      obtain ⟨v, hv⟩ := (ih x).2
      obtain ⟨w, hw⟩ := exists_isSuspension_to hC v
      exact ⟨⟨y, z, hz, hy⟩, w, v, hw, hv⟩
  have key : ∀ x, ∃ y ∈ (Set.univ : Set (C _⦋0⦌)), IsShift C n y x := fun x => by
    cases n with
    | ofNat m => exact ⟨_, Set.mem_univ _, (h m x).2.choose_spec⟩
    | negSucc m => exact ⟨_, Set.mem_univ _, (h (m + 1) x).1.choose_spec⟩
  exact ⟨Set.eq_univ_of_forall key, Set.eq_univ_of_forall key⟩

/-- The coconnective part determined by the zero objects consists of all objects. -/
theorem rightOrthogonal_zeros (hC : IsStableCategory C) :
    rightOrthogonal C {v | IsZeroVertex C v} = Set.univ :=
  Set.eq_univ_of_forall fun _ =>
    subset_rightOrthogonal (isTStructure_zeros hC) (Set.mem_univ _)

/-! ### Comparison with t-structures on the homotopy category -/

open InfinityFoundations Pretriangulated in
/-- A t-structure on the triangulated homotopy category, in the sense of Mathlib, gives one here
with the same degree classes up to the sign of cohomological indexing, the coconnective part being
the one that the connective part determines. -/
theorem isTStructure_of_triangulated (hC : IsStableCategory C) [HasShift (hoFunctor.obj C) ℤ]
    [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (t : Triangulated.TStructure (hoFunctor.obj C))
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang (hoFunctor.obj C) ↔
      IsCofiberTriangle φ T) (n : ℤ) :
    IsTStructure C {x | t.le 0 (hoObj x)} {x | t.ge 0 (hoObj x)} ∧
      rightOrthogonal C {x | t.le 0 (hoObj x)} = {x | t.ge 0 (hoObj x)} ∧
      connectiveFrom C {x | t.le 0 (hoObj x)} (-n) = {x | t.le n (hoObj x)} ∧
      coconnectiveUpTo C {x | t.ge 0 (hoObj x)} (-n) = {x | t.ge n (hoObj x)} :=
  ⟨isTStructure_of_homotopy φ hC t hdist, rightOrthogonal_le_eq φ hC t,
    connectiveFrom_neg_le_eq φ hC t n, coconnectiveUpTo_neg_ge_eq φ hC t n⟩

open InfinityFoundations Pretriangulated in
/-- So the objects of degree at least `-n` and those of degree at most `-n` are the ones that the
t-structure on the homotopy category has in cohomological degrees at most and at least `n`. -/
theorem connectiveFrom_eq_and_coconnectiveUpTo_eq (hC : IsStableCategory C)
    [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (t : Triangulated.TStructure (hoFunctor.obj C)) (n : ℤ) :
    connectiveFrom C {x | t.le 0 (hoObj x)} (-n) = {x | t.le n (hoObj x)} ∧
      coconnectiveUpTo C {x | t.ge 0 (hoObj x)} (-n) = {x | t.ge n (hoObj x)} :=
  ⟨connectiveFrom_neg_le_eq φ hC t n, coconnectiveUpTo_neg_ge_eq φ hC t n⟩

/-- The objects in degrees at most `n` of a t-structure on the homotopy category, in the sense of
Mathlib. -/
abbrev degreesLE [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
    [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
    [Pretriangulated (hoFunctor.obj C)] (t : Triangulated.TStructure (hoFunctor.obj C)) (n : ℤ) :
    Set (C _⦋0⦌) :=
  {x | t.le n (hoObj x)}

/-- The objects in degrees at least `n` of a t-structure on the homotopy category, in the sense of
Mathlib. -/
abbrev degreesGE [HasShift (hoFunctor.obj C) ℤ] [HasZeroObject (hoFunctor.obj C)]
    [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
    [Pretriangulated (hoFunctor.obj C)] (t : Triangulated.TStructure (hoFunctor.obj C)) (n : ℤ) :
    Set (C _⦋0⦌) :=
  {x | t.ge n (hoObj x)}

open InfinityFoundations Pretriangulated in
/-- In short: the t-structures of the homotopy category, in the sense of Mathlib, are t-structures
here, and `connectiveFrom` and `coconnectiveUpTo` turn the sign of the degrees. -/
theorem isTStructure_degrees (hC : IsStableCategory C) [HasShift (hoFunctor.obj C) ℤ]
    [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (t : Triangulated.TStructure (hoFunctor.obj C))
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang (hoFunctor.obj C) ↔
      IsCofiberTriangle φ T) (n : ℤ) :
    IsTStructure C (degreesLE t 0) (degreesGE t 0) ∧
      rightOrthogonal C (degreesLE t 0) = degreesGE t 0 ∧
      connectiveFrom C (degreesLE t 0) (-n) = degreesLE t n ∧
      coconnectiveUpTo C (degreesGE t 0) (-n) = degreesGE t n :=
  isTStructure_of_triangulated hC φ t hdist n

/-! ### The zero stable category on a type -/

section Chaotic

open SSet.ChaoticNerve

/-- In a chaotic nerve every object is a suspension of itself. -/
theorem isSuspension_chaotic_self {S : Type} (x : (chaotic S) _⦋0⦌) :
    IsSuspension (chaotic S) x x := by
  have hc := isChaotic_chaotic S
  refine ⟨diagramVertex (const x), (SuspensionSquareSanity.mem_suspensionDiagrams_vertex_iff _).2
    ⟨⟨h_zero _ hc _, h_pushoutSq hc _ _⟩, h_zero _ hc _⟩, ?_, ?_⟩ <;>
    (simp only [squareCorner, homOfVertex_diagramVertex_eq]; exact const_app_zero _ _)

/-- All objects are connective and coconnective in a chaotic nerve, a model of the zero
stable category. -/
theorem isTStructure_chaotic {S : Type} (s : S) :
    IsTStructure (chaotic S) Set.univ Set.univ where
  isStableCategory := isStableCategory_chaotic' s
  connective_of_iso _ _ := Set.mem_univ _
  coconnective_of_iso _ _ := Set.mem_univ _
  connective_suspension _ _ := Set.mem_univ _
  coconnective_loop _ _ := Set.mem_univ _
  hom_subsingleton _ _ _ :=
    ⟨fun f g => (Cat.equivOfIso
      (nerveFunctorCompHoFunctorIso.app (Cat.of (Codiscrete S)))).functor.map_injective
        (Subsingleton.elim (α := Unit) _ _)⟩
  exists_triangle x := by
    refine ⟨diagramVertex (const x), ⟨h_zero _ (isChaotic_chaotic S) _,
      h_pushoutSq (isChaotic_chaotic S) _ _⟩, ?_, Set.mem_univ _, x, Set.mem_univ _, ?_⟩
    · simp only [squareCorner, homOfVertex_diagramVertex_eq]
      exact const_app_zero _ _
    · convert isSuspension_chaotic_self x
      simp only [squareCorner, homOfVertex_diagramVertex_eq]
      exact const_app_zero _ _

/-- A class missing an object equivalent to one of its members is not connective. -/
theorem not_isTStructure_chaotic_singleton {S : Type} (s t : S) (hst : s ≠ t)
    (Q : Set ((chaotic S) _⦋0⦌)) : ¬ IsTStructure (chaotic S) {pt s} Q := by
  intro h
  let Φ := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of (Codiscrete S)))
  have i : hoObj (pt s) ≅ hoObj (pt t) := Φ.fullyFaithfulFunctor.preimageIso
    { hom := (), inv := (), hom_inv_id := rfl, inv_hom_id := rfl }
  exact hst ((congrArg (fun v => (nerveEquiv v).as)
    (h.connective_of_iso ⟨i⟩ rfl : pt t = pt s)).symm)

/-- The empty quasicategory carries no t-structure: it has no zero object, so it is not
stable. -/
theorem not_isTStructure_chaotic_empty :
    ¬ IsTStructure (nerve (Codiscrete PEmpty.{1})) Set.univ Set.univ := fun h =>
  (nerveEquiv h.isStableCategory.exists_zero.choose).as.elim

end Chaotic

/-! ### The chain of natural numbers with a top -/

/-- The finite elements of `WithTop ℕ` are not closed under filtered colimits: their chain has
colimit the top. -/
theorem not_isClosedUnderFilteredColimits_finite :
    ¬ IsClosedUnderFilteredColimits.{0} (nerve (WithTop ℕ)) {v | nerveEquiv v ≠ ⊤} := by
  intro h
  let f : ℕ ⥤ WithTop ℕ := WithTop.coe_mono.functor
  have hlub : IsLUB (Set.range fun k : (nerve ℕ) _⦋0⦌ =>
      nerveEquiv ((nerveMap f).app _ k)) (⊤ : WithTop ℕ) := by
    refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
    induction b using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe m =>
      have : ((m + 1 : ℕ) : WithTop ℕ) ≤ m := hb ⟨nerveEquiv.symm (m + 1), rfl⟩
      exact absurd (WithTop.coe_le_coe.1 this) (Nat.not_succ_le_self m)
  obtain ⟨c, hc⟩ := (NerveColimit.exists_isColimitCocone_iff (nerveMap f)).2 ⟨⊤, hlub⟩
  have htop : nerveEquiv (coconeApex c) = ⊤ :=
    ((isColimitCocone_nerve_iff_isLUB (nerveMap f) c).1 hc).unique hlub
  exact h (nerve ℕ) (fun _ => inferInstance) (nerveMap f) c
    FoundationsSanity.isCardinalFiltered_aleph0_nerve_nat hc
    (fun k => WithTop.coe_ne_top) htop

/-- Sequences do not suffice: in the first uncountable ordinal with a top, the class of the elements
below the top is closed under colimits of sequences and not under filtered colimits. -/
theorem exists_closed_sequences_not_isClosedUnderFilteredColimits :
    ∃ (X : SSet.{0}) (P : Set (X _⦋0⦌)),
      (∀ (p : nerve ℕ ⟶ X) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        (∀ k, p.app _ k ∈ P) → coconeApex c ∈ P) ∧ ¬ IsClosedUnderFilteredColimits.{0} X P := by
  let α := (Cardinal.aleph 1).ord.ToType
  have : NoMaxOrder α := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
  have hα : Order.cof α = Cardinal.aleph 1 :=
    (Ordinal.cof_toType _).trans Cardinal.isRegular_aleph_one.cof_ord
  have : Nonempty α := Order.cof_ne_zero_iff.1 (hα.trans_ne (Cardinal.aleph_pos 1).ne')
  refine ⟨nerve (WithTop α), {v | nerveEquiv v ≠ ⊤}, fun p c hc hp htop => ?_, fun h => ?_⟩
  · -- a sequence below the top has a bound below the top
    let s : ℕ → α := fun k =>
      WithTop.untop (nerveEquiv (p.app (op ⦋0⦌) (nerveEquiv.symm k))) (hp (nerveEquiv.symm k))
    obtain ⟨a, ha⟩ : ∃ a, ∀ k, s k ≤ a := by
      by_contra! hs
      refine ((Order.cof_le (s := Set.range s) fun a => ?_).trans Cardinal.mk_range_le).not_gt ?_
      · obtain ⟨k, hk⟩ := hs a
        exact ⟨_, ⟨k, rfl⟩, hk.le⟩
      · rw [hα, Cardinal.mk_nat]
        exact Cardinal.aleph0_lt_aleph_one
    have hle : nerveEquiv (coconeApex c) ≤ (a : WithTop α) :=
      ((isColimitCocone_nerve_iff_isLUB p c).1 hc).2 (by
        rintro _ ⟨k, rfl⟩
        obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
        exact (WithTop.untop_le_iff _).1 (ha k))
    exact WithTop.coe_ne_top (top_le_iff.1 (htop.ge.trans hle))
  · -- the top is the colimit of all elements below it
    let f : α ⥤ WithTop α := WithTop.coe_mono.functor
    have hlub : IsLUB (Set.range fun k : (nerve α) _⦋0⦌ =>
        nerveEquiv ((nerveMap f).app _ k)) (⊤ : WithTop α) := by
      refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
      induction b using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe m =>
        obtain ⟨n, hn⟩ := exists_gt m
        exact absurd (WithTop.coe_le_coe.1 (hb ⟨nerveEquiv.symm n, rfl⟩)) hn.not_ge
    obtain ⟨c, hc⟩ := (NerveColimit.exists_isColimitCocone_iff (nerveMap f)).2 ⟨⊤, hlub⟩
    have htop : nerveEquiv (coconeApex c) = ⊤ :=
      ((isColimitCocone_nerve_iff_isLUB (nerveMap f) c).1 hc).unique hlub
    exact h (nerve α) (fun _ => inferInstance) (nerveMap f) c
      (FoundationsSanity.isCardinalFiltered_aleph0_nerve_iff.2 ⟨inferInstance, inferInstance⟩) hc
      (fun k => WithTop.coe_ne_top) htop

/-- In the chain of the natural numbers with a top, the class of the top is closed under filtered
colimits, which have a vertex. -/
theorem isClosedUnderFilteredColimits_top :
    IsClosedUnderFilteredColimits.{0} (nerve (WithTop ℕ)) {v | nerveEquiv v = ⊤} := by
  intro K _ p c hK hc hp
  obtain ⟨k⟩ := SSet.IsCardinalFiltered.nonempty_vertex le_rfl hK
  exact top_le_iff.1 ((hp k).ge.trans (((isColimitCocone_nerve_iff_isLUB p c).1 hc).1 ⟨k, rfl⟩))

/-- In the ordered set with two elements the class of the larger one is not equivalent to the
class of both: no map leads from it to the smaller one. -/
theorem not_isEquivalenceBetween_univ :
    ¬ IsEquivalenceBetween (𝟙 (nerve (Fin 2))) {v | nerveEquiv v = 1} Set.univ := by
  rintro ⟨G, hG, -, -, G', -, hG'⟩
  let o : (InfinityCat.fullSubcomplex (nerve (Fin 2)) Set.univ : SSet.{0}) _⦋0⦌ :=
    ⟨nerveEquiv.symm 0, fun _ => Set.mem_univ _⟩
  obtain ⟨e, -⟩ := EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent hG' o
  have hle := leOfHom
    (nerve.homEquiv (e.map (InfinityCat.fullSubcomplex (nerve (Fin 2)) Set.univ).ι))
  have h₁ :
      nerveEquiv ((G ≫ (InfinityCat.fullSubcomplex _ Set.univ).ι).app _ (G'.app _ o)) = 1 := by
    rw [hG, Category.comp_id]
    have := (G'.app _ o).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  exact absurd (h₁.symm.le.trans hle) (by decide)

/-! ### Restrictions to the classes of all objects -/

/-- A restriction to the classes of all objects is an equivalence exactly when the map itself
is one. -/
theorem isEquivalenceBetween_univ_iff {C D : SSet.{u}} (F : C ⟶ D) :
    IsEquivalenceBetween F Set.univ Set.univ ↔ IsEquivalence F := by
  have hiso : ∀ X : SSet.{u}, IsIso (InfinityCat.fullSubcomplex X Set.univ).ι := fun X =>
    (Subfunctor.eq_top_iff_isIso _).1 (top_le_iff.1 fun _ _ _ v => Set.mem_univ _)
  have := hiso C
  have := hiso D
  let eC := asIso (InfinityCat.fullSubcomplex C Set.univ).ι
  let eD := asIso (InfinityCat.fullSubcomplex D Set.univ).ι
  constructor
  · rintro ⟨G, hG, hGe⟩
    have hsq : F = eC.inv ≫ G ≫ eD.hom := by
      rw [show G ≫ eD.hom = eC.hom ≫ F from hG, Iso.inv_hom_id_assoc]
    have := hGe.1
    have := hGe.2.1
    have := quasicategory_of_iso eC
    have := quasicategory_of_iso eD
    rw [hsq]
    exact (EquivalenceSanity.isEquivalence_of_iso eC.symm).comp
      (hGe.comp (EquivalenceSanity.isEquivalence_of_iso eD))
  · intro hF
    have := hF.1
    have := hF.2.1
    have := quasicategory_of_iso eC.symm
    have := quasicategory_of_iso eD.symm
    exact ⟨eC.hom ≫ F ≫ eD.inv, by simp [eC, eD],
      (EquivalenceSanity.isEquivalence_of_iso eC).comp
        (hF.comp (EquivalenceSanity.isEquivalence_of_iso eD.symm))⟩

/-- The two uniquely isomorphic objects of the codiscrete category restrict to an equivalence
with the point, although the map is no isomorphism. -/
theorem isEquivalenceBetween_codiscreteToPoint :
    IsEquivalenceBetween (nerveMap EquivalenceSanity.codiscreteToPoint) Set.univ Set.univ :=
  (isEquivalenceBetween_univ_iff _).2 EquivalenceSanity.isEquivalence_nerveMap_codiscreteToPoint

/-- Collapsing the interval to the point is surjective on objects, and restricts to no
equivalence. -/
theorem not_isEquivalenceBetween_interval_point (F : nerve (Fin 2) ⟶ nerve (Fin 1)) :
    ¬ IsEquivalenceBetween F Set.univ Set.univ := fun h =>
  EquivalenceSanity.not_isEquivalence_interval_point F ((isEquivalenceBetween_univ_iff F).1 h)

/-- Collapsing the interval to the point is no equivalence, but it restricts to one from the class
of either end to the point. -/
theorem isEquivalenceBetween_end_point (i : Fin 2) (F : nerve (Fin 2) ⟶ nerve (Fin 1)) :
    IsEquivalenceBetween F {v | nerveEquiv v = i} Set.univ ∧ ¬ IsEquivalence F := by
  refine ⟨?_, EquivalenceSanity.not_isEquivalence_interval_point F⟩
  let A := InfinityCat.fullSubcomplex (nerve (Fin 2)) {v | nerveEquiv v = i}
  let B := InfinityCat.fullSubcomplex (nerve (Fin 1)) Set.univ
  have hB : IsIso B.ι :=
    (Subfunctor.eq_top_iff_isIso _).1 (top_le_iff.1 fun _ _ _ v => Set.mem_univ _)
  have h₁ (n : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (Fin 1)).obj n) :=
    ⟨fun x y => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
      fun _ _ _ => Subsingleton.elim _ _⟩
  have h₂ (n : SimplexCategoryᵒᵖ) : Subsingleton ((A : SSet.{0}).obj n) := by
    have h (x : (A : SSet.{0}).obj n) (k) : x.1.obj k = i := x.2 (SimplexCategory.const _ _ k)
    exact ⟨fun x y => Subtype.ext <| CategoryTheory.Functor.ext
      (fun k => (h x k).trans (h y k).symm) fun _ _ _ => Subsingleton.elim _ _⟩
  have hF : IsIso (A.ι ≫ F) := by
    have (n : SimplexCategoryᵒᵖ) : IsIso ((A.ι ≫ F).app n) :=
      (isIso_iff_bijective _).2 ⟨Function.injective_of_subsingleton _,
        fun y => ⟨⟨(Functor.const _).obj i, fun _ => rfl⟩, Subsingleton.elim _ _⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have : Quasicategory (B : SSet.{0}) := quasicategory_of_iso (asIso B.ι).symm
  have : Quasicategory (A : SSet.{0}) := quasicategory_of_iso (asIso (A.ι ≫ F)).symm
  exact ⟨A.ι ≫ F ≫ inv B.ι, by simp [A, B],
    EquivalenceSanity.isEquivalence_of_iso (asIso (A.ι ≫ F) ≪≫ (asIso B.ι).symm)⟩

/-! ### The nerve of abelian groups -/

section Ab

/-- The functor from the homotopy category of a nerve to the category. -/
def toCat (D : Type u) [SmallCategory D] : hoFunctor.obj (nerve D) ⥤ D :=
  Truncated.HomotopyCategory.lift (fun x => nerveEquiv x) (fun e => nerve.homEquiv e)
    (fun x => nerve.homEquiv_id x) (fun h => nerve.homEquiv_comp h)

/-- Equivalent vertices of a nerve come from isomorphic objects. -/
theorem nonempty_iso_of_hoObj {D : Type u} [SmallCategory D] {a b : D}
    (h : Nonempty (hoObj (X := nerve D) (nerveEquiv.symm a) ≅
      hoObj (X := nerve D) (nerveEquiv.symm b))) :
    Nonempty (a ≅ b) :=
  ⟨eqToIso (Equiv.apply_symm_apply nerveEquiv a).symm ≪≫ (toCat D).mapIso h.some ≪≫
    eqToIso (Equiv.apply_symm_apply nerveEquiv b)⟩

/-- In abelian groups the zero group is a suspension of `ℤ`. -/
theorem isSuspension_int_zero :
    IsSuspension (nerve AbCat) (nerveEquiv.symm intObj) (nerveEquiv.symm NerveSquare.zeroObj) :=
  ⟨_, SuspensionSquareSanity.toZero_mem_suspensionDiagrams_not_mem_loopDiagrams.1,
    (SuspensionSquareSanity.squareCorner_square _).1,
    (SuspensionSquareSanity.squareCorner_square _).2.2.2⟩

/-- In abelian groups `ℤ` is not a suspension of anything. -/
theorem not_isSuspension_int (a : AbCat) :
    ¬ IsSuspension (nerve AbCat) (nerveEquiv.symm a) (nerveEquiv.symm intObj) := by
  rintro ⟨F, hF, h₀, h₁⟩
  exact not_isZero_Z1 (SuspensionSquareSanity.isZero_of_mem_suspensionDiagrams hF h₀ h₁)

/-- In abelian groups `ℤ[-1]` does not exist. -/
theorem not_isShift_neg_one_int (a : (nerve AbCat) _⦋0⦌) :
    ¬ IsShift (nerve AbCat) (-1) (nerveEquiv.symm intObj) a := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  rintro ⟨w, hw, e⟩
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
  obtain ⟨F, hF, h₀, h₁⟩ := hw
  exact not_isZero_Z1 ((SuspensionSquareSanity.isZero_of_mem_suspensionDiagrams hF h₀ h₁).of_iso
    (nonempty_iso_of_hoObj e).some.symm)

/-- The class of zero groups. -/
def zeros : Set ((nerve AbCat) _⦋0⦌) := {v | IsZero (nerveEquiv v)}

/-- In abelian groups `ℤ` has degree at least minus one, and not at least zero, for the class of
zero groups. -/
theorem int_connectiveFrom :
    nerveEquiv.symm intObj ∈ connectiveFrom (nerve AbCat) zeros (-1) ∧
      nerveEquiv.symm intObj ∉ connectiveFrom (nerve AbCat) zeros 0 := by
  refine ⟨⟨_, ?_, isShift_one_of_isSuspension isSuspension_int_zero⟩, ?_⟩
  · show IsZero _
    rw [Equiv.apply_symm_apply]
    exact isZero_zeroObj
  · rintro ⟨v, hv, e⟩
    obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective v
    replace hv : IsZero v := by simpa using (show IsZero (nerveEquiv (nerveEquiv.symm v)) from hv)
    exact not_isZero_Z1 (hv.of_iso (nonempty_iso_of_hoObj e).some.symm)

/-- In abelian groups `ℤ` has degree at most minus one for the class of zero groups, and not at
most one for any class: it is nobody's suspension. -/
theorem int_coconnectiveUpTo (Q : Set ((nerve AbCat) _⦋0⦌)) :
    nerveEquiv.symm intObj ∈ coconnectiveUpTo (nerve AbCat) zeros (-1) ∧
      nerveEquiv.symm intObj ∉ coconnectiveUpTo (nerve AbCat) Q 1 :=
  ⟨⟨_, show IsZero _ from (Equiv.apply_symm_apply nerveEquiv NerveSquare.zeroObj).symm ▸
      isZero_zeroObj, isShift_one_of_isSuspension isSuspension_int_zero⟩,
    fun ⟨v, _, e⟩ => not_isShift_neg_one_int v e⟩

/-- The zero group does not lie in the coconnective part determined by `ℤ`: it is a suspension of
`ℤ`, which has two endomorphisms. -/
theorem zero_notMem_rightOrthogonal :
    nerveEquiv.symm NerveSquare.zeroObj ∉
      rightOrthogonal (nerve AbCat) {nerveEquiv.symm intObj} := by
  intro h
  have hs := h _ rfl _ isSuspension_int_zero
  let v : (nerve AbCat) _⦋0⦌ := nerveEquiv.symm intObj
  let F : (intObj ⟶ intObj) → (hoObj v ⟶ hoObj v) := fun f =>
    Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated
  have hF : Function.Injective F := fun f g e => by
    have := congrArg ((toCat AbCat).map) e
    exact (nerve.homEquiv_edgeMk f).symm.trans
      (((Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _).symm.trans this).trans
        ((Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _).trans (nerve.homEquiv_edgeMk g)))
  have : Subsingleton (hoObj v ⟶ hoObj v) := hs
  have : Subsingleton (intObj ⟶ intObj) := hF.subsingleton
  exact not_isZero_Z1 ((IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _))

/-- `ℤ` lies in the coconnective part that it determines: it is not a suspension. -/
theorem int_mem_rightOrthogonal :
    nerveEquiv.symm intObj ∈ rightOrthogonal (nerve AbCat) {nerveEquiv.symm intObj} := by
  intro x _ y' hy'
  obtain ⟨y', rfl⟩ := nerveEquiv.symm.surjective y'
  exact absurd hy' (not_isSuspension_int y')

end Ab

/-! ### The derived category -/

section Derived

open DerivedInfinityCategory DerivedHo

section Shift

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w'} A]

/-- In the derived infinity-category the shift by `n` is the shift of complexes by `n`. -/
theorem isShift_derived_iff {n : ℤ} {x y : (derivedInfinityCategory A) _⦋0⦌} :
    IsShift (derivedInfinityCategory A) n x y ↔
      Nonempty (DerivedCategory.Q.obj (complexOf y) ≅
        (DerivedCategory.Q.obj (complexOf x))⟦n⟧) := by
  have key : ∀ (m : ℕ) {x y : (derivedInfinityCategory A) _⦋0⦌},
      IsIteratedSuspension (derivedInfinityCategory A) m x y →
        Nonempty (DerivedCategory.Q.obj (complexOf y) ≅
          (DerivedCategory.Q.obj (complexOf x))⟦(m : ℤ)⟧) := fun m => by
    induction m with
    | zero =>
      rintro x y ⟨e⟩
      exact ⟨(toDerivedObjIso y).symm ≪≫ (toDerived A).mapIso e.symm ≪≫ toDerivedObjIso x ≪≫
        ((shiftFunctorZero _ ℤ).app _).symm⟩
    | succ m ih =>
      rintro x y ⟨z, hz, h⟩
      have := quasicategory_derivedInfinityCategory A
      obtain ⟨w, hw, ⟨i⟩⟩ := exists_isSuspension_derived_iso x
      obtain ⟨j⟩ := nonempty_iso_of_isSuspension hz hw
      obtain ⟨e⟩ := ih h
      exact ⟨e ≪≫ (shiftFunctor _ (m : ℤ)).mapIso ((toDerivedObjIso z).symm ≪≫
        (toDerived A).mapIso j ≪≫ toDerivedObjIso w ≪≫ i) ≪≫
        ((shiftFunctorAdd' (DerivedCategory A) (1 : ℤ) (m : ℤ) _ (by push_cast; ring)).app _).symm⟩
  refine ⟨fun h => ?_, fun ⟨e⟩ => isShift_of_derived_iso e⟩
  match n, h with
  | .ofNat m, h => exact key m h
  | .negSucc m, h =>
    obtain ⟨e⟩ := key (m + 1) h
    exact ⟨((shiftFunctorCompIsoId (DerivedCategory A) ((m + 1 : ℕ) : ℤ) (Int.negSucc m)
      (by omega)).app _).symm ≪≫ (shiftFunctor _ (Int.negSucc m)).mapIso e.symm⟩

/-- In the derived infinity-category the suspension is the shift of complexes by one. -/
theorem isSuspension_derived_iff {x y : (derivedInfinityCategory A) _⦋0⦌} :
    IsSuspension (derivedInfinityCategory A) x y ↔
      Nonempty (DerivedCategory.Q.obj (complexOf y) ≅
        (DerivedCategory.Q.obj (complexOf x))⟦(1 : ℤ)⟧) :=
  have := quasicategory_derivedInfinityCategory A
  isShift_one_iff.symm.trans isShift_derived_iff

end Shift

/-- Suspension raises homological degrees by one. -/
theorem nonempty_homology_iso_of_isSuspension {A : Type u} [Category.{v} A] [Abelian A]
    {x y : (derivedInfinityCategory A) _⦋0⦌} (h : IsSuspension (derivedInfinityCategory A) x y)
    (n : ℤ) :
    Nonempty ((derivedUnderlying A y).homology (n + 1) ≅ (derivedUnderlying A x).homology n) := by
  let := HasDerivedCategory.standard A
  obtain ⟨e⟩ := isSuspension_derived_iff.1 h
  let H := DerivedCategory.homologyFunctor A 0
  exact ⟨(homologyReindexIso _ (-(n + 1)) (n + 1) (neg_neg _)).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors A (-(n + 1))).app _).symm ≪≫
    (DerivedCategory.homologyFunctor A (-(n + 1))).mapIso e ≪≫
    (H.shiftIso 1 (-(n + 1)) (-n) (by ring)).app _ ≪≫
    (DerivedCategory.homologyFunctorFactors A (-n)).app _ ≪≫
    homologyReindexIso _ (-n) n (neg_neg _)⟩

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- In the derived infinity-category of `A` the objects of degree at least `n`, for the class of
complexes without homology in negative degrees, are the complexes without homology below `n`. -/
theorem connectiveFrom_derived (n : ℤ) :
    connectiveFrom (derivedInfinityCategory A) (derivedGE A 0) n = derivedGE A n := by
  ext x
  rw [mem_derivedGE_iff x n (-n) rfl, ← RightCompleteness.mem_connectiveFrom_iff
    (hasConeCofibres_derived A) (isStableCategory_derivedInfinityCategory A), neg_neg]

/-- In the derived infinity-category of `A` the objects of degree at most `n`, for the class of
complexes without homology in positive degrees, are the complexes without homology above `n`. -/
theorem coconnectiveUpTo_derived (n : ℤ) :
    coconnectiveUpTo (derivedInfinityCategory A) (derivedLE A 0) n = derivedLE A n := by
  ext x
  rw [mem_derivedLE_iff x n (-n) rfl, ← RightCompleteness.mem_coconnectiveUpTo_iff
    (hasConeCofibres_derived A) (isStableCategory_derivedInfinityCategory A), neg_neg]

variable [IsGrothendieckAbelian.{w} A]

/-- The complexes without homology in negative degrees and those without homology in positive
degrees form a t-structure on the derived infinity-category. -/
theorem isTStructure_derived :
    IsTStructure (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) :=
  InfinityCat.isTStructure_derived.{w} A (isStableCategory_derivedInfinityCategory A)
    (hasConeCofibres_derived A)

/-- The complexes without homology in negative degrees determine those without homology in positive
degrees. -/
theorem rightOrthogonal_derived :
    rightOrthogonal (derivedInfinityCategory A) (derivedGE A 0) = derivedLE A 0 :=
  rightOrthogonal_eq (isTStructure_derived.{w} A)

variable {A}

/-- The identity of the derived infinity-category of `A` is t-exact between two shifts of the
standard t-structure only if they are the same, when `A` is not zero. -/
theorem isTExact_id_derived_iff {X : A} (hX : ¬ IsZero X) (m n : ℤ) :
    IsTExact (𝟙 (derivedInfinityCategory A)) (derivedGE A m) (derivedLE A m) (derivedGE A n)
      (derivedLE A n) ↔ m = n := by
  constructor
  · intro h
    obtain ⟨x, ⟨hx, hx'⟩, ⟨e⟩⟩ := exists_single_vertex.{w} X m
    have key : ∀ j, IsZero ((derivedUnderlying A x).homology j) → j ≠ m := by
      rintro j hj rfl
      exact hX (hj.of_iso e.symm)
    have h₁ := h.1 x hx
    have h₂ := h.2 x hx'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key m (h₁ m hlt) rfl
    · exact key m (h₂ m hlt) rfl
  · rintro rfl
    exact isTExact_id _ _

/-- The suspension of the derived infinity-category of `A` is t-exact from the standard t-structure
to its shift by `n` only for `n = 1`, when `A` is not zero. -/
theorem isTExact_suspension_derived_iff {X : A} (hX : ¬ IsZero X)
    {S L : derivedInfinityCategory A ⟶ derivedInfinityCategory A}
    (hS : AreShiftFunctors (derivedInfinityCategory A) S L) (n : ℤ) :
    IsTExact S (derivedGE A 0) (derivedLE A 0) (derivedGE A n) (derivedLE A n) ↔ n = 1 := by
  constructor
  · intro h
    obtain ⟨x, ⟨hx, hx'⟩, ⟨e⟩⟩ := exists_single_vertex.{w} X 0
    obtain ⟨e'⟩ :=
      nonempty_homology_iso_of_isSuspension (isSuspension_app_of_areShiftFunctors hS x) 0
    by_contra hne
    refine hX (IsZero.of_iso ?_ (e'.trans e).symm)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h.2 x hx' _ hlt
    · exact h.1 x hx _ hlt
  · rintro rfl
    have := isTExact_suspension (P := derivedGE A 0) (Q := derivedLE A 0) hS
    rwa [connectiveFrom_derived, coconnectiveUpTo_derived] at this

omit [IsGrothendieckAbelian.{w} A] in
/-- Suspension raises the degree of an object with homology in one degree alone. -/
theorem mem_degree_iff_of_isSuspension {x y : (derivedInfinityCategory A) _⦋0⦌}
    (h : IsSuspension (derivedInfinityCategory A) x y) (n : ℤ) :
    x ∈ derivedGE A n ∩ derivedLE A n ↔ y ∈ derivedGE A (n + 1) ∩ derivedLE A (n + 1) := by
  have e := fun j => (nonempty_homology_iso_of_isSuspension h j).some
  refine ⟨fun hx => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun hy => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (hx.1 j (by omega)).of_iso (e j)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact (hx.2 j (by omega)).of_iso (e j)
  · exact (hy.1 (i + 1) (by omega)).of_iso (e i).symm
  · exact (hy.2 (i + 1) (by omega)).of_iso (e i).symm

omit [IsGrothendieckAbelian.{w} A] in
/-- Let `x` have homology `X` in degree zero alone and `y` homology `Y` in degree one alone. Then
`y` lies in the coconnective part determined by `x` exactly when `A` has only the zero map from `X`
to `Y`. -/
theorem mem_rightOrthogonal_singleton_iff {x y : (derivedInfinityCategory A) _⦋0⦌}
    (hx : x ∈ derivedGE A 0 ∩ derivedLE A 0) (hy : y ∈ derivedGE A 1 ∩ derivedLE A 1) :
    y ∈ rightOrthogonal (derivedInfinityCategory A) {x} ↔
      Subsingleton ((derivedUnderlying A x).homology 0 ⟶ (derivedUnderlying A y).homology 1) := by
  have hC := isStableCategory_derivedInfinityCategory A
  obtain ⟨y', h⟩ := exists_isSuspension_to hC y
  obtain ⟨e⟩ := nonempty_homology_iso_of_isSuspension h 0
  obtain ⟨a⟩ := MainEquivalence.nonempty_hom_equiv_homology hx
    ((mem_degree_iff_of_isSuspension h 0).2 (by rwa [zero_add]))
  rw [mem_rightOrthogonal_iff_of_isSuspension hC h]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact (a.trans (Iso.homCongr (Iso.refl _) e.symm)).subsingleton_congr

/-! ### The derived category of a ring -/

/-- Restriction of scalars along a flat map of rings is an exact functor of derived
infinity-categories and is t-exact. -/
theorem exists_isTExact_restrictScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.Flat) :
    ∃ F : derivedInfinityCategory (ModuleCat.{u} S) ⟶ derivedInfinityCategory (ModuleCat.{u} R),
      (∀ x, derivedUnderlying _ (F.app _ x) =
        ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (derivedUnderlying _ x)) ∧
      InfinityCat.IsRightExact F ∧
        IsTExact F (derivedGE (ModuleCat.{u} S) 0) (derivedLE (ModuleCat.{u} S) 0)
          (derivedGE (ModuleCat.{u} R) 0) (derivedLE (ModuleCat.{u} R) 0) :=
  FurtherNotions.StableExample.exists_isTExact_restrictScalars f hf

/-- In the derived infinity-category of a ring `R` the coconnective part determined by `R`, placed
in degree zero, consists of the complexes without homology in degree one. -/
theorem exists_rightOrthogonal_free (R : Type u) [Ring R] :
    ∃ x ∈ derivedGE (ModuleCat.{u} R) 0 ∩ derivedLE (ModuleCat.{u} R) 0,
      Nonempty ((derivedUnderlying _ x).homology 0 ≅ ModuleCat.of R R) ∧
        rightOrthogonal (derivedInfinityCategory (ModuleCat.{u} R)) {x} =
          {y | IsZero ((derivedUnderlying _ y).homology 1)} := by
  obtain ⟨x, i, hi⟩ := exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))
  have h := homology_of_quasiIso_single neg_zero i
  refine ⟨x, h.1, h.2, Set.ext fun y => ?_⟩
  have key : ∀ y', IsSuspension (derivedInfinityCategory (ModuleCat.{u} R)) y' y →
      (Subsingleton (hoObj x ⟶ hoObj y') ↔ IsZero ((derivedUnderlying _ y).homology 1)) := by
    intro y' hy'
    obtain ⟨e⟩ := nonempty_homology_iso_of_isSuspension hy' 0
    rw [FurtherNotions.StableExample.subsingleton_hom_free_iff i y']
    exact ((homologyReindexIso _ 0 0 neg_zero) ≪≫ e.symm).isZero_iff
  constructor
  · intro hy
    obtain ⟨y', hy'⟩ := exists_isSuspension_to
      (isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)) y
    exact (key y' hy').1 (hy x rfl y' hy')
  · rintro hy _ rfl y' hy'
    exact (key y' hy').2 hy

/-- In the derived infinity-category of a ring the complexes without homology above a degree are
closed under filtered colimits. -/
theorem isClosedUnderFilteredColimits_derivedLE (R : Type u) [Ring R] (n : ℤ) :
    IsClosedUnderFilteredColimits.{u} (derivedInfinityCategory (ModuleCat.{u} R))
      (derivedLE (ModuleCat.{u} R) n) :=
  FurtherNotions.StableExample.isClosedUnderFilteredColimits_derivedLE R n

/-- In the derived infinity-category of a nonzero ring the compact objects are not closed under
filtered colimits: every complex is a filtered colimit of compact ones. -/
theorem not_isClosedUnderFilteredColimits_compact (R : Type u) [Ring R] [Nontrivial R] :
    ¬ IsClosedUnderFilteredColimits.{u} (derivedInfinityCategory (ModuleCat.{u} R))
      {x | SSet.IsCardinalCompact.{u} Cardinal.aleph0 x} :=
  FurtherNotions.StableExample.not_isClosedUnderFilteredColimits_compact R

end Derived

end InfinityCat.TStructureSanity

end
