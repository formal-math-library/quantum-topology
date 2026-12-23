import Canon.CobordismGeneral.FramedFunctions.Proofs.Adapted
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Euclidean families of labelled functions

The analytic core of framed functions is a statement on functions of `n` real variables depending
continuously on a point of a simplex, with a covector as label and the coordinate flag: if over an
open set of parameters the critical points in a domain form a proper family, then a small compactly
supported change puts those over a compact set of parameters in position and keeps in position
those in a closed set.  This file fixes the setting, the changes that are allowed and the
statements of the stages from which the core follows by recursion on the number of variables.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.IsSetting`: the families considered.
* `CobordismGeneral.FramedFunctions.Euclidean.IsSmallChange`: the changes allowed.
* `CobordismGeneral.FramedFunctions.Euclidean.Core`: the core statement.
* `CobordismGeneral.FramedFunctions.Euclidean.AxisStage`, `LipsStage`, `CellStage`: the stages.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.IsSetting.change`: changes keep the setting.
* `CobordismGeneral.FramedFunctions.Euclidean.IsSmallChange.trans`: changes compose.
* `CobordismGeneral.FramedFunctions.Euclidean.core_zero`: the core without variables.
* `CobordismGeneral.FramedFunctions.Euclidean.isPositionedAt_one_iff_isGoodJet`: the first level.
-/

open Set Filter Canon.Bordism
open CobordismLow.DimensionTwo (IsGoodJet)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ}

/-- A point of `n` real variables with a parameter in a simplex. -/
abbrev Point (n l : ℕ) : Type := (Fin n → ℝ) × stdSimplex ℝ (Fin (l + 1))

/-- The labels: covectors at each point. -/
abbrev Label (n l : ℕ) : Type := Point n l → (Fin n → ℝ) →L[ℝ] ℝ

/-- The Hessian, the third derivative and the label at a point. -/
def jetAt (f : Point n l → ℝ) (ω : Label n l) (q : Point n l) : FlagJet n :=
  (fibreDeriv (fibreDeriv f) q, fibreDeriv (fibreDeriv (fibreDeriv f)) q, ω q)

/-- The first `m` levels are in position at a point. -/
def IsPositionedAt (f : Point n l → ℝ) (ω : Label n l) (m : ℕ) (q : Point n l) : Prop :=
  IsInPosition (fibreDeriv (fibreDeriv f) q) (fibreDeriv (fibreDeriv (fibreDeriv f)) q) (ω q) m

/-- The critical points in a domain. -/
def criticalOn (f : Point n l → ℝ) (U : Set (Point n l)) : Set (Point n l) :=
  {q | q ∈ U ∧ fibreDeriv f q = 0}

/-- Where the first vector is orthogonal to a level of the flag, the Hessian is positive on the
vectors of that level without first coordinate. -/
def IsExcludedAt (f : Point (n + 1) l → ℝ) (q : Point (n + 1) l) : Prop :=
  ∀ j ≤ n + 1, 1 ≤ j →
    (∀ v ∈ flag (n + 1) j, fibreDeriv (fibreDeriv f) q (Pi.single 0 1) v = 0) →
      ∀ u ∈ flag (n + 1) j, u 0 = 0 → u ≠ 0 → 0 < fibreDeriv (fibreDeriv f) q u u

/-- A labelled family on a domain over an open set of parameters, smooth along the variables,
inside the simplex, whose critical points are proper over these parameters. -/
structure IsSetting (f : Point n l → ℝ) (ω : Label n l) (U : Set (Point n l))
    (O : Set (stdSimplex ℝ (Fin (l + 1)))) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The parameters form an open set. -/
  isOpen_params : IsOpen O
  /-- The parameters are inside the simplex. -/
  interior_params : ∀ s ∈ O, ∀ j, s j ≠ 0
  /-- The family is smooth along the variables. -/
  smooth : IsSmoothAlongFibres f U
  /-- The label is continuous. -/
  continuous_label : ContinuousOn ω U
  /-- The critical points over a compact set of parameters form a compact set. -/
  proper : ∀ K ⊆ O, IsCompact K → IsCompact (criticalOn f U ∩ Prod.snd ⁻¹' K)

/-- A change of a family and its label, small with its derivative along the variables and zero
outside a compact part of the domain over the given parameters. -/
structure IsSmallChange (U : Set (Point n l)) (O : Set (stdSimplex ℝ (Fin (l + 1))))
    (h : Point n l → ℝ) (dω : Label n l) (ε : ℝ) : Prop where
  /-- The change is smooth along the variables. -/
  smooth : IsSmoothAlongFibres h univ
  /-- The change of the label is continuous. -/
  continuous_label : Continuous dω
  /-- The support is compact in the domain over the parameters. -/
  exists_support : ∃ Z, IsCompact Z ∧ Z ⊆ U ∩ Prod.snd ⁻¹' O ∧ ∀ q ∉ Z, h q = 0 ∧ dω q = 0
  /-- The change and its derivative are small. -/
  small : ∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε

/-- **The core statement.** A small change puts the critical points over a compact set of
parameters in position and keeps those of a closed set in position. -/
def Core (n : ℕ) : Prop :=
  ∀ (l : ℕ) (f : Point n l → ℝ) (ω : Label n l) (U : Set (Point n l))
    (O : Set (stdSimplex ℝ (Fin (l + 1)))), IsSetting f ω U O →
    ∀ T : Set (Point n l), IsClosed T →
    (∀ q ∈ criticalOn f U, q ∈ T → IsPositionedAt f ω n q) →
    ∀ K : Set (stdSimplex ℝ (Fin (l + 1))), IsCompact K → K ⊆ O → ∀ ε > 0,
    ∃ (h : Point n l → ℝ) (dω : Label n l), IsSmallChange U O h dω ε ∧
      ∀ q ∈ criticalOn (f + h) U, q ∈ T ∨ q.2 ∈ K → IsPositionedAt (f + h) (ω + dω) n q

/-- **The stage along the first axis.** A small change puts the first level in position at the
critical points over a compact set of parameters and keeps it in position on a closed set. -/
def AxisStage (n : ℕ) : Prop :=
  ∀ (l : ℕ) (f : Point (n + 1) l → ℝ) (ω : Label (n + 1) l) (U : Set (Point (n + 1) l))
    (O : Set (stdSimplex ℝ (Fin (l + 1)))), IsSetting f ω U O →
    ∀ T : Set (Point (n + 1) l), IsClosed T →
    (∀ q ∈ criticalOn f U, q ∈ T → IsPositionedAt f ω 1 q) →
    ∀ K : Set (stdSimplex ℝ (Fin (l + 1))), IsCompact K → K ⊆ O → ∀ ε > 0,
    ∃ (h : Point (n + 1) l → ℝ) (dω : Label (n + 1) l), IsSmallChange U O h dω ε ∧
      ∀ q ∈ criticalOn (f + h) U, q ∈ T ∨ q.2 ∈ K → IsPositionedAt (f + h) (ω + dω) 1 q

/-- **The stage at the lips.** On a closed set where the first level is in position at the
critical points and, off a compact set of parameters, none of them has an excluded jet, a small
change keeps the first level in position and leaves no excluded jet at all. -/
def LipsStage (n : ℕ) : Prop :=
  ∀ (l : ℕ) (f : Point (n + 1) l → ℝ) (ω : Label (n + 1) l) (U : Set (Point (n + 1) l))
    (O : Set (stdSimplex ℝ (Fin (l + 1)))), IsSetting f ω U O →
    ∀ T : Set (Point (n + 1) l), IsClosed T →
    ∀ K : Set (stdSimplex ℝ (Fin (l + 1))), IsCompact K → K ⊆ O →
    (∀ q ∈ criticalOn f U, q ∈ T → IsPositionedAt f ω 1 q) →
    (∀ q ∈ criticalOn f U, q ∈ T → q.2 ∉ K → IsExcludedAt f q) → ∀ ε > 0,
    ∃ (h : Point (n + 1) l → ℝ) (dω : Label (n + 1) l), IsSmallChange U O h dω ε ∧
      ∀ q ∈ criticalOn (f + h) U, q ∈ T →
        IsPositionedAt (f + h) (ω + dω) 1 q ∧ IsExcludedAt (f + h) q

set_option maxSynthPendingDepth 3 in
/-- **Small cells.** A small change of the family alone keeps an open condition on the jets at
the points of a compact set and confines the critical points over a compact set of parameters to
finitely many products of an open set of variables, whose frontier they avoid, with an open set of
parameters, each product inside a given open set. -/
def CellStage (n : ℕ) : Prop :=
  ∀ (l : ℕ) (f : Point n l → ℝ) (ω : Label n l) (U : Set (Point n l))
    (O : Set (stdSimplex ℝ (Fin (l + 1)))), IsSetting f ω U O →
    ∀ W : Set (Point n l × FlagJet n), IsOpen W →
    ∀ C : Set (Point n l), IsCompact C → C ⊆ U → (∀ q ∈ C, (q, jetAt f ω q) ∈ W) →
    ∀ K : Set (stdSimplex ℝ (Fin (l + 1))), IsCompact K → K ⊆ O →
    ∀ 𝒱 : Set (Set (Point n l)), (∀ V ∈ 𝒱, IsOpen V) →
    criticalOn f U ∩ Prod.snd ⁻¹' K ⊆ ⋃₀ 𝒱 → ∀ ε > 0,
    ∃ h : Point n l → ℝ, IsSmallChange U O h 0 ε ∧
      (∀ q ∈ C, (q, jetAt (f + h) ω q) ∈ W) ∧
      ∃ (k : ℕ) (A : Fin k → Set (Fin n → ℝ)) (B L : Fin k → Set (stdSimplex ℝ (Fin (l + 1)))),
        (∀ i, IsOpen (A i) ∧ IsCompact (closure (A i)) ∧ IsOpen (B i) ∧ IsCompact (L i) ∧
          L i ⊆ B i ∧ closure (B i) ⊆ O ∧
          (∃ V ∈ 𝒱, closure (A i) ×ˢ closure (B i) ⊆ U ∩ V) ∧
          Disjoint (criticalOn (f + h) U) (frontier (A i) ×ˢ closure (B i))) ∧
        criticalOn (f + h) U ∩ Prod.snd ⁻¹' K ⊆ ⋃ i, A i ×ˢ L i

variable {f : Point n l → ℝ} {ω : Label n l} {U : Set (Point n l)}
  {O : Set (stdSimplex ℝ (Fin (l + 1)))} {h : Point n l → ℝ} {dω : Label n l} {ε : ℝ}

/-- The derivatives of a family are unchanged at the points near which a change vanishes. -/
theorem fibreDeriv_add_of_eventuallyEq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f h : Point n l → F} {q : Point n l} (hq : h =ᶠ[𝓝 q] 0) :
    fibreDeriv (f + h) =ᶠ[𝓝 q] fibreDeriv f := by
  filter_upwards [eventually_eventually_nhds.2 hq] with p hp
  have he : (fun e ↦ (f + h) (e, p.2)) =ᶠ[𝓝 p.1] fun e ↦ f (e, p.2) :=
    ((Continuous.prodMk_left p.2).tendsto p.1).eventually hp |>.mono fun e he ↦ by
      simp only [Pi.add_apply, he, Pi.zero_apply, add_zero]
  exact he.fderiv_eq

/-- Jets at a point depend on the function near it and the label at it only. -/
theorem jetAt_congr {f f' : Point n l → ℝ} {ω ω' : Label n l} {q : Point n l}
    (hf : f =ᶠ[𝓝 q] f') (hω : ω q = ω' q) :
    fibreDeriv f q = fibreDeriv f' q ∧ jetAt f ω q = jetAt f' ω' q := by
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : Point n l → F}
      {q : Point n l}, a =ᶠ[𝓝 q] b → fibreDeriv a =ᶠ[𝓝 q] fibreDeriv b :=
    fun {F _ _ a b q} hab ↦ by
      filter_upwards [eventually_eventually_nhds.2 hab] with p hp
      exact Filter.EventuallyEq.fderiv_eq (((Continuous.prodMk_left p.2).tendsto p.1).eventually hp)
  have h₁ := hd hf
  exact ⟨h₁.eq_of_nhds,
    Prod.ext (hd h₁).eq_of_nhds (Prod.ext (hd (hd h₁)).eq_of_nhds hω)⟩

/-- Position is read on the jet. -/
theorem isPositionedAt_congr {f f' : Point n l → ℝ} {ω ω' : Label n l} {q : Point n l} {m : ℕ}
    (h : jetAt f' ω' q = jetAt f ω q) : IsPositionedAt f' ω' m q ↔ IsPositionedAt f ω m q := by
  change IsInPosition (jetAt f' ω' q).1 (jetAt f' ω' q).2.1 (jetAt f' ω' q).2.2 m ↔ _
  rw [h]
  rfl

/-- The jets are unchanged near the points off the support of a change. -/
theorem jetAt_add_of_eventuallyEq {q : Point n l} (hq : h =ᶠ[𝓝 q] 0) (hdω : dω q = 0) :
    jetAt (f + h) (ω + dω) q = jetAt f ω q :=
  (jetAt_congr (hq.mono fun p hp ↦ by simp [hp]) (by simp [hdω])).2

/-- Off a closed set off which a change vanishes, critical points and their jets are the old
ones. -/
theorem mem_criticalOn_and_jetAt_of_notMem {Z : Set (Point n l)} (hZ : IsClosed Z)
    (h0 : ∀ q ∉ Z, h q = 0) {q : Point n l} (hdω : dω q = 0) (hq : q ∈ criticalOn (f + h) U)
    (hqZ : q ∉ Z) : q ∈ criticalOn f U ∧ jetAt (f + h) (ω + dω) q = jetAt f ω q :=
  have hev : h =ᶠ[𝓝 q] 0 := (hZ.isOpen_compl.eventually_mem hqZ).mono fun p hp ↦ h0 p hp
  ⟨⟨hq.1, (fibreDeriv_add_of_eventuallyEq hev).eq_of_nhds.symm.trans hq.2⟩,
    jetAt_add_of_eventuallyEq hev hdω⟩

namespace IsSmallChange

/-- No change. -/
theorem zero (hε : 0 ≤ ε) : IsSmallChange U O (0 : Point n l → ℝ) 0 ε where
  smooth := IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ (0 : ℝ)) contDiff_const
  continuous_label := continuous_const
  exists_support := ⟨∅, isCompact_empty, empty_subset _, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  small q := by
    have : fibreDeriv (0 : Point n l → ℝ) q = 0 := fderiv_const_apply (0 : ℝ)
    simp [this, hε]

/-- A larger domain, more parameters and a larger bound. -/
theorem mono (hc : IsSmallChange U O h dω ε) {U' : Set (Point n l)}
    {O' : Set (stdSimplex ℝ (Fin (l + 1)))} {ε' : ℝ} (hU : U ∩ Prod.snd ⁻¹' O ⊆ U')
    (hO : O ⊆ O') (hε : ε ≤ ε') : IsSmallChange U' O' h dω ε' where
  smooth := hc.smooth
  continuous_label := hc.continuous_label
  exists_support := by
    obtain ⟨Z, hZ, hZU, h0⟩ := hc.exists_support
    exact ⟨Z, hZ, fun q hq ↦ ⟨hU (hZU hq), hO (hZU hq).2⟩, h0⟩
  small q := ⟨(hc.small q).1.trans hε, (hc.small q).2.trans hε⟩

/-- **Changes compose.** -/
theorem trans (hc : IsSmallChange U O h dω ε) {h' : Point n l → ℝ} {dω' : Label n l} {ε' : ℝ}
    (hc' : IsSmallChange U O h' dω' ε') : IsSmallChange U O (h + h') (dω + dω') (ε + ε') where
  smooth := hc.smooth.add hc'.smooth
  continuous_label := hc.continuous_label.add hc'.continuous_label
  exists_support := by
    obtain ⟨Z, hZ, hZU, h0⟩ := hc.exists_support
    obtain ⟨Z', hZ', hZU', h0'⟩ := hc'.exists_support
    refine ⟨Z ∪ Z', hZ.union hZ', union_subset hZU hZU', fun q hq ↦ ?_⟩
    rw [mem_union, not_or] at hq
    simp [h0 q hq.1, h0' q hq.2]
  small q := by
    refine ⟨(abs_add_le _ _).trans (add_le_add (hc.small q).1 (hc'.small q).1), ?_⟩
    have he : fibreDeriv (h + h') q = fibreDeriv h q + fibreDeriv h' q :=
      ((hc.smooth.hasFDerivAt (mem_univ q)).add (hc'.smooth.hasFDerivAt (mem_univ q))).fderiv
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (hc.small q).2 (hc'.small q).2)

end IsSmallChange

set_option maxSynthPendingDepth 3 in
/-- The jets are continuous in a setting. -/
theorem IsSetting.continuousOn_jetAt (hs : IsSetting f ω U O) : ContinuousOn (jetAt f ω) U :=
  ((hs.smooth.fibreDeriv hs.isOpen).fibreDeriv hs.isOpen).continuousOn.prodMk
    ((((hs.smooth.fibreDeriv hs.isOpen).fibreDeriv hs.isOpen).fibreDeriv
      hs.isOpen).continuousOn.prodMk hs.continuous_label)

/-- **A change keeps the setting.** -/
theorem IsSetting.change (hs : IsSetting f ω U O) (hc : IsSmallChange U O h dω ε) :
    IsSetting (f + h) (ω + dω) U O where
  isOpen := hs.isOpen
  isOpen_params := hs.isOpen_params
  interior_params := hs.interior_params
  smooth := hs.smooth.add (hc.smooth.mono (subset_univ _))
  continuous_label := hs.continuous_label.add hc.continuous_label.continuousOn
  proper K hKO hK := by
    obtain ⟨Z, hZ, hZU, h0⟩ := hc.exists_support
    have hcont : ContinuousOn (fibreDeriv (f + h)) U :=
      ((hs.smooth.add (hc.smooth.mono (subset_univ _))).fibreDeriv hs.isOpen).continuousOn
    have hzero : IsClosed {q | q ∈ Z ∧ fibreDeriv (f + h) q = 0} := by
      simpa [preimage, inter_def] using
        (hcont.mono fun q hq ↦ (hZU hq).1).preimage_isClosed_of_isClosed hZ.isClosed
          (isClosed_singleton (x := (0 : (Fin n → ℝ) →L[ℝ] ℝ)))
    have hoff : ∀ q ∉ Z, fibreDeriv (f + h) q = fibreDeriv f q := fun q hq ↦
      (fibreDeriv_add_of_eventuallyEq ((hZ.isClosed.isOpen_compl.eventually_mem hq).mono
        fun p hp ↦ (h0 p hp).1)).eq_of_nhds
    have key : criticalOn (f + h) U ∩ Prod.snd ⁻¹' K =
        (criticalOn f U ∩ Prod.snd ⁻¹' K) \ interior Z ∪
          {q | q ∈ Z ∧ fibreDeriv (f + h) q = 0} ∩ Prod.snd ⁻¹' K := by
      ext q
      by_cases hq : q ∈ Z
      · refine ⟨fun hq' ↦ .inr ⟨⟨hq, hq'.1.2⟩, hq'.2⟩, ?_⟩
        rintro (⟨⟨⟨hqU, hd⟩, hqK⟩, hqi⟩ | ⟨⟨-, hd⟩, hqK⟩)
        · have hcl : q ∈ closure Zᶜ := by rwa [closure_compl]
          refine ⟨⟨hqU, ?_⟩, hqK⟩
          have hc₀ : ContinuousAt (fun p ↦ fibreDeriv (f + h) p - fibreDeriv f p) q :=
            ((hcont.sub (hs.smooth.fibreDeriv hs.isOpen).continuousOn).continuousAt
              (hs.isOpen.mem_nhds hqU))
          have hz := hc₀.continuousWithinAt.mem_closure hcl
            (t := {0}) fun p hp ↦ sub_eq_zero.2 (hoff p hp)
          rw [closure_singleton, mem_singleton_iff, hd, sub_zero] at hz
          exact hz
        · exact ⟨⟨(hZU hq).1, hd⟩, hqK⟩
      · have hqi : q ∉ interior Z := fun h ↦ hq (interior_subset h)
        simp [criticalOn, hoff q hq, hq, hqi]
    rw [key]
    exact ((hs.proper K hKO hK).diff isOpen_interior).union
      ((hZ.of_isClosed_subset hzero fun q hq ↦ hq.1).inter_right
        (hK.isClosed.preimage continuous_snd))

/-- Without variables every critical point is in position. -/
theorem core_zero : Core 0 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hε ↦
  ⟨0, 0, IsSmallChange.zero hε.le, fun _ _ _ ↦ isInPosition_zero⟩

/-- The first level is in position exactly when the jet along the first vector is good. -/
theorem isPositionedAt_one_iff_isGoodJet {f : Point (n + 1) l → ℝ} {ω : Label (n + 1) l}
    {q : Point (n + 1) l} :
    IsPositionedAt f ω 1 q ↔ IsGoodJet 0
      (fibreDeriv (fibreDeriv f) q (Pi.single 0 1) (Pi.single 0 1))
      (fibreDeriv (fibreDeriv (fibreDeriv f)) q (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1))
      (ω q (Pi.single 0 1)) := by
  let e : Fin (n + 1) → ℝ := Pi.single 0 1
  have he : IsPivot (fibreDeriv (fibreDeriv f) q) ((0 : Fin (n + 1)) : ℕ) e :=
    ⟨fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by simp [h] at hi) 1, fun v hv ↦ by simp
      [eq_zero_of_mem_flag_zero hv]⟩
  rw [IsPositionedAt, isInPosition_succ, and_iff_right isInPosition_zero]
  exact isFlagStep_iff_isGoodJet (j := (0 : Fin (n + 1)))
    (fun y hy _ ↦ eq_zero_of_mem_flag_zero hy) he (by simp)

end CobordismGeneral.FramedFunctions.Euclidean
