import Canon.FoamCategories.Webster.Functors
import Canon.FoamCategories.Webster.Braiding.Sanity
import Canon.FoamCategories.Webster.DerivedCategory.Sanity
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.FloerLinks.Webster.Slices
import Canon.Lemmas.FoamCategories.Webster.EmptyCup
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.FoamCategories.Webster.ScalarTensor
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.CupSlice
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.FundamentalUnknot
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.KeepsZero
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.TrivialUnknot
import Canon.Lemmas.KhovanovStudies.WebsterLabels.CupCapEnds

/-!
# Tests for the functors of diagrams of tangles

* For `𝔰𝔩₃` the fundamental weights are exchanged at a downward end and kept at an upward one; for
  `𝔰𝔩₄` the coefficients are reversed, and in type `B₂` every weight is its own dual.
* A functor isomorphic to that of a diagram is one, stacked diagrams give composites, the
  diagram without slices gives exactly the functors isomorphic to the identity, and a single
  positive crossing exactly those isomorphic to functors of positive crossings.
* At every cup and cap the labels are `c`, `c*` when the left end runs upward and `c*`, `c` when
  it runs downward, so always a weight and its dual, with the black strands and shifts of `c`;
  for `𝔰𝔩₃` and `ω₁` both orientations let out the strands `α₁`, `α₂`.
* Reading every strand of a diagram backwards, with the dual colours, gives the same functors, so
  the two functors of counterclockwise cups and caps are those of clockwise ones of the dual colour.
* The diagram of one cup of any colour and a crossing of strands with the colours `0`, `1` have
  functors, and for one letter and
  the colour `1` the diagram of one cup, in either orientation, sends the ground field
  to cohomology in homological degree `1` and internal degree `-D d_i`: the coevaluation.
* On `𝒱^∅` the shift `[1]` is not the functor of the empty diagram, the cup without its shift is
  not the functor of a cup, and no diagram has the constant functor at the ground field, so that
  this predicate tells functors apart. Any two functors of one diagram are isomorphic.
* One cap of the trivial colour carries no shift: the ground field stays in degree `(0, 0)`.
* The unknot of the colour `1` of one letter, as for `𝔰𝔩₂`, has a functor in both orientations,
  and its value at the ground field is one-dimensional in the bidegrees `(1, -D d_i)` and
  `(-1, D d_i)` and zero in all others.
* The unknot of the trivial colour sends the ground field to cohomology in degree `(0, 0)` and to
  none in other homological degrees.
-/

namespace FoamCat.WebsterFunctorsSanity

universe u v

open CategoryTheory Limits KLR KLR.CupCap QuantumGroup Webster
open TensorProductAlgebra (regularZero)

/-- For `𝔰𝔩₃` and the word `(1, 2, 1)` an upward end keeps the weight `ω₁` and a downward one
gets `ω₂ = ω₁*`. -/
theorem labels_sl3 :
    labels (CartanDatum.typeA 2) [0, 1, 0] ![(![1, 0], true), (![1, 0], false)] =
      ![![1, 0], ![0, 1]] := by
  decide

/-- For `𝔰𝔩₄` the dual weight reverses the coefficients: `ω₁* = ω₃`, `ω₂* = ω₂` and
`(2ω₁ + ω₃)* = ω₁ + 2ω₃`. -/
theorem labels_sl4 :
    labels (CartanDatum.typeA 3) [0, 1, 0, 2, 1, 0]
        ![(![1, 0, 0], false), (![0, 1, 0], false), (![2, 0, 1], false), (![2, 0, 1], true)] =
      ![![0, 0, 1], ![0, 1, 0], ![1, 0, 2], ![2, 0, 1]] := by
  decide

/-- In type `B₂` every weight is its own dual, so both kinds of end have the same label. -/
theorem labels_typeB2 :
    labels CartanDatum.typeB2 [0, 1, 0, 1] ![(![1, 2], false), (![1, 2], true)] =
      ![![1, 2], ![1, 2]] := by
  decide

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [NeZero D]
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (w : List I)

variable {C D Q w}

/-- A functor isomorphic to that of a diagram is one. -/
theorem isDiagramFunctor_of_iso {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ Φ' : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)} (e : Φ' ≅ Φ)
    (h : IsDiagramFunctor C D Q w T Φ) : IsDiagramFunctor C D Q w T Φ' := by
  cases h with
  | nil r _ e' => exact .nil r Φ' (e ≪≫ e')
  | positive i T Φ₁ Φ₂ _ h₁ h₂ e' => exact .positive i T Φ₁ Φ₂ Φ' h₁ h₂ (e ≪≫ e')
  | negative i T Φ₁ Φ₂ _ h₁ h₂ e' => exact .negative i T Φ₁ Φ₂ Φ' h₁ h₂ (e ≪≫ e')
  | cup j hj T Φ₁ Φ₂ _ h₁ h₂ e' => exact .cup j hj T Φ₁ Φ₂ Φ' h₁ h₂ (e ≪≫ e')
  | cap j hj T Φ₁ Φ₂ _ h₁ h₂ e' => exact .cap j hj T Φ₁ Φ₂ Φ' h₁ h₂ (e ≪≫ e')

/-- The composite of the functors of two diagrams is the functor of the stacked diagram, the
lower one first. -/
theorem isDiagramFunctor_append {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {t : Fin p → (I → ℕ) × Bool} {T : Diagram r s}
    {T' : Diagram s t} {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    {Ψ : Cat C Q D (labels C w s) ⥤ Cat C Q D (labels C w t)}
    (h : IsDiagramFunctor C D Q w T Φ) (h' : IsDiagramFunctor C D Q w T' Ψ) :
    IsDiagramFunctor C D Q w (T.append T') (Φ ⋙ Ψ) := by
  induction h with
  | nil r _ e => exact isDiagramFunctor_of_iso (Functor.isoWhiskerRight e Ψ ≪≫ Ψ.leftUnitor) h'
  | positive i T Φ₁ Φ₂ Φ h₁ h₂ e ih =>
    exact .positive i _ Φ₁ (Φ₂ ⋙ Ψ) _ h₁ (ih h')
      (Functor.isoWhiskerRight e Ψ ≪≫ Functor.associator _ _ _)
  | negative i T Φ₁ Φ₂ Φ h₁ h₂ e ih =>
    exact .negative i _ Φ₁ (Φ₂ ⋙ Ψ) _ h₁ (ih h')
      (Functor.isoWhiskerRight e Ψ ≪≫ Functor.associator _ _ _)
  | cup j hj T Φ₁ Φ₂ Φ h₁ h₂ e ih =>
    exact .cup j hj _ Φ₁ (Φ₂ ⋙ Ψ) _ h₁ (ih h')
      (Functor.isoWhiskerRight e Ψ ≪≫ Functor.associator _ _ _)
  | cap j hj T Φ₁ Φ₂ Φ h₁ h₂ e ih =>
    exact .cap j hj _ Φ₁ (Φ₂ ⋙ Ψ) _ h₁ (ih h')
      (Functor.isoWhiskerRight e Ψ ≪≫ Functor.associator _ _ _)

variable (C D Q w)

/-- What a diagram says of its functors at its first slice. -/
def firstSlice : {n m : ℕ} → {r : Fin n → (I → ℕ) × Bool} → {s : Fin m → (I → ℕ) × Bool} →
    Diagram r s → (Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)) → Prop
  | _, _, _, _, .nil _, Φ => Nonempty (Φ ≅ 𝟭 _)
  | _, _, _, _, .positive r i T, Φ => ∃ Φ₁ Φ₂, IsPositiveCrossing C D Q (labels C w r) i Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .negative r i T, Φ => ∃ Φ₁ Φ₂, IsNegativeCrossing C D Q (labels C w r) i Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .cup r j _ T, Φ => ∃ Φ₁ Φ₂, IsCup C D Q w (labels C w r) j Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .cap r j _ T, Φ => ∃ Φ₁ Φ₂, IsCap C D Q w (labels C w r) j Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)

/-- The functor of a diagram has this property. -/
theorem firstSlice_of_isDiagramFunctor {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) : firstSlice C D Q w T Φ := by
  cases h with
  | nil _ _ e => exact ⟨e⟩
  | positive i T Φ₁ Φ₂ _ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | negative i T Φ₁ Φ₂ _ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | cup j hj T Φ₁ Φ₂ _ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | cap j hj T Φ₁ Φ₂ _ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩

/-- The diagram without slices gives exactly the functors isomorphic to the identity. -/
theorem isDiagramFunctor_nil_iff {n : ℕ} (r : Fin n → (I → ℕ) × Bool)
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w r)) :
    IsDiagramFunctor C D Q w (.nil r) Φ ↔ Nonempty (Φ ≅ 𝟭 _) :=
  ⟨firstSlice_of_isDiagramFunctor C D Q w, fun ⟨e⟩ => .nil r Φ e⟩

/-- A single positive crossing gives exactly the functors isomorphic to functors of positive
crossings. -/
theorem isDiagramFunctor_positive_iff {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹))) :
    IsDiagramFunctor C D Q w (.positive r i (.nil _)) Φ ↔
      ∃ Φ₁, IsPositiveCrossing C D Q (labels C w r) i Φ₁ ∧ Nonempty (Φ ≅ Φ₁) := by
  constructor
  · intro h
    obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := firstSlice_of_isDiagramFunctor C D Q w h
    obtain ⟨e'⟩ := (isDiagramFunctor_nil_iff C D Q w _ Φ₂).1 h₂
    exact ⟨Φ₁, h₁, ⟨e ≪≫ Functor.isoWhiskerLeft Φ₁ e' ≪≫ Φ₁.rightUnitor⟩⟩
  · rintro ⟨Φ₁, h₁, ⟨e⟩⟩
    exact .positive i (.nil _) Φ₁ (𝟭 _) Φ h₁ (.nil _ _ (Iso.refl _)) (e ≪≫ Φ₁.rightUnitor.symm)

/-- A single negative crossing gives exactly the functors isomorphic to functors of negative
crossings. -/
theorem isDiagramFunctor_negative_iff {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (Φ : Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ⥤ Cat C Q D (labels C w (r))) :
    IsDiagramFunctor C D Q w (.negative r i (.nil _)) Φ ↔
      ∃ Φ₁, IsNegativeCrossing C D Q (labels C w r) i Φ₁ ∧ Nonempty (Φ ≅ Φ₁) := by
  constructor
  · intro hΦ
    obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := firstSlice_of_isDiagramFunctor C D Q w hΦ
    obtain ⟨e'⟩ := (isDiagramFunctor_nil_iff C D Q w _ Φ₂).1 h₂
    exact ⟨Φ₁, h₁, ⟨e ≪≫ Functor.isoWhiskerLeft Φ₁ e' ≪≫ Φ₁.rightUnitor⟩⟩
  · rintro ⟨Φ₁, h₁, ⟨e⟩⟩
    exact .negative i (.nil _) Φ₁ (𝟭 _) Φ h₁ (.nil _ _ (Iso.refl _)) (e ≪≫ Φ₁.rightUnitor.symm)

/-- A single cup gives exactly the functors isomorphic to functors of cups. -/
theorem isDiagramFunctor_cup_iff {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (Φ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w (r))) :
    IsDiagramFunctor C D Q w (.cup r j h (.nil _)) Φ ↔
      ∃ Φ₁, IsCup C D Q w (labels C w r) j Φ₁ ∧ Nonempty (Φ ≅ Φ₁) := by
  constructor
  · intro hΦ
    obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := firstSlice_of_isDiagramFunctor C D Q w hΦ
    obtain ⟨e'⟩ := (isDiagramFunctor_nil_iff C D Q w _ Φ₂).1 h₂
    exact ⟨Φ₁, h₁, ⟨e ≪≫ Functor.isoWhiskerLeft Φ₁ e' ≪≫ Φ₁.rightUnitor⟩⟩
  · rintro ⟨Φ₁, h₁, ⟨e⟩⟩
    exact .cup j h (.nil _) Φ₁ (𝟭 _) Φ h₁ (.nil _ _ (Iso.refl _)) (e ≪≫ Φ₁.rightUnitor.symm)

/-- A single cap gives exactly the functors isomorphic to functors of caps. -/
theorem isDiagramFunctor_cap_iff {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
    (Φ : Cat C Q D (labels C w (r)) ⥤ Cat C Q D (labels C w (r ∘ gapSkip j))) :
    IsDiagramFunctor C D Q w (.cap r j h (.nil _)) Φ ↔
      ∃ Φ₁, IsCap C D Q w (labels C w r) j Φ₁ ∧ Nonempty (Φ ≅ Φ₁) := by
  constructor
  · intro hΦ
    obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := firstSlice_of_isDiagramFunctor C D Q w hΦ
    obtain ⟨e'⟩ := (isDiagramFunctor_nil_iff C D Q w _ Φ₂).1 h₂
    exact ⟨Φ₁, h₁, ⟨e ≪≫ Functor.isoWhiskerLeft Φ₁ e' ≪≫ Φ₁.rightUnitor⟩⟩
  · rintro ⟨Φ₁, h₁, ⟨e⟩⟩
    exact .cap j h (.nil _) Φ₁ (𝟭 _) Φ h₁ (.nil _ _ (Iso.refl _)) (e ≪≫ Φ₁.rightUnitor.symm)

/-- On `𝒱^∅` the shift `[1]` is not the functor of the empty diagram. -/
theorem not_isDiagramFunctor_nil_shift (r : Fin 0 → (I → ℕ) × Bool) :
    ¬IsDiagramFunctor C D Q w (.nil r) (shiftAll C Q D (labels C w r) 0 1) := by
  rw [isDiagramFunctor_nil_iff]
  rintro ⟨e⟩
  let ls := labels C w r
  let X : Cat C Q D ls := fun ν =>
    (scaledQuasiIso C Q D ls ν).Q.obj (WebsterDerivedSanity.unitFamily C Q D 0 ν)
  obtain ⟨s⟩ : Nonempty (StendhalTriple ls (0 : Multiset I)) :=
    ⟨⟨seqOfList [] rfl, ⟨fun a => a.elim0, fun a => a.elim0⟩⟩⟩
  have h1 := (((cohomology C Q D ls s 0 0).mapIso
    ((Pi.eval _ (0 : Multiset I)).mapIso (e.app X)))).isZero_iff
  change IsZero ((cohomology C Q D ls s 0 0).obj ((shift C Q D ls 0 0 1).obj (X 0))) ↔
    IsZero ((cohomology C Q D ls s 0 0).obj (X 0)) at h1
  simp only [X, WebsterDerivedSanity.unitFamily, dite_true] at h1
  rw [WebsterDerivedSanity.isZero_cohomology_shift_iff,
    WebsterDerivedSanity.isZero_cohomology_unit_iff] at h1
  simp at h1

section LongestWords

open KLR.CupCap

variable {J : Type*} [Fintype J] [DecidableEq J] {C₀ : CartanDatum J} {n : ℕ}

/-- Property. Along a reduced word of the longest element a downward end has the label `-w₀ λ`. -/
theorem natCast_labels_downward {w₀ : List J} (hw : C₀.IsLongestWord w₀)
    (r : Fin n → (J → ℕ) × Bool) (p : Fin n) (hp : (r p).2 = false) (j : J) :
    (labels C₀ w₀ r p j : ℤ) = -C₀.weightWord w₀.reverse (fun i => ((r p).1 i : ℤ)) j := by
  rw [labels, hp]
  exact natCast_dualWeight C₀ hw _ j

/-- Property. The labels are the same for all reduced words of the longest element. -/
theorem labels_eq_of_isLongestWord {w₀ w₁ : List J} (hw : C₀.IsLongestWord w₀)
    (hw' : C₀.IsLongestWord w₁) (r : Fin n → (J → ℕ) × Bool) :
    labels C₀ w₀ r = labels C₀ w₁ r := by
  funext p
  unfold labels
  rw [dualWeight_eq_of_isLongestWord C₀ hw hw']

end LongestWords

section Orientation

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {w : List I} {n : ℕ}
  {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)}

omit [Fintype I] [DecidableEq I] in
/-- Value. A cup or cap of the colour `c` has the labels `c`, `c*` when its left end runs upward
and `c*`, `c` when it runs downward. -/
theorem labels_cup (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    capPair (labels C w r) j =
      bif (r j.castSucc).2 then ![(r j.castSucc).1, dualWeight C w (r j.castSucc).1]
        else ![dualWeight C w (r j.castSucc).1, (r j.castSucc).1] :=
  KhovanovStudies.WebsterLabels.capPair_labels h

/-- Property. In both orientations the two labels of a cup or cap are a weight and its dual, as
the coevaluation and the evaluation ask, and reversing the strands exchanges them. -/
theorem labels_cup_dual (hw : C.IsLongestWord w)
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    capPair (labels C w r) j =
        ![labels C w r j.castSucc, dualWeight C w (labels C w r j.castSucc)] ∧
      labels C w (fun b => ((r b).1, !(r b).2)) j.castSucc = labels C w r j.succ :=
  ⟨KhovanovStudies.WebsterLabels.capPair_labels_eq_dual hw h,
    (KhovanovStudies.WebsterLabels.labels_reverse hw r j.castSucc).trans
      (FloerLinks.Webster.labels_arc hw h).symm⟩

/-- Property. The black strands and the shifts that cups and caps read from the labels are those
of the colour, whatever the orientation. -/
theorem labels_cup_content (hw : C.IsLongestWord w) :
    capContent C w (labels C w r) j = content C w (r j.castSucc).1 ∧
      twoRho C w (labels C w r j.castSucc) = twoRho C w (r j.castSucc).1 ∧
      twoRhoCheck C w (labels C w r j.castSucc) = twoRhoCheck C w (r j.castSucc).1 :=
  ⟨KhovanovStudies.WebsterLabels.capContent_labels hw r j,
    KhovanovStudies.WebsterLabels.shifts_labels hw r j⟩

/-- Example. For `𝔰𝔩₃` a cup of the colour `ω₁` has the ends `ω₁`, `ω₂` or `ω₂`, `ω₁` by its
orientation, and lets out the strands `α₁`, `α₂` in both, as `i^λ = (1^(a), 2^(a+b), 1^(b))` says
for `a = 1`, `b = 0`. -/
theorem labels_cup_sl3 (b : Bool) :
    let C := CartanDatum.typeA 2
    let r : Fin 2 → (Fin 2 → ℕ) × Bool := ![(![1, 0], b), (![1, 0], !b)]
    capPair (labels C [0, 1, 0] r) (0 : Fin 1) =
        (bif b then ![![1, 0], ![0, 1]] else ![![0, 1], ![1, 0]]) ∧
      capContent C [0, 1, 0] (labels C [0, 1, 0] r) (0 : Fin 1) = ({0, 1} : Multiset (Fin 2)) :=
  KhovanovStudies.WebsterLabels.capPair_labels_sl3 b

variable {D : ℕ} [NeZero D] {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)]

/-- Example. With one letter a crossing of the colours `0` and `1` has a diagram functor. -/
theorem exists_isDiagramFunctor_crossing_zero_one [Subsingleton I] (i : I) (w : List I) :
    ∃ Φ, IsDiagramFunctor C D Q w
      (.positive ![((fun _ => 0 : I → ℕ), true), (fun _ => 1, true)] (0 : Fin (2 - 1)) (.nil _))
      Φ := by
  have key : ∀ ls : Fin 2 → I → ℕ, ls = ![fun _ => 0, fun _ => 1] →
      ∃ Φ, IsPositiveCrossing C D Q ls (0 : Fin (2 - 1)) Φ := by
    rintro _ rfl
    exact (WebsterBraidingSanity.exists_isPositiveCrossing_zero_one C D Q i).imp fun _ h => h.1
  obtain ⟨Φ, hΦ⟩ := key (labels C w ![((fun _ => 0 : I → ℕ), true), (fun _ => 1, true)])
    (funext fun a => by fin_cases a <;> rfl)
  exact ⟨_, .positive 0 _ Φ (𝟭 _) _ hΦ (.nil _ _ (Iso.refl _)) (Iso.refl _)⟩

/-- Example. The diagram of one cup, of any colour and in either orientation, has a functor. -/
theorem exists_isDiagramFunctor_cup (w : List I) (r : Fin (0 + 2) → (I → ℕ) × Bool)
    (j : Fin (0 + 1)) (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    ∃ Φ, IsDiagramFunctor C D Q w (.cup r j h (.nil _)) Φ := by
  obtain ⟨Φ, hΦ⟩ := FloerLinks.Webster.exists_isCup
    (C := C) (D := D) (Q := Q) (w := w) (lamPlus := labels C w r) (j := j) fun ν => by
    have := finite_cupBimodule C D Q w (labels C w r) j ν
    have hA : Function.Surjective
        (algebraMap k (TensorProductAlgebra Q (labels C w r ∘ gapSkip j) ν)) := by
      rcases eq_or_ne ν 0 with rfl | hν
      · exact (TensorProductAlgebra.algebraMap_zero_bijective Q _).2
      · have := TensorProductAlgebra.subsingleton_of_no_red (Q := Q)
          (lam := labels C w r ∘ gapSkip j) hν
        exact fun a => ⟨0, Subsingleton.elim _ _⟩
    exact ⟨_, isDerivedTensor_scalarTensor (cupBimodule C Q D w (labels C w r) j ν) hA⟩
  exact ⟨_, .cup j h _ Φ (𝟭 _) _ hΦ (.nil _ _ (Iso.refl _)) (Iso.refl _)⟩

/-- Two ends coloured `1` with opposite orientations. -/
abbrev oneEnds (b : Bool) : Fin (0 + 2) → (I → ℕ) × Bool :=
  ![(fun _ => 1, b), (fun _ => 1, !b)]

/-- Example. For one letter, as for `𝔰𝔩₂`, the functor of the diagram of one cup of the colour
`1`, in either orientation, is the coevaluation: it sends the ground field to cohomology in
homological degree `1` only, and there in internal degree `-D d_i`. -/
theorem cohomology_cupDiagram_fundamental [Subsingleton I] {i : I} (b : Bool)
    (Φ : Cat C Q D (labels C [i] (oneEnds b ∘ gapSkip 0)) ⥤ Cat C Q D (labels C [i] (oneEnds b)))
    (hΦ : IsDiagramFunctor C D Q [i] (.cup _ (0 : Fin 1) rfl (.nil _)) Φ) :
    ¬ IsZero ((cohomology C Q D _ (StendhalTriple.onePos (labels C [i] (oneEnds b)) i 1) 1
          (-(D * C.d i : ℤ))).obj ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 1 → ∀ (a : ℤ) s, IsZero ((cohomology C Q D _ s p a).obj
        ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) := by
  obtain ⟨Φ₁, h₁, ⟨e⟩⟩ := (isDiagramFunctor_cup_iff C D Q [i] _ 0 rfl Φ).1 hΦ
  obtain ⟨g₁, g₂⟩ := KhovanovStudies.WebsterLabels.cohomology_cup_labels_fundamental C b Φ₁ h₁
  let e' : (Φ.obj (unitObj C Q D _)) ({i} : Multiset I) ≅
      (Φ₁.obj (unitObj C Q D _)) ({i} : Multiset I) :=
    (Pi.eval _ ({i} : Multiset I)).mapIso (e.app _)
  exact ⟨fun hz => g₁ (hz.of_iso ((cohomology C Q D _ _ 1 _).mapIso e'.symm)),
    fun p hp a s => (g₂ p hp a s).of_iso ((cohomology C Q D _ s p a).mapIso e')⟩

end Orientation

section Reversal

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (w : List I)

/-- The row with every strand read backwards: its direction is reversed and its colour becomes
the dual one. -/
def dualRow {n : ℕ} (r : Fin n → (I → ℕ) × Bool) : Fin n → (I → ℕ) × Bool :=
  fun p => (dualWeight C w (r p).1, !(r p).2)

/-- The diagram with every strand read backwards. Clockwise cups and caps of a colour `c` become
counterclockwise ones of the colour `c*`. -/
def dualDiagram : {n m : ℕ} → {r : Fin n → (I → ℕ) × Bool} → {s : Fin m → (I → ℕ) × Bool} →
    Diagram r s → Diagram (dualRow C w r) (dualRow C w s)
  | _, _, _, _, .nil _ => .nil _
  | _, _, _, _, .positive r i T => .positive (dualRow C w r) i (dualDiagram T)
  | _, _, _, _, .negative r i T => .negative (dualRow C w r) i (dualDiagram T)
  | _, _, _, _, .cup r j h T => .cup (dualRow C w r) j (by simp [dualRow, h]) (dualDiagram T)
  | _, _, _, _, .cap r j h T => .cap (dualRow C w r) j (by simp [dualRow, h]) (dualDiagram T)

variable {C w}

/-- Property. A strand of the colour `c` read backwards is a strand of the colour `c*`: the labels
are the same. -/
theorem labels_dualRow (hw : C.IsLongestWord w) {n : ℕ} (r : Fin n → (I → ℕ) × Bool) :
    labels C w (dualRow C w r) = labels C w r := by
  funext p
  cases hb : (r p).2 <;>
    simp [labels, dualRow, hb, FloerLinks.Webster.dualWeight_involutive hw]

variable {D : ℕ} [NeZero D] {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)]

/-- A functor between categories `𝒱^λ` read along equal labels. -/
def castFunctor {n m : ℕ} {ls ls' : Fin n → I → ℕ} {ms ms' : Fin m → I → ℕ} (h : ls = ls')
    (h' : ms = ms') (Φ : Cat C Q D ls ⥤ Cat C Q D ms) : Cat C Q D ls' ⥤ Cat C Q D ms' :=
  h ▸ h' ▸ Φ

/-- Property. Reading every strand backwards, with the dual colour, does not change the functor. So
the quantum cotrace for `c`, of a counterclockwise cup, is the coevaluation for `c*`, and the
evaluation for `c`, of a counterclockwise cap, is the quantum trace for `c*`. -/
theorem isDiagramFunctor_dual (hw : C.IsLongestWord w) {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) :
    IsDiagramFunctor C D Q w (dualDiagram C w T)
      (castFunctor (labels_dualRow hw r).symm (labels_dualRow hw s).symm Φ) := by
  have key : ∀ {n m l : ℕ} {ls ls' : Fin n → I → ℕ} {ms ms' : Fin m → I → ℕ}
      {ks ks' : Fin l → I → ℕ} (h : ls = ls') (h' : ms = ms') (h'' : ks = ks')
      {Φ₁ : Cat C Q D ls ⥤ Cat C Q D ms} {Φ₂ : Cat C Q D ms ⥤ Cat C Q D ks}
      {Φ : Cat C Q D ls ⥤ Cat C Q D ks} (e : Φ ≅ Φ₁ ⋙ Φ₂),
      Nonempty (castFunctor h h'' Φ ≅ castFunctor h h' Φ₁ ⋙ castFunctor h' h'' Φ₂) := by
    rintro n m l ls _ ms _ ks _ rfl rfl rfl Φ₁ Φ₂ Φ e
    exact ⟨e⟩
  induction h with
  | nil r Φ e =>
    have : ∀ {n : ℕ} {ls ls' : Fin n → I → ℕ} (h : ls = ls') {Φ : Cat C Q D ls ⥤ Cat C Q D ls},
        (Φ ≅ 𝟭 _) → Nonempty (castFunctor h h Φ ≅ 𝟭 _) := by
      rintro _ ls _ rfl Φ e
      exact ⟨e⟩
    exact .nil _ _ (this (labels_dualRow hw r).symm e).some
  | @positive n m r s i T Φ₁ Φ₂ Φ h₁ h₂ e ih =>
    have : ∀ {ls ls' : Fin n → I → ℕ} (h : ls = ls')
        {Φ₁ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹)},
        IsPositiveCrossing C D Q ls i Φ₁ → IsPositiveCrossing C D Q ls' i
          (castFunctor h (congrArg (· ∘ ⇑(crossingPerm i)⁻¹) h) Φ₁) := by
      rintro ls _ rfl Φ₁ h
      exact h
    exact .positive i _ _ _ _ (this (labels_dualRow hw r).symm h₁) ih
      (key _ (labels_dualRow hw (r ∘ ⇑(crossingPerm i)⁻¹)).symm _ e).some
  | @negative n m r s i T Φ₁ Φ₂ Φ h₁ h₂ e ih =>
    have : ∀ {ls ls' : Fin n → I → ℕ} (h : ls = ls')
        {Φ₁ : Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D ls},
        IsNegativeCrossing C D Q ls i Φ₁ → IsNegativeCrossing C D Q ls' i
          (castFunctor (congrArg (· ∘ ⇑(crossingPerm i)⁻¹) h) h Φ₁) := by
      rintro ls _ rfl Φ₁ h
      exact h
    exact .negative i _ _ _ _ (this (labels_dualRow hw r).symm h₁) ih
      (key (labels_dualRow hw (r ∘ ⇑(crossingPerm i)⁻¹)).symm _ _ e).some
  | @cup n m r s j hj T Φ₁ Φ₂ Φ h₁ h₂ e ih =>
    have : ∀ {ls ls' : Fin (n + 2) → I → ℕ} (h : ls = ls')
        {Φ₁ : Cat C Q D (ls ∘ gapSkip j) ⥤ Cat C Q D ls},
        IsCup C D Q w ls j Φ₁ → IsCup C D Q w ls' j
          (castFunctor (congrArg (· ∘ gapSkip j) h) h Φ₁) := by
      rintro ls _ rfl Φ₁ h
      exact h
    exact .cup j _ _ _ _ _ (this (labels_dualRow hw r).symm h₁) ih
      (key (labels_dualRow hw (r ∘ gapSkip j)).symm _ _ e).some
  | @cap n m r s j hj T Φ₁ Φ₂ Φ h₁ h₂ e ih =>
    have : ∀ {ls ls' : Fin (n + 2) → I → ℕ} (h : ls = ls')
        {Φ₁ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip j)},
        IsCap C D Q w ls j Φ₁ → IsCap C D Q w ls' j
          (castFunctor h (congrArg (· ∘ gapSkip j) h) Φ₁) := by
      rintro ls _ rfl Φ₁ h
      exact h
    exact .cap j _ _ _ _ _ (this (labels_dualRow hw r).symm h₁) ih
      (key _ (labels_dualRow hw (r ∘ gapSkip j)).symm _ e).some

end Reversal

section Values

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {w : List I}

/-- Value. For two strands of the colour `0` a positive crossing followed by a negative one has the
identity as its functor, the crossings having degree `0`. -/
theorem isDiagramFunctor_crossing_crossing_id :
    IsDiagramFunctor C D Q w
      (.positive ![((fun _ => 0 : I → ℕ), true), (fun _ => 0, true)] (0 : Fin (2 - 1))
        (.negative ![((fun _ => 0 : I → ℕ), true), (fun _ => 0, true)] (0 : Fin (2 - 1))
          (.nil _))) (𝟭 _) := by
  have key : ∀ ls : Fin 2 → I → ℕ, ls = WebsterBraidingSanity.zeroLabels →
      ∃ (Φ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹))
        (Ψ : Cat C Q D (ls ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹) ⥤ Cat C Q D ls),
        IsPositiveCrossing C D Q ls (0 : Fin (2 - 1)) Φ ∧
          IsNegativeCrossing C D Q ls (0 : Fin (2 - 1)) Ψ ∧ Nonempty (𝟭 _ ≅ Φ ⋙ Ψ) := by
    rintro _ rfl
    exact ⟨𝟭 _, 𝟭 _, WebsterBraidingSanity.isPositiveCrossing_id C D Q,
      ⟨𝟭 _, WebsterBraidingSanity.isPositiveCrossing_id C D Q, ⟨Adjunction.id⟩⟩,
      ⟨(Functor.leftUnitor _).symm⟩⟩
  obtain ⟨Φ, Ψ, h₁, h₂, ⟨e⟩⟩ :=
    key (labels C w ![((fun _ => 0 : I → ℕ), true), (fun _ => 0, true)])
      (funext fun a => by fin_cases a <;> rfl)
  exact .positive 0 _ Φ Ψ _ h₁ (.negative 0 _ Ψ (𝟭 _) Ψ h₂ (.nil _ _ (Iso.refl _))
    Ψ.rightUnitor.symm) e

/-- Property. Any two functors of one diagram are isomorphic. -/
theorem isDiagramFunctor_unique {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ Φ' : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) (h' : IsDiagramFunctor C D Q w T Φ') :
    Nonempty (Φ ≅ Φ') :=
  KhovanovStudies.WebsterDiagram.nonempty_iso_of_isDiagramFunctor h h'

/-- Non-example. The constant functor at the ground field belongs to no diagram. -/
theorem not_isDiagramFunctor_const_unit {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s) :
    ¬IsDiagramFunctor C D Q w T ((Functor.const _).obj (unitObj C Q D (labels C w s))) :=
  KhovanovStudies.WebsterDiagram.not_isDiagramFunctor_const_unitObj T

/-- Non-example. For one letter and the colour `1` the cup without its shift is not the functor
of a diagram of one cup. -/
theorem not_isDiagramFunctor_cup_unshifted [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    ¬IsDiagramFunctor C D Q [i] (.cup r 0 h (.nil r))
      (emptyCup C D Q [i] (labels C [i] r) 0 0) :=
  KhovanovStudies.WebsterDiagram.not_isDiagramFunctor_cupSlice_unshifted C D Q i hr h

/-- Example. The diagram of the unknot of the trivial colour has a functor. -/
theorem exists_isDiagramFunctor_unknot_trivial [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 0)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    ∃ Φ, IsDiagramFunctor C D Q [i] (.cup r 0 h (.cap r 0 h (.nil _))) Φ :=
  KhovanovStudies.WebsterDiagram.exists_isDiagramFunctor_trivialUnknot C D Q i hr h

/-- The labels of the strands that pass two ends. -/
abbrev passing (C : CartanDatum I) (w : List I) (r : Fin 2 → (I → ℕ) × Bool) : Fin 0 → I → ℕ :=
  labels C w (r ∘ gapSkip (0 : Fin 1))

/-- Value. Such a functor sends the ground field to cohomology in degree `(0, 0)` and to none in
other homological degrees. -/
theorem cohomology_unknot_trivial [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 0)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2))
    {Φ : Cat C Q D (passing C [i] r) ⥤ Cat C Q D (passing C [i] r)}
    (hΦ : IsDiagramFunctor C D Q [i] (.cup r 0 h (.cap r 0 h (.nil _))) Φ)
    (s : StendhalTriple (passing C [i] r) (0 : Multiset I)) :
    ¬IsZero ((cohomology C Q D _ s 0 0).obj ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ,
        IsZero ((cohomology C Q D _ s p j).obj ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) :=
  KhovanovStudies.WebsterDiagram.cohomology_trivialUnknot C D Q i hr h hΦ s

/-- Value. Every functor of the diagram of one cap of the trivial colour, in either orientation,
sends the ground field to cohomology in degree `(0, 0)` and in no other homological degree: a cap
has no shift of its own. -/
theorem cohomology_capDiagram_trivial (i : I) {r : Fin 2 → (I → ℕ) × Bool}
    (hr : ∀ a, (r a).1 = fun _ => 0)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2))
    {Φ : Cat C Q D (labels C [i] r) ⥤ Cat C Q D (labels C [i] (r ∘ gapSkip (0 : Fin 1)))}
    (hΦ : IsDiagramFunctor C D Q [i] (.cap r 0 h (.nil _)) Φ)
    (s : StendhalTriple (labels C [i] (r ∘ gapSkip (0 : Fin 1))) (0 : Multiset I)) :
    ¬IsZero ((cohomology C Q D _ s 0 0).obj ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) ∧
      ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ,
        IsZero ((cohomology C Q D _ s p j).obj ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) := by
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor hΦ
  obtain ⟨e₂⟩ := KhovanovStudies.WebsterDiagram.factors_of_isDiagramFunctor h₂
  have key : ∀ (ls : Fin 2 → I → ℕ), ls = trivialEnds →
      ∀ (Ψ : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip (0 : Fin 1))),
      IsCap C D Q [i] ls (0 : Fin 1) Ψ →
      ∀ t : StendhalTriple (ls ∘ gapSkip (0 : Fin 1)) (0 : Multiset I),
      ¬IsZero ((cohomology C Q D _ t 0 0).obj ((Ψ.obj (unitObj C Q D _)) (0 : Multiset I))) ∧
        ∀ p : ℤ, p ≠ 0 → ∀ j : ℤ,
          IsZero ((cohomology C Q D _ t p j).obj ((Ψ.obj (unitObj C Q D _)) (0 : Multiset I))) := by
    rintro _ rfl Ψ hΨ t
    obtain ⟨K, hK, ⟨a⟩⟩ := hΨ 0
    obtain ⟨f⟩ := nonempty_iso_trivialUnit C D i Q hK
    let g := a.app (unitObj C Q D _) ≪≫ f
    exact ⟨fun hz => not_isZero_cohomology_trivialTensor C D i Q t
      (hz.of_iso ((cohomology C Q D _ t 0 0).mapIso g).symm),
      fun p hp j => (isZero_cohomology_trivialTensor C D i Q hp j t).of_iso
        ((cohomology C Q D _ t p j).mapIso g)⟩
  obtain ⟨g₁, g₂⟩ := key _ (KhovanovStudies.WebsterDiagram.labels_trivial C i hr) Φ₁ h₁ s
  have g := (Pi.eval _ (0 : Multiset I)).mapIso
    ((e ≪≫ Functor.isoWhiskerLeft Φ₁ e₂ ≪≫ Φ₁.rightUnitor).app (unitObj C Q D _))
  exact ⟨fun hz => g₁ (hz.of_iso ((cohomology C Q D _ s 0 0).mapIso g).symm),
    fun p hp j => (g₂ p hp j).of_iso ((cohomology C Q D _ s p j).mapIso g)⟩

end Values

section Unknot

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  [Field k] {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]

/-- Example. For one letter the diagram of the unknot of the colour `1`, a cup under a cap in
either orientation, has a functor. -/
theorem exists_isDiagramFunctor_unknot_fundamental [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2)) :
    ∃ Φ, IsDiagramFunctor C D Q [i] (.cup r 0 h (.cap r 0 h (.nil _))) Φ :=
  KhovanovStudies.WebsterDiagram.exists_isDiagramFunctor_fundamentalUnknot C D Q i hr h

/-- Value. Every functor of the unknot of the colour `1`, in either orientation, sends the ground
field to cohomology of dimension one in the bidegrees `(1, -D d_i)` and `(-1, D d_i)` and zero in
the others: for `𝔰𝔩₂` the two terms of `-(q + q⁻¹)`. -/
theorem finrank_cohomology_unknot_fundamental [Subsingleton I] (i : I)
    {r : Fin 2 → (I → ℕ) × Bool} (hr : ∀ a, (r a).1 = fun _ => 1)
    (h : r (0 : Fin 1).succ = ((r (0 : Fin 1).castSucc).1, !(r (0 : Fin 1).castSucc).2))
    {Φ : Cat C Q D (labels C [i] (r ∘ gapSkip (0 : Fin 1))) ⥤
      Cat C Q D (labels C [i] (r ∘ gapSkip (0 : Fin 1)))}
    (hΦ : IsDiagramFunctor C D Q [i] (.cup r 0 h (.cap r 0 h (.nil _))) Φ)
    (s : StendhalTriple (labels C [i] (r ∘ gapSkip (0 : Fin 1))) (0 : Multiset I)) (p j : ℤ) :
    Module.finrank k ((cohomology C Q D _ s p j).obj
        ((Φ.obj (unitObj C Q D _)) (0 : Multiset I))) =
      if p = 1 ∧ j = -(D * C.d i : ℤ) ∨ p = -1 ∧ j = (D * C.d i : ℤ) then 1 else 0 :=
  KhovanovStudies.WebsterDiagram.finrank_cohomology_fundamentalUnknot C D Q i hr h hΦ s p j

end Unknot

end FoamCat.WebsterFunctorsSanity
