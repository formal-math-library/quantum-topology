/-
Tests of the fusion categories associated with orthogonal and symplectic groups.
-/
import Canon.KazhdanWenzl.AssociatedFusionCategory
import Canon.KazhdanWenzl.KauffmanQuotient.Sanity
import Canon.Lemmas.FurtherTheory.AssociatedFusion.Labels
import Canon.Lemmas.FurtherTheory.AssociatedFusionLines
import Canon.Lemmas.FurtherTheory.AssociatedFusionSets
import Canon.Lemmas.FurtherTheory.AssociatedLabels
import Canon.Lemmas.FurtherTheory.AssociatedLabelsParity
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientUnique
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.OrthogonalLabels
import Canon.Lemmas.KazhdanWenzl.SmallQuotients
import Canon.Lemmas.KazhdanWenzl.ThreeEigenvalueQuotient
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic.Associated
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests of the fusion categories associated with `O(N)` and `Sp(N)`

* **The labels and the rule of section 6.2 of Tuba and Wenzl.** For every rank the simple objects
  are labelled with the one-box rule by the diagrams of one of the three cases, the generator by
  the one box; the order of `q ^ 2` is fixed by the two ranks, and with `q ↦ -q⁻¹` the category is
  associated with the group of the second one. The category and `q` determine `r` and the group,
  except that the lines of `O(1)` are also those of `Sp(M)` when `q ^ 2` has order `2 M + 1`.
* **The semirings.** In each of the cases (a), (b) and (c) the categories with the Grothendieck
  ring of an associated one are exactly those labelled with the rule by the diagrams of the case;
  of the other parities, (b) is empty for even `N` and (a) is case (a) of `O(M)`, transposed.
* **Examples.** For all `N, M ≥ 3` there are categories with two symplectic bounds, with two
  orthogonal bounds, and with a symplectic and an orthogonal bound in either order (the orthogonal
  one odd). The lines of two degrees with trivial braiding and the fermion are `O(1)` at every root
  of unity `q`, `q ^ 2 ≠ 1`, and `Sp(N)` at the smallest order `2 N + 1`, and nothing else; the
  semion is `Sp(1)` at the two `q` with `q - q⁻¹ = i` and nothing else.
* **Non-examples.** The semion has the labels and rule of `O(1)` without being associated with it.
  With two orthogonal bounds the printed labels, without the further diagram, label none of the
  examples. There is none for `O(2)`, whose quotient at `r = q` has infinitely many simple objects,
  nor for `O(N)` when `q ^ 2` has order `N`.
  The generator is neither zero nor the unit object, and the rank is not zero.
* For `Sp(N)`, and for `O(N)` of even rank, the group and `q` determine the category up to braided
  equivalence, so it is the one constructed from tangles; with `r` this holds for every group.
* **The wider class of section 6.3.** A category labelled with the rule by one of the three sets is
  tensor equivalent to an associated one or to its twist along the parity.
-/

namespace TubaWenzl.AssociatedFusionCategorySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat groupCohomology
  AbelianCocycleCategory FurtherTheory.AssociatedFusion

universe v u

section General

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [BraidedCategory A] {symplectic : Bool} {N : ℕ}
  {q : ℂ} {V : A}

/-- The generator is not zero: the loop value is not zero. -/
theorem id_ne_zero (h : IsAssociatedFusionCategory symplectic N q V) : 𝟙 V ≠ 0 := by
  obtain ⟨-, -, r, l, -, -, hd, -, hK⟩ := isAssociatedFusionCategory_iff.1 h
  exact KauffmanQuotientSanity.id_ne_zero_of_isKauffmanQuotient hK hd

/-- The unit object is never the generator. -/
theorem not_unit : ¬ IsAssociatedFusionCategory symplectic N q (𝟙_ A) := fun h => by
  obtain ⟨-, -, r, l, -, -, -, -, hK⟩ := isAssociatedFusionCategory_iff.1 h
  exact KauffmanQuotientSanity.not_isKauffmanQuotient_unit hK

/-- It is a fusion category. -/
theorem isFusion (h : IsAssociatedFusionCategory symplectic N q V) : IsFusion ℂ A :=
  h.isFusion

/-- There is none for `O(2)`: at `r = q` there are infinitely many simple objects, so the lowest
orthogonal rank with a second orthogonal bound is three. -/
theorem not_orthogonal_two : ¬ IsAssociatedFusionCategory false 2 q V := fun h => by
  obtain ⟨_, -, r, l, hl, hl1, -, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
  obtain ⟨-, -, hr⟩ := hG.resolve_right fun h => Bool.noConfusion h.1
  obtain rfl : r = q := hr.elim (fun e => by simpa using e) fun e => absurd e.1 (by decide)
  exact infinite_simpleClasses hK.kink_ne_zero (hl.ne_one hl1) hK
    (GrothendieckRing.finite_simpleClasses ℂ A)

/-- The parameter is a root of unity. -/
theorem isOfFinOrder (h : IsAssociatedFusionCategory symplectic N q V) : IsOfFinOrder q :=
  h.isOfFinOrder

/-- For `O(1)` the cases (a) and (b) of section 6.2 coincide: with every `M ≥ 1` both sets consist
of the empty diagram and the one box. -/
theorem orthogonalLabels_one {M : ℕ} (hM : 1 ≤ M) :
    orthogonalLabels 1 M = {⊥, oneBox} ∧ orthoSymplecticLabels 1 M = {⊥, oneBox} := by
  have hone : ∀ μ : YoungDiagram, μ.colLen 0 + μ.colLen 1 ≤ 1 → μ = ⊥ ∨ μ = oneBox := by
    intro μ hμ
    refine YoungDiagram.eq_bot_or_eq_box_of_le_one (by omega) ?_
    by_contra hlt
    have h1 : (0, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    have h2 := YoungDiagram.mem_iff_lt_colLen.1 h1
    have h3 := μ.colLen_anti 0 1 zero_le_one
    omega
  obtain ⟨a, b, c, d⟩ := lengths_oneBox
  constructor <;> ext μ <;> refine ⟨fun hμ => hone μ hμ.1, ?_⟩ <;> rintro (rfl | rfl)
  · exact ⟨by simp [YoungDiagram.colLen_bot], by simp [YoungDiagram.rowLen_bot]⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by simp [YoungDiagram.colLen_bot], by simp [YoungDiagram.rowLen_bot]⟩
  · exact ⟨by omega, by omega⟩

/-- These label the simple objects for `O(1)`. -/
theorem orthogonal_one_labels (h : IsAssociatedFusionCategory false 1 q V) {M : ℕ} (hM : 1 ≤ M) :
    ∃ Y : YoungDiagram → A, IsBoxRuleLabelling (orthoSymplecticLabels 1 M) Y ∧
      Nonempty (Y oneBox ≅ V) := by
  have hq : q ≠ 0 := h.isOfFinOrder.isUnit.ne_zero
  obtain ⟨_, -, r, l, -, -, -, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
  rw [(orthogonalLabels_one hM).2]
  refine exists_marked_orthogonalOne hq ?_ hK
  rcases (hG.resolve_right fun h => Bool.noConfusion h.1).2.2 with rfl | ⟨-, rfl⟩ <;> simp

/-- **The labels and the rule of section 6.2.** Apart from `O(1)`, there is a second rank `M`, that
of an orthogonal (`o' = true`) or of a symplectic group, which gives the order of `q ^ 2`; the
simple objects are labelled with the one-box rule by the diagrams of these bounds (with one more
than printed for two orthogonal bounds), the generator by the one box; and the category is
associated with the group of `M` at `-q⁻¹`. -/
theorem exists_labelling (h : IsAssociatedFusionCategory symplectic N q V)
    (hN : symplectic = true ∨ 2 ≤ N) :
    ∃ (l M : ℕ) (o' : Bool), IsPrimitiveRoot (q ^ 2) l ∧ 0 < M ∧
      l = (match symplectic, o' with
        | false, true => N + M - 2
        | false, false => N + 2 * M
        | true, true => 2 * N + M
        | true, false => 2 * N + 2 * M + 2) ∧
      (∃ Y : YoungDiagram → A, IsBoxRuleLabelling
        (match symplectic, o' with
          | false, true => completedLabels N M
          | false, false => orthoSymplecticLabels N M
          | true, true => YoungDiagram.transpose '' orthoSymplecticLabels M N
          | true, false => symplecticLabels N M) Y ∧ Nonempty (Y oneBox ≅ V)) ∧
      IsAssociatedFusionCategory (!o') M (-q⁻¹) V := by
  have hq : q ≠ 0 := h.isOfFinOrder.isUnit.ne_zero
  obtain ⟨hA, h1N, r, l, hl, hl1, hd, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
  obtain ⟨htK, htd⟩ := transpose_quotient hK hd
  have htl := isPrimitiveRoot_neg_inv_sq hl
  by_cases hsmall : symplectic = true ∧ l = 2 * N + 1
  · -- at the smallest order the category is that of `O(1)`
    obtain ⟨rfl, rfl⟩ := hsmall
    have hr : r ^ 2 = 1 := by
      rw [(hG.resolve_left fun h => Bool.noConfusion h.1).2.2, neg_sq, ← pow_mul, mul_comm, pow_mul,
        hl.pow_eq_one]
    refine ⟨2 * N + 1, 1, true, hl, one_pos, rfl, ?_, isAssociatedFusionCategory_iff.2
      ⟨hA, le_rfl, r, _, htl, hl1, htd, Or.inl ⟨rfl, by omega, ?_⟩, htK⟩⟩
    · have hbot : (⊥ : YoungDiagram).transpose = ⊥ := YoungDiagram.ext (by decide)
      simp only [(orthogonalLabels_one h1N).2, Set.image_pair, hbot, oneBox_transpose]
      exact exists_marked_orthogonalOne hq hr hK
    · rw [Nat.sub_self, pow_zero]
      exact (sq_eq_one_iff.1 hr).imp id fun h => ⟨odd_one, h⟩
  have hfin := GrothendieckRing.finite_simpleClasses ℂ A
  have hb : Bound (!symplectic) l N q r := by
    rcases hG with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · exact ⟨hN.resolve_left Bool.noConfusion, h1, h2⟩
    · exact ⟨lt_of_le_of_ne h1 fun h => hsmall ⟨rfl, h.symm⟩, h2⟩
  obtain ⟨o', M, hM, hb', -⟩ := exists_second_bound hl (by rwa [add_comm]) hb
  obtain ⟨Y, hY, hV⟩ := exists_marked hK hd hl hb hb' hfin
  have hlM := order_eq_exponent_add hl hb hb'
  obtain ⟨htb, -, -⟩ := isFusionParameter_transpose hl (by rwa [add_comm]) hb hb'
  refine ⟨l, M, o', hl, hM, ?_, ⟨Y, ?_, hV⟩,
    isAssociatedFusionCategory_iff.2 ⟨hA, hM, _, l, htl, hl1, htd, ?_, htK⟩⟩
  · have h1 := hb.eq_pow.1
    have h2 := hb'.eq_pow.1
    cases symplectic <;> cases o' <;> simp only [Bool.not_false, Bool.not_true, exponent] at * <;>
      omega
  · cases symplectic <;> cases o' <;>
      simpa [sectionLabels, labelSet_true_false, labelSet_false_true, labelSet_false_false] using hY
  · cases o'
    · exact Or.inr ⟨rfl, Nat.lt_of_succ_lt htb.1, htb.2⟩
    · exact Or.inl ⟨rfl, htb.2.1, htb.2.2⟩

/-- There is none for `O(N)`, `N ≥ 2`, when `q ^ 2` has order `N`: the second rank would be two. So
there is none for `O(3)` at order three. -/
theorem not_orthogonal_of_order (hN : 2 ≤ N) (hl : IsPrimitiveRoot (q ^ 2) N) :
    ¬ IsAssociatedFusionCategory false N q V := fun h => by
  obtain ⟨l, M, o', hl', hM, hlM, -, h'⟩ := exists_labelling h (Or.inr hN)
  obtain rfl := hl'.unique hl
  cases o' <;> simp only at hlM
  · omega
  · obtain rfl : M = 2 := by omega
    exact not_orthogonal_two h'

/-- The generator is simple. -/
theorem simple_generator (h : IsAssociatedFusionCategory symplectic N q V) : Simple V := by
  have := h.isFusion
  by_cases h1 : symplectic = false ∧ N = 1
  · obtain ⟨rfl, rfl⟩ := h1
    exact HasMarkedLabels.simple (orthogonal_one_labels h le_rfl)
  · obtain ⟨_, _, _, -, -, -, hY, -⟩ := exists_labelling h (by
      have := h.one_le
      cases symplectic <;> simp_all
      omega)
    exact HasMarkedLabels.simple hY

/-- The category, its generator and `q` determine the parameter `r`. -/
theorem parameter_unique (h : IsAssociatedFusionCategory symplectic N q V) {r r' d d' : ℂ}
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r d) (hK' : IsKauffmanQuotient ℂ V (q - q⁻¹) r' d') :
    r = r' := by
  have := h.isFusion
  obtain ⟨p, -, hk, -⟩ := hK.exists_pairing
  obtain ⟨p', -, hk', -⟩ := hK'.exists_pairing
  have := simple_generator h
  have hne : ∀ e : ExactPairing V V, e.coevaluation' ≠ 0 := fun e =>
    letI := e; Semisimple.coevaluation_ne_zero V V (id_ne_zero h)
  have h1 : Module.finrank ℂ (𝟙_ A ⟶ V ⊗ V) = 1 := by
    let := p
    have hfin := fun X Y : A => IsLocallyFinite.finite_hom (k := ℂ) X Y
    rw [Semisimple.finrank_unit_hom_tensor (k := ℂ) V V]
    exact finrank_endomorphism_simple_eq_one ℂ V
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' p.coevaluation' (hne p)).1 h1 p'.coevaluation'
  rw [← hc, Linear.smul_comp, hk, smul_comm, hc] at hk'
  exact inv_injective (smul_left_injective ℂ (hne p') hk')

/-- The category, its generator and `q` determine the rank of the group, and only the category of
`O(1)` is also that of a symplectic group, with `q ^ 2` of the smallest order. -/
theorem group_unique {symplectic' : Bool} {N' : ℕ} (h : IsAssociatedFusionCategory symplectic N q V)
    (h' : IsAssociatedFusionCategory symplectic' N' q V) :
    (symplectic = symplectic' → N = N') ∧ (symplectic = false → symplectic' = true →
      N = 1 ∧ orderOf (q ^ 2) = 2 * N' + 1) := by
  obtain ⟨-, hN, r, l, hl, -, -, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
  obtain ⟨-, hN', r', l', hl', -, -, hG', hK'⟩ := isAssociatedFusionCategory_iff.1 h'
  obtain rfl := parameter_unique h hK hK'
  obtain rfl := hl'.unique hl
  have hq : q ≠ 0 := h.isOfFinOrder.isUnit.ne_zero
  have key : ∀ {a b : ℕ}, (r = q ^ a ∨ r = -q ^ a) → (r = q ^ b ∨ r = -q ^ b) →
      (q ^ 2) ^ a = (q ^ 2) ^ b := fun {a b} ea eb => by
    rw [← pow_mul, ← pow_mul, mul_comm, pow_mul, mul_comm, pow_mul]
    rcases ea with ea | ea <;> rcases eb with eb | eb <;> rw [ea] at eb
    · rw [eb]
    · rw [eb, neg_sq]
    · rw [← eb, neg_sq]
    · rw [neg_inj.1 eb]
  rcases hG with ⟨rfl, hl₁, hr⟩ | ⟨rfl, hl₁, hr⟩ <;>
    rcases hG' with ⟨rfl, hl₂, hr'⟩ | ⟨rfl, hl₂, hr'⟩
  · refine ⟨fun _ => ?_, fun _ => Bool.noConfusion⟩
    have := hl.pow_inj (by omega) (by omega) (key (hr.imp id And.right) (hr'.imp id And.right))
    omega
  · refine ⟨Bool.noConfusion, fun _ _ => ?_⟩
    have e := key (hr.imp id And.right) (Or.inr hr')
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl₂) with e₂ | hl₂
    · refine ⟨?_, hl.eq_orderOf.symm.trans e₂.symm⟩
      rw [← Nat.succ_eq_add_one, e₂, hl.pow_eq_one] at e
      by_contra hne
      exact hl.pow_ne_one_of_pos_of_lt (by omega) (by omega) e
    · have e := hl.pow_inj (by omega) hl₂ e
      rcases hr with hr | ⟨⟨j, hj⟩, -⟩
      · rw [e] at hr
        exact (pow_ne_zero _ hq (self_eq_neg.1 (hr.symm.trans hr'))).elim
      · omega
  · exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    have e := key (Or.inr hr) (Or.inr hr')
    rw [pow_succ, pow_succ] at e
    have := hl.pow_inj hl₁ hl₂ (mul_right_cancel₀ (pow_ne_zero 2 hq) e)
    omega

/-- The twist along a parity has the same labels and rule: it has the semiring of section 6.2, and
is told apart from the associated category by its associativity and braiding. -/
theorem twist_labels (h : IsAssociatedFusionCategory symplectic N q V)
    (hN : symplectic = true ∨ 2 ≤ N) (γ : Grading (Multiplicative (ZMod 2)) A) (ξ : ℂˣ)
    (hξ : ξ ^ 4 = 1) :
    ∃ (M : ℕ) (o' : Bool) (Y : YoungDiagram → (ParityTwist γ ξ hξ).1), 0 < M ∧
      IsBoxRuleLabelling
        (match (generalizing := false) symplectic, o' with
          | false, true => completedLabels N M
          | false, false => orthoSymplecticLabels N M
          | true, true => YoungDiagram.transpose '' orthoSymplecticLabels M N
          | true, false => symplecticLabels N M) Y := by
  obtain ⟨l, M, o', -, hM, -, ⟨Y, hY, -⟩, -⟩ := exists_labelling h hN
  refine ⟨M, o', Y, hM, ?_⟩
  cases symplectic <;> cases o' <;> exact hY

section Determined

variable {A' : Type u} [Category.{v} A'] [Abelian A'] [Linear ℂ A'] [MonoidalCategory A']
  [MonoidalPreadditive A'] [MonoidalLinear ℂ A'] [BraidedCategory A'] {V' : A'}

/-- **The symplectic category is determined** by `N` and `q`, so it is the constructed one. -/
theorem symplectic_unique (h : IsAssociatedFusionCategory true N q V)
    (h' : IsAssociatedFusionCategory true N q V') :
    ∃ (F : A ⥤ A') (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj V ≅ V') := by
  obtain ⟨_, -, r, l, -, -, hd, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
  obtain ⟨_, -, r', l', -, -, -, hG', hK'⟩ := isAssociatedFusionCategory_iff.1 h'
  obtain rfl : r = -q ^ (2 * N + 1) := by simpa using hG.resolve_left (by simp) |>.2.2
  obtain rfl : r' = -q ^ (2 * N + 1) := by simpa using hG'.resolve_left (by simp) |>.2.2
  exact hK.exists_braided_equivalence hK' hd

/-- So is the orthogonal one of even rank. -/
theorem orthogonal_even_unique (hN : Even N) (h : IsAssociatedFusionCategory false N q V)
    (h' : IsAssociatedFusionCategory false N q V') :
    ∃ (F : A ⥤ A') (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj V ≅ V') := by
  obtain ⟨_, -, r, l, -, -, hd, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
  obtain ⟨_, -, r', l', -, -, -, hG', hK'⟩ := isAssociatedFusionCategory_iff.1 h'
  have hodd : ¬ Odd N := Nat.not_odd_iff_even.2 hN
  obtain rfl : r = q ^ (N - 1) := by simpa [hodd] using (hG.resolve_right (by simp)).2.2
  obtain rfl : r' = q ^ (N - 1) := by simpa [hodd] using (hG'.resolve_right (by simp)).2.2
  exact hK.exists_braided_equivalence hK' hd

/-- **With `r` the category is determined** for every group and rank. -/
theorem unique_of_parameter (h : IsAssociatedFusionCategory symplectic N q V)
    (h' : IsAssociatedFusionCategory symplectic N q V') {r d d' : ℂ}
    (hK : IsKauffmanQuotient ℂ V (q - q⁻¹) r d) (hK' : IsKauffmanQuotient ℂ V' (q - q⁻¹) r d') :
    ∃ (F : A ⥤ A') (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj V ≅ V') := by
  obtain ⟨_, -, r₁, l, -, -, hd, -, hK₁⟩ := isAssociatedFusionCategory_iff.1 h
  obtain ⟨_, -, r₂, l', -, -, -, -, hK₂⟩ := isAssociatedFusionCategory_iff.1 h'
  obtain rfl := parameter_unique h hK₁ hK
  obtain rfl := parameter_unique h' hK₂ hK'
  exact hK₁.exists_braided_equivalence hK₂ hd

end Determined

end General

section Semirings

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear ℂ A] [MonoidalCategory A]
  [BraidedCategory A] [IsSemisimple A] [IsTensor ℂ A] {symplectic : Bool} {N : ℕ} {q : ℂ}

/-- **The semiring of an associated category is one of section 6.2.** Apart from `O(1)`, every
category with the Grothendieck ring of an associated one is labelled, with the one-box rule, by
the diagrams of one of the cases for `N` and a second rank `M`, fixed by the order `l` of `q ^ 2`.
So the labels and the rule are no further condition. -/
theorem semiring_labels {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] {W : D}
    (h : IsAssociatedFusionCategory symplectic N q W) (hN : symplectic = true ∨ 2 ≤ N)
    (he : IsGrothendieckEquivalent D A) :
    ∃ (l M : ℕ) (o' : Bool), IsPrimitiveRoot (q ^ 2) l ∧ 0 < M ∧
      l = (match (generalizing := false) symplectic, o' with
        | false, true => N + M - 2
        | false, false => N + 2 * M
        | true, true => 2 * N + M
        | true, false => 2 * N + 2 * M + 2) ∧
      ∃ Y : YoungDiagram → A, IsBoxRuleLabelling
        (match (generalizing := false) symplectic, o' with
          | false, true => completedLabels N M
          | false, false => orthoSymplecticLabels N M
          | true, true => YoungDiagram.transpose '' orthoSymplecticLabels M N
          | true, false => symplecticLabels N M) Y := by
  have := h.isFusion
  obtain ⟨l, M, o', hl, hM, hlM, ⟨Y, hY, -⟩, -⟩ := exists_labelling h hN
  obtain ⟨i, hi⟩ := he
  obtain ⟨Y', hY', -⟩ := (BraidedCategorification.self ℂ D).exists_labelling
    ({ C := A, iso := ⟨i, hi⟩ } :
      BraidedCategorification.{0, u, v, u} ℂ (GrothendieckRing.simpleClasses D)) hY
  refine ⟨l, M, o', hl, hM, ?_, Y', ?_⟩ <;> cases symplectic <;> cases o' <;> assumption

variable [MonoidalPreadditive A] [MonoidalLinear ℂ A]

/-- **The categories of orthogonal or symplectic type** of section 6.3. A category labelled by one
of the label sets of section 6.2 with the one-box rule (`o`, `o'`: the kinds of the bounds) has the
Grothendieck ring of an associated category, `q ^ 2` of the order fixed by `N` and `M`, and is
tensor equivalent to it or to its twist along the parity. -/
theorem type_associated_or_twist {o o' : Bool} {M : ℕ} {Y : YoungDiagram → A} (hN : 2 ≤ N)
    (hM : 2 ≤ M) (ho : o = true → 3 ≤ N) (ho' : o' = true → 3 ≤ M)
    (hY : IsBoxRuleLabelling (match (generalizing := false) o, o' with
      | true, true => completedLabels N M
      | true, false => orthoSymplecticLabels N M
      | false, true => YoungDiagram.transpose '' orthoSymplecticLabels M N
      | false, false => symplecticLabels N M) Y) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D) (_ : MonoidalCategory D)
      (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D) (_ : BraidedCategory D) (W : D) (q : ℂ),
      IsAssociatedFusionCategory (!o) N q W ∧
      IsPrimitiveRoot (q ^ 2) (match (generalizing := false) o, o' with
        | true, true => N + M - 2
        | true, false => N + 2 * M
        | false, true => 2 * N + M
        | false, false => 2 * N + 2 * M + 2) ∧
      IsGrothendieckEquivalent D A ∧
      (IsTensorEquivalent ℂ A D ∨
        ∃ (γ : Grading (Multiplicative (ZMod 2)) D) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1),
          (ξ : ℂ) ^ 2 = -1 ∧ IsTensorEquivalent ℂ A (ParityTwist γ ξ hξ).1) := by
  have hY' : IsBoxRuleLabelling (sectionLabels o o' N M) Y := by
    cases o <;> cases o' <;>
      simpa [sectionLabels, labelSet_true_false, labelSet_false_true, labelSet_false_false] using hY
  obtain ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, W, q, h, hl, he, hequiv⟩ :=
    FurtherTheory.exists_associated_of_labelling.{v, u} hN hM ho ho' hY'
  refine ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, W, q, h, ?_, he,
    hequiv.imp id fun ⟨γ, ξ, hξ, _, hi, ht⟩ => ⟨γ, ξ, hξ, hi, ht⟩⟩
  cases o <;> cases o' <;> simp only [exponent] at hl ⊢
  · rwa [show 2 * N + 2 * M + 2 = 2 * N + 1 + (2 * M + 1) by omega]
  · rwa [show 2 * N + M = 2 * N + 1 + (M - 1) by omega]
  · rwa [show N + 2 * M = N - 1 + (2 * M + 1) by omega]
  · rwa [show N + M - 2 = N - 1 + (M - 1) by omega]

/-- **The semirings are those of section 6.2, case (c).** A category has the Grothendieck ring of
one associated with `Sp(N)`, `q ^ 2` of order `2 N + 2 M + 2`, exactly when its simple objects are
labelled by the diagrams of at most `N` rows and `M` columns with the one-box rule. -/
theorem symplectic_semiring {M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (W : D) (q : ℂ),
      IsAssociatedFusionCategory true N q W ∧
      IsPrimitiveRoot (q ^ 2) (2 * N + 2 * M + 2) ∧ IsGrothendieckEquivalent D A) ↔
      ∃ Y : YoungDiagram → A, IsBoxRuleLabelling (symplecticLabels N M) Y :=
  FurtherTheory.symplectic_associated_iff hN hM

/-- **Case (b).** For odd `N` a category has the Grothendieck ring of one associated with `Sp(M)`,
`q ^ 2` of order `N + 2 M`, exactly when it is labelled by the ortho-symplectic diagrams with the
one-box rule. -/
theorem orthoSymplectic_semiring {M : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hM : 2 ≤ M) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (W : D) (q : ℂ),
      IsAssociatedFusionCategory true M q W ∧
      IsPrimitiveRoot (q ^ 2) (N + 2 * M) ∧ IsGrothendieckEquivalent D A) ↔
      ∃ Y : YoungDiagram → A, IsBoxRuleLabelling (orthoSymplecticLabels N M) Y :=
  FurtherTheory.orthoSymplectic_associated_iff hN hodd hM

/-- **Case (a).** For even `N` or odd `M` a category has the Grothendieck ring of one associated
with `O(N)`, `q ^ 2` of order `N + M - 2`, exactly when it is labelled by the orthogonal diagrams
and the further one with the one-box rule. -/
theorem orthogonal_semiring {M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) (hNM : Even N ∨ Odd M) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (W : D) (q : ℂ),
      IsAssociatedFusionCategory false N q W ∧
      IsPrimitiveRoot (q ^ 2) (N + M - 2) ∧ IsGrothendieckEquivalent D A) ↔
      ∃ Y : YoungDiagram → A, IsBoxRuleLabelling (completedLabels N M) Y :=
  FurtherTheory.orthogonal_associated_iff hN hM hNM

/-- **Case (b), even `N`, is empty:** no category is labelled by the ortho-symplectic diagrams
with the one-box rule, so odd `N` is no restriction. -/
theorem orthoSymplectic_even_empty {M : ℕ} (hN : 3 ≤ N) (hev : Even N) (hM : 2 ≤ M) :
    ¬ ∃ Y : YoungDiagram → A, IsBoxRuleLabelling (orthoSymplecticLabels N M) Y :=
  FurtherTheory.not_labelling_orthoSymplectic_of_even hN hev hM

/-- **Case (a), even `M`.** A category is labelled by the diagrams of case (a) with the one-box rule
exactly when it has the Grothendieck ring of one associated with `O(M)`, `q ^ 2` of order
`N + M - 2`. With `orthogonal_semiring` this covers both parities of `N` and `M`. -/
theorem orthogonal_semiring_of_even_second {M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) (hev : Even M) :
    (∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
      (_ : BraidedCategory D) (W : D) (q : ℂ),
      IsAssociatedFusionCategory false M q W ∧
      IsPrimitiveRoot (q ^ 2) (N + M - 2) ∧ IsGrothendieckEquivalent D A) ↔
      ∃ Y : YoungDiagram → A, IsBoxRuleLabelling (completedLabels N M) Y :=
  FurtherTheory.orthogonal_associated_iff_of_even_second hN hM hev

end Semirings


section Existence

/-- A semisimple tensor category with finitely many simple objects is a fusion category. -/
private theorem isFusion_of_finite {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [IsSemisimple C] [IsTensor ℂ C]
    (h : (GrothendieckRing.simpleClasses C).Finite) : IsFusion ℂ C :=
  { isMultifusion_of_finite_simpleClasses ℂ C h with unit_end := IsTensor.unit_end }

/-- **It exists** for every `Sp(N)`, `N ≥ 3`, and every symplectic second rank `M ≥ 3`, labelled by
the diagrams with at most `N` rows and `M` columns; the braiding of the generator has the
eigenvalues `q`, `-q⁻¹` and `r⁻¹`, `r = -q ^ (2N + 1)`. -/
theorem exists_symplectic {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (Y : YoungDiagram → C) (q : ℂ),
      IsPrimitiveRoot (q ^ 2) (2 * N + 2 * M + 2) ∧
      IsAssociatedFusionCategory true N q (Y oneBox) ∧
      IsBoxRuleLabelling (symplecticLabels N M) Y ∧
      braidingEigenvalues ℂ (Y oneBox) = {q, -q⁻¹, (-q ^ (2 * N + 1))⁻¹} := by
  obtain ⟨C, _, _, _, _, _, _, _, _, _, Y, q, r, h, -, hq, rfl, hY, hev, -⟩ :=
    exists_symplectic_threeEigenvalues.{v, u} hN hM
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Y, q, hq, h, hY, hev⟩

/-- **It exists** for every `O(N)` of odd rank `N ≥ 3` and every symplectic second rank `M ≥ 3`,
labelled by the ortho-symplectic diagrams. -/
theorem exists_orthogonal {N M : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hM : 3 ≤ M) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (Y : YoungDiagram → C) (q : ℂ),
      IsAssociatedFusionCategory false N q (Y oneBox) ∧ IsPrimitiveRoot (q ^ 2) (N + 2 * M) ∧
      IsBoxRuleLabelling (orthoSymplecticLabels N M) Y :=
  exists_orthogonal_associated.{v, u} hN hodd hM

/-- **It exists** for every `Sp(N)`, `N ≥ 3`, and every odd orthogonal second rank `M ≥ 3`, labelled
by the transposed ortho-symplectic diagrams. -/
theorem exists_transposed {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (Y : YoungDiagram → C) (q : ℂ),
      IsAssociatedFusionCategory true N q (Y oneBox) ∧ IsPrimitiveRoot (q ^ 2) (2 * N + M) ∧
      IsBoxRuleLabelling (YoungDiagram.transpose '' orthoSymplecticLabels M N) Y := by
  obtain ⟨q, -, hp⟩ := exists_isFusionTriple_orthoSymplecticLabels (N := M) (M := N) hM hodd
    (by omega)
  rw [← labelSet_true_false] at hp
  obtain ⟨C, _, _, _, _, _, _, _, _, _, Y, hA, hK, hl, hY, -⟩ :=
    exists_associated_of_isFusionParameter.{v, u} hM hN hp
  obtain ⟨l', hl', hb, hb'⟩ := exists_bounds_of_isFusionParameter hM hN hp
  obtain rfl := hl'.unique hl
  obtain ⟨-, -, -, -, -, -, hd, -⟩ := isFusionParameter_iff.1 hp
  obtain ⟨htb, -, -⟩ := isFusionParameter_transpose hl hd hb hb'
  obtain ⟨htK, htd⟩ := transpose_quotient hK (by rwa [add_comm])
  have htl := isPrimitiveRoot_neg_inv_sq hl
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, fun μ => Y μ.transpose, -q⁻¹, ?_,
    ?_, ?_⟩
  · rw [show (fun μ : YoungDiagram => Y μ.transpose) oneBox = Y oneBox from
      congrArg Y oneBox_transpose]
    exact isAssociatedFusionCategory_iff.2 ⟨hA.isFusion, by omega, _, _, htl,
      by simp only [exponent]; omega, htd, Or.inr ⟨rfl, Nat.lt_of_succ_lt htb.1, htb.2⟩, htK⟩
  · rwa [show 2 * N + M = exponent true M + (2 * N + 1) by simp only [exponent]; omega]
  · rw [← labelSet_false_true, ← preimage_transpose_labelSet]
    exact hY.transpose

/-- **It exists** for every `O(N)`, `N ≥ 3`, and every orthogonal second rank `M ≥ 3`: the labels
are the printed ones and one further diagram, and the listed ones alone do not label the category
with the rule. -/
theorem exists_completed {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (V : C) (q : ℂ),
      IsAssociatedFusionCategory false N q V ∧ IsPrimitiveRoot (q ^ 2) (N + M - 2) ∧
      (∃ Y : YoungDiagram → C, IsBoxRuleLabelling (completedLabels N M) Y ∧
        Nonempty (Y oneBox ≅ V)) ∧
      orthogonalLabels N M ⊆ completedLabels N M ∧
      ∀ Y : YoungDiagram → C, ¬ IsBoxRuleLabelling (orthogonalLabels N M) Y := by
  obtain ⟨C, _, _, _, _, _, _, _, _, _, V, q, hl, hd, hK, hfin, hY⟩ :=
    exists_completed_quotient.{v, u} hN hM
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, V, q,
    isAssociatedFusionCategory_iff.2 ⟨isFusion_of_finite hfin, by omega, _, _, hl, by omega, hd,
      Or.inl ⟨rfl, by omega, Or.inl rfl⟩, hK⟩, hl, hY, orthogonalLabels_subset_completedLabels N M,
    not_isBoxRuleLabelling_orthogonalLabels ℂ hN hM⟩

/-- Finiteness is a condition: at `q ^ 2` of order three and `r = q` the quotient exists, with
loop value two, and is not associated with `O(2)`. -/
theorem exists_infinite_orthogonal_two :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (V : C) (q : ℂ),
      IsPrimitiveRoot (q ^ 2) 3 ∧ IsKauffmanQuotient ℂ V (q - q⁻¹) q 2 ∧
      ¬ IsAssociatedFusionCategory false 2 q V := by
  have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set q := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hl : IsPrimitiveRoot (q ^ 2) 3 := hroot.pow_of_coprime 2 (by norm_num)
  have hq0 : q ≠ 0 := hroot.ne_zero (by norm_num)
  have hz : q - q⁻¹ ≠ 0 := fun e => hl.ne_one (by norm_num) (by
    rw [sub_eq_zero] at e; rw [sq]; nth_rw 2 [e]; exact mul_inv_cancel₀ hq0)
  have hd : 1 + (q - q⁻¹) / (q - q⁻¹) = 2 := by rw [div_self hz]; norm_num
  have hfam : familyValue true 2 q = q := by simp [familyValue]
  obtain ⟨C, _, _, _, _, _, _, _, _, _, V, hK⟩ :=
    exists_isKauffmanQuotient_family.{v, u} (o := true) (N := 2) hl (by norm_num) (by norm_num)
      (by rw [hfam, hd]; norm_num)
  rw [hfam] at hK
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, V, q, hl, hd ▸ hK,
    not_orthogonal_two⟩

end Existence

section Lines

attribute [local instance] SmallQuotient.isFusion

variable {ξ : ℂˣ} {hξ : ξ ^ 4 = 1}

/-- The line of degree one, with a square root of one as self-braiding: `O(1)` at every root of
unity `q` with `q ^ 2 ≠ 1`, `Sp(N)` with `q ^ 2` of order `2 N + 1`, and nothing else. -/
theorem boson_fermion_iff (hξ2 : (ξ : ℂ) ^ 2 = 1) (symplectic : Bool) (N : ℕ) (q : ℂ) :
    IsAssociatedFusionCategory symplectic N q
      (delta (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ) (Multiplicative.ofAdd (1 : ZMod 2))) ↔
      symplectic = false ∧ N = 1 ∧ IsOfFinOrder q ∧ q ^ 2 ≠ 1 ∨
      symplectic = true ∧ 1 ≤ N ∧ orderOf (q ^ 2) = 2 * N + 1 ∧ q ^ (2 * N + 1) = -ξ := by
  have hinv : (ξ : ℂ)⁻¹ = ξ := inv_eq_of_mul_eq_one_right (by rw [← sq, hξ2])
  have hd : 1 + ((ξ : ℂ) - (ξ : ℂ)⁻¹) / (q - q⁻¹) = 1 := by
    rw [hinv, sub_self, zero_div, add_zero]
  have hK := (KauffmanQuotientSanity.isKauffmanQuotient_iff ξ hξ (q - q⁻¹) ξ
    (1 + ((ξ : ℂ) - (ξ : ℂ)⁻¹) / (q - q⁻¹))).2
      ⟨hinv.symm, by rw [hd, hξ2], by rw [hinv, hξ2, sub_self, sub_self, mul_zero]⟩
  constructor
  · intro h
    obtain ⟨-, hN, r, l, hl, hl1, -, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
    obtain ⟨rfl, -⟩ := (KauffmanQuotientSanity.isKauffmanQuotient_iff ξ hξ _ _ _).1 hK
    rw [hinv] at hG
    have key : ∀ {a : ℕ}, (ξ : ℂ) = q ^ a ∨ (ξ : ℂ) = -q ^ a → (q ^ 2) ^ a = 1 := fun {a} h => by
      rw [← hξ2, ← pow_mul, mul_comm, pow_mul]
      rcases h with e | e <;> rw [e]
      rw [neg_sq]
    rcases hG with ⟨hs, hNl, hr⟩ | ⟨hs, hNl, hr⟩
    · refine Or.inl ⟨hs, ?_, h.isOfFinOrder, hl.ne_one hl1⟩
      by_contra hne
      exact hl.pow_ne_one_of_pos_of_lt (by omega) (by omega) (key (hr.imp id And.right))
    · refine Or.inr ⟨hs, hN, hl.eq_orderOf.symm.trans ?_, by rw [hr, neg_neg]⟩
      exact (Nat.le_of_dvd (Nat.succ_pos _) (hl.dvd_of_pow_eq_one _ (key (Or.inr hr)))).antisymm hNl
  · rintro (⟨rfl, rfl, hf, hq⟩ | ⟨rfl, hN, hl, hr⟩)
    · have h1 := (hf.pow (n := 2)).orderOf_pos
      refine isAssociatedFusionCategory_iff.2 ⟨inferInstance, le_rfl, ξ, _,
        IsPrimitiveRoot.orderOf _, lt_of_le_of_ne h1 fun e => hq (orderOf_eq_one_iff.1 e.symm),
        by rw [hd]; exact one_ne_zero, Or.inl ⟨rfl, h1, ?_⟩, hK⟩
      rw [Nat.sub_self, pow_zero]
      exact (sq_eq_one_iff.1 hξ2).imp id fun h => ⟨odd_one, h⟩
    · exact isAssociatedFusionCategory_iff.2 ⟨inferInstance, hN, ξ, _, IsPrimitiveRoot.orderOf _,
        by omega, by rw [hd]; exact one_ne_zero, Or.inr ⟨rfl, by omega, by rw [hr, neg_neg]⟩, hK⟩

/-- The semion is associated with `Sp(1)` at the two roots of `q - q⁻¹ = i` and with nothing
else. -/
theorem semion_iff (hξI : (ξ : ℂ) = Complex.I) (symplectic : Bool) (N : ℕ) (q : ℂ) :
    IsAssociatedFusionCategory symplectic N q
      (delta (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ) (Multiplicative.ofAdd (1 : ZMod 2))) ↔
      symplectic = true ∧ N = 1 ∧ q - q⁻¹ = Complex.I := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  constructor
  · intro h
    obtain ⟨-, hN, r, l, hl, -, -, hG, hK⟩ := isAssociatedFusionCategory_iff.1 h
    obtain ⟨hr, -, hz'⟩ := (KauffmanQuotientSanity.isKauffmanQuotient_iff ξ hξ _ _ _).1 hK
    rw [hξI, Complex.inv_I] at hr hz'
    have hz : q - q⁻¹ = Complex.I := by
      rw [hI] at hz'
      linear_combination -(1 / 2 : ℂ) * hz'
    obtain ⟨h3, h6⟩ := pow_three_of_sub_inv_eq_I hz
    obtain rfl := hl.unique h6
    subst hr
    have hthree : (q ^ 2) ^ 3 = -1 := by
      rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, h3, hI]
    have key : ∀ {a : ℕ}, -Complex.I = q ^ a ∨ -Complex.I = -q ^ a → (q ^ 2) ^ a = (q ^ 2) ^ 3 :=
      fun {a} h => by
        rw [hthree, ← pow_mul, mul_comm, pow_mul]
        rcases h with e | e
        · rw [← e, neg_sq, hI]
        · rw [← neg_inj.1 e, hI]
    rcases hG with ⟨-, hNl, hr⟩ | ⟨hs, hNl, hr⟩
    · exfalso
      have h13 := h6.pow_inj (by omega) (by norm_num) (key (hr.imp id And.right))
      rcases hr with e | ⟨⟨j, hj⟩, -⟩
      · rw [h13, h3] at e
        exact hI0 (by linear_combination -(1 / 2 : ℂ) * e)
      · omega
    · have h13 := h6.pow_inj (by omega) (by norm_num) (key (Or.inr hr))
      exact ⟨hs, by omega, hz⟩
  · rintro ⟨rfl, rfl, hz⟩
    obtain ⟨h3, h6⟩ := pow_three_of_sub_inv_eq_I hz
    have hd : 1 + (-q ^ 3 - (-q ^ 3)⁻¹) / (q - q⁻¹) = -1 := by
      rw [h3, hz, inv_neg, Complex.inv_I]
      field_simp
      ring
    refine isAssociatedFusionCategory_iff.2 ⟨inferInstance, le_rfl, -q ^ 3, 6, h6, by norm_num,
      by rw [hd]; norm_num, Or.inr ⟨rfl, by norm_num, rfl⟩, ?_⟩
    rw [KauffmanQuotientSanity.isKauffmanQuotient_iff, hd, hz, h3, hξI, Complex.inv_I, hI]
    exact ⟨rfl, rfl, by ring⟩

/-- The semion is a symplectic example: it is associated with `Sp(1)` at some root of unity, so
the exponent of `r` is `2N + 1` and not `2N - 1`. -/
theorem exists_semion (hξI : (ξ : ℂ) = Complex.I) : ∃ q : ℂ, IsAssociatedFusionCategory true 1 q
    (delta (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ) (Multiplicative.ofAdd (1 : ZMod 2))) := by
  obtain ⟨q, hq⟩ := exists_sub_inv_eq_I
  exact ⟨q, (semion_iff hξI true 1 q).2 ⟨rfl, rfl, hq⟩⟩

/-- The semion, a twist by the parity of the trivially braided lines, has the labels and the rule of
`O(1)`, and is associated with `O(1)` at no `q`: the rule alone does not make a category
associated. -/
theorem semion_same_rule (hξI : (ξ : ℂ) = Complex.I) :
    (∃ Y : YoungDiagram → AbelianCocycleCategory ℂ (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ),
      IsBoxRuleLabelling {⊥, oneBox} Y ∧ Nonempty (Y oneBox ≅
        delta (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
          (Multiplicative.ofAdd (1 : ZMod 2)))) ∧
      ∀ q : ℂ, ¬ IsAssociatedFusionCategory false 1 q
        (delta (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
          (Multiplicative.ofAdd (1 : ZMod 2))) := by
  refine ⟨?_, fun q h => Bool.noConfusion ((semion_iff hξI false 1 q).1 h).1⟩
  let ω := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
  obtain ⟨e⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ) (ω := ω)
    (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
  obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := ℂ) (ω := ω)
  let := SmallQuotient.abelian (mulAbelianCocycles₃.cyclic (n := 2) ξ hξ hξ)
  exact exists_marked_invertible (isKauffmanQuotient_lines ξ hξ (z := Complex.I) (by
      rw [hξI, Complex.inv_I, Complex.I_sq]; ring))
    ⟨e ≪≫ eqToIso (congrArg (VecG.single ℂ ω) (by decide)) ≪≫ u.symm⟩

/-- There is no rank zero. -/
theorem not_rank_zero : ¬ IsAssociatedFusionCategory false 0 Complex.I
    (delta SmallQuotient.bosonDegrees (Multiplicative.ofAdd (1 : ZMod 2))) :=
  fun h => absurd h.one_le (by norm_num)

/-- The parameter `q = 1` is excluded. -/
theorem not_q_one : ¬ IsAssociatedFusionCategory false 1 1
    (delta SmallQuotient.bosonDegrees (Multiplicative.ofAdd (1 : ZMod 2))) := fun h => by
  obtain ⟨-, -, r, l, hl, hl1, -⟩ := isAssociatedFusionCategory_iff.1 h
  exact hl.ne_one hl1 (one_pow 2)

/-- The lines of `O(1)` are not of `O(3)` at `q = i`, whose level is two. -/
theorem not_above_level : ¬ IsAssociatedFusionCategory false 3 Complex.I
    (delta SmallQuotient.bosonDegrees (Multiplicative.ofAdd (1 : ZMod 2))) := fun h => by
  rcases (boson_fermion_iff (ξ := 1) (hξ := one_pow _) (by simp) _ _ _).1 h with h | h
  · exact absurd h.2.1 (by norm_num)
  · exact Bool.noConfusion h.1

/-- Vector spaces with the zero object as generator, the quotient of loop value zero, are not
associated with `O(3)`. -/
theorem not_zero_generator (q : ℂ) :
    ¬ IsAssociatedFusionCategory false 3 q SmallQuotient.zeroObj := fun h =>
  letI := SmallQuotient.abelian SmallQuotient.oneDegree
  id_ne_zero h (VecG.hom_ext (k := ℂ) fun i => i.elim)

end Lines

end TubaWenzl.AssociatedFusionCategorySanity

/-! ### The construction and the generator -/

namespace Supplements.AssociatedFusionCategorySanity

open CategoryTheory MonoidalCategory TensorCat TubaWenzl

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [BraidedCategory A]
  {symplectic : Bool} {N : ℕ} {q : ℂ} {V : A}

/-- **The construction gives the labels.** The fusion category of the quantum group of `𝔰𝔭_{2N}` is
always labelled as a category of `Sp(N)`, and every fusion category of tangles at the parameters of
`O(N)` as one of `O(N)`. -/
theorem iff_construction : IsAssociatedFusionCategory symplectic N q V ↔
    symplectic = true ∧ IsVectorFusionCategory .C N q V ∨
      symplectic = false ∧ IsFusion ℂ A ∧ 1 ≤ N ∧ N ≤ orderOf (q ^ 2) ∧ q ^ 2 ≠ 1 ∧
        ∃ r : ℂ, (r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)) ∧
          1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0 ∧
          IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)) := by
  constructor
  · rintro (⟨-, -, -, -, -, -, h⟩ | ⟨hA, -, -, -, hN, hl, hq, hr, hd, h⟩)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, hA, hN, hl, hq, _, hr, hd, h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, hA, hN, hl, hq, r, hr, hd, h⟩)
    · exact h.isAssociatedFusionCategory
    · exact isAssociatedFusionCategory_iff.2 ⟨hA, hN, r, _, IsPrimitiveRoot.orderOf _,
        lt_of_le_of_ne (hN.trans hl) fun e => hq (orderOf_eq_one_iff.1 e.symm), hd,
        Or.inl ⟨rfl, hl, hr⟩, h⟩

/-- **The generator gives all simple objects**: for either group each of them is a direct summand of
a tensor power of `V`, so that no further factor can stand beside the category that `V`
generates. -/
theorem exists_retract_tensorPow (h : IsAssociatedFusionCategory symplectic N q V) (X : A)
    [Simple X] : ∃ n : ℕ, Nonempty (Retract X (BraidRep.tensorPow V n)) := by
  obtain ⟨-, -, r, l, -, -, -, -, hK⟩ := isAssociatedFusionCategory_iff.1 h
  obtain ⟨m, e, i, p, hip⟩ := hK.exists_retract X
  obtain ⟨j, hj⟩ : ∃ j, i j ≫ p j ≠ 0 := by
    by_contra! hall
    exact id_nonzero X (hip.symm.trans (Finset.sum_eq_zero fun j _ => hall j))
  have := isIso_of_hom_simple hj
  exact ⟨e j, ⟨i j, p j ≫ inv (i j ≫ p j), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩

open Classical in
/-- **The rule computes the tensor powers of the generator** by induction: a simple object occurs in
the next power as often as its neighbours, taken together, occur in the last one. -/
theorem finrank_hom_tensorPow (h : IsAssociatedFusionCategory symplectic N q V)
    {S : Set YoungDiagram} {X : YoungDiagram → A} (hX : IsBoxRuleLabelling S X)
    (hV : Nonempty (X oneBox ≅ V)) {μ : YoungDiagram} (hμ : μ ∈ S) :
    (Module.finrank ℂ (X μ ⟶ BraidRep.tensorPow V 0) = if μ = ⊥ then 1 else 0) ∧
      ∀ n, Module.finrank ℂ (X μ ⟶ BraidRep.tensorPow V (n + 1)) =
        ∑ ν ∈ neighbours S μ, Module.finrank ℂ (X ν ⟶ BraidRep.tensorPow V n) := by
  obtain ⟨_, -, r, l, -, -, -, -, hK⟩ := isAssociatedFusionCategory_iff.1 h
  obtain ⟨p, -⟩ := hK.exists_pairing
  constructor
  · rw [← IsBoxRuleLabelling.finrank_hom_label ℂ hX hμ hX.1]
    exact (Linear.homCongr ℂ (Iso.refl _) hX.2.2.1.some).finrank_eq
  · intro n
    obtain ⟨hb, ⟨e⟩⟩ := hX.2.2.2.2.2 μ hμ
    have hfin := fun Y Z : A => IsLocallyFinite.finite_hom (k := ℂ) Y Z
    have : Finite {ν // ν ∈ S ∧ Adjacent μ ν} :=
      ((YoungDiagram.finite_setOf_oneBox μ).subset fun ρ hρ => hρ.2).to_subtype
    have : Fintype {ν // ν ∈ S ∧ Adjacent μ ν} := Fintype.ofFinite _
    let := p
    rw [Finset.sum_subtype (p := fun ν => ν ∈ S ∧ Adjacent μ ν) _ (fun ν => mem_neighbours),
      ← Semisimple.finrank_biproduct_hom_eq_sum,
      ← (Linear.homCongr ℂ (whiskerLeftIso (X μ) hV.some.symm ≪≫ e) (Iso.refl _)).finrank_eq,
      finrank_hom_tensor_right ℂ (X μ) V V]
    exact (Linear.homCongr ℂ (Iso.refl _) (β_ V (BraidRep.tensorPow V n))).finrank_eq

end Supplements.AssociatedFusionCategorySanity
