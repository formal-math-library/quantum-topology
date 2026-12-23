import Canon.FoamCategories.Webster.Proofs.CupCapClasses.BaseValue
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.StrandProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxBelow
import Canon.FoamCategories.Webster.Proofs.RankTor
import Canon.Lemmas.FloerLinks.Webster.RestrictionBimodule

/-!
# Restriction to the box of a cup at the first place

The diagrams below that begin with the box of a cup at the first place form a projective module
over the algebra of the box. For one arrangement of the other strands they come from the box by
adding its strands one at a time on the right, and each step keeps projectivity.

## Main statements

* `FloerLinks.Webster.CupFirst.projective_boxBelow`: restriction to the box is projective.
-/

noncomputable section

universe u v x

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open scoped Classical

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I}

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Restriction along an added black strand is projective. -/
theorem projective_restrictionBimodule_outerStrand (hQ : IsParameterPolynomials C Q) {n : ℕ}
    (lam : Fin n → I → ℕ)
    {μ μ' : Multiset I} (i : I) (h : μ + {i} = μ') :
    Module.Projective (TensorProductAlgebra Q lam μ) (restrictionBimodule
      (TensorProductAlgebra.strandMap Q lam (outerStrand lam i h) :
        TensorProductAlgebra Q lam μ →ₙ+* TensorProductAlgebra Q lam μ')) := by
  have : Fact (IsParameterPolynomials C Q) := ⟨hQ⟩
  subst h
  have := (TensorProductAlgebra.isFGProjective_restrict_regular (C := C) Q lam μ i).2
  exact this

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Restriction along an added red strand is projective. -/
theorem projective_restrictionBimodule_redStrand (hQ : IsParameterPolynomials C Q) {n : ℕ}
    (lam : Fin (n + 1) → I → ℕ)
    (μ : Multiset I) :
    Module.Projective (TensorProductAlgebra Q (Fin.init lam) μ) (restrictionBimodule
      (TensorProductAlgebra.redStrandFunctors.hom Q lam μ :
        TensorProductAlgebra Q (Fin.init lam) μ →ₙ+* TensorProductAlgebra Q lam μ)) := by
  have : Fact (IsParameterPolynomials C Q) := ⟨hQ⟩
  have := (TensorProductAlgebra.isFGProjective_restrict_regular_red (C := C) Q lam μ).2
  exact this

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I}

omit [Fintype I] in
/-- Placed diagrams agree if the inserted diagrams of the generators agree. -/
theorem placedBox_eq_of_insertGen {A : Type*} [Ring A] [Algebra k A]
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (φ : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) →ₙₐ[k] A)
    {f : StendhalAlgebra.Gen (capPair lamPlus (0 : Fin (l + 1))) (capContent C w lamPlus 0) → A}
    (hf : ∀ y, φ (insertGen (frontPlace t) y) = f y)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus (0 : Fin (l + 1)))
      (capContent C w lamPlus 0))) :
    φ (placedBox C Q w lamPlus t (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v))) =
      FreeAlgebra.lift k f v * φ (placedBox C Q w lamPlus t 1) := by
  rw [placedBox_mk, map_mul, insertDiagram, (map_lift_eq φ hf v).2, mul_assoc, ← map_mul, one_mul]

omit [Fintype I] in
/-- The box in front of an arrangement with a black strand added on the right. -/
theorem blackFrame_placedBox (u : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) (i : I)
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    blackFrame C w lamPlus 0 ν i (placedBox C Q w lamPlus u b) =
      placedBox C Q w lamPlus (u.addStrand i) b := by
  obtain ⟨b', rfl⟩ := TensorProductAlgebra.mk_surjective Q _ b
  obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ b'
  set φ := blackFrame (Q := Q) C w lamPlus 0 ν i
  have hx : frontPlace (u.addStrand i) = (frontPlace u).addStrand i := rfl
  have hgen : ∀ y, φ (insertGen (frontPlace u) y) = insertGen (frontPlace (u.addStrand i)) y :=
    fun y => by
      rw [hx, (isPictureMap_strandMap (outerStrand lamPlus i
        (add_right_comm ν (capContent C w lamPlus 0) {i})) (outerStrand_pos lamPlus i
          _)).map_insertGen
          (frontPlace u) y]
      simp only [outerStrand_insertTriple]
      rfl
  have hone : φ (placedBox C Q w lamPlus u 1) = placedBox C Q w lamPlus (u.addStrand i) 1 := by
    rw [← TensorProductAlgebra.sum_idem Q (capPair lamPlus (0 : Fin (l + 1))), map_sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [placedBox_idem, placedBox_idem, blackFrame_idem, outerStrand_insertTriple, hx]
  rw [placedBox_eq_of_insertGen u φ hgen, hone, placedBox_mk]
  rfl

omit [Fintype I] in
/-- The box in front of an arrangement with a red strand added on the right. -/
theorem redStrand_placedBox {lamPlus : Fin (l + 3) → I → ℕ}
    (u : StendhalTriple (Fin.init lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (b : Block C Q w (Fin.init lamPlus (0 : Fin (l + 1)).castSucc)
      (Fin.init lamPlus (0 : Fin (l + 1)).succ)) :
    TensorProductAlgebra.redStrandFunctors.hom Q lamPlus
        (ν + capContent C w (Fin.init lamPlus) 0) (placedBox C Q w (Fin.init lamPlus) u b) =
      placedBox C Q w lamPlus (CapPlace.addRed lamPlus (frontPlace u)).triple b := by
  obtain ⟨b', rfl⟩ := TensorProductAlgebra.mk_surjective Q _ b
  obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ b'
  set φ := TensorProductAlgebra.redStrandFunctors.hom Q lamPlus
    (ν + capContent C w (Fin.init lamPlus) 0)
  have hx : frontPlace (CapPlace.addRed lamPlus (frontPlace u)).triple =
      CapPlace.addRed lamPlus (frontPlace u) := rfl
  have hP : IsPictureMap φ (StendhalTriple.addRed lamPlus) Fin.castSucc :=
    isPictureMap_redStrand lamPlus _
  have hgen : ∀ y, φ (insertGen (frontPlace u) y) =
      insertGen (CapPlace.addRed lamPlus (frontPlace u)) y := fun y => by
    rw [hP.map_insertGen (frontPlace u) y]
    simp only [addRed_insertTriple]
    rfl
  have hone : φ (placedBox C Q w (Fin.init lamPlus) u 1) =
      placedBox C Q w lamPlus (CapPlace.addRed lamPlus (frontPlace u)).triple 1 := by
    rw [← TensorProductAlgebra.sum_idem Q (capPair (Fin.init lamPlus) (0 : Fin (l + 1))), map_sum,
      map_sum]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans
      (((map_sum (placedBox C Q w lamPlus (CapPlace.addRed lamPlus (frontPlace u)).triple) _
        Finset.univ).symm).trans (congrArg _ (TensorProductAlgebra.sum_idem Q
          (capPair lamPlus (0 : Fin (l + 2))))))
    rw [placedBox_idem, hP.idem, addRed_insertTriple]
    exact (placedBox_idem (lamPlus := lamPlus) _ s).symm
  rw [placedBox_eq_of_insertGen u φ hgen, hone]
  exact (placedBox_mk (lamPlus := lamPlus) (CapPlace.addRed lamPlus (frontPlace u)).triple v).symm

omit [Fintype I] in
/-- A placed box is projective if it is the composite of a projective step and a projective
placed box. -/
theorem projective_placedBox_of_comp {A A' B : Type x} [Ring A] [Ring A'] [Ring B] {φ : B →ₙ+* A}
    {ψ : A →ₙ+* A'} {χ : B →ₙ+* A'}
    (h₁ : Module.Projective B (restrictionBimodule φ))
    (h₂ : Module.Projective A (restrictionBimodule ψ)) (h : ∀ b, ψ (φ b) = χ b) :
    Module.Projective B (restrictionBimodule χ) := by
  obtain rfl : ψ.comp φ = χ := DFunLike.ext _ _ h
  exact projective_restrictionBimodule_comp _

omit [Fintype I] in
/-- Restriction to the box in front of an arrangement with a black strand last is projective if
it is for all smaller contents. -/
theorem projective_placedBox_addStrand {ν₀ : Multiset I} {i : I}
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) (ν₀ + {i}))
    (hword : t.word.getLast? = some (some i))
    (ih : ∀ u : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν₀, Module.Projective
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (restrictionBimodule (↑(placedBox C Q w lamPlus u) :
        Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
          TensorProductAlgebra Q lamPlus (ν₀ + capContent C w lamPlus 0)))) :
    Module.Projective
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (restrictionBimodule (↑(placedBox C Q w lamPlus t) :
        Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
          TensorProductAlgebra Q lamPlus (ν₀ + {i} + capContent C w lamPlus 0))) := by
  obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.1 hword
  have hw := StendhalTriple.coe_word t
  rw [hL, ← Multiset.coe_add, Multiset.map_add, Multiset.coe_singleton, Multiset.map_singleton,
    add_right_comm] at hw
  obtain ⟨u, hu⟩ := StendhalTriple.exists_word_eq (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1)))
    (w := L) (ν := ν₀) (add_right_cancel hw)
  obtain rfl : u.addStrand i = t :=
    StendhalTriple.word_injective (by rw [StendhalTriple.word_addStrand, hu, hL])
  exact projective_placedBox_of_comp (ih u)
    (projective_restrictionBimodule_outerStrand (Fact.out : IsParameterPolynomials C Q) lamPlus i
      (add_right_comm ν₀ (capContent C w lamPlus 0) {i}))
    (fun b => blackFrame_placedBox u i b)

omit [Fintype I] in
/-- The box with nothing beside it is all of the algebra below. -/
theorem bijective_placedBox_zero {lamPlus : Fin 2 → I → ℕ}
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    Function.Bijective (placedBox C Q w lamPlus t) ∧ placedBox C Q w lamPlus t 1 = 1 := by
  have h1 : placedBox C Q w lamPlus t 1 = 1 := by
    rw [← TensorProductAlgebra.sum_idem Q (capPair lamPlus (0 : Fin 1)), map_sum,
      ← TensorProductAlgebra.sum_idem Q lamPlus, ← (belowTriple C w (lamPlus := lamPlus)).sum_comp]
    exact Finset.sum_congr rfl fun s _ => by
      rw [placedBox_idem, insertTriple_zero]
  refine ⟨?_, h1⟩
  have e : ⇑(placedBox C Q w lamPlus t) = ⇑(belowEquiv C Q w lamPlus) := funext fun b => by
    obtain ⟨b', rfl⟩ := TensorProductAlgebra.mk_surjective Q _ b
    obtain ⟨v, rfl⟩ := StendhalAlgebra.mk_surjective Q _ b'
    refine (placedBox_mk t v).trans ?_
    rw [h1, mul_one, insertDiagram_zero]
    rfl
  rw [e]
  exact (belowEquiv C Q w lamPlus).bijective

omit [Fintype I] in
/-- Restriction to the box in front of one arrangement is projective. -/
theorem projective_placedBox : ∀ {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ) {ν : Multiset I}
    (t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν),
    Module.Projective
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (restrictionBimodule (↑(placedBox C Q w lamPlus t) :
        Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) := by
  intro l
  induction l with
  | zero =>
    intro lamPlus ν t
    induction ν using Multiset.strongInductionOn with
    | _ ν ih =>
    rcases eq_or_ne ν 0 with rfl | hν
    · exact projective_restrictionBimodule_of_bijective (bijective_placedBox_zero t).1
        (bijective_placedBox_zero t).2
    obtain ⟨i, hi, hword⟩ : ∃ i ∈ ν, t.word.getLast? = some (some i) := by
      have hne : t.word ≠ [] := fun e => hν (Multiset.card_eq_zero.1 (by
        simpa [e] using (StendhalTriple.length_word t).symm))
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hne)
      have hmem : o ∈ (t.word : Multiset (Option I)) :=
        Multiset.mem_coe.2 (List.mem_of_getLast? ho)
      rw [StendhalTriple.coe_word, Multiset.replicate_zero, add_zero, Multiset.mem_map] at hmem
      obtain ⟨i, hi, rfl⟩ := hmem
      exact ⟨i, hi, ho⟩
    obtain ⟨ν₀, rfl⟩ : ∃ ν₀, ν = ν₀ + {i} :=
      ⟨ν.erase i, by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hi]⟩
    exact projective_placedBox_addStrand t hword (ih _ (by simp))
  | succ m IH =>
    intro lamPlus ν t
    induction ν using Multiset.strongInductionOn with
    | _ ν ih =>
    by_cases hlast : t.kappa (Fin.last m) = Fin.last (Multiset.card ν)
    · obtain ⟨s, rfl⟩ := StendhalTriple.exists_addRed_eq
        (lam := lamPlus ∘ gapSkip (0 : Fin (m + 2))) hlast
      have h1 := IH (Fin.init lamPlus) (ν := ν)
        (show StendhalTriple (Fin.init lamPlus ∘ gapSkip (0 : Fin (m + 1))) ν from ⟨s.seq, s.kappa⟩)
      have h2 := projective_restrictionBimodule_redStrand (Q := Q)
        (Fact.out : IsParameterPolynomials C Q) lamPlus
        (ν + capContent C w (Fin.init lamPlus) 0)
      exact projective_placedBox_of_comp (h₁ := h1) (h₂ := h2)
        (fun b => redStrand_placedBox (lamPlus := lamPlus) _ b)
    · have hpos : 0 < lastBlockCount (lamPlus ∘ gapSkip (0 : Fin (m + 2))) t := by
        have := (t.kappa (Fin.last m)).isLt
        have hne : (t.kappa (Fin.last m) : ℕ) ≠ Multiset.card ν := fun e => hlast (Fin.ext e)
        rw [lastBlockCount]
        omega
      obtain ⟨i, hi, hword⟩ := exists_getLast?_word _ t hpos
      obtain ⟨ν₀, rfl⟩ : ∃ ν₀, ν = ν₀ + {i} :=
        ⟨ν.erase i, by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase hi]⟩
      exact projective_placedBox_addStrand t hword (ih _ (by simp))

variable (C Q w lamPlus ν) in
omit [Fintype I] in
/-- **Restriction to the box of a cup at the first place is projective.** -/
theorem projective_boxBelow :
    Module.Projective
      (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
      (restrictionBimodule (↑(boxBelow C Q w lamPlus ν) :
        Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))) := by
  have := fun t => projective_placedBox (C := C) (Q := Q) (w := w) lamPlus (ν := ν) t
  exact projective_restrictionBimodule_sum
    (fun t : StendhalTriple (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν =>
      (↑(placedBox C Q w lamPlus t) :
        Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ) →ₙ+*
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)))
    (fun b => boxBelow_apply C Q w lamPlus b)
    fun _ _ h => placedBox_one_mul_placedBox_one h

end FloerLinks.Webster.CupFirst

end
