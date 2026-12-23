/-
The lower bound: at and above its level a rescaled graph-like vector is a vector of the span of the
links coloured by powers of `v`.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.ClassicalProducts
import Canon.Bridge.Proofs.GilmerMasbaum.GraphVector
import Canon.Bridge.Proofs.GilmerMasbaum.TopCoordinates
import Canon.Lemmas.WRT.IntegralConstants
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The top lemma

Modulo `h` the classical value of an integral row with bundles `c` is a combination of products of
squares of brackets and at most one triangle, which eyeglasses and one tripod hold in
`h ^ (C / 2)` times the span of the `v`-links, `C = ∑ c j`.  What is left is a combination of rows
with a return, of combs below the level `C`, and `h` times an integral row.  Repeating this `C / 2`
times puts the row in `h ^ (C / 2)` times the span, up to combs below the level.  Each loop plus
two is `h` times a vector of the span, which gives the other loops.

## Main results

* `Canon.BHMVPlanar.exists_mem_vLattice_petalVector`;
* `Canon.BHMVPlanar.exists_mem_vLattice_sub_graphVector`.
-/

noncomputable section

open Finset CategoryTheory
open Canon.PlanarMatching (petalSize petalLabel rowMap leftEnds fstVar sndVar)
open BracketMonomial (monomial ends standardSpan)
open scoped Manifold

namespace Canon

namespace PlanarMatching

variable {g n : ℕ}

/-- Each petal has twice its bundle of points. -/
theorem card_petalLabel (a : Fin g → ℕ) (j : Fin g) :
    (univ.filter fun x : Fin (petalSize a) => petalLabel a x = j).card = 2 * a j := by
  classical
  rw [card_filter, ← (petalEquiv a).sum_comp]
  simp only [petalEquiv_apply, petalLabel_petalPlace]
  rw [Fintype.sum_sigma, sum_eq_single j (fun t _ ht => sum_eq_zero fun z _ => if_neg ht)
    (fun h => absurd (mem_univ j) h)]
  simp

/-- The arcs of a matching meet each point once. -/
theorem sum_eq_sum_leftEnds (D : PlanarMatching 0 n) (F : Fin n → ℕ) :
    ∑ x, F x = ∑ x ∈ leftEnds D, (F x + F (rowMap D x)) := by
  have h := congrArg Multiplicative.toAdd
    (TL.prod_eq_prod_leftEnds D fun x => Multiplicative.ofAdd (F x))
  simpa [toAdd_prod, sum_add_distrib] using h

/-- The occurrences of the petals along the arcs of a matching. -/
theorem count_ends_arcs (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)) (j : Fin g) :
    (ends ((leftEnds D).toList.map fun x => (petalLabel a x, petalLabel a (rowMap D x)))).count j =
      2 * a j := by
  classical
  have key : ∀ l : List (Fin (petalSize a)),
      (ends (l.map fun x => (petalLabel a x, petalLabel a (rowMap D x)))).count j =
        (l.map fun x => (if petalLabel a x = j then 1 else 0) +
          if petalLabel a (rowMap D x) = j then 1 else 0).sum := fun l => by
    induction l with
    | nil => simp [ends]
    | cons x l ih =>
      simp only [List.map_cons, ends, Multiset.count_cons, ih, List.sum_cons, eq_comm (a := j)]
      ring
  rw [key, ← card_petalLabel a j, card_filter, sum_eq_sum_leftEnds D]
  exact Finset.sum_map_toList _ _

variable {κ : Type*} [CommRing κ]

/-- The value of a matching is a combination of standard monomials. -/
theorem rowBracket_mem_standardSpan (h2 : IsUnit (2 : κ)) (a : Fin g → ℕ)
    (D : PlanarMatching 0 (petalSize a)) {M : Multiset (Fin g)} (hM : ∀ j, M.count j = 2 * a j) :
    rowBracket κ (petalLabel a) D ∈ standardSpan κ (fstVar κ) (sndVar κ) M := by
  classical
  have hends : ends ((leftEnds D).toList.map fun x =>
      (petalLabel a x, petalLabel a (rowMap D x))) = M :=
    Multiset.ext.2 fun j => by rw [count_ends_arcs, hM]
  have h := BracketMonomial.monomial_mem_standardSpan (u := fstVar κ) (v := sndVar κ) h2
    ((leftEnds D).toList.map fun x => (petalLabel a x, petalLabel a (rowMap D x)))
    fun j => by rw [count_ends_arcs]; exact even_two_mul _
  rw [hends] at h
  convert h using 1
  rw [rowBracket, monomial, List.map_map, ← Finset.prod_map_toList]
  rfl

end PlanarMatching

namespace TL

variable {κ : Type*} [CommRing κ] {δ : κ} {g n : ℕ}

/-- A morphism is the combination of the diagrams with its coefficients. -/
theorem rowValue_eq_sum (blk : Fin n → Fin g) (f : TLCat.of δ 0 ⟶ TLCat.of δ n) :
    rowValue blk f = ∑ D, MvPolynomial.C ((basis δ 0 n).repr f D) *
      PlanarMatching.rowBracket κ blk D := by
  conv_lhs => rw [← (basis δ 0 n).sum_repr f]
  simp [map_sum, rowValue_diagram, MvPolynomial.smul_eq_C_mul]

/-- The coefficients of a diagram after a change of coefficients. -/
theorem repr_mapHom {R S : Type*} [CommRing R] [CommRing S] {δ₀ : R} {δ₁ : S} (φ : R →+* S)
    (f : TLCat.of δ₀ 0 ⟶ TLCat.of δ₀ n) (D : PlanarMatching 0 n) :
    (basis δ₁ 0 n).repr (mapHom δ₁ φ f) D = φ ((basis δ₀ 0 n).repr f D) :=
  Finsupp.mapRange_apply (hf := map_zero φ.toAddMonoidHom)

/-- A change of coefficients changes the coefficients of the diagrams. -/
theorem mapHom_eq_sum {R S : Type*} [CommRing R] [CommRing S] {δ₀ : R} {δ₁ : S} (φ : R →+* S)
    (f : TLCat.of δ₀ 0 ⟶ TLCat.of δ₀ n) :
    mapHom δ₁ φ f = ∑ D, φ ((basis δ₀ 0 n).repr f D) • diagram δ₁ D := by
  conv_lhs => rw [← (basis δ₁ 0 n).sum_repr (mapHom δ₁ φ f)]
  simp only [repr_mapHom]
  rfl

/-- A row without value has no matching without returns. -/
theorem repr_eq_zero_of_rowValue_eq_zero {blk : Fin n → Fin g} (hblk : Monotone blk)
    {f : TLCat.of δ 0 ⟶ TLCat.of δ n} (h : rowValue blk f = 0) {D₀ : PlanarMatching 0 n}
    (hD₀ : ∀ x, blk x ≠ blk (PlanarMatching.rowMap D₀ x)) : (basis δ 0 n).repr f D₀ = 0 := by
  classical
  rw [rowValue_eq_sum] at h
  simpa using PlanarMatching.sum_mul_eq_zero_of_sum_rowBracket hblk
    (fun D => if D = D₀ then 1 else 0)
    (fun D x hx => if_neg fun e : D = D₀ => by subst e; exact hD₀ x hx) _ h

end TL

namespace BHMVPlanar

variable {g m : ℕ} [hp : Fact (2 * m + 1).Prime] {A : ℂˣ} {O : Subring ℂ}

/-- Modulo `h` the parameter is `-1`, the loop value `-2`, and `2` is a unit. -/
theorem residue_spec (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hAO : (A : ℂ) ∈ O)
    {δ : O} (hδ : (δ : ℂ) = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) :
    Ideal.Quotient.mk (Ideal.span {1 - (⟨A, hAO⟩ : O) ^ 2}) ⟨A, hAO⟩ = -1 ∧
      Ideal.Quotient.mk (Ideal.span {1 - (⟨A, hAO⟩ : O) ^ 2}) δ = -2 ∧
        IsUnit (2 : O ⧸ Ideal.span {1 - (⟨A, hAO⟩ : O) ^ 2}) := by
  set a : O := ⟨A, hAO⟩
  set π := Ideal.Quotient.mk (Ideal.span {1 - a ^ 2})
  have hq : IsPrimitiveRoot (a ^ 2) (2 * m + 1) := KirbyColour.isPrimitiveRoot_sq_subring hord hAO
  have h1 : π (a ^ 2) = 1 := by
    rw [← map_one π, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.mem_span_singleton_self _
  have hA : π a = -1 := by
    have hsq : ((A : ℂ) ^ (2 * m + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hord.pow_eq_one]
    have hne : (A : ℂ) ^ (2 * m + 1) ≠ 1 :=
      hord.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hneg : a ^ (2 * m + 1) = -1 :=
      Subtype.ext (((sq_eq_one_iff.1 hsq).resolve_left hne).trans (by simp))
    calc π a = π ((a ^ 2) ^ m * a) := by rw [map_mul, map_pow π (a ^ 2), h1, one_pow, one_mul]
      _ = π (-1) := by rw [← pow_mul, ← pow_succ, hneg]
      _ = -1 := by rw [map_neg, map_one]
  obtain ⟨a', ha'⟩ : ∃ a' : O, a * a' = 1 :=
    ⟨⟨_, inv_mem_of_isPrimitiveRoot hord hAO⟩, Subtype.ext (by simp [a])⟩
  have hA' : π a' = -1 := by
    have h := congrArg π ha'
    rw [map_mul, hA, map_one] at h
    linear_combination -h
  refine ⟨hA, ?_, ?_⟩
  · have hd : δ = -(a ^ 2 + a' ^ 2) := Subtype.ext (by
      have hv : (a' : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) := by
        rw [Units.val_inv_eq_inv_val]
        exact eq_inv_of_mul_eq_one_right (congrArg Subtype.val ha')
      rw [hδ]
      push_cast [hv, a]
      ring)
    rw [hd, map_neg, map_add, h1, map_pow, hA']
    ring
  · have h0 : π (∑ i ∈ range (2 * m + 1), (a ^ 2) ^ i) = 0 := by
      rw [hq.geom_sum_eq_zero (by have := hp.out.two_le; omega), map_zero]
    rw [map_sum] at h0
    simp only [map_pow π (a ^ 2), h1, one_pow, sum_const, card_range, nsmul_one] at h0
    exact IsUnit.of_mul_eq_one (-(m : O ⧸ Ideal.span {1 - a ^ 2}))
      (by push_cast at h0; linear_combination -h0)

variable (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hAO : (A : ℂ) ∈ O) {δ : O}
  (hδ : (δ : ℂ) = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : (δ : ℂ) ≠ 0)
include hord hAO hδ

/-- The vector of an integral row is in the span. -/
theorem mkQ_petalVector_mem_vLattice (a : Fin g → ℕ) (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)) :
    (Submodule.mkQ _ (petalVector A (δ : ℂ) a (TL.mapHom (δ : ℂ) O.subtype f)) :
      bhmvStateSpace ℂ A [g]) ∈ vLattice O A g := by
  have hm : 1 ≤ m := by have := hp.out.two_le; omega
  have hf := TL.mapHom_mem_integralHoms f
  obtain ⟨w, hw, e⟩ := exists_mkQ_petalVector_sub_nestTrace (by omega) hord hAO hδ hf
  rw [← sub_add_cancel (Submodule.mkQ _ (petalVector A (δ : ℂ) a (TL.mapHom (δ : ℂ) O.subtype f)) :
      bhmvStateSpace ℂ A [g])
    (nestTrace (δ : ℂ) a (TL.mapHom (δ : ℂ) O.subtype f) •
      bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g]))), e]
  refine add_mem ((vLattice O A g).smul_mem (⟨_, sub_mem (one_mem O) (pow_mem hAO 2)⟩ : O) hw)
    ((vLattice O A g).smul_mem (⟨_, TL.closureTrace_mem_of_mem_integralHoms δ.2
      (TL.comp_mem_integralHoms δ.2 hf (TL.diagram_mem_integralHoms _))⟩ : O)
      vector_emptyLink_mem_vLattice)

/-- The loop round a hole plus twice the empty row is `h` times a vector of the span. -/
theorem exists_loopVector_add_two (j : Fin g) :
    ∃ w ∈ vLattice O A g, loopVector A hδ0 j + (2 : ℂ) • regionState g ℂ A 1 =
      (1 - (A : ℂ) ^ 2) • w := by
  have hm : 1 ≤ m := by have := hp.out.two_le; omega
  have hδA : (δ : ℂ) = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  have key : ∀ (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a)),
      ∃ w ∈ vLattice O A g,
        (Submodule.mkQ _ (petalVector A (δ : ℂ) a (TL.diagram (δ : ℂ) D)) :
          bhmvStateSpace ℂ A [g]) - (δ : ℂ) ^ Gluing.loops (rowMap D)
            (rowMap (PlanarMatching.petalNest a)) •
          bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g])) =
        (1 - (A : ℂ) ^ 2) • w := fun a D => by
    obtain ⟨w, hw, e⟩ := exists_mkQ_petalVector_sub_nestTrace (p := 2 * m + 1) (by omega) hord hAO
      hδ (TL.diagram_mem_integralHoms (R := O) (δ := (δ : ℂ)) D)
    refine ⟨w, hw, ?_⟩
    rwa [nestTrace, TL.diagram_comp, map_smul, TL.closureTrace_diagram, smul_eq_mul,
      PlanarMatching.loopCount_reflect_eq_loops,
      show (D.comp (PlanarMatching.petalNest a).reflect).closureCount = 0 from
        @Nat.card_of_isEmpty _ ⟨fun c => by
          induction c using Quotient.inductionOn with
          | h z => exact z.elim Fin.elim0 Fin.elim0⟩, pow_zero, mul_one] at e
  -- the row without strands
  have h0 : petalSize (0 : Fin g → ℕ) = 0 := by rw [PlanarMatching.petalSize_eq_sum]; simp
  have hempty : IsEmpty (Fin (petalSize (0 : Fin g → ℕ))) := by rw [h0]; infer_instance
  set D₀ : PlanarMatching 0 (petalSize (0 : Fin g → ℕ)) :=
    (PlanarMatching.id 0).cast rfl h0.symm
  obtain ⟨w₀, hw₀, e₀⟩ := key 0 D₀
  rw [show Gluing.loops (rowMap D₀) (rowMap (PlanarMatching.petalNest (0 : Fin g → ℕ))) = 0 from
    Gluing.loops_eq_of_label (fun x => isEmptyElim x) (fun c => c.elim0) (fun x => isEmptyElim x)
      (fun x => isEmptyElim x) (fun c => c.elim0) fun x => isEmptyElim x, pow_zero, one_smul] at e₀
  have hone : (Submodule.mkQ _ (petalVector A (δ : ℂ) (0 : Fin g → ℕ)
      (TL.diagram (δ : ℂ) D₀)) : bhmvStateSpace ℂ A [g]) = regionState g ℂ A 1 := by
    have hD : ∀ {N : ℕ} (h : 0 = N), TL.stableClose hδ0 N 1 =
        TL.diagram (δ : ℂ) ((PlanarMatching.id 0).cast rfl h) := by
      rintro N rfl
      rw [← TL.stableOf_id 0, TL.stableClose_stableOf]
      rfl
    rw [← rowVector_zero_one hδ0, rowVector, LinearMap.comp_apply, LinearMap.comp_apply,
      hD h0.symm]
  rw [hone] at e₀
  -- the loop
  have h2 : petalSize (Pi.single j 1 : Fin g → ℕ) = 2 := by
    rw [PlanarMatching.petalSize_eq_sum]
    simp [Pi.single_apply]
  set D₁ : PlanarMatching 0 (petalSize (Pi.single j 1 : Fin g → ℕ)) :=
    PlanarMatching.cup.cast rfl h2.symm
  obtain ⟨w₁, hw₁, e₁⟩ := key _ D₁
  have hloop : loopVector A hδ0 j = Submodule.mkQ _ (petalVector A (δ : ℂ) (Pi.single j 1)
      (TL.diagram (δ : ℂ) D₁)) := by
    rw [loopVector, rowVector, LinearMap.comp_apply, LinearMap.comp_apply]
    have hD : ∀ {N : ℕ} (h : 2 = N), TL.stableClose hδ0 N (TL.stableStrands (δ : ℂ)).cup =
        TL.diagram (δ : ℂ) (PlanarMatching.cup.cast rfl h) := by
      rintro N rfl
      rw [show (TL.stableStrands (δ : ℂ)).cup = TL.stableOf (TL.diagram (δ : ℂ) PlanarMatching.cup)
        from rfl, TL.stableClose_stableOf]
      rfl
    exact congrArg _ (congrArg _ (hD h2.symm))
  have hl : Gluing.loops (rowMap D₁) (rowMap (PlanarMatching.petalNest (Pi.single j 1))) = 1 := by
    have htwo : ∀ x y : Fin (petalSize (Pi.single j 1 : Fin g → ℕ)), x ≠ y →
        ∀ z, z = x ∨ z = y := fun x y hxy z => by
      have := x.isLt
      have := y.isLt
      have := z.isLt
      simp only [Ne, Fin.ext_iff] at hxy ⊢
      omega
    set r₀ : Fin (petalSize (Pi.single j 1 : Fin g → ℕ)) := ⟨0, by omega⟩
    refine Gluing.loops_eq_of_label (fun _ => (0 : Fin 1)) (fun _ => r₀) (fun _ => rfl)
      (fun _ => rfl) (fun c => (Fin.eq_zero c).symm) fun x => ?_
    rcases htwo x (rowMap D₁ x) (PlanarMatching.rowMap_ne D₁ x).symm r₀ with e | e
    · exact .inl e
    · exact .inr (.inl e)
  rw [hl, pow_one, ← hloop] at e₁
  -- `δ + 2` is a multiple of `h`
  refine ⟨w₁ + (2 : O) • w₀ + (⟨1 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2,
      sub_mem (one_mem O) (pow_mem (inv_mem_of_isPrimitiveRoot hord hAO) 2)⟩ : O) •
    bhmvStateSpace.vector ℂ A (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [g])),
    add_mem (add_mem hw₁ (Submodule.smul_mem _ _ hw₀))
      (Submodule.smul_mem _ _ vector_emptyLink_mem_vLattice), ?_⟩
  rw [sub_eq_iff_eq_add] at e₀ e₁
  rw [e₀, e₁]
  simp only [Subring.smul_def, smul_add, smul_smul]
  rw [show ((2 : O) : ℂ) = 2 from rfl]
  have hid : (δ : ℂ) + 2 = (1 - (A : ℂ) ^ 2) * (1 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := by
    have h1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
    rw [hδ]
    linear_combination (-((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) - 1) * h1
  rw [← hid]
  module

/-- **One step.**  An integral row is in `h ^ (C / 2)` times the span up to combs below the level
and `h` times an integral row. -/
theorem exists_step (c : Fin g → ℕ) (hc : ∀ j, c j < m)
    (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize c)) :
    ∃ (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize c)), ∃ w ∈ vLattice O A g,
      (Submodule.mkQ _ (petalVector A (δ : ℂ) c (TL.mapHom (δ : ℂ) O.subtype f)) :
          bhmvStateSpace ℂ A [g]) - (1 - (A : ℂ) ^ 2) ^ ((∑ j, c j) / 2) • w -
        (1 - (A : ℂ) ^ 2) • Submodule.mkQ _ (petalVector A (δ : ℂ) c
          (TL.mapHom (δ : ℂ) O.subtype f')) ∈
      Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
        (∀ j, (y.1.1 j : ℕ) ≤ c j) ∧ y.stickLevel < ∑ j, c j}) := by
  classical
  have hm : 1 ≤ m := by have := hp.out.two_le; omega
  obtain ⟨hπA, hπ, h2⟩ := residue_spec hord hAO hδ
  set π := Ideal.Quotient.mk (Ideal.span {1 - (⟨A, hAO⟩ : O) ^ 2})
  set M : Multiset (Fin g) := ∑ j, Multiset.replicate (2 * c j) j with hM
  have hcount : ∀ j, M.count j = 2 * c j := fun j => by
    simp [hM, Multiset.count_sum', Multiset.count_replicate]
  have hspan : TL.rowValue (petalLabel c) (TL.mapHom (π δ) π f) ∈
      standardSpan (O ⧸ Ideal.span {1 - (⟨A, hAO⟩ : O) ^ 2}) (fstVar _) (sndVar _) M := by
    rw [TL.rowValue_eq_sum]
    refine Submodule.sum_mem _ fun D _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (PlanarMatching.rowBracket_mem_standardSpan h2 c D hcount)
  obtain ⟨f₁, hval, w, hw, hvec⟩ := hasClassicalValue_of_mem_standardSpan hδ hπ (by omega) hord hAO
    (inv_mem_of_isPrimitiveRoot hord hAO) hπA Ideal.Quotient.mk_surjective h2 c hcount hspan
  have h0 : TL.rowValue (petalLabel c) (TL.mapHom (π δ) π (f - f₁)) = 0 := by
    rw [map_sub, map_sub, hval, sub_self]
  have hdiv : ∀ D : PlanarMatching 0 (petalSize c), ∃ y : O,
      (∀ x, petalLabel c x ≠ petalLabel c (rowMap D x)) →
        (TL.basis δ 0 (petalSize c)).repr (f - f₁) D = (1 - (⟨A, hAO⟩ : O) ^ 2) * y := fun D => by
    by_cases hD : ∀ x, petalLabel c x ≠ petalLabel c (rowMap D x)
    · have hr := TL.repr_eq_zero_of_rowValue_eq_zero (PlanarMatching.petalLabel_mono c) h0 hD
      rw [TL.repr_mapHom] at hr
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hr)
      exact ⟨y, fun _ => by rw [← hy, mul_comm]⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose y hy using hdiv
  refine ⟨∑ D ∈ univ.filter (fun D => ∀ x, petalLabel c x ≠ petalLabel c (rowMap D x)),
    y D • TL.diagram δ D, w, hw, ?_⟩
  rw [← hvec, ← map_sub, ← map_sub, ← map_sub, TL.mapHom_eq_sum, map_sum (TL.mapHom _ _)]
  simp only [TL.mapHom_smul, TL.mapHom_diagram, map_sum, map_smul, Subring.coe_subtype, smul_sum,
    smul_smul]
  rw [← sum_filter_add_sum_filter_not univ
      (fun D => ∀ x, petalLabel c x ≠ petalLabel c (rowMap D x)),
    add_sub_right_comm, ← sum_sub_distrib,
    sum_eq_zero (s := univ.filter fun D => ∀ x, petalLabel c x ≠ petalLabel c (rowMap D x))
      fun D hD => by
      rw [mem_filter] at hD
      rw [hy D hD.2, sub_eq_zero]
      rfl, zero_add]
  refine Submodule.sum_mem _ fun D hD => ?_
  rw [mem_filter] at hD
  obtain ⟨x, hx⟩ := not_forall.1 hD.2
  refine Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono ?_)
    (mkQ_petalVector_diagram_mem_of_return hm hord hδ hδ0 c hc D x (not_not.1 hx)))
  rintro z ⟨hz, j, hj⟩
  exact ⟨hz, sum_lt_sum (fun i _ => ((z.stick_spec i).2.trans (hz i))) ⟨j, mem_univ j, hj⟩⟩

/-- **The top of an integral row.**  Up to combs below the level an integral row with bundles `c`
is `h ^ (C / 2)` times a vector of the span. -/
theorem exists_mem_vLattice_petalVector (c : Fin g → ℕ) (hc : ∀ j, c j < m)
    (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize c)) :
    ∃ w ∈ vLattice O A g,
      (Submodule.mkQ _ (petalVector A (δ : ℂ) c (TL.mapHom (δ : ℂ) O.subtype f)) :
          bhmvStateSpace ℂ A [g]) - (1 - (A : ℂ) ^ 2) ^ ((∑ j, c j) / 2) • w ∈
      Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
        (∀ j, (y.1.1 j : ℕ) ≤ c j) ∧ y.stickLevel < ∑ j, c j}) := by
  set k := (∑ j, c j) / 2
  set U := Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
    (∀ j, (y.1.1 j : ℕ) ≤ c j) ∧ y.stickLevel < ∑ j, c j})
  set h : ℂ := 1 - (A : ℂ) ^ 2
  suffices H : ∀ (i : ℕ) (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize c)),
      ∃ f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize c), ∃ w ∈ vLattice O A g,
        (Submodule.mkQ _ (petalVector A (δ : ℂ) c (TL.mapHom (δ : ℂ) O.subtype f)) :
          bhmvStateSpace ℂ A [g]) - h ^ k • w -
          h ^ i • Submodule.mkQ _ (petalVector A (δ : ℂ) c (TL.mapHom (δ : ℂ) O.subtype f')) ∈ U by
    obtain ⟨f', w, hw, e⟩ := H k f
    refine ⟨_, add_mem hw (mkQ_petalVector_mem_vLattice hord hAO hδ c f'), ?_⟩
    rwa [sub_sub, ← smul_add] at e
  have hsplit : ∀ (i : ℕ) (x y z v w : bhmvStateSpace ℂ A [g]),
      x - h ^ k • (v + h • w) - h ^ (i + 1) • z =
        (x - h ^ k • v - h • y) + h • (y - h ^ k • w - h ^ i • z) := fun i x y z v w => by
    rw [pow_succ']
    module
  intro i
  induction i with
  | zero => exact fun f => ⟨f, 0, zero_mem _, by simp⟩
  | succ i ih =>
    intro f
    obtain ⟨f₁, w₁, hw₁, e₁⟩ := exists_step hord hAO hδ hδ0 c hc f
    obtain ⟨f₂, w₂, hw₂, e₂⟩ := ih f₁
    refine ⟨f₂, w₁ + h • w₂, add_mem hw₁
      ((vLattice O A g).smul_mem (⟨h, sub_mem (one_mem O) (pow_mem hAO 2)⟩ : O) hw₂), ?_⟩
    rw [hsplit i _ (Submodule.mkQ _ (petalVector A (δ : ℂ) c
      (TL.mapHom (δ : ℂ) O.subtype f₁)))]
    exact U.add_mem e₁ (U.smul_mem h e₂)

/-- **The top lemma.**  At and above its level a rescaled graph-like vector is a vector of the
span of the links coloured by powers of `v`. -/
theorem exists_mem_vLattice_sub_graphVector (x : LollipopPath (2 * m - 1) m g) :
    ∃ T ∈ vLattice O A g, T - ((1 - (A : ℂ) ^ 2) ^ x.exponent)⁻¹ • graphVector A hδ0 x ∈
      Submodule.span ℂ (lollipopVector A hδ0 ''
        {y : LollipopPath (2 * m - 1) m g | y.stickLevel < x.stickLevel}) := by
  classical
  have hm : 1 ≤ m := by have := hp.out.two_le; omega
  set h : ℂ := 1 - (A : ℂ) ^ 2
  have hh : h ≠ 0 := sub_ne_zero.2 (Ne.symm (sq_ne_one_of_isPrimitiveRoot hord))
  set c : Fin g → ℕ := fun j => (x.1.2.1 j : ℕ) / 2 with hcdef
  have hc : ∀ j, c j ≤ x.1.1 j := fun j => (x.stick_spec j).2
  set n : Fin g → ℕ := fun j => (x.1.1 j : ℕ) - c j with hn
  set U := fun j => stateMul g ℂ A (loopVector A hδ0 j) + (2 : ℂ) • (1 : Module.End ℂ _) with hU
  -- the comb with loops half the sticks
  have hf₀ := TL.lollipopForkPath_mem_stableIntegralHoms (R := O) (δ := (δ : ℂ)) δ.2
    (r := 2 * m + 1) (q := A ^ 2) (fun d hd => qInt_mem_of_mem hm hord hAO hd) (k := 2 * m - 1)
    (by omega) x.halve.colours_zero (fun t ht => x.halve.truncatedCG_sticks (t := t) ht)
    (N := g) fun t ht => x.halve.truncatedCG_colours (t := t) ht
  rw [x.halve.colours_self, TL.sum_range_add_self_eq_petalSize c x.halve.loops_eq] at hf₀
  obtain ⟨f₀, hf₀⟩ := TL.exists_mapHom_eq (TL.stableClose_mem_integralHoms hδ0 hf₀)
  have hcomb : lollipopVector A hδ0 x.halve =
      Submodule.mkQ _ (petalVector A (δ : ℂ) c (TL.mapHom (δ : ℂ) O.subtype f₀)) :=
    congrArg (fun f => Submodule.mkQ _ (petalVector A (δ : ℂ) c f)) hf₀.symm
  obtain ⟨w₀, hw₀, e₀⟩ := exists_mem_vLattice_petalVector hord hAO hδ hδ0 c
    (fun j => (hc j).trans_lt (x.1.1 j).isLt) f₀
  rw [← hcomb, show ∑ j, c j = x.stickLevel from rfl] at e₀
  -- the loops one at a time
  let low : (Fin g → ℕ) → Submodule ℂ (bhmvStateSpace ℂ A [g]) := fun v =>
    Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
      (∀ j, (y.1.1 j : ℕ) ≤ v j) ∧ y.stickLevel < x.stickLevel})
  have key : ∀ L : List (Fin g), (∀ j, c j + L.count j < m) →
      ∃ w ∈ vLattice O A g, (L.map U).prod (lollipopVector A hδ0 x.halve) -
        h ^ (L.length + x.stickLevel / 2) • w ∈ low fun j => c j + L.count j := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨w₀, hw₀, ?_⟩
      simpa [low] using e₀
    | cons i L ih =>
      intro hL
      have hcount : ∀ j, (i :: L).count j = L.count j + if j = i then 1 else 0 := fun j => by
        simp [List.count_cons, eq_comm (a := i)]
      obtain ⟨w, hw, e⟩ := ih fun j => by have := hL j; rw [hcount] at this; omega
      obtain ⟨v, hv, hvi⟩ := exists_loopVector_add_two hord hAO hδ hδ0 i
      have hone : ∀ z, U i z = h • stateMul g ℂ A v z := fun z => by
        rw [← LinearMap.smul_apply, ← map_smul, ← hvi, map_add, map_smul]
        simp only [hU, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
          stateMul_regionState_one]
      refine ⟨stateMul g ℂ A v w, stateMul_mem_vLattice O A hv hw, ?_⟩
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.length_cons,
        show L.length + 1 + x.stickLevel / 2 = L.length + x.stickLevel / 2 + 1 by omega,
        pow_succ, mul_smul, ← hone w, ← map_smul, ← map_sub]
      refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ :
        low (fun j => c j + L.count j) ≤ Submodule.comap (U i) _) e)
      rintro _ ⟨y, ⟨hy, hlev⟩, rfl⟩
      have hi : (y.1.1 i : ℕ) + 1 < m := by
        have := hy i
        have h' := hL i
        dsimp only at this
        rw [hcount, if_pos rfl] at h'
        omega
      rw [SetLike.mem_coe, Submodule.mem_comap, hU, LinearMap.add_apply, LinearMap.smul_apply,
        Module.End.one_apply]
      refine Submodule.add_mem _ (Submodule.span_mono (Set.image_mono fun z hz => ?_)
        (stateMul_loopVector_mem_span hm hord hδ hδ0 i y hi))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, ⟨fun j => (hy j).trans ?_, hlev⟩, rfl⟩))
      · refine ⟨fun j => (hz.2 j).trans ?_, ?_⟩
        · have := hy j
          dsimp only at this ⊢
          rw [hcount]; omega
        · have hl : z.stickLevel = y.stickLevel := by
            simp only [LollipopPath.stickLevel, hz.1]
          rw [hl]; exact hlev
      · dsimp only; rw [hcount]; omega
  set L := (List.finRange g).flatMap fun j => List.replicate (n j) j with hLdef
  have hflat : ∀ l : List (Fin g),
      ((l.flatMap fun j => List.replicate (n j) j).map U).prod =
        (l.map fun j => U j ^ n j).prod ∧
      (l.flatMap fun j => List.replicate (n j) j).length = (l.map n).sum ∧
      ∀ i, (l.flatMap fun j => List.replicate (n j) j).count i =
        (l.map fun j => if j = i then n j else 0).sum := fun l => by
    induction l with
    | nil => simp
    | cons j l ih =>
      refine ⟨?_, ?_, fun i => ?_⟩
      · simp [ih.1, List.prod_replicate]
      · simp [ih.2.1]
      · simp [ih.2.2 i, List.count_replicate]
  obtain ⟨hprod, hlen, hcnt⟩ := hflat (List.finRange g)
  have hcnt' : ∀ i, L.count i = n i := fun i => by
    rw [hLdef, hcnt i, ← Fin.sum_univ_def (fun j => if j = i then n j else 0)]
    simp
  obtain ⟨w, hw, e⟩ := key L fun j => by
    rw [hcnt', hn]
    dsimp only
    have := hc j
    have := (x.1.1 j).isLt
    omega
  rw [hLdef, hprod, hlen, ← Fin.sum_univ_def n, ← List.ofFn_eq_map] at e
  change graphVector A hδ0 x - h ^ x.exponent • w ∈ _ at e
  refine ⟨w, hw, ?_⟩
  have e' := Submodule.smul_mem _ (-(h ^ x.exponent)⁻¹) (Submodule.span_mono (Set.image_mono
    (t := {y : LollipopPath (2 * m - 1) m g | y.stickLevel < x.stickLevel}) fun _ hy => hy.2) e)
  rwa [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ (pow_ne_zero _ hh), neg_one_smul, neg_smul,
    neg_sub_neg] at e'

end BHMVPlanar

end Canon

end
