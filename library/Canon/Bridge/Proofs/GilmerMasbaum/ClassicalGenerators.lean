/-
Eyeglasses and tripods: integral rows with prescribed classical values in powers of `h` times the
span of the links coloured by powers of `v`.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LinkCongruence
import Canon.Bridge.Proofs.GilmerMasbaum.RowCrossings
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingWord
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegLoops

/-!
# Classical values held by the span of the `v`-links

A row of petals closed below by an integral morphism has a classical value over every ring in
which `δ = -2`, the value of its tensor with one vector for each petal.  An eyeglass, the two
nested arcs between two petals less their trivial part, has closure `0` by the nests, so it lies
in `h` times the span of the links coloured by powers of `v`, and its value is a square of a
bracket; a tripod gives in the same way a product of three brackets along a triangle.

## Main definitions

* `Canon.BHMVPlanar.HasClassicalValue`: a value held in `h ^ k` times the span.

## Main results

* `Canon.BHMVPlanar.hasClassicalValue_eyeglass`;
* `Canon.BHMVPlanar.hasClassicalValue_tripod`.
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (petalSize petalNest petalPlace rowMap)

namespace Canon

namespace Gluing

/-- The loops of two pairings, from labels of the classes and short walks to representatives. -/
theorem loops_eq_of_label {V : Type*} {p q : V → V} {r : ℕ} (f : V → Fin r) (rep : Fin r → V)
    (hp : ∀ x, f (p x) = f x) (hq : ∀ x, f (q x) = f x) (hrep : ∀ c, f (rep c) = c)
    (hwalk : ∀ x, rep (f x) = x ∨ rep (f x) = p x ∨ rep (f x) = q x ∨ rep (f x) = p (q x) ∨
      rep (f x) = q (p x) ∨ rep (f x) = p (q (p x)) ∨ rep (f x) = q (p (q x))) :
    loops p q = r := by
  set s := Relation.EqvGen.setoid fun a b => p a = b ∨ q a = b
  have sp : ∀ x, s x (p x) := fun x => .rel _ _ (.inl rfl)
  have sq : ∀ x, s x (q x) := fun x => .rel _ _ (.inr rfl)
  have hto : ∀ x, s x (rep (f x)) := fun x => by
    rcases hwalk x with e | e | e | e | e | e | e
    · rw [e]
    · rw [e]; exact sp x
    · rw [e]; exact sq x
    · rw [e]; exact s.trans' (sq x) (sp _)
    · rw [e]; exact s.trans' (sp x) (sq _)
    · rw [e]; exact s.trans' (sp x) (s.trans' (sq _) (sp _))
    · rw [e]; exact s.trans' (sq x) (s.trans' (sp _) (sq _))
  have hinv : ∀ x y, s x y → f x = f y := fun x y h => by
    induction h with
    | rel a b h =>
      rcases h with rfl | rfl
      · exact (hp a).symm
      · exact (hq a).symm
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  let e : Quotient s ≃ Fin r :=
    { toFun := Quotient.lift f hinv
      invFun := fun c => Quotient.mk s (rep c)
      left_inv := Quotient.ind fun x => Quotient.sound (s.symm' (hto x))
      right_inv := hrep }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin r))

end Gluing

namespace PlanarMatching

variable {g n : ℕ}

theorem petalLabel_mono (a : Fin g → ℕ) : Monotone (petalLabel a) := by
  intro r r' h
  obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a r
  obtain ⟨j', s', i', rfl⟩ := exists_petalPlace a r'
  rw [petalLabel_petalPlace, petalLabel_petalPlace]
  by_contra hj
  exact absurd (petalPlace_lt a (.inl (not_le.1 hj))) (not_lt.2 h)

/-- The matching of a row with given arcs. -/
def rowMatching (σ : Fin n → Fin n) (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x)
    (hnc : ∀ x y : Fin n, ¬(y < x ∧ σ x < y ∧ σ y < σ x)) : PlanarMatching 0 n where
  partner := Sum.elim Fin.elim0 fun x => Sum.inr (σ x)
  partner_involutive := by
    rintro (z | x)
    · exact z.elim0
    · simp [hinv]
  partner_ne := by
    rintro (z | x)
    · exact z.elim0
    · simpa using hne x
  noncrossing := by
    rintro (z | x) (w | y)
    · exact z.elim0
    · exact z.elim0
    · exact w.elim0
    · have := hnc x y
      simp only [Sum.elim_inr, boundaryPosition_inr, Fin.lt_def] at this ⊢
      omega

theorem rowMap_rowMatching (σ : Fin n → Fin n) (hinv hne hnc) :
    rowMap (rowMatching σ hinv hne hnc) = σ := funext fun x => Sum.inr_injective (α := Fin 0) (by
  rw [← partner_inr_eq]
  rfl)

theorem rowMap_cast {m : ℕ} (h : n = m) (D : PlanarMatching 0 n) (x : Fin n) :
    rowMap (D.cast rfl h) (Fin.cast h x) = Fin.cast h (rowMap D x) := by
  subst h
  rfl

/-- An increasing listing of a row by petals identifies the nests and the petals. -/
theorem petalNest_eq_cast {a : Fin g → ℕ} (h : n = petalSize a) (pl : Fin n → Σ j, Bool × Fin (a j))
    (hpl : StrictMono fun x => petalEquiv a (pl x)) (σ : Fin n → Fin n) (hinv hne hnc)
    (hσ : ∀ x, petalPlace a (pl x).1 (!(pl x).2.1) (pl x).2.2.rev = petalEquiv a (pl (σ x))) :
    petalNest a = (rowMatching σ hinv hne hnc).cast rfl h ∧
      ∀ x, petalLabel a (Fin.cast h x) = (pl x).1 := by
  have hcast : ∀ x, petalEquiv a (pl x) = Fin.cast h x := by
    intro x
    have h₁ := (hpl.comp (g := fun x => petalEquiv a (pl x))
      (f := Fin.cast (h.symm)) fun _ _ h' => h').range_inj (strictMono_id (α := Fin (petalSize a)))
    have h₂ : Function.Surjective fun x => petalEquiv a (pl x) :=
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨hpl.injective, by simpa using h⟩).2
    have e := congrFun (h₁.1 (by
      rw [Set.range_id, Set.range_eq_univ]
      exact h₂.comp fun x => ⟨Fin.cast h x, by simp⟩)) (Fin.cast h x)
    simpa using e
  refine ⟨rowMap_injective (funext fun r => ?_), fun x => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, Fin.cast h x = r := ⟨Fin.cast h.symm r, by simp⟩
    rw [rowMap_cast, rowMap_rowMatching, ← hcast (σ x), ← hσ, ← rowMap_petalNest,
      ← hcast x, petalEquiv_apply]
  · rw [← hcast, petalEquiv_apply, petalLabel_petalPlace]

end PlanarMatching

namespace TL

open PlanarMatching

/-- The value of a matching moved along an equality of numbers of points. -/
theorem rowValue_diagram_cast {κ : Type*} [CommRing κ] {δ : κ} {g n m : ℕ} (h : n = m)
    (blk : Fin m → Fin g) (D : PlanarMatching 0 n) :
    rowValue blk (diagram δ (D.cast rfl h)) = rowBracket κ (blk ∘ Fin.cast h) D := by
  subst h
  exact rowValue_diagram blk D

end TL

namespace BHMVPlanar

open PlanarMatching (petalLabel rowMatching)

variable {g p : ℕ} [Fact p.Prime] {A : ℂˣ} {O : Subring ℂ} {κ : Type*} [CommRing κ]

variable (A) in
/-- An integral row of petals with classical value `P` whose vector is in `h ^ k` times the span
of the links coloured by powers of `v`. -/
def HasClassicalValue (π : O →+* κ) (δ : O) (a : Fin g → ℕ) (k : ℕ)
    (P : MvPolynomial (Fin g × Bool) κ) : Prop :=
  ∃ f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a),
    TL.rowValue (petalLabel a) (TL.mapHom (π δ) π f) = P ∧
      ∃ w ∈ vLattice O A g,
        (Submodule.mkQ _ (petalVector A (δ : ℂ) a (TL.mapHom (δ : ℂ) O.subtype f)) :
          bhmvStateSpace ℂ A [g]) = (1 - (A : ℂ) ^ 2) ^ k • w

variable {π : O →+* κ} {δ : O} {a : Fin g → ℕ} {k : ℕ}

theorem HasClassicalValue.zero : HasClassicalValue A π δ a k 0 :=
  ⟨0, by simp, 0, zero_mem _, by simp⟩

theorem HasClassicalValue.add {P P' : MvPolynomial (Fin g × Bool) κ}
    (h : HasClassicalValue A π δ a k P) (h' : HasClassicalValue A π δ a k P') :
    HasClassicalValue A π δ a k (P + P') := by
  obtain ⟨f, rfl, w, hw, e⟩ := h
  obtain ⟨f', rfl, w', hw', e'⟩ := h'
  exact ⟨f + f', by simp, w + w', add_mem hw hw', by rw [map_add, map_add, map_add, e, e', smul_add]⟩

theorem HasClassicalValue.smul {P : MvPolynomial (Fin g × Bool) κ}
    (h : HasClassicalValue A π δ a k P) (c : O) :
    HasClassicalValue A π δ a k (π c • P) := by
  obtain ⟨f, rfl, w, hw, e⟩ := h
  refine ⟨c • f, by rw [TL.mapHom_smul, map_smul], c • w, Submodule.smul_mem _ _ hw, ?_⟩
  rw [TL.mapHom_smul, map_smul, map_smul, e, Subring.smul_def, smul_comm]
  rfl

variable (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hAO : (A : ℂ) ∈ O)
  (hδ : (δ : ℂ) = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hπ : π δ = -2)
include hp2 hA hAO hδ hπ

/-- Two matchings on the same listing of a row whose combination has no closure by the nests. -/
theorem hasClassicalValue_of_two {n : ℕ} (h : n = petalSize a) (lab : Fin n → Fin g)
    (hlab : ∀ x, petalLabel a (Fin.cast h x) = lab x) (D S : PlanarMatching 0 n)
    (hN : petalNest a = S.cast rfl h) (e l l' : ℕ)
    (hl : Gluing.loops (rowMap D) (rowMap S) = l) (hl' : Gluing.loops (rowMap S) (rowMap S) = l')
    (hel : e + l = l') (hS : ∃ x, lab x = lab (rowMap S x)) :
    HasClassicalValue A π δ a 1
      ((-2 : κ) ^ e • PlanarMatching.rowBracket κ lab D) := by
  set f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a) :=
    δ ^ e • TL.diagram δ (D.cast rfl h) - TL.diagram δ (S.cast rfl h) with hf
  have hlab' : petalLabel a ∘ Fin.cast h = lab := funext hlab
  refine ⟨f, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hS
    rw [hf, map_sub, TL.mapHom_smul, TL.mapHom_diagram, TL.mapHom_diagram, map_sub, map_smul,
      TL.rowValue_diagram_cast, TL.rowValue_diagram_cast, hlab',
      PlanarMatching.rowBracket_eq_zero hx, sub_zero, map_pow, hπ]
  have hmem := TL.mapHom_mem_integralHoms f
  have htrace : nestTrace (δ : ℂ) a (TL.mapHom (δ : ℂ) O.subtype f) = 0 := by
    have hd : ∀ E : PlanarMatching 0 n, nestTrace (δ : ℂ) a (TL.diagram (δ : ℂ) (E.cast rfl h)) =
        (δ : ℂ) ^ Gluing.loops (rowMap E) (rowMap S) := by
      intro E
      rw [nestTrace, hN]
      clear hN hlab hlab' hf hmem f
      subst h
      simp only [PlanarMatching.cast]
      rw [TL.diagram_comp, map_smul, TL.closureTrace_diagram, smul_eq_mul,
        PlanarMatching.loopCount_reflect_eq_loops,
        show (E.comp S.reflect).closureCount = 0 from @Nat.card_of_isEmpty _ ⟨fun c => by
          induction c using Quotient.inductionOn with
          | h z => exact z.elim Fin.elim0 Fin.elim0⟩, pow_zero, mul_one]
    rw [hf, map_sub, TL.mapHom_smul, TL.mapHom_diagram, TL.mapHom_diagram, nestTrace,
      Preadditive.sub_comp, Linear.smul_comp, map_sub, map_smul, map_pow]
    change (δ : ℂ) ^ e • nestTrace _ a _ - nestTrace _ a _ = 0
    rw [hd, hd, hl, hl', smul_eq_mul, ← pow_add, hel, sub_self]
  obtain ⟨w, hw, hvec⟩ := exists_mkQ_petalVector_eq_smul hp2 hA hAO hδ hmem (zero_mem O)
    (by rw [htrace, mul_zero])
  exact ⟨w, hw, by rw [pow_one]; exact hvec⟩

/-- **An eyeglass**: the square of a bracket, in `h` times the span. -/
theorem hasClassicalValue_eyeglass {i j : Fin g} (hij : i < j) :
    HasClassicalValue A π δ (Pi.single i 1 + Pi.single j 1) 1
      ((-2 : κ) • BracketMonomial.monomial (PlanarMatching.fstVar κ) (PlanarMatching.sndVar κ)
        [(i, j), (i, j)]) := by
  set a : Fin g → ℕ := Pi.single i 1 + Pi.single j 1 with ha
  have hi : a i = 1 := by simp [ha, hij.ne]
  have hj : a j = 1 := by simp [ha, hij.ne']
  let pl : Fin 4 → Σ t, Bool × Fin (a t) :=
    ![⟨i, false, ⟨0, by omega⟩⟩, ⟨i, true, ⟨0, by omega⟩⟩, ⟨j, false, ⟨0, by omega⟩⟩,
      ⟨j, true, ⟨0, by omega⟩⟩]
  have h : 4 = petalSize a := by
    rw [PlanarMatching.petalSize_eq_sum]
    simp [ha, Finset.sum_add_distrib, Pi.single_apply, mul_add]
  have hpl : StrictMono fun x => PlanarMatching.petalEquiv a (pl x) := by
    refine Fin.strictMono_iff_lt_succ.2 fun x => ?_
    fin_cases x <;> refine PlanarMatching.petalPlace_lt a ?_ <;> simp [pl, hij]
  obtain ⟨hN, hlab⟩ := PlanarMatching.petalNest_eq_cast h pl hpl ![1, 0, 3, 2] (by decide)
    (by decide) (by decide) fun x => by
      fin_cases x <;> refine congrArg _ (Fin.ext ?_) <;> simp [pl, Fin.val_rev, hi, hj]
  have hD := hasClassicalValue_of_two hp2 hA hAO hδ hπ h _ hlab
    (rowMatching ![3, 2, 1, 0] (by decide) (by decide) (by decide)) _ hN 1 1 2
    (by
      rw [PlanarMatching.rowMap_rowMatching, PlanarMatching.rowMap_rowMatching]
      exact Gluing.loops_eq_of_label (fun _ => (0 : Fin 1)) (fun _ => 0) (fun _ => rfl)
        (fun _ => rfl) (by decide) (by decide))
    (by
      rw [PlanarMatching.rowMap_rowMatching]
      exact Gluing.loops_eq_of_label ![0, 0, 1, 1] ![0, 2] (by decide) (by decide) (by decide)
        (by decide))
    rfl ⟨0, by rw [PlanarMatching.rowMap_rowMatching]; rfl⟩
  rw [pow_one] at hD
  convert hD using 2
  rw [PlanarMatching.rowBracket, show PlanarMatching.leftEnds
    (rowMatching (![3, 2, 1, 0] : Fin 4 → Fin 4) (by decide) (by decide) (by decide)) = {0, 1} by
      ext x
      rw [PlanarMatching.mem_leftEnds, PlanarMatching.rowMap_rowMatching]
      fin_cases x <;> simp,
    prod_pair (by decide), PlanarMatching.rowMap_rowMatching]
  simp [pl, BracketMonomial.monomial]

/-- **A tripod**: a triangle of brackets, in `h` times the span. -/
theorem hasClassicalValue_tripod {i j l : Fin g} (hij : i < j) (hjl : j < l) :
    HasClassicalValue A π δ (Pi.single i 1 + Pi.single j 1 + Pi.single l 1) 1
      ((-4 : κ) • BracketMonomial.monomial (PlanarMatching.fstVar κ) (PlanarMatching.sndVar κ)
        [(i, j), (j, l), (l, i)]) := by
  set a : Fin g → ℕ := Pi.single i 1 + Pi.single j 1 + Pi.single l 1 with ha
  have hil : i < l := hij.trans hjl
  have hi : a i = 1 := by simp [ha, hij.ne, hil.ne]
  have hj : a j = 1 := by simp [ha, hij.ne', hjl.ne]
  have hl : a l = 1 := by simp [ha, hil.ne', hjl.ne']
  let pl : Fin 6 → Σ t, Bool × Fin (a t) :=
    ![⟨i, false, ⟨0, by omega⟩⟩, ⟨i, true, ⟨0, by omega⟩⟩, ⟨j, false, ⟨0, by omega⟩⟩,
      ⟨j, true, ⟨0, by omega⟩⟩, ⟨l, false, ⟨0, by omega⟩⟩, ⟨l, true, ⟨0, by omega⟩⟩]
  have h : 6 = petalSize a := by
    rw [PlanarMatching.petalSize_eq_sum]
    simp [ha, Finset.sum_add_distrib, Pi.single_apply, mul_add]
  have hpl : StrictMono fun x => PlanarMatching.petalEquiv a (pl x) := by
    refine Fin.strictMono_iff_lt_succ.2 fun x => ?_
    fin_cases x <;> refine PlanarMatching.petalPlace_lt a ?_ <;> simp [pl, hij, hjl]
  obtain ⟨hN, hlab⟩ := PlanarMatching.petalNest_eq_cast h pl hpl ![1, 0, 3, 2, 5, 4] (by decide)
    (by decide) (by decide) fun x => by
      fin_cases x <;> refine congrArg _ (Fin.ext ?_) <;> simp [pl, Fin.val_rev, hi, hj, hl]
  have hD := hasClassicalValue_of_two hp2 hA hAO hδ hπ h _ hlab
    (rowMatching ![5, 2, 1, 4, 3, 0] (by decide) (by decide) (by decide)) _ hN 2 1 3
    (by
      rw [PlanarMatching.rowMap_rowMatching, PlanarMatching.rowMap_rowMatching]
      exact Gluing.loops_eq_of_label (fun _ => (0 : Fin 1)) (fun _ => 0) (fun _ => rfl)
        (fun _ => rfl) (by decide) (by decide))
    (by
      rw [PlanarMatching.rowMap_rowMatching]
      exact Gluing.loops_eq_of_label ![0, 0, 1, 1, 2, 2] ![0, 2, 4] (by decide) (by decide)
        (by decide) (by decide))
    rfl ⟨0, by rw [PlanarMatching.rowMap_rowMatching]; rfl⟩
  convert hD using 1
  rw [PlanarMatching.rowBracket, show PlanarMatching.leftEnds
    (rowMatching (![5, 2, 1, 4, 3, 0] : Fin 6 → Fin 6) (by decide) (by decide) (by decide)) =
      {0, 1, 3} by
      ext x
      rw [PlanarMatching.mem_leftEnds, PlanarMatching.rowMap_rowMatching]
      fin_cases x <;> simp,
    prod_insert (by decide), prod_pair (by decide), PlanarMatching.rowMap_rowMatching]
  simp [pl, BracketMonomial.monomial, BracketMonomial.bracket, MvPolynomial.smul_eq_C_mul,
    map_ofNat]
  ring

end BHMVPlanar

end Canon

end
