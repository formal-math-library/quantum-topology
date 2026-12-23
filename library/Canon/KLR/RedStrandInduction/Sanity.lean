import Canon.GradedModule.Restriction.Sanity
import Canon.KLR.RedStrandInduction
import Canon.KLR.TensorProductK0
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.InduceHom
import Canon.Lemmas.KLR.RedStrandFlip
import Canon.Lemmas.KLR.RedStrandHom
import Canon.Lemmas.KLR.RedStrandOneBlack
import Canon.Lemmas.KLR.StrandAdditionInduce
import Canon.Lemmas.KLR.TensorProductBlocks
import Canon.Lemmas.KTheory.Induction

/-!
# Tests for the induction and restriction functors along a new red strand

Tests for `KLR.TensorProductAlgebra.redStrandFunctors` and for the homomorphism
`KLR.TensorProductAlgebra.redStrandFunctors.hom` under it. Write `φ` for the homomorphism and
`e_ℓ = φ(1)`.

* The homomorphism: an idempotent, a dot or a crossing goes to the same picture with the new
  red strand on the right of all strands (`hom_idem`, `hom_mk_dot`, `hom_mk_cross`,
  `hom_mk_up_and_down`); the unit goes to the sum of the idempotents whose last strand is red
  (`hom_one`); the image lies in `e_ℓ T^λ e_ℓ` (`hom_one_mul_hom_mul_hom_one`); the
  homomorphism commutes with the reflection of diagrams, which turns right modules into left
  modules (`flip_hom`).
* The unit is kept without black strands (`hom_one_of_no_black`); with one red strand in all
  and a black strand the homomorphism is zero (`hom_eq_zero_of_one_red`); for one black strand
  `e_ℓ` is the unit minus the idempotent of the diagram with the black strand on the right of
  all red strands (`hom_one_add_idem_onePos`), which it kills (`hom_one_mul_idem_onePos`), so
  that `e_ℓ ≠ 1` (`hom_one_ne_one`) and, with two red strands at least, `e_ℓ ≠ 0`
  (`hom_one_ne_zero`); the crossing of the black strand with a red strand other than the first
  one has a non-zero image (`hom_mk_up_ne_zero`).
* Induction: `b φ(a) ⊗ m = b ⊗ a m`, no shift of the grading, the classes generate, morphisms
  (`fst_mk_mul_hom`, `fst_mk_mul_hom_one`, `fst_mk_mem_deg`, `fst_closure_range_mk`,
  `fst_map_mk`); finitely generated projective modules are preserved and `T^{λ⁻} e(s)` goes to
  `T^λ e(s')` (`isFGProjective_fst`, `nonempty_fst_projModule_iso`).
* Restriction: the elements fixed by `e_ℓ`, with the action through `φ` and the degrees of `N`
  (`snd_range`, `snd_smul`, `snd_mem_deg_iff`, `snd_map`); finite dimension is preserved
  (`isFiniteDimensional_snd`).
* The second functor is right adjoint to the first one (`nonempty_adjunction`,
  `exists_adjunction_unit_and_counit`).
* The functor `I_μ` of a list `λ` and a weight `μ` is the first functor for the list
  `(λ₁, …, λ_ℓ, μ)` (`exists_fst_snoc_heq`).
* Examples: no black strand (`snd_surjective_of_no_black`); one red strand in all
  (`snd_eq_zero_of_one_red`, `fst_eq_zero_of_one_red`); one black strand and two red strands at
  least (`snd_regular_hom_one_mem_deg_iff`, `idem_onePos_not_mem_snd_regular`,
  `fst_regular_mk_one_one_mem_deg_iff`).
-/

namespace KLR.TensorProductAlgebra.RedStrandFunctorsSanity

universe u v

open CategoryTheory GradedModuleCatB

open StendhalTriple (onePos)

/-! ### The homomorphism: values on the generators -/

section Hom

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) (ν : Multiset I)

/-- The idempotent `e(i, κ)` goes to the idempotent of the triple with the same labels of the
black strands, in which the old red strands have the same black strands on their left and the
new red strand, the last one, has all black strands on its left. -/
theorem hom_idem (s : StendhalTriple (Fin.init lam) ν) :
    ∃ t : StendhalTriple lam ν,
      redStrandFunctors.hom Q lam ν (idem Q (Fin.init lam) s) = idem Q lam t ∧
        t.seq = s.seq ∧ (∀ m : Fin l, t.kappa m.castSucc = s.kappa m) ∧
          t.kappa (Fin.last l) = Fin.last (Multiset.card ν) :=
  ⟨s.addRed lam, redStrandFunctors.hom_idem Q lam ν s, rfl,
    StendhalTriple.addRed_kappa_castSucc lam s, StendhalTriple.addRed_kappa_last lam s⟩

/-- A dot on the black strand `a` goes to the dot on the same strand. -/
theorem hom_mk_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple (Fin.init lam) ν) :
    redStrandFunctors.hom Q lam ν (mk Q (Fin.init lam) (StendhalAlgebra.dot Q (Fin.init lam) a s)) =
      mk Q lam (StendhalAlgebra.dot Q lam a (s.addRed lam)) := by
  rw [redStrandFunctors.hom_mk, StendhalAlgebra.addRed_dot]

/-- A crossing of two neighbouring black strands goes to the crossing of the same strands. -/
theorem hom_mk_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple (Fin.init lam) ν)
    (h : s.Adjacent a) :
    redStrandFunctors.hom Q lam ν
        (mk Q (Fin.init lam) (StendhalAlgebra.cross Q (Fin.init lam) a s h)) =
      mk Q lam (StendhalAlgebra.cross Q lam a (s.addRed lam)
        (StendhalTriple.addRed_adjacent lam h)) := by
  rw [redStrandFunctors.hom_mk, StendhalAlgebra.addRed_cross]

/-- The two crossings of a black strand with the red strand `m` go to the crossings of the same
black strand with the same red strand, which is the red strand `m.castSucc` of the larger
list. -/
theorem hom_mk_up_and_down {m : Fin l} {s t : StendhalTriple (Fin.init lam) ν}
    (h : s.Step m t) :
    redStrandFunctors.hom Q lam ν (mk Q (Fin.init lam) (StendhalAlgebra.up Q (Fin.init lam) h)) =
        mk Q lam (StendhalAlgebra.up Q lam (h.addRed lam)) ∧
      redStrandFunctors.hom Q lam ν
          (mk Q (Fin.init lam) (StendhalAlgebra.down Q (Fin.init lam) h)) =
        mk Q lam (StendhalAlgebra.down Q lam (h.addRed lam)) ∧
      (h.addRed lam).strand = h.strand := by
  rw [redStrandFunctors.hom_mk, redStrandFunctors.hom_mk, StendhalAlgebra.addRed_up,
    StendhalAlgebra.addRed_down]
  exact ⟨rfl, rfl, h.addRed_strand lam⟩

/-- The unit goes to the idempotent `e_ℓ`: the sum of the idempotents of the triples whose last
strand is red, that is, whose last red strand has all black strands on its left. -/
theorem hom_one :
    redStrandFunctors.hom Q lam ν 1 =
      ∑ t ∈ Finset.univ.filter fun t : StendhalTriple lam ν =>
        t.kappa (Fin.last l) = Fin.last (Multiset.card ν), idem Q lam t := by
  rw [← map_one (mk Q (Fin.init lam)), redStrandFunctors.hom_mk, StendhalAlgebra.addRed_one,
    StendhalAlgebra.lastRedIdem_eq_sum_filter, map_sum]
  rfl

/-- The image of the homomorphism lies in `e_ℓ T^λ e_ℓ`. -/
theorem hom_one_mul_hom_mul_hom_one (x : TensorProductAlgebra Q (Fin.init lam) ν) :
    redStrandFunctors.hom Q lam ν 1 * redStrandFunctors.hom Q lam ν x *
      redStrandFunctors.hom Q lam ν 1 = redStrandFunctors.hom Q lam ν x := by
  rw [← map_mul, ← map_mul, one_mul, mul_one]

/-- The homomorphism commutes with the reflection of diagrams about a horizontal axis, the
antiinvolution of `T^λ` by which a right module is read as a left module. -/
theorem flip_hom (x : TensorProductAlgebra Q (Fin.init lam) ν) :
    flip Q lam (redStrandFunctors.hom Q lam ν x) =
      redStrandFunctors.hom Q lam ν (flip Q (Fin.init lam) x) := by
  obtain ⟨y, rfl⟩ := mk_surjective Q (Fin.init lam) x
  rw [redStrandFunctors.hom_mk, flip_mk, flip_mk, redStrandFunctors.hom_mk,
    StendhalAlgebra.flip_addRed]

/-- Without black strands the homomorphism keeps the unit: the only triple has its last strand
red. -/
theorem hom_one_of_no_black : redStrandFunctors.hom Q lam (0 : Multiset I) 1 = 1 := by
  rw [hom_one, ← sum_idem Q lam]
  refine Finset.sum_congr (Finset.filter_true_of_mem fun t _ => Fin.ext ?_) fun _ _ => rfl
  have h := (t.kappa (Fin.last l)).isLt
  rw [Fin.val_last]
  simp only [Multiset.card_zero] at h ⊢
  omega

/-- With one red strand in all and at least one black strand the homomorphism is zero: a
diagram of `T^{λ⁻}` then has no red strand, and is violated. -/
theorem hom_eq_zero_of_one_red (lam : Fin 1 → I → ℕ) (hν : ν ≠ 0)
    (x : TensorProductAlgebra Q (Fin.init lam) ν) : redStrandFunctors.hom Q lam ν x = 0 := by
  have h1 : (1 : TensorProductAlgebra Q (Fin.init lam) ν) = 0 := by
    rw [← sum_idem Q (Fin.init lam)]
    refine Finset.sum_eq_zero fun s _ => idem_eq_zero_of_isViolated Q (Fin.init lam) ?_
    exact ⟨⟨0, Multiset.card_pos.2 hν⟩, fun m => m.elim0⟩
  rw [← mul_one x, h1, mul_zero, map_zero]

end Hom

/-! ### The homomorphism for one black strand -/

section OneBlack

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) (i : I)

/-- One black strand with `p` red strands on its left, `p ≤ ℓ - 1`: the idempotent goes to the
idempotent of the diagram with `p` red strands on the left of the black strand, the new red
strand being on its right. -/
theorem hom_idem_onePos {p : ℕ} (hp : p ≤ l) :
    redStrandFunctors.hom Q lam {i} (idem Q (Fin.init lam) (onePos (Fin.init lam) i p)) =
      idem Q lam (onePos lam i p) := by
  rw [redStrandFunctors.hom_idem, StendhalTriple.addRed_onePos lam i hp]

/-- One black strand: the image `e_ℓ` of the unit and the idempotent of the diagram in which
the black strand stands on the right of all red strands add up to the unit. -/
theorem hom_one_add_idem_onePos :
    redStrandFunctors.hom Q lam {i} 1 + idem Q lam (onePos lam i (l + 1)) = 1 := by
  have h1 : ∑ p : Fin (l + 2), idem Q lam (onePos lam i (p : ℕ)) = 1 := sum_idem_onePos Q lam i
  rw [Fin.sum_univ_castSucc] at h1
  rw [← sum_idem_onePos Q (Fin.init lam) i, map_sum]
  refine Eq.trans ?_ h1
  exact congrArg (· + idem Q lam (onePos lam i (l + 1)))
    (Finset.sum_congr rfl fun p _ => hom_idem_onePos Q lam i (Nat.le_of_lt_succ p.isLt))

/-- One black strand: the image `e_ℓ` of the unit kills the idempotent of the diagram in which
the black strand stands on the right of all red strands. -/
theorem hom_one_mul_idem_onePos :
    redStrandFunctors.hom Q lam {i} 1 * idem Q lam (onePos lam i (l + 1)) = 0 := by
  rw [hom_one]
  exact (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun t ht => idem_mul_idem_of_ne Q lam
    (StendhalTriple.ne_onePos_of_kappa_last (Finset.mem_filter.1 ht).2))

/-- One black strand with label `i` and `λ₁^i ≠ 0`, over a ring that is not zero: the
homomorphism does not keep the unit, as the diagram with the black strand on the right of all
red strands is not zero. -/
theorem hom_one_ne_one [Nontrivial k] (h : lam 0 i ≠ 0) :
    redStrandFunctors.hom Q lam {i} 1 ≠ 1 := by
  intro h1
  have h2 := hom_one_add_idem_onePos Q lam i
  rw [h1, add_eq_left] at h2
  exact idem_onePos_ne_zero_of_ne_zero Q lam i h (Nat.succ_le_succ (Nat.zero_le l)) le_rfl h2

/-- One black strand with label `i`, at least two red strands and `λ₁^i ≠ 0`, over a ring that
is not zero: the image `e_ℓ` of the unit is not zero. -/
theorem hom_one_ne_zero [Nontrivial k] (lam : Fin (l + 2) → I → ℕ) (h : lam 0 i ≠ 0) :
    redStrandFunctors.hom Q lam {i} 1 ≠ 0 := by
  rw [hom_one]
  exact sum_idem_kappa_last_ne_zero Q i lam h

/-- One black strand with label `i` and `λ₁^i ≠ 0`, over a ring that is not zero: the diagram
in which the black strand crosses a red strand other than the first one to the left has a
non-zero image. -/
theorem hom_mk_up_ne_zero [Nontrivial k] (h : lam 0 i ≠ 0) {m : Fin l}
    {s t : StendhalTriple (Fin.init lam) ({i} : Multiset I)} (hst : s.Step m t)
    (hm : 1 ≤ (m : ℕ)) :
    redStrandFunctors.hom Q lam {i}
      (mk Q (Fin.init lam) (StendhalAlgebra.up Q (Fin.init lam) hst)) ≠ 0 := by
  rw [(hom_mk_up_and_down Q lam {i} hst).1]
  exact mk_up_ne_zero_of_ne_zero Q lam i h (hst.addRed lam) hm

end OneBlack

/-! ### The induction functor -/

section Induction

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (ν : Multiset I)

omit [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)] in
/-- The homomorphism that adds a red strand preserves degrees. -/
theorem hom_mem (n : ℤ) (a : TensorProductAlgebra Q (Fin.init lam) ν)
    (ha : a ∈ grading c d Q (Fin.init lam) ν n) :
    (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
      TensorProductAlgebra Q lam ν) a ∈ grading c d Q lam ν n :=
  redStrandFunctors.hom_mem_grading Q lam ν c d ha

/-- In the induced module `I^ℓ_λ M = T^λ e_ℓ ⊗ M`, an element of `T^{λ⁻}` moves across the
tensor sign through the homomorphism: `b φ(a) ⊗ m = b ⊗ a m`. -/
theorem fst_mk_mul_hom (M : GradedModuleCatB (grading c d Q (Fin.init lam) ν))
    (b : TensorProductAlgebra Q lam ν) (a : TensorProductAlgebra Q (Fin.init lam) ν) (m : M) :
    (induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) M (b * redStrandFunctors.hom Q lam ν a) m :
        (redStrandFunctors c d Q lam ν).1.obj M) =
      induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) M b (a • m) :=
  Restriction.Sanity.mk_mul_map _ (hom_mem c d Q lam ν) M b a m

/-- In the induced module the idempotent `e_ℓ` is absorbed: `b e_ℓ ⊗ m = b ⊗ m`. -/
theorem fst_mk_mul_hom_one (M : GradedModuleCatB (grading c d Q (Fin.init lam) ν))
    (b : TensorProductAlgebra Q lam ν) (m : M) :
    (induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) M (b * redStrandFunctors.hom Q lam ν 1) m :
        (redStrandFunctors c d Q lam ν).1.obj M) =
      induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) M b m := by
  rw [fst_mk_mul_hom, one_smul]

/-- The induction functor does not shift the grading: the class of `b ⊗ m` has the sum of the
degrees of `b` and `m`. -/
theorem fst_mk_mem_deg (M : GradedModuleCatB (grading c d Q (Fin.init lam) ν)) {n n' : ℤ}
    {b : TensorProductAlgebra Q lam ν} (hb : b ∈ grading c d Q lam ν n) {m : M}
    (hm : m ∈ M.deg n') :
    induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) M b m ∈
      ((redStrandFunctors c d Q lam ν).1.obj M).deg (n + n') :=
  Restriction.Sanity.mk_mem_deg _ (hom_mem c d Q lam ν) M hb hm

/-- The classes of the tensors `b ⊗ m` generate the induced module. -/
theorem fst_closure_range_mk (M : GradedModuleCatB (grading c d Q (Fin.init lam) ν)) :
    AddSubgroup.closure (G := (redStrandFunctors c d Q lam ν).1.obj M)
      (Set.range fun p : TensorProductAlgebra Q lam ν × M =>
        induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
          TensorProductAlgebra Q lam ν) M p.1 p.2) = ⊤ :=
  Restriction.Sanity.closure_range_mk _ (hom_mem c d Q lam ν) M

/-- The induction functor sends a morphism `f` to the map `b ⊗ m ↦ b ⊗ f m`. -/
theorem fst_map_mk {M M' : GradedModuleCatB (grading c d Q (Fin.init lam) ν)} (f : M ⟶ M')
    (b : TensorProductAlgebra Q lam ν) (m : M) :
    ((redStrandFunctors c d Q lam ν).1.map f).1
        (induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
          TensorProductAlgebra Q lam ν) M b m) =
      induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) M' b (f.1 m) :=
  rfl

/-- The induction functor sends finitely generated projective graded modules to finitely
generated projective graded modules. -/
theorem isFGProjective_fst (M : GradedModuleCatB (grading c d Q (Fin.init lam) ν))
    (hM : isFGProjective (grading c d Q (Fin.init lam) ν) M) :
    isFGProjective (grading c d Q lam ν) ((redStrandFunctors c d Q lam ν).1.obj M) :=
  isFGProjective_induce _ (hom_mem c d Q lam ν) hM

/-- The induction functor sends the projective module `T^{λ⁻} e(s)` of a Stendhal triple `s`
to the projective module `T^λ e(s')` of the triple `s'` with one more red strand on the right,
without shift. -/
theorem nonempty_fst_projModule_iso (s : StendhalTriple (Fin.init lam) ν) :
    Nonempty ((redStrandFunctors c d Q lam ν).1.obj (projModule c d Q (Fin.init lam) s).obj ≅
      (projModule c d Q lam (s.addRed lam)).obj) := by
  obtain ⟨e⟩ := nonempty_induce_module_iso
    (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
      TensorProductAlgebra Q lam ν) (hom_mem c d Q lam ν)
    (IdemModule.Datum.single (idem Q (Fin.init lam) s) (idem_mul_idem Q (Fin.init lam) s)
      (idem_mem_grading c d Q (Fin.init lam) s) 0)
  have h : (IdemModule.Datum.single (idem Q (Fin.init lam) s) (idem_mul_idem Q (Fin.init lam) s)
        (idem_mem_grading c d Q (Fin.init lam) s) 0).map
        (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
          TensorProductAlgebra Q lam ν).toAddMonoidHom
        (map_mul (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
          TensorProductAlgebra Q lam ν)) (hom_mem c d Q lam ν) =
      IdemModule.Datum.single (idem Q lam (s.addRed lam)) (idem_mul_idem Q lam _)
        (idem_mem_grading c d Q lam _) 0 :=
    IdemModule.Datum.ext' rfl (Matrix.ext fun _ _ => redStrandFunctors.hom_idem Q lam ν s)
  rw [h] at e
  exact ⟨e⟩

end Induction

/-! ### The restriction functor -/

section Restriction

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (ν : Multiset I)

/-- The restricted module `I^R_λ N` is `e_ℓ N`: an element of `N` belongs to it exactly when it
is fixed by the sum `e_ℓ` of the idempotents of the triples whose last strand is red. -/
theorem snd_range (N : GradedModuleCatB (grading c d Q lam ν)) (x : N) :
    (∃ y : (redStrandFunctors c d Q lam ν).2.obj N,
        (restrictCarrier (redStrandFunctors.hom Q lam ν :
          TensorProductAlgebra Q (Fin.init lam) ν →ₙ+* TensorProductAlgebra Q lam ν) N).subtype y =
          x) ↔
      (∑ t ∈ Finset.univ.filter fun t : StendhalTriple lam ν =>
        t.kappa (Fin.last l) = Fin.last (Multiset.card ν), idem Q lam t) • x = x := by
  rw [← hom_one]
  exact Set.ext_iff.1 (Restriction.Sanity.range_incl _ (hom_mem c d Q lam ν) N) x

/-- The algebra `T^{λ⁻}` acts on the restricted module through the homomorphism. -/
theorem snd_smul (N : GradedModuleCatB (grading c d Q lam ν))
    (a : TensorProductAlgebra Q (Fin.init lam) ν) (y : (redStrandFunctors c d Q lam ν).2.obj N) :
    (restrictCarrier (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) N).subtype (a • y) =
      redStrandFunctors.hom Q lam ν a •
        (restrictCarrier (redStrandFunctors.hom Q lam ν :
          TensorProductAlgebra Q (Fin.init lam) ν →ₙ+* TensorProductAlgebra Q lam ν) N).subtype y :=
  rfl

/-- The restriction functor does not shift the grading: an element of `I^R_λ N` has degree `n`
exactly when it has degree `n` in `N`. -/
theorem snd_mem_deg_iff (N : GradedModuleCatB (grading c d Q lam ν)) (n : ℤ)
    (y : (redStrandFunctors c d Q lam ν).2.obj N) :
    y ∈ ((redStrandFunctors c d Q lam ν).2.obj N).deg n ↔
      (restrictCarrier (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) N).subtype y ∈ N.deg n :=
  Iff.rfl

/-- The restriction functor sends a morphism to its restriction to the elements fixed by
`e_ℓ`. -/
theorem snd_map {N N' : GradedModuleCatB (grading c d Q lam ν)} (f : N ⟶ N')
    (y : (redStrandFunctors c d Q lam ν).2.obj N) :
    (restrictCarrier (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
        TensorProductAlgebra Q lam ν) N').subtype (((redStrandFunctors c d Q lam ν).2.map f).1 y) =
      f.1 ((restrictCarrier (redStrandFunctors.hom Q lam ν :
        TensorProductAlgebra Q (Fin.init lam) ν →ₙ+* TensorProductAlgebra Q lam ν) N).subtype y) :=
  rfl

/-! ### The adjunction -/

/-- The restriction functor `I^R_λ` is right adjoint to the induction functor `I^ℓ_λ`. -/
theorem nonempty_adjunction :
    Nonempty ((redStrandFunctors c d Q lam ν).1 ⊣ (redStrandFunctors c d Q lam ν).2) :=
  ⟨Restriction.Sanity.adjunction _ (hom_mem c d Q lam ν)⟩

/-- There is an adjunction whose unit sends `m` to the class of `e_ℓ ⊗ m` and whose counit
sends the class of `b ⊗ y` to `b y`. -/
theorem exists_adjunction_unit_and_counit :
    ∃ adj : (redStrandFunctors c d Q lam ν).1 ⊣ (redStrandFunctors c d Q lam ν).2,
      (∀ (M : GradedModuleCatB (grading c d Q (Fin.init lam) ν)) (m : M),
        (restrictCarrier (redStrandFunctors.hom Q lam ν :
            TensorProductAlgebra Q (Fin.init lam) ν →ₙ+* TensorProductAlgebra Q lam ν)
            ((redStrandFunctors c d Q lam ν).1.obj M)).subtype ((adj.unit.app M).1 m) =
          induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
            TensorProductAlgebra Q lam ν) M (redStrandFunctors.hom Q lam ν 1) m) ∧
      ∀ (N : GradedModuleCatB (grading c d Q lam ν)) (b : TensorProductAlgebra Q lam ν)
        (y : (redStrandFunctors c d Q lam ν).2.obj N),
        (adj.counit.app N).1 (induceMk (redStrandFunctors.hom Q lam ν :
            TensorProductAlgebra Q (Fin.init lam) ν →ₙ+* TensorProductAlgebra Q lam ν)
            ((redStrandFunctors c d Q lam ν).2.obj N) b y) =
          b • (restrictCarrier (redStrandFunctors.hom Q lam ν :
            TensorProductAlgebra Q (Fin.init lam) ν →ₙ+* TensorProductAlgebra Q lam ν)
            N).subtype y :=
  ⟨Restriction.Sanity.adjunction _ (hom_mem c d Q lam ν), fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### The functor of a list and one more weight -/

/-- For a list `λ = (λ₁, …, λ_ℓ)` of weights and a weight `μ`, the first functor for the list
`(λ₁, …, λ_ℓ, μ)` is a functor from the graded modules over `T^λ_ν` to the graded modules over
`T^{(λ₁, …, λ_ℓ, μ)}_ν`: the functor `I_μ`. -/
theorem exists_fst_snoc_heq {l : ℕ} (lam : Fin l → I → ℕ) (μ : I → ℕ) (ν : Multiset I) :
    ∃ F : GradedModuleCatB (grading c d Q lam ν) ⥤
        GradedModuleCatB (grading c d Q (Fin.snoc (α := fun _ => I → ℕ) lam μ) ν),
      HEq F (redStrandFunctors c d Q (Fin.snoc (α := fun _ => I → ℕ) lam μ) ν).1 := by
  suffices h : ∀ lam' : Fin l → I → ℕ, Fin.init (Fin.snoc (α := fun _ => I → ℕ) lam μ) = lam' →
      ∃ F : GradedModuleCatB (grading c d Q lam' ν) ⥤
          GradedModuleCatB (grading c d Q (Fin.snoc (α := fun _ => I → ℕ) lam μ) ν),
        HEq F (redStrandFunctors c d Q (Fin.snoc (α := fun _ => I → ℕ) lam μ) ν).1 from
    h lam (Fin.init_snoc (α := fun _ => I → ℕ) μ lam)
  rintro _ rfl
  exact ⟨_, HEq.rfl⟩

end Restriction

/-! ### Examples -/

section Examples

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ}

/-- Without black strands the homomorphism keeps the unit, and the restricted module `I^R_λ N`
is all of `N`. -/
theorem snd_surjective_of_no_black (lam : Fin (l + 1) → I → ℕ)
    (N : GradedModuleCatB (grading c d Q lam (0 : Multiset I))) (x : N) :
    ∃ y : (redStrandFunctors c d Q lam 0).2.obj N,
      (restrictCarrier (redStrandFunctors.hom Q lam 0 :
        TensorProductAlgebra Q (Fin.init lam) 0 →ₙ+* TensorProductAlgebra Q lam 0) N).subtype y =
        x :=
  Restriction.Sanity.incl_surjective_of_map_one _ (hom_mem c d Q lam 0)
    (hom_one_of_no_black Q lam) N x

/-- One red strand in all and at least one black strand: every restricted module is zero, as
the idempotent `e_ℓ` is zero. -/
theorem snd_eq_zero_of_one_red (lam : Fin 1 → I → ℕ) {ν : Multiset I} (hν : ν ≠ 0)
    (N : GradedModuleCatB (grading c d Q lam ν)) (y : (redStrandFunctors c d Q lam ν).2.obj N) :
    y = 0 :=
  restrict_obj_eq_zero _ (hom_mem c d Q lam ν) (fun x => by
    show redStrandFunctors.hom Q lam ν 1 • x = 0
    rw [hom_eq_zero_of_one_red Q ν lam hν, zero_smul]) y

/-- One red strand in all and at least one black strand: every induced module is zero, as the
algebra `T^{λ⁻}` without red strands is zero. -/
theorem fst_eq_zero_of_one_red (lam : Fin 1 → I → ℕ) {ν : Multiset I} (hν : ν ≠ 0)
    (M : GradedModuleCatB (grading c d Q (Fin.init lam) ν))
    (y : (redStrandFunctors c d Q lam ν).1.obj M) : y = 0 := by
  have hy : y ∈ AddSubgroup.closure (G := (redStrandFunctors c d Q lam ν).1.obj M)
      (Set.range fun p : TensorProductAlgebra Q lam ν × M =>
        induceMk (redStrandFunctors.hom Q lam ν : TensorProductAlgebra Q (Fin.init lam) ν →ₙ+*
          TensorProductAlgebra Q lam ν) M p.1 p.2) := by
    rw [fst_closure_range_mk]
    exact AddSubgroup.mem_top y
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨b, m⟩, rfl⟩ := hy
    have h1 := fst_mk_mul_hom_one c d Q lam ν M b m
    rw [hom_eq_zero_of_one_red Q ν lam hν, mul_zero] at h1
    exact h1.symm.trans (Restriction.Sanity.mk_zero_left _ (hom_mem c d Q lam ν) M m)
  | zero => rfl
  | add y z _ _ hy hz => rw [hy, hz, add_zero]
  | neg y _ hy => rw [hy, neg_zero]

/-- One black strand with label `i`, at least two red strands and `λ₁^i ≠ 0`, over a ring that
is not zero: in the restriction of the algebra `T^λ`, as a module over itself, the idempotent
`e_ℓ` has the degree `0` and no other degree. In particular the restriction is not zero. -/
theorem snd_regular_hom_one_mem_deg_iff [Nontrivial k] (lam : Fin (l + 2) → I → ℕ) (i : I)
    (h : lam 0 i ≠ 0)
    (y : (redStrandFunctors c d Q lam {i}).2.obj (regular (grading c d Q lam {i})))
    (hy : (restrictCarrier (redStrandFunctors.hom Q lam {i} :
        TensorProductAlgebra Q (Fin.init lam) {i} →ₙ+* TensorProductAlgebra Q lam {i})
        (regular (grading c d Q lam {i}))).subtype y = redStrandFunctors.hom Q lam {i} 1)
    (n : ℤ) :
    y ∈ ((redStrandFunctors c d Q lam {i}).2.obj (regular (grading c d Q lam {i}))).deg n ↔
      n = 0 := by
  have h0 : redStrandFunctors.hom Q lam {i} 1 ∈ (regular (grading c d Q lam {i})).deg 0 :=
    redStrandFunctors.hom_mem_grading Q lam {i} c d (one_mem_grading Q (Fin.init lam) c d)
  rw [snd_mem_deg_iff, hy]
  refine ⟨fun hn => ?_, fun hn => hn ▸ h0⟩
  by_contra hne
  exact hom_one_ne_zero Q i lam h
    (eq_zero_of_mem_deg_of_mem_deg (regular (grading c d Q lam {i})) hne hn h0)

/-- One black strand with label `i` and `λ₁^i ≠ 0`, over a ring that is not zero: the diagram
with the black strand on the right of all red strands is not in the restriction of the
algebra `T^λ`, which is therefore smaller than `T^λ`. -/
theorem idem_onePos_not_mem_snd_regular [Nontrivial k] (lam : Fin (l + 1) → I → ℕ) (i : I)
    (h : lam 0 i ≠ 0)
    (y : (redStrandFunctors c d Q lam {i}).2.obj (regular (grading c d Q lam {i}))) :
    (restrictCarrier (redStrandFunctors.hom Q lam {i} :
        TensorProductAlgebra Q (Fin.init lam) {i} →ₙ+* TensorProductAlgebra Q lam {i})
        (regular (grading c d Q lam {i}))).subtype y ≠ idem Q lam (onePos lam i (l + 1)) := by
  intro hy
  have h1 : redStrandFunctors.hom Q lam {i} 1 * idem Q lam (onePos lam i (l + 1)) =
      idem Q lam (onePos lam i (l + 1)) := by
    have h2 := (Set.ext_iff.1 (Restriction.Sanity.range_incl _ (hom_mem c d Q lam {i})
      (regular (grading c d Q lam {i}))) _).1 ⟨y, hy⟩
    exact h2
  have h3 := congrArg (· * idem Q lam (onePos lam i (l + 1))) (hom_one_add_idem_onePos Q lam i)
  simp only [add_mul, h1, idem_mul_idem, one_mul] at h3
  exact idem_onePos_ne_zero_of_ne_zero Q lam i h (Nat.succ_le_succ (Nat.zero_le l)) le_rfl
    (add_eq_left.1 h3)

/-- One black strand with label `i`, at least two red strands and `λ₁^i ≠ 0`, over a ring that
is not zero: in the module induced from the algebra `T^{λ⁻}`, as a module over itself, the
class of `1 ⊗ 1` has the degree `0` and no other degree. In particular it is not zero. -/
theorem fst_regular_mk_one_one_mem_deg_iff [Nontrivial k] (lam : Fin (l + 2) → I → ℕ) (i : I)
    (h : lam 0 i ≠ 0) (n : ℤ) :
    induceMk (redStrandFunctors.hom Q lam {i} :
        TensorProductAlgebra Q (Fin.init lam) {i} →ₙ+* TensorProductAlgebra Q lam {i})
        (regular (grading c d Q (Fin.init lam) {i})) 1
        (1 : TensorProductAlgebra Q (Fin.init lam) {i}) ∈
      ((redStrandFunctors c d Q lam {i}).1.obj
        (regular (grading c d Q (Fin.init lam) {i}))).deg n ↔ n = 0 := by
  have h0 := induceMk_regular_one_one_mem_deg (redStrandFunctors.hom Q lam {i} :
    TensorProductAlgebra Q (Fin.init lam) {i} →ₙ+* TensorProductAlgebra Q lam {i})
    (hom_mem c d Q lam {i})
  refine ⟨fun hn => ?_, fun hn => hn ▸ h0⟩
  by_contra hne
  exact induceMk_regular_one_one_ne_zero (𝒜 := grading c d Q (Fin.init lam) {i})
    (redStrandFunctors.hom Q lam {i} :
      TensorProductAlgebra Q (Fin.init lam) {i} →ₙ+* TensorProductAlgebra Q lam {i})
    (hom_one_ne_zero Q i lam h)
    (eq_zero_of_mem_deg_of_mem_deg ((redStrandFunctors c d Q lam {i}).1.obj
      (regular (grading c d Q (Fin.init lam) {i}))) hne hn h0)

end Examples

/-! ### Finite-dimensional modules -/

section FiniteDimensional

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin (l + 1) → I → ℕ) (ν : Multiset I)

/-- Over a field, the restriction functor sends finite-dimensional modules to
finite-dimensional modules: defined here on all graded modules, it restricts to the
finite-dimensional ones. -/
theorem isFiniteDimensional_snd {N : GradedModuleCatB (grading c d Q lam ν)}
    (hN : isFiniteDimensional k (grading c d Q lam ν) N) :
    isFiniteDimensional k (grading c d Q (Fin.init lam) ν)
      ((redStrandFunctors c d Q lam ν).2.obj N) :=
  (Restriction.Sanity.isFiniteDimensional_restrict (redStrandFunctors.hom Q lam ν :
      TensorProductAlgebra Q (Fin.init lam) ν →ₙ+* TensorProductAlgebra Q lam ν)
    (hom_mem c d Q lam ν) (fun r a => map_smul (redStrandFunctors.hom Q lam ν) r a) hN :)

end FiniteDimensional

end KLR.TensorProductAlgebra.RedStrandFunctorsSanity
