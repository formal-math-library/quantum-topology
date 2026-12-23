import Canon.FoamCategories.Webster.Proofs.CrossingClasses.WeightSplit
import Canon.FoamCategories.Webster.Proofs.CupCapClasses.CapStep
import Canon.Lemmas.FloerLinks.Webster.CupCapCorner
import Canon.Lemmas.FloerLinks.Webster.CupCapRows
import Canon.Lemmas.FloerLinks.Webster.CupCapValues
import Canon.Lemmas.FloerLinks.Webster.Proofs.ClassPairing
import Canon.Lemmas.FloerLinks.Webster.TopFunctional

/-!
# The pairing with a triple after a strand is added on the right

The pairing with a triple is the functional of its groups of black strands, scaled by a power of
the root of `q`, since the values of that functional vanish unless the black strands are the same.
So the pairing with a triple that has one more black strand of colour `i` on the right is a
multiple of the pairing after `E_i`, by a scalar that depends on the row only through the weight,
and with one more red strand it is the pairing after the coefficient of the highest weight vector
of the new end.

## Main definitions

* `FloerLinks.Webster.gramDual`: the scaled functional of the groups of a triple.
* `FloerLinks.Webster.rowTop`: the coefficient of the highest weight vector of the last end.

## Main results

* `FloerLinks.Webster.exists_isGramFunctional`
* `FloerLinks.Webster.IsGramFunctional.addStrand`
* `FloerLinks.Webster.IsGramFunctional.addRed`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

attribute [local instance high] instBEqOfDecidableEq

section Values

variable {I : Type u} [DecidableEq I] (C : CartanDatum I) (L : ℕ → I → ℤ)

/-- Erasing a letter leaves a permutation of the other letters. -/
theorem perm_of_mem_lowerTerms (j : I) : ∀ {x : I → ℤ} {u : List (I ⊕ ℕ)}
    {p : ℤ × List (I ⊕ ℕ)}, p ∈ lowerTerms C L j x u → u.Perm (.inl j :: p.2)
  | _, [], _, h => by simp [lowerTerms] at h
  | x, a :: u, p, h => by
    rw [lowerTerms, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h with ha
      · obtain rfl := List.mem_singleton.1 h
        rw [ha]
      · simp at h
    · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 h
      exact ((perm_of_mem_lowerTerms j hp').cons a).trans (List.Perm.swap _ _ _)

variable {R : Type v} [CommRing R] (z : Rˣ) (d : ℤ)

/-- A value that is not zero is between words with the same letters. -/
theorem perm_of_crossingValue_ne_zero : ∀ {a u : List (I ⊕ ℕ)},
    crossingValue C L z d a u ≠ 0 → a.Perm u
  | [], u, h => by
    rw [crossingValue] at h
    split_ifs at h with hu
    · rw [hu]
    · exact absurd rfl h
  | .inl j :: a, u, h => by
    rw [crossingValue] at h
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (lowerTerms C L j 0 u).map fun t =>
        qBinomialInt ((z ^ d) ^ C.d j) t.1 1 * crossingValue C L z d a t.2, y ≠ 0 := by
      by_contra! hc
      exact h (List.sum_eq_zero hc)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact ((perm_of_crossingValue_ne_zero (right_ne_zero_of_mul hy0)).cons _).trans
      (perm_of_mem_lowerTerms C L j ht).symm
  | .inr m :: a, u, h => by
    rw [crossingValue] at h
    split_ifs at h with hm
    · exact ((perm_of_crossingValue_ne_zero (right_ne_zero_of_mul h)).cons _).trans
        (List.perm_cons_erase hm).symm
    · exact absurd rfl h

omit [DecidableEq I] in
/-- The weight of a word depends only on the weights of its red colours. -/
theorem lettersWeight_congr {L L' : ℕ → I → ℤ} :
    ∀ {s : List (I ⊕ ℕ)}, (∀ m, .inr m ∈ s → L m = L' m) →
      lettersWeight C L s = lettersWeight C L' s
  | [], _ => rfl
  | a :: s, h => by
    rw [lettersWeight_cons, lettersWeight_cons,
      lettersWeight_congr fun m hm => h m (List.mem_cons_of_mem a hm)]
    rcases a with i | m
    · rfl
    · simp only [letterWeight, h m List.mem_cons_self]

omit [DecidableEq I] in
/-- The scale of a word depends only on the weights of its red colours. -/
theorem valueScale_congr {L L' : ℕ → I → ℤ} (N : ℤ) :
    ∀ {s : List (I ⊕ ℕ)}, (∀ m, .inr m ∈ s → L m = L' m) →
      RedOrder.valueScale C L N s = RedOrder.valueScale C L' N s
  | [], _ => rfl
  | .inl j :: s, h => by
    have hs : ∀ m, .inr m ∈ s → L m = L' m := fun m hm => h m (List.mem_cons_of_mem _ hm)
    rw [RedOrder.valueScale, RedOrder.valueScale, valueScale_congr N hs,
      lettersWeight_congr C hs]
  | .inr m :: s, h => by
    rw [RedOrder.valueScale, RedOrder.valueScale,
      valueScale_congr N fun m' hm => h m' (List.mem_cons_of_mem _ hm)]

end Values

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [hQ : Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

section Exists

variable {n : ℕ} {ν : Multiset I}

/-- **The pairing with a triple exists.** -/
theorem exists_isGramFunctional (hD : (D : ℤ) = C.index) (r : Fin n → (I → ℕ) × Bool)
    (s : StendhalTriple (labels C w r) ν) : ∃ Φ, IsGramFunctional Q D col r s Φ := by
  obtain ⟨Λ, -, hsame, hne⟩ := exists_gramPairing Q col hD r
  exact ⟨LinearMap.proj (⟨ν, s⟩ : Σ ν, StendhalTriple (labels C w r) ν) ∘ₗ Λ,
    fun t => hsame ν s t, fun μ hμ t => hne ν μ s t hμ.symm⟩

end Exists

omit [Fintype I] [DecidableEq I] in
/-- A functional over the Laurent polynomials, extended to the series. -/
theorem liftBaseChange_one_tmul {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    (φ : Module.Dual ℤ[T;T⁻¹] M) (x : M) :
    (Algebra.linearMap ℤ[T;T⁻¹] QSeries ∘ₗ φ).liftBaseChange QSeries
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] x) =
      algebraMap ℤ[T;T⁻¹] QSeries (φ x) := by
  rw [LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, Algebra.linearMap_apply]

variable {ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V} {L : ℕ → I → ℤ}

section Dual

variable {n : ℕ} {r : Fin n → (I → ℕ) × Bool} {ν : Multiset I}

variable (D col ε r) in
/-- The functional of the groups of a triple, scaled as the graded dimensions are. -/
def gramDual (s : StendhalTriple (labels C w r) ν) :
    Module.Dual ℤ[T;T⁻¹] (RibbonDiagramB.obj (rowObj col.obj r)).obj.V :=
  if kappaOrCard s 0 = 0 then
    ((S.datum.qRoot ^ RedOrder.valueScale C (rowWeights C w r) D
        (groupWord (List.ofFn fun a : Fin n => (a.rev : ℕ)) (groupList r s)).reverse :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      rowFun col ε (endList r) (groupList r s) ∘ₗ rowCast (map_endList col r).symm
  else 0

omit [NeZero D] in
/-- The functional of a triple without black strands left of all ends. -/
theorem gramDual_apply {s : StendhalTriple (labels C w r) ν} (hs : kappaOrCard s 0 = 0)
    (x : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V) :
    gramDual D col ε r s x =
      ((S.datum.qRoot ^ RedOrder.valueScale C (rowWeights C w r) D
          (groupWord (List.ofFn fun a : Fin n => (a.rev : ℕ)) (groupList r s)).reverse :
            ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        rowFun col ε (endList r) (groupList r s) (rowCast (map_endList col r).symm x) := by
  rw [show gramDual D col ε r s = _ from if_pos hs]
  exact smul_eq_mul _ _

omit [NeZero D] in
/-- The functional of a triple with black strands left of all ends is zero. -/
theorem gramDual_eq_zero {s : StendhalTriple (labels C w r) ν} (hs : kappaOrCard s 0 ≠ 0) :
    gramDual D col ε r s = 0 :=
  if_neg hs

omit [NeZero D] in
/-- The value of the functional at the vector of a triple. -/
theorem gramDual_projectiveVector (hD : (D : ℤ) = C.index) (hε : IsTopFunctional col ε L)
    {μ : Multiset I} (s : StendhalTriple (labels C w r) ν) (t : StendhalTriple (labels C w r) μ)
    (hs : kappaOrCard s 0 = 0) :
    gramDual D col ε r s (projectiveVector col r t) =
      ((S.datum.qRoot ^ RedOrder.valueScale C (rowWeights C w r) D
          (groupWord (List.ofFn fun a : Fin n => (a.rev : ℕ)) (groupList r s)).reverse :
            ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        crossingValue C (rowWeights C w r) S.datum.qRoot D
          (groupWord (List.ofFn fun a : Fin n => (a.rev : ℕ)) (groupList r s)).reverse
          (Canon.Stendhal.colours 0 t.word) := by
  rw [gramDual_apply hs]
  refine congrArg (_ * ·) ?_
  by_cases ht : kappaOrCard t 0 = 0
  · refine (congrArg (rowFun col ε _ _) ((congrArg _ (projectiveVector_eq_rowVec col r t ht)).trans
      (rowCast_symm_rowCast _ _ _))).trans ?_
    rw [colours_word_eq_groupWord t ht]
    exact ((hasCrossingValues_id col (hε.change _) (qRoot_zpow_natCast hD)
      (forall₂_ofFn fun a => rowWeights_val r a.rev) nodup_ofFn_rev
        (groupList r s) (groupList r t)).trans (one_mul _))
  · obtain ⟨a, v, hv⟩ := exists_colours_word_eq_cons t ht
    rw [hv, crossingValue_inl_cons, show projectiveVector col r t = 0 from if_neg ht]
    exact (congrArg (rowFun col ε _ _) (map_zero _)).trans (map_zero _)

/-- **The scaled functional of the groups of a triple is the pairing with it.** -/
theorem isGramFunctional_gramDual (hD : (D : ℤ) = C.index) (hε : IsTopFunctional col ε L)
    (s : StendhalTriple (labels C w r) ν) :
    IsGramFunctional Q D col r s
      ((Algebra.linearMap ℤ[T;T⁻¹] QSeries ∘ₗ gramDual D col ε r s).liftBaseChange QSeries) := by
  have hval : ∀ {μ : Multiset I} (t : StendhalTriple (labels C w r) μ),
      (Algebra.linearMap ℤ[T;T⁻¹] QSeries ∘ₗ gramDual D col ε r s).liftBaseChange QSeries
          ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t) =
        algebraMap ℤ[T;T⁻¹] QSeries (gramDual D col ε r s (projectiveVector col r t)) :=
    fun t => liftBaseChange_one_tmul _ _
  by_cases hs : kappaOrCard s 0 = 0
  swap
  · have h0 : gramDual D col ε r s = 0 := gramDual_eq_zero hs
    refine ⟨fun t => ?_, fun μ _ t => ?_⟩
    · refine (hval t).trans ?_
      obtain ⟨a, v, hv⟩ := exists_colours_word_eq_cons s hs
      have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
      rw [h0, LinearMap.zero_apply, map_zero, gram_comm s t]
      refine Eq.symm ((gram_eq_seqGdim S.qRoot_eq hν t s).trans ?_)
      refine (congrArg _ (eval₂_seqGdim_eq _ _ _)).trans ?_
      show algebraMap ℤ[T;T⁻¹] QSeries (_ * crossingValue C _ _ _ _
        (Canon.Stendhal.colours 0 s.word)) = 0
      rw [hv, crossingValue_inl_cons, mul_zero, map_zero]
    · refine (hval t).trans ?_
      rw [h0, LinearMap.zero_apply, map_zero]
  refine ⟨fun t => ?_, fun μ hμ t => ?_⟩
  · refine (hval t).trans ?_
    have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
    refine Eq.trans ?_ (gram_eq_seqGdim S.qRoot_eq hν s t).symm
    refine congrArg (algebraMap ℤ[T;T⁻¹] QSeries) (Eq.trans ?_ (eval₂_seqGdim_eq _ _ _).symm)
    rw [gramDual_projectiveVector hD hε s t hs,
      show (s.toTriple hν).toSeq.1 = _ from colours_word_eq_groupWord s hs]
    rfl
  · refine (hval t).trans ?_
    rw [gramDual_projectiveVector hD hε s t hs]
    refine (congrArg _ (mul_eq_zero_of_right _ ?_)).trans (map_zero _)
    by_contra hne
    have hp := ((List.reverse_perm _).symm.trans
      (perm_of_crossingValue_ne_zero C _ _ _ hne))
    by_cases ht : kappaOrCard t 0 = 0
    · rw [colours_word_eq_groupWord t ht] at hp
      refine hμ (eq_of_tripleWeight_eq (hC := hC) (w := w) r ?_)
      rw [← lettersWeight_groupWord_eq r s hs, ← lettersWeight_groupWord_eq r t ht]
      exact (hp.map _).sum_eq.symm
    · obtain ⟨a, v, hv⟩ := exists_colours_word_eq_cons t ht
      exact hne (by rw [hv, crossingValue_inl_cons])

end Dual

section Last

variable {n : ℕ} {r : Fin (n + 1) → (I → ℕ) × Bool} {ν : Multiset I}

/-- **A black strand added on the right**: the pairing is a multiple of the pairing after `E_i`,
and the multiple depends on the row only through the weight of the triples. -/
theorem IsGramFunctional.addStrand (hD : (D : ℤ) = C.index) (i : I)
    {s : StendhalTriple (labels C w r) ν} {Φ : Completion col r →ₗ[QSeries] QSeries}
    (hΦ : IsGramFunctional Q D col r s Φ) :
    IsGramFunctional Q D col r (s.addStrand i)
      (algebraMap ℤ[T;T⁻¹] QSeries
          ((S.datum.qRoot ^ ((D : ℤ) * C.d i * (1 - tripleWeight C w r ν i)) : ℤ[T;T⁻¹]ˣ) :
            ℤ[T;T⁻¹]) •
        (Φ ∘ₗ (raiseOne (RibbonDiagramB.obj (rowObj col.obj r)).obj i).baseChange QSeries)) := by
  obtain ⟨ε, hε, -⟩ := exists_isTopFunctional col (rowWeights C w r)
  obtain rfl := hΦ.unique (isGramFunctional_gramDual hD hε s)
  refine Eq.mpr (congrArg (IsGramFunctional Q D col r (s.addStrand i)) ?_)
    (isGramFunctional_gramDual hD hε (s.addStrand i))
  refine completion_functional_ext (col := col) (r := r) fun μ t => ?_
  refine (smul_eq_mul _ _).trans ?_
  refine (congrArg (fun x : QSeries => _ * x) (liftBaseChange_one_tmul (gramDual D col ε r s)
    (raiseOne (RibbonDiagramB.obj (rowObj col.obj r)).obj i (projectiveVector col r t)))).trans
      (Eq.trans ?_ (liftBaseChange_one_tmul (gramDual D col ε r (s.addStrand i)) _).symm)
  rw [← map_mul]
  refine congrArg (algebraMap ℤ[T;T⁻¹] QSeries) ?_
  have hs' : kappaOrCard (s.addStrand i) 0 = kappaOrCard s 0 := by
    rw [kappaOrCard_addStrand, if_pos (Nat.succ_pos n), add_zero]
  by_cases hs : kappaOrCard s 0 = 0
  swap
  · rw [gramDual_eq_zero hs, gramDual_eq_zero (hs' ▸ hs), LinearMap.zero_apply,
      LinearMap.zero_apply, mul_zero]
  rw [gramDual_apply hs, gramDual_apply (hs'.trans hs), ← mul_assoc, ← Units.val_mul, ← zpow_add]
  refine congrArg₂ (· * ·) (congrArg (fun e : ℤ =>
    ((S.datum.qRoot ^ e : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ?_) ?_
  · have hW : List.ofFn (fun a : Fin (n + 1) => (a.rev : ℕ)) =
        n :: List.ofFn fun a : Fin n => (a.rev : ℕ) := by
      rw [List.ofFn_succ, Fin.rev_zero, Fin.val_last]
      exact congrArg _ (congrArg List.ofFn (funext fun a => by simp))
    have hrev : (groupWord (List.ofFn fun a : Fin (n + 1) => (a.rev : ℕ))
          (groupList r (s.addStrand i))).reverse =
        .inl i :: (groupWord (List.ofFn fun a : Fin (n + 1) => (a.rev : ℕ))
          (groupList r s)).reverse := by
      rw [groupList_addStrand, groupList_eq_cons, hW, groupWord_cons, groupWord_cons,
        List.map_append, List.map_singleton, ← List.cons_append, ← List.append_assoc,
        List.reverse_concat]
    have hw' : lettersWeight C (rowWeights C w r) (groupWord
        (List.ofFn fun a : Fin (n + 1) => (a.rev : ℕ)) (groupList r s)).reverse =
        tripleWeight C w r ν :=
      ((List.reverse_perm _).map _).sum_eq.trans (lettersWeight_groupWord_eq r s hs)
    rw [hrev, RedOrder.valueScale, hw']
    ring
  · have key : ∀ (E : List ((I → ℕ) × Bool)) (hE : E.map (signed col.obj) = rowList col.obj r)
        (a : (I → ℕ) × Bool) (K : List ((I → ℕ) × Bool)), E = a :: K →
        ∀ (b : List I) (B : List (List I)) (x : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V),
          rowFun col ε E (b :: B)
              (rowCast hE.symm (raiseOne (RibbonDiagramB.obj (rowObj col.obj r)).obj i x)) =
            rowFun col ε E ((b ++ [i]) :: B) (rowCast hE.symm x) := by
      rintro _ hE a K rfl b B x
      rw [rowFun_concat]
      exact congrArg (rowFun col ε _ _)
        (hom_rho_apply (eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) hE.symm)) _ x)
    rw [groupList_addStrand, groupList_eq_cons]
    exact key _ (map_endList col r) _ _ (endList_eq_cons r) _ _ _

variable (col ε r) in
/-- The coefficient of the highest weight vector of the last end. -/
def rowTop : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V →ₗ[ℤ[T;T⁻¹]]
    (RibbonDiagramB.obj (rowObj col.obj (Fin.init r))).obj.V :=
  topPart col (ε (r (Fin.last n))) ∘ₗ
    (rowSplit [signed col.obj (r (Fin.last n))] (rowList col.obj (Fin.init r))).hom.1 ∘ₗ
      rowCast (cons_rowList_init col r).symm

/-- The coefficient of an end put on the right. -/
theorem rowTop_rowPush (v : (endObj col (r (Fin.last n))).obj.V)
    (y : (RibbonDiagramB.obj (rowObj col.obj (Fin.init r))).obj.V) :
    rowTop col ε r (rowPush col r (v ⊗ₜ[ℤ[T;T⁻¹]] y)) = ε (r (Fin.last n)) v • y := by
  refine (congrArg (fun x => topPart col (ε (r (Fin.last n)))
    ((rowSplit [signed col.obj (r (Fin.last n))] (rowList col.obj (Fin.init r))).hom.1 x))
      (rowCast_symm_rowCast (cons_rowList_init col r) _ _)).trans ?_
  exact congrArg (topPart col (ε (r (Fin.last n)))) (congrArg (fun φ => φ.hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] y))
    (rowJoin_comp_rowSplit [signed col.obj (r (Fin.last n))] (rowList col.obj (Fin.init r))))

/-- **A red strand added on the right**: the pairing is the pairing with the coefficient of the
highest weight vector of the new end. -/
theorem IsGramFunctional.addRed (hD : (D : ℤ) = C.index) (hε : IsTopFunctional col ε L)
    {s : StendhalTriple (labels C w (Fin.init r)) ν}
    {Φ : Completion col (Fin.init r) →ₗ[QSeries] QSeries}
    (hΦ : IsGramFunctional Q D col (Fin.init r) s Φ) :
    IsGramFunctional Q D col r (s.addRed (labels C w r))
      (Φ ∘ₗ (rowTop col ε r).baseChange QSeries) := by
  obtain rfl := hΦ.unique (isGramFunctional_gramDual hD hε s)
  refine Eq.mpr (congrArg (IsGramFunctional Q D col r (s.addRed (labels C w r))) ?_)
    (isGramFunctional_gramDual hD hε (s.addRed (labels C w r)))
  refine completion_functional_ext (col := col) (r := r) fun μ t => ?_
  refine (liftBaseChange_one_tmul (gramDual D col ε (Fin.init r) s)
    (rowTop col ε r (projectiveVector col r t))).trans
      (Eq.trans ?_ (liftBaseChange_one_tmul (gramDual D col ε r (s.addRed (labels C w r))) _).symm)
  refine congrArg (algebraMap ℤ[T;T⁻¹] QSeries) ?_
  have hs' := kappaOrCard_addRed r s (Nat.zero_le n)
  by_cases hs : kappaOrCard s 0 = 0
  swap
  · rw [gramDual_eq_zero hs, gramDual_eq_zero (hs'.symm ▸ hs), LinearMap.zero_apply,
      LinearMap.zero_apply]
  rw [gramDual_apply hs, gramDual_apply (hs'.trans hs)]
  refine congrArg₂ (· * ·) (congrArg (fun e : ℤ =>
    ((S.datum.qRoot ^ e : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ?_) ?_
  · have hW : List.ofFn (fun a : Fin (n + 1) => (a.rev : ℕ)) =
        n :: List.ofFn fun a : Fin n => (a.rev : ℕ) := by
      rw [List.ofFn_succ, Fin.rev_zero, Fin.val_last]
      exact congrArg _ (congrArg List.ofFn (funext fun a => by simp))
    rw [groupList_addRed, hW, groupWord_cons, List.map_nil, List.reverse_concat,
      RedOrder.valueScale]
    refine (valueScale_congr C _ fun m hm => ?_).symm
    rw [List.mem_reverse, inr_mem_groupWord, List.mem_ofFn] at hm
    obtain ⟨a, rfl⟩ := hm
    exact (rowWeights_val r a.rev.castSucc).trans (rowWeights_val (Fin.init r) a.rev).symm
  · have key : ∀ (E : List ((I → ℕ) × Bool)) (hE : E.map (signed col.obj) = rowList col.obj r),
        E = r (Fin.last n) :: endList (Fin.init r) →
        ∀ (B : List (List I)) (x : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V),
          rowFun col ε E ([] :: B) (rowCast hE.symm x) =
            rowFun col ε (endList (Fin.init r)) B
              (rowCast (map_endList col (Fin.init r)).symm (rowTop col ε r x)) := by
      rintro _ hE rfl B x
      obtain ⟨y, rfl⟩ : ∃ y, rowPush col r y = x := by
        obtain ⟨y, hy⟩ := rowTensor_surjective [signed col.obj (r (Fin.last n))]
          (rowList col.obj (Fin.init r)) (rowCast (cons_rowList_init col r).symm x)
        exact ⟨y, (congrArg (rowCast (cons_rowList_init col r)) hy).trans
          (rowCast_symm_rowCast _ _ x)⟩
      refine DFunLike.congr_fun (f := rowFun col ε _ ([] :: B) ∘ₗ rowCast hE.symm ∘ₗ rowPush col r)
        (g := rowFun col ε _ B ∘ₗ rowCast (map_endList col (Fin.init r)).symm ∘ₗ rowTop col ε r ∘ₗ
          rowPush col r) (TensorProduct.ext' fun v y => ?_) y
      refine Eq.trans ?_ (congrArg (fun x => rowFun col ε _ B
        (rowCast (map_endList col (Fin.init r)).symm x)) (rowTop_rowPush (ε := ε) v y)).symm
      refine Eq.trans ?_ ((rowFun col ε (endList (Fin.init r)) B ∘ₗ
        rowCast (map_endList col (Fin.init r)).symm).map_smul (ε (r (Fin.last n)) v) y).symm
      refine (rowFun_nil_cons col ε _ _ _ _).trans ?_
      have e : rowTensor [signed col.obj (r (Fin.last n))] (rowList col.obj (Fin.init r))
          (v ⊗ₜ[ℤ[T;T⁻¹]] y) = rowCast (congrArg (signed col.obj (r (Fin.last n)) :: ·)
            (map_endList col (Fin.init r))) ((endCons col (r (Fin.last n))
              (endList (Fin.init r))).hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]]
                rowCast (map_endList col (Fin.init r)).symm y)) := by
        refine Eq.trans ?_ (rowJoin_rowCast col _ (map_endList col (Fin.init r)) _ _)
        exact congrArg (fun x => rowTensor [signed col.obj (r (Fin.last n))] _ (v ⊗ₜ[ℤ[T;T⁻¹]] x))
          (rowCast_symm_rowCast _ _ y).symm
      refine (congrArg (fun x => rowFun col ε _ B (topPart col (ε (r (Fin.last n)))
        ((endUncons col (r (Fin.last n)) (endList (Fin.init r))).hom.1 x)))
          ((congrArg (fun x => rowCast hE.symm (rowCast (cons_rowList_init col r) x)) e).trans
            ((congrArg (rowCast hE.symm) (rowCast_rowCast _ _ _)).trans
              (rowCast_symm_rowCast _ _ _)))).trans ?_
      refine (congrArg (fun x => rowFun col ε _ B (topPart col (ε (r (Fin.last n))) x))
        (endUncons_endCons col _ _ _)).trans ?_
      exact (congrArg _ (topPart_tmul col _ _ _)).trans (map_smul _ _ _)
    rw [groupList_addRed]
    exact (key _ (map_endList col r) (endList_eq_cons r) _ _).symm

end Last

end FloerLinks.Webster
