import Canon.Lemmas.FloerLinks.Webster.CrossingClassLinear
import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Series
import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Words
import Canon.Lemmas.FloerLinks.Webster.CrossingVectors

/-!
# The classes of the values of a positive crossing

With the functionals of the triples, the graded dimensions of the algebras and of the bimodule of
a crossing are values on the vectors of triples and on their images under the map of the crossing.
So the functor of a positive crossing maps classes by that map, once the corners of its bimodule
have the dimensions of the algebra of coloured red strands.

## Main results

* `FloerLinks.Webster.gram_eq_rowFun`
* `FloerLinks.Webster.exists_dual_gram_crossing`
* `FloerLinks.Webster.mapsClasses_positive`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB
open KLRAlgebra (lo hi)

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [hQ : Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized}

section Lists

variable {n : ℕ} (i : Fin (n - 1))

omit [Fintype I] [DecidableEq I] in
/-- A list of all strands, from the right, around a crossing. -/
theorem ofFn_rev_eq_append {β : Type*} (f : Fin n → β) :
    List.ofFn (fun a => f a.rev) = (List.ofFn fun a => f a.rev).take (n - 2 - i) ++
      f (hi i) :: f (lo i) :: (List.ofFn fun a => f a.rev).drop (n - 2 - i + 2) := by
  have hi' := i.isLt
  conv_lhs => rw [← List.take_append_drop (n - 2 - i) (List.ofFn fun a => f a.rev),
    List.drop_eq_getElem_cons (i := n - 2 - i) (by simp; omega),
    List.drop_eq_getElem_cons (i := n - 2 - i + 1) (by simp; omega)]
  simp only [List.getElem_ofFn]
  congr 3
  · refine Fin.ext ?_
    show n - (n - 2 - (i : ℕ) + 1) = (i : ℕ) + 1
    omega
  · refine congrArg f (Fin.ext ?_)
    show n - (n - 2 - (i : ℕ) + 1 + 1) = (i : ℕ)
    omega

omit [Fintype I] [DecidableEq I] in
/-- A list of all strands after their exchange at a crossing. -/
theorem ofFn_crossingPerm_eq_append {β : Type*} (f : Fin n → β) :
    List.ofFn (fun a => f ((crossingPerm i)⁻¹ a.rev)) =
      (List.ofFn fun a => f a.rev).take (n - 2 - i) ++
        f (lo i) :: f (hi i) :: (List.ofFn fun a => f a.rev).drop (n - 2 - i + 2) := by
  have hi' := i.isLt
  rw [ofFn_rev_eq_append i fun a => f ((crossingPerm i)⁻¹ a)]
  simp only [crossingPerm, Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_right]
  congr 1
  · refine List.ext_getElem (by simp) fun p h₁ h₂ => ?_
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [List.length_take, List.length_ofFn] at h₁
    refine congrArg f (Equiv.swap_apply_of_ne_of_ne ?_ ?_) <;>
      simp [Fin.ext_iff, Fin.val_rev] <;> omega
  · congr 2
    refine List.ext_getElem (by simp) fun p h₁ h₂ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn]
    simp only [List.length_drop, List.length_ofFn] at h₁
    refine congrArg f (Equiv.swap_apply_of_ne_of_ne ?_ ?_) <;>
      simp [Fin.ext_iff, Fin.val_rev] <;> omega

omit [Fintype I] [DecidableEq I] in
/-- The numbers of the strands, from the right, are distinct. -/
theorem nodup_ofFn_rev : (List.ofFn fun a : Fin n => (a.rev : ℕ)).Nodup :=
  List.nodup_ofFn.2 (Fin.val_injective.comp Fin.rev_injective)

omit [Fintype I] [DecidableEq I] in
/-- Two lists over the strands stand in a relation that holds for each strand. -/
theorem forall₂_ofFn {α β : Type*} {R : α → β → Prop} {f : Fin n → α} {g : Fin n → β}
    (h : ∀ a, R (f a) (g a)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) :=
  List.forall₂_iff_get.2 ⟨by simp, fun p h₁ h₂ => by simpa using h _⟩

end Lists

variable {S : STData C hC hN w} {col : Colouring C hC hN S.q w}

/-- A vector moved to an equal row and back. -/
theorem rowCast_symm_rowCast {K K' : List (FreeLusztigRep
      (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q × Bool)} (h : K = K')
    (h' : K' = K) (x : (RibbonDiagramB.obj (listRow K)).obj.V) :
    rowCast h' (rowCast h x) = x := by
  subst h
  rfl

/-- Weights of highest weight vectors do not depend on the weights of red colours. -/
theorem IsTopFunctional.change {ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V}
    {L : ℕ → I → ℤ} (h : IsTopFunctional col ε L) (L' : ℕ → I → ℤ) :
    IsTopFunctional col ε L' where
  mem := h.mem
  raise := h.raise
  one := h.one
  below a b hb x hx := h.below a b hb x (by
    have e : lettersWeight C L (b.map .inl) = lettersWeight C L' (b.map .inl) := by
      simp only [lettersWeight, List.map_map]
      rfl
    rwa [e])

variable (C w) in
/-- The weights of the red colours of a row. -/
abbrev rowWeights {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (m : ℕ) (a : I) : ℤ :=
  (Canon.Stendhal.redValue (labels C w r) m a : ℤ)

omit [Fintype I] [DecidableEq I] in
/-- The weight of the colour of a strand is that of its end. -/
theorem rowWeights_val {n : ℕ} (r : Fin n → (I → ℕ) × Bool)
    (m : Fin n) : rowWeights C w r m = endWeight (r m) (C := C) (w := w) := by
  funext a
  rw [rowWeights, Canon.Stendhal.redValue_fin rfl]
  rfl

variable {n : ℕ} {r : Fin n → (I → ℕ) × Bool}

/-- The functionals after the map of a positive crossing have the values of the recursion. -/
theorem rowFun_rtHom_positive (i : Fin (n - 1)) {d : ℤ} (hd : S.datum.qRoot ^ d = S.q)
    {ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V}
    (hε : IsTopFunctional col ε (rowWeights C w r))
    (hE : ∀ a (i : I) (m : ℕ), m ≠ 0 → (endObj col a).obj.ρ (RestrictedUq.E
      (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i m)
        (col.signedVec a) = 0) (B B₀ : List (List I)) :
    rowFun col ε (endList (r ∘ ⇑(crossingPerm i)⁻¹)) B
      (rowCast (map_endList col (r ∘ ⇑(crossingPerm i)⁻¹)).symm
        (rtHom col (.positive r i (.nil _))
          (rowCast (map_endList col r) (rowVec col (endList r) B₀)))) =
      (S.datum.qRoot ^ S.datum.form (endWeight (r (hi i)) (C := C) (w := w))
          (endWeight (r (lo i)) (C := C) (w := w)) : ℤ[T;T⁻¹]ˣ).1 *
        crossingValue C (rowWeights C w r) S.datum.qRoot d
          (groupWord (List.ofFn fun a : Fin n => (((crossingPerm i)⁻¹ a.rev : Fin n) : ℕ))
            B).reverse
          (groupWord (List.ofFn fun a : Fin n => (a.rev : ℕ)) B₀) := by
  set N := List.ofFn fun a : Fin n => (a.rev : ℕ)
  have hall : List.Forall₂ (fun m a => rowWeights C w r m = endWeight a (C := C) (w := w)) N
      (endList r) := forall₂_ofFn fun a => rowWeights_val r a.rev
  have hv := hasCrossingValues_rowBeside_swapRow col (L := rowWeights C w r) hd hε hE
    (a := r (lo i)) (b := r (hi i)) (K := crossingPost r i) (P := crossingPre r i)
    (na := ((lo i : Fin n) : ℕ)) (nb := ((hi i : Fin n) : ℕ))
    (ns := N.drop (n - 2 - i + 2)) (ps := N.take (n - 2 - i))
    (List.forall₂_drop _ hall) (List.forall₂_take _ hall) (rowWeights_val r _)
    (rowWeights_val r _) (by
      rw [← ofFn_rev_eq_append i (fun a : Fin n => (a : ℕ))]
      exact nodup_ofFn_rev)
  rw [← ofFn_crossingPerm_eq_append i (fun a : Fin n => (a : ℕ)),
    ← ofFn_rev_eq_append i (fun a : Fin n => (a : ℕ))] at hv
  have hK : endList r = crossingPre r i ++ r (hi i) :: r (lo i) :: crossingPost r i :=
    ofFn_rev_eq_append i r
  have hK' : endList (r ∘ ⇑(crossingPerm i)⁻¹) =
      crossingPre r i ++ r (lo i) :: r (hi i) :: crossingPost r i :=
    ofFn_crossingPerm_eq_append i r
  have h₁ := map_endList col r
  have h₂ := map_endList col (r ∘ ⇑(crossingPerm i)⁻¹)
  rw [hK] at h₁
  rw [hK'] at h₂
  have key : ∀ (K₀ K : List ((I → ℕ) × Bool))
      (_ : K₀ = crossingPre r i ++ r (hi i) :: r (lo i) :: crossingPost r i)
      (_ : K = crossingPre r i ++ r (lo i) :: r (hi i) :: crossingPost r i)
      (g₀ : K₀.map (signed col.obj) = rowList col.obj r)
      (g : rowList col.obj (r ∘ ⇑(crossingPerm i)⁻¹) = K.map (signed col.obj)),
      rowFun col ε K B (rowCast g (rtHom col (.positive r i (.nil _))
        (rowCast g₀ (rowVec col K₀ B₀)))) =
      (S.datum.qRoot ^ S.datum.form (endWeight (r (hi i)) (C := C) (w := w))
          (endWeight (r (lo i)) (C := C) (w := w)) : ℤ[T;T⁻¹]ˣ).1 *
        crossingValue C (rowWeights C w r) S.datum.qRoot d
          (groupWord (List.ofFn fun a : Fin n => (((crossingPerm i)⁻¹ a.rev : Fin n) : ℕ))
            B).reverse (groupWord N B₀) := by
    rintro _ _ rfl rfl g₀ g
    rw [rtHom_positive_eq col r i g₀.symm g.symm]
    refine Eq.trans ?_ (hv B B₀)
    refine congrArg (rowFun col ε _ B) ?_
    refine (rowCast_symm_rowCast g.symm g _).trans ?_
    exact congrArg (rowBeside col _ _).hom.1 (rowCast_symm_rowCast g₀ g₀.symm _)
  exact key _ _ hK hK' _ _

/-- The unit `q` is the power of its root by the denominator. -/
theorem qRoot_zpow_natCast (hD : (D : ℤ) = C.index) : S.datum.qRoot ^ (D : ℤ) = S.q := by
  rw [hD, ← S.denom_eq]
  exact S.datum.qRoot_zpow

variable [NeZero D]

/-- The graded dimension of a red sequence after the root of `q` is put for the variable. -/
theorem eval₂_seqGdim_eq (r : Fin n → (I → ℕ) × Bool) {μ : I →₀ ℕ}
    (s t : Canon.KLR.Seq (Canon.Stendhal.redContent μ n)) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (S.datum.qRoot ^ (-(D : ℤ)))
        (RedOrder.seqGdim (Canon.Stendhal.extParams hQ.out.toOther (labels C w r)) (redOrigin I)
          (Set.range Sum.inr) s t) =
      ((S.datum.qRoot ^ RedOrder.valueScale C (rowWeights C w r) D s.1.reverse : ℤ[T;T⁻¹]ˣ) :
          ℤ[T;T⁻¹]) *
        crossingValue C (rowWeights C w r) S.datum.qRoot D s.1.reverse t.1 := by
  convert RedOrder.eval₂_seqGdim_eq_crossingValue C (rowWeights C w r) (fun _ _ => rfl)
    (fun _ => rfl) (L := Canon.Stendhal.redValue (labels C w r)) (fun _ _ => rfl) hQ.out.toOther
    S.datum.qRoot D (redOrigin I) (fun _ => rfl) (fun _ => rfl) (fun a => ?_)
    (fun m => RedOrder.redContent_inr_le_one ⟨m, rfl⟩) s t
  refine (IsRegular.of_ne_zero (sub_ne_zero.2 fun h => ?_)).left
  rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, zpow_val_eq_T S.qRoot_eq,
    zpow_val_eq_T S.qRoot_eq] at h
  have h' := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff ((D : ℤ) * (C.d a : ℤ))) h
  simp only [LaurentPolynomial.T_apply, if_pos] at h'
  rw [if_neg] at h'
  · exact one_ne_zero h'
  · have : (0 : ℤ) < (D : ℤ) * (C.d a : ℤ) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)) (by exact_mod_cast C.d_pos a)
    omega

/-- **The graded dimensions are values of the functionals.** For a triple without black strands
left of all ends the functional of its groups takes the vectors of triples to its graded
dimensions with them, times a power of the root of `q`. -/
theorem gram_eq_rowFun (hD : (D : ℤ) = C.index)
    {ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V} {L : ℕ → I → ℤ}
    (hε : IsTopFunctional col ε L) (r : Fin n → (I → ℕ) × Bool) {ν : Multiset I}
    (s : StendhalTriple (labels C w r) ν) (hs : kappaOrCard s 0 = 0)
    (u : StendhalTriple (labels C w r) ν) :
    gram C Q D (labels C w r) s u = algebraMap ℤ[T;T⁻¹] QSeries
      (((S.datum.qRoot ^ RedOrder.valueScale C (rowWeights C w r) D
          (groupWord (List.ofFn fun a : Fin n => (a.rev : ℕ)) (groupList r s)).reverse :
            ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        rowFun col ε (endList r) (groupList r s)
          (rowCast (map_endList col r).symm (projectiveVector col r u))) := by
  let μ := Multiset.toFinsupp ν
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  have hd := qRoot_zpow_natCast (S := S) hD
  set B := groupList r s
  set N := List.ofFn fun a : Fin n => (a.rev : ℕ)
  refine (gram_eq_seqGdim S.qRoot_eq hν s u).trans
    (congrArg (algebraMap ℤ[T;T⁻¹] QSeries) ((eval₂_seqGdim_eq _ _ _).trans ?_))
  show _ * crossingValue C _ _ _ (Canon.Stendhal.colours 0 s.word).reverse
    (Canon.Stendhal.colours 0 u.word) = _
  rw [show (s.toTriple hν).toSeq.1 = groupWord N B from colours_word_eq_groupWord s hs,
    colours_word_eq_groupWord s hs]
  refine congrArg (_ * ·) ?_
  by_cases hu : kappaOrCard u 0 = 0
  · refine Eq.trans ?_ (congrArg (fun x => rowFun col ε _ B x)
      ((congrArg _ (projectiveVector_eq_rowVec col _ u hu)).trans
        (rowCast_symm_rowCast _ _ _))).symm
    refine (congrArg (crossingValue C _ _ _ _) (colours_word_eq_groupWord u hu)).trans ?_
    refine (one_mul _).symm.trans ?_
    exact (hasCrossingValues_id col (hε.change _) hd
      (forall₂_ofFn fun a => rowWeights_val r a.rev) nodup_ofFn_rev B (groupList r u)).symm
  · obtain ⟨a, v, hv⟩ := exists_colours_word_eq_cons u hu
    rw [hv, crossingValue_inl_cons, show projectiveVector col r u = 0 from if_neg hu]
    exact ((congrArg (rowFun col ε _ B) (map_zero _)).trans (map_zero _)).symm

/-- **The graded dimensions are values of functionals.** For each triple after a crossing there is
a functional whose values on the vectors of triples and on their images under the map of the
crossing are the graded dimensions. -/
theorem exists_dual_gram_crossing (i : Fin (n - 1)) (hD : (D : ℤ) = C.index)
    {ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V} {L : ℕ → I → ℤ}
    (hε : IsTopFunctional col ε L)
    (hE : ∀ a (i : I) (m : ℕ), m ≠ 0 → (endObj col a).obj.ρ (RestrictedUq.E
      (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i m)
        (col.signedVec a) = 0)
    {ν : Multiset I}
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (labels C w r) ν)
      (crossingBimodule C D Q (labels C w r) i ν).carrier)]
    (hcor : HasCrossingCorners C Q D (labels C w r) i ν)
    (s : StendhalTriple (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ν) :
    ∃ φ : Module.Dual ℤ[T;T⁻¹]
        (RibbonDiagramB.obj (rowObj col.obj (r ∘ ⇑(crossingPerm i)⁻¹))).obj.V,
      (∀ u, gram C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) s u =
        algebraMap ℤ[T;T⁻¹] QSeries
          (φ (projectiveVector col (r ∘ ⇑(crossingPerm i)⁻¹) u))) ∧
      ∀ t : StendhalTriple (labels C w r) ν,
        pieceSeries s ((tensorWith (crossingBimodule C D Q (labels C w r) i ν)).obj
          (projObj C Q D t)) =
        algebraMap ℤ[T;T⁻¹] QSeries
          (φ (rtHom col (.positive r i (.nil _)) (projectiveVector col r t))) := by
  classical
  by_cases hs : kappaOrCard s 0 = 0
  swap
  · have hl : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (lo i).isLt
    have he : TensorProductAlgebra.idem Q (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) s = 0 := by
      refine TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ⟨⟨0, ?_⟩, fun m => ?_⟩
      · have := kappaOrCard_le_card s 0
        omega
      · rw [kappaOrCard, dif_pos hl] at hs
        have := Fin.le_def.1 (s.kappa.monotone (show (⟨0, hl⟩ : Fin n) ≤ m from
          Fin.le_def.2 (Nat.zero_le _)))
        show 0 < (s.kappa m : ℕ)
        omega
    refine ⟨0, fun u => Eq.trans ?_ (map_zero _).symm, fun t => Eq.trans ?_ (map_zero _).symm⟩ <;>
      refine qSeries_ext fun j => ?_
    · refine (coeff_gram s u j).trans ?_
      have hb : (grading C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ν j).map
          (cutMap Q _ s u) = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 ?_
        rintro _ ⟨x, _, rfl⟩
        show TensorProductAlgebra.idem Q _ s * x * TensorProductAlgebra.idem Q _ u = 0
        rw [he, zero_mul, zero_mul]
      rw [gramDim, hb, finrank_bot]
      rfl
    · refine ((coeff_pieceSeries _ _ j).trans (congrArg Nat.cast
        (finrank_piece_tensorWith_projObj _ t s j))).trans ?_
      have he' : TensorProductAlgebra.idem Q (labels C w r ∘ ⇑(crossingPerm i)⁻¹) s = 0 := he
      have hb : bimoduleCorner (crossingBimodule C D Q (labels C w r) i ν) t s j = ⊥ :=
        (Submodule.eq_bot_iff _).2 fun p hp =>
          hp.2.2.symm.trans ((congrArg
            (fun e : TensorProductAlgebra Q (labels C w r ∘ ⇑(crossingPerm i)⁻¹) ν =>
              MulOpposite.op e • _) he').trans (zero_smul _ _))
      exact congrArg Nat.cast ((congrArg (fun M : Submodule k _ => Module.finrank k M) hb).trans
        (finrank_bot _ _))
  let μ := Multiset.toFinsupp ν
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  set σ : ℕ → ℕ := ⇑(RedKLR.labelPerm (crossingPerm i))
  have hσ : rowWeights C w r ∘ σ = rowWeights C w (r ∘ ⇑(crossingPerm i)⁻¹) := by
    funext m a
    exact congrArg (fun x : I → ℕ => (x a : ℤ))
      (RedKLR.redValue_labelPerm (labels C w r) (crossingPerm i) m)
  have hN' : (List.ofFn fun a : Fin n => (a.rev : ℕ)).map σ =
      List.ofFn fun a : Fin n => (((crossingPerm i)⁻¹ a.rev : Fin n) : ℕ) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun a => RedKLR.labelPerm_val (crossingPerm i) a.rev)
  have hd := qRoot_zpow_natCast (S := S) hD
  set B := groupList (r ∘ ⇑(crossingPerm i)⁻¹) s
  set N := List.ofFn fun a : Fin n => (a.rev : ℕ)
  have hword := colours_word_eq_groupWord s hs
  set sc : ℤ[T;T⁻¹] := ((S.datum.qRoot ^ RedOrder.valueScale C
    (rowWeights C w (r ∘ ⇑(crossingPerm i)⁻¹)) D (groupWord N B).reverse : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹])
  refine ⟨sc • rowFun col ε (endList (r ∘ ⇑(crossingPerm i)⁻¹)) B ∘ₗ
    rowCast (map_endList col (r ∘ ⇑(crossingPerm i)⁻¹)).symm, fun u => ?_, fun t => ?_⟩
  · exact gram_eq_rowFun hD hε _ s hs u
  · refine (pieceSeries_crossing_eq_seqGdim S.qRoot_eq hcor hν t s).trans
      (congrArg (algebraMap ℤ[T;T⁻¹] QSeries)
        ((congrArg (_ * ·) (eval₂_seqGdim_eq r _ _)).trans ?_))
    show _ * (((S.datum.qRoot ^ RedOrder.valueScale C (rowWeights C w r) D
        ((Canon.Stendhal.colours 0 s.word).map (Sum.map id σ)).reverse : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      crossingValue C _ _ _
        ((Canon.Stendhal.colours 0 s.word).map (Sum.map id σ)).reverse
          (Canon.Stendhal.colours 0 t.word)) = sc * rowFun col ε _ B (rowCast
        (map_endList col (r ∘ ⇑(crossingPerm i)⁻¹)).symm
          (rtHom col (.positive r i (.nil _)) (projectiveVector col r t)))
    rw [hword, ← List.map_reverse, valueScale_map, hσ, List.map_reverse, map_groupWord, hN',
      mul_left_comm]
    refine congrArg (sc * ·) ?_
    by_cases ht : kappaOrCard t 0 = 0
    · refine Eq.trans ?_ (congrArg (fun x => rowFun col ε _ B (rowCast
        (map_endList col (r ∘ ⇑(crossingPerm i)⁻¹)).symm (rtHom col (.positive r i (.nil _)) x)))
          (projectiveVector_eq_rowVec col _ t ht)).symm
      rw [colours_word_eq_groupWord t ht]
      refine Eq.trans ?_ (rowFun_rtHom_positive i hd (hε.change _) hE B _).symm
      refine congrArg (fun x : ℤ => ((S.datum.qRoot ^ x : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * _) ?_
      rw [S.datum.form_symm, S.form_eq, redPair, hD,
        Int.mul_ediv_cancel_left _ (hD ▸ Int.natCast_ne_zero.2 (NeZero.ne D))]
      rfl
    · obtain ⟨a, v, hv⟩ := exists_colours_word_eq_cons t ht
      rw [hv, crossingValue_inl_cons, mul_zero, show projectiveVector col r t = 0 from if_neg ht]
      exact ((congrArg (rowFun col ε _ B) ((congrArg _ (map_zero _)).trans (map_zero _))).trans
        (map_zero _)).symm

/-- **The functor of a positive crossing maps classes by the map of the crossing**: it suffices
that the corners of its bimodules have the dimensions of the algebra of coloured red strands and
that the images of vectors of triples are combinations of vectors of triples. -/
theorem mapsClasses_positive (hD : (D : ℤ) = C.index) (i : Fin (n - 1))
    (hres : ∀ ν, HasUpperResolutions C Q D (labels C w r) ν)
    (hspan : ∀ ν, HasProjectiveSpan (Q := Q) C D (labels C w r) ν)
    (hsep : VectorsSeparated Q D col r)
    (hgram : GramCompatible Q D col (r ∘ ⇑(crossingPerm i)⁻¹))
    (hshift : ∀ ν, ∀ [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (labels C w r) ν)
      (crossingBimodule C D Q (labels C w r) i ν).carrier)],
      CommutesWithShifts (tensorWith (crossingBimodule C D Q (labels C w r) i ν)))
    (hcor : ∀ ν, HasCrossingCorners C Q D (labels C w r) i ν)
    (htop : ∃ ε L, IsTopFunctional col ε L ∧ ∀ a (i : I) (m : ℕ), m ≠ 0 →
      (endObj col a).obj.ρ (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum
        ℤ[T;T⁻¹] S.q i m) (col.signedVec a) = 0)
    (hvec : ∀ (ν : Multiset I) (t : StendhalTriple (labels C w r) ν),
      ∃ b : StendhalTriple (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ν → QSeries,
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.positive r i (.nil _)) (projectiveVector col r t) :
            Completion col (r ∘ ⇑(crossingPerm i)⁻¹)) =
          ∑ u, (b u ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col (r ∘ ⇑(crossingPerm i)⁻¹) u :
            Completion col (r ∘ ⇑(crossingPerm i)⁻¹)))
    (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)))
    (hΦ : IsPositiveCrossing C D Q (labels C w r) i Φ) :
    MapsClasses Q D col (.positive r i (.nil _)) Φ := by
  obtain ⟨ε, L, hε, hE⟩ := htop
  refine mapsClasses_positive_of_values hD r i hres hspan hsep hgram hshift (fun ν _ t => ?_) Φ hΦ
  obtain ⟨b, hb⟩ := hvec ν t
  refine ⟨b, fun s => ?_, hb⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_dual_gram_crossing i hD hε hE (hcor ν) s
  let g : QSeries ⊗[ℤ[T;T⁻¹]]
      (RibbonDiagramB.obj (rowObj col.obj (r ∘ ⇑(crossingPerm i)⁻¹))).obj.V →ₗ[ℤ[T;T⁻¹]]
        QSeries :=
    (TensorProduct.rid ℤ[T;T⁻¹] QSeries).toLinearMap ∘ₗ φ.lTensor QSeries
  have hg : ∀ a x, g (a ⊗ₜ[ℤ[T;T⁻¹]] x) = algebraMap ℤ[T;T⁻¹] QSeries (φ x) * a := fun a x =>
    (TensorProduct.rid_tmul a (φ x)).trans (Algebra.smul_def _ _)
  refine (hφ' t).trans ?_
  refine (mul_one _).symm.trans ((hg _ _).symm.trans ?_)
  refine (congrArg g hb).trans ((map_sum g _ _).trans (Finset.sum_congr rfl fun u _ => ?_))
  rw [hφ u, mul_comm]
  exact hg _ _

end FloerLinks.Webster
