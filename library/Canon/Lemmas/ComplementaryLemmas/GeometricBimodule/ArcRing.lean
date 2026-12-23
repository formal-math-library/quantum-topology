import Canon.Khovanov.ArcAlgebra.Algebra
import Canon.Lemmas.Khovanov.ArcAlgebra.CentreTransfer
import Canon.Lemmas.Khovanov.InternalDegree
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module

/-!
# The two constructions of Khovanov's arc algebra

A commutative ring `A` with a comultiplication `Δ` has an arc algebra `ArcAlgebra ℤ A n`, the direct
sum over the pairs of crossingless matchings of the tensor powers of `A` on the circles between
them.  Its product merges all incoming circles of a component of the contraction surface into one
outgoing circle, and comultiplies from there.  Khovanov's ring `KhovanovArc.ArcAlgebra n` consists
of the integer functions on the labellings of the circles by `1` and `X`, and its structure
constants are the values of the contraction surface.  The two agree, with units and gradings, for
`A = ℤ[X]/(X²)` and its comultiplication `Khovanov.comul ℤ`.

## Main definitions

* `Published.Links.ArcAlgebra.arcEquiv n`: the isomorphism of additive groups between
  `KhovanovArc.ArcAlgebra n` and `ArcAlgebra ℤ (DualNumber ℤ) n`.

## Main results

* `Published.Links.ArcAlgebra.arcEquiv_mul`, `Published.Links.ArcAlgebra.arcEquiv_one`: it respects
  the products and the units.
* `Published.Links.ArcAlgebra.arcEquiv_mem_grading_iff`: it respects the gradings.
* `Published.Links.ArcAlgebra.map_eq_star`: the map of a surface, computed from one outgoing circle
  of each component.
-/

open TangleB Finset
open scoped TensorProduct Classical

noncomputable section

namespace Published.Links.ArcAlgebra

section Star

open EdgeProduct KhovanovArc

attribute [-simp] PiTensorProduct.singleAlgHom_apply

variable {R α : Type*} [CommRing R] [CommRing α] [Algebra R α] {d : α ⊗[R] α}
variable {A B Γ : Type*} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Γ] [DecidableEq Γ]
  {a : A → Γ} {b : B → Γ} {s : Γ → ℕ}

/-- The map of a surface, computed by merging all incoming circles of a component into one of its
outgoing circles, multiplying by the handle element to the genus, and comultiplying from there onto
each of the other outgoing circles. -/
theorem map_eq_star (S : Presentation a b s) (hd : IsBalanced d) {root : Γ → B}
    (hroot : ∀ k, b (root k) = k) (x : ⨂[R] _ : A, α) :
    S.map d x = push R α (root ∘ a) x * ∏ o, if root (b o) = o then
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ : B => α) o
          (LinearMap.mul' R α d ^ genusOfSaddles a b s (b o))
      else edge d (root (b o), o) := by
  let g := genusOfSaddles a b s
  let N : Finset B := univ.filter fun o => root (b o) ≠ o
  let G : Multiset (B × B) := N.val.map (fun o => (root (b o), o)) +
    univ.val.bind fun k => Multiset.replicate (g k) (root k, root k)
  have hto : ∀ o, Joined G (root (b o)) o := fun o => by
    by_cases ho : root (b o) = o
    · rw [ho]
      exact .refl _
    · exact .rel _ _ (Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨o, by simp [N, ho], rfl⟩)))
  let S₀ : Presentation a b s :=
    { mergeMap := root ∘ a
      graph := G
      component_mergeMap := fun i => hroot _
      surjective := S.surjective
      joined_iff := fun o o' => by
        refine ⟨fun h => ?_, fun h => ((hto o).symm _ _).trans _ _ _ (h ▸ hto o')⟩
        induction h with
        | rel u v hm =>
          rcases Multiset.mem_add.1 hm with hm | hm
          · obtain ⟨w, -, he⟩ := Multiset.mem_map.1 hm
            obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 he
            exact hroot _
          · obtain ⟨k, -, hk⟩ := Multiset.mem_bind.1 hm
            obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 (Multiset.eq_of_mem_replicate hk)
            rfl
        | refl u => rfl
        | symm u v _ ih => exact ih.symm
        | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      euler := fun w => by
        have hG : (G.map fun e => w (b e.1)).sum = ∑ o ∈ N, w (b o) + ∑ k, (g k : ℤ) * w k := by
          simp [G, Multiset.map_bind, Multiset.sum_bind, Multiset.map_replicate, hroot]
        have hN : ∑ o ∈ N, w (b o) + ∑ k, w k = ∑ o, w (b o) := by
          rw [← Finset.sum_filter_not_add_sum_filter univ fun o => root (b o) = o]
          congr 1
          exact Finset.sum_nbij' root b (by simp [hroot]) (by simp) (fun k _ => hroot k)
            (by simp) fun k _ => by rw [hroot]
        have hg : ∑ k, (2 * (g k : ℤ) + ((univ.filter fun x => a x = k).card +
            (univ.filter fun y => b y = k).card)) * w k = ∑ k, (2 + (s k : ℤ)) * w k :=
          Finset.sum_congr rfl fun k _ => by
            congr 1
            exact_mod_cast S.two_mul_genus k
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hg
        rw [← sum_comp_eq_sum_card a w, ← sum_comp_eq_sum_card b w] at hg
        rw [hG]
        linarith }
  rw [S.map_eq hd S₀, Presentation.map_apply, EdgeProduct.prod_add,
    ← Finset.prod_filter_not_mul_prod_filter univ fun o => root (b o) = o]
  congr 2
  · rw [EdgeProduct.prod, Multiset.map_map]
    exact Finset.prod_congr rfl fun o ho => (if_neg (Finset.mem_filter.1 ho).2).symm
  · have hloop : ∀ (z : α ⊗[R] α) (o : B), edge z (o, o) =
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ : B => α) o (LinearMap.mul' R α z) :=
      fun z o => by
        induction z using TensorProduct.induction_on with
        | zero => simp [edge]
        | tmul u v => simp [edge, Algebra.TensorProduct.productMap_apply_tmul]
        | add u v hu hv => simp only [edge, map_add] at hu hv ⊢; rw [hu, hv]
    rw [EdgeProduct.prod, Multiset.map_bind, Multiset.prod_bind]
    simp only [Multiset.map_replicate, Multiset.prod_replicate, hloop, ← map_pow]
    refine Finset.prod_nbij' root b (by simp [hroot]) (by simp) (fun k _ => hroot k)
      (by simp) fun k _ => ?_
    rw [if_pos (congrArg root (hroot k)), hroot]

end Star

open KhovanovArc

variable {n : ℕ} (a c d : Matching n)

/-- The components of the surface that contracts `c` between the closures by `a` and `c` and by `a`
and `d`. -/
abbrev ContractionPiece : Type :=
  Piece (vertical n) (closing (vertical n) (verticalState n) a c)
    (closing (vertical n) (verticalState n) a d)

/-- The classes of the points under the arcs of `a`, `c` and `d`. -/
abbrev ContractionClass : Type :=
  Quotient (_root_.ArcAlgebra.contractionComponents d.toCrossingless c.toCrossingless
    a.toCrossingless)

/-- The components of the contraction surface are the classes of the points under the three
matchings. -/
def pieceEquiv : ContractionPiece a c d ≃ ContractionClass a c d where
  toFun := Quotient.lift (fun p => Quotient.mk _ (index p)) fun p q h => Quotient.sound (by
    induction (h : pieceSetoid (vertical n) _ _ p q) with
    | rel p q h =>
      rcases h with h | h
      · exact Relation.EqvGen.mono (fun _ _ h => h.imp_right .inl) _ _ (linked_circles a c h)
      · exact Relation.EqvGen.mono (fun _ _ h => h.imp_right .inr) _ _ (linked_circles a d h)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih')
  invFun := Quotient.lift (fun i => Quotient.mk _ (bottomPoint i)) fun i j h => Quotient.sound (by
    induction (h : _root_.ArcAlgebra.contractionComponents _ _ _ i j) with
    | rel i j h =>
      rcases h with h | h | h
      · exact Relation.EqvGen.mono (fun _ _ => .inl) _ _
          (circleSetoid_of_circles a c (.rel _ _ (.inl h)))
      · exact Relation.EqvGen.mono (fun _ _ => .inl) _ _
          (circleSetoid_of_circles a c (.rel _ _ (.inr h)))
      · exact Relation.EqvGen.mono (fun _ _ => .inr) _ _
          (circleSetoid_of_circles a d (.rel _ _ (.inr h)))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih')
  left_inv := Quotient.ind fun p => mk_bottomPoint_index _ _ p
  right_inv := Quotient.ind fun _ => rfl

open LabelTensor EdgeProduct

/-- Renaming the circles of a labelling. -/
theorem push_pure {A B : Type*} [Fintype A] [DecidableEq B] (e : A ≃ B) (ℓ : A → Bool) :
    push ℤ (DualNumber ℤ) e (LabelTensor.pure ℓ) = LabelTensor.pure (ℓ ∘ e.symm) := by
  rw [LabelTensor.pure, push_tprod_eq, LabelTensor.pure]
  congr 1
  funext b
  exact Finset.prod_eq_single_of_mem _ (by simp) fun x hx hne =>
    absurd (e.eq_symm_apply.2 (Finset.mem_filter.1 hx).2) hne

/-- The comultiplication of the unit. -/
theorem comul_one : Khovanov.comul ℤ 1 = comulOne := by
  simp [Khovanov.comul, comulOne]

/-- The component of each incoming circle of the contraction. -/
def inPiece :
    Circle (vertical n) (verticalState n) c d ⊕ Circle (vertical n) (verticalState n) a c →
      ContractionPiece a c d :=
  Sum.elim (Quotient.map (toTop (vertical n)) fun _ _ h => toTop_piece (vertical n) _ a c d h)
    (pieceOfFirst (vertical n) _ _)

/-- The component of each outgoing circle of the contraction. -/
def outPiece : Circle (vertical n) (verticalState n) a d → ContractionPiece a c d :=
  pieceOfSecond (vertical n) _ _

/-- The number of saddles on each component of the contraction. -/
abbrev saddles : ContractionPiece a c d → ℕ := topSaddles (vertical n) _ _

variable {a c d}

/-- The class of a circle does not depend on the point on it. -/
theorem mk_out_eq {s : Setoid (Fin (2 * n))}
    (hs : ∀ i j, s i j → _root_.ArcAlgebra.contractionComponents d.toCrossingless c.toCrossingless
      a.toCrossingless i j) (i : Fin (2 * n)) :
    (Quotient.mk _ i : ContractionClass a c d) = Quotient.mk _ (Quotient.mk s i).out :=
  Quotient.sound (hs _ _ (Setoid.symm' s (Quotient.mk_out i)))

/-- The component of an incoming circle of the first factor. -/
theorem pieceEquiv_inPiece_inl (q : Circle (vertical n) (verticalState n) c d) :
    pieceEquiv a c d (inPiece a c d (.inl q)) = Quotient.mk _ (circleEquiv c d q).out := by
  induction q using Quotient.ind with | _ p
  refine Eq.trans ?_ (mk_out_eq (fun _ _ => Relation.EqvGen.mono (fun _ _ => .inr) _ _) (index p))
  rcases p with (x | i | i) | l
  · exact x.1.elim0
  · rfl
  · rfl
  · exact l.elim0

/-- The component of an incoming circle of the second factor. -/
theorem pieceEquiv_inPiece_inr (q : Circle (vertical n) (verticalState n) a c) :
    pieceEquiv a c d (inPiece a c d (.inr q)) = Quotient.mk _ (circleEquiv a c q).out := by
  induction q using Quotient.ind with | _ p
  exact mk_out_eq (fun _ _ => Relation.EqvGen.mono (fun _ _ h => h.imp_right .inl) _ _) (index p)

/-- The component of an outgoing circle. -/
theorem pieceEquiv_outPiece (q : Circle (vertical n) (verticalState n) a d) :
    pieceEquiv a c d (outPiece a c d q) = Quotient.mk _ (circleEquiv a d q).out := by
  induction q using Quotient.ind with | _ p
  exact mk_out_eq (fun _ _ => Relation.EqvGen.mono (fun _ _ h => h.imp_right .inr) _ _) (index p)

/-- Corresponding fibres have as many elements. -/
theorem card_fibre {X Y K K' : Type*} [Fintype X] (e : X ≃ Y) (κ : K ≃ K') {F : X → K} {G : Y → K'}
    (h : ∀ x, κ (F x) = G (e x)) (k : K) :
    Nat.card {y // G y = κ k} = (univ.filter fun x => F x = k).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.subtypeEquiv fun x => by rw [← h, κ.apply_eq_iff_eq]).symm

/-- The genus of a component. -/
theorem genusOfSaddles_eq_genus (k : ContractionPiece a c d) :
    genusOfSaddles (inPiece a c d) (outPiece a c d) (saddles a c d) k =
      _root_.ArcAlgebra.genus d.toCrossingless c.toCrossingless c.toCrossingless a.toCrossingless
        (pieceEquiv a c d k) := by
  have h : (univ.filter fun x => inPiece a c d x = k).card =
      (univ.filter fun x => inPiece a c d (.inl x) = k).card +
        (univ.filter fun x => inPiece a c d (.inr x) = k).card := by
    simp only [Finset.card_filter, Fintype.sum_sum_type]
  unfold genusOfSaddles _root_.ArcAlgebra.genus
  rw [card_fibre (circleEquiv c d) (pieceEquiv a c d) pieceEquiv_inPiece_inl,
    card_fibre (circleEquiv a c) (pieceEquiv a c d) pieceEquiv_inPiece_inr,
    card_fibre (circleEquiv a d) (pieceEquiv a c d) pieceEquiv_outPiece,
    card_fibre (Equiv.refl (Fin (2 * n))) (pieceEquiv a c d)
      (F := fun j => Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr j)))) (G := Quotient.mk _)
      (fun _ => rfl), h]
  unfold saddles topSaddles
  congr!

/-- The contraction of a matching is the product of the two blocks. -/
theorem sum_leftSurfaceCoeff_smul_pure
    (ℓ₁ : Circle (vertical n) (verticalState n) c d → Bool)
    (ℓ₂ : Circle (vertical n) (verticalState n) a c → Bool) :
    ∑ ℓ', leftSurfaceCoeff (vertical n) (verticalState n) a c d ℓ₁ ℓ₂ ℓ' •
        LabelTensor.pure (ℓ' ∘ (circleEquiv a d).symm) =
      _root_.ArcAlgebra.mulSummand (Khovanov.comul ℤ) d.toCrossingless c.toCrossingless
        c.toCrossingless a.toCrossingless (LabelTensor.pure (ℓ₁ ∘ (circleEquiv c d).symm))
          (LabelTensor.pure (ℓ₂ ∘ (circleEquiv a c).symm)) := by
  obtain ⟨S⟩ : Nonempty (Presentation (inPiece a c d) (outPiece a c d) (saddles a c d)) :=
    nonempty_leftPresentation (D := vertical n) (verticalState n) a c d
  have h1 : ∑ ℓ', leftSurfaceCoeff (vertical n) (verticalState n) a c d ℓ₁ ℓ₂ ℓ' •
        LabelTensor.pure (ℓ' ∘ (circleEquiv a d).symm) = push ℤ (DualNumber ℤ) (circleEquiv a d)
          (S.map comulOne (LabelTensor.pure (Sum.elim ℓ₁ ℓ₂))) := by
    conv_rhs => rw [← sum_evalAt_smul_pure (S.map _ _), map_sum]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    rw [map_smul, push_pure, S.evalAt_map_eq_surfaceCoeff]
    rfl
  let root : ContractionPiece a c d → Circle (vertical n) (verticalState n) a d := fun k =>
    (circleEquiv a d).symm (Quotient.mk _ (pieceEquiv a c d k).out)
  have hroot : ∀ k, outPiece a c d (root k) = k := fun k => by
    apply (pieceEquiv a c d).injective
    rw [pieceEquiv_outPiece, Equiv.apply_symm_apply, ← mk_out_eq
      (fun _ _ => Relation.EqvGen.mono (fun _ _ h => h.imp_right .inr) _ _), Quotient.out_eq]
  have hout : ∀ {s : Setoid (Fin (2 * n))} (x : Quotient s) (k : ContractionPiece a c d),
      pieceEquiv a c d k = Quotient.mk _ x.out →
        circleEquiv a d (root k) = _root_.ArcAlgebra.outCircle d.toCrossingless c.toCrossingless
          a.toCrossingless x := fun x k h => by
    rw [Equiv.apply_symm_apply, h]
    rfl
  have hin₁ : _root_.ArcAlgebra.mergeAlong ℤ (DualNumber ℤ)
      (_root_.ArcAlgebra.outCircle d.toCrossingless c.toCrossingless a.toCrossingless)
        (LabelTensor.pure (ℓ₁ ∘ (circleEquiv c d).symm)) =
      push ℤ (DualNumber ℤ) (circleEquiv a d ∘ (root ∘ inPiece a c d) ∘ Sum.inl)
        (LabelTensor.pure ℓ₁) := by
    rw [← push_pure]
    refine (push_push _ _ _).trans ?_
    congr 2
    exact funext fun q => (hout _ _ (pieceEquiv_inPiece_inl q)).symm
  have hin₂ : _root_.ArcAlgebra.mergeAlong ℤ (DualNumber ℤ)
      (_root_.ArcAlgebra.outCircle d.toCrossingless c.toCrossingless a.toCrossingless)
        (LabelTensor.pure (ℓ₂ ∘ (circleEquiv a c).symm)) =
      push ℤ (DualNumber ℤ) (circleEquiv a d ∘ (root ∘ inPiece a c d) ∘ Sum.inr)
        (LabelTensor.pure ℓ₂) := by
    rw [← push_pure]
    refine (push_push _ _ _).trans ?_
    congr 2
    exact funext fun q => (hout _ _ (pieceEquiv_inPiece_inr q)).symm
  rw [h1, map_eq_star S isBalanced_comulOne hroot, Presentation.pure_sum, map_mul, map_mul, map_mul,
    push_push, push_push, push_push, push_push, map_prod]
  simp only [_root_.ArcAlgebra.mulSummand, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.mulRight_apply, LinearMap.mul_apply', hin₁, hin₂]
  congr 1
  refine Fintype.prod_equiv (circleEquiv a d) _ _ fun o => ?_
  rw [← hout _ _ (pieceEquiv_outPiece o), comul_one]
  by_cases ho : root (outPiece a c d o) = o
  · rw [if_pos ho, if_pos (congrArg _ ho), push_single, genusOfSaddles_eq_genus,
      pieceEquiv_outPiece]
  · rw [if_neg ho, if_neg fun h => ho ((circleEquiv a d).injective h), push_edge]
    rfl

attribute [local implicit_reducible] Generator

/-- The product of two labellings is the product of their blocks. -/
theorem toArc_leftMul_single (g h : Generator (vertical n) (verticalState n)) :
    toArc (leftMul (vertical n) (verticalState n) (Pi.single g 1) (Pi.single h 1)) =
      _root_.ArcAlgebra.mul (Khovanov.comul ℤ) (blockVec g) (blockVec h) := by
  obtain ⟨⟨c, d⟩, ℓ₁⟩ := g
  obtain ⟨⟨a, c'⟩, ℓ₂⟩ := h
  rw [toArc_apply]
  simp only [leftMul_single]
  conv_rhs => rw [blockVec, blockVec]
  rw [_root_.ArcAlgebra.mul_single_single (Khovanov.comul ℤ) (d.toCrossingless, c.toCrossingless)
    (c'.toCrossingless, a.toCrossingless)]
  by_cases hc : c' = c
  · subst hc
    rw [if_pos rfl, show (∑ w, leftCoeff (vertical n) (verticalState n) ⟨(c', d), ℓ₁⟩
      ⟨(a, c'), ℓ₂⟩ w • blockVec w) = ∑ ℓ', leftSurfaceCoeff (vertical n) (verticalState n) a c' d
        ℓ₁ ℓ₂ ℓ' • blockVec ⟨(a, d), ℓ'⟩ from ?_]
    · simp only [blockVec, ← map_smul]
      exact (map_sum (_root_.ArcAlgebra.single ℤ (DualNumber ℤ) d.toCrossingless a.toCrossingless)
        _ _).symm.trans (congrArg _ (sum_leftSurfaceCoeff_smul_pure ℓ₁ ℓ₂))
    · refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single (a, d) ?_ ?_).trans ?_)
      · rintro ⟨a', d'⟩ - hne
        refine Finset.sum_eq_zero fun ℓ' _ => ?_
        have h0 : leftCoeff (vertical n) (verticalState n) ⟨(c', d), ℓ₁⟩ ⟨(a, c'), ℓ₂⟩
            ⟨(a', d'), ℓ'⟩ = 0 := dif_neg fun e => hne (Prod.ext e.2.1 e.2.2)
        rw [h0, zero_smul]
      · simp
      · refine Finset.sum_congr rfl fun ℓ' _ => ?_
        simp [leftCoeff]
  · rw [if_neg fun e => hc (toCrossingless_injective e)]
    refine Finset.sum_eq_zero fun w _ => ?_
    obtain ⟨⟨a', d'⟩, ℓ'⟩ := w
    have h0 : leftCoeff (vertical n) (verticalState n) ⟨(c, d), ℓ₁⟩ ⟨(a, c'), ℓ₂⟩
        ⟨(a', d'), ℓ'⟩ = 0 := dif_neg fun e => hc e.1
    rw [h0, zero_smul]

/-- The product of two elements is the product of their images. -/
theorem toArc_leftMul (x y : Generator (vertical n) (verticalState n) → ℤ) :
    toArc (leftMul (vertical n) (verticalState n) x y) =
      _root_.ArcAlgebra.mul (Khovanov.comul ℤ) (toArc x) (toArc y) := by
  rw [leftMul_eq_sum, toArc_apply x, toArc_apply y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, toArc_leftMul_single]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => by rw [mul_comm (x g)]

variable (n) in
/-- Khovanov's ring `KhovanovArc.ArcAlgebra n` is the arc algebra `ArcAlgebra ℤ (DualNumber ℤ) n`: a
labelling of the circles between two matchings goes to its tensor. -/
def arcEquiv : KhovanovArc.ArcAlgebra n ≃+ _root_.ArcAlgebra ℤ (DualNumber ℤ) n :=
  (AddEquiv.refl _ : KhovanovArc.ArcAlgebra n ≃+
    (Generator (vertical n) (verticalState n) → ℤ)).trans toArc.toAddEquiv

/-- The product of `KhovanovArc.ArcAlgebra n` is the product `ArcAlgebra.mul` for the
comultiplication of `ℤ[X]/(X²)`. -/
theorem arcEquiv_mul (x y : KhovanovArc.ArcAlgebra n) : arcEquiv n (x * y) =
    _root_.ArcAlgebra.mul (Khovanov.comul ℤ) (arcEquiv n x) (arcEquiv n y) :=
  toArc_leftMul x y

/-- The unit of `KhovanovArc.ArcAlgebra n` is the unit `ArcAlgebra.one`. -/
theorem arcEquiv_one : arcEquiv n 1 = _root_.ArcAlgebra.one ℤ (DualNumber ℤ) n := by
  let _ : Fintype (CrossinglessMatching n) := .ofEquiv _ Matching.equivCrossingless
  have h : _root_.ArcAlgebra.one ℤ (DualNumber ℤ) n =
      _root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n fun _ => LabelTensor.pure fun _ => false := by
    rw [_root_.ArcAlgebra.diagonal_apply, _root_.ArcAlgebra.one, finsum_eq_sum_of_fintype]
    rfl
  refine toArc.eq_symm_apply.1 (funext fun g => ?_)
  obtain ⟨⟨a, c⟩, ℓ⟩ := g
  rw [toArc_symm_apply, ofArc_apply, h]
  by_cases hac : a = c
  · subst hac
    rw [_root_.ArcAlgebra.component_diagonal, evalAt_pure]
    refine if_congr ⟨fun e => funext fun q => e.2 _, fun e => ⟨rfl, fun C => ?_⟩⟩ rfl rfl
    simpa using congrFun e (circleEquiv a a C)
  · rw [_root_.ArcAlgebra.component_diagonal_of_ne _ fun e => hac (toCrossingless_injective e).symm,
      map_zero]
    exact if_neg fun e => hac e.1

/-- The degree of a labelling, as a sum over the circles. -/
theorem sum_sign_eq (v : Generator (vertical n) (verticalState n)) :
    ∑ C, (if v.2 C = true then -1 else 1 : ℤ) = n - v.degree := by
  rw [Finset.sum_ite, Generator.degree]
  simp only [Finset.sum_const, Bool.not_eq_true]
  ring

/-- The tensor of a labelling is homogeneous. -/
theorem blockVec_mem (v : Generator (vertical n) (verticalState n)) :
    blockVec v ∈ Khovanov.arcRingGrading n v.degree := by
  refine Submodule.mem_iSup_of_mem (v.1.2.toCrossingless, v.1.1.toCrossingless)
    (Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, fun q =>
      if v.2 ((circleEquiv v.1.1 v.1.2).symm q) = true then -1 else 1, fun q => ?_, ?_, rfl⟩))
  · simp only [vec, Function.comp_apply]
    split_ifs
    · exact Khovanov.eps_mem_grading_neg_one ℤ
    · exact Khovanov.one_mem_grading_one ℤ
  · rw [← sum_sign_eq]
    exact (circleEquiv v.1.1 v.1.2).symm.sum_comp fun C => if v.2 C = true then (-1 : ℤ) else 1

/-- The homogeneous elements are the combinations of labellings of their degree. -/
theorem mem_arcRingGrading_iff (x : Generator (vertical n) (verticalState n) → ℤ) (j : ℤ) :
    toArc x ∈ Khovanov.arcRingGrading n j ↔ ∀ v, x v ≠ 0 → v.degree = j := by
  constructor
  · have h : Khovanov.arcRingGrading n j ≤ (supportedIn Generator.degree j).comap ofArc := by
      refine iSup_le fun p => ?_
      obtain ⟨c, hc⟩ := Matching.equivCrossingless.surjective p.1
      obtain ⟨a, ha⟩ := Matching.equivCrossingless.surjective p.2
      obtain rfl : (c.toCrossingless, a.toCrossingless) = p := Prod.ext hc ha
      rw [Khovanov.tensorGrading_eq_span_monomials, Submodule.map_span_le]
      rintro _ ⟨s, hs, rfl⟩
      let v : Generator (vertical n) (verticalState n) :=
        ⟨(a, c), fun C => decide (s (circleEquiv a c C) ≠ 1)⟩
      have hv : _root_.ArcAlgebra.single ℤ (DualNumber ℤ) c.toCrossingless a.toCrossingless
          (⨂ₜ[ℤ] q, if s q = 1 then (1 : DualNumber ℤ) else DualNumber.eps) = blockVec v := by
        refine congrArg _ (congrArg _ (funext fun q => ?_))
        by_cases hq : s q = 1 <;> simp [v, vec, hq]
      have hj : v.degree = j := by
        have hsum : ∑ C, (if v.2 C = true then -1 else 1 : ℤ) = ∑ q, (s q : ℤ) := by
          rw [← (circleEquiv a c).sum_comp]
          refine Finset.sum_congr rfl fun C _ => ?_
          rcases Int.units_eq_one_or (s (circleEquiv a c C)) with hC | hC <;> simp [v, hC]
        rw [sum_sign_eq, hs] at hsum
        exact sub_right_injective hsum
      rw [Submodule.mem_comap, hv, ofArc_blockVec, ← hj]
      exact single_mem_supportedIn _ _ _
    intro hx
    have := h hx
    rwa [Submodule.mem_comap, ← toArc_symm_apply, toArc.symm_apply_apply] at this
  · intro hx
    rw [toArc_apply]
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : x v = 0
    · rw [hv, zero_smul]
      exact zero_mem _
    · exact hx v hv ▸ Submodule.smul_mem _ _ (blockVec_mem v)

/-- The grading `KhovanovArc.ArcAlgebra.grading` is the grading `Khovanov.arcRingGrading`. -/
theorem arcEquiv_mem_grading_iff (x : KhovanovArc.ArcAlgebra n) (j : ℤ) :
    arcEquiv n x ∈ Khovanov.arcRingGrading n j ↔ x ∈ KhovanovArc.ArcAlgebra.grading n j :=
  mem_arcRingGrading_iff x j

end Published.Links.ArcAlgebra
