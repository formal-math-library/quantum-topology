/-
The frame of a cup at the first place among all orders of the red strands.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.Projective
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestCorner
import Canon.FoamCategories.Webster.Proofs.OrderStrips.CyclicInduced
import Canon.FoamCategories.Webster.Proofs.OrderStrips.FirstBlock
import Canon.FoamCategories.Webster.Proofs.OrderStrips.StripScalars
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue

/-!
# The frame of a cup at the first place

With a colour for each red strand the ends of a cup at the first place form a first block, whose
corner modulo what the box kills is one right module for all orders of the other red strands. A
diagram of all strands is read below the cup, and the corner of an order in the block of all orders
is the algebra of that order.

## Main definitions

* `FloerLinks.Webster.CupFirst.BoxQuotient`: the module of the box.
* `FloerLinks.Webster.CupFirst.RestStrip`: the corner of the other strands as a right module.
* `FloerLinks.Webster.CupFirst.frontValue`: a diagram of all strands, below the cup.

## Main statements

* `FloerLinks.Webster.CupFirst.mem_boxKilledBlock_iff`: the module of the box in every order.
* `FloerLinks.Webster.CupFirst.val_algebraValue_frontValue`: the value in the block.
-/

noncomputable section

universe u v

open MulOpposite
open scoped TensorProduct Classical

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap
open Canon.Stendhal (finP finContent finRelabel RedAlgebra redUnit extParams redContent
  redQuotientMap)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR.SizeAlgebra (cornerIdem)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (redColours orderList)

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

variable {I : Type u} {l : ℕ} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q)
  (Lam : Fin (l + 2) → I → ℕ) (μ g : I →₀ ℕ) (w : Equiv.Perm (Fin (l + 2)))

/-- The weight of all strands. -/
abbrev wholeSize : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2))
    (Canon.KLR.size (endsWeight l g + restWeight l μ)) :=
  ⟨endsWeight l g + restWeight l μ, rfl⟩

/-- The diagrams on all strands. -/
abbrev WholeAlgebra : Type (max u v) :=
  Canon.KLR.SizeAlgebra (finP hQ.toOther Lam)
    (Canon.KLR.size (endsWeight l g + restWeight l μ))

/-- The idempotent of all strands in the order of `w`. -/
abbrev wholeIdem : WholeAlgebra hQ Lam μ g :=
  orderIdem (finP hQ.toOther Lam) _ (redColours I (l + 2))
    (endsOrder I l ++ orderList (restEmb w))

/-- It is idempotent. -/
theorem isIdempotentElem_wholeIdem : IsIdempotentElem (wholeIdem hQ Lam μ g w) :=
  isIdempotentElem_cornerIdem _

/-- The idempotent of the ends and of the others. -/
abbrev pairIdem : Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) (endsWeight l g) ⊗[k]
    Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ)) :=
  blockOrder (finP hQ.toOther Lam) (endsWeight l g) (redColours I (l + 2)) (endsOrder I l) ⊗ₜ
    restOrderIdem hQ Lam μ w

/-- It is idempotent. -/
theorem isIdempotentElem_pairIdem : IsIdempotentElem (pairIdem hQ Lam μ g w) := by
  rw [IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul,
    (isIdempotentElem_blockOrder _ _ _ _).eq, (isIdempotentElem_restOrderIdem hQ Lam).eq]

variable [Fintype I]

/-- The corner of the other strands in the cut quotient, as a right module over theirs. -/
abbrev RestStrip : Type (max u v) :=
  Strip (NonUnitalRingHom.id (RestPart hQ.toOther Lam μ))
    (isIdempotentElem_restCut hQ Lam (μ := μ) (w := w)) (restCut hQ.toOther Lam μ)
    (isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := w))

/-- The scalars pass the action. -/
instance isScalarTower_restStrip : IsScalarTower k
    (isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := w)).Cornerᵐᵒᵖ
    (RestStrip hQ Lam μ w) :=
  Strip.isScalarTower_right restCut_smul

/-- The generator of that module. -/
def restGen : RestStrip hQ Lam μ w :=
  Strip.mk (restCut hQ.toOther Lam μ (restOrderIdem hQ Lam μ w))
    (isIdempotentElem_restCut hQ Lam).eq (isIdempotentElem_restCut hQ Lam).eq

variable (C Q) (D : ℕ) (w₀ : List I) [Fact (IsParameterPolynomials C Q)]
  (hg : Finsupp.toMultiset g = capContent C w₀ Lam (0 : Fin (l + 1)))

/-- What the box kills, in the corner of the two ends. -/
def boxKilledBlock : Submodule
    (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g) (redColours I (l + 2))
      (endsOrder I l)).Cornerᵐᵒᵖ
    (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g) (redColours I (l + 2))
      (endsOrder I l)).Corner where
  carrier := {c | boxColours (w := 1) rfl rfl g hQ.toOther Lam (cornerVal c) ∈
    boxKilledColours hQ.toOther (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) 0 g
      (boxSubmodule C Q D w₀ _ hg hQ)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, cornerVal_zero, map_zero]
    exact zero_mem _
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, cornerVal_add, map_add] at ha hb ⊢
    exact add_mem ha hb
  smul_mem' a c hc := by
    simp only [Set.mem_ofPred_eq] at hc ⊢
    show boxColours (w := 1) rfl rfl g hQ.toOther Lam (cornerVal c * cornerVal a.unop) ∈ _
    rw [map_mul (boxColours (w := (1 : Equiv.Perm (Fin (l + 2)))) rfl rfl g hQ.toOther Lam)]
    exact mul_mem_boxKilledColours hc _

/-- The module of the box. -/
abbrev BoxQuotient : Type (max u v) := _ ⧸ boxKilledBlock C Q hQ Lam g D w₀ hg

/-- Its generator. -/
def boxGen : BoxQuotient C Q hQ Lam g D w₀ hg := Submodule.Quotient.mk 1

variable {C Q D w₀} {w} (h₀ : w 0 = 0) (h₁ : w 1 = 1) {ν : Multiset I}
  (hν : Finsupp.toMultiset μ = ν)

include h₀ hg in
omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The content of the box in the order of `w`. -/
theorem capContent_comp :
    Finsupp.toMultiset g = capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) :=
  hg.trans (congrArg (fun a => CupCap.content C w₀ (Lam a)) (inv_apply_zero h₀).symm)

omit [Fintype I] in
/-- What is killed in a box depends on its two labels alone. -/
theorem boxSubmodule_heq {lam lam' : Fin (l + 2) → I → ℕ} (e₀ : lam 0 = lam' 0)
    (e₁ : lam 1 = lam' 1)
    (hlam : Finsupp.toMultiset g = capContent C w₀ lam (0 : Fin (l + 1)))
    (hlam' : Finsupp.toMultiset g = capContent C w₀ lam' (0 : Fin (l + 1))) :
    HEq (boxSubmodule C Q D w₀ lam hlam hQ) (boxSubmodule C Q D w₀ lam' hlam' hQ) := by
  have key : ∀ a b a' b' : I → ℕ, a = a' → b = b' → ∀ hab hab',
      HEq (boxSubmodule C Q D w₀ (l := 0) (j := 0) ![a, b] (g := g) hab hQ)
        (boxSubmodule C Q D w₀ (l := 0) (j := 0) ![a', b'] (g := g) hab' hQ) := by
    rintro a b _ _ rfl rfl hab hab'
    rfl
  exact key _ _ _ _ e₀ e₁ hlam hlam'

include h₀ h₁ in
omit [Fintype I] in
/-- **What the box kills is the same in every order of the other strands.** -/
theorem mem_boxKilledBlock_iff (c : (isIdempotentElem_blockOrder (finP hQ.toOther Lam)
      (endsWeight l g) (redColours I (l + 2)) (endsOrder I l)).Corner) :
    c ∈ boxKilledBlock C Q hQ Lam g D w₀ hg ↔
      boxColours h₀ h₁ g hQ.toOther Lam (cornerVal c) ∈ boxKilledColours hQ.toOther
        (Lam ∘ ⇑w⁻¹) 0 g (boxSubmodule C Q D w₀ _ (capContent_comp Lam g hg h₀) hQ) := by
  show boxColours (w := 1) rfl rfl g hQ.toOther Lam (cornerVal c) ∈
    boxKilledColours hQ.toOther (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) 0 g
      (boxSubmodule C Q D w₀ _ hg hQ) ↔ _
  generalize cornerVal c = x
  have H : ∀ (L L' : Fin 2 → I → ℕ), L = L' → ∀
      (φ : Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) (endsWeight l g) ≃ₐ[k]
        RedAlgebra hQ.toOther L g)
      (φ' : Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) (endsWeight l g) ≃ₐ[k]
        RedAlgebra hQ.toOther L' g)
      (R : Submodule k (Canon.StendhalAlgebra hQ.toOther L g))
      (R' : Submodule k (Canon.StendhalAlgebra hQ.toOther L' g)), HEq R R' →
      (∀ s, ∃ t, φ (Canon.KLR.e _ s) = Canon.KLR.e (extParams hQ.toOther L) t ∧
        φ' (Canon.KLR.e _ s) = Canon.KLR.e (extParams hQ.toOther L') t) →
      (∀ p, φ (Canon.KLR.x _ _ p) = Canon.KLR.x (extParams hQ.toOther L) _ p ∧
        φ' (Canon.KLR.x _ _ p) = Canon.KLR.x (extParams hQ.toOther L') _ p) →
      (∀ p, φ (Canon.KLR.tau _ _ p) = Canon.KLR.tau (extParams hQ.toOther L) _ p ∧
        φ' (Canon.KLR.tau _ _ p) = Canon.KLR.tau (extParams hQ.toOther L') _ p) →
      ((∀ b, cornerValue hQ.toOther L g (φ x * b) ∈ R) ↔
        ∀ b, cornerValue hQ.toOther L' g (φ' x * b) ∈ R') := by
    rintro L _ rfl φ φ' R R' hR he hx ht
    obtain rfl := eq_of_heq hR
    obtain rfl : φ = φ' := AlgEquiv.ext fun r => DFunLike.congr_fun
      (Canon.KLR.algHom_ext (f := φ.toAlgHom) (g := φ'.toAlgHom)
        (fun s => by obtain ⟨t, h, h'⟩ := he s; exact h.trans h'.symm)
        (fun p => (hx p).1.trans (hx p).2.symm) fun p => (ht p).1.trans (ht p).2.symm) r
    rfl
  have e₀ : (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) 0 = (Lam ∘ ⇑w⁻¹) 0 :=
    congrArg Lam (inv_apply_zero h₀).symm
  have e₁ : (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) 1 = (Lam ∘ ⇑w⁻¹) 1 :=
    congrArg Lam (inv_apply_one h₁).symm
  refine (mem_boxKilledColours.trans (H _ _ (congrArg₂ (fun a b => ![a, b]) e₀ e₁) _ _ _ _
    (boxSubmodule_heq hQ g e₀ e₁ hg (capContent_comp Lam g hg h₀)) (fun s => ?_) (fun p => ?_)
    fun p => ?_)).trans mem_boxKilledColours.symm
  · let σ := fun u : Equiv.Perm (Fin (l + 2)) => fun (a : u 0 = 0) (b : u 1 = 1) =>
      (Canon.KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl).symm
        (Canon.KLR.seqEquiv (rowColour I u) (mapDomain_endsWeight (l := l) a b g) s)
    have hσ : ∀ u a b, boxColours (w := u) a b g hQ.toOther Lam (Canon.KLR.e _ s) =
        Canon.KLR.e _ (σ u a b) := fun u a b => by
      rw [boxColours, AlgEquiv.trans_apply, colourIso_e, AlgEquiv.symm_apply_eq, embedIso_e,
        Equiv.apply_symm_apply]
    have hs : σ w h₀ h₁ = σ 1 rfl rfl := by
      refine congrArg (Canon.KLR.seqEquiv (strandColour I (boxColour (0 : Fin (l + 1)))) rfl).symm
        (Canon.KLR.Seq.ext ?_)
      rw [Canon.KLR.seqEquiv_val, Canon.KLR.seqEquiv_val]
      refine List.map_congr_left fun c hc => ?_
      have hc' : c ∈ Finsupp.toMultiset (endsWeight l g) := s.2 ▸ Multiset.mem_coe.2 hc
      simp only [endsWeight, map_add, ← Finsupp.toMultiset_map, Finsupp.toMultiset_single,
        Multiset.mem_add, Multiset.mem_map, one_smul, Multiset.mem_singleton] at hc'
      rcases hc' with (⟨i, -, rfl⟩ | rfl) | rfl <;> simp [h₀, h₁]
    exact ⟨σ 1 rfl rfl, hσ 1 rfl rfl, (hσ w h₀ h₁).trans (congrArg _ hs)⟩
  · have hx : ∀ (u : Equiv.Perm (Fin (l + 2))) a b, boxColours (w := u) a b g hQ.toOther Lam
        (Canon.KLR.x _ _ p) = Canon.KLR.x _ _ p := fun u a b => by
      rw [boxColours, AlgEquiv.trans_apply, colourIso_x, AlgEquiv.symm_apply_eq, embedIso_x]
    exact ⟨hx 1 rfl rfl, hx w h₀ h₁⟩
  · have ht : ∀ (u : Equiv.Perm (Fin (l + 2))) a b, boxColours (w := u) a b g hQ.toOther Lam
        (Canon.KLR.tau _ _ p) = Canon.KLR.tau _ _ p := fun u a b => by
      rw [boxColours, AlgEquiv.trans_apply, colourIso_tau, AlgEquiv.symm_apply_eq, embedIso_tau]
    exact ⟨ht 1 rfl rfl, ht w h₀ h₁⟩

/-! ### The diagrams of all strands below the cup -/

variable (C Q w₀) in
/-- A diagram of all strands read below the cup. -/
def frontValue : WholeAlgebra hQ Lam μ g →ₗ[k] TensorProductAlgebra Q (Lam ∘ ⇑w⁻¹)
    (ν + capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1))) :=
  belowValue C Q w₀ (Lam ∘ ⇑w⁻¹) hν (capContent_comp Lam g hg h₀) hQ ∘ₗ
    (fullColours h₀ h₁ μ g hQ.toOther Lam).toLinearMap ∘ₗ LinearMap.proj (wholeSize μ g)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Its value. -/
theorem frontValue_apply (r : WholeAlgebra hQ Lam μ g) :
    frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν r =
      belowValue C Q w₀ (Lam ∘ ⇑w⁻¹) hν (capContent_comp Lam g hg h₀) hQ
        (fullColours h₀ h₁ μ g hQ.toOther Lam (r (wholeSize μ g))) := rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The idempotent of the order is that of the triples. -/
theorem fullColours_wholeIdem :
    fullColours h₀ h₁ μ g hQ.toOther Lam (wholeIdem hQ Lam μ g w (wholeSize μ g)) =
      redUnit hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g) :=
  fullColours_orderIdem h₀ h₁ μ g hQ.toOther Lam

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- It is multiplicative through the order. -/
theorem frontValue_mul (r s : WholeAlgebra hQ Lam μ g) :
    frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν (r * wholeIdem hQ Lam μ g w * s) =
      frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν r * frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν s := by
  rw [frontValue_apply, frontValue_apply, frontValue_apply, Pi.mul_apply, Pi.mul_apply,
    map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam), map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam),
    fullColours_wholeIdem, belowValue, LinearMap.comp_apply, cornerValue_mul,
    AlgHom.toLinearMap_apply, map_mul]
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The idempotent of the order goes to the unit. -/
theorem frontValue_wholeIdem :
    frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν (wholeIdem hQ Lam μ g w) = 1 := by
  rw [frontValue_apply, fullColours_wholeIdem, belowValue, LinearMap.comp_apply,
    cornerValue_redUnit, AlgHom.toLinearMap_apply, map_one]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- It is onto. -/
theorem frontValue_surjective :
    Function.Surjective (frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν) := fun z => by
  obtain ⟨y, rfl⟩ := toBelow_surjective hν (capContent_comp Lam g hg h₀) hQ z
  obtain ⟨r, rfl⟩ := cornerValue_surjective y
  refine ⟨Pi.single (wholeSize μ g) ((fullColours h₀ h₁ μ g hQ.toOther Lam).symm r), ?_⟩
  rw [frontValue_apply, Pi.single_eq_same, AlgEquiv.apply_symm_apply]
  rfl

omit [Fintype I] in
/-- The number of all strands. -/
theorem size_wholeWeight :
    Canon.KLR.size (μ + g) + (l + 2) = Canon.KLR.size (endsWeight l g + restWeight l μ) := by
  rw [← Canon.Stendhal.size_redContent,
    Canon.KLR.size_eq_of_mapDomain_eq (rowColour I (1 : Equiv.Perm (Fin (l + 2))))
      (mapDomain_fullWeight rfl rfl μ g)]

omit [Fintype I] in
/-- The weight of the triples is that of all strands. -/
theorem finContent_eq_wholeSize
    (h : Canon.KLR.size (μ + g) + (l + 2) = Canon.KLR.size (endsWeight l g + restWeight l μ)) :
    finContent (μ + g) h = wholeSize μ g := by
  refine Subtype.ext (Finsupp.mapDomain_injective (Canon.Stendhal.finColour I (l + 2)).injective
    ((Canon.Stendhal.mapDomain_finContent (μ + g) h).trans ?_))
  rw [show ⇑(Canon.Stendhal.finColour I (l + 2)) = ⇑(rowColour I (1 : Equiv.Perm (Fin (l + 2))))
    from funext fun c => by rcases c with i | m <;> rfl]
  exact (mapDomain_fullWeight rfl rfl μ g).symm

omit [Fact (IsParameterPolynomials C Q)] in
/-- **The value of a diagram of all strands in the block of all orders.** -/
theorem val_algebraValue_frontValue
    (h : Canon.KLR.size (μ + g) + (l + 2) = Canon.KLR.size (endsWeight l g + restWeight l μ))
    (r : WholeAlgebra hQ Lam μ g) :
    (RedStrip.algebraValue hQ Lam
        (toMultiset_add_capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) hν
          (capContent_comp Lam g hg h₀)) w rfl
        (frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν r)).val =
      RedStrip.toBlock hQ.toOther Lam h
        (wholeIdem hQ Lam μ g w * r * wholeIdem hQ Lam μ g w) := by
  have hrel : ∀ (W : Canon.KLR.SizeWeight _ _) (hW : finContent (μ + g) h = W)
      (hm : W.1.mapDomain (rowColour I w) = redContent (μ + g) (l + 2))
      (z : WholeAlgebra hQ Lam μ g),
      finRelabel hQ.toOther Lam (μ + g) h (z (finContent (μ + g) h)) =
        orderIso hQ.toOther Lam (μ + g) w
          (colourIso (finP_Q_rowColour hQ.toOther Lam) hm (z W)) := by
    rintro W rfl hm z
    generalize z (finContent (μ + g) h) = y
    refine DFunLike.congr_fun (Canon.KLR.algHom_ext
      (f := (finRelabel hQ.toOther Lam (μ + g) h).toAlgHom)
      (g := (orderIso hQ.toOther Lam (μ + g) w).toAlgHom.comp
        (colourIso (finP_Q_rowColour hQ.toOther Lam) hm).toAlgHom)
      (fun s => ?_) (fun p => ?_) fun p => ?_) y
    · refine (Canon.KLR.relabel_e _ _ _ s).trans (Eq.symm ?_)
      refine (congrArg (orderIso hQ.toOther Lam (μ + g) w) (colourIso_e _ _ s)).trans
        ((orderIso_e _ _ _ _ _).trans (congrArg _ (Canon.KLR.Seq.ext ?_)))
      show ((Canon.KLR.seqEquiv _ hm s).1).map _ = _
      rw [Canon.KLR.seqEquiv_val, Canon.KLR.seqEquiv_val, List.map_map]
      refine List.map_congr_left fun c _ => ?_
      rcases c with i | m
      · rfl
      · show (Sum.inr (labelPerm w ((w m : Fin (l + 2)) : ℕ)) : I ⊕ ℕ) = _
        rw [labelPerm_val, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        rfl
    · exact (Canon.KLR.relabel_x _ _ _ p).trans ((congrArg
        (orderIso hQ.toOther Lam (μ + g) w) (colourIso_x _ _ p)).trans (orderIso_x _ _ _ _ p)).symm
    · exact (Canon.KLR.relabel_tau _ _ _ p).trans ((congrArg
        (orderIso hQ.toOther Lam (μ + g) w) (colourIso_tau _ _ p)).trans
          (orderIso_tau _ _ _ _ p)).symm
  have hblock : ∀ z : WholeAlgebra hQ Lam μ g, RedStrip.toBlock hQ.toOther Lam h z =
      RedStrip.blockMap hQ.toOther Lam (μ + g) (redQuotientMap hQ.toOther Lam (μ + g)
        (orderIso hQ.toOther Lam (μ + g) w
          (fullColours h₀ h₁ μ g hQ.toOther Lam (z (wholeSize μ g))))) := fun z =>
    congrArg (fun y => RedStrip.blockMap hQ.toOther Lam (μ + g)
      (redQuotientMap hQ.toOther Lam (μ + g) y))
      (hrel _ (finContent_eq_wholeSize μ g h) (mapDomain_fullWeight h₀ h₁ μ g) z)
  rw [hblock, Pi.mul_apply, Pi.mul_apply, map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam),
    map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam), fullColours_wholeIdem, frontValue_apply]
  generalize fullColours h₀ h₁ μ g hQ.toOther Lam (r (wholeSize μ g)) = X
  show (RedStrip.blockCornerEquiv hQ.toOther Lam (μ + g) w
    (TensorProductAlgebra.otherEquiv hQ (Lam ∘ ⇑w⁻¹) _
      ((TensorProductAlgebra.otherEquiv hQ (Lam ∘ ⇑w⁻¹) _).symm _))).val = _
  rw [AlgEquiv.apply_symm_apply]
  refine (RedStrip.val_blockCornerEquiv _ _).trans ?_
  rw [orderEmbedding_apply]
  refine congrArg _ ?_
  rw [show (Canon.Stendhal.redEmbedding hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g)
      (cornerValue hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g) X)) =
        Canon.Stendhal.cornerProj hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g) X from
      AlgEquiv.apply_symm_apply (Canon.Stendhal.redEquiv hQ.toOther _ _) _,
    Canon.Stendhal.val_cornerProj, orderQuotientIso_mk]

end FloerLinks.Webster.CupFirst

end
