/-
The part of a cut strip under a last strand.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.Strands
import Canon.Lemmas.FloerLinks.Webster.Moves.StripPeel

/-!
# The part of a cut strip under a last strand

Let `e'` cut the diagrams of `n` strands and `e` those of `n + 1`, and let the strip of the cut
quotient at `e'` have no higher `Tor` with the strips of diagrams from `e'`, with bijective
products. Adding a strand and tensoring gives the modules under a first and under a last strand. A
passage between them has as cokernel the part of the cut quotient under the last strand; it is
injective, so that part has no higher `Tor` with the strips from `e` and bijective products.

## Main definitions

* `FloerLinks.Webster.RedCut.IsPassage`: the properties of a passage.

## Main statements

* `FloerLinks.Webster.RedCut.IsPassage.piece`: both properties for that part.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra MulOpposite BalancedTensorProduct
open scoped Classical

attribute [local instance] FloerLinks.Webster.tensorLeftModule
  FloerLinks.Webster.tensorRightModule

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {red : Set I} {n : ℕ} {c : I}

namespace Strand

variable (S : Strand P n c)

omit [Fintype I] in
/-- The basis at the sequences of a set is free under its idempotent. -/
theorem freeIn (O : Set (List I)) : IsLeftFree S.add (cornerIdem P (n + 1) O)
    (fun m : {m : Slot n c × ℕ // m.1.1.1 ∈ O} => slotIdem P m.1.1) fun m => S.word m.1 where
  idem m := S.free.idem m.1
  mul_right m := by
    rw [← S.word_idem m.1, mul_assoc, E_mul_cornerIdem, if_pos m.2]
  left_mul m := S.free.left_mul m.1
  exists_coeff y h₁ h₂ := by
    let g := S.free.coeff y
    have hsum : g.sum (fun m b => S.add b * S.word m) = y := S.free.sum_coeff h₁ (mul_one y)
    have hg : g.filter (fun m => m.1.1.1 ∈ O) = g := by
      refine S.free.eq_of_sum_eq (fun m => ?_) (S.free.coeff_fix y) ?_
      · rw [Finsupp.filter_apply]
        split_ifs
        · exact S.free.coeff_fix y m
        · rw [zero_mul]
      · rw [hsum, Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter]
        conv_rhs => rw [← h₂, ← hsum, Finsupp.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only
        conv_rhs => rw [← S.word_idem m, mul_assoc, mul_assoc, E_mul_cornerIdem]
        split_ifs with hm
        · rw [S.word_idem]
        · rw [mul_zero, mul_zero]
    refine ⟨g.subtypeDomain fun m => m.1.1.1 ∈ O, fun m => S.free.coeff_fix y m.1, ?_⟩
    rw [← hsum]
    refine Finsupp.sum_subtypeDomain_index (h := fun m b => S.add b * S.word m) fun m hm => ?_
    rw [← hg, Finsupp.support_filter, Finset.mem_filter] at hm
    exact hm.2
  eq_zero g hg hs := by
    let emb := Function.Embedding.subtype fun m : Slot n c × ℕ => m.1.1.1 ∈ O
    have h0 := S.free.eq_zero (g.embDomain emb) (fun m => ?_)
      (by rw [Finsupp.sum_embDomain]; exact hs)
    · exact Finsupp.embDomain_eq_zero.1 h0
    · by_cases hm : m.1.1.1 ∈ O
      · rw [show m = emb ⟨m, hm⟩ from rfl, Finsupp.embDomain_apply_self]
        exact hg ⟨m, hm⟩
      · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨⟨m', h⟩, rfl⟩; exact hm h),
          zero_mul]

end Strand

variable {e' : SizeAlgebra P n} {he' : IsIdempotentElem e'} {f : SizeAlgebra P (n + 1)}
  {hf : IsIdempotentElem f}

variable (red) in
/-- The strip of the cut quotient at an idempotent. -/
abbrev CutStrip (he' : IsIdempotentElem e') : Type (max u v) :=
  Strip (cutMap P red n) he' (cutMap P red n) he'

variable (red) in
/-- The unit of the strip of the cut quotient. -/
def cutUnit (he' : IsIdempotentElem e') : CutStrip red he' :=
  Strip.mk (cutMap P red n e') (by rw [← map_mul, he'.eq]) (by rw [← map_mul, he'.eq])

theorem val_cutUnit : (cutUnit red he').val = cutMap P red n e' := rfl

variable (red) in
/-- The diagrams under a strand, tensored with the cut strip. -/
abbrev UnderStrand (S : Strand P n c) (he' : IsIdempotentElem e') (hf : IsIdempotentElem f) :
    Type (max u v) :=
  BalancedTensorProduct he'.Corner (CutStrip red he')
    (Strip S.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf)

variable (red) in
/-- A diagram as an element under the strand. -/
def underUnit (S : Strand P n c) :
    Strip S.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf →+
      UnderStrand red S he' hf :=
  tmulHom he'.Corner (CutStrip red he') _ (cutUnit red he')

theorem underUnit_surjective (S : Strand P n c) :
    Function.Surjective (underUnit (he' := he') (hf := hf) red S) := fun a => by
  induction a using tmul_induction with
  | zero => exact ⟨0, map_zero _⟩
  | tmul m x =>
    obtain ⟨r, hr⟩ := cutMap_surjective (red := red) m.val
    let b : he'.Corner := toCorner he' (e' * r * e')
      (by rw [← mul_assoc, ← mul_assoc, he'.eq]) (by rw [mul_assoc, he'.eq])
    refine ⟨b • x, ?_⟩
    rw [underUnit, ← tmulHom_balanced]
    congr 2
    refine Strip.ext ?_
    rw [Strip.val_op_smul, val_cutUnit, unop_op, show cornerVal b = e' * r * e' from rfl, map_mul,
      map_mul, hr, ← mul_assoc, ← mul_assoc, ← map_mul, he'.eq, m.left_val, m.val_right]
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩

/-- The coefficients of an element under the strand. -/
def underCoeffs (S : Strand P n c) (hf : IsIdempotentElem f) :
    UnderStrand red S he' hf →+ Coeffs P red n c :=
  BalancedTensorProduct.lift (AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
      (fun x => (S.theta red e' x.val).mapRange (fun v s => m.val * v s) (by ext; simp))
      fun x y => by
        rw [Strip.val_add, map_add, Finsupp.mapRange_add]
        intro v w; ext s; exact mul_add _ _ _)
    fun m m' => AddMonoidHom.ext fun x => Finsupp.ext fun q => funext fun s => by
      simp [add_mul])
    fun m b x => Finsupp.ext fun q => funext fun s => by
      show m.val * cutMap P red n (cornerVal b) * S.theta red e' x.val q s =
        m.val * S.theta red e' (S.add (cornerVal b) * x.val) q s
      rw [Strand.theta_add_mul_apply, Strand.theta_apply, mul_assoc, ← map_mul,
        ← map_mul (cutMap P red n), mul_cornerVal, ← mul_assoc, cornerVal_mul_self]

variable (IH : ∀ l : List I,
  IsTorAcyclic he'.Corner (CutStrip red he')
      (Strip (NonUnitalRingHom.id (SizeAlgebra P n)) he' (NonUnitalRingHom.id _)
        (isIdempotentElem_E (P := P) (n := n) l)) ∧
    Function.Bijective (Strip.pullHom : BalancedTensorProduct he'.Corner (CutStrip red he')
      (Strip (NonUnitalRingHom.id (SizeAlgebra P n)) he' (NonUnitalRingHom.id _)
        (isIdempotentElem_E (P := P) (n := n) l)) →+
      Strip (cutMap P red n) he' (cutMap P red n) (isIdempotentElem_E (P := P) (n := n) l)))

include IH in
/-- An element vanishes under the strand exactly when its coefficients vanish. -/
theorem underUnit_eq_zero_iff (S : Strand P n c)
    (x : Strip S.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf) :
    underUnit red S x = 0 ↔ S.theta red e' x.val = 0 := by
  constructor
  · intro h
    have h1 := congrArg (underCoeffs (red := red) S hf) h
    rw [map_zero] at h1
    refine Eq.trans (Finsupp.ext fun q => funext fun s => ?_) h1
    show _ = cutMap P red n e' * S.theta red e' x.val q s
    rw [Strand.theta_apply, ← map_mul, ← mul_assoc, he'.eq]
  intro h
  have hx1 : S.add 1 * x.val = x.val := by
    rw [← x.left_val, ← mul_assoc, S.add_one_mul_add]
  let g := S.free.coeff x.val
  have hg : ∀ m, e' * g m = g m := fun m => by
    have := S.coeff_add_mul e' x.val m
    rwa [x.left_val, hx1, eq_comm] at this
  have hg0 : ∀ m, cutMap P red n (g m) = 0 := fun m => by
    have := congrFun (DFunLike.congr_fun h m.2) m.1
    rwa [Strand.theta_apply, hx1, hg] at this
  let R : ∀ m : Slot n c × ℕ, Strip (NonUnitalRingHom.id (SizeAlgebra P n)) he'
      (NonUnitalRingHom.id _) (isIdempotentElem_E (m.1.1.1.eraseIdx m.1.2.1)) →ₗ[he'.Corner]
      Strip S.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf := fun m =>
    { toFun := fun z => Strip.mk (S.add z.val * (S.word m * f))
        (by rw [← mul_assoc, ← map_mul, show e' * z.val = z.val from z.left_val])
        (by rw [NonUnitalRingHom.id_apply, mul_assoc, mul_assoc, hf.eq])
      map_add' := fun z z' => Strip.ext (by simp [add_mul])
      map_smul' := fun b z => Strip.ext (by simp [mul_assoc]) }
  let z : ∀ m : Slot n c × ℕ, Strip (NonUnitalRingHom.id (SizeAlgebra P n)) he'
      (NonUnitalRingHom.id _) (isIdempotentElem_E (m.1.1.1.eraseIdx m.1.2.1)) := fun m =>
    Strip.mk (g m) (hg m) (S.free.coeff_fix x.val m)
  have hsum : x = ∑ m ∈ g.support, R m (z m) := Strip.ext (by
    rw [Strip.val_sum, ← x.val_right]
    conv_lhs => rw [← S.free.sum_coeff hx1 (mul_one x.val), Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _)
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : tmulHom he'.Corner (CutStrip red he') _ (cutUnit red he') (z m) = 0 :=
    (injective_iff_map_eq_zero _).1 (IH _).2.1 _ (Strip.ext (by
      rw [Strip.val_pullHom_tmul, show (z m).val = g m from rfl, hg0, mul_zero]
      rfl))
  have h1 := congrArg (map (LinearMap.id : CutStrip red he' →ₗ[he'.Cornerᵐᵒᵖ] _) (R m)) h0
  rwa [map_tmulHom, map_zero] at h1

include IH in
/-- Elements agree under the strand exactly when their coefficients agree. -/
theorem underUnit_eq_iff (S : Strand P n c)
    {x y : Strip S.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf} :
    underUnit red S x = underUnit red S y ↔ S.theta red e' x.val = S.theta red e' y.val := by
  have h : (x - y).val = x.val - y.val := map_sub Strip.valHom x y
  rw [← sub_eq_zero, ← map_sub, underUnit_eq_zero_iff IH, h, map_sub, sub_eq_zero]

/-- The properties of a passage from one way of adding a strand to another. -/
structure IsPassage (S₀ S₁ : Strand P n c) (F : SizeAlgebra P (n + 1)) (e' : SizeAlgebra P n)
    (red : Set I) : Prop where
  hadd : ∀ g y, S₁.theta red e' (S₁.add g * F * (S₀.add 1 * y)) =
    S₁.theta red e' (F * (S₀.add g * (S₀.add 1 * y)))
  hdot : ∀ y, S₁.theta red e' (F * (S₀.dot * (S₀.add 1 * y))) =
    S₁.theta red e' (S₁.dot * (F * (S₀.add 1 * y)))
  hker : ∀ z, S₁.add e' * z ∈ cutIdeal P red (n + 1) →
    ∃ x, pass red S₀ S₁ F e' x = S₁.theta red e' z
  hzero : ∀ y, S₁.add e' * (F * (S₀.add 1 * y)) ∈ cutIdeal P red (n + 1)
  hmem : ∀ r ∈ cutIdeal P red n, S₁.add (e' * r) ∈ cutIdeal P red (n + 1)

namespace IsPassage

variable {S₀ S₁ : Strand P n c} {F : SizeAlgebra P (n + 1)} (H : IsPassage S₀ S₁ F e' red)

omit IH in
/-- A diagram carried from one strand to the other. -/
def carry (F : SizeAlgebra P (n + 1)) (S₀ S₁ : Strand P n c) (he' : IsIdempotentElem e')
    (hf : IsIdempotentElem f) : Strip S₀.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf →+
      Strip S₁.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf :=
  AddMonoidHom.mk' (fun x => Strip.mk (S₁.add e' * (F * x.val))
      (by rw [← mul_assoc, ← map_mul, he'.eq]) (by rw [mul_assoc, mul_assoc, x.val_right]))
    fun x y => Strip.ext (by simp [mul_add])

omit IH in
theorem pass_val (he' : IsIdempotentElem e')
    (x : Strip S₀.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf) :
    S₁.theta red e' (carry F S₀ S₁ he' hf x).val = pass red S₀ S₁ F e' x.val := by
  rw [pass_apply, show S₀.add 1 * x.val = x.val by
    rw [← x.left_val, ← mul_assoc, S₀.add_one_mul_add]]
  exact S₁.theta_idem_mul he' _

include IH in
/-- The passage. -/
def hom : UnderStrand red S₀ he' hf →+ UnderStrand red S₁ he' hf :=
  (underUnit red S₀).liftOfSurjective (underUnit_surjective S₀)
    ⟨(underUnit red S₁).comp (carry F S₀ S₁ he' hf), fun x hx => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, underUnit_eq_zero_iff IH,
        pass_val, pass_eq_zero_of_theta H.hadd ((underUnit_eq_zero_iff IH S₀ x).1 hx)]⟩

include IH in
theorem hom_underUnit (x : Strip S₀.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf) :
    H.hom IH (underUnit red S₀ x) = underUnit red S₁ (carry F S₀ S₁ he' hf x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

include IH in
theorem hom_injective : Function.Injective (H.hom (hf := hf) IH) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨x, rfl⟩ := underUnit_surjective S₀ a
  rw [H.hom_underUnit IH, underUnit_eq_zero_iff IH, pass_val] at ha
  exact (underUnit_eq_zero_iff IH S₀ x).2
    (theta_eq_zero_of_pass he' H.hadd H.hdot H.hker ha)

include IH in
/-- Reading an element under the last strand in the cut quotient. -/
def quot : UnderStrand red S₁ he' hf →+
    Strip (cutMap P red (n + 1)) (he'.map S₁.add) (cutMap P red (n + 1)) hf :=
  (underUnit red S₁).liftOfSurjective (underUnit_surjective S₁)
    ⟨AddMonoidHom.mk' (fun x => Strip.mk (cutMap P red (n + 1) x.val)
        (by rw [← map_mul, x.left_val])
        (by rw [← map_mul]; exact congrArg _ x.val_right))
      fun x y => Strip.ext (by simp), fun x hx => by
      refine Strip.ext (cutMap_eq_zero.2 ?_)
      have hx0 := (underUnit_eq_zero_iff IH S₁ x).1 hx
      have hx1 : S₁.add 1 * x.val = x.val := by
        rw [← x.left_val, ← mul_assoc, S₁.add_one_mul_add]
      rw [← x.left_val, ← S₁.free.sum_coeff hx1 (mul_one x.val), Finsupp.mul_sum]
      refine Ideal.sum_mem _ fun m _ => ?_
      have hm := congrFun (DFunLike.congr_fun hx0 m.2) m.1
      rw [Strand.theta_apply, hx1] at hm
      show S₁.add e' * (S₁.add _ * S₁.word m) ∈ _
      rw [← mul_assoc, ← map_mul]
      refine Ideal.mul_mem_right _ _ ?_
      have h2 := H.hmem _ (cutMap_eq_zero.1 hm)
      rwa [← mul_assoc e' e', he'.eq] at h2⟩

include IH in
theorem quot_underUnit (x : Strip S₁.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf) :
    (H.quot IH (underUnit red S₁ x)).val = cutMap P red (n + 1) x.val :=
  congrArg Strip.val (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x)

include IH in
theorem quot_surjective : Function.Surjective (H.quot (hf := hf) IH) := fun y => by
  obtain ⟨r, hr⟩ := cutMap_surjective (red := red) y.val
  refine ⟨underUnit red S₁ (Strip.mk (S₁.add e' * r * f)
    (by rw [← mul_assoc, ← mul_assoc, ← map_mul, he'.eq])
    (show _ * f = _ by rw [mul_assoc, hf.eq])), Strip.ext ?_⟩
  rw [H.quot_underUnit IH, Strip.val_mk, map_mul, map_mul, hr, y.left_val, y.val_right]

include IH in
theorem exact_hom_quot (O : Set (List I)) (hf : IsIdempotentElem (cornerIdem P (n + 1) O)) :
    Function.Exact (H.hom (hf := hf) IH) (H.quot (hf := hf) IH) := fun a => by
  obtain ⟨x, rfl⟩ := underUnit_surjective S₁ a
  constructor
  · intro h
    have hx : x.val ∈ cutIdeal P red (n + 1) := by
      rw [← cutMap_eq_zero, ← H.quot_underUnit IH x, h]
      rfl
    obtain ⟨y, hy⟩ := H.hker x.val (by rwa [x.left_val])
    let x₀ : Strip S₀.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) hf :=
      Strip.mk (S₀.add e' * y * cornerIdem P (n + 1) O)
        (by rw [← mul_assoc, ← mul_assoc, ← map_mul, he'.eq])
        (show _ * cornerIdem P (n + 1) O = _ by rw [mul_assoc, hf.eq])
    refine ⟨underUnit red S₀ x₀, (H.hom_underUnit IH x₀).trans ((underUnit_eq_iff IH S₁).2 ?_)⟩
    have h1 : S₁.theta red e' (F * (S₀.add e' * y) - x.val) = 0 := by
      have h2 := H.hadd e' y
      rw [← mul_assoc (S₀.add e') (S₀.add 1), ← map_mul, mul_one, mul_assoc (S₁.add e'),
        S₁.theta_idem_mul he', ← pass_apply] at h2
      rw [map_sub, ← h2, hy, sub_self]
    have h3 := S₁.theta_mul_cornerIdem e' O h1
    rw [sub_mul, show x.val * cornerIdem P (n + 1) O = x.val from x.val_right, map_sub,
      sub_eq_zero, mul_assoc F] at h3
    exact (S₁.theta_idem_mul he' _).trans h3
  · rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := underUnit_surjective S₀ b
    rw [H.hom_underUnit IH] at hb
    rw [← hb]
    refine Strip.ext ?_
    rw [H.quot_underUnit IH]
    refine cutMap_eq_zero.2 ?_
    show S₁.add e' * (F * y.val) ∈ _
    have hy : S₀.add 1 * y.val = y.val := by
      rw [← y.left_val, ← mul_assoc, S₀.add_one_mul_add]
    rw [← hy]
    exact H.hzero y.val

variable {Oe Of : Set (List I)} {he : IsIdempotentElem (cornerIdem P (n + 1) Oe)}
  {hf : IsIdempotentElem (cornerIdem P (n + 1) Of)}

omit IH in
/-- The product with the diagrams from the middle idempotent. -/
def assocProduct (S : Strand P n c) (he' : IsIdempotentElem e') :
    BalancedTensorProduct he.Corner (UnderStrand red S he' he)
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hf) →+
      UnderStrand red S he' hf :=
  (map (LinearMap.id : CutStrip red he' →ₗ[he'.Cornerᵐᵒᵖ] _) Strip.mulLinearLeft).comp
    (tensorAssoc he'.Corner he.Corner (CutStrip red he') _ _).toAddMonoidHom

omit IH in
theorem assocProduct_bijective (S : Strand P n c)
    (h₁ : S.add e' * cornerIdem P (n + 1) Oe = S.add e')
    (h₂ : cornerIdem P (n + 1) Oe * S.add e' = S.add e') :
    Function.Bijective (assocProduct (red := red) (he := he) (hf := hf) S he') := by
  have h3 := map_id_equiv_bijective (M := CutStrip red he') (LinearEquiv.ofBijective
    (Strip.mulLinearLeft (i := S.add) (he := he') (hf := he) (hg := hf)
      (l := NonUnitalRingHom.id (SizeAlgebra P (n + 1))))
    (Strip.mulHom_bijective_of_le_left h₁ h₂))
  rw [assocProduct, AddMonoidHom.coe_comp]
  exact h3.comp (tensorAssoc he'.Corner he.Corner (CutStrip red he') _ _).bijective

omit IH in
theorem assocProduct_underUnit (S : Strand P n c)
    (x : Strip S.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he)
    (y : Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hf) :
    assocProduct (red := red) S he' (tmulHom he.Corner (UnderStrand red S he' he) _
      (underUnit red S x) y) =
      underUnit red S (Strip.mulHom (tmulHom he.Corner _ _ x y)) := rfl

include IH in
theorem isTorAcyclic_underStrand (S : Strand P n c)
    (h₁ : S.add e' * cornerIdem P (n + 1) Oe = S.add e')
    (h₂ : cornerIdem P (n + 1) Oe * S.add e' = S.add e') :
    IsTorAcyclic he.Corner (UnderStrand red S he' he)
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hf) := by
  have : Module.Projective he.Cornerᵐᵒᵖ
      (Strip S.add he' (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he) :=
    Strip.projective_of_le_left h₁ h₂
  exact IsTorAcyclic.tensor isTorAcyclic_of_projective_left
    (fun j => (S.freeIn Oe).torVanishes fun m => (IH _).1 j)
    fun j => TorVanishes.congr_right
      (LinearEquiv.ofBijective Strip.mulLinearLeft
        (Strip.mulHom_bijective_of_le_left h₁ h₂)).symm
      ((S.freeIn Of).torVanishes fun m => (IH _).1 j)

include IH in
/-- The passage commutes with the product from the middle idempotent. -/
theorem assocProduct_map (φ : UnderStrand red S₀ he' he →ₗ[he.Cornerᵐᵒᵖ] UnderStrand red S₁ he' he)
    (hφ : ∀ x, φ (underUnit red S₀ x) = underUnit red S₁ (carry F S₀ S₁ he' he x))
    (z : BalancedTensorProduct he.Corner (UnderStrand red S₀ he' he)
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hf)) :
    assocProduct S₁ he' (map φ LinearMap.id z) =
      H.hom (hf := hf) IH (assocProduct S₀ he' z) := by
  refine DFunLike.congr_fun (addHom_ext
    (φ := (assocProduct (red := red) S₁ he').comp (map φ
      (LinearMap.id : Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he
        (NonUnitalRingHom.id _) hf →ₗ[he.Corner] _)))
    (ψ := (H.hom (hf := hf) IH).comp (assocProduct (red := red) S₀ he')) fun a y => ?_) z
  obtain ⟨x, rfl⟩ := underUnit_surjective S₀ a
  refine (congrArg (assocProduct S₁ he') (map_tmulHom φ LinearMap.id _ y)).trans ?_
  refine (congrArg (fun a => assocProduct S₁ he' (tmulHom he.Corner _ _ a y)) (hφ x)).trans ?_
  refine (assocProduct_underUnit S₁ (carry F S₀ S₁ he' he x) y).trans ?_
  refine Eq.trans ?_ (congrArg (H.hom (hf := hf) IH) (assocProduct_underUnit S₀ x y)).symm
  refine Eq.trans ?_ (H.hom_underUnit IH _).symm
  exact congrArg _ (Strip.ext (by simp [carry, mul_assoc]))

include IH in
/-- Reading in the cut quotient commutes with the product from the middle idempotent. -/
theorem pullHom_map (φ : UnderStrand red S₁ he' he →ₗ[he.Cornerᵐᵒᵖ]
      Strip (cutMap P red (n + 1)) (he'.map S₁.add) (cutMap P red (n + 1)) he)
    (hφ : ∀ x, (φ (underUnit red S₁ x)).val = cutMap P red (n + 1) x.val)
    (z : BalancedTensorProduct he.Corner (UnderStrand red S₁ he' he)
      (Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hf)) :
    Strip.pullHom (map φ LinearMap.id z) =
      H.quot (hf := hf) IH (assocProduct S₁ he' z) := by
  induction z using tmul_induction with
  | zero => simp
  | tmul a y =>
    obtain ⟨x, rfl⟩ := underUnit_surjective S₁ a
    refine Strip.ext ?_
    rw [map_tmulHom, LinearMap.id_apply]
    refine (Strip.val_pullHom_tmul (φ (underUnit red S₁ x)) y).trans ?_
    refine Eq.trans ?_ (congrArg Strip.val
      (congrArg (H.quot (hf := hf) IH) (assocProduct_underUnit S₁ x y))).symm
    refine Eq.trans ?_ (H.quot_underUnit IH _).symm
    exact (congrArg (· * cutMap P red (n + 1) y.val) (hφ x)).trans (map_mul _ _ _).symm
  | add a b ha hb => simp only [map_add, ha, hb]

include H IH in
/-- **The part of the cut strip under a last strand.** -/
theorem piece (hS₀ : S₀.add e' * cornerIdem P (n + 1) Oe = S₀.add e')
    (hS₀' : cornerIdem P (n + 1) Oe * S₀.add e' = S₀.add e')
    (hS₁ : S₁.add e' * cornerIdem P (n + 1) Oe = S₁.add e')
    (hS₁' : cornerIdem P (n + 1) Oe * S₁.add e' = S₁.add e') :
    IsTorAcyclic he.Corner
        (Strip (cutMap P red (n + 1)) (he'.map S₁.add) (cutMap P red (n + 1)) he)
        (Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hf) ∧
      Function.Bijective (Strip.pullHom : BalancedTensorProduct he.Corner
        (Strip (cutMap P red (n + 1)) (he'.map S₁.add) (cutMap P red (n + 1)) he)
        (Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hf) →+
          Strip (cutMap P red (n + 1)) (he'.map S₁.add) (cutMap P red (n + 1)) hf) := by
  let Ψ : UnderStrand red S₀ he' he →ₗ[he.Cornerᵐᵒᵖ] UnderStrand red S₁ he' he :=
    { toFun := H.hom IH
      map_add' := map_add _
      map_smul' := fun b a => by
        obtain ⟨x, rfl⟩ := underUnit_surjective S₀ a
        rw [RingHom.id_apply, H.hom_underUnit IH,
          show b • underUnit red S₀ x = underUnit red S₀ (b • x) from rfl, H.hom_underUnit IH,
          show b • underUnit red S₁ (carry F S₀ S₁ he' he x) =
            underUnit red S₁ (b • carry F S₀ S₁ he' he x) from rfl]
        exact congrArg _ (Strip.ext (by simp [carry, mul_assoc])) }
  let Ω : UnderStrand red S₁ he' he →ₗ[he.Cornerᵐᵒᵖ]
      Strip (cutMap P red (n + 1)) (he'.map S₁.add) (cutMap P red (n + 1)) he :=
    { toFun := H.quot IH
      map_add' := map_add _
      map_smul' := fun b a => by
        obtain ⟨x, rfl⟩ := underUnit_surjective S₁ a
        refine Strip.ext ?_
        rw [RingHom.id_apply, Strip.val_op_smul, H.quot_underUnit IH,
          show b • underUnit red S₁ x = underUnit red S₁ (b • x) from rfl, H.quot_underUnit IH,
          Strip.val_op_smul, map_mul]
        rfl }
  let N := Strip (NonUnitalRingHom.id (SizeAlgebra P (n + 1))) he (NonUnitalRingHom.id _) hf
  have hexact : Function.Exact Ψ Ω := H.exact_hom_quot IH Oe he
  have hΨ : Function.Injective Ψ := H.hom_injective IH
  have hΩ : Function.Surjective Ω := H.quot_surjective IH
  have sqΨ := fun z => H.assocProduct_map (hf := hf) IH Ψ (fun x => H.hom_underUnit IH x) z
  have sqΩ := fun z => H.pullHom_map (hf := hf) IH Ω (fun x => H.quot_underUnit IH x) z
  have hb₀ := assocProduct_bijective (red := red) (he := he) (hf := hf) (he' := he') S₀ hS₀ hS₀'
  have hb₁ := assocProduct_bijective (red := red) (he := he) (hf := hf) (he' := he') S₁ hS₁ hS₁'
  refine ⟨IsTorAcyclic.of_injective hΨ hexact hΩ (fun a b hab => hb₀.1 (H.hom_injective IH ?_))
    (isTorAcyclic_underStrand IH S₀ hS₀ hS₀') (isTorAcyclic_underStrand IH S₁ hS₁ hS₁'), ?_⟩
  · rw [← sqΨ, ← sqΨ, hab]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨w, rfl⟩ := map_surjective hΩ (g := (LinearMap.id : N →ₗ[he.Corner] N))
      Function.surjective_id z
    rw [sqΩ] at hz
    obtain ⟨v, hv⟩ := (H.exact_hom_quot IH Of hf _).1 hz
    obtain ⟨v, rfl⟩ := hb₀.2 v
    rw [← sqΨ] at hv
    rw [← hb₁.1 hv]
    exact (exact_map_left hexact hΩ).apply_apply_eq_zero v
  · obtain ⟨a, ha⟩ := H.quot_surjective (hf := hf) IH y
    obtain ⟨w, rfl⟩ := hb₁.2 a
    exact ⟨map Ω LinearMap.id w, by rw [sqΩ, ha]⟩

end IsPassage

end FloerLinks.Webster.RedCut

end
