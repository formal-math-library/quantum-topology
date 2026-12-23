/-
The bimodules of crossed red strands turned upside down.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockReflection
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBijective
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeReflection
import Canon.Lemmas.FloerLinks.Webster.Moves.FlippedStrip
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# Crossed red strands turned upside down

The bimodule of crossed red strands is a strip of the block, and the reflection of the block
exchanges the two strips between two orders. So `B_σ` of the labels `lam` is the reflection of
`B_σ⁻¹` of the labels `lam ∘ σ⁻¹`, a diagram going to itself upside down, of the same degree.

## Main definitions

* `FloerLinks.Webster.RedStrip.braidingReflection`: the bijection.

## Main statements

* `FloerLinks.Webster.isReflection_braiding`: it is a reflection of graded bimodules.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster

universe u v

open CategoryTheory RightGradedModuleCat RightGradedModuleCat.GradedBimodule

section Graded

universe w

variable {k : Type w} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {G : GradedBimodule 𝒜 ℬ ℤ}
  {G' : GradedBimodule ℬ 𝒜 ℤ}

/-- A bijection that takes each degree into itself takes it onto itself. -/
theorem mem_deg_iff_of_forall_mem (e : G.carrier ≃+ G'.carrier)
    (h : ∀ z x, x ∈ G.deg z → e x ∈ G'.deg z) (z : ℤ) (x : G.carrier) :
    x ∈ G.deg z ↔ e x ∈ G'.deg z := by
  refine ⟨h z x, fun hx => ?_⟩
  obtain ⟨s, hs⟩ := G.toRight.exists_sum_proj x
  have hmem := fun w => G.toRight.proj_mem w x
  have e1 := congrArg (fun m : G.carrier => G'.toRight.proj z (e m))
    (hs (insert z s) (Finset.subset_insert z s))
  simp only [map_sum] at e1
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_insert_self z s) (fun w _ hw =>
      G'.toRight.proj_of_mem_ne (h w _ (hmem w)) hw),
    G'.toRight.proj_of_mem (h z _ (hmem z)), G'.toRight.proj_of_mem hx] at e1
  exact e.injective e1 ▸ hmem z

end Graded

open KLR KLR.StendhalTriple MulOpposite
open KLR.WStendhalDiagram (IsStack IsReducedFor redPerm stackDegree toSpan)
open scoped Classical

namespace RedStrip

open RedKLR

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {l : ℕ} {lam' lam'' : Fin l → I → ℕ} {ν : Multiset I}

/-! ### Degrees -/

section Degree

variable (C : QuantumGroup.CartanDatum I) {A : Type*} [AddCommGroupWithOne A]
  (pair : Fin l → Fin l → A) (hsymm : ∀ a b, pair a b = pair b a) (c : Equiv.Perm (Fin l))
  (hlam : ∀ m, lam'' m = lam' (c m))

include hsymm hlam in
/-- A piece turned upside down has its degree. -/
theorem degree_flipPiece {π η : Equiv.Perm (Fin l)} (p : WStendhalDiagram.Piece lam' ν)
    (h : c * η = π * p.redPerm) :
    (flipPiece lam'' p).degree C (fun a b => pair (c a) (c b)) η = p.degree C pair π := by
  have hc : ∀ m, c (η m) = π (p.redPerm m) := fun m => DFunLike.congr_fun h m
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩
  · rfl
  · show ((-C.pairing (((s.swap a).relabel lam'').seq (KLRAlgebra.lo a))
        (((s.swap a).relabel lam'').seq (KLRAlgebra.hi a)) : ℤ) : A) =
      ((-C.pairing (s.seq (KLRAlgebra.lo a)) (s.seq (KLRAlgebra.hi a)) : ℤ) : A)
    rw [show ((s.swap a).relabel lam'').seq (KLRAlgebra.lo a) = s.seq (KLRAlgebra.hi a) from
        KLRAlgebra.Seq.swap_apply_lo a s.seq,
      show ((s.swap a).relabel lam'').seq (KLRAlgebra.hi a) = s.seq (KLRAlgebra.lo a) from
        KLRAlgebra.Seq.swap_apply_hi a s.seq]
    exact congrArg (fun x : ℤ => ((-x : ℤ) : A)) (C.symm _ _)
  iterate 2
    show ((WStendhalDiagram.redBlackDegree C η m (s.relabel lam'') : ℤ) : A) =
      ((WStendhalDiagram.redBlackDegree C π m s : ℤ) : A)
    simp only [WStendhalDiagram.redBlackDegree, hlam, hc]
    rfl
  · show -pair (c (η (KLRAlgebra.lo m))) (c (η (KLRAlgebra.hi m))) =
      -pair (π (KLRAlgebra.lo m)) (π (KLRAlgebra.hi m))
    rw [hc, hc]
    simp only [WStendhalDiagram.Piece.redPerm, Sum.elim_inr, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    rw [hsymm]

include hsymm hlam in
/-- **A stack turned upside down has its degree.** -/
theorem stackDegree_flipStack {π η : Equiv.Perm (Fin l)}
    (L : List (WStendhalDiagram.Piece lam' ν)) (h : c * η = π * redPerm L) :
    stackDegree C (fun a b => pair (c a) (c b)) η (flipStack lam'' L) =
      stackDegree C pair π L := by
  induction L generalizing π with
  | nil => rfl
  | cons p L ih =>
    have hp : redPerm (p :: L) = p.redPerm * redPerm L := by simp [redPerm]
    rw [hp, ← mul_assoc] at h
    rw [flipStack_cons, WStendhalDiagram.stackDegree_append, redPerm_flipStack, ih h, stackDegree,
      stackDegree, stackDegree, add_zero, add_comm,
      degree_flipPiece C pair hsymm c hlam p (by rw [← mul_assoc, h, mul_assoc, mul_inv_cancel,
        mul_one])]

end Degree

/-! ### The bijection -/

/-- The labels are their own composite with the inverse of the identity. -/
theorem self_eq_comp_one (lam : Fin l → I → ℕ) : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹ := rfl

variable {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) (lam : Fin l → I → ℕ)
  {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

/-- The value of the class of a stack. -/
theorem braidingValue_of_isStack {π σ : Equiv.Perm (Fin l)} (h : lam' = lam ∘ ⇑π⁻¹)
    {L : List (WStendhalDiagram.Piece lam' ν)} {a b : StendhalTriple lam' ν} (hL : IsStack L a b)
    (hr : IsReducedFor σ L) :
    braidingValue hQ lam hν π σ h
        (braidingClass Q lam' σ ν (toSpan σ (Finsupp.single (a, L, b) 1))) =
      blockMap hQ.toOther lam μ (stackVal hν hQ.toOther lam π L b) := by
  rw [braidingValue_class, quotientVal_mk, spanVal_toSpan_single, if_pos hr, rawVal_single,
    if_pos hL]

/-- Values in the corner for equal labels. -/
theorem algebraValue_cast {π : Equiv.Perm (Fin l)} (e : lam'' = lam') (h : lam' = lam ∘ ⇑π⁻¹)
    (a : TensorProductAlgebra Q lam' ν) :
    algebraValue hQ lam hν π (e.trans h) (e.symm ▸ a) = algebraValue hQ lam hν π h a := by
  subst e
  rfl

variable [Fintype I] (σ : Equiv.Perm (Fin l))

/-- `B_σ` upside down. -/
def braidingReflection :
    BraidingBimodule Q lam σ ν ≃+ BraidingBimodule Q (lam ∘ ⇑σ⁻¹) σ⁻¹ ν :=
  ((AddEquiv.ofBijective (braidingStrip hQ lam hν 1 σ (self_eq_comp_one lam) (mul_one σ).symm)
      (braidingStrip_bijective hQ lam hν 1 σ (self_eq_comp_one lam) (mul_one σ).symm)).trans
    (stripFlip (blockReflection hQ.toOther lam μ) (blockReflection_blockUnit σ)
      (blockReflection_blockUnit 1))).trans
    (AddEquiv.ofBijective (braidingStrip hQ lam hν σ σ⁻¹ rfl (inv_mul_cancel σ).symm)
      (braidingStrip_bijective hQ lam hν σ σ⁻¹ rfl (inv_mul_cancel σ).symm)).symm

/-- Its value in the block. -/
theorem braidingValue_braidingReflection (x : BraidingBimodule Q lam σ ν) :
    braidingValue hQ lam hν σ σ⁻¹ rfl (braidingReflection hQ lam hν σ x) =
      unop (blockReflection hQ.toOther lam μ
        (braidingValue hQ lam hν 1 σ (self_eq_comp_one lam) x)) := by
  rw [← val_braidingStrip hQ lam hν σ σ⁻¹ rfl (inv_mul_cancel σ).symm]
  exact congrArg Strip.val ((AddEquiv.ofBijective _
    (braidingStrip_bijective hQ lam hν σ σ⁻¹ rfl (inv_mul_cancel σ).symm)).apply_symm_apply _)

/-- The values determine an element upside down. -/
theorem braidingReflection_eq {x : BraidingBimodule Q lam σ ν}
    {y : BraidingBimodule Q (lam ∘ ⇑σ⁻¹) σ⁻¹ ν}
    (h : unop (blockReflection hQ.toOther lam μ
        (braidingValue hQ lam hν 1 σ (self_eq_comp_one lam) x)) =
      braidingValue hQ lam hν σ σ⁻¹ rfl y) :
    braidingReflection hQ lam hν σ x = y :=
  (braidingStrip_bijective hQ lam hν σ σ⁻¹ rfl (inv_mul_cancel σ).symm).1
    (Strip.ext (by rw [val_braidingStrip, val_braidingStrip, braidingValue_braidingReflection, h]))

/-- The algebra at the top goes to that at the bottom. -/
theorem braidingReflection_smul (e : (lam ∘ ⇑σ⁻¹) ∘ ⇑(σ⁻¹)⁻¹ = lam)
    (a : TensorProductAlgebra Q lam ν) (x : BraidingBimodule Q lam σ ν) :
    braidingReflection hQ lam hν σ (a • x) =
      op (e.symm ▸ TensorProductAlgebra.flip Q lam a) • braidingReflection hQ lam hν σ x := by
  refine braidingReflection_eq hQ lam hν σ ?_
  have hh := self_eq_comp_one lam
  rw [braidingValue_op_smul hQ lam hν σ σ⁻¹ rfl (inv_mul_cancel σ).symm (e.trans hh),
    algebraValue_cast hQ lam hν e hh, braidingValue_braidingReflection, braidingValue_smul,
    map_mul, unop_mul, blockReflection_algebraValue, unop_op]

/-- The algebra at the bottom goes to that at the top. -/
theorem braidingReflection_op_smul (b : TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)
    (x : BraidingBimodule Q lam σ ν) :
    braidingReflection hQ lam hν σ (op b • x) =
      TensorProductAlgebra.flip Q _ b • braidingReflection hQ lam hν σ x := by
  refine braidingReflection_eq hQ lam hν σ ?_
  rw [braidingValue_smul, braidingValue_braidingReflection,
    braidingValue_op_smul hQ lam hν 1 σ (self_eq_comp_one lam) (mul_one σ).symm rfl, map_mul,
    unop_mul,
    blockReflection_algebraValue, unop_op]

/-- A diagram goes to itself upside down. -/
theorem braidingReflection_diagram {L : List (WStendhalDiagram.Piece lam ν)}
    {a b : StendhalTriple lam ν} (hL : IsStack L a b) (hr : IsReducedFor σ L) :
    braidingReflection hQ lam hν σ
        (braidingClass Q lam σ ν (toSpan σ (Finsupp.single (a, L, b) 1))) =
      braidingClass Q (lam ∘ ⇑σ⁻¹) σ⁻¹ ν (toSpan σ⁻¹ (Finsupp.single
        (b.relabel _, flipStack (lam ∘ ⇑σ⁻¹) L, a.relabel _) 1)) := by
  refine braidingReflection_eq hQ lam hν σ ?_
  rw [braidingValue_of_isStack hQ lam hν _ hL hr,
    blockReflection_stackVal hν (lam'' := lam ∘ ⇑σ⁻¹) 1 hL, unop_op,
    braidingValue_of_isStack hQ lam hν _ (isStack_flipStack hL) (isReducedFor_flipStack hr), hr.1,
    inv_inv, mul_one]

/-- Diagrams keep their degrees. -/
theorem braidingReflection_mem {A : Type*} [AddCommGroupWithOne A]
    (C' : QuantumGroup.CartanDatum I) (pair : Fin l → Fin l → A)
    (hsymm : ∀ a b, pair a b = pair b a) {z : A} {x : BraidingBimodule Q lam σ ν}
    (hx : x ∈ BraidingBimodule.degreePiece Q lam σ ν
      (fun y => WStendhalDiagram.pairDegree C' pair y.2.2) z) :
    braidingReflection hQ lam hν σ x ∈ BraidingBimodule.degreePiece Q (lam ∘ ⇑σ⁻¹) σ⁻¹ ν
      (fun y => WStendhalDiagram.pairDegree C' (fun a b => pair (σ⁻¹ a) (σ⁻¹ b)) y.2.2) z := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [← op_algebraMap_smul_braiding, braidingReflection_op_smul,
      show TensorProductAlgebra.flip Q _ (algebraMap k _ r) = algebraMap k _ r by
        rw [TensorProductAlgebra.flip_apply, AlgHom.commutes]; rfl,
      algebraMap_smul_braiding]
    exact Submodule.smul_mem _ r hx
  | mem x h =>
    obtain ⟨⟨s, t, d⟩, hd, rfl⟩ := h
    induction d using Quot.ind with
    | mk L =>
      have e : BraidingBimodule.mk Q lam σ ν (LocalWQuotient.mk
          (WStendhalModule.of ⟨s, t, Quot.mk _ L⟩)) =
          braidingClass Q lam σ ν (toSpan σ (Finsupp.single (s.relabel lam, L.1, t) 1)) :=
        congrArg (braidingClass Q lam σ ν)
          ((WStendhalDiagram.toSpan_of L.2.1 L.2.2).trans rfl).symm
      have hf := isStack_flipStack (lam'' := lam ∘ ⇑σ⁻¹) L.2.1
      beta_reduce
      erw [e]
      rw [braidingReflection_diagram hQ lam hν σ L.2.1 L.2.2,
        WStendhalDiagram.toSpan_of hf (isReducedFor_flipStack L.2.2)]
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      refine (stackDegree_flipStack C' pair hsymm σ⁻¹ (fun _ => rfl) (π := 1) L.1 ?_).trans hd
      rw [L.2.2.1, mul_one, one_mul]

end RedStrip

open FoamCat.Webster KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {l : ℕ}

omit [Fintype I] [DecidableEq I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- A reflection with one side read for equal labels. -/
theorem isReflection_castBimodule_right {l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {ls₁ : Fin l → I → ℕ} {ν ν' : Multiset I}
    {G : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {G' : GradedBimodule (grading C Q D ls' ν') (grading C Q D ls₁ ν) ℤ} (e : ls₁ = ls)
    (θ : G.carrier ≃+ G'.carrier)
    (hl : ∀ (a : TensorProductAlgebra Q ls ν) x,
      θ (a • x) = op (e.symm ▸ TensorProductAlgebra.flip Q ls a) • θ x)
    (hr : ∀ (b : TensorProductAlgebra Q ls' ν') x,
      θ (op b • x) = TensorProductAlgebra.flip Q ls' b • θ x)
    (hd : ∀ z x, x ∈ G.deg z → θ x ∈ G'.deg z) :
    IsReflection (TensorProductAlgebra.flip Q ls) (TensorProductAlgebra.flip Q ls') G
      (castBimodule rfl rfl e rfl G') := by
  subst e
  exact ⟨θ, hl, hr, fun z x => mem_deg_iff_of_forall_mem θ hd z x⟩

/-- **`B_σ` of `lam` is the reflection of `B_σ⁻¹` of `lam ∘ σ⁻¹`.** -/
theorem isReflection_braiding (lam : Fin l → I → ℕ) {σ ρ : Equiv.Perm (Fin l)} (hρ : ρ = σ⁻¹)
    (e : (lam ∘ ⇑σ⁻¹) ∘ ⇑ρ⁻¹ = lam) (ν : Multiset I) :
    IsReflection (TensorProductAlgebra.flip Q lam) (TensorProductAlgebra.flip Q (lam ∘ ⇑σ⁻¹))
      (braidingGradedBimodule C D Q lam σ ν)
      (castBimodule rfl rfl e rfl (braidingGradedBimodule C D Q (lam ∘ ⇑σ⁻¹) ρ ν)) := by
  subst hρ
  have hQ : IsParameterPolynomials C Q := Fact.out
  have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
  refine isReflection_castBimodule_right e
    (RedStrip.braidingReflection hQ lam hν σ) (RedStrip.braidingReflection_smul hQ lam hν σ e)
    (RedStrip.braidingReflection_op_smul hQ lam hν σ) fun z x hx => ?_
  exact RedStrip.braidingReflection_mem hQ lam hν σ (scaledDatum C D) (redPair C D lam)
    (fun a b => by rw [redPair, redPair, C.scaledWeightForm_comm]) hx

end FloerLinks.Webster

end
