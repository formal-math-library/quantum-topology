import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.InducedKoszul
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Untwisting an induced module

Let `N` be an `R`-module with a flat connection `∇` along a differential frame and `N₀ → N` a map
of `R`-modules such that the monomials in the `-∇ i` applied to `N₀` present `N` as a sum of
copies of `N₀`, as for the functions on the universal vector extension of the dual abelian variety.
Then, forgetting the action of the operators, the induced module `D ⊗[R] Q` tensored with `N₀` is
`Q ⊗[R] N`, through the cokernel of the tensor connection on `(D ⊗[R] Q) ⊗[R] N`.

## Main results

* `DifferentialFrame.bijective_untwist`: the untwisting isomorphism.
* `DifferentialFrame.bijective_rightMonomials_of_coordinates`: its hypothesis for twisted
  variables.
* `DifferentialFrame.exists_untwist_eq_twistBase_add_sum`,
  `DifferentialFrame.eq_zero_of_untwist_eq_sum`: it maps onto the cokernel, without kernel.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u v

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {N : Type u} [AddCommGroup N] [Module R N] {nabla : Fin n → N →+ N}
  (hleib : ∀ i (r : R) (s : N), nabla i (r • s) = Φ.der i r • s + r • nabla i s)
  (hcomm : ∀ i j (s : N), nabla i (nabla j s) = nabla j (nabla i s))

/-- The right action of the operators on `N`: functions by scalars and `∂ i` by `-∇ i`. -/
def rightActHom : D →+* (AddMonoid.End N)ᵐᵒᵖ :=
  Φ.lift ((Module.toAddMonoidEnd R N).toOpposite fun x y =>
      (Commute.all x y).map (Module.toAddMonoidEnd R N))
    (fun i => (MulOpposite.op (-nabla i) : (AddMonoid.End N)ᵐᵒᵖ))
    (fun i j => MulOpposite.unop_injective <| AddMonoidHom.ext fun s => by
      change -nabla j (-nabla i s) = -nabla i (-nabla j s)
      rw [map_neg, map_neg, neg_neg, neg_neg, hcomm])
    (fun i f => MulOpposite.unop_injective <| AddMonoidHom.ext fun s => by
      change f • -nabla i s = -nabla i (f • s) + Φ.der i f • s
      rw [hleib, smul_neg]
      abel)

/-- The right action of one operator on an element. -/
def rightAct (P : D) : N →+ N :=
  (Φ.rightActHom hleib hcomm P).unop

/-- The right action of a product. -/
theorem rightAct_mul (P P' : D) (s : N) :
    Φ.rightAct hleib hcomm (P * P') s =
      Φ.rightAct hleib hcomm P' (Φ.rightAct hleib hcomm P s) :=
  DFunLike.congr_fun (congrArg MulOpposite.unop (map_mul (Φ.rightActHom hleib hcomm) P P')) s

/-- Functions act by scalars. -/
theorem rightAct_coeff (r : R) (s : N) : Φ.rightAct hleib hcomm (Φ.coeff r) s = r • s := by
  rw [rightAct, rightActHom]
  erw [lift_coeff]
  rfl

/-- The operators of the frame act by `-∇ i`. -/
theorem rightAct_op (i : Fin n) (s : N) : Φ.rightAct hleib hcomm (Φ.op i) s = -nabla i s := by
  rw [rightAct, rightActHom]
  erw [lift_op]
  rfl

/-- The right action is additive in the operator. -/
theorem rightAct_add (P P' : D) (s : N) :
    Φ.rightAct hleib hcomm (P + P') s =
      Φ.rightAct hleib hcomm P s + Φ.rightAct hleib hcomm P' s :=
  DFunLike.congr_fun (congrArg MulOpposite.unop (map_add (Φ.rightActHom hleib hcomm) P P')) s

variable (Q : Type u) [AddCommGroup Q] [Module R Q]

/-- On maps out of `N` the constant coefficient sees an operator through the right action. -/
theorem homAct_apply_zero (P : D) (h : N →+ TwistPoly R n Q N) (s : N) :
    Φ.homAct hleib hcomm Q P h s 0 = h (Φ.rightAct hleib hcomm P s) 0 := by
  let S : Subsemiring D :=
    { carrier := {P | ∀ h s, Φ.homAct hleib hcomm Q P h s 0 =
        h (Φ.rightAct hleib hcomm P s) 0}
      mul_mem' := fun {P P'} hP hP' h s => by
        rw [map_mul, rightAct_mul]
        exact (hP _ s).trans (hP' _ _)
      one_mem' := fun h s => by
        rw [map_one, ← map_one Φ.coeff, rightAct_coeff, one_smul]
        rfl
      add_mem' := fun {P P'} hP hP' h s => by
        rw [map_add, rightAct_add, map_add, Finsupp.add_apply]
        exact congrArg₂ (· + ·) (hP h s) (hP' h s)
      zero_mem' := fun h s => by
        rw [← map_zero Φ.coeff, rightAct_coeff, zero_smul, homAct, lift_coeff]
        simp only [map_zero]
        rfl }
  have hc : ∀ r, Φ.coeff r ∈ S := fun r h s => by
    rw [rightAct_coeff, homAct, lift_coeff]
    rfl
  have hop : ∀ i, Φ.op i ∈ S := fun i h s => by
    rw [rightAct_op, homAct, lift_op, map_neg, Finsupp.neg_apply]
    change (polyShift Q _ (h s) - h (nabla i s) : TwistPoly R n Q N) 0 = _
    rw [Finsupp.sub_apply]
    refine (congrArg (· - _) (Finsupp.mapDomain_of_notMem_range _ _ ?_)).trans (zero_sub _)
    rintro ⟨β, hβ⟩
    simpa using DFunLike.congr_fun hβ i
  suffices P ∈ S from this h s
  induction P using Φ.operator_induction with
  | add P P' hP hP' => exact S.add_mem hP hP'
  | mono c α =>
    refine S.mul_mem (hc c) ?_
    induction hd : α.degree generalizing α with
    | zero =>
      rw [(Finsupp.degree_eq_zero_iff α).1 hd, opMonomial_zero]
      exact S.one_mem
    | succ d ih =>
      obtain ⟨β, i, rfl⟩ := exists_eq_add_single (α := α) (by rintro rfl; simp at hd)
      rw [map_add, Finsupp.degree_single] at hd
      rw [opMonomial_add, opMonomial_single]
      exact S.mul_mem (ih β (by omega)) (hop i)

variable {N₀ : Type v} [AddCommGroup N₀] [Module R N₀] (ι : N₀ →ₗ[R] N)

/-- An element of the induced module tensored with `N₀`, seen in the cokernel `Q ⊗[R] N` of the
tensor connection. -/
def untwistMap : Φ.InducedLeft Q ⊗[R] N₀ →+ Q ⊗[R] N :=
  (Finsupp.applyAddHom 0).comp
    ((Φ.twistCoord hleib hcomm Q).comp
      (LinearMap.lTensor (Φ.InducedLeft Q) ι).toAddMonoidHom)

/-- Untwisting a pure tensor. -/
theorem untwistMap_tmul (P : D) (q : Q) (s : N₀) :
    Φ.untwistMap hleib hcomm Q ι ((P • Φ.inducedGen q) ⊗ₜ[R] s) =
      q ⊗ₜ[R] Φ.rightAct hleib hcomm P (ι s) := by
  change Φ.inducedHom hleib hcomm Q (P • Φ.inducedGen q) (ι s) 0 = _
  rw [inducedHom_smul, homAct_apply_zero, inducedHom_gen, Finsupp.single_eq_same]

/-- The map presenting `N` on the monomials in the `-∇ i` applied to `N₀`. -/
def rightMonomials : ((Fin n →₀ ℕ) →₀ N₀) →+ N :=
  Finsupp.liftAddHom fun α =>
    (Φ.rightAct hleib hcomm (Φ.opMonomial α)).comp ι.toAddMonoidHom

variable (hι : Function.Bijective (Φ.rightMonomials hleib hcomm ι))

include hι in
/-- **Untwisting**: the induced module tensored with `N₀` is `Q ⊗ N`. -/
theorem bijective_untwist : Function.Bijective (Φ.untwistMap hleib hcomm Q ι) := by
  let g := AddEquiv.ofBijective _ hι
  let L : Q →+ (((Fin n →₀ ℕ) →₀ N₀) →+ Φ.InducedLeft Q ⊗[R] N₀) :=
    AddMonoidHom.mk'
      (fun q => Finsupp.liftAddHom fun α =>
        (TensorProduct.mk R (Φ.InducedLeft Q) N₀
          (Φ.opMonomial α • Φ.inducedGen q)).toAddMonoidHom)
      fun q q' => Finsupp.addHom_ext fun α s => by
        simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.add_apply]
        change (_ : Φ.InducedLeft Q) ⊗ₜ[R] s = _ ⊗ₜ[R] s + _ ⊗ₜ[R] s
        rw [map_add, smul_add, add_tmul]
  have hsingle : ∀ q α s, L q (Finsupp.single α s) =
      (Φ.opMonomial α • Φ.inducedGen q) ⊗ₜ[R] s := fun q α s =>
    Finsupp.liftAddHom_apply_single _ _ _
  have hg : ∀ α s, g (Finsupp.single α s) =
      Φ.rightAct hleib hcomm (Φ.opMonomial α) (ι s) := fun α s =>
    Finsupp.liftAddHom_apply_single _ _ _
  have key : ∀ P q s, L q (g.symm (Φ.rightAct hleib hcomm P (ι s))) =
      (P • Φ.inducedGen q) ⊗ₜ[R] s := fun P q s => by
    induction P using Φ.operator_induction with
    | add P P' hP hP' => rw [rightAct_add, map_add, map_add, hP, hP', add_smul, add_tmul]
    | mono c α =>
      rw [rightAct_mul, rightAct_coeff, ← map_smul, ← hg, g.symm_apply_apply, hsingle,
        mul_smul, inducedLeft_smul]
      exact (smul_tmul c _ s).symm
  have hbal : ∀ (r : R) q (t : N), L (r • q) (g.symm t) = L q (g.symm (r • t)) := fun r q t => by
    obtain ⟨x, rfl⟩ := g.surjective t
    rw [g.symm_apply_apply]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | single α s =>
      rw [hsingle, inducedGen_smul, ← inducedLeft_smul, ← mul_smul, hg,
        ← rightAct_coeff Φ hleib hcomm r, ← rightAct_mul, key]
  let inv : Q ⊗[R] N →+ Φ.InducedLeft Q ⊗[R] N₀ :=
    liftAddHom
      (AddMonoidHom.mk' (fun q => (L q).comp g.symm.toAddMonoidHom) fun q q' => by
        rw [map_add, AddMonoidHom.add_comp])
      fun r q t => hbal r q t
  refine ⟨Function.LeftInverse.injective (g := inv) fun x => ?_,
    Function.RightInverse.surjective (g := inv) fun y => ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e s =>
      induction e using TensorProduct.induction_on with
      | zero =>
        change inv (Φ.untwistMap hleib hcomm Q ι ((0 : Φ.InducedLeft Q) ⊗ₜ[R] s)) =
          (0 : Φ.InducedLeft Q) ⊗ₜ[R] s
        simp
      | add a b ha hb =>
        let a' : Φ.InducedLeft Q := a
        let b' : Φ.InducedLeft Q := b
        change inv (Φ.untwistMap hleib hcomm Q ι ((a' + b') ⊗ₜ[R] s)) = (a' + b') ⊗ₜ[R] s
        rw [add_tmul, map_add, map_add]
        exact congrArg₂ (· + ·) ha hb
      | tmul T q =>
        have e : (T ⊗ₜ[R] q : Φ.InducedLeft Q) = Φ.toRight.symm T • Φ.inducedGen q := by
          change T ⊗ₜ[R] q = (Φ.toRight.symm T • Φ.toRight 1) ⊗ₜ[R] q
          exact congrArg (· ⊗ₜ[R] q) (mul_one (Φ.toRight.symm T)).symm
        rw [e, untwistMap_tmul]
        exact key _ q s
  · induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul q t =>
      obtain ⟨x, rfl⟩ := g.surjective t
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
      | single α s =>
        change Φ.untwistMap hleib hcomm Q ι (L q (g.symm (g (Finsupp.single α s)))) = _
        rw [g.symm_apply_apply, hsingle, untwistMap_tmul, hg]

section Coordinates

variable (c : ((Fin n →₀ ℕ) →₀ N₀) ≃+ N) (θ : Fin n → N₀ →+ N₀)
  (hθ : ∀ i j (s : N₀), θ i (θ j s) = θ j (θ i s))
  (hι₀ : ∀ s, c (Finsupp.single 0 s) = ι s)
  (hc : ∀ i α s, nabla i (c (Finsupp.single α s)) =
    c (Finsupp.single α (θ i s)) + c (Finsupp.single (Finsupp.single i 1 + α) s))

include hθ hι₀ hc in
/-- If `N` is the group of polynomials over `N₀` with `∇ i` a variable plus commuting
endomorphisms of the coefficients, the monomials in the `-∇ i` on the constants present `N`:
the substitution of `-(ξ + θ)` for the variables is its own inverse. -/
theorem bijective_rightMonomials_of_coordinates :
    Function.Bijective (Φ.rightMonomials hleib hcomm ι) := by
  let sh : Fin n → AddMonoid.End ((Fin n →₀ ℕ) →₀ N₀) := fun i =>
    Finsupp.mapDomain.addMonoidHom (Finsupp.single i 1 + ·)
  let co : Fin n → AddMonoid.End ((Fin n →₀ ℕ) →₀ N₀) := fun i => Finsupp.mapRange.addMonoidHom (θ i)
  let A : Fin n → AddMonoid.End ((Fin n →₀ ℕ) →₀ N₀) := fun i => -(sh i + co i)
  have hsh : ∀ i α s, sh i (Finsupp.single α s) =
      Finsupp.single (Finsupp.single i 1 + α) s := fun i α s => Finsupp.mapDomain_single
  have hco : ∀ i α s, co i (Finsupp.single α s) = Finsupp.single α (θ i s) := fun i α s =>
    Finsupp.mapRange_single (hf := map_zero (θ i))
  have hA₁ : ∀ i (x : (Fin n →₀ ℕ) →₀ N₀), A i x = -(sh i x + co i x) := fun i x => rfl
  have hcoA : ∀ i j, Commute (co i) (A j) := fun i j => Finsupp.addHom_ext fun α s => by
    change co i (A j (Finsupp.single α s)) = A j (co i (Finsupp.single α s))
    simp only [hA₁, hsh, hco, map_neg, map_add, hθ i j]
  have hA : ∀ i j, Commute (A i) (A j) := fun i j => Finsupp.addHom_ext fun α s => by
    change A i (A j (Finsupp.single α s)) = A j (A i (Finsupp.single α s))
    simp only [hA₁, hsh, hco, map_neg, map_add, hθ i j, add_left_comm _ (Finsupp.single i 1)]
    abel
  let V : AddMonoid.End ((Fin n →₀ ℕ) →₀ N₀) := Finsupp.liftAddHom fun α =>
    (monomialHom A hA (Multiplicative.ofAdd α) : ((Fin n →₀ ℕ) →₀ N₀) →+ _).comp (Finsupp.singleAddHom 0)
  have hV₁ : ∀ α s, V (Finsupp.single α s) =
      monomialHom A hA (Multiplicative.ofAdd α) (Finsupp.single 0 s) := fun α s =>
    Finsupp.liftAddHom_apply_single _ _ _
  have hVsh : ∀ i (x : (Fin n →₀ ℕ) →₀ N₀), V (sh i x) = A i (V x) := fun i x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single α s =>
      rw [hsh, hV₁, hV₁, ofAdd_add, map_mul, monomialHom_single_one]
      rfl
  have hmonco : ∀ (α : Fin n →₀ ℕ) j,
      Commute (co j) (monomialHom A hA (Multiplicative.ofAdd α)) := fun α j => by
    induction α using Finsupp.induction_linear with
    | zero => rw [ofAdd_zero, map_one]; exact Commute.one_right _
    | add f g hf hg => rw [ofAdd_add, map_mul]; exact hf.mul_right hg
    | single i b =>
      induction b with
      | zero => rw [Finsupp.single_zero, ofAdd_zero, map_one]; exact Commute.one_right _
      | succ b ih =>
        rw [add_comm b, Finsupp.single_add, ofAdd_add, map_mul, monomialHom_single_one]
        exact (hcoA j i).mul_right ih
  have hVco : ∀ i (x : (Fin n →₀ ℕ) →₀ N₀), V (co i x) = co i (V x) := fun i x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single α s =>
      rw [hco, hV₁, hV₁, ← hco]
      exact DFunLike.congr_fun (hmonco α i).eq.symm _
  have hVV : ∀ x, V (V x) = x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single α s =>
      induction hd : α.degree generalizing α with
      | zero =>
        rw [(Finsupp.degree_eq_zero_iff α).1 hd, hV₁, ofAdd_zero, map_one]
        exact (hV₁ 0 s).trans (DFunLike.congr_fun (map_one (monomialHom A hA)) _)
      | succ d ih =>
        obtain ⟨β, i, rfl⟩ := exists_eq_add_single (α := α) (by rintro rfl; simp at hd)
        rw [map_add, Finsupp.degree_single] at hd
        rw [add_comm β, ← hsh, hVsh, hA₁, map_neg, map_add, hVsh, hVco, hA₁, ih β (by omega)]
        abel
  have hU : ∀ x, Φ.rightMonomials hleib hcomm ι x = c (V x) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single α s =>
      refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
      change Φ.rightAct hleib hcomm (Φ.opMonomial α) (ι s) = _
      induction hd : α.degree generalizing α with
      | zero =>
        rw [(Finsupp.degree_eq_zero_iff α).1 hd, opMonomial_zero, ← map_one Φ.coeff,
          rightAct_coeff, one_smul, hV₁, ofAdd_zero, map_one, ← hι₀]
        rfl
      | succ d ih =>
        obtain ⟨β, i, rfl⟩ := exists_eq_add_single (α := α) (by rintro rfl; simp at hd)
        rw [map_add, Finsupp.degree_single] at hd
        rw [opMonomial_add, rightAct_mul, ih β (by omega), opMonomial_single, rightAct_op,
          add_comm β, ← hsh, hVsh, hA₁, map_neg]
        refine congrArg Neg.neg ?_
        generalize V (Finsupp.single β s) = y
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy =>
          simp only [map_add, hx, hy]
          abel
        | single γ t => rw [hsh, hco, hc, map_add, add_comm]
  rw [show ⇑(Φ.rightMonomials hleib hcomm ι) = c ∘ V from funext hU]
  exact c.bijective.comp (Function.Involutive.bijective hVV)

end Coordinates

section Cokernel

variable {G : AddCommGrpCat.{u}} (g : Fin n → (G ⟶ G))
  (e : Φ.InducedLeft Q ⊗[R] N ≃+ G)
  (he : ∀ i x, e (Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i x) = g i (e x))

include he in
/-- The constant coefficient of an element of `Q ⊗ N` up to images of the operators. -/
theorem twistCoord_zero_eq {y : Φ.InducedLeft Q ⊗[R] N} {z : Q ⊗[R] N} {w : Fin n → G}
    (h : e y = e (Φ.twistBase Q z) + ∑ i, g i (w i)) :
    Φ.twistCoord hleib hcomm Q y 0 = z := by
  have hy : y = Φ.twistBase Q z +
      ∑ i, Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i (e.symm (w i)) := by
    refine e.injective (h.trans ?_)
    rw [map_add, map_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [he, e.apply_symm_apply])
  have hz : Φ.twistBase Q z = Φ.twistInj hleib hcomm Q 0 z := by
    rw [twistInj, ofAdd_zero, map_one]
    rfl
  have hb : Φ.twistCoord hleib hcomm Q (Φ.twistInj hleib hcomm Q 0 z) = Finsupp.single 0 z :=
    Φ.inducedTwistEquiv_twistInj hleib hcomm Q 0 z
  rw [hy, map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, hz, hb,
    Finsupp.single_eq_same, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [twistCoord_tensorOp]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨β, hβ⟩
  simpa using DFunLike.congr_fun hβ i

include he hι in
/-- An element of `(D ⊗ Q) ⊗ N₀` which maps to a sum of images of the operators vanishes. -/
theorem eq_zero_of_untwist_eq_sum (x : Φ.InducedLeft Q ⊗[R] N₀) (w : Fin n → G)
    (h : e (ι.lTensor (Φ.InducedLeft Q) x) = ∑ i, g i (w i)) : x = 0 := by
  refine (Φ.bijective_untwist hleib hcomm Q ι hι).1 ?_
  rw [map_zero]
  exact Φ.twistCoord_zero_eq hleib hcomm Q g e he
    (y := ι.lTensor (Φ.InducedLeft Q) x) (z := 0) (w := w)
    (by rw [map_zero (Φ.twistBase Q), map_zero, zero_add, h])

include he hι in
/-- Every element of `Q ⊗ N` comes from `(D ⊗ Q) ⊗ N₀` up to images of the operators. -/
theorem exists_untwist_eq_twistBase_add_sum (z : Q ⊗[R] N) :
    ∃ (x : Φ.InducedLeft Q ⊗[R] N₀) (w : Fin n → G),
      e (ι.lTensor (Φ.InducedLeft Q) x) = e (Φ.twistBase Q z) + ∑ i, g i (w i) := by
  obtain ⟨x, hx⟩ := (Φ.bijective_untwist hleib hcomm Q ι hι).2 z
  obtain ⟨z', w, h⟩ := Φ.exists_twistBase_add_sum hleib hcomm Q g e he
    (e (ι.lTensor (Φ.InducedLeft Q) x))
  obtain rfl : z = z' := hx.symm.trans (Φ.twistCoord_zero_eq hleib hcomm Q g e he h)
  exact ⟨x, w, h⟩

end Cokernel

end DifferentialFrame

end
