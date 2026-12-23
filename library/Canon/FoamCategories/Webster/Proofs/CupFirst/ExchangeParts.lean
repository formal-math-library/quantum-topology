/-
A map into a product with a cup at the first place, part by part.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxParts

/-!
# Maps into a product with a cup at the first place, part by part

At an arrangement of the strands beside the cup a product of bimodules is the product of the part
of its left factor, and a product with the cup is that of the module of the box with the part of
the right factor at the box in front of the arrangement. A morphism between two such products
gives a map of these parts at every arrangement, and it is bijective if all these maps are.

## Main definitions

* `FloerLinks.Webster.CupFirst.actedPart`: the part of a bimodule at an element acting above.
* `FloerLinks.Webster.CupFirst.cupPartHom`: the part of a product with the cup, in it.

## Main statements

* `FloerLinks.Webster.CupFirst.cupPartHom_injective`: nothing is lost in the part.
* `FloerLinks.Webster.CupFirst.exists_partHom`: the map on a part.
* `FloerLinks.Webster.CupFirst.bijective_of_cupParts`: bijectivity from these maps.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite BalancedTensorProduct
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open scoped TensorProduct Classical

section Acted

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}

/-- The part of a bimodule fixed by an element acting above. -/
def actedPart (G : GradedBimodule 𝒜 ℬ ℤ) (e : A) : Submodule Bᵐᵒᵖ G.carrier where
  carrier := {x | e • x = x}
  add_mem' {x y} hx hy := by
    show e • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := smul_zero e
  smul_mem' b x hx := by
    show e • b • x = b • x
    rw [smul_comm, show e • x = x from hx]

/-- An idempotent sends everything into its part. -/
theorem smul_mem_actedPart (G : GradedBimodule 𝒜 ℬ ℤ) {e : A} (he : e * e = e) (x : G.carrier) :
    e • x ∈ actedPart G e := by
  show e • e • x = e • x
  rw [← mul_smul, he]

end Acted

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  {l : ℕ} {R : Fin (l + 2) → I → ℕ} {ν : Multiset I} {lr lt : ℕ} {ls : Fin lr → I → ℕ}
  {T : Fin lt → I → ℕ} {νs μ : Multiset I}

attribute [local instance] tensorLeftModule tensorRightModule

section Part

variable (X : GradedBimodule (grading C Q D R (ν + capContent C w R 0)) (grading C Q D ls νs) ℤ)
  (t : StendhalTriple (R ∘ gapSkip (0 : Fin (l + 1))) ν)

/-- The class of a diagram of the box beside a vector of the right factor. -/
def cupPartPairing : (Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ))ᵐᵒᵖ →+
    restrictedPart (↑(placedBox C Q w R t) :
      Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ) →ₙ+*
        TensorProductAlgebra Q R (ν + capContent C w R 0)) X.carrier →+
      (prodBimodule (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X).carrier :=
  AddMonoidHom.mk' (fun b => (prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X
      (frontClass C Q D w R ν (boxBelow C Q w R ν b.unop))).comp (AddSubgroup.subtype _))
    fun b b' => AddMonoidHom.ext fun y => by
      show prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X
        (frontClass C Q D w R ν (boxBelow C Q w R ν (b.unop + b'.unop))) y.1 = _
      rw [map_add, map_add]
      exact DFunLike.congr_fun
        (map_add (prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X) _ _) y.1


omit [Fintype I] in
/-- What is killed in the box gives nothing. -/
theorem cupPartPairing_eq_zero
    (b : (Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ))ᵐᵒᵖ)
    (hb : b ∈ boxRightKilled C Q D w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ)) :
    cupPartPairing X t b = 0 := by
  have h : frontClass C Q D w R ν (boxBelow C Q w R ν b.unop) = 0 :=
    (congrArg _ (mul_one _).symm).trans (frontClass_boxBelow_mul_eq_zero hb 1)
  refine AddMonoidHom.ext fun y => ?_
  refine (congrArg (fun z => prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X z y.1) h).trans
    ?_
  exact DFunLike.congr_fun
    (map_zero (prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X)) y.1

omit [Fintype I] in
/-- The box moves from one factor to the other. -/
theorem cupPartPairing_mul
    (b c : Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ))
    (y : restrictedPart (↑(placedBox C Q w R t) :
      Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ) →ₙ+*
        TensorProductAlgebra Q R (ν + capContent C w R 0)) X.carrier) :
    cupPartPairing X t (op (b * c)) y = cupPartPairing X t (op b) (c • y) := by
  have hy : placedBox C Q w R t c • y.1 = boxBelow C Q w R ν c • y.1 := by
    conv_rhs => rw [← show placedBox C Q w R t 1 • y.1 = y.1 from y.2]
    rw [← mul_smul, boxBelow_mul_placedBox, mul_one]
  show prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X
      (frontClass C Q D w R ν (boxBelow C Q w R ν (b * c))) y.1 =
    prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X
      (frontClass C Q D w R ν (boxBelow C Q w R ν b)) (placedBox C Q w R t c • y.1)
  rw [hy, map_mul]
  refine Eq.trans ?_ (tmulHom_smul _ (boxBelow C Q w R ν c) y.1)
  exact congrArg (fun x : (cupBimodule C Q D w R (0 : Fin (l + 1)) ν).carrier =>
    prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X x y.1) (op_smul_frontClass _ _).symm

/-- **The part at an arrangement of a product with the cup, in the product.** -/
def cupPartHom : BalancedTensorProduct
      (Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ))
      (BoxModule C Q D w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ))
      (restrictedPart (↑(placedBox C Q w R t) :
        Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ) →ₙ+*
          TensorProductAlgebra Q R (ν + capContent C w R 0)) X.carrier) →+
      (prodBimodule (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X).carrier :=
  BalancedTensorProduct.lift
    (QuotientAddGroup.lift
      (boxRightKilled C Q D w (R (0 : Fin (l + 1)).castSucc)
        (R (0 : Fin (l + 1)).succ)).toAddSubgroup (cupPartPairing X t)
      fun b hb => cupPartPairing_eq_zero X t b hb)
    fun q c y => by
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact cupPartPairing_mul X t b.unop c y

omit [Fintype I] in
/-- Its value on a tensor. -/
theorem cupPartHom_tmul
    (b : Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ))
    (y : restrictedPart (↑(placedBox C Q w R t) :
      Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ) →ₙ+*
        TensorProductAlgebra Q R (ν + capContent C w R 0)) X.carrier) :
    cupPartHom X t (tmulHom _ _ _ (Submodule.Quotient.mk (op b)) y) =
      prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X
        (frontClass C Q D w R ν (boxBelow C Q w R ν b)) y.1 :=
  rfl

omit [Fintype I] in
/-- The part at an arrangement is a summand: the inclusion has a left inverse, and what the
arrangement keeps lies in its image. -/
theorem exists_leftInverse_cupPartHom (hmod : HasCapModules C Q D w R 0 ν) :
    ∃ pr : (prodBimodule (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X).carrier →+ _,
      (∀ x, cupPartHom X t (pr x) =
        TensorProductAlgebra.idem Q (R ∘ gapSkip (0 : Fin (l + 1))) t • x) ∧
      ∀ z, pr (cupPartHom X t z) = z := by
  obtain ⟨inc, pr, hinc, h₁, h₂⟩ := exists_cupPart X hmod t
  have he : ∀ z, inc z = cupPartHom X t z := fun z => by
    induction z using tmul_induction with
    | zero => exact (map_zero inc).trans (map_zero (cupPartHom X t)).symm
    | add a b ha hb =>
      exact (map_add inc a b).trans
        ((congrArg₂ (· + ·) ha hb).trans (map_add (cupPartHom X t) a b).symm)
    | tmul q y =>
      refine Quotient.inductionOn' q fun b => ?_
      exact (hinc b.unop y).trans (cupPartHom_tmul X t b.unop y).symm
  exact ⟨pr, fun x => (he _).symm.trans (h₁ x),
    fun z => (congrArg pr (he z).symm).trans (h₂ z)⟩

omit [Fintype I] in
/-- **Nothing is lost in the part.** -/
theorem cupPartHom_injective (hmod : HasCapModules C Q D w R 0 ν) :
    Function.Injective (cupPartHom X t) :=
  (exists_leftInverse_cupPartHom X t hmod).elim fun _ h => Function.LeftInverse.injective h.2

end Part

variable {G : GradedBimodule (grading C Q D (R ∘ gapSkip (0 : Fin (l + 1))) ν)
    (grading C Q D T μ) ℤ}
  {H : GradedBimodule (grading C Q D T μ) (grading C Q D ls νs) ℤ}
  {X : GradedBimodule (grading C Q D R (ν + capContent C w R 0)) (grading C Q D ls νs) ℤ}
  (f : prodBimodule G H ⟶ prodBimodule (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X)

omit [Fintype I] in
/-- **The map on the part at an arrangement.** -/
theorem exists_partHom (hmod : HasCapModules C Q D w R 0 ν)
    (t : StendhalTriple (R ∘ gapSkip (0 : Fin (l + 1))) ν) :
    ∃ ψ : BalancedTensorProduct (TensorProductAlgebra Q T μ)
        (actedPart G (TensorProductAlgebra.idem Q _ t)) H.carrier →+ _,
      ∀ n y, cupPartHom X t (ψ (tmulHom _ _ _ n y)) = f.1 (prodTmul G H n.1 y) := by
  obtain ⟨pr, h₁, -⟩ := exists_leftInverse_cupPartHom X t hmod
  let inc := BalancedTensorProduct.map (actedPart G (TensorProductAlgebra.idem Q _ t)).subtype
    (LinearMap.id : H.carrier →ₗ[TensorProductAlgebra Q T μ] H.carrier)
  refine ⟨(pr.comp f.1).comp inc, fun n y => (h₁ _).trans ?_⟩
  show TensorProductAlgebra.idem Q _ t • f.1 (prodTmul G H n.1 y) = f.1 (prodTmul G H n.1 y)
  rw [← f.2.1]
  exact congrArg f.1 (congrArg (fun x : G.carrier => prodTmul G H x y) n.2)

omit [Fintype I] in
/-- **A morphism into a product with the cup is bijective if it is so on all parts.** -/
theorem bijective_of_cupParts (hmod : HasCapModules C Q D w R 0 ν)
    (h : ∀ (t : StendhalTriple (R ∘ gapSkip (0 : Fin (l + 1))) ν)
      (ψ : BalancedTensorProduct (TensorProductAlgebra Q T μ)
        (actedPart G (TensorProductAlgebra.idem Q _ t)) H.carrier →+ _),
      (∀ n y, cupPartHom X t (ψ (tmulHom _ _ _ n y)) = f.1 (prodTmul G H n.1 y)) →
        Function.Bijective ψ) :
    Function.Bijective f.1 := by
  let ε : StendhalTriple (R ∘ gapSkip (0 : Fin (l + 1))) ν →
      TensorProductAlgebra Q (R ∘ gapSkip (0 : Fin (l + 1))) ν :=
    TensorProductAlgebra.idem Q (R ∘ gapSkip (0 : Fin (l + 1)))
  have he : ∀ t, ε t * ε t = ε t := fun t => TensorProductAlgebra.idem_mul_idem Q _ t
  refine bijective_of_parts (f := f.1) f.2.1 ε
    (TensorProductAlgebra.sum_idem Q _) he fun t => ?_
  obtain ⟨pr, h₁, h₂⟩ := exists_leftInverse_cupPartHom X t hmod
  obtain ⟨ψ, hψ⟩ := exists_partHom f hmod t
  have hbij := h t ψ hψ
  let inc := BalancedTensorProduct.map (actedPart G (ε t)).subtype
    (LinearMap.id : H.carrier →ₗ[TensorProductAlgebra Q T μ] H.carrier)
  let cut : G.carrier →ₗ[(TensorProductAlgebra Q T μ)ᵐᵒᵖ] actedPart G (ε t) :=
    { toFun := fun x => ⟨ε t • x, smul_mem_actedPart G (he t) x⟩
      map_add' := fun x y => Subtype.ext (smul_add _ _ _)
      map_smul' := fun b x => Subtype.ext (smul_comm (ε t) b x) }
  let proj := BalancedTensorProduct.map cut
    (LinearMap.id : H.carrier →ₗ[TensorProductAlgebra Q T μ] H.carrier)
  have hproj : ∀ x : (prodBimodule G H).carrier, inc (proj x) = ε t • x := fun x => by
    induction x using tmul_induction with
    | zero => exact ((congrArg inc (map_zero proj)).trans (map_zero inc)).trans (smul_zero _).symm
    | add a b ha hb =>
      exact ((congrArg inc (map_add proj a b)).trans (map_add inc _ _)).trans
        ((congrArg₂ (· + ·) ha hb).trans (smul_add _ _ _).symm)
    | tmul x y => rfl
  have hf : ∀ z, cupPartHom X t (ψ z) = f.1 (inc z) := fun z => by
    induction z using tmul_induction with
    | zero =>
      exact ((congrArg _ (map_zero ψ)).trans (map_zero _)).trans
        ((congrArg f.1 (map_zero inc)).trans (map_zero f.1)).symm
    | add a b ha hb =>
      exact ((congrArg _ (map_add ψ a b)).trans (map_add _ _ _)).trans
        ((congrArg₂ (· + ·) ha hb).trans
          ((congrArg f.1 (map_add inc a b)).trans (map_add f.1 _ _)).symm)
    | tmul n y => exact hψ n y
  refine ⟨fun x hx h0 => ?_, fun y => ?_⟩
  · have h0' : f.1 x = 0 := h0
    have hz : ψ (proj x) = 0 := cupPartHom_injective X t hmod
      ((hf _).trans ((congrArg f.1 ((hproj x).trans hx)).trans (h0'.trans (map_zero _).symm)))
    exact hx.symm.trans ((hproj x).symm.trans
      ((congrArg inc (hbij.1 (hz.trans (map_zero ψ).symm))).trans (map_zero inc)))
  · obtain ⟨z, hz⟩ := hbij.2 (pr y)
    exact ⟨inc z, (hf z).symm.trans ((congrArg _ hz).trans (h₁ y))⟩

end FloerLinks.Webster.CupFirst

end
