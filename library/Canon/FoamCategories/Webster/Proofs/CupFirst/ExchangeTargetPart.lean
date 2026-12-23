/-
The part at an arrangement of a reflection of the cup above two exchanged pairs.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.RestFlip
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeReflection
import Canon.Lemmas.FloerLinks.Webster.StandardStrata

/-!
# The part of a reflection of the cup above two exchanged pairs

A reflection of the cup above two exchanged pairs carries the part below the box of the second
pair in front of an arrangement to the part above that box. So this part is, over the colour
sequences of the other strands, what is left of the box of the cup times the right parts, on
which the box of the pair now acts through the reflection.

## Main definitions

* `FloerLinks.Webster.CupFirst.instModuleAlgebraMap`: scalars on a module over an algebra.
* `FloerLinks.Webster.CupFirst.pairRightFlipModule`: the box on a right part, reflected.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_exchangeTargetPart`: the part.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redContent Triple extParams)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
attribute [local instance] instModuleCrossedCup smulCommClass_crossedCup'
attribute [local instance] pairRightModule smulCommClass_pairRightPart

section Scalars

variable (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A] (M : Type u) [AddCommGroup M]
  [Module A M]

/-- Scalars act on a module over an algebra. -/
@[instance_reducible]
def instModuleAlgebraMap : Module k M := Module.compHom M (algebraMap k A)

/-- They commute with the algebra. -/
theorem smulCommClass_algebraMap :
    let : Module k M := instModuleAlgebraMap k A M
    SMulCommClass k A M :=
  let : Module k M := instModuleAlgebraMap k A M
  ⟨fun c a m => by
    show algebraMap k A c • a • m = a • algebraMap k A c • m
    rw [smul_smul, smul_smul, Algebra.commutes]⟩

end Scalars

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
  {ν ν' : Multiset I} {μr g g₂ : I →₀ ℕ} (tr : Triple (μr + g) (m + 2))

section Flip

variable (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)
  (pairsRest m μr) (pairColumnSeq tr))

/-- The box of the second pair acts on a right part through the reflection. -/
@[instance_reducible]
def pairRightFlipModule : Module (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
    ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) (PairRightPart C Q w lam τ tr f) :=
  Module.compHom _ (flipRingEquiv Q (capPair (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))).toRingHom

attribute [local instance] pairRightFlipModule

omit [Fintype I] in
/-- Scalars commute with it. -/
theorem smulCommClass_pairRightFlipModule : SMulCommClass k
    (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
      ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) (PairRightPart C Q w lam τ tr f) :=
  ⟨fun c b x => smul_comm c
    (flipRingEquiv Q (capPair (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))) b) x⟩

end Flip

attribute [local instance] pairRightFlipModule smulCommClass_pairRightFlipModule

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Scalars read at an equal content. -/
theorem cast_algebraMap {n : ℕ} {ls : Fin n → I → ℕ} {α β : Multiset I} (h : α = β) (c : k) :
    (h ▸ algebraMap k (TensorProductAlgebra Q ls α) c : TensorProductAlgebra Q ls β) =
      algebraMap k (TensorProductAlgebra Q ls β) c := by
  subst h
  rfl

variable (hQ : IsParameterPolynomials C Q) (hν : Finsupp.toMultiset (μr + g₂) = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (hν' : Finsupp.toMultiset (μr + g) = ν')
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
  (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
    ν + capContent C w lam (0 : Fin (m + 2 + 1)))
  (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
  (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))

include hν' hg₂ hN hbox hrest in
/-- **The part above the box of the second pair in a reflection of the crossed cup**: over the
shuffles, what is left of the box of the cup times the right parts, linearly over the box, with
the reflected rotated juxtapositions as values. -/
theorem exists_exchangeTargetPart (hmod : HasCapModules C Q D w lam 0 ν)
    {lr : ℕ} {ls : Fin lr → I → ℕ} {νs : Multiset I}
    (X : RightGradedModuleCat.GradedBimodule (grading C Q D (lam ∘ ⇑τ⁻¹)
      (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) (grading C Q D ls νs) ℤ)
    (ρ : (crossedCup C Q D w lam ν τ).carrier ≃+ X.carrier)
    (hρr : ∀ (c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) z,
      ρ (op (hN ▸ c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) • z) =
        TensorProductAlgebra.flip Q _ c • ρ z) :
    let : Module k X.carrier := instModuleAlgebraMap k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
      (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) X.carrier
    let : SMulCommClass k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) X.carrier :=
      smulCommClass_algebraMap k _ X.carrier
    let t := (tripleEquiv (lam := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hν').symm tr
    ∃ (Θ : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
          (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 +
            (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr)) →ₗ[k]
          restrictedPart (↑(placedBox C Q w (lam ∘ ⇑τ⁻¹) t) :
            Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
                ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
              TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
                (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) X.carrier)
      (Φ : (∀ f, PairRightPart C Q w lam τ tr f ⊗[k]
          leftQuotient (extParams hQ.toOther lam) (cupBoxKilled C Q D w hg hQ) f) ≃+
          restrictedPart (↑(placedBox C Q w (lam ∘ ⇑τ⁻¹) t) :
            Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
                ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
              TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
                (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) X.carrier),
      (∀ (c : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
          ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) x, Φ (c • x) = c • Φ x) ∧
      (∀ c, Φ (fun f => TensorProduct.comm k _ _ (TensorProduct.map
          ((cupBoxKilled C Q D w hg hQ).mkQ ∘ₗ LinearMap.mulRight k
            (Canon.KLR.e _ f.leftSeq)).rangeRestrict
          (rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl
            hg₂ (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
            (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) (c f))) =
        Θ (rotatedSum (pairColumnSeq tr) c * frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb'))) ∧
      ∀ q, (Θ q).1 = placedBox C Q w (lam ∘ ⇑τ⁻¹) t 1 •
        ρ (frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂) q) := by
  intro mX cX t
  refine (exists_ringHom_cast (Q := Q) (ls := lam ∘ ⇑τ⁻¹) hN
    (↑(placedBox C Q w (lam ∘ ⇑τ⁻¹) t) :
      Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
          ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
          (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))).elim fun φ hφ => ?_
  refine (exists_crossedPartEquiv (D := D) hτb hτb' hτr tr hQ hν hg φ hν' hg₂ hN hφ hbox hrest
    hmod).elim fun Φ₀ hΦ₀ => ?_
  let σ := flipRingEquiv Q (capPair (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
    (ν := content C w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc))
  have hact : ∀ b z, ρ (op (φ b) • z) =
      placedBox C Q w (lam ∘ ⇑τ⁻¹) t (TensorProductAlgebra.flip Q _ b) • ρ z := fun b z =>
    (congrArg (fun a => ρ (op a • z)) (hφ b)).trans
      ((hρr _ z).trans (congrArg (· • ρ z) (flip_placedBox t b)))
  have hone : ∀ z, ρ (op (φ 1) • z) = placedBox C Q w (lam ∘ ⇑τ⁻¹) t 1 • ρ z := fun z =>
    (hact 1 z).trans (congrArg (fun b => placedBox C Q w (lam ∘ ⇑τ⁻¹) t b • ρ z)
      ((TensorProductAlgebra.flip_apply Q _ 1).trans ((congrArg unop (map_one _)).trans unop_one)))
  have hscalar : ∀ (c : k) z, ρ (c • z) = c • ρ z := fun c z => by
    show ρ (op (algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) c) • z) =
      algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) c • ρ z
    refine ((congrArg (fun a => ρ (op a • z)) (cast_algebraMap hN c).symm).trans
      (hρr _ z)).trans (congrArg (· • ρ z) ?_)
    rw [TensorProductAlgebra.flip_apply]
    exact congrArg unop ((TensorProductAlgebra.flipHom Q (lam ∘ ⇑τ⁻¹)).commutes c)
  let E : restrictedPart (NonUnitalRingHom.op φ) (crossedCup C Q D w lam ν τ).carrier ≃+
      restrictedPart (↑(placedBox C Q w (lam ∘ ⇑τ⁻¹) t) :
        Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
            ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+*
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
            (ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) X.carrier :=
    { toFun := fun z => ⟨ρ z.1, (hone z.1).symm.trans (congrArg ρ z.2)⟩
      invFun := fun y => ⟨ρ.symm y.1, ρ.injective ((hone _).trans
        ((congrArg (placedBox C Q w (lam ∘ ⇑τ⁻¹) t 1 • ·) (ρ.apply_symm_apply y.1)).trans
          (y.2.trans (ρ.apply_symm_apply y.1).symm)))⟩
      left_inv := fun z => Subtype.ext (ρ.symm_apply_apply z.1)
      right_inv := fun y => Subtype.ext (ρ.apply_symm_apply y.1)
      map_add' := fun z z' => Subtype.ext (map_add ρ z.1 z'.1) }
  have hE : ∀ (c : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
      ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) z, E (σ c • z) = c • E z := fun c z => by
    refine Subtype.ext ((hact _ z.1).trans (congrArg (fun b => placedBox C Q w (lam ∘ ⇑τ⁻¹) t b •
      ρ z.1) ?_))
    exact σ.symm_apply_apply c
  refine ⟨{ toFun := fun q => E (crossedPartClass (D := D) (lam := lam) (τ := τ) hQ hν hg φ q)
            map_add' := fun q q' => (congrArg E (map_add _ q q')).trans (map_add E _ _)
            map_smul' := fun c q => (congrArg E (map_smul _ c q)).trans
              (Subtype.ext (hscalar c _)) },
    Φ₀.toAddEquiv.trans E, fun c x => ?_, fun c => congrArg E (hΦ₀ c), fun q => hone _⟩
  refine Eq.trans ?_ (hE c (Φ₀ x))
  exact congrArg E (map_smul Φ₀ (σ c) x)

end FloerLinks.Webster.CupFirst

end
