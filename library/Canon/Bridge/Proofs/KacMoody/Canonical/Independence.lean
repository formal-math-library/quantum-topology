/-
Bent arrows of Rouquier's category `B` are independent modulo bubbles.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Bubbles
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowerFaithful
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowestFamily
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowestModule
import Canon.Bridge.Proofs.KacMoody.Canonical.Lowest.AppendRedCorner

/-!
# Independence on the half

For a Cartan datum of finite type, a bent arrow of Rouquier's category `B` that is divisible by
bubbles of positive degree is zero: it acts by zero on the lowest idempotent of
`T^(μ₁,μ₂)` for all large labels, and appended to the right of the second red strand it is then
zero.

* `KacMoody.U.eq_zero_of_downLift_mem_divisible`: the independence.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory
open Canon.Stendhal.Components (idealModule idealIncl idealGen)
open scoped ModuleCat.Algebra

namespace KacMoody.U

variable {I : Type u} [Fintype I] {X : Type w} [AddCommGroup X] {k : Type v} [Field k]
  {C : QuantumGroup.CartanDatum I} {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

open scoped Classical in
/-- **Bent arrows are independent modulo bubbles.** -/
theorem eq_zero_of_downLift_mem_divisible (hC : C.IsFiniteType)
    (hQp : KLR.IsParameterPolynomials C Q) {a b : U k α h Q c} (f g : a ⟶ b) {u v : List I}
    (hf : f.1 = Spanning.Fword u) (hg : g.1 = Spanning.Fword v) {n : ℤ}
    {t : HalfHom Q v.reverse u.reverse}
    (ht : t ∈ halfDegree Q C.pairing v.reverse u.reverse n)
    (hdiv : letI := grading k α h Q c C hα hQ0 hQ
      downLift hQ0 hQs f g hf hg t ∈ Grading.divisible f g 1 n) : t = 0 := by
  let ν : Multiset I := (v.reverse : List I)
  let β : I →₀ ℕ := Multiset.toFinsupp ν
  have hν : Finsupp.toMultiset β = ν := Multiset.toFinsupp_toMultiset ν
  obtain ⟨N, hN⟩ := exists_appendBlack_halfOther_injective hν hQp n
  obtain ⟨μ, ν₀, Λ, hμ, hw, hx, -, ε, hεε, hεd, -, hend, hne⟩ :=
    Canon.Stendhal.Components.exists_lowestData hQp.toOther hC hα a.as N
  have hF : IsBubbleCompatible α h Q c := Fact.out
  have hkillG : ActionBridge.Kills (Canon.Stendhal.Components.gradedLift (P := hQp.toOther) hw)
      Q c :=
    Canon.Stendhal.Components.kills_gradedLift_of_isBubbleCompatible hQp hF hw
  have hkillW : ActionBridge.Kills (ActionBridge.weightLift (D := C)
      (Canon.Stendhal.Components.isRepresentationOn_action (P := hQp.toOther) hw).isWeighted)
      Q c :=
    Canon.Stendhal.Components.kills_weightLift_of_isBubbleCompatible hQp hF hw
  -- the left ideal of the lowest idempotent with the second red strand
  have : Fact (IsBubbleCompatible α h hQp.toOther.Q c) := ⟨hF⟩
  let ε₂ := Canon.TensorProductAlgebra.appendRed hQp.toOther ν₀ μ ε
  have hε₂ : IsIdempotentElem ε₂ := hεε.map _
  have hε₂d : ε₂ ∈ Canon.TensorProductAlgebra.degreePiece hQp.toOther μ ν₀ 0 :=
    Canon.TensorProductAlgebra.appendRed_mem_degreePiece hQp.toOther ν₀ μ hεd
  let M : (Canon.Stendhal.Components.gradedLift (P := hQp.toOther) hw).Modules a.as :=
    ⟨idealModule ε₂, Canon.Stendhal.Components.idealPiece ε₂,
      Canon.Stendhal.Components.isWeightGraded_idealModule hε₂ hε₂d hx⟩
  have h0 := Canon.Stendhal.Components.evalHom_eq_zero_of_mem_divisible (P := hQp.toOther) hkillG
    hQ0 hQ M (fun m hm φ hφ => Canon.Stendhal.Components.eq_zero_of_isHomogeneous_idealModule
      hε₂ (fun y hy => Canon.TensorProductAlgebra.exists_eq_smul_appendRed hQp.toOther μ
        hεε hend hy) hε₂d hm φ hφ) f g hdiv
  refine hN μ (fun i _ => hμ 1 i) ε hne rfl t ht ?_
  exact Canon.Stendhal.Components.appendBlack_eq_zero_of_evalHom_downLift hQp hkillG hkillW hQ0
    hQs M hx f g hf hg hν rfl (idealIncl ε₂) (Canon.Stendhal.Components.idealIncl_smul ε₂)
    (idealGen ε₂) h0

end KacMoody.U

end
