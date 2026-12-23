/-
The completed graph algebra quantises the functions on connections, from an evaluation.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.Freeness
import Canon.Lemmas.DefectTQFT.FockRosly.HolonomyLift
import Canon.Lemmas.Hadic.CompletionQuantization

/-!
# The completed graph algebra as a quantisation

An evaluation of the coend of entries in the functions on a group `G`, multiplicative in both
senses and carrying a basis to independent functions whose products span the regular functions,
makes the completed graph algebra a quantisation of the functions on connections.

## Main results

* `DefectTQFT.FockRosly.exists_quantization`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct LinearAlgebraicGroup QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

universe u

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

variable {𝔥 : Type u} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]

/-- **The completed graph algebra is a quantisation of the functions on connections**, the entry
of a holonomy going to the value of the evaluation at the element of its edge. -/
theorem exists_quantization {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
    (S : Set H) (hS : Γ.IsOrientation S)
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
    {ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)} (hev : IsEvaluation ev)
    (hcomp : ∀ (W : HadicWeightRep Λ B α) (J : Type) [Fintype J] (b : Module.Basis J ℂ⟦X⟧ W.M)
      (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (x y : G),
      ev (EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] v)) (x * y) = ∑ k,
        ev (EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] b k)) x *
          ev (EntryCoend.incl W (b.coord k ⊗ₜ[ℂ⟦X⟧] v)) y)
    [Fintype S] {P : Type*} [Nonempty P] (b : Module.Basis P ℂ⟦X⟧ (EntryCoend Λ B α))
    (hli : LinearIndependent ℂ fun J : S → P => prodFun fun s => ev (b (J s)))
    (hspan : Submodule.span ℂ (Set.range fun J : S → P => prodFun fun s => ev (b (J s))) =
      Subalgebra.toSubmodule (powerRegularFunctions G S)) :
    ∃ (Pb : PoissonAlgebra ℂ (powerRegularFunctions G S))
      (Q : PoissonAlgebra.Quantization Pb
        (Hadic.completion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S))),
      ∀ (e : S) (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (g : S → G),
        (Q.reduction (Γ.completedEntry S e W φ v)).1 g =
          ev (EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] v)) (g e) := by
  classical
  let side : H → Bool := fun h => decide (h ∉ S)
  have hside : ∀ (e : S) a, side (Γ.edgeEnd e a) = a := by
    rintro e (_ | _)
    · exact decide_eq_false (not_not_intro e.2)
    · exact decide_eq_true ((hS e.1).1 e.2)
  obtain ⟨N, _, _, op, θ, v₀, hfree, hop, hθ, hv₀⟩ := exists_isLegSystem hβ hev Γ side
  obtain ⟨Φ, hΦ⟩ := exists_algHom_holonomyOp (Γ := Γ) (S := S) hop hS hside
  obtain ⟨ρ, hρ, hentry, hker, htf, hrange⟩ :=
    exists_reduction Γ S hS hfree hθ hv₀ hcomp Φ hΦ b hli
  rw [hspan] at hrange
  have hmem : ∀ a, ρ a ∈ powerRegularFunctions G S := fun a => hrange.le ⟨a, rfl⟩
  let π := ρ.codRestrict (powerRegularFunctions G S).toSubring hmem
  obtain ⟨Pb, Q, hQ, -⟩ := Hadic.exists_quantization_completion
    (A₀ := powerRegularFunctions G S) π (fun f => Subtype.ext (hρ f))
    (fun a => by
      obtain ⟨x, hx⟩ := hrange.ge a.2
      exact ⟨x, Subtype.ext hx⟩)
    (fun a => Subtype.ext_iff.trans (hker a)) htf
  exact ⟨Pb, Q, fun e W φ v g =>
    (congrFun (congrArg Subtype.val (hQ _)) g).trans (hentry e W (φ ⊗ₜ[ℂ⟦X⟧] v) g)⟩

end DefectTQFT.FockRosly
