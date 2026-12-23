/-
The quantum Hamiltonian reductions of surfaces are algebras of endomorphisms.
-/
import Canon.FactorizationHomology.MarkedPointModule.Proofs
import Canon.Lemmas.CoendAlgebra.ReductionUnique

/-!
# Quantum Hamiltonian reductions as algebras of endomorphisms

Let `S` be a closed surface with a point `x`, and let `μ` be the quantum moment map of the moduli
algebra of `S ∖ {x}`.  For an object `N` of a braided module category at `x`, with its quantum moment
map, the algebras which are the quantum Hamiltonian reduction are those isomorphic to the
endomorphisms of `N` inserted at `x`.  With the counit in place of `N`, they are those isomorphic to
the endomorphisms of the distinguished object of `S`.

## Main results

* `FactorizationHomology.isHamiltonianReduction_iff_end_distinguished`: the closed surface.
* `FactorizationHomology.isHamiltonianReduction_iff_end_tensor`: the inserted object, as the tensor
  product over the category of the annulus.
* `FactorizationHomology.isHamiltonianReduction_iff_end_inserted`: the inserted object, in
  factorization homology.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction PrTensor
  InfinityCat

namespace FactorizationHomology

-- the morphisms of simplicial sets as in the statement, whatever the imports
attribute [local instance 10000] CategoryStruct.toQuiver

variable {k : Type w} [Field k] {A : Pr.{w, w, w+1} k} [IsLocallyFinitelyPresentable.{w} A.carrier]
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [HasCoequalizers A.carrier] [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k)]
  (habelian : Nonempty (Abelian A.carrier))
  (hrigid : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  {S : Surface.{w + 1} false} [CompactSpace S] [ConnectedSpace S]
  [BoundarylessManifold S.corners S] {e : Surface.plane.{w + 1} false ⟶ S}
  {S' : Surface.{w + 1} false} {j : S' ⟶ S} {c : Surface.plane.{w + 1} false ⟶ S'}
  (hc : Surface.IsPlaneBesidePuncture e j c) {F : BraidedCategory.CoendAlgebra A.carrier}
  {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {M : Pr.{w, w, w+1} k}
  [MonoidalRightAction A.carrier M.carrier] {O : M.carrier}
  {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
  (hM : IsIntervalModuleOf 𝔽 c A θ M) (hO : IsDistinguishedObject 𝔽 S' M O)
  (hΓ : IsPunctureMonodromyOf 𝔽 e j c A M Γ) [(actionLeft A.carrier O).IsLeftAdjoint]
  {μ : F.toMon ⟶ internalEnd O} {G : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
  (hG : IsConjugateAt O Γ G) (hμ : IsMomentMap F O G μ.hom)
  {D : Pr.{w, w, w+1} k} {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]

include habelian hrigid hθ hc hM hO hΓ hG hμ

/-- **The reductions at a closed surface** (Theorem 5.4 of Ben-Zvi, Brochier and Jordan): an algebra
is the quantum Hamiltonian reduction of the moduli algebra of the punctured surface along its moment
map, at the counit, exactly when it is isomorphic to the endomorphisms of the distinguished object of
the closed surface.  The product of endomorphisms `f g` is `f` followed by `g`. -/
theorem isHamiltonianReduction_iff_end_distinguished {OS : D.carrier}
    (hOS : IsDistinguishedObject 𝔽 S D OS) {ε : F.toMon ⟶ Mon.trivial A.carrier}
    (hε : F.IsCounit ε) :
    Bimod.IsHamiltonianReduction k 𝔸 μ ε ↔ Nonempty (𝔸 ≃ₐ[k] (End OS)ᵐᵒᵖ) := by
  obtain ⟨-, -, h⟩ := nonempty_end_linearEquiv_reduction_proved A habelian hrigid θ hθ S e S' j c hc
  obtain ⟨_, μ', hμ', h, -⟩ := h F 𝔽 M O Γ hM hO hΓ
  obtain rfl := (hμ' μ).1 ⟨G, hG, hμ⟩
  obtain ⟨ε', hε', h⟩ := h D OS hOS
  obtain rfl := (hε' ε).1 hε
  exact h.iff_nonempty_algEquiv

variable {𝕄 : Pr.{w, w, w+1} k} [MonoidalRightAction A.carrier 𝕄.carrier]
  [Pr.IsRightModuleCategory k A 𝕄] {E : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier}
  {N : 𝕄.carrier} [(actionLeft A.carrier N).IsLeftAdjoint]
  (hN : IsActionProjective (A := A.carrier) N)
  {ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N)} (hρ : IsMomentMap F N E.aut ρ.hom)

include hN hρ

/-- **The reductions at a marked point** (Theorem 5.4 of Ben-Zvi, Brochier and Jordan): let `N` be
an object of a braided module category `𝕄` at the point `x` of a closed surface, projective over the
coefficients, with its quantum moment map `ρ`.  An algebra is the quantum Hamiltonian reduction of
the moduli algebra of the punctured surface with `End(N)` exactly when it is isomorphic to the
endomorphisms of `O ⊠ N`, the object `i_{x*} N` of the labelled surface, in the relative tensor
product over the category of the annulus.  The product of endomorphisms `f g` is `f` followed by
`g`. -/
theorem isHamiltonianReduction_iff_end_tensor {T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier}
    (hT : Supplements.IsAnnulusTensorProduct k Γ E T) :
    Bimod.IsHamiltonianReduction k 𝔸 μ ρ ↔ Nonempty (𝔸 ≃ₐ[k] (End ((T.obj O).obj N))ᵐᵒᵖ) := by
  obtain ⟨-, -, h⟩ := nonempty_end_linearEquiv_reduction_proved A habelian hrigid θ hθ S e S' j c hc
  obtain ⟨_, μ', hμ', -, h⟩ := h F 𝔽 M O Γ hM hO hΓ
  obtain rfl := (hμ' μ).1 ⟨G, hG, hμ⟩
  obtain ⟨_, ρ', hρ', h⟩ := (h 𝕄 E).2.2.2 N
  obtain rfl := (hρ' ρ).1 hρ
  exact ((h D T _ hT ⟨.refl _⟩).2 hN).iff_nonempty_algEquiv

/-- The same for the object `i_{x*} N` of factorization homology, if `𝕄` is balanced. -/
theorem isHamiltonianReduction_iff_end_inserted {φ : 𝟭 𝕄.carrier ≅ 𝟭 𝕄.carrier}
    {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {i : 𝕄.carrier ⥤ D.carrier}
    (h𝔾 : IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ) (hi : IsPointPushforward 𝔾 e 𝕄 D i) :
    Bimod.IsHamiltonianReduction k 𝔸 μ ρ ↔ Nonempty (𝔸 ≃ₐ[k] (End (i.obj N))ᵐᵒᵖ) := by
  obtain ⟨-, -, h⟩ := nonempty_end_linearEquiv_reduction_proved A habelian hrigid θ hθ S e S' j c hc
  obtain ⟨_, μ', hμ', -, h⟩ := h F 𝔽 M O Γ hM hO hΓ
  obtain rfl := (hμ' μ).1 ⟨G, hG, hμ⟩
  obtain ⟨-, -, hT, h⟩ := h 𝕄 E
  obtain ⟨T, hT, hi⟩ := hT φ 𝔾 D i h𝔾 hi
  obtain ⟨_, ρ', hρ', h⟩ := h N
  obtain rfl := (hρ' ρ).1 hρ
  exact ((h D T i hT hi).2 hN).iff_nonempty_algEquiv

end FactorizationHomology
