import Canon.Algebra.Lie.Bialgebra.Quantization.Statements
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Quantization.DrinfeldYetter.QuantizedMap

/-!
# Quantisation of Lie bialgebras

The proofs of `LieBialgebra.exists_isQuantization` and `LieBialgebra.exists_quantizationFunctor`.
A Drinfeld associator deforms the category of dimodules of a Lie bialgebra to a braided category,
in which `U(g)` is a cocommutative comonoid; the coinvariants form a braided oplax functor adapted
to it, and the resulting bimonoid of coinvariants of `U(g) ⊗ U(g)`, read on `U(g)`, is the
quantisation.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace LieBialgebra

variable (k : Type u) [Field k] [CharZero k]

/-- Proof of `exists_isQuantization`.

Route: the associator (Drinfeld; Etingof–Kazhdan, Theorem 1.1) is
`Associator.exists_isDrinfeldAssociator_one_of_algebra`. Departure: the double of `g` and its
completed Verma modules, with the lemmas on them (7.1 to 8.1), are replaced by dimodules and their
coinvariants, after Ševera; no finiteness of `g` is used. The braided category is `FormalDimod`. In
place of the tensor structure of the fibre functor (Proposition 8.2, Lemma 8.3) stands the
adaptedness, `FormalDimod.isIso_split` and `FormalDimod.isIso_counit`; in place of the subalgebra
closed under the coproduct (Propositions 9.1 to 9.3) the bialgebra
`CategoryTheory.Quantization.coinvariantBimon`. The antipode (Corollary 9.4) is
`FormalLinearMap.exists_seriesAntipode`, and the semiclassical limit (Proposition 9.5) is
`FormalDimod.quantBimon_comul_one_ι`. -/
theorem exists_isQuantization_proved (g : Type v) [LieRing g] [LieAlgebra k g]
    (B : LieBialgebra k g) :
    ∃ A : QUEAlgebra k g, A.IsQuantization B.cobracket := by
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra k
  exact ⟨FormalDimod.quantQUE B ⟨Φ, hΦ⟩, FormalDimod.isQuantization_quantQUE B ⟨Φ, hΦ⟩⟩

/-- Proof of `exists_quantizationFunctor`.

Route: the associator `Φ` is given. The quantisation of `(g, δ)` is `FormalDimod.quantQUE`; that it
reduces to `U(g)` with the cobracket `δ` is `FormalDimod.isQuantization_quantQUE`. Departure from
Etingof and Kazhdan, whom the page cites: the double of `g` and its completed Verma modules are
replaced by dimodules (`FormalDimod`) and their coinvariants, after Ševera. In place of the tensor
structure of the fibre functor stands the adaptedness, `FormalDimod.isIso_split` and
`FormalDimod.isIso_counit`; in place of the subalgebra closed under the coproduct the bialgebra
`CategoryTheory.Quantization.coinvariantBimon`. The antipode is
`FormalLinearMap.exists_seriesAntipode`, and the semiclassical limit is
`FormalDimod.quantBimon_comul_one_ι`. As in their second paper, the map of a morphism `f` of Lie
bialgebras is `U(f)`, constant in `h`. Their proof that it respects the operations writes these as
acyclic functions of the bracket and the cobracket, which is not used; instead, linear maps over `f`
intertwine the two deformed categories (`FormalDimod.isHom_quantQUE`). -/
theorem exists_quantizationFunctor_proved (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (hΦ : Associator.IsDrinfeldAssociator 1 Φ) :
    ∃ (Q : ∀ (g : Type v) [LieRing g] [LieAlgebra k g], LieBialgebra k g → QUEAlgebra k g)
      (map : ∀ (g g' : Type v) [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']
        (B : LieBialgebra k g) (B' : LieBialgebra k g') (f : g →ₗ⁅k⁆ g'),
        TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ B.cobracket =
          B'.cobracket ∘ₗ f.toLinearMap →
        ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g'),
      (∀ (g : Type v) [LieRing g] [LieAlgebra k g] (B : LieBialgebra k g),
        (Q g B).IsQuantization B.cobracket) ∧
      (∀ (g g' : Type v) [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']
        (B : LieBialgebra k g) (B' : LieBialgebra k g') (f : g →ₗ⁅k⁆ g')
        (hf : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ B.cobracket =
          B'.cobracket ∘ₗ f.toLinearMap),
        (Q g B).IsHom (Q g' B') (map g g' B B' f hf) ∧
          ∃ φ : UniversalEnvelopingAlgebra k g →ₐ[k] UniversalEnvelopingAlgebra k g',
            (∀ x : g, φ (UniversalEnvelopingAlgebra.ι k x) =
              UniversalEnvelopingAlgebra.ι k (f x)) ∧
            map g g' B B' f hf 0 = φ.toLinearMap) ∧
      (∀ (g : Type v) [LieRing g] [LieAlgebra k g] (B : LieBialgebra k g)
        (hid : TensorProduct.map (LieHom.id : g →ₗ⁅k⁆ g).toLinearMap
          (LieHom.id : g →ₗ⁅k⁆ g).toLinearMap ∘ₗ B.cobracket =
            B.cobracket ∘ₗ (LieHom.id : g →ₗ⁅k⁆ g).toLinearMap),
        map g g B B LieHom.id hid = (Pi.single 0 LinearMap.id :
          ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g)) ∧
      ∀ (g g' g'' : Type v) [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']
        [LieRing g''] [LieAlgebra k g''] (B : LieBialgebra k g) (B' : LieBialgebra k g')
        (B'' : LieBialgebra k g'') (f : g →ₗ⁅k⁆ g') (f' : g' →ₗ⁅k⁆ g'')
        (hf : TensorProduct.map f.toLinearMap f.toLinearMap ∘ₗ B.cobracket =
          B'.cobracket ∘ₗ f.toLinearMap)
        (hf' : TensorProduct.map f'.toLinearMap f'.toLinearMap ∘ₗ B'.cobracket =
          B''.cobracket ∘ₗ f'.toLinearMap)
        (hff' : TensorProduct.map (f'.comp f).toLinearMap (f'.comp f).toLinearMap ∘ₗ B.cobracket =
          B''.cobracket ∘ₗ (f'.comp f).toLinearMap) (n : ℕ),
        map g g'' B B'' (f'.comp f) hff' n = ∑ p ∈ Finset.antidiagonal n,
          map g' g'' B' B'' f' hf' p.1 ∘ₗ map g g' B B' f hf p.2 := by
  refine ⟨fun g _ _ B => FormalDimod.quantQUE B ⟨Φ, hΦ⟩,
    fun g g' _ _ _ _ B B' f _ => FormalHom.const (envMap f).toLinearMap,
    fun g _ _ B => FormalDimod.isQuantization_quantQUE B ⟨Φ, hΦ⟩,
    fun g g' _ _ _ _ B B' f hf => ⟨FormalDimod.isHom_quantQUE ⟨Φ, hΦ⟩ f hf, envMap f,
      fun x => envMap_ι f x, FormalHom.const_zero _⟩,
    fun g _ _ B _ => ?_, fun g g' g'' _ _ _ _ _ _ B B' B'' f f' _ _ _ n => ?_⟩
  · dsimp only
    rw [FormalDimod.envMap_id, AlgHom.toLinearMap_id, ← FormalLinearMap.seriesConst_eq_const]
    rfl
  · dsimp only
    rw [← FormalHom.comp_apply, FormalHom.const_comp_const, FormalDimod.envMap_comp,
      AlgHom.comp_toLinearMap]

end LieBialgebra

end
