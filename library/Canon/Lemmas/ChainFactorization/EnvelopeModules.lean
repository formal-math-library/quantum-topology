import Canon.Lemmas.ChainFactorization.EnvelopeBifunctors
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LeftModuleActions

/-!
# Actions on an algebra over an ∞-operad and its centre

An algebra over an ∞-operad in a symmetric monoidal ∞-category is a symmetric monoidal functor on
the symmetric monoidal envelope of the ∞-operad.  The actions on such an algebra are the left
modules in the ∞-category of algebras whose underlying algebra it is, and the centres are the final
ones among them (Lurie, *Higher algebra*, 5.3.1.6 and 5.3.1.12).

## Main results

* `ChainFactorization.exists_algebraActions_isEquivalence_leftModules`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
  InfinityCat Opposite FieldTheoryResults.DefectTriple

noncomputable section

namespace ChainFactorization

variable {O V : SSet.{u}} {p : O ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- Actions on an algebra over an ∞-category that splits towards an ∞-operad. -/
theorem exists_algebraActions_isEquivalence_of_split {E : SSet.{u}} {r : E ⟶ NFin.{u}}
    [Quasicategory O] {j : O ⟶ E} {σ : E ⟶ O} {H : E ⊗ Δ[1] ⟶ E} (hq : IsCoCartesianFibration q)
    (h₀ : ι₀ ≫ H = σ ≫ j) (h₁ : ι₁ ≫ H = 𝟙 E) (hj : fst O Δ[1] ≫ j = j ▷ Δ[1] ≫ H)
    (hσ : j ≫ σ = 𝟙 O) (hp : j ≫ r = p)
    (hH : ∀ x, IsCoCartesianEdge r (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (hc : ∀ e, IsCoCartesianEdge r e ↔ IsInertEdgeOver p (σ.app _ e))
    (B : (FunTensor r q : SSet.{u}) _⦋0⦌) :
    ∃ i : (algebraActions r q B : SSet.{u}) ⟶ (fibre (algebraModules.module p q)
        (((MonoidalClosed.pre j).app V).app _ B.1) : SSet.{u}),
      i ≫ Subfunctor.ι _ ≫ algebraModules.bifunctor p q =
          Subfunctor.ι _ ≫ (MonoidalClosed.pre (moduleOperad.ι ⊗ₘ j)).app V ∧
        IsEquivalence i := by
  subst hp
  have : Mono j := SplitMono.mono ⟨σ, hσ⟩
  have hσj : ∀ e : O _⦋1⦌, σ.app _ (j.app _ e) = e := fun e =>
    congrArg (fun f => f.app (op ⦋1⦌) e) hσ
  have hc' : ∀ e : O _⦋1⦌, IsInertEdgeOver (j ≫ r) e ↔ IsCoCartesianEdge r (j.app _ e) :=
    fun e => by rw [hc, hσj]
  obtain ⟨i, hi, hie⟩ := exists_moduleBifunctors_isEquivalence r q j hq B hc' σ H (fst _ _) hj h₀ h₁
    hH fun e he => (hc' _).1 ((hc e).1 he)
  have := hie.2.1
  obtain ⟨Φ, hΦ, hι⟩ := exists_isIso_bifunctor (j ≫ r) hq
  obtain ⟨ψ, hψ, hψi⟩ := exists_isIso_fibre_comp Φ (comp_module hι)
    (((MonoidalClosed.pre j).app V).app _ B.1)
  refine ⟨i ≫ ψ, ?_, hie.comp (isEquivalence_of_isIso ψ)⟩
  rw [← hι, Category.assoc, reassoc_of% hψ, hi]

/-- **Actions on an algebra are left modules in the algebras, and centres are the final ones.**  Let
`B` be an algebra over the ∞-operad `O` in the symmetric monoidal ∞-category `V`.  The ∞-category
`algebraActions` of actions on `B` is equivalent to the fibre over `B` of the left modules
`algebraModules` in the algebras over `O`, and an action makes its algebra a centre of `B`,
`IsCentre`, exactly when its left module is a final object of this fibre (Lurie, *Higher algebra*,
5.3.1.6 and 5.3.1.12). -/
theorem exists_algebraActions_isEquivalence_leftModules (hp : IsInfinityOperad p)
    (hq : IsCoCartesianFibration q) (B : (FunTensor (envelope.proj p) q : SSet.{u}) _⦋0⦌) :
    ∃ i : (algebraActions (envelope.proj p) q B : SSet.{u}) ⟶
        (fibre (algebraModules.module p q)
          (((MonoidalClosed.pre (envelope.incl p)).app V).app _ B.1) : SSet.{u}),
      i ≫ Subfunctor.ι _ ≫ algebraModules.bifunctor p q =
          Subfunctor.ι _ ≫ (MonoidalClosed.pre (moduleOperad.ι ⊗ₘ envelope.incl p)).app V ∧
        IsEquivalence i ∧
        ∀ Z, IsCentre (envelope.proj p) q B Z ↔ IsHomTerminal _ (i.app _ Z) := by
  have := hp.1
  obtain ⟨σ, H, h₀, h₁, hj, hσ, hr, hH, hc⟩ := exists_split_symmetricMonoidalEnvelope hp
  obtain ⟨i, hi, hie⟩ := exists_algebraActions_isEquivalence_of_split hq h₀ h₁ hj hσ hr hH hc B
  exact ⟨i, hi, hie, fun Z => (hie.isHomTerminal_app_iff Z).symm⟩

end ChainFactorization

end
