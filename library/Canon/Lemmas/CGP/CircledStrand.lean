/-
A strand with a circle of framing `∓1` around it that is coloured by a Kirby colour, as a
coloured ribbon graph.
-/
import Canon.Lemmas.CGP.RenormalizedUnique
import Canon.Lemmas.Checks.UnrolledSl2.BlowDown

/-!
# Removing a circle coloured by a Kirby colour from around a strand

Let `β` be a complex number that is not an integer, and let a strand coloured by the module `V_β`
be encircled by an unknot with framing `-1`, coloured by a Kirby colour `Ω_α` of the degree of
`V_β`. The Reshetikhin–Turaev functor sends this ribbon graph to `Δ₋` times the twist of `V_β`.
With framing `+1` it gives `Δ₊` times the inverse of the twist. So in a closed ribbon graph the
circle can be removed: a full twist of the strand the other way compensates for the twist, and
`F'` is multiplied by `Δ₋` or `Δ₊`.

* `CGP.circledMinus V U`, `CGP.circledPlus V U`: the two ribbon graphs.
* `CGP.sum_eval_circled_eq`: their images under the Reshetikhin–Turaev functor.
* `CGP.sum_kirbyColor_circled_eq_mul`: the values of `F'` on closed ribbon graphs of the cube.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2 RibbonDiagramB
open FreeMonoidalCategory (of)

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- A ribbon graph on two strands coloured `V` and `U` with the second strand closed on the right
into a circle. -/
def closeCircle {V U : WeightModuleB r}
    (T : RibbonDiagramB (WeightModuleB r)
      (FreeMonoidalCategory.tensor (of (V, true)) (of (U, true)))
      (FreeMonoidalCategory.tensor (of (V, true)) (of (U, true)))) :
    RibbonDiagramB (WeightModuleB r) (of (V, true)) (of (V, true)) :=
  (RibbonDiagramB.struct (ρ_ (of (V, true))).inv).comp
    (((RibbonDiagramB.id (of (V, true))).tensor (nestedCup (of (U, true)))).comp
      ((RibbonDiagramB.struct (α_ (of (V, true)) (of (U, true)) (of (U, false))).inv).comp
        ((T.tensor (RibbonDiagramB.id (of (U, false)))).comp
          ((RibbonDiagramB.struct (α_ (of (V, true)) (of (U, true)) (of (U, false))).hom).comp
            (((RibbonDiagramB.id (of (V, true))).tensor (nestedCap (of (U, false)))).comp
              (RibbonDiagramB.struct (ρ_ (of (V, true))).hom))))))

/-- A strand coloured `V` in an unknot with framing `-1` coloured `U`. -/
def circledMinus (V U : WeightModuleB r) :
    RibbonDiagramB (WeightModuleB r) (of (V, true)) (of (V, true)) :=
  closeCircle ((RibbonDiagramB.crossing (of (V, true)) (of (U, true))).comp
    ((RibbonDiagramB.crossing (of (U, true)) (of (V, true))).comp
      ((RibbonDiagramB.id (of (V, true))).tensor (RibbonDiagramB.twistInv (of (U, true))))))

/-- A strand coloured `V` in an unknot with framing `+1` coloured `U`, the mirror image of
`circledMinus V U`. -/
def circledPlus (V U : WeightModuleB r) :
    RibbonDiagramB (WeightModuleB r) (of (V, true)) (of (V, true)) :=
  closeCircle ((RibbonDiagramB.crossingInv (of (U, true)) (of (V, true))).comp
    ((RibbonDiagramB.crossingInv (of (V, true)) (of (U, true))).comp
      ((RibbonDiagramB.id (of (V, true))).tensor (RibbonDiagramB.twist (of (U, true))))))

/-- The Reshetikhin–Turaev functor sends a closed strand to a right partial trace. -/
theorem eval_closeCircle {V U : WeightModuleB r}
    (T : RibbonDiagramB (WeightModuleB r)
      (FreeMonoidalCategory.tensor (of (V, true)) (of (U, true)))
      (FreeMonoidalCategory.tensor (of (V, true)) (of (U, true)))) :
    eval (WeightModuleB.twist r) (closeCircle T) =
      ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) U
        (eval (WeightModuleB.twist r) T) := by
  have key (f : V ⊗ U ⟶ V ⊗ U) :
      (ρ_ V).inv ≫ (𝟙 V ⊗ₘ η_ U Uᘁ) ≫ (α_ V U Uᘁ).inv ≫ (f ⊗ₘ 𝟙 Uᘁ) ≫ (α_ V U Uᘁ).hom ≫
        (𝟙 V ⊗ₘ (((WeightModuleB.twist r).hom.app U ⊗ₘ 𝟙 Uᘁ) ≫ (β_ U Uᘁ).hom ≫ ε_ U Uᘁ)) ≫
          (ρ_ V).hom = ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) U f := by
    simp only [id_tensorHom, tensorHom_id]
    rfl
  exact key (eval (WeightModuleB.twist r) T)

/-- The image of a strand in an unknot with framing `-1`. -/
theorem eval_circledMinus (V U : WeightModuleB r) :
    eval (WeightModuleB.twist r) (circledMinus V U) = Checks.UnrolledSl2.circleMinus V U := by
  rw [circledMinus, eval_closeCircle, Checks.UnrolledSl2.circleMinus, ← id_tensorHom]
  rfl

/-- The image of a strand in an unknot with framing `+1`. -/
theorem eval_circledPlus (V U : WeightModuleB r) :
    eval (WeightModuleB.twist r) (circledPlus V U) = Checks.UnrolledSl2.circlePlus V U := by
  rw [circledPlus, eval_closeCircle, Checks.UnrolledSl2.circlePlus, ← id_tensorHom]
  rfl

/-- **The constants `Δ₋` and `Δ₊`.** Let `β` be no integer and let `Ω_α` be a Kirby colour of the
degree of `V_β`. A strand coloured `V_β` in an unknot with framing `-1` coloured `Ω_α` is `Δ₋` times
the twist of `V_β`, and with framing `+1` it is `Δ₊` times the inverse of the twist. -/
theorem sum_eval_circled_eq {α β : ℂ} (hβ : ∀ n : ℤ, β ≠ n)
    (hα : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) (typicalModule r β)) :
    ((kirbyColor r α).sum fun U d =>
        d • eval (WeightModuleB.twist r) (circledMinus (typicalModule r β) U)) =
      deltaMinus r • (WeightModuleB.twist r).hom.app (typicalModule r β) ∧
    ((kirbyColor r α).sum fun U d =>
        d • eval (WeightModuleB.twist r) (circledPlus (typicalModule r β) U)) =
      deltaPlus r • (WeightModuleB.twist r).inv.app (typicalModule r β) := by
  have hα' : ∀ n : ℤ, α ≠ n := by
    rintro n rfl
    obtain ⟨m, hm⟩ := WeightModuleB.exists_eq_of_hasDegree_typicalModule hα
    exact hβ (n + (1 - r + 2 * m)) (by rw [hm]; push_cast; ring)
  have : Nonempty (Fin r) := ⟨0⟩
  have : Nontrivial (typicalModule r β).obj.V := inferInstanceAs (Nontrivial (Fin r → ℂ))
  simp only [eval_circledMinus, eval_circledPlus]
  exact ⟨(Checks.UnrolledSl2.sum_circleMinus_eq_smul_iff hα' hα _).2 rfl,
    (Checks.UnrolledSl2.sum_circlePlus_eq_smul_iff hα' hα _).2 rfl⟩

/-- The value of `F'` on a closed ribbon graph, computed by cutting it at a projective colour. -/
theorem trace_eval_eq_of_isPresentedBy
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) {V : WeightModuleB r} (hV : isProjective (WeightModuleB r) V)
    {T : RibbonDiagramB (WeightModuleB r) (of (V, true))
      (of (V, true))} {Λ : ClosedDiagram r}
    (hΛ : Λ.IsPresentedBy (closure T)) {x : ℂ} (hx : IsRenormalizedValue r Λ x) :
    t ⟨V, hV⟩ (eval (WeightModuleB.twist r) T) = x := by
  obtain ⟨-, t', ht', E, hE, hval⟩ := hx
  exact eq_of_isRenormalizedValue_of_isotopic ht ht'
    (isotopicB_of_isPresentedBy (Relation.EqvGen.refl _) hΛ hE)
    ⟨ht.1, V, hV, T, IsotopicB.refl _, rfl⟩ hval

/-- **Removing a circle.** Let a closed ribbon graph of the cube be cut open at a strand coloured
`V_β`, `β` no integer, into the graph `T`, and let `y` be its value of `F'`. Tie into this strand an
unknot with framing `-1` around it and a full twist that is the inverse of the twist, and colour the
unknot by a Kirby colour of the degree of `V_β`: then `F'` has the value `Δ₋ y`. With framing `+1`
and the other full twist it has the value `Δ₊ y`. -/
theorem sum_kirbyColor_circled_eq_mul {α β : ℂ} (hβ : ∀ n : ℤ, β ≠ n)
    (hα : WeightModuleB.hasDegree r (QuotientAddGroup.mk α) (typicalModule r β))
    {T : RibbonDiagramB (WeightModuleB r) (of (typicalModule r β, true))
      (of (typicalModule r β, true))}
    {Λ : ClosedDiagram r} (hΛ : Λ.IsPresentedBy (closure T)) {y : ℂ}
    (hy : IsRenormalizedValue r Λ y) {Λ' : WeightModuleB r → ClosedDiagram r}
    {x : WeightModuleB r → ℂ}
    (hx : ∀ U ∈ (kirbyColor r α).support, IsRenormalizedValue r (Λ' U) (x U)) :
    ((∀ U ∈ (kirbyColor r α).support, (Λ' U).IsPresentedBy (closure (T.comp
        ((circledMinus (typicalModule r β) U).comp
          (RibbonDiagramB.twistInv (of (typicalModule r β, true))))))) →
      ((kirbyColor r α).sum fun U d => d * x U) = deltaMinus r * y) ∧
    ((∀ U ∈ (kirbyColor r α).support, (Λ' U).IsPresentedBy (closure (T.comp
        ((circledPlus (typicalModule r β) U).comp
          (RibbonDiagramB.twist (of (typicalModule r β, true))))))) →
      ((kirbyColor r α).sum fun U d => d * x U) = deltaPlus r * y) := by
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  have hV : isProjective (WeightModuleB r) (typicalModule r β) :=
    WeightModuleB.projective_typicalModule (Or.inl hβ)
  have key (τ : (typicalModule r β ⟶ typicalModule r β) →ₗ[ℂ] ℂ)
      (e : typicalModule r β ⟶ typicalModule r β) (he : τ e = y)
      (f : WeightModuleB r → (typicalModule r β ⟶ typicalModule r β)) (c : ℂ)
      (g : typicalModule r β ≅ typicalModule r β)
      (hf : ((kirbyColor r α).sum fun U d => d • f U) = c • g.hom)
      (hx' : ∀ U ∈ (kirbyColor r α).support, τ (e ≫ f U ≫ g.inv) = x U) :
      ((kirbyColor r α).sum fun U d => d * x U) = c * y := by
    have h := congrArg (τ ∘ₗ Linear.leftComp ℂ _ e ∘ₗ Linear.rightComp ℂ _ g.inv) hf
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.comp_apply, Linear.leftComp_apply,
      Linear.rightComp_apply, smul_eq_mul, Iso.hom_inv_id, Category.comp_id, he] at h
    rw [← h]
    exact Finset.sum_congr rfl fun U hU => by rw [hx' U hU]
  have hT := trace_eval_eq_of_isPresentedBy ht hV hΛ hy
  obtain ⟨hminus, hplus⟩ := sum_eval_circled_eq hβ hα
  exact ⟨fun h => key (t ⟨_, hV⟩) _ hT _ _ ((WeightModuleB.twist r).app _) hminus fun U hU =>
      trace_eval_eq_of_isPresentedBy ht hV (h U hU) (hx U hU),
    fun h => key (t ⟨_, hV⟩) _ hT _ _ ((WeightModuleB.twist r).symm.app _) hplus fun U hU =>
      trace_eval_eq_of_isPresentedBy ht hV (h U hU) (hx U hU)⟩

end CGP
