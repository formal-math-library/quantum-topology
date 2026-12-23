import Canon.KZ.MalcevIso.Statements
import Canon.Lemmas.FurtherTheory.FilteredLieIso
import Canon.Lemmas.KZ.LoopHolonomyEnveloping
import Canon.Lemmas.KZ.LoopHolonomyGroupLike
import Canon.Lemmas.StatementNotions.CompleteHopf.GroupAlgebra
import Canon.Lemmas.StatementNotions.CompleteHopf.Transport
import Canon.Lemmas.StatementNotions.FlatOneForm.KnizhnikZamolodchikov

/-!
# Proof of Kohno's theorem on the Malcev completion of the pure braid group

The parts of the Drinfeld–Kohno Lie algebra embed in the spaces of chord diagrams, the holonomy
series of piecewise smooth loops is the holonomy of their classes, and the completed holonomy is
the isomorphism of complete Hopf algebras onto the completed enveloping algebra.
-/

noncomputable section

namespace KZ

open ChordDiagram DrinfeldKohnoLieAlgebra Group

section Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Drinfeld–Kohno Lie algebra embeds in its enveloping algebra. -/
theorem enveloping_ι_injective (n : ℕ) :
    Function.Injective (UniversalEnvelopingAlgebra.ι ℂ (L := DrinfeldKohnoLieAlgebra ℂ n)) :=
  fun a b h => toChords_injective ℂ (by
    rw [← UniversalEnvelopingAlgebra.lift_ι_apply ℂ (toChords ℂ n) a, h,
      UniversalEnvelopingAlgebra.lift_ι_apply])

/-- The embedding in the enveloping algebra respects the degrees. -/
theorem ι_mem_envelopingPart (n d : ℕ) {a : DrinfeldKohnoLieAlgebra ℂ n}
    (ha : a ∈ gradedPart ℂ n d) : UniversalEnvelopingAlgebra.ι ℂ a ∈ envelopingPart ℂ n d :=
  chordsEquiv_mem_iff.1 (by
    rw [chordsEquiv, AlgEquiv.coe_ofBijective, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact toChords_mem_gradedPart ℂ ha)

end Enveloping

attribute [local instance 10000] NormedField.toNormedCommRing InnerProductSpace.toNormedSpace
  Pi.normedSpace

/-- **Kohno's theorem**: the completed holonomy is an isomorphism of complete Hopf algebras.

Route: flatness by the relations of the chords (`KZ.lie_form_eq_zero`, `KZ.exists_log_primitive`,
`StatementNotions.isFlatOneForm_knizhnikZamolodchikov`); homotopy invariance and the loop product by
transport of piecewise smooth loops (`KZ.holonomySeries_eq_envelopingHolonomy`,
`KZ.exists_isPiecewiseSmooth_representative`); group-likeness by
`KZ.completedComul_envelopingHolonomy`. The source quotes Kohno, who reads the Malcev Lie algebra
from a minimal model of the complement, with results of Sullivan, Brieskorn, Deligne and Morgan.
Departing from this, and without these results, the completed isomorphism comes from the braid side:
the holonomy is a universal finite type invariant of pure braids (`KZ.exists_pureHolonomy`, through
the Magnus expansion), hence detects each power of the augmentation ideal
(`KZ.lin_loopHolonomy_mem_degreeGE_iff`) and gives a bijection that respects the filtrations and the
comultiplications (`KZ.exists_completedHopfEquiv`). The Hopf structure of the completed group
algebra (`StatementNotions.exists_completeHopfAlgebra_groupAlgebra`) is carried over by it
(`StatementNotions.CompleteHopfAlgebra.exists_isIso`), and the Malcev elements are read in `t_n`
by `FurtherTheory.exists_isFilteredLieIso`. -/
theorem exists_holonomyHom_completion_iso_proved (n : ℕ) (hn : 2 ≤ n)
    (p : TopCat.configurationSpace (Fin n) ℂ) :
    (∀ m, FiniteDimensional ℂ (gradedPart ℂ n m)) ∧
    (∃ ω : {q : Fin n → ℂ // ∀ i j, i ≠ j → q i ≠ q j} → (Fin n → ℂ) →
        DrinfeldKohnoLieAlgebra ℂ n,
      (∀ z u, ω z u = ∑ a : {a : Fin n × Fin n // a.1 < a.2},
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          KnizhnikZamolodchikov.oneForm a.1.1 a.1.2 a.2.ne z u) • gen ℂ a.1.1 a.1.2 a.2.ne) ∧
      StatementNotions.IsFlatOneForm ℂ ω ∧
      ∀ z, (∀ u v, ⁅ω z u, ω z v⁆ = 0) ∧
        ∀ (i j : Fin n) (h : i < j), ∃ F : (Fin n → ℂ) → ℂ,
          ∀ᶠ w : {q : Fin n → ℂ // ∀ i j, i ≠ j → q i ≠ q j} in nhds z,
            HasFDerivAt F (KnizhnikZamolodchikov.oneForm i j h.ne w) w.1) ∧
    ∃ (H : StatementNotions.CompleteHopfAlgebra
          (GroupAlgebraCompletion.filtration ℂ
            (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ)
          (GroupAlgebraCompletion.filtration ℂ _) (GroupAlgebraCompletion.includeLeft ℂ _)
          (GroupAlgebraCompletion.includeRight ℂ _) (GroupAlgebraCompletion.comul ℂ _))
        (H' : StatementNotions.CompleteHopfAlgebra (GradedCompletion.degreeGE (envelopingPart ℂ n))
          (GradedCompletion.degreeGE (squarePart ℂ n)) (completedIncludeLeft ℂ n)
          (completedIncludeRight ℂ n) (completedComul ℂ n))
        (ρ : (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →*
          (GradedCompletion (envelopingPart ℂ n))ˣ),
      (∀ γ : Path p p, IsPiecewiseSmooth (fun t => (γ.extend t).1) 0 1 →
        (ρ (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
          GradedCompletion (envelopingPart ℂ n)) = holonomySeries n fun t => (γ.extend t).1) ∧
      (∀ ρ' : (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →*
          (GradedCompletion (envelopingPart ℂ n))ˣ,
        (∀ γ : Path p p, IsPiecewiseSmooth (fun t => (γ.extend t).1) 0 1 →
          (ρ' (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) :
            GradedCompletion (envelopingPart ℂ n)) = holonomySeries n fun t => (γ.extend t).1) →
        ρ' = ρ) ∧
      (∀ g, FurtherTheory.IsGroupLike H' (ρ g : GradedCompletion (envelopingPart ℂ n))) ∧
      ∃ ρhat : GroupAlgebraCompletion ℂ
            (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
          GradedCompletion (envelopingPart ℂ n),
        (∀ m, ∃ l, ∀ x ∈ GroupAlgebraCompletion.filtration ℂ _ l,
          ρhat x ∈ GradedCompletion.degreeGE (envelopingPart ℂ n) m) ∧
        (∀ g, ρhat (GroupAlgebraCompletion.of ℂ _ (MonoidAlgebra.of ℂ _ g)) = ρ g) ∧
        (∀ φ : GroupAlgebraCompletion ℂ
              (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
            GradedCompletion (envelopingPart ℂ n),
          (∀ m, ∃ l, ∀ x ∈ GroupAlgebraCompletion.filtration ℂ _ l,
            φ x ∈ GradedCompletion.degreeGE (envelopingPart ℂ n) m) →
          (∀ g, φ (GroupAlgebraCompletion.of ℂ _ (MonoidAlgebra.of ℂ _ g)) = ρ g) → φ = ρhat) ∧
        H.IsIso H' ρhat ∧
        (∀ m, (GroupAlgebraCompletion.filtration ℂ _ m).map ρhat.toLinearMap =
          GradedCompletion.degreeGE (envelopingPart ℂ n) m) ∧
        ∃ e : GroupAlgebraCompletion.malcevLie ℂ
              (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ ≃ₗ[ℂ]
            GradedCompletion.space (gradedPart ℂ n),
          FurtherTheory.IsFilteredLieIso (fun m => (GroupAlgebraCompletion.filtration ℂ _ m).comap
            (SMulMemClass.subtype (GroupAlgebraCompletion.malcevLie ℂ _))) (gradedPart ℂ n) e ∧
          ∀ x d, GradedCompletion.component (envelopingPart ℂ n) d (ρhat x.1) =
            UniversalEnvelopingAlgebra.ι ℂ ((e x).1 d) := by
  obtain ⟨e, e₂, he, hfil, hfil₂, hc, hl, hr, hmal, huniq⟩ := exists_completedHopfEquiv p
  obtain ⟨H, hε, -⟩ := StatementNotions.exists_completeHopfAlgebra_groupAlgebra ℂ (LoopGroup p)
  obtain ⟨H', hH'⟩ := H.exists_isIso e e₂ (fun m z => hfil z m) (fun m z => hfil₂ z m)
    (fun z => (hl z).symm) (fun z => (hr z).symm) fun z => (hc z).symm
  refine ⟨finiteDimensional_gradedPart ℂ n,
    ⟨_, fun _ _ => rfl, StatementNotions.isFlatOneForm_knizhnikZamolodchikov fun _ _ => rfl,
      fun z => ⟨lie_form_eq_zero z, fun i j h => exists_log_primitive z h.ne⟩⟩,
    H, H', (envelopingHolonomy p).toHomUnits, fun γ hγ => ?_, fun ρ' hρ' => ?_,
    fun g => ⟨?_, completedComul_envelopingHolonomy g⟩,
    e.toAlgHom, fun m => ⟨m, fun x hx => (hfil x m).2 hx⟩, fun g => ?_, fun φ hφ hφg => ?_, hH',
    fun m => ?_, FurtherTheory.exists_isFilteredLieIso (enveloping_ι_injective n)
      (fun d _ ha => ι_mem_envelopingPart n d ha) e.bijective hfil hmal⟩
  · exact (holonomySeries_eq_envelopingHolonomy γ hγ).symm
  · refine MonoidHom.ext fun g => Units.ext ?_
    obtain ⟨γ, hγ, rfl⟩ := exists_isPiecewiseSmooth_representative g
    exact (hρ' γ hγ).trans (holonomySeries_eq_envelopingHolonomy γ hγ)
  · exact (congrArg H'.counit (he g)).symm.trans ((DFunLike.congr_fun hH'.2.2.1 _).trans (hε g))
  · exact he g
  · refine AlgHom.ext fun z => sub_eq_zero.1 (GradedCompletion.ext fun d => ?_)
    obtain ⟨l, hl'⟩ := hφ (d + 1)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      (GroupAlgebraCompletion.proj ℂ _ (max l (d + 1)) z)
    have hza : ∀ j ≤ max l (d + 1), z - GroupAlgebraCompletion.of ℂ _ a ∈
        GroupAlgebraCompletion.filtration ℂ _ j := fun j hj => by
      change GroupAlgebraCompletion.proj ℂ _ j (z - _) = 0
      rw [map_sub, GroupAlgebraCompletion.proj_eq_of_le hj ha.symm]
      exact sub_self _
    have hof : φ (GroupAlgebraCompletion.of ℂ _ a) = e (GroupAlgebraCompletion.of ℂ _ a) := by
      clear ha hza
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b c hb hc => simp only [map_add, hb, hc]
      | single g r =>
        rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.of ℂ _ g by simp, map_smul,
          map_smul, map_smul, hφg, MonoidAlgebra.of_apply, he]
        rfl
    have h1 := sub_mem (hl' _ (hza l (le_max_left _ _)))
      ((hfil _ (d + 1)).2 (hza (d + 1) (le_max_right _ _)))
    rw [map_sub, map_sub, hof, sub_sub_sub_cancel_right] at h1
    rw [map_zero]
    exact GradedCompletion.mem_degreeGE.1 h1 d (Nat.lt_succ_self d)
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z hz => ?_) fun y hy => ?_
  · exact (hfil z m).2 hz
  · exact ⟨e.symm y, (hfil _ m).1 (by simpa using hy), e.apply_symm_apply y⟩

end KZ
