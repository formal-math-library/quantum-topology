import Canon.Bridge.Proofs.InfinityCat.BarContraction.Section
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Balanced
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# The bar construction with a regular module is contractible

For a monoidal functor `f : A ⟶ B` let `P` be an exterior product of the identity of `B` and `f`
on the bar construction of `B`, as right tensored over `A`, and of `A`, as tensored over itself.
The bar construction is contracted by its extra degeneracy: there are a map `σ` from the
underlying infinity-category of `B` into the fibre over `[0]` with `σ ≫ P` equivalent to the
identity and transformations with coCartesian components from one endomorphism to the identity,
over leaving out the last vertex, and to `P ≫ σ`, over the last vertex.  The marked entries of
`σ` are the given object in `B` and the unit in `A`.

See more: Lurie, *Higher algebra*, Proposition 4.4.3.16.

## Main results

* `InfinityCat.functorBar.exists_contraction`: the contraction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A contraction moves along a span of trivial fibrations over the base and an equivalence. -/
private theorem contraction_of_span {T R Z P U : SSet.{u}} {D : Type u} [Category.{0} D]
    [Quasicategory R] [Quasicategory Z] {π : T ⟶ P} {Ψ : T ⟶ R} (hπ : trivialFibrations π)
    (hΨ : trivialFibrations Ψ) {bb : P ⟶ nerve D} {q : R ⟶ nerve D} (hbase : π ≫ bb = Ψ ≫ q)
    {s : (nerve D) _⦋0⦌} {μ' : R ⟶ Z} {σ' : Z ⟶ R} {u : Z ⟶ U} {v : U ⟶ Z} [Quasicategory U]
    (huv : AreNaturallyEquivalent (𝟙 Z) (u ≫ v)) (hvu : AreNaturallyEquivalent (v ≫ u) (𝟙 U))
    (hσb : σ' ≫ q = SSet.const s) (hσμ : AreNaturallyEquivalent (σ' ≫ μ') (𝟙 Z))
    {μ : P ⟶ U} (hμ : AreNaturallyEquivalent (Ψ ≫ μ' ≫ u) (π ≫ μ))
    {H₁ H₂ : nerve D ⊗ Δ[1] ⟶ nerve D} (hH₂ : ι₁ ≫ H₂ = SSet.const s)
    (hH₁ : ι₁ ≫ H₁ = 𝟙 _) {k₁ k₂ : R ⊗ Δ[1] ⟶ R} (hk : ι₀ ≫ k₁ = ι₀ ≫ k₂)
    (hk₁ : ι₁ ≫ k₁ = 𝟙 _) (hk₂ : ι₁ ≫ k₂ = μ' ≫ σ') (hk₁q : k₁ ≫ q = q ▷ Δ[1] ≫ H₁)
    (hk₂q : k₂ ≫ q = q ▷ Δ[1] ≫ H₂)
    (hk₁c : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ k₁)))
    (hk₂c : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ k₂))) :
    ∃ (σ : U ⟶ P) (h₁ h₂ : P ⊗ Δ[1] ⟶ P), σ ≫ bb = SSet.const s ∧
      AreNaturallyEquivalent (σ ≫ μ) (𝟙 _) ∧
      ι₀ ≫ h₁ = ι₀ ≫ h₂ ∧ ι₁ ≫ h₁ = 𝟙 _ ∧ ι₁ ≫ h₂ = μ ≫ σ ∧
      h₁ ≫ bb = bb ▷ Δ[1] ≫ H₁ ∧ h₂ ≫ bb = bb ▷ Δ[1] ≫ H₂ ∧
      (∀ v, IsCoCartesianEdge bb (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁))) ∧
      (∀ v, IsCoCartesianEdge bb (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂))) ∧
      ∃ k : U ⟶ T, k ≫ π = σ ∧ k ≫ Ψ = v ≫ σ' := by
  have := quasicategory_of_trivialFibrations hΨ
  have : Quasicategory P := quasicategory_target_of_trivialFibrations hπ
  have hbb : InnerFibration bb := innerFibration_of_quasicategory_nerve bb
  let sπ := trivialFibrationSection hπ
  let sΨ := trivialFibrationSection hΨ
  let a : P ⟶ R := sπ ≫ Ψ
  let b : R ⟶ P := sΨ ≫ π
  have haq : a ≫ q = bb := by
    simp only [a, sπ, Category.assoc, ← hbase, trivialFibrationSection_comp_assoc]
  have hbq : b ≫ bb = q := by
    simp only [b, sΨ, Category.assoc, hbase, trivialFibrationSection_comp_assoc]
  have hb : ∀ {e : R _⦋1⦌}, IsCoCartesianEdge q e → IsCoCartesianEdge bb (b.app _ e) := fun he => by
    refine (isCoCartesianEdge_comp_iff_of_rlp hπ bb _).1 ?_
    rw [hbase]
    refine (isCoCartesianEdge_comp_iff_of_rlp hΨ q _).2 ?_
    change IsCoCartesianEdge q ((sΨ ≫ Ψ).app _ _)
    rwa [trivialFibrationSection_comp]
  have hmove : ∀ {k : R ⊗ Δ[1] ⟶ R} {H : nerve D ⊗ Δ[1] ⟶ nerve D}, k ≫ q = q ▷ Δ[1] ≫ H →
      (∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ k))) →
      (a ▷ Δ[1] ≫ k ≫ b) ≫ bb = bb ▷ Δ[1] ≫ H ∧ ∀ v, IsCoCartesianEdge bb
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ a ▷ Δ[1] ≫ k ≫ b)) :=
    fun {k H} hkq hkc => ⟨by
      rw [Category.assoc, Category.assoc, hbq, hkq, ← comp_whiskerRight_assoc, haq], fun v => by
      rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact hb (hkc _)⟩
  obtain ⟨hq₁, hc₁⟩ := hmove hk₁q hk₁c
  obtain ⟨hq₂, hc₂⟩ := hmove hk₂q hk₂c
  have hinv : ∀ {c : P ⊗ Δ[1] ⟶ P}, IsInvertibleTransformation c → ∀ v, IsCoCartesianEdge bb
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ c)) := fun {c} hc v =>
    isCoCartesianEdge_of_isInvertibleEdge hbb (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1 (hc v))
  -- the first end
  obtain ⟨η, η₀, η₁, ηq, ηi⟩ := exists_invertibleTransformation_of_comp_eq hΨ
    (f := Ψ ≫ sΨ) (g := 𝟙 T) (by simp [sΨ])
  obtain ⟨h₁, h₁₀, h₁₁, h₁q, h₁c⟩ := exists_coCartesian_composite hbb (a ▷ Δ[1] ≫ k₁ ≫ b)
    (sπ ▷ Δ[1] ≫ η ≫ π)
    (by
      rw [ι₁_comp_assoc, reassoc_of% hk₁, ι₀_comp_assoc, reassoc_of% η₀]
      simp only [a, b, Category.assoc])
    (by
      rw [hq₁, ι₁_comp_assoc, hH₁, Category.comp_id, Category.assoc, Category.assoc, hbase,
        reassoc_of% ηq, whiskerRight_fst_assoc]
      simp only [sΨ, sπ, trivialFibrationSection_comp_assoc]
      rw [← hbase, trivialFibrationSection_comp_assoc])
    hc₁ (hinv fun v => by
      rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      refine isInvertibleEdge_of_edge_eq ?_ ((ηi (sπ.app _ v)).map π)
      rfl)
  -- the second end
  have e₂ : AreNaturallyEquivalent (Ψ ≫ μ') (π ≫ μ ≫ v) := by
    have e := huv.comp_left (Ψ ≫ μ')
    have e' := hμ.comp_right v
    simp only [Category.assoc, Category.comp_id] at e e'
    exact e.trans e'
  obtain ⟨ζ, ζ₀, ζ₁, ζi⟩ := e₂
  obtain ⟨h₂, h₂₀, h₂₁, h₂q, h₂c⟩ := exists_coCartesian_composite hbb (a ▷ Δ[1] ≫ k₂ ≫ b)
    (sπ ▷ Δ[1] ≫ ζ ≫ σ' ≫ b)
    (by
      rw [ι₁_comp_assoc, reassoc_of% hk₂, ι₀_comp_assoc, reassoc_of% ζ₀]
      simp only [a, Category.assoc])
    (by
      rw [hq₂, ι₁_comp_assoc, hH₂, comp_const]
      simp only [Category.assoc, hbq, hσb, comp_const])
    hc₂ (hinv fun v => by
      rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      refine isInvertibleEdge_of_edge_eq ?_ ((ζi (sπ.app _ v)).map (σ' ≫ b))
      rfl)
  refine ⟨v ≫ σ' ≫ b, h₁, h₂, by simp only [Category.assoc, hbq, hσb, comp_const], ?_, ?_, ?_, ?_,
    h₁q.trans hq₁, h₂q.trans hq₂, h₁c, h₂c, v ≫ σ' ≫ sΨ, by simp only [b, Category.assoc], by
      simp only [sΨ, Category.assoc, trivialFibrationSection_comp, Category.comp_id]⟩
  · have hππ : AreNaturallyEquivalent (π ≫ sπ) (𝟙 _) :=
      areNaturallyEquivalent_of_comp_eq hπ (by simp [sπ])
    have f₁ := (hππ.comp_left (v ≫ σ' ≫ sΨ)).comp_right (Ψ ≫ μ' ≫ u)
    have f₂ := (hμ.comp_left (v ≫ σ' ≫ sΨ ≫ π ≫ sπ))
    have f₃ := (hσμ.comp_left v).comp_right u
    simp only [sΨ, sπ, b, Category.assoc, Category.comp_id,
      trivialFibrationSection_comp_assoc] at f₁ f₂ f₃ ⊢
    exact f₂.symm.trans (f₁.trans (f₃.trans hvu))
  · rw [h₁₀, h₂₀, ι₀_comp_assoc, ι₀_comp_assoc, reassoc_of% hk]
  · rw [h₁₁, ι₁_comp_assoc, reassoc_of% η₁]
    simp [sπ]
  · rw [h₂₁, ι₁_comp_assoc, reassoc_of% ζ₁]
    simp [sπ]

namespace functorBar

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- The marked entry in `B` of a map into the fibre over `[0]`. -/
private theorem barEnds_fst_source (hf : f ≫ qB = p) {U : SSet.{u}}
    (σ₀ : U ⟶ fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A))) (NDelta.pt fun _ => ⦋0⦌)) :
    (σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ fst _ _ ≫
        fibreMapTo (rightModuleOfFunctor.source qB f) (rightModuleOfFunctor.source_comp hf)
          (NDelta.addMarkedFirst_pt 0)) ≫ (fibre _ _).ι =
      (σ₀ ≫ (fibre _ _).ι) ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.source qB f := by
  simp only [Category.assoc, fibreMapTo_ι]
  exact congrArg (σ₀ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (lift_fst _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _)))))

/-- The marked entry in `A` of a map into the fibre over `[0]`. -/
private theorem barEnds_snd_source {U : SSet.{u}}
    (σ₀ : U ⟶ fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A))) (NDelta.pt fun _ => ⦋0⦌)) :
    (σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ snd _ _ ≫
        leftModuleOfFunctor.fibreSource (Category.id_comp p) 0) ≫ (fibre _ _).ι =
      (σ₀ ≫ (fibre _ _).ι) ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source p (𝟙 A) := by
  simp only [Category.assoc, fibreMapTo_ι]
  exact congrArg (σ₀ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (lift_snd _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _)))))

/-- **The contraction of the bar construction with a regular module.** -/
theorem exists_contraction (hp : IsDeltaMonoidal 1 p) (hB : IsDeltaMonoidal 1 qB)
    (hf : IsMonoidalFunctor p qB f)
    {P : functorBar qB p f (𝟙 A) ⟶ (deltaUnderlying 1 qB : SSet.{u})}
    (hP : IsExteriorProduct qB p qB f (𝟙 A) (𝟙 B) f p P) :
    let bb := barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra p (𝟙 A))
    ∃ (σ : (deltaUnderlying 1 qB : SSet.{u}) ⟶ functorBar qB p f (𝟙 A))
      (h₁ h₂ : functorBar qB p f (𝟙 A) ⊗ Δ[1] ⟶ functorBar qB p f (𝟙 A)),
      σ ≫ bb = SSet.const (NDelta.pt fun _ => ⦋0⦌) ∧ AreNaturallyEquivalent (σ ≫ P) (𝟙 _) ∧
      ι₀ ≫ h₁ = ι₀ ≫ h₂ ∧ ι₁ ≫ h₁ = 𝟙 _ ∧ ι₁ ≫ h₂ = P ≫ σ ∧
      h₁ ≫ bb = bb ▷ Δ[1] ≫ nerveHomotopy
        (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _) ∧
      h₂ ≫ bb = bb ▷ Δ[1] ≫ nerveHomotopy DeltaN.lastVertex ∧
      (∀ v, IsCoCartesianEdge bb (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁))) ∧
      (∀ v, IsCoCartesianEdge bb (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂))) ∧
      ∃ σ₀ : (deltaUnderlying 1 qB : SSet.{u}) ⟶ fibre bb (NDelta.pt fun _ => ⦋0⦌),
        σ₀ ≫ (fibre bb (NDelta.pt fun _ => ⦋0⦌)).ι = σ ∧
        AreNaturallyEquivalent (σ₀ ≫ barEnds p (rightModuleOfFunctor.toAlgebra qB f)
          (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ fst _ _ ≫
            fibreMapTo (rightModuleOfFunctor.source qB f) (rightModuleOfFunctor.source_comp hf.1)
              (NDelta.addMarkedFirst_pt 0)) (𝟙 _) ∧
        ∃ a₀, IsMonoidalUnit p a₀ ∧ AreNaturallyEquivalent (σ₀ ≫
          barEnds p (rightModuleOfFunctor.toAlgebra qB f)
            (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ≫ snd _ _ ≫
              leftModuleOfFunctor.fibreSource (Category.id_comp p) 0) (SSet.const a₀) := by
  intro bb
  have hc := hB.isCoCartesianFibration
  have hpc := hp.isCoCartesianFibration
  obtain ⟨β, hβ⟩ := exteriorSquares.exists_barPairs hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
  let pR := rightModuleOfFunctor.toAlgebra qB f ≫ p
  have hR : IsCoCartesianFibration pR := hf.isCoCartesianFibration_rightModule hpc hc
  obtain ⟨μ', h, σ', s, ⟨hhp, hhc, hh₀, hh₁⟩, hsp, hsc, hs₀, hσ, hσb⟩ :=
    hR.exists_transports (F := DeltaN.addMarked.{u}.op) DeltaN.lastVertex DeltaN.toPoint
  have hπ : trivialFibrations (pullback.fst β (exteriorSquares.toPairs hc)) := fun _ _ i hi =>
    have := exteriorSquares.rlp_toPairs hB i hi
    (IsPullback.of_hasPullback β (exteriorSquares.toPairs hc)).flip.hasLiftingProperty i
  have := hR.1
  have : InnerFibration (pullback.snd pR (nerveMap DeltaN.addMarked.{u}.op)) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback pR _) InnerFibration.mem⟩
  have : Quasicategory (pullback pR (nerveMap DeltaN.addMarked.{u}.op)) :=
    quasicategory_of_innerFibration (pullback.snd pR (nerveMap DeltaN.addMarked.{u}.op))
  obtain ⟨hQ₀, hQB, v, huv, hvu⟩ := rightModuleOfFunctor.isEquivalence_fibreSource hp hB hf
  have : Quasicategory (deltaUnderlying 1 qB : SSet.{u}) := hQB
  obtain ⟨k₁, k₂, hk, hk₁, hk₂, hk₁q, hk₂q, hk₁c, hk₂c⟩ := hR.exists_contraction_homotopies
    (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _) DeltaN.mergeLast
    DeltaN.mergeLast_skipMarked DeltaN.mergeLast_lastVertex hhp hhc hh₀ hh₁ hsp hsc hs₀ hσ hσb
  obtain ⟨σ₁, h₁, h₂, hσ₁, hσP, h₀, h₁₁, h₂₁, hq₁, hq₂, hc₁, hc₂, k, hkπ, hkΨ⟩ :=
    contraction_of_span hπ (rlp_shift hβ hc hf hpc) (shift_snd hβ hc).symm huv hvu hσb
    (hR.areNaturallyEquivalent_section_transport DeltaN.toPoint_lastVertex hhp hhc hh₀ hh₁ hsp hsc
      hs₀ hσ hσb)
    (areNaturallyEquivalent_transport hB hf hpc hβ hhp hhc hh₀ hh₁ hP)
    ((ι₁_nerveHomotopy _).trans (nerveMap_const _)) ((ι₁_nerveHomotopy _).trans rfl)
    hk hk₁ hk₂ hk₁q hk₂q hk₁c hk₂c
  let σ₀ : (deltaUnderlying 1 qB : SSet.{u}) ⟶ fibre bb (NDelta.pt fun _ => ⦋0⦌) :=
    Subcomplex.lift σ₁ (range_le_fibre bb _ σ₁ hσ₁)
  have hσ₀ : σ₀ ≫ (fibre bb (NDelta.pt fun _ => ⦋0⦌)).ι = σ₁ := Subcomplex.lift_ι _ _
  refine ⟨σ₁, h₁, h₂, hσ₁, hσP, h₀, h₁₁, h₂₁, hq₁, hq₂, hc₁, hc₂, σ₀, hσ₀, ?_, ?_⟩
  · have : Quasicategory (fibre qB (NDelta.pt fun _ => ⦋0 + 1⦌) : SSet.{u}) := hQB
    exact (areNaturallyEquivalent_section_fst hc hf hβ hsp hsc hs₀ hσ hσb hkΨ hpc
      ((barEnds_fst_source hf.1 σ₀).trans ((congrArg (· ≫ _) (hσ₀.trans hkπ.symm)).trans
        (Category.assoc _ _ _)))).symm.trans hvu
  · exact exists_areNaturallyEquivalent_section_snd hc hf hβ hsp hsc hs₀ hσ hkΨ hp hc
      ((barEnds_snd_source σ₀).trans ((congrArg (· ≫ _) (hσ₀.trans hkπ.symm)).trans
        (Category.assoc _ _ _)))

end functorBar

end InfinityCat
