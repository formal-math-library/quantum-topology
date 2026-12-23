/-
The comparison of the configuration space invariant with the Kontsevich integral over the real
numbers.
-/
import Canon.Jacobi.ChordSubstitution.Proofs.Anomaly
import Canon.Kontsevich.Normalized.Proofs.Rationality
import Canon.Lemmas.Jacobi.ChordSubstitution.Descent
import Canon.Lemmas.Jacobi.ChordSubstitution.Exists
import Canon.Lemmas.Jacobi.ChordSubstitution.RealSeries
import Canon.Lemmas.Jacobi.ColouredOpenAlgebra
import Canon.Lemmas.StatementNotions.BaseChangeInjective

/-!
# Substitutions for chords under a change of coefficients

A homomorphism of fields is injective on the spaces of Jacobi diagrams, reflects the spans of
classes of diagrams and commutes with the substitution of a two-legged series for chords.  So the
series of the anomaly and its substitution, which give the corrected series of a knot from its
Kontsevich integral over `ℂ`, do it over `ℝ`, the Kontsevich integral being real.

## Main results

* `StatementNotions.baseChange_component_chordSubstitution`: the substitutions correspond.
* `StatementNotions.exists_real_anomaly_series`: the two-legged real series of the anomaly.
* `StatementNotions.exists_real_kontsevichSeries`: the real series of the Kontsevich integral.
* `StatementNotions.anomalyCorrectedSeries_real_eq`: the comparison over `ℝ`.
-/

open scoped Manifold

noncomputable section

namespace StatementNotions

open Jacobi Jacobi.TangleSpace
open SkeinStructure.LoopExpansion (baseChange baseChange_of baseChange_ofChordSpace
  baseChange_symmetrizationAt)

section Field

variable {F L : Type*} [Field F] [Field L] (φ : F →+* L) {S : Type} (κ : S → SiteKind)

/-- A linear form on the combinations of diagrams over a field extends to the larger field. -/
theorem exists_dual_baseChange (f : Module.Dual F (TangleSpace F κ)) :
    ∃ g : Module.Dual L (TangleSpace L κ), ∀ x, g (baseChange φ κ x) = φ (f x) := by
  let g : TangleSpace L κ →ₗ[L] L := TangleSpace.lift (fun D => φ (f (of F κ D)))
    (fun D E h => by rw [of_iso h])
    (fun D v i j hij => by rw [of_swapSlots D v hij, map_neg, map_neg])
    (fun D v w hD hvw => by rw [of_ihx D hD hvw, map_add, map_add])
    (fun D s l₁ l₂ p q hpq hs hl => by rw [of_stu D hpq hs hl, map_sub, map_sub])
    (fun D s ℓ hs hℓ => by
      have h := congrArg (fun z => φ (f z)) (of_link (k := F) D hs hℓ)
      simp only [map_sum, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
      split_ifs <;> simp)
  refine ⟨g, fun x => ?_⟩
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    rw [baseChange_of]
    exact lift_of _ _ _ _ _ _ D
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp [map_smulₛₗ, ha]

/-- **The change of coefficients reflects the spans of classes of diagrams.** -/
theorem mem_span_of_baseChange_mem_span (p : TangleDiagram S → Prop) {x : TangleSpace F κ}
    (hx : baseChange φ κ x ∈ Submodule.span L {y | ∃ D, p D ∧ y = of L κ D}) :
    x ∈ Submodule.span F {y | ∃ D, p D ∧ y = of F κ D} := by
  by_contra h
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨g, hg⟩ := exists_dual_baseChange φ κ f
  have hzero : Submodule.span L {y | ∃ D, p D ∧ y = of L κ D} ≤ LinearMap.ker g :=
    Submodule.span_le.2 (by
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← baseChange_of φ, hg,
        LinearMap.mem_ker.1 (hker (Submodule.subset_span ⟨D, hD, rfl⟩)), map_zero])
  exact hf (φ.injective (by rw [← hg, LinearMap.mem_ker.1 (hzero hx), map_zero]))

end Field

section CharZero

variable {F L : Type*} [Field F] [CharZero F] [Field L] [CharZero L] (φ : F →+* L)

omit [CharZero F] [CharZero L] in
/-- The change of coefficients respects the product of coloured open diagrams. -/
theorem baseChange_mul {n : ℕ} (x y : TangleSpace F (colourKinds n)) :
    baseChange φ (colourKinds n) (x * y) =
      baseChange φ (colourKinds n) x * baseChange φ (colourKinds n) y := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smulₛₗ, ha]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul r a ha => simp only [mul_smul_comm, map_smulₛₗ, ha]
    | hof E =>
      rw [colouredOpenAlgebra.of_mul_of, baseChange_of, baseChange_of, baseChange_of,
        colouredOpenAlgebra.of_mul_of]

omit [CharZero F] [CharZero L] in
/-- The change of coefficients respects ordered products. -/
theorem baseChange_list_prod {n : ℕ} (l : List (TangleSpace F (colourKinds n))) :
    baseChange φ (colourKinds n) l.prod = (l.map (baseChange φ (colourKinds n))).prod := by
  induction l with
  | nil => exact baseChange_of φ _ _
  | cons a l ih => rw [List.prod_cons, baseChange_mul, ih, List.map_cons, List.prod_cons]

/-- Putting legs at a colour commutes with the change of coefficients. -/
theorem baseChange_atChord {n : ℕ} (i : Colour n) (x : OpenSpace F) :
    baseChange φ (colourKinds n) (atChord F i x) = atChord L i (baseChange φ _ x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, map_smulₛₗ, ha]
  | hof D =>
    rw [atChord_of, baseChange_of, baseChange_of, atChord_of]

/-- Gluing into the frame of a word commutes with the change of coefficients. -/
theorem baseChange_frameGluing {n : ℕ} (c : Fin (2 * n) → Fin n)
    (x : TangleSpace F (colourKinds n)) :
    baseChange φ (fun _ : Unit => SiteKind.circle) (frameGluing F c x) =
      frameGluing L c (baseChange φ _ x) := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, map_smulₛₗ, ha]
  | hof D =>
    rw [baseChange_of, frameGluing, frameGluing]
    erw [gluingPairing_of_of F (frameKinds n) (frameKinds_inr n) (chordFrame c) D,
      gluingPairing_of_of L (frameKinds n) (frameKinds_inr n) (chordFrame c) D]
    unfold TangleDiagram.joinSum
    rw [map_sum, map_sum]
    refine (map_sum (baseChange φ (fun _ : Unit => SiteKind.circle)) _ _).trans
      (Finset.sum_congr rfl fun ψ _ => ?_)
    split_ifs with h
    · rw [skeletonPart_of, skeletonPart_of]
      split_ifs with h'
      · exact baseChange_of φ _ _
      · exact map_zero _
    · rw [map_zero, map_zero]
      exact map_zero (baseChange φ (fun _ : Unit => SiteKind.circle))

variable {β : GradedCompletion (degreePart F (fun _ : Unit => SiteKind.asterisk))}
  {β' : GradedCompletion (degreePart L (fun _ : Unit => SiteKind.asterisk))}

/-- The substituted chord diagrams correspond. -/
theorem baseChange_substitutedChords
    (hβ : ∀ d, baseChange φ _ (GradedCompletion.component _ d β) =
      GradedCompletion.component _ d β')
    {n : ℕ} (c : Fin (2 * n) → Fin n) (N : ℕ) :
    baseChange φ (fun _ : Unit => SiteKind.circle) (substitutedChords F β c N) =
      substitutedChords L β' c N := by
  rw [substitutedChords, substitutedChords, map_smulₛₗ, baseChange_frameGluing, map_inv₀, map_pow,
    map_ofNat, map_sum]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun d _ => ?_))
  rw [baseChange_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  rw [Function.comp_apply, baseChange_atChord, hβ]

/-- A filtered map is given in each degree by its values at the homogeneous terms. -/
theorem component_filteredMap
    {Φ : GradedCompletion (degreePart F (fun _ : Unit => SiteKind.circle)) →ₗ[F]
      GradedCompletion (degreePart F (fun _ : Unit => SiteKind.circle))}
    (hΦ : ∀ N, ∀ x ∈ GradedCompletion.degreeGE _ N, Φ x ∈ GradedCompletion.degreeGE _ N)
    (x : GradedCompletion (degreePart F (fun _ : Unit => SiteKind.circle))) (N : ℕ) :
    GradedCompletion.component _ N (Φ x) = ∑ d ∈ Finset.range (N + 1),
      GradedCompletion.component _ N (Φ (GradedCompletion.ofHomogeneous _ d
        ⟨GradedCompletion.component _ d x, GradedCompletion.component_mem d x⟩)) := by
  set y := ∑ d ∈ Finset.range (N + 1), GradedCompletion.ofHomogeneous
    (degreePart F (fun _ : Unit => SiteKind.circle)) d
      ⟨GradedCompletion.component _ d x, GradedCompletion.component_mem d x⟩
  have hxy : x - y ∈ GradedCompletion.degreeGE _ (N + 1) := by
    refine GradedCompletion.mem_degreeGE.mpr fun e he => ?_
    rw [component_sub_completion, map_sum, Finset.sum_eq_single e (fun d _ hd => by
        rw [GradedCompletion.component_ofHomogeneous, if_neg hd.symm])
      (fun h => absurd (Finset.mem_range.mpr he) h),
      GradedCompletion.component_ofHomogeneous_self, sub_self]
  have e := GradedCompletion.mem_degreeGE.mp (hΦ _ _ hxy) N N.lt_succ_self
  rw [map_sub_completion Φ x y, component_sub_completion, sub_eq_zero] at e
  simpa [y] using e

/-- **The substitutions for chords correspond under a change of coefficients.** -/
theorem baseChange_component_chordSubstitution
    (hβ : ∀ d, baseChange φ _ (GradedCompletion.component _ d β) =
      GradedCompletion.component _ d β')
    {Φ : GradedCompletion (degreePart F (fun _ : Unit => SiteKind.circle)) →ₗ[F]
      GradedCompletion (degreePart F (fun _ : Unit => SiteKind.circle))}
    {Φ' : GradedCompletion (degreePart L (fun _ : Unit => SiteKind.circle)) →ₗ[L]
      GradedCompletion (degreePart L (fun _ : Unit => SiteKind.circle))}
    (hΦ : IsPerChordSubstitution F β Φ) (hΦ' : IsPerChordSubstitution L β' Φ')
    {x : GradedCompletion (degreePart F (fun _ : Unit => SiteKind.circle))}
    {y : GradedCompletion (degreePart L (fun _ : Unit => SiteKind.circle))}
    (hxy : ∀ d, baseChange φ _ (GradedCompletion.component _ d x) =
      GradedCompletion.component _ d y) (N : ℕ) :
    baseChange φ _ (GradedCompletion.component _ N (Φ x)) =
      GradedCompletion.component _ N (Φ' y) := by
  rw [component_filteredMap hΦ.1, component_filteredMap hΦ'.1, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  suffices h : ∀ a (ha : a ∈ degreePart F (fun _ : Unit => SiteKind.circle) d),
      ∃ ha' : baseChange φ _ a ∈ degreePart L (fun _ : Unit => SiteKind.circle) d,
        baseChange φ _
            (GradedCompletion.component _ N (Φ (GradedCompletion.ofHomogeneous _ d ⟨a, ha⟩))) =
          GradedCompletion.component _ N
            (Φ' (GradedCompletion.ofHomogeneous _ d ⟨baseChange φ _ a, ha'⟩)) by
    obtain ⟨_, e⟩ := h _ (GradedCompletion.component_mem d x)
    simpa only [hxy d] using e
  intro a ha
  suffices h : ∃ (ha : a ∈ degreePart F (fun _ : Unit => SiteKind.circle) d)
      (ha' : baseChange φ _ a ∈ degreePart L (fun _ : Unit => SiteKind.circle) d),
      baseChange φ _
          (GradedCompletion.component _ N (Φ (GradedCompletion.ofHomogeneous _ d ⟨a, ha⟩))) =
        GradedCompletion.component _ N
          (Φ' (GradedCompletion.ofHomogeneous _ d ⟨baseChange φ _ a, ha'⟩)) from h.2
  refine Submodule.span_induction (p := fun a _ => ∃ (ha : a ∈ degreePart F _ d)
      (ha' : baseChange φ _ a ∈ degreePart L _ d),
      baseChange φ _
          (GradedCompletion.component _ N (Φ (GradedCompletion.ofHomogeneous _ d ⟨a, ha⟩))) =
        GradedCompletion.component _ N
          (Φ' (GradedCompletion.ofHomogeneous _ d ⟨baseChange φ _ a, ha'⟩))) ?_ ?_ ?_ ?_
    (degreePart_le_span_ofChordDiagram F d ha)
  · rintro _ ⟨⟨D, hD⟩, rfl⟩
    have hdeg := (degree_ofChordDiagram_eq_order D).trans hD
    refine ⟨Submodule.subset_span ⟨_, hdeg, rfl⟩,
      by rw [baseChange_of]; exact Submodule.subset_span ⟨_, hdeg, rfl⟩, ?_⟩
    obtain ⟨c, hc, hmk⟩ := exists_word_order D
    subst hD
    rw [hΦ.2 _ c hc _ (by rw [GradedCompletion.component_ofHomogeneous_self, hmk, ofChordSpace_of])
      (fun e he => by
      rw [GradedCompletion.component_ofHomogeneous, if_neg he]) N,
      baseChange_substitutedChords φ hβ]
    refine (hΦ'.2 _ c hc _ ?_ (fun e he => by
      rw [GradedCompletion.component_ofHomogeneous, if_neg he]) N).symm
    rw [GradedCompletion.component_ofHomogeneous_self, hmk, ofChordSpace_of]
    exact baseChange_of φ _ _
  · refine ⟨zero_mem _, by rw [map_zero]; exact zero_mem _, ?_⟩
    simp only [map_zero, show (⟨0, zero_mem _⟩ : degreePart F _ d) = 0 from rfl]
    rw [show (⟨0, zero_mem _⟩ : degreePart L _ d) = 0 from rfl]
    simp only [map_zero]
  · rintro a b _ _ ⟨ha, ha', ea⟩ ⟨hb, hb', eb⟩
    refine ⟨add_mem ha hb, by rw [map_add]; exact add_mem ha' hb', ?_⟩
    simp only [map_add, show (⟨a + b, add_mem ha hb⟩ : degreePart F _ d) = ⟨a, ha⟩ + ⟨b, hb⟩
      from rfl]
    rw [show (⟨baseChange φ _ a + baseChange φ _ b, add_mem ha' hb'⟩ : degreePart L _ d) =
      ⟨_, ha'⟩ + ⟨_, hb'⟩ from rfl]
    simp only [map_add, ea, eb]
  · rintro r a _ ⟨ha, ha', ea⟩
    refine ⟨Submodule.smul_mem _ r ha, by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha', ?_⟩
    simp only [map_smul, map_smulₛₗ, show (⟨r • a, Submodule.smul_mem _ r ha⟩ : degreePart F _ d) =
      r • ⟨a, ha⟩ from rfl]
    rw [show (⟨φ r • baseChange φ _ a, Submodule.smul_mem _ _ ha'⟩ : degreePart L _ d) =
      φ r • ⟨_, ha'⟩ from rfl]
    simp only [map_smul, ea]

end CharZero

/-- **The real series of the anomaly**: it is two-legged, unique and goes to the complex one. -/
theorem exists_real_anomaly_series
    {β' : GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    (hβ' : IsTwoLegged ℂ β') (h' : completedSymmetrization ℂ β' = bottTaubesAnomaly ℂ) :
    ∃ β : GradedCompletion (degreePart ℝ (fun _ : Unit => SiteKind.asterisk)),
      IsTwoLegged ℝ β ∧ completedSymmetrization ℝ β = bottTaubesAnomaly ℝ ∧
      ∀ d, baseChange Complex.ofRealHom _ (GradedCompletion.component _ d β) =
        GradedCompletion.component _ d β' := by
  obtain ⟨β, hβ⟩ := (completedSymmetrization_bijective ℝ).2 (bottTaubesAnomaly ℝ)
  have hbc : ∀ d, baseChange Complex.ofRealHom _ (GradedCompletion.component _ d β) =
      GradedCompletion.component _ d β' := fun d => by
    refine (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
      (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
      ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 ?_
    rw [← baseChange_symmetrizationAt]
    refine Eq.trans ?_ (GradedCompletion.component_mapL (𝒜 := degreePart ℂ fun _ : Unit =>
      SiteKind.asterisk) (ℬ := degreePart ℂ fun _ : Unit => SiteKind.circle) _
      (fun d x hx => symmetrizationAt_mem_degreePart_of_mem _ _ d x hx) d β')
    change _ = GradedCompletion.component _ d (completedSymmetrization ℂ β')
    rw [← GradedCompletion.component_mapL (ℬ := degreePart ℝ fun _ : Unit => SiteKind.circle) _
      (fun d x hx => symmetrizationAt_mem_degreePart_of_mem _ _ d x hx) d β]
    change baseChange _ _ (GradedCompletion.component _ d (completedSymmetrization ℝ β)) = _
    rw [hβ, h', GradedCompletion.component_apply, GradedCompletion.component_apply,
      bottTaubesAnomaly, bottTaubesAnomaly, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact closedOfReal_bottTaubesAnomalyTerm ℂ d
  refine ⟨β, fun d => ?_, hβ, hbc⟩
  have h := hbc d ▸ hβ' d
  have h2 := mem_span_of_baseChange_mem_span Complex.ofRealHom _
    (fun D : TangleDiagram Unit => D.graph.Connected ∧ Fintype.card D.L = 2 ∧ D.degree = d)
    (x := GradedCompletion.component _ d β) (by simpa only [and_assoc] using h)
  simpa only [and_assoc] using h2

/-- **The Kontsevich integral of a Morse knot has real coefficients.** -/
theorem exists_real_kontsevichSeries
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsMorse) :
    ∃ z : GradedCompletion (degreePart ℝ (fun _ : Unit => SiteKind.circle)), ∀ d,
      baseChange Complex.ofRealHom _ (GradedCompletion.component _ d z) =
        GradedCompletion.component _ d
          (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K 0)) := by
  choose c hc hd using (Kontsevich.normalizedIntegral_isRational_proved K hK).2.2.2 0
  have hmem : ∀ d, ((c d).sum fun D q => (q : ℝ) • ChordDiagram.Space.of ℝ D) ∈
      ChordDiagram.Space.degree ℝ 1 d := fun d => Submodule.sum_mem _ fun D hD =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hc d D hD, rfl⟩)
  refine ⟨ofCompletedChordSpace ℝ fun d => ⟨_, hmem d⟩, fun d => ?_⟩
  rw [ofCompletedChordSpace, ofCompletedChordSpace]
  simp only [GradedCompletion.component_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PowerSeries.coeff_mk, hd]
  simp only [Finsupp.sum, map_sum, baseChange_ofChordSpace, ChordDiagram.Space.mapCoeff_smul,
    ChordDiagram.Space.mapCoeff_of]
  simp

/-- **The comparison over `ℝ`**: on the real Kontsevich series the substitution of the real series
of the anomaly has the value of the corrected series. -/
theorem anomalyCorrectedSeries_real_eq
    {β : GradedCompletion (degreePart ℝ (fun _ : Unit => SiteKind.asterisk))}
    (hβ : completedSymmetrization ℝ β = bottTaubesAnomaly ℝ)
    {Φ : GradedCompletion (degreePart ℝ (fun _ : Unit => SiteKind.circle)) →ₗ[ℝ]
      GradedCompletion (degreePart ℝ (fun _ : Unit => SiteKind.circle))}
    (hΦ : IsPerChordSubstitution ℝ β Φ)
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsotopicB K') (hK' : K'.IsMorse)
    {z : GradedCompletion (degreePart ℝ (fun _ : Unit => SiteKind.circle))}
    (hz : ∀ d, baseChange Complex.ofRealHom _ (GradedCompletion.component _ d z) =
      GradedCompletion.component _ d
        (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0))) :
    anomalyCorrectedSeries ℝ K = Φ z := by
  obtain ⟨β', hβ', h', hval⟩ := exists_anomaly_comparison
  obtain ⟨β₀, -, hβ₀, hbc⟩ := exists_real_anomaly_series hβ' h'
  obtain rfl : β = β₀ := (completedSymmetrization_bijective ℝ).1 (hβ.trans hβ₀.symm)
  obtain ⟨Φ', hΦ'⟩ := exists_isPerChordSubstitution hβ'
  refine GradedCompletion.ext fun N => baseChange_injective Complex.ofRealHom _ ?_
  rw [baseChange_component_chordSubstitution Complex.ofRealHom hbc hΦ hΦ' hz,
    ← hval Φ' hΦ' K K' hK hK']
  exact ofReal_component_anomalyCorrectedSeries ℂ K N

end StatementNotions

end
