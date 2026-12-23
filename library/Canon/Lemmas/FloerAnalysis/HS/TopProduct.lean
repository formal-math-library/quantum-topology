/-
The product of the top generators of a quadruple from one count.
-/
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso

/-!
# The product of the top generators

Let one class of triangles of index zero join the generators `θ`, `θ'` to `θ''` avoiding the
basepoints.  With the periodic classes at `θ` any other such class to a generator `v` differs from
it by a basepoint-free class of discs from `θ''` to `v` of index zero, so if there is none to
another generator all rigid triangles of `θ` and `θ'` end at `θ''`.  An odd count of these for some families in
every generic set then makes `θ''` the product of `θ` and `θ'`.

## Main results

* `FloerAnalysis.HS.eq_top_of_rigid`: the rigid triangles end at the top.
* `FloerAnalysis.HS.exists_topProduct`: the field `product` of a quadruple model.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold TensorProduct

namespace FloerAnalysis.HS

variable {Q : MultiDiagram 4} {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3}
  {θ'' : Q.Generator 1 3}

/-- **Rigid triangles of the top generators end at the top.** -/
theorem eq_top_of_rigid (hθ : HasPrescribedJumps Q θ)
    {ψ₀ : TriangleClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2))
      (torus (range ∘ Q.curve 3)) θ.1 θ'.1 θ''.1}
    (hw₀ : IsWFreeTriangle Q.w ψ₀)
    (hμ₀ : IsTriangleIndex (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) ψ₀ 0)
    (hdeg : ∀ (v : Q.Generator 1 3)
      (φ : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 3)) θ''.1 v.1),
      IsMaslovIndex (range ∘ Q.curve 1) (range ∘ Q.curve 3) φ 0 →
      IsWFree (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w φ → v = θ'')
    {K : ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    {v : Q.Generator 1 3}
    (hne : (rigidTriangles (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) Q.w K
      θ.1 θ'.1 v.1).Nonempty) : v = θ'' := by
  obtain ⟨-, ψ, hw, hμ, -⟩ := hne
  obtain ⟨f₀, hf₀⟩ := exists_isTriangleMultiplicities ψ₀
  obtain ⟨f, hf⟩ := exists_isTriangleMultiplicities ψ
  have ha := Q.isCurveFamily_curve 1
  have hb := Q.isCurveFamily_curve 2
  have hc := Q.isCurveFamily_curve 3
  have hab := crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 2 by decide)
  have hbc := crosses_curve (Q := Q) (show (2 : Fin 4) ≠ 3 by decide)
  have hac := crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 3 by decide)
  have hwv : ∀ {g : Q.Surface → ℤ} {v : Q.Generator 1 3}
      {φ : TriangleClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2))
        (torus (range ∘ Q.curve 3)) θ.1 θ'.1 v.1}, IsWFreeTriangle Q.w φ →
      IsTriangleMultiplicities (Q.curve 1) (Q.curve 2) (Q.curve 3) φ g → ∀ i, g (Q.w i) = 0 :=
    fun h hg i => (h i _).1
      (hg _ (w_notMem_range i 1) (w_notMem_range i 2) (w_notMem_range i 3))
  -- equal jumps at one point of each circle of the middle family
  choose t hta htc using fun k => exists_angle_notMem_two ha hb hc
    (crosses_curve (Q := Q) (show (2 : Fin 4) ≠ 1 by decide)) hbc k
  choose j₀ hj₀ using fun k => exists_hasJump_second ha hb hc hf₀ (hta k) (htc k)
  choose j hj using fun k => exists_hasJump_second ha hb hc hf (hta k) (htc k)
  obtain ⟨π₀, fπ, hfπ, hμπ, hwπ, hjπ⟩ := hθ.2 fun k => j₀ k - j k
  have hμ' := Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμπ ((hμ 0).2 rfl)
  have hF : IsTriangleMultiplicities (Q.curve 1) (Q.curve 2) (Q.curve 3) (spliceFirst π₀ ψ)
      (fπ + f) := fun p h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceFirst (a := range ∘ Q.curve 1) (b := range ∘ Q.curve 2)
      (c := range ∘ Q.curve 3) h₁ h₂ h₃
      ((hfπ p (mem_offCurves_of_forall h₁ h₂) _).2 rfl) (hf p h₁ h₂ h₃)
  obtain ⟨φ, hμφ, hφ⟩ := exists_class_difference_second ha hb hc hab hbc hac θ.2.1 θ.2.2
    θ'.2.1 θ'.2.2 θ''.2.1 θ''.2.2 v.2.1 v.2.2 hμ₀ hμ' hf₀ hF fun k =>
      ⟨t k, j₀ k, hta k, htc k, by
        have h := (hjπ k (t k) (hta k)).add (hj k)
        rwa [sub_add_cancel] at h, hj₀ k⟩
  refine hdeg v φ (by simpa using hμφ) fun i n => ?_
  have h := hφ (Q.w i) (w_notMem_range i 1) (w_notMem_range i 2) (w_notMem_range i 3)
  rw [Pi.add_apply, hwπ i, hwv hw hf i, hwv hw₀ hf₀ i, add_zero, sub_zero] at h
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hoff := mem_offCurves_of_forall (w_notMem_range i 1) (w_notMem_range i 3)
  rw [hg _ hoff, ← (hg _ hoff 0).1 h]

/-- **The product.**  An odd count at the top and no rigid triangles elsewhere, for some families
of every generic set, give the product. -/
theorem exists_topProduct (hθ : HasPrescribedJumps Q θ)
    {ψ₀ : TriangleClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 2))
      (torus (range ∘ Q.curve 3)) θ.1 θ'.1 θ''.1}
    (hw₀ : IsWFreeTriangle Q.w ψ₀)
    (hμ₀ : IsTriangleIndex (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) ψ₀ 0)
    (hdeg : ∀ (v : Q.Generator 1 3)
      (φ : WhitneyClass (torus (range ∘ Q.curve 1)) (torus (range ∘ Q.curve 3)) θ''.1 v.1),
      IsMaslovIndex (range ∘ Q.curve 1) (range ∘ Q.curve 3) φ 0 →
      IsWFree (range ∘ Q.curve 1) (range ∘ Q.curve 3) Q.w φ → v = θ'')
    {G : ((ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop) → Prop}
    (hcount : ∀ P, G P → ∃ K, P K ∧ Odd (rigidTriangles (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      (range ∘ Q.curve 3) Q.w K θ.1 θ'.1 θ''.1).ncard)
    (P : (ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop)
    (hP : G P) :
    ∃ K, P K ∧ triangleMap (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) Q.w K
      (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) = Finsupp.single θ'' 1 := by
  classical
  obtain ⟨K, hK, hodd⟩ := hcount P hP
  refine ⟨K, hK, ?_⟩
  simp only [triangleMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_single _ θ'' fun v hv => ?_, ZMod.natCast_eq_one_iff_odd.2 hodd]
  have h : rigidTriangles (range ∘ Q.curve 1) (range ∘ Q.curve 2) (range ∘ Q.curve 3) Q.w K
      θ.1 θ'.1 v.1 = ∅ :=
    not_nonempty_iff_eq_empty.1 fun hne => hv (eq_top_of_rigid hθ hw₀ hμ₀ hdeg hne)
  simp [h]

end FloerAnalysis.HS
