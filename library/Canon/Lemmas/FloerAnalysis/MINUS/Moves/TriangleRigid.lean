/-
Classes of triangles through the top generator of a quadruple have rigid gradings.
-/
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Quadruple
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeGradings

/-!
# Rigidity of the triangles of a quadruple

Let `θ` have periodic classes of index zero with all jumps across the middle family, none of
which shifts the levels at the point `z`.  Two classes of triangles through `θ` with the same
corners then differ, after such a class is added, by a class of discs from the third corner to
itself.  So when the periodic domains of the pair `(0, 2)` vanish, they agree on `μ - 2 n_w` and on
`n_z - n_w`.  On valid pairs this and joined generators come with the diagrams.

## Main results

* `FloerAnalysis.DoublyPointed.triangle_rigid`, `triangle_index_rigid`: the agreement.
* `FloerAnalysis.DoublyPointed.areRelativelyEquivalent_of_validQuadruple`: the equivalence of the
  minus complexes of valid pairs of a quadruple.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold

namespace FloerAnalysis

/-- A class from a generator to itself has `μ = 2 n_w` and `n_z = n_w` when the periodic domains
vanish. -/
theorem PointedDiagram.loop_rigid_of_periodic_null (D : PointedDiagram) [Subsingleton (Fin D.k)]
    (hnull : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) f →
        ∀ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, f p = 0)
    (i₀ : Fin D.k) {z : D.Surface} (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {x : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1} {μ n m : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n)
    (hm : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ m) :
    μ = 2 * n ∧ m = n := by
  have h := D.rigid_of_periodic_null hnull i₀ hz hμ
    ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 x.2 x.2
      hμ hμ _).2 rfl) hn
    (isClassMultiplicity_juxtapose (D.w_notMem i₀) x.2 x.2 x.2 hn hn) hm
    (isClassMultiplicity_juxtapose hz x.2 x.2 x.2 hm hm)
  omega

namespace DoublyPointed

variable {Q : MultiDiagram 4} {m : Fin Q.k} {z : Q.Surface} {θ : Q.Generator 1 2}

/-- **Triangles through `θ` are rigid.**  With periodic classes at `θ` of all jumps, levels at the
point `z` and no periodic domains in the pair `(0, 2)`, two classes with the same corners agree
on `μ - 2 n_w` and on `n_z - n_w`. -/
theorem triangle_rigid (hk : Q.k = 1) (hθ : HS.HasPrescribedJumps Q θ)
    {L : ∀ i j, Q.Generator i j → ℚ} (hL : Q.IsLevelSystem {z} L)
    (hz : ∀ i k, z ∉ range (Q.curve i k))
    (hnull : ∀ f : Q.Surface → ℤ, Manifold3.IsPeriodicDomain univ
      (Manifold3.circleSet (Q.curve 0)) (Manifold3.circleSet (Q.curve 2)) (range Q.w) f →
        ∀ p ∉ Manifold3.circleSet (Q.curve 0) ∪ Manifold3.circleSet (Q.curve 2), f p = 0)
    {x : Q.Generator 0 1} {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1} {μ μ' n n' p p' : ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ')
    (hn : IsTriangleMultiplicity (Q.w m) ψ n) (hn' : IsTriangleMultiplicity (Q.w m) ψ' n')
    (hp : IsTriangleMultiplicity z ψ p) (hp' : IsTriangleMultiplicity z ψ' p') :
    μ - 2 * n = μ' - 2 * n' ∧ p - n = p' - n' := by
  have ha := Q.isCurveFamily_curve 0
  have hb := Q.isCurveFamily_curve 1
  have hc := Q.isCurveFamily_curve 2
  have hab := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 1 by decide)
  have hbc := HS.crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 2 by decide)
  have hac := HS.crosses_curve (Q := Q) (show (0 : Fin 4) ≠ 2 by decide)
  have : Subsingleton (Fin Q.k) := hk ▸ inferInstance
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  choose t hta htc using fun k => HS.exists_angle_notMem_two ha hb hc
    (HS.crosses_curve (Q := Q) (show (1 : Fin 4) ≠ 0 by decide)) hbc k
  choose j hj using fun k => HS.exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose j' hj' using fun k => HS.exists_hasJump_second ha hb hc hf' (hta k) (htc k)
  obtain ⟨π₀, fπ, hfπ, hμπ, hwπ, hjπ⟩ := hθ.1 fun k => j k - j' k
  have hwoff := fun i => HS.w_notMem_range (Q := Q) m i
  have hzπ : fπ z = 0 := by
    have := HS.sum_eq_zero_of_periodic hL (fun q hq => Finset.mem_singleton.1 hq ▸ hz) hfπ hwπ
    simpa using this
  have hF : HS.IsTriangleMultiplicities (Q.curve 0) (Q.curve 1) (Q.curve 2)
      (spliceSecond π₀ ψ') (fπ + f') := fun q h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ Q.curve 0) (b := range ∘ Q.curve 1)
      (c := range ∘ Q.curve 2) h₁ h₂ h₃
      ((hfπ q (HS.mem_offCurves_of_forall h₂ h₃) _).2 rfl) (hf' q h₁ h₂ h₃)
  obtain ⟨φ, hμφ, hφ⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2
    θ.2.1 θ.2.2 v.2.1 v.2.2 v.2.1 v.2.2 hμ
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμπ hμ') hf hF fun k =>
      ⟨t k, j k, hta k, htc k, by
        have h := (hjπ k (t k) (htc k)).add (hj' k)
        rwa [sub_add_cancel] at h, hj k⟩
  have key := PointedDiagram.loop_rigid_of_periodic_null (Q.pair 0 2 (by decide)) hnull m
    (HS.mem_offCurves_of_forall (hz 0) (hz 2)) (x := v) hμφ
    (hφ _ (hwoff 0) (hwoff 1) (hwoff 2)) (hφ z (hz 0) (hz 1) (hz 2))
  have huniq : ∀ {ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1} {q : Q.Surface} {a a' : ℤ},
      (∀ i k, q ∉ range (Q.curve i k)) → IsTriangleMultiplicity q ψ a →
      IsTriangleMultiplicity q ψ a' → a = a' := fun hq h h' =>
    (existsUnique_isTriangleMultiplicity (hq 0) (hq 1) (hq 2) _).unique h h'
  rw [huniq hwoff hn (hf _ (hwoff 0) (hwoff 1) (hwoff 2)),
    huniq hwoff hn' (hf' _ (hwoff 0) (hwoff 1) (hwoff 2)),
    huniq hz hp (hf _ (hz 0) (hz 1) (hz 2)), huniq hz hp' (hf' _ (hz 0) (hz 1) (hz 2))]
  simp only [Pi.add_apply, hwπ m, hzπ] at key
  omega

/-- **The index is rigid at every corner.**  With periodic classes of all jumps at the corner `θ`
two classes of triangles with the same corners agree on `μ - 2 n_w`. -/
theorem triangle_index_rigid (hk : Q.k = 1) (hθ : HS.HasPrescribedJumps Q θ)
    (hnull : ∀ f : Q.Surface → ℤ, Manifold3.IsPeriodicDomain univ
      (Manifold3.circleSet (Q.curve 0)) (Manifold3.circleSet (Q.curve 2)) (range Q.w) f →
        ∀ p ∉ Manifold3.circleSet (Q.curve 0) ∪ Manifold3.circleSet (Q.curve 2), f p = 0)
    {x : Q.Generator 0 1} {v : Q.Generator 0 2}
    {ψ ψ' : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1} {μ μ' n n' : ℤ}
    (hμ : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ' μ')
    (hn : IsTriangleMultiplicity (Q.w m) ψ n) (hn' : IsTriangleMultiplicity (Q.w m) ψ' n') :
    μ - 2 * n = μ' - 2 * n' := by
  refine (triangle_rigid (z := Q.w m) (L := fun _ _ _ => 0) hk hθ ⟨?_, ?_⟩
    (fun i k => HS.w_notMem_range m i k) hnull hμ hμ' hn hn' hn hn').1
  · intro i j hij x y φ hφ f hf
    rw [Finset.sum_singleton, (hφ m _).1 (hf _ (Finset.mem_singleton_self _))]
    simp
  · intro i j l hij hjl x y v ψ hψ f hf
    rw [Finset.sum_singleton, (hψ m _).1 (hf _ (Finset.mem_singleton_self _))]
    simp

variable {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
    TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}

/-- **Valid pairs of a quadruple.**  When the pairs `(0, 1)` and `(0, 2)` are valid, the
hypotheses on joined generators and on rigidity hold, and the minus complexes are equivalent up
to shifts. -/
theorem areRelativelyEquivalent_of_validQuadruple (hk : Q.k = 1)
    (h₁ : (DoublyPointed.ofPair Q m hk z 0 1 (by decide)).IsValid)
    (h₂ : (DoublyPointed.ofPair Q m hk z 0 2 (by decide)).IsValid)
    (hz : ∀ i k, z ∉ range (Q.curve i k)) (hjumps : HS.HasPrescribedJumps Q θ)
    (hf : HS.QuadrupleFacts Q {z} J K θ)
    (hrev : HS.RankLE (Q.pair 0 2 (by decide)) (J 0 2) {z} (Q.pair 0 1 (by decide)) (J 0 1) {z})
    (hends : MinusTriangle.Ends (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
      (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (fun _ : Fin 1 => Q.w m))
    (hθ : minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) (fun _ : Fin 1 => Q.w m)
      (J 1 2) (Finsupp.single θ 1) = 0)
    (hc : ∀ M A, (DoublyPointed.ofPair Q m hk z 0 1 (by decide)).IsRelativeGrading M A →
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id A)
        ((DoublyPointed.ofPair Q m hk z 0 1 (by decide)).differential (J 0 1)))
    (hc' : ∀ M A, (DoublyPointed.ofPair Q m hk z 0 2 (by decide)).IsRelativeGrading M A →
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id A)
        ((DoublyPointed.ofPair Q m hk z 0 2 (by decide)).differential (J 0 2)))
    (hpos : ∀ (x : Q.Generator 0 1) (v : Q.Generator 0 2)
      (ψ : TriangleClass (torus (range ∘ Q.curve 0)) (torus (range ∘ Q.curve 1))
        (torus (range ∘ Q.curve 2)) x.1 θ.1 v.1),
      IsTriangleIndex (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin Q.d → ℂ) (K 0 1 2) ψ).Nonempty →
      ∀ n, IsTriangleMultiplicity z ψ n → 0 ≤ n) :
    (DoublyPointed.ofPair Q m hk z 0 1 (by decide)).AreRelativelyEquivalent (J 0 1)
      (DoublyPointed.ofPair Q m hk z 0 2 (by decide)) (J 0 2) := by
  obtain ⟨L, hL, -, -, -⟩ := hf.filtered h₁.isRigid.vanishes
  exact areRelativelyEquivalent_of_quadruple hk hf h₁.isRigid.vanishes hrev hends hθ hc hc'
    (PointedDiagram.nonempty_whitneyClass_of_isSpanned h₁.isSpanned)
    (PointedDiagram.nonempty_whitneyClass_of_isSpanned h₂.isSpanned)
    (fun x v ψ ψ' μ μ' n n' p p' hμ hμ' hn hn' hp hp' =>
      triangle_rigid hk hjumps hL hz h₂.periodic_null hμ hμ' hn hn' hp hp')
    hpos

end DoublyPointed

end FloerAnalysis
