/-
Brackets with the linking of a diagram start with the diagram.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.PairValue
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Value

/-!
# Brackets with the linking of a diagram

The surgeries along Y-graphs factor through the standard pairs by a cobordism.  If its leaves link
as the halves of the edges of a diagram, then the bracket of the Y-graphs starts with the diagram
times the signs of the conventions.

## Main results

* `FiniteTypeFoundations.exists_leafWiring`: the linking of the factorisation of surgeries along
  flat models, from the classes of the parallels of their leaves.
* `FiniteTypeFoundations.edge_sign`: the sign at an edge.
* `FiniteTypeFoundations.linearCombination_pairBracket`: the value of a bracket with the linking of
  a diagram.
-/

open Set Clasper Jacobi StrandChord
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- Surgeries along flat models factor through the standard pairs, with the signs `μ` of the
meridians and `lam` of the parallels, and the framings `ν`. -/
def LeafFactors (μ lam : Fin 3 → ℤˣ) (ν : Fin 3 → ℤ) : Prop :=
  ∀ {g f k : ℕ} (M : Cobordism g f), M.IsLagrangian →
    ∀ (P : M.InteriorPiece) (J : Fin k → ℝ × ℂ → P.space.carrier), IsLeafModel P J →
    ∃ (R : Cobordism g (f + 3 * k)) (hR : R.IsLagrangian) (ι : C(R.carrier, M.carrier)),
      (∀ s y, ι y ∉ leafCore P J s) ∧
      (∀ (p : Finset (Fin k)) (S : Cobordism g f),
        M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2) S →
        Quot.mk _ S = (LagrangianClass.comp (LagrangianClass.mk R hR)
          (idTensorPair pairE pairY f k p)).1) ∧
      ∀ (s₀ : Fin k × Fin 3) (ι' : C(R.carrier, {y : M.carrier // y ∉ leafCore P J s₀})),
        (∀ y, (ι' y).1 = ι y) →
        (∀ (a : ArcIndex g f) (m : C(modelSurface g f, {y : M.carrier // y ∉ leafCore P J s₀})),
          (∀ x, (m x).1 = M.param x) →
          firstHomologyMap ι' (R.meridianClass (leafArc (Sum.inl a))) =
            firstHomologyMap m (modelMeridian a)) ∧
        ∀ (v : Fin k) (i : Fin 3) (γm γp : C(Circle, {y : M.carrier // y ∉ leafCore P J s₀})),
          (∀ z, (γm z).1 = leafPoint P J (v, i) (leafMeridianMap z)) →
          (∀ z, (γp z).1 = leafPoint P J (v, i) (leafParallelMap z)) →
          firstHomologyMap ι' (R.meridianClass (leafArc (Sum.inr (v, i + 1)))) =
              (μ i : ℤ) • circleClass γm ∧
            firstHomologyMap ι' (R.longitudeClass (leafArc (Sum.inr (v, i + 1)))) =
              (lam i : ℤ) • circleClass γp + ν i • circleClass γm

variable {g f n m : ℕ} {μ lam : Fin 3 → ℤˣ} {ν : Fin 3 → ℤ}

/-- **The linking of the factorisation of surgeries along flat models**: the entries at a leaf `s`
are read from the class of its parallel off the core of any leaf `t`. -/
theorem exists_leafWiring (hfac : LeafFactors μ lam ν) (hL : LinkingCalculus)
    {M₀ : LagrangianClass g f} {M : Cobordism g f} (hM : M.IsLagrangian) {P : M.InteriorPiece}
    {J : Fin n → ℝ × ℂ → P.space.carrier} (hJ : IsLeafModel P J)
    {S : Finset (Fin n) → Cobordism g f} {W : Finset (Fin n) → yGraphClass M₀}
    (hS : ∀ p, Quot.mk _ (S p) = (W p).1.1 ∧
      M.IsSurgeryAlong P (fun x : p × (Bool × Fin 3) => J x.1.1 ∘ flatYTube x.2) (S p)) :
    ∃ (R : LagrangianClass g (f + 3 * n))
      (L : Matrix (ArcIndex g (f + 3 * n)) (ArcIndex g (f + 3 * n)) ℤ),
      (∀ p, LagrangianClass.comp R (idTensorPair pairE pairY f n p) ∈ yGraphClass M₀) ∧
      pairBracket pairE pairY M₀ R =
        ∑ p : Finset (Fin n), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1 ∧
      R.HasLinking L ∧ L.IsSymm ∧
      ∀ (t s : Fin n × Fin 3) (k : ArcIndex g f → ℤ) (j : ℤ),
        (∀ (m' : C(modelSurface g f, {y : M.carrier // y ∉ leafCore P J t}))
          (γ γ₀ : C(Circle, {y : M.carrier // y ∉ leafCore P J t})),
          (∀ x, (m' x).1 = M.param x) → (∀ z, (γ z).1 = leafPoint P J s (leafParallelMap z)) →
          (∀ z, (γ₀ z).1 = leafPoint P J t (leafMeridianMap z)) →
          circleClass γ = ∑ a, k a • firstHomologyMap m' (modelMeridian a) + j • circleClass γ₀) →
        (∀ a, L (leafArc (Sum.inl a)) (leafArc (Sum.inr (s.1, s.2 + 1))) = lam s.2 * k a) ∧
          L (leafArc (Sum.inr (t.1, t.2 + 1))) (leafArc (Sum.inr (s.1, s.2 + 1))) =
            μ t.2 * (lam s.2 * j + if t = s then ν s.2 else 0) := by
  obtain ⟨R, hR, ι, hι, hcomp, hhom⟩ := hfac M hM P J hJ
  obtain ⟨A, B, hB, N, hN, hNL⟩ := hL.shape (LagrangianClass.mk R hR)
  have hRL : R.IsLinkingMatrix (Matrix.fromBlocks 0 A A.transpose B) := by
    obtain ⟨T, hT, hTN, hTL⟩ := hNL
    exact ⟨T, hT, hTN.of_equivalent (Cobordism.equivalent_of_mk_eq hN), hTL⟩
  have hW : ∀ p, (W p).1 = LagrangianClass.comp (LagrangianClass.mk R hR)
      (idTensorPair pairE pairY f n p) := fun p =>
    Subtype.ext ((hS p).1.symm.trans (hcomp p (S p) (hS p).2))
  refine ⟨LagrangianClass.mk R hR, _, fun p => hW p ▸ (W p).2, pairBracket_eq _ _ _ _ W hW,
    ⟨N, hN, hNL⟩, Matrix.isSymm_zero.fromBlocks rfl hB, fun t s k j h => ?_⟩
  obtain ⟨m', hm'⟩ := exists_leafParam P J t
  obtain ⟨γ, hγ⟩ := exists_leafCircle hJ t s leafParallelMap leafParallelMap_mem_leafDomain
    fun _ => leafParallelMap_ne_leafCoreMap
  obtain ⟨γ₀, hγ₀⟩ := exists_leafCircle hJ t t leafMeridianMap leafMeridianMap_mem_leafDomain
    fun _ => leafMeridianMap_ne_leafCoreMap
  let ι' : C(R.carrier, {y : M.carrier // y ∉ leafCore P J t}) :=
    ⟨fun y => ⟨ι y, hι t y⟩, ι.continuous.subtype_mk _⟩
  obtain ⟨harc, hleaf⟩ := hhom t ι' fun _ => rfl
  exact leafEntry_eq hJ hRL hγ₀ (fun a => harc a m' hm') hleaf
    (eq_zero_of_sum_meridianClass_add_leafMeridian hM P hJ t m' hm' γ₀ hγ₀) hγ
    (h m' γ γ₀ hm' hγ hγ₀)

open Classical in
/-- The linking of two partners as the product of their signs. -/
theorem edge_sign {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → ArcIndex g f}
    (lam : Fin 3 → ℤˣ) (σ₀ τ : ℤˣ) (hσ₀ : ∀ i, lam i = σ₀ * μ i) {t s : Fin n × Fin 3}
    (hne : t ≠ s) (hs : wiringPartner D col s = Sum.inr t) :
    (μ t.2 : ℤ) * lam s.2 * τ =
      ((lam t.2 * if ∃ s', D.pair (Sum.inl t) = Sum.inl s' ∧ toLex t < toLex s' then σ₀ * τ
          else 1 : ℤˣ) : ℤ) *
        ((lam s.2 * if ∃ s', D.pair (Sum.inl s) = Sum.inl s' ∧ toLex s < toLex s' then σ₀ * τ
          else 1 : ℤˣ) : ℤ) := by
  have hp : D.pair (Sum.inl s) = Sum.inl t := by
    rcases h : D.pair (Sum.inl s) with x | l
    · simp only [wiringPartner, h, Sum.elim_inl, Sum.inr.injEq] at hs
      rw [hs]
    · simp only [wiringPartner, h, Sum.elim_inr] at hs
      exact absurd hs Sum.inl_ne_inr
  have hp' : D.pair (Sum.inl t) = Sum.inl s := by rw [← hp, D.pair_pair]
  have hμ : μ t.2 = σ₀ * lam t.2 := by rw [hσ₀, ← mul_assoc, Int.units_mul_self, one_mul]
  simp only [hp, hp', Sum.inl.injEq, exists_eq_left', hμ]
  have hne' : toLex t ≠ toLex s := fun e => hne (toLex.injective e)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · rw [if_pos hlt, if_neg hlt.asymm]
    push_cast
    ring
  · rw [if_neg hlt.asymm, if_pos hlt]
    push_cast
    ring

/-- **A bracket with the linking of a diagram starts with the diagram**, with one sign for each
trivalent vertex and one for each edge between them. -/
theorem linearCombination_pairBracket {σ₀ τ : ℤˣ} (hσ₀ : ∀ i, lam i = σ₀ * μ i)
    {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ) (hΦ' : IsGroupLike Φ) {c : ℤˣ}
    (hc : ∀ zE zY : TsA ℚ 3 0, IsLMOValue Φ tripleWord 1 pairE.1 zE →
      IsLMOValue Φ tripleWord 1 pairY.1 zY →
      JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zY.1) = ((c : ℤ) : ℚ) • tripodTsA.1)
    {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f) {M₀ : LagrangianClass g f}
    {z : yGraphClass M₀ → topSubstantial ℚ g f} (hz : ∀ c, IsLMOValue Φ w v c.1.1 (z c))
    {D : Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f}
    (hD : DiagramSpace.IsSubstantial univ D col) (hleg : D.LegsOnVertices)
    {R : LagrangianClass g (f + 3 * n)}
    (hR : ∀ p, LagrangianClass.comp R (idTensorPair pairE pairY f n p) ∈ yGraphClass M₀)
    {L : Matrix (ArcIndex g (f + 3 * n)) (ArcIndex g (f + 3 * n)) ℤ} (hRL : R.HasLinking L)
    (harc : ∀ a s, L (leafArc (Sum.inl a)) (leafArc (Sum.inr (s.1, s.2 + 1))) =
      if wiringPartner D col s = Sum.inl a then (lam s.2 : ℤ) else 0)
    (hedge : ∀ t s : Fin n × Fin 3, t ≠ s →
      L (leafArc (Sum.inr (t.1, t.2 + 1))) (leafArc (Sum.inr (s.1, s.2 + 1))) =
        if wiringPartner D col s = Sum.inr t then (μ t.2 : ℤ) * lam s.2 * τ else 0) :
    Finsupp.linearCombination ℚ (fun c => JacobiSeries.iDegreePart ℚ _ n
        (JacobiSeries.yPart ℚ _ (z c).1)) (pairBracket pairE pairY M₀ R) =
      (((c * ∏ i, lam i) ^ n * (σ₀ * τ) ^ ((3 * n - m) / 2) : ℤˣ) : ℤ) •
        JacobiSeries.ofDiagram ℚ D col := by
  classical
  obtain ⟨hval, -, -, -⟩ := lmoValueLaws hΦ hΦ'
  obtain ⟨zE, hE⟩ := hval (w := tripleWord) (v := 1) rfl rfl pairE
  obtain ⟨zY, hY⟩ := hval (w := tripleWord) (v := 1) rfl rfl pairY
  let η : Fin n × Fin 3 → ℤˣ := fun s =>
    lam s.2 * if ∃ s', D.pair (Sum.inl s) = Sum.inl s' ∧ toLex s < toLex s' then σ₀ * τ else 1
  have h := iDegreePart_yPart_pairBracket hΦ hΦ' hw hv hz hE hY (hc zE zY hE hY) hD hR hRL η
    (fun a s => (harc a s).trans ?_) fun t s hne => (hedge t s hne).trans ?_
  rotate_left
  · split_ifs with hs
    · simp only [η]
      rw [if_neg]
      · rw [mul_one]
      · rintro ⟨s', hs', -⟩
        simp [wiringPartner, hs'] at hs
    · rfl
  · split_ifs with hs
    · exact edge_sign lam σ₀ τ hσ₀ hne hs
    · rfl
  have hlin : Finsupp.linearCombination ℚ (fun c => JacobiSeries.iDegreePart ℚ _ n
      (JacobiSeries.yPart ℚ _ (z c).1)) = ((JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin f) n).comp
        (JacobiSeries.yPart ℚ _)).comp (zMap z) := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp [zMap]
  rw [hlin, LinearMap.comp_apply, LinearMap.comp_apply, h, show (∏ s, η s) = _ from
    prod_edgeSigns hleg lam (σ₀ * τ), ← Int.cast_smul_eq_zsmul ℚ]
  congr 1
  push_cast
  ring

end FiniteTypeFoundations

end
