import Canon.Goldman.CupPairing
import Canon.AlgebraicGeometry.CharacterVariety.Goldman
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.Goldman.LieGroup.QuaternionSwitch
import Canon.Lemmas.Goldman.Representation.PlanarForm
import Canon.Lemmas.Goldman.Representation.RealLine
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Goldman.Torus.Winding

/-!
# The Goldman pairing in group cohomology: tests

The pairing of a single cell, with the action of its first letter on the second cochain; every
representative of the fundamental class of a closed surface is a cycle; the chain of the square with
its sign; agreement with the form on cocycles of character varieties; and on the flat torus every
representative of the fundamental class pairs the two winding homomorphisms to `1`, the reversed
orientation and the zero chain being thereby excluded.  On the source's domain (a closed surface,
an invariant symmetric form, a fundamental cycle) it is a pairing of the first cohomology.
-/

noncomputable section

namespace Goldman

namespace CupPairingSanity

open scoped Manifold ContDiff Quaternion
open AlgebraicTopology Manifold Goldman.RealLine
open Goldman.QuaternionSwitch (genI genJ turn turn_ne_zero)

section Cells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type*} [Group π]
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (φ : π →* G)
  (u v : π → GroupLieAlgebra 𝓘(ℝ, E) G)

/-- A single cell pairs to `n` times `B (u a, Ad (φ a) (v b))`. -/
theorem cupPairing_single (a b : π) (n : ℤ) :
    cupPairing 𝓘(ℝ, E) B φ (Finsupp.single (a, b) n) u v =
      n • B (u a) (LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (v b)) :=
  Finsupp.sum_single_index (zero_smul ℤ _)

/-- The pairing is additive in the chain. -/
theorem cupPairing_add (c d : π × π →₀ ℤ) :
    cupPairing 𝓘(ℝ, E) B φ (c + d) u v =
      cupPairing 𝓘(ℝ, E) B φ c u v + cupPairing 𝓘(ℝ, E) B φ d u v :=
  Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) fun _ _ _ => add_smul _ _ _

/-- On a cycle a coboundary pairs to `0` with every cocycle. -/
theorem cupPairing_coboundary_left
    (hB : ∀ g X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G g X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G g Y) = B X Y)
    (hv : ∀ a b, v (a * b) = v a + LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (v b))
    (c : π × π →₀ ℤ)
    (hc : ∀ h : π → ℝ, (c.sum fun ab n => n • (h ab.1 + h ab.2 - h (ab.1 * ab.2))) = 0)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    cupPairing 𝓘(ℝ, E) B φ c
      (fun a => LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) X - X) v = 0 := by
  refine Eq.trans ?_ (hc fun a => B X (v a))
  refine Finsupp.sum_congr fun ab _ => congrArg _ ?_
  simp only [map_sub, LinearMap.sub_apply, hB, hv, map_add]
  abel

/-- On a cycle every cocycle pairs to `0` with a coboundary. -/
theorem cupPairing_coboundary_right
    (hB : ∀ g X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G g X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G g Y) = B X Y)
    (hu : ∀ a b, u (a * b) = u a + LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (u b))
    (c : π × π →₀ ℤ)
    (hc : ∀ h : π → ℝ, (c.sum fun ab n => n • (h ab.1 + h ab.2 - h (ab.1 * ab.2))) = 0)
    (Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    cupPairing 𝓘(ℝ, E) B φ c u
      (fun a => LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) Y - Y) = 0 := by
  refine Eq.trans ?_ (hc fun a => -B (u a) (LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) Y))
  refine Finsupp.sum_congr fun ab _ => congrArg _ ?_
  simp only [map_sub, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, hB, hu]
  abel

/-- The boundary `[b|e] - [ab|e] + [a|be] - [a|b]` of a 3-cell pairs two cocycles to `0`. -/
theorem cupPairing_boundary
    (hB : ∀ g X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G g X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G g Y) = B X Y)
    (hu : ∀ a b, u (a * b) = u a + LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (u b))
    (hv : ∀ a b, v (a * b) = v a + LieGroup.adRepresentation 𝓘(ℝ, E) G (φ a) (v b))
    (a b e : π) :
    cupPairing 𝓘(ℝ, E) B φ
      (Finsupp.single (b, e) 1 + Finsupp.single (a * b, e) (-1) + Finsupp.single (a, b * e) 1 +
        Finsupp.single (a, b) (-1)) u v = 0 := by
  simp only [cupPairing_add, cupPairing_single, one_smul, neg_one_smul, hu, hv, map_add,
    map_mul, Module.End.mul_apply, LinearMap.add_apply, hB]
  abel

end Cells

/-- At `gen ↦ 1 + k` the cell `[gen | gen]` pairs `i` with `j` to `-1`: the group acts on the
second cochain, by `Ad` of the first letter. -/
theorem cupPairing_twisted :
    cupPairing 𝓘(ℝ, ℍ[ℝ]) planarForm (ofGen (Units.mk0 turn turn_ne_zero))
      (Finsupp.single (gen, gen) 1) (fun _ => genI) (fun _ => genJ) = -1 := by
  refine (cupPairing_single (E := ℍ[ℝ]) (G := ℍ[ℝ]ˣ) planarForm _ _ _ gen gen 1).trans ?_
  rw [one_smul, ofGen_gen]
  have hr : turn.re = 1 ∧ turn.imI = 0 ∧ turn.imJ = 0 ∧ turn.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hi : genI.re = 0 ∧ genI.imI = 1 ∧ genI.imJ = 0 ∧ genI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : genJ.re = 0 ∧ genJ.imI = 0 ∧ genJ.imJ = 1 ∧ genJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have h : turn * genJ = -genI * turn := by ext <;> simp [hr, hi, hj]
  have hAd : @id ℍ[ℝ] (LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (Units.mk0 turn turn_ne_zero)
      genJ) = -genI := by
    refine (Units.mfderiv_conj_apply (Units.mk0 turn turn_ne_zero) genJ).trans ?_
    show turn * genJ * turn⁻¹ = -genI
    rw [h, mul_inv_cancel_right₀ turn_ne_zero]
  show (genI.imI * (@id ℍ[ℝ] _).imI + genI.imJ * (@id ℍ[ℝ] _).imJ) = -1
  rw [hAd]
  simp [hi]

/-- At `gen ↦ 1 + k` the cell `[gen | 1]` pairs `i` with `j` to `-1`: it is the first letter of a
cell, not the second, that acts on the second cochain. -/
theorem cupPairing_firstLetter :
    cupPairing 𝓘(ℝ, ℍ[ℝ]) planarForm (ofGen (Units.mk0 turn turn_ne_zero))
      (Finsupp.single (gen, 1) 1) (fun _ => genI) (fun _ => genJ) = -1 := by
  refine (cupPairing_single (E := ℍ[ℝ]) (G := ℍ[ℝ]ˣ) planarForm _ _ _ gen 1 1).trans ?_
  refine Eq.trans ?_ cupPairing_twisted
  exact (cupPairing_single (E := ℍ[ℝ]) (G := ℍ[ℝ]ˣ) planarForm (ofGen (Units.mk0 turn turn_ne_zero))
    (fun _ => genI) (fun _ => genJ) gen gen 1).symm

/-- On a commutative group the square `[a|b] - [b|a]` pairs antisymmetrically. -/
theorem cupPairing_square (φ : Multiplicative ℤ →* ℝˣ)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ))
    (u v : Multiplicative ℤ → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (a b : Multiplicative ℤ) :
    cupPairing 𝓘(ℝ, ℝ) B φ (Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1) u v =
      B (u a) (v b) - B (u b) (v a) := by
  have had : ∀ g X, LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ g X = X := fun g X => by
    refine (Units.mfderiv_conj_apply (R := ℝ) g X).trans ?_
    show (g : ℝ) * @id ℝ X * (↑g⁻¹ : ℝ) = @id ℝ X
    rw [mul_comm (g : ℝ), mul_assoc, Units.mul_inv, mul_one]
  rw [sub_eq_add_neg, ← Finsupp.single_neg, cupPairing_add, cupPairing_single, cupPairing_single,
    had, had, one_smul, neg_one_smul, sub_eq_add_neg]

/-- On cocycles the pairing is the form of `CharacterVariety.goldmanCocycleForm`. -/
theorem cupPairing_eq_goldmanCocycleForm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {π : Type} [Group π] (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (φ : π →* G)
    (c : π × π →₀ ℤ)
    (u v : groupCohomology.cocycles₁
      (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ)) :
    cupPairing 𝓘(ℝ, E) B φ c u v =
      CharacterVariety.goldmanCocycleForm (LieGroup.adRepresentation 𝓘(ℝ, E) G) B φ
        (c.mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero) u v := by
  rw [CharacterVariety.goldmanCocycleForm, Finsupp.sum_mapRange_index (fun a => by simp),
    cupPairing, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, zsmul_eq_mul]
  rfl

section Surface

/-- Every representative of the fundamental class of a closed surface is a cycle of the bar
complex: it kills every coboundary. -/
theorem fundamentalGroupCycle_isCycle {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c) (h : (FundamentalGroup S x)ᵐᵒᵖ → ℤ) :
    Finsupp.linearCombination ℤ (fun ab => h ab.1 + h ab.2 - h (ab.1 * ab.2)) c = 0 :=
  hc.linearCombination_coboundary oS hS h

/-- **The source's pairing.**  For a closed surface of positive genus, an invariant symmetric form
and a representative of the fundamental class, the value on two cocycles is a function of their
cohomology classes alone, the same for every representative. -/
theorem cupPairing_eq_of_H1π_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hg : 1 ≤ g) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (hB : B.IsSymm)
    (hinv : ∀ (k : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G k X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G k Y) = B X Y)
    (φ : (FundamentalGroup S x)ᵐᵒᵖ →* G)
    {c c' : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c) (hc' : IsFundamentalGroupCycle oS x c')
    {u u' v v' : groupCohomology.cocycles₁
      (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ)}
    (hu : groupCohomology.H1π (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ) u =
      groupCohomology.H1π (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ) u')
    (hv : groupCohomology.H1π (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ) v =
      groupCohomology.H1π (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ) v') :
    cupPairing 𝓘(ℝ, E) B φ c' u' v' = cupPairing 𝓘(ℝ, E) B φ c u v := by
  let Bl : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := B
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ Bl)
  have hBc : ∀ (k : G) (a b : E), Bc (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) k a)
      (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) k b) = Bc a b := fun k a b =>
    (congrArg₂ (fun s t : E => Bl s t) (adRepresentation_apply k a)
      (adRepresentation_apply k b)).symm.trans (hinv k a b)
  have hlc : ∀ (d : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ)
      (f : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → ℝ),
      Finsupp.linearCombination ℤ f d = ∑ ab ∈ d.support, (d ab : ℝ) * f ab := fun d f => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  have cob : ∀ {w w' : groupCohomology.cocycles₁
        (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ)},
      groupCohomology.H1π (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ) w =
        groupCohomology.H1π (CharacterVariety.adRep (LieGroup.adRepresentation 𝓘(ℝ, E) G) φ) w' →
      ∃ X : E, ∀ γ, cocycleValues φ w' γ =
        cocycleValues φ w γ + (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) (φ γ) X - X) := by
    intro w w' h
    obtain ⟨X, hX⟩ := (H1π_eq_zero_iff_cocycleValues (w' - w)).1 (by rw [map_sub, h, sub_self])
    exact ⟨X, fun γ => by rw [← hX γ, map_sub, Pi.sub_apply, add_sub_cancel]⟩
  obtain ⟨X, hX⟩ := cob hu
  obtain ⟨Y, hY⟩ := cob hv
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨r, -, hval⟩ := exists_forall_linearCombination_eq_handleSum oS ℝ hS hg e
  rw [cupPairing_eq_cupSum B Bc (fun _ _ => rfl), cupPairing_eq_cupSum B Bc (fun _ _ => rfl),
    cupSum_congr_coboundary hBc (fun a b => hB.eq a b)
      (fun h => (hlc c' _).symm.trans (hc'.linearCombination_coboundary oS hS h))
      (cocycleValues_mul u) (cocycleValues_mul v) hX hY]
  let f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℝ := fun a b =>
    Bc (cocycleValues φ u a) (LieGroup.ChartCalculus.chartAd 𝓘(ℝ, E) (φ a) (cocycleValues φ v b))
  have hf : ∀ a b k, f b k + f a (b * k) = f (a * b) k + f a b :=
    cup_cocycle hBc (cocycleValues_mul u) (cocycleValues_mul v)
  have hf1 : f 1 1 = 0 := by
    show Bc (cocycleValues φ u 1) _ = 0
    rw [adCocycle_one (cocycleValues_mul u), map_zero]
    rfl
  exact ((hlc c' fun ab => f ab.1 ab.2).symm.trans ((hval c' hc' f hf hf1).trans
    (hval c hc f hf hf1).symm)).trans (hlc c _)

end Surface

section Torus

/-- **The torus.**  Every representative of the fundamental class of the standard orientation
pairs the windings along the first and the second direction to `1`, and in the other order to
`-1`. -/
theorem cupNumber_torus
    {c : (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ × (FundamentalGroup (FlatTorus 2) 0)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle (FlatTorus.orientation 2) 0 c) :
    Torus.cupNumber 0 1 c = 1 ∧ Torus.cupNumber 1 0 c = -1 := by
  have := Manifold.FlatTorus.isPathConnected_torus 2
  have : IsManifold (𝓡 2) 1 (FlatTorus 2) := IsManifold.of_le (n := ∞) (by simp)
  have hz := FlatTorus.isFundamentalCycle_fundamentalCycle
  have hzO : IsOrientedFundamentalChain
      (fun (z : singularChain (FlatTorus 2) 2) y =>
        Manifold.IsLocalCycleAt (FlatTorus.orientation 2) z y)
      (Set.univ : Set (FlatTorus 2)) FlatTorus.fundamentalCycle :=
    ⟨by rw [hz.boundary_eq_zero]; exact Submodule.zero_mem _, fun y _ =>
      hz.2.2 y BoundarylessManifold.isInteriorPoint⟩
  have hv : ∀ φ : singularCochain (FlatTorus 2) ℚ 1,
      IsVanishingOn φ (Set.univ : Set (FlatTorus 2))ᶜ := fun φ σ hσ =>
    absurd (Set.mem_univ _) (hσ (stdSimplex.vertex 0))
  have hcup : ∀ φ ψ : singularCochain (FlatTorus 2) ℚ 1,
      cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 φ ψ = cochainCup (LinearMap.mul ℚ ℚ) 1 1 φ ψ :=
    fun _ _ => rfl
  constructor
  · refine (hc.linearCombination_mul_eq_selfPairing (FlatTorus.orientation 2) (Torus.windHom 0)
      (Torus.windHom 1)).trans ?_
    simp only [Torus.windHom, if_pos, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    refine (Oriented.selfPairing_mk_eq _ _ (FlatTorus.windingCocycleOne ℚ).2
      (FlatTorus.windingCocycleTwo ℚ).2 isCompact_univ (hv _) hzO).trans ?_
    rw [hcup, FlatTorus.linearCombination_cochainCup_fundamentalCycle,
      FlatTorus.windingCocycleOne_lower, FlatTorus.windingCocycleTwo_left,
      FlatTorus.windingCocycleOne_left, FlatTorus.windingCocycleTwo_lower]
    norm_num
  · refine (hc.linearCombination_mul_eq_selfPairing (FlatTorus.orientation 2) (Torus.windHom 1)
      (Torus.windHom 0)).trans ?_
    simp only [Torus.windHom, if_pos, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    refine (Oriented.selfPairing_mk_eq _ _ (FlatTorus.windingCocycleTwo ℚ).2
      (FlatTorus.windingCocycleOne ℚ).2 isCompact_univ (hv _) hzO).trans ?_
    rw [hcup, FlatTorus.linearCombination_cochainCup_fundamentalCycle,
      FlatTorus.windingCocycleOne_lower, FlatTorus.windingCocycleTwo_left,
      FlatTorus.windingCocycleOne_left, FlatTorus.windingCocycleTwo_lower]
    norm_num

/-- The torus has a representative of its fundamental class, and the zero chain is none. -/
theorem exists_isFundamentalGroupCycle_torus :
    (∃ c, IsFundamentalGroupCycle (FlatTorus.orientation 2) (0 : FlatTorus 2) c) ∧
      ¬ IsFundamentalGroupCycle (FlatTorus.orientation 2) (0 : FlatTorus 2) 0 := by
  have := Manifold.FlatTorus.isPathConnected_torus 2
  refine ⟨⟨_, FlatTorus.fundamentalCycle, fun y => PathConnectedSpace.somePath 0 y,
    FlatTorus.isFundamentalCycle_fundamentalCycle, by rw [sub_self]; exact Submodule.zero_mem _⟩,
    fun h => ?_⟩
  have h1 := (cupNumber_torus h).1
  simp [Torus.cupNumber] at h1

end Torus

end CupPairingSanity

end Goldman

end
