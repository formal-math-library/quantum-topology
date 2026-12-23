/-
The sign of the lifts of the changes of frames of a closed 4-manifold is characteristic.
-/
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.ChernParity
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.ModTwoDuality
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.OffPoints
import Canon.Lemmas.Manifold.SpincFour.Existence.ParityValue
import Canon.Lemmas.Manifold.SpincFour.IndexFormula
import Canon.Lemmas.Manifold.SpincFour.TwistedIndex

/-!
# Characteristic cocycles from the changes of frames

On a closed oriented Riemannian 4-manifold the lifts of the changes of frames to pairs of unit
quaternions compose up to a sign.  An integral cocycle `χ` with the parity of this sign on small
simplices belongs to a spin-c structure with `c₁² = χ ⌣ χ`.  The squares of such cocycles agree
modulo eight by the index theorem, so `n ⌣ n` and `n ⌣ χ` have the same parity for every integral
cocycle `n`.  By duality modulo two it is enough that `χ` has the parity of the sign, up to a
coboundary, off finitely many points.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_isChernSquare_of_sign`: the spin-c structure.
* `ComparisonTheorems.QuadraticLinking.even_self_sub_of_sign`: cocycles with the parity of the sign.
* `ComparisonTheorems.QuadraticLinking.even_self_sub_of_off_points`: the same off finitely many points.
-/

open Bundle Set Metric AlgebraicTopology CechDeRham Manifold Manifold.SpincStructureFour
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

/-- **The Chern squares of two spin-c structures** of a closed 4-manifold differ by a multiple of
eight, by the index theorem. -/
theorem exists_eight_mul_of_isChernSquare {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
    {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : X => TangentSpace (𝓡 4) x)} {o : Orientation (𝓡 4) X}
    {S S' : SpincStructureFour g o} {A : DeterminantConnection S} {A' : DeterminantConnection S'}
    {q q' : ℝ} (hq : A.lineConnection.IsChernSquare o q)
    (hq' : A'.lineConnection.IsChernSquare o q') : ∃ k : ℤ, q' - q = 8 * k := by
  have h := A.eight_mul_index_add hq
  have h' := A'.eight_mul_index_add hq'
  rw [DeterminantConnection.index_twisted_eq_signature] at h h'
  exact ⟨_ - _, by rw [← h, ← h', add_sub_add_right_eq_sub, ← mul_sub, ← Int.cast_sub]⟩

variable {M : BordismB.ClosedOrientedManifold (2 + 2)}
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M.carrier => TangentSpace (𝓡 4) x)}

/-- **A cocycle with the parity of the sign is a first Chern class**, as far as its square shows:
some spin-c structure has a connection with this Chern square. -/
theorem exists_isChernSquare_of_sign (R : Retract 4 M.carrier) {W : M.carrier → Set M.carrier}
    {sgn : M.carrier → M.carrier → M.carrier → ZMod 2} (hW : ∀ p, IsOpen (W p) ∧ p ∈ W p)
    (hlift : ∀ (ι : Type) (pt : ι → M.carrier) (O : ι → Set M.carrier), (∀ i, IsOpen (O i)) →
      (∀ i, ∃ z, pt i ∈ W z ∧ O i ⊆ W z) →
        ∃ L : Existence.FrameLifts g M.orientation ι, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k))
    {δ : ℝ} (hδ : 0 < δ) {χ : singularCochain M.carrier ℤ 2}
    (hχ : χ ∈ singularCocyclesB ℤ M.carrier ℤ 2)
    (hpar : ∀ σ, R.IsSmallSimplex δ σ →
      ((χ σ : ℤ) : ZMod 2) = toSingular (fun v => sgn (v 0) (v 1) (v 2)) σ)
    {z : singularChain M.carrier (2 + 2)} (hz : IsFundamentalCycle M.orientation z) :
    ∃ (S : SpincStructureFour g M.orientation) (A : DeterminantConnection S),
      A.lineConnection.IsChernSquare M.orientation
        ((Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 χ χ) z : ℤ) : ℝ) := by
  have : Nonempty M.carrier := ⟨R.proj 0⟩
  obtain ⟨δ₁, hδ₁, hball⟩ := exists_preimage_ball_subset R hW
  obtain ⟨δ₂, hδ₂, hδ₂r, hstr⟩ := R.exists_isSmallSimplex_straight hδ
  set r := min δ₁ δ₂ / 2 with hr
  have hrpos : 0 < r := half_pos (lt_min hδ₁ hδ₂)
  have hr₂ : 2 * r ≤ δ₂ := by rw [hr]; linarith [min_le_right δ₁ δ₂]
  have hr₁ : r ≤ δ₁ := by rw [hr]; linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂]
  obtain ⟨ι, _, p, ρ, hρ, hp⟩ := R.exists_isPartition hrpos
  set O : ι → Set M.carrier := fun i => R.emb ⁻¹' ball (R.emb (p i)) r with hO
  obtain ⟨L, hLO, hLs⟩ := hlift ι p O
    (fun i => isOpen_ball.preimage R.smooth_emb.continuous) fun i => by
      obtain ⟨z, hz⟩ := hball (p i)
      exact ⟨z, hz (mem_ball_self hδ₁), fun y hy => hz (ball_subset_ball hr₁ hy)⟩
  have hnear : ∀ {k : ℕ} (a : Fin k → ι) (x : M.carrier), (∀ i, x ∈ L.baseSet (a i)) →
      R.Near δ₂ (p ∘ a) := by
    intro k a x hx i j
    have hi : x ∈ O (a i) := hLO ▸ hx i
    have hj : x ∈ O (a j) := hLO ▸ hx j
    calc dist (R.emb (p (a i))) (R.emb (p (a j)))
        ≤ dist (R.emb x) (R.emb (p (a i))) + dist (R.emb x) (R.emb (p (a j))) :=
          dist_triangle_left _ _ _
      _ < δ₂ := by linarith [mem_ball.1 (mem_preimage.1 hi), mem_ball.1 (mem_preimage.1 hj)]
  have hlifts : Existence.IsLift L ρ univ fun i j k => R.pull χ ![p i, p j, p k] := by
    refine ⟨hρ, fun i x hx => hLO ▸ mem_preimage.2 (mem_ball.2 (hp i x hx)), isOpen_univ, ?_, ?_⟩
    · intro i j k x _ hi hj hk
      have hv := hnear ![i, j, k] x (fun l => by fin_cases l <;> assumption)
      rw [comp_vec_three] at hv
      rw [hLs i j k ⟨x, ⟨hLO ▸ hi, hLO ▸ hj⟩, hLO ▸ hk⟩]
      exact (hpar _ (hstr 2 _ hv)).trans
        (R.pull_toSingular (fun v => sgn (v 0) (v 1) (v 2)) (hv.mono hδ₂r))
    · intro i j k l x _ hi hj hk hl
      have hv := hnear ![i, j, k, l] x (fun m => by fin_cases m <;> assumption)
      have h0 := R.coboundary_pull_eq_zero hχ (hv.mono hδ₂r)
      rw [show p ∘ ![i, j, k, l] = ![p i, p j, p k, p l] by funext m; fin_cases m <;> rfl,
        coboundary_four] at h0
      linarith
  refine ⟨hlifts.toStructure, hlifts.toConnection, (hlifts.hasCurvature.isChernSquare_iff _ _).2 ?_⟩
  have hform : cochainForm (𝓡 4) ρ 2
      (Existence.realCochain fun i j k => R.pull χ ![p i, p j, p k]) =
        R.form ρ p (intCochain χ) := by
    refine congrArg (cochainForm (𝓡 4) ρ 2) (funext fun t => ?_)
    show ((R.pull χ ![p (t 0), p (t 1), p (t 2)] : ℤ) : ℝ) = ((R.pull χ (p ∘ t) : ℤ) : ℝ)
    rw [show p ∘ t = ![p (t 0), p (t 1), p (t 2)] by funext m; fin_cases m <;> rfl]
  have hreal : singularCoboundary ℝ M.carrier ℝ 2 (intCochain χ) = 0 :=
    mem_singularCocycles_iff.1 (intCochain_mem_singularCocycles hχ)
  rw [hform, R.integral_wedgeForms_form M.orientation hρ hp (hr₂.trans hδ₂r) hreal hreal hz,
    cochainCup_intCochain, linearCombination_intCochain]

/-- **A cocycle with the parity of the sign is characteristic**: `φ ⌣ φ` and `φ ⌣ χ` have values of
one parity for every integral cocycle `φ`. -/
theorem even_self_sub_of_sign (R : Retract 4 M.carrier) {W : M.carrier → Set M.carrier}
    {sgn : M.carrier → M.carrier → M.carrier → ZMod 2} (hW : ∀ p, IsOpen (W p) ∧ p ∈ W p)
    (hlift : ∀ (ι : Type) (pt : ι → M.carrier) (O : ι → Set M.carrier), (∀ i, IsOpen (O i)) →
      (∀ i, ∃ z, pt i ∈ W z ∧ O i ⊆ W z) →
        ∃ L : Existence.FrameLifts g M.orientation ι, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k))
    {δ : ℝ} (hδ : 0 < δ) {χ φ : singularCochain M.carrier ℤ 2}
    (hχ : χ ∈ singularCocyclesB ℤ M.carrier ℤ 2)
    (hpar : ∀ σ, R.IsSmallSimplex δ σ →
      ((χ σ : ℤ) : ZMod 2) = toSingular (fun v => sgn (v 0) (v 1) (v 2)) σ)
    (hφ : φ ∈ singularCocyclesB ℤ M.carrier ℤ 2)
    {z : singularChain M.carrier (2 + 2)} (hz : IsFundamentalCycle M.orientation z) :
    Even (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ φ) z -
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ χ) z) := by
  obtain ⟨S, A, hA⟩ := exists_isChernSquare_of_sign R hW hlift hδ hχ hpar hz
  obtain ⟨S', A', hA'⟩ := exists_isChernSquare_of_sign R hW hlift hδ
    (χ := χ + (2 : ℤ) • φ) (Submodule.add_mem _ hχ (Submodule.smul_mem _ _ hφ)) (fun σ hσ => by
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [← hpar σ hσ]
      simp [h2]) hz
  obtain ⟨k, hk⟩ := exists_eight_mul_of_isChernSquare hA hA'
  rw [← Int.cast_sub, show (8 : ℝ) * k = ((8 * k : ℤ) : ℝ) by push_cast; rfl, Int.cast_inj] at hk
  have hcomm : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 χ φ) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ χ) z := by
    obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1
      (cochainCup_sub_mem_singularCoboundaries (k := 2) (LinearMap.mul ℤ ℤ) hχ hφ)
    have h0 := linearCombination_singularCoboundary_eq (R := ℤ) 3 ζ z
    rw [hζ, hz.boundary_eq_zero, map_zero, linearCombination_sub_fun, LinearMap.flip_mul,
      linearCombination_zsmul_fun, Even.neg_one_pow (by decide), one_smul] at h0
    exact sub_eq_zero.1 h0
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    linearCombination_add_fun, linearCombination_zsmul_fun, hcomm, smul_eq_mul] at hk
  exact ⟨k - Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ χ) z, by linarith⟩

/-- **A cocycle with the parity of the sign off finitely many points is characteristic.**  If the
integral cocycle `d` is modulo two the sum of a coboundary and of the sign on the small simplices
off every neighbourhood of a finite set, then `φ ⌣ φ` and `φ ⌣ d` have values of one parity for
every integral cocycle `φ`. -/
theorem even_self_sub_of_off_points (R : Retract 4 M.carrier) {W : M.carrier → Set M.carrier}
    {sgn : M.carrier → M.carrier → M.carrier → ZMod 2} (hW : ∀ p, IsOpen (W p) ∧ p ∈ W p)
    (hcoc : ∀ z a b c d, a ∈ W z → b ∈ W z → c ∈ W z → d ∈ W z →
      sgn b c d - sgn a c d + sgn a b d - sgn a b c = 0)
    (hlift : ∀ (ι : Type) (pt : ι → M.carrier) (O : ι → Set M.carrier), (∀ i, IsOpen (O i)) →
      (∀ i, ∃ z, pt i ∈ W z ∧ O i ⊆ W z) →
        ∃ L : Existence.FrameLifts g M.orientation ι, L.baseSet = O ∧
          ∀ i j k, (O i ∩ O j ∩ O k).Nonempty → L.sign i j k = sgn (pt i) (pt j) (pt k))
    {P : Set M.carrier} (hP : P.Finite) {d φ : singularCochain M.carrier ℤ 2}
    (hd : d ∈ singularCocyclesB ℤ M.carrier ℤ 2)
    (h : ∀ V, IsOpen V → P ⊆ V → ∃ δ, 0 < δ ∧ ∃ E : singularCochain M.carrier (ZMod 2) 1,
      ∀ σ, R.IsSmallSimplex δ σ → (∀ t, SingularSimplex.toMap σ t ∉ V) →
        ((d σ : ℤ) : ZMod 2) = singularCoboundary ℤ M.carrier (ZMod 2) 1 E σ +
          toSingular (fun v => sgn (v 0) (v 1) (v 2)) σ)
    (hφ : φ ∈ singularCocyclesB ℤ M.carrier ℤ 2) {z : singularChain M.carrier (2 + 2)}
    (hz : IsFundamentalCycle M.orientation z) :
    Even (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ φ) z -
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ d) z) := by
  -- the sign as a singular cocycle modulo two
  obtain ⟨δ₁, hδ₁, hball⟩ := exists_preimage_ball_subset R hW
  obtain ⟨s, hs, hsa⟩ := R.exists_cocycle_eq_toSingular hδ₁
    (fun v : Fin 3 → M.carrier => sgn (v 0) (v 1) (v 2)) fun v hv => by
      obtain ⟨z, hz⟩ := hball (v 0)
      have hmem : ∀ i, v i ∈ W z := fun i => hz (hv i 0)
      rw [show v = ![v 0, v 1, v 2, v 3] by funext i; fin_cases i <;> rfl, coboundary_four]
      exact hcoc z (v 0) (v 1) (v 2) (v 3) (hmem 0) (hmem 1) (hmem 2) (hmem 3)
  -- the cocycle modulo two differs from it by a coboundary
  have hD : (Int.castAddHom (ZMod 2) ∘ d - s : singularCochain M.carrier (ZMod 2) 2) ∈
      singularCocyclesB ℤ M.carrier (ZMod 2) 2 := by
    refine Submodule.sub_mem _ (mem_singularCocycles_iff.2 ?_) (mem_singularCocycles_iff.2 ?_)
    · rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ, mem_singularCocycles_iff.1 hd]
      exact funext fun _ => map_zero _
    · exact (singularCoboundary_comp_addMonoidHom_ringChange (ZMod 2) ℤ (AddMonoidHom.id _) s).trans
        (congrArg _ (mem_singularCocycles_iff.1 hs))
  obtain ⟨E, hE⟩ := mem_singularCoboundaries_succ_iff.1
    (mem_singularCoboundaries_of_forall_cochainCup_eq_zero hz hD fun a ha =>
      linearCombination_cochainCup_eq_zero_of_off_points R hP _ ha hD (fun V hV hPV => by
        obtain ⟨δ, hδ, E, hE⟩ := h V hV hPV
        refine ⟨min δ δ₁, lt_min hδ hδ₁, E, fun σ hσ hσV => ?_⟩
        rw [Pi.sub_apply, hsa σ (hσ.mono (min_le_right _ _)), sub_eq_iff_eq_add]
        exact hE σ (hσ.mono (min_le_left _ _)) hσV) hz.boundary_eq_zero)
  -- so an integral cocycle of its class has the parity of the sign
  let e : singularCochain M.carrier ℤ 1 := fun σ => ((E σ).val : ℤ)
  have he : singularCoboundary ℤ M.carrier ℤ 1 e ∈ singularCoboundariesB ℤ M.carrier ℤ 2 :=
    mem_singularCoboundaries_succ_iff.2 ⟨e, rfl⟩
  have h1 := even_self_sub_of_sign R hW hlift hδ₁ (χ := d - singularCoboundary ℤ M.carrier ℤ 1 e)
    (Submodule.sub_mem _ hd (mem_singularCocycles_of_mem_singularCoboundaries ℤ _ ℤ _ he))
    (fun σ hσ => by
      have h1 := congrFun (singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ
        (Int.castAddHom (ZMod 2)) e) σ
      rw [show (Int.castAddHom (ZMod 2) ∘ e : singularCochain M.carrier (ZMod 2) 1) = E from
        funext fun τ => by simp [e], hE] at h1
      rw [← hsa σ hσ, Pi.sub_apply, Int.cast_sub]
      exact sub_eq_of_eq_add (eq_add_of_sub_eq' h1)) hφ hz
  obtain ⟨ζ, hζ⟩ := mem_singularCoboundaries_succ_iff.1
    (cochainCup_mem_singularCoboundaries_right (q := 2) (LinearMap.mul ℤ ℤ) hφ he)
  have h0 := linearCombination_singularCoboundary_eq (R := ℤ) 3 ζ z
  rw [hζ, hz.boundary_eq_zero, map_zero] at h0
  rwa [map_sub, linearCombination_sub_fun, h0, sub_zero] at h1

end ComparisonTheorems.QuadraticLinking

end
