/-
The exchange rule for tangent data on fillings.
-/
import Canon.Lemmas.Bordism.P1.ExchangeFilling
import Canon.Lemmas.Bordism.P1.Proofs.CreaseDefect
import Canon.Lemmas.Manifold.Integral.Shell

/-!
# The exchange rule for Pontryagin integrals

Let closed three-manifolds `X_i ∪ Y_j` have fillings with tangent data adapted to p₁-structures
which agree on the common pieces.  For two indices `i` and `i'` the fillings glued along `Y_j` fill
`X_i ∪ -X_i'`, for every `j`, with the same data near the boundary, and so with the same defect.

## Main results

* `BordismB.exists_fillings_three_mul_sub_eq`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold

noncomputable section

namespace BordismB

variable {ι κ : Type*} {S : ClosedOrientedManifold 2} [Nonempty S.carrier]
  {M : ι → ClosedOrientedManifold 2} {N : κ → ClosedOrientedManifold 2}
  [∀ i, IsEmpty (M i).carrier] [∀ j, IsEmpty (N j).carrier]
  {X : ∀ i, BordismB (M i) S} {Y : ∀ j, BordismB S (N j)} {C : ∀ i j, BordismB (M i) (N j)}
  {u : ∀ i j, (X i).carrier → (C i j).carrier} {f : ∀ i j, (Y j).carrier → (C i j).carrier}
  {γ : P1Lift S.orientation 1} {α : ∀ i, P1Lift (X i).orientation 0}
  {β : ∀ j, P1Lift (Y j).orientation 0} {δ : ∀ i j, P1Lift (C i j).orientation 0}
  {hδ : ∀ i j, P1Lift.IsSmoothFamily fun _ : ℝ => δ i j}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))]
  [BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))]
  {W : ∀ i j, Bounding (𝓡∂ 3) (C i j).carrier (C i j).orientation}
  {D : ∀ i j, TangentData ((𝓡∂ 1).prod (𝓡∂ 3)) (W i j).carrier ((Fin 4 → ℂ) × G)}

/-- **The exchange rule for Pontryagin integrals.** -/
theorem exists_fillings_three_mul_sub_eq
    (h : ∀ i j, IsGluing (X i) (Y j) (C i j) (u i j) (f i j))
    (hβ : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ∀ w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) p, (β j).toFun ((Y j).inCollar p)
        (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) (Y j).inCollar p w) =
          γ.toFun p.2 (fun _ => w.1 0, w.2))
    (hu : ∀ i j (w : (X i).carrier) (v : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      (δ i j).toFun (u i j w) (v.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) (u i j) w v.2) = (α i).toFun w v)
    (hf : ∀ i j (w : (Y j).carrier) (v : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
      (δ i j).toFun (f i j w) (v.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) (f i j) w v.2) = (β j).toFun w v)
    {R : ℝ} (hR : 0 < R) (hD : ∀ i j, (D i j).IsAdapted (hδ i j) R) {i i' : ι}
    {P : BordismB (M i) (M i')} {v : (X i).carrier → P.carrier} {v' : (X i').carrier → P.carrier}
    (hP : IsGluing (X i) (X i').reverse P v v') :
    ∃ Z : κ → Bounding (𝓡∂ 3) P.carrier P.orientation,
      (∀ j, ∃ k k', IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓡∂ 3)
        ((W i j).collar ∘ Prod.map id (f i j)) ((W i' j).reverse.collar ∘ Prod.map id (f i' j))
        (W i j).orientation (W i' j).reverse.orientation (Z j).orientation k k') ∧
      ∀ (j j' : κ) (n n' : ℤ), IsSignature 1 (Z j).orientation n →
        IsSignature 1 (Z j').orientation n' →
        3 * (n : ℝ) - (integral ((𝓡∂ 1).prod (𝓡∂ 3)) (W i j).orientation (D i j).form -
            integral ((𝓡∂ 1).prod (𝓡∂ 3)) (W i' j).orientation (D i' j).form) =
          3 * (n' : ℝ) - (integral ((𝓡∂ 1).prod (𝓡∂ 3)) (W i j').orientation (D i j').form -
            integral ((𝓡∂ 1).prod (𝓡∂ 3)) (W i' j').orientation (D i' j').form) := by
  have hX : ∀ i j, coframeAlong (𝓡∂ 3) (𝓡∂ 3) (δ i j).coframe (u i j) = (α i).coframe :=
    fun i j => funext fun w => ContinuousLinearMap.ext fun v => hu i j w (0, v)
  have hY : ∀ i j, coframeAlong (𝓡∂ 3) (𝓡∂ 3) (δ i j).coframe (f i j) = (β j).coframe :=
    fun i j => funext fun w => ContinuousLinearMap.ext fun v => hf i j w (0, v)
  choose ε hε hβ using hβ
  have hS : ∀ (i : ι) (j j' : κ) (r : ℝ × S.carrier), r.1 < min (ε j) (ε j') →
      coframeAlong (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) (δ i j).coframe
          (bicollar (X i) (Y j) (u i j) (f i j)) r =
        coframeAlong (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) (δ i j').coframe
          (bicollar (X i) (Y j') (u i j') (f i j')) r := by
    rintro i j j' ⟨t, y⟩ ht
    refine ContinuousLinearMap.ext fun w => ?_
    rcases le_total t 0 with h0 | h0
    · exact ((h i j).toFun_bicollar_left (hu i j) h0 y w).trans
        ((h i j').toFun_bicollar_left (hu i j') h0 y w).symm
    · have hp : ∀ j, t < ε j → (β j).toFun ((Y j).inCollar (halfLineMk t, y))
          (0, mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) (Y j).inCollar (halfLineMk t, y)
            (EuclideanSpace.single 0 w.1, w.2)) = γ.toFun y (fun _ => w.1, w.2) := fun j hj => by
        refine (hβ j (halfLineMk t, y) ((halfLineCoord_mk_of_nonneg h0).trans_lt hj) _).trans ?_
        simp
      exact ((h i j).toFun_bicollar_right (hf i j) h0 y w).trans ((hp j
        (lt_of_lt_of_le ht (min_le_left _ _))).trans ((hp j' (lt_of_lt_of_le ht
          (min_le_right _ _))).symm.trans ((h i j').toFun_bicollar_right (hf i j') h0 y w).symm))
  have hB : ∀ j, (W i' j).reverse.IsNormalData (D i' j).reflect 1 (δ i' j).coframe R := fun j => by
    have h := (hD i' j).isNormalData.reverse
    rwa [neg_neg] at h
  choose Z k k' p hZ hp hc δ₀ hδ₀ hr using fun j => exists_glued_filling (h i j) (h i' j) hP (W i j)
    (W i' j).reverse (D i j) (D i' j).reflect hR (hD i j).isNormalData (hB j)
    (P1Lift.isSmoothCoframeAt_coframe (hδ i j)) (δ i j).isInvertible_complexExtension_coframe
    fun y => congrFun ((hY i j).trans (hY i' j).symm) y
  refine ⟨Z, fun j => ⟨k j, k' j, hZ j⟩, fun j j' n n' hn hn' => ?_⟩
  obtain ⟨d, hd, hdm⟩ := exists_between (show 0 < min (min (δ₀ j) (δ₀ j')) (min (ε j) (ε j') / 5) by
    have := hδ₀ j; have := hδ₀ j'; have := hε j; have := hε j'; positivity)
  have h1 : d ≤ δ₀ j := (hdm.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have h2 : d ≤ δ₀ j' := (hdm.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have h3 : 5 * d ≤ min (ε j) (ε j') := by linarith [hdm.trans_le (min_le_right _ _)]
  have h4 : ∀ j, integral ((𝓡∂ 1).prod (𝓡∂ 3)) (W i' j).reverse.orientation (D i' j).reflect.form =
      -integral ((𝓡∂ 1).prod (𝓡∂ 3)) (W i' j).orientation (D i' j).form := fun j => by
    rw [TangentData.form_reflect]
    exact integral_orientation_neg _ _
  have h5 := IsReadNear.three_mul_sub_eq hP.isSeamGluing (X i).isLocalDiffeomorph_outCollar
    (X i).injective_outCollar (X i').isLocalDiffeomorph_outCollar (X i').injective_outCollar hd
    ((hr j).congr h1 h3 (fun r hr => by rw [hS i j j' _ hr]) (fun r hr => by rw [hS i' j j' _ hr])
      (fun r => by rw [hX i j, ← hX i j']) fun r => by rw [hX i' j, ← hX i' j'])
    ((hr j').congr h2 h3 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl)
    (hp j) (hp j') (hc j) (hc j') hn hn'
  have h6 : ∀ a b c d b' d' : ℝ, b = -b' → d = -d' → 3 * (n : ℝ) - (a + b) = 3 * n' - (c + d) →
      3 * (n : ℝ) - (a - b') = 3 * n' - (c - d') := by
    rintro a _ c _ b' d' rfl rfl h
    exact h
  exact h6 _ _ _ _ _ _ (h4 j) (h4 j') h5

end BordismB

end
