/-
One family of field maps of interpolating data in every order, with the linearised operator.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOnePiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldSmooth

/-!
# The field maps of interpolating data

Smooth maps with the values of the field of a moving equation are fixed by density of the smooth
fields, so their derivatives and the brackets give the linearised operator, and both are constant
where the frames and the gradients are.  For interpolating data this gives one family in every
order from the second, compatible with the inclusions, with everything the gluing asks.

## Main results

* `FarTopology.InstantonClosed.fderiv_add_eq_of_values`: the derivative from the values.
* `FarTopology.InstantonClosed.exists_homotopyFieldData`: the maps in every order.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Calculus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {L R K K' : ℝ → X →L[ℝ] X}
  {Ψ : ℝ → X → X}

/-- A continuous map with the values of the field on a dense subspace is the field, and its
derivative with brackets of the right values is that of the field with its brackets. -/
theorem lowerOrderField_of_values {S : Type*} [AddCommGroup S] [Module ℝ S] (E : S →ₗ[ℝ] X)
    (hE : DenseRange E)
    {B : X →L[ℝ] X →L[ℝ] X} {f : X →L[ℝ] X} {q : S →ₗ[ℝ] S →ₗ[ℝ] S} {p : S →ₗ[ℝ] S}
    (hB : ∀ u v, B (E u) (E v) = E (q u v)) (hf : ∀ u, f (E u) = E (p u)) {t : ℝ}
    {l ρ k k' : S →ₗ[ℝ] S} (hL : ∀ u, L t (E u) = E (l u)) (hR : ∀ u, R t (E u) = E (ρ u))
    (hK : ∀ u, K t (E u) = E (k u)) (hK' : ∀ u, K' t (E u) = E (k' u))
    (hΨ : Differentiable ℝ (Ψ t)) {g : S → S} (hg : ∀ u, Ψ t (E (k' u)) = E (g u))
    {Φ : X → X} (hΦc : Continuous Φ)
    (hΦ : ∀ u, Φ (E u) = E (l u + ρ (q (p u) (u - (1 / 2 : ℝ) • p u)) + k (g u))) :
    Φ = lowerOrderField L R K K' (secondBracket B f) Ψ t ∧
      ∀ (Λ : X →L[ℝ] X →L[ℝ] X), (∀ u v, Λ (E u) (E v) = E (ρ (q u v - p (q u v)))) →
        ∀ u v w, fderiv ℝ (Ψ t) (E (k' u)) (E (k' v)) = E w →
          fderiv ℝ Φ (E u) (E v) + Λ (E u) (E v) =
            E (l v + ρ (q (p u) (v - (1 / 2 : ℝ) • p v) + q (p v) (u - (1 / 2 : ℝ) • p u) +
              (q u v - p (q u v))) + k w) := by
  obtain ⟨hval, hder⟩ := lowerOrderField_values (L := L) (R := R) (K := K) (K' := K') (Ψ := Ψ)
    E hB hf hL hR hK hK' hΨ
  have heq : Φ = lowerOrderField L R K K' (secondBracket B f) Ψ t := funext fun x => by
    induction x using hE.induction_on with
    | hp =>
      exact isClosed_eq hΦc (continuous_iff_continuousAt.2 fun y =>
        (hasFDerivAt_lowerOrderField L R K K' _ hΨ y).continuousAt)
    | ih u => rw [hΦ, hval u _ (hg u)]
  refine ⟨heq, fun Λ hΛ u v w hw => ?_⟩
  rw [← hder u v w hw, heq, hΛ]
  show _ = _ + R t (B (E u) (E v) - f (B (E u) (E v)))
  rw [hB, hf, ← map_sub, hR]

/-- One Lipschitz constant for a smooth family with derivatives bounded on balls and a bounded
path of bilinear maps. -/
theorem exists_lipschitz_fieldMaps {Φ : ℝ × X → X} (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l Φ z‖ ≤ C)
    {Λ : ℝ → X →L[ℝ] X →L[ℝ] X} (hΛ : IsBddSmooth 0 Λ) :
    (∀ t, Differentiable ℝ fun x => Φ (t, x)) ∧
      Continuous (Function.uncurry fun t => fderiv ℝ fun x => Φ (t, x)) ∧
      ∀ r, ∃ c, 0 ≤ c ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ (t, x) - Φ (t, y)‖ ≤ c * ‖x - y‖ ∧
          ‖fderiv ℝ (fun x => Φ (t, x)) x - fderiv ℝ (fun x => Φ (t, x)) y‖ ≤ c * ‖x - y‖ ∧
          ‖Λ t x - Λ t y‖ ≤ c * ‖x - y‖ := by
  obtain ⟨hd, hD⟩ := differentiable_of_uncurry (Ψ := fun t x => Φ (t, x)) hΦ
  refine ⟨hd, hD, fun r => ?_⟩
  obtain ⟨c, hcl⟩ := exists_lipschitz_of_bound_uncurry (Ψ := fun t x => Φ (t, x)) hΦ
    (fun l R => (hb l R).imp fun C hC t y hy => hC (t, y) hy) r
  obtain ⟨C, hC⟩ := hΛ.exists_bound
  refine ⟨max |c| C, (abs_nonneg c).trans (le_max_left _ _), fun t x y hx hy => ?_⟩
  have hm := fun {a : ℝ} (ha : a ≤ max |c| C) =>
    mul_le_mul_of_nonneg_right ha (norm_nonneg (x - y))
  obtain ⟨h1, h2⟩ := hcl t x y hx hy
  refine ⟨h1.trans (hm ((le_abs_self c).trans (le_max_left _ _))),
    h2.trans (hm ((le_abs_self c).trans (le_max_left _ _))), ?_⟩
  rw [← map_sub]
  exact ((Λ t).le_opNorm _).trans (hm ((hC t).trans (le_max_right _ _)))

end Calculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  (F : ℝ → OrientedFrame o)
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {G : ℝ → Form M → Form M} (hG : ∀ t b, IsConnection b → IsConnection (G t b))

include hF hG in
/-- Continuous maps with the values of the moving field are constant on the rays on which the
frames and the gradients are. -/
theorem eq_of_ray_of_values {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {Ψ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    (hΨd : ∀ t, Differentiable ℝ (Ψ t))
    {Φ : ℝ × Completion (PairFields e) → Completion (PairFields e)} (hΦc : Continuous Φ)
    (hΨ : ∀ t (u : PairFields e),
      Ψ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (formField e (G t (toPair u).2) (hG t _ (isSmoothPair_toPair u).2.2)))
    (hΦ : ∀ t u, Φ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingTerm e F hF hG t u)) :
    (∀ t, R ≤ t → Ψ t = Ψ R → ∀ x, Φ (t, x) = Φ (R, x)) ∧
      ∀ t, t ≤ -R → Ψ t = Ψ (-R) → ∀ x, Φ (t, x) = Φ (-R, x) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨L, P, K, K', C, -, -, -, -, -, hv, hright, hleft⟩ := exists_equationLifts F hF hn hl hr
  have heq := fun t => (lowerOrderField_of_values (L := L) (R := P) (K := K) (K' := K') (Ψ := Ψ)
    (hT.embed n) (hT.denseRange_embed n) (q := bracketMap) (p := formPart)
    (fun u v => SolvableOperator.scaleMap₂_embed
      (isScaleBounded₂_bracketMap (e := e) isConnection_trivial hn) u v)
    (fun u => SolvableOperator.scaleMap_embed
      (isJetBounded_formPart.isScaleBounded isConnection_trivial hn) u)
    (t := t) (fun u => (hv t u).1) (fun u => (hv t u).2.1) (fun u => (hv t u).2.2.1)
    (fun u => (hv t u).2.2.2) (hΨd t) (fun u => hΨ t _)
    (hΦc.comp (continuous_const.prodMk continuous_id)) (fun u => hΦ t u)).1
  refine ⟨fun t ht hΨt x => ?_, fun t ht hΨt x => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hright t ht
    rw [show Φ (t, x) = _ from congrFun (heq t) x, show Φ (_, x) = _ from congrFun (heq _) x]
    simp only [lowerOrderField, h1, h2, h3, h4, hΨt]
  · obtain ⟨h1, h2, h3, h4⟩ := hleft t ht
    rw [show Φ (t, x) = _ from congrFun (heq t) x, show Φ (_, x) = _ from congrFun (heq _) x]
    simp only [lowerOrderField, h1, h2, h3, h4, hΨt]

include hF hG in
/-- **The derivative from the values**: maps with the values of the moving field and of the
brackets of the moving gauge fixing give the linearised equation at a form. -/
theorem fderiv_add_eq_of_values {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {Ψ : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    (hΨd : ∀ t, Differentiable ℝ (Ψ t))
    {Φ : ℝ × Completion (PairFields e) → Completion (PairFields e)} (hΦc : Continuous Φ)
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΨ : ∀ t (u : PairFields e),
      Ψ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (formField e (G t (toPair u).2) (hG t _ (isSmoothPair_toPair u).2.2)))
    (hΦ : ∀ t u, Φ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingTerm e F hF hG t u))
    (hΛ : ∀ t u v, Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
          (bracketMap u v - formPart (bracketMap u v))))
    (t : ℝ) (b : Form M) (hb : IsConnection b) (v w : PairFields e)
    (hw : fderiv ℝ (Ψ t)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
            (formField e b hb)))
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) v)) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n w) :
    fderiv ℝ (fun x => Φ (t, x))
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formField e b hb))
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) +
        Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formField e b hb))
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) v +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
            (bracketMap (formField e b hb) v) +
          mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) w) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨L, P, K, K', C, -, -, -, -, -, hv, -, -⟩ := exists_equationLifts F hF hn hl hr
  obtain ⟨-, hder⟩ := lowerOrderField_of_values (L := L) (R := P) (K := K) (K' := K') (Ψ := Ψ)
    (hT.embed n) (hT.denseRange_embed n) (q := bracketMap) (p := formPart)
    (fun u v => SolvableOperator.scaleMap₂_embed
      (isScaleBounded₂_bracketMap (e := e) isConnection_trivial hn) u v)
    (fun u => SolvableOperator.scaleMap_embed
      (isJetBounded_formPart.isScaleBounded isConnection_trivial hn) u)
    (t := t) (fun u => (hv t u).1) (fun u => (hv t u).2.1) (fun u => (hv t u).2.2.1)
    (fun u => (hv t u).2.2.2) (hΨd t) (fun u => hΨ t _)
    (hΦc.comp (continuous_const.prodMk continuous_id)) (fun u => hΦ t u)
  refine (hder (Λ t) (hΛ t) (formField e b hb) v w hw).trans ?_
  rw [formPart_formField, bracketMap_gaugePart_add hb v]

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- Maps with the values in an order give the linearised operator and are constant on the rays. -/
theorem isLinearisedField_of_values {n : ℕ} (hn : 2 ≤ n)
    {Φ : ℝ × Completion (PairFields e) → Completion (PairFields e)} (hΦc : Continuous Φ)
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦ : ∀ t u, Φ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb)
          t u))
    (hΛ : ∀ t u v, Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
          (bracketMap u v - formPart (bracketMap u v)))) :
    IsLinearisedField H n (fun t x => Φ (t, x)) Λ ∧
      (∀ t, 1 ≤ t → (fun x => Φ (t, x)) = fun x => Φ (1, x)) ∧
      ∀ t, t ≤ -1 → (fun x => Φ (t, x)) = fun x => Φ (-1, x) := by
  obtain ⟨Ψ, hΨc, -, hΨv, hΨd, hΨr, hΨl⟩ := exists_gradientMaps H hn
  have hl : ∀ t, t ≤ -1 → H.frame t = H.frame (-1) := fun t ht => by
    rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)]
  have hr : ∀ t, 1 ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  obtain ⟨hray, hray'⟩ := eq_of_ray_of_values H.frame H.smooth_frame
    (fun s _ hb => isConnection_baseGradient H s hb) hn hl hr
    (differentiable_of_uncurry hΨc).1 hΦc (fun t u => hΨv t u _) hΦ
  refine ⟨fun t A hA w => ?_, fun t ht => funext (hray t ht (hΨr t ht)),
    fun t ht => funext (hray' t ht ((hΨl t (ht.trans (by norm_num))).trans
      (hΨl (-1) (by norm_num)).symm))⟩
  exact exists_linearised_term H.frame H.smooth_frame t (G := H.baseGradient) (hΨd t)
    (fun b hb v w hw => fderiv_add_eq_of_values H.frame H.smooth_frame
      (fun s _ hb => isConnection_baseGradient H s hb) hn hl hr
      (differentiable_of_uncurry hΨc).1 hΦc (fun t u => hΨv t u _) hΦ hΛ t b hb v w hw) hA w

omit [ConnectedSpace M] in
/-- The gradients of interpolating data as smooth maps of every order from the second. -/
theorem exists_gradientMaps_all :
    ∃ Ψ : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e),
      (∀ k, 2 ≤ k → ContDiff ℝ ∞ (Ψ k)) ∧
      (∀ k, 2 ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
        ‖iteratedFDeriv ℝ l (Ψ k) z‖ ≤ C) ∧
      ∀ k, 2 ≤ k → ∀ t (u : PairFields e) (h : IsConnection (H.baseGradient t (toPair u).2)),
        Ψ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (formField e (H.baseGradient t (toPair u).2) h) := by
  choose Ψ hΨc hΨb hΨv hrest using fun k (hk : 2 ≤ k) => exists_gradientMaps H hk
  refine ⟨fun k => if hk : 2 ≤ k then Function.uncurry (Ψ k hk) else 0,
    fun k hk => by simp only [dif_pos hk]; exact hΨc k hk, fun k hk l r => ?_,
    fun k hk t u h => by simp only [dif_pos hk]; exact hΨv k hk t u h⟩
  obtain ⟨C, hC⟩ := hΨb k hk l r
  simp only [dif_pos hk]
  exact ⟨C, fun z hz => hC z.1 z.2 hz⟩

/-- The further clauses of smooth maps with the values in one order. -/
theorem fieldData_of_smooth {k : ℕ} (hk : 2 ≤ k)
    {Φ : ℝ × Completion (PairFields e) → Completion (PairFields e)} (hc : ContDiff ℝ ∞ Φ)
    (hb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
      ‖iteratedFDeriv ℝ l Φ z‖ ≤ C)
    {Λ : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΦ : ∀ t u, Φ (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb)
          t u))
    (hΛs : IsBddSmooth 0 Λ)
    (hΛ : ∀ t u v, Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k u)
        ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) =
      (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
        (mulField _ (contMDiff_slice (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
          (bracketMap u v - formPart (bracketMap u v)))) :
    (∀ t, Differentiable ℝ fun x => Φ (t, x)) ∧
      Continuous (Function.uncurry fun t => fderiv ℝ fun x => Φ (t, x)) ∧
      (∀ r, ∃ c, 0 ≤ c ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ (t, x) - Φ (t, y)‖ ≤ c * ‖x - y‖ ∧
          ‖fderiv ℝ (fun x => Φ (t, x)) x - fderiv ℝ (fun x => Φ (t, x)) y‖ ≤ c * ‖x - y‖ ∧
          ‖Λ t x - Λ t y‖ ≤ c * ‖x - y‖) ∧
      (∀ t, 1 ≤ t → (fun x => Φ (t, x)) = fun x => Φ (1, x)) ∧
      (∀ t, t ≤ -1 → (fun x => Φ (t, x)) = fun x => Φ (-1, x)) ∧
      IsLinearisedField H k (fun t x => Φ (t, x)) Λ ∧
      ∀ t (b : Form M) (hb : IsConnection b) (v : PairFields e),
        fderiv ℝ (fun x => Φ (t, x))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k
              (frameFields e (H.frame t) (formField (H.frame t) b hb)))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) +
          Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k
              (frameFields e (H.frame t) (formField (H.frame t) b hb)))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) =
        -(solvableOperator_extendedHessianEnd isConnection_trivial).embed k
          (homotopyTerm H t hb v) :=
  have h := isLinearisedField_of_values H hk hc.continuous hΦ hΛ
  ⟨(exists_lipschitz_fieldMaps hc hb hΛs).1, (exists_lipschitz_fieldMaps hc hb hΛs).2.1,
    (exists_lipschitz_fieldMaps hc hb hΛs).2.2, h.2.1, h.2.2, h.1,
    fun t _ hb v => (fderiv_add_eq_neg_homotopyTerm H h.1 t hb v).trans (map_neg _ _)⟩

/-- **The field maps of interpolating data**, one family in every order from the second: smooth,
bounded on balls, compatible with the inclusions, constant outside `[-1, 1]`, with the linearised
operator of the data. -/
theorem exists_homotopyFieldData :
    ∃ (Φ : ℕ → ℝ × Completion (PairFields e) → Completion (PairFields e))
      (Λ : ℕ → ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ∀ k, 2 ≤ k → ContDiff ℝ ∞ (Φ k) ∧
        (∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × Completion (PairFields e), ‖z.2‖ ≤ r →
          ‖iteratedFDeriv ℝ l (Φ k) z‖ ≤ C) ∧
        (∀ t u, Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed k u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb)
              t u)) ∧
        (∀ j, IsBddSmooth j (Λ k)) ∧
        (∀ t u v, Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k u)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (mulField _ (contMDiff_slice
              (isSmoothFamily_multipliers H.frame H.smooth_frame).2.1 t)
              (bracketMap u v - formPart (bracketMap u v)))) ∧
        (∀ t x, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion
            (Φ (k + 1) (t, x)) =
          Φ k (t, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x)) ∧
        (∀ t x y, (solvableOperator_extendedHessianEnd isConnection_trivial).inclusion
            (Λ (k + 1) t x y) =
          Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion x)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion y)) ∧
        (∀ t, Differentiable ℝ fun x => Φ k (t, x)) ∧
        Continuous (Function.uncurry fun t => fderiv ℝ fun x => Φ k (t, x)) ∧
        (∀ r, ∃ c, 0 ≤ c ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
          ‖Φ k (t, x) - Φ k (t, y)‖ ≤ c * ‖x - y‖ ∧
            ‖fderiv ℝ (fun x => Φ k (t, x)) x - fderiv ℝ (fun x => Φ k (t, x)) y‖ ≤ c * ‖x - y‖ ∧
            ‖Λ k t x - Λ k t y‖ ≤ c * ‖x - y‖) ∧
        (∀ t, 1 ≤ t → (fun x => Φ k (t, x)) = fun x => Φ k (1, x)) ∧
        (∀ t, t ≤ -1 → (fun x => Φ k (t, x)) = fun x => Φ k (-1, x)) ∧
        IsLinearisedField H k (fun t x => Φ k (t, x)) (Λ k) ∧
        ∀ t (b : Form M) (hb : IsConnection b) (v : PairFields e),
          fderiv ℝ (fun x => Φ k (t, x))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k
                (frameFields e (H.frame t) (formField (H.frame t) b hb)))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) +
            Λ k t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k
                (frameFields e (H.frame t) (formField (H.frame t) b hb)))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed k v) =
          -(solvableOperator_extendedHessianEnd isConnection_trivial).embed k
            (homotopyTerm H t hb v) := by
  obtain ⟨Ψ, hΨc, hΨb, hΨv⟩ := exists_gradientMaps_all H
  refine (exists_smooth_movingFieldMap (e := e) H.frame H.smooth_frame (G := H.baseGradient)
    (fun s _ hb => isConnection_baseGradient H s hb) (R := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) (Ψ := Ψ)
    hΨc hΨb (fun k hk t u => hΨv k hk t u _)).elim fun Φ hΦ => hΦ.elim fun Λ h => ?_
  refine ⟨Φ, Λ, fun k hk => ?_⟩
  have hk' := h k hk
  have hc := hk'.1
  have hb := hk'.2.1
  have hv := hk'.2.2.1
  have hΛs := hk'.2.2.2.1
  have hΛv := hk'.2.2.2.2.1
  exact ⟨hc, hb, hv, hΛs, hΛv, hk'.2.2.2.2.2.1, hk'.2.2.2.2.2.2,
    fieldData_of_smooth H hk hc hb hv (hΛs 0) hΛv⟩

end FarTopology.InstantonClosed

end
