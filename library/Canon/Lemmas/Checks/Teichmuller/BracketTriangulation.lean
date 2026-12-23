/-
Mondello's bracket on decorated Teichmüller space does not depend on the ideal triangulation.
-/
import Canon.Lemmas.Checks.Teichmuller.DiagonalExchange
import Canon.Lemmas.Checks.Teichmuller.SmoothFunctions
import Canon.Lemmas.QuantumTrace.HiattChange.Connected
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Teichmuller.Penner.MappingClassMap
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation

/-!
# Mondello's bracket for different triangulations

The bracket of two smooth functions on decorated Teichmüller space is computed in the lambda
lengths of an ideal triangulation.  A diagonal exchange does not change it, nor does an isotopy
or a change of the names of faces and edges, and such steps join all ideal triangulations with
the orientation of the surface.  So the bracket is a bracket of functions on decorated space.

## Main results

* `Checks.BracketTriangulation.sameBracket_of_isDiagonalExchange`: the diagonal exchange.
* `Checks.BracketTriangulation.mondelloBracket_eq_of_isSmooth`: the bracket does not depend on the
  triangulation.
-/

open scoped Manifold ContDiff
open Function Finset Teichmuller Teichmuller.DecoratedSpace Checks.DiagonalExchange

noncomputable section

namespace Checks.BracketTriangulation

/-! ### New names for the faces and edges -/

section Relabel

variable {S S' F F' E E' : Type*} [TopologicalSpace S] [TopologicalSpace S']
  {T : Surface.IdealTriangulation S F E} {T' : Surface.IdealTriangulation S' F' E'}

/-- The corner `k` of the face `f` goes to the corner `k + r f` of the face `τ f`. -/
def cornerEquiv (τ : F ≃ F') (r : F → Fin 3) : F × Fin 3 ≃ F' × Fin 3 where
  toFun p := (τ p.1, p.2 + r p.1)
  invFun q := (τ.symm q.1, q.2 - r (τ.symm q.1))
  left_inv p := by simp
  right_inv q := by simp

variable {σ : E ≃ E'} {τ : F ≃ F'} {r : F → Fin 3}

/-- The next corner goes to the next corner. -/
theorem semiconj_cornerEquiv (hT : ∀ e, ¬ T.IsBoundaryEdge e) (hT' : ∀ e, ¬ T'.IsBoundaryEdge e)
    (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) :
    Semiconj (cornerEquiv τ r) (cornerSucc T) (cornerSucc T') := fun p => by
  obtain ⟨h1, h2⟩ := cornerGlued_cornerSucc hT p
  have e : p.2 + r p.1 + 2 = p.2 + 2 + r p.1 := add_right_comm _ _ _
  refine (cornerSucc_eq_of_glued hT' ⟨fun h => h1 ((cornerEquiv τ r).injective (h.trans ?_)),
    ?_⟩).symm
  · simp only [cornerEquiv, Equiv.coe_fn_mk, e]
  · simp only [cornerEquiv, Equiv.coe_fn_mk, e, hside, h2]

/-- The sums over the ends of two edges after a change of names. -/
theorem endSum_relabel [Fintype F] [Fintype F'] [DecidableEq E] [DecidableEq E']
    (hT : ∀ e, ¬ T.IsBoundaryEdge e) (hT' : ∀ e, ¬ T'.IsBoundaryEdge e)
    (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) (y : E' → ℝ) (e k : E) :
    endSum T' y (σ e) (σ k) = endSum T (y ∘ σ) e k := by
  have hlen : cornerLength T' y ∘ cornerEquiv τ r = cornerLength T (y ∘ σ) := funext fun p => by
    simp only [cornerLength, cornerEquiv, comp_apply, Equiv.coe_fn_mk, ← hside, add_right_comm]
  refine (Fintype.sum_equiv (cornerEquiv τ r) _ _ fun p =>
    Fintype.sum_equiv (cornerEquiv τ r) _ _ fun q => ?_).symm
  rw [ratio_transport _ (semiconj_cornerEquiv hT hT' hside), hlen]
  simp only [cornerEquiv, Equiv.coe_fn_mk, hside, σ.apply_eq_iff_eq]

/-- The bracket after a change of names. -/
theorem mondelloBracket_relabel [Fintype F] [Fintype F'] [Fintype E] [Fintype E'] [DecidableEq E]
    [DecidableEq E'] (hT : ∀ e, ¬ T.IsBoundaryEdge e) (hT' : ∀ e, ¬ T'.IsBoundaryEdge e)
    (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) (y : E → ℝ) {f g : (E' → ℝ) → ℂ}
    (hf : DifferentiableAt ℝ f (y ∘ σ.symm)) (hg : DifferentiableAt ℝ g (y ∘ σ.symm)) :
    mondelloBracket T' (y ∘ σ.symm) f g =
      mondelloBracket T y (fun z => f (z ∘ σ.symm)) fun z => g (z ∘ σ.symm) := by
  have hφ : DifferentiableAt ℝ (fun z : E → ℝ => z ∘ σ.symm) y :=
    differentiableAt_pi.2 fun k => differentiableAt_apply (σ.symm k) y
  have h1 := mondelloBracket_comp (φ := id) T' (y := y ∘ σ.symm) differentiableAt_id hf hg
  have h2 := mondelloBracket_comp T hφ hf hg
  simp only [comp_id, id_eq] at h1
  rw [h1]
  refine Eq.trans ?_ h2.symm
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [comp_apply, mondelloBracket_endSum]
  have h3 := endSum_relabel hT hT' hside (y ∘ σ.symm) (σ.symm k) (σ.symm l)
  simp only [Equiv.apply_symm_apply] at h3
  rw [h3, comp_assoc, Equiv.symm_comp_self, comp_id]

end Relabel

/-! ### The bracket on decorated Teichmüller space -/

section Decorated

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}
  {F E F' E' : Type} [Fintype F] [Fintype E] [DecidableEq E] [Fintype F'] [Fintype E']
  [DecidableEq E'] {T : Surface.IdealTriangulation S F E} {T' : Surface.IdealTriangulation S F' E'}

/-- The lambda lengths of the edges of `T` at a decorated point. -/
def lambda (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace j) (e : E) : ℝ :=
  Real.exp (signedLength x (T.edgeSet e) / 2)

/-- The function `f` on decorated Teichmüller space is `G` in the lambda lengths of `T`, and `G` is
smooth where they are positive. -/
def IsExpression (T : Surface.IdealTriangulation S F E) (f : DecoratedSpace j → ℂ)
    (G : (E → ℝ) → ℂ) : Prop :=
  ContDiffOn ℝ ∞ G {y | ∀ e, 0 < y e} ∧ ∀ x, f x = G (lambda T x)

/-- The brackets of all smooth functions in the lambda lengths of `T` and of `T'` agree. -/
def SameBracket (j : S → Sbar) (T : Surface.IdealTriangulation S F E)
    (T' : Surface.IdealTriangulation S F' E') : Prop :=
  ∀ (f g : DecoratedSpace j → ℂ) (G H : (E → ℝ) → ℂ) (G' H' : (E' → ℝ) → ℂ),
    IsExpression T f G → IsExpression T g H → IsExpression T' f G' → IsExpression T' g H' →
      ∀ x : DecoratedSpace j,
        mondelloBracket T (lambda T x) G H = mondelloBracket T' (lambda T' x) G' H'

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- Lambda lengths are positive. -/
theorem lambda_pos (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace j) (e : E) :
    0 < lambda T x e := Real.exp_pos _

omit [Fintype F] [DecidableEq E] in
/-- A function that is smooth in the lambda lengths of one triangulation is smooth. -/
theorem IsExpression.isSmooth (hS : Surface.IsPuncturedSurface j g n) {f : DecoratedSpace j → ℂ}
    {G : (E → ℝ) → ℂ} (h : IsExpression T f G) : IsSmooth f := by
  obtain ⟨Φ, hΦ, hiff⟩ := SmoothFunctions.exists_lengthChart hS T
  have e : f ∘ Φ.symm = fun u => G fun e => Real.exp (u e / 2) := funext fun u => by
    rw [comp_apply, h.2]
    exact congrArg G (funext fun e => by rw [lambda, ← hΦ, Homeomorph.apply_symm_apply])
  rw [hiff, e]
  exact h.1.comp_contDiff (contDiff_pi.2 fun e =>
    ((contDiff_apply ℝ ℝ e).div_const 2).exp) fun u e => Real.exp_pos _

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- All positive numbers are lambda lengths. -/
theorem exists_lambda_eq (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F E) {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    ∃ x : DecoratedSpace j, lambda T x = y := by
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  exact ⟨Ψ.symm fun e => ⟨y e, hy e⟩, funext fun e => by
    rw [lambda, ← hΨ, Homeomorph.apply_symm_apply]⟩

omit [DecidableEq E] in
/-- The positive orthant is a neighbourhood of its points. -/
theorem eventually_pos {y : E → ℝ} (hy : ∀ e, 0 < y e) : ∀ᶠ z in nhds y, ∀ e, 0 < z e :=
  Filter.eventually_all.2 fun e => (continuous_apply e).continuousAt.eventually_const_lt (hy e)

/-- **Two triangulations have the same bracket** when their lambda lengths are related by a map
that carries one bracket to the other. -/
theorem sameBracket_of_map (hS : Surface.IsPuncturedSurface j g n) {φ : (E → ℝ) → E' → ℝ}
    (hφ : ∀ x : DecoratedSpace j, lambda T' x = φ (lambda T x))
    (hb : ∀ y : E → ℝ, (∀ e, 0 < y e) → ∀ G H : (E' → ℝ) → ℂ, DifferentiableAt ℝ G (φ y) →
      DifferentiableAt ℝ H (φ y) →
        mondelloBracket T' (φ y) G H = mondelloBracket T y (G ∘ φ) (H ∘ φ)) :
    SameBracket j T T' := by
  intro f h G H G' H' hG hH hG' hH' x
  have hy := lambda_pos T x
  have hev : ∀ {f : DecoratedSpace j → ℂ} {G : (E → ℝ) → ℂ} {G' : (E' → ℝ) → ℂ},
      IsExpression T f G → IsExpression T' f G' →
        G =ᶠ[nhds (lambda T x)] G' ∘ φ := fun {f G G'} hG hG' => by
    filter_upwards [eventually_pos hy] with z hz
    obtain ⟨x', rfl⟩ := exists_lambda_eq hS T hz
    rw [comp_apply, ← hφ, ← hG.2, ← hG'.2]
  have hd : ∀ {f : DecoratedSpace j → ℂ} {G' : (E' → ℝ) → ℂ}, IsExpression T' f G' →
      DifferentiableAt ℝ G' (φ (lambda T x)) := fun {f G'} hG' => by
    rw [← hφ]
    exact (hG'.1.contDiffAt (eventually_pos (lambda_pos T' x))).differentiableAt (by simp)
  obtain ⟨β, hβ⟩ := exists_pairing_mondelloBracket T (lambda T x)
  rw [hφ, hb _ hy G' H' (hd hG') (hd hH'), hβ, hβ, (hev hG hG').fderiv_eq, (hev hH hH').fderiv_eq]

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- A triangulation of a punctured surface has no boundary edges. -/
theorem not_isBoundaryEdge (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F E) (e : E) : ¬ T.IsBoundaryEdge e := by
  rintro ⟨q, hq, hu⟩
  exact T.not_isBoundarySide_of_isOfType hS.isOfType q.1 q.2 fun r hr => hu r (hr.trans hq)

/-- **A diagonal exchange does not change the bracket.** -/
theorem sameBracket_of_isDiagonalExchange (hS : Surface.IsPuncturedSurface j g n) [DecidableEq F]
    {T T' : Surface.IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) : SameBracket j T T' := by
  refine sameBracket_of_map hS (φ := exchange (T.side f₁ k₁) (T.side f₁ (k₁ + 1))
    (T.side f₁ (k₁ + 2)) (T.side f₂ (k₂ + 1)) (T.side f₂ (k₂ + 2))) (fun x => ?_)
    fun y hy G H hG hH => mondelloBracket_exchange (not_isBoundaryEdge hS T) hne h hy rfl hG hH
  obtain ⟨h1, h2⟩ := ptolemy_of_isDiagonalExchange hS T T' hne h x
  funext e
  have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  by_cases he : e = T.side f₁ k₁
  · rw [he, exchange, update_self, eq_div_iff (lambda_pos T x _).ne']
    refine mul_left_cancel₀ (h3 ▸ two_ne_zero) ?_
    simp only [lambda]
    linear_combination h1
  · rw [exchange, update_of_ne he]
    exact mul_left_cancel₀ (Real.sqrt_ne_zero'.2 two_pos) (h2 e he)

/-- **An isotopy and new names do not change the bracket.** -/
theorem sameBracket_of_isotopicB (hS : Surface.IsPuncturedSurface j g n) {σ : E ≃ E'} {τ : F ≃ F'}
    {r : F → Fin 3} {m : S ≃ₜ S} (hm : (Homeomorph.refl S).IsotopicB m)
    (hedge : ∀ e, m '' T.edgeSet e = T'.edgeSet (σ e))
    (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) : SameBracket j T T' := by
  refine sameBracket_of_map hS (φ := fun y => y ∘ σ.symm) (fun x => funext fun e => ?_)
    fun y _ G H hG hH => mondelloBracket_relabel (not_isBoundaryEdge hS T)
      (not_isBoundaryEdge hS T') hside y hG hH
  have h1 := signedLength_map_image hS m x (T.edgeSet (σ.symm e))
  rw [hedge, Equiv.apply_symm_apply, ← map_eq_of_isotopicB hS hm, map_refl hS] at h1
  rw [comp_apply, lambda, lambda, h1]

end Decorated

/-! ### All triangulations -/

section All

variable {S Sbar : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} [TopologicalSpace Sbar]
  {j : S → Sbar} {g n : ℕ} {F E F' E' : Type} [Fintype F] [Fintype E] [DecidableEq E] [Fintype F']
  [Fintype E'] [DecidableEq E']

/-- The bracket is the same for two triangulations with the same names of faces and edges. -/
theorem sameBracket_of_isSmooth (hS : Surface.IsPuncturedSurface j g n)
    {T T' : Surface.IdealTriangulation S F E} (hT : T.IsSmooth (𝓡∂ 2) o)
    (hT' : T'.IsSmooth (𝓡∂ 2) o) : SameBracket j T T' := by
  classical
  have := hS.isOfType.connectedSpace
  have hc := hT.isFaceMoveChain_of_connectedSpace hT'
  clear hT hT'
  induction hc with
  | exchange T f₁ k₁ f₂ k₂ hf hd =>
    exact sameBracket_of_isDiagonalExchange hS hf (T.isDiagonalExchange_diagonalExchange hf hd)
  | reindex T T' σ τ r _ _ hiso =>
    obtain ⟨m, hm, hedge⟩ := hiso.isIsotopic
    exact sameBracket_of_isotopicB hS hm hedge hiso.1
  | trans T T₁ T' _ _ ih ih' =>
    intro f h G H G' H' hG hH hG' hH' x
    obtain ⟨G₁, hG₁⟩ := hG.isSmooth hS F E T₁
    obtain ⟨H₁, hH₁⟩ := hH.isSmooth hS F E T₁
    exact (ih _ _ _ _ _ _ hG hH hG₁ hH₁ x).trans (ih' _ _ _ _ _ _ hG₁ hH₁ hG' hH' x)

/-- **The bracket does not depend on the triangulation.**  For two ideal triangulations of an
oriented punctured surface, both with its orientation, the brackets of two smooth functions on
decorated Teichmüller space agree at every point. -/
theorem mondelloBracket_eq_of_isSmooth (hS : Surface.IsPuncturedSurface j g n)
    {T : Surface.IdealTriangulation S F E} {T' : Surface.IdealTriangulation S F' E'}
    (hT : T.IsSmooth (𝓡∂ 2) o) (hT' : T'.IsSmooth (𝓡∂ 2) o) {f h : DecoratedSpace j → ℂ}
    {G H : (E → ℝ) → ℂ} {G' H' : (E' → ℝ) → ℂ} (hG : IsExpression T f G)
    (hH : IsExpression T h H) (hG' : IsExpression T' f G') (hH' : IsExpression T' h H')
    (x : DecoratedSpace j) :
    mondelloBracket T (lambda T x) G H = mondelloBracket T' (lambda T' x) G' H' := by
  obtain ⟨-, h1, h2⟩ := T.card_data_of_isOfType hS.isOfType
  obtain ⟨-, h3, h4⟩ := T'.card_data_of_isOfType hS.isOfType
  obtain ⟨φ⟩ : Nonempty (F ≃ F') := Finite.card_eq.1 (by omega)
  obtain ⟨ψ⟩ : Nonempty (E ≃ E') := Finite.card_eq.1 (by omega)
  obtain ⟨G₁, hG₁⟩ := hG.isSmooth hS F E (T'.reindexBoth φ ψ)
  obtain ⟨H₁, hH₁⟩ := hH.isSmooth hS F E (T'.reindexBoth φ ψ)
  refine (sameBracket_of_isSmooth hS hT (hT'.reindexBoth φ ψ) _ _ _ _ _ _ hG hH hG₁ hH₁ x).trans
    (sameBracket_of_isotopicB hS (σ := ψ) (τ := φ) (r := 0) (Homeomorph.IsotopicB.refl _)
      (fun e => ?_) (fun f k => ?_) _ _ _ _ _ _ hG₁ hH₁ hG' hH' x)
  · rw [Surface.IdealTriangulation.reindexBoth_edgeSet]
    exact Set.image_id _
  · rw [Surface.IdealTriangulation.reindexBoth_side, Equiv.apply_symm_apply, Pi.zero_apply,
      add_zero]

end All

end Checks.BracketTriangulation
