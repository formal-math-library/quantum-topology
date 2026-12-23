import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.StrShift
import Canon.Lemmas.CobordismSingularities.Coordinates
import Canon.Lemmas.CobordismSingularities.Push
import Canon.Lemmas.CobordismSingularities.StratumBasic

/-!
# Moving the body coordinates of framed bordisms with corners

The move of the body coordinates of a bordism with corners gives framed bordisms with corners.
The elementary operations are in `Canon.Lemmas.CobordismSingularities.StratumBasic`.

## Main results

* `CobordismSingularities.IsStratum.move`: moving the body coordinates keeps a stratum.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

variable {n j c l m : ℕ} {L : Type} {K : Fin n → ℕ}

/-- The move of the body coordinates for a link of codimension `k + 1` keeps a stratum whose walls
are among the radial coordinates of length `k`. -/
theorem IsStratum.move {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) {k : ℕ} (hc : c ≤ k) :
    IsStratum c I fun β => linkGraph k k '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  let r' := ((Finset.range r).sup (linkCoord k k)) + 1
  let e : Fin r → Fin r' := fun p => ⟨linkCoord k k p,
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.2 p.2))⟩
  have he : Function.Injective e := fun p q hpq =>
    Fin.ext (linkCoord_injective le_rfl (congrArg Fin.val hpq))
  let A : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ) :=
    LinearMap.toContinuousLinearMap (Function.ExtendByZero.linearMap ℝ e)
  let P : (Fin r' → ℝ) → Fin r → ℝ := fun v p => v (e p)
  have hA : ∀ v p, A v (e p) = v p := fun v p => he.extend_apply v (0 : Fin r' → ℝ) p
  have hPA : ∀ v, P (A v) = v := fun v => funext (hA v)
  have hAinj : Function.Injective A := fun v w hvw => by rw [← hPA v, hvw, hPA]
  have hext : ∀ v, extendZero r' (A v) = linkEmb k k (extendZero r v) := by
    intro v
    funext p
    by_cases hp : ∃ q, linkCoord k k q = p
    · obtain ⟨q, rfl⟩ := hp
      rw [linkEmb_apply_linkCoord le_rfl]
      by_cases hq : q < r
      · have hlt : linkCoord k k q < r' := (e ⟨q, hq⟩).2
        rw [extendZero, dif_pos hlt, extendZero, dif_pos hq]
        exact hA v ⟨q, hq⟩
      · rw [extendZero, extendZero, dif_neg hq]
        split
        · exact Function.extend_apply' v (0 : Fin r' → ℝ) _ fun ⟨p, hp⟩ => hq <| by
            rw [← linkCoord_injective le_rfl (congrArg Fin.val hp)]
            exact p.2
        · rfl
    · rw [linkEmb_eq_zero (fun q hq => hp ⟨q, hq⟩), extendZero]
      split
      · exact Function.extend_apply' v (0 : Fin r' → ℝ) _ fun ⟨q, hq⟩ =>
          hp ⟨q, congrArg Fin.val hq⟩
      · rfl
  have hex := fun β => exists_push A hAinj (σ β)
  choose τ hτI hτM hτV using hex
  have hwall : ∀ (v : Fin r → ℝ) (p : Fin r'), (p : ℕ) < c →
      (∃ q : Fin r, (q : ℕ) < c ∧ e q = p) ∨ A v p = 0 := by
    intro v p hp
    by_cases hpr : (p : ℕ) < r
    · exact Or.inl ⟨⟨p, hpr⟩, hp, Fin.ext (linkCoord_self_of_lt (hp.trans_le hc))⟩
    · refine Or.inr (Function.extend_apply' v (0 : Fin r' → ℝ) _ fun ⟨q, hq⟩ => hpr ?_)
      have hq' : linkCoord k k q = p := congrArg Fin.val hq
      rw [← linkCoord_injective le_rfl
        (hq'.trans (linkCoord_self_of_lt (hp.trans_le hc)).symm)]
      exact q.2
  refine ⟨r', τ, fun β β' hne => ?_, fun β => ⟨(hτI β).trans (hσ β).1, fun y hy p hp => ?_, ?_⟩⟩
  · change Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    exact Set.disjoint_image_of_injective
      (fun a b hab => Prod.ext
        (hAinj (congrArg (fun z : (Fin r' → ℝ) × _ => z.1) hab))
        (congrArg (fun z : (Fin r' → ℝ) × _ => z.2) hab))
      (hdisj hne)
  · rw [hτM] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    rcases hwall x.1 p hp with ⟨q, hq, rfl⟩ | h0
    · refine ⟨_, (hσ β).2.1 x hx q hq, Prod.ext ?_ rfl⟩
      funext p
      show A (Function.update x.1 q (-(x.1 q))) p = Function.update (A x.1) (e q) (-(A x.1 (e q))) p
      by_cases hp' : ∃ q', e q' = p
      · obtain ⟨q', rfl⟩ := hp'
        rw [hA]
        by_cases hqq : q' = q
        · subst hqq
          rw [Function.update_self, Function.update_self, hA]
        · rw [Function.update_of_ne hqq, Function.update_of_ne (he.ne hqq), hA]
      · rw [Function.update_of_ne fun h => hp' ⟨q, h.symm⟩]
        exact (Function.extend_apply' _ (0 : Fin r' → ℝ) _ hp').trans
          (Function.extend_apply' _ (0 : Fin r' → ℝ) _ hp').symm
    · refine ⟨x, hx, Prod.ext ?_ rfl⟩
      show A x.1 = Function.update (A x.1) p (-(A x.1 p))
      rw [h0, neg_zero]
      exact (Function.update_eq_self_iff.2 h0.symm).symm
  obtain ⟨-, -, F, hF, hlin, hG⟩ := hσ β
  have hmem : ∀ q ∈ cornerBundle (τ β).M c,
      (((P q.1.1, q.1.2), (P q.2.1, q.2.2)) : Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) ∈
        cornerBundle (σ β).M c ∧ A (P q.1.1) = q.1.1 ∧ A (P q.2.1) = q.2.1 := by
    rintro ⟨y, v⟩ ⟨⟨hy, hv⟩, hpos⟩
    rw [hτM] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨u, hu, rfl⟩ := (hτV β x hx v).1 hv
    simp only [hPA]
    refine ⟨⟨⟨hx, hu⟩, fun p hp => ?_⟩, trivial, trivial⟩
    have hp' : linkCoord k k p < c := by
      rw [linkCoord_self_of_lt (hp.trans_le hc)]
      exact hp
    have : 0 ≤ A x.1 (e p) := hpos (e p) hp'
    rwa [hA] at this
  let φ : cornerBundle (τ β).M c → cornerBundle (σ β).M c := fun q => ⟨_, (hmem q.1 q.2).1⟩
  refine ⟨F ∘ φ, hF.comp ?_, fun y hy hpos => ?_, ?_⟩
  · apply Continuous.subtype_mk
    have hP : Continuous P := continuous_pi fun p => continuous_apply (e p)
    exact ((hP.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((hP.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  · have hy' := hy
    rw [hτM] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    have hx0 : ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p := by
      intro p hp
      have hp' : linkCoord k k p < c := by
        rw [linkCoord_self_of_lt (hp.trans_le hc)]
        exact hp
      have : 0 ≤ A x.1 (e p) := hpos (e p) hp'
      rwa [hA] at this
    obtain ⟨a, g, hg⟩ := hlin x hx hx0
    let T : verticalSpace (τ β).M (A x.1, x.2) ≃ₗ[ℝ] verticalSpace (σ β).M x :=
      { toFun := fun v => ⟨(P v.1.1, v.1.2), by
          obtain ⟨u, hu, huv⟩ := (hτV β x hx v.1).1 v.2
          rw [← huv, hPA]
          exact hu⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun u => ⟨(A u.1.1, u.1.2), (hτV β x hx _).2 ⟨u.1, u.2, rfl⟩⟩
        left_inv := fun v => by
          obtain ⟨u, hu, huv⟩ := (hτV β x hx v.1).1 v.2
          refine Subtype.ext (Prod.ext ?_ rfl)
          show A (P v.1.1) = v.1.1
          rw [← huv, hPA]
        right_inv := fun u => Subtype.ext (Prod.ext (hPA _) rfl) }
    refine ⟨a, T.trans g, fun q hq => hg (φ q) ?_⟩
    show ((P q.1.1.1, q.1.1.2) : Total r n l) = x
    rw [hq, hPA]
  · show linkGraph k k '' G β = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      have hM : ((A q.1.1.1, q.1.1.2) : Total r' n l) ∈ (τ β).M :=
        (hτM β).symm ▸ ⟨q.1.1, q.2.1.1, rfl⟩
      refine ⟨⟨((A q.1.1.1, q.1.1.2), (A q.1.2.1, q.1.2.2)),
        ⟨hM, (hτV β q.1.1 q.2.1.1 _).2 ⟨q.1.2, q.2.1.2, rfl⟩⟩, fun p hp => ?_⟩, ?_⟩
      · rcases hwall q.1.1.1 p hp with ⟨p', hp', rfl⟩ | h0
        · show 0 ≤ A q.1.1.1 (e p')
          rw [hA]
          exact q.2.2 p' hp'
        · exact h0.ge
      · refine Prod.ext (Prod.ext (Prod.ext (hext _) rfl) (Prod.ext (hext _) rfl)) ?_
        exact congrArg F (Subtype.ext (Prod.ext (Prod.ext (hPA _) rfl) (Prod.ext (hPA _) rfl)))
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨φ q, rfl⟩, ?_⟩
      obtain ⟨-, h1, h2⟩ := hmem q.1 q.2
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
      · exact (hext _).symm.trans (congrArg (extendZero r') h1)
      · exact (hext _).symm.trans (congrArg (extendZero r') h2)

end CobordismSingularities
