import Canon.CobordismSingularities.Structured.Bord
import Canon.Lemmas.CobordismSingularities.Coordinates
import Canon.Lemmas.CobordismSingularities.Push
import Canon.Lemmas.CobordismSingularities.Shape
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls
import Canon.Lemmas.CobordismSingularities.Structured.Shift

/-!
# Structured bordisms with their body coordinates moved

A bordism of a structured shape of length `k` stays one when strata and walls are moved, as a
link of codimension `k + 1` is, among the coordinates that a multiplied bordism leaves free.

## Main results

* `CobordismSingularities.IsBundleStratum.move`: a stratum moved is a stratum.
* `CobordismSingularities.IsWallMap.move`: an identification of a wall moved is one.
* `CobordismSingularities.StructuredShape.IsTuple.move`: a bordism moved is a bordism.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff

namespace CobordismSingularities

section Strata

variable {n j c l m : ℕ} {K : Fin n → ℕ} {B : Type} {E : B → Type}

/-- A point and vector of a stratum with body coordinates moved for a link of codimension
`k + 1`. -/
noncomputable def moveGraph (k : ℕ) (z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l) :
    GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l :=
  (((linkEmb k k z.1.1.1, z.1.1.2), (linkEmb k k z.1.2.1, z.1.2.2)), z.2)

variable [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]

/-- The move of the body coordinates for a link of codimension `k + 1` keeps a stratum with a
structure in a bundle whose walls are among the radial coordinates of length `k`. -/
theorem IsBundleStratum.move {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) {k : ℕ} (hc : c ≤ k) :
    IsBundleStratum c I fun β => moveGraph k '' G β := by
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
  · show moveGraph k '' G β = _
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

end Strata

section Coordinates

variable {k : ℕ}

/-- The part of a moved sequence at the images of the coordinates is the sequence. -/
theorem linkEmb_self_comp_linkCoord (v : ℕ → ℝ) :
    (fun q => linkEmb k k v (linkCoord k k q)) = v :=
  funext fun q => linkEmb_apply_linkCoord le_rfl v q

/-- The coordinates of a stratum are those whose images are. -/
theorem linkCoord_self_mem_stratumCoords_iff {j q : ℕ} (hj : j ≤ k) :
    linkCoord k k q ∈ stratumCoords k j ↔ q ∈ stratumCoords k j := by
  refine ⟨fun h => ?_, linkCoord_mem_stratumCoords hj le_rfl⟩
  by_cases hq : q < k
  · rwa [linkCoord_self_of_lt hq] at h
  · by_cases h2 : 2 ^ k ∣ q - k + 1
    · exact Or.inr ⟨not_lt.1 hq, (pow_dvd_pow 2 hj).trans h2⟩
    · rwa [linkCoord_of_le (not_lt.1 hq), linkBody_of_not_dvd h2,
        Nat.add_sub_cancel' (not_lt.1 hq)] at h

/-- Moving commutes with the part in the coordinates of a stratum. -/
theorem indicator_linkEmb_self {j : ℕ} (hj : j ≤ k) (v : ℕ → ℝ) :
    (stratumCoords k j).indicator (linkEmb k k v) =
      linkEmb k k ((stratumCoords k j).indicator v) := by
  classical
  funext p
  by_cases hp : ∃ q, linkCoord k k q = p
  · obtain ⟨q, rfl⟩ := hp
    simp only [Set.indicator_apply, linkEmb_apply_linkCoord le_rfl,
      linkCoord_self_mem_stratumCoords_iff hj]
  · have h : ∀ q, linkCoord k k q ≠ p := fun q e => hp ⟨q, e⟩
    simp only [Set.indicator_apply, linkEmb_eq_zero h, ite_self]

/-- A radial coordinate is not moved. -/
theorem linkEmb_self_apply_radialCoord {i : ℕ} (hi : i < k) (v : ℕ → ℝ) :
    linkEmb k k v (radialCoord k i) = v (radialCoord k i) := by
  have hr : radialCoord k i < k := by
    unfold radialCoord
    omega
  conv_lhs => rw [← linkCoord_self_of_lt hr, linkEmb_apply_linkCoord le_rfl]

/-- A vector supported at a radial coordinate is not moved. -/
theorem linkEmb_self_single_radial {i : ℕ} (hi : i < k) (a : ℝ) :
    linkEmb k k (Pi.single (radialCoord k i) a) = Pi.single (radialCoord k i) a :=
  linkEmb_self_single (show radialCoord k i < k by unfold radialCoord; omega) a

end Coordinates

section Walls

variable {n k l m : ℕ}

/-- The source of an identification with the body coordinates of the stratum moved. -/
noncomputable def moveSource (k : ℕ) (p : FamilyVector n l × PointVector) :
    FamilyVector n l × PointVector :=
  (((linkEmb k k p.1.1.1, p.1.1.2), (linkEmb k k p.1.2.1, p.1.2.2)), p.2)

/-- The inverse of the move of sources. -/
def unmoveSource (k : ℕ) (p : FamilyVector n l × PointVector) : FamilyVector n l × PointVector :=
  (((fun q => p.1.1.1 (linkCoord k k q), p.1.1.2),
    (fun q => p.1.2.1 (linkCoord k k q), p.1.2.2)), p.2)

/-- A triple of an identification with the body coordinates of stratum and wall moved. -/
noncomputable def moveWall (k : ℕ) (w : WallGraph n l) : WallGraph n l :=
  (moveSource k w.1, (linkEmb k k w.2.1, linkEmb k k w.2.2))

/-- Undoing a move gives back the source. -/
theorem unmoveSource_moveSource (p : FamilyVector n l × PointVector) :
    unmoveSource k (moveSource k p) = p :=
  Prod.ext (Prod.ext (Prod.ext (linkEmb_self_comp_linkCoord _) rfl)
    (Prod.ext (linkEmb_self_comp_linkCoord _) rfl)) rfl

/-- Undoing a move is continuous. -/
theorem continuous_unmoveSource : Continuous (unmoveSource (n := n) (l := l) k) := by
  have h : Continuous fun v : ℕ → ℝ => fun q => v (linkCoord k k q) :=
    continuous_pi fun q => continuous_apply _
  exact (((h.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
    (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
    ((h.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd

/-- An identification of a wall with stratum and wall moved is one. -/
theorem IsWallMap.move {i : ℕ} (hi : i < k) {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) :
    IsWallMap k i (moveSource k '' D) (moveWall k '' W) := by
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  let E := linkEmb k k
  refine ⟨fun p => (E (ι (unmoveSource k p)).1, E (ι (unmoveSource k p)).2),
    ?_, ?_, ?_, ?_, ?_, fun s e => ?_, ?_⟩
  · subst hW
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun p _ => ?_
    simp only [unmoveSource_moveSource]
    rfl
  · have h0 : ContinuousOn (fun p => ι (unmoveSource k p)) (moveSource k '' D) :=
      hc.comp continuous_unmoveSource.continuousOn fun _ ⟨p, hp, e⟩ => by
        rwa [← e, unmoveSource_moveSource]
    exact ((continuous_linkEmb le_rfl).comp_continuousOn'
      (continuous_fst.comp_continuousOn' h0)).prodMk ((continuous_linkEmb le_rfl).comp_continuousOn'
      (continuous_snd.comp_continuousOn' h0))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
    simp only [unmoveSource_moveSource] at he
    rw [hinj hp hq (Prod.ext (Prod.ext (linkEmb_injective le_rfl (congrArg (fun x => x.1.1) he :))
      (linkEmb_injective le_rfl (congrArg (fun x => x.1.2) he :))) (congrArg (fun x => x.2) he :))]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hproj p hp
    simp only [unmoveSource_moveSource]
    exact ⟨(indicator_linkEmb_self (Nat.succ_le_of_lt hi) _).trans (congrArg E h1),
      (indicator_linkEmb_self (Nat.succ_le_of_lt hi) _).trans (congrArg E h2),
      (linkEmb_self_apply_radialCoord hi _).trans h3,
      (linkEmb_self_apply_radialCoord hi _).trans h4⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e1 e2
    simp only [unmoveSource_moveSource]
    exact congrArg E (hpt p hp q hq (Prod.ext (linkEmb_injective le_rfl
      (congrArg (fun x => x.1) e1 :)) (congrArg (fun x => x.2) e1 :)) e2)
  · obtain ⟨L, hL⟩ := hlin (fun q => s.1 (linkCoord k k q), s.2) e
    let P : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun v q => v (linkCoord k k q)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨Function.ExtendByZero.linearMap ℝ (linkCoord k k) ∘ₗ L ∘ₗ
      (P.prodMap LinearMap.id).prodMap LinearMap.id, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ e1 e2
    simp only [unmoveSource_moveSource]
    have hv := congrArg (fun x => (x.1.2, x.2.2)) (unmoveSource_moveSource (k := k) p)
    subst e1
    refine congrArg E ((hL p hp ?_ e2).trans (congrArg L hv.symm))
    exact (congrArg (fun x => x.1.1) (unmoveSource_moveSource (k := k) p)).symm
  · rintro _ ⟨p₀, hp₀, rfl⟩
    obtain ⟨U, hU, hpU, r, r', Ψ, ⟨hΨ, hΨc⟩, hr⟩ := hsm p₀ hp₀
    obtain ⟨r'', A, -, hA⟩ := exists_linkEmb_restrict (k := k) (i := k) le_rfl r' 0
    let M : TotalInf n l → TotalInf n l := fun x => (fun q => x.1 (linkCoord k k q), x.2)
    have hM : Continuous M :=
      (continuous_pi fun q => (continuous_apply _).comp continuous_fst).prodMk continuous_snd
    have hMp : ∀ p : FamilyVector n l × PointVector, M (moveSource k p).1.1 = p.1.1 := fun p =>
      congrArg (fun x => x.1.1) (unmoveSource_moveSource (k := k) p)
    refine ⟨M ⁻¹' U, hU.preimage hM, ?_, r, r'', fun x e => A (Ψ (M x) e),
      ⟨fun x hx => A.contDiff.comp (hΨ _ hx), fun q => ?_⟩, ?_⟩
    · show M (moveSource k p₀).1.1 ∈ U
      rwa [hMp]
    · refine ContinuousOn.congr ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin q => Fin r → ℝ) (Fin r' → ℝ) (Fin r'' → ℝ) A).continuous.comp_continuousOn
        ((hΨc q).comp (f := fun p : TotalInf n l × (Fin r → ℝ) => (M p.1, p.2))
          ((hM.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp))
        fun p hp => ?_
      exact A.iteratedFDeriv_comp_left (hΨ _ hp.1).contDiffAt (WithTop.coe_le_coe.2 le_top)
    rintro _ ⟨p, hp, rfl⟩ hs h0
    simp only [Set.mem_preimage, hMp] at hs
    have h0' : p.1.2 = 0 := Prod.ext (linkEmb_injective le_rfl
      ((congrArg Prod.fst h0 :).trans (linkEmb_zero le_rfl).symm)) (congrArg Prod.snd h0 :)
    obtain ⟨e, u, h1, h2⟩ := hr p hp hs h0'
    refine ⟨e, u, h1, ?_⟩
    have hd : fderiv ℝ (fun e => A (Ψ p.1.1 e)) e u = A (fderiv ℝ (Ψ p.1.1) e u) :=
      congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin r'' → ℝ) => L u)
        (A.hasFDerivAt.comp e ((hΨ _ hs).differentiable (by simp) e).hasFDerivAt).fderiv
    simp only [hMp, unmoveSource_moveSource, hd, hA]
    simp only [E, h2]

end Walls

namespace StructuredShape

variable {n k l m : ℕ} {X : StructuredShape n k}

/-- The products with the cones commute with the move of body coordinates. -/
theorem coneGraph_move (X : StructuredShape n k) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph i.succ l)) (W : Set (WallGraph n l)) :
    X.coneGraph i j (moveGraph k '' G) (moveWall k '' W) =
      moveGraph k '' X.coneGraph i j G W := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, zE, hE, p, ⟨q, hq, he⟩, a, b, ha, hv, h1, h2, h3⟩
    have hq1 : q.1 = (w.1, zE.1.1) := by
      rw [← unmoveSource_moveSource (k := k) q.1,
          show moveSource k q.1 = _ from congrArg Prod.fst he]
      exact unmoveSource_moveSource (k := k) (w.1, zE.1.1)
    obtain rfl : (linkEmb k k q.2.1, linkEmb k k q.2.2) = p := congrArg (fun x => x.2) he
    refine ⟨(((Pi.single (radialCoord k i) a + q.2.1, w.1.1.2),
      (Pi.single (radialCoord k i) b + q.2.2, w.1.2.2)), zE.2),
      ⟨w, hw, zE, hE, q.2, hq1 ▸ hq, a, b, ha, hv, rfl, rfl, rfl⟩, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ (congrArg Prod.snd h1 :).symm)
      (Prod.ext ?_ (congrArg Prod.snd h2 :).symm)) h3.symm
    · show linkEmb k k (_ + _) = _
      rw [linkEmb_add le_rfl, linkEmb_self_single_radial i.isLt]
      exact (congrArg Prod.fst h1 :).symm
    · show linkEmb k k (_ + _) = _
      rw [linkEmb_add le_rfl, linkEmb_self_single_radial i.isLt]
      exact (congrArg Prod.fst h2 :).symm
  · rintro ⟨z', ⟨w, hw, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩, rfl⟩
    refine ⟨_, ⟨w, hw, rfl⟩, zE, hE, _, ⟨_, hp, rfl⟩, a, b, ha, hv,
      Prod.ext ?_ (congrArg Prod.snd h1 :), Prod.ext ?_ (congrArg Prod.snd h2 :), h3⟩
    · show linkEmb k k z'.1.1.1 = _
      rw [h1, linkEmb_add le_rfl, linkEmb_self_single_radial i.isLt]
    · show linkEmb k k z'.1.2.1 = _
      rw [h2, linkEmb_add le_rfl, linkEmb_self_single_radial i.isLt]

/-- A bordism with the body coordinates of strata and walls moved for a link of codimension
`k + 1` is a bordism. -/
theorem IsTuple.move {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
    (h : X.IsTuple I G W) :
    X.IsTuple I (fun j β => moveGraph k '' G j β) fun i j β => moveWall k '' W i j β := by
  refine ⟨fun j => (h.1 j).move (Nat.sub_le _ _), fun j β z hz p hp => ?_, fun i j β => ?_,
    fun i j β => ?_, fun i i' j β => ?_, h.isDatumShape⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    exact ⟨linkEmb_mem_stratumCoords hj le_rfl _ (fun q hq => (h.2.1 j β w hw q hq).1) hp,
      linkEmb_mem_stratumCoords hj le_rfl _ (fun q hq => (h.2.1 j β w hw q hq).2) hp⟩
  · have e : X.wallDomain i j (moveGraph k '' G i.succ β) =
        moveSource k '' X.wallDomain i j (G i.succ β) := by
      ext p
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, zE, hE, hx, rfl⟩
        exact ⟨(w.1, zE.1.1), ⟨w, hw, zE, hE, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, zE, hE, hx, rfl⟩, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, zE, hE, hx, rfl⟩
    rw [e]
    exact (h.2.2.1 i j β).move i.isLt
  · obtain ⟨ε, hc, hpos, hcol⟩ := h.2.2.2.1 i j β
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    rw [X.coneGraph_move]
    have hlt : ∀ w : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
        moveGraph k w = z → w.1.1.1 (radialCoord k i) < ε w.1.1.2 := by
      rintro w rfl
      have hz' : linkEmb k k w.1.1.1 (radialCoord k i) < ε w.1.1.2 := hz
      rwa [linkEmb_self_apply_radialCoord i.isLt] at hz'
    exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, (hcol w (hlt w hwz)).1 hw, hwz⟩,
      fun ⟨w, hw, hwz⟩ => ⟨w, (hcol w (hlt w hwz)).2 hw, hwz⟩⟩
  · obtain ⟨ε, hc, hpos, hn⟩ := h.2.2.2.2.1 i i' j β
    refine ⟨ε, hc, hpos, ?_⟩
    intro _ ⟨w, hw, hwS⟩ eS heS y e' p p' a a' b b' ha ha1 ha' ha'1 hv hy hp hp'
    subst hwS
    obtain ⟨y₀, hy₀, hye⟩ := hy
    obtain ⟨p₀, hp₀, hpe⟩ := hp
    have h₁ := i.isLt
    have h₂ : (i' : ℕ) < k := lt_trans i'.isLt i.isLt
    have hy1 : y₀.1 = (w.1, eS.1.1) := by
      rw [← unmoveSource_moveSource (k := k) y₀.1,
        show moveSource k y₀.1 = _ from congrArg Prod.fst hye]
      exact unmoveSource_moveSource (k := k) (w.1, eS.1.1)
    obtain rfl : (linkEmb k k y₀.2.1, linkEmb k k y₀.2.2) = y := congrArg (fun x => x.2) hye
    obtain rfl : (linkEmb k k p₀.2.1, linkEmb k k p₀.2.2) = p := congrArg (fun x => x.2) hpe
    have hp1 : p₀.1 = (((Pi.single (radialCoord k i) a + y₀.2.1, w.1.1.2),
        (Pi.single (radialCoord k i) b + y₀.2.2, w.1.2.2)), e') := by
      rw [← unmoveSource_moveSource (k := k) p₀.1,
        show moveSource k p₀.1 = _ from congrArg Prod.fst hpe]
      refine Eq.trans ?_ (unmoveSource_moveSource (k := k) _)
      refine congrArg (unmoveSource k) (Prod.ext (Prod.ext (Prod.ext ?_ rfl)
        (Prod.ext ?_ rfl)) rfl) <;>
      · show _ = linkEmb k k (_ + _)
        rw [linkEmb_add le_rfl, linkEmb_self_single_radial h₁]
    have key := hn w hw eS heS y₀.2 e' p₀.2 p' a a' b b' ha ha1 ha' ha'1 hv (hy1 ▸ hy₀)
      (hp1 ▸ hp₀) hp'
    refine ⟨_, key, Prod.ext rfl (Prod.ext ?_ ?_)⟩ <;>
    · show Function.ExtendByZero.linearMap ℝ (linkCoord k k) _ = _
      rw [map_sub, map_add]
      show linkEmb k k (Pi.single (radialCoord k i') _) + linkEmb k k _ -
        linkEmb k k (Pi.single (radialCoord k i) _) = _
      rw [linkEmb_self_single_radial h₁, linkEmb_self_single_radial h₂]

end StructuredShape

end CobordismSingularities
