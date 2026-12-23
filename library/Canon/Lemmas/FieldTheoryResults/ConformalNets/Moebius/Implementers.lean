/-
The implementers of Möbius transformations on a vacuum circle.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Dilations

/-!
# The action of Möbius transformations on a vacuum circle

The implementers of Möbius transformations on a vacuum circle form a central extension of the
universal cover of the Möbius group. The unitaries that keep the cone lift the dilations, and the
extension splits. The group is perfect, so it splits in one way only.

## Main definitions

* `FieldTheoryResults.ConformalNets.moebiusImplementers`: the central extension.
* `FieldTheoryResults.ConformalNets.onCircle`: operators of the standard form on the vacuum circle.

## Main results

* `FieldTheoryResults.ConformalNets.exists_moebiusAction`: existence.
* `FieldTheoryResults.ConformalNets.moebiusAction_unique`: uniqueness.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net} {C : Net.CircleRep A} {S : StandardForm (A.alg upperHalf).alg}
  {R : S.space ≃ₗᵢ[ℂ] C.space} {g g' : ℝ → ℝ}

/-- An operator that commutes with every arc of a vacuum circle belongs to the upper half. -/
theorem exists_act_of_commutesWithArcs (hR : IsVacuumCircle C S R) {T : C.space →L[ℂ] C.space}
    (hT : CommutesWithArcs C T) : ∃ x, C.act upperHalf Net.upperHalf_length x = T := by
  obtain ⟨x, hx⟩ : ∃ x, S.rep x = R.symm.conjStarAlgEquiv T := by
    refine S.mem_range_rep _ fun z hz => ?_
    obtain ⟨y, rfl⟩ := (S.mem_commutant z).1 hz
    refine ContinuousLinearMap.ext fun v => R.injective ?_
    show R ((S.right y).unop (R.symm (T (R v)))) = R (R.symm (T (R ((S.right y).unop v))))
    rw [hR.2, R.apply_symm_apply, R.apply_symm_apply, hR.2]
    exact (DFunLike.congr_fun (hT _ _ _).eq (R v)).symm
  refine ⟨x, ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨u, rfl⟩ := R.surjective v
  rw [← hR.1, hx]
  exact R.apply_symm_apply _

/-- Two operators that commute with every arc of a vacuum circle commute with each other. -/
theorem commute_of_commutesWithArcs (hR : IsVacuumCircle C S R) {T T' : C.space →L[ℂ] C.space}
    (hT : CommutesWithArcs C T) (hT' : CommutesWithArcs C T') : Commute T T' := by
  obtain ⟨x, rfl⟩ := exists_act_of_commutesWithArcs hR hT
  exact (hT' _ _ x).symm

/-- Two reflections in a row implement a rotation. -/
theorem implements_of_reflectsArcs {m m' : ℝ} {K K' : C.space ≃ₗᵢ⋆[ℂ] C.space}
    (h : ReflectsArcs C m K) (h' : ReflectsArcs C m' K') :
    C.Implements (Unitary.linearIsometryEquiv.symm (K'.trans K)) fun t => t + (m - m') := by
  intro J J' hJ hJ' f hf x
  let V := Unitary.linearIsometryEquiv.symm (K'.trans K)
  let J₀ : Interval := ⟨m' - J.hi, m' - J.lo, by linarith [J.lt]⟩
  have h₀ : J₀.hi - J₀.lo < 4 := by show m' - J.lo - (m' - J.hi) < 4; linarith
  let r : Interval.Emb J J₀ := Interval.Emb.reflect m' le_rfl le_rfl
  let r' : Interval.Emb J₀ J' := Interval.Emb.reflect m
    (by
      have := (f ⟨J.lo, J.lo_mem⟩).2.1
      rw [hf] at this
      show J'.lo ≤ m - (m' - J.lo)
      linarith)
    (by
      have := (f ⟨J.hi, J.hi_mem⟩).2.2
      rw [hf] at this
      show m - (m' - J.hi) ≤ J'.hi
      linarith)
  have e : (V : C.space →L[ℂ] C.space) * C.act J hJ x = C.act J' hJ' (A.map f x) * V := by
    refine ContinuousLinearMap.ext fun v => ?_
    show K (K' (C.act J hJ x v)) = C.act J' hJ' (A.map f x) (K (K' v))
    rw [h' hJ h₀ r 0 (fun t => by show m' - (t : ℝ) = _; simp), h h₀ hJ' r' 0 (fun t => by
      show m - (t : ℝ) = _; simp), ← A.map_star, star_star, ← A.map_comp, A.map_congr fun t => ?_]
    show m - (m' - (t : ℝ)) = f t
    rw [hf]
    ring
  show (V : C.space →L[ℂ] C.space) * _ * star (V : C.space →L[ℂ] C.space) = _
  rw [e, mul_assoc, Unitary.mul_star_self_of_mem V.2, mul_one]

theorem isCircleDiffeo_coe (σ : moebiusCover) : IsCircleDiffeo σ.1 := by
  obtain ⟨_, _, _, _, -, h⟩ := mem_moebiusCover_iff.1 σ.2
  exact h.isCircleDiffeo

/-- The implementers of Möbius transformations. -/
def moebiusImplementers (C : Net.CircleRep A) :
    Subgroup (moebiusCover × unitary (C.space →L[ℂ] C.space)) where
  carrier := {p | C.Implements p.2 p.1.1}
  one_mem' := C.implements_one
  mul_mem' {p q} hp hq := Net.CircleRep.Implements.comp (isCircleDiffeo_coe q.1)
    (isCircleDiffeo_coe p.1) hq hp
  inv_mem' {p} hp := implements_star (isCircleDiffeo_coe p.1) (p.1.1.apply_symm_apply) hp

/-- The transformation that an element implements. -/
def moebiusProjection (C : Net.CircleRep A) : moebiusImplementers C →* moebiusCover :=
  (MonoidHom.fst _ _).comp (Subgroup.subtype _)

/-- The kernel of the projection is central. -/
theorem commute_of_moebiusProjection_eq_one (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    {p : moebiusImplementers C} (hp : moebiusProjection C p = 1) (q : moebiusImplementers C) :
    Commute p q := by
  have hi : C.Implements p.1.2 fun t => t := by
    have h : C.Implements p.1.2 p.1.1.1 := p.2
    rwa [show p.1.1 = 1 from hp] at h
  have hz : CommutesWithArcs C (p.1.2 : C.space →L[ℂ] C.space) := by
    simpa using commutesWithArcs_of_implements IsCircleDiffeo.refl C.implements_one hi
  obtain ⟨V, hV⟩ := exists_isInnerImplementer C hA (isCircleDiffeo_coe q.1.1)
  have hc := commute_of_commutesWithArcs hR hz
    (commutesWithArcs_of_implements (isCircleDiffeo_coe q.1.1) hV.1 q.2)
  have e : (V : C.space →L[ℂ] C.space) * ((star V * q.1.2 : unitary (C.space →L[ℂ] C.space)) :
      C.space →L[ℂ] C.space) = q.1.2 := by
    rw [← Submonoid.coe_mul, ← mul_assoc, Unitary.mul_star_self, one_mul]
  refine Subtype.ext (Prod.ext ?_ (Subtype.ext (e ▸ (hV.2 _ hz).mul_right hc).eq))
  show p.1.1 * q.1.1 = q.1.1 * p.1.1
  rw [show p.1.1 = 1 from hp, one_mul, mul_one]

/-- An operator of the standard form on the vacuum circle. -/
def onCircle (R : S.space ≃ₗᵢ[ℂ] C.space) (G : S.space ≃ₗᵢ[ℂ] S.space) :
    unitary (C.space →L[ℂ] C.space) :=
  Unitary.linearIsometryEquiv.symm (R.symm.trans (G.trans R))

theorem onCircle_mul (G G' : S.space ≃ₗᵢ[ℂ] S.space) :
    onCircle R G * onCircle R G' = onCircle R (G'.trans G) :=
  Subtype.ext (ContinuousLinearMap.ext fun v =>
    congrArg (fun u => R (G u)) (R.symm_apply_apply (G' (R.symm v))))

/-- The canonical unitary of a diffeomorphism of the upper half implements it. -/
theorem IsSqueezeUnitary.implements (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    (hg : IsSqueeze g) {G : S.space ≃ₗᵢ[ℂ] S.space} (hG : IsSqueezeUnitary S g G) :
    C.Implements (onCircle R G) g := by
  obtain ⟨f, τ, ⟨hf, hτ⟩, -, hG⟩ := hG
  obtain ⟨W, hW, hi⟩ := exists_implementer_squeeze hA hR hg hf hτ hG
  rwa [show onCircle R G = W from Subtype.ext (ContinuousLinearMap.ext fun v => by
    obtain ⟨u, rfl⟩ := R.surjective v
    exact (congrArg (fun z => R (G z)) (R.symm_apply_apply u)).trans (hW u).symm)]

/-- **The Möbius transformations act on the vacuum circle**, and those that keep the upper half act
by their canonical unitaries. -/
theorem exists_moebiusAction (hA : A.IsConformal) (hR : IsVacuumCircle C S R) :
    ∃ U : moebiusCover →* unitary (C.space →L[ℂ] C.space), (∀ σ, C.Implements (U σ) σ.1) ∧
      ∀ σ G, IsSqueeze σ.1 → IsSqueezeUnitary S σ.1 G → U σ = onCircle R G := by
  obtain ⟨δ, n, w, h, hδ, hw⟩ := exists_isRankOne
  have hsq : ∀ {s}, 0 < s → IsSqueeze (δ s).1 := fun hs => (hδ hs).1.isSqueeze (hδ hs).2
  choose G hG using fun s => show ∃ G, 0 < s → IsSqueezeUnitary S (δ s).1 G from
    if hs : 0 < s then (exists_isSqueezeUnitary S (hsq hs)).imp fun _ h _ => h
    else ⟨LinearIsometryEquiv.refl ℂ _, fun h => absurd h hs⟩
  choose D hD using fun s => show ∃ p : moebiusImplementers C, 0 < s → p.1 = (δ s, onCircle R (G s))
    from if hs : 0 < s then ⟨⟨_, (hG s hs).implements hA hR (hsq hs)⟩, fun _ => rfl⟩
    else ⟨1, fun h => absurd h hs⟩
  -- the half turn is the product of two reflections
  let r : Interval.Emb upperHalf upperHalf :=
    Interval.Emb.reflect 0 (by norm_num [upperHalf]) (by norm_num [upperHalf])
  have hr : ∀ t, (r t : ℝ) = -(t : ℝ) := fun t => zero_sub (t : ℝ)
  obtain ⟨j, hj⟩ := exists_reflectionConjugation hA S hr
  have hJ : C.Implements (onCircle R (S.J.trans j)) w.1 := by
    have h₀ : C.Implements (Unitary.linearIsometryEquiv.symm ((R.symm.trans (S.J.trans R)).trans
        (R.symm.trans (j.trans R)))) fun t => t + (0 - 2) :=
      implements_of_reflectsArcs (hR.reflectsArcs_reflection hA hr hj) (hR.reflectsArcs_J hA)
    rw [show ⇑w.1 = fun t => t + (0 - 2) from funext fun t => by rw [hw]; ring]
    rwa [show onCircle R (S.J.trans j) = Unitary.linearIsometryEquiv.symm ((R.symm.trans
        (S.J.trans R)).trans (R.symm.trans (j.trans R))) from Subtype.ext (ContinuousLinearMap.ext
      fun v => (congrArg (fun z => R (j z)) (R.symm_apply_apply (S.J (R.symm v)))).symm)]
  have hDmul : ∀ {s t : ℝ}, 0 < s → 0 < t → D (s * t) = D s * D t := fun {s t} hs ht => by
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, hD s hs, hD t ht, hD _ (mul_pos hs ht), Prod.mk_mul_mk, onCircle_mul,
      h.torus_mul hs ht]
    refine congrArg (fun G => (δ s * δ t, onCircle R G)) ?_
    exact (hG _ (mul_pos hs ht)).unique (h.torus_mul hs ht ▸ (hG t ht).comp (hG s hs))
  have hDw : ∀ {s : ℝ}, 0 < s →
      (⟨(w, onCircle R (S.J.trans j)), hJ⟩ : moebiusImplementers C) * D s =
        D s⁻¹ * ⟨(w, onCircle R (S.J.trans j)), hJ⟩ := fun {s} hs => by
    have e : ⇑(δ s⁻¹).1 = fun t => -(δ s).1 (-t) := funext fun t => by
      have h₁ := congrArg (fun σ : moebiusCover => σ.1 (t + 2)) (h.weyl_torus hs)
      change w.1 ((δ s).1 (t + 2)) = (δ s⁻¹).1 (w.1 (t + 2)) at h₁
      rw [hw, hw, add_sub_cancel_right] at h₁
      rw [← h₁, show t + 2 = 2 - -t by ring, (hsq hs).2.1]
      ring
    have hG' : G s⁻¹ = j.trans ((G s).trans j) :=
      (hG _ (inv_pos.2 hs)).unique (e ▸ (hG s hs).reflect (hsq hs) hr hj)
    obtain ⟨-, τ, -, -, hτ⟩ := hG s hs
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hD s hs, hD _ (inv_pos.2 hs), Prod.mk_mul_mk,
      Prod.mk_mul_mk, onCircle_mul, onCircle_mul, h.weyl_torus hs, hG']
    refine congrArg (fun G => (δ s⁻¹ * w, onCircle R G)) (LinearIsometryEquiv.ext fun v => ?_)
    show j (S.J (G s v)) = j (G s (j (j (S.J v))))
    rw [hj.apply_apply hr, hτ.map_J]
  obtain ⟨U, hU, hUδ⟩ := h.exists_section (π := moebiusProjection C)
    (fun _ hz => commute_of_moebiusProjection_eq_one hA hR hz)
    (fun a => by
      obtain ⟨V, hV⟩ := C.exists_implements hA (isCircleDiffeo_coe (n a))
      exact ⟨⟨(n a, V), hV⟩, rfl⟩) hDmul (fun {s} hs => congrArg Prod.fst (hD s hs)) rfl hDw
  refine ⟨(MonoidHom.snd _ _).comp ((Subgroup.subtype _).comp U), fun σ => ?_,
    fun σ G' hσ hG' => ?_⟩
  · have h₁ : C.Implements (U σ).1.2 (U σ).1.1.1 := (U σ).2
    rwa [show (U σ).1.1 = σ from hU σ] at h₁
  · obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ δ s = σ := by
      obtain ⟨s, hs, hl⟩ := exists_isMoebiusLift_of_apply_eq hσ.2.2.2 hσ.2.2.1
      exact ⟨s, hs, Subtype.ext (DFunLike.coe_injective
        ((hδ hs).1.eq_of_apply_eq hl ((hδ hs).2.trans hσ.2.2.2.symm)))⟩
    show (U (δ s)).1.2 = _
    rw [hUδ s hs, hD s hs, (hG s hs).unique hG']

/-- **The Möbius transformations act on the vacuum circle in one way only.** -/
theorem moebiusAction_unique (hA : A.IsConformal) (hR : IsVacuumCircle C S R)
    {U U' : moebiusCover →* unitary (C.space →L[ℂ] C.space)} (h : ∀ σ, C.Implements (U σ) σ.1)
    (h' : ∀ σ, C.Implements (U' σ) σ.1) : U = U' := by
  obtain ⟨δ, n, w, hrel, -, -⟩ := exists_isRankOne
  let P : (U : moebiusCover →* unitary (C.space →L[ℂ] C.space)) →
      (∀ σ, C.Implements (U σ) σ.1) → (moebiusCover →* moebiusImplementers C) := fun U h =>
    ((MonoidHom.id _).prod U).codRestrict _ h
  have e : P U h = P U' h' := hrel.hom_eq (π := moebiusProjection C)
    (fun _ hz => commute_of_moebiusProjection_eq_one hA hR hz) fun _ => rfl
  exact MonoidHom.ext fun σ => congrArg (fun q => (q σ).1.2) e

end FieldTheoryResults.ConformalNets
