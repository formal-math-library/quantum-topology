/-
A Seifert fibred piece with one far side.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CompressingCyclic
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.HyperbolicCase
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertPieceGroups

/-!
# A piece with one far side

Let both slopes be killed by homomorphisms of the piece in which every killed class of the inner
torus crosses the band at least twice.  Then the compressing slopes are that far from the fibre,
and by the isotropy of the piece their distance is the product of these numbers and of the
distance of the slopes.  Both give the far side cyclic fillings, so it is Seifert fibred, and one
vector is within one of both compressing slopes by assumption, which is impossible.

## Main results

* `Manifold3.CyclicSurgery.TorusSplit.false_of_one_far_side`
-/

noncomputable section

open Set Topology Function Multiplicative
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath mapOfEq)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace Manifold3.CyclicSurgery

/-- Compressing slopes of one torus against the slopes of the other, in classes. -/
theorem slopeDistance_eq_of_forall_slopeClass {A : Type} [TopologicalSpace A] [T2Space A]
    [SecondCountableTopology A] [CompactSpace A] [ConnectedSpace A]
    [ChartedSpace (EuclideanHalfSpace 3) A] [IsManifold (𝓡∂ 3) ∞ A]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) A) (TA : BoundaryTori A 2) (τ₀ τ₁ : C(Circle × Circle, A))
    (h₀ : ∀ x, TA.torus 0 x = τ₀ x) (h₁ : ∀ x, TA.torus 1 x = τ₁ x)
    (γ : Path (τ₁ (1, 1)) (τ₀ (1, 1))) (r c : Fin 2 → ℤ × ℤ) (w : Fin 2 → ℤ)
    (h : ∀ i, ∀ φ : FundamentalGroup A (τ₁ (1, 1)) →* Multiplicative ℤ,
      φ (fundamentalGroupMulEquivOfPath γ.symm
          (FundamentalGroup.map τ₀ (1, 1) (slopeClass (r i)))) ^ w i *
        φ (FundamentalGroup.map τ₁ (1, 1) (slopeClass (c i))) = 1) :
    slopeDistance (c 0) (c 1) = (w 0 * w 1).natAbs * slopeDistance (r 0) (r 1) := by
  refine slopeDistance_eq_of_forall_hom hor TA (τ₁ (1, 1)) r c w fun i φ hr hc p q => ?_
  have hp : TA.curve 0 (r i).1 (r i).2 (Circle.exp 0) =
      τ₀.comp (circlesCurve (r i).1 (r i).2) (Circle.exp 0) := h₀ _
  have hq : TA.curve 1 (c i).1 (c i).2 (Circle.exp 0) =
      τ₁.comp (circlesCurve (c i).1 (c i).2) (Circle.exp 0) := h₁ _
  have e₁ := map_conj_loop_eq τ₀ (r i) γ φ (p.cast rfl hp.symm)
  have e₂ := map_conj_loop_eq τ₁ (c i) (Path.refl (τ₁ (1, 1))) φ (q.cast rfl hq.symm)
  have hl₁ : (p.trans ((Circle.loop 0 1).map hr)).trans p.symm =
      ((p.cast rfl hp.symm).trans ((Circle.loop 0 1).map
        (τ₀.comp (circlesCurve (r i).1 (r i).2)).continuous)).trans (p.cast rfl hp.symm).symm := by
    refine Path.ext (funext fun s => ?_)
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs
    · rfl
    · exact h₀ _
    · rfl
  have hl₂ : (q.trans ((Circle.loop 0 1).map hc)).trans q.symm =
      ((q.cast rfl hq.symm).trans ((Circle.loop 0 1).map
        (τ₁.comp (circlesCurve (c i).1 (c i).2)).continuous)).trans (q.cast rfl hq.symm).symm := by
    refine Path.ext (funext fun s => ?_)
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs
    · rfl
    · exact h₁ _
    · rfl
  rw [hl₁, hl₂, e₁, e₂, Path.refl_symm, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  exact h i φ

/-- Two vectors far from a third cannot both be near one vector and have too large a distance. -/
theorem false_of_near_vector {v w v' c₁ c₂ : ℤ × ℤ} (hvw : slopeDistance v w = 1)
    (hv' : IsCoprime v'.1 v'.2) (h₁ : 2 ≤ slopeDistance v c₁) (h₂ : 2 ≤ slopeDistance v c₂)
    (hd : 2 * (slopeDistance v c₁ * slopeDistance v c₂) ≤ slopeDistance c₁ c₂)
    (hn₁ : slopeDistance c₁ v' ≤ 1) (hn₂ : slopeDistance c₂ v' ≤ 1) : False := by
  simp only [slopeDistance] at *
  set D := (v.1 * w.2 - v.2 * w.1)
  set a₁ := v.1 * c₁.2 - v.2 * c₁.1
  set a₂ := v.1 * c₂.2 - v.2 * c₂.1
  set b₁ := c₁.1 * v'.2 - c₁.2 * v'.1
  set b₂ := c₂.1 * v'.2 - c₂.2 * v'.1
  set q := v.1 * v'.2 - v.2 * v'.1
  set Δ := c₁.1 * c₂.2 - c₁.2 * c₂.1
  have hid : q * Δ = a₂ * b₁ - a₁ * b₂ := by ring
  have hqΔ : q.natAbs * Δ.natAbs ≤ a₂.natAbs + a₁.natAbs := by
    rw [← Int.natAbs_mul, hid]
    refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add ?_ ?_) <;> rw [Int.natAbs_mul]
    · exact (Nat.mul_le_mul_left _ hn₁).trans_eq (mul_one _)
    · exact (Nat.mul_le_mul_left _ hn₂).trans_eq (mul_one _)
  rcases Nat.eq_zero_or_pos q.natAbs with hq | hq
  · -- the vector is then the fibre up to sign
    obtain ⟨x, y, hxy⟩ := hv'
    have hq0 : v.1 * v'.2 - v.2 * v'.1 = 0 := Int.natAbs_eq_zero.1 hq
    have hm₁ : a₁ = -(x * v.1 + y * v.2) * b₁ := by
      show v.1 * c₁.2 - v.2 * c₁.1 = -(x * v.1 + y * v.2) * (c₁.1 * v'.2 - c₁.2 * v'.1)
      linear_combination (v.2 * c₁.1 - v.1 * c₁.2) * hxy + (x * c₁.1 + y * c₁.2) * hq0
    obtain ⟨s, t, hst⟩ : IsCoprime v.1 v.2 := by
      rcases Int.natAbs_eq D with e | e <;> rw [hvw] at e
      · exact ⟨w.2, -w.1, by linear_combination e⟩
      · exact ⟨-w.2, w.1, by linear_combination -e⟩
    have hu : (x * v.1 + y * v.2).natAbs = 1 := by
      refine Int.natAbs_of_isUnit (IsUnit.of_mul_eq_one (s * v'.1 + t * v'.2) ?_)
      linear_combination hst * (x * v'.1 + y * v'.2) + hxy + (t * x - s * y) * hq0
    rw [hm₁, Int.natAbs_mul, Int.natAbs_neg, hu, one_mul] at h₁
    omega
  · have h3 : Δ.natAbs ≤ q.natAbs * Δ.natAbs := Nat.le_mul_of_pos_left _ hq
    have h4 := Nat.mul_le_mul_left a₁.natAbs h₂
    have h5 := Nat.mul_le_mul_right a₂.natAbs h₁
    omega

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {TM : BoundaryTori M 1} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ} {T : BoundaryTori P (k + 1)}

/-- **The case of one far side.** -/
theorem TorusSplit.false_of_one_far_side (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : TorusSplit TM T) (j : Fin k) (hone : ∀ l, l = j) (hX : IsToralPiece (S.far j))
    (hXb : Canon.manifoldBoundary 3 (S.far j) = range (S.farTorus j))
    (hXc : BoundsCyclicSlopes (S.far j) (S.farTorus j))
    (hXs : SeifertFibration (S.far j) → ∃ v' : ℤ × ℤ, IsCoprime v'.1 v'.2 ∧
      ∀ c : ℤ × ℤ, IsCoprime c.1 c.2 →
        IsCyclic (FundamentalGroup (S.far j) (S.farTorus j (1, 1)) ⧸
          Subgroup.normalClosure {torusClassHom (S.farTorus j) (ofAdd c)}) →
        slopeDistance c v' ≤ 1)
    (γ : Path (boundaryTorusMap T 0 (1, 1)) (boundaryTorusMap T j.succ (1, 1)))
    (cr : FundamentalGroup P (boundaryTorusMap T 0 (1, 1)) →* Multiplicative ℤ)
    {v₀ w₀ v w : ℤ × ℤ} (hb₀ : slopeDistance v₀ w₀ = 1) (hb : slopeDistance v w = 1)
    (hv₀ : cr (torusClassHom (boundaryTorusMap T 0) (ofAdd v₀)) = 1)
    (hw₀ : cr (torusClassHom (boundaryTorusMap T 0) (ofAdd w₀)) = ofAdd 1)
    (hv : cr (boundaryClassHom T j.succ γ (ofAdd v)) = 1)
    (hw : cr (boundaryClassHom T j.succ γ (ofAdd w)) = ofAdd 1)
    {r : Fin 2 → ℤ × ℤ} (hr : ∀ i, IsCoprime (r i).1 (r i).2)
    (hd : ∀ i, slopeDistance v₀ (r i) = 1) (hΔ : 2 ≤ slopeDistance (r 0) (r 1))
    (hkill : ∀ i, ∃ (H : Type) (_ : Group H)
      (Φ : FundamentalGroup P (boundaryTorusMap T 0 (1, 1)) →* H),
      Φ (torusClassHom (boundaryTorusMap T 0) (ofAdd (r i))) = 1 ∧
        (∀ n : ℤ, Φ (boundaryClassHom T j.succ γ (ofAdd v)) ^ n = 1 → n = 0) ∧
        ∀ c : ℤ × ℤ, IsCoprime c.1 c.2 →
          Φ (boundaryClassHom T j.succ γ (ofAdd c)) = 1 → 2 ≤ slopeDistance v c)
    (hfill : ∀ i, ∃ (W : Type) (_ : TopologicalSpace W) (w : W),
      IsDehnFilling M (fun _ : Unit => range (TM.torus 0))
          (fun _ => TM.curve 0 (r i).1 (r i).2) W ∧ IsCyclic (FundamentalGroup W w)) : False := by
  have hc := S.isTorusCut_near j
  have hT := S.range_torus_subset_near j
  obtain ⟨csA, hsA, TA, horA, hcA, hconA, hTA₀, hTA₁⟩ := hc.exists_boundaryTori_left hor TM hT
  obtain ⟨csB, hsB, TB, horB, hcB, hconB, hTB⟩ := hc.exists_boundaryTori_right hor TM hT
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hc.pathConnectedSpace_left
  have := hc.pathConnectedSpace_right
  -- the near side is the piece
  have hnear : range S.incl = S.near j :=
    (union_eq_left.2 (iUnion_subset fun l => absurd (hone l.1) l.2)).symm
  let ν : P ≃ₜ S.near j :=
    S.isClosedEmbedding_incl.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hnear)
  let νs : C(S.near j, P) := (ν.symm : C(S.near j, P))
  let τ₀ : C(Circle × Circle, S.near j) := ⟨TA.torus 0, (TA.isEmbedding 0).continuous⟩
  have hν₁ : ∀ x, ν (T.torus j.succ x) = hc.leftTorus x := fun x =>
    Subtype.ext (S.collar_zero j x).symm
  have hν₀ : ∀ x, ν (T.torus 0 x) = τ₀ x := fun x =>
    Subtype.ext ((S.incl_torus_zero x).trans (hTA₀ x).symm)
  have hs₁ : ∀ x, νs (hc.leftTorus x) = boundaryTorusMap T j.succ x := fun x =>
    ν.symm_apply_eq.2 (hν₁ x).symm
  have hs₀ : ∀ x, νs (τ₀ x) = boundaryTorusMap T 0 x := fun x => ν.symm_apply_eq.2 (hν₀ x).symm
  let δ : Path (hc.leftTorus (1, 1)) (τ₀ (1, 1)) :=
    (γ.symm.map ν.continuous).cast (hν₁ _).symm (hν₀ _).symm
  let θ : FundamentalGroup (S.near j) (hc.leftTorus (1, 1)) →*
      FundamentalGroup P (boundaryTorusMap T 0 (1, 1)) :=
    (fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp (mapOfEq νs (hs₁ (1, 1)))
  have hθ₁ : ∀ s, θ (FundamentalGroup.map hc.leftTorus (1, 1) (slopeClass s)) =
      boundaryClassHom T j.succ γ (ofAdd s) := fun s =>
    congrArg (fundamentalGroupMulEquivOfPath γ).symm
      (FundamentalGroup.mapOfEq_map_apply (ContinuousMap.ext hs₁) _ _)
  have hθ₀ : ∀ s, θ (fundamentalGroupMulEquivOfPath δ.symm
      (FundamentalGroup.map τ₀ (1, 1) (slopeClass s))) =
      torusClassHom (boundaryTorusMap T 0) (ofAdd s) := fun s => by
    show (fundamentalGroupMulEquivOfPath γ).symm (mapOfEq νs (hs₁ (1, 1)) _) = _
    rw [MulEquiv.symm_apply_eq, ← NormalSurfaces.SeifertClass.mulEquivOfPath_mapOfEq νs
      (hs₀ (1, 1)) (hs₁ (1, 1)) δ.symm γ (fun u => by
        show γ u = ν.symm (ν (γ (unitInterval.symm (unitInterval.symm u))))
        rw [ν.symm_apply_apply, unitInterval.symm_symm])]
    exact congrArg _ (FundamentalGroup.mapOfEq_map_apply (ContinuousMap.ext hs₀) _ _)
  have hemb : IsEmbedding (S.farTorus j) := by
    have h : TB.torus 0 = ⇑(S.farTorus j) := funext hTB
    rw [← h]
    exact TB.isEmbedding 0
  -- the compressing slopes
  have hstep : ∀ i, ∃ (c : ℤ × ℤ) (e : ℤ), IsCoprime c.1 c.2 ∧ 2 ≤ slopeDistance v c ∧
      e.natAbs = slopeDistance v c ∧
      (∀ φ : FundamentalGroup (S.near j) (hc.leftTorus (1, 1)) →* Multiplicative ℤ,
        φ (fundamentalGroupMulEquivOfPath δ.symm
            (FundamentalGroup.map τ₀ (1, 1) (slopeClass (r i)))) ^ e *
          φ (FundamentalGroup.map hc.leftTorus (1, 1) (slopeClass c)) = 1) ∧
      IsCyclic (FundamentalGroup (S.far j) (hc.rightTorus (1, 1)) ⧸ Subgroup.normalClosure
        {FundamentalGroup.map hc.rightTorus (1, 1) (slopeClass c)}) := fun i => by
    obtain ⟨W, _, w', hW, hWc⟩ := hfill i
    obtain ⟨H, _, Φ, hΦr, hΦv, hΦc⟩ := hkill i
    obtain ⟨_, _, _, _, e', A', B', hc', jA, φ, hjA, hφ, hsurj, _, hker⟩ :=
      hc.exists_cut_filling TM hT TA hTA₀ (hr i) hW
    obtain ⟨c, hcomp, hcyc⟩ := hc.exists_isCompressingFor_isCyclic
      (fun x => injective_map_of_isToralPiece hX hemb hXb x)
      hc' jA φ hjA hφ hsurj τ₀ (r i) (fun a₀ _ _ ψ hψ => hker a₀ ψ hψ) δ w' hWc
      ⟨H, inferInstance, Φ.comp θ, v, by rw [MonoidHom.comp_apply, hθ₀, hΦr], fun n hn =>
        hΦv n (by rwa [MonoidHom.comp_apply, hθ₁] at hn)⟩
    obtain ⟨e, he⟩ := hcomp.exists_forall_hom
    have hck : Φ (boundaryClassHom T j.succ γ (ofAdd c)) = 1 := by
      have h1 := hcomp.kills H (Φ.comp θ) (by rw [MonoidHom.comp_apply, hθ₀, hΦr])
      rwa [MonoidHom.comp_apply, hθ₁] at h1
    refine ⟨c, e, hcomp.isCoprime, hΦc c hcomp.isCoprime hck, ?_, he, hcyc⟩
    obtain ⟨a, d, hd', hUd, -⟩ :=
      exists_zpow_mul_zpow_eq (torusClassHom (boundaryTorusMap T 0)) hb₀ (r i)
    obtain ⟨a', n, hn, hUn, -⟩ :=
      exists_zpow_mul_zpow_eq (boundaryClassHom T j.succ γ) hb c
    have h1 := congrArg Multiplicative.toAdd (he (cr.comp θ))
    change toAdd (cr (θ _) ^ e * cr (θ _)) = toAdd 1 at h1
    rw [hθ₀, hθ₁, hUd, hUn] at h1
    simp only [map_mul, map_zpow, hv₀, hw₀, hv, hw, one_zpow, one_mul, toAdd_mul, toAdd_zpow,
      toAdd_ofAdd, toAdd_one, smul_eq_mul, mul_one] at h1
    rw [← hn, show n = -(e * d) by linarith, Int.natAbs_neg, Int.natAbs_mul,
      show d.natAbs = 1 from hd'.trans (hd i), mul_one]
  choose c e hcp hc2 he hhom hcyc using hstep
  have hdist : slopeDistance (c 0) (c 1) =
      slopeDistance v (c 0) * slopeDistance v (c 1) * slopeDistance (r 0) (r 1) := by
    rw [slopeDistance_eq_of_forall_slopeClass horA TA τ₀ hc.leftTorus (fun _ => rfl) hTA₁ δ r c e
      hhom, Int.natAbs_mul, he, he]
  have hmul : 2 * (slopeDistance v (c 0) * slopeDistance v (c 1)) ≤ slopeDistance (c 0) (c 1) := by
    rw [hdist, mul_comm]
    exact Nat.mul_le_mul_left _ hΔ
  -- the far side is Seifert fibred
  have hY : ∀ i, ∃ (Y : Type) (_ : TopologicalSpace Y) (y : Y),
      IsCyclic (FundamentalGroup Y y) ∧ IsDehnFilling (S.far j)
        (fun _ : Unit => range (S.farTorus j))
        (fun _ u => S.farTorus j (u ^ (c i).1, u ^ (c i).2)) Y :=
    fun i => exists_cyclic_filling TB hc.rightTorus hTB (hcp i) (hcyc i)
  obtain ⟨Y₀, _, y₀, hy₀, hY₀⟩ := hY 0
  obtain ⟨Y₁, _, y₁, hy₁, hY₁⟩ := hY 1
  rcases hXc (c 0) (c 1) (hcp 0) (hcp 1) Y₀ Y₁ hY₀ hY₁ y₀ y₁ hy₀ hy₁ with hle | ⟨⟨SX⟩⟩
  · have := Nat.mul_le_mul (hc2 0) (hc2 1)
    omega
  obtain ⟨v', hv', hnear'⟩ := hXs SX
  exact false_of_near_vector hb hv' (hc2 0) (hc2 1) hmul (hnear' _ (hcp 0) (hcyc 0))
    (hnear' _ (hcp 1) (hcyc 1))

end Manifold3.CyclicSurgery
