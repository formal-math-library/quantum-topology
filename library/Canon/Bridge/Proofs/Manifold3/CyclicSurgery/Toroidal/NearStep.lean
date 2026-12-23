/-
Replacing one far side by a solid torus, keeping two cyclic fillings.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CutFilling
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CutManifold
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.FillingStep
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Near
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Replacement
import Canon.Lemmas.Manifold3.FillingInterior

/-!
# One step of the replacement

Let two slopes at distance at least two have cyclic fillings and let a torus of the split be
injective in its far side, which has no two simply connected fillings along slopes at distance at
least two.  If both compressing slopes of the torus kill the far side, their distance is a
multiple of that of the two slopes by the isotropy of the near side, so they agree.  Hence some
slope outside any finite set is admissible for both, and the far side can be replaced by a solid
torus along it.

## Main definitions

* `Manifold3.CyclicSurgery.NoSimplyConnectedPair`: no two simply connected fillings along slopes
  at distance at least two.

## Main results

* `Manifold3.CyclicSurgery.TorusSplit.exists_slope_replacement`
-/

noncomputable section

open Set Topology Metric Function
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

namespace Manifold3.CyclicSurgery

/-- No two slopes of the torus `τ` of `X` at distance at least two have simply connected
fillings. -/
def NoSimplyConnectedPair (X : Type) [TopologicalSpace X] (τ : C(Circle × Circle, X)) : Prop :=
  ∀ r₁ r₂ : ℤ × ℤ, IsCoprime r₁.1 r₁.2 → IsCoprime r₂.1 r₂.2 →
    ∀ (W₁ W₂ : Type) [TopologicalSpace W₁] [TopologicalSpace W₂] [SimplyConnectedSpace W₁]
      [SimplyConnectedSpace W₂],
      IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r₁.1, u ^ r₁.2)) W₁ →
      IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r₂.1, u ^ r₂.2)) W₂ →
      slopeDistance r₁ r₂ ≤ 1

/-- A filling along a slope, with the class of the slope killed in its group, onto which the
group of the manifold maps. -/
theorem exists_filling_slopeClass {B : Type} [TopologicalSpace B] [T2Space B]
    [SecondCountableTopology B] [PathConnectedSpace B] [ChartedSpace (EuclideanHalfSpace 3) B]
    (TB : BoundaryTori B 1) (τ : C(Circle × Circle, B)) (hτ : ∀ x, TB.torus 0 x = τ x)
    {c : ℤ × ℤ} (hc : IsCoprime c.1 c.2) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PathConnectedSpace Y) (j : C(B, Y)),
      IsDehnFilling B (fun _ : Unit => range τ) (fun _ u => τ (u ^ c.1, u ^ c.2)) Y ∧
      Surjective (FundamentalGroup.map j (τ (1, 1))) ∧
      FundamentalGroup.map j (τ (1, 1)) (FundamentalGroup.map τ (1, 1) (slopeClass c)) = 1 := by
  obtain ⟨Y, _, hY⟩ := TB.exists_isDehnFilling_curve (ι := Unit) (f := fun _ => (0 : Fin 1))
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => c) (fun _ => hc)
  obtain ⟨j, hY', hnull, hj⟩ := TB.exists_fillingMap 0 hc hY
  refine ⟨Y, inferInstance, hY', j, ?_, (hj _).1, ?_⟩
  · have hr : range (TB.torus 0) = range τ := congrArg range (funext hτ)
    rw [show (fun _ : Unit => range (TB.torus 0)) = fun _ : Unit => range τ from
      funext fun _ => hr, show (fun _ : Unit => TB.curve 0 c.1 c.2) =
        fun (_ : Unit) (u : Circle) => τ (u ^ c.1, u ^ c.2) from
          funext fun _ => funext fun u => hτ _] at hY
    exact hY
  · have hnull' : (j.comp (τ.comp (circlesCurve c.1 c.2))).Nullhomotopic := by
      rwa [show (⟨TB.curve 0 c.1 c.2, TB.continuous_curve 0 c.1 c.2⟩ : C(Circle, B)) =
        τ.comp (circlesCurve c.1 c.2) from ContinuousMap.ext fun u => hτ _] at hnull
    have h := map_slopeClass_eq_one τ c j hnull' (Path.refl (τ (1, 1)))
    rwa [Path.refl_symm, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at h

/-- A filling of a manifold along a slope whose class generates its group normally is simply
connected. -/
theorem exists_simplyConnected_filling {B : Type} [TopologicalSpace B] [T2Space B]
    [SecondCountableTopology B] [PathConnectedSpace B] [ChartedSpace (EuclideanHalfSpace 3) B]
    (TB : BoundaryTori B 1) (τ : C(Circle × Circle, B)) (hτ : ∀ x, TB.torus 0 x = τ x)
    {c : ℤ × ℤ} (hc : IsCoprime c.1 c.2)
    (hkill : ∀ (H : Type) [Group H] (ψ : FundamentalGroup B (τ (1, 1)) →* H),
      ψ (FundamentalGroup.map τ (1, 1) (slopeClass c)) = 1 → ψ = 1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : SimplyConnectedSpace Y),
      IsDehnFilling B (fun _ : Unit => range τ) (fun _ u => τ (u ^ c.1, u ^ c.2)) Y := by
  obtain ⟨Y, _, _, j, hY, hsurj, h1⟩ := exists_filling_slopeClass TB τ hτ hc
  have hone := hkill _ (FundamentalGroup.map j (τ (1, 1))) h1
  have hall : ∀ a : FundamentalGroup Y (j (τ (1, 1))), a = 1 := fun a => by
    obtain ⟨b, rfl⟩ := hsurj a
    exact DFunLike.congr_fun hone b
  refine ⟨Y, inferInstance, simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun x l => Path.Homotopic.Quotient.eq.1 ?_⟩, hY⟩
  let p := PathConnectedSpace.somePath x (j (τ (1, 1)))
  exact (fundamentalGroupMulEquivOfPath p).injective
    ((hall (fundamentalGroupMulEquivOfPath p
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))).trans (map_one _).symm)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {TM : BoundaryTori M 1} {P : Type} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
  [CompactSpace P] [ConnectedSpace P] [ChartedSpace (EuclideanHalfSpace 3) P]
  [IsManifold (𝓡∂ 3) ∞ P] {k : ℕ} {T : BoundaryTori P (k + 1)}

omit [T2Space P] [SecondCountableTopology P] [CompactSpace P] [ConnectedSpace P]
  [IsManifold (𝓡∂ 3) ∞ P] in
/-- **One step.** Some slope outside a given finite set may replace a far side by a solid torus so
that both fillings keep cyclic groups. -/
theorem TorusSplit.exists_slope_replacement (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : TorusSplit TM T) (i : Fin k)
    (hinj : ∀ x, Injective (FundamentalGroup.map (S.farTorus i) x))
    (hfar : NoSimplyConnectedPair (S.far i) (S.farTorus i)) {r₁ r₂ : ℤ × ℤ}
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2) (hΔ : 2 ≤ slopeDistance r₁ r₂)
    (hcyc : ∀ r, r = r₁ ∨ r = r₂ → ∃ (W : Type) (_ : TopologicalSpace W) (w : W),
      IsDehnFilling M (fun _ : Unit => range (TM.torus 0)) (fun _ => TM.curve 0 r.1 r.2) W ∧
        IsCyclic (FundamentalGroup W w)) (E : Finset (ℤ × ℤ)) :
    ∃ t : ℤ × ℤ, IsCoprime t.1 t.2 ∧ t ∉ E ∧
      ∃ (M' : Type) (_ : TopologicalSpace M') (_ : T2Space M') (_ : SecondCountableTopology M')
        (_ : CompactSpace M') (_ : ConnectedSpace M')
        (_ : ChartedSpace (EuclideanHalfSpace 3) M') (_ : IsManifold (𝓡∂ 3) ∞ M')
        (TM' : BoundaryTori M' 1) (S' : TorusSplit TM' T),
        Manifold.IsOrientableB (𝓡∂ 3) M' ∧
        (∀ l, l ≠ i → ∃ φ : S.far l ≃ₜ S'.far l, ∀ x, φ (S.farTorus l x) = S'.farTorus l x) ∧
        (∃ g : closedBall (0 : ℂ) 1 × Circle ≃ₜ S'.far i,
          g '' {x | ‖(x.1 : ℂ)‖ = 1} = range (S'.farTorus i) ∧
          ∀ u, g (solidTorusMeridian u) = S'.farTorus i (u ^ t.1, u ^ t.2)) ∧
        ∀ r, r = r₁ ∨ r = r₂ → ∃ (W : Type) (_ : TopologicalSpace W) (w : W),
          IsDehnFilling M' (fun _ : Unit => range (TM'.torus 0))
            (fun _ => TM'.curve 0 r.1 r.2) W ∧ IsCyclic (FundamentalGroup W w) := by
  classical
  have hc := S.isTorusCut_near i
  have hT := S.range_torus_subset_near i
  obtain ⟨csA, hsA, TA, horA, hcA, hconA, hTA₀, hTA₁⟩ := hc.exists_boundaryTori_left hor TM hT
  obtain ⟨csB, hsB, TB, horB, hcB, hconB, hTB⟩ := hc.exists_boundaryTori_right hor TM hT
  have : LocallyPathConnectedSpace M :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hc.pathConnectedSpace_left
  have := hc.pathConnectedSpace_right
  let τ₀ : C(Circle × Circle, S.near i) := ⟨TA.torus 0, (TA.isEmbedding 0).continuous⟩
  let γ := PathConnectedSpace.somePath (hc.leftTorus (1, 1)) (τ₀ (1, 1))
  let ι := FundamentalGroup.map hc.leftTorus ((1 : Circle), (1 : Circle))
  let ρ : ℤ × ℤ → FundamentalGroup (S.near i) (hc.leftTorus (1, 1)) := fun r =>
    fundamentalGroupMulEquivOfPath γ.symm (FundamentalGroup.map τ₀ (1, 1) (slopeClass r))
  -- the compressing slopes
  let Q : ℤ × ℤ → Prop := fun c => ∀ (H : Type) [Group H]
    (ψ : FundamentalGroup (S.far i) (hc.rightTorus (1, 1)) →* H),
    ψ (FundamentalGroup.map hc.rightTorus (1, 1) (slopeClass c)) = 1 → ψ = 1
  have hstep : ∀ r, r = r₁ ∨ r = r₂ → ∃ c, IsCompressingFor ι (ρ r) c ∧
      ((∀ (H : Type) [Group H] (ψ : FundamentalGroup (S.near i) (hc.leftTorus (1, 1)) →* H),
        ψ (ρ r) = 1 → ψ.range ≤ (ψ.comp ι).range) ∨ Q c) := fun r hr => by
    obtain ⟨W, _, w, hW, hWc⟩ := hcyc r hr
    have hr' : IsCoprime r.1 r.2 := by rcases hr with rfl | rfl <;> assumption
    obtain ⟨_, _, _, _, e', A', B', hc', jA, φ, hjA, hφ, hsurj, _, hker⟩ :=
      hc.exists_cut_filling TM hT TA hTA₀ hr' hW
    exact hc.exists_isCompressingFor hinj hc' jA φ hjA hφ hsurj τ₀ r
      (fun a₀ _ _ ψ hψ => hker a₀ ψ hψ) γ w hWc
  obtain ⟨c₁, hc₁, hd₁⟩ := hstep r₁ (Or.inl rfl)
  obtain ⟨c₂, hc₂, hd₂⟩ := hstep r₂ (Or.inr rfl)
  -- two compressing slopes which both kill the far side agree
  have hQ : Q c₁ → Q c₂ → slopeDistance c₁ c₂ = 0 := fun q₁ q₂ => by
    have hle : slopeDistance c₁ c₂ ≤ 1 := by
      obtain ⟨Y₁, _, _, hY₁⟩ :=
        exists_simplyConnected_filling TB hc.rightTorus hTB hc₁.isCoprime q₁
      obtain ⟨Y₂, _, _, hY₂⟩ :=
        exists_simplyConnected_filling TB hc.rightTorus hTB hc₂.isCoprime q₂
      exact hfar c₁ c₂ hc₁.isCoprime hc₂.isCoprime Y₁ Y₂ hY₁ hY₂
    obtain ⟨w₁, hw₁⟩ := hc₁.exists_forall_hom
    obtain ⟨w₂, hw₂⟩ := hc₂.exists_forall_hom
    have hiso := slopeDistance_eq_of_forall_hom horA TA (hc.leftTorus (1, 1)) ![r₁, r₂] ![c₁, c₂]
      ![w₁, w₂] fun l φ hr hcc p q => by
        have hval : ∀ (r c : ℤ × ℤ) (w : ℤ) (hrc : Continuous (TA.curve 0 r.1 r.2))
            (hccc : Continuous (TA.curve 1 c.1 c.2))
            (p : Path (hc.leftTorus (1, 1)) (TA.curve 0 r.1 r.2 (Circle.exp 0)))
            (q : Path (hc.leftTorus (1, 1)) (TA.curve 1 c.1 c.2 (Circle.exp 0))),
            φ (ρ r) ^ w * φ (ι (slopeClass c)) = 1 →
            φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              ((p.trans ((Circle.loop 0 1).map hrc)).trans p.symm))) ^ w *
            φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
              ((q.trans ((Circle.loop 0 1).map hccc)).trans q.symm))) = 1 := by
          intro r c w hrc hccc p q h
          have e₁ := map_conj_loop_eq τ₀ r γ φ p
          have hq : TA.curve 1 c.1 c.2 (Circle.exp 0) =
              hc.leftTorus.comp (circlesCurve c.1 c.2) (Circle.exp 0) := hTA₁ _
          have e₂ := map_conj_loop_eq hc.leftTorus c (Path.refl (hc.leftTorus (1, 1))) φ
            (q.cast rfl hq.symm)
          have hl : (q.trans ((Circle.loop 0 1).map hccc)).trans q.symm =
              ((q.cast rfl hq.symm).trans ((Circle.loop 0 1).map
                (hc.leftTorus.comp (circlesCurve c.1 c.2)).continuous)).trans
                (q.cast rfl hq.symm).symm := by
            refine Path.ext (funext fun s => ?_)
            simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe,
              Function.comp_apply]
            split_ifs
            · rfl
            · exact hTA₁ _
            · rfl
          rw [hl, e₂, Path.refl_symm, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
          refine Eq.trans (congrArg (fun a => a ^ w * _) ?_) h
          exact e₁
        fin_cases l
        · exact hval r₁ c₁ w₁ hr hcc p q (hw₁ φ)
        · exact hval r₂ c₂ w₂ hr hcc p q (hw₂ φ)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hiso
    rcases Nat.eq_zero_or_pos (w₁ * w₂).natAbs with h0 | h0
    · rw [hiso, h0, zero_mul]
    · rw [hiso] at hle
      have := Nat.mul_le_mul h0 hΔ
      omega
  obtain ⟨t, ht, htE, hadm⟩ := exists_admissible_slope hc₁ hc₂ hd₁ hd₂ hQ E
  obtain ⟨M', _, _, _, _, _, _, _, TM', j, S', hor', hj₀, ⟨_, hjnull⟩, hjs, hφ, hg⟩ :=
    S.exists_replacement hor i TA hTA₀ (fun x => congrArg Subtype.val (hTA₁ x)) ht
  refine ⟨t, ht, htE, M', _, inferInstance, inferInstance, inferInstance, inferInstance, _,
    inferInstance, TM', S', hor', hφ, hg, fun r hr => ?_⟩
  -- the fillings of the new manifold
  have : LocallyPathConnectedSpace M' :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hr' : IsCoprime r.1 r.2 := by rcases hr with rfl | rfl <;> assumption
  obtain ⟨W, _, hW⟩ := TM'.exists_isDehnFilling_curve (ι := Unit) (f := fun _ => (0 : Fin 1))
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => r) (fun _ => hr')
  obtain ⟨J, _, hJnull, hJ⟩ := TM'.exists_fillingMap 0 hr' hW
  let a₀ := hc.leftTorus (1, 1)
  refine ⟨W, _, J (j a₀), hW, ?_⟩
  let Ψ := (FundamentalGroup.map J (j a₀)).comp (FundamentalGroup.map j a₀)
  have hΨ : ∀ a, Ψ a = FundamentalGroup.map (J.comp j) a₀ a := fun a =>
    (FundamentalGroup.map_comp_apply J j a₀ a).symm
  have hrt : Ψ (ι (slopeClass t)) = 1 := by
    refine (congrArg (FundamentalGroup.map J (j a₀)) ?_).trans (map_one _)
    have h := map_slopeClass_eq_one hc.leftTorus t j (by
      rwa [show hc.leftTorus.comp (circlesCurve t.1 t.2) = ⟨_, ‹Continuous (TA.curve 1 t.1 t.2)›⟩
        from ContinuousMap.ext fun u => (hTA₁ _).symm]) (Path.refl a₀)
    rwa [Path.refl_symm, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] at h
  have hrρ : Ψ (ρ r) = 1 := by
    rw [hΨ]
    refine map_slopeClass_eq_one τ₀ r (J.comp j) ?_ γ
    rwa [show (J.comp j).comp (τ₀.comp (circlesCurve r.1 r.2)) =
      J.comp ⟨TM'.curve 0 r.1 r.2, TM'.continuous_curve 0 r.1 r.2⟩ from
      ContinuousMap.ext fun u => congrArg J (hj₀ _)]
  have hcyc' := hadm _ Ψ hrt (by rcases hr with rfl | rfl; exacts [Or.inl hrρ, Or.inr hrρ])
  have hsurj : Surjective Ψ := (hJ _).1.comp (hjs a₀)
  exact isCyclic_of_surjective Ψ.range.subtype fun w => ⟨⟨w, hsurj w⟩, rfl⟩

end Manifold3.CyclicSurgery
