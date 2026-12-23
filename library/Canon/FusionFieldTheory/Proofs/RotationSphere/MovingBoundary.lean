/-
The loop of one turn along fillers whose boundary moves around a family of sides.
-/
import Canon.FusionFieldTheory.Proofs.RotationSphere.MovingFillers
import Canon.FusionFieldTheory.Proofs.RotationSphere.MovingTurn

/-!
# The loop of one turn along fillers with moving boundary

In a bisimplicial space let fillers over the rotations move to a constant one while their
boundaries go around a family whose two sides in the second direction stay put. If the moving
side lifts to arrows into an object with which composition detects the turn, the loop of one turn
bounds along the fillers. The parameters may move during the deformation: only the boundary, the
moving side and its lift have to be constant at the two ends.

## Main results

* `FusionFieldTheory.RotationSphere.isNullTurn_of_movingBoundary`: the criterion.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.Bridge HigherBord Matrix
  CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.RotationSphere

variable {W : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (W.obj a))
  {K : SSet.{0}} [SSet.KanComplex K]
  {h : K ⟶ (W _⦋1⦌) _⦋0⦌ ⊗ (W _⦋1⦌) _⦋0⦌} {v : K ⟶ (W _⦋0⦌) _⦋1⦌ ⊗ (W _⦋0⦌) _⦋1⦌}
  (hK : IsHomotopyPullback h v (edgeVertices W) (columnVertices W))
  (g : (W _⦋1⦌) _⦋1⦌ ⟶ K) [Fibration g] (hgh : g ≫ h = squareRows W)
  (hgv : g ≫ v = squareColumns W (op ⦋1⦌))
  (a : ((pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌)
  (c : ((pinned W _⦋0⦌) _⦋1⦌ ⊗ (pinned W _⦋0⦌) _⦋1⦌) _⦋0⦌)

include hrows hK hgh hgv in
/-- **Null turns from moving boundaries.** Let `H` move the fillers `e` over the boundary `β` to
the constant `x` through squares whose boundaries have constant sides `c` in the second direction
and pinned sides `a` and `τ` in the first. If `Φ` lifts `τ` to arrows into `d`, constant at the
two ends, and composition there detects the turn at the pinned square of a filler `z` in the class
of the unit, the loop of one turn bounds along `e`. -/
theorem isNullTurn_of_movingBoundary (H : (ContinuousMap.yonedaPresheaf extSimplexTop
    (rotationGroup 2)) ⊗ Δ[1] ⟶ hoPullback g (𝟙 K))
    (τ : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⊗ Δ[1] ⟶ (pinned W _⦋1⦌)
        _⦋0⦌)
    (hc : (H ≫ hoPullback.snd g (𝟙 K)) ≫ v =
      SSet.const ((((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋0⦌)).app (op ⦋1⦌)).app _ c))
    (hp : lift (SSet.const a) τ ≫ (((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌) ⊗ₘ
      ((pinnedι W).app (op ⦋1⦌)).app (op ⦋0⦌)) = (H ≫ hoPullback.snd g (𝟙 K)) ≫ h)
    (hcorner : lift (SSet.const a) τ ≫ edgeVertices (pinned W) =
      SSet.const ((columnVertices (pinned W)).app _ c))
    {d b : ((pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌} {Φ : (ContinuousMap.yonedaPresheaf extSimplexTop
        (rotationGroup 2)) ⊗ Δ[1] ⟶ arrowsInto (pinned W _⦋1⦌) d}
    (hΦ : Φ ≫ hoPullback.snd _ _ = τ) {r₀ : (arrowsInto (pinned W _⦋1⦌) d) _⦋0⦌}
    (hr₀ : (hoPullback.snd _ _ : arrowsInto (pinned W _⦋1⦌) d ⟶ _).app (op ⦋0⦌) r₀ = b)
    (hΦ₀ : SSet.ι₀ ≫ Φ = SSet.const r₀) (hΦ₁ : SSet.ι₁ ≫ Φ = SSet.const r₀) {β : K _⦋0⦌}
    {e : (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⟶ hoPullback g (SSet.const
        β : Δ[0] ⟶ K)}
    {x : (hoPullback g (SSet.const β : Δ[0] ⟶ K)) _⦋0⦌}
    (h₀ : SSet.ι₀ ≫ H = e ≫ hoPullback.map (𝟙 _) (SSet.const β) (𝟙 K) (by simp) rfl)
    (h₁ : SSet.ι₁ ≫ H = SSet.const x ≫ hoPullback.map (𝟙 _) (SSet.const β) (𝟙 K) (by simp) rfl)
    {z : (pullback g (SSet.const β : Δ[0] ⟶ K)) _⦋0⦌}
    (hz : SSet.π₀.mk ((hoPullback.lift (pullback.condition (f := g) (g := SSet.const β))).app _ z) =
      SSet.π₀.mk (e.app (op ⦋0⦌) (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop
          (rotationGroup 2))) _)))
    (hdet : ∀
      (k : ((pinned W _⦋1⦌) _⦋1⦌) _⦋0⦌) (hs : edgeSource (pinned W _⦋1⦌) k = a)
      (ht : edgeTarget (pinned W _⦋1⦌) k = b)
      (_ : (((pinnedι W).app (op ⦋1⦌)).app (op ⦋1⦌)).app _ k = (pullback.fst g _).app _ z)
      (_ : (squareColumns (pinned W) (op ⦋1⦌)).app _ k = c)
      (r : (mapSpace (pinned W _⦋1⦌) b d) _⦋0⦌),
      (sourceIncl (pinned W _⦋1⦌) d b).app (op ⦋0⦌) r = r₀ →
        CompositionDetectsTurn (HigherCat.mapSpace.point (pinned W _⦋1⦌) k hs ht) r) :
    IsNullTurn e := by
  have hY := isSegalSpace_pinned_row (Y := W) hrows (op ⦋1⦌)
  have : SSet.KanComplex ((W _⦋1⦌) _⦋1⦌) := (hrows _).kanComplex_obj _
  have := kanComplex_stdSimplex_zero.{0}
  have := kanComplex_hoPullback g (SSet.const β : (Δ[0] : SSet.{0}) ⟶ K)
  have := (kanComplex_mapSpace_and_compSpace (X := pinned W _⦋1⦌) hY.1 a b d).1
  let one : (Δ[0] : SSet.{0}) ⟶ (ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)) ⊗
      Δ[1] := SSet.const (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop (rotationGroup 2)))
          (op ⦋0⦌)) ≫ SSet.ι₁
  have hend : one ≫ H ≫ hoPullback.snd g (𝟙 K) = (SSet.const β : (Δ[0] : SSet.{0}) ⟶ K) := by
    rw [Category.assoc, ← Category.assoc SSet.ι₁, h₁, Category.assoc, hoPullback.map_snd,
      SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hτb : SSet.ι₀ ≫ τ = SSet.const b ∧ SSet.ι₁ ≫ τ = SSet.const b := by
    rw [← hΦ, ← Category.assoc, ← Category.assoc, hΦ₀, hΦ₁, SSet.const_comp, hr₀]
    exact ⟨rfl, rfl⟩
  have hab : one ≫ lift (SSet.const a) τ =
      (SSet.const ((a, b) : ((pinned W _⦋1⦌) _⦋0⦌ ⊗ (pinned W _⦋1⦌) _⦋0⦌) _⦋0⦌) :
        (Δ[0] : SSet.{0}) ⟶ _) := by
    rw [comp_lift, SSet.comp_const, Category.assoc, hτb.2, SSet.comp_const]
    ext : 1 <;> simp only [lift_fst, lift_snd] <;> rfl
  obtain ⟨L, φ, hL, hφ, hfill, hend'⟩ := exists_movingFillers hrows hK g hgh hgv a c H τ hc hp
    hcorner β b
    (eq_of_const_eq ((SSet.comp_const one _).symm.trans ((congrArg (one ≫ ·) hc.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hend).trans (SSet.const_comp _ _))))))
    (eq_of_const_eq ((SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) hab.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (one ≫ ·) hp).trans ((Category.assoc _ _
          _).symm.trans
        ((congrArg (· ≫ h) hend).trans (SSet.const_comp _ _))))))))
    (eq_of_const_eq ((SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) hab.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (one ≫ ·) hcorner).trans (SSet.comp_const _ _))))))
  obtain ⟨k, hs, ht, hk, hkc, hkz⟩ := hfill z
  have hkz' : SSet.π₀.mk ((e ≫ φ).app (op ⦋0⦌) (oneApp ((ContinuousMap.yonedaPresheaf extSimplexTop
      (rotationGroup 2))) _)) =
      SSet.π₀.mk (HigherCat.mapSpace.point (pinned W _⦋1⦌) k hs ht) := by
    rw [← hkz]
    exact (SSet.mapπ₀_mk φ _).symm.trans ((congrArg _ hz.symm).trans (SSet.mapπ₀_mk φ _))
  refine IsNullTurn.of_comp hφ (isNullTurn_of_movingTarget (φ := e ≫ φ) (x := φ.app _ x) hY
    (Category.id_comp _) hr₀ Φ hΦ₀ hΦ₁ L ?_ (hend' SSet.ι₀ e h₀ hτb.1) ?_ hkz'
    fun r hr ↦ hdet k hs ht hk hkc r hr)
  · rw [hL, hΦ]
  · rw [hend' SSet.ι₁ _ h₁ hτb.2, SSet.const_comp]

end FusionFieldTheory.RotationSphere
