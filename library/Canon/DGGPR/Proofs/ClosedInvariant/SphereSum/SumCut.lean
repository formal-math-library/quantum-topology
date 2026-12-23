/-
Cuts along separating spheres.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumEquation
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFigureModel
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFlat
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFlatPicture
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumGlue
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumLift
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumPush
import Canon.DGGPR.Proofs.Spanning.Neck.RowColour

/-!
# The relation of cuts along a separating sphere

A connected cobordism cut along a separating sphere that a row with a projective colour crosses
has `D` times the sum, over dual families of the row, of the values of its cuts with the two
coupons.  The cuts are read in models over space: the pieces beside links outside and inside the
collar, the glued manifold beside both links, round the row in straight lanes.

## Main results

* `DGGPR.SphereSum.eq_sum_of_sumFigureCuts`
* `DGGPR.SphereSum.eq_sum_of_separatingCuts`
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Limits TensorCat Set Function Filter Metric
open Canon Canon.RibbonCategory Lyubashenko
open BordismB RibbonGraphB DGGPR.Spanning

noncomputable section

universe v

namespace DGGPR.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C))
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : IsDualCoend (𝟭 C) F i) {w : F ⊗ F ⟶ 𝟙_ C}
  {m : F ⊗ F ⟶ F}
  (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
  (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
  {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ)
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
  (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
  (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
    t ⟨P, hp.projective⟩ L = dp * dm)
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hZ : IsInvariantExtension θ hF Λ t D dm Z)

include hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ in
/-- **Cuts along a separating sphere in models.**  When the models show a connected cobordism cut
along a sphere crossed by the row into the graphs of two pieces for all pairs of coupons, its
value is `D` times the sum over dual families of the products of the values of the pieces. -/
theorem eq_sum_of_sumFigureCuts (row : List (C × Bool)) (h : ∃ a ∈ row, Projective a.1)
    (hrow : row ≠ []) {n : ℕ} (x : Module.Basis (Fin n) k (𝟙_ C ⟶ rowObj row))
    (y : Fin n → (rowObj row ⟶ 𝟙_ C))
    (hxy : ∀ a b, t ⟨rowObj row, isProjective_rowObj row h⟩ (y a ≫ x b) = if a = b then 1 else 0)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (P Q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) →
      DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hP : ∀ a, (P a).IsAdmissible) (hQ : ∀ a, (Q a).IsAdmissible)
    (hwt : ∀ a, (P a).weight + (Q a).weight = X.weight)
    (hXc : ConnectedSpace X.toBordismB.carrier)
    (M N₁ N₂ : BordismB.ClosedOrientedManifold 3) [ConnectedSpace N₁.carrier]
    [ConnectedSpace N₂.carrier]
    (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hf : X.toBordismB.orientation.Preserves M.orientation f)
    (g₁ : ∀ a, (P a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₁.carrier)
    (hg₁ : ∀ a, (P a).toBordismB.orientation.Preserves N₁.orientation (g₁ a))
    (g₂ : ∀ a, (Q a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N₂.carrier)
    (hg₂ : ∀ a, (Q a).toBordismB.orientation.Preserves N₂.orientation (g₂ a))
    (TX : InManifold C X.toBordismB.orientation)
    (T₁ : ∀ a, InManifold C (P a).toBordismB.orientation)
    (T₂ : ∀ a, InManifold C (Q a).toBordismB.orientation)
    (φ₁ : E3 → N₁.carrier) (φ₂ : E3 → N₂.carrier) (e₁ : N₁.carrier → M.carrier)
    (e₂ : N₂.carrier → M.carrier)
    (hTX : X.HasClosedGraph TX) (hT₁ : ∀ a, (P a).HasClosedGraph (T₁ a))
    (hT₂ : ∀ a, (Q a).HasClosedGraph (T₂ a))
    (hcut : ∀ a, IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ (TX.mapDiffeomorph f hf)
      ((T₁ a).mapDiffeomorph (g₁ a) (hg₁ a)) ((T₂ a).mapDiffeomorph (g₂ a) (hg₂ a))
      (capFigure row hrow a.1) (cupFigure row hrow a.2)) :
    Z X = ∑ j, D * (Z (P (y j, x j)) * Z (Q (y j, x j))) := by
  let _ := toOtherRibbonCategory θ hθ
  -- the base cut and the readings of the pieces
  have h₀ := hcut (0, 0)
  obtain ⟨L₁, L₂, τ₁, τ₂, ψ₁, ψ₂, σ₁, σ₂, hap, ψ, σ, R⟩ := h₀.exists_sumRead
  have : ConnectedSpace M.carrier := f.surjective.connectedSpace f.continuous
  obtain ⟨DX, hDX⟩ := (TX.mapDiffeomorph f hf).exists_graph_eq
  obtain ⟨RX⟩ := DX.diagram.exists_realisation
  obtain ⟨G₀, hd₀, hcar₀, hpic₀⟩ :=
    exists_reading_isPicturedAlong R.gluing DX RX hDX R.core_notMem R.pole_notMem
  -- the box
  obtain ⟨wp, hwp⟩ := exists_isPlaceProfile (List.length_pos_iff.2 hrow)
  obtain ⟨kp, hkp⟩ := exists_isDepthProfile
  obtain ⟨B, hB⟩ := exists_motion_sumBox hwp hkp
  have hout₁ : ∀ a s, L₁.curve a s ∉ closedBall (0 : E3) 4 := fun a s hm =>
    R.tube₁ a (s, 0) (by rw [R.gluing₁.tubes.core a s]; exact hm)
  have hin₂ : ∀ a s, L₂.curve a s ∈ ball (0 : E3) 1 := fun a s => by
    have := R.tube₂ a (s, 0)
    rwa [R.gluing₂.tubes.core a s] at this
  have hcol : ∀ v ∈ collarShell, v ∉ (L₁.join L₂ hap).toLink.image ∧
      (ψ ∘ toSphereThree : E3 → M.carrier) =ᶠ[𝓝 v] e₁ ∘ φ₁ := fun v hv => by
    refine ⟨?_, ?_⟩
    · intro hm
      obtain ⟨a, s, hs⟩ := mem_iUnion.1 hm
      induction a using Fin.addCases with
      | left a =>
        refine hout₁ a s (mem_closedBall_zero_iff.2 ?_)
        simpa [SpatialFramedLink.join, ← hs] using hv.2.le
      | right a =>
        refine (mem_ball_zero_iff.1 (hin₂ a s)).not_gt ?_
        simpa [SpatialFramedLink.join, ← hs] using hv.1
    · refine Filter.eventually_of_mem (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds hv) fun u hu => ?_
      show ψ (toSphereThree u) = e₁ (φ₁ u)
      rw [R.outside _ fun ⟨u', hu', e⟩ =>
          hu.1.not_ge (mem_closedBall_zero_iff.1 (toSphereThree_injective e ▸ hu')),
        (R.standard u (mem_closedBall_zero_iff.2 hu.2.le)).2]
  obtain ⟨G, hdG, hpicG, -, -, hiso₀, hiso, hlane, hcov, hstr, hcpn, hnr, hfr⟩ :=
    h₀.exists_flatReading hwp hkp B hB
      (fun _ hx _ hy e => R.gluing.injOn_comp_toSphereThree hx hy e)
      (fun _ hz => R.gluing.isLocalDiffeomorphAt_comp_toSphereThree hz) hcol G₀
      (HandleCalculus.image_toFramedLink (L₁.join L₂ hap) ▸ hd₀) hpic₀
  have hG := R.isFlatPicture hB hdG hpicG hlane hcov hstr hcpn hnr hfr
  -- the pushes
  obtain ⟨⟨D₁, hD₁, hrest₁, hpush₁⟩, D₂, hD₂, hrest₂, hpush₂⟩ :=
    exists_sumPush h₀.cut h₀.chart₁.1 h₀.chart₂.1
  exact eq_sum_of_flatReading hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ hX
    (fun j => hP (y j, x j)) (fun j => hQ (y j, x j)) (fun j => hwt (y j, x j)) hXc hTX
    (fun j => hT₁ (y j, x j)) (fun j => hT₂ (y j, x j)) h x y hxy hwp hkp hD₁ hD₂
    R.framings₁ R.gluing₁ R.framings₂ R.gluing₂ hout₁ hin₂ R.framings R.gluing hDX
    (HandleCalculus.image_toFramedLink (L₁.join L₂ hap) ▸ hd₀) hcar₀ B hdG hG hiso₀ hiso
    (fun f' => hG.exists_farHalf hwp hkp 0 f') (fun g' => hG.exists_nearHalf hwp hkp g' 0)
    (fun j H f' hH hf' => (hcut (y j, x j)).isPicturedAlong_farHalf hwp hkp hG hH hf'
      ((hcut (y j, x j)).strands_push₁ hrest₁ hpush₁ hD₁)
      ((hcut (y j, x j)).coupons_push₁ hwp hkp hrest₁ hpush₁ hD₁))
    (fun j K g' hK hg' => (hcut (y j, x j)).isPicturedAlong_nearHalf hwp hkp hG hK hg'
      ((hcut (y j, x j)).strands_push₂ hrest₂ hpush₂ hD₂)
      ((hcut (y j, x j)).coupons_push₂ hwp hkp hrest₂ hpush₂ hD₂))

include hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ in
/-- **Cuts along a separating sphere.**  A connected cobordism cut along a sphere with the balls in
two components of each cut, the figures the pairs of coupons to the row, has `D` times the sum
over dual families of the values of the cuts. -/
theorem eq_sum_of_separatingCuts (row : List (C × Bool)) (h : ∃ a ∈ row, Projective a.1)
    (hrow : row ≠ []) {n : ℕ} (x : Module.Basis (Fin n) k (𝟙_ C ⟶ rowObj row))
    (y : Fin n → (rowObj row ⟶ 𝟙_ C))
    (hxy : ∀ a b, t ⟨rowObj row, isProjective_rowObj row h⟩ (y a ≫ x b) = if a = b then 1 else 0)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (X' : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) →
      DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : X.IsAdmissible) (hX' : ∀ a, (X' a).IsAdmissible)
    (hXc : ConnectedSpace X.toBordismB.carrier) (ι : ℝ × ℝ × ℝ → X.toBordismB.carrier)
    (e : ∀ a, (X' a).toBordismB.carrier → X.toBordismB.carrier)
    (φ φ' : ∀ a, ℝ × ℝ × ℝ → (X' a).toBordismB.carrier)
    (hcut : ∀ a, X.IsSphereCut (X' a) (e a) (φ a) (φ' a) (capFigure row hrow a.1)
      (cupFigure row hrow a.2))
    (hι : ∀ a, ∀ z ∈ cutShell, e a (φ a z) = ι z)
    (hcomp : ∀ a, φ' a 0 ∉ connectedComponent (φ a 0)) :
    Z X = ∑ j, D * Z (X' (y j, x j)) := by
  obtain ⟨M, N₁, N₂, -, hN₁, hN₂, f, hf, P, Q, g₁, hg₁, g₂, hg₂, TX, T₁, T₂, φ₁, φ₂, e₁, e₂, hglue,
    hadm, hwt, -, hTX, hT₁, hT₂, hfig⟩ := exists_sumFigureModel hcut hι (0, 0) (hcomp _)
  rw [eq_sum_of_sumFigureCuts hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ row h hrow
    x y hxy X P Q hX (fun a => (hadm a (hX' a)).1) (fun a => (hadm a (hX' a)).2) hwt hXc M N₁ N₂
    f hf g₁ hg₁ g₂ hg₂ TX T₁ T₂ φ₁ φ₂ e₁ e₂ hTX hT₁ hT₂ hfig]
  exact Finset.sum_congr rfl fun j _ => congrArg (D * ·)
    (hZ.mul _ _ _ (hadm _ (hX' _)).1 (hadm _ (hX' _)).2 (hglue _)).symm

end DGGPR.SphereSum

end
