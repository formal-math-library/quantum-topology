/-
Homeomorphisms of world sheets that keep the markings are homotopic to isomorphisms.
-/
import Canon.DefectTQFT.FRS.Symmetry
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Checks.Surface.Proofs.RelArcs
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# Homeomorphisms of world sheets made smooth

An orientation preserving homeomorphism of world sheets which carries arcs through the insertions
to such arcs, and keeps the data of the insertions and the labels of the boundary segments, is
homotopic to an isomorphism through homeomorphisms which do so too.

## Main results

* `DefectTQFT.FRS.WorldSheet.exists_iso_homotopic_arcs`.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- A diffeomorphism which preserves the orientation as a homeomorphism preserves it, at boundary
points too. -/
theorem Orientation.preserves_of_homeomorphPreserves [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [IsManifold I ∞ M'] {o : Orientation I M} {o' : Orientation I M'} {f : M ≃ₘ^∞⟮I, I⟯ M'}
    (h : o.HomeomorphPreserves o' f.toHomeomorph) : o.Preserves o' f := fun x => by
  refine preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (f.isLocalDiffeomorph x) (closure_mono (fun y hy => ?_) (I.dense_interior x))
  exact BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves h hy
    (f.mdifferentiable (by simp) y) (f.mfderivToContinuousLinearEquiv (by simp) y).injective

/-- A diffeomorphism that carries one curve to another carries the direction of the one to the
direction of the other. -/
theorem exists_mfderiv_eq_smul_of_curve (φ : M ≃ₘ^∞⟮I, I⟯ M') {a : ℝ → M} {b : ℝ → M'}
    (ha : ContMDiff 𝓘(ℝ, ℝ) I ∞ a) (h : ∀ᶠ s in 𝓝 0, φ (a s) = b s) {p : M} (hp : a 0 = p) {v w : E}
    (hv : ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) I a 0 (1 : ℝ) : E) = c • v)
    (hw : ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) I b 0 (1 : ℝ) : E) = c • w) :
    ∃ c > (0 : ℝ), (mfderiv I I φ p v : E) = c • w := by
  subst hp
  obtain ⟨c, hc, hv⟩ := hv
  obtain ⟨d, hd, hw⟩ := hw
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I b 0 : ℝ →L[ℝ] E) = mfderiv 𝓘(ℝ, ℝ) I (φ ∘ a) 0 :=
    (Filter.EventuallyEq.mfderiv_eq h).symm
  have h2 : (mfderiv 𝓘(ℝ, ℝ) I (φ ∘ a) 0 : ℝ →L[ℝ] E) 1 =
      (mfderiv I I φ (a 0) : E →L[ℝ] E) (mfderiv 𝓘(ℝ, ℝ) I a 0 (1 : ℝ)) :=
    mfderiv_comp_apply (0 : ℝ) (φ.mdifferentiable (by simp) _) (ha.mdifferentiable (by simp) _) _
  have h3 : (mfderiv I I φ (a 0) : E →L[ℝ] E) (c • v) = d • w := by
    rw [← hv, ← h2, ← h1]
    exact hw
  refine ⟨c⁻¹ * d, mul_pos (inv_pos.2 hc) hd, ?_⟩
  rw [mul_smul, ← h3]
  exact (inv_smul_smul₀ hc.ne' _).symm.trans
    (congrArg (c⁻¹ • ·) ((mfderiv I I φ (a 0) : E →L[ℝ] E).map_smul c v).symm)

end Manifold

namespace DefectTQFT.FRS.WorldSheet

open scoped unitInterval

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- Homeomorphisms that are homotopic through homeomorphisms preserve the orientation alike. -/
theorem homeomorphPreserves_of_homotopy {F : I → X.carrier ≃ₜ Y.carrier}
    (hF : Continuous fun p : I × X.carrier => F p.1 p.2)
    (h0 : X.orientation.HomeomorphPreserves Y.orientation (F 0)) (t : I) :
    X.orientation.HomeomorphPreserves Y.orientation (F t) := by
  have hint : ∀ {Z Z' : WorldSheet k A} (e : Z.carrier ≃ₜ Z'.carrier) (z : Z.carrier),
      (𝓡∂ 2).IsInteriorPoint z → (𝓡∂ 2).IsInteriorPoint (e z) := fun e z hz =>
    (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 2) (𝓡∂ 2) e.isOpenEmbedding z).2 hz
  have h1 := Surface.homeomorphPreserves_of_isotopy (o := Y.orientation)
    (F := fun t => (F 0).symm.trans (F t)) (hF.comp (continuous_fst.prodMk
      ((F 0).symm.continuous.comp continuous_snd))) (Homeomorph.ext (F 0).apply_symm_apply)
    (fun t => hint _) t
  convert h0.trans_of_isInteriorPoint h1 (hint _) using 1
  exact Homeomorph.ext fun x => congrArg (F t) ((F 0).symm_apply_apply x).symm

/-- A homotopy through homeomorphisms which keeps the images of the boundary insertions keeps the
labels of the segments. -/
theorem segmentLabel_eq_of_homotopy {F : I → X.carrier ≃ₜ Y.carrier}
    (hF : Continuous fun p : I × X.carrier => F p.1 p.2) {j : X.Bdry ≃ Y.Bdry}
    (hj : ∀ t b, F t (X.bdryPt b) = Y.bdryPt (j b))
    (h : ∀ x y, F 0 x.1 = y.1 → Y.segmentLabel y = X.segmentLabel x) (t : I) (x y)
    (hxy : F t x.1 = y.1) : Y.segmentLabel y = X.segmentLabel x := by
  have hmem : ∀ s, F s x.1 ∈ (𝓡∂ 2).boundary Y.carrier \ range Y.bdryPt := fun s => by
    refine ⟨(Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ 2) (𝓡∂ 2)
      (F s).isOpenEmbedding x.1).2 x.2.1, ?_⟩
    rintro ⟨b, hb⟩
    refine x.2.2 ⟨j.symm b, (F s).injective ?_⟩
    rw [hj, j.apply_symm_apply, hb]
  have hc : Continuous fun s => (⟨F s x.1, hmem s⟩ :
      ↥((𝓡∂ 2).boundary Y.carrier \ range Y.bdryPt)) :=
    (hF.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have h1 := (Y.isLocallyConstant_segmentLabel.comp_continuous hc).apply_eq_of_preconnectedSpace t 0
  exact (congrArg Y.segmentLabel (Subtype.ext hxy.symm)).trans (h1.trans (h x ⟨_, hmem 0⟩ rfl))

/-- **Homeomorphisms of world sheets are homotopic to isomorphisms.**  Let an orientation preserving
homeomorphism `h` map the insertions of `X` to those of `Y` with the same objects, modules and
fields, smooth arcs in their directions to such arcs, and boundary segments to boundary segments
with the same module.  Then `h` is homotopic to an isomorphism through homeomorphisms which keep a
piece of the arcs. -/
theorem exists_iso_homotopic_arcs {h : X.carrier ≃ₜ Y.carrier}
    (ho : X.orientation.HomeomorphPreserves Y.orientation h) {i : X.Bulk ≃ Y.Bulk}
    (hi : ∀ b, Y.bulkLeft (i b) = X.bulkLeft b ∧ Y.bulkRight (i b) = X.bulkRight b ∧
      Arrow.mk (Y.bulkField (i b)) = Arrow.mk (X.bulkField b)) {j : X.Bdry ≃ Y.Bdry}
    (hj : ∀ b, Y.bdryColour (j b) = X.bdryColour b ∧ Y.bdrySource (j b) = X.bdrySource b ∧
      Y.bdryTarget (j b) = X.bdryTarget b ∧ Arrow.mk (Y.bdryField (j b)) = Arrow.mk (X.bdryField b))
    (hseg : ∀ x y, h x.1 = y.1 → Y.segmentLabel y = X.segmentLabel x)
    {α : X.Bulk ⊕ X.Bdry → ℝ → X.carrier} (hα : ∀ b, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α b))
    (hα0 : ∀ b, α b 0 = Sum.elim X.bulkPt X.bdryPt b)
    (hαv : ∀ b, ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α b) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = c • Sum.elim (fun b => tangentCoord (X.bulkVec b))
        (fun b => tangentCoord (X.bdryVec b)) b)
    (hαb : ∀ b s, α (.inr b) s ∈ (𝓡∂ 2).boundary X.carrier)
    {β : Y.Bulk ⊕ Y.Bdry → ℝ → Y.carrier} (hβ : ∀ b, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (β b))
    (hβ0 : ∀ b, β b 0 = Sum.elim Y.bulkPt Y.bdryPt b)
    (hβv : ∀ b, ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (β b) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = c • Sum.elim (fun b => tangentCoord (Y.bulkVec b))
        (fun b => tangentCoord (Y.bdryVec b)) b)
    (hβb : ∀ b s, β (.inr b) s ∈ (𝓡∂ 2).boundary Y.carrier)
    (harc : ∀ b, ∀ᶠ s in 𝓝 0, h (α b s) = β (Sum.map i j b) s) :
    ∃ (f : Iso X Y) (F : I → X.carrier ≃ₜ Y.carrier), F 0 = h ∧
      F 1 = f.toDiffeomorph.toHomeomorph ∧ Continuous (fun p : I × X.carrier => F p.1 p.2) ∧
      f.bulkEquiv = i ∧ f.bdryEquiv = j ∧
      ∀ᶠ s in 𝓝 0, ∀ t b, F t (α b s) = β (Sum.map i j b) s := by
  have hne : ∀ {c : ℝ} {u w : EuclideanSpace ℝ (Fin 2)}, 0 < c → w ≠ 0 → u = c • w → u ≠ 0 := by
    rintro c _ w hc hw rfl
    exact smul_ne_zero hc.ne' hw
  obtain ⟨φ, F, hF, hF0, hF1, harcs⟩ :=
    Checks.BorderedSmoothing.exists_diffeomorph_isotopic_rel_arcs h (α := fun b => α (.inl b))
    (β := fun b => β (.inl (i b))) (δ := fun b => β (.inr (j b)))
    (fun _ => hα _) (fun _ => hβ _) (fun b => hα (.inr b)) (fun _ => hβ _)
    (fun b => by
      obtain ⟨c, hc, h⟩ := hαv (.inl b)
      exact hne hc (X.bulkVec_ne_zero b) h)
    (fun b => by
      obtain ⟨c, hc, h⟩ := hβv (.inl (i b))
      exact hne hc (Y.bulkVec_ne_zero _) h)
    (fun b => by
      obtain ⟨c, hc, h⟩ := hαv (.inr b)
      exact hne hc (X.bdryVec_ne_zero b) h)
    (fun b => by
      obtain ⟨c, hc, h⟩ := hβv (.inr (j b))
      exact hne hc (Y.bdryVec_ne_zero _) h)
    (fun b => by
      rw [hα0]
      exact X.bulkPt_interior b)
    (fun b b' hb => X.bulkPt_injective (by
      have h1 : α (.inl b) 0 = α (.inl b') 0 := hb
      rwa [hα0, hα0] at h1))
    (fun b s => hαb b s) (fun b s => hβb _ s) (fun b => harc (.inl b)) fun b => harc (.inr b)
  have harcs' : ∀ᶠ s in 𝓝 0, ∀ t b, F t (α b s) = β (Sum.map i j b) s :=
    harcs.mono fun s hs t b => by
      rcases b with b | b
      exacts [(hs t).1 b, (hs t).2 b]
  have hpt : ∀ t b, F t (Sum.elim X.bulkPt X.bdryPt b) =
      Sum.elim Y.bulkPt Y.bdryPt (Sum.map i j b) := fun t b => by
    rw [← hα0, ← hβ0]
    exact harcs'.self_of_nhds t b
  have hφ : ∀ b, ∀ᶠ s in 𝓝 0, φ (α b s) = β (Sum.map i j b) s := fun b =>
    harcs'.mono fun s hs => (hF1 _).symm.trans (hs 1 b)
  obtain rfl : F 0 = h := Homeomorph.ext hF0
  have hφF : F 1 = φ.toHomeomorph := Homeomorph.ext hF1
  have hor : X.orientation.Preserves Y.orientation φ :=
    Manifold.Orientation.preserves_of_homeomorphPreserves
      (hφF ▸ homeomorphPreserves_of_homotopy hF ho 1)
  let f : Iso X Y :=
    { toDiffeomorph := φ
      preserves := hor
      bulkEquiv := i
      map_bulkPt := fun b => (hF1 _).symm.trans (hpt 1 (.inl b))
      map_bulkVec := fun b => Manifold.exists_mfderiv_eq_smul_of_curve φ (hα (.inl b))
        (hφ (.inl b)) (hα0 (.inl b)) (hαv (.inl b)) (hβv (.inl (i b)))
      bulkLeft_eq := fun b => (hi b).1
      bulkRight_eq := fun b => (hi b).2.1
      bulkField_eq := fun b => (hi b).2.2
      bdryEquiv := j
      map_bdryPt := fun b => (hF1 _).symm.trans (hpt 1 (.inr b))
      map_bdryVec := fun b => Manifold.exists_mfderiv_eq_smul_of_curve φ (hα (.inr b))
        (hφ (.inr b)) (hα0 (.inr b)) (hαv (.inr b)) (hβv (.inr (j b)))
      bdryColour_eq := fun b => (hj b).1
      bdrySource_eq := fun b => (hj b).2.1
      bdryTarget_eq := fun b => (hj b).2.2.1
      bdryField_eq := fun b => (hj b).2.2.2
      segmentLabel_eq := fun x y hxy => segmentLabel_eq_of_homotopy hF (fun t b => hpt t (.inr b))
        hseg 1 x y ((hF1 _).trans hxy) }
  exact ⟨f, F, rfl, hφF, hF, rfl, rfl, harcs'⟩

end DefectTQFT.FRS.WorldSheet

end
