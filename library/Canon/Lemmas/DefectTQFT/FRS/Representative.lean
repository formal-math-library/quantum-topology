/-
Every mapping class of world sheets has a representative whose lift has a mapping cylinder.
-/
import Canon.Lemmas.DefectTQFT.FRS.Transport.Marks
import Canon.Lemmas.DefectTQFT.Manifold.PointShear

/-!
# Representatives whose lifts carry rays

A lift carries the rays at the boundary insertions.  Above a bulk insertion it does so after a
shear along the germ, which is the end of an isotopy through isomorphisms.  Hence every mapping
class has a representative whose lift has a mapping cylinder.

## Main definitions

* `DefectTQFT.FRS.Double.postcompose f ψ`: an isomorphism followed by a diffeomorphism which fixes
  the decoration.

## Main results

* `DefectTQFT.FRS.Double.exists_representative`: the representative.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

/-- A vector of the plane in the frame of `v` and `w`. -/
theorem area_smul_add_area_smul {v w : EuclideanSpace ℝ (Fin 2)} (h : area v w ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (area u w / area v w) • v + (area v u / area v w) • w = u := by
  have key : ∀ i, area u w * v i + area v u * w i = area v w * u i := by
    intro i
    fin_cases i <;> simp [area] <;> ring
  refine PiLp.ext fun i => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, key, mul_div_cancel_left₀ _ h]

/-- A map which is the identity near a point has the identity as differential there. -/
theorem mfderiv_of_eventuallyEq_id {φ : Y.carrier → Y.carrier} {y : Y.carrier}
    (h : φ =ᶠ[𝓝 y] id) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ y v : EuclideanSpace ℝ (Fin 2)) = v :=
  (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
    (h.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2))).trans
    (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) mfderiv_id)

variable (f : WorldSheet.Iso X Y) (ψ : Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier)
  (hψ : Y.orientation.Preserves Y.orientation ψ) (hpt : ∀ b, ψ (Y.bulkPt b) = Y.bulkPt b)
  (hvec : ∀ b, tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (Y.bulkPt b) (Y.bulkVec b)) =
    tangentCoord (Y.bulkVec b))
  (hbdry : ∀ y ∈ (𝓡∂ 2).boundary Y.carrier, ψ =ᶠ[𝓝 y] id)

/-- An isomorphism followed by a diffeomorphism which fixes the decoration. -/
def postcompose : WorldSheet.Iso X Y where
  toDiffeomorph := f.toDiffeomorph.trans ψ
  preserves := f.preserves.diffeomorph_trans hψ
  bulkEquiv := f.bulkEquiv
  map_bulkPt b := (congrArg ψ (f.map_bulkPt b)).trans (hpt _)
  map_bulkVec b := by
    obtain ⟨c, hc, h⟩ := f.map_bulkVec b
    refine ⟨c, hc, ?_⟩
    have key : ∀ (y : Y.carrier) (v : EuclideanSpace ℝ (Fin 2)), y = Y.bulkPt (f.bulkEquiv b) →
        v = c • tangentCoord (Y.bulkVec (f.bulkEquiv b)) →
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y v : EuclideanSpace ℝ (Fin 2)) =
          c • tangentCoord (Y.bulkVec (f.bulkEquiv b)) := by
      rintro y v rfl rfl
      exact ((mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ _).map_smul c _).trans (congrArg (c • ·) (hvec _))
    exact (mfderiv_comp_apply _ (ψ.mdifferentiable (by simp) _)
      (f.toDiffeomorph.mdifferentiable (by simp) _) _).trans (key _ _ (f.map_bulkPt b) h)
  bulkLeft_eq := f.bulkLeft_eq
  bulkRight_eq := f.bulkRight_eq
  bulkField_eq := f.bulkField_eq
  bdryEquiv := f.bdryEquiv
  map_bdryPt b := (congrArg ψ (f.map_bdryPt b)).trans
    (hbdry _ (Y.bdryPt_boundary _)).self_of_nhds
  map_bdryVec b := by
    obtain ⟨c, hc, h⟩ := f.map_bdryVec b
    refine ⟨c, hc, ?_⟩
    refine Eq.trans ?_ h
    refine (mfderiv_comp_apply _ (ψ.mdifferentiable (by simp) _)
      (f.toDiffeomorph.mdifferentiable (by simp) _) _).trans ?_
    exact mfderiv_of_eventuallyEq_id (hbdry _ (by rw [f.map_bdryPt]; exact Y.bdryPt_boundary _)) _
  bdryColour_eq := f.bdryColour_eq
  bdrySource_eq := f.bdrySource_eq
  bdryTarget_eq := f.bdryTarget_eq
  bdryField_eq := f.bdryField_eq
  segmentLabel_eq x y h := f.segmentLabel_eq x y <| by
    refine Eq.trans ?_ h
    exact ((hbdry _ ((mem_boundary_iff f _).2 x.2.1)).self_of_nhds).symm

/-- Followed by the identity an isomorphism stays. -/
theorem postcompose_eq_self (h : ψ = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞) :
    postcompose f ψ hψ hpt hvec hbdry = f := by
  subst h
  cases f
  rfl

variable {f} (D : Double X) (D' : Double Y)

/-- **Every mapping class has a representative whose lift carries the rays.** -/
theorem exists_representative (f : WorldSheet.Iso X Y) :
    ∃ (F : ℝ → WorldSheet.Iso X Y)
      (g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier),
      F 0 = f ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × X.carrier => (F p.1).toDiffeomorph p.2) ∧
      D.IsLift D' (F 1) g ∧
      MappingCylinder.SameRays (MarkedPoint.map g '' D.surface.marks) D'.surface.marks := by
  classical
  choose m hm hmpt hmpos hmcol hmpair using fun b => D.marks_bulk b true
  choose q hq hqpt hqpos hqcol hqpair using fun b => D'.marks_bulk (f.bulkEquiv b) true
  simp only [if_true] at hmpt hmpair hqpt hqpair
  let u : X.Bulk → EuclideanSpace ℝ (Fin 2) := fun b =>
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) (m b).pt (m b).vec
  let v : X.Bulk → EuclideanSpace ℝ (Fin 2) := fun b =>
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (q b).pt (q b).vec
  have step : ∀ s : Finset X.Bulk, ∃ F : ℝ → WorldSheet.Iso X Y, F 0 = f ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun p : ℝ × X.carrier => (F p.1).toDiffeomorph p.2) ∧
      (∀ t, (F t).bulkEquiv = f.bulkEquiv) ∧ ∀ b ∈ s, ∃ c > (0 : ℝ),
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F 1).toDiffeomorph (X.bulkPt b) (u b) :
          EuclideanSpace ℝ (Fin 2)) = c • v b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => f, rfl, f.toDiffeomorph.contMDiff.comp contMDiff_snd, fun _ => rfl,
        fun b hb => absurd hb (Finset.notMem_empty b)⟩
    | insert a s ha ih =>
      obtain ⟨F, hF0, hFs, hFb, hF⟩ := ih
      set y := Y.bulkPt (f.bulkEquiv a) with hy
      set germ : EuclideanSpace ℝ (Fin 2) := tangentCoord (Y.bulkVec (f.bulkEquiv a)) with hgerm
      have hFy : ∀ t b, (F t).toDiffeomorph (X.bulkPt b) = Y.bulkPt (f.bulkEquiv b) := fun t b => by
        rw [(F t).map_bulkPt, hFb]
      set u₀ : EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (F 1).toDiffeomorph (X.bulkPt a) (u a) with hu₀
      -- both pairs are positive
      obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair Y.orientation y
      have h1 : 0 < σ * area (v a) germ := (hσ _ _).1 (hqpair a)
      have h2 : 0 < σ * area u₀ germ := by
        obtain ⟨c, hc, hbv⟩ := (F 1).map_bulkVec a
        rw [hFb] at hbv
        have h := (isPositivePair_map_iff (F 1).preserves).2 (hmpair a)
        have key : ∀ (z : Y.carrier) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)), z = y →
            IsPositivePair Y.orientation z x₁ x₂ → 0 < σ * area x₁ x₂ := by
          rintro z x₁ x₂ rfl hz
          exact (hσ _ _).1 hz
        have h' : 0 < σ * area u₀ (c • germ) := by
          have e := key _ _ _ (hFy 1 a) h
          rwa [show (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F 1).toDiffeomorph (X.bulkPt a) (X.bulkVec a) :
            EuclideanSpace ℝ (Fin 2)) = c • germ from hbv] at e
        have e : area u₀ (c • germ) = c * area u₀ germ := by
          simp [area]
          ring
        rw [e, mul_left_comm] at h'
        exact pos_of_mul_pos_right h' hc.le
      have hvw : area (v a) germ ≠ 0 := fun h => by simp [h] at h1
      set α := area u₀ germ / area (v a) germ with hα
      have hαpos : 0 < α := by
        rw [hα, ← mul_div_mul_left (area u₀ germ) _ (show σ ≠ 0 from fun h => by simp [h] at h1)]
        exact div_pos h2 h1
      set β := area (v a) u₀ / area (v a) germ with hβ
      let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (area (v a) germ)⁻¹ •
        (germ 1 • EuclideanSpace.proj 0 - germ 0 • EuclideanSpace.proj 1)
      have hℓ : ∀ x, ℓ x = area x germ / area (v a) germ := fun x => by
        simp [ℓ, area]
        ring
      -- the isotopy
      have hcl : IsClosed (range Y.bulkPt \ {y}) := ((finite_range Y.bulkPt).sdiff).isClosed
      obtain ⟨ψ, τ, hψs, hψ0, hτ1, hψo, hψid, hψfix, hψd⟩ := Manifold.exists_shear_isotopy
        (p := y) Y.orientation (Y.bulkPt_interior _)
        (U := {z | 0 < D'.height z} ∩ (range Y.bulkPt \ {y})ᶜ)
        ((isOpen_lt continuous_const D'.isBoundaryDefining.contMDiff.continuous).inter
          hcl.isOpen_compl)
        ⟨D'.height_bulkPt_pos _, fun h => h.2 rfl⟩ ℓ (w := germ)
        (by rw [hℓ, area_self, zero_div]) (-(β / α))
      have hid : ∀ t b, Y.bulkPt b ≠ y → ψ t =ᶠ[𝓝 (Y.bulkPt b)] id := fun t b hb =>
        hψid t _ fun h => h.2 ⟨mem_range_self b, hb⟩
      have hbd : ∀ t, ∀ z ∈ (𝓡∂ 2).boundary Y.carrier, ψ t =ᶠ[𝓝 z] id := fun t z hz =>
        hψid t z fun h => h.1.ne' ((D'.isBoundaryDefining.eq_zero_iff z).2 hz)
      have hfixb : ∀ t b, ψ t (Y.bulkPt b) = Y.bulkPt b := fun t b => by
        by_cases hb : Y.bulkPt b = y
        · rw [hb, hψfix]
        · exact (hid t b hb).self_of_nhds
      have hvecb : ∀ t b, tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt b) (Y.bulkVec b)) =
          tangentCoord (Y.bulkVec b) := fun t b => by
        by_cases hb : Y.bulkPt b = y
        · obtain rfl : b = f.bulkEquiv a := Y.bulkPt_injective hb
          refine (hψd t germ).trans ?_
          rw [hℓ, area_self, zero_div, mul_zero, zero_smul, add_zero]
        · exact mfderiv_of_eventuallyEq_id (hid t b hb) _
      refine ⟨fun t => postcompose (F t) (ψ t) (hψo t) (hfixb t) (hvecb t) (hbd t),
        (postcompose_eq_self (F 0) (ψ 0) _ _ _ _ hψ0).trans hF0,
        hψs.comp (contMDiff_fst.prodMk hFs), hFb, fun b hb => ?_⟩
      have hchain : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (postcompose (F 1) (ψ 1) (hψo 1) (hfixb 1) (hvecb 1)
          (hbd 1)).toDiffeomorph (X.bulkPt b) (u b) : EuclideanSpace ℝ (Fin 2)) =
          mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ 1) (Y.bulkPt (f.bulkEquiv b))
            (show EuclideanSpace ℝ (Fin 2) from
              mfderiv (𝓡∂ 2) (𝓡∂ 2) (F 1).toDiffeomorph (X.bulkPt b) (u b)) := by
        have key : ∀ (z : Y.carrier) (x : EuclideanSpace ℝ (Fin 2)),
            z = Y.bulkPt (f.bulkEquiv b) →
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ 1) z x : EuclideanSpace ℝ (Fin 2)) =
              mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ 1) (Y.bulkPt (f.bulkEquiv b)) x := by
          rintro z x rfl
          rfl
        exact (mfderiv_comp_apply _ ((ψ 1).mdifferentiable (by simp) _)
          ((F 1).toDiffeomorph.mdifferentiable (by simp) _) _).trans (key _ _ (hFy 1 b))
      rcases Finset.mem_insert.1 hb with rfl | hb'
      · refine ⟨α, hαpos, hchain.trans ((hψd 1 u₀).trans ?_)⟩
        rw [hτ1, hℓ, _root_.one_mul, ← hα, neg_mul, div_mul_cancel₀ _ hαpos.ne']
        nth_rw 1 [← area_smul_add_area_smul hvw u₀]
        rw [← hα, ← hβ, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      · obtain ⟨c, hc, e⟩ := hF b hb'
        refine ⟨c, hc, hchain.trans ?_⟩
        exact (mfderiv_of_eventuallyEq_id (hid 1 _ fun h =>
          ha (f.bulkEquiv.injective (Y.bulkPt_injective h) ▸ hb')) _).trans e
  obtain ⟨F, hF0, hFs, hFb, hF⟩ := step Finset.univ
  obtain ⟨g, hg, -⟩ := existsUnique_isLift D D' (F 1)
  refine ⟨F, g, hF0, hFs, hg, sameRays_of_upper hg fun b m' hm' q' hq' hb hpos hgq => ?_⟩
  obtain ⟨r, hr, hsqrt, happ, -⟩ := hg.exists_incl_apply
  have hm2 : (D.incl m'.pt).2 = Real.sqrt (D.height (X.bulkPt b)) := by
    rw [← hb]
    rcases D.snd_eq_or m'.pt with h | h
    · exact h
    · exact absurd (h ▸ hpos) (not_lt.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))
  obtain rfl : m' = m b := D.mark_ext hm' (hm b) (by
    rw [hmpt]
    exact Prod.ext hb (hm2.trans (_root_.one_mul _).symm))
  obtain rfl : q' = q b := D'.mark_ext hq' (hq b) (by
    rw [hgq, happ, hqpt, hmpt]
    refine Prod.ext (((F 1).map_bulkPt b).trans (by rw [hFb])) ?_
    show r (X.bulkPt b) * (1 * _) = 1 * _
    rw [_root_.one_mul, _root_.one_mul, ← hsqrt, (F 1).map_bulkPt, hFb])
  obtain ⟨c, hc, e⟩ := hF b (Finset.mem_univ b)
  refine ⟨c, hc, Eq.trans ?_ e⟩
  have key : ∀ (x : X.carrier) (z : EuclideanSpace ℝ (Fin 2)), x = X.bulkPt b →
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F 1).toDiffeomorph x z : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (F 1).toDiffeomorph (X.bulkPt b) z := by
    rintro x z rfl
    rfl
  exact key _ _ hb

end DefectTQFT.FRS.Double

end
