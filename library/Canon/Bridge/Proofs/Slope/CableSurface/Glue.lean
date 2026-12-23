import Canon.Bridge.Proofs.Slope.CableSurface.Slide
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.GluedInjective
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SeamedSurface
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SeamUnion
import Canon.Other.Proofs.Lemmas.Manifold.Torus.LineFamily

/-!
# A line surface continued into the cable space

A line surface in the exterior of the companion whose trace is where the square of the level
function is `1`, with the speeds `κ` and `-κ` on the two levels, and that level set in the cable
space make up a two-sided properly embedded surface in the exterior of the cable.

## Main results

* `Canon.CableSurface.fromCompanion_mem_continued_iff`
* `Canon.CableSurface.isProperlyEmbeddedSurface_continued`
-/

noncomputable section

open Set Filter Topology
open scoped Real
open Canon.ConnectedSumSurface

namespace Canon.CableSurface

variable (p : ℤ) (q : ℕ) (k : ℤ) (m : ℕ)

/-- The level function on the outer torus. -/
def outerValue (z : Torus) : Circle := z.1 ^ (k - p * m) * z.2 ^ ((q : ℤ) * m)

/-- The levels `1` and `-1` of the level function. -/
abbrev levelPair : Set (space p q) := levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}

variable {p q k m}

theorem isClosed_levelPair : IsClosed (levelPair p q k m) :=
  isClosed_singleton.preimage (levelMap p q _ _).continuous

/-- On the outer torus the level function is its value there. -/
theorem levelMap_outerValue (hq : 1 ≤ q) {y : space p q} {z : Torus}
    (hy : y.1 = (z.1, (z.2 : ℂ))) : levelMap p q k m y = outerValue p q k m z := by
  rw [levelMap_outer p q hq _ _ y (by simp [hy, Circle.norm_coe]) z.2 (by rw [hy]), hy, outerValue]

/-- The trace of the level pair on the outer torus. -/
theorem mem_levelPair_iff_outer (hq : 1 ≤ q) {y : space p q} {z : Torus}
    (hy : y.1 = (z.1, (z.2 : ℂ))) : y ∈ levelPair p q k m ↔ outerValue p q k m z ^ 2 = 1 := by
  rw [mem_preimage, mem_singleton_iff, levelMap_two_mul, levelMap_outerValue hq hy]

variable {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)

include hf in
/-- The outer torus is in the boundary of the cable space. -/
theorem mem_manifoldBoundary_space {y : space p q} (hy : ‖y.1.2‖ = 1) :
    y ∈ manifoldBoundary 3 (space p q) := by
  rintro ⟨c, hc⟩
  let g : EuclideanSpace ℝ (Fin 3) → SphereThree := fun v => f (c.symm v).1
  have hg : ContinuousOn g c.target :=
    (hf.continuous.comp continuous_subtype_val).comp_continuousOn c.continuousOn_symm
  have hopen : IsOpen (g '' c.target) :=
    isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp) c.open_target hg fun v hv w hw h =>
      c.symm.injOn hv hw (Subtype.ext (hf.injective h))
  let r : ℝ → Circle × ℂ := fun ε => (y.1.1, ((1 + ε : ℝ) : ℂ) * y.1.2)
  have hr : Continuous r := by fun_prop
  have h0 : r 0 ∈ f ⁻¹' (g '' c.target) :=
    ⟨c y, c.map_source hc, by simp [g, r, c.left_inv hc]⟩
  have hnear : r ⁻¹' (f ⁻¹' (g '' c.target)) ∈ 𝓝 (0 : ℝ) :=
    hr.continuousAt.preimage_mem_nhds ((hopen.preimage hf.continuous).mem_nhds h0)
  obtain ⟨ε, hε, hε0 : 0 < ε⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hnear) (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
  obtain ⟨v, -, hv⟩ := hε
  have h := (c.symm v).2.1
  rw [hf.injective hv, norm_mul, hy, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)] at h
  linarith

variable {τ : SolidTorus → SphereThree} (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ)) (P : LineSurface (knotExterior τ))

variable (k m) in
/-- The surface and the levels `1` and `-1`, in the exterior of the cable. -/
def continued : Set (knotExterior (cableTube τ p q (one_le_two.trans hq))) :=
  fromCompanion (one_le_two.trans hq) '' P.carrier ∪
    fromSpace hf hfτ (one_le_two.trans hq) hpq '' levelPair p q k m

theorem isClosed_continued : IsClosed (continued k m hf hfτ hq hpq P) :=
  ((P.isCompact_carrier.image (isEmbedding_fromCompanion _).continuous).union
    (isClosed_levelPair.isCompact.image
      (isEmbedding_fromSpace hf hfτ _ hpq).continuous)).isClosed

variable (hτ : IsTube τ) (ht : ∀ z, P.torus z = hτ.isTubeFamily.boundaryTorus () z)
  (hline : ∀ z, P.torus z ∈ P.carrier ↔ outerValue p q k m z ^ 2 = 1)

include hτ ht hline in
/-- At the boundary torus of the companion the two parts agree. -/
theorem mem_carrier_iff_of_eq {x : knotExterior τ} {y : space p q}
    (h : fromCompanion (one_le_two.trans hq) x = fromSpace hf hfτ _ hpq y) :
    x ∈ P.carrier ↔ y ∈ levelPair p q k m := by
  obtain ⟨z, hy, hx⟩ := exists_torus_of_eq hτ hf hfτ _ hpq h
  rw [mem_levelPair_iff_outer (one_le_two.trans hq) hy, ← hline, ht, hx]

include hτ ht hline in
theorem fromCompanion_mem_continued_iff (x : knotExterior τ) :
    fromCompanion (one_le_two.trans hq) x ∈ continued k m hf hfτ hq hpq P ↔ x ∈ P.carrier := by
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨x', hx', e⟩ | ⟨y, hy, e⟩)
  · rwa [← (isEmbedding_fromCompanion _).injective e]
  · exact (mem_carrier_iff_of_eq hf hfτ hq hpq P hτ ht hline e.symm).2 hy

include hτ ht hline in
theorem fromSpace_mem_continued_iff (y : space p q) :
    fromSpace hf hfτ (one_le_two.trans hq) hpq y ∈ continued k m hf hfτ hq hpq P ↔
      y ∈ levelPair p q k m := by
  refine ⟨?_, fun h => Or.inr ⟨y, h, rfl⟩⟩
  rintro (⟨x, hx, e⟩ | ⟨y', hy', e⟩)
  · exact (mem_carrier_iff_of_eq hf hfτ hq hpq P hτ ht hline e).1 hx
  · rwa [← (isEmbedding_fromSpace hf hfτ _ hpq).injective e]

/-- The inclusion of a subset, onto the trace of its image in the range of an embedding. -/
def traceInRange {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {ι : A → B}
    (hι : IsEmbedding ι) {S : Set A} {F : Set B} (h : ∀ a, ι a ∈ F ↔ a ∈ S) :
    S ≃ₜ (Subtype.val ⁻¹' F : Set (range ι)) :=
  hι.toHomeomorph.subtype fun a => (h a).symm

include hτ in
/-- The part of the trace in both halves is the trace on the torus. -/
theorem continued_inter_eq :
    continued k m hf hfτ hq hpq P ∩
        (cableHalf hf hfτ hq hpq true ∩ cableHalf hf hfτ hq hpq false) =
      (fun z => fromCompanion (one_le_two.trans hq) (hτ.isTubeFamily.boundaryTorus () z)) ''
        {z | fromCompanion (one_le_two.trans hq) (hτ.isTubeFamily.boundaryTorus () z) ∈
          continued k m hf hfτ hq hpq P} := by
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨hw, ⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨z, -, rfl⟩ := exists_torus_of_eq hτ hf hfτ _ hpq hy.symm
    exact ⟨z, hw, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, ⟨_, rfl⟩, ⟨⟨(z.1, (z.2 : ℂ)), torus_mem_space hq z⟩,
      Subtype.ext (coe_boundaryTorus hτ hfτ z).symm⟩⟩

include hq in
/-- The trace is a family of circles. -/
theorem isTopologicalManifoldWithBoundary_outerValue (hm : 0 < m) :
    IsTopologicalManifoldWithBoundary 1 {z | outerValue p q k m z ^ 2 = 1} := by
  set g := Int.gcd (k - p * m) ((q : ℤ) * m)
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  obtain ⟨a, ha⟩ : (g : ℤ) ∣ k - p * m := Int.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : (g : ℤ) ∣ (q : ℤ) * m := Int.gcd_dvd_right _ _
  have hab : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h : Int.gcd ((g : ℤ) * a) ((g : ℤ) * b) = g := by rw [← ha, ← hb]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at h
    exact Nat.eq_of_mul_eq_mul_left hg (h.trans (mul_one g).symm)
  have he : {z | outerValue p q k m z ^ 2 = 1} =
      TorusLineFamily.level ((2 * g : ℕ) * a) ((2 * g : ℕ) * b) 1 := by
    ext z
    simp only [TorusLineFamily.level, outerValue, mem_ofPred_eq]
    rw [mul_pow, ← zpow_natCast (z.1 ^ _), ← zpow_natCast (z.2 ^ _), ← zpow_mul, ← zpow_mul,
      ha, hb]
    push_cast
    ring_nf
  rw [he]
  obtain ⟨e⟩ := TorusLineFamily.exists_homeomorph (g := 2 * g) (v := 1) hab
  obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv (g := 2 * g) (by omega) 1
  have : Finite {x : Circle // x ^ (2 * g) = 1} := Finite.of_equiv _ r
  have hC : IsTopologicalManifoldWithBoundary 1 Circle :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  exact hC.prod_discrete.of_homeomorph ((Homeomorph.prodComm _ _).trans e.symm)

variable {κ : ℝ} (hκ : 0 < κ) (hκ' : q * m * κ ≤ π / 2) (hk : k ≠ 0) (hm : 0 < m)
  (hspeed : ∀ z, P.torus z ∈ P.carrier →
    P.speed z = ((outerValue p q k m z : Circle) : ℂ).re * κ)
  (hreach : 1 ≤ P.reach) (hP : IsTopologicalManifoldWithBoundary 2 P.carrier)

include hf hq hpq hk hm hκ hκ' in
/-- A point of the level pair on the outer torus is on its boundary. -/
theorem mem_manifoldBoundary_levelPair {y : levelPair p q k m} (hy : ‖y.1.1.2‖ = 1) :
    y ∈ manifoldBoundary 2 (levelPair p q k m) := by
  have h2 : IsTwoSided (levelPair p q k m) :=
    ⟨verticalWidth p q k m κ, isOpenEmbedding_verticalWidth (one_le_two.trans hq) hk hm hκ hκ',
      verticalWidth_zero⟩
  exact (h2.isLocallyBicollared.mem_manifoldBoundary_iff
    (isTopologicalManifoldWithBoundary_level (one_le_two.trans hq) hpq
      (mul_ne_zero two_ne_zero hk) _ _) y).1 (mem_manifoldBoundary_space hf hy)

include hτ ht hline hκ hκ' hk hm hspeed hreach hP in
/-- The continued surface is properly embedded, two-sided and locally flat. -/
theorem isProperlyEmbeddedSurface_continued :
    IsProperlyEmbeddedSurface (continued k m hf hfτ hq hpq P) ∧
      IsTwoSided (continued k m hf hfτ hq hpq P) ∧
      ∀ x ∈ continued k m hf hfτ hq hpq P, ∃ e : OpenPartialHomeomorph
        (knotExterior (cableTube τ p q (one_le_two.trans hq))) (EuclideanHalfSpace 3),
        x ∈ e.source ∧ ∀ w ∈ e.source, w ∈ continued k m hf hfτ hq hpq P ↔ (e w).1 2 = 0 := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  set F := continued k m hf hfτ hq hpq P
  have hι₁ := isEmbedding_fromCompanion (τ := τ) (p := p) hq1
  have hι₂ := isEmbedding_fromSpace hf hfτ hq1 hpq
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hbd : manifoldBoundary 3 (knotExterior τ) = range P.torus :=
    (hτ.manifoldBoundary_knotExterior hX).trans (congrArg range (funext ht).symm)
  let e₁ : P.carrier ≃ₜ (Subtype.val ⁻¹' F : Set (cableHalf hf hfτ hq hpq true)) :=
    traceInRange hι₁ fun x => fromCompanion_mem_continued_iff hf hfτ hq hpq P hτ ht hline x
  let e₂ : levelPair p q k m ≃ₜ (Subtype.val ⁻¹' F : Set (cableHalf hf hfτ hq hpq false)) :=
    traceInRange hι₂ fun y => fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline y
  have hlev := isTopologicalManifoldWithBoundary_level (p := p) hq1 hpq
    (mul_ne_zero (two_ne_zero (α := ℤ)) hk) (2 * m : ℕ) 1
  let g₁ : cableHalf hf hfτ hq hpq true ≃ₜ knotExterior τ := hι₁.toHomeomorph.symm
  let g₂ : cableHalf hf hfτ hq hpq false ≃ₜ space p q := hι₂.toHomeomorph.symm
  let c₁ : (Subtype.val ⁻¹' F : Set (cableHalf hf hfτ hq hpq true)) × Ioo (-1 : ℝ) 1 →
      cableHalf hf hfτ hq hpq true := fun w => g₁.symm (P.width (e₁.symm w.1, w.2))
  let c₂ : (Subtype.val ⁻¹' F : Set (cableHalf hf hfτ hq hpq false)) × Ioo (-1 : ℝ) 1 →
      cableHalf hf hfτ hq hpq false := fun w => g₂.symm (verticalWidth p q k m κ (e₂.symm w.1, w.2))
  have he₁ : ∀ x, fromCompanion (p := p) hq1 (e₁.symm x).1 = x.1.1 := fun x =>
    congrArg (fun w => (w.1 : cableHalf hf hfτ hq hpq true).1) (e₁.apply_symm_apply x)
  have he₂ : ∀ x, fromSpace hf hfτ hq1 hpq (e₂.symm x).1 = x.1.1 := fun x =>
    congrArg (fun w => (w.1 : cableHalf hf hfτ hq hpq false).1) (e₂.apply_symm_apply x)
  have hc₁ : IsOpenEmbedding c₁ := g₁.symm.isOpenEmbedding.comp
    (P.isOpenEmbedding_width.comp (e₁.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
  have hc₂ : IsOpenEmbedding c₂ := g₂.symm.isOpenEmbedding.comp
    ((isOpenEmbedding_verticalWidth hq1 hk hm hκ hκ').comp
      (e₂.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
  have htor : ∀ (x : P.carrier) (y : levelPair p q k m),
      fromCompanion hq1 x.1 = fromSpace hf hfτ hq1 hpq y.1 → ∀ t,
      fromCompanion hq1 (P.width (x, t)) =
        fromSpace hf hfτ hq1 hpq (verticalWidth p q k m κ (y, t)) := fun x y h t => by
    obtain ⟨z, hyz, hxz⟩ := exists_torus_of_eq hτ hf hfτ hq1 hpq h
    obtain ⟨x, hx⟩ := x
    dsimp only at hxz h
    rw [← ht] at hxz
    subst hxz
    have h1 : ‖y.1.1.2‖ = 1 := by rw [hyz, Circle.norm_coe]
    rw [P.width_torus z _ t (lt_of_lt_of_le (abs_lt.2 t.2) hreach)]
    refine Subtype.ext ?_
    show (P.torus _ : SphereThree) = f (verticalWidth p q k m κ (y, t)).1
    rw [ht, coe_boundaryTorus hτ hfτ, verticalWidth_outer hk hm hq (y, t) h1,
      levelMap_outerValue hq1 hyz, hspeed z hx, hyz]
    simp only [Circle.coe_mul]
    rw [mul_comm]
  refine isProperlyEmbeddedSurface_seamUnion (isClosed_cableHalf hf hfτ hq hpq hτ true)
    (isClosed_cableHalf hf hfτ hq hpq hτ false) (cableHalf_union hf hfτ hq hpq)
    (isClosed_continued hf hfτ hq hpq P) (hP.of_homeomorph e₁) (hlev.of_homeomorph e₂)
    (fun w hw => ?_) (fun w hw => ?_) ?_ hc₁ (fun w => ?_) hc₂ (fun w => ?_)
    (fun w w' t h => ?_) (fun w t h => ?_) (fun w t h => ?_)
  · rw [← image_manifoldBoundary e₁]
    refine ⟨e₁.symm w, ?_, e₁.apply_symm_apply w⟩
    rw [LineSurface.mem_manifoldBoundary_iff hP hbd]
    obtain ⟨y, hy⟩ := hw
    obtain ⟨z, -, hz⟩ := exists_torus_of_eq hτ hf hfτ hq1 hpq ((he₁ w).trans hy.symm)
    exact ⟨z, (ht z).trans hz.symm⟩
  · rw [← image_manifoldBoundary e₂]
    refine ⟨e₂.symm w, ?_, e₂.apply_symm_apply w⟩
    refine mem_manifoldBoundary_levelPair hf hq hpq hκ hκ' hk hm ?_
    obtain ⟨x, hx⟩ := hw
    obtain ⟨z, hz, -⟩ := exists_torus_of_eq hτ hf hfτ hq1 hpq (hx.trans (he₂ w).symm)
    rw [hz, Circle.norm_coe]
  · rw [continued_inter_eq hf hfτ hq hpq P hτ]
    have hemb : IsEmbedding fun z =>
        fromCompanion (p := p) hq1 (hτ.isTubeFamily.boundaryTorus () z) :=
      hι₁.comp (show IsEmbedding fun z => hτ.isTubeFamily.boundaryTorus () z from
        (funext ht : ⇑P.torus = _) ▸ P.isEmbedding_torus)
    refine ((isTopologicalManifoldWithBoundary_outerValue (p := p) (k := k) hq hm).of_homeomorph
      (Homeomorph.setCongr ?_)).of_homeomorph (hemb.homeomorphImage _)
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, fromCompanion_mem_continued_iff hf hfτ hq hpq P hτ ht hline,
      ← ht, hline]
  · show g₁.symm (P.width (e₁.symm w, ⟨0, _⟩)) = w.1
    rw [P.width_zero]
    exact Subtype.ext (he₁ w)
  · show g₂.symm (verticalWidth p q k m κ (e₂.symm w, ⟨0, _⟩)) = w.1
    rw [verticalWidth_zero]
    exact Subtype.ext (he₂ w)
  · exact htor _ _ ((he₁ w).trans (h.trans (he₂ w').symm)) t
  · obtain ⟨y, hy⟩ := h
    obtain ⟨z, -, hz⟩ := exists_torus_of_eq hτ hf hfτ hq1 hpq hy.symm
    obtain ⟨z', hz'⟩ := LineSurface.mem_range_torus_of_width hP hbd (e₁.symm w) t
      ⟨z, (ht z).trans hz.symm⟩
    refine ⟨⟨(z'.1, (z'.2 : ℂ)), torus_mem_space hq z'⟩, ?_⟩
    rw [← he₁, ← hz', ht]
    exact Subtype.ext (coe_boundaryTorus hτ hfτ z').symm
  · obtain ⟨x, hx⟩ := h
    obtain ⟨z, hz, -⟩ := exists_torus_of_eq hτ hf hfτ hq1 hpq hx
    have h1 : ‖(e₂.symm w).1.1.2‖ = 1 := by
      rw [← norm_verticalWidth (κ := κ) (e₂.symm w, t), hz, Circle.norm_coe]
    let z' : Torus := ((e₂.symm w).1.1.1, ⟨_, mem_sphere_zero_iff_norm.2 h1⟩)
    refine ⟨hτ.isTubeFamily.boundaryTorus () z', ?_⟩
    rw [← he₂]
    exact Subtype.ext (coe_boundaryTorus hτ hfτ z')

end Canon.CableSurface

end
