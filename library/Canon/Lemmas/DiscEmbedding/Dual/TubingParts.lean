/-
The points and counts of a disc which was tubed into a sphere.
-/
import Canon.Lemmas.DiscEmbedding.Dual.FreshPushoff

/-!
# The parts of a tubed disc

A disc tubed into a sphere consists of the old disc less a small disc, the sphere less a small
disc, and a neck which meets nothing.  Hence its points over a point of the manifold are points of
the old disc or of the sphere, and its counts are those of the two parts.

## Main definitions and results

* `DiscEmbedding.IsTubedDisc`: the three parts.
* `DiscEmbedding.IsTubedDisc.pairSum_eq`: the counts of the new disc with a surface.
-/

open Set Function Filter Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The three parts of the disc `f'` made from the disc `a` of the family `f` and the sphere `k`:
off `Cx` it is the old disc, on `inner` the sphere less `Ck`, and the rest meets nothing of the
family, of the spheres `g` or of the parts kept. -/
structure IsTubedDisc (f : ι → Plane → M) (g : ι → TwoSphere → M) (k : TwoSphere → M) (a : ι)
    (f' : Plane → M) (Cx inner : Set Plane) (Ck : Set TwoSphere) (j : Plane → TwoSphere) :
    Prop where
  /-- The changed part is closed. -/
  isClosed : IsClosed Cx
  /-- It is inside the disc. -/
  subset_ball : Cx ⊆ ball (0 : Plane) 1
  /-- Off it the disc is the old one. -/
  eq_old : ∀ z ∉ Cx, f' =ᶠ[𝓝 z] f a
  /-- The part of the sphere is open. -/
  isOpen : IsOpen inner
  /-- It is connected. -/
  isPreconnected : IsPreconnected inner
  /-- It is in the changed part. -/
  inner_subset : inner ⊆ Cx
  /-- There the disc is the sphere. -/
  eq_sphere : ∀ z ∈ inner, f' =ᶠ[𝓝 z] k ∘ j ∧ IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j z
  /-- It covers the sphere less the removed disc once. -/
  bijOn : BijOn j inner Ckᶜ
  /-- The neck is embedded. -/
  injOn : InjOn f' (Cx \ inner)
  /-- The neck misses the discs. -/
  neck_disc : ∀ z ∈ Cx \ inner, ∀ d, ∀ w ∈ closedBall (0 : Plane) 1,
    d ≠ a ∨ w ∉ Cx → f' z ≠ f d w
  /-- The neck misses the sphere. -/
  neck_sphere : ∀ z ∈ Cx \ inner, ∀ y ∉ Ck, f' z ≠ k y
  /-- The neck misses the spheres of the family. -/
  neck_spheres : ∀ z ∈ Cx \ inner, ∀ b y, f' z ≠ g b y

variable {f : ι → Plane → M} {g : ι → TwoSphere → M} {k : TwoSphere → M} {a : ι}
  {f' : Plane → M} {Cx inner : Set Plane} {Ck : Set TwoSphere} {j : Plane → TwoSphere}
  {o : Manifold.Orientation (𝓡∂ 4) M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] in
/-- On a part of the sphere the new disc is the sphere. -/
theorem IsTubedDisc.apply_inner (h : IsTubedDisc f g k a f' Cx inner Ck j) {z : Plane}
    (hz : z ∈ inner) : f' z = k (j z) ∧ j z ∉ Ck :=
  ⟨(h.eq_sphere z hz).1.eq_of_nhds, h.bijOn.mapsTo hz⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] in
/-- A point of the neck is the only point of the new disc over its image. -/
theorem IsTubedDisc.eq_of_neck (h : IsTubedDisc f g k a f' Cx inner Ck j) {z w : Plane}
    (hz : z ∈ Cx \ inner) (hw : w ∈ closedBall (0 : Plane) 1) (he : f' z = f' w) : z = w := by
  by_cases hwC : w ∈ Cx
  · by_cases hwi : w ∈ inner
    · exact absurd (he.trans (h.apply_inner hwi).1) (h.neck_sphere z hz _ (h.apply_inner hwi).2)
    · exact h.injOn hz ⟨hwC, hwi⟩ he
  · exact absurd (he.trans (h.eq_old w hwC).eq_of_nhds)
      (h.neck_disc z hz a w hw (Or.inr hwC))

open scoped Classical in
omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] in
/-- **No triple points appear**: if no point of `M` is the image of three points of the old discs
and the sphere, the same holds for the new discs. -/
theorem IsTubedDisc.encard_le (h : IsTubedDisc f g k a f' Cx inner Ck j)
    (hold : ∀ p, {z : ι × Plane | z.2 ∈ closedBall 0 1 ∧ f z.1 z.2 = p}.encard ≤ 2)
    (hk : ∀ p, (k ⁻¹' {p}).encard ≤ 2)
    (hdisc : ∀ y d, ∀ x ∈ closedBall (0 : Plane) 1, ∀ e, ∀ w ∈ closedBall (0 : Plane) 1,
      f d x = k y → f e w = k y → d = e ∧ x = w)
    (hdouble : ∀ y y', y ≠ y' → k y = k y' → ∀ d, ∀ x ∈ closedBall (0 : Plane) 1, f d x ≠ k y)
    (p : M) : {z : ι × Plane | z.2 ∈ closedBall 0 1 ∧ update f a f' z.1 z.2 = p}.encard ≤ 2 := by
  set S := {z : ι × Plane | z.2 ∈ closedBall 0 1 ∧ update f a f' z.1 z.2 = p} with hS
  have hcb : ∀ {z}, z ∈ Cx → z ∈ closedBall (0 : Plane) 1 := fun hz =>
    ball_subset_closedBall (h.subset_ball hz)
  by_cases hneck : ∃ z ∈ Cx \ inner, f' z = p
  · obtain ⟨z, hz, hzp⟩ := hneck
    refine (encard_le_encard (t := {(a, z)}) ?_).trans (by simp)
    rintro ⟨d, w⟩ ⟨hw, he⟩
    by_cases hd : d = a
    · subst hd
      simp only [update_self] at he
      exact congrArg (fun t => (d, t)) (h.eq_of_neck hz hw (hzp.trans he.symm)).symm
    · simp only [update_of_ne hd] at he
      exact absurd (hzp.trans he.symm) (h.neck_disc z hz d w hw (Or.inl hd))
  push Not at hneck
  set T₁ := {z : ι × Plane | z.2 ∈ closedBall 0 1 ∧ f z.1 z.2 = p}
  let E : ι × Plane → (ι × Plane) ⊕ TwoSphere := fun z =>
    if z.1 = a ∧ z.2 ∈ inner then Sum.inr (j z.2) else Sum.inl z
  have hmaps : MapsTo E S (Sum.inl '' T₁ ∪ Sum.inr '' (k ⁻¹' {p})) := by
    rintro ⟨d, w⟩ ⟨hw, he⟩
    by_cases hd : d = a
    · subst hd
      simp only [update_self] at he
      by_cases hwi : w ∈ inner
      · simp only [E, and_self, hwi, if_true]
        exact Or.inr ⟨j w, (h.apply_inner hwi).1.symm.trans he, rfl⟩
      · simp only [E, hwi, and_false, if_false]
        have hwC : w ∉ Cx := fun hC => hneck w ⟨hC, hwi⟩ he
        exact Or.inl ⟨(d, w), ⟨hw, (h.eq_old w hwC).eq_of_nhds.symm.trans he⟩, rfl⟩
    · simp only [update_of_ne hd] at he
      simp only [E, hd, false_and, if_false]
      exact Or.inl ⟨(d, w), ⟨hw, he⟩, rfl⟩
  have hinj : InjOn E S := by
    rintro ⟨d, w⟩ - ⟨d', w'⟩ - he
    simp only [E] at he
    split_ifs at he with h1 h2
    · obtain ⟨rfl, hw⟩ := h1
      obtain ⟨rfl, hw'⟩ := h2
      rw [h.bijOn.injOn hw hw' (Sum.inr_injective he)]
    · exact Sum.inl_injective he
  refine (encard_le_encard_of_injOn hmaps hinj).trans ((encard_union_le _ _).trans ?_)
  rw [Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]
  rcases T₁.eq_empty_or_nonempty with hT | ⟨u, hu⟩
  · rw [hT, encard_empty, zero_add]
    exact hk p
  rcases (k ⁻¹' {p}).eq_empty_or_nonempty with hK | ⟨y, hy⟩
  · rw [hK, encard_empty, add_zero]
    exact hold p
  have h1 : T₁ = {u} := eq_singleton_iff_unique_mem.2 ⟨hu, fun v hv => by
    obtain ⟨e1, e2⟩ := hdisc y v.1 v.2 hv.1 u.1 u.2 hu.1 (hv.2.trans (show p = k y from hy.symm))
      (hu.2.trans (show p = k y from hy.symm))
    exact Prod.ext e1 e2⟩
  have h2 : k ⁻¹' {p} = {y} := eq_singleton_iff_unique_mem.2 ⟨hy, fun y' hy' =>
    by_contra fun hne => hdouble y' y hne ((show k y' = p from hy').trans (show p = k y from
      hy.symm)) u.1 u.2 hu.1 (hu.2.trans (show p = k y' from hy'.symm))⟩
  rw [h1, h2, encard_singleton, encard_singleton]
  rfl

variable {B : Type*} [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) ∞ B]
  {oB : Manifold.Orientation (𝓡 2) B} {ψ : B → M}

/-- **One orientation of the part of the sphere**: there the signs of the new disc are those of
the sphere up to one common sign. -/
theorem IsTubedDisc.exists_sign (h : IsTubedDisc f g k a f' Cx inner Ck j)
    (hk : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ {B : Type} [TopologicalSpace B] [ChartedSpace Plane B]
      [IsManifold (𝓡 2) ∞ B] (oB : Manifold.Orientation (𝓡 2) B) (ψ : B → M), ∀ z ∈ inner, ∀ b,
      MDifferentiableAt (𝓡 2) (𝓡∂ 4) ψ b →
        intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ z b =
          ε * intersectionSign (sphereOrientation 2) oB o k ψ (j z) b := by
  rcases inner.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · exact ⟨1, Or.inl rfl, fun _ _ z hz => absurd (he ▸ hz) (notMem_empty z)⟩
  have key : ∀ (oS : Manifold.Orientation (𝓡 2) TwoSphere),
      (Manifold.Orientation.euclidean 2).PreservesAt oS j z₀ →
      ∀ {B : Type} [TopologicalSpace B] [ChartedSpace Plane B] [IsManifold (𝓡 2) ∞ B]
        (oB : Manifold.Orientation (𝓡 2) B) (ψ : B → M), ∀ z ∈ inner, ∀ b,
        MDifferentiableAt (𝓡 2) (𝓡∂ 4) ψ b →
          intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ z b =
            intersectionSign oS oB o k ψ (j z) b := by
    intro oS hS B _ _ _ oB ψ z hz b hψ
    rw [Manifold.intersectionSign_congr_of_eventuallyEq (h.eq_sphere z hz).1]
    exact intersectionSign_comp (g := ψ) (τ := id) o
      (hS.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) h.isPreconnected
        (fun w hw => (h.eq_sphere w hw).2) hz₀ hz)
      (oB.preservesAt_id b) ((h.eq_sphere z hz).2.contMDiffAt.mdifferentiableAt (by simp))
      mdifferentiableAt_id (hk.mdifferentiableAt (by simp)) hψ
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 2)
    (sphereOrientation 2)
    (((h.eq_sphere z₀ hz₀).2.mfderivToContinuousLinearEquiv (by simp)).bijective) with hp | hp
  · exact ⟨1, Or.inl rfl, fun oB ψ z hz b hψ => by rw [one_mul]; exact key _ hp oB ψ z hz b hψ⟩
  · exact ⟨-1, Or.inr rfl, fun oB ψ z hz b hψ => by
      rw [key _ hp oB ψ z hz b hψ, intersectionSign_neg_left]
      ring⟩

/-- The pairs with a sign of the new disc are finitely many, if those of its parts are. -/
theorem IsTubedDisc.finite_pairs (h : IsTubedDisc f g k a f' Cx inner Ck j) {ε : ℤ} {Y : Set B}
    (hsign : ∀ z ∈ inner, ∀ b ∈ Y,
      intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ z b =
        ε * intersectionSign (sphereOrientation 2) oB o k ψ (j z) b)
    (hneck : ∀ z ∈ Cx \ inner, ∀ b ∈ Y,
      intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ z b = 0)
    (hfin : {p : Plane × B | p ∈ (ball (0 : Plane) 1 \ Cx) ×ˢ Y ∧
      intersectionSign (Manifold.Orientation.euclidean 2) oB o (f a) ψ p.1 p.2 ≠ 0}.Finite)
    (hkfin : {p : TwoSphere × B | p ∈ Ckᶜ ×ˢ Y ∧
      intersectionSign (sphereOrientation 2) oB o k ψ p.1 p.2 ≠ 0}.Finite) :
    {p : Plane × B | p ∈ ball (0 : Plane) 1 ×ˢ Y ∧
      intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ p.1 p.2 ≠ 0}.Finite := by
  have hinn : {p : Plane × B | p ∈ inner ×ˢ Y ∧
      intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ p.1 p.2 ≠ 0}.Finite := by
    refine Finite.of_finite_image (f := fun p : Plane × B => (j p.1, p.2))
      (hkfin.subset ?_) fun p hp q hq he => Prod.ext
        (h.bijOn.injOn hp.1.1 hq.1.1 (congrArg Prod.fst he))
        (congrArg (fun z : TwoSphere × B => z.2) he)
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨h.bijOn.mapsTo hp.1.1, hp.1.2⟩,
      fun h0 => hp.2 (by rw [hsign _ hp.1.1 _ hp.1.2, h0, mul_zero])⟩
  refine (hfin.union hinn).subset fun p hp => ?_
  by_cases hC : p.1 ∈ Cx
  · exact Or.inr ⟨⟨by_contra fun hi => hp.2 (hneck _ ⟨hC, hi⟩ _ hp.1.2), hp.1.2⟩, hp.2⟩
  · refine Or.inl ⟨⟨⟨hp.1.1, hC⟩, hp.1.2⟩, ?_⟩
    rw [← Manifold.intersectionSign_congr_of_eventuallyEq (h.eq_old _ hC)]
    exact hp.2

/-- **The counts of the new disc**: those of the old disc less the disc plus those of the sphere
less its disc, if the neck has no signs with the other surface. -/
theorem IsTubedDisc.pairSum_eq (h : IsTubedDisc f g k a f' Cx inner Ck j) {ε : ℤ} {Y : Set B}
    (hsign : ∀ z ∈ inner, ∀ b ∈ Y,
      intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ z b =
        ε * intersectionSign (sphereOrientation 2) oB o k ψ (j z) b)
    (hneck : ∀ z ∈ Cx \ inner, ∀ b ∈ Y,
      intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ z b = 0)
    (hfin : {p : Plane × B | p ∈ (ball (0 : Plane) 1 \ Cx) ×ˢ Y ∧
      intersectionSign (Manifold.Orientation.euclidean 2) oB o (f a) ψ p.1 p.2 ≠ 0}.Finite)
    (hkfin : {p : TwoSphere × B | p ∈ Ckᶜ ×ˢ Y ∧
      intersectionSign (sphereOrientation 2) oB o k ψ p.1 p.2 ≠ 0}.Finite) :
    pairSum (Manifold.Orientation.euclidean 2) oB o f' ψ (ball 0 1) Y =
      pairSum (Manifold.Orientation.euclidean 2) oB o (f a) ψ (ball 0 1 \ Cx) Y +
        ε * pairSum (sphereOrientation 2) oB o k ψ Ckᶜ Y := by
  have hall := h.finite_pairs hsign hneck hfin hkfin
  have hmem : ∀ z, ∀ b ∈ Y,
      intersectionSign (Manifold.Orientation.euclidean 2) oB o f' ψ z b ≠ 0 →
        (z ∈ ball (0 : Plane) 1 ↔ z ∈ ball (0 : Plane) 1 \ Cx ∪ inner) := fun z b hb hs => by
    refine ⟨fun hz => ?_,
      fun hz => hz.elim (fun h' => h'.1) fun h' => h.subset_ball (h.inner_subset h')⟩
    by_cases hC : z ∈ Cx
    · exact Or.inr (by_contra fun hi => hs (hneck z ⟨hC, hi⟩ b hb))
    · exact Or.inl ⟨hz, hC⟩
  rw [pairSum_congr (X' := ball (0 : Plane) 1 \ Cx ∪ inner) hmem,
    pairSum_union (disjoint_left.2 fun z hz hzi => hz.2 (h.inner_subset hzi))
      (hall.subset fun p hp => ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩)
      (hall.subset fun p hp => ⟨⟨h.subset_ball (h.inner_subset hp.1.1), hp.1.2⟩, hp.2⟩),
    pairSum_rename (f₁ := f') (f := f a) 1 (bijOn_id (ball (0 : Plane) 1 \ Cx)) fun z hz b _ => by
      rw [one_mul, id, Manifold.intersectionSign_congr_of_eventuallyEq (h.eq_old z hz.2)],
    pairSum_rename ε h.bijOn hsign, one_mul]

end DiscEmbedding
