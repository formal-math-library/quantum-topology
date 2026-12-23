/-
The determinants of the affine pieces of a piecewise linear homeomorphism.
-/
import Canon.Lemmas.ComparisonTheorems.OrientedPL.Subdivision
import Canon.Lemmas.SimplicialComplex.PLInverse
import Canon.FurtherNotions.OrientedPL

/-!
# Orientations and the determinants of the affine pieces

A piecewise linear homeomorphism of three-dimensional complexes preserves the orientations when its
affine pieces have positive determinants in barycentric coordinates.  The same is said by the
determinants of the vertices of the pieces and of their images.

## Main results

* `ComparisonTheorems.OrientedPL.isPLHomeomorphism_iff`: a bijection that is affine on the simplices of a
  finite subdivision has a piecewise linear inverse.
* `ComparisonTheorems.OrientedPL.preservesOrientation_iff`: the two ways to say that the orientations are
  preserved agree.
* `ComparisonTheorems.OrientedPL.preservesOrientation_iff_forall`: the choice of the fine subdivision does
  not matter.
-/

open Set Geometry.SimplicialComplex FurtherNotions.OrientedPL

namespace ComparisonTheorems.OrientedPL

variable {V W : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- A point of the realisation lies in the tetrahedron of `v` exactly when its coordinates vanish
outside the vertices `v i`. -/
theorem mem_tetrahedron_iff {v : Fin 4 → V} {x : V →₀ ℝ} (hx : x ∈ K.realization.space) :
    x ∈ tetrahedron v ↔ ∀ y ∉ range v, x y = 0 := by
  have hv : tetrahedron v = convexHull ℝ
      (((Finset.univ.image v).image fun i => Finsupp.single i (1 : ℝ) : Finset _) :
        Set (V →₀ ℝ)) := by
    rw [tetrahedron, Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ,
      ← range_comp]
    rfl
  obtain ⟨-, -, h0, -, -⟩ := (mem_space_onFinsupp K x).1 hx
  rw [hv, mem_convexHull_image_single]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_range]
  refine ⟨fun h => h.2.2, fun h => ⟨h0, ?_, h⟩⟩
  rw [← total_eq_sum (fun y hy => h y (by simpa using hy)), total_eq_one hx]

omit [DecidableEq V] in
/-- A coordinate that vanishes on a set vanishes on its convex hull. -/
theorem apply_eq_zero_of_mem_convexHull {s : Set (V →₀ ℝ)} {x : V} (h : ∀ y ∈ s, y x = 0)
    {y : V →₀ ℝ} (hy : y ∈ convexHull ℝ s) : y x = 0 :=
  convexHull_min (t := {y : V →₀ ℝ | y x = 0}) h
    ((convex_singleton (0 : ℝ)).linear_preimage (Finsupp.lapply x)) hy

/-- The coordinates of the images of four points of a tetrahedron under an affine map. -/
theorem of_affineMap_apply {v : Fin 4 → V} (hv : Function.Injective v) {w : Fin 4 → W}
    {q : Fin 4 → V →₀ ℝ} (hq : ∀ i, q i ∈ K.realization.space)
    (hqv : ∀ i, ∀ x ∉ range v, q i x = 0) (a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ)) :
    (Matrix.of fun i j => a (q i) (w j)) = (Matrix.of fun i k => q i (v k)) *
      Matrix.of fun k j => a (Finsupp.single (v k) 1) (w j) := by
  have hsum : ∀ i, ∑ k, q i (v k) = 1 := fun i => by
    rw [← total_eq_one (hq i), total_eq_sum (s := Finset.univ.image v)
      (fun x hx => hqv i x (by simpa using hx)), Finset.sum_image hv.injOn]
  have hqi : ∀ i, ∑ k, q i (v k) • Finsupp.single (v k) (1 : ℝ) = q i := fun i => by
    ext x
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hx : x ∈ range v
    · obtain ⟨j, rfl⟩ := hx
      simp [hv.eq_iff]
    · rw [hqv i x hx]
      exact Finset.sum_eq_zero fun k _ => if_neg fun h => hx ⟨k, h⟩
  have ha : ∀ y, a y = a.linear y + a 0 := fun y => congrFun a.decomp y
  ext i j
  have h := congrArg (fun y => a.linear y (w j)) (hqi i)
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul] at h
  simp only [Matrix.mul_apply, Matrix.of_apply, ha (q i), ha (Finsupp.single _ _),
    Finsupp.add_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, h]

variable [DecidableEq W] {L : PreAbstractSimplicialComplex W} {P : Set (Fin 4 → V)}
  {Q : Set (Fin 4 → W)}

/-- The piecewise linear homeomorphisms onto a finite complex are the maps underlying those that
come with a piecewise linear inverse. -/
theorem isPLHomeomorphism_iff (hL : L.faces.Finite)
    {h : K.realization.space → L.realization.space} :
    IsPLHomeomorphism h ↔ ∃ e : PLEquiv K.realization L.realization, ⇑e.toEquiv = h := by
  refine ⟨fun ⟨hb, hh⟩ => ⟨⟨Equiv.ofBijective h hb, hh, hL.image _,
    exists_subdivision_inverse (Equiv.ofBijective h hb) hh.2⟩, rfl⟩, ?_⟩
  rintro ⟨e, rfl⟩
  exact ⟨e.toEquiv.bijective, e.isPLMap_toFun⟩

/-- On one fine subdivision, the determinants of the affine maps are positive exactly when those of
the vertices and of their images have the same sign. -/
theorem forall_det_pos_iff (hP : K.IsOrientation P) {h : K.realization.space → L.realization.space}
    {T : Geometry.SimplicialComplex ℝ (V →₀ ℝ)} (hT : T.space = K.realization.space)
    (hinto : ∀ s ∈ T.faces, ∃ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ), ∀ x : K.realization.space,
      (x : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) → (h x : W →₀ ℝ) = a x) :
    (∀ s ∈ T.faces, s.card = 4 → ∀ v ∈ P, ∀ w ∈ Q, ∀ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ),
      (∀ x : K.realization.space, (x : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) →
        (x : V →₀ ℝ) ∈ tetrahedron v ∧ (h x : W →₀ ℝ) = a x ∧ a x ∈ tetrahedron w) →
      0 < (Matrix.of fun i j => a (Finsupp.single (v i) 1) (w j)).det) ↔
    ∀ v ∈ P, ∀ w ∈ Q, ∀ q : Fin 4 → K.realization.space,
      Function.Injective q → Finset.univ.image (fun i => (q i : V →₀ ℝ)) ∈ T.faces →
      (∀ i, ∀ x ∉ range v, (q i : V →₀ ℝ) x = 0) →
      (∀ i, ∀ y ∉ range w, (h (q i) : W →₀ ℝ) y = 0) →
      0 < (Matrix.of fun i j => (q i : V →₀ ℝ) (v j)).det *
        (Matrix.of fun i j => (h (q i) : W →₀ ℝ) (w j)).det := by
  -- the determinants of the vertices, of their images and of the affine map
  have key : ∀ v ∈ P, ∀ (w : Fin 4 → W) (q : Fin 4 → K.realization.space), Function.Injective q →
      Finset.univ.image (fun i => (q i : V →₀ ℝ)) ∈ T.faces →
      (∀ i, ∀ x ∉ range v, (q i : V →₀ ℝ) x = 0) → ∀ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ),
      (∀ i, (h (q i) : W →₀ ℝ) = a (q i)) →
      (0 < (Matrix.of fun i j => (q i : V →₀ ℝ) (v j)).det *
        (Matrix.of fun i j => (h (q i) : W →₀ ℝ) (w j)).det ↔
      0 < (Matrix.of fun i j => a (Finsupp.single (v i) 1) (w j)).det) := by
    intro v hv w q hq hqT hqv a ha
    have hli : LinearIndependent ℝ fun i => (q i : V →₀ ℝ) :=
      (linearIndependent_of_mem_faces hT hqT).comp
        (fun i => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) fun i j hij =>
          hq (Subtype.ext (Subtype.mk.inj hij))
    simp only [ha]
    rw [of_affineMap_apply (K := K) (hP.1 v hv).1 (fun i => (q i).2) hqv, Matrix.det_mul,
      ← mul_assoc]
    exact mul_pos_iff_of_pos_left (mul_self_pos.2 (det_ne_zero_of_linearIndependent hqv hli))
  refine ⟨fun H v hv w hw q hq hqT hqv hqw => ?_, fun H s hs h4 v hv w hw a ha => ?_⟩
  · obtain ⟨a, ha⟩ := hinto _ hqT
    have hmem : ∀ i, (q i : V →₀ ℝ) ∈ convexHull ℝ
        ((Finset.univ.image fun i => (q i : V →₀ ℝ) : Finset _) : Set (V →₀ ℝ)) := fun i =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    refine (key v hv w q hq hqT hqv a fun i => ha _ (hmem i)).2
      (H _ hqT ?_ v hv w hw a fun x hx => ⟨?_, ha x hx, ?_⟩)
    · rw [Finset.card_image_of_injective _ fun i j hij => hq (Subtype.ext hij)]
      simp
    · exact (mem_tetrahedron_iff x.2).2 fun y hy => apply_eq_zero_of_mem_convexHull
        (by simpa using fun i => hqv i y hy) hx
    · rw [← ha x hx]
      refine (mem_tetrahedron_iff (h x).2).2 fun y hy => ?_
      rw [ha x hx]
      refine apply_eq_zero_of_mem_convexHull ?_ (a.image_convexHull _ ▸ mem_image_of_mem a hx)
      simpa [← ha _ (hmem _)] using fun i => hqw i y hy
  · let ε := s.equivFinOfCardEq h4
    have hsK : ∀ i, (ε.symm i : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) := fun i =>
      subset_convexHull ℝ _ (ε.symm i).2
    let q : Fin 4 → K.realization.space := fun i =>
      ⟨ε.symm i, hT ▸ convexHull_subset_space hs (hsK i)⟩
    have hqs : Finset.univ.image (fun i => (q i : V →₀ ℝ)) = s := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (ε.symm i).2, fun hy => ⟨ε ⟨y, hy⟩, by simp [q]⟩⟩
    have hq : Function.Injective q := fun i j hij =>
      ε.symm.injective (Subtype.ext (Subtype.mk.inj hij))
    have hqv : ∀ i, ∀ x ∉ range v, (q i : V →₀ ℝ) x = 0 := fun i =>
      (mem_tetrahedron_iff (q i).2).1 (ha (q i) (hsK i)).1
    refine (key v hv w q hq (hqs ▸ hs) hqv a fun i => (ha (q i) (hsK i)).2.1).1
      (H v hv w hw q hq (hqs ▸ hs) hqv fun i => (mem_tetrahedron_iff (h (q i)).2).1 ?_)
    rw [(ha (q i) (hsK i)).2.1]
    exact (ha (q i) (hsK i)).2.2

/-- On any fine subdivision the determinants of the affine pieces are positive exactly when the
homeomorphism preserves the orientations. -/
theorem forall_det_pos_iff_isOrientationPreserving (hP : K.IsOrientation P)
    (hQ : L.IsOrientation Q) {e : PLEquiv K.realization L.realization}
    {T : Geometry.SimplicialComplex ℝ (V →₀ ℝ)} (hT : T.space = K.realization.space)
    (hTfin : T.faces.Finite) (hTK : T.IsSimplexwiseLinear K.realization (Equiv.setCongr hT))
    (hTL : T.IsSimplexwiseLinear L.realization (e.toEquiv ∘ Equiv.setCongr hT)) :
    (∀ s ∈ T.faces, s.card = 4 → ∀ v ∈ P, ∀ w ∈ Q, ∀ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ),
      (∀ x : K.realization.space, (x : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) →
        (x : V →₀ ℝ) ∈ tetrahedron v ∧ (e.toEquiv x : W →₀ ℝ) = a x ∧ a x ∈ tetrahedron w) →
      0 < (Matrix.of fun i j => a (Finsupp.single (v i) 1) (w j)).det) ↔
    IsOrientationPreserving e P Q := by
  have hinto := fun s hs => (hTL s hs).imp fun t ht => ht.imp_right fun ⟨a, ha⟩ =>
    (⟨a, fun x => ha ((Equiv.setCongr hT).symm x)⟩ : ∃ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ),
      ∀ x : K.realization.space, (x : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) →
        (e.toEquiv x : W →₀ ℝ) = a x ∧ a x ∈ convexHull ℝ (t : Set (W →₀ ℝ)))
  rw [isOrientationPreserving_iff hP hQ hTfin hT (fun s hs => ?_) hinto]
  · refine forall_det_pos_iff hP hT fun s hs => ?_
    obtain ⟨t, -, a, ha⟩ := hinto s hs
    exact ⟨a, fun x hx => (ha x hx).1⟩
  · obtain ⟨t, ht, a, ha⟩ := hTK s hs
    refine ⟨t, ht, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := ha ⟨x, convexHull_subset_space hs hx⟩ hx
    rw [show x = a x from h1]
    exact h2

/-- A piecewise linear homeomorphism has a fine subdivision. -/
theorem exists_fine_subdivision (e : PLEquiv K.realization L.realization) :
    ∃ (T : Geometry.SimplicialComplex ℝ (V →₀ ℝ)) (hT : T.space = K.realization.space),
      T.faces.Finite ∧ T.IsSimplexwiseLinear K.realization (Equiv.setCongr hT) ∧
      T.IsSimplexwiseLinear L.realization (e.toEquiv ∘ Equiv.setCongr hT) := by
  obtain ⟨T, hTfin, hT, hTK, hTL⟩ := exists_subdivision_into e.isPLMap_invFun.1 e.isPLMap_toFun
  refine ⟨T, hT, hTfin, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht, hst⟩ := hTK s hs
    exact ⟨t, ht, AffineMap.id ℝ _, fun x hx => ⟨rfl, hst hx⟩⟩
  · obtain ⟨t, ht, a, ha⟩ := hTL s hs
    exact ⟨t, ht, a, fun x hx => ha (Equiv.setCongr hT x) hx⟩

/-- The affine pieces on some fine subdivision have positive determinants exactly when the
determinants of four points and of their images never have opposite signs. -/
theorem preservesOrientation_iff (hP : K.IsOrientation P) (hQ : L.IsOrientation Q)
    (e : PLEquiv K.realization L.realization) :
    PreservesOrientation e.toEquiv P Q ↔ IsOrientationPreserving e P Q := by
  constructor
  · rintro ⟨T, hT, hTfin, hTK, hTL, h⟩
    exact (forall_det_pos_iff_isOrientationPreserving hP hQ hT hTfin hTK hTL).1 h
  · intro h
    obtain ⟨T, hT, hTfin, hTK, hTL⟩ := exists_fine_subdivision e
    exact ⟨T, hT, hTfin, hTK, hTL,
      (forall_det_pos_iff_isOrientationPreserving hP hQ hT hTfin hTK hTL).2 h⟩

/-- The choice of the fine subdivision does not matter: the affine pieces have positive determinants
on every one as soon as they do on one. -/
theorem preservesOrientation_iff_forall (hP : K.IsOrientation P) (hQ : L.IsOrientation Q)
    (e : PLEquiv K.realization L.realization) :
    PreservesOrientation e.toEquiv P Q ↔
      ∀ (T : Geometry.SimplicialComplex ℝ (V →₀ ℝ)) (hT : T.space = K.realization.space),
        T.faces.Finite → T.IsSimplexwiseLinear K.realization (Equiv.setCongr hT) →
        T.IsSimplexwiseLinear L.realization (e.toEquiv ∘ Equiv.setCongr hT) →
        ∀ s ∈ T.faces, s.card = 4 → ∀ v ∈ P, ∀ w ∈ Q, ∀ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ),
          (∀ x : K.realization.space, (x : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) →
            (x : V →₀ ℝ) ∈ tetrahedron v ∧ (e.toEquiv x : W →₀ ℝ) = a x ∧ a x ∈ tetrahedron w) →
          0 < (Matrix.of fun i j => a (Finsupp.single (v i) 1) (w j)).det := by
  refine ⟨fun h T hT hTfin hTK hTL => ?_, fun h => ?_⟩
  · exact (forall_det_pos_iff_isOrientationPreserving hP hQ hT hTfin hTK hTL).2
      ((preservesOrientation_iff hP hQ e).1 h)
  · obtain ⟨T, hT, hTfin, hTK, hTL⟩ := exists_fine_subdivision e
    exact ⟨T, hT, hTfin, hTK, hTL, h T hT hTfin hTK hTL⟩

end ComparisonTheorems.OrientedPL
