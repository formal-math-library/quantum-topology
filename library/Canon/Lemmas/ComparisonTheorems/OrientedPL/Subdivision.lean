/-
Subdivisions on whose faces a piecewise linear homeomorphism is affine into faces of the target.
-/
import Canon.Lemmas.FurtherNotions.OrientedPL.Composition

/-!
# Piecewise linear homeomorphisms on a fine subdivision

A piecewise linear map between the polyhedra of finite complexes takes each face of some finite
subdivision affinely into a face of the target.  Whether a piecewise linear homeomorphism of
three-dimensional complexes preserves the orientations can be read on the tetrahedra of any such
subdivision.

## Main results

* `ComparisonTheorems.OrientedPL.exists_subdivision_into`: the subdivision.
* `ComparisonTheorems.OrientedPL.isOrientationPreserving_iff`: orientations are preserved exactly when the
  determinants are positive on the tetrahedra of the subdivision.
-/

open Geometry.SimplicialComplex Matrix FurtherNotions.OrientedPL

noncomputable section

namespace ComparisonTheorems.OrientedPL

section Subdivision

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A piecewise linear map between the polyhedra of finite complexes takes every face of some finite
subdivision of the source affinely into a face of the target. -/
theorem exists_subdivision_into {K : Geometry.SimplicialComplex ℝ E}
    {L : Geometry.SimplicialComplex ℝ F} (hL : L.faces.Finite) {f : K.space → L.space}
    (hf : K.IsPLMap fun x => (f x : F)) :
    ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = K.space ∧
      (∀ s ∈ T.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
      ∀ s ∈ T.faces, ∃ t ∈ L.faces, ∃ a : E →ᵃ[ℝ] F, ∀ x : K.space,
        (x : E) ∈ convexHull ℝ (s : Set E) →
          (f x : F) = a x ∧ a x ∈ convexHull ℝ (t : Set F) := by
  obtain ⟨hK, T₀, hT₀, hT₀K, ha⟩ := hf
  choose! a ha using ha
  -- every face in a face of the source
  obtain ⟨T₁, hT₁, hT₁T₀, hsub₁, himg₁⟩ := exists_subdivision_image_subset T₀ hT₀ K hK
    (fun _ => AffineMap.id ℝ E) fun s hs => by
      rw [AffineMap.coe_id, Set.image_id, ← hT₀K]
      exact convexHull_subset_space hs
  choose! b hb hbsub using hsub₁
  have hfb : ∀ s ∈ T₁.faces, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) →
      (f x : F) = a (b s) x := fun s hs x hx => ha _ (hb s hs) x (hbsub s hs hx)
  -- every image in a face of the target
  obtain ⟨T₂, hT₂, hT₂T₁, hsub₂, himg₂⟩ := exists_subdivision_image_subset T₁ hT₁ L hL
    (fun s => a (b s)) fun s hs => by
      rintro _ ⟨x, hx, rfl⟩
      have hxK : x ∈ K.space := hT₀K ▸ hT₁T₀ ▸ T₁.convexHull_subset_space hs hx
      rw [← hfb s hs ⟨x, hxK⟩ hx]
      exact (f ⟨x, hxK⟩).2
  refine ⟨T₂, hT₂, hT₂T₁.trans (hT₁T₀.trans hT₀K), fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht, hst⟩ := hsub₂ s hs
    obtain ⟨u, hu, htu⟩ := himg₁ t ht (b t) (hb t ht) (hbsub t ht)
    rw [AffineMap.coe_id, Set.image_id] at htu
    exact ⟨u, hu, hst.trans htu⟩
  · obtain ⟨t, ht, hst⟩ := hsub₂ s hs
    obtain ⟨u, hu, htu⟩ := himg₂ s hs t ht hst
    exact ⟨u, hu, a (b t), fun x hx => ⟨hfb t ht x (hst hx), htu (Set.mem_image_of_mem _ hx)⟩⟩

end Subdivision

variable {V W : Type*}

/-- Independent points that vanish outside a set need as many coordinates there. -/
theorem card_le_of_linearIndependent {ι : Type*} [Fintype ι] {p : ι → V →₀ ℝ} {s : Finset V}
    (hp : ∀ i, ∀ x ∉ s, p i x = 0) (h : LinearIndependent ℝ p) : Fintype.card ι ≤ s.card := by
  have hli : LinearIndependent ℝ fun i (u : s) => p i u := Fintype.linearIndependent_iff.2
    fun c hc => Fintype.linearIndependent_iff.1 h c (Finsupp.ext fun x => by
      by_cases hx : x ∈ s
      · simpa using congrFun hc ⟨x, hx⟩
      · simp [hp _ x hx])
  simpa using hli.fintype_card_le_finrank

variable [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex W} {P : Set (Fin 4 → V)} {Q : Set (Fin 4 → W)}
  {e : PLEquiv K.realization L.realization} {T : Geometry.SimplicialComplex ℝ (V →₀ ℝ)}

/-- The points of a face of a complex in a realisation are linearly independent. -/
theorem linearIndependent_of_mem_faces (hTK : T.space = K.realization.space)
    {s : Finset (V →₀ ℝ)} (hs : s ∈ T.faces) : LinearIndependent ℝ ((↑) : s → V →₀ ℝ) :=
  Fintype.linearIndependent_iff.2 fun c hc i => by
    refine affineIndependent_iff.1 (T.indep hs) Finset.univ c ?_ hc i (Finset.mem_univ i)
    have h := congrArg (total V) hc
    have h1 : ∀ x : s, total V (x : V →₀ ℝ) = 1 := fun x => total_eq_one (K := K)
      (hTK ▸ convexHull_subset_space hs (subset_convexHull ℝ _ x.2))
    simpa only [map_sum, map_smul, h1, map_zero, smul_eq_mul, mul_one] using h

/-- Four independent points that vanish outside a tetrahedron and outside a face with at most four
vertices: the face is the tetrahedron. -/
theorem eq_image_of_linearIndependent {p : Fin 4 → V →₀ ℝ} {v : Fin 4 → V} {s : Finset V}
    (hp : LinearIndependent ℝ p) (hv : ∀ i, ∀ x ∉ Set.range v, p i x = 0)
    (hs : ∀ i, ∀ x ∉ s, p i x = 0) (h4 : s.card ≤ 4) : s = Finset.univ.image v := by
  have h : 4 ≤ (s ∩ Finset.univ.image v).card := four_le_card (fun i x hx => by
    by_cases hxs : x ∈ s
    · exact hv i x fun h => hx (Finset.mem_inter.2 ⟨hxs, by simpa using h⟩)
    · exact hs i x hxs) hp
  have h' : (Finset.univ.image v).card ≤ 4 := Finset.card_image_le.trans (by simp)
  rw [← Finset.eq_of_subset_of_card_le Finset.inter_subset_left (h4.trans h),
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (h'.trans h)]

/-- Four independent points in the hull of at most four independent points: their number is four,
and the four points have barycentric coordinates in them. -/
theorem exists_barycentric_coordinates {s : Finset (V →₀ ℝ)} {p : Fin 4 → V →₀ ℝ}
    (hp : LinearIndependent ℝ p) (hps : ∀ i, p i ∈ convexHull ℝ (s : Set (V →₀ ℝ)))
    (h4 : s.card ≤ 4) :
    ∃ (q : Fin 4 → V →₀ ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ), Function.Injective q ∧
      Finset.univ.image q = s ∧ (∀ k, M k ∈ _root_.stdSimplex ℝ (Fin 4)) ∧
      ∀ k, p k = ∑ i, M k i • q i := by
  have hcard : s.card = 4 := le_antisymm h4 (by
    have h := linearIndependent_le_span' p hp (s : Set (V →₀ ℝ)) (by
      rintro _ ⟨i, rfl⟩
      exact affineSpan_subset_span (convexHull_subset_affineSpan _ (hps i)))
    simpa using h)
  let ε := s.equivFinOfCardEq hcard
  choose w hw0 hw1 hw using fun k => Finset.mem_convexHull'.1 (hps k)
  refine ⟨fun i => ε.symm i, Matrix.of fun k i => w k (ε.symm i),
    Subtype.val_injective.comp ε.symm.injective, ?_, fun k => ⟨fun i => hw0 k _ (ε.symm i).2, ?_⟩,
    fun k => ?_⟩
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (ε.symm i).2, fun hy => ⟨ε ⟨y, hy⟩, by simp⟩⟩
  · exact (Equiv.sum_comp ε.symm fun y : s => w k y).trans
      ((Finset.sum_coe_sort s (w k)).trans (hw1 k))
  · exact (hw k).symm.trans ((Finset.sum_coe_sort s fun y => w k y • y).symm.trans
      (Equiv.sum_comp ε.symm fun y : s => w k y • (y : V →₀ ℝ)).symm)

/-- On a finite subdivision whose faces lie in faces of the source and are taken affinely into faces
of the target, a piecewise linear homeomorphism preserves the orientations exactly when on each
tetrahedron of the subdivision the determinants of the vertices and of their images, in positive
orderings of the tetrahedra in which these lie, have the same sign. -/
theorem isOrientationPreserving_iff (hP : K.IsOrientation P) (hQ : L.IsOrientation Q)
    (hT : T.faces.Finite) (hTK : T.space = K.realization.space)
    (hsub : ∀ s ∈ T.faces, ∃ t ∈ K.realization.faces,
      convexHull ℝ (s : Set (V →₀ ℝ)) ⊆ convexHull ℝ (t : Set (V →₀ ℝ)))
    (hinto : ∀ s ∈ T.faces, ∃ t ∈ L.realization.faces, ∃ a : (V →₀ ℝ) →ᵃ[ℝ] (W →₀ ℝ),
      ∀ x : K.realization.space, (x : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ)) →
        (e.toEquiv x : W →₀ ℝ) = a x ∧ a x ∈ convexHull ℝ (t : Set (W →₀ ℝ))) :
    IsOrientationPreserving e P Q ↔ ∀ v ∈ P, ∀ w ∈ Q, ∀ q : Fin 4 → K.realization.space,
      Function.Injective q → Finset.univ.image (fun i => (q i : V →₀ ℝ)) ∈ T.faces →
      (∀ i, ∀ x ∉ Set.range v, (q i : V →₀ ℝ) x = 0) →
      (∀ i, ∀ y ∉ Set.range w, (e.toEquiv (q i) : W →₀ ℝ) y = 0) →
      0 < (Matrix.of fun i j => (q i : V →₀ ℝ) (v j)).det *
        (Matrix.of fun i j => (e.toEquiv (q i) : W →₀ ℝ) (w j)).det := by
  -- the map is affine on the faces of the subdivision
  have haffT : ∀ s ∈ T.faces, ∀ {ι : Type} [Fintype ι] (q : ι → K.realization.space),
      (∀ i, (q i : V →₀ ℝ) ∈ convexHull ℝ (s : Set (V →₀ ℝ))) →
      ∀ c ∈ _root_.stdSimplex ℝ ι, ∀ x : K.realization.space,
        (x : V →₀ ℝ) = ∑ i, c i • (q i : V →₀ ℝ) →
          (e.toEquiv x : W →₀ ℝ) = ∑ i, c i • (e.toEquiv (q i) : W →₀ ℝ) := by
    intro s hs ι _ q hq c hc x hx
    obtain ⟨t, -, a, ha⟩ := hinto s hs
    have hlin : ∀ y, a y = a.linear y + a 0 := fun y => congrFun a.decomp y
    rw [(ha x (hx ▸ (convex_convexHull ℝ _).sum_mem (fun i _ => hc.1 i) hc.2 fun i _ => hq i)).1,
      Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (ha (q i) (hq i)).1, hlin, hx]
    simp only [hlin (q _ : V →₀ ℝ), map_sum, map_smul, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, hc.2, one_smul]
  refine ⟨fun he v hv w hw q hq hqT hqv hqw => ?_, fun h v hv w hw p hp hpw haff => ?_⟩
  · have hmem : ∀ i, (q i : V →₀ ℝ) ∈ Finset.univ.image fun i => (q i : V →₀ ℝ) := fun i =>
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have haff := haffT _ hqT q fun i => subset_convexHull ℝ _ (Finset.mem_coe.2 (hmem i))
    have hli : LinearIndependent ℝ fun i => (q i : V →₀ ℝ) :=
      (linearIndependent_of_mem_faces hTK hqT).comp (fun i => ⟨_, hmem i⟩) fun i j hij =>
        hq (Subtype.ext (Subtype.mk.inj hij))
    have hqv' : ∀ i, ∀ x ∉ Finset.univ.image v, (q i : V →₀ ℝ) x = 0 := fun i x hx =>
      hqv i x fun h => hx (by simpa using h)
    exact (he v hv w hw q hqv hqw haff).lt_of_ne' (mul_ne_zero
      (det_ne_zero_of_linearIndependent hqv hli) (det_ne_zero_of_linearIndependent hqw
        (linearIndependent_image (hP.1 v hv).2 hqv' haff hli)))
  · by_cases hdet : (Matrix.of fun i j => (p i : V →₀ ℝ) (v j)).det = 0
    · simp [hdet]
    have hp' : ∀ i, ∀ x ∉ Finset.univ.image v, (p i : V →₀ ℝ) x = 0 := fun i x hx =>
      hp i x fun h => hx (by simpa using h)
    -- independent points of the hull in one face of the subdivision
    obtain ⟨c, hc, hcdet⟩ := exists_seq_mem_stdSimplex_det_ne_zero 3
    let x : ℕ → K.realization.space := fun k => ⟨_, sum_smul_mem_space (hP.1 v hv).2 hp' (hc k)⟩
    have hpiece : ∀ k, ∃ σ : T.faces, (x k : V →₀ ℝ) ∈ convexHull ℝ (σ.1 : Set (V →₀ ℝ)) :=
      fun k => by
        obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 (hTK.symm ▸ (x k).2 : (x k : V →₀ ℝ) ∈ T.space)
        exact ⟨⟨σ, hσ⟩, hxσ⟩
    choose σ hσ using hpiece
    have := hT.to_subtype
    obtain ⟨⟨σ₀, hσ₀⟩, hinf⟩ := Finite.exists_infinite_fiber σ
    let ι := Infinite.natEmbedding (σ ⁻¹' {⟨σ₀, hσ₀⟩})
    let a : Fin 4 → ℕ := fun k => (ι k.1).1
    have hxσ : ∀ k, (x (a k) : V →₀ ℝ) ∈ convexHull ℝ (σ₀ : Set (V →₀ ℝ)) := fun k => by
      have h := hσ (a k)
      rwa [show σ (a k) = ⟨σ₀, hσ₀⟩ from (ι k.1).2] at h
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k i => c (a k) i
    have hM : M.det ≠ 0 := hcdet a fun k k' h => Fin.ext (ι.injective (Subtype.ext h))
    have hxp : ∀ k, (x (a k) : V →₀ ℝ) = ∑ i, M k i • (p i : V →₀ ℝ) := fun k => rfl
    have hxv : ∀ k, ∀ y ∉ Set.range v, (x (a k) : V →₀ ℝ) y = 0 := fun k y hy => by
      simp [hxp, hp _ y hy]
    have hdetx : (Matrix.of fun k j => (x (a k) : V →₀ ℝ) (v j)) =
        M * Matrix.of fun i j => (p i : V →₀ ℝ) (v j) := by
      ext k j
      simp [hxp, Matrix.mul_apply]
    have hli : LinearIndependent ℝ fun k => (x (a k) : V →₀ ℝ) :=
      linearIndependent_of_det_ne_zero (v := v) (by
        rw [hdetx, Matrix.det_mul]; exact mul_ne_zero hM hdet)
    -- the face lies in the tetrahedron of `v`, and has four vertices
    obtain ⟨_, ⟨s, hs, rfl⟩, hσs⟩ := hsub σ₀ hσ₀
    have hxs : ∀ k, ∀ y ∉ s, (x (a k) : V →₀ ℝ) y = 0 := fun k =>
      ((mem_convexHull_image_single s _).1 (hσs (hxσ k))).2.2
    obtain rfl := eq_image_of_linearIndependent hli hxv hxs (hP.2.2.2.2 s hs)
    have hσv : ∀ y ∈ σ₀, ∀ u ∉ Finset.univ.image v, y u = 0 := fun y hy =>
      ((mem_convexHull_image_single _ _).1 (hσs (subset_convexHull ℝ _ hy))).2.2
    have hσ4 : σ₀.card ≤ 4 := by
      have h := card_le_of_linearIndependent (fun y : σ₀ => hσv y y.2)
        (linearIndependent_of_mem_faces hTK hσ₀)
      exact (by simpa using h : σ₀.card ≤ _).trans (hP.2.2.2.2 _ hs)
    obtain ⟨q, N, hq, rfl, hN, hxq⟩ := exists_barycentric_coordinates hli hxσ hσ4
    have hqσ : ∀ i, q i ∈ convexHull ℝ ((Finset.univ.image q : Finset _) : Set (V →₀ ℝ)) :=
      fun i => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem q
        (Finset.mem_univ i)))
    let q' : Fin 4 → K.realization.space := fun i =>
      ⟨q i, hTK ▸ convexHull_subset_space hσ₀ (hqσ i)⟩
    -- the images of the points in the two sets of coordinates
    have hex : ∀ k, (e.toEquiv (x (a k)) : W →₀ ℝ) = ∑ i, M k i • (e.toEquiv (p i) : W →₀ ℝ) :=
      fun k => haff _ (hc (a k)) _ rfl
    have heq : ∀ k, (e.toEquiv (x (a k)) : W →₀ ℝ) = ∑ i, N k i • (e.toEquiv (q' i) : W →₀ ℝ) :=
      fun k => haffT _ hσ₀ q' hqσ _ (hN k) _ (hxq k)
    have hxw : ∀ k, ∀ y ∉ Set.range w, (e.toEquiv (x (a k)) : W →₀ ℝ) y = 0 := fun k y hy => by
      simp [hex, hpw _ y hy]
    have hli' : LinearIndependent ℝ fun k => (e.toEquiv (x (a k)) : W →₀ ℝ) :=
      linearIndependent_image hs hxs (haffT _ hσ₀ _ hxσ) hli
    -- the image of the face lies in the tetrahedron of `w`
    obtain ⟨_, ⟨t, ht, rfl⟩, g, hg⟩ := hinto _ hσ₀
    have hgt : ∀ z : K.realization.space, (z : V →₀ ℝ) ∈ convexHull ℝ
        ((Finset.univ.image q : Finset _) : Set (V →₀ ℝ)) →
        ∀ y ∉ t, (e.toEquiv z : W →₀ ℝ) y = 0 := fun z hz =>
      ((mem_convexHull_image_single t _).1 ((hg z hz).1 ▸ (hg z hz).2)).2.2
    obtain rfl := eq_image_of_linearIndependent hli' hxw (fun k => hgt _ (hxσ k))
      (hQ.2.2.2.2 t ht)
    have key := h v hv w hw q' (fun i j hij => hq (Subtype.mk.inj hij)) hσ₀
      (fun i y hy => hσv _ (Finset.mem_image_of_mem q (Finset.mem_univ i)) y fun h => hy
        (by simpa using h)) (fun i y hy => hgt _ (hqσ i) y fun h => hy (by simpa using h))
    have h1 : M.det * (Matrix.of fun i j => (p i : V →₀ ℝ) (v j)).det =
        N.det * (Matrix.of fun i j => (q' i : V →₀ ℝ) (v j)).det := by
      rw [← Matrix.det_mul, ← hdetx, ← Matrix.det_mul]
      refine congrArg _ (Matrix.ext fun k j => ?_)
      simp [hxq, q', Matrix.mul_apply]
    have h2 : M.det * (Matrix.of fun i j => (e.toEquiv (p i) : W →₀ ℝ) (w j)).det =
        N.det * (Matrix.of fun i j => (e.toEquiv (q' i) : W →₀ ℝ) (w j)).det := by
      rw [← Matrix.det_mul, ← Matrix.det_mul]
      refine congrArg _ (Matrix.ext fun k j => ?_)
      simpa [Matrix.mul_apply] using
        congrArg (fun z : W →₀ ℝ => z (w j)) ((hex k).symm.trans (heq k))
    refine nonneg_of_mul_nonneg_right (a := M.det * M.det) ?_ (mul_self_pos.2 hM)
    rw [mul_mul_mul_comm, h1, h2, mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) key.le

end ComparisonTheorems.OrientedPL

end
