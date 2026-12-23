/-
Symmetric subdivisions of polyhedra with a periodic linear symmetry.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement

/-!
# Symmetric subdivisions

A finite complex in a vector space whose space is carried into itself by a linear map of finite
order has subdivisions into arbitrarily small faces which the map permutes, with ranks of the
vertices that the map keeps and that differ on each face.

## Main results

* `SmithConjecture.exists_symmetric_subdivision`: the subdivision, on whose open faces given
  affine functions have constant signs and in which the unions of given simplices are full.
-/

open Set Function Topology Geometry

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
/-- **Symmetric subdivisions**: a polyhedron with a periodic linear symmetry has fine symmetric
subdivisions with ranks, on whose open faces given affine functions have constant signs and in
which the unions of given simplices are full subcomplexes. -/
theorem exists_symmetric_subdivision {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {g : E ≃L[ℝ] E} {p : ℕ} (hp : 0 < p) (hper : ∀ x, g^[p] x = x)
    (hgK : MapsTo g K.space K.space) (Φ : Finset (E →ᴬ[ℝ] ℝ)) {S : Set (Finset E)} (hS : S.Finite)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      (∀ s ∈ K'.faces, s.image g ∈ K'.faces) ∧
      (∃ r : E → ℕ, (∀ v, {v} ∈ K'.faces → r (g v) = r v) ∧
        ∀ s ∈ K'.faces, InjOn r (s : Set E)) ∧
      (∀ s ∈ K'.faces, ∀ φ ∈ Φ, ∀ x ∈ openFace s, ∀ y ∈ openFace s,
        SignType.sign (φ x) = SignType.sign (φ y)) ∧
      (∀ T ⊆ S, ∀ s ∈ K'.faces,
        (↑s ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) ∨
          (openFace s ∩ ⋃ t ∈ T, convexHull ℝ (t : Set E)).Nonempty) →
        convexHull ℝ (s : Set E) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E)) ∧
      ∀ s ∈ K'.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
        dist x y ≤ δ := by
  obtain ⟨L₀, hL⟩ := exists_isSignClosed_convexHull (hK.union hS)
  obtain ⟨L₁, hL₁⟩ := exists_dist_le_of_isSignFace (isBounded_space hK) (half_pos hδ)
  set L := L₀ ∪ L₁ ∪ Φ
  let G : E ≃ᴬ[ℝ] E := g.toContinuousAffineEquiv
  let c : (E →ᴬ[ℝ] ℝ) → (E →ᴬ[ℝ] ℝ) := fun ℓ ↦ ℓ.comp G.toContinuousAffineMap
  have hc : ∀ (i : ℕ) (ℓ : E →ᴬ[ℝ] ℝ) (x : E), c^[i] ℓ x = ℓ (g^[i] x) := by
    intro i
    induction i with
    | zero => exact fun _ _ ↦ rfl
    | succ i ih =>
      intro ℓ x
      rw [iterate_succ_apply, ih, iterate_succ_apply']
      rfl
  have hmul : ∀ (k : ℕ) (x : E), g^[p * k] x = x := by
    intro k
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih => intro x; rw [Nat.mul_succ, iterate_add_apply, hper, ih]
  set L' : Finset (E →ᴬ[ℝ] ℝ) :=
    (Finset.range p).biUnion fun i ↦ L.image (c^[i]) with hL'
  have hsub : L ⊆ L' := fun ℓ hℓ ↦ Finset.mem_biUnion.2
    ⟨0, Finset.mem_range.2 hp, Finset.mem_image.2 ⟨ℓ, hℓ, rfl⟩⟩
  have hclosed : ∀ ℓ ∈ L', c ℓ ∈ L' := by
    intro ℓ hℓ
    obtain ⟨i, hi, hℓ'⟩ := Finset.mem_biUnion.1 hℓ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hℓ'
    refine Finset.mem_biUnion.2 ⟨(i + 1) % p, Finset.mem_range.2 (Nat.mod_lt _ hp),
      Finset.mem_image.2 ⟨m, hm, ?_⟩⟩
    rw [← iterate_succ_apply' c i m]
    refine ContinuousAffineMap.ext fun x ↦ ?_
    rw [hc, hc, Nat.succ_eq_add_one]
    conv_rhs => rw [← Nat.mod_add_div (i + 1) p, iterate_add_apply, hmul]
  have hcinj : Injective c := fun a b e ↦ ContinuousAffineMap.ext fun x ↦ by
    have := DFunLike.congr_fun e (g.symm x)
    simpa [c, G] using this
  have himage : L'.image c = L' := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hclosed) (Finset.card_image_of_injective _ hcinj).ge
  have hsym : IsSignSymmetric L' G := fun ℓ hℓ ↦ ⟨c ℓ, hclosed ℓ hℓ, .inl fun _ ↦ rfl⟩
  have hsym' : IsSignSymmetric L' G.symm := fun ℓ hℓ ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (himage.symm ▸ hℓ)
    exact ⟨m, hm, .inl fun x ↦ congrArg m (G.apply_symm_apply x)⟩
  have hin : L₀ ⊆ L' := fun ℓ hℓ ↦ hsub (by simp [L, hℓ])
  have hin₁ : L₁ ⊆ L' := fun ℓ hℓ ↦ hsub (by simp [L, hℓ])
  have hKL : ∀ t ∈ K.faces, IsSignClosed L' (convexHull ℝ (t : Set E)) := fun t ht ↦
    (hL t (.inl ht)).mono hin
  have hsd := isSubdivision_signComplex hKL (isBounded_space hK)
  have hU : IsSignClosed L' K.space := IsSignClosed.biUnion hKL
  refine ⟨signComplex L' K.space, finite_faces_signComplex _ _, hsd, fun s hs ↦ ?_,
    ⟨fun v ↦ (L'.filter fun ℓ ↦ ℓ v ≠ 0).card, fun v _ ↦ ?_, fun s hs v hv w hw e ↦ ?_⟩,
    fun s hs φ hφ x hx y hy ↦ sign_eq_of_mem_openFace hs hx hy (hsub (by simp [L, hφ])),
    fun T hT s hs hsT ↦ ?_, fun s hs x hx y hy ↦ ?_⟩
  · have := image_mem_faces_signComplex hU (isBounded_space hK) G hsym hsym' hgK hs
    rwa [show ⇑g = ⇑G from rfl]
  · refine Finset.card_bij (fun ℓ _ ↦ c ℓ) (fun ℓ hℓ ↦ ?_) (fun _ _ _ _ e ↦ hcinj e) fun ℓ hℓ ↦ ?_
    · obtain ⟨hℓ, hne⟩ := Finset.mem_filter.1 hℓ
      exact Finset.mem_filter.2 ⟨hclosed ℓ hℓ, hne⟩
    · obtain ⟨hℓ, hne⟩ := Finset.mem_filter.1 hℓ
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (himage.symm ▸ hℓ)
      exact ⟨m, Finset.mem_filter.2 ⟨hm, hne⟩, rfl⟩
  · -- two cells one below the other with as many non-zero signs are equal
    have key : ∀ {a b : E}, a ∈ s → b ∈ s → IsSignFace (signVector L' a) (signVector L' b) →
        (L'.filter fun ℓ ↦ ℓ a ≠ 0).card = (L'.filter fun ℓ ↦ ℓ b ≠ 0).card → a = b := by
      intro a b ha hb hab e
      have heq : (L'.filter fun ℓ ↦ ℓ a ≠ 0) = L'.filter fun ℓ ↦ ℓ b ≠ 0 := by
        refine Finset.eq_of_subset_of_card_le (fun ℓ hℓ ↦ ?_) e.ge
        obtain ⟨hℓ, hne⟩ := Finset.mem_filter.1 hℓ
        refine Finset.mem_filter.2 ⟨hℓ, fun h0 ↦ hne ?_⟩
        rcases hab ⟨ℓ, hℓ⟩ with h' | h'
        · exact sign_eq_zero_iff.1 h'
        · exact sign_eq_zero_iff.1 (h'.trans (sign_eq_zero_iff.2 h0))
      rw [← (hs.2.1 a ha).2, ← (hs.2.1 b hb).2]
      refine cellCentre_congr (funext fun ℓ ↦ ?_)
      rcases hab ℓ with h' | h'
      · have h0 : ℓ.1 a = 0 := sign_eq_zero_iff.1 h'
        have : ℓ.1 b = 0 := by
          by_contra hne
          have hm : ℓ.1 ∈ L'.filter fun ℓ ↦ ℓ b ≠ 0 := Finset.mem_filter.2 ⟨ℓ.2, hne⟩
          rw [← heq] at hm
          exact (Finset.mem_filter.1 hm).2 h0
        exact h'.trans (sign_eq_zero_iff.2 this).symm
      · exact h'
    rcases hs.2.2 v hv w hw with h' | h'
    · exact key hv hw h' e
    · exact (key hw hv h' e.symm).symm
  · have hT' : IsSignClosed L' (⋃ t ∈ T, convexHull ℝ (t : Set E)) := IsSignClosed.biUnion
      fun t ht ↦ (hL t (.inr (hT ht))).mono hin
    exact hsT.elim (convexHull_subset_of_vertices hT' hs)
      (convexHull_subset_of_openFace_inter hT' hs)
  · obtain ⟨v, hv, htop⟩ := exists_top_signComplex hs
    have hdist : ∀ z ∈ convexHull ℝ (s : Set E), dist z v ≤ δ / 2 := fun z hz ↦
      hL₁ v (hs.2.1 v hv).1 z ((htop z hz).anti hin₁)
    linarith [dist_triangle_right x y v, hdist x hx, hdist y hy]

end SmithConjecture
