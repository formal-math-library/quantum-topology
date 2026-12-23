/-
State surfaces with matching boxes differ by a homeomorphism of space.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.LowerDiscs
import Canon.Lemmas.StatementNotions.StateSurface.BandHeights
import Canon.Lemmas.StatementNotions.StateSurface.Clear
import Canon.Lemmas.StatementNotions.StateSurface.Separation

/-!
# Surfaces with matching boxes

Two systems of discs and half-twisted bands whose boxes and state circles correspond under a
homeomorphism of the plane are carried to each other by a homeomorphism of space.

## Main results

* `StatementNotions.StateSurfaceGuts.exists_homeomorph_surface`
-/

open Set Filter Topology Metric Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface
open scoped ContDiff

noncomputable section

namespace StatementNotions.StateSurfaceGuts

variable {ι : Type*} {m m' : ℕ}

/-- The shear of space along a function on the plane. -/
theorem exists_shear {ζ : EuclideanSpace ℝ (Fin 2) → ℝ} (hζ : Continuous ζ) :
    ∃ S : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ∀ q z, S (lift q z) = lift q (z - ζ q) := by
  obtain ⟨k, hk⟩ := exists_homeomorph_of_strictMono (f := fun q z => z - ζ q)
    (continuous_snd.sub (hζ.comp continuous_fst)) (fun q z z' h => sub_lt_sub_right h _)
    fun q z => ⟨z + ζ q, add_sub_cancel_right _ _⟩
  exact ⟨spaceMap k, fun q z => by rw [spaceMap_lift, hk]⟩

/-- The rims of the discs of a system are its points in the plane. -/
theorem mem_rim_iff (S : LowerSystem ι m) {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : (⋃ j, S.Δ j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) '' Γ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 0) :
    p ∈ (⋃ j, range (S.Δ j)) ↔ vertProj p ∈ Γ := by
  have h : p ∈ (⋃ j, range (S.Δ j)) ↔ p ∈ ⋃ j, S.Δ j '' {z | ‖(z : ℂ)‖ = 1} := by
    simp only [mem_iUnion]
    refine exists_congr fun j => ⟨?_, fun h => image_subset_range _ _ h⟩
    rintro ⟨z, rfl⟩
    exact ⟨z, (S.rim j z).2.1 hp, rfl⟩
  rw [h, hΓ]
  refine ⟨?_, fun h => ⟨_, h, (congrArg (lift (vertProj p)) hp.symm).trans (lift_vertProj p)⟩⟩
  rintro ⟨q, hq, rfl⟩
  rwa [vertProj_lift]

/-- Discs moved by a homeomorphism and sheared lie below the plane and meet it in their rims. -/
theorem rim_shear (S : LowerSystem ι m) {Γ Γ' : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : (⋃ j, S.Δ j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) '' Γ)
    {X T : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    {γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {ζ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT : ∀ q z, T (lift q z) = lift q (z - ζ q)) (hγ : γ '' Γ = Γ')
    (hX : ∀ q ∈ Γ, X (lift q 0) = lift (γ q) 0)
    (hXh : ∀ j z, vertProj (X (S.Δ j z)) ∈ Γ' → X (S.Δ j z) 2 = S.Δ j z 2)
    (hζ0 : ∀ q ∈ Γ', ζ q = 0)
    (hζ : ∀ j z, vertProj (X (S.Δ j z)) ∉ Γ' → X (S.Δ j z) 2 < ζ (vertProj (X (S.Δ j z)))) :
    (∀ j z, T (X (S.Δ j z)) 2 ≤ 0 ∧ (T (X (S.Δ j z)) 2 = 0 ↔ ‖(z : ℂ)‖ = 1)) ∧
      (⋃ j, (fun z => T (X (S.Δ j z))) '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) '' Γ' := by
  have hT2 : ∀ p, T p 2 = p 2 - ζ (vertProj p) := fun p => by
    conv_lhs => rw [← lift_vertProj p, hT]
    simp [lift]
  have hlift : ∀ j (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ∃ q ∈ Γ, lift q 0 = S.Δ j z :=
    fun j z hz => by
      have : S.Δ j z ∈ (fun q => lift q 0) '' Γ := hΓ ▸ mem_iUnion.2 ⟨j, z, hz, rfl⟩
      exact this
  refine ⟨fun j z => ?_, ?_⟩
  · rw [hT2]
    by_cases h : vertProj (X (S.Δ j z)) ∈ Γ'
    · rw [hζ0 _ h, sub_zero, hXh j z h]
      exact S.rim j z
    · have h1 := hζ j z h
      refine ⟨by linarith, fun h2 => by linarith, fun h2 => absurd ?_ h⟩
      obtain ⟨q, hq, he⟩ := hlift j z h2
      rw [← he, hX q hq, vertProj_lift, ← hγ]
      exact ⟨q, hq, rfl⟩
  · have h1 : ∀ j, (fun z => T (X (S.Δ j z))) '' {z | ‖(z : ℂ)‖ = 1} =
        (fun p => T (X p)) '' (S.Δ j '' {z | ‖(z : ℂ)‖ = 1}) := fun j =>
      (image_image (fun p => T (X p)) (S.Δ j) _).symm
    simp only [h1]
    rw [← image_iUnion, hΓ, image_image, ← hγ, image_image]
    refine image_congr fun q hq => ?_
    rw [hX q hq, hT, hζ0 _ (hγ ▸ ⟨q, hq, rfl⟩), sub_zero]

/-- The discs of a system moved by a homeomorphism are flat and disjoint. -/
theorem moved_discs (S : LowerSystem ι m)
    (X : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    (∀ j, ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding e ∧
        ∀ z : closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = X (S.Δ j z)) ∧
      Pairwise fun j k => Disjoint (range fun z => X (S.Δ j z)) (range fun z => X (S.Δ k z)) := by
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · obtain ⟨e, he, h⟩ := S.flat j
    exact ⟨fun p => X (e p), X.isOpenEmbedding.comp he, fun z => congrArg X (h z)⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (S.disjoint_disc hjk) ⟨z, rfl⟩ ⟨w, X.injective hw⟩

/-- **Surfaces with matching boxes.** -/
theorem exists_homeomorph_surface [Finite ι] (S : LowerSystem ι m) (S' : LowerSystem ι m')
    {Γ Γ' : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : (⋃ j, S.Δ j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) '' Γ)
    (hΓ' : (⋃ j, S'.Δ j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) '' Γ')
    (hc : ∀ x, ∀ q ∈ square, S.φ x q ∈ Γ ↔ q ∈ cornerSegments)
    (hc' : ∀ x, ∀ q ∈ square, S'.φ x q ∈ Γ' ↔ q ∈ cornerSegments)
    (β : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (hβ : β '' Γ = Γ')
    (hβφ : ∀ x, ∀ q ∈ square, β (S.φ x q) = S'.φ x q) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), H '' S.surface = S'.surface ∧
      (∀ q ∈ Γ, H (lift q 0) = lift (β q) 0) ∧
      ∀ x, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        H (lift (S.φ x ((1 - u) * s, -(u * s))) ((1 - u) * S.a x s + u * S.b x (-s))) =
          lift (S'.φ x ((1 - u) * s, -(u * s))) ((1 - u) * S'.a x s + u * S'.b x (-s)) := by
  obtain ⟨k, hk2, hk0, hkB, hkK⟩ := exists_clear S fun x q hq => by
    rw [mem_rim_iff S hΓ (by simp [lift]), vertProj_lift]
    exact hc x q hq
  obtain ⟨k', hk2', hk0', hkB', hkK'⟩ := exists_clear S' fun x q hq => by
    rw [mem_rim_iff S' hΓ' (by simp [lift]), vertProj_lift]
    exact hc' x q hq
  let B := spaceMap (β.prodCongr (Homeomorph.refl ℝ))
  have hB : ∀ q z, B (lift q z) = lift (β q) z := fun q z => spaceMap_lift _ q z
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := exists_heightMaps (φ := S'.φ) (a := S.a) (b := S.b) (a' := S'.a)
    (b' := S'.b) (fun x => by
      have h := S.box x
      have h' := S'.box x
      exact ⟨h'.contDiff, h'.injOn, h'.det_ne_zero, h.continuous_over, h.continuous_under,
        h.over_neg_one, h.over_one, h.under_neg_one, h.under_one, h.signs⟩) S'.box S'.disjoint_box
  have hcor : ∀ s u : ℝ, |s| = 1 → u ∈ Icc (0 : ℝ) 1 → ((1 - u) * s, -(u * s)) ∈ cornerSegments :=
    fun s u hs hu => ⟨s, u, by rcases eq_or_eq_neg_of_abs_eq hs with h | h <;> simp [h], hu, rfl⟩
  have hA0 : ∀ p, vertProj p ∈ Γ' → A p = p := fun p hp => hA2 p fun x q hq hs he => by
    rw [he] at hp
    exact hs.ne (abs_sub_of_mem_cornerSegments ((hc' x q hq).1 hp))
  let G := (k.trans B).trans A
  have hG : ∀ p, G p = A (lift (β (vertProj (k p))) (k p 2)) := fun p => by
    rw [← hB, lift_vertProj]
    rfl
  have hGv : ∀ p, vertProj (G p) = β (vertProj (k p)) := fun p => by rw [hG, hA1, vertProj_lift]
  have hGΓ : ∀ q ∈ Γ, G (lift q 0) = lift (β q) 0 := fun q hq => by
    rw [hG, hk0 _ (by simp [lift]), vertProj_lift, hA0]
    · simp [lift]
    · rw [vertProj_lift, ← hβ]
      exact ⟨q, hq, rfl⟩
  have hGh : ∀ p, vertProj (G p) ∈ Γ' → G p 2 = p 2 := fun p hp => by
    rw [hGv] at hp
    rw [hG, hA0 _ (by rwa [vertProj_lift])]
    simp [lift, hk2]
  -- the bands
  set M := ⋃ x, band (S'.φ x) (S'.a x) (S'.b x) with hMdef
  have hM : ∀ q t, lift q t ∈ M → ∃ x, ∃ s ∈ Icc (-1 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
      q = S'.φ x ((1 - u) * s, -(u * s)) ∧ t = (1 - u) * S'.a x s + u * S'.b x (-s) ∧
      (q ∈ Γ' ↔ |s| = 1) := fun q t h => by
    obtain ⟨x, s, hs, u, hu, he⟩ := mem_iUnion.1 h
    have h1 := congrArg vertProj he
    have h2 := congrArg (fun p => p 2) he
    simp only [vertProj_lift] at h1
    refine ⟨x, s, hs, u, hu, h1, by simpa [lift] using h2, ?_⟩
    rw [h1, hc' x _ (model_mem_square hs hu)]
    refine ⟨fun h => ?_, fun h => hcor s u h hu⟩
    have := abs_sub_of_mem_cornerSegments h
    rwa [show ((1 - u) * s, -(u * s)).1 - ((1 - u) * s, -(u * s)).2 = s by ring] at this
  have hMΓ : ∀ q ∈ Γ', ∀ t, lift q t ∈ M → t = 0 := fun q hq t ht => by
    obtain ⟨x, s, hs, u, hu, -, rfl, h1⟩ := hM q t ht
    have h := S'.box x
    rcases eq_or_eq_neg_of_abs_eq (h1.1 hq) with rfl | rfl
    · rw [h.over_one, h.under_neg_one, mul_zero, mul_zero, add_zero]
    · rw [h.over_neg_one, neg_neg, h.under_one, mul_zero, mul_zero, add_zero]
  have hlow : ∀ j z, vertProj (G (S.Δ j z)) ∉ Γ' → ∀ t, lift (vertProj (G (S.Δ j z))) t ∈ M →
      G (S.Δ j z) 2 < t := fun j z hq t ht => by
    obtain ⟨x, s, hs, u, hu, he, rfl, h1⟩ := hM _ t ht
    have hs1 : s ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 ((abs_le.2 hs).lt_of_ne fun h => hq (h1.2 h))
    have he' : vertProj (k (S.Δ j z)) = S.φ x ((1 - u) * s, -(u * s)) :=
      β.injective (by rw [← hGv, he, hβφ x _ (model_mem_square hs hu)])
    have h2 := hkK x s hs1 u hu (k (S.Δ j z) 2) ⟨S.Δ j z, mem_iUnion.2 ⟨j, z, rfl⟩, by
      rw [← he', lift_vertProj]⟩
    have h3 := hA3 (S'.φ x ((1 - u) * s, -(u * s))) _ _ h2
    rw [hA4 x s hs u hu] at h3
    rw [hG, ← hGv, he]
    simpa [lift] using h3
  have hlow' : ∀ j z, vertProj (k' (S'.Δ j z)) ∉ Γ' → ∀ t, lift (vertProj (k' (S'.Δ j z))) t ∈ M →
      k' (S'.Δ j z) 2 < t := fun j z hq t ht => by
    obtain ⟨x, s, hs, u, hu, he, rfl, h1⟩ := hM _ t ht
    have hs1 : s ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 ((abs_le.2 hs).lt_of_ne fun h => hq (h1.2 h))
    exact hkK' x s hs1 u hu (k' (S'.Δ j z) 2) ⟨S'.Δ j z, mem_iUnion.2 ⟨j, z, rfl⟩, by
      rw [← he, lift_vertProj]⟩
  -- the function between the discs and the bands
  have hcomp : ∀ {m : ℕ} (S : LowerSystem ι m), IsCompact (⋃ j, range (S.Δ j)) := fun S =>
    isCompact_iUnion fun j => isCompact_range (S.isEmbedding j).continuous
  have hΓc : IsClosed Γ' := by
    have h1 : vertProj '' (⋃ j, S'.Δ j '' {z | ‖(z : ℂ)‖ = 1}) = Γ' := by
      rw [hΓ', image_image]
      simp [vertProj_lift]
    rw [← h1]
    refine (IsCompact.image (isCompact_iUnion fun j => ?_) continuous_vertProj).isClosed
    exact (isClosed_eq (by fun_prop) continuous_const).isCompact.image (S'.isEmbedding j).continuous
  have hGle : ∀ j z, vertProj (G (S.Δ j z)) ∈ Γ' → G (S.Δ j z) 2 ≤ 0 := fun j z h => by
    rw [hGh _ h]
    exact (S.rim j z).1
  have hmem : ∀ q t,
      (q, t) ∈ liftHomeo ⁻¹' (G '' (⋃ j, range (S.Δ j)) ∪ k' '' ⋃ j, range (S'.Δ j)) →
      (∃ j z, vertProj (G (S.Δ j z)) = q ∧ G (S.Δ j z) 2 = t) ∨
      ∃ j z, vertProj (k' (S'.Δ j z)) = q ∧ k' (S'.Δ j z) 2 = t := by
    rintro q t (⟨p, hp, he⟩ | ⟨p, hp, he⟩)
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp
      exact Or.inl ⟨j, z, by rw [he]; exact vertProj_lift q t, by rw [he]; simp [liftHomeo, lift]⟩
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr ⟨j, z, by rw [he]; exact vertProj_lift q t, by rw [he]; simp [liftHomeo, lift]⟩
  obtain ⟨ζ, hζc, hζ0, hζ⟩ := exists_separating hΓc
    (K := liftHomeo ⁻¹' (G '' (⋃ j, range (S.Δ j)) ∪ k' '' ⋃ j, range (S'.Δ j)))
    (M := liftHomeo ⁻¹' M)
    (liftHomeo.isCompact_preimage.2 (((hcomp S).image G.continuous).union
      ((hcomp S').image k'.continuous)))
    (liftHomeo.isCompact_preimage.2 (isCompact_iUnion fun x => (S'.box x).isCompact_band))
    (fun q hq t ht => by
      rcases hmem q t ht with ⟨j, z, rfl, rfl⟩ | ⟨j, z, rfl, rfl⟩
      · exact hGle j z hq
      · rw [hk2']
        exact (S'.rim j z).1)
    (fun q hq t ht => (hMΓ q hq t ht).ge)
    (fun q hq s t hs ht => by
      rcases hmem q s hs with ⟨j, z, rfl, rfl⟩ | ⟨j, z, rfl, rfl⟩
      · exact hlow j z hq t ht
      · exact hlow' j z hq t ht)
  obtain ⟨T, hT⟩ := exists_shear hζc
  obtain ⟨r1, r2⟩ := rim_shear S hΓ (X := G) hT hβ hGΓ (fun j z => hGh _) hζ0
    fun j z h => (hζ _ h).1 _ (Or.inl ⟨_, mem_iUnion.2 ⟨j, z, rfl⟩, (lift_vertProj _).symm⟩)
  obtain ⟨r1', r2'⟩ := rim_shear S' hΓ' (X := k') (γ := id) hT (image_id _)
    (fun q _ => hk0' _ (by simp [lift])) (fun j z _ => hk2' _) hζ0
    fun j z h => (hζ _ h).1 _ (Or.inr ⟨_, mem_iUnion.2 ⟨j, z, rfl⟩, (lift_vertProj _).symm⟩)
  obtain ⟨m1, m2⟩ := moved_discs S (G.trans T)
  obtain ⟨m1', m2'⟩ := moved_discs S' (k'.trans T)
  obtain ⟨u, hu0, hu⟩ :=
    exists_homeomorph_lowerDiscs m1 m1' m2 m2' r1 r1' (r2.trans r2'.symm)
  -- a point that is not below the function is fixed by the last three maps
  have hfix : ∀ q t, ζ q ≤ t → k' (lift q t) = lift q t →
      k'.symm (T.symm (u (T (lift q t)))) = lift q t := fun q t h h' => by
    rw [hu0 _ (by rw [hT]; simpa [lift] using h), T.symm_apply_apply, Homeomorph.symm_apply_eq, h']
  have hΓH : ∀ q ∈ Γ, k'.symm (T.symm (u (T (G (lift q 0))))) = lift (β q) 0 := fun q hq => by
    rw [hGΓ q hq]
    exact hfix _ _ (hζ0 _ (hβ ▸ ⟨q, hq, rfl⟩)).le (hk0' _ (by simp [lift]))
  have hBH : ∀ x, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      k'.symm (T.symm (u (T (G (lift (S.φ x ((1 - v) * s, -(v * s)))
        ((1 - v) * S.a x s + v * S.b x (-s))))))) =
      lift (S'.φ x ((1 - v) * s, -(v * s))) ((1 - v) * S'.a x s + v * S'.b x (-s)) :=
    fun x s hs v hv => by
      have h1 : G (lift (S.φ x ((1 - v) * s, -(v * s))) ((1 - v) * S.a x s + v * S.b x (-s))) =
          lift (S'.φ x ((1 - v) * s, -(v * s))) ((1 - v) * S'.a x s + v * S'.b x (-s)) := by
        rw [hG, hkB x _ ⟨s, hs, v, hv, rfl⟩, vertProj_lift, hβφ x _ (model_mem_square hs hv),
          ← hA4 x s hs v hv]
        simp [lift]
      rw [h1]
      have hb : lift (S'.φ x ((1 - v) * s, -(v * s))) ((1 - v) * S'.a x s + v * S'.b x (-s)) ∈
          band (S'.φ x) (S'.a x) (S'.b x) := ⟨s, hs, v, hv, rfl⟩
      refine hfix _ _ ?_ (hkB' x _ hb)
      by_cases hq : S'.φ x ((1 - v) * s, -(v * s)) ∈ Γ'
      · rw [hζ0 _ hq, hMΓ _ hq _ (mem_iUnion.2 ⟨x, hb⟩)]
      · exact ((hζ _ hq).2 _ (mem_iUnion.2 ⟨x, hb⟩)).le
  refine ⟨((G.trans T).trans u).trans (T.symm.trans k'.symm), ?_, hΓH, hBH⟩
  have himg : ∀ {m : ℕ} (S : LowerSystem ι m)
      (X : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      X '' (⋃ j, range (S.Δ j)) = ⋃ j, range fun z => X (S.Δ j z) := fun S X => by
    rw [image_iUnion]
    exact iUnion_congr fun j => (range_comp X (S.Δ j)).symm
  rw [LowerSystem.surface, LowerSystem.surface, image_union]
  congr 1
  · rw [← himg, ← himg] at hu
    have h1 : ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
        ((G.trans T).trans u).trans (T.symm.trans k'.symm) '' K =
          (k'.trans T).symm '' (u '' ((G.trans T) '' K)) := fun K => by
      rw [image_image, image_image]
      rfl
    rw [h1, hu]
    exact (k'.trans T).toEquiv.symm_image_image _
  · rw [image_iUnion]
    refine iUnion_congr fun x => Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, hs, v, hv, rfl⟩, rfl⟩
      exact ⟨s, hs, v, hv, hBH x s hs v hv⟩
    · rintro _ ⟨s, hs, v, hv, rfl⟩
      exact ⟨_, ⟨s, hs, v, hv, rfl⟩, hBH x s hs v hv⟩

end StatementNotions.StateSurfaceGuts

end
