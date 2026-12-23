/-
The ball on a decorated sphere and its maps that come from linear charts.
-/
import Canon.Lemmas.DefectTQFT.Bord.BallEmbedding
import Canon.Lemmas.DefectTQFT.Bord.LinearCharts

/-!
# Balls on decorated complexes

The distance from the apex of the cone on a complex is the sum of the coordinates.  A homeomorphism
of complexes that is linear on simplices and keeps oriented strata extends to the cones.

## Main results

* `StratifiedComplex.mem_cone_iff`, `StratifiedComplex.isCompact_cone`
* `StratifiedComplex.exists_coneChart`: the cone of a linear chart.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

section

variable {S : StratifiedComplex L c} {J J' : Set ℝ} {y z : ℕ → ℝ}

/-- The distance from the apex is the sum of the coordinates. -/
theorem mem_cone_iff (hy : y ∈ S.cone J) : y ∈ S.cone J' ↔ ∑ v ∈ S.vertexFinset, y v ∈ J' := by
  have key (x : S.Space) (t : ℝ) : ∑ v ∈ S.vertexFinset, (t • x.1) v = t := by
    simp [← Finset.mul_sum, x.2.2.2.2]
  constructor
  · rintro ⟨x, t, ht, -, rfl⟩
    rwa [key]
  · obtain ⟨x, t, -, h0, rfl⟩ := hy
    rw [key]
    exact fun ht => ⟨x, t, ht, h0, rfl⟩

/-- Whether a point lies in the cone depends on the coordinates that do not vanish. -/
theorem mem_cone_of_ne_zero_iff (hy : y ∈ S.cone J) (h0 : ∀ v, 0 ≤ z v)
    (h : ∀ v, z v ≠ 0 ↔ y v ≠ 0) (hz : ∑ v ∈ S.vertexFinset, z v ∈ J') : z ∈ S.cone J' := by
  obtain ⟨x, t, -, ht, rfl⟩ := hy
  obtain rfl | ht := ht.eq_or_lt
  · have hz0 : z = 0 := funext fun v => not_not.1 fun hv => (h v).1 hv (by simp)
    rw [hz0] at hz ⊢
    exact ⟨x, 0, by simpa using hz, le_rfl, zero_smul _ _⟩
  have hx (v : ℕ) : z v ≠ 0 ↔ x.1 v ≠ 0 := by simp [h, ht.ne']
  have hs : S.support z = S.support x.1 := Finset.filter_congr fun v _ => hx v
  set σ := ∑ v ∈ S.vertexFinset, z v
  have hσ : 0 < σ := by
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
    exact Finset.sum_pos' (fun v _ => h0 v) ⟨v, (Finset.mem_filter.1 hv).1,
      (h0 v).lt_of_ne' ((hx v).2 (Finset.mem_filter.1 hv).2)⟩
  refine ⟨⟨σ⁻¹ • z, fun v => mul_nonneg (inv_pos.2 hσ).le (h0 v), fun v hv => ?_, ?_, ?_⟩, σ, hz,
    hσ.le, smul_inv_smul₀ hσ.ne' z⟩
  · rw [Pi.smul_apply, not_not.1 fun hne => (hx v).1 hne (x.2.2.1 v hv), smul_zero]
  · have : S.support (σ⁻¹ • z) = S.support z := Finset.filter_congr fun v _ => by simp [hσ.ne']
    exact this.trans hs ▸ x.2.2.2.1
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hσ.ne'

end

/-- The closed ball is compact. -/
theorem isCompact_cone (K : StratifiedComplex L c) (R : ℝ) : IsCompact (K.cone (Iic R)) := by
  have : K.cone (Iic R) = (fun q : ℝ × K.Space => q.1 • q.2.1) '' (Icc 0 R ×ˢ univ) := by
    ext y
    simp only [cone, mem_ofPred_eq, mem_Iic, mem_image, mem_prod, mem_Icc, mem_univ, and_true,
      Prod.exists]
    exact ⟨fun ⟨x, t, h1, h0, h⟩ => ⟨t, x, ⟨h0, h1⟩, h⟩,
      fun ⟨t, x, ⟨h0, h1⟩, h⟩ => ⟨x, t, h1, h0, h⟩⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_univ).image
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

variable {K S : StratifiedComplex L (c + 1)} {g : ℕ → ℕ → ℝ} {C : K.Space ≃ₜ S.Space}

/-- A continuous injective map of cones that keeps the distance from the apex is an embedding. -/
theorem isEmbedding_of_sum_eq {J : Set ℝ} {A : (ℕ → ℝ) → ℕ → ℝ} (hA : Continuous A)
    (hi : InjOn A (K.cone univ)) (hs : ∀ y ∈ K.cone univ,
      ∑ v ∈ S.vertexFinset, A y v = ∑ v ∈ K.vertexFinset, y v)
    {u : K.cone J → S.cone J} (hu : ∀ y, (u y).1 = A y.1) : IsEmbedding u := by
  have hJ {y : ℕ → ℝ} {J : Set ℝ} (hy : y ∈ K.cone J) : y ∈ K.cone univ :=
    (mem_cone_iff hy).2 trivial
  have hc : Continuous u := IsInducing.subtypeVal.continuous_iff.2 <| by
    rw [show Subtype.val ∘ u = A ∘ Subtype.val from funext hu]
    exact hA.comp continuous_subtype_val
  have hsum : Continuous fun y : ℕ → ℝ => ∑ v ∈ S.vertexFinset, y v :=
    continuous_finsetSum _ fun v _ => continuous_apply v
  refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm (hc.tendsto x).le_comap
    (le_iff_ultrafilter.2 fun 𝒰 h => ?_), fun x y h => Subtype.ext (hi (hJ x.2) (hJ y.2) ?_)⟩
  · have h1 : Tendsto (fun y : K.cone J => A y.1) 𝒰 (𝓝 (A x.1)) := by
      have := (continuous_subtype_val.tendsto (u x)).comp (tendsto_iff_comap.2 h)
      rw [hu] at this
      exact this.congr fun y => hu y
    have h2 : ∀ᶠ y : K.cone J in 𝒰, y.1 ∈ K.cone (Iic (∑ v ∈ K.vertexFinset, x.1 v + 1)) := by
      filter_upwards [((hsum.tendsto _).comp h1).eventually (gt_mem_nhds (lt_add_one _))]
        with y hy
      rw [mem_cone_iff y.2, ← hs _ (hJ y.2), ← hs _ (hJ x.2)]
      exact hy.le
    obtain ⟨y, hy, h3⟩ := (isCompact_cone K _).ultrafilter_le_nhds (𝒰.map Subtype.val)
      (le_principal_iff.2 h2)
    have h4 : Tendsto (fun y : K.cone J => y.1) 𝒰 (𝓝 y) := h3
    rw [hi (hJ hy) (hJ x.2) (tendsto_nhds_unique ((hA.tendsto y).comp h4) h1)] at h4
    exact tendsto_subtype_rng.2 h4
  · rw [← hu, ← hu, h]

/-- A last point that has one further coordinate alone does not change the determinant. -/
theorem frameDet_insert_of_single {k : ℕ} {t : Finset ℕ} (ht : t.card = k) {b : ℕ}
    (hb : ∀ w ∈ t, w < b) (ht' : (insert b t).card = k + 1) {p : Fin (k + 1) → ℕ → ℝ}
    (h0 : ∀ l ∈ t, p (Fin.last k) l = 0) (h1 : p (Fin.last k) b = 1) :
    frameDet (insert b t) ht' p = frameDet t ht fun i => p i.castSucc := by
  rw [frameDet, frameDet, orderEmbOfFin_insert ht hb, Matrix.det_succ_row _ (Fin.last k),
    Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => ?_]
  · simp only [Matrix.of_apply, Fin.snoc_last, h1, zero_add, mul_one]
    rw [Even.neg_one_pow (by simp), one_mul]
    congr 1
    ext i j
    simp
  · simp [h0 _ (Finset.orderEmbOfFin_mem t ht j)]

theorem val_coneCoordinates {J : Set ℝ} (y : S.cone J) :
    (S.coneCoordinates J).val y = y.1 + Pi.single S.nextVertex 1 := by
  change Function.update y.1 S.nextVertex 1 = _
  rw [Pi.update_eq_sub_add_single, eq_zero_of_mem_cone y.2 S.nextVertex_notMem, Pi.single_zero,
    sub_zero]

/-- A simplex of the cone of full dimension is the cone on a top simplex. -/
theorem eq_insert_of_coneCoordinates {J : Set ℝ} {y : S.cone J} {s : Finset ℕ}
    (hs : ∀ v, (S.coneCoordinates J).val y v ≠ 0 ↔ v ∈ s) :
    s = insert S.nextVertex (S.support y.1) := by
  ext v
  rw [← hs, Finset.mem_insert]
  change Function.update y.1 S.nextVertex 1 v ≠ 0 ↔ _
  by_cases hv : v = S.nextVertex
  · simp [hv]
  · rw [Function.update_of_ne hv, or_iff_right hv]
    exact ⟨fun h => mem_support.2 ⟨not_not.1 fun h' => h (eq_zero_of_mem_cone y.2 h'), h⟩,
      fun h => (mem_support.1 h).2⟩

/-- **The cone of a linear chart.** -/
theorem exists_coneChart (H : IsLinearChart K S g C) (J : Set ℝ) :
    ∃ u : K.cone J ≃ₜ S.cone J, (∀ y, (u y).1 = ∑ v ∈ K.vertexFinset, y.1 v • g v) ∧
      (K.coneCoordinates J).IsStratifiedEmbedding (S.coneCoordinates J) u := by
  classical
  let A (y : ℕ → ℝ) : ℕ → ℝ := ∑ v ∈ K.vertexFinset, y v • g v
  have hAx (x : K.Space) (t : ℝ) : A (t • x.1) = t • (C x).1 := by
    simp only [A, H.eval, evalAt, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
  have hA : Continuous A := continuous_finsetSum _ fun v _ =>
    (continuous_apply v).smul continuous_const
  have hmem {y : ℕ → ℝ} (hy : y ∈ K.cone J) : A y ∈ S.cone J := by
    obtain ⟨x, t, ht, h0, rfl⟩ := hy
    exact ⟨C x, t, ht, h0, (hAx x t).symm⟩
  have hsm (T : StratifiedComplex L (c + 1)) (x : T.Space) (t : ℝ) :
      ∑ v ∈ T.vertexFinset, (t • x.1) v = t := by
    simp [← Finset.mul_sum, x.2.2.2.2]
  have hi : InjOn A (K.cone univ) := by
    rintro _ ⟨x, t, -, h0, rfl⟩ _ ⟨x', t', -, h0', rfl⟩ h
    simp only [hAx] at h
    obtain rfl : t = t' := by rw [← hsm S (C x) t, h, hsm]
    obtain rfl | ht := h0.eq_or_lt
    · simp
    rw [C.injective (Subtype.ext (smul_right_injective _ ht.ne' h))]
  let u (y : K.cone J) : S.cone J := ⟨A y.1, hmem y.2⟩
  have hu : IsEmbedding u := isEmbedding_of_sum_eq hA hi (fun y hy => by
    obtain ⟨x, t, -, -, rfl⟩ := hy
    rw [hAx, hsm, hsm]) fun y => rfl
  have hs : Function.Surjective u := fun y => by
    obtain ⟨x, t, ht, h0, hy⟩ := y.2
    exact ⟨⟨_, C.symm x, t, ht, h0, rfl⟩, Subtype.ext (by
      simp only [u, hAx, C.apply_symm_apply, hy])⟩
  refine ⟨hu.toHomeomorphOfSurjective hs, fun y => rfl,
    show (K.coneCoordinates J).IsStratifiedEmbedding (S.coneCoordinates J) u from ⟨hu, ?_, ?_⟩⟩
  · have hg {v : ℕ} (hv : v ∈ K.vertexFinset) : g v ∈ S.points :=
      H.mem_points (mem_vertexFinset.1 hv)
    have hN : K.nextVertex ∉ K.vertexFinset := K.nextVertex_notMem
    have hl (y : K.cone J) : S.label (S.support (u y).1) = K.label (K.support y.1) := by
      obtain ⟨x, t, -, h0, hy⟩ := y.2
      rw [show (u y).1 = t • (C x).1 from (congrArg A hy).symm.trans (hAx x t), ← hy]
      obtain rfl | ht := h0.eq_or_lt
      · have h (T : StratifiedComplex L (c + 1)) (x : T.Space) : T.support ((0 : ℝ) • x.1) = ∅ := by
          simp [support]
        rw [h K x, h S, K.label_empty, S.label_empty]
      · have h (T : StratifiedComplex L (c + 1)) (x : T.Space) :
            T.support (t • x.1) = T.support x.1 := Finset.filter_congr fun v _ => by simp [ht.ne']
        rw [h K x, h S]
        exact H.labelAt_eq x
    refine Coordinates.keepsAt_of_linear
      (g := Function.update g K.nextVertex (Pi.single S.nextVertex 1)) (fun y => ?_) hl
      fun k s t hs ht y σ hys hyt hσ hk h0 => ?_
    · change _ = ∑ v ∈ insert K.nextVertex K.vertexFinset, _
      rw [val_coneCoordinates, val_coneCoordinates, Finset.sum_insert hN, Function.update_self,
        Finset.sum_congr rfl fun v hv => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hN), Pi.add_apply,
            Pi.single_eq_of_ne (ne_of_mem_of_not_mem hv hN), add_zero], Pi.add_apply,
        eq_zero_of_mem_cone y.2 hN, Pi.single_eq_same, zero_add, one_smul, add_comm]
    · obtain rfl := eq_insert_of_coneCoordinates hys
      obtain rfl := eq_insert_of_coneCoordinates hyt
      have hlt (T : StratifiedComplex L (c + 1)) (z : ℕ → ℝ) :
          ∀ w ∈ T.support z, w < T.nextVertex := fun w hw => lt_nextVertex (mem_support.1 hw).1
      have hcard (T : StratifiedComplex L (c + 1)) (z : ℕ → ℝ) :
          (insert T.nextVertex (T.support z)).card = (T.support z).card + 1 :=
        Finset.card_insert_of_notMem fun h => (hlt T _ _ h).false
      obtain rfl : k = (K.support y.1).card + 1 := hs.symm.trans (hcard K _)
      have ht' : (S.support (u y).1).card = (K.support y.1).card :=
        Nat.succ_injective ((hcard S _).symm.trans ht)
      have hdet : frameDet _ ht (fun j => Function.update g K.nextVertex (Pi.single S.nextVertex 1)
          ((insert K.nextVertex (K.support y.1)).orderEmbOfFin hs j)) =
          frameDet _ ht' fun j => g ((K.support y.1).orderEmbOfFin rfl j) := by
        rw [orderEmbOfFin_insert rfl (hlt K y.1), frameDet_insert_of_single ht' (hlt S _) ht
          (fun l hl => ?_) (by simp)]
        · refine congrArg _ (funext fun j => ?_)
          rw [Fin.snoc_castSucc, Function.update_of_ne
            (hlt K y.1 _ (Finset.orderEmbOfFin_mem _ _ _)).ne]
        · rw [Fin.snoc_last, Function.update_self, Pi.single_eq_of_ne (hlt S _ l hl).ne]
      rw [hdet] at h0 ⊢
      have h1 := H.orient_pos _ _ _ rfl ht' ⟨σ, hσ, by omega⟩ ⟨σ, (hl y).trans hσ, by omega⟩
        (fun j l hl' => ?_) h0
      · change 0 < (((-K.orient ((insert K.nextVertex (K.support y.1)).erase K.nextVertex) :
          ℤˣ) : ℤ) : ℝ) * (((-S.orient ((insert S.nextVertex (S.support (u y).1)).erase
          S.nextVertex) : ℤˣ) : ℤ) : ℝ) * _
        rw [Finset.erase_insert fun h => (hlt K _ _ h).false,
          Finset.erase_insert fun h => (hlt S _ _ h).false]
        push_cast
        rwa [neg_mul_neg]
      · have h2 : ∑ v ∈ K.vertexFinset, y.1 v * g v l = 0 := by
          simpa [u, A] using not_not.1 fun h => hl' (mem_support.2
            ⟨not_not.1 fun h' => h (eq_zero_of_mem_cone (u y).2 h'), h⟩)
        obtain ⟨hv, hv'⟩ := mem_support.1 (Finset.orderEmbOfFin_mem (K.support y.1) rfl j)
        exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
          mul_nonneg (nonneg_of_mem_cone y.2 v) ((hg hv).1 l)).1 h2 _ hv)).resolve_left hv'
  · have key (t : Finset ℕ) : ∃ B : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ, t ∈ K.faces →
        ∀ x : K.Space, K.support x.1 = t → B (C x).1 = x.1 := by
      by_cases ht : t ∈ K.faces
      · obtain ⟨a, ha⟩ := exists_affine_inverse H.injective_evalAt ht
        refine ⟨a.linear + (∑ v ∈ S.vertexFinset, (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ)).smulRight
          (a 0), fun _ x hx => ?_⟩
        rw [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.sum_apply]
        simp only [LinearMap.proj_apply]
        rw [(C x).2.2.2.2, one_smul, ← ha x hx.subset, ← H.eval]
        exact (congrFun a.decomp _).symm
      · exact ⟨0, fun h => absurd h ht⟩
    choose B hB using key
    refine fun y => ⟨univ, univ_mem, K.vertexFinset.powerset.image fun t => (B t).toAffineMap +
      AffineMap.const ℝ (ℕ → ℝ) (Pi.single K.nextVertex 1 - B t (Pi.single S.nextVertex 1)),
      fun y _ => ?_⟩
    obtain ⟨x, t, -, -, hy⟩ := y.2
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_powerset.2 fun v hv => (mem_support.1 hv).1 :
      K.support x.1 ∈ _), ?_⟩
    have h : B (K.support x.1) (u y).1 = y.1 := by
      rw [show (u y).1 = t • (C x).1 from (congrArg A hy).symm.trans (hAx x t), map_smul,
        hB _ x.2.2.2.1 x rfl, hy]
    simp [val_coneCoordinates, h]

end DefectTQFT.StratifiedComplex
