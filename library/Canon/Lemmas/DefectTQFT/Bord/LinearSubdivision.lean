/-
Subdivisions on whose simplices a piecewise linear map is linear.
-/
import Canon.Lemmas.DefectTQFT.Bord.Rays
import Canon.Lemmas.DefectTQFT.Bord.Subdivision
import Canon.Lemmas.DefectTQFT.PL.InverseSelection
import Canon.Lemmas.SimplicialComplex.SignSubdivision

/-!
# Linearising a piecewise linear map on a complex

* `DefectTQFT.StratifiedComplex.of_single_eq_sum`: coordinates and determinant of vectors that
  combine to unit vectors.
* `DefectTQFT.StratifiedComplex.exists_complex_of_triangulation`: a triangulation of the
  realisation as a complex with the same strata.
* `DefectTQFT.StratifiedComplex.exists_linear_subdivision`: a continuous selection of finitely
  many affine maps on a complex is linear on the simplices of a subdivision with the same strata.
-/

open Set Finset Filter Topology

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {S : StratifiedComplex L c}

/-- Unit vectors that are combinations of as many vectors keep these on their coordinates. -/
theorem of_single_eq_sum {k : ℕ} {t : Finset ℕ} (ht : t.card = k)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.det ≠ 0) {x : Fin k → ℕ → ℝ}
    (h : ∀ i, (Pi.single (t.orderEmbOfFin ht i) 1 : ℕ → ℝ) = ∑ j, M i j • x j) :
    (∀ j, ∀ l ∉ t, x j l = 0) ∧ M.det * frameDet t ht x = 1 := by
  refine ⟨fun j l hl => ?_, ?_⟩
  · refine congrFun (Matrix.eq_zero_of_mulVec_eq_zero hM (v := fun j => x j l)
      (funext fun i => ?_)) j
    have := congrFun (h i) l
    rw [Pi.single_eq_of_ne (fun e : l = _ => hl (by rw [e]; exact Finset.orderEmbOfFin_mem t ht i)),
      Finset.sum_apply] at this
    simpa [Matrix.mulVec, dotProduct] using this.symm
  · rw [frameDet, ← Matrix.det_mul, show (M * Matrix.of fun a b => x a (t.orderEmbOfFin ht b)) =
      (1 : Matrix (Fin k) (Fin k) ℝ) from Matrix.ext fun i l => ?_, Matrix.det_one]
    have := congrFun (h i) (t.orderEmbOfFin ht l)
    rw [Finset.sum_apply] at this
    simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using this.symm

/-- A mean with positive weights of points has the union of their supports. -/
theorem support_sum_smul {ι : Type*} {σ : Finset ι} {μ : ι → ℝ} (hμ : ∀ i ∈ σ, 0 < μ i)
    {x : ι → ℕ → ℝ} (hx : ∀ i ∈ σ, x i ∈ S.points) :
    S.support (∑ i ∈ σ, μ i • x i) = σ.biUnion fun i => S.support (x i) := by
  ext l
  simp only [Finset.mem_biUnion, mem_support, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hμ i hi).le ((hx i hi).1 l)]
  refine ⟨fun ⟨hl, hne⟩ => ?_, fun ⟨i, hi, hl, hne⟩ => ⟨hl, fun h0 =>
    hne ((mul_eq_zero.1 (h0 i hi)).resolve_left (hμ i hi).ne')⟩⟩
  by_contra hno
  exact hne fun i hi => mul_eq_zero_of_right _ (by_contra fun hl' => hno ⟨i, hi, hl, hl'⟩)

/-- The orientation test of tuples in a complex: the sign of the stratum at their centroid times
their determinant there. -/
def centreVol (S : StratifiedComplex L c) (k : ℕ) (q : Fin k → ℕ → ℝ) : ℝ :=
  if hk : (S.support (∑ i, (k : ℝ)⁻¹ • q i)).card = k then
    (S.orient (S.support (∑ i, (k : ℝ)⁻¹ • q i)) : ℤ) * frameDet _ hk q
  else 0

/-- A triangulation of the realisation of a complex gives a complex with a chart onto it, linear
on simplices, with the same strata and orientations. -/
theorem exists_complex_of_triangulation (S : StratifiedComplex L c)
    [DecidableEq (ℕ → ℝ)] (K' : Geometry.SimplicialComplex ℝ (ℕ → ℝ)) (hK' : K'.faces.Finite)
    (hspace : K'.space = S.points) :
    ∃ (R : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (C : R.Space ≃ₜ S.Space),
      Set.InjOn g R.vertices ∧ (∀ s ∈ R.faces, s.image g ∈ K'.faces) ∧
      (∀ σ ∈ K'.faces, ∃ s ∈ R.faces, s.image g = σ) ∧
      (∀ x, (C x).1 = evalAt R g x) ∧ (∀ x, S.labelAt (C x) = R.labelAt x) ∧
      (∀ i ∈ R.vertices, g i ∈ S.points) ∧
      ∀ (s : Finset ℕ) (k : ℕ) (hs : s.card = k), R.IsTop s →
        ∃ (V : Finset ℕ) (hV : V.card = k), S.IsTop V ∧
          (∀ j, ∀ l ∉ V, g (s.orderEmbOfFin hs j) l = 0) ∧
          (∀ l ∈ V, ∃ j, g (s.orderEmbOfFin hs j) l ≠ 0) ∧
          0 < ((R.orient s : ℤ) : ℝ) * ((S.orient V : ℤ) : ℝ) *
            frameDet V hV (fun j => g (s.orderEmbOfFin hs j)) := by
  classical
  have hmemK : ∀ σ ∈ K'.faces, ∀ x ∈ σ, x ∈ S.points := fun σ hσ x hx =>
    hspace ▸ K'.subset_space hσ hx
  obtain ⟨R, g, C, hRg, hRf, hRon, hCe, hRor⟩ := exists_spaceChart_of_simplicialComplex
    (c := c) K' hK' (fun x => S.label (S.support x)) S.centreVol
    (fun k q W σ hσ hq hcard hW1 hW => by
      have hk : (0 : ℝ) < (k : ℝ)⁻¹ := by
        have := hcard ▸ (K'.nonempty_of_mem_faces hσ).card_pos
        positivity
      have hqp : ∀ i, q i ∈ S.points := fun i =>
        hmemK σ hσ _ (hq ▸ Finset.mem_image_of_mem q (Finset.mem_univ i))
      have hU : S.support (∑ i, (k : ℝ)⁻¹ • ∑ j, W i j • q j) =
          S.support (∑ i, (k : ℝ)⁻¹ • q i) := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul]
        rw [support_sum_smul (S := S) (fun j _ => Finset.sum_pos (fun i _ => mul_pos hk (hW i j))
          ⟨j, Finset.mem_univ j⟩) (fun j _ => hqp j),
          support_sum_smul (S := S) (fun _ _ => hk) fun j _ => hqp j]
      have key : ∀ V, V = S.support (∑ i, (k : ℝ)⁻¹ • q i) →
          (if hk : V.card = k then ((S.orient V : ℤ) : ℝ) *
            frameDet V hk (fun i => ∑ j, W i j • q j) else 0) = W.det * S.centreVol k q := by
        rintro V rfl
        rw [centreVol]
        split_ifs with h
        · rw [frameDet_sum_smul _ h q W, show Matrix.of W = W from rfl]
          ring
        · rw [mul_zero]
      exact key _ hU)
    (fun σ hσ => by
      have hne := K'.nonempty_of_mem_faces hσ
      have hk : (0 : ℝ) < (σ.card : ℝ)⁻¹ := by have := hne.card_pos; positivity
      let V := σ.biUnion fun x => S.support (id x)
      have hsupp : ∀ μ : (ℕ → ℝ) → ℝ, (∀ x ∈ σ, 0 < μ x) → S.support (∑ x ∈ σ, μ x • x) = V :=
        fun μ hμ => support_sum_smul hμ (hmemK σ hσ)
      have hVf : V ∈ S.faces := by
        have hmem : (∑ x ∈ σ, (σ.card : ℝ)⁻¹ • x) ∈ K'.space :=
          K'.convexHull_subset_space hσ ((convex_convexHull ℝ _).sum_mem (fun _ _ => hk.le)
            (by simp [hne.card_pos.ne']) fun x hx => subset_convexHull ℝ _ hx)
        rw [hspace] at hmem
        exact hsupp (fun _ => (σ.card : ℝ)⁻¹) (fun _ _ => hk) ▸ hmem.2.2.1
      have hind : ∀ {m : ℕ} (q : Fin m → ℕ → ℝ), Function.Injective q → (∀ a, q a ∈ σ) →
          LinearIndependent ℝ q ∧ ∀ a, ∀ l ∉ V, q a l = 0 := fun {m} q hq hqσ => by
        refine ⟨Fintype.linearIndependent_iff.2 fun a ha i => ?_, fun a l hl => ?_⟩
        · have h1 := congrArg (fun y : ℕ → ℝ => ∑ l ∈ S.vertexFinset, y l) ha
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Finset.sum_const_zero] at h1
          rw [Finset.sum_comm] at h1
          simp only [← Finset.mul_sum, fun j => (hmemK σ hσ _ (hqσ j)).2.2.2, mul_one] at h1
          exact affineIndependent_iff.1 ((K'.indep hσ).comp_embedding
            ⟨fun a => (⟨q a, hqσ a⟩ : σ), fun _ _ h => hq (congrArg Subtype.val h)⟩)
            Finset.univ a h1 ha i (Finset.mem_univ i)
        · exact by_contra fun h0 => hl (Finset.mem_biUnion.2 ⟨q a, hqσ a,
            mem_support.2 ⟨by_contra fun hlV => h0 ((hmemK σ hσ _ (hqσ a)).2.1 l hlV), h0⟩⟩)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hVf
      obtain ⟨hq0, hq0V⟩ := hind (fun a => (σ.equivFin.symm a).1)
        (Subtype.val_injective.comp σ.equivFin.symm.injective) fun a => (σ.equivFin.symm a).2
      have hcard := card_le_of_linearIndependent hq0V hq0
      have hx' := S.card_le hx
      refine ⟨x, by omega, fun μ hμ _ => by rw [hsupp μ hμ]; exact hx, fun htop q hq hqσ => ?_⟩
      have himg : Finset.univ.image q = σ := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.2 fun a _ => hqσ a)
        (by rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin])
      have hUV : S.support (∑ i, (σ.card : ℝ)⁻¹ • q i) = V := by
        rw [← hsupp (fun _ => (σ.card : ℝ)⁻¹) fun _ _ => hk]
        conv_rhs => enter [2]; rw [Finset.sum_congr himg.symm fun _ _ => rfl,
          Finset.sum_image fun a _ b _ h => hq h]
      have hVc : (S.support (∑ i, (σ.card : ℝ)⁻¹ • q i)).card = σ.card := by rw [hUV]; omega
      rw [centreVol, dif_pos hVc]
      refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) ?_
      exact frameDet_ne_zero hVc (by rw [hUV]; exact (hind q hq hqσ).2) (hind q hq hqσ).1)
  let H : R.Space ≃ₜ S.Space := C.toHomeomorph.trans (Homeomorph.setCongr hspace)
  have hvm : ∀ i ∈ R.vertices, g i ∈ S.points := fun i hi =>
    hmemK _ (hRf {i} hi) _ (by simp)
  refine ⟨R, g, H, hRg, hRf, hRon, hCe, fun x => (C.labelAt_eq x).symm, hvm, fun s k hs hT => ?_⟩
  set q := fun j => g (s.orderEmbOfFin hs j)
  have hvol := hRor s k hs hT
  by_cases hV : (S.support (∑ i, (k : ℝ)⁻¹ • q i)).card = k
  swap
  · rw [centreVol, dif_neg hV, mul_zero] at hvol
    exact absurd hvol (lt_irrefl _)
  rw [centreVol, dif_pos hV, ← mul_assoc] at hvol
  have hsf := hT.mem_faces
  have hk : 0 < k := hs ▸ (nonempty_of_mem_faces hsf).card_pos
  let xc : R.Space := ⟨fun i => if i ∈ s then (k : ℝ)⁻¹ else 0, mem_points_of_mem_faces hsf
    (fun i => by split_ifs <;> positivity) (fun i hi => if_neg hi)
    (by simp [hs, hk.ne'])⟩
  have hsupp : R.support xc.1 = s := by
    ext i
    rw [mem_support]
    simp only [xc, ne_eq, ite_eq_right_iff, inv_eq_zero, Nat.cast_eq_zero, hk.ne', imp_false,
      not_not, and_iff_right_iff_imp]
    exact fun hi => subset_vertexFinset hsf hi
  have hC : (C.toHomeomorph xc).1 = ∑ j, (k : ℝ)⁻¹ • q j := by
    rw [hCe, evalAt_eq_sum R g xc (subset_vertexFinset hsf) hsupp.le]
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ => by
      simp [xc, q, Finset.orderEmbOfFin_mem s hs j]
  obtain ⟨x, hx, hxc⟩ := id hT
  have hlab := C.labelAt_eq xc
  rw [labelAt, hsupp, hC, hx] at hlab
  have hqp : ∀ j ∈ (Finset.univ : Finset (Fin k)), q j ∈ S.points := fun j _ =>
    hvm _ (mem_vertices_of_mem hsf (Finset.orderEmbOfFin_mem s hs j))
  have hU := support_sum_smul (S := S) (σ := Finset.univ) (μ := fun _ : Fin k => (k : ℝ)⁻¹)
    (fun _ _ => by positivity) hqp
  refine ⟨_, hV, ⟨x, hlab.symm, by omega⟩, fun j l hl => ?_, fun l hl => ?_, hvol⟩
  · exact by_contra fun h0 => hl (hU ▸ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j,
      mem_support.2 ⟨by_contra fun hlV => h0 ((hqp j (Finset.mem_univ j)).2.1 l hlV), h0⟩⟩)
  · rw [hU, Finset.mem_biUnion] at hl
    obtain ⟨j, -, hj⟩ := hl
    exact ⟨j, (mem_support.1 hj).2⟩

/-- A subdivision of a complex with a chart onto it, linear on simplices, with the same strata and
orientations, on whose simplices a continuous selection of affine maps is linear. -/
theorem exists_linear_subdivision (S : StratifiedComplex L c) (f : S.Space → ℕ → ℝ)
    (hf : Continuous f) (F : Finset ℕ) (hF : ∀ z, ∀ k ∉ F, f z k = 0)
    (A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ))) (hA : ∀ z : S.Space, ∃ a ∈ A, f z = a z.1) :
    ∃ (R : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (C : R.Space ≃ₜ S.Space),
      (∀ x, (C x).1 = evalAt R g x) ∧ (∀ x, S.labelAt (C x) = R.labelAt x) ∧
      (∀ i ∈ R.vertices, g i ∈ S.points) ∧
      (∀ s ∈ R.faces, ∀ x : R.Space, R.support x.1 ⊆ s → ∀ F' : ℕ → ℕ → ℝ,
        (∀ i ∈ s, ∀ z : S.Space, z.1 = g i → f z = F' i) → f (C x) = ∑ i ∈ s, x.1 i • F' i) ∧
      ∀ (s : Finset ℕ) (k : ℕ) (hs : s.card = k), R.IsTop s →
        ∃ (V : Finset ℕ) (hV : V.card = k), S.IsTop V ∧
          (∀ j, ∀ l ∉ V, g (s.orderEmbOfFin hs j) l = 0) ∧
          (∀ l ∈ V, ∃ j, g (s.orderEmbOfFin hs j) l ≠ 0) ∧
          0 < ((R.orient s : ℤ) : ℝ) * ((S.orient V : ℤ) : ℝ) *
            frameDet V hV (fun j => g (s.orderEmbOfFin hs j)) := by
  classical
  let ℓ : ((((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) × ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ))) × ℕ) → (ℕ → ℝ) →ᵃ[ℝ] ℝ :=
    fun q => (LinearMap.proj q.2 : (ℕ → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (q.1.1 - q.1.2)
  obtain ⟨K', hK', hsp, -, hsign⟩ := S.realisation.exists_subdivision_sign_of_finite
    (finite_faces_realisation _) (L := ℓ '' ((A ×ˢ A) ×ˢ F : Finset _))
    ((Finset.finite_toSet _).image ℓ)
  obtain ⟨R, g, H, -, hRf, -, hH, hlab, hvm, htop⟩ :=
    exists_complex_of_triangulation S K' hK' (hsp.trans (space_realisation _))
  refine ⟨R, g, H, hH, hlab, hvm, fun s hs => ?_, htop⟩
  have hsV := subset_vertexFinset hs
  let D : Set (ℕ → ℝ) := {x | (∀ i ∈ s, 0 < x i) ∧ (∀ i ∉ s, x i = 0) ∧ ∑ i ∈ s, x i = 1}
  have hD : Convex ℝ D := by
    rintro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
    refine ⟨fun i hi => ?_, fun i hi => by simp [hx1 i hi, hy1 i hi],
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx2, hy2, hab]⟩
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by simpa using hab
      simpa using hy0 i hi
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx0 i hi)) (mul_nonneg hb (hy0 i hi).le)
  have : PreconnectedSpace D := Subtype.preconnectedSpace hD.isPreconnected
  let incl : D → R.Space := fun x => ⟨x.1, mem_points_of_mem_faces hs (fun i => by
    by_cases hi : i ∈ s
    exacts [(x.2.1 i hi).le, (x.2.2.1 i hi).ge]) x.2.2.1 x.2.2.2⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  have hsupp : ∀ x : D, R.support (incl x).1 ⊆ s := fun x i hi =>
    by_contra fun h0 => (mem_support.1 hi).2 (x.2.2.1 i h0)
  let π : (ℕ → ℝ) → F → ℝ := fun y k => y k.1
  have hπ : Continuous π := continuous_pi fun k => continuous_apply k.1
  have hval : ∀ (a : (ℕ → ℝ) →ᵃ[ℝ] ℝ) (x : R.Space), R.support x.1 ⊆ s →
      a (H x).1 = ∑ i ∈ s, x.1 i * a (g i) := fun a x hx => by
    rw [hH, evalAt_eq_sum R g x hsV hx, congrFun a.decomp _]
    simp only [Pi.add_apply, map_sum, map_smul, smul_eq_mul]
    conv_rhs => enter [2, i]; rw [congrFun a.decomp (g i), Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq_one R x hsV hx, one_mul]
  have hdich : ∀ a ∈ A, ∀ b ∈ A, ∀ x y : D, π (a (H (incl x)).1) = π (b (H (incl x)).1) →
      π (a (H (incl y)).1) = π (b (H (incl y)).1) := by
    intro a ha b hb x y hxy
    funext k
    let l := ℓ ((a, b), k.1)
    have hsum := hval l (incl x) (hsupp x)
    rw [show l (H (incl x)).1 = 0 from sub_eq_zero.2 (congrFun hxy k)] at hsum
    have hmem : ∀ i ∈ s, g i ∈ convexHull ℝ (s.image g : Set (ℕ → ℝ)) := fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem g hi))
    have hzero : ∀ i ∈ s, l (g i) = 0 := by
      rcases hsign _ (hRf s hs) l ⟨((a, b), k.1), Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_product.2 ⟨ha, hb⟩, k.2⟩), rfl⟩ with hnn | hnp
      · exact fun i hi => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
          mul_nonneg (x.2.1 j hj).le (hnn _ (hmem j hj))).1 hsum.symm i hi)).resolve_left
          (x.2.1 i hi).ne'
      · exact fun i hi => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun j hj =>
          mul_nonpos_of_nonneg_of_nonpos (x.2.1 j hj).le (hnp _ (hmem j hj))).1 hsum.symm
          i hi)).resolve_left (x.2.1 i hi).ne'
    refine sub_eq_zero.1 ?_
    show l (H (incl y)).1 = 0
    rw [hval l (incl y) (hsupp y), Finset.sum_eq_zero fun i hi => by rw [hzero i hi, mul_zero]]
  have hk : (0 : ℝ) < (s.card : ℝ)⁻¹ := by
    have := (nonempty_of_mem_faces hs).card_pos
    positivity
  let b₀ : D := ⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0,
    fun i hi => by simp only [if_pos hi]; exact hk, fun i hi => if_neg hi,
    by simp [(nonempty_of_mem_faces hs).card_pos.ne']⟩
  obtain ⟨a, ha, hab⟩ := hA (H (incl b₀))
  have hac : ∀ b : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ), Continuous fun x : R.Space => π (b (H x).1) :=
    fun b => hπ.comp ((continuous_affine_comp b).comp H.continuous)
  have hfc : Continuous fun x : R.Space => π (f (H x)) := hπ.comp (hf.comp H.continuous)
  have hfix : ∀ x : D, π (f (H (incl x))) = π (a (H (incl x)).1) :=
    eq_of_selection_of_preconnected A (fun b x => π (b (H (incl x)).1))
      (fun x => π (f (H (incl x)))) (hfc.comp hincl) (fun b _ => (hac b).comp hincl)
      (fun x => by
        obtain ⟨b, hb, hxb⟩ := hA (H (incl x))
        exact ⟨b, hb, congrArg π hxb⟩)
      hdich ha (congrArg π hab)
  -- pass to the closed simplex
  have hclosed : ∀ x : R.Space, R.support x.1 ⊆ s → π (f (H x)) = π (a (H x).1) := by
    intro x hx
    let t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
    have ht : ∀ m, 0 < t m ∧ t m < 1 := fun m => ⟨by positivity, by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith⟩
    have hxD : ∀ m, (1 - t m) • x.1 + t m • b₀.1 ∈ D := fun m => by
      refine ⟨fun i hi => add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [(ht m).2]) (x.2.1 i)) (mul_pos (ht m).1 (b₀.2.1 i hi)),
        fun i hi => by simp [eq_zero_of_support_subset x hx hi, b₀.2.2.1 i hi], ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_eq_one R x hsV hx, b₀.2.2.2]
      ring
    have hlim : Tendsto (fun m => incl ⟨_, hxD m⟩) atTop (𝓝 x) := by
      refine tendsto_subtype_rng.2 ?_
      have h0 : Tendsto t atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul_const x.1).add
        (h0.smul_const b₀.1)
      simpa using this
    exact tendsto_nhds_unique ((hfc.tendsto x).comp hlim)
      (((hac a).tendsto x).comp hlim |>.congr fun m => (hfix ⟨_, hxD m⟩).symm)
  intro x hx F' hF'
  funext k
  rw [Finset.sum_apply]
  have hvert : ∀ i ∈ s, ∃ y : R.Space, y.1 = Pi.single i 1 ∧ (H y).1 = g i ∧
      R.support y.1 ⊆ s := fun i hi => by
    have hmem : (Pi.single i 1 : ℕ → ℝ) ∈ R.points :=
      mem_points_of_mem_faces (s := {i}) (mem_vertices_of_mem hs hi)
        (fun j => by by_cases hji : j = i <;> simp [hji]) (fun j hj => by simp_all) (by simp)
    have hsub : R.support (Pi.single i 1 : ℕ → ℝ) ⊆ {i} := fun j hj => by
      by_contra hji
      exact (mem_support.1 hj).2 (Pi.single_eq_of_ne (by simpa using hji) _)
    refine ⟨⟨_, hmem⟩, rfl, ?_, hsub.trans (Finset.singleton_subset_iff.2 hi)⟩
    rw [hH, evalAt_eq_sum R g _ (Finset.singleton_subset_iff.2 (hsV hi)) hsub]
    simp
  by_cases hk : k ∈ F
  · have hclx := congrFun (hclosed x hx) ⟨k, hk⟩
    simp only [π] at hclx
    rw [hclx]
    refine (hval ((LinearMap.proj k : (ℕ → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp a) x hx).trans
      (Finset.sum_congr rfl fun i hi => ?_)
    obtain ⟨y, -, hy, hys⟩ := hvert i hi
    have hcly := congrFun (hclosed y hys) ⟨k, hk⟩
    simp only [π, hy, hF' i hi (H y) hy] at hcly
    rw [Pi.smul_apply, smul_eq_mul, hcly]
    rfl
  · rw [hF _ k hk, Finset.sum_eq_zero fun i hi => ?_]
    obtain ⟨y, -, hy, -⟩ := hvert i hi
    rw [Pi.smul_apply, ← hF' i hi (H y) hy, hF _ k hk, smul_zero]

end DefectTQFT.StratifiedComplex

end
