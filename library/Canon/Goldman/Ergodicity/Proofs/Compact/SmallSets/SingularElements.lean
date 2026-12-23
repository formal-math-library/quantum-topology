/-
Singular elements of a compact Lie group have codimension at least three.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmallSets.SingularVectors
import Canon.Lemmas.Goldman.Ergodicity.SlicePieces

/-!
# Singular elements

An element of a compact Lie group is singular when two non-commuting vectors of the Lie algebra are
fixed by it, that is when it is not regular.  Near a singular `g` every element is conjugate to
`g * exp w` with `w` fixed by `g`, and such an element is singular only if `w` is a singular vector
of the fixed subalgebra.  So the singular elements are covered by countably many continuously
differentiable images of a space of dimension `dim G - 3`.

## Main results

* `Goldman.CompactErgodicity.exists_cover_singularElements`: the cover.
-/

open Filter Function Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

open LieGroup LieGroup.ChartCalculus

section Representation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] {φ : G →* A} (hφ : Continuous φ) (hinj : Injective φ)

include hφ in
/-- A left inverse of the differential of a representation separates the elements near `1`. -/
theorem exists_nhds_one_injOn {L : A →L[ℝ] E} (hL : ∀ u : E, L (repDeriv φ u) = u) :
    ∃ U ∈ 𝓝 (1 : G), InjOn (fun k => L (φ k)) U := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set o := origin 𝓘(ℝ, E) G
  have ho := mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
  have hf : ContDiffAt ℝ 1 (fun a => L (φ (param 𝓘(ℝ, E) G a))) o :=
    (L.contDiff.contDiffAt.comp o ((contDiffOn_rep_param hφ).contDiffAt
      ((isOpen_extChartAt_target 1).mem_nhds ho))).of_le (WithTop.coe_le_coe.2 le_top)
  have hf' : HasFDerivAt (fun a => L (φ (param 𝓘(ℝ, E) G a)))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) o :=
    (L.hasFDerivAt.comp o (hasFDerivAt_rep_param hφ)).congr_fderiv
      (ContinuousLinearMap.ext fun u => hL u)
  obtain ⟨N, hN, hNo, hoN⟩ := eventually_nhds_iff.1
    (hf.hasStrictFDerivAt' hf' one_ne_zero).eventually_left_inverse
  refine ⟨(extChartAt 𝓘(ℝ, E) (1 : G)).source ∩ chart 𝓘(ℝ, E) G ⁻¹' N,
    inter_mem (extChartAt_source_mem_nhds 1)
      ((continuousAt_extChartAt 1).preimage_mem_nhds (hNo.mem_nhds hoN)), ?_⟩
  rintro a ⟨ha, haN⟩ b ⟨hb, hbN⟩ hab
  have hl : ∀ {k : G}, k ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source →
      param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G k) = k := fun hk =>
    (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hk
  have h1 := hN _ haN
  have h2 := hN _ hbN
  rw [hl ha, show L (φ a) = L (φ b) from hab] at h1
  rw [hl hb] at h2
  rw [← hl ha, ← hl hb, ← h1, h2]

variable {ex : E → G} (hex : ∀ v, φ (ex v) = NormedSpace.exp (repDeriv φ v))
  (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

include hφ hinj hex hexs hex0 hB hpos in
/-- **The local step.** The singular elements near a singular element are covered by countably many
continuously differentiable images of a space of dimension `dim G - 3`. -/
theorem exists_local_cover_singularElements {g : G}
    (hg : ∃ x y, chartAd 𝓘(ℝ, E) g x = x ∧ chartAd 𝓘(ℝ, E) g y = y ∧
      structureForm 𝓘(ℝ, E) G x y ≠ 0) :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E - 3)) → G)
      (D : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 3)))),
      (∀ i, IsOpen (D i) ∧ ContMDiffOn
        𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 3))) 𝓘(ℝ, E) 1 (f i) (D i)) ∧
      ∃ O ∈ 𝓝 g, ∀ h ∈ O, (∃ x y, chartAd 𝓘(ℝ, E) h x = x ∧ chartAd 𝓘(ℝ, E) h y = y ∧
        structureForm 𝓘(ℝ, E) G x y ≠ 0) → h ∈ ⋃ i, f i '' D i := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set R := repDeriv (E := E) φ
  set β := structureForm 𝓘(ℝ, E) G with hβ
  have hAd : ∀ (a b : G) (x : E), chartAd 𝓘(ℝ, E) (a * b) x =
      chartAd 𝓘(ℝ, E) a (chartAd 𝓘(ℝ, E) b x) := fun a b x => by rw [chartAd_mul]; rfl
  have hinv' : ∀ (a : G) (x : E), chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a⁻¹ x = x := by
    intro a x h
    conv_lhs => rw [← h, ← hAd, inv_mul_cancel, chartAd_one, ContinuousLinearMap.id_apply]
  -- the fixed subalgebra and its complement
  set z : Submodule ℝ E :=
    LinearMap.ker ((chartAd 𝓘(ℝ, E) g).toLinearMap - LinearMap.id) with hzdef
  have hmz : ∀ x, x ∈ z ↔ chartAd 𝓘(ℝ, E) g x = x := fun x => by
    simp [hzdef, sub_eq_zero]
  let T : E →ₗ[ℝ] E := (chartAd 𝓘(ℝ, E) g⁻¹).toLinearMap - LinearMap.id
  have hTz : LinearMap.ker T = z := by
    ext x
    simp only [T, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hmz,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun h => by simpa using hinv' _ _ h, hinv' g x⟩
  set m := LinearMap.range T
  have hdim : finrank ℝ m + finrank ℝ z = finrank ℝ E :=
    hTz ▸ T.finrank_range_add_finrank_ker
  have hdisj : ∀ x ∈ m, x ∈ z → x = 0 := by
    rintro _ ⟨y, rfl⟩ hx
    by_contra hne
    refine (hpos _ hne).ne' ?_
    change Bc (T y) (chartAd 𝓘(ℝ, E) g⁻¹ y - y) = 0
    rw [map_sub, sub_eq_zero]
    conv_lhs => rw [← hB g, (hmz _).1 hx, chartAd_apply_inv]
  have hclosed : ∀ x ∈ z, ∀ y ∈ z, β x y ∈ z := fun x hx y hy => (hmz _).2 <| by
    rw [hβ, chartAd_structureForm, (hmz x).1 hx, (hmz y).1 hy]
  obtain ⟨ex', hex', -, -, -, -, hcomm, -⟩ := exists_smooth_exponential (E := E) hφ hinj
  obtain rfl : ex = ex' := funext fun v => hinj (by rw [hex, hex'])
  have hgc : ∀ w ∈ z, Commute g (ex w) := fun w hw => hcomm g w ((hmz w).1 hw)
  have hpres : ∀ v ∈ z, ∀ x ∈ z, chartAd 𝓘(ℝ, E) (ex v) x ∈ z := fun v hv x hx => (hmz _).2 <| by
    rw [← hAd, (hgc v hv).eq, hAd, (hmz x).1 hx]
  have hz3 : 3 ≤ finrank ℝ z := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hg
    simpa using finrank_center_add_three_le Bc hB hpos (c := ⊥) hclosed bot_le
      (fun e he a _ => by rw [(Submodule.mem_bot ℝ).1 he, map_zero]) ((hmz x).2 hx) ((hmz y).2 hy)
      hxy
  -- the parametrisation of a neighbourhood
  obtain ⟨L, hL⟩ := R.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
  have hLR : ∀ u, Lc (R u) = u := fun u => LinearMap.congr_fun hL u
  obtain ⟨U, hU, hUinj⟩ := exists_nhds_one_injOn hφ (L := Lc) hLR
  let fs := m.subtypeL.comp (ContinuousLinearMap.fst ℝ m z)
  let sn := z.subtypeL.comp (ContinuousLinearMap.snd ℝ m z)
  let Φ : m × z → G := fun p => ex (p.1 : E) * g * ex (p.2 : E) * (ex (p.1 : E))⁻¹
  have hF : (fun p => Lc (φ (g⁻¹ * Φ p))) = fun p => Lc (φ g⁻¹ * NormedSpace.exp (R (fs p)) *
      φ g * NormedSpace.exp (R (sn p)) * NormedSpace.exp (-R (fs p))) := funext fun p => by
    simp [Φ, fs, sn, map_mul, hex, map_inv_expMap hex, mul_assoc, R]
  have he : ∀ S : m × z →L[ℝ] A, HasStrictFDerivAt (fun p => NormedSpace.exp (S p)) S 0 := fun S =>
    ((show HasStrictFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) (S 0) by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero).comp (0 : m × z)
        S.hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun p => rfl)
  let F' : m × z →L[ℝ] E := (chartAd 𝓘(ℝ, E) g⁻¹).comp fs + sn - fs
  have hd : HasStrictFDerivAt (fun p => Lc (φ (g⁻¹ * Φ p))) F' 0 := by
    have h := Lc.hasStrictFDerivAt.comp (0 : m × z)
      (((((hasStrictFDerivAt_const (φ g⁻¹) (0 : m × z)).mul' (he (R.comp fs))).mul'
        (hasStrictFDerivAt_const (φ g) _)).mul' (he (R.comp sn))).mul' (he (-(R.comp fs))))
    rw [hF]
    refine (h.congr_fderiv (ContinuousLinearMap.ext fun p => ?_))
    change Lc _ = F' p
    rw [← hLR (F' p)]
    refine congrArg Lc ?_
    have hgg : φ g⁻¹ * φ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp [F', hgg, repDeriv_chartAd hφ, R]
    abel
  have hsurj : LinearMap.range F'.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_prod, hdim])).1 ((injective_iff_map_eq_zero _).2 fun ⟨v, w⟩ h => ?_)
    have h0 : T v + (w : E) = 0 := by
      rw [← show F' (v, w) = T v + (w : E) by simp [F', T, fs, sn]; abel]; exact h
    have hv' : T v = 0 := hdisj _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left h0]; exact z.neg_mem w.2)
    have hw : (w : E) = 0 := by simpa [hv'] using h0
    have hv : (v : E) = 0 := hdisj _ v.2 (hTz ▸ LinearMap.mem_ker.2 hv')
    exact Prod.ext (Subtype.ext hv) (Subtype.ext hw)
  -- a small `w` for which `g * ex w` fixes no vector of `m` and only commuting vectors of `z`
  obtain ⟨K, hK⟩ := (((chartAd 𝓘(ℝ, E) g).toLinearMap - LinearMap.id).domRestrict m
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v hv =>
      Subtype.ext (hdisj v v.2 (LinearMap.mem_ker.2 hv)))
  let Kc : E →L[ℝ] m := LinearMap.toContinuousLinearMap K
  let Q : G → m →L[ℝ] m := fun k => Kc.comp ((chartAd 𝓘(ℝ, E) k).comp m.subtypeL - m.subtypeL)
  have hQc : Continuous Q := by
    have := continuous_chartAd (E := E) (G := G)
    fun_prop
  have hexw : Continuous fun p : m × z => g * ex (p.2 : E) :=
    continuous_const.mul (hexs.continuous.comp sn.continuous)
  have hN₁ : ∀ᶠ p : m × z in 𝓝 0, IsUnit (Q (g * ex (p.2 : E))) := by
    have hopen : IsOpen {S : m →L[ℝ] m | IsUnit S} := Units.isOpen (R := m →L[ℝ] m)
    refine ((hopen.preimage hQc).preimage hexw).mem_nhds ?_
    change IsUnit (Q (g * ex ((0 : z) : E)))
    rw [ZeroMemClass.coe_zero, hex0, mul_one,
      show Q g = 1 from ContinuousLinearMap.ext fun v => LinearMap.congr_fun hK v]
    exact isUnit_one
  have hN₂ : ∀ᶠ p : m × z in 𝓝 0,
      ∀ x, chartAd 𝓘(ℝ, E) (ex (p.2 : E)) x = x → β (p.2 : E) x = 0 :=
    (sn.continuous.tendsto' 0 0 (map_zero _)).eventually
      (eventually_bracket_eq_zero_of_chartAd_expMap_eq hφ hinj hex)
  have hΦc : Continuous Φ := (((hexs.continuous.comp fs.continuous).mul continuous_const).mul
    (hexs.continuous.comp sn.continuous)).mul (hexs.continuous.comp fs.continuous).inv
  have hΦ0 : Φ 0 = g := by simp [Φ, hex0]
  have hN₃ : ∀ᶠ p in 𝓝 0, g⁻¹ * Φ p ∈ U :=
    ((continuous_const.mul hΦc).tendsto' 0 1 (by
      change g⁻¹ * Φ 0 = 1
      rw [hΦ0, inv_mul_cancel])).eventually hU
  have himg := image_mem_map (m := fun p => Lc (φ (g⁻¹ * Φ p))) ((hN₁.and hN₂).and hN₃)
  rw [hd.map_nhds_eq_of_surj hsurj, hΦ0, inv_mul_cancel] at himg
  have hgi : Tendsto (fun h : G => g⁻¹ * h) (𝓝 g) (𝓝 1) :=
    (continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)
  have hO := inter_mem (hgi.eventually hU)
    (((Lc.continuous.comp hφ).tendsto 1).comp hgi himg)
  -- the cover
  obtain ⟨f, D, hfD, hcov⟩ :=
    exists_cover_singularVectors hφ hinj hex Bc hB hpos z hclosed hpres
  obtain ⟨P, hP⟩ := exists_clm_surjective (m × EuclideanSpace ℝ (Fin (finrank ℝ z - 3)))
    (k := finrank ℝ E - 3) (by rw [finrank_prod, finrank_euclideanSpace_fin]; omega)
  refine ⟨fun i q => ex ((P q).1 : E) * g * ex (f i (P q).2) * (ex ((P q).1 : E))⁻¹,
    fun i => P ⁻¹' (univ ×ˢ D i), fun i => ⟨(isOpen_univ.prod (hfD i).1).preimage P.continuous, ?_⟩,
    _, hO, fun h hh hsing => ?_⟩
  · have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
    have h1 := hexs.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)
    have hv := h1.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2
      (m.subtypeL.contDiff.comp (contDiff_fst.comp P.contDiff)).contDiffOn)
      (s := P ⁻¹' (univ ×ˢ D i))
    have hw := h1.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2 ((hfD i).2.comp
      (contDiff_snd.comp P.contDiff).contDiffOn
      (s := P ⁻¹' (univ ×ˢ D i)) fun q hq => hq.2))
    exact ((hv.mul contMDiffOn_const).mul hw).mul hv.inv
  · obtain ⟨hhU, hhF⟩ := hh
    obtain ⟨p, ⟨⟨hp1, hp2⟩, hp3⟩, hpe⟩ := hhF
    have hh' : h = Φ p := by
      have := hUinj hp3 hhU hpe
      exact (mul_left_cancel this).symm
    obtain ⟨x, y, hx, hy, hxy⟩ := hsing
    set v := (p.1 : E)
    set w := (p.2 : E)
    have hcw : Commute g⁻¹ (g * ex w) :=
      (Commute.refl g).inv_left.mul_right ((hgc w p.2.2).inv_left)
    -- a vector fixed by `g * ex w` is fixed by `g` and commutes with `w`
    have hfix : ∀ a, chartAd 𝓘(ℝ, E) (g * ex w) a = a → a ∈ z ∧ β w a = 0 := fun a ha => by
      obtain ⟨u, hu⟩ := hp1
      have hb : chartAd 𝓘(ℝ, E) (g * ex w) (T a) = T a := by
        simp only [T, LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
          map_sub, ha, ← hAd, ← hcw.eq]
        rw [hAd, ha]
      have h2 : (u : m →L[ℝ] m) ⟨T a, a, rfl⟩ = 0 := by
        rw [hu]
        change K (chartAd 𝓘(ℝ, E) (g * ex w) (T a) - T a) = 0
        rw [hb, sub_self, map_zero]
      have h3 := congrArg (fun e => (↑u⁻¹ : m →L[ℝ] m) e) h2
      rw [← mul_apply_eq_comp, u.inv_mul, one_apply_eq_self, map_zero] at h3
      have haz : a ∈ z := hTz ▸ LinearMap.mem_ker.2 (congrArg Subtype.val h3)
      refine ⟨haz, hp2 a ?_⟩
      rwa [(hgc w p.2.2).eq, hAd, (hmz a).1 haz] at ha
    have hback : ∀ a, chartAd 𝓘(ℝ, E) h a = a →
        chartAd 𝓘(ℝ, E) (g * ex w) (chartAd 𝓘(ℝ, E) (ex v)⁻¹ a) =
          chartAd 𝓘(ℝ, E) (ex v)⁻¹ a := fun a ha => by
      rw [← hAd, show g * ex w * (ex v)⁻¹ = (ex v)⁻¹ * h by rw [hh']; simp [Φ, v, w, mul_assoc],
        hAd, ha]
    obtain ⟨hx', hwx⟩ := hfix _ (hback x hx)
    obtain ⟨hy', hwy⟩ := hfix _ (hback y hy)
    obtain ⟨i, q, hq, hqw⟩ := mem_iUnion.1 (hcov ⟨p.2.2, _, hx', _, hy', hwx, hwy, fun h0 => hxy <|
      by simpa [hβ, ← chartAd_structureForm, chartAd_apply_inv] using
        congrArg (chartAd 𝓘(ℝ, E) (ex v)) h0⟩)
    obtain ⟨r, hr⟩ := hP (p.1, q)
    exact mem_iUnion.2 ⟨i, r, by simp [hr, hq], by simp [hr, hqw, hh', Φ]⟩

end Representation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

include hB hpos in
open scoped Matrix.Norms.L2Operator in
/-- **Singular elements have codimension at least three.** The elements that fix two non-commuting
vectors are covered by countably many continuously differentiable images of open subsets of a
space of dimension `dim G - 3`. -/
theorem exists_cover_singularElements :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E - 3)) → G)
      (D : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 3)))),
      (∀ i, IsOpen (D i) ∧ ContMDiffOn
        𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 3))) 𝓘(ℝ, E) 1 (f i) (D i)) ∧
      {g : G | ∃ x y, chartAd 𝓘(ℝ, E) g x = x ∧ chartAd 𝓘(ℝ, E) g y = y ∧
        structureForm 𝓘(ℝ, E) G x y ≠ 0} ⊆ ⋃ i, f i '' D i := by
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) hι hinj
  have := secondCountableTopology_of_compact E G
  choose! f D hfD O hO hsub using fun (g : G) hg =>
    exists_local_cover_singularElements hι hinj hex hexs hex0 Bc hB hpos (g := g) hg
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := O)
    (s := {g : G | ∃ x y, chartAd 𝓘(ℝ, E) g x = x ∧ chartAd 𝓘(ℝ, E) g y = y ∧
      structureForm 𝓘(ℝ, E) G x y ≠ 0}) fun g hg => mem_nhdsWithin_of_mem_nhds (hO g hg)
  have := htc.to_subtype
  have : Nonempty G := ⟨1⟩
  obtain ⟨h, D', hh, hsubh⟩ := exists_nat_family (ι := t × ℕ)
    (p := fun (h : EuclideanSpace ℝ (Fin (finrank ℝ E - 3)) → G) S => IsOpen S ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 3))) 𝓘(ℝ, E) 1 h S)
    (fun _ => ⟨isOpen_empty, fun _ h => h.elim⟩) (f := fun j => f j.1 j.2)
    (D := fun j => D j.1 j.2) fun j => hfD _ (hts j.1.2) j.2
  refine ⟨h, D', hh, fun g hg => hsubh ?_⟩
  obtain ⟨g₀, hg₀, hgO⟩ := mem_iUnion₂.1 (hcov hg)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub g₀ (hts hg₀) g hgO hg)
  exact mem_iUnion.2 ⟨(⟨g₀, hg₀⟩, i), hi⟩

end Goldman.CompactErgodicity
