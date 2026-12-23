import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.ReflectedLoop
import Canon.Lemmas.Topology.CircleBundleAnnulus
import Canon.Lemmas.Topology.SphereDegree

/-!
# Regular bands of a Seifert fibration are products

Over an annulus of regular points of the space of fibres the projection is a circle bundle.
Over the plane it is trivial; around the annulus the circle returns by a map isotopic to the
identity or to inversion, and inversion would give a loop of embedded spaces reversing the
orientation of the three-sphere.

* `Manifold3.SeifertFibration.exists_isFibredCollar`: a band of regular points gives a fibred
  collar.
* `Manifold3.SeifertFibration.exists_product_of_plane`: a plane of regular points gives a
  product.
-/

open Set Function Topology

namespace Manifold3

namespace SeifertFibration

/-- Near a regular point of the space of fibres the projection has a trivialisation with fibre
the circle. -/
theorem exists_isTrivialPullback_nhds {M : Type*} [TopologicalSpace M] (S : SeifertFibration M)
    {b : Quotient S.fibres} (hb : b ∈ S.regularPart) :
    ∃ A ∈ 𝓝 b, ∃ (Φ : M × Quotient S.fibres → Circle) (Ψ : Quotient S.fibres × Circle → M),
      IsTrivialPullback S.fibreMk id A Φ Ψ := by
  obtain ⟨φ, hφ, y, ⟨a, rfl⟩, hy⟩ := hb
  obtain ⟨c, hc, hcφ, hcr⟩ := hφ.exists_chart
  have hproj : ∀ a : ℂ × Circle, c a.1 = S.fibreMk (φ a) := fun a => by
    rw [← hcφ]
    simp [tubeProj]
  have hinvφ : ContinuousOn (invFun φ) (range φ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hφ.isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨x, z, rfl⟩ := x
    rw [Set.domRestrict_apply, leftInverse_invFun hφ.isOpenEmbedding.injective z]
    exact hφ.isOpenEmbedding.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
  have hinvc : ContinuousOn (invFun c) (range c) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hc.isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨x, z, rfl⟩ := x
    rw [Set.domRestrict_apply, leftInverse_invFun hc.injective z]
    exact hc.isEmbedding.toHomeomorph.symm_apply_eq.2 rfl
  refine ⟨range c, hc.isOpen_range.mem_nhds ⟨a.1, by rw [hproj, hy]⟩,
    fun x => (invFun φ x.1).2, fun q => φ (invFun c q.1, q.2), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · refine continuous_snd.comp_continuousOn (hinvφ.comp continuous_fst.continuousOn ?_)
    rintro ⟨x, b'⟩ ⟨hb', hx⟩
    rw [← hcr, mem_preimage, show S.fibreMk x = b' from hx]
    exact hb'
  · exact hφ.isOpenEmbedding.continuous.comp_continuousOn
      ((hinvc.comp continuous_fst.continuousOn fun q hq => hq.1).prodMk continuous_snd.continuousOn)
  · rintro _ ⟨z, rfl⟩ v
    rw [← hproj]
    simp [leftInverse_invFun hc.injective z]
  · rintro _ ⟨z, rfl⟩ v
    simp [leftInverse_invFun hφ.isOpenEmbedding.injective (z, v),
      leftInverse_invFun hc.injective z]
  · rintro x _ ⟨z, rfl⟩ hx
    obtain ⟨w, rfl⟩ : x ∈ range φ := by
      rw [← hcr]
      exact ⟨z, hx.symm⟩
    have : z = w.1 := hc.injective (by rw [hproj]; exact hx.symm)
    subst this
    simp [leftInverse_invFun hφ.isOpenEmbedding.injective w, leftInverse_invFun hc.injective w.1]

variable {U : Set Canon.SphereThree} (S : SeifertFibration ↥U)

/-- A continuous parametrisation of the fibres over an open piece of the space of fibres gives an
open embedding into the sphere, onto the fibres over the piece, each of which is the image of a
circle. -/
theorem exists_product_of_param (hU : IsOpen U) {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {f : X → Quotient S.fibres} (hf : IsOpenEmbedding f)
    {e₀ : X × Circle → ↥U} (he₀ : Continuous e₀) (hp : ∀ q, S.fibreMk (e₀ q) = f q.1)
    (hinj : ∀ b, Injective fun v => e₀ (b, v))
    (hsurj : ∀ b x, S.fibreMk x = f b → ∃ v, e₀ (b, v) = x) :
    IsOpenEmbedding (fun q => (e₀ q : Canon.SphereThree)) ∧
      (Subtype.val : ↥U → Canon.SphereThree) ⁻¹' range (fun q => (e₀ q : Canon.SphereThree)) =
        S.fibreMk ⁻¹' range f ∧
      ∀ q y, S.SameFibre (e₀ q) y ↔ ∃ v, y = (e₀ (q.1, v) : Canon.SphereThree) := by
  obtain ⟨he, hr⟩ := isOpenEmbedding_of_comp_eq S.continuous_fibreMk hf he₀ hp hinj hsurj
  refine ⟨hU.isOpenEmbedding_subtypeVal.comp he, ?_, fun q y => ⟨?_, ?_⟩⟩
  · rw [← hr]
    ext x
    exact ⟨fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩, fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩⟩
  · rintro ⟨_, hy, h⟩
    obtain ⟨v, hv⟩ := hsurj q.1 ⟨y, hy⟩ ((S.fibreMk_eq_iff.mpr h).symm.trans (hp q))
    exact ⟨v, (congrArg Subtype.val hv).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(e₀ q).2, (e₀ (q.1, v)).2, S.fibreMk_eq_iff.mp ((hp q).trans (hp (q.1, v)).symm)⟩

/-- Over a plane of regular points the fibration is a product. -/
theorem exists_product_of_plane (hU : IsOpen U) {d : ℂ → Quotient S.fibres}
    (hd : IsOpenEmbedding d) (hreg : range d ⊆ S.regularPart) :
    ∃ e : ℂ × Circle → Canon.SphereThree, IsOpenEmbedding e ∧
      (Subtype.val : ↥U → Canon.SphereThree) ⁻¹' range e = S.fibreMk ⁻¹' range d ∧
      (∀ q, ∃ h, S.fibreMk ⟨e q, h⟩ = d q.1) ∧
      ∀ q y, S.SameFibre (e q) y ↔ ∃ v, y = e (q.1, v) := by
  let κ : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  have hloc : ∀ b, ∃ A ∈ 𝓝 b, ∃ (Φ : ↥U × (ℝ × ℝ) → Circle) (Ψ : (ℝ × ℝ) × Circle → ↥U),
      IsTrivialPullback S.fibreMk (d ∘ κ.symm) A Φ Ψ := by
    intro b
    obtain ⟨A, hA, Φ, Ψ, h⟩ :=
      S.exists_isTrivialPullback_nhds (hreg (mem_range_self (κ.symm b)))
    have hc : Continuous (d ∘ κ.symm) := hd.continuous.comp κ.symm.continuous
    exact ⟨_, hc.continuousAt.preimage_mem_nhds hA, _, _, h.comp hc⟩
  obtain ⟨Φ, Ψ, hΨ⟩ := exists_isTrivialPullback_univ hloc
  have hΨc : Continuous Ψ := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hΨ.continuousOn_param
  let e₀ : ℂ × Circle → ↥U := fun q => Ψ (κ q.1, q.2)
  have hp : ∀ q, S.fibreMk (e₀ q) = d q.1 := fun q =>
    (hΨ.proj_param _ (mem_univ _) _).trans (by simp)
  obtain ⟨h1, h2, h3⟩ := S.exists_product_of_param hU hd (e₀ := e₀)
    (hΨc.comp ((κ.continuous.comp continuous_fst).prodMk continuous_snd)) hp
    (fun b v w h => by
      simpa [e₀, hΨ.coord_param _ (mem_univ _)] using congrArg (fun x => Φ (x, κ b)) h)
    (fun b x hx => ⟨Φ (x, κ b), hΨ.param_coord x (κ b) (mem_univ _) (by simpa using hx)⟩)
  exact ⟨_, h1, h2, fun q => ⟨(e₀ q).2, hp q⟩, h3⟩

/-- A band of regular points in the space of fibres is covered by a fibred collar. -/
theorem exists_isFibredCollar (hU : IsOpen U) {a : Circle × ℝ → Quotient S.fibres}
    (ha : IsOpenEmbedding a) (hreg : range a ⊆ S.regularPart) :
    ∃ e : Canon.Torus × ℝ → Canon.SphereThree, S.IsFibredCollar e ∧
      (Subtype.val : ↥U → Canon.SphereThree) ⁻¹' range e = S.fibreMk ⁻¹' range a ∧
      ∀ p, ∃ h, S.fibreMk ⟨e p, h⟩ = a (p.1.1, p.2) := by
  let w : ℝ × ℝ → Circle × ℝ := fun b => (Circle.exp (2 * Real.pi * b.1), b.2)
  have hw : Continuous w := by fun_prop
  have hper : ∀ s t, (a ∘ w) (s + 1, t) = (a ∘ w) (s, t) := fun s t => by
    simp [w, mul_add, Circle.exp_add]
  obtain ⟨J, P, hJ, hPc, hPp, hPJ, hPi, hPs⟩ := exists_twisted_param hper fun b => by
    obtain ⟨A, hA, Φ, Ψ, h⟩ := S.exists_isTrivialPullback_nhds (hreg (mem_range_self (w b)))
    have hc : Continuous (a ∘ w) := ha.continuous.comp hw
    exact ⟨_, hc.continuousAt.preimage_mem_nhds hA, _, _, h.comp hc⟩
  rcases hJ with rfl | rfl
  · -- the parametrisation descends
    obtain ⟨e₀, he₀, hee⟩ := exists_descend_annulus hPc hPJ
    have hlift : ∀ b : Circle × ℝ, ∃ c, w c = b := fun ⟨u, t⟩ => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective u
      exact ⟨(x / (2 * Real.pi), t), by simp only [w]; field_simp⟩
    have he : ∀ c v, e₀ (w c, v) = P (c, v) := fun c v => hee c.1 c.2 v
    have hp : ∀ q, S.fibreMk (e₀ q) = a q.1 := fun q => by
      obtain ⟨c, hc⟩ := hlift q.1
      rw [show q = (w c, q.2) from Prod.ext hc.symm rfl, he, hPp]
      rfl
    obtain ⟨h1, h2, h3⟩ := S.exists_product_of_param hU ha he₀ hp
      (fun b v v' h => by
        obtain ⟨c, rfl⟩ := hlift b
        exact hPi c (by simpa [he] using h))
      (fun b x hx => by
        obtain ⟨c, rfl⟩ := hlift b
        obtain ⟨v, hv⟩ := hPs c x hx
        exact ⟨v, by rw [he, hv]⟩)
    let σ : Canon.Torus × ℝ ≃ₜ (Circle × ℝ) × Circle :=
      { toFun := fun q => ((q.1.1, q.2), q.1.2)
        invFun := fun q => ((q.1.1, q.2), q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst)
        continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst) }
    refine ⟨fun q => (e₀ (σ q) : Canon.SphereThree),
      ⟨h1.comp σ.isOpenEmbedding, fun p y => h3 (σ p) y⟩, ?_,
      fun q => ⟨(e₀ (σ q)).2, hp (σ q)⟩⟩
    rw [← h2]
    congr 1
    exact σ.surjective.range_comp fun q => (e₀ q : Canon.SphereThree)
  · -- inversion would reverse the orientation of the sphere along the band
    exfalso
    let τ : ℝ → ℝ := fun y => y / (4 * (1 + |y|))
    have hτi : ∀ y z, τ y = τ z → y = z := by
      intro y z h
      simp only [τ, div_eq_div_iff (show 4 * (1 + |y|) ≠ 0 by positivity)
        (show 4 * (1 + |z|) ≠ 0 by positivity)] at h
      rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz <;>
        simp only [abs_of_nonneg, abs_of_nonpos, hy, hz] at h <;> nlinarith
    have hτb : ∀ y, |τ y| < 1 / 4 := fun y => by
      simp only [τ, abs_div, abs_of_pos (show 0 < 4 * (1 + |y|) by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hτn : ∀ y, τ (-y) = -τ y := fun y => by simp [τ, neg_div]
    have hτc : Continuous τ := continuous_id.div (by fun_prop) fun y => by positivity
    let F : unitInterval × EuclideanSpace ℝ (Fin 3) → Canon.SphereThree := fun q =>
      (P (((q.1 : ℝ) + τ (q.2 0), q.2 1), Circle.exp (τ (q.2 2))) : Canon.SphereThree)
    refine false_of_reflected_loop F ?_ (fun u x x' h => ?_)
      (SphereDegree.coordReflection (2 : Fin 3)).toLinearIsometry.toContinuousLinearMap ?_ ?_
    · exact continuous_subtype_val.comp (hPc.comp (by fun_prop))
    · have hsub := Subtype.ext h
      have h0 := congrArg S.fibreMk hsub
      rw [hPp, hPp] at h0
      have hcong := Prod.ext_iff.mp (ha.injective h0)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hcong.1
      have hm' : τ (x 0) = τ (x' 0) + m := by
        refine mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_
        linarith
      have hb := abs_lt.1 (hτb (x 0))
      have hb' := abs_lt.1 (hτb (x' 0))
      have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      have hm2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
      obtain rfl : m = 0 := by omega
      have e0 : x 0 = x' 0 := hτi _ _ (by simpa using hm')
      have e1 : x 1 = x' 1 := hcong.2
      simp only [e0, e1] at hsub
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hPi _ hsub)
      have hc := abs_lt.1 (hτb (x 2))
      have hc' := abs_lt.1 (hτb (x' 2))
      have hn1 : n < 1 := by
        exact_mod_cast (show (n : ℝ) < 1 by nlinarith [Real.two_le_pi])
      have hn2 : -1 < n := by
        exact_mod_cast (show (-1 : ℝ) < n by nlinarith [Real.two_le_pi])
      obtain rfl : n = 0 := by omega
      have e2 : x 2 = x' 2 := hτi _ _ (by simpa using hn)
      ext i
      fin_cases i <;> assumption
    · refine lt_of_eq_of_lt (SphereDegree.det_coordReflection (2 : Fin 3)) (by norm_num)
    · intro x
      simp only [F, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry,
        SphereDegree.coordReflection_apply, Set.Icc.coe_zero, Set.Icc.coe_one,
        if_neg (show ¬(0 : Fin 3) = 2 by decide), if_neg (show ¬(1 : Fin 3) = 2 by decide),
        if_true, zero_add, hτn, Circle.exp_neg]
      rw [add_comm (1 : ℝ), hPJ]

end SeifertFibration

end Manifold3
