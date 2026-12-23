/-
The ribbon braid of a map that comes from the plane by an isotopy.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RibbonMap

/-!
# Isotopies of ribbon maps

An isotopy of the sphere that keeps the punctures and the radii of the walls there does not change
the ribbon braid of a map.

## Main results

* `DefectTQFT.RTDefect.IsRibbonMap.hasRibbonBraid`
-/

open CategoryTheory Set Filter Topology ComplementaryLemmas.RTDefect
open scoped OnePoint unitInterval
open Braid (BraidGroup)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

/-- An isotopy that keeps a radius at its end, and the outer end of it all the time, moves the
points of the radius on tracks that do not turn around its centre. -/
theorem isAbout_track {N : ℕ} {H : I → OnePoint ℂ ≃ₜ OnePoint ℂ}
    {g : C(Unmarked N, Unmarked N)} {τ : ∀ a, Path.Homotopic.Quotient a (g a)}
    (hg : ∀ a, (g a : OnePoint ℂ) = H 1 a)
    (hτ : ∀ a, ∃ p : Path a (g a), .mk p = τ a ∧ ∀ s, (p s : OnePoint ℂ) = H s a)
    (hnat : ∀ {a b} (γ : Path.Homotopic.Quotient a b), γ.trans (τ b) = (τ a).trans (γ.map g))
    {j : Fin N} {x y : polarStrip} (hxy : x.1.2 = y.1.2) (hle : x.1.1 ≤ y.1.1)
    (hy : ∀ s, H s (polar j y) = polar j y)
    (hR : ∀ ρ ∈ Ioc 0 y.1.1, ∃ ρ' ∈ Ioc 0 y.1.1,
      H 1 ((j + ρ * Complex.exp (y.1.2 * Complex.I) : ℂ) : OnePoint ℂ) =
        ((j + ρ' * Complex.exp (y.1.2 * Complex.I) : ℂ) : OnePoint ℂ)) :
    IsAbout j x.1.2 x.1.2 (τ (polar j x)) := by
  obtain ⟨p, hp⟩ := exists_segment x y
  let κ : Path.Homotopic.Quotient (polar j x) (polar j y) := .mk (p.map (polar j).continuous)
  have hκ : IsAbout j x.1.2 x.1.2 κ :=
    ⟨_, rfl, p.toContinuousMap, by simp, by simp [hxy], fun t => rfl⟩
  have hb : IsAbout j x.1.2 x.1.2 (τ (polar j y)) := by
    obtain ⟨p', hp', h'⟩ := hτ (polar j y)
    exact ⟨p', hp', .const _ y, hxy.symm, hxy.symm, fun s => Subtype.ext ((h' s).trans (hy s))⟩
  have hκ' : IsAbout j x.1.2 x.1.2 (κ.map g) := by
    have hpt (t : I) : (p t).1.1 ∈ Ioc 0 y.1.1 ∧ (p t).1.2 = y.1.2 := by
      obtain ⟨h₁, h₂⟩ := hp t
      rw [hxy, uIcc_self] at h₂
      exact ⟨⟨(p t).2.1.1, h₁.2.trans (max_le hle le_rfl)⟩, h₂⟩
    choose ρ hρ hρ' using fun t => hR _ (hpt t).1
    have hgp (t : I) : (g (polar j (p t)) : OnePoint ℂ) =
        ((j + ρ t * Complex.exp (y.1.2 * Complex.I) : ℂ) : OnePoint ℂ) := by
      rw [hg, ← hρ' t, ← (hpt t).2]
      rfl
    have hc : Continuous fun t => (j + ρ t * Complex.exp (y.1.2 * Complex.I) : ℂ) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
      exact (continuous_subtype_val.comp (g.continuous.comp ((polar j).continuous.comp
        p.continuous))).congr hgp
    have hc' : Continuous ρ := by
      have h₁ : ∀ t, ‖(j + ρ t * Complex.exp (y.1.2 * Complex.I) : ℂ) - j‖ = ρ t := fun t => by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hρ t).1.le]
      exact (hc.sub continuous_const).norm.congr h₁
    exact ⟨_, rfl, ⟨fun t => ⟨(ρ t, y.1.2), ⟨(hρ t).1, (hρ t).2.trans_lt y.2.1.2⟩, mem_univ _⟩,
      (hc'.prodMk continuous_const).subtype_mk _⟩, hxy.symm, hxy.symm,
        fun t => Subtype.ext (hgp t)⟩
  have h := congrArg (Path.Homotopic.Quotient.trans · (κ.map g).symm) (hnat κ)
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h
  rw [← h]
  exact hκ.trans (hb.trans hκ'.symm)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  {c : d.sphere.Space ≃ₜ OnePoint ℂ} {t : Puncture d.marks → ℤ → ℝ} {ε : ℝ}

/-- The points of the radii of a radial chart lie on edges of walls. -/
theorem IsRadialChart.support_eq_of_radius (hc : IsRadialChart h c t ε) {q : Puncture d.marks}
    {m : ℤ} {u : ℕ}
    (hu : (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 ε) {x : d.sphere.Space} (hx : c x =
      ((place q + ρ * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ)) :
    d.sphere.support x.1 = {(d.marks q.1)[q.2], u} := by
  refine hc.support_eq q (w := ⟨Real.log ρ, sideAngle q.1 (t q m)⟩)
    ((Real.exp_log hρ.1).trans_le hρ.2) (hx.trans ?_) rfl hu
  rw [← Complex.re_add_im ⟨Real.log ρ, sideAngle q.1 (t q m)⟩, Complex.exp_add,
    ← Complex.ofReal_exp, Real.exp_log hρ.1]

/-- **Isotopies keep the ribbon braid** if they keep the punctures and the radii of the walls. -/
theorem IsRibbonMap.hasRibbonBraid {β : BraidGroup (size d.marks)}
    {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ} {F : OnePoint ℂ ≃ₜ OnePoint ℂ}
    {ψ : Puncture d.marks → ℝ ≃o ℝ} {g : C(Unmarked (size d.marks), Unmarked (size d.marks))}
    {η : Path.Homotopic.Quotient (above _) (g (above _))} (hF : IsRibbonMap t ε β π r F ψ g η)
    (hc : IsRadialChart h c t ε)
    (hπ : ∀ q, (π q).1 = q.1 ∧ d.strand (π q).1 (π q).2 = d.strand q.1 q.2 ∧
      place (π q) = BraidGroup.toPerm _ β (place q))
    {H : I → OnePoint ℂ ≃ₜ OnePoint ℂ} (hH : Continuous fun x : I × OnePoint ℂ => H x.1 x.2)
    (hH₀ : H 0 = Homeomorph.refl _)
    (hfix : ∀ s (q : Puncture d.marks), H s ((place q : ℂ) : OnePoint ℂ) =
      ((place q : ℂ) : OnePoint ℂ))
    (hrim : ∀ s (q : Puncture d.marks) (m : ℤ), 0 < (d.around q.1 q.2).length →
      let z : OnePoint ℂ := ((place q + (ε / 3 : ℝ) *
        Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ)
      H s z = z)
    (hR : ∀ (q : Puncture d.marks) (m : ℤ), 0 < (d.around q.1 q.2).length →
      let R := (fun ρ : ℝ => ((place q + ρ *
        Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ)) '' Icc 0 (ε / 3)
      H 1 '' R = R)
    {f : d.sphere.Space ≃ₜ d.sphere.Space} (hfc : ∀ x, c (f x) = H 1 (F (c x)))
    (hf : ∀ x, d.sphere.labelAt (f x) = d.sphere.labelAt x) :
    Homeomorph.IsotopicThrough ⊤ 1 f ∧ HasRibbonBraid h f β π r := by
  obtain ⟨gH, τ, hgH, hτ, hnat⟩ := exists_track (N := size d.marks) hH hH₀ fun s j => by
    obtain ⟨q, rfl⟩ := bijective_place.2 j
    exact hfix s q
  have hiso : Homeomorph.IsotopicThrough ⊤ 1 f := by
    have h₁ : Homeomorph.IsotopicThrough ⊤ 1 (H 1) :=
      Homeomorph.isotopicThrough_iff.2 ⟨⟨fun x => H x.1 x.2, hH⟩,
        fun x => congrArg (fun h : OnePoint ℂ ≃ₜ OnePoint ℂ => h x) hH₀, fun x => rfl,
        fun s => ⟨H s, trivial, fun x => rfl⟩⟩
    have h₂ := (h₁.mul hF.isotopic).transport c.symm
    convert h₂ using 1
    exact Homeomorph.ext fun x => c.injective ((hfc x).trans (c.apply_symm_apply _).symm)
  refine ⟨hiso, hc.hasRibbonBraid hiso hf hπ (fun q x hx => ?_) (g := gH.comp g)
    (ε := η.trans (τ (g (above _)))) (fun a => ?_) (fun w => ?_) fun q x₀ hx₀ hT => ?_⟩
  · obtain ⟨y, hy⟩ := exists_support_eq_mark d (π q)
    have h₁ := hF.disc q 0 0 le_rfl hc.pos.le
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h₁
    rw [← hy]
    refine congrArg (fun x : d.sphere.Space => d.sphere.support x.1) (c.injective ?_)
    rw [hfc, hc.isEquatorChart.2.2.1 x q hx, h₁, hfix, hc.isEquatorChart.2.2.1 y _ hy]
  · exact (hgH _).trans (by rw [hF.coe, hfc, c.apply_symm_apply])
  · rw [trans_map_comp hnat, hF.loop, Path.Homotopic.Quotient.trans_assoc]
  -- the first wall at `q`
  have hlen : (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture (π q).1 (π q).2).label_ends.length_eq, (hπ q).2.1,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  have hT' : 0 < (d.around (π q).1 (π q).2).length := hlen ▸ hT
  have hε : 0 < ε / 3 := by linarith [hc.pos]
  have hle : ε / 3 ≤ ε := by linarith [hc.pos]
  have hi : ((0 + r q) % (d.around q.1 q.2).length).toNat < (d.around (π q).1 (π q).2).length := by
    have h₁ := Int.emod_nonneg (0 + r q) (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos (0 + r q) (by omega : (0 : ℤ) < (d.around q.1 q.2).length)
    omega
  let α := sideAngle q.1 (t q 0)
  let α' := sideAngle (π q).1 (t (π q) (0 + r q))
  have hturn : ψ q α = α' := (hF.turn q hT 0).trans (by simp only [α', (hπ q).1])
  have hR' : ∀ ρ ∈ Ioc 0 (ε / 3), ∃ ρ' ∈ Ioc 0 (ε / 3),
      H 1 ((place (π q) + ρ * Complex.exp (α' * Complex.I) : ℂ) : OnePoint ℂ) =
        ((place (π q) + ρ' * Complex.exp (α' * Complex.I) : ℂ) : OnePoint ℂ) := fun ρ hρ => by
    obtain ⟨ρ', hρ', he⟩ := (hR (π q) (0 + r q) hT').subset
      (mem_image_of_mem (H 1) ⟨ρ, ⟨hρ.1.le, hρ.2⟩, rfl⟩)
    refine ⟨ρ', ⟨hρ'.1.lt_of_ne fun h₀ => ?_, hρ'.2⟩, he.symm⟩
    have h₁ := he.symm
    simp only [← h₀, Complex.ofReal_zero, zero_mul, add_zero] at h₁
    rw [← hfix 1 (π q)] at h₁
    have h₂ := OnePoint.coe_injective ((H 1).injective h₁)
    simp [Complex.exp_ne_zero, hρ.1.ne'] at h₂
  have hX : Tendsto (fun ρ : ℝ => c.symm ((place q + ρ * Complex.exp (α * Complex.I) : ℂ) :
      OnePoint ℂ)) (𝓝[>] 0) (𝓝 x₀) := by
    refine (Continuous.tendsto' (c.symm.continuous.comp
      (OnePoint.continuous_coe.comp (by fun_prop))) 0 x₀ ?_).mono_left nhdsWithin_le_nhds
    simp [← hc.isEquatorChart.2.2.1 x₀ q hx₀]
  refine hX.frequently (eventually_of_mem (Ioc_mem_nhdsGT hε) fun ρ hρ => ?_).frequently
  have hρ₁ : ρ < 1 := by linarith [hρ.2, hc.le, hc.pos]
  have hu : (d.around q.1 q.2)[((0 : ℤ) % (d.around q.1 q.2).length).toNat]? =
      some (d.around q.1 q.2)[0] := by
    rw [Int.zero_emod, Int.toNat_zero, List.getElem?_eq_getElem hT]
  have hu' := List.getElem?_eq_getElem hi
  let x : polarStrip := ⟨(ρ, α), ⟨hρ.1, hρ₁⟩, mem_univ _⟩
  let y : polarStrip := ⟨(ρ, α'), ⟨hρ.1, hρ₁⟩, mem_univ _⟩
  have hgy : g (polar (place q) x) = polar (place (π q)) y := by
    refine Subtype.ext ((hF.coe _).trans ((hF.disc q ρ α hρ.1.le (hρ.2.trans hle)).trans ?_))
    rw [hturn]
    rfl
  obtain ⟨ρ', hρ', he⟩ := hR' ρ hρ
  obtain ⟨γ, hγ⟩ := exists_isTo (place q) x rfl
  obtain ⟨γ', hγ'⟩ := exists_isTo (place (π q)) y hgy
  have hτy : IsAbout (place (π q)) α' α' (τ (g (polar (place q) x))) := by
    rw [hgy]
    exact isAbout_track hgH hτ hnat (x := y)
      (y := ⟨(ε / 3, α'), ⟨hε, by linarith [hc.le]⟩, mem_univ _⟩) rfl hρ.2
      (fun s => hrim s (π q) (0 + r q) hT') hR'
  refine ⟨0, _, _, polar (place q) x, γ, γ'.trans (τ _), hu,
    hc.support_eq_of_radius hu ⟨hρ.1, hρ.2.trans hle⟩ (c.apply_symm_apply _), hu',
    hc.support_eq_of_radius (by rw [hlen]; exact hu') ⟨hρ'.1, hρ'.2.trans hle⟩ ?_,
    (c.apply_symm_apply _).symm, hγ.isTurned hc hT, (hγ'.trans hτy).isTurned hc hT', ?_⟩
  · rw [hfc, c.apply_symm_apply, hF.disc q ρ α hρ.1.le (hρ.2.trans hle), hturn, he]
  · rw [trans_map_comp hnat, hF.path q hT 0 ρ ⟨hρ.1, hρ.2.trans hle⟩ _ γ γ' rfl (hγ.isTurned hc hT)
      (hγ'.isTurned hc hT'), Path.Homotopic.Quotient.trans_assoc]

end DefectTQFT.RTDefect

end
