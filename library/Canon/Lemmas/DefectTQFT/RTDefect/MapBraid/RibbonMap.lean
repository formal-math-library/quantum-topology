/-
Maps of the plane that move the punctures of a decorated sphere by a ribbon braid.
-/
import Canon.Lemmas.Braid.DiscTurn
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.FirstWall
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Tracks
import Canon.Lemmas.FurtherNotions.OpenSurface.Isotopy

/-!
# Ribbon maps

Every ribbon braid of the punctures of a decorated sphere comes from a map of the plane that carries
small discs around the punctures to such discs and the walls there to walls.

## Main definition and results

* `DefectTQFT.RTDefect.exists_ribbonMap`: the maps of the plane.
* `DefectTQFT.RTDefect.IsRibbonMap`
* `DefectTQFT.RTDefect.IsRadialChart.exists_isRibbonMap`
-/

open CategoryTheory Set Metric
open scoped OnePoint
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

section Plane

variable {N : ℕ}

/-- Translations of small discs keep angles. -/
theorem IsAbout.map_translate {g : C(Unmarked N, Unmarked N)} {j j' : Fin N} {r : ℝ}
    (hg : ∀ (a : Unmarked N) (z : ℂ), ‖z‖ ≤ r → (a : OnePoint ℂ) = ((j + z : ℂ) : OnePoint ℂ) →
      (g a : OnePoint ℂ) = ((j' + z : ℂ) : OnePoint ℂ)) {x y : polarStrip} (hx : x.1.1 ≤ r)
    (hy : y.1.1 ≤ r) {a b : Unmarked N} (ha : a = polar j x) (hb : b = polar j y)
    {γ : Path.Homotopic.Quotient a b} (hγ : IsAbout j x.1.2 y.1.2 γ) :
    IsAbout j' x.1.2 y.1.2 (γ.map g) := by
  subst ha hb
  obtain ⟨p, hp⟩ := DefectTQFT.RTDefect.exists_segment x y
  have hmap (t) : g (polar j (p t)) = polar j' (p t) := by
    refine Subtype.ext (hg _ _ ?_ rfl)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (p t).2.1.1.le]
    exact (hp t).1.2.trans (max_le hx hy)
  obtain rfl : γ = .mk (p.map (polar j).continuous) :=
    hγ.eq ⟨_, rfl, p.toContinuousMap, by simp, by simp, fun t => rfl⟩
  exact ⟨_, rfl, p.toContinuousMap, by simp, by simp, hmap⟩

/-- The path `γ` comes from the point `i` straight to a disc around the marked point `j` and turns
there from above to the angle `θ`. -/
def IsTo (j : Fin N) (θ : ℝ) {a : Unmarked N} (γ : Path.Homotopic.Quotient (above N) a) : Prop :=
  ∃ (b : Unmarked N) (γ₀ : Path.Homotopic.Quotient (above N) b) (τ : Path.Homotopic.Quotient b a),
    IsOff γ₀ ∧ IsAbout j (Real.pi / 2) θ τ ∧ γ = γ₀.trans τ

/-- Such paths lead to all points near `j`. -/
theorem exists_isTo (j : Fin N) (x : polarStrip) {a : Unmarked N} (ha : a = polar j x) :
    ∃ γ, IsTo j x.1.2 (a := a) γ := by
  let y : polarStrip := ⟨(1 / 2, Real.pi / 2), ⟨by norm_num, by norm_num⟩, mem_univ _⟩
  obtain ⟨γ₀, h₀⟩ := exists_isOff (a := above N) (b := polar j y) (z := Complex.I) rfl rfl
    (by simp [y, Complex.exp_pi_div_two_mul_I])
  obtain ⟨κ, hκ⟩ := exists_isAbout (j := j) y x rfl ha
  exact ⟨_, _, γ₀, κ, h₀, hκ, rfl⟩

/-- They can turn on. -/
theorem IsTo.trans {j : Fin N} {θ θ' : ℝ} {a b : Unmarked N}
    {γ : Path.Homotopic.Quotient (above N) a} (hγ : IsTo j θ γ) {κ : Path.Homotopic.Quotient a b}
    (hκ : IsAbout j θ θ' κ) : IsTo j θ' (γ.trans κ) := by
  obtain ⟨_, γ₀, τ, h₀, hτ, rfl⟩ := hγ
  exact ⟨_, γ₀, τ.trans κ, h₀, hτ.trans hκ, Path.Homotopic.Quotient.trans_assoc ..⟩

/-- **Ribbon braids of the plane.**  Every braid comes from a map of the sphere that turns small
discs around the marked points by given maps of the angles. -/
theorem exists_ribbonMap (hN : 1 ≤ N) (β : BraidGroup N) {ψ : Fin N → ℝ ≃o ℝ}
    (hψ : ∀ j x, ψ j (x + 2 * Real.pi) = ψ j x + 2 * Real.pi) :
    ∃ (F : OnePoint ℂ ≃ₜ OnePoint ℂ) (g : C(Unmarked N, Unmarked N))
      (η : Path.Homotopic.Quotient (above N) (g (above N))),
      Homeomorph.IsotopicThrough ⊤ 1 F ∧ (∀ a, (g a : OnePoint ℂ) = F a) ∧
      (∀ w, η.trans ((wordPath N w).map g) =
        (wordPath N (artinRepresentation N β w)).trans η) ∧
      (∀ (j : Fin N) (ρ α : ℝ), 0 ≤ ρ → ρ ≤ 1 / 8 →
        F ((j + ρ * Complex.exp (α * Complex.I) : ℂ) : OnePoint ℂ) =
          ((BraidGroup.toPerm N β j + ρ * Complex.exp (ψ j α * Complex.I) : ℂ) : OnePoint ℂ)) ∧
      ∀ (j : Fin N) (x : polarStrip), x.1.1 ≤ 1 / 8 → ∀ a, a = polar j x → ∃ γ γ',
        IsTo j x.1.2 (a := a) γ ∧ IsTo (BraidGroup.toPerm N β j) (ψ j x.1.2) γ' ∧
          η.trans (γ.map g) = (wordPath N (closedBraidLongitude.strand β j)).trans γ' := by
  obtain ⟨B, gB, εB, hB, hgB, hloop, htip⟩ := exists_braidMap hN β
  have hmap {g : C(Unmarked N, Unmarked N)} {x y z : Unmarked N} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z) : (p.trans p').map g = (p.map g).trans (p'.map g) :=
    (FundamentalGroupoid.map g).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) p p'
  -- the turns of the discs
  obtain ⟨H, hH, hH0, hHf, hHt⟩ := Planar.exists_disc_turns (P := Fin N) (c := fun j => (j : ℂ))
    (ε := 1 / 4) (by norm_num) (fun i j hij => closedBall_disjoint_closedBall (by
      have h1 : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (by omega)
      have h2 : ((i : ℂ) - (j : ℂ)) = (((i : ℤ) - j : ℤ) : ℂ) := by push_cast; rfl
      rw [dist_eq_norm, h2, Complex.norm_intCast]
      have h3 : (1 : ℝ) ≤ |(((i : ℤ) - j : ℤ) : ℝ)| := by exact_mod_cast h1
      linarith)) (ψ := fun j => ψ ((BraidGroup.toPerm N β).symm j)) fun j => hψ _
  have hHc := FurtherNotions.OpenSurface.continuous_onePointCongr H hH
  have hH0' : (H 0).onePointCongr = Homeomorph.refl _ := by
    rw [hH0]
    ext x
    induction x <;> rfl
  have hturn (s : unitInterval) (j : Fin N) {ρ : ℝ} (α : ℝ) (h0 : 0 ≤ ρ) (h8 : ρ ≤ 1 / 8) :
      H s (BraidGroup.toPerm N β j + ρ * Complex.exp (α * Complex.I)) =
        BraidGroup.toPerm N β j + ρ * Complex.exp ((α + s * (ψ j α - α) : ℝ) * Complex.I) := by
    have := hHt s (BraidGroup.toPerm N β j) α (4 * ρ) ⟨by linarith, by linarith⟩
    rw [Equiv.symm_apply_apply, min_eq_left (by linarith), mul_one] at this
    convert this using 2 <;> push_cast <;> ring
  obtain ⟨gT, τ, hgT, hτ, hnat⟩ := exists_track (N := N) (H := fun s => (H s).onePointCongr) hHc
    hH0' fun s j => by
      have := hturn s ((BraidGroup.toPerm N β).symm j) 0 le_rfl (by norm_num)
      simp only [Equiv.apply_symm_apply, Complex.ofReal_zero, zero_mul, add_zero] at this
      exact congrArg _ this
  have hiso : Homeomorph.IsotopicThrough ⊤ 1 (H 1).onePointCongr :=
    Homeomorph.isotopicThrough_iff.2 ⟨⟨fun x => (H x.1).onePointCongr x.2, hHc⟩,
      fun x => congrArg (fun h : OnePoint ℂ ≃ₜ OnePoint ℂ => h x) hH0', fun x => rfl,
      fun s => ⟨(H s).onePointCongr, trivial, fun x => rfl⟩⟩
  have hiso' : Homeomorph.IsotopicThrough ⊤ 1 B :=
    isotopicThrough_of_translate (a := ((⟨0, hN⟩ : Fin N) : ℂ)) (r := 1 / 4) (by norm_num)
      fun z hz => hB ⟨0, hN⟩ z hz.le
  refine ⟨B.trans (H 1).onePointCongr, gT.comp gB, εB.trans (τ (gB (above N))),
    one_mul (1 : OnePoint ℂ ≃ₜ OnePoint ℂ) ▸ hiso.mul hiso',
    fun a => (hgT _).trans (congrArg _ (hgB a)), fun w => ?_, fun j ρ α h0 h8 => ?_, ?_⟩
  · rw [trans_map_comp hnat, hloop, Path.Homotopic.Quotient.trans_assoc]
  · rw [Homeomorph.trans_apply, hB]
    · have := hturn 1 j α h0 h8
      simp only [Icc.coe_one, one_mul, add_sub_cancel] at this
      exact congrArg _ this
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h0]
      linarith
  · rintro j x hx _ rfl
    let y : polarStrip := ⟨(1 / 4, Real.pi / 2), ⟨by norm_num, by norm_num⟩, mem_univ _⟩
    have hy : (polar j y : OnePoint ℂ) = ((j + 1 / 4 * Complex.I : ℂ) : OnePoint ℂ) := by
      simp [polar, y, Complex.exp_pi_div_two_mul_I]
    obtain ⟨γ₀, h₀⟩ := exists_isOff (a := above N) (b := polar j y) (z := Complex.I) rfl hy
      (by simp)
    obtain ⟨γ₁, h₁⟩ := exists_isOff (a := above N) (b := gB (polar j y)) (z := Complex.I) rfl
      ((hgB _).trans (hy ▸ hB j _ (by simp))) (by simp)
    obtain ⟨σ, hσ⟩ := exists_isAbout (j := j) y x rfl rfl
    have hσ' := hσ.map_translate (g := gB) (j' := BraidGroup.toPerm N β j) (r := 1 / 4)
      (fun a z hz ha => by rw [hgB, ha, hB j z hz]) le_rfl (hx.trans (by norm_num)) rfl rfl
    have hτ' : IsAbout (BraidGroup.toPerm N β j) x.1.2 (ψ j x.1.2) (τ (gB (polar j x))) := by
      obtain ⟨p, hp, hp'⟩ := hτ (gB (polar j x))
      have hc : Continuous fun s : unitInterval =>
        (x.1.1, x.1.2 + (s : ℝ) * (ψ j x.1.2 - x.1.2)) := by fun_prop
      refine ⟨p, hp, ⟨_, hc.subtype_mk fun s => ⟨x.2.1, mem_univ _⟩⟩, by simp, by simp,
        fun s => Subtype.ext ((hp' s).trans ?_)⟩
      have h1 := hB j (x.1.1 * Complex.exp (x.1.2 * Complex.I)) (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg x.2.1.1.le]
        linarith)
      rw [hgB]
      exact (congrArg _ h1).trans (congrArg _ (hturn s j x.1.2 x.2.1.1.le hx))
    refine ⟨γ₀.trans σ, γ₁.trans ((σ.map gB).trans (τ _)), ⟨_, γ₀, σ, h₀, hσ, rfl⟩,
      ⟨_, γ₁, _, h₁, hσ'.trans hτ', rfl⟩, ?_⟩
    rw [trans_map_comp hnat, hmap, ← Path.Homotopic.Quotient.trans_assoc, htip j hy h₀ h₁]
    simp only [Path.Homotopic.Quotient.trans_assoc]

end Plane

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  {c : d.sphere.Space ≃ₜ OnePoint ℂ} {t : Puncture d.marks → ℤ → ℝ} {ε : ℝ}

/-- The map `F` of the plane with infinity moves the punctures by the ribbon braid `(β, r)`, and it
turns the discs of radius `ε` around them, so that the directions `α` at `q` come to `ψ q α` and the
radii at the angles `t` to such radii. -/
structure IsRibbonMap (t : Puncture d.marks → ℤ → ℝ) (ε : ℝ) (β : BraidGroup (size d.marks))
    (π : Equiv.Perm (Puncture d.marks)) (r : Puncture d.marks → ℤ) (F : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (ψ : Puncture d.marks → ℝ ≃o ℝ) (g : C(Unmarked (size d.marks), Unmarked (size d.marks)))
    (η : Path.Homotopic.Quotient (above _) (g (above _))) : Prop where
  isotopic : Homeomorph.IsotopicThrough ⊤ 1 F
  coe : ∀ a, (g a : OnePoint ℂ) = F a
  loop : ∀ w, η.trans ((wordPath _ w).map g) =
    (wordPath _ (artinRepresentation _ β w)).trans η
  disc : ∀ (q : Puncture d.marks) (ρ α : ℝ), 0 ≤ ρ → ρ ≤ ε →
    F ((place q + ρ * Complex.exp (α * Complex.I) : ℂ) : OnePoint ℂ) =
      ((place (π q) + ρ * Complex.exp (ψ q α * Complex.I) : ℂ) : OnePoint ℂ)
  turn : ∀ q : Puncture d.marks, 0 < (d.around q.1 q.2).length → ∀ m,
    ψ q (sideAngle q.1 (t q m)) = sideAngle q.1 (t (π q) (m + r q))
  path : ∀ q : Puncture d.marks, 0 < (d.around q.1 q.2).length → ∀ (m : ℤ), ∀ ρ ∈ Ioc 0 ε,
    ∀ (a : Unmarked _) γ γ', (a : OnePoint ℂ) =
      ((place q + ρ * Complex.exp (sideAngle q.1 (t q m) * Complex.I) : ℂ) : OnePoint ℂ) →
        IsTurned q m (a := a) γ → IsTurned (π q) (m + r q) γ' →
          η.trans (γ.map g) = (wordPath _ (closedBraidLongitude.strand β (place q))).trans γ'

/-- They lead to the walls. -/
theorem IsTo.isTurned (hc : IsRadialChart h c t ε) {q : Puncture d.marks}
    (hT : 0 < (d.around q.1 q.2).length) {m : ℤ} {a : Unmarked (size d.marks)}
    {γ : Path.Homotopic.Quotient (above _) a} (hγ : IsTo (place q) (sideAngle q.1 (t q m)) γ) :
    IsTurned q m γ := by
  obtain ⟨_, γ₀, τ, h₀, hτ, rfl⟩ := hγ
  exact hc.isTurned hT h₀ hτ

/-- The angles of the walls at like punctures are carried to one another, `r` walls further. -/
theorem IsRadialChart.exists_orderIso (hc : IsRadialChart h c t ε) {q q' : Puncture d.marks}
    (hq : d.strand q'.1 q'.2 = d.strand q.1 q.2) (r : ℤ) :
    ∃ ψ : ℝ ≃o ℝ, (∀ x, ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi) ∧
      (0 < (d.around q.1 q.2).length → ∀ m,
        ψ (sideAngle q.1 (t q m)) = sideAngle q.1 (t q' (m + r))) := by
  by_cases hT : 0 < (d.around q.1 q.2).length
  swap
  · exact ⟨.refl ℝ, fun _ => rfl, fun h => absurd h hT⟩
  have hlen : (d.around q'.1 q'.2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture q'.1 q'.2).label_ends.length_eq, hq,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  obtain ⟨h1, h1'⟩ := hc.strictMono_angle q hT q.1
  obtain ⟨h2, h2'⟩ := hc.strictMono_angle q' (hlen ▸ hT) q.1
  rw [hlen] at h2'
  obtain ⟨ψ, hψ, hψ'⟩ := Planar.exists_orderIso_of_angles h1
    (h2.comp (add_left_strictMono (a := if q.1 then r else -r))) hT h1' fun m => by
      simpa only [Function.comp_apply, add_right_comm] using h2' (m + if q.1 then r else -r)
  refine ⟨ψ, hψ', fun _ m => ?_⟩
  have := hψ (if q.1 then m else -m)
  split_ifs at this with hq <;> simpa [hq, add_comm] using this

/-- **Ribbon braids of the punctures** come from maps of the plane. -/
theorem IsRadialChart.exists_isRibbonMap (hc : IsRadialChart h c t ε) (hN : 0 < size d.marks)
    {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)}
    (hπ : ∀ q, (π q).1 = q.1 ∧ d.strand (π q).1 (π q).2 = d.strand q.1 q.2 ∧
      place (π q) = BraidGroup.toPerm _ β (place q)) (r : Puncture d.marks → ℤ) :
    ∃ F ψ g η, IsRibbonMap t ε β π r F ψ g η := by
  choose ψ hψ hψt using fun q => hc.exists_orderIso (hπ q).2.1 (r q)
  choose pl hpl using (bijective_place (marks := d.marks)).2
  have hpl' q : pl (place q) = q := bijective_place.1 (hpl _)
  obtain ⟨F, g, η, h1, h2, h3, h4, h5⟩ := exists_ribbonMap hN β (ψ := fun j => ψ (pl j))
    fun j => hψ _
  refine ⟨F, ψ, g, η, h1, h2, h3, fun q ρ α h0 hρ => ?_, hψt,
    fun q hT m ρ hρ a γ γ' ha hγ hγ' => ?_⟩
  · rw [h4 _ _ _ h0 (hρ.trans hc.le), hpl', (hπ q).2.2]
  · have hlen : (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
      rw [(d.isPuncture (π q).1 (π q).2).label_ends.length_eq, (hπ q).2.1,
        (d.isPuncture q.1 q.2).label_ends.length_eq]
    obtain ⟨γ₀, γ₁, h₀, h₁, he⟩ := h5 (place q)
      ⟨(ρ, sideAngle q.1 (t q m)), ⟨hρ.1, by linarith [hρ.2, hc.le]⟩, mem_univ _⟩
      (hρ.2.trans hc.le) a (Subtype.ext ha)
    simp only [hpl', hψt q hT, ← (hπ q).2.2] at h₁
    rw [← (hπ q).1] at h₁
    rw [hγ.eq (h₀.isTurned hc hT), he, hγ'.eq (h₁.isTurned hc (hlen ▸ hT))]

end DefectTQFT.RTDefect

end
