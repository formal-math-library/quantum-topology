/-
The ribbon braid of a map of a decorated sphere, from one wall at each puncture.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.FirstTurn
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.LoopBraid
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.WallTurn

/-!
# Maps of decorated spheres have ribbon braids

A map of a decorated sphere that is isotopic to the identity and keeps the punctures acts on the
loops around them like a braid, and it turns all walls at a puncture alike.  So the image of the
path to one wall gives the images of the paths to all others.

## Main results

* `DefectTQFT.RTDefect.IsRadialChart.exists_hasRibbonBraid`: such maps have a ribbon braid.
* `DefectTQFT.RTDefect.IsRadialChart.hasRibbonBraid`: it is enough to follow one wall at each
  puncture.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)
open scoped OnePoint

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

section Turned

variable {q : Puncture d.marks} {m : ℤ} {a : Unmarked (size d.marks)}
  {γ γ' : Path.Homotopic.Quotient (above (size d.marks)) a}

/-- There is one path with a given number of walls. -/
theorem IsTurned.eq (h : IsTurned q m γ) (h' : IsTurned q m γ') : γ = γ' := by
  obtain ⟨δ, hδ, rfl⟩ := h
  obtain ⟨δ', hδ', rfl⟩ := h'
  rw [hδ.eq hδ']

/-- Full turns come first. -/
theorem IsTurned.zpow_trans (hT : 0 < (d.around q.1 q.2).length) (h : IsTurned q m γ) (n : ℤ) :
    IsTurned q (m + (if q.1 then n else -n) * (d.around q.1 q.2).length)
      ((wordPath _ (FreeGroup.of (place q) ^ n)).trans γ) := by
  obtain ⟨δ, hδ, rfl⟩ := h
  refine ⟨δ, hδ, ?_⟩
  rw [← Path.Homotopic.Quotient.trans_assoc, ← wordPath_mul, ← zpow_add,
    Int.add_mul_ediv_right _ _ (by omega)]
  congr 4
  split_ifs <;> ring

end Turned

variable {h : IsEquator d left right back} {c : d.sphere.Space ≃ₜ OnePoint ℂ}
  {t : Puncture d.marks → ℤ → ℝ} {ρ : ℝ}

namespace IsRadialChart

variable (hc : IsRadialChart h c t ρ)

include hc

/-- The paths to the walls at a puncture. -/
theorem isTurned {q : Puncture d.marks} (hT : 0 < (d.around q.1 q.2).length)
    {a b : Unmarked (size d.marks)} {γ₀ : Path.Homotopic.Quotient (above _) a} (h₀ : IsOff γ₀)
    {m : ℤ} {γ : Path.Homotopic.Quotient a b}
    (hγ : IsAbout (place q) (Real.pi / 2) (sideAngle q.1 (t q m)) γ) :
    IsTurned q m (γ₀.trans γ) := by
  have hT' : (0 : ℤ) < (d.around q.1 q.2).length := by omega
  have h₁ := Int.emod_nonneg m hT'.ne'
  have h₂ := Int.emod_lt_of_pos m hT'
  have hs := (hc.angles q hT).side (m % (d.around q.1 q.2).length).toNat (by omega)
  rw [Int.toNat_of_nonneg h₁] at hs
  refine IsAbout.isTurned h₀ (s := t q (m % (d.around q.1 q.2).length)) ?_ ?_
  · have hπ := Real.pi_pos
    split_ifs at hs
    exacts [⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], hs.2⟩]
  · rw [← hc.angle_add q hT, Int.emod_add_ediv_mul]
    exact hγ

/-- **Walls and paths.**  A map of the decorated sphere that is isotopic to the identity, acts on
the loops around the punctures like the braid `β` and carries a puncture to a like one turns the
walls there, together with the paths to them, by one number. -/
theorem exists_turned {f : d.sphere.Space ≃ₜ d.sphere.Space}
    (hiso : Homeomorph.IsotopicThrough ⊤ 1 f)
    (hf : ∀ x, d.sphere.labelAt (f x) = d.sphere.labelAt x) {β : BraidGroup (size d.marks)}
    {q q' : Puncture d.marks} (hq : q'.1 = q.1 ∧ d.strand q'.1 q'.2 = d.strand q.1 q.2 ∧
      place q' = BraidGroup.toPerm _ β (place q))
    (hfq : ∀ x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} →
      d.sphere.support (f x).1 = {(d.marks q'.1)[q'.2]})
    {g : C(Unmarked (size d.marks), Unmarked (size d.marks))}
    (hg : ∀ a, (g a : OnePoint ℂ) = c (f (c.symm a)))
    {ε : Path.Homotopic.Quotient (above _) (g (above _))}
    (hε : ∀ w, ε.trans ((wordPath _ w).map g) =
      (wordPath _ (artinRepresentation _ β w)).trans ε) :
    ∃ r : ℤ, ∀ x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} → ∀ᶠ x in 𝓝 x₀,
      ∀ (m : ℤ) u, (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u →
        d.sphere.support x.1 = {(d.marks q.1)[q.2], u} →
        (∃ u', (d.around q'.1 q'.2)[((m + r) % (d.around q.1 q.2).length).toNat]? = some u' ∧
          d.sphere.support (f x).1 = {(d.marks q'.1)[q'.2], u'}) ∧
        ∀ (a : Unmarked _) γ γ', (a : OnePoint ℂ) = c x → IsTurned q m (a := a) γ →
          IsTurned q' (m + r) γ' → ε.trans (γ.map g) =
            (wordPath _ (closedBraidLongitude.strand β (place q))).trans γ' := by
  by_cases hT : 0 < (d.around q.1 q.2).length
  swap
  · refine ⟨0, fun x₀ _ => .of_forall fun x m u hu => ?_⟩
    have := (List.getElem?_eq_some_iff.1 hu).1
    omega
  obtain ⟨hq, hqs, hqβ⟩ := hq
  obtain ⟨σ, Λ, r, hΛ, hr⟩ := hc.exists_turn hiso hf hq hqs hfq
  have hlen : (d.around q'.1 q'.2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture q'.1 q'.2).label_ends.length_eq, hqs,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  have hmap {x y z : Unmarked (size d.marks)} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z) : (p.trans p').map g = (p.map g).trans (p'.map g) :=
    (FundamentalGroupoid.map g).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) p p'
  -- a point over the puncture
  have hσ : Real.exp σ ≤ 1 := Real.exp_le_one_iff.2 hΛ.nonpos
  have hσ₀ := Real.exp_pos σ
  let s (θ : ℝ) : polarStrip := ⟨(Real.exp σ / 2, θ), ⟨by positivity, by linarith⟩, mem_univ _⟩
  have hs (θ : ℝ) : (s θ).1.1 < Real.exp σ := half_lt_self hσ₀
  have hoff (j : Fin (size d.marks)) : ∃ γ : Path.Homotopic.Quotient (above _)
      (polar j (s (Real.pi / 2))), IsOff γ :=
    exists_isOff (z := Complex.I) rfl rfl (by simp [s, Complex.exp_ofReal_re, hσ₀])
  obtain ⟨γ₀, h₀⟩ := hoff (place q)
  obtain ⟨γ₁, h₁⟩ := hoff (place q')
  have hpolar {x y : polarStrip} (hx : x.1.1 < Real.exp σ) (hy : y.1.1 < Real.exp σ)
      {a b : Unmarked (size d.marks)} (ha : a = polar (place q) x) (hb : b = polar (place q) y)
      {γ : Path.Homotopic.Quotient a b} (hγ : IsAbout (place q) x.1.2 y.1.2 γ) :
      IsAbout (place q') (Λ (Real.log x.1.1 + x.1.2 * Complex.I)).im
        (Λ (Real.log y.1.1 + y.1.2 * Complex.I)).im (γ.map g) := by
    subst ha hb
    exact hΛ.isAbout_map hg hx hy hγ
  -- one turn around the puncture, and the way from the point over its image
  let ψ : ℝ := (Λ (Real.log (Real.exp σ / 2) + (Real.pi / 2 : ℝ) * Complex.I)).im
  have hturn := polar_add (j := place q) (x := s (Real.pi / 2)) (y := s (Real.pi / 2 + 2 * Real.pi))
    1 rfl (by simp [s])
  obtain ⟨τ, hτ⟩ := exists_isAbout (s (Real.pi / 2)) _ rfl hturn.symm
  have hτ' : IsAbout (place q') ψ (ψ + 2 * Real.pi) (τ.map g) := by
    convert hpolar (hs _) (hs _) rfl hturn.symm hτ using 1
    have h := congrArg Complex.im
      (hΛ.add_two_pi (Real.log (Real.exp σ / 2) + (Real.pi / 2 : ℝ) * Complex.I))
    rw [Complex.add_im] at h
    convert h.symm using 2
    · simp
    · simp only [s]
      push_cast
      ring_nf
  obtain ⟨hy, hy'⟩ := hΛ.exists_polar hg (hs (Real.pi / 2))
  obtain ⟨δ, hδ⟩ := exists_isAbout (s (Real.pi / 2)) _ rfl hy'
  obtain ⟨n, hn⟩ := exists_turn_eq (place q).pos hε h₀ h₁ hτ (ψ := ψ) (δ := δ)
    (by rw [← hqβ]; exact hτ') (by rw [← hqβ]; exact hδ)
  refine ⟨r + (if q'.1 then n else -n) * (d.around q'.1 q'.2).length, fun x₀ hx₀ => ?_⟩
  filter_upwards [hc.eventually_support_eq hq hqs hΛ hr hx₀, hc.eventually_polar q σ hx₀] with
    x hx hx' m u hu hxu
  refine ⟨?_, fun a γ γ' ha hγ hγ' => ?_⟩
  · rw [← add_assoc, hlen, Int.add_mul_emod_self_right]
    exact hx m u hu hxu
  · obtain ⟨w, hw, hwm, hcx⟩ := hx' m u hu hxu
    let y : polarStrip := ⟨(Real.exp w.re, w.im), ⟨Real.exp_pos _,
      (Real.exp_lt_exp.2 hw).trans_le hσ⟩, mem_univ _⟩
    have ha' : a = polar (place q) y := Subtype.ext ((ha.trans hcx).trans (by
      simp only [polar, ContinuousMap.coe_mk, y]
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]))
    obtain ⟨α, hα⟩ := exists_isAbout (s (Real.pi / 2)) y rfl ha'
    have hα' : IsAbout (place q') ψ (sideAngle q'.1 (t q' (m + r))) (α.map g) := by
      convert hpolar (hs _) (Real.exp_lt_exp.2 hw) rfl ha' hα using 1
      simp only [y]
      rw [Real.log_exp, Complex.re_add_im, (hr w hw).2 hT m hwm, hq]
    rw [hγ.eq (hc.isTurned hT h₀ (hwm ▸ hα : IsAbout _ _ (sideAngle q.1 (t q m)) α)), hmap,
      ← Path.Homotopic.Quotient.trans_assoc, hn, wordPath_mul]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← add_assoc] at hγ'
    rw [← hqβ, hγ'.eq ((hc.isTurned (hlen ▸ hT) h₁ (hδ.trans hα')).zpow_trans (hlen ▸ hT) n)]

/-- **One wall at each puncture.**  A map of the decorated sphere that is isotopic to the identity
and acts on the loops around the punctures like the braid `β` has the ribbon braid `(β, r)` if `r`
is right for one wall at each puncture. -/
theorem hasRibbonBraid {f : d.sphere.Space ≃ₜ d.sphere.Space}
    (hiso : Homeomorph.IsotopicThrough ⊤ 1 f)
    (hf : ∀ x, d.sphere.labelAt (f x) = d.sphere.labelAt x) {β : BraidGroup (size d.marks)}
    {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}
    (hπ : ∀ q, (π q).1 = q.1 ∧ d.strand (π q).1 (π q).2 = d.strand q.1 q.2 ∧
      place (π q) = BraidGroup.toPerm _ β (place q))
    (hfπ : ∀ q x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} →
      d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2]})
    {g : C(Unmarked (size d.marks), Unmarked (size d.marks))}
    (hg : ∀ a, (g a : OnePoint ℂ) = c (f (c.symm a)))
    {ε : Path.Homotopic.Quotient (above _) (g (above _))}
    (hε : ∀ w, ε.trans ((wordPath _ w).map g) =
      (wordPath _ (artinRepresentation _ β w)).trans ε)
    (hr : ∀ (q : Puncture d.marks) x₀, d.sphere.support x₀.1 = {(d.marks q.1)[q.2]} →
      0 < (d.around q.1 q.2).length → ∃ᶠ x in 𝓝 x₀, ∃ (m : ℤ) (u u' : ℕ) (a : Unmarked _)
        (γ : Path.Homotopic.Quotient (above _) a) (γ' : Path.Homotopic.Quotient (above _) (g a)),
        (d.around q.1 q.2)[(m % (d.around q.1 q.2).length).toNat]? = some u ∧
        d.sphere.support x.1 = {(d.marks q.1)[q.2], u} ∧
        (d.around (π q).1 (π q).2)[((m + r q) % (d.around q.1 q.2).length).toNat]? = some u' ∧
        d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2], u'} ∧
        (a : OnePoint ℂ) = c x ∧ IsTurned q m γ ∧ IsTurned (π q) (m + r q) γ' ∧
        ε.trans (γ.map g) = (wordPath _ (closedBraidLongitude.strand β (place q))).trans γ') :
    HasRibbonBraid h f β π r := by
  refine ⟨hπ, hfπ, c, g, ε, hc.isEquatorChart, hg, hε, fun q x₀ hx₀ => ?_⟩
  obtain ⟨r', hr'⟩ := hc.exists_turned hiso hf (hπ q) (hfπ q) hg hε
  by_cases hT : 0 < (d.around q.1 q.2).length
  swap
  · refine .of_forall fun x m u hu => ?_
    have := (List.getElem?_eq_some_iff.1 hu).1
    omega
  have hlen : (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture (π q).1 (π q).2).label_ends.length_eq, (hπ q).2.1,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  -- both numbers lead to the same wall
  obtain ⟨n, hn⟩ : ∃ n : ℤ, r' = r q + n * (d.around q.1 q.2).length ∧
      wordPath _ (FreeGroup.of (place (π q)) ^ (if (π q).1 then n else -n)) = .refl _ := by
    obtain ⟨x, ⟨m, u, u', a, γ, γ', hu, hx, hu', hfx, ha, hγ, hγ', he⟩, hx'⟩ :=
      ((hr q x₀ hx₀ hT).and_eventually (hr' x₀ hx₀)).exists
    obtain ⟨⟨v, hv, hfx'⟩, he'⟩ := hx' m u hu hx
    obtain rfl : u' = v := by
      have h : u' ∈ d.sphere.support (f x).1 := by simp [hfx]
      rw [hfx', Finset.mem_insert, Finset.mem_singleton] at h
      exact h.resolve_left (isInward_of_getElem? _ hu').1.1.symm
    have hnd : (d.around (π q).1 (π q).2).Nodup := by
      obtain ⟨-, star, hs, hn, -⟩ := (d.isPuncture (π q).1 (π q).2).isAround
      exact (List.nodup_cons.1 (hn.sublist hs)).2
    have e := (List.getElem?_inj (List.getElem?_eq_some_iff.1 hu').1 hnd).1 (hu'.trans hv.symm)
    have e' : (m + r q) % (d.around q.1 q.2).length = (m + r') % (d.around q.1 q.2).length := by
      have h₁ := Int.emod_nonneg (m + r q) (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
      have h₂ := Int.emod_nonneg (m + r') (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
      omega
    obtain ⟨n, hn⟩ := Int.ModEq.dvd e'
    have hr' : r' = r q + n * (d.around q.1 q.2).length := by linarith
    refine ⟨n, hr', ?_⟩
    have h₃ := hγ'.zpow_trans (hlen ▸ hT) (if (π q).1 then n else -n)
    have h₄ := he.symm.trans (he' a γ _ ha hγ (by
      rw [hr', ← add_assoc]
      convert h₃ using 3
      · split_ifs <;> simp
      · rw [hlen]))
    have h₅ := congrArg (fun p => (Path.Homotopic.Quotient.symm (wordPath _
      (closedBraidLongitude.strand β (place q)))).trans (p.trans γ'.symm)) h₄
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h₅
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h₅
    exact h₅.symm
  filter_upwards [hr' x₀ hx₀] with x hx m u hu hxu
  obtain ⟨h₁, h₂⟩ := hx m u hu hxu
  rw [hn.1, ← add_assoc, Int.add_mul_emod_self_right] at h₁
  refine ⟨h₁, fun a γ γ' ha hγ hγ' => h₂ a γ γ' ha hγ ?_⟩
  have h₃ := hγ'.zpow_trans (hlen ▸ hT) (if (π q).1 then n else -n)
  rw [hn.2, Path.Homotopic.Quotient.refl_trans, hlen] at h₃
  rw [hn.1, ← add_assoc]
  convert h₃ using 3
  split_ifs <;> simp

/-- **Maps of decorated spheres have ribbon braids** if they are isotopic to the identity and carry
punctures to like punctures.  Such a map is isotopic to a product of exchanges, one for each letter
of a word for the braid. -/
theorem exists_hasRibbonBraid {f : d.sphere.Space ≃ₜ d.sphere.Space}
    (hiso : Homeomorph.IsotopicThrough ⊤ 1 f)
    (hf : ∀ x, d.sphere.labelAt (f x) = d.sphere.labelAt x) {π : Equiv.Perm (Puncture d.marks)}
    (hπ : ∀ q, (π q).1 = q.1 ∧ d.strand (π q).1 (π q).2 = d.strand q.1 q.2)
    (hfπ : ∀ q x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} →
      d.sphere.support (f x).1 = {(d.marks (π q).1)[(π q).2]}) :
    ∃ u r, Homeomorph.IsotopicThrough (Homeomorph.preserving (((↑) : ℂ → OnePoint ℂ) ''
        Braid.SphereMotion.natPoints (size d.marks))) ((c.symm.trans f).trans c)
          (exchangeWord _ u).onePointCongr ∧
      HasRibbonBraid h f (FreeGroup.lift BraidGroup.σ u) π r := by
  let e := Equiv.ofBijective _ (bijective_place (marks := d.marks))
  have he (q) : e.permCongr π (place q) = place (π q) :=
    congrArg (fun q => e (π q)) (e.symm_apply_apply q)
  let F := (c.symm.trans f).trans c
  have hσ (j : Fin (size d.marks)) : F ((j : ℂ) : OnePoint ℂ) = (e.permCongr π j : ℂ) := by
    obtain ⟨q, rfl⟩ := bijective_place.2 j
    obtain ⟨x, hx⟩ := exists_support_eq_mark d q
    rw [he, ← hc.isEquatorChart.2.2.1 x q hx, ← hc.isEquatorChart.2.2.1 (f x) (π q) (hfπ q x hx)]
    exact congrArg (fun x => c (f x)) (c.symm_apply_apply x)
  obtain ⟨g, hg⟩ := exists_unmarkedMap hσ
  obtain ⟨u, ε, hu, hβ, hε⟩ := exists_braid_of_isotopic (hiso.transport c).symm hσ hg
  have hπ' (q) : (π q).1 = q.1 ∧ d.strand (π q).1 (π q).2 = d.strand q.1 q.2 ∧
      place (π q) = BraidGroup.toPerm _ (FreeGroup.lift BraidGroup.σ u) (place q) :=
    ⟨(hπ q).1, (hπ q).2, ((hβ _).trans (he q)).symm⟩
  choose r hr using fun q => hc.exists_turned hiso hf (hπ' q) (hfπ q) hg hε
  exact ⟨u, r, hu, hπ', hfπ, c, g, ε, hc.isEquatorChart, hg, hε, hr⟩

end IsRadialChart

end DefectTQFT.RTDefect
