/-
Maps isotopic to the map of a braid act on paths like the braid.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.BraidMap

/-!
# Paths and maps that are isotopic to the map of a braid

Let a map of the sphere be isotopic to the map of a braid, by an isotopy that is constant near the
marked points.  Then it acts on loops and on paths straight to the marked points like the braid.

## Main result

* `DefectTQFT.RTDefect.exists_path_of_isotopy`
-/

open OnePoint Set
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)
open scoped Topology

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ} {V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1))}
  {β : BraidGroup N} {B : OnePoint ℂ ≃ₜ OnePoint ℂ}

/-- The word of the image of a path straight to a point near a marked point. -/
theorem IsBraidMap.word_off (hV : IsPathValue V) (hB : IsBraidMap V β B)
    {g : C(Unmarked N, Unmarked N)} (hg : ∀ a, (g a : OnePoint ℂ) = B a) (j : Fin N) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 4) (hz' : 0 < z.im) {a : Unmarked N}
    (ha : (a : OnePoint ℂ) = ((j + z : ℂ) : OnePoint ℂ)) {γ : Path.Homotopic.Quotient (above N) a}
    (hγ : IsOff γ) : V _ _ (γ.map g) = crossWord N (closedBraidLongitude.strand β j) := by
  have htip : (RTDefect.tip N j : OnePoint ℂ) =
      ((j + (1 / 4 : ℝ) * Complex.I : ℂ) : OnePoint ℂ) := by
    refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
    beta_reduce
    rw [max_self]
  obtain ⟨δ, hδ⟩ := exists_isOff (a := above N) (b := RTDefect.tip N j) (z := Complex.I) rfl htip
    (by simp)
  let q (t : unitInterval) : ℂ := AffineMap.lineMap ((1 / 4 : ℝ) * Complex.I) z (t : ℝ)
  have hq (t) : ‖q t‖ ≤ 1 / 4 := by
    have h := (convex_closedBall (0 : ℂ) (1 / 4)).lineMap_mem (x := (1 / 4 : ℝ) * Complex.I)
      (y := z) (by simp) (by simpa using hz) t.2
    simpa [q] using h
  have hq' (t) : 0 < (q t).im :=
    (convex_halfSpace_im_gt 0).lineMap_mem (by simp) hz' t.2
  let p : Path (RTDefect.tip N j) a := {
    toFun := fun t => ⟨((j + q t : ℂ) : OnePoint ℂ), ne_of_mem_slit N (i := 0) ⟨_, rfl, fun h => by
      simp [(hq' t).ne'] at h⟩⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (OnePoint.continuous_coe.comp ?_) _
      exact continuous_const.add (AffineMap.lineMap_continuous.comp continuous_subtype_val)
    source' := Subtype.ext (by simp [htip, q])
    target' := Subtype.ext (by simp [ha, q]) }
  have hp : IsOff (.mk p : Path.Homotopic.Quotient _ _) :=
    ⟨p, rfl, fun t => ⟨_, rfl, by simp [(hq' t).ne']⟩⟩
  have hp' : IsOff ((Path.Homotopic.Quotient.mk p).map g) :=
    ⟨p.map g.continuous, rfl, fun t => ⟨_, (hg _).trans (hB.translate j (hq t)), by
      simp [(hq' t).ne']⟩⟩
  rw [hV.map_mul (γ := δ) (δ := .mk p) rfl rfl rfl (by
    rw [hV.of_isOff hγ, hV.of_isOff hδ, hV.of_isOff hp, mul_one]), hV.of_isOff hp', mul_one,
    hB.tip hg j rfl rfl (w := 1) (by rw [hV.of_isOff hδ, map_one]), map_one, one_mul]

open Path.Homotopic.Quotient in
/-- **Maps isotopic to the map of a braid** act on paths like the braid, if the isotopy is constant
near the marked points. -/
theorem exists_path_of_isotopy (hV : IsPathValue V) (hB : IsBraidMap V β B)
    {H : C(unitInterval × OnePoint ℂ, OnePoint ℂ)} (hH : ∀ t, Function.Injective fun x => H (t, x))
    (h0 : ∀ x, H (0, x) = B x)
    (hnear : ∀ j : Fin N, ∀ᶠ x in 𝓝 ((j : ℂ) : OnePoint ℂ), ∀ t, H (t, x) = H (0, x)) :
    ∃ (g : C(Unmarked N, Unmarked N)) (ε : Path.Homotopic.Quotient (above N) (g (above N))),
      (∀ a, (g a : OnePoint ℂ) = H (1, a)) ∧
      (∀ w, ε.trans ((wordPath N w).map g) =
        (wordPath N (artinRepresentation N β w)).trans ε) ∧
      ∀ j : Fin N, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ (a : Unmarked N) (γ : Path.Homotopic.Quotient (above N) a)
        (γ' : Path.Homotopic.Quotient (above N) (g a)),
          (a : OnePoint ℂ) = ((j + z : ℂ) : OnePoint ℂ) → 0 < z.im → IsOff γ → IsOff γ' →
            ε.trans (γ.map g) = (wordPath N (closedBraidLongitude.strand β j)).trans γ' := by
  obtain ⟨b, hb⟩ := exists_unmarkedMap hB.apply_natCast
  have hmark (t) (a : Unmarked N) (k : Fin N) : H (t, a) ≠ (k : ℂ) := fun h => by
    set j := (BraidGroup.toPerm N β).symm k with hj
    refine a.2 j (hH t (h.trans ?_))
    beta_reduce
    rw [(hnear j).self_of_nhds t, h0, hB.apply_natCast, hj, Equiv.apply_symm_apply]
  let g : C(Unmarked N, Unmarked N) :=
    ⟨fun a => ⟨H (1, a), hmark 1 a⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let K : b.Homotopy g := {
    toFun := fun p => ⟨H (p.1, p.2), hmark _ _⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun a => Subtype.ext ((h0 a).trans (hb a).symm)
    map_one_left := fun a => rfl }
  have hK {a : Unmarked N} (γ : Path.Homotopic.Quotient (above N) a) :
      (γ.map b).trans (mk (K.evalAt a)) = (mk (K.evalAt _)).trans (γ.map g) := by
    obtain ⟨p, rfl⟩ := mk_surjective γ
    exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt K p)
  obtain ⟨ε, hε⟩ := (hV.bijective (above N) (b (above N))).surjective 1
  refine ⟨g, ε.trans (mk (K.evalAt _)), fun a => rfl, fun w => ?_, fun j => ?_⟩
  · have h3 : ε.trans ((wordPath N w).map b) =
        (wordPath N (artinRepresentation N β w)).trans ε := by
      refine (hV.bijective _ _).injective ?_
      rw [hV.trans, hV.trans, hε, one_mul, mul_one, hV.wordPath]
      exact hB.loop hb rfl rfl (hV.wordPath w)
    rw [trans_assoc, ← hK, ← trans_assoc, h3, trans_assoc]
  · have hc : Filter.Tendsto (fun z : ℂ => ((j + z : ℂ) : OnePoint ℂ)) (𝓝 0)
        (𝓝 ((j : ℂ) : OnePoint ℂ)) := by
      have : Continuous fun z : ℂ => ((j + z : ℂ) : OnePoint ℂ) :=
        OnePoint.continuous_coe.comp (continuous_const.add continuous_id)
      simpa using this.tendsto 0
    filter_upwards [hc.eventually (hnear j), Metric.closedBall_mem_nhds 0 (by norm_num :
      (0 : ℝ) < 1 / 4)] with z hz hz1 a γ γ' ha hz' hγ hγ'
    have hz1 : ‖z‖ ≤ 1 / 4 := by simpa using hz1
    have hoff : IsOff (mk (K.evalAt a)) := ⟨_, rfl, fun t => ⟨_, (show H (t, a) = _ by
      rw [ha, hz, h0, hB.translate j hz1]), by simp [hz'.ne']⟩⟩
    refine (hV.bijective _ _).injective ?_
    rw [trans_assoc, ← hK, hV.trans, hV.trans, hV.trans, hε, one_mul, hV.of_isOff hoff,
      hV.of_isOff hγ', mul_one, mul_one, hV.wordPath, hB.word_off hV hb j hz1 hz' ha hγ]

end DefectTQFT.RTDefect
