import Canon.CobordismLow.Structured.Proofs.Generic.Thinning

/-!
# Moved members thin over a window, from a part of them

The criterion for a moved member to be thin over a window only needs the perturbation to be thin
on the points which the move carries into the window, which may be fewer: with collars the
genericity is known only in an open set where the member has its collar.

## Main results

* `CobordismProgram.Collar.isThinOver_moveFamily_of_subset`.
-/

open Set Filter Canon Canon.Bordism CobordismLow CobordismLow.Generic
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Collar

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory}

/-- A moved member is thin over a window where the points which the move carries into the window lie
in a set which a perturbation makes thin, and the move is that perturbation near them. -/
theorem isThinOver_moveFamily_of_subset {θ : BordismFamily n m k b.len}
    {F : Move n N (TopologicalSimplex b.len)} (h : F.Fits θ) (s : TopologicalSimplex b.len)
    {lo hi : Fin n → ℝ} {f : ((Fin N → ℝ) × (Fin n → ℝ)) → (Fin N → ℝ) × (Fin n → ℝ)}
    (hwin : ∀ x, inclPoint N (x, s) ∈ θ.total → (x + F.change (x, s)).2 ∈ Icc lo hi →
      ∀ᶠ y in 𝓝 x, F.change (y, s) = f y)
    {U : Set ((Fin N → ℝ) × (Fin n → ℝ))}
    (hwinU : ∀ x, inclPoint N (x, s) ∈ θ.total → (x + F.change (x, s)).2 ∈ Icc lo hi → x ∈ U)
    (hthin : IsThinImage ({x | inclPoint N (x, s) ∈ θ.total} ∩ U) f) :
    IsThinOver h.moveFamily s lo hi := by
  have hmem : ∀ e ∈ memberOver h.moveFamily s lo hi, ∃ x, (inclPoint N (x, s) ∈ θ.total ∧ x ∈ U) ∧
      inclLinear n N (x + f x) = e ∧ fibreDeriv F.change (x, s) = fderiv ℝ f x ∧
      F.apply (inclPoint N (x, s)) = (e, s) := by
    rintro e ⟨he, hwe⟩
    rw [h.total_moveFamily] at he
    obtain ⟨p, hp, hpe⟩ := he
    obtain ⟨⟨x, s'⟩, rfl⟩ := exists_inclPoint (h.chart.zero p hp)
    have hpe' := hpe
    rw [F.apply_inclPoint, inclPoint_eq] at hpe'
    have h1 : inclLinear n N (F.chartMap (x, s')) = e := congrArg Prod.fst hpe'
    have h2 : s' = s := congrArg Prod.snd hpe'
    subst h2
    have hev : (fun y => F.change (y, s')) =ᶠ[𝓝 x] f :=
      hwin x hp (by rw [← h1] at hwe; exact hwe)
    refine ⟨x, ⟨hp, hwinU x hp (by rw [← h1] at hwe; exact hwe)⟩, ?_, hev.fderiv_eq, hpe⟩
    rw [← h1]
    exact congrArg (fun v => inclLinear n N (x + v)) hev.self_of_nhds.symm
  refine ⟨fun y t ht htc a ha a' ha' => ?_, fun i y => subset_empty_iff.1 ?_⟩
  · -- the first coordinates embed a part of a fibre into a fibre of the thin image
    have hsub : projLinear n N '' t ⊆ {e | e ∈ (fun x => x + f x) ''
        ({x | inclPoint N (x, s) ∈ θ.total} ∩ U) ∧ e.2 = y} := by
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨x, hx, rfl, -, -⟩ := hmem e (ht he).1
      exact ⟨⟨x, hx, (projLinear_inclLinear _).symm⟩, (ht he).2⟩
    have hincl : ∀ e ∈ t, inclLinear n N (projLinear n N e) = e := fun e he => by
      obtain ⟨x, -, rfl, -, -⟩ := hmem e (ht he).1
      rw [projLinear_inclLinear]
    rw [← hincl a ha, ← hincl a' ha']
    exact congrArg _ (hthin.isTotallyDisconnected y _ hsub
      (htc.image _ (projLinear n N).continuous.continuousOn) (mem_image_of_mem _ ha)
      (mem_image_of_mem _ ha'))
  · refine (interior_mono ?_).trans (hthin.interior_critical i y).le
    rintro _ ⟨e, ⟨he, hey, hcrit⟩, rfl⟩
    obtain ⟨x, hx, rfl, hder, happ⟩ := hmem e he
    refine ⟨x, ⟨hx, hey, ?_⟩, rfl⟩
    by_contra hall
    push Not at hall
    refine hcrit fun w => ?_
    obtain ⟨v, hv, hvw⟩ := hall w
    refine ⟨inclLinear n N (v + fderiv ℝ f x v), ?_, hvw⟩
    rw [h.total_moveFamily, ← happ, ← F.map_verticalTangent h.chart.zero h.chart.total hx.1,
      verticalTangent_inclPoint h.chart.zero, ← hder, ← F.tangentMap_inclLinear (x, s) v]
    exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem
      (Submodule.span_mono (tangentConeAt_mono inter_subset_left) hv))

end CobordismProgram.Collar
