import Canon.Lemmas.Skein.CoverRegular

/-!
# General position by a small shear

`Skein.IsBandFamilyMod.exists_isRegularMod_shear` puts the cores of a family of bands of `ℝ³`
modulo a lattice of horizontal vectors in general position by a shear.  As the good directions are
dense, the shear can be chosen small.

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_isRegularMod_shear_lt`: the shear moves the first coordinate
  by less than a given multiple of the height.
-/

open Set Diagram Knot.RegularProjection Skein
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

variable {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
  {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **General position by a small shear.**  Some horizontal shear which moves the first coordinate
by less than `ε` times the height puts the cores of a family of bands modulo a countable subgroup of
horizontal vectors in general position. -/
theorem exists_isRegularMod_shear_lt (hb : IsBandFamilyMod Γ b)
    (hΓc : (Γ : Set (EuclideanSpace ℝ (Fin 3))).Countable) (hΓ : ∀ g ∈ Γ, g 2 = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 ∧ |w 0| < ε ∧
      IsRegularMod Γ fun i s => shear w 1 (b i (s, 0)) := by
  have : Countable Γ := hΓc.to_subtype
  set c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s => b i (s, 0)
  have hcs : ∀ i, ContDiff ℝ ∞ (c i) := fun i => (hb.1 i).comp (contDiff_id.prodMk contDiff_const)
  have hcd : ∀ i s, deriv (c i) s ≠ 0 := fun i s h0 => by
    have hl : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
    have hd : DifferentiableAt ℝ (b i) (s, 0) := (hb.1 i).differentiable (by simp) _
    simpa using hb.2.2.1 i s 0 (by simp) (((hd.hasFDerivAt.comp_hasDerivAt s hl).deriv.symm.trans
      h0).trans (map_zero _).symm)
  obtain ⟨v, ⟨hv, hvε⟩, hv1, hv2, hv3⟩ := (dense_regular_directions_of_countable
    (γ := fun (x : Fin n × Γ) s => c x.1 s + (x.2 : EuclideanSpace ℝ (Fin 3)))
    fun x => ((hcs x.1).add contDiff_const).of_le (WithTop.coe_le_coe.2 le_top)).inter_open_nonempty
    {v | v 2 ≠ 0 ∧ |v 0| < ε * |v 2|}
    ((isOpen_ne_fun (coord 2).continuous continuous_const).inter
      (isOpen_lt (coord 0).continuous.abs (continuous_const.mul (coord 2).continuous.abs)))
    ⟨EuclideanSpace.single 2 1, by simp, by simpa using hε⟩
  simp only [deriv_add_const] at hv1 hv2
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v 0 / v 2, v 1 / v 2, 0] with hw
  have hw2 : w 2 = 0 := by simp [hw]
  -- points of one shadow differ by a multiple of `v`
  have hadd : ∀ (p : EuclideanSpace ℝ (Fin 3)) (g : Γ),
      shear w 1 p + (g : EuclideanSpace ℝ (Fin 3)) = shear w 1 (p + g) := fun p g => by
    rw [map_add, shear_apply_of_apply_two_eq_zero w 1 (hΓ _ g.2)]
  have hpair : ∀ (p q : EuclideanSpace ℝ (Fin 3)) (g : Γ),
      vertProj (shear w 1 p) = vertProj (shear w 1 q + g) → shear w 1 p ≠ shear w 1 q + g →
      ∃ r : ℝ, r ≠ 0 ∧ p - (q + g) = r • v := fun p q g h hne => by
    rw [hadd] at h hne
    have h1 := sub_eq_smul_of_vertProj_shear_eq hv h
    exact ⟨_, fun h0 => hne (congrArg _ (sub_eq_zero.1 (by rw [h1, h0, zero_smul]))), h1⟩
  have hzero : ∀ p : EuclideanSpace ℝ (Fin 3), vertProj (shear w 1 p) = 0 →
      p = (p 2 / v 2) • v := fun p hp => by
    simpa using sub_eq_smul_of_vertProj_shear_eq hv (p := p) (q := 0)
      (by rw [← hw, hp, map_zero]; ext k; fin_cases k <;> simp [vertProj])
  have hderiv : ∀ i t, deriv (fun x => shear w 1 (c i x)) t = shear w 1 (deriv (c i) t) :=
    fun i t => deriv_shear_comp w 1 ((hcs i).differentiable (by simp) t)
  refine ⟨w, hw2, ?_, fun i t h0 => ?_, fun i j s t g hg h hne => ?_,
    fun i j k s t u g hg g' hg' h h' => ?_⟩
  · simpa [hw, abs_div] using (div_lt_iff₀ (abs_pos.2 hv)).2 hvε
  · rw [hderiv] at h0
    exact hv1 (i, 0) t (hcd i t) (Submodule.mem_span_singleton.2 ⟨_, (hzero _ h0).symm⟩)
  · obtain ⟨r, hr, hrv⟩ := hpair _ _ ⟨g, hg⟩ h hne
    have hli := hv2 (i, 0) (j, ⟨g, hg⟩) s t r hr (by simpa using hrv)
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h2 := hzero (x • deriv (c i) s + y • deriv (c j) t) (by
      rw [← hxy, map_add, map_smul, map_smul, ← hderiv, ← hderiv]
      ext k
      fin_cases k <;> simp [vertProj, c])
    have h3 := Fintype.linearIndependent_iff.1 hli
      ![x, y, -((x • deriv (c i) s + y • deriv (c j) t) 2 / v 2)] (by
        rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val]
        rw [neg_smul, ← h2, add_neg_cancel])
    exact ⟨h3 0, h3 1⟩
  · by_contra! hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨x, hx, hxv⟩ := hpair _ _ ⟨g, hg⟩ h h1
    obtain ⟨y, hy, hyv⟩ := hpair _ _ ⟨g', hg'⟩ h' h2
    have hxy : c i s - (c k u + (g' + g)) = (x + y) • v := by
      rw [add_smul, ← hxv, ← hyv]
      abel
    refine hv3 (i, 0) (j, ⟨g, hg⟩) (k, ⟨g' + g, Γ.add_mem hg' hg⟩) s t u x y hx hy (fun h0 => h3 ?_)
      (by simpa using hxv) (by rw [← hyv]; simp only; abel)
    rw [h0, zero_smul, sub_eq_zero] at hxy
    exact (congrArg (shear w 1) hxy).trans (hadd _ ⟨g' + g, Γ.add_mem hg' hg⟩).symm

end ComparisonTheorems.AnnulusClosure
