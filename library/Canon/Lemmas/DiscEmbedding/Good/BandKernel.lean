import Canon.Lemmas.DiscEmbedding.Good.BandLoops
import Canon.Lemmas.DiscEmbedding.Grope.CompactRelations

/-!
# The meridian of a compressing disc dies twice over

Let a torus, compressed along one curve by two parallels of a disc, be read in `ℝ × ℂ` near a
point of the disc: there it lies in the core with the band over it.  If the other curve of the
torus, pushed off it, is null-homotopic in `W`, then the circle round the band is in the
commutator subgroup of the kernel of `π₁` of the complement of the compressed torus in `W`: it is
the commutator of a meridian of the torus and of that curve.

## Main results

* `DiscEmbedding.mem_commutator_ker_of_band`.
-/

open Set Function
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)
open scoped unitInterval commutatorElement

noncomputable section

namespace DiscEmbedding

/-- **The circle round the band lies in the commutator subgroup of the kernel.**  Let `g` be
continuous of period one into `W` and send the complement of the core with the band into `S ⊆ W`.
If a period below the core is null-homotopic in `W`, then the circle `μ` round the band, carried
anywhere in `S`, is in `⁅K, K⁆` for the kernel `K` of `π₁ S → π₁ W`. -/
theorem mem_commutator_ker_of_band {M : Type*} [TopologicalSpace M] {S W : Set M} (hSW : S ⊆ W)
    {c e : ℝ} (he₀ : 0 ≤ e) (he : e < 1 / 2) {g : ℝ × ℂ → M} (hg : Continuous g)
    (hgW : ∀ p, g p ∈ W) (hgS : ∀ p ∉ bandSet c e, g p ∈ S)
    (hper : ∀ p, g (p.1 + 1, p.2) = g p) {r h : ℝ} (hr : e / 2 < r) (hr' : r < 1 / 2)
    (hh : 0 < h) {x : S} {μ : Path x x}
    (hμ : ∀ t : I, (μ t : M) = g (c + r * Real.cos (2 * Real.pi * t),
      ⟨r * Real.sin (2 * Real.pi * t), h⟩))
    {y₁ : ℝ} {w₁ : ℂ} (hw₁ : w₁.im < 0) {xv : W} {v : Path xv xv}
    (hv : ∀ t : I, (v t : M) = g (y₁ + t, w₁))
    (hnull : fromPath (Path.Homotopic.Quotient.mk v) = 1) {y : S} (γ : Path x y) :
    fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk μ)) ∈
      ⁅(inclusionHom hSW y).ker, (inclusionHom hSW y).ker⁆ := by
  classical
  let f : ℝ × ℂ → S := fun p => if hp : p ∈ bandSet c e then x else ⟨g p, hgS p hp⟩
  have hfv : ∀ p, p ∉ bandSet c e → (f p : M) = g p := fun p hp => by simp [f, hp]
  have hfc : ContinuousOn f (bandSet c e)ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hg.comp continuous_subtype_val).subtype_mk (fun p => hgS p.1 p.2) |>.congr
      fun p => Subtype.ext (hfv p.1 p.2).symm
  have hfper : ∀ p ∉ bandSet c e, f (p.1 + 1, p.2) = f p := fun p hp => by
    have hp' : (p.1 + 1, p.2) ∉ bandSet c e := by
      simpa using mt (mem_bandSet_add_iff (p := p) (c := c) (e := e) 1).1 hp
    exact Subtype.ext (by rw [hfv p hp, hfv _ hp', hper])
  have hμoff : ∀ t : ℝ, (c + r * Real.cos (2 * Real.pi * t),
      (⟨r * Real.sin (2 * Real.pi * t), h⟩ : ℂ)) ∉ bandSet c e := by
    rintro t ⟨h1, h2 | ⟨-, n, hn⟩⟩
    · exact hh.ne' h2
    have hr0 : 0 < r := by linarith
    have hsin : Real.sin (2 * Real.pi * t) = 0 :=
      (mul_eq_zero.1 (show r * Real.sin (2 * Real.pi * t) = 0 from h1)).resolve_left hr0.ne'
    have hcos : Real.cos (2 * Real.pi * t) = 1 ∨ Real.cos (2 * Real.pi * t) = -1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hsin] at this
      exact sq_eq_one_iff.1 (by linarith)
    have hn' : |r * Real.cos (2 * Real.pi * t) - n| ≤ e / 2 := by simpa using hn
    rw [abs_le] at hn'
    rcases le_or_gt n 0 with h3 | h3
    · have h3' : (n : ℝ) ≤ 0 := by exact_mod_cast h3
      rcases lt_or_eq_of_le h3 with h4 | h4
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h4
        rcases hcos with hc | hc <;> rw [hc] at hn' <;> linarith
      · subst h4
        rcases hcos with hc | hc <;> rw [hc] at hn' <;> norm_num at hn' <;> linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h3
      rcases hcos with hc | hc <;> rw [hc] at hn' <;> linarith
  have haoff : ∀ t : ℝ, (c + 1 / 2, polarPoint (1, t)) ∉ bandSet c e := by
    rintro t ⟨h1, h2 | ⟨-, n, hn⟩⟩
    · have h3 : polarPoint (1, t) = 0 := Complex.ext h1 h2
      simp [polarPoint, circlePoint_ne_zero] at h3
    · have hn' : |(1 / 2 : ℝ) - n| ≤ e / 2 := by simpa using hn
      rw [abs_le] at hn'
      rcases le_or_gt n 0 with h3 | h3
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast h3
        linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h3
        linarith
  have hvoff : ∀ s : ℝ, (s, w₁) ∉ bandSet c e := by
    rintro s ⟨-, h2 | ⟨h2, -⟩⟩ <;> simp only at h2 <;> linarith
  -- the circle round the core and the period below it, as loops
  have hpolar : Continuous fun t : ℝ => polarPoint (1, t) := by
    unfold polarPoint circlePoint
    fun_prop
  let a : Path (f (c + 1 / 2, polarPoint (1, 0))) (f (c + 1 / 2, polarPoint (1, 0))) :=
    { toFun := fun t => f (c + 1 / 2, polarPoint (1, (t : ℝ)))
      continuous_toFun := hfc.comp_continuous
        (continuous_const.prodMk (hpolar.comp continuous_subtype_val)) fun t => haoff t
      source' := by simp
      target' := by
        simp [polarPoint, (circlePoint_eq_one_iff (θ := (1 : ℝ))).2 ⟨1, by simp⟩,
          (circlePoint_eq_one_iff (θ := (0 : ℝ))).2 ⟨0, by simp⟩] }
  let v' : Path (f (y₁, w₁)) (f (y₁, w₁)) :=
    { toFun := fun t => f (y₁ + t, w₁)
      continuous_toFun := hfc.comp_continuous (by fun_prop) fun t => hvoff _
      source' := by simp
      target' := by simpa using hfper (y₁, w₁) (hvoff y₁) }
  obtain ⟨wv, wa, hband⟩ := exists_whisker_band he₀ he hfc hfper hr hr' hh (μ := μ)
    (fun t => Subtype.ext (by rw [hμ t, hfv _ (hμoff t)])) one_pos (θ := 0) (a := a)
    (fun t => by simp [a]) hw₁ (v := v') (fun t => rfl)
  -- both die in `W`
  have ha1 : inclusionHom hSW _ (fromPath (Path.Homotopic.Quotient.mk a)) = 1 := by
    refine congrArg fromPath (Path.Homotopic.Quotient.eq.2 ⟨?_⟩)
    refine
      { toFun := fun p => ⟨g (c + 1 / 2,
          (1 - ((p.1 : ℝ) : ℂ)) * polarPoint (1, p.2) + ((p.1 : ℝ) : ℂ) * polarPoint (1, 0)),
          hgW _⟩
        continuous_toFun := (hg.comp (continuous_const.prodMk
          (((continuous_const.sub (by fun_prop)).mul (hpolar.comp (by fun_prop))).add
            (by fun_prop)))).subtype_mk _
        map_zero_left := fun t => ?_
        map_one_left := fun t => ?_
        prop' := fun s t ht => ?_ }
    · refine Subtype.ext ?_
      show g _ = (f _ : M)
      rw [hfv _ (haoff _)]
      simp
    · refine Subtype.ext ?_
      show g _ = (f _ : M)
      rw [hfv _ (haoff _)]
      simp
    · have h10 : polarPoint (1, ((t : ℝ))) = polarPoint (1, 0) := by
        rcases ht with rfl | rfl <;> simp [polarPoint,
          (circlePoint_eq_one_iff (θ := (1 : ℝ))).2 ⟨1, by simp⟩,
          (circlePoint_eq_one_iff (θ := (0 : ℝ))).2 ⟨0, by simp⟩]
      refine Subtype.ext ?_
      show g _ = (f _ : M)
      rw [hfv _ (haoff _), h10]
      ring_nf
  have hv1 : inclusionHom hSW _ (fromPath (Path.Homotopic.Quotient.mk v')) = 1 := by
    have hb : inclusion hSW (f (y₁, w₁)) = xv := Subtype.ext (by
      rw [coe_inclusion, hfv _ (hvoff _)]
      simpa using (hv 0).symm)
    have hcast : v'.map (ContinuousMap.inclusion hSW).continuous = v.cast hb hb :=
      Path.ext (funext fun t => Subtype.ext (by
        show (f (y₁ + (t : ℝ), w₁) : M) = (v t : M)
        rw [hfv _ (hvoff _), hv t]))
    show fromPath (Path.Homotopic.Quotient.mk (v'.map _)) = 1
    rw [hcast]
    subst hb
    exact hnull
  have key : ∀ {z : S} (w : Path x z) (l : Path z z),
      inclusionHom hSW z (fromPath (Path.Homotopic.Quotient.mk l)) = 1 →
        fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk
          ((w.trans l).trans w.symm))) ∈ (inclusionHom hSW y).ker := fun {z} w l hl => by
    rw [inclusionHom] at hl ⊢
    refine MonoidHom.mem_ker.2 ?_
    rw [FundamentalGroup.mk_trans_trans_symm]
    refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ γ _).trans ?_
    refine (congrArg _ ((FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ w.symm _).trans
      ((congrArg _ hl).trans (map_one _)))).trans ?_
    exact map_one _
  rw [hband, map_commutatorElement, map_inv, map_inv]
  exact Subgroup.commutator_mem_commutator (inv_mem (key wv v' hv1)) (inv_mem (key wa a ha1))

end DiscEmbedding
