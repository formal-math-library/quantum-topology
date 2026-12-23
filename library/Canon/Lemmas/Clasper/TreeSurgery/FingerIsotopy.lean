/-
An isotopy which performs the surgery on one edge outside its near end, avoiding another slot.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Canon.Lemmas.Clasper.TreeSurgery.EdgeModel
import Canon.Lemmas.Clasper.TreeSurgery.NodeShear

/-!
# The finger of an edge

Away from the cylinder of its first end the clasp surgery map pushes a finger along the band and
back.  There it is the end of an ambient isotopy, and the isotopy can be chosen to avoid the tube
at either of the other two slots of the constituent at the first end.

## Main results

* `Clasper.TreeSurgery.exists_conjugationPath`: pulling the support of a diffeomorphism aside.
* `Clasper.TreeSurgery.exists_fingerIsotopy`: the isotopy.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper.TreeSurgery

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If `g` is fixed outside a compact set `S` of interior points and `h` is a supported isotopy,
the conjugates of `g` by the maps of `h`, read backwards and divided by the last one, form a
supported isotopy. -/
theorem exists_conjugationPath (h : SupportedIsotopy I M) (g : M ≃ₘ⟮I, I⟯ M) {S : Set M}
    (hS : IsCompact S) (hSi : S ⊆ I.interior M) (hgS : ∀ x, x ∉ S → g x = x) :
    ∃ P : SupportedIsotopy I M, P.support ⊆ h.support ∪ S ∧
      ∀ x, h.invFun 1 x ∉ S → P.toFun 1 x = g x := by
  have hgS' : ∀ x, x ∉ S → g.symm x = x := fun x hx => by
    conv_lhs => rw [← hgS x hx]
    exact g.symm_apply_apply x
  let t : ℝ → ℝ := fun v => 1 - v
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => t p.1 :=
    (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun _ : ℝ × M => (1 : ℝ) := contMDiff_const
  refine ⟨{
    toFun := fun v x =>
      h.toFun (t v) (g (h.invFun (t v) (h.toFun 1 (g.symm (h.invFun 1 x)))))
    invFun := fun v x =>
      h.toFun 1 (g (h.invFun 1 (h.toFun (t v) (g.symm (h.invFun (t v) x)))))
    support := h.support ∪ S
    left_inv := fun v x => by
      simp only [h.left_inv, h.right_inv, g.symm_apply_apply, g.apply_symm_apply]
    right_inv := fun v x => by
      simp only [h.left_inv, h.right_inv, g.symm_apply_apply, g.apply_symm_apply]
    contMDiff_toFun := by
      have a := h.contMDiff_invFun.comp (hc.prodMk contMDiff_snd)
      have b := h.contMDiff_toFun.comp (hc.prodMk (g.symm.contMDiff.comp a))
      have c := h.contMDiff_invFun.comp (ht.prodMk b)
      exact h.contMDiff_toFun.comp (ht.prodMk (g.contMDiff.comp c))
    contMDiff_invFun := by
      have a := h.contMDiff_invFun.comp (ht.prodMk contMDiff_snd)
      have b := h.contMDiff_toFun.comp (ht.prodMk (g.symm.contMDiff.comp a))
      have c := h.contMDiff_invFun.comp (hc.prodMk b)
      exact h.contMDiff_toFun.comp (hc.prodMk (g.contMDiff.comp c))
    map_zero := fun x => by
      show h.toFun (1 - 0) (g (h.invFun (1 - 0) _)) = x
      simp only [sub_zero, h.left_inv, g.apply_symm_apply, h.right_inv]
    isCompact_support := h.isCompact_support.union hS
    support_subset_interior := union_subset h.support_subset_interior hSi
    fixed := fun v x hx => by
      rw [mem_union, not_or] at hx
      simp only [h.inv_fixed _ hx.1, hgS' x hx.2, h.fixed _ x hx.1, hgS x hx.2] }, subset_rfl,
    fun x hx => ?_⟩
  show h.toFun (1 - 1) (g (h.invFun (1 - 1) (h.toFun 1 (g.symm (h.invFun 1 x))))) = g x
  rw [sub_self, h.map_zero, h.invFun_zero, hgS' _ hx, h.right_inv]

end Conjugation

/-- The open cylinder in which the comparison of the two edge maps is pulled aside. -/
def openCylinder : Set (ℝ × ℂ) := {q | |q.1| < 91 / 100 ∧ ‖q.2 - 1‖ < 207 / 100}

/-- The centre of the band. -/
def bandCentre : ℝ × ℂ := (0, ((13 / 5 : ℝ) : ℂ))

/-- The open cylinder is a convex neighbourhood of the centre of the band. -/
theorem openCylinder_spec :
    IsOpen openCylinder ∧ Convex ℝ openCylinder ∧ bandCentre ∈ openCylinder ∧
      stdFlip false bandCentre = bandCentre := by
  have e : openCylinder = Ioo (-(91 / 100 : ℝ)) (91 / 100) ×ˢ Metric.ball (1 : ℂ) (207 / 100) := by
    ext q
    simp [openCylinder, abs_lt, dist_eq_norm]
  refine ⟨e ▸ isOpen_Ioo.prod Metric.isOpen_ball,
    e ▸ (convex_Ioo _ _).prod (convex_ball _ _), ⟨by norm_num [bandCentre], ?_⟩, ?_⟩
  · show ‖((13 / 5 : ℝ) : ℂ) - 1‖ < 207 / 100
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · simp only [stdFlip_false_apply, bandCentre]
    refine Prod.ext rfl ?_
    push_cast
    norm_num

/-- The clasp surgery map keeps the support of the edge. -/
theorem claspSurgery_mapsTo {p : ℝ × ℂ} (hp : p ∈ edgeSupport) (hc : p ∉ claspCores) :
    claspSurgery p ∈ edgeSupport := by
  by_contra h
  have h1 := isSupportedExchange_edge.apply_of_notMem _ h
  have h2 : claspSurgery p ∉ claspCores := fun hc' =>
    h (isSupportedExchange_edge.cores_subset hc')
  exact h (by rwa [injOn_claspSurgery h2 hc h1])

/-- **The finger isotopy.**  For a slot `σ` other than `0` a supported isotopy of the model, inside
the inner cylinders of the two ends of the standard edge and away from the tube at slot `σ`, ends
at the clasp surgery map on the points outside the cylinder of the first end and the tube of the
second. -/
theorem exists_fingerIsotopy {σ : Fin 3} (hσ : σ ≠ 0) :
    ∃ k : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      k.support ⊆ innerCylinder ∪ stdFlip false '' innerCylinder ∧
      Disjoint k.support (slotRot σ '' tubeRegion) ∧
      ∀ p, p ∉ endCylinder → p ∉ stdFlip false '' tubeRegion →
        k.toFun 1 p = claspSurgery p := by
  obtain ⟨g, hg, hgs⟩ := exists_flip_correction
  obtain ⟨Ψ, hΨ2, hΨfix, hΨrot, hΨback⟩ := exists_nodeShear hσ
  obtain ⟨hUo, hUc, hcU, hc0⟩ := openCylinder_spec
  set W : Set (ℝ × ℂ) := openCylinder ∪ stdFlip false '' openCylinder with hWdef
  have hflip_open : IsOpen (stdFlip false '' openCylinder) := by
    have : stdFlip false '' openCylinder = stdFlip false ⁻¹' openCylinder :=
      Set.ext fun _ => mem_flip_image
    rw [this]
    exact hUo.preimage continuous_stdFlip_false
  have hWstar : StarConvex ℝ bandCentre W := by
    refine (hUc.starConvex hcU).union (Convex.starConvex ?_ ⟨_, hcU, hc0⟩)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine mem_flip_image.2 ?_
    have : stdFlip false (a • stdFlip false x + b • stdFlip false y) = a • x + b • y := by
      simp only [stdFlip_false_apply, Prod.smul_mk, Prod.mk_add_mk]
      refine Prod.ext rfl ?_
      simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul]
      have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination (-26 / 5 : ℂ) * hab'
    rw [this]
    exact hUc hx hy ha hb hab
  set S : Set (ℝ × ℂ) := edgeSupport ∪ stdFlip false '' edgeSupport with hSdef
  have hSc : IsCompact S := isSupportedExchange_edge.isCompact.union
    (isSupportedExchange_edge.isCompact.image continuous_stdFlip_false)
  have hcyl : cylinder (9 / 10) (206 / 100) ⊆ openCylinder := fun q hq =>
    ⟨hq.1.trans_lt (by norm_num), hq.2.trans_lt (by norm_num)⟩
  have htube : tubeRegion ⊆ openCylinder := fun q hq =>
    ⟨(tubeRegion_bounds hq).1.trans_lt (by norm_num),
      (tubeRegion_bounds hq).2.2.trans_lt (by norm_num)⟩
  have hSW : S ⊆ W := by
    rintro q ((hq | hq) | ⟨r, hr | hr, rfl⟩)
    · exact Or.inl (htube hq)
    · exact Or.inr (image_mono hcyl hq)
    · exact Or.inr (mem_image_of_mem _ (htube hr))
    · exact Or.inl (hcyl (by rw [mem_flip_image] at hr; exact hr))
  obtain ⟨h, hhW, hh1⟩ := SupportedIsotopy.exists_compress (hUo.union hflip_open) hWstar hSc hSW
    (hUo.mem_nhds hcU)
  obtain ⟨P, hPsupp, hP⟩ := exists_conjugationPath h g hSc
    (fun x _ => BoundarylessManifold.isInteriorPoint) hg
  obtain ⟨k, hksupp, hk, -⟩ := P.exists_push (I := 𝓘(ℝ, ℝ × ℂ)) (j := Ψ.symm) isOpen_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) Ψ.symm.contMDiff.contMDiffOn
    Ψ.symm.injective.injOn
    (fun x _ => (Ψ.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp) |>.bijective)
    (subset_univ _)
  -- points which the shear brings near the first cylinder lie in it
  have hnear : ∀ p, |(Ψ p).1| ≤ 91 / 100 → ‖(Ψ p).2 - 1‖ ≤ 208 / 100 → p ∈ innerCylinder := by
    intro p hp1 hp2
    rw [hΨ2] at hp2
    exact ⟨hΨback p hp1, hp2⟩
  have hW_back : ∀ p, Ψ p ∈ W → p ∈ innerCylinder ∪ stdFlip false '' innerCylinder := by
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl (hnear p hp.1.le (hp.2.le.trans (by norm_num)))
    · rw [mem_flip_image] at hp
      refine Or.inr (mem_flip_image.2 ⟨?_, ?_⟩)
      · have h1 : |(Ψ p).1| ≤ 91 / 100 := by simpa [stdFlip_false_apply] using hp.1.le
        simpa [stdFlip_false_apply] using hΨback p h1
      · have h2 := hp.2.le.trans (show (207 / 100 : ℝ) ≤ 208 / 100 by norm_num)
        simp only [stdFlip_false_apply, hΨ2] at h2 ⊢
        exact h2
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [hksupp]
    rintro _ ⟨x, hx, rfl⟩
    refine hW_back _ ?_
    rw [Ψ.apply_symm_apply]
    exact (union_subset hhW hSW) (hPsupp hx)
  · rw [hksupp, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨r, hr, hre⟩
    have hxW : x ∈ W := (union_subset hhW hSW) (hPsupp hx)
    have h1 := hΨrot r hr
    rw [hre, Ψ.apply_symm_apply] at h1
    rcases hxW with hxW | hxW
    · linarith [hxW.1]
    · rw [mem_flip_image] at hxW
      have : |x.1| < 91 / 100 := by simpa [stdFlip_false_apply] using hxW.1
      linarith
  · intro p hp1 hp2
    have e1 : k.toFun 1 p = Ψ.symm (P.toFun 1 (Ψ p)) := by
      have := hk 1 (Ψ p) (mem_univ _)
      rwa [Ψ.symm_apply_apply] at this
    have hout : h.invFun 1 (Ψ p) ∉ S := by
      intro hc
      have h2 := hh1 _ hc
      rw [h.right_inv] at h2
      exact hp1 (innerCylinder_subset (hnear p h2.1.le (h2.2.le.trans (by norm_num))))
    have hflip : stdFlip false (Ψ p) ∉ tubeRegion := by
      intro hc
      have hmem : Ψ p ∈ stdFlip false '' tubeRegion := mem_flip_image.2 hc
      have hfix : Ψ (Ψ p) = Ψ p :=
        hΨfix _ (Or.inr (image_mono tubeRegion_subset_innerCylinder hmem))
      rw [Ψ.injective hfix] at hmem
      exact hp2 hmem
    have hcyl' : Ψ p ∉ cylinder (9 / 10) (206 / 100) := fun hc =>
      hp1 (innerCylinder_subset (hnear p (hc.1.trans (by norm_num)) (hc.2.trans (by norm_num))))
    have hflipfix : stdFlip false (claspSurgery (stdFlip false (Ψ p))) = Ψ p := by
      rw [claspSurgery_eq_self hflip (by rwa [stdFlip_false_involutive]), stdFlip_false_involutive]
    have hnc : Ψ p ∉ claspCores := by
      rw [mem_claspCores]
      rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · have hm : Ψ p ∈ tubeRegion := ht ▸ stdTube_mem_tubeRegion t (by norm_num)
        have hfix : Ψ (Ψ p) = Ψ p := hΨfix _ (Or.inl hm)
        rw [Ψ.injective hfix] at hm
        exact hp1 (innerCylinder_subset (tubeRegion_subset_innerCylinder hm))
      · refine hflip ?_
        rw [← ht, stdFlip_false_involutive]
        exact stdTube_mem_tubeRegion t (by norm_num)
    have e2 : P.toFun 1 (Ψ p) = claspSurgery (Ψ p) := by
      rw [hP _ hout]
      conv_lhs => rw [← hflipfix]
      exact hgs _ hnc
    rw [e1, e2]
    have hsub : edgeSupport ⊆ tubeRegion ∪ stdFlip false '' innerCylinder :=
      union_subset_union_right _
        (image_mono (cylinder_mono (by norm_num) (by norm_num)))
    by_cases hp : p ∈ edgeSupport
    · have hfix : Ψ p = p := hΨfix p (hsub hp)
      rw [hfix] at hnc ⊢
      conv_lhs => rw [← hΨfix _ (hsub (claspSurgery_mapsTo hp hnc))]
      exact Ψ.symm_apply_apply _
    · have hp' : Ψ p ∉ edgeSupport := fun hc => hp <| by
        have := Ψ.injective (hΨfix _ (hsub hc))
        rwa [← this]
      rw [isSupportedExchange_edge.apply_of_notMem _ hp',
        isSupportedExchange_edge.apply_of_notMem _ hp, Ψ.symm_apply_apply]

end Clasper.TreeSurgery
