import Canon.Lemmas.BordismPresentation.StringNet.Closed.Absorb
import Canon.Lemmas.BordismPresentation.StringNet.Closed.KernelInclusion
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Onto
import Canon.Lemmas.BordismPresentation.StringNet.Closed.PlaquetteExists
import Canon.Lemmas.BordismPresentation.StringNet.Planar.OctahedronDisc
import Canon.Lemmas.BordismPresentation.StringNet.Planar.ReversedLoop
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Space
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Canon.TensorCat.SphericalFusion

/-!
# String nets of the sphere

On the octahedral sphere the string nets are spanned by the empty graph as soon as the unit is
simple: the sphere without the southern point is exhausted by discs, and every string net avoids
that point.  For a spherical fusion category they are the field.  A loop round the southern point
runs clockwise round the rest and is worth the dimension there, so the evaluation of the plane
does not see the operator of that point and filling it in is bijective.

## Main results

* `BordismPresentation.StringNets.span_netClass_empty_sphere`: the empty graph spans.
* `BordismPresentation.StringNets.inclusion_south_bijective`: filling in one point is bijective.
* `BordismPresentation.StringNets.exists_netSpace_sphere_equiv`: the space is the field.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat
open Set hiding inclusion
open _root_.BordismPresentation.StringNet Octahedron
open scoped Manifold

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Span

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The empty graph spans the string nets of the sphere** when the unit is simple. -/
theorem span_netClass_empty_sphere (hk : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Submodule.span k {netClass k orientation
        (Finsupp.single (ColouredGraph.empty (C := C) orientation univ) 1)} =
      ⊤ := by
  obtain ⟨e, he, -⟩ := exists_netSpace_equiv (k := k) (C := C) (σ := orientation) hk
    exists_disc_compl_south
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := inclusion_surjective (k := k) (C := C) (σ := orientation)
    (finite_singleton south) x
  refine Submodule.mem_span_singleton.2 ⟨e y, ?_⟩
  have hy : y = e y • netClass k orientation
      (Finsupp.single (ColouredGraph.empty orientation {south}ᶜ) 1) :=
    e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
  conv_rhs => rw [hy, map_smul]
  exact congrArg (e y • ·) (inclusion_netClass (σ := orientation) (subset_univ _)
    (ColouredGraph.empty (C := C) orientation {south}ᶜ)).symm

end Span

variable [RigidCategory C] [PivotalCategoryB C]

/-- The affine map of the square onto the diamond, its first corner above. -/
noncomputable def southMap : ℂ →ᵃ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ (⟨-1, -1⟩ : ℂ)).toAffineMap + AffineMap.const ℝ ℂ (⟨0, 1⟩ : ℂ)

theorem southMap_apply (z : ℂ) : southMap z = ⟨z.im - z.re, 1 - z.re - z.im⟩ := by
  apply Complex.ext <;> simp [southMap] <;> ring

theorem det_southMap_pos : 0 < LinearMap.det southMap.linear := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [southMap, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

/-- The affine map of the square onto the square of side four round zero. -/
noncomputable def wideMap : ℂ →ᵃ[ℝ] ℂ :=
  ((4 : ℝ) • LinearMap.id).toAffineMap + AffineMap.const ℝ ℂ (⟨-2, -2⟩ : ℂ)

theorem wideMap_apply (z : ℂ) : wideMap z = ⟨4 * z.re - 2, 4 * z.im - 2⟩ := by
  apply Complex.ext <;> simp [wideMap] <;> ring

theorem size_wideMap_le {y : ℂ} (hy : y ∈ unitSquare) : size (wideMap y) * (1 / 8) ≤ 1 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hy
  rw [wideMap_apply, Octahedron.size]
  rcases abs_cases (4 * y.re - 2) with ⟨p, _⟩ | ⟨p, _⟩ <;>
    rcases abs_cases (4 * y.im - 2) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [p, q] <;> linarith

/-- The rim of the southern half, seen in the northern disc, is the small loop run backwards. -/
theorem liftPoint_southMap_rim {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    liftPoint (2, false) (southMap (rim t)) =
      fold (1 / 8) (wideMap (diamond (rim (1 - t)))) := by
  have hsw : rim (1 - t) = ⟨(rim t).im, (rim t).re⟩ := by
    simp only [rim]
    split_ifs <;> apply Complex.ext <;> simp <;> linarith [ht.1, ht.2]
  have hside : (rim t).re = 0 ∨ (rim t).re = 1 ∨ (rim t).im = 0 ∨ (rim t).im = 1 := by
    simp only [rim]
    split_ifs <;> simp
  have hmem := RimLoop.rim_mem ht
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hmem
  have hsize : |(rim t).im - (rim t).re| + |1 - (rim t).re - (rim t).im| = 1 := by
    rcases abs_cases ((rim t).im - (rim t).re) with ⟨p, _⟩ | ⟨p, _⟩ <;>
      rcases abs_cases (1 - (rim t).re - (rim t).im) with ⟨q, _⟩ | ⟨q, _⟩ <;>
      rcases hside with h | h | h | h <;> rw [p, q] <;> linarith
  set w : ℂ := wideMap (diamond (rim (1 - t))) with hw
  have hwe : w = ⟨(rim t).im - (rim t).re, (rim t).re + (rim t).im - 1⟩ := by
    rw [hw, hsw, wideMap_apply, diamond_apply]
    apply Complex.ext <;> simp <;> ring
  have hw1 : Octahedron.size w = 1 := by
    simp only [hwe, Octahedron.size]
    rw [show (rim t).re + (rim t).im - 1 = -(1 - (rim t).re - (rim t).im) by ring, abs_neg, hsize]
  refine Subtype.ext ?_
  rw [fold_val (by norm_num) (by norm_num) (by rw [hw1]; norm_num),
    foldVal_of_le (by norm_num) (by norm_num) hw1.le, southMap_apply, liftPoint_val _ hsize.le,
    hw1, hwe]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [Octahedron.lift, sgn]
  · ring
  · linarith [hsize]

variable [IsAlgClosed k] [CharZero k] [IsSphericalFusion k C]

/-- **Filling the southern point of the sphere in is bijective.** -/
theorem inclusion_south_bijective :
    Function.Bijective
      (inclusion k (C := C) orientation (subset_univ ({south}ᶜ : Set Octahedron))) := by
  classical
  have hk : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have hC : IsUnitCentral C := isUnitCentral_of_surjective k hk.surjective
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hP : ({south} : Set Octahedron).Finite := finite_singleton _
  obtain ⟨e, he, hval⟩ := exists_netSpace_equiv (k := k) (C := C) (σ := orientation) hk
    exists_disc_compl_south
  obtain ⟨B, hB⟩ := exists_isPlaquette (k := k) (σ := orientation) hC hP
    (mem_singleton south)
  set G₀ : ColouredGraph C orientation ({south}ᶜ : Set Octahedron) :=
    ColouredGraph.empty orientation _
  have hsouth : ∀ y ∈ unitSquare, size (southMap y) ≤ 1 := fun y hy => by
    obtain ⟨⟨a, b⟩, c, d⟩ := hy
    rw [southMap_apply, Octahedron.size]
    rcases abs_cases (y.im - y.re) with ⟨p, _⟩ | ⟨p, _⟩ <;>
      rcases abs_cases (1 - y.re - y.im) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [p, q] <;> linarith
  have hd := isEmbeddedDisc_liftPoint (2, false) southMap det_southMap_pos hsouth
  have hmem : RimLoop.centre ∈ unitSquare :=
    ⟨⟨by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩,
      by norm_num [RimLoop.centre], by norm_num [RimLoop.centre]⟩
  have hcentre : liftPoint (2, false) (southMap RimLoop.centre) = south := by
    rw [south, southMap_apply]
    congr 1
    apply Complex.ext <;> norm_num [RimLoop.centre]
  choose G' hG' hloop using fun i : SimpleClass C => exists_graph_loop hP i.out G₀ hd
    (subset_antisymm (fun y hy => hy.2.trans hcentre.symm)
      (by
        rintro _ rfl
        exact ⟨mem_image_of_mem _ hmem, hcentre⟩))
    (fun z _ h => by simp [G₀, GraphData.support, ColouredGraph.empty] at h)
  simp only [Function.comp_apply, hcentre] at hloop
  have hdg := isEmbeddedDisc_fold (e := 1 / 8) (by norm_num) (by norm_num) wideMap
    (by simp [wideMap]) fun y hy => size_wideMap_le hy
  have hone : ∀ i, e (netClass k orientation (Finsupp.single (G' i) 1)) =
      PivotalCategoryB.scalarDim k i.out := by
    intro i
    have hv := hasValue_reversedLoop (k := k) (inferInstance : IsFusion k C) hdg i.out (G' i)
      (fun t ht => liftPoint_southMap_rim ht) (hG' i)
    have hs : (G' i).support ⊆ (fold (1 / 8) ∘ wideMap) '' openUnitSquare := by
      intro x hx
      rw [hG' i, support_loopData] at hx
      rcases hx with hx | ⟨t, ht, rfl⟩
      · simp [G₀, GraphData.support, ColouredGraph.empty] at hx
      · refine ⟨diamond (rim (1 - t)), ?_, (liftPoint_southMap_rim ht).symm⟩
        have := RimLoop.rim_mem (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [diamond_apply]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;>
          linarith [this.1.1, this.1.2, this.2.1, this.2.2]
    have h := hval (G' i) _ _ hdg hs hv
    refine (hk.injective ?_).symm
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact h
  have hD : ∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2 ≠ 0 := by
    have := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at this
  have hBe : e (B (netClass k orientation (Finsupp.single G₀ 1))) = 1 := by
    rw [(hB G₀).2 G' hloop]
    simp only [finsum_eq_sum_of_fintype, map_smul, map_sum, hone, smul_eq_mul, ← sq]
    exact inv_mul_cancel₀ hD
  have hEB : ∀ x, e (B x) = e x := fun x => by
    have hx : x = e x • netClass k orientation (Finsupp.single G₀ 1) :=
      e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
    conv_lhs => rw [hx, map_smul, map_smul, hBe, smul_eq_mul, mul_one]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, inclusion_surjective hP⟩
  refine e.map_eq_zero_iff.1 (LinearMap.mem_ker.1 (ker_inclusion_le_ker hC hP e.toLinearMap
    (fun p hp g hg hgc hgP G G' hag hgen L c hv hv' => ?_) (LinearMap.mem_ker.2 hx)))
  obtain rfl := mem_singleton_iff.1 hp
  have := congrArg e (plaquette_netClass_eq_of_hasValue hC hP hB hg hgc hgP hag hgen hv hv')
  rwa [hEB, hEB] at this

/-- **The string nets of the sphere are the field** for a spherical fusion category. -/
theorem exists_netSpace_sphere_equiv :
    ∃ E : NetSpace k C orientation (univ : Set Octahedron) ≃ₗ[k] k,
      E (netClass k orientation
          (Finsupp.single (ColouredGraph.empty (C := C) orientation univ) 1)) = 1 := by
  obtain ⟨e, he, -⟩ := exists_netSpace_equiv (k := k) (C := C) (σ := orientation)
    IsFusion.unit_end exists_disc_compl_south
  refine ⟨(LinearEquiv.ofBijective _ inclusion_south_bijective).symm.trans e, ?_⟩
  rw [LinearEquiv.trans_apply]
  refine Eq.trans ?_ he
  exact congrArg e ((LinearEquiv.symm_apply_eq _).2 (inclusion_netClass (σ := orientation)
    (subset_univ _) (ColouredGraph.empty (C := C) orientation {south}ᶜ)).symm)

end BordismPresentation.StringNets
