/-
The boundary map of a homeomorphism of sutured manifolds made smooth and standard on the annuli.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Lemmas.Sutured.CollarMap
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.BandStraightening

/-!
# The boundary map of a homeomorphism of sutured manifolds

A homeomorphism of sutured manifolds without tori that carries the annuli, `R₊` and `R₋` onto the
same parts is, on the boundary, isotopic to a local diffeomorphism which on a neighbourhood of
each annulus is `(z, t) ↦ (ρ z, t)` in the collars, `ρ` a diffeomorphism of the circle: the map is
straightened on a band inside each annulus, the band is spread over the annulus by squeezing the
collars of both sides, and the map is smoothed away from it.

## Main results

* `Sutured.SuturedManifold.exists_bandMap`: the map between the annuli.
* `Sutured.SuturedManifold.exists_boundary_isotopy`: the isotopy.
-/

open scoped Manifold ContDiff
open Set Filter Function
open Topology

noncomputable section

namespace Sutured

/-- The motion of the line from the identity to a map that carries `|t| ≤ 2` affinely onto
`-3/4 ≤ t ≤ -1/4`, at rest for `|t| ≥ 3`. -/
def squeezePos (s t : ℝ) : ℝ := t + s * max 0 (min 1 (3 - |t|)) * (-(1 / 2) - 7 / 8 * t)

theorem continuous_squeezePos : Continuous fun p : ℝ × ℝ => squeezePos p.1 p.2 := by
  unfold squeezePos
  fun_prop

theorem squeezePos_zero (t : ℝ) : squeezePos 0 t = t := by simp [squeezePos]

theorem squeezePos_of_le {s t : ℝ} (h : 3 ≤ |t|) : squeezePos s t = t := by
  rw [squeezePos, max_eq_left ((min_le_right _ _).trans (by linarith))]
  ring

theorem squeezePos_one {t : ℝ} (h : |t| ≤ 2) : squeezePos 1 t = -(1 / 2) + t / 8 := by
  rw [squeezePos, min_eq_left (by linarith), max_eq_right zero_le_one]
  ring

theorem strictMono_squeezePos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : StrictMono (squeezePos s) := by
  obtain ⟨h0, h1⟩ := hs
  have hmid : StrictMonoOn (squeezePos s) (Icc (-2) 2) := fun x hx y hy hxy => by
    simp only [squeezePos, min_eq_left (show (1 : ℝ) ≤ 3 - |x| by linarith [abs_le.2 hx]),
      min_eq_left (show (1 : ℝ) ≤ 3 - |y| by linarith [abs_le.2 hy]), max_eq_right (zero_le_one' ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hxy.le)]
  have hright : StrictMonoOn (squeezePos s) (Icc 2 3) := fun x hx y hy hxy => by
    simp only [squeezePos, abs_of_nonneg (show (0 : ℝ) ≤ x by linarith [hx.1]),
      abs_of_nonneg (show (0 : ℝ) ≤ y by linarith [hy.1]),
      min_eq_right (show 3 - x ≤ 1 by linarith [hx.1]),
      min_eq_right (show 3 - y ≤ 1 by linarith [hy.1]),
      max_eq_right (show (0 : ℝ) ≤ 3 - x by linarith [hx.2]),
      max_eq_right (show (0 : ℝ) ≤ 3 - y by linarith [hy.2])]
    nlinarith [mul_pos (sub_pos.2 hxy) (show (0 : ℝ) < 1 + s * (1 / 2 - 7 * 3 / 8 + 7 / 8 * (x + y))
      by nlinarith [mul_nonneg h0 (sub_nonneg.2 hx.1), mul_nonneg h0 (sub_nonneg.2 hy.1)])]
  have hleft : StrictMonoOn (squeezePos s) (Icc (-3) (-2)) := fun x hx y hy hxy => by
    simp only [squeezePos, abs_of_nonpos (show x ≤ 0 by linarith [hx.2]),
      abs_of_nonpos (show y ≤ 0 by linarith [hy.2]),
      min_eq_right (show 3 - -x ≤ 1 by linarith [hx.2]),
      min_eq_right (show 3 - -y ≤ 1 by linarith [hy.2]),
      max_eq_right (show (0 : ℝ) ≤ 3 - -x by linarith [hx.1]),
      max_eq_right (show (0 : ℝ) ≤ 3 - -y by linarith [hy.1])]
    nlinarith [mul_pos (sub_pos.2 hxy) (show (0 : ℝ) < 1 + s * (-(1 / 2) - 7 * 3 / 8 - 7 / 8 * (x + y))
      by nlinarith [mul_nonneg h0 (sub_nonneg.2 hx.2), mul_nonneg h0 (sub_nonneg.2 hy.2)])]
  have hlo : StrictMonoOn (squeezePos s) (Iic (-3)) := fun x hx y hy hxy => by
    rwa [squeezePos_of_le ((le_neg.1 hx).trans (neg_le_abs x)),
      squeezePos_of_le ((le_neg.1 hy).trans (neg_le_abs y))]
  have hhi : StrictMonoOn (squeezePos s) (Ici 3) := fun x hx y hy hxy => by
    rwa [squeezePos_of_le (le_trans hx (le_abs_self x)),
      squeezePos_of_le (le_trans hy (le_abs_self y))]
  have h1' : StrictMonoOn (squeezePos s) (Iic (-2)) := by
    rw [← Iic_union_Icc_eq_Iic (show (-3 : ℝ) ≤ -2 by norm_num)]
    exact hlo.union hleft isGreatest_Iic (isLeast_Icc (by norm_num))
  have h2' : StrictMonoOn (squeezePos s) (Iic 2) := by
    rw [← Iic_union_Icc_eq_Iic (show (-2 : ℝ) ≤ 2 by norm_num)]
    exact h1'.union hmid isGreatest_Iic (isLeast_Icc (by norm_num))
  have h3' : StrictMonoOn (squeezePos s) (Iic 3) := by
    rw [← Iic_union_Icc_eq_Iic (show (2 : ℝ) ≤ 3 by norm_num)]
    exact h2'.union hright isGreatest_Iic (isLeast_Icc (by norm_num))
  exact strictMonoOn_univ.1 (Iic_union_Ici (a := (3 : ℝ)) ▸ h3'.union hhi isGreatest_Iic isLeast_Ici)

theorem surjective_squeezePos (s : ℝ) : Surjective (squeezePos s) := by
  intro y
  rcases le_or_gt 3 |y| with h | h
  · exact ⟨y, squeezePos_of_le h⟩
  · obtain ⟨h1, h2⟩ := abs_lt.1 h
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (-3 : ℝ) ≤ 3 by norm_num)
      (continuous_squeezePos.comp (continuous_const.prodMk continuous_id)).continuousOn
      (show y ∈ Icc (squeezePos s (-3)) (squeezePos s 3) by
        rw [squeezePos_of_le (by norm_num), squeezePos_of_le (by norm_num)]
        exact ⟨h1.le, h2.le⟩)
    exact ⟨t, ht⟩

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

namespace SuturedManifold

/-- The boundary is made of `R₊`, `R₋` and the annuli. -/
theorem boundary_eq_union_annuli (γ : SuturedManifold o) (hT : γ.tori = ∅) :
    (𝓡∂ 3).boundary M = γ.rPlus ∪ γ.rMinus ∪ γ.annuli := by
  refine subset_antisymm (fun q hq => ?_) (fun q hq => ?_)
  · rw [γ.boundary_eq, hT, union_empty] at hq
    rcases hq with hq | hq
    · exact Or.inl hq
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact Or.inr (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩)
  · rcases hq with hq | hq
    · rw [γ.boundary_eq]
      exact Or.inl (Or.inl hq)
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hq
      exact γ.collar_subset i (mem_range_self p)

/-- A homeomorphism that carries annuli into annuli carries each into one, and is given there by
a continuous map of the band. -/
theorem exists_bandMap (F : M ≃ₜ M') (hA : MapsTo F γ.annuli γ'.annuli) :
    ∃ (π : Fin γ.numAnnuli → Fin γ'.numAnnuli)
      (v : Fin γ.numAnnuli → Circle × Icc (-1 : ℝ) 1 → Circle × Icc (-1 : ℝ) 1),
      (∀ i, Continuous (v i)) ∧
      ∀ i x, F (γ.collar i (x.1, (x.2 : ℝ))) = γ'.collar (π i) ((v i x).1, ((v i x).2 : ℝ)) := by
  have h : ∀ i (x : Circle × Icc (-1 : ℝ) 1), ∃ (j : Fin γ'.numAnnuli)
      (y : Circle × Icc (-1 : ℝ) 1), F (γ.collar i (x.1, (x.2 : ℝ))) = γ'.collar j (y.1, (y.2 : ℝ)) := by
    intro i x
    obtain ⟨j, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 (hA (mem_iUnion.2 ⟨i, (x.1, (x.2 : ℝ)), x.2.2, rfl⟩))
    exact ⟨j, (z, ⟨t, ht⟩), he.symm⟩
  choose jx v hv using h
  have hF : ∀ i, Continuous fun x : Circle × Icc (-1 : ℝ) 1 => F (γ.collar i (x.1, (x.2 : ℝ))) :=
    fun i => F.continuous.comp ((γ.collar i).contMDiff.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hA' : ∀ j, IsClosed (γ'.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := fun j =>
    ((show IsCompact {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} by
      convert (isCompact_univ (X := Circle)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) using 1
      ext p
      simp).image (γ'.collar j).contMDiff.continuous).isClosed
  have hconst : ∀ i x x', jx i x = jx i x' := by
    intro i
    have hpre : ∀ j, (jx i) ⁻¹' {j} =
        (fun x : Circle × Icc (-1 : ℝ) 1 => F (γ.collar i (x.1, (x.2 : ℝ)))) ⁻¹'
          (γ'.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := fun j => by
      refine ext fun x => ⟨fun hx => ?_, fun ⟨p, _, hp⟩ => ?_⟩
      · exact ⟨((v i x).1, ((v i x).2 : ℝ)), (v i x).2.2,
          ((hv i x).trans (by rw [show jx i x = j from hx])).symm⟩
      · by_contra hne
        exact disjoint_left.1 (γ'.collar_disjoint hne) (mem_range_self _)
          ⟨p, hp.trans (hv i x)⟩
    have hc : IsLocallyConstant (jx i) := by
      refine IsLocallyConstant.iff_isOpen_fiber.2 fun j => ?_
      have : (jx i) ⁻¹' {j} = (⋃ k ∈ ({j}ᶜ : Set _), (jx i) ⁻¹' {k})ᶜ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, exists_prop, not_exists,
          not_and]
        exact ⟨fun h k hk hx => hk (hx.symm.trans h), fun h => by_contra fun hne => h _ hne rfl⟩
      rw [this]
      exact ((toFinite _).isClosed_biUnion fun k _ => by
        rw [hpre k]
        exact (hA' k).preimage (hF i)).isOpen_compl
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have : PreconnectedSpace Circle := ⟨by
      rw [← Circle.exp_surjective.range_eq]
      exact isPreconnected_range Circle.exp.continuous⟩
    exact fun x x' => hc.apply_eq_of_preconnectedSpace x x'
  refine ⟨fun i => jx i (1, ⟨0, by norm_num⟩), v, fun i => ?_, fun i x =>
    (hv i x).trans (by rw [hconst i x (1, ⟨0, by norm_num⟩)])⟩
  have hi : IsInducing fun y : Circle × Icc (-1 : ℝ) 1 =>
      γ'.collar (jx i (1, ⟨0, by norm_num⟩)) (y.1, (y.2 : ℝ)) :=
    (γ'.collar_isEmbedding _).isInducing.comp (IsInducing.id.prodMap IsInducing.subtypeVal)
  refine hi.continuous_iff.2 ((hF i).congr fun x => ?_)
  exact (hv i x).trans (by rw [hconst i x (1, ⟨0, by norm_num⟩)]; rfl)

/-- **The boundary isotopy.** -/
theorem exists_boundary_isotopy (hT : γ.tori = ∅) (hT' : γ'.tori = ∅) (F : M ≃ₜ M')
    (hA : F '' γ.annuli = γ'.annuli) (hP : F '' γ.rPlus = γ'.rPlus)
    (hM : F '' γ.rMinus = γ'.rMinus) :
    ∃ (π : Fin γ.numAnnuli → Fin γ'.numAnnuli)
      (ρ : Fin γ.numAnnuli → Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
      (G : unitInterval → (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M'),
      Bijective π ∧ Continuous (uncurry G) ∧ (∀ s, Bijective (G s)) ∧
      (∀ y, (G 0 y : M') = F y) ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (G 1) ∧
      ∀ i z t, |t| ≤ 5 / 4 →
        G 1 (γ.collarToBoundary i (z, t)) = γ'.collarToBoundary (π i) (ρ i z, t) := by
  classical
  -- the boundary map and the maps between the annuli
  have hbd : ∀ q, q ∈ (𝓡∂ 3).boundary M ↔ F q ∈ (𝓡∂ 3).boundary M' := fun q => by
    rw [boundary_eq_union_annuli γ hT, boundary_eq_union_annuli γ' hT', ← hP, ← hM, ← hA,
      ← image_union, ← image_union, F.injective.mem_set_image]
  let b : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M' := F.subtype hbd
  obtain ⟨π, v, hvc, hv⟩ := exists_bandMap (γ := γ) (γ' := γ') F
    fun q hq => hA ▸ mem_image_of_mem F hq
  obtain ⟨π', v', hvc', hv'⟩ := exists_bandMap (γ := γ') (γ' := γ) F.symm fun q hq => by
    obtain ⟨x, hx, rfl⟩ := hA.symm.subset hq
    rwa [F.symm_apply_apply]
  have key : ∀ i x, π' (π i) = i ∧ v' (π i) (v i x) = x := by
    intro i x
    have h := hv' (π i) (v i x)
    rw [← hv i x, F.symm_apply_apply] at h
    obtain ⟨h1, h2⟩ := γ.eq_of_collarToBoundary_eq (i := i) (p := (x.1, (x.2 : ℝ))) (Subtype.ext h)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    exact ⟨h1.symm, Prod.ext h3.symm (Subtype.ext h4.symm)⟩
  have key' : ∀ j y, π (π' j) = j ∧ v (π' j) (v' j y) = y := by
    intro j y
    have h := hv (π' j) (v' j y)
    rw [← hv' j y, F.apply_symm_apply] at h
    obtain ⟨h1, h2⟩ := γ'.eq_of_collarToBoundary_eq (i := j) (p := (y.1, (y.2 : ℝ))) (Subtype.ext h)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    exact ⟨h1.symm, Prod.ext h3.symm (Subtype.ext h4.symm)⟩
  have o0 : Circle × Icc (-1 : ℝ) 1 := (1, ⟨0, by norm_num⟩)
  have hπ : Bijective π :=
    bijective_iff_has_inverse.2 ⟨π', fun i => (key i o0).1, fun j => (key' j o0).1⟩
  let u : ∀ i, Circle × Icc (-1 : ℝ) 1 ≃ₜ Circle × Icc (-1 : ℝ) 1 := fun i =>
    { toFun := v i
      invFun := v' (π i)
      left_inv := fun x => (key i x).2
      right_inv := fun y => by
        have h := (key' (π i) y).2
        rwa [(key i o0).1] at h
      continuous_toFun := hvc i
      continuous_invFun := hvc' (π i) }
  have hu : ∀ i x, b (γ.collarToBoundary i (x.1, (x.2 : ℝ))) =
      γ'.collarToBoundary (π i) ((u i x).1, ((u i x).2 : ℝ)) := fun i x => Subtype.ext (hv i x)
  have hmem : ∀ (R : Set M) (R' : Set M'), F '' R = R' → ∀ i x,
      (γ.collar i (x.1, (x.2 : ℝ)) ∈ R ↔ γ'.collar (π i) ((u i x).1, ((u i x).2 : ℝ)) ∈ R') :=
    fun R R' hR i x => by
      rw [← hR, show γ'.collar (π i) ((u i x).1, ((u i x).2 : ℝ)) = F _ from (hv i x).symm,
        F.injective.mem_set_image]
  have htop : ∀ i z, ((u i (z, ⟨1, by norm_num⟩)).2 : ℝ) = 1 := fun i z =>
    le_antisymm (u i _).2.2.2 ((γ'.mem_rPlus_iff _ _).1
      ((hmem _ _ hP i _).1 ((γ.mem_rPlus_iff i _).2 le_rfl)))
  have hbot : ∀ i x, ((u i x).2 : ℝ) = -1 ↔ (x.2 : ℝ) = -1 := fun i x => by
    have h := hmem _ _ hM i x
    rw [γ.mem_rMinus_iff, γ'.mem_rMinus_iff] at h
    exact ⟨fun e => le_antisymm (h.2 e.le) x.2.2.1, fun e => le_antisymm (h.1 e.le) (u i x).2.2.1⟩
  choose ρ Q hQc hQb hQ0 hQfix hQ1 using fun i =>
    exists_bandMotion (u i) (htop i) (hbot i)
  -- the straightened and squeezed family
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  have : CompactSpace ((𝓡∂ 3).boundary M') := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M') (n := ∞) (by simp)).isCompact
  have hsq : ∀ s : unitInterval, Bijective (squeezePos s) := fun s =>
    ⟨(strictMono_squeezePos s.2).injective, surjective_squeezePos (s : ℝ)⟩
  have hsqc : Continuous (uncurry fun (s : unitInterval) t => squeezePos s t) :=
    continuous_squeezePos.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let L : unitInterval → (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M := fun s => γ.collarLift (squeezePos s)
  let L' : unitInterval → (𝓡∂ 3).boundary M' → (𝓡∂ 3).boundary M' := fun s => γ'.collarLift (squeezePos s)
  have hLc : Continuous fun p : unitInterval × (𝓡∂ 3).boundary M => L p.1 p.2 :=
    γ.continuous_collarLift hsqc fun _ _ => squeezePos_of_le
  have hL'c : Continuous fun p : unitInterval × (𝓡∂ 3).boundary M' => L' p.1 p.2 :=
    γ'.continuous_collarLift hsqc fun _ _ => squeezePos_of_le
  have hlift : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
      [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N] {q : Manifold.Orientation (𝓡∂ 3) N}
      (δ : SuturedManifold q) (s : unitInterval), Bijective (δ.collarLift (squeezePos s)) := by
    intro N _ _ _ _ _ q δ s
    rw [funext (δ.collarLift_eq_collarMap (squeezePos s))]
    exact δ.bijective_collarMap fun _ => bijective_id.prodMap (hsq s)
  let K : unitInterval × (𝓡∂ 3).boundary M' ≃ₜ unitInterval × (𝓡∂ 3).boundary M' :=
    (show Continuous (Equiv.ofBijective (fun p : unitInterval × (𝓡∂ 3).boundary M' => (p.1, L' p.1 p.2))
      ⟨fun p r h => by
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
          dsimp only at h1 h2
          rw [h1] at h2
          exact Prod.ext h1 ((hlift γ' _).1 h2),
        fun r => ⟨(r.1, ((hlift γ' r.1).2 r.2).choose),
          Prod.ext rfl ((hlift γ' r.1).2 r.2).choose_spec⟩⟩) from
      continuous_fst.prodMk hL'c).homeoOfEquivCompactToT2
  let P : unitInterval → (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M := fun s => γ.collarMap fun i => Q i s
  have hPc : Continuous fun p : unitInterval × (𝓡∂ 3).boundary M => P p.1 p.2 :=
    γ.continuous_collarMap hQc fun i u p => hQfix i u p
  let G₀ : unitInterval → (𝓡∂ 3).boundary M → (𝓡∂ 3).boundary M' := fun s y =>
    (K.symm (s, b (P s (L s y)))).2
  have hG₀c : Continuous (uncurry G₀) :=
    continuous_snd.comp (K.symm.continuous.comp (continuous_fst.prodMk
      (b.continuous.comp (hPc.comp (continuous_fst.prodMk hLc)))))
  have hG₀ : ∀ s y, L' s (G₀ s y) = b (P s (L s y)) := fun s y => by
    have h := K.apply_symm_apply (s, b (P s (L s y)))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change (K.symm (s, b (P s (L s y)))).1 = s at h1
    change L' _ (K.symm (s, b (P s (L s y)))).2 = _ at h2
    rwa [h1] at h2
  have hG₀b : ∀ s, Bijective (G₀ s) := fun s => by
    refine ⟨fun y y' h => ?_, fun w => ?_⟩
    · have h' := hG₀ s y
      rw [h, hG₀ s y'] at h'
      exact (hlift γ s).1 ((γ.bijective_collarMap fun i => hQb i s).1 (b.injective h'.symm))
    · obtain ⟨x, hx⟩ := (γ.bijective_collarMap fun i => hQb i s).2 (b.symm (L' s w))
      obtain ⟨y, hy⟩ := (hlift γ s).2 x
      refine ⟨y, (hlift γ' s).1 ((hG₀ s y).trans ?_)⟩
      show b (P s (L s y)) = L' s w
      rw [show L s y = x from hy, show P s x = _ from hx, b.apply_symm_apply]
  have hG₀0 : ∀ y, G₀ 0 y = b y := fun y => by
    refine (hlift γ' 0).1 ((hG₀ 0 y).trans ?_)
    show b (P 0 (γ.collarLift (squeezePos 0) y)) = γ'.collarLift (squeezePos 0) (b y)
    rw [γ.collarLift_eq_self fun _ _ t _ => squeezePos_zero t,
      γ'.collarLift_eq_self fun _ _ t _ => squeezePos_zero t,
      show P 0 y = y from γ.collarMap_eq_self fun i p _ => hQ0 i p]
  have hstd : ∀ i z t, |t| ≤ 2 →
      G₀ 1 (γ.collarToBoundary i (z, t)) = γ'.collarToBoundary (π i) (ρ i z, t) := by
    intro i z t ht
    obtain ⟨ht0, ht1⟩ := abs_le.1 ht
    refine (hlift γ' 1).1 ((hG₀ 1 _).trans ?_)
    show b (γ.collarMap _ (γ.collarLift (squeezePos _) (γ.collarToBoundary i (z, t)))) =
      γ'.collarLift (squeezePos _) (γ'.collarToBoundary (π i) (ρ i z, t))
    rw [collarLift_apply, collarLift_apply, collarMap_apply, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      squeezePos_one ht]
    have hw : -(1 / 2) + t / 8 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [show Q i 1 (z, -(1 / 2) + t / 8) = _ from
      hQ1 i z ⟨_, hw⟩ ⟨by dsimp only; linarith, by dsimp only; linarith⟩, hu, (u i).apply_symm_apply]
  let b₁ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M' :=
    (show Continuous (Equiv.ofBijective (G₀ 1) (hG₀b 1)) from
      hG₀c.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2
  have hb₁ : ∀ y, b₁ y = G₀ 1 y := fun _ => rfl
  -- smoothing away from the annuli
  set C₁ : Set ((𝓡∂ 3).boundary M) :=
    ⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2))
  set C₂ : Set ((𝓡∂ 3).boundary M) :=
    (⋃ i, γ.collarToBoundary i '' (univ ×ˢ Ioo (-(3 / 2) : ℝ) (3 / 2)))ᶜ
  set V : Set ((𝓡∂ 3).boundary M) :=
    (⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-(5 / 4) : ℝ) (5 / 4)))ᶜ
  have hVo : IsOpen V := (γ.isClosed_collarPart _).isOpen_compl
  have hreg : ∀ x ∈ C₁, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ b₁ x := by
    intro x hx
    obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hx
    have ht2 : |t| < 2 := lt_of_le_of_lt (abs_le.2 ht) (by norm_num)
    have hprod : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (ρ i) id) ((z, t) : Circle × ℝ) :=
      ((ρ i).isLocalDiffeomorph z).prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
    refine (γ.isLocalDiffeomorph_collarToBoundary i (z, t)).of_comp_right
      ((hprod.comp (K := 𝓡 2) (P := (𝓡∂ 3).boundary M')
        (γ'.isLocalDiffeomorph_collarToBoundary (π i) (ρ i z, t))).congr_of_eventuallyEq ?_)
    filter_upwards [((isOpen_lt continuous_abs continuous_const).preimage
      continuous_snd).mem_nhds (show ((z, t) : Circle × ℝ) ∈ Prod.snd ⁻¹' {s : ℝ | |s| < 2}
        from ht2)] with q hq
    exact hstd i q.1 q.2 (le_of_lt (show |q.2| < 2 from hq))
  have hC₂ : IsCompact C₂ := (isOpen_iUnion fun i =>
    (γ.isOpenEmbedding_collarToBoundary i).isOpenMap _
      (isOpen_univ.prod isOpen_Ioo)).isClosed_compl.isCompact
  have hC₂V : C₂ ⊆ V := fun x hx hx' => by
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx'
    exact hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by linarith [hp.1], by linarith [hp.2]⟩, rfl⟩)
  obtain ⟨T, hTc, hTb, hT0', hTV, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡 2) b₁
    (γ.isClosed_collarPart _) hreg hC₂
    (fun x hx => by
      obtain ⟨φ, hφ⟩ := Canon.exists_complexChart x
      exact ⟨{ toPartialEquiv := φ.toPartialEquiv.restr V
               open_source := (φ.toOpenPartialHomeomorph.restrOpen V hVo).open_source
               open_target := (φ.toOpenPartialHomeomorph.restrOpen V hVo).open_target
               contMDiffOn_toFun := φ.contMDiffOn_toFun.mono inter_subset_left
               contMDiffOn_invFun := φ.contMDiffOn_invFun.mono inter_subset_left },
        ⟨hφ, hC₂V hx⟩, fun _ h => h.2⟩)
    (fun x _ => Canon.exists_complexChart (b₁ x))
  refine ⟨π, ρ, fun s y => G₀ s (T s y), hπ,
    hG₀c.comp (continuous_fst.prodMk hTc), fun s => (hG₀b s).comp (hTb s), fun y => ?_,
    fun y => ?_, fun i z t ht => ?_⟩
  · show (G₀ 0 (T 0 y) : M') = _
    rw [hT0', hG₀0]
    rfl
  · refine hTd y ?_
    by_cases hy : y ∈ ⋃ i, γ.collarToBoundary i '' (univ ×ˢ Ioo (-(3 / 2) : ℝ) (3 / 2))
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      exact Or.inl (mem_iUnion.2 ⟨i, p, ⟨hp.1, Ioo_subset_Icc_self hp.2⟩, rfl⟩)
    · exact Or.inr hy
  · show G₀ 1 (T 1 _) = _
    rw [hTV 1 _ fun h => h (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩),
      hstd i z t (ht.trans (by norm_num))]

end SuturedManifold

end Sutured
