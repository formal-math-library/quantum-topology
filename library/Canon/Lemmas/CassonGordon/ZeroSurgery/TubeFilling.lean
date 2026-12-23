import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.FundamentalGroup.UnionGeneration
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris
import Canon.Lemmas.SingularHomology.GroupRingTorsion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Filling in the core of an open tube

Let `τ : S¹ × ℂ → X` be an open embedding and `S` an open subset of `X` whose complement is the
core `τ (S¹ × 0)`.

* If `S` is path connected, its first homology maps onto that of `X`, and so does its fundamental
  group.
* The kernel is made of the multiples of the class of the meridian `v ↦ τ (1, v)`.

Both follow from the van Kampen generation theorem and the Mayer–Vietoris sequence of the cover of
`X` by `S` and the tube.
-/

open CategoryTheory AlgebraicTopology Set Topology Complex

noncomputable section

namespace CassonGordon

open SingularHomology

/-- A non-zero complex number divided by its norm lies on the unit circle. -/
theorem div_norm_mem_circle (w : {w : ℂ // w ≠ 0}) :
    w.1 / (‖w.1‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  simp [Submonoid.unitSphere, (norm_pos_iff.2 w.2).ne']

/-- The direction of a non-zero complex number. -/
def direction : C({w : ℂ // w ≠ 0}, Circle) :=
  ⟨fun w => ⟨w.1 / (‖w.1‖ : ℂ), div_norm_mem_circle w⟩,
    (Continuous.div continuous_subtype_val (Complex.continuous_ofReal.comp
      (continuous_norm.comp continuous_subtype_val))
      fun w => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)).subtype_mk div_norm_mem_circle⟩

/-- A punctured open tube: the points of `S¹ × ℂ` off the core. -/
abbrev PuncturedTube : Type := {q : Circle × ℂ // q.2 ≠ 0}

/-- The inclusion of the torus of radius one in the punctured tube. -/
def torusIn : C(Circle × Circle, PuncturedTube) :=
  ⟨fun q => ⟨(q.1, (q.2 : ℂ)), Circle.coe_ne_zero q.2⟩, by fun_prop⟩

/-- The radial projection of the punctured tube onto the torus of radius one. -/
def torusProj : C(PuncturedTube, Circle × Circle) :=
  ⟨fun q => (q.1.1, direction ⟨q.1.2, q.2⟩), by fun_prop⟩

/-- The punctured tube deforms onto its torus. -/
theorem homotopic_torusIn_comp_torusProj :
    (torusIn.comp torusProj).Homotopic (ContinuousMap.id PuncturedTube) := by
  have hne : ∀ p : unitInterval × PuncturedTube,
      ((1 - (p.1 : ℝ)) * ‖p.2.1.2‖⁻¹ + p.1) • p.2.1.2 ≠ 0 := fun p => by
    refine smul_ne_zero ?_ p.2.2
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 : 0 < ‖p.2.1.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 p.2.2)
    rcases h1.eq_or_lt with h | h
    · rw [← h]; simpa using p.2.2
    · have : 0 ≤ (1 - (p.1 : ℝ)) * ‖p.2.1.2‖⁻¹ := mul_nonneg (by linarith) h3.le
      linarith
  have hc : Continuous fun p : unitInterval × PuncturedTube =>
      ((1 - (p.1 : ℝ)) * ‖p.2.1.2‖⁻¹ + p.1) • p.2.1.2 := by
    refine Continuous.smul (Continuous.add (Continuous.mul (by fun_prop) (Continuous.inv₀
      (by fun_prop) fun p => norm_ne_zero_iff.2 p.2.2)) (by fun_prop)) (by fun_prop)
  refine ⟨⟨⟨fun p => ⟨(p.2.1.1, _), hne p⟩,
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk hc).subtype_mk _⟩,
    fun q => ?_, fun q => ?_⟩⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    simp [torusIn, torusProj, direction, Complex.real_smul, div_eq_inv_mul]
    rfl
  · refine Subtype.ext (Prod.ext rfl ?_)
    simp

/-- Every class of the punctured tube comes from the torus. -/
theorem surjective_map_torusIn : Function.Surjective (integralH1.map torusIn) :=
  integralH1.surjective_map_of_comp_homotopic_id homotopic_torusIn_comp_torusProj

/-- The contraction of the tube onto the parallel at height `c`. -/
theorem homotopic_fst_const (c : ℂ) :
    (⟨fun q => (q.1, c), by fun_prop⟩ : C(Circle × ℂ, Circle × ℂ)).Homotopic
      (ContinuousMap.id _) := by
  refine ⟨⟨⟨fun p => (p.2.1, (1 - (p.1 : ℝ)) • c + (p.1 : ℝ) • p.2.2), by fun_prop⟩,
    fun q => ?_, fun q => ?_⟩⟩
  · simp
  · simp

variable {X : Type} [TopologicalSpace X] {τ : C(Circle × ℂ, X)} {S : Set X}

/-- The part of the tube outside the core, as a map to `S`. -/
def punctureMap (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) : C(PuncturedTube, S) :=
  ⟨fun q => ⟨τ q.1, (hrel q.1).2 q.2⟩, by fun_prop⟩

/-- The meridian of the tube at radius one. -/
def meridianCurve (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) : C(Circle, S) :=
  (punctureMap hrel).comp (torusIn.comp (FundamentalGroup.sliceRight 1))

/-- The parallel of the tube at radius one. -/
def parallelCurve (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) : C(Circle, S) :=
  (punctureMap hrel).comp (torusIn.comp (FundamentalGroup.sliceLeft 1))

/-- A class of the punctured tube is a combination of those of the meridian and the parallel. -/
theorem exists_eq_zsmul_add_zsmul (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) (z : integralH1 PuncturedTube) :
    ∃ a b : ℤ, integralH1.map (punctureMap hrel) z =
      a • integralH1.map (meridianCurve hrel) integralH1.circleGenerator +
        b • integralH1.map (parallelCurve hrel) integralH1.circleGenerator := by
  obtain ⟨c, rfl⟩ := surjective_map_torusIn z
  obtain ⟨a, ha⟩ := integralH1.exists_zsmul_circleGenerator
    (integralH1.map (ContinuousMap.snd : C(Circle × Circle, Circle)) c)
  obtain ⟨b, hb⟩ := integralH1.exists_zsmul_circleGenerator
    (integralH1.map (ContinuousMap.fst : C(Circle × Circle, Circle)) c)
  refine ⟨a, b, ?_⟩
  rw [← integralH1.map_fst_add_map_snd c, integralH1.map_comp_apply, integralH1.map_comp_apply,
    ha, hb, map_add, map_add, add_comm]
  simp only [map_zsmul]
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
    ← integralH1.map_comp_apply]
  rfl

/-- The inclusion of a subset, on spaces. -/
def inclusion (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The tube off its core is path connected. -/
theorem isPathConnected_inter_range (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) :
    IsPathConnected (S ∩ range τ) := by
  have h : S ∩ range τ = τ '' ((univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ)) := by
    ext x
    constructor
    · rintro ⟨hx, q, rfl⟩
      exact ⟨q, ⟨mem_univ _, (hrel q).1 hx⟩, rfl⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨(hrel q).2 hq, q, rfl⟩
  rw [h]
  exact ((isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) 0))).image τ.continuous

/-- **Filling a tube is surjective on first homology.** -/
theorem surjective_map_inclusion [PathConnectedSpace S] (hτ : IsOpenEmbedding τ) (hS : IsOpen S)
    (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) (hcov : ∀ x, x ∉ S → x ∈ range τ) :
    Function.Surjective (integralH1.map (inclusion S)) := by
  have hW : IsPathConnected (range (inclusion S) ∩ range τ) := by
    rw [show range (inclusion S) = S from Subtype.range_coe]
    exact isPathConnected_inter_range hrel
  have hsup := integralH1.range_map_sup_range_map_eq_top (f := inclusion S) (g := τ)
    hS.isOpenEmbedding_subtypeVal hτ (eq_univ_of_forall fun x =>
      (em (x ∈ S)).elim (fun h => Or.inl ⟨⟨x, h⟩, rfl⟩) fun h => Or.inr (hcov x h)) hW
  have hle : LinearMap.range (integralH1.map τ) ≤
      LinearMap.range (integralH1.map (inclusion S)) := by
    have e : τ.comp (⟨fun q => (q.1, (1 : ℂ)), by fun_prop⟩ : C(Circle × ℂ, Circle × ℂ)) =
        (inclusion S).comp ((parallelCurve hrel).comp ContinuousMap.fst) :=
      ContinuousMap.ext fun q => by
        simp [inclusion, parallelCurve, punctureMap, torusIn, FundamentalGroup.sliceLeft]
    have h1 : integralH1.map τ =
        integralH1.map ((inclusion S).comp ((parallelCurve hrel).comp ContinuousMap.fst)) := by
      rw [← e, integralH1.map_comp, integralH1.map_eq_of_homotopic (homotopic_fst_const 1),
        integralH1.map_id]
      rfl
    rw [h1, integralH1.map_comp]
    exact LinearMap.range_comp_le_range _ _
  rw [← LinearMap.range_eq_top, ← hsup, sup_of_le_left hle]

/-- A loop of the tube is homotopic to one off the core. -/
theorem map_mem_range_of_mem_range (hτ : IsOpenEmbedding τ) (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0)
    {w : S} (hw : (w : X) ∈ range τ) (l : Path (w : X) (w : X)) (hl : ∀ t, l t ∈ range τ) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) ∈
      (FundamentalGroup.map (inclusion S) w).range := by
  obtain ⟨a, ha⟩ := hw
  let ℓ : C(unitInterval, Circle × ℂ) := ⟨fun t => hτ.isEmbedding.toHomeomorph.symm ⟨l t, hl t⟩,
    hτ.isEmbedding.toHomeomorph.symm.continuous.comp (l.continuous.subtype_mk hl)⟩
  have hℓ : ∀ t, τ (ℓ t) = l t := fun t =>
    congrArg Subtype.val (hτ.isEmbedding.toHomeomorph.apply_symm_apply ⟨l t, hl t⟩)
  have h0 : ℓ 0 = a := hτ.injective (by rw [hℓ, l.source, ha])
  have h1 : ℓ 1 = a := hτ.injective (by rw [hℓ, l.target, ha])
  have ha2 : a.2 ≠ 0 := (hrel a).1 (ha ▸ w.2)
  let q : Path w w :=
    { toFun := fun t => ⟨τ ((ℓ t).1, a.2), (hrel _).2 ha2⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by rw [h0]; exact ha)
      target' := Subtype.ext (by rw [h1]; exact ha) }
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q),
    congrArg FundamentalGroup.fromPath (Quotient.sound ⟨
      { toFun := fun z => τ ((ℓ z.2).1, (1 - (z.1 : ℝ)) • a.2 + (z.1 : ℝ) • (ℓ z.2).2)
        continuous_toFun := by fun_prop
        map_zero_left := fun t => by simp [q]; rfl
        map_one_left := fun t => by simp [hℓ]
        prop' := fun s t ht => ?_ }⟩)⟩
  rcases ht with rfl | rfl
  · simp [h0, ← add_mul, ha, q]; rfl
  · simp [h1, ← add_mul, ha, q]; rfl

/-- **Filling a tube is surjective on fundamental groups.** -/
theorem surjective_fundamentalGroup_inclusion [PathConnectedSpace S] (hτ : IsOpenEmbedding τ)
    (hS : IsOpen S) (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) (hcov : ∀ x, x ∉ S → x ∈ range τ) {w : S}
    (hw : (w : X) ∈ range τ) :
    Function.Surjective (FundamentalGroup.map (inclusion S) w) := by
  refine MonoidHom.range_eq_top.1 (FundamentalGroup.eq_top_of_isOpen_union hS hτ.isOpen_range
    (eq_univ_of_forall fun x => (em (x ∈ S)).imp id (hcov x))
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance) (isPathConnected_range τ.continuous)
    (isPathConnected_inter_range hrel) ⟨w.2, hw⟩ _ (fun l hl => ?_)
    (map_mem_range_of_mem_range hτ hrel hw))
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    { toFun := fun t => ⟨l t, hl t⟩
      continuous_toFun := l.continuous.subtype_mk hl
      source' := Subtype.ext l.source
      target' := Subtype.ext l.target }), rfl⟩

/-- The Mayer–Vietoris square of `S` and the tube. -/
theorem isMayerVietorisSquare (hτ : IsOpenEmbedding τ) (hS : IsOpen S)
    (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) (hcov : ∀ x, x ∉ S → x ∈ range τ) :
    IsMayerVietorisSquare (TopCat.ofHom (punctureMap hrel))
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(PuncturedTube, Circle × ℂ)))
      (TopCat.ofHom (inclusion S)) (TopCat.ofHom τ) where
  w := rfl
  isEmbedding_fst :=
    (hτ.isEmbedding.comp IsEmbedding.subtypeVal).of_comp (punctureMap hrel).continuous
      continuous_subtype_val
  isEmbedding_left := IsEmbedding.subtypeVal
  isEmbedding_right := hτ.isEmbedding
  exists_of_eq x q h := ⟨⟨q, (hrel q).1 (by
    have : (x : X) = τ q := h
    exact this ▸ x.2)⟩, Subtype.ext h.symm, rfl⟩
  cover := by
    change interior (range (inclusion S)) ∪ interior (range τ) = univ
    rw [hτ.isOpen_range.interior_eq,
      (show range (inclusion S) = S from Subtype.range_coe), hS.interior_eq]
    exact eq_univ_of_forall fun x => (em (x ∈ S)).imp id (hcov x)

/-- **The kernel of filling a tube**: the multiples of the meridian. -/
theorem exists_eq_zsmul_of_map_inclusion_eq_zero (hτ : IsOpenEmbedding τ) (hS : IsOpen S)
    (hrel : ∀ q, τ q ∈ S ↔ q.2 ≠ 0) (hcov : ∀ x, x ∉ S → x ∈ range τ) {x : integralH1 S}
    (hx : integralH1.map (inclusion S) x = 0) :
    ∃ k : ℤ, x = k • integralH1.map (meridianCurve hrel) integralH1.circleGenerator := by
  obtain ⟨z, hz, hz0⟩ := ((isMayerVietorisSquare hτ hS hrel hcov).map_eq_map_iff
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 x 0).1 (hx.trans (map_zero _).symm)
  obtain ⟨c, rfl⟩ := surjective_map_torusIn z
  change integralH1.map (punctureMap hrel) (integralH1.map torusIn c) = x at hz
  change integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ (integralH1.map torusIn c) = 0
    at hz0
  have hfst : integralH1.map (ContinuousMap.fst : C(Circle × Circle, Circle)) c = 0 := by
    have h := congrArg (integralH1.map (ContinuousMap.fst : C(Circle × ℂ, Circle))) hz0
    rw [map_zero, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply] at h
    exact h
  obtain ⟨k, hk⟩ := integralH1.exists_zsmul_circleGenerator
    (integralH1.map (ContinuousMap.snd : C(Circle × Circle, Circle)) c)
  refine ⟨k, ?_⟩
  rw [← hz, ← integralH1.map_fst_add_map_snd c, integralH1.map_comp_apply,
    integralH1.map_comp_apply, hfst, map_zero, zero_add, hk]
  simp only [map_zsmul]
  rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  rfl

end CassonGordon
