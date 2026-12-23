/-
The pieces left by compatible curves are no spheres, discs, annuli or tori.
-/
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Curves
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.BordismPresentation.Markings.Proofs.ParallelRegion
import Canon.Lemmas.Surface.ClosedTypes.FoldedSphere
import Canon.Lemmas.Surface.ClosedTypes.SmallGluings
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.MarkedDisc
import Canon.Lemmas.Surface.StandardCup

/-!
# The pieces left by compatible curves

Let compatible inner curves cut a piece `U`.  A part with one side would be a disc bounded by one
of them; a part of genus zero with two sides would make one of them peripheral in `U`, would show
two of them parallel or would close up to a torus.  So every part has sides and `3 ≤ 2 h + m`.

## Main results

* `BordismPresentation.Markings.CutModel.boundsDisk`
* `BordismPresentation.Markings.CutModel.isPeripheralLoop`
* `BordismPresentation.Markings.CutModel.genus_eq_one_of_glued`
* `BordismPresentation.Markings.three_le_of_cutModel`
-/

noncomputable section

open Set Topology Metric Function Surface
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {C : Set (Set S)} {W U : Set S} {K : Type} [TopologicalSpace K]

/-- A cylinder with given circles at its two ends. -/
theorem exists_cylinder_homeomorph (hK : IsOfType K 0 2 0) {a b : Circle → K}
    (ha : Continuous a) (hb : Continuous b) (hai : Injective a) (hbi : Injective b)
    (han : ∀ z, ¬ IsPlanarAt (a z)) (hbn : ∀ z, ¬ IsPlanarAt (b z))
    (hab : Disjoint (range a) (range b)) :
    ∃ (F : Circle × unitInterval ≃ₜ K) (ε δ : ℤˣ), (∀ z, F (z, 0) = a (z ^ (ε : ℤ))) ∧
      ∀ z, F (z, 1) = b (z ^ (δ : ℤ)) := by
  obtain ⟨F, ε, hF⟩ := isOfType_cylinder.exists_homeomorph_of_circles hK
    (γ := fun k w => (w, if k = 1 then 1 else 0)) (fun k => by fun_prop)
    (fun k w w' h => congrArg Prod.fst h)
    (fun k w => not_isPlanarAt_cylinder_end w (by split_ifs <;> simp))
    (fun i j h => disjoint_left.2 (by
      rintro x ⟨z, rfl⟩ ⟨w, hw⟩
      fin_cases i <;> fin_cases j <;> simp at hw h))
    (δ := ![a, b]) (Fin.forall_fin_two.2 ⟨ha, hb⟩) (Fin.forall_fin_two.2 ⟨hai, hbi⟩)
    (Fin.forall_fin_two.2 ⟨han, hbn⟩) (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | exact hab | exact hab.symm)
  exact ⟨F, ε 0, ε 1, fun z => by simpa using hF 0 z, fun z => by simpa using hF 1 z⟩

namespace CutModel

variable (T : CutModel I C W K)

/-- The closure of the piece is the piece and the images of the sides. -/
theorem mem_or_exists_side {x : S} (hx : x ∈ closure W) :
    x ∈ W ∨ ∃ e, x ∈ range (T.toFun ∘ T.rim e) := by
  obtain ⟨k, rfl⟩ := T.range_eq.symm.subset hx
  by_cases hk : IsPlanarAt k
  · exact .inl (T.image_eq.subset ⟨k, hk, rfl⟩)
  · obtain ⟨e, z, rfl⟩ := T.exists_rim k hk
    exact .inr ⟨e, z, rfl⟩

/-- The image of a side misses the piece. -/
theorem disjoint_side (hW : IsCutComponent I C W) (e : Fin T.holes) :
    Disjoint (range (T.toFun ∘ T.rim e)) W := by
  refine disjoint_right.2 fun x hxW hx => ?_
  have hreg := mem_region.1 (subset_region hW hxW)
  rcases T.side_mem e with h | ⟨y, -, hy⟩
  exacts [hreg.2 _ h hx, hreg.1 (connectedComponentIn_subset _ _ (hy.subset hx))]

/-- With sides going to disjoint circles the map is injective. -/
theorem injective_toFun (hW : IsCutComponent I C W) (hd : Pairwise fun e e' =>
    Disjoint (range (T.toFun ∘ T.rim e)) (range (T.toFun ∘ T.rim e'))) : Injective T.toFun := by
  intro x y h
  by_cases hx : IsPlanarAt x <;> by_cases hy : IsPlanarAt y
  · exact T.injOn hx hy h
  · obtain ⟨e, z, rfl⟩ := T.exists_rim y hy
    exact absurd (T.image_eq.subset ⟨x, hx, rfl⟩)
      (disjoint_left.1 (T.disjoint_side hW e) ⟨z, h.symm⟩)
  · obtain ⟨e, z, rfl⟩ := T.exists_rim x hx
    exact absurd (T.image_eq.subset ⟨y, hy, rfl⟩)
      (disjoint_left.1 (T.disjoint_side hW e) ⟨z, h⟩)
  · obtain ⟨e, z, rfl⟩ := T.exists_rim x hx
    obtain ⟨e', z', rfl⟩ := T.exists_rim y hy
    obtain rfl : e = e' := by_contra fun hne =>
      disjoint_left.1 (hd hne) (mem_range_self z) ⟨z', h.symm⟩
    rw [T.injective_side e h]

variable [T2Space S]

/-- **One side.**  The piece with the curve is a closed disc. -/
theorem boundsDisk (h0 : T.genus = 0) (h1 : T.holes = 1) (hinj : Injective T.toFun)
    (hU : range T.toFun ⊆ U) (e : Fin T.holes) :
    BoundsDisk (Subtype.val ⁻¹' range (T.toFun ∘ T.rim e) : Set U) := by
  have hK : IsOfType K 0 1 0 := by simpa only [h0, h1] using T.isOfType
  let γ : Fin 1 → Circle → closedBall (0 : ℂ) 1 := fun _ w =>
    ⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩
  obtain ⟨F, ε, hF⟩ := isOfType_closedBall_complex.exists_homeomorph_of_circles hK (γ := γ)
    (fun _ => continuous_subtype_val.subtype_mk _)
    (fun _ w w' h => Subtype.ext (by simpa [γ] using h))
    (fun _ w => (not_isPlanarAt_closedBall_iff _).2 (Circle.norm_coe w))
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (δ := fun _ => T.rim e) (fun _ => T.continuous_rim e) (fun _ => T.injective_rim e)
    (fun _ => T.not_isPlanarAt_rim e) (fun i j h => absurd (Subsingleton.elim i j) h)
  have hFU : ∀ x, T.toFun (F x) ∈ U := fun x => hU (mem_range_self _)
  refine ⟨fun x => ⟨T.toFun (F x), hFU x⟩, ((T.continuous.comp F.continuous).isClosedEmbedding
    (hinj.comp F.injective)).isEmbedding.codRestrict U hFU, ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨(show Circle from ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩) ^ ((ε 0 : ℤˣ) : ℤ), ?_⟩
    rw [comp_apply, ← hF]
    exact congrArg Subtype.val hxy
  · rintro ⟨z, hz⟩
    refine ⟨γ 0 (z ^ ((ε 0 : ℤˣ) : ℤ)), Circle.norm_coe _, Subtype.ext ?_⟩
    show T.toFun (F _) = y
    rw [hF, zpow_units_zpow_units]
    exact hz

variable (h0 : T.genus = 0) (h2 : T.holes = 2) {e e' : Fin T.holes} (hne : e ≠ e')
include h0 h2 hne

/-- **Two sides, one of them outside.**  The other one is peripheral. -/
theorem isPeripheralLoop [CompactSpace K] (hW : IsCutComponent I C W)
    (hd : Disjoint (range (T.toFun ∘ T.rim e)) (range (T.toFun ∘ T.rim e'))) (hWU : W ⊆ U)
    (he : range (T.toFun ∘ T.rim e) ⊆ U) (he' : Disjoint (range (T.toFun ∘ T.rim e')) U) :
    IsPeripheralLoop (Subtype.val ⁻¹' range (T.toFun ∘ T.rim e) : Set U) := by
  obtain ⟨G, ε, δ, hG, hGr, hcl, hF0, hF1⟩ := T.exists_cylinder h0 h2 hne hd
    (T.disjoint_side hW e).symm (T.disjoint_side hW e').symm
  have hmem : ∀ p : Circle × unitInterval, G p ∈ U ↔ (p.2 : ℝ) < 1 := by
    rintro ⟨w, t⟩
    constructor
    · intro h
      refine t.2.2.lt_of_ne fun ht => disjoint_left.1 he' ⟨w ^ (δ : ℤ), ?_⟩ h
      rw [show t = 1 from Subtype.ext ht, comp_apply, ← hF1]
    · intro h
      rcases hcl.subset (hGr.subset (mem_range_self (w, t))) with k | k | ⟨z, hz⟩
      · exact hWU k
      · exact he k
      · refine absurd h (not_lt.2 ?_)
        have : G (w, t) = G (z ^ (δ : ℤ), 1) := by
          rw [hF1, zpow_units_zpow_units]
          exact hz.symm
        rw [(Prod.ext_iff.1 (hG.injective this)).2]
        simp
  have hpos : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), 0 < ‖(z : ℂ)‖ := fun z => norm_pos_iff.2 z.2.2
  have hcirc : ∀ p : G ⁻¹' U, 0 < 1 - (p.1.2 : ℝ) := fun p => sub_pos.2 ((hmem p.1).1 p.2)
  let P : ↥(closedBall (0 : ℂ) 1 \ {0}) ≃ₜ G ⁻¹' U :=
  { toFun := fun z => ⟨(⟨((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * z, mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (hpos z).ne'])⟩,
      ⟨1 - ‖(z : ℂ)‖, by linarith [mem_closedBall_zero_iff.1 z.2.1], by linarith [hpos z]⟩),
      (hmem _).2 (by linarith [hpos z])⟩
    invFun := fun p => ⟨((1 - (p.1.2 : ℝ) : ℝ) : ℂ) * p.1.1, mem_closedBall_zero_iff.2 (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hcirc p).le]
        linarith [p.1.2.2.1]), by
        simp only [mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
        exact ⟨(hcirc p).ne', p.1.1.coe_ne_zero⟩⟩
    left_inv := fun z => Subtype.ext (by
      show ((1 - (1 - ‖(z : ℂ)‖) : ℝ) : ℂ) * (((‖(z : ℂ)‖⁻¹ : ℝ) : ℂ) * z) = z
      rw [sub_sub_cancel, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hpos z).ne',
        Complex.ofReal_one, one_mul])
    right_inv := fun p => by
      have h : ‖((1 - (p.1.2 : ℝ) : ℝ) : ℂ) * p.1.1‖ = 1 - (p.1.2 : ℝ) := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hcirc p).le]
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · show ((‖((1 - (p.1.2 : ℝ) : ℝ) : ℂ) * p.1.1‖⁻¹ : ℝ) : ℂ) * (_ * _) = _
        rw [h, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hcirc p).ne',
          Complex.ofReal_one, one_mul]
      · show 1 - ‖((1 - (p.1.2 : ℝ) : ℝ) : ℂ) * p.1.1‖ = _
        rw [h, sub_sub_cancel]
    continuous_toFun := by
      refine ((Continuous.subtype_mk ?_ _).prodMk ((continuous_const.sub
        continuous_subtype_val.norm).subtype_mk _)).subtype_mk _
      exact (Complex.continuous_ofReal.comp
        (continuous_subtype_val.norm.inv₀ fun z => (hpos z).ne')).mul continuous_subtype_val
    continuous_invFun := by fun_prop }
  refine ⟨U.restrictPreimage G ∘ P, (hG.restrictPreimage U).comp P.isClosedEmbedding, ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨(P z).1.1 ^ (ε : ℤ), ?_⟩
    rw [comp_apply, ← hF0]
    refine Eq.trans ?_ (congrArg Subtype.val hzy)
    show G ((P z).1.1, 0) = G (P z).1
    refine congrArg G (Prod.ext rfl (Subtype.ext ?_))
    show (0 : ℝ) = 1 - ‖(z : ℂ)‖
    rw [hz, sub_self]
  · rintro ⟨z, hz⟩
    have hz' : G (z ^ (ε : ℤ), 0) = y := by
      rw [hF0, zpow_units_zpow_units]
      exact hz
    refine ⟨P.symm ⟨(z ^ (ε : ℤ), 0), by rw [mem_preimage, hz']; exact hy⟩, ?_, ?_⟩
    · show ‖((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * ((z ^ (ε : ℤ) : Circle) : ℂ)‖ = 1
      rw [norm_mul, Circle.norm_coe]
      simp
    · rw [comp_apply, P.apply_symm_apply]
      exact Subtype.ext hz'

/-- **Two sides on one curve.**  A closed surface made so is a torus. -/
theorem genus_eq_one_of_glued (hW : IsCutComponent I C W)
    (heq : range (T.toFun ∘ T.rim e) = range (T.toFun ∘ T.rim e'))
    (huniv : closure W = univ) {g : ℕ} (hS : IsOfType S g 0 0) : g = 1 := by
  have hK : IsOfType K 0 2 0 := by simpa only [h0, h2] using T.isOfType
  set A := T.toFun ∘ T.rim e with hA
  have hemb : ∀ k, IsEmbedding (T.toFun ∘ T.rim k) := fun k =>
    ((T.continuous.comp (T.continuous_rim k)).isClosedEmbedding (T.injective_side k)).isEmbedding
  let σ : Circle ≃ₜ Circle := (hemb e).toHomeomorph.trans
    ((Homeomorph.setCongr heq).trans (hemb e').toHomeomorph.symm)
  have hσ : ∀ z, T.toFun (T.rim e' (σ z)) = A z := fun z =>
    congrArg Subtype.val ((hemb e').toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr heq) ((hemb e).toHomeomorph z)))
  obtain ⟨F, ε, δ, hF0, hF1⟩ := exists_cylinder_homeomorph hK (T.continuous_rim e)
    (T.continuous_rim e' |>.comp σ.continuous) (T.injective_rim e)
    ((T.injective_rim e').comp σ.injective) (T.not_isPlanarAt_rim e)
    (fun z => T.not_isPlanarAt_rim e' _)
    ((T.disjoint_rim hne).mono_right (range_comp_subset_range _ _))
  set G := T.toFun ∘ F with hGdef
  have hG0 : ∀ w, G (w, 0) = A (w ^ (ε : ℤ)) := fun w => congrArg T.toFun (hF0 w)
  have hG1 : ∀ w, G (w, 1) = A (w ^ (δ : ℤ)) := fun w => by
    rw [hGdef, comp_apply, hF1, comp_apply, hσ]
  have hs : ∀ w : Circle, (w ^ ((ε * δ : ℤˣ) : ℤ)) ^ (δ : ℤ) = w ^ (ε : ℤ) := fun w => by
    rw [← zpow_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  have hmid : ∀ {w : Circle} {t : unitInterval}, t ≠ 0 → t ≠ 1 → IsPlanarAt (F (w, t)) :=
    fun {w t} ht0 ht1 => by
      by_contra hp
      obtain ⟨k, z, hz⟩ := T.exists_rim _ hp
      rcases eq_or_eq_of_eq_two h2 hne k with rfl | rfl
      · exact ht0 (Prod.ext_iff.1 (F.injective (show F (w, t) = F (z ^ (ε : ℤ), 0) by
          rw [hF0, zpow_units_zpow_units, hz]))).2
      · exact ht1 (Prod.ext_iff.1 (F.injective (show F (w, t) = F (σ.symm z ^ (δ : ℤ), 1) by
          rw [hF1, zpow_units_zpow_units, comp_apply, σ.apply_symm_apply, hz]))).2
  have hAinj : Injective A := T.injective_side e
  have hpow : ∀ η : ℤˣ, Injective fun w : Circle => w ^ (η : ℤ) := fun η a b h => by
    rw [← zpow_units_zpow_units η a, show a ^ (η : ℤ) = b ^ (η : ℤ) from h,
      zpow_units_zpow_units]
  have hoff : ∀ {w v : Circle} {t : unitInterval}, t ≠ 0 → t ≠ 1 → G (w, t) ≠ A v :=
    fun {w v t} h h' he => disjoint_left.1 (T.disjoint_side hW e) (mem_range_self v) (by
      rw [← hA, ← he]
      exact T.image_eq.subset ⟨_, hmid h h', rfl⟩)
  have hfib : ∀ x y, G x = G y ↔ x = y ∨
      (∃ w, x = (w, 0) ∧ y = (w ^ ((ε * δ : ℤˣ) : ℤ), 1)) ∨
      ∃ w, y = (w, 0) ∧ x = (w ^ ((ε * δ : ℤˣ) : ℤ), 1) := by
    rintro ⟨w, t⟩ ⟨v, u⟩
    constructor
    · intro h
      by_cases ht0 : t = 0
      · subst ht0
        rw [hG0] at h
        by_cases hu0 : u = 0
        · subst hu0
          rw [hG0] at h
          exact .inl (by rw [hpow ε (hAinj h)])
        by_cases hu1 : u = 1
        · subst hu1
          rw [hG1] at h
          refine .inr (.inl ⟨w, rfl, Prod.ext ?_ rfl⟩)
          exact hpow δ ((hAinj h).symm.trans (hs w).symm)
        exact absurd h.symm (hoff hu0 hu1)
      by_cases ht1 : t = 1
      · subst ht1
        rw [hG1] at h
        by_cases hu1 : u = 1
        · subst hu1
          rw [hG1] at h
          exact .inl (by rw [hpow δ (hAinj h)])
        by_cases hu0 : u = 0
        · subst hu0
          rw [hG0] at h
          refine .inr (.inr ⟨v, rfl, Prod.ext ?_ rfl⟩)
          exact hpow δ ((hAinj h).trans (hs v).symm)
        exact absurd h.symm (hoff hu0 hu1)
      by_cases hu : u = 0 ∨ u = 1
      · rcases hu with rfl | rfl
        · rw [hG0] at h
          exact absurd h (hoff ht0 ht1)
        · rw [hG1] at h
          exact absurd h (hoff ht0 ht1)
      push Not at hu
      exact .inl (F.injective (T.injOn (hmid ht0 ht1) (hmid hu.1 hu.2) h))
    · rintro (h | ⟨z, hx, hy⟩ | ⟨z, hy, hx⟩)
      · rw [h]
      · rw [hx, hy, hG0, hG1, hs]
      · rw [hx, hy, hG0, hG1, hs]
  have hGs : Surjective G := by
    refine range_eq_univ.1 ?_
    rw [hGdef, range_comp, F.surjective.range_eq, image_univ, T.range_eq, huniv]
  rcases exists_torus_or_two_folds (isClosedGluing_of_cylinder (ε * δ)
      (T.continuous.comp F.continuous) hGs hfib) with k | k
  · exact hS.genus_unique k.isOfType
  · exact absurd hS ((k.isNonorientableOfGenus two_pos).not_isOfType g)

end CutModel

variable [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {D : Set (Set S)} {g n : ℕ}

/-- A closed surface with one tube has no markings. -/
theorem not_isOfType_torus_of_isAdapted (hU : M.IsAdapted U) : ¬ IsOfType ↥U 1 0 0 := by
  intro h
  obtain ⟨h', b, hT, hb⟩ := exists_isOfType hU
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType h hT
  have h0 : inner M U = ∅ := (ncard_eq_zero (finite_inner M U)).1 (by omega)
  obtain ⟨T, hT3, hTc⟩ := exists_isCore_of_inner_eq_empty hU h0
  have := (eq_of_isOfType h (hTc.isOfType_piece hU)).1
  omega

/-- **The parts left by compatible curves.**  Each has a side, and `3 ≤ 2 h + m`. -/
theorem three_le_of_cutModel (hS : IsOfType S g n 0) (hU : M.IsAdapted U) (hD : D.Finite)
    (hDne : D.Nonempty) (hDi : ∀ c ∈ D, IsInnerCurve U c) (hDc : D.Pairwise (Compat U))
    (hW : IsCutComponent I (outer M U ∪ D) W) (hWU : W ⊆ U)
    (T : CutModel I (outer M U ∪ D) W K) [T2Space K] [CompactSpace K] :
    1 ≤ T.holes ∧ 3 ≤ 2 * T.genus + T.holes := by
  have := X.t2Space
  have hout : ∀ c ∈ outer M U, Disjoint c U := fun c hc =>
    (curve_subset_or_disjoint hU hc.1).resolve_left hc.2
  have hside : ∀ e, range (T.toFun ∘ T.rim e) ∈ D ∨ Disjoint (range (T.toFun ∘ T.rim e)) U :=
    fun e => by
      rcases T.side_mem e with (h | h) | ⟨y, -, hy⟩
      · exact .inr (hout _ h)
      · exact .inl h
      · exact .inr (disjoint_left.2 fun x hx hxU => notMem_boundary_of_isAdapted hU hxU
          (connectedComponentIn_subset _ _ (hy.subset hx)))
  have hWo : IsOpen W := by
    obtain ⟨x, -, rfl⟩ := hW
    have := locallyConnectedSpace I S
    refine IsOpen.connectedComponentIn
      ((ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).union
        ?_).isOpen_compl
    rw [sUnion_eq_biUnion]
    refine ((M.finite_curves.subset fun c hc => hc.1).union hD).isClosed_biUnion fun c hc => ?_
    exact hc.elim (fun h => isClosed_curve M h.1)
      fun h => (hDi c h).isSimpleClosedCurve.isCompact.isClosed
  have hWne : W.Nonempty := (isConnected_of_isCutComponent hW).nonempty
  obtain ⟨e₀, he₀⟩ : ∃ e, range (T.toFun ∘ T.rim e) ∈ D := by
    by_contra hno
    push Not at hno
    obtain ⟨c, hc⟩ := hDne
    obtain ⟨x, hx⟩ := (hDi c hc).isSimpleClosedCurve.isConnected.nonempty
    obtain ⟨w, hw⟩ := hWne
    refine (mem_region.1 (subset_region hW ?_)).2 c (.inr hc) hx
    refine (isConnected_of_isCutComponent (isCutComponent_outer hU)).isPreconnected
      |>.subset_of_closure_inter_subset hWo ⟨w, hWU hw, hw⟩ (fun y ⟨hy, hyU⟩ => ?_)
      ((hDi c hc).1 hx)
    exact (T.mem_or_exists_side hy).resolve_right fun ⟨e, he⟩ =>
      disjoint_left.1 ((hside e).resolve_left (hno e)) he hyU
  have hpos : 1 ≤ T.holes := by have := e₀.isLt; omega
  refine ⟨hpos, ?_⟩
  by_contra hlt
  have h0 : T.genus = 0 := by omega
  have hU₀ := (hDi _ he₀).1
  obtain h1 | h2 : T.holes = 1 ∨ T.holes = 2 := by omega
  · have hsub : Subsingleton (Fin T.holes) := by rw [h1]; infer_instance
    refine (hDi _ he₀).2.2.1 (T.boundsDisk h0 h1 (T.injective_toFun hW fun e e' h =>
      absurd (Subsingleton.elim e e') h) ?_ e₀)
    rintro x ⟨k, rfl⟩
    rcases T.mem_or_exists_side (T.range_eq.subset (mem_range_self k)) with h | ⟨e, he⟩
    · exact hWU h
    · exact hU₀ (Subsingleton.elim e e₀ ▸ he)
  obtain ⟨e₁, hne⟩ : ∃ e₁, e₀ ≠ e₁ := by
    obtain ⟨e₁, he₁⟩ := Fintype.exists_ne_of_one_lt_card (by simp [h2]) e₀
    exact ⟨e₁, he₁.symm⟩
  rcases hside e₁ with he₁ | he₁
  · by_cases heq : range (T.toFun ∘ T.rim e₀) = range (T.toFun ∘ T.rim e₁)
    · set c := range (T.toFun ∘ T.rim e₀) with hc
      have hall : ∀ e, range (T.toFun ∘ T.rim e) = c := fun e => by
        obtain rfl | rfl := eq_or_eq_of_eq_two h2 hne e
        exacts [rfl, heq.symm]
      have hcl : closure W = W ∪ c := by
        refine Subset.antisymm (fun x hx => (T.mem_or_exists_side hx).imp_right
          fun ⟨e, he⟩ => hall e ▸ he) (union_subset subset_closure ?_)
        rintro x ⟨z, rfl⟩
        exact T.range_eq.subset (mem_range_self _)
      have := hS.connectedSpace
      have huniv : closure W = univ :=
        IsClopen.eq_univ ⟨isClosed_closure, hcl ▸ T.isOpen_union e₀ e₁ hne heq⟩ hWne.closure
      have hUuniv : U = univ := univ_subset_iff.1
        (huniv.symm.subset.trans (hcl.subset.trans (union_subset hWU hU₀)))
      obtain rfl := (hS.homeomorph_standard_of_isPlanarAt fun x => isPlanarAt_of_notMem_boundary X
        (notMem_boundary_of_isAdapted hU (hUuniv ▸ mem_univ x))).1
      have e : ↥U ≃ₜ S := (Homeomorph.setCongr hUuniv).trans (Homeomorph.Set.univ S)
      have hg := T.genus_eq_one_of_glued h0 h2 hne hW heq huniv hS
      exact not_isOfType_torus_of_isAdapted hU (hg ▸ hS.of_homeomorph e.symm)
    · refine (hDc he₀ he₁ heq).2 (T.isParallelIn X
        ((M.finite_curves.subset fun c hc => hc.1).union hD) ?_ ?_ ?_ hW h0 h2 (.inr he₀)
        (.inr he₁) heq (isOpen_of_isAdapted hU) hWU hU₀ (hDi _ he₁).1)
      · exact fun c hc => hc.elim (fun h => M.isSimpleClosedCurve c h.1)
          fun h => (hDi c h).isSimpleClosedCurve
      · intro c hc d hd hne'
        rcases hc with hc | hc <;> rcases hd with hd | hd
        exacts [M.pairwise_disjoint hc.1 hd.1 hne', (hout c hc).mono_right (hDi d hd).1,
          ((hout d hd).mono_right (hDi c hc).1).symm, (hDc hc hd hne').1]
      · exact fun c hc => hc.elim (fun h => M.disjoint_boundary c h.1) fun h =>
          disjoint_left.2 fun x hx => notMem_boundary_of_isAdapted hU ((hDi c h).1 hx)
  · exact (hDi _ he₀).2.2.2
      (T.isPeripheralLoop h0 h2 hne hW (he₁.symm.mono_left hU₀) hWU hU₀ he₁)

end BordismPresentation.Markings
