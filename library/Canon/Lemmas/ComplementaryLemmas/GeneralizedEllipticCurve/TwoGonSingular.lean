import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.SmoothLift
import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.TwoGonSmooth
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The two singular points of two lines that meet in two points
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.TwoGon

variable {K : Type u} [CommRing K] {m : ℕ} {T : Over (Spec (.of K))}

/-- Over a field, a point of the node is in the group or it is the singular point. -/
theorem exists_toNode_eq_or_eq_zero (h : IsField Γ(T.left, ⊤)) (f : T ⟶ node K m) :
    (∃ x, toNode m x = f) ∨ f = firstLine 0 := by
  have := h.isDomain
  by_cases hf : solutions.coord f 0 + solutions.coord f 1 = 0
  · right
    rcases eq_firstLine_or_eq_secondLine f with e | e
    · have : solutions.coord f 1 = 0 := by rw [e, coord_firstLine_one]
      rw [this, add_zero] at hf
      rw [e, hf]
    · have : solutions.coord f 0 = 0 := by rw [e, coord_secondLine_zero]
      rw [this, zero_add] at hf
      exact node_ext (by rw [this, coord_firstLine_zero]) (by rw [hf, coord_firstLine_one])
  · obtain ⟨c, hc⟩ := h.mul_inv_cancel hf
    exact Or.inl (exists_toNode_eq f (.of_mul_eq_one c hc))

/-- The points of the group in both charts. -/
theorem exists_comp_incl_eq (x : UnitIdempotent Γ(T.left, ⊤)) (b : Bool) :
    ∃ g, g ≫ incl K m = toNode m x ≫ chart K m b := by
  cases b
  · exact ⟨(UnitIdempotent.pointsEquiv T).symm x, by rw [comp_incl, MulEquiv.apply_symm_apply]⟩
  · exact ⟨(UnitIdempotent.pointsEquiv T).symm (x * swapElement _), by
      rw [comp_incl, MulEquiv.apply_symm_apply, toNode_comp_chart x]
      rfl⟩

/-- A thickening of a field that is one step longer than needed. -/
theorem exists_thickening (κ : Type u) [Field κ] (n : ℕ) : ∃ (B : Type u) (_ : CommRing B)
    (_ : κ →+* B) (x : B), IsLocalRing B ∧ x ^ n ≠ 0 ∧ x ^ (n + 1) = 0 := by
  let I : Ideal (PowerSeries κ) := Ideal.span {PowerSeries.X ^ (n + 1)}
  have h : (Ideal.Quotient.mk I PowerSeries.X) ^ n ≠ 0 := by
    rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff]
    intro h
    have := h n n.lt_succ_self
    rw [PowerSeries.coeff_X_pow_self] at this
    exact one_ne_zero this
  have : Nontrivial (PowerSeries κ ⧸ I) := ⟨_, _, h⟩
  refine ⟨PowerSeries κ ⧸ I, inferInstance, (Ideal.Quotient.mk I).comp PowerSeries.C,
    Ideal.Quotient.mk I PowerSeries.X, .of_surjective' _ Ideal.Quotient.mk_surjective, h, ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

theorem pow_mul_eq_pow {B : Type u} [CommRing B] {x a b : B} (hx : x ^ (m + 3) = 0)
    (ha : a - x ∈ Ideal.span {x ^ (m + 2)}) (hb : b - x ∈ Ideal.span {x ^ (m + 2)}) :
    a ^ (m + 1) * b = x ^ (m + 2) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ha
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hb
  have ha' : a = x * (1 + x * (x ^ m * c)) := by linear_combination hc
  have hb' : b = x * (1 + x * (x ^ m * d)) := by linear_combination hd
  obtain ⟨e, he⟩ : x ∣ (1 + x * (x ^ m * c)) ^ (m + 1) - 1 := by
    have h := sub_dvd_pow_sub_pow (1 + x * (x ^ m * c)) 1 (m + 1)
    rw [add_sub_cancel_left, one_pow] at h
    exact (dvd_mul_right x _).trans h
  rw [ha', hb', mul_pow]
  linear_combination (1 + x * (x ^ m * d)) * x ^ (m + 2) * he +
    (e * (1 + x * (x ^ m * d)) + x ^ m * d) * hx

/-- The functions on the spectrum of a field are a field. -/
theorem isField_functions (κ : Type u) [Field κ] : IsField Γ(Spec (.of κ), ⊤) :=
  MulEquiv.isField (Field.toIsField κ)
    (Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv.toMulEquiv

/-- **The group is the smooth locus**: an open part of the curve that is smooth does not contain the
singular points. -/
theorem opensRange_le_of_smooth {U : Scheme.{u}} (j : U ⟶ (curve K m).left) [IsOpenImmersion j]
    (hj : Smooth (j ≫ (curve K m).hom)) : j.opensRange ≤ (incl K m).left.opensRange := by
  rintro _ ⟨u, rfl⟩
  by_contra hu
  let κ := (curve K m).left.residueField (j u)
  let r : Spec κ ⟶ (curve K m).left := (curve K m).left.fromSpecResidueField (j u)
  let f : Over.mk (r ≫ (curve K m).hom) ⟶ curve K m := Over.homMk r rfl
  have hr (o : Spec κ) : r o = j u := Scheme.fromSpecResidueField_apply _ o
  obtain ⟨b, g, hg⟩ := (isOverCover_chart K m).exists_comp_eq _ f
  have hg0 : g = firstLine 0 := by
    refine (exists_toNode_eq_or_eq_zero (isField_functions κ) g).resolve_left ?_
    rintro ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := exists_comp_incl_eq (m := m) x b
    exact hu ⟨w.left (IsLocalRing.closedPoint κ), Eq.trans
      (congrArg (fun q => q.left (IsLocalRing.closedPoint κ)) (hw.trans hg)) (hr _)⟩
  obtain ⟨B, _, ψ, x, _, hx, hx'⟩ := exists_thickening κ (m + 2)
  let I : Ideal B := Ideal.span {x ^ (m + 2)}
  have : Nontrivial (B ⧸ I) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    have h1 := Ideal.span_singleton_eq_top.1 h
    have h2 := (isUnit_pow_iff (m + 1).succ_ne_zero).1 h1
    exact (h2.pow (m + 3)).ne_zero hx'
  have : IsLocalRing (B ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let κ' := IsLocalRing.ResidueField (B ⧸ I)
  let t : Spec (.of B) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom ψ) ≫ r ≫ (curve K m).hom
  let φ : CommRingCat.of B ⟶ .of (B ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let π : CommRingCat.of (B ⧸ I) ⟶ .of κ' := CommRingCat.ofHom (IsLocalRing.residue _)
  let ρ : Over.mk (Spec.map φ ≫ t) ⟶ Over.mk t := Over.homMk (Spec.map φ) rfl
  let σ : Over.mk (Spec.map π ≫ Spec.map φ ≫ t) ⟶ Over.mk (Spec.map φ ≫ t) :=
    Over.homMk (Spec.map π) rfl
  let τ : Over.mk (Spec.map π ≫ Spec.map φ ≫ t) ⟶ Over.mk (r ≫ (curve K m).hom) :=
    Over.homMk (Spec.map π ≫ Spec.map φ ≫ Spec.map (CommRingCat.ofHom ψ)) rfl
  let ξ : Γ((Over.mk (Spec.map φ ≫ t)).left, ⊤) := (Scheme.ΓSpecIso (.of (B ⧸ I))).inv (φ x)
  have hξ : ξ ^ (m + 2) = 0 := by
    rw [← map_pow, ← map_pow]
    refine (congrArg _ ?_).trans (map_zero _)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  let p : Over.mk (Spec.map φ ≫ t) ⟶ node K m := nodePoint ξ ξ hξ (by rw [← hξ]; ring)
  have hσ : σ.left.appTop ξ = 0 := by
    refine (appTop_specMap (IsLocalRing.residue (B ⧸ I)) (φ x)).trans ?_
    rw [(IsLocalRing.residue_eq_zero_iff _).2, map_zero]
    refine (IsLocalRing.mem_maximalIdeal _).2 fun h => (h.pow (m + 2)).ne_zero ?_
    exact (map_pow φ.hom x _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl))
  have hp : σ ≫ p = τ ≫ g := by
    rw [hg0, comp_firstLine, map_zero]
    refine node_ext ?_ ?_
    · rw [solutions.coord_comp, coord_firstLine_zero, ← hσ]
      exact congrArg _ (solutions.coord_mk _ _ 0)
    · rw [solutions.coord_comp, coord_firstLine_one, ← hσ]
      exact congrArg _ (solutions.coord_mk _ _ 1)
  have hC : (p ≫ chart K m b).left (IsLocalRing.closedPoint (B ⧸ I)) = j u := by
    have h1 : σ.left (IsLocalRing.closedPoint κ') = IsLocalRing.closedPoint (B ⧸ I) :=
      IsLocalRing.comap_closedPoint (IsLocalRing.residue (B ⧸ I))
    have h2 : σ ≫ p ≫ chart K m b = τ ≫ f :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ chart K m b) hp).trans
        ((Category.assoc _ _ _).trans (congrArg (τ ≫ ·) hg)))
    exact (congrArg _ h1.symm).trans ((congrArg (fun q => q.left (IsLocalRing.closedPoint κ'))
      h2).trans (hr _))
  let J : Over.mk (j ≫ (curve K m).hom) ⟶ curve K m := Over.homMk j rfl
  have : IsOpenImmersion J.left := ‹IsOpenImmersion j›
  obtain ⟨c, hc⟩ := exists_comp_eq_of_closedPoint J _ (p ≫ chart K m b) ⟨u, hC.symm⟩
  have hφ : Function.Surjective φ.hom := Ideal.Quotient.mk_surjective
  have hn : IsNilpotent (RingHom.ker φ.hom) := by
    refine ⟨2, ?_⟩
    change (RingHom.ker (Ideal.Quotient.mk I)) ^ 2 = _
    rw [Ideal.mk_ker, Ideal.span_singleton_pow, ← pow_mul, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]
    exact pow_eq_zero_of_le (by omega) hx'
  obtain ⟨d, hd, hd'⟩ := exists_lift_of_smooth (j ≫ (curve K m).hom) φ hφ hn t c.left (Over.w c)
  let D : Over.mk t ⟶ curve K m := Over.homMk (d ≫ j) ((Category.assoc _ _ _).trans hd')
  have hD : ρ ≫ D = p ≫ chart K m b := by
    rw [← hc]
    exact Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) hd))
  have hB : D.left (IsLocalRing.closedPoint B) ∈ Set.range (chart K m b).left := by
    have : IsLocalHom φ.hom := .of_surjective _ hφ
    have h1 : ρ.left (IsLocalRing.closedPoint (B ⧸ I)) = IsLocalRing.closedPoint B :=
      IsLocalRing.comap_closedPoint φ.hom
    exact ⟨_, (congrArg (fun q => q.left (IsLocalRing.closedPoint (B ⧸ I))) hD).symm.trans
      (congrArg D.left h1)⟩
  obtain ⟨D', hD'⟩ := exists_comp_eq_of_closedPoint (chart K m b) _ D hB
  have hp' : ρ ≫ D' = p := by
    rw [← cancel_mono (chart K m b), Category.assoc, hD', hD]
  have hi (i : Fin 2) : (Scheme.ΓSpecIso (.of B)).hom (solutions.coord D' i) - x ∈ I := by
    let eB := (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv
    let eC := (Scheme.ΓSpecIso (.of (B ⧸ I))).commRingCatIsoToRingEquiv
    refine Ideal.Quotient.eq.1 (eC.symm.injective ?_)
    refine (appTop_specMap (Ideal.Quotient.mk I) (eB (solutions.coord D' i))).symm.trans ?_
    refine (congrArg ρ.left.appTop (eB.symm_apply_apply _)).trans ?_
    refine (solutions.coord_comp ρ D' i).symm.trans ((congrArg (solutions.coord · i) hp').trans ?_)
    fin_cases i
    exacts [solutions.coord_mk _ _ 0, solutions.coord_mk _ _ 1]
  refine hx (Eq.trans (pow_mul_eq_pow hx' (hi 0) (hi 1)).symm ?_)
  rw [← map_pow, ← map_mul, pow_mul_coord, map_zero]

end ComplementaryLemmas.TwoGon
