import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ChartData
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The map of an affine scheme given by a square of homogeneous coordinates

Over projective chart data, a square `M` of elements of a ring with trace one, vanishing minors and
rows killed by the relations of every chart, gives a map from the spectrum to the scheme: where
`M j j` is invertible it lands in the chart `j`, with ratios `M j l / M j j`.

## Main results

* `AlgebraicGeometry.exists_hom_of_ratioData`
-/

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial

namespace AlgebraicGeometry

section Homogenise

variable {σ : Type*} {A S T : Type*} [CommRing A] [CommRing S] [CommRing T] (g : A →+* S)

/-- Evaluation of a polynomial made homogeneous of its total degree by the variable `j`. -/
noncomputable def homogenisedEval (v : σ → S) (j : σ) (p : MvPolynomial σ A) : S :=
  ∑ d ∈ p.support, g (p.coeff d) * (d.prod fun l e => v l ^ e) *
    v j ^ (p.totalDegree - d.sum fun _ e => e)

/-- Homogenised evaluation is homogeneous. -/
theorem homogenisedEval_mul (v : σ → S) (c : S) (j : σ) (p : MvPolynomial σ A) :
    homogenisedEval g (fun l => v l * c) j p =
      c ^ p.totalDegree * homogenisedEval g v j p := by
  rw [homogenisedEval, homogenisedEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hsum : (d.sum fun _ e => e) ≤ p.totalDegree := le_totalDegree hd
  have hprod : (d.prod fun l e => (v l * c) ^ e) =
      (d.prod fun l e => v l ^ e) * c ^ (d.sum fun _ e => e) := by
    simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, mul_pow, show c ^ p.totalDegree =
    c ^ (d.sum fun _ e => e) * c ^ (p.totalDegree - d.sum fun _ e => e) by
      rw [← pow_add, Nat.add_sub_cancel' hsum]]
  ring

/-- Homogenised evaluation with the extra variable at one is evaluation. -/
theorem homogenisedEval_eq_eval₂ (v : σ → S) (j : σ) (hj : v j = 1) (p : MvPolynomial σ A) :
    homogenisedEval g v j p = eval₂ g v p := by
  rw [eval₂_eq, homogenisedEval]
  exact Finset.sum_congr rfl fun d _ => by rw [hj, one_pow, mul_one]; rfl

/-- Ring maps commute with homogenised evaluation. -/
theorem map_homogenisedEval (f : S →+* T) (v : σ → S) (j : σ) (p : MvPolynomial σ A) :
    f (homogenisedEval g v j p) = homogenisedEval (f.comp g) (fun l => f (v l)) j p := by
  simp [homogenisedEval, map_sum, map_finsuppProd]

end Homogenise

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t)

/-- Every function on a chart is a polynomial in the ratios. -/
theorem surjective_eval₂Hom_ratio (j : D.index) :
    Function.Surjective (eval₂Hom (baseHom t (D.chart j)) (D.ratio j)) := by
  rw [← RingHom.range_eq_top, eq_top_iff, ← D.closure_eq_top j, Subring.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
  · exact ⟨C a, eval₂Hom_C _ _ _⟩
  · exact ⟨X l, eval₂Hom_X' _ _ _⟩

variable {R : CommRingCat.{u}} (φ : A →+* R) (M : D.index → D.index → R)

/-- A square with trace one, vanishing minors, and rows killed by the relations of the charts. -/
structure IsRatioData : Prop where
  /-- The trace is one. -/
  trace_eq_one : letI := Fintype.ofFinite D.index; ∑ k, M k k = 1
  /-- The minors vanish. -/
  minor : ∀ k l p q, M k l * M p q = M k q * M p l
  /-- A relation between the ratios of a chart holds for the row of the chart up to torsion. -/
  relation : ∀ (j : D.index) (p : MvPolynomial D.index A),
    eval₂Hom (baseHom t (D.chart j)) (D.ratio j) p = 0 →
      ∃ e : ℕ, M j j ^ e * homogenisedEval φ (M j) j p = 0

/-- A map on the functions of the chart `j` compatible with the square. -/
def IsRatioHom {L : CommRingCat.{u}} (g : R ⟶ L) (j : D.index) (ψ : Γ(Y, D.chart j) ⟶ L) : Prop :=
  (∀ a, ψ (baseHom t (D.chart j) a) = g (φ a)) ∧
    ∀ l, ψ (D.ratio j l) * g (M j j) = g (M j l)

variable {φ M}

/-- Compatible maps on the functions of a chart compose with maps of rings. -/
theorem IsRatioHom.comp {L L' : CommRingCat.{u}} {g : R ⟶ L} {j : D.index}
    {ψ : Γ(Y, D.chart j) ⟶ L} (hψ : IsRatioHom D φ M g j ψ) (h : L ⟶ L') :
    IsRatioHom D φ M (g ≫ h) j (ψ ≫ h) :=
  ⟨fun a => congrArg h (hψ.1 a), fun l => by
    simpa [map_mul] using congrArg h (hψ.2 l)⟩

/-- Compatible maps on the functions of a chart are unique. -/
theorem IsRatioHom.unique {L : CommRingCat.{u}} {g : R ⟶ L} {j : D.index}
    {ψ ψ' : Γ(Y, D.chart j) ⟶ L} (hu : IsUnit (g (M j j))) (hψ : IsRatioHom D φ M g j ψ)
    (hψ' : IsRatioHom D φ M g j ψ') : ψ = ψ' := by
  apply CommRingCat.hom_ext
  refine RingHom.ext fun f => ?_
  obtain ⟨p, rfl⟩ := surjective_eval₂Hom_ratio D j f
  refine RingHom.congr_fun (f := ψ.hom.comp (eval₂Hom _ _)) (g := ψ'.hom.comp (eval₂Hom _ _))
    (ringHom_ext (fun a => ?_) fun l => ?_) p
  · simp [hψ.1 a, hψ'.1 a]
  · simpa using hu.mul_right_cancel ((hψ.2 l).trans (hψ'.2 l).symm)

variable (h : IsRatioData D φ M)
include h

/-- Where the diagonal entry is invertible the compatible map exists. -/
theorem exists_isRatioHom {L : CommRingCat.{u}} (g : R ⟶ L) (j : D.index)
    (hu : IsUnit (g (M j j))) : ∃ ψ, IsRatioHom D φ M g j ψ := by
  obtain ⟨u, hu'⟩ := hu
  let G := eval₂Hom (g.hom.comp φ) fun l => g (M j l) * (u⁻¹ : Lˣ)
  have hker : RingHom.ker (eval₂Hom (baseHom t (D.chart j)) (D.ratio j)) ≤ RingHom.ker G := by
    intro p hp
    obtain ⟨e, he⟩ := h.relation j p hp
    have h1 := congrArg g.hom he
    rw [map_mul, map_pow, map_zero, map_homogenisedEval] at h1
    have h2 : homogenisedEval (g.hom.comp φ) (fun l => g (M j l)) j p = 0 :=
      ((hu' ▸ u.isUnit : IsUnit (g (M j j))).pow e).mul_right_eq_zero.1 h1
    rw [RingHom.mem_ker]
    show eval₂ _ _ p = 0
    rw [← homogenisedEval_eq_eval₂ _ _ j (by rw [← hu', Units.mul_inv]),
      homogenisedEval_mul _ (fun l => g (M j l)), h2, mul_zero]
  refine ⟨CommRingCat.ofHom (RingHom.liftOfSurjective _ (surjective_eval₂Hom_ratio D j) ⟨G, hker⟩),
    fun a => ?_, fun l => ?_⟩
  · have := RingHom.liftOfRightInverse_comp_apply (eval₂Hom (baseHom t (D.chart j)) (D.ratio j))
      _ (Function.rightInverse_surjInv (surjective_eval₂Hom_ratio D j)) ⟨G, hker⟩ (C a)
    simpa [G] using this
  · have := RingHom.liftOfRightInverse_comp_apply (eval₂Hom (baseHom t (D.chart j)) (D.ratio j))
      _ (Function.rightInverse_surjInv (surjective_eval₂Hom_ratio D j)) ⟨G, hker⟩ (X l)
    simp only [eval₂Hom_X', G] at this
    simp only [CommRingCat.hom_ofHom]
    exact (congrArg (· * g (M j j)) this).trans
      (by rw [← hu', mul_assoc, Units.inv_mul, mul_one])

/-- The maps into two charts agree where both diagonal entries are invertible. -/
theorem SpecMap_fromSpec_eq {L : CommRingCat.{u}} (g : R ⟶ L) {j k : D.index}
    (hj : IsUnit (g (M j j))) (hk : IsUnit (g (M k k))) {ψ : Γ(Y, D.chart j) ⟶ L}
    {ψ' : Γ(Y, D.chart k) ⟶ L} (hψ : IsRatioHom D φ M g j ψ) (hψ' : IsRatioHom D φ M g k ψ') :
    Spec.map ψ ≫ (D.isAffineOpen_chart j).fromSpec =
      Spec.map ψ' ≫ (D.isAffineOpen_chart k).fromSpec := by
  have hjk : IsUnit (g (M j k) * g (M k j)) := by
    rw [← map_mul, h.minor j k k j, map_mul]
    exact hj.mul hk
  have hjk' : IsUnit (ψ (D.ratio j k)) :=
    isUnit_of_mul_isUnit_left (hψ.2 k ▸ isUnit_of_mul_isUnit_left hjk)
  have hkj' : IsUnit (ψ' (D.ratio k j)) :=
    isUnit_of_mul_isUnit_left (hψ'.2 j ▸ isUnit_of_mul_isUnit_right hjk)
  let V := D.chart j ⊓ D.chart k
  have hV : IsAffineOpen V := by
    show IsAffineOpen (D.chart j ⊓ D.chart k)
    rw [← D.basicOpen_ratio j k]
    exact (D.isAffineOpen_chart j).basicOpen (D.ratio j k)
  let rj : Γ(Y, D.chart j) ⟶ Γ(Y, V) := Y.presheaf.map (homOfLE inf_le_left).op
  let rk : Γ(Y, D.chart k) ⟶ Γ(Y, V) := Y.presheaf.map (homOfLE inf_le_right).op
  let := rj.hom.toAlgebra
  have : IsLocalization.Away (D.ratio j k) Γ(Y, V) :=
    (D.isAffineOpen_chart j).isLocalization_of_eq_basicOpen _ _ (D.basicOpen_ratio j k).symm
  let θ : Γ(Y, V) ⟶ L := CommRingCat.ofHom (IsLocalization.Away.lift (D.ratio j k) hjk')
  have h1 : rj ≫ θ = ψ := by
    apply CommRingCat.hom_ext
    exact IsLocalization.Away.lift_comp (D.ratio j k) hjk'
  -- the restriction of `θ` to the other chart is compatible with the square
  have key : ∀ l, θ (rk (D.ratio k l)) * ψ (D.ratio j k) = ψ (D.ratio j l) := fun l => by
    rw [← h1]
    show θ (rk (D.ratio k l)) * θ (rj (D.ratio j k)) = θ (rj (D.ratio j l))
    rw [← map_mul, mul_comm]
    exact congrArg θ (D.ratio_mul j k l)
  have h2 : rk ≫ θ = ψ' := by
    refine IsRatioHom.unique D hk ⟨fun a => ?_, fun l => ?_⟩ hψ'
    · rw [← hψ.1 a, ← h1]
      show θ (rk (baseHom t _ a)) = θ (rj (baseHom t _ a))
      refine congrArg θ ?_
      simp only [rk, rj, baseHom, ← ConcreteCategory.comp_apply, Category.assoc,
        Scheme.Hom.appLE_map]
    · refine (hjk'.mul hj).mul_right_cancel ?_
      show θ (rk (D.ratio k l)) * g (M k k) * (ψ (D.ratio j k) * g (M j j)) = _
      calc _ = ψ (D.ratio j l) * g (M j j) * g (M k k) := by rw [← key l]; ring
        _ = g (M k l) * g (M j k) := by
          rw [hψ.2 l, ← map_mul, ← map_mul, mul_comm (M k l), h.minor j l k k,
            mul_comm (M j k)]
        _ = _ := by rw [hψ.2 k]
  rw [← h1, ← h2, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    (D.isAffineOpen_chart j).map_fromSpec hV, (D.isAffineOpen_chart k).map_fromSpec hV]

/-- The map given by the square. -/
theorem exists_hom_of_ratioData :
    ∃ i : Spec R ⟶ Y, ∀ (L : CommRingCat.{u}) (g : R ⟶ L) (j : D.index), IsUnit (g (M j j)) →
      ∀ ψ, IsRatioHom D φ M g j ψ →
        Spec.map g ≫ i = Spec.map ψ ≫ (D.isAffineOpen_chart j).fromSpec := by
  classical
  let _ : Fintype D.index := Fintype.ofFinite D.index
  have hs : Ideal.span (Set.range fun j => M j j) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← h.trace_eq_one]
    exact sum_mem fun j _ => Ideal.subset_span ⟨j, rfl⟩
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop _ hs).openCover
  let gl : (j : D.index) → (R ⟶ CommRingCat.of (Localization.Away (M j j))) := fun j =>
    CommRingCat.ofHom (algebraMap R (Localization.Away (M j j)))
  have hgl : ∀ j, IsUnit (gl j (M j j)) := fun j => IsLocalization.Away.algebraMap_isUnit _
  choose Ψ hΨ using fun j => exists_isRatioHom D h (gl j) j (hgl j)
  let F : ∀ j : D.index, 𝒰.X j ⟶ Y := fun j => Spec.map (Ψ j) ≫ (D.isAffineOpen_chart j).fromSpec
  have hF : ∀ j k : D.index,
      pullback.fst (𝒰.f j) (𝒰.f k) ≫ F j = pullback.snd _ _ ≫ F k := by
    intro j k
    let Lj := Localization.Away (M j j)
    let Lk := Localization.Away (M k k)
    refine (cancel_epi (pullbackSpecIso R Lj Lk).inv).1 ?_
    let L : CommRingCat.{u} := CommRingCat.of (TensorProduct R Lj Lk)
    let fj : CommRingCat.of Lj ⟶ L :=
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
    let fk : CommRingCat.of Lk ⟶ L :=
      CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
    have hfst : (pullbackSpecIso R Lj Lk).inv ≫ pullback.fst (𝒰.f j) (𝒰.f k) = Spec.map fj :=
      pullbackSpecIso_inv_fst R Lj Lk
    have hsnd : (pullbackSpecIso R Lj Lk).inv ≫ pullback.snd (𝒰.f j) (𝒰.f k) = Spec.map fk :=
      pullbackSpecIso_inv_snd R Lj Lk
    refine (Category.assoc _ _ _).symm.trans ((eq_whisker hfst _).trans (Eq.trans ?_
      ((eq_whisker hsnd _).symm.trans (Category.assoc _ _ _))))
    show Spec.map fj ≫ Spec.map (Ψ j) ≫ _ = Spec.map fk ≫ Spec.map (Ψ k) ≫ _
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    have hg : gl k ≫ fk = gl j ≫ fj := by
      apply CommRingCat.hom_ext
      exact (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := R) (A := Lj) (B := Lk)).symm
    refine SpecMap_fromSpec_eq D h (gl j ≫ fj) ((hgl j).map fj.hom) ?_ ((hΨ j).comp D fj)
      (hg ▸ (hΨ k).comp D fk)
    rw [← hg]
    exact (hgl k).map fk.hom
  refine ⟨𝒰.glueMorphisms F hF, fun L g j hu ψ hψ => ?_⟩
  let k : CommRingCat.of (Localization.Away (M j j)) ⟶ L :=
    CommRingCat.ofHom (IsLocalization.Away.lift (M j j) hu)
  have hk : gl j ≫ k = g := by
    apply CommRingCat.hom_ext
    exact IsLocalization.Away.lift_comp (M j j) hu
  have hψ' : ψ = Ψ j ≫ k := IsRatioHom.unique D hu hψ (hk ▸ (hΨ j).comp D k)
  rw [hψ', ← hk, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  exact congrArg (Spec.map k ≫ ·) (𝒰.ι_glueMorphisms F hF j)

end AlgebraicGeometry
