/-
Semistable bundles of rank two glued by two root elements.
-/
import Canon.Lemmas.AlgebraicSet.FunctionField
import Canon.Lemmas.MainEquivalence.Reduced.WeightMatrix
import Canon.Lemmas.MainEquivalence.Regular.GluedPoints
import Canon.Lemmas.FurtherProofs.BasicBundle.DiscPlace
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.FurtherProofs.SemistableCriterion.LineDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Sections
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Bundles of rank two glued by two root elements

Let a bundle of rank two on a curve be glued from trivial bundles on two charts, of which the second
adds one point to the first, by a lower and an upper triangular unipotent matrix.  If the lower one
is not a trivial cocycle and the upper one has at most a simple pole, then no line subbundle has
positive degree.

## Main results

* `ComplementaryLemmas.SemistableLine.exists_place_forall_coord_mem_iff`: the place of the second chart.
* `ComplementaryLemmas.SemistableLine.exists_fibre_equiv`: coordinates on a glued bundle.
* `ComplementaryLemmas.SemistableLine.chi_restrict_le`: lines have no positive degree.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix

universe u

namespace ComplementaryLemmas.SemistableLine

/-- **The place of the second chart** of a curve, if this chart adds one point to the first. -/
theorem exists_place_forall_coord_mem_iff {C : TwoChartCurve ℂ} (E : C.Disc) {F : Type} [Field F]
    [Algebra ℂ F] {ψ : ℂ ⊗[ℂ] C.A →ₐ[ℂ] F} (hψ : TwoChartCurve.IsFunctionField ψ) :
    ∃ x : Place ℂ F, (∀ y : Place ℂ F, ψ (C.coord ℂ) ∈ y.ring ↔ y ≠ x) ∧
      ∀ p, E.exp p ∈ LaurentSeries.degreeGE (-1) → ψ (1 ⊗ₜ p) ∈ ordGE x (-1) := by
  have := isDedekindDomain_self_tensor ℂ C.A₀
  have := isDedekindDomain_self_tensor ℂ C.A₁
  let η : C.A →ₐ[ℂ] F := ψ.comp (Algebra.TensorProduct.lid ℂ C.A).symm
  let _ : Algebra C.A F := η.toRingHom.toAlgebra
  have : IsScalarTower ℂ C.A F := .of_algebraMap_eq fun r ↦ (η.commutes r).symm
  have hη : Function.Injective (algebraMap C.A F) :=
    hψ.injective.comp (Algebra.TensorProduct.lid ℂ C.A).symm.injective
  have : FaithfulSMul C.A F := (faithfulSMul_iff_algebraMap_injective _ F).2 hη
  have : IsFractionRing C.A F := .of_field _ F fun z ↦ by
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
    refine ⟨Algebra.TensorProduct.lid ℂ C.A a, Algebra.TensorProduct.lid ℂ C.A b, ?_⟩
    exact congrArg₂ (fun a b ↦ ψ a / ψ b) ((Algebra.TensorProduct.lid ℂ C.A).symm_apply_apply a).symm
      ((Algebra.TensorProduct.lid ℂ C.A).symm_apply_apply b).symm
  let Φ : FractionRing C.A ≃ₐ[ℂ] F := (FractionRing.algEquiv C.A F).restrictScalars ℂ
  have hΦ (a : C.A) : Φ (algebraMap _ _ a) = ψ (1 ⊗ₜ a) :=
    (FractionRing.algEquiv C.A F).commutes a
  have := hψ.isCurveField
  obtain ⟨_, x, π, ε, hπ, hε, hεa, hreg⟩ := E.exists_place
  let x' : Place ℂ F := Place.comap Φ.symm x.place
  have hcoord : Φ (algebraMap _ _ (C.i₀ C.t)) = ψ (C.coord ℂ) := by
    rw [hΦ, ← C.res₀_tmul_t]
    rfl
  have hne (y : Place ℂ F) (hy : y ≠ x') : ψ (C.coord ℂ) ∈ y.ring := by
    have h := (hreg _).2 ⟨C.t, rfl⟩ (Place.comap Φ y) fun h ↦ hy ?_
    · rwa [← hcoord]
    · refine Place.ext_ring (SetLike.ext fun f ↦ ?_)
      rw [Place.mem_comap_ring_iff, ← show Place.comap Φ y = x.place from h,
        Place.mem_comap_ring_iff, Φ.apply_symm_apply]
  refine ⟨x', fun y ↦ ⟨?_, hne y⟩, fun p hp ↦ or_iff_not_imp_left.2 fun hp0 ↦ ?_⟩
  · rintro hy rfl
    obtain ⟨z, hz⟩ := exists_notMem_ring (k := ℂ) hψ.transcendental
    rcases eq_or_ne z x' with rfl | hzx
    · exact hz hy
    · exact hz (hne z hzx)
  · obtain ⟨f, hf0, hf1⟩ := exists_ord_eq_one x'
    by_contra hlt
    have hfp : f * ψ (1 ⊗ₜ p) ∉ x'.ring := fun h ↦ by
      have h1 := (mem_ring_iff x' (mul_ne_zero hf0 hp0)).1 h
      rw [ord_mul x' hf0 hp0] at h1
      omega
    -- a function that vanishes at the place is a multiple of the uniformiser
    have hdiv (f : F) (hf : f⁻¹ ∉ x'.ring) : ∃ u ∈ x.place.ring, Φ.symm f = π * u := by
      have h1 := ord_neg_of_notMem x.place (f := Φ.symm f⁻¹) hf
      have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
      have hf0 : Φ.symm f ≠ 0 := fun h ↦ by
        rw [map_inv₀, h, inv_zero, ord_zero] at h1
        exact h1.false
      refine ⟨π⁻¹ * Φ.symm f, mem_ring_of_ord_nonneg _ ?_, (mul_inv_cancel_left₀ hπ0 _).symm⟩
      rw [map_inv₀, ord_inv] at h1
      rw [ord_mul _ (inv_ne_zero hπ0) hf0, ord_inv, hπ]
      omega
    obtain ⟨u, hu, hfu⟩ := hdiv f fun h ↦ by
      have h1 := (mem_ring_iff x' (inv_ne_zero hf0)).1 h
      rw [ord_inv] at h1
      omega
    obtain ⟨w, hw, hfw⟩ := hdiv (f * ψ (1 ⊗ₜ p))⁻¹ (by rwa [inv_inv])
    have h0 : f * ψ (1 ⊗ₜ p) ≠ 0 := fun h ↦ hfp (h ▸ zero_mem _)
    have h1 : π * u * algebraMap _ _ p * (π * w) = 1 := by
      rw [← hfu, ← hfw, ← Φ.symm_apply_apply (algebraMap C.A _ p), hΦ, ← map_mul, ← map_mul,
        mul_inv_cancel₀ h0, map_one]
    have h2 := congrArg ε h1
    simp only [map_mul, map_one, hε.map_self, hεa] at h2
    have hX := LaurentSeries.single_mem_degreeGE (k := ℂ) 1 1
    have h3 := LaurentSeries.mul_mem_degreeGE (LaurentSeries.mul_mem_degreeGE
      (LaurentSeries.mul_mem_degreeGE hX fun n hn ↦ hε.coeff_eq_zero u hu n hn) hp)
      (LaurentSeries.mul_mem_degreeGE hX fun n hn ↦ hε.coeff_eq_zero w hw n hn)
    rw [h2] at h3
    have h4 := h3 0 (by norm_num)
    rw [HahnSeries.coeff_one, if_pos rfl] at h4
    exact one_ne_zero h4

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k}
  {c : Fin 2 → Fin 2 → H} {σ : T.P →ₐ[k] k ⊗[k] C.A} {g : Points k H (k ⊗[k] C.A)}

omit [IsAlgClosed k] in
/-- The values of the rows of a torsor at a point over the ground field are coordinates. -/
theorem exists_rows_equiv_fun {Q : AffineTorsor k H F} {v : Q.A →ₐ[k] F}
    (hv : ∀ a, v (algebraMap F Q.A a) = a) (hc : FDComod.IsComatrix (k := k) c) :
    ∃ e : Q.rows c ≃ₗ[F] Fin 2 → F, ∀ r j, e r j = v ((r : Fin 2 → Q.A) j) := by
  let _ : Algebra Q.A F := v.toRingHom.toAlgebra
  have : IsScalarTower F Q.A F := .of_algebraMap_eq fun a ↦ (hv a).symm
  refine ⟨(TensorProduct.lid F _).symm ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange F Q.A F F (Q.rows c)).symm ≪≫ₗ
      AlgebraTensorModule.congr (.refl F F) (.ofBijective _ (Q.isTorsor.bijective_rowsMap hc)) ≪≫ₗ
        TensorProduct.piScalarRight Q.A F F (Fin 2), fun r j ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, piScalarRight_apply, piScalarRightHom_tmul]
  refine (congrArg (fun v : Fin 2 → Q.A ↦ v j • (1 : F)) (Q.isTorsor.rowsMap_tmul 1 r)).trans ?_
  rw [one_smul, Algebra.smul_def, mul_one]
  rfl

/-- **Coordinates on a glued bundle**: those of the vectors in the lattices are regular at the
places of the first chart, and at the other places after they are moved by the matrix of the
gluing. -/
theorem exists_fibre_equiv (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) (hσ : T.IsGluedFrame σ g) :
    ∃ e : T.Fibre ψ c ≃ₗ[F] Fin 2 → F, ∀ x : Place k F,
      (ψ (C.coord k) ∈ x.ring → ∀ v ∈ T.lattice ψ c x, ∀ j, e v j ∈ x.ring) ∧
      (ψ (C.coord k) ∉ x.ring → ∀ v ∈ T.lattice ψ c x,
        ∀ j, (e v ᵥ* (CellDatum.pointMatrix c g).map ψ) j ∈ x.ring) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  let s : T.RationalPoint ψ :=
    ⟨ψ.comp σ, fun a ↦ congrArg ψ (hσ.apply_algebraMap a)⟩
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := (T.genericHom ψ).existsUnique_algHom s.eval (AlgHom.id k F)
    s.eval_algebraMap
  obtain ⟨e, he⟩ : ∃ e : T.Fibre ψ c ≃ₗ[F] Fin 2 → F, ∀ (r : (T.generic ψ).rows c) j,
      e r j = v ((r : Fin 2 → (T.generic ψ).A) j) :=
    exists_rows_equiv_fun (DFunLike.congr_fun hv') hc
  have hmem {ι : Type u} {w : ι → T.Fibre ψ c} {x : Place k F} {M : Matrix (Fin 2) (Fin 2) F}
      (hw : ∀ i j, (e (w i) ᵥ* M) j ∈ x.ring) (z : T.Fibre ψ c) (hz : z ∈ generatedLattice w x)
      (j : Fin 2) : (e z ᵥ* M) j ∈ x.ring := by
    induction hz using Submodule.span_induction with
    | zero => simp
    | add z z' _ _ hz hz' =>
      rw [map_add, Matrix.add_vecMul]
      exact add_mem hz hz'
    | smul a z _ hz =>
      rw [← algebraMap_smul F a z, map_smul, Matrix.smul_vecMul]
      exact mul_mem (x.algebraMap_mem a) hz
    | mem z hz =>
      obtain ⟨a, ha, i, rfl⟩ := hz
      rw [map_smul, Matrix.smul_vecMul]
      exact mul_mem ha (hw i j)
  refine ⟨e, fun x ↦ ⟨fun hx w hw j ↦ ?_, fun hx w hw ↦ ?_⟩⟩
  · rw [T.lattice_eq₀ hx] at hw
    rw [← Matrix.vecMul_one (e w)]
    refine hmem (fun r j ↦ ?_) w hw j
    rw [Matrix.vecMul_one]
    refine (congrArg (· ∈ x.ring) ((he ((T.genericHom₀ ψ).mapRows r) j).trans
      (DFunLike.congr_fun hv (T.ι₀.toAlgHom ((r : Fin 2 → T.P₀) j))))).mpr ?_
    exact (hσ.isRegularAt (s := s) hψ rfl hx).1 hx _
  · have hx' := (x.ring.mem_or_inv_mem _).resolve_left hx
    rw [T.lattice_eq₁ hψ hc hx'] at hw
    refine hmem (fun r j ↦ ?_) w hw
    have h := (hσ.isRegularAt_act (s := s) hψ rfl hx').2 hx' ((r : Fin 2 → T.P₁) j)
    refine (congrArg (· ∈ x.ring) ?_).mpr h
    have h₁ (i : Fin 2) : e (T.toFibre₁ ψ c r) i = s.eval (T.ι₁.toAlgHom ((r : Fin 2 → T.P₁) i)) :=
      (he ((T.genericHom₁ ψ).mapRows r) i).trans
        (DFunLike.congr_fun hv (T.ι₁.toAlgHom ((r : Fin 2 → T.P₁) i)))
    have h₂ := DFunLike.congr_fun (T.ι₁.act_comp s.eval (pointsMap k H ψ g)) ((r : Fin 2 → T.P₁) j)
    refine Eq.trans ?_ h₂.symm
    change _ = T.P₁.isAlgebraCoaction.act _ (pointsMap k H ψ g).val _
    rw [RightComodule.IsAlgebraCoaction.act_apply,
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 r.2 j, map_sum]
    simp [Matrix.vecMul, dotProduct, CellDatum.pointMatrix, h₁]

/-- **Lines of a bundle of rank two glued by two root elements** have no positive degree. -/
theorem chi_restrict_le (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1) (hσ : T.IsGluedFrame σ g)
    {a b : Fin 2} (hab : a ≠ b) {r q : k ⊗[k] C.A}
    (hg : CellDatum.pointMatrix c g = Matrix.transvection b a r * Matrix.transvection a b q)
    {x : Place k F} (hx : ∀ y : Place k F, ψ (C.coord k) ∈ y.ring ↔ y ≠ x)
    (hq : ψ q ∈ ordGE x (-1)) (hr : ∀ a₀ a₁, C.res₀ k a₀ + C.res₁ k a₁ ≠ r)
    (W : Submodule F (T.Fibre ψ c)) :
    chi (CurveField.restrict (T.lattice ψ c) W) ≤ finrank F W * (1 - genus k F : ℤ) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have hL := T.isLatticeFamily_lattice hψ hc
  obtain ⟨e, he⟩ := exists_fibre_equiv hψ hc hσ
  -- the lattice at the point of the second chart
  have hmul (u : Fin 2 → F) : (u ᵥ* (CellDatum.pointMatrix c g).map ψ) a = u a + u b * ψ r ∧
      (u ᵥ* (CellDatum.pointMatrix c g).map ψ) b = u b + (u a + u b * ψ r) * ψ q := by
    have h (i j : Fin 2) (z : k ⊗[k] C.A) :
        (Matrix.transvection i j z).map ψ = Matrix.transvection i j (ψ z) := by
      rw [Matrix.transvection, Matrix.map_add _ (map_add ψ), Matrix.map_single,
        Matrix.map_one _ (map_zero ψ) (map_one ψ)]
      rfl
    have h' (v : Fin 2 → F) (i j l : Fin 2) (z : F) :
        (v ᵥ* Matrix.transvection i j z) l = v l + if j = l then v i * z else 0 := by
      rw [Matrix.transvection, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply, Matrix.vecMul,
        dotProduct, Finset.sum_eq_single i (by simp +contextual [eq_comm])
          (by simp), Matrix.single_apply]
      simp
    rw [hg, Matrix.map_mul, h, h, ← Matrix.vecMul_vecMul]
    simp [h', hab, hab.symm]
  -- lines spanned by a normalised vector
  have key (v : T.Fibre ψ c) (hv : e v b = 1 ∨ e v b = 0 ∧ e v a = 1) :
      bundleDegree (CurveField.restrict (T.lattice ψ c) (F ∙ v)) ≤ 0 := by
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    obtain ⟨D, hD, hmem⟩ := exists_divisor_restrict hL hv0
    rw [hD]
    have hord (y : Place k F) : ∃ f : F, f ≠ 0 ∧ ord y f = -D y ∧ f • v ∈ T.lattice ψ c y := by
      obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one y
      have h : ord y (π ^ (-D y)) = -D y := by rw [ord_zpow, hπ, mul_one]
      exact ⟨_, zpow_ne_zero _ hπ0, h, (hmem y _).2 (.inr h.ge)⟩
    have hne (y : Place k F) (hy : y ≠ x) : D y ≤ 0 := by
      obtain ⟨f, hf0, hf, hfv⟩ := hord y
      have h1 := (he y).1 ((hx y).2 hy) _ hfv
      have h2 : f ∈ y.ring := by
        rcases hv with hv | ⟨-, hv⟩
        · simpa [hv] using h1 b
        · simpa [hv] using h1 a
      have := (mem_ring_iff y hf0).1 h2
      omega
    have hxx : ψ (C.coord k) ∉ x.ring := fun h => (hx x).1 h rfl
    rcases hv with hv | ⟨hvb, hva⟩
    · have hx1 : D x ≤ 1 := by
        obtain ⟨f, hf0, hf, hfv⟩ := hord x
        have h := (he x).2 hxx _ hfv
        have ha : f * (e v a + ψ r) ∈ x.ring := by
          simpa [(hmul _).1, hv, mul_add] using h a
        have hb : f + f * (e v a + ψ r) * ψ q ∈ x.ring := by
          simpa [(hmul _).2, hv, mul_add] using h b
        have h1 : f ∈ ordGE x (-1) := by
          have h2 := mul_mem_ordGE ((ordGE_zero x).ge ha) hq
          have h3 : f + f * (e v a + ψ r) * ψ q ∈ ordGE x (-1) :=
            ((ordGE_zero x).ge hb).imp_right fun h ↦ by omega
          simpa using sub_mem h3 h2
        have := h1.resolve_left hf0
        omega
      by_contra! hdeg
      have hone (y : Place k F) : degree (Finsupp.single y (1 : ℤ)) = 1 :=
        Finsupp.sum_single_index rfl
      have hx2 : D x = 1 := by
        by_contra h
        refine hdeg.not_ge ((degree_mono (E := 0) fun y ↦ ?_).trans_eq Finsupp.sum_zero_index)
        rcases eq_or_ne y x with rfl | hy
        · exact Int.lt_add_one_iff.1 (lt_of_le_of_ne hx1 h)
        · exact hne y hy
      have hy0 (y : Place k F) (hy : y ≠ x) : D y = 0 := by
        by_contra h
        refine hdeg.not_ge ((degree_mono (E := .single x 1 - .single y 1) fun z ↦ ?_).trans_eq
          (by rw [degree_sub, hone, hone, sub_self]))
        have hy1 := hne y hy
        rcases eq_or_ne z x with rfl | hz
        · simpa [Finsupp.single_apply, hy] using hx1
        rcases eq_or_ne z y with rfl | hz'
        · simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hz]
          omega
        · simpa [Finsupp.single_apply, hz.symm, hz'.symm] using hne z hz
      have hA (y : Place k F) (hy : y ≠ x) : e v a ∈ y.ring := by
        refine (he y).1 ((hx y).2 hy) _ (one_smul F v ▸ (hmem y 1).2 ?_) a
        simp [mem_ordGE, hy0 y hy]
      have hW : e v a + ψ r ∈ x.ring := by
        have h := (he x).2 hxx _ (one_smul F v ▸ (hmem x 1).2 (by simp [mem_ordGE, hx2])) a
        simpa [(hmul _).1, hv] using h
      obtain ⟨a₀, ha₀⟩ := (hψ.mem_range_iff₀ (e v a)).2 fun y hy ↦ hA y ((hx y).1 hy)
      obtain ⟨a₁, ha₁⟩ := (hψ.mem_range_iff₁ (e v a + ψ r)).2 fun y hy ↦ by
        rcases eq_or_ne y x with rfl | hyx
        · exact hW
        · rw [← ha₀]
          exact map_add ψ _ r ▸ (hψ.mem_range_iff _).1 ⟨_, rfl⟩ y ((hx y).2 hyx) hy
      refine hr (-a₀) a₁ (hψ.injective ?_)
      rw [map_add, map_neg, map_neg, show ψ (C.res₁ k a₁) = _ from ha₁,
        show ψ (C.res₀ k a₀) = _ from ha₀, neg_add_cancel_left]
    · have h1 : D x ≤ 0 := by
        obtain ⟨f, hf0, hf, hfv⟩ := hord x
        have h1 := (he x).2 hxx _ hfv a
        rw [(hmul _).1] at h1
        have := (mem_ring_iff x hf0).1 (by simpa [hva, hvb] using h1)
        omega
      refine (degree_mono (E := 0) fun y => ?_).trans_eq Finsupp.sum_zero_index
      rcases eq_or_ne y x with rfl | hy
      · exact h1
      · exact hne y hy
  have hfin : finrank F (T.Fibre ψ c) = 2 := T.finrank_fibre ψ hc
  refine sub_nonpos.1 (?_ : bundleDegree (CurveField.restrict (T.lattice ψ c) W) ≤ 0)
  obtain h | h | h : finrank F W = 0 ∨ finrank F W = 1 ∨ finrank F W = 2 := by
    have := W.finrank_le
    omega
  · rw [Submodule.finrank_eq_zero.1 h, bundleDegree_restrict_bot]
  · obtain ⟨⟨v, hvW⟩, hv0, hv⟩ := finrank_eq_one_iff'.1 h
    have hW : W = F ∙ v := by
      refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_le.2 (by simpa using hvW))
      obtain ⟨r, hr⟩ := hv ⟨w, hw⟩
      exact Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩
    have hscale {r : F} (hr : r ≠ 0) (h : e (r • v) b = 1 ∨ e (r • v) b = 0 ∧ e (r • v) a = 1) :
        bundleDegree (CurveField.restrict (T.lattice ψ c) W) ≤ 0 := by
      rw [hW, ← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hr) v]
      exact key _ h
    by_cases hb : e v b = 0
    · have ha : e v a ≠ 0 := fun ha ↦ hv0 <| Subtype.ext <| e.map_eq_zero_iff.1 <| funext fun j ↦ by
        obtain rfl | rfl : j = a ∨ j = b := by omega
        · exact ha
        · exact hb
      exact hscale (inv_ne_zero ha) (.inr ⟨by simp [hb], by simp [ha]⟩)
    · exact hscale (inv_ne_zero hb) (.inl (by simp [hb]))
  · rw [Submodule.eq_top_of_finrank_eq (h.trans hfin.symm), bundleDegree, chi_restrict_top hL,
      T.chi_lattice hψ hc hdet, finrank_top, hfin, Nat.cast_two, sub_self]

end ComplementaryLemmas.SemistableLine
