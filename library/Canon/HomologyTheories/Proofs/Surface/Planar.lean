/-
The plane with finitely many punctures is glued from planes.
-/
import Canon.HomologyTheories.Proofs.Surface.Basic
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Planar surfaces are glued from planes

Finitely many points of the plane are moved to the real axis.  With `d` the absolute value of the
product of the differences `x - p` over the moved points `p`, the function
`im z / max |im z| (d (re z))` is a collar-gluing of their complement: its pieces are the regions
below and above the graph of `±d`, both planes, and its level set is the real axis without the
points.

## Main results

* `HomologyTheories.hasDiskGluing_compl_finite`: the plane without finitely many points has a
  disk gluing.
* `HomologyTheories.hasDiskGluing_circle_prod_real`: the open cylinder has a disk gluing.
-/

open Set Topology FactorizationHomology

namespace HomologyTheories

/-- The real line without finitely many points is a finite disjoint union of lines. -/
theorem exists_homeomorph_fin_prod_compl_finite {S : Set ℝ} (hS : S.Finite) :
    ∃ m : ℕ, Nonempty (↥Sᶜ ≃ₜ Fin m × ℝ) := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with | _ k ih =>
  obtain rfl | ⟨a, ha⟩ := S.eq_empty_or_nonempty
  · exact ⟨1, ⟨((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ ℝ)).trans
      (Homeomorph.uniqueProd (Fin 1) ℝ).symm⟩⟩
  have hray : ∀ j : ℝ → ℝ, IsEmbedding j → a ∉ range j →
      ∃ m : ℕ, Nonempty (↥(range j \ S) ≃ₜ Fin m × ℝ) := fun j hj haj => by
    have hlt : (j ⁻¹' S).ncard < k := hn ▸
      calc (j ⁻¹' S).ncard
          = (j '' (j ⁻¹' S)).ncard := (ncard_image_of_injective _ hj.injective).symm
        _ ≤ (S \ {a}).ncard := ncard_le_ncard (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := hx
            exact ⟨hy, fun h => haj ⟨y, h⟩⟩) hS.sdiff
        _ < S.ncard := ncard_sdiff_singleton_lt_of_mem ha hS
    obtain ⟨m, ⟨e⟩⟩ := ih _ hlt (hS.preimage hj.injective.injOn) rfl
    exact ⟨m, ⟨(Homeomorph.setCongr (by ext; aesop)).trans
      ((hj.homeomorphImage (j ⁻¹' S)ᶜ).symm.trans e)⟩⟩
  have hI : range (fun t => a + Real.exp t) = Ioi a := by
    rw [← image_univ, ← image_image (a + ·) Real.exp, image_univ, Real.range_exp,
      image_const_add_Ioi, add_zero]
  have hI' : range (fun t => a - Real.exp t) = Iio a := by
    rw [← image_univ, ← image_image (a - ·) Real.exp, image_univ, Real.range_exp,
      image_const_sub_Ioi, sub_zero]
  obtain ⟨m₁, ⟨e₁⟩⟩ := hray (fun t => a + Real.exp t)
    ((Homeomorph.addLeft a).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding) (by simp [hI])
  obtain ⟨m₂, ⟨e₂⟩⟩ := hray (fun t => a - Real.exp t)
    ((Homeomorph.subLeft a).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding) (by simp [hI'])
  rw [hI] at e₁
  rw [hI'] at e₂
  refine exists_homeomorph_fin_prod_of_disjoint_cover
    (fun b : Bool => (Subtype.val ⁻¹' cond b (Ioi a) (Iio a) : Set ↥Sᶜ))
    (fun b => by
      cases b <;> exact IsOpen.preimage continuous_subtype_val (by simp [isOpen_Ioi, isOpen_Iio]))
    (fun i j hij => by
      cases i <;> cases j <;> simp_all [Function.onFun, Set.disjoint_left, le_of_lt])
    (eq_univ_of_forall fun x => by
      rcases lt_or_gt_of_ne (fun h : x.1 = a => x.2 (h ▸ ha)) with h | h
      exacts [mem_iUnion.2 ⟨false, h⟩, mem_iUnion.2 ⟨true, h⟩])
    fun b => ?_
  have σ : ∀ T : Set ℝ, ↥(Subtype.val ⁻¹' T : Set ↥Sᶜ) ≃ₜ ↥(T \ S) := fun T =>
    ⟨⟨fun x => ⟨x.1.1, x.2, x.1.2⟩, fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩, fun _ => rfl,
      fun _ => rfl⟩, by fun_prop, by fun_prop⟩
  cases b
  exacts [⟨m₂, ⟨(σ _).trans e₂⟩⟩, ⟨m₁, ⟨(σ _).trans e₁⟩⟩]

/-- The strict lower graph of a continuous function on the line is a plane. -/
theorem nonempty_homeomorph_lowerGraph {d : ℝ → ℝ} (hd : Continuous d) :
    Nonempty ({z : ℂ | z.im < d z.re} ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨Homeomorph.trans
    { toFun := fun z => (⟨z.1.re, Real.log (d z.1.re - z.1.im)⟩ : ℂ)
      invFun := fun w => ⟨⟨w.re, d w.re - Real.exp w.im⟩, sub_lt_self _ (Real.exp_pos _)⟩
      left_inv := fun z => Subtype.ext (Complex.ext rfl (by
        simp [Real.exp_log (sub_pos.2 z.2)]))
      right_inv := fun w => Complex.ext rfl (by simp)
      continuous_toFun := by
        refine Complex.equivRealProdCLM.symm.continuous.comp
          (Continuous.prodMk (by fun_prop) ?_)
        exact Continuous.log (by fun_prop) fun z => (sub_pos.2 z.2).ne'
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (Continuous.prodMk (by fun_prop) (by fun_prop)) }
    Complex.orthonormalBasisOneI.repr.toHomeomorph⟩

/-- The plane without finitely many points of the real axis has a gluing with disk pieces. -/
theorem hasDiskGluing_compl_image_ofReal {S : Set ℝ} (hS : S.Finite) :
    HasDiskGluing ↥(((↑) : ℝ → ℂ) '' S)ᶜ := by
  let P : Set ℂ := ((↑) : ℝ → ℂ) '' S
  let d : ℝ → ℝ := fun x => |∏ p ∈ hS.toFinset, (x - p)|
  have hdc : Continuous d := by fun_prop
  have hd : ∀ x, d x = 0 ↔ x ∈ S := fun x => by
    simp [d, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hd0 : ∀ x, 0 ≤ d x := fun x => abs_nonneg _
  have hmem : ∀ z : ℂ, z ∈ Pᶜ ↔ (z.im = 0 → d z.re ≠ 0) := fun z => by
    constructor
    · exact fun hz h h' => hz ⟨z.re, (hd _).1 h', Complex.ext rfl (by simp [h])⟩
    · rintro h ⟨x, hx, rfl⟩
      exact h (by simp) ((hd x).2 hx)
  let den : ℂ → ℝ := fun z => max |z.im| (d z.re)
  have hden : ∀ z ∈ Pᶜ, 0 < den z := fun z hz => by
    by_cases h : z.im = 0
    · exact lt_max_of_lt_right ((hd0 _).lt_of_ne' ((hmem z).1 hz h))
    · exact lt_max_of_lt_left (abs_pos.2 h)
  let f : C(↥Pᶜ, ℝ) := ⟨fun z => z.1.im / den z.1,
    Continuous.div (by fun_prop) (by fun_prop) fun z => (hden _ z.2).ne'⟩
  have hIcc : ∀ z, f z ∈ Icc (-1 : ℝ) 1 := fun z => by
    rw [mem_Icc, ← abs_le]
    simp only [f, ContinuousMap.coe_mk, abs_div, abs_of_pos (hden _ z.2)]
    exact (div_le_one (hden _ z.2)).2 (le_max_left _ _)
  have hlt : ∀ z, f z < 1 ↔ z.1.im < d z.1.re := fun z => by
    simp only [f, den, ContinuousMap.coe_mk, div_lt_one (hden _ z.2), lt_max_iff]
    constructor
    · rintro (h | h)
      · rcases le_or_gt 0 z.1.im with h' | h'
        · rw [abs_of_nonneg h'] at h
          exact absurd h (lt_irrefl _)
        · exact h'.trans_le (hd0 _)
      · exact h
    · exact Or.inr
  have hgt : ∀ z, -1 < f z ↔ -z.1.im < d z.1.re := fun z => by
    simp only [f, den, ContinuousMap.coe_mk, lt_div_iff₀ (hden _ z.2), neg_one_mul, neg_lt,
      lt_max_iff]
    constructor
    · rintro (h | h)
      · rcases le_or_gt z.1.im 0 with h' | h'
        · rw [abs_of_nonpos h'] at h
          exact absurd h (lt_irrefl _)
        · exact (neg_neg_of_pos h').trans_le (hd0 _)
      · exact h
    · exact Or.inr
  have hIoo : ∀ z, f z ∈ Ioo (-1 : ℝ) 1 → 0 < d z.1.re ∧ |z.1.im| < d z.1.re ∧
      f z = z.1.im / d z.1.re := fun z hz => by
    have h1 := (hlt z).1 hz.2
    have h2 := (hgt z).1 hz.1
    have h3 : |z.1.im| < d z.1.re := abs_lt.2 ⟨by linarith, h1⟩
    exact ⟨(abs_nonneg _).trans_lt h3, h3, by
      simp only [f, den, ContinuousMap.coe_mk, max_eq_right h3.le]⟩
  have h0 : ∀ z, f z = 0 ↔ z.1.im = 0 := fun z => by
    simp [f, (hden _ z.2).ne']
  let σ : f ⁻¹' {(0 : ℝ)} ≃ₜ ↥Sᶜ :=
    { toFun := fun z => ⟨z.1.1.re, fun h => (hmem _).1 z.1.2 ((h0 _).1 z.2) ((hd _).2 h)⟩
      invFun := fun x =>
        ⟨⟨(x : ℝ), (hmem _).2 fun _ h => x.2 ((hd _).1 (by simpa using h))⟩,
          (h0 _).2 (by simp)⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Complex.ext rfl (by simp [(h0 _).1 z.2])))
      right_inv := fun x => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hinv : ∀ (t : Ioo (-1 : ℝ) 1) (x : ↥Sᶜ), (⟨(x : ℝ), t * d x⟩ : ℂ) ∈ Pᶜ :=
    fun t x => (hmem _).2 fun _ h => x.2 ((hd _).1 h)
  have hval : ∀ (t : Ioo (-1 : ℝ) 1) (x : ↥Sᶜ), f ⟨_, hinv t x⟩ = t := fun t x => by
    have h : 0 < d x := (hd0 x).lt_of_ne' fun h => x.2 ((hd _).1 h)
    have hm : max |(t : ℝ) * d x| (d x) = d x := max_eq_right (by
      rw [abs_mul, abs_of_pos h]
      exact mul_le_of_le_one_left h.le (abs_lt.2 t.2).le)
    change (t : ℝ) * d x / max |(t : ℝ) * d x| (d x) = t
    rw [hm, mul_div_assoc, div_self h.ne', mul_one]
  let T : f ⁻¹' Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 × ↥Sᶜ :=
    { toFun := fun z => (⟨f z.1, z.2⟩,
        ⟨z.1.1.re, fun h => (hIoo z.1 z.2).1.ne' ((hd _).2 h)⟩)
      invFun := fun p => ⟨⟨⟨p.2, p.1 * d p.2⟩, hinv p.1 p.2⟩, by
        rw [mem_preimage, hval]
        exact p.1.2⟩
      left_inv := fun z => by
        obtain ⟨h1, -, h3⟩ := hIoo z.1 z.2
        exact Subtype.ext (Subtype.ext (Complex.ext rfl (by simp [h3, div_mul_cancel₀ _ h1.ne'])))
      right_inv := fun p => Prod.ext (Subtype.ext (hval p.1 p.2)) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (Continuous.prodMk (by fun_prop) (by fun_prop)) }
  obtain ⟨m, ⟨L⟩⟩ := exists_homeomorph_fin_prod_compl_finite hS
  obtain ⟨A⟩ := nonempty_homeomorph_euclidean_one (Homeomorph.refl ℝ)
  have hL : IsCollarGluing.IsManifold 1 (f ⁻¹' {(0 : ℝ)}) :=
    (isFinitaryManifold_of_homeomorph_fin_prod
      ((σ.trans L).trans ((Homeomorph.refl _).prodCongr A))).isManifold
  have hP : IsOpen Pᶜ := (hS.image _).isClosed.isOpen_compl
  have hX : IsCollarGluing.IsManifold 2 ↥Pᶜ :=
    ((IsCollarGluing.isManifold_euclidean 2).of_homeomorph
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm).of_isOpen hP
  refine ⟨f, isCollarGluing_of_homeomorph f hX hIcc hL.2.2
    (T.trans ((Homeomorph.refl _).prodCongr σ.symm)) (fun _ => rfl), ⟨1, ?_⟩, ⟨1, ?_⟩,
    ⟨m, ⟨σ.trans L⟩⟩⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_lowerGraph hdc
    refine ⟨Homeomorph.trans ?_ (e.trans (Homeomorph.uniqueProd (Fin 1) _).symm)⟩
    exact
      { toFun := fun z => ⟨z.1.1, (hlt _).1 z.2.2⟩
        invFun := fun w =>
          have hw : w.1 ∈ Pᶜ := (hmem _).2 fun h h' => by
            have hlt' : w.1.im < d w.1.re := w.2
            simp [h, h'] at hlt'
          ⟨⟨w.1, hw⟩, (hIcc _).1, (hlt _).2 w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · obtain ⟨e⟩ := nonempty_homeomorph_lowerGraph hdc
    refine ⟨Homeomorph.trans ?_ (e.trans (Homeomorph.uniqueProd (Fin 1) _).symm)⟩
    exact
      { toFun := fun z => ⟨starRingEnd ℂ z.1.1, by simpa using (hgt _).1 z.2.1⟩
        invFun := fun w =>
          have hw : starRingEnd ℂ w.1 ∈ Pᶜ := (hmem _).2 fun h h' => by
            have hlt' : w.1.im < d w.1.re := w.2
            simp only [Complex.conj_re, Complex.conj_im, neg_eq_zero] at h h'
            simp [h, h'] at hlt'
          ⟨⟨starRingEnd ℂ w.1, hw⟩, (hgt _).2 (show - -w.1.im < d w.1.re by
            rw [neg_neg]; exact w.2), (hIcc _).2⟩
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp }

/-- The plane without finitely many points has a gluing with disk pieces. -/
theorem hasDiskGluing_compl_finite {P : Set ℂ} (hP : P.Finite) : HasDiskGluing ↥Pᶜ := by
  have := hP.to_subtype
  obtain ⟨a, ha⟩ : ∃ a : Fin (Nat.card P) → ℂ, Function.Injective a ∧ range a = P :=
    ⟨Subtype.val ∘ (Finite.equivFin P).symm,
      Subtype.val_injective.comp (Equiv.injective _), by
        rw [range_comp, Equiv.range_eq_univ, image_univ, Subtype.range_coe_subtype]; rfl⟩
  obtain ⟨h, -, hh⟩ := SurfaceHomogeneous.exists_homeo_comp_eq ha.1
    (b := fun i => ((i : ℝ) : ℂ)) (fun i j h => Fin.ext (by simpa using h))
  have key : h '' P = ((↑) : ℝ → ℂ) '' range (fun i : Fin (Nat.card P) => (i : ℝ)) := by
    conv_lhs => rw [← ha.2]
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext hh)
  refine HasDiskGluing.congr (Homeomorph.trans (Homeomorph.setCongr ?_) (h.image Pᶜ).symm)
    (hasDiskGluing_compl_image_ofReal (finite_range fun i : Fin (Nat.card P) => (i : ℝ)))
  rw [← key, h.image_compl]

/-- The open cylinder has a gluing with disk pieces. -/
theorem hasDiskGluing_circle_prod_real : HasDiskGluing (Circle × ℝ) :=
  HasDiskGluing.congr
    ((homeomorphUnitSphereProd ℂ).trans
      ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph.symm))
    (hasDiskGluing_compl_finite (finite_singleton (0 : ℂ)))

end HomologyTheories
