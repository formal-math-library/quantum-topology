/-
The index of the operators of a bundle on a closed component of a curve.
-/
import Canon.Lemmas.BareCurves.Linear.ClosedComponents
import Canon.Lemmas.BareCurves.Linear.Index
import Canon.Lemmas.BareCurves.Linear.RotationSign
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex

/-!
# The index on a closed component

Bundles along a curve that are zero off a closed component are bundles on this component.  A complex
line bundle there with a section without zeros is trivial, and the index of its Cauchy-Riemann
operators is the Euler characteristic of the component.  The normal bundle of the component has the
index zero if the normal operator of the curve is bijective.

## Main results

* `BareCurves.exists_isSummand_of_line`: line bundles with a section without zeros are trivial.
* `BareCurves.index_eq_eulerCharacteristic`: **the index of a line bundle**.
* `BareCurves.index_eq_zero_of_isFraming`: **the index of the normal bundle**.
-/

open Manifold Set SkeinCount SingularInstanton
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The index of a linear map with a unique solution of the equation with additional terms and
conditions. -/
theorem index_eq_of_existsUnique {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] (D : U →ₗ[ℝ] T) {m n : ℕ} (ψ : Fin m → T) (q : U →ₗ[ℝ] Fin n → ℝ)
    (h : ∀ f y, ∃! x : U × (Fin m → ℝ), D x.1 + ∑ j, x.2 j • ψ j = f ∧ q x.1 = y) :
    D.index = (n : ℤ) - m := by
  let G : U × (Fin m → ℝ) →ₗ[ℝ] T × (Fin n → ℝ) :=
    (D.coprod (Fintype.linearCombination ℝ ψ)).prod (q ∘ₗ LinearMap.fst ℝ U _)
  have hG (x : U × (Fin m → ℝ)) (y : T × (Fin n → ℝ)) :
      G x = y ↔ D x.1 + ∑ j, x.2 j • ψ j = y.1 ∧ q x.1 = y.2 := by
    rw [Prod.ext_iff]
    simp [G, Fintype.linearCombination_apply]
  have hbij : Function.Bijective G := by
    refine (Function.bijective_iff_existsUnique _).2 fun y => ?_
    simpa only [hG] using h y.1 y.2
  let e := LinearEquiv.ofBijective G hbij
  have h1 : G.index = 0 := e.index_eq_zero
  have : FiniteDimensional ℝ G.ker := by
    rw [LinearMap.ker_eq_bot.2 hbij.1]
    infer_instance
  have : FiniteDimensional ℝ ((T × (Fin n → ℝ)) ⧸ G.range) := by
    rw [LinearMap.range_eq_top.2 hbij.2]
    infer_instance
  rw [(FarTopology.InstantonClosed.Cylinder.index_fst_comp_inl G D fun a => by simp [G]).2.2, h1,
    zero_add]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {C : Set S} {e : S → E}

/-- A line bundle on a closed and open part of the surface with a section without zeros is a
summand of the trivial line bundle. -/
theorem exists_isSummand_of_line (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hC : IsClopen C) (hCb : Disjoint C ((𝓡∂ 2).boundary S)) (he : IsSmoothAlong u e)
    (h0 : ∀ p ∉ C, π p = 0) (h1 : ∀ p ∈ C, e p ≠ 0 ∧ π p (e p) = e p ∧
      ∀ v, ∃ x y : ℝ, π p v = x • e p + y • structureAt J (u p) (e p)) :
    ∃ (a : S → E →L[ℝ] (Fin 1 → ℂ)) (b : S → (Fin 1 → ℂ) →L[ℝ] E),
      IsSummand J i u π a b ∧ ∀ p ∈ C, ∀ z, a p (b p z) = z := by
  obtain ⟨n, a₀, b₀, h2, -, h3, -, -⟩ := exists_isSummand hu hπ
  let c (p : S) : Fin n → ℂ := a₀ p (e p)
  have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ c := h2 e he
  let N (p : S) : ℂ := ∑ k, conj (c p k) * c p k
  have hN (p) (hp : p ∈ C) : N p ≠ 0 := by
    have h4 : N p = ((∑ k, Complex.normSq (c p k) : ℝ) : ℂ) := by
      simp only [N, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rw [h4, Complex.ofReal_ne_zero, Ne, Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      Complex.normSq_nonneg _]
    intro h5
    have h6 : c p = 0 := funext fun k => Complex.normSq_eq_zero.1 (h5 k (Finset.mem_univ k))
    have h7 := (h3 p (e p)).1
    rw [show a₀ p (e p) = 0 from h6, map_zero, (h1 p hp).2.1] at h7
    exact (h1 p hp).1 h7.symm
  let a (p : S) : E →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ =>
    ∑ k, (ContinuousLinearMap.mul ℝ ℂ (conj (c p k) / N p)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).comp (a₀ p))
  let b (p : S) : (Fin 1 → ℂ) →L[ℝ] E := (π p).comp
    ((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)).smulRight
        (e p) +
      (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)).smulRight
        (structureAt J (u p) (e p)))
  have ha (p v k) : a p v k = ∑ k, conj (c p k) / N p * a₀ p v k := by
    simp [a]
  have hb (p z) : b p z = π p ((z 0).re • e p + (z 0).im • structureAt J (u p) (e p)) := rfl
  have haπ (p v) : a p (π p v) = a p v := funext fun k => by rw [ha, ha, (h3 p v).2.1]
  -- the coordinate of a vector
  have haC (p) (hp : p ∈ C) (v) (x y : ℝ) (h : π p v = x • e p + y • structureAt J (u p) (e p)) :
      a p v = fun _ => (x + y * Complex.I : ℂ) := by
    funext k
    have h4 : a₀ p v = (x + y * Complex.I : ℂ) • c p := by
      rw [← (h3 p v).2.1, h, map_add, map_smul, map_smul, (h3 p _).2.2]
      ext k
      simp [c]
      ring
    rw [ha, h4]
    have h5 (k) : conj (c p k) / N p * ((x + y * Complex.I : ℂ) • c p) k =
        (x + y * Complex.I) / N p * (conj (c p k) * c p k) := by
      simp
      ring
    rw [Finset.sum_congr rfl fun k _ => h5 k, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ (hN p hp)
  have hπe (p) (hp : p ∈ C) (z : Fin 1 → ℂ) : b p z =
      (z 0).re • e p + (z 0).im • structureAt J (u p) (e p) := by
    rw [hb, map_add, map_smul, map_smul, hπ.map_structure, (h1 p hp).2.1]
  have hab (p) (hp : p ∈ C) (z) : a p (b p z) = z := by
    rw [haC p hp (b p z) _ _ ((hπ.apply_apply p _).trans (hπe p hp z))]
    funext k
    rw [Complex.re_add_im, Subsingleton.elim k 0]
  have ha0 (p) (hp : p ∉ C) (v) : a p v = 0 := by
    rw [← haπ, h0 p hp, zero_apply, map_zero]
  have hb0 (p) (hp : p ∉ C) (z) : b p z = 0 := by
    rw [hb, h0 p hp, zero_apply]
  refine ⟨a, b, ⟨fun w hw p => ?_, fun z hz => ?_, fun p v => ⟨?_, haπ p v, ?_⟩,
    fun p z => ⟨?_, ?_⟩, fun p hp m hm => ?_⟩, hab⟩
  · by_cases hp : p ∈ C
    · have h4 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) × (Fin n → ℂ)) ∞
          (fun p => (c p, a₀ p (w p))) p := (hc p).prodMk_space (h2 w hw p)
      have h5 : ContDiffAt ℝ ∞ (fun z : (Fin n → ℂ) × (Fin n → ℂ) => fun _ : Fin 1 =>
          ∑ k, conj (z.1 k) / (∑ k, conj (z.1 k) * z.1 k) * z.2 k) (c p, a₀ p (w p)) := by
        have h6 (k) : ContDiffAt ℝ ∞ (fun z : (Fin n → ℂ) × (Fin n → ℂ) => conj (z.1 k))
            (c p, a₀ p (w p)) := Complex.conjCLE.contDiff.contDiffAt.comp _ (by fun_prop)
        refine contDiffAt_pi.2 fun _ => ContDiffAt.sum fun k _ => ?_
        simp only [div_eq_mul_inv]
        exact ((h6 k).mul ((ContDiffAt.sum fun k _ => (h6 k).mul (by fun_prop)).inv (hN p hp))).mul
          (by fun_prop)
      exact (h5.contMDiffAt.comp p h4).congr_of_eventuallyEq
        (.of_forall fun q => funext fun k => ha q _ k)
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hC.1.isOpen_compl.mem_nhds hp] with q hq
      exact ha0 q hq _
  · refine hπ.isSmoothAlong _ (contMDiff_field_add (contMDiff_field_mul ?_ he)
      (contMDiff_field_mul ?_ (isSmoothAlong_structureAt hu he)))
    · exact (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ)
        0)).contMDiff.comp hz
    · exact (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ)
        0)).contMDiff.comp hz
  · by_cases hp : p ∈ C
    · obtain ⟨x, y, h⟩ := (h1 p hp).2.2 v
      rw [haC p hp v x y h, hπe p hp, h]
      simp
    · rw [hb0 p hp, h0 p hp, zero_apply]
  · funext k
    rw [ha, (h3 p v).2.2, Pi.smul_apply, ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    ring
  · exact hπ.apply_apply p _
  · have hJ := structureAt_structureAt hu.isAlmostComplexStructure (u p)
    rw [hb, hb, ← hπ.map_structure]
    refine congrArg (π p) ?_
    simp [hJ, add_comm]
  · have h4 := disjoint_right.1 hCb hp
    exact ⟨fun v k => by rw [ha0 p h4]; simp, fun x => ⟨0, by rw [hb0 p h4, map_zero, map_zero]⟩⟩

variable {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- **The index of a line bundle** on a closed component with a section without zeros is the Euler
characteristic of the component. -/
theorem index_eq_eulerCharacteristic (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    {p₀ : S} (hC : Disjoint (connectedComponent p₀) ((𝓡∂ 2).boundary S)) (he : IsSmoothAlong u e)
    (h0 : ∀ p ∉ connectedComponent p₀, π p = 0) (h1 : ∀ p ∈ connectedComponent p₀,
      e p ≠ 0 ∧ π p (e p) = e p ∧ ∀ v, ∃ x y : ℝ, π p v = x • e p + y • structureAt J (u p) (e p))
    (hA : A ∈ bundlePotentials J u π) : (operatorMap hu hπ hA).index =
      AlgebraicTopology.eulerCharacteristic (connectedComponent p₀) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨a, b, h, hab⟩ := exists_isSummand_of_line hu hπ
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ hC he h0 h1
  have ha0 (p) (hp : p ∉ connectedComponent p₀) (v) : a p v = 0 := by
    rw [← (h.apply_apply p v).2.1, h0 p hp, zero_apply, map_zero]
  have hb0 (p) (hp : p ∉ connectedComponent p₀) (z) : b p z = 0 := by
    rw [← (h.proj_apply p z).1, h0 p hp, zero_apply]
  -- the operator
  have hz : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈ bundlePotentials J u π :=
    fun _ _ => (formSpace hu π).zero_mem
  obtain ⟨B, hB, -, -, hBa⟩ := h.exists_potential hu hπ hz
  let A' (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    -((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 1 → ℂ) E (b p)).comp
      ((B p).comp (a p)))
  have hA' : A' ∈ bundlePotentials J u π := fun w hw => (formSpace hu π).neg_mem
    (h.toBundleForm hu ⟨_, potential_mem ⟨B, hB⟩ (h.contMDiff w hw)⟩).2
  let D := operatorMap hu hπ hA'
  have hdb {w : S → Fin 1 → ℂ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ w) :=
    dbar_mem_antilinearForms hw
  have hD (w : sectionSpace hu π) :
      D w = h.toBundleForm hu ⟨dbar fun q => a q (w.1 q), hdb (h.contMDiff _ w.2.1)⟩ := by
    refine Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => ?_)
    have h2 := congrArg (b p) (hBa w.1 w.2.1 w.2.2.1 p v)
    rw [map_add, (h.apply_apply p _).1] at h2
    change π p (linearisedEquation J u w.1 p v) + -b p (B p (a p (w.1 p)) v) =
      b p (dbar (fun q => a q (w.1 q)) p v)
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, h2]
    change _ = π p (π p (linearisedEquation J u w.1 p v) + 0)
    rw [add_zero, hπ.apply_apply]
  rw [index_operatorMap_eq hu hπ hA hA']
  obtain ⟨n, g, hn, hg0, hg⟩ := exists_componentForms hC
  let c := Complex.basisOneI.equivFun
  let q : sectionSpace hu π →ₗ[ℝ] Fin 2 → ℝ := c.toLinearMap ∘ₗ LinearMap.proj 0 ∘ₗ
    (a p₀).toLinearMap ∘ₗ LinearMap.proj p₀ ∘ₗ (sectionSpace hu π).subtype
  have hq (w : sectionSpace hu π) (y) : q w = y ↔ a p₀ (w.1 p₀) = fun _ => c.symm y :=
    c.eq_symm_apply.symm.trans ((Fin.forall_fin_one
      (p := fun k => a p₀ (w.1 p₀) k = c.symm y)).symm.trans funext_iff.symm)
  rw [index_eq_of_existsUnique D (fun j => h.toBundleForm hu (g j)) q fun f y => ?_, hn]
  · push_cast
    ring
  obtain ⟨⟨w, α⟩, ⟨⟨hw, hw0, hwp⟩, hfw⟩, hu'⟩ := hg (h.toForm hu f).1 (h.toForm hu f).2
    (fun p hp => ContinuousLinearMap.ext fun v => ha0 p hp _) fun _ => c.symm y
  have haw : (fun q => a q (b q (w q))) = w := funext fun p => by
    by_cases hp : p ∈ connectedComponent p₀
    · exact hab p hp _
    · exact (ha0 p hp _).trans (hw0 p hp).symm
  let W := h.toSection hu ⟨w, hw, fun p hp k => by
    rw [show w p = 0 from hw0 p (disjoint_right.1 hC hp)]
    rfl⟩
  have hsum (α : Fin n → ℝ) : ∑ j, α j • h.toBundleForm hu (g j) =
      h.toBundleForm hu (∑ j, α j • g j) := by
    simp only [map_sum, map_smul]
  have hF {w : S → Fin 1 → ℂ} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 1 → ℂ) ∞ w) (α : Fin n → ℝ) :
      ((⟨dbar w, hdb hw⟩ + ∑ j, α j • g j : antilinearForms S 1) : S → _) =
        dbar w + ∑ j, α j • (g j).1 := by
    rw [Submodule.coe_add, Submodule.coe_sum]
    rfl
  have hba (f : formSpace hu π) : h.toBundleForm hu (h.toForm hu f) = f :=
    Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v =>
      (h.apply_apply p _).1.trans (f.2.2 p v).1)
  refine ⟨(W, α), ⟨?_, ?_⟩, ?_⟩
  · beta_reduce
    rw [hD, hsum, ← map_add, ← hba f]
    refine congrArg _ (Subtype.ext ((hF (h.contMDiff _ W.2.1) α).trans (Eq.trans ?_ hfw.symm)))
    exact congrArg (dbar · + _) haw
  · exact (hq W y).2 ((congrFun haw p₀).trans hwp)
  · rintro ⟨W', α'⟩ ⟨h2, h3⟩
    beta_reduce at h2
    rw [hD, hsum, ← map_add] at h2
    have hW' := h.contMDiff _ W'.2.1
    have h4 : (h.toForm hu f).1 = dbar (fun q => a q (W'.1 q)) + ∑ j, α' j • (g j).1 := by
      rw [← hF hW', ← h2]
      refine funext fun p => ContinuousLinearMap.ext fun v => ?_
      by_cases hp : p ∈ connectedComponent p₀
      · exact hab p hp _
      have h5 : dbar (fun q => a q (W'.1 q)) p = 0 := by
        refine dbar_eq_zero_of_eventuallyEq (c := 0) ?_
        filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hp] with q hq
        exact ha0 q hq _
      have h6 : (dbar (fun q => a q (W'.1 q)) + ∑ j, α' j • (g j).1) p = 0 := by
        rw [Pi.add_apply, h5, zero_add, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Pi.smul_apply, hg0 j p hp]
        exact smul_zero (A := EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℂ)) (α' j)
      exact (ha0 p hp _).trans (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 1 → ℂ) => L v)
        ((congrFun (hF hW' α') p).trans h6)).symm
    have h5 := hu' (fun q => a q (W'.1 q), α') ⟨⟨hW', fun p hp => ha0 p hp _, (hq W' y).1 h3⟩, h4⟩
    obtain ⟨h6, rfl⟩ := Prod.mk.inj h5
    refine Prod.ext (Subtype.ext (funext fun p => ?_)) rfl
    exact (W'.2.2.1 p).symm.trans
      ((h.apply_apply p _).1.symm.trans (congrArg (b p) (congrFun h6 p)))

/-- **The index of the normal bundle** on a closed part of the surface is zero when the normal
operator is bijective. -/
theorem index_eq_zero_of_isFraming (hu : IsBorderedCurve J i u) {I : S → E →L[ℝ] E}
    (hI : IsNormalRotation J u I) (hb : Border.IsFraming (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ :
        Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (normalOperator J u I 0) (normalSections u i I) (normalForms J u I) (pointForms S E))
    (hπ : IsSubbundle J i u π) (hC : IsClopen C) (hCb : Disjoint C ((𝓡∂ 2).boundary S))
    (h0 : ∀ p ∉ C, π p = 0) (h1 : ∀ p ∈ C, ∀ v, π p v = -I p (I p v))
    (hA : A ∈ bundlePotentials J u π) : (operatorMap hu hπ hA).index = 0 := by
  have hz : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈ bundlePotentials J u π :=
    fun _ _ => (formSpace hu π).zero_mem
  rw [index_operatorMap_eq hu hπ hA hz]
  have hsol (f) (hf : f ∈ normalForms J u I) :
      ∃! w, w ∈ normalSections u i I ∧ normalOperator J u I 0 w = f := by
    obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ := hb.2.2.2.2 f hf 0
    refine ⟨x.1, ⟨hx, ?_⟩, fun w hw => ?_⟩
    · simpa [Border.extend] using congrArg Prod.fst hx'
    · refine congrArg Prod.fst (hx'' (w, 0) ⟨hw.1, Prod.ext ?_ (Subsingleton.elim _ _)⟩)
      simpa [Border.extend] using hw.2
  have hπ' := (isSubbundle_normal hu hI).1
  have hz' : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈
      bundlePotentials J u fun p => -(I p).comp (I p) := fun _ _ => (formSpace hu _).zero_mem
  have hop (w : S → E) : normalOperator J u I 0 w =
      bundleOperator J u (fun p => -(I p).comp (I p)) 0 w := by
    refine funext fun p => ContinuousLinearMap.ext fun v => ?_
    simp [normalOperator, bundleOperator]
  have hsec (w) (hw : w ∈ bundleSections i u π) : w ∈ normalSections u i I := by
    have h2 (p) (hp : p ∉ C) : w p = 0 := by rw [← hw.2.1 p, h0 p hp, zero_apply]
    refine ⟨hw.1, fun p => ?_, fun p hp => ?_⟩
    · by_cases hp : p ∈ C
      · exact neg_eq_iff_eq_neg.1 ((h1 p hp _).symm.trans (hw.2.1 p))
      · simp [h2 p hp]
    · obtain ⟨m, hm, -⟩ := hw.2.2 p hp
      exact ⟨m, hm, 0, by simp [h2 p (disjoint_right.1 hCb hp)]⟩
  have hD (w : S → E) (p) (hp : p ∈ C) :
      bundleOperator J u π 0 w p = normalOperator J u I 0 w p := by
    rw [hop]
    exact ContinuousLinearMap.ext fun v => congrArg (· + (0 : E)) (h1 p hp _)
  have hbij : Function.Bijective (operatorMap hu hπ hz) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun f => ?_⟩
    · have h2 : normalOperator J u I 0 w.1 = 0 := by
        funext p
        by_cases hp : p ∈ C
        · rw [← hD _ p hp]
          exact congrFun (congrArg Subtype.val hw) p
        · rw [hop, bundleOperator_congr (w' := 0)]
          · exact congrFun (congrArg Subtype.val (map_zero (operatorMap hu hπ' hz'))) p
          · filter_upwards [hC.1.isOpen_compl.mem_nhds hp] with q hq
            rw [← w.2.2.1 q, h0 q hq, zero_apply, Pi.zero_apply]
      refine Subtype.ext ((hsol 0 (mem_normalForms_iff.2 ⟨(formSpace hu _).zero_mem,
        .of_forall fun _ => rfl⟩)).unique ⟨hsec _ w.2, h2⟩
          ⟨hsec 0 (sectionSpace hu π).zero_mem, (hop 0).trans ?_⟩)
      exact congrArg Subtype.val (map_zero (operatorMap hu hπ' hz'))
    · have h2 (p) (hp : p ∉ C) (v) : f.1 p v = 0 := by
        rw [← (f.2.2 p v).1, h0 p hp, zero_apply]
      have hf : f.1 ∈ normalForms J u I := by
        refine mem_normalForms_iff.2 ⟨⟨f.2.1, fun p v => ⟨?_, (f.2.2 p v).2⟩⟩, ?_⟩
        · by_cases hp : p ∈ C
          · exact (h1 p hp _).symm.trans (f.2.2 p v).1
          · simp [h2 p hp]
        · filter_upwards [hC.1.isOpen_compl.mem_nhdsSet.2 hCb.subset_compl_left] with p hp
          exact ContinuousLinearMap.ext (h2 p hp)
      obtain ⟨w, ⟨hw, hfw⟩, -⟩ := hsol f.1 hf
      refine ⟨⟨fun p => π p (w p), hπ.isSmoothAlong w hw.1, fun p => hπ.apply_apply p _,
        fun p hp => ?_⟩, Subtype.ext (funext fun p => ?_)⟩
      · obtain ⟨m, hm, -⟩ := hw.2.2 p hp
        exact ⟨m, hm, 0, by simp only [h0 p (disjoint_right.1 hCb hp), zero_apply]⟩
      · by_cases hp : p ∈ C
        · refine (hD _ p hp).trans (Eq.trans ?_ (congrFun hfw p))
          rw [hop, hop]
          refine bundleOperator_congr ?_
          filter_upwards [hC.2.mem_nhds hp] with q hq
          rw [h1 q hq, hw.2.1, neg_neg]
        · refine ContinuousLinearMap.ext fun v => ?_
          rw [h2 p hp]
          exact (add_zero _).trans (congrArg (fun L : E →L[ℝ] E => L _) (h0 p hp))
  exact (LinearEquiv.ofBijective _ hbij).index_eq_zero

end BareCurves
