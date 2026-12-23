/-
A Seifert fibration over an open disc of the base.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertProjectiveMany.DiscGroup
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.Presentation

/-!
# The part over a disc

Over an open disc of the base whose irregular points are `0, 1, …, n - 1` an oriented Seifert
fibration is the product over the punctured plane filled by tubes at the punctures.

## Main result

* `Manifold3.SeifertFibration.exists_monoidHom_of_disc_chart`.
-/

open Set Function Topology FundamentalGroup
open scoped Manifold
open Canon.AxisPunctures (complement endPoint)

noncomputable section

namespace Manifold3

universe v

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

set_option maxHeartbeats 800000 in
/-- **The homomorphisms of the part over a disc.**  If the irregular points in an open disc of the
base are `0, 1, …, n - 1`, the part over the disc is path-connected, a product over the punctured
disc, and for every central `H` and every solution `Y` of the relations of the exceptional fibres
some homomorphism takes the fibre to `H`, the horizontal lift of a circle round all punctures to
the product of the `Y k`, and a fixed class to a conjugate of `Y i * Y i'`. -/
theorem SeifertFibration.exists_monoidHom_of_disc_chart (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M) {n : ℕ} (i i' : Fin n) {j : ℂ → Quotient S.fibres}
    (hj : IsOpenEmbedding j) (hirr : ∀ z, j z ∉ S.regularPart ↔ z ∉ complement n)
    (μ : C(Circle, complement n)) {R : ℝ} (hR : 0 < R) (hRn : R * (n + 4) ≤ 1)
    (hμ : ∀ t : ℝ, (μ (Circle.exp (2 * Real.pi * t))).1 = endPoint (n := n) none R t) :
    ∃ (e : (S.fibreMk ⁻¹' (j '' complement n) : Set M) ≃ₜ complement n × Circle)
      (L : Fin n → ℕ × ℤ) (ι : C(complement n × Circle, (S.fibreMk ⁻¹' range j : Set M))),
      (∀ m, j (e m).1 = S.fibreMk m.1) ∧ (∀ z, (ι z).1 = (e.symm z).1) ∧
      (∀ k, 2 ≤ (L k).1 ∧ IsCoprime (L k).2 ((L k).1 : ℤ)) ∧
      IsPathConnected (S.fibreMk ⁻¹' range j) ∧
      ∃ a₀ : FundamentalGroup (S.fibreMk ⁻¹' range j : Set M) (ι (μ 1, 1)),
        ∀ {G : Type v} [Group G] (H : G), (∀ g, Commute H g) → ∀ Y : Fin n → G,
          (∀ k, Y k ^ (L k).1 * H ^ (L k).2 = 1) →
          ∃ θ : FundamentalGroup (S.fibreMk ⁻¹' range j : Set M) (ι (μ 1, 1)) →* G,
            θ (FundamentalGroup.map (ι.comp (sliceRight (μ 1))) 1
              (circleClass (ContinuousMap.id Circle))) = H ∧
            θ (FundamentalGroup.map (ι.comp ((sliceLeft 1).comp μ)) 1
              (circleClass (ContinuousMap.id Circle))) = (List.ofFn Y).prod ∧
            ∃ g, θ a₀ = g * (Y i * Y i') * g⁻¹ := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  -- the product off the punctures
  let f : complement n → Quotient S.fibres := fun z => j z
  have hf : IsOpenEmbedding f :=
    hj.comp Canon.AxisPunctures.isOpen_complement.isOpenEmbedding_subtypeVal
  obtain ⟨Φ, Ψ, hΦΨ⟩ := S.exists_product_compl_nat o n hf (by
    rintro _ ⟨z, rfl⟩
    exact not_not.1 fun hz => (hirr z).1 hz z.2)
  have hfr : range f = j '' complement n := (image_eq_range _ _).symm
  let P : (S.fibreMk ⁻¹' (j '' complement n) : Set M) → complement n :=
    fun m => hf.isEmbedding.toHomeomorph.symm ⟨S.fibreMk m.1, hfr.symm.subset m.2⟩
  have hfP : ∀ m, f (P m) = S.fibreMk m.1 := fun m => congrArg Subtype.val
    (hf.isEmbedding.toHomeomorph.apply_symm_apply ⟨S.fibreMk m.1, hfr.symm.subset m.2⟩)
  have hPc : Continuous P := hf.isEmbedding.toHomeomorph.symm.continuous.comp
    ((S.continuous_fibreMk.comp continuous_subtype_val).subtype_mk _)
  have hΨpr : ∀ z, S.fibreMk (Ψ z) = f z.1 := fun z => hΦΨ.proj_param z.1 (mem_univ _) z.2
  let e : (S.fibreMk ⁻¹' (j '' complement n) : Set M) ≃ₜ complement n × Circle :=
    { toFun := fun m => (P m, Φ (m.1, P m))
      invFun := fun z => ⟨Ψ z, hfr.subset ⟨z.1, (hΨpr z).symm⟩⟩
      left_inv := fun m => Subtype.ext (hΦΨ.param_coord m.1 (P m) (mem_univ _) (hfP m).symm)
      right_inv := fun z => by
        have h1 : P ⟨Ψ z, hfr.subset ⟨z.1, (hΨpr z).symm⟩⟩ = z.1 :=
          hf.injective ((hfP _).trans (hΨpr z))
        refine Prod.ext h1 ?_
        show Φ (Ψ z, P _) = z.2
        rw [h1]
        exact hΦΨ.coord_param z.1 (mem_univ _) z.2
      continuous_toFun := hPc.prodMk (hΦΨ.continuousOn_coord.comp_continuous
        (continuous_subtype_val.prodMk hPc) fun m => ⟨mem_univ _, (hfP m).symm⟩)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        rw [← continuousOn_univ, ← univ_prod_univ]
        exact hΦΨ.continuousOn_param }
  have he : ∀ m, j (e m).1 = S.fibreMk m.1 := fun m => hfP m
  -- the projection of the part over the disc
  let pr : C((S.fibreMk ⁻¹' range j : Set M), ℂ) :=
    ⟨fun m => hj.isEmbedding.toHomeomorph.symm ⟨S.fibreMk m.1, m.2⟩,
      hj.isEmbedding.toHomeomorph.symm.continuous.comp
        ((S.continuous_fibreMk.comp continuous_subtype_val).subtype_mk _)⟩
  have hjpr : ∀ m, j (pr m) = S.fibreMk m.1 := fun m => congrArg Subtype.val
    (hj.isEmbedding.toHomeomorph.apply_symm_apply ⟨S.fibreMk m.1, m.2⟩)
  have hmem : ∀ m, pr m ∈ complement n ↔ m.1 ∈ S.fibreMk ⁻¹' (j '' complement n) := fun m => by
    rw [mem_preimage, ← hjpr m, hj.injective.mem_set_image]
  let e' : (pr ⁻¹' complement n : Set (S.fibreMk ⁻¹' range j : Set M)) ≃ₜ complement n × Circle :=
    { toFun := fun m => e ⟨m.1.1, (hmem _).1 m.2⟩
      invFun := fun z => ⟨⟨(e.symm z).1, preimage_mono (image_subset_range j _) (e.symm z).2⟩,
        (hmem _).2 (e.symm z).2⟩
      left_inv := fun m => Subtype.ext (Subtype.ext (by simp))
      right_inv := fun z => e.apply_symm_apply z
      continuous_toFun := e.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).subtype_mk _
        ).subtype_mk _ }
  have he' : ∀ m, ((e' m).1 : ℂ) = pr m.1 := fun m =>
    hj.injective ((he _).trans (hjpr m.1).symm)
  -- the tubes
  set δ : ℝ := 1 / ((n : ℝ) + 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have htube := fun k : Fin n =>
    S.exists_adapted_tube hM (hj.comp (isOpenEmbedding_discMap ((k : ℕ) : ℂ) hδ0))
  choose p q φ ρ hρ hφ hφp using htube
  simp only [comp_apply] at hφp
  let d : Fin n → ℂ → ℂ := fun k v => discMap ((k : ℕ) : ℂ) δ (discMap 0 (ρ k) v)
  have hd0 : ∀ k, d k 0 = ((k : ℕ) : ℂ) := fun k => by simp [d, discMap_zero]
  have hd : ∀ k v, d k v ∈ complement n ↔ v ≠ 0 := fun k v => by
    refine ⟨fun h hv => h k (by rw [hv, hd0]), fun hv => ?_⟩
    obtain ⟨z, hz, hz', -⟩ := endChart_of_ne_zero (some k) (v := discMap 0 (ρ k) v) fun h =>
      hv ((isOpenEmbedding_discMap 0 (hρ k)).injective (h.trans (discMap_zero _ _).symm))
    exact mem_of_eq_of_mem (OnePoint.coe_injective hz') hz
  have hrange : ∀ k a, φ k a ∈ S.fibreMk ⁻¹' range j := fun k a => ⟨_, (hφp k a).symm⟩
  let φ' : Fin n → ℂ × Circle → (S.fibreMk ⁻¹' range j : Set M) := fun k a =>
    ⟨φ k a, hrange k a⟩
  have hUo : IsOpen (S.fibreMk ⁻¹' range j) := hj.isOpen_range.preimage S.continuous_fibreMk
  have hφ' : ∀ k, IsOpenEmbedding (φ' k) := fun k =>
    IsOpenEmbedding.of_comp _ hUo.isOpenEmbedding_subtypeVal (hφ k).isOpenEmbedding
  have hpr : ∀ k a, pr (φ' k a) = d k (tubeProj (p k) (q k) a) := fun k a =>
    hj.injective ((hjpr _).trans (hφp k a))
  have hoff : ∀ k a, φ' k a ∈ pr ⁻¹' complement n ↔ a.1 ≠ 0 := fun k a => by
    rw [mem_preimage, hpr, hd, ne_eq, tubeProj_eq_zero_iff (hφ k).ne_zero]
  have hdisj : Pairwise fun k l => range (φ' k) ∩ range (φ' l) ⊆ pr ⁻¹' complement n := by
    rintro k l hkl x ⟨⟨a, rfl⟩, c, hc⟩
    have h1 : d l (tubeProj (p l) (q l) c) = d k (tubeProj (p k) (q k) a) := by
      rw [← hpr, ← hpr, hc]
    obtain ⟨z, hz, hz'⟩ := mem_complement_of_endChart_eq (n := n)
      (l := some k) (m := some l) (by simpa using hkl) (congrArg OnePoint.some h1.symm)
    show pr (φ' k a) ∈ complement n
    rw [hpr]
    exact mem_of_eq_of_mem (OnePoint.coe_injective hz').symm hz
  have hcore : ∀ (k : Fin n) (m : (S.fibreMk ⁻¹' range j : Set M)), pr m = ((k : ℕ) : ℂ) →
      m ∈ range (φ' k) := fun k m hm => by
    obtain ⟨a, ha⟩ := tubeProj_surjective (p := p k) (hφ k).ne_zero 0
    obtain ⟨a', ha'⟩ := (hφ k).mem_range a (x := m.1) (S.fibreMk_eq_iff.1 (by
      rw [hφp, ha, ← hjpr, hm]
      exact congrArg j (hd0 k)))
    exact ⟨a', Subtype.ext ha'⟩
  have hcov : pr ⁻¹' complement n ∪ ⋃ k, range (φ' k) = univ := eq_univ_of_forall fun m => by
    by_cases hm : pr m ∈ complement n
    · exact Or.inl hm
    · simp only [complement, mem_ofPred_eq, not_forall, not_not] at hm
      obtain ⟨k, hk⟩ := hm
      exact Or.inr (mem_iUnion.2 ⟨k, hcore k m hk⟩)
  choose r hr hrn hcirc using fun k => exists_endChart_circle (n := n) (some k) (hρ k)
  let μb : Fin n → C(Circle, complement n) := fun k =>
    ⟨fun u => ⟨d k u, (hd k u).2 (Circle.coe_ne_zero u)⟩,
      ((isOpenEmbedding_discMap _ hδ0).continuous.comp
        ((isOpenEmbedding_discMap 0 (hρ k)).continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hμb : ∀ k (t : ℝ), (μb k (Circle.exp (2 * Real.pi * t))).1 = endPoint (some k) (r k) t :=
    fun k t => OnePoint.coe_injective (hcirc k t)
  have hmer : ∀ k (u : Circle), pr (φ' k ((u : ℂ), 1)) = (μb k (u ^ q k) : ℂ) := fun k u => by
    rw [hpr]
    show d k _ = d k ((u ^ q k : Circle) : ℂ)
    simp [tubeProj]
  -- the degrees on the meridians
  let A : Fin n → ℤ := fun k => Circle.degree ⟨fun u => (e' (meridianIn (hφ' k).continuous (hoff k)
    u)).2, continuous_snd.comp (e'.continuous.comp (map_continuous _))⟩
  have hA : ∀ k, IsCoprime (A k) (q k : ℤ) := by
    intro k
    let w : C(Circle × Circle, Circle) :=
      ⟨fun z => (e' ⟨φ' k (z.1, z.2), (hoff k _).2 (Circle.coe_ne_zero _)⟩).2,
        continuous_snd.comp (e'.continuous.comp (((hφ' k).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _))⟩
    refine isCoprime_degree_of_injective (p := p k) w fun θ η h => ?_
    have hcong : ∀ ζ : Circle, tubeProj (p k) (q k) (((ζ ^ p k : Circle) : ℂ), ζ ^ q k) = 1 := by
      intro ζ
      have := tubeProj_tubeAct (p := p k) (q := q k) ζ ((1 : ℂ), (1 : Circle))
      simp only [tubeAct, mul_one] at this
      rw [this]
      simp [tubeProj]
    have h1 : e' ⟨φ' k (((θ ^ p k : Circle) : ℂ), θ ^ q k),
          (hoff k _).2 (Circle.coe_ne_zero _)⟩ =
        e' ⟨φ' k (((η ^ p k : Circle) : ℂ), η ^ q k), (hoff k _).2 (Circle.coe_ne_zero _)⟩ := by
      refine Prod.ext (Subtype.ext ?_) h
      rw [he', he', hpr, hpr, hcong, hcong]
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((hφ' k).injective (congrArg Subtype.val (e'.injective h1)))
    simp only at h2 h3
    have := eq_one_of_zpow_eq_one (show IsCoprime (p k) (q k : ℤ) from (hφ k).isCoprime)
      (θ := θ * η⁻¹) (by rw [mul_zpow, inv_zpow, Circle.coe_injective h2, mul_inv_cancel])
      (by rw [zpow_natCast, mul_pow, inv_pow, h3, mul_inv_cancel])
    exact mul_inv_eq_one.1 this
  have hq : ∀ k, 2 ≤ q k := fun k => by
    by_contra hk
    have hq1 : q k = 1 := by have := (hφ k).ne_zero; omega
    have h := (show S.IsTube (p k) 1 (φ k) from hq1 ▸ hφ k).mem_regularPart ((0, 1) : ℂ × Circle)
    rw [hφp, (tubeProj_eq_zero_iff (p := p k) (hφ k).ne_zero).2 rfl, show
      discMap ((k : ℕ) : ℂ) δ (discMap 0 (ρ k) 0) = ((k : ℕ) : ℂ) from hd0 k] at h
    exact (hirr _).2 (fun h' => h' k rfl) h
  -- path-connectedness
  obtain ⟨a₀, ha₀⟩ := exists_monoidHom_of_disc pr e' he' hφ' hoff hdisj hcov hr hrn μb hμb hmer
    hR hRn μ hμ i i'
  have hpc : IsPathConnected (S.fibreMk ⁻¹' range j) := by
    have : PathConnectedSpace (complement n) := by
      refine isPathConnected_iff_pathConnectedSpace.1 ?_
      have : complement n = (range fun k : Fin n => ((k : ℕ) : ℂ))ᶜ := by
        ext z
        simp [complement, eq_comm]
      rw [this]
      exact (finite_range _).countable.isPathConnected_compl_of_one_lt_rank (by simp)
    refine ⟨(e.symm (μ 1, 1)).1, preimage_mono (image_subset_range j _) (e.symm (μ 1, 1)).2,
      fun {m} hm => ?_⟩
    have hU₀ : ∀ x ∈ S.fibreMk ⁻¹' (j '' complement n),
        JoinedIn (S.fibreMk ⁻¹' range j) (e.symm (μ 1, 1)).1 x := fun x hx => by
      have h := (isPathConnected_range (continuous_subtype_val.comp e.symm.continuous)).joinedIn
        _ (mem_range_self (μ 1, 1)) x ⟨e ⟨x, hx⟩, by simp⟩
      exact h.mono (range_subset_iff.2 fun z =>
        preimage_mono (image_subset_range j _) (e.symm z).2)
    by_cases hm' : pr ⟨m, hm⟩ ∈ complement n
    · exact hU₀ m ((hmem _).1 hm')
    · simp only [complement, mem_ofPred_eq, not_forall, not_not] at hm'
      obtain ⟨k, hk⟩ := hm'
      obtain ⟨a, ha⟩ := hcore k _ hk
      refine (hU₀ (φ k (1, 1)) ((hmem (φ' k (1, 1))).1 ((hoff k _).2 one_ne_zero))).trans ?_
      exact ((isPathConnected_range (hφ k).isOpenEmbedding.continuous).joinedIn _
        (mem_range_self _) m ⟨a, congrArg Subtype.val ha⟩).mono (range_subset_iff.2 (hrange k))
  exact ⟨e, fun k => (q k, A k),
    ⟨fun z => (e'.symm z).1, continuous_subtype_val.comp e'.symm.continuous⟩, he,
    fun z => rfl, fun k => ⟨hq k, hA k⟩, hpc, a₀,
    fun H hH Y hY => ha₀ H hH Y hY⟩

end Manifold3
