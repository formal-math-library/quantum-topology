import Canon.Lemmas.ComplementaryLemmas.InstantonCategory.DoubledMap

/-!
# Singular bundle data on a cylinder

The singular bundle data of a link in a three-manifold `Y` pull back to singular bundle data of the
surface `K × [0, 1]` in the cylinder `Y × [0, 1]`, which restrict to the given data over each slice.
Maps of the cylinder over `Y` lift to maps of these data.

## Main result

* `ComplementaryLemmas.exists_cylinderData`
-/

open Set Topology MulOpposite InstantonFloer

namespace ComplementaryLemmas

/-- Every point of the unit interval lies in an open part that is a half-line. -/
theorem exists_isOpenEmbedding_halfLine (t : unitInterval) :
    ∃ σ : Ici (0 : ℝ) → unitInterval, IsOpenEmbedding σ ∧ t ∈ range σ := by
  let σ : Ici (0 : ℝ) → unitInterval := fun u => ⟨u / (1 + u),
    div_nonneg u.2 (add_nonneg zero_le_one u.2),
    div_le_one_of_le₀ (by linarith) (add_nonneg zero_le_one u.2)⟩
  have hσ : StrictMono σ := fun u v huv => by
    have hu : (0 : ℝ) ≤ u := u.2
    have huv : (u : ℝ) < v := huv
    change (u : ℝ) / (1 + u) < v / (1 + v)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hr : range σ = Iio 1 := by
    ext t
    constructor
    · rintro ⟨u, rfl⟩
      have hu : (0 : ℝ) ≤ u := u.2
      change (u : ℝ) / (1 + u) < 1
      rw [div_lt_one (by linarith)]
      linarith
    · intro ht
      have ht : (t : ℝ) < 1 := ht
      refine ⟨⟨t / (1 - t), div_nonneg t.2.1 (by linarith)⟩, Subtype.ext ?_⟩
      have : (1 : ℝ) - t ≠ 0 := by linarith
      change (t : ℝ) / (1 - t) / (1 + t / (1 - t)) = t
      field_simp
      ring
  have hσo : IsOpenEmbedding σ := ⟨(OrderEmbedding.ofStrictMono σ hσ).isEmbedding_of_ordConnected
    (hr ▸ ordConnected_Iio), hr ▸ isOpen_Iio⟩
  obtain ht | ht := t.2.2.lt_or_eq
  · exact ⟨σ, hσo, hr ▸ ht⟩
  · refine ⟨unitInterval.symm ∘ σ, unitInterval.symmHomeomorph.isOpenEmbedding.comp hσo, ?_⟩
    obtain ⟨u, hu⟩ : (0 : unitInterval) ∈ range σ := hr ▸ mem_Iio.2 zero_lt_one
    refine ⟨u, ?_⟩
    rw [Function.comp_apply, hu, unitInterval.symm_zero]
    exact Subtype.ext ht.symm

/-- Charts of a cylinder over a chart of its base. -/
theorem exists_cylinderChart {D D' Y W : Type} [TopologicalSpace D] [TopologicalSpace D']
    [TopologicalSpace Y] [TopologicalSpace W] (h : W ≃ₜ Y × Icc (0 : ℝ) 1) {w : W}
    {j : D' → D × Icc (0 : ℝ) 1} (hj : IsOpenEmbedding j) (hw : ∀ t, (t, (h w).2) ∈ range j)
    (φ : D × ℂ → Y) (hφ : IsOpenEmbedding φ) (hφw : ∃ t, φ (t, 0) = (h w).1) :
    ∃ (φ' : D' × ℂ → W) (g : D' → D), IsOpenEmbedding φ' ∧ Continuous g ∧
      (∀ q, (h (φ' q)).1 = φ (g q.1, q.2)) ∧ ∃ d, φ' (d, 0) = w := by
  let e : (D × Icc (0 : ℝ) 1) × ℂ ≃ₜ (D × ℂ) × Icc (0 : ℝ) 1 :=
    { toFun := fun q => ((q.1.1, q.2), q.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨fun q => h.symm (φ ((j q.1).1, q.2), (j q.1).2), fun d => (j d).1,
    h.symm.isOpenEmbedding.comp ((hφ.prodMap .id).comp (e.isOpenEmbedding.comp (hj.prodMap .id))),
    continuous_fst.comp hj.continuous, fun q => by rw [h.apply_symm_apply], ?_⟩
  obtain ⟨t, ht⟩ := hφw
  obtain ⟨d, hd⟩ := hw t
  refine ⟨d, h.symm_apply_eq.2 ?_⟩
  rw [hd, ht]

/-- **Singular bundle data on a cylinder**, with the restriction to each slice, the projection to
the data on the base and the lifts of the maps of the cylinder over the base. -/
theorem exists_cylinderData {Y : Type} [TopologicalSpace Y] {K : Set Y}
    (Z : SingularBundleData Y K) {W : Type} [TopologicalSpace W] (h : W ≃ₜ Y × Icc (0 : ℝ) 1)
    {S : Set W} (hS : S = {w | (h w).1 ∈ K}) :
    ∃ (Δ : Type) (_ : TopologicalSpace Δ) (cover : Δ → S)
      (P : SO3Bundle (NonHausdorffDouble S cover)) (Q : Set P.E),
      IsDoubleCover cover ∧ IsOpen (P.proj '' Q) ∧
      (∀ x ∈ Q, ∀ k : SO3, op k • x ∈ Q ↔ k ∈ lineStabilizer) ∧
      (∀ x ∈ Q, ∃ U ∈ 𝓝 (P.proj x), ∃ τ : U × SO3 → P.E, IsOpenEmbedding τ ∧
        (∀ w g, P.proj (τ (w, g)) = w) ∧ (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧
        (∀ y, P.proj y ∈ U → y ∈ range τ) ∧ ∀ w g, τ (w, g) ∈ Q ↔ g ∈ lineStabilizer) ∧
      (∀ x ∈ S, HasStandardForm (ℝ × ℝ) P Q x ∨ HasStandardForm (ℝ × Ici (0 : ℝ)) P Q x) ∧
      ∃ (Φ : Icc (0 : ℝ) 1 → Z.bundle.E → P.E) (Ψ : P.E → Z.bundle.E),
        (∀ t, IsBundleDataMap Z.bundle Z.reduction P Q univ (fun y => h.symm (y, t)) (Φ t)) ∧
        IsBundleDataMap P Q Z.bundle Z.reduction univ (fun w => (h w).1) Ψ ∧
        (∀ t q, Ψ (Φ t q) = q) ∧ ∀ j : W → W, Continuous j → (∀ w, (h (j w)).1 = (h w).1) →
          ∃ J, IsBundleDataMap P Q P Q univ j J ∧ ∀ q, Ψ (J q) = Ψ q := by
  subst hS
  let f : W → Y := fun w => (h w).1
  have hf : Continuous f := continuous_fst.comp h.continuous
  let F := pullbackDouble Z.cover f
  have hF : Continuous F := continuous_pullbackDouble hf
  have hc : Continuous Z.cover := Z.isDoubleCover.isCoveringMap.continuous
  have hΨ : IsBundleDataMap (Z.bundle.pullback ⟨F, hF⟩) {q | q.1.2 ∈ Z.reduction} Z.bundle
      Z.reduction univ f fun q => q.1.2 :=
    ⟨(continuous_snd.comp continuous_subtype_val).continuousOn, fun _ _ _ => rfl,
      fun q _ => (congrArg NonHausdorffDouble.proj q.2).trans (proj_pullbackDouble _),
      fun q q' _ h h' => Subtype.ext (Prod.ext (eq_of_pullbackDouble_eq h
        (q'.2.symm.trans ((congrArg Z.bundle.proj h').trans q.2))) h'), fun _ _ _ => .rfl⟩
  have hΦ (t : Icc (0 : ℝ) 1) : ∃ J, IsBundleDataMap Z.bundle Z.reduction
      (Z.bundle.pullback ⟨F, hF⟩) {q | q.1.2 ∈ Z.reduction} univ (fun y => h.symm (y, t)) J ∧
        ∀ q, (J q).1.2 = q :=
    IsBundleDataMap.exists_lift (g := id) (k := id) (b := id) ⟨continuousOn_id, fun _ _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ => .rfl⟩ (fun _ => .rfl)
      (fun _ => (doubledMap_id _).symm) (fun _ => rfl) continuous_id hc
      (fun _ e h => ⟨e, Subtype.ext h, rfl⟩) hf (h.symm.continuous.comp (by fun_prop)) fun y => by
        simp only [f, h.apply_symm_apply, id]
  choose Φ hΦ hΨΦ using hΦ
  refine ⟨_, inferInstance, pullbackCover Z.cover f, Z.bundle.pullback ⟨F, hF⟩,
    {q | q.1.2 ∈ Z.reduction}, isDoubleCover_pullbackCover Z.isDoubleCover hf, ?_, ?_, ?_, ?_,
    Φ, _, hΦ, hΨ, hΨΦ, fun j hj hjf => hΨ.exists_lift (fun _ => .rfl) (fun q => q.2)
      (fun z => (congrArg Subtype.val z.2).symm) (by fun_prop)
      (isDoubleCover_pullbackCover Z.isDoubleCover hf).isCoveringMap.continuous
      (fun a e h => ⟨⟨(a, e), Subtype.ext h.symm⟩, rfl, rfl⟩) hf hj hjf⟩
  · suffices h : (Z.bundle.pullback ⟨F, hF⟩).proj '' {q | q.1.2 ∈ Z.reduction} =
        F ⁻¹' (Z.bundle.proj '' Z.reduction) from h ▸ Z.isOpen_proj_reduction.preimage hF
    refine Set.ext fun x => ⟨?_, fun ⟨y, hy, h⟩ => ⟨⟨(x, y), h⟩, hy, rfl⟩⟩
    rintro ⟨q, hq, rfl⟩
    exact ⟨q.1.2, hq, q.2⟩
  · exact fun x hx k => Z.smul_mem_reduction_iff _ hx k
  · intro x hx
    have hxF : Z.bundle.proj x.1.2 = F x.1.1 := x.2
    obtain ⟨U, hU, τ, hτ, hτP, hτe, hτU, hτQ⟩ := Z.locallyTrivial_reduction _ hx
    have hUo : IsOpen U := by
      convert Z.bundle.isOpenMap_proj _ hτ.isOpen_range
      refine Set.ext fun u => ⟨fun hu => ⟨_, mem_range_self (⟨u, hu⟩, 1), hτP _ _⟩, ?_⟩
      rintro ⟨_, ⟨⟨u, g⟩, rfl⟩, rfl⟩
      exact hτP u g ▸ u.2
    refine ⟨F ⁻¹' U, (hUo.preimage hF).mem_nhds (show F x.1.1 ∈ U from hxF ▸ mem_of_mem_nhds hU),
      fun q => ⟨(q.1, τ (U.restrictPreimage F q.1, q.2)), hτP _ _⟩,
      isOpenEmbedding_pullback (f := F) Subtype.val_injective
        (hUo.preimage hF).isOpenEmbedding_subtypeVal hF.restrictPreimage hτ hτP fun _ => rfl,
      fun _ _ => rfl, fun w g k => Subtype.ext (Prod.ext rfl (hτe _ _ _)), ?_,
      fun w g => hτQ _ _⟩
    rintro ⟨⟨x', y⟩, hy⟩ hx'
    obtain ⟨⟨u, g⟩, rfl⟩ := hτU y (hy ▸ hx')
    exact ⟨(⟨x', hx'⟩, g), Subtype.ext (Prod.ext rfl (congrArg (fun u => τ (u, g))
      (Subtype.ext (hy.symm.trans (hτP u g)))))⟩
  · intro x hx
    obtain ⟨φ, hφ, h0, hK, s, hs, hne, hp, τ, hτ⟩ := Z.localForm (f x) hx
    have h1 : HasStandardForm ℝ Z.bundle Z.reduction (f x) :=
      ⟨φ, hφ, ⟨0, h0⟩, hK, s, hs, hne, hp, τ, hτ⟩
    obtain ⟨σ, hσ, hσx⟩ := exists_isOpenEmbedding_halfLine (h x).2
    refine .inr (h1.pullback Z.isDoubleCover hf
      (exists_cylinderChart h (IsOpenEmbedding.id.prodMap hσ) fun t => ?_))
    obtain ⟨u, hu⟩ := hσx
    exact ⟨(t, u), Prod.ext rfl hu⟩

end ComplementaryLemmas
