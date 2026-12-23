/-
Surjectivity and kernels of realised Fredholm maps, with finitely many parameters.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Realised Fredholm maps with parameters

## Main results

* `FloerAnalysis.Orientation.Realisation.exists_supplement`: finitely many right-hand sides of a
  given kind make a realised Fredholm map onto.
* `FloerAnalysis.Orientation.Realisation.exists_norm_le`: the solutions with parameters are bounded.
* `FloerAnalysis.Orientation.Realisation.exists_kernelBasis`: the solutions with parameters have a
  finite basis.
-/

open ContinuousLinearMap (IsFredholm)

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E}

omit [CompleteSpace W] [CompleteSpace E] in
/-- **Finitely many right-hand sides suffice.** When the values of a realised Fredholm map and the
vectors of `Z` are together dense, all right-hand sides are values up to combinations of finitely
many vectors of `Z`. -/
theorem exists_supplement (hR : R.Realises D L) (hL : IsFredholm L) {Z : Set T}
    (hZ : ∀ f : T0, ∀ ε > 0, ∃ g : T0, ‖R.tgt g - R.tgt f‖ < ε ∧
      ∃ u ∈ U0, ∃ ζ ∈ Z, D u + ζ = g) :
    ∃ (m : ℕ) (ζ : Fin m → T), (∀ k, ζ k ∈ Z) ∧
      ∀ f ∈ T0, ∃ y : Fin m → ℝ, ∃ u ∈ U0, D u + ∑ k, y k • ζ k = f := by
  have hfin : FiniteDimensional ℝ (E ⧸ L.range) := hL.finite_coker
  have : IsClosed (L.range : Set E) := hL.isClosed_range
  let Z' : Set (E ⧸ L.range) := {x | ∃ ζ : T0, (ζ : T) ∈ Z ∧ L.range.mkQ (R.tgt ζ) = x}
  have hspan : Submodule.span ℝ Z' = ⊤ := by
    have hc := (Submodule.span ℝ Z').closed_of_finiteDimensional
    have hd : DenseRange (L.range.mkQ ∘ R.tgt) :=
      (Submodule.Quotient.mk_surjective L.range).denseRange.comp R.denseRange_tgt
        continuous_quot_mk
    refine eq_top_iff.2 fun x _ => hc.closure_subset_iff.2 ?_ (hd x)
    rintro _ ⟨f, rfl⟩
    have h1 : R.tgt f ∈ closure {x | ∃ g : T0, R.tgt g = x ∧ ∃ u ∈ U0, ∃ ζ ∈ Z, D u + ζ = g} :=
      Metric.mem_closure_iff.2 fun ε hε =>
        let ⟨g, hg, h⟩ := hZ f ε hε
        ⟨R.tgt g, ⟨g, rfl, h⟩, by rwa [dist_comm, dist_eq_norm]⟩
    refine hc.closure_subset (map_mem_closure (f := L.range.mkQ) continuous_quot_mk h1 ?_)
    rintro _ ⟨g, rfl, u, hu, ζ, hζ, hg⟩
    have h2 : ζ ∈ T0 := by
      rw [← add_sub_cancel_left (D u) ζ, hg]
      exact T0.sub_mem g.2 (hR.mapsTo ⟨u, hu⟩)
    refine Submodule.subset_span ⟨⟨ζ, h2⟩, hζ, ?_⟩
    have h3 : g = ⟨D u, hR.mapsTo ⟨u, hu⟩⟩ + ⟨ζ, h2⟩ := Subtype.ext hg.symm
    have h4 : L.range.mkQ (L (R.emb ⟨u, hu⟩)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
    rw [h3, map_add, ← hR.comm ⟨u, hu⟩, map_add, h4, zero_add]
  obtain ⟨s, hsZ, hss, hsl⟩ := exists_linearIndependent ℝ Z'
  rw [hspan] at hss
  let γ := Module.Basis.mk hsl (by simp [hss])
  have : Fintype s := FiniteDimensional.fintypeBasisIndex γ
  let en := (Fintype.equivFin s).symm
  choose ζ hζZ hζ using fun i : Fin (Fintype.card s) => hsZ (en i).2
  refine ⟨Fintype.card s, fun k => ζ k, hζZ, fun f hf => ?_⟩
  let y (k : Fin (Fintype.card s)) : ℝ := γ.repr (L.range.mkQ (R.tgt ⟨f, hf⟩)) (en k)
  have h1 : L.range.mkQ (R.tgt ⟨f, hf⟩) = L.range.mkQ (R.tgt (∑ k, y k • ζ k)) := by
    simp only [map_sum, map_smul, hζ, y]
    rw [en.sum_comp fun k => γ.repr (L.range.mkQ (R.tgt ⟨f, hf⟩)) k • (k : E ⧸ L.range)]
    simpa [γ] using (γ.sum_repr (L.range.mkQ (R.tgt ⟨f, hf⟩))).symm
  obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 h1
  rw [← map_sub] at hw
  obtain ⟨u, rfl⟩ := hR.regular w _ hw
  have h2 := R.tgt_injective ((hR.comm u).symm.trans hw)
  refine ⟨y, u, u.2, ?_⟩
  have h3 : D u = f - ((∑ k, y k • ζ k : T0) : T) := congrArg Subtype.val h2
  rw [h3, Submodule.coe_sum]
  exact sub_add_cancel f _

/-- **Bounded solutions.** When finitely many parameters make a realised Fredholm map onto, the
solutions are bounded by the right-hand side. -/
theorem exists_norm_le (hR : R.Realises D L) (hL : IsFredholm L) {m : ℕ} {ζ : Fin m → T}
    (hζ : ∀ k, ζ k ∈ T0) (hs : ∀ f ∈ T0, ∃ y : Fin m → ℝ, ∃ u ∈ U0, D u + ∑ k, y k • ζ k = f) :
    ∃ C : ℝ, ∀ f : T0, ∃ (y : Fin m → ℝ) (u : U0), D u + ∑ k, y k • ζ k = f ∧
      ‖R.emb u‖ ≤ C * ‖R.tgt f‖ := by
  let B := bordered L (fun k => R.tgt ⟨ζ k, hζ k⟩) (Fin.elim0 : Fin 0 → W →L[ℝ] ℝ) 0
  have hB (x y) : B x = (y, 0) ↔ L x.1 + ∑ k, x.2 k • R.tgt ⟨ζ k, hζ k⟩ = y := by
    rw [show B x = _ from bordered_apply .., Prod.mk.injEq]
    exact and_iff_left (Subsingleton.elim _ _)
  have hsum (y : Fin m → ℝ) : R.tgt (∑ k, y k • ⟨ζ k, hζ k⟩) = ∑ k, y k • R.tgt ⟨ζ k, hζ k⟩ := by
    simp only [map_sum, map_smul]
  have hsurj : Function.Surjective B := fun ⟨y, z⟩ => by
    have h1 : IsClosed {y | (y, 0) ∈ Set.range B} :=
      (isFredholm_bordered hL _ _ _).isClosed_range.preimage (Continuous.prodMk_left 0)
    obtain rfl := Subsingleton.elim 0 z
    refine R.denseRange_tgt.induction_on (p := fun y => (y, 0) ∈ Set.range B) y h1 fun f => ?_
    obtain ⟨y, u, hu, hf⟩ := hs f f.2
    refine ⟨(R.emb ⟨u, hu⟩, y), (hB _ _).2 ?_⟩
    rw [hR.comm, ← hsum, ← map_add]
    exact congrArg R.tgt (Subtype.ext (by simpa using hf))
  obtain ⟨C, -, hC⟩ := B.exists_preimage_norm_le hsurj
  refine ⟨C, fun f => ?_⟩
  obtain ⟨⟨w, y⟩, hw, hn⟩ := hC (R.tgt f, 0)
  have h1 : L w = R.tgt (f - ∑ k, y k • ⟨ζ k, hζ k⟩) := by
    rw [map_sub, hsum, eq_sub_iff_add_eq]
    exact (hB _ _).1 hw
  obtain ⟨u, rfl⟩ := hR.regular w _ h1
  have h2 := congrArg Subtype.val (R.tgt_injective ((hR.comm u).symm.trans h1))
  refine ⟨y, u, ?_, (norm_fst_le (R.emb u, y)).trans (hn.trans_eq ?_)⟩
  · rw [show D u = _ from h2]
    simp
  · rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]

/-- **The kernel has a basis**, also with finitely many parameters. -/
theorem exists_kernelBasis (hR : R.Realises D L) (hL : IsFredholm L) {m : ℕ} {ζ : Fin m → T}
    (hζ : ∀ k, ζ k ∈ T0) :
    ∃ (d : ℕ) (y₀ : Fin d → Fin m → ℝ) (u₀ : Fin d → U), (∀ i, u₀ i ∈ U0) ∧
      ∀ (y : Fin m → ℝ), ∀ u ∈ U0, D u + ∑ k, y k • ζ k = 0 ↔
        ∃! c : Fin d → ℝ, y = ∑ i, c i • y₀ i ∧ u = ∑ i, c i • u₀ i := by
  let Φ : U0 × (Fin m → ℝ) →ₗ[ℝ] T := hR.isLinearMap.mk'.coprod (Fintype.linearCombination ℝ ζ)
  have hΦ (x : U0 × (Fin m → ℝ)) : Φ x = D x.1 + ∑ k, x.2 k • ζ k := by
    simp [Φ, Fintype.linearCombination_apply]
  let B := bordered L (fun k => R.tgt ⟨ζ k, hζ k⟩) (Fin.elim0 : Fin 0 → W →L[ℝ] ℝ) 0
  have hB : FiniteDimensional ℝ B.ker := (isFredholm_bordered hL _ _ _).finite_ker
  let ι : Φ.ker →ₗ[ℝ] B.ker := (((R.emb.prodMap .id) ∘ₗ Φ.ker.subtype).codRestrict _ fun x => by
    have h1 : (⟨D x.1.1, hR.mapsTo _⟩ : T0) + ∑ k, x.1.2 k • ⟨ζ k, hζ k⟩ = 0 :=
      Subtype.ext (by simpa using (hΦ x.1).symm.trans x.2)
    refine (bordered_apply ..).trans (Prod.ext ?_ (funext fun k => k.elim0))
    have h2 := congrArg R.tgt h1
    simp only [map_add, ← hR.comm, map_sum, map_smul, map_zero] at h2
    exact h2)
  have hι : Function.Injective ι := fun x x' h => by
    have h1 := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (R.emb_injective (congrArg Prod.fst h1))
      (congrArg Prod.snd h1 :))
  have : FiniteDimensional ℝ Φ.ker := .of_injective ι hι
  let β := Module.finBasis ℝ Φ.ker
  refine ⟨_, fun i => (β i).1.2, fun i => (β i).1.1, fun i => (β i).1.1.2, fun y u hu => ?_⟩
  have h1 (c) : (y = ∑ i, c i • (β i).1.2 ∧ u = ∑ i, c i • ((β i).1.1 : U)) ↔
      (β.equivFun.symm c : U0 × (Fin m → ℝ)) = (⟨u, hu⟩, y) := by
    rw [β.equivFun_symm_apply, Submodule.coe_sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
      Subtype.ext_iff, Submodule.coe_sum, and_comm, eq_comm, eq_comm (a := y)]
    rfl
  simp only [h1]
  refine ⟨fun h => ?_, fun ⟨c, hc, _⟩ => ?_⟩
  · let x : Φ.ker := ⟨(⟨u, hu⟩, y), (hΦ _).trans h⟩
    refine ⟨β.equivFun x, congrArg Subtype.val (β.equivFun.symm_apply_apply x), fun c hc => ?_⟩
    exact β.equivFun.symm_apply_eq.1 (Subtype.ext hc)
  · exact (hΦ (⟨u, hu⟩, y)).symm.trans (hc ▸ (β.equivFun.symm c).2)

end FloerAnalysis.Orientation.Realisation
