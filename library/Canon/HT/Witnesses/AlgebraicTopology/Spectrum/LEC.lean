import Canon.AlgebraicTopology.Spectrum.LEC
import Canon.AlgebraicTopology.Spectrum.LEC.Sanity
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.LEC

open CoordinateFree unitInterval OnePoint

/-- The real line is LEC. A homotopy `H` of the diagonal starting at `f|Δ` extends by
`((x, y), t) ↦ f(x, y - c)` for `t ≤ |y - x|`, `c = max (-t) (min (y - x) t)` (pushing `y`
towards `x` at speed one), and `((x, y), t) ↦ H((x, x), t - |y - x|)` for `t ≥ |y - x|`.
(More generally, every CW complex is LEC.) -/
theorem locallyEquiconnectedSpace_real : LocallyEquiconnectedSpace ℝ where
  homotopyExtension_diagonal W _ f H hH := by
    classical
    let c : (ℝ × ℝ) × I → ℝ := fun q => max (-(q.2 : ℝ)) (min (q.1.2 - q.1.1) q.2)
    have hc : Continuous c := by fun_prop
    let F : (ℝ × ℝ) × I → W := fun q => f (q.1.1, q.1.2 - c q)
    let G : (ℝ × ℝ) × I → W := fun q =>
      H (⟨(q.1.1, q.1.1), rfl⟩, Set.projIcc 0 1 zero_le_one ((q.2 : ℝ) - |q.1.2 - q.1.1|))
    have hF : Continuous F :=
      f.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).sub hc))
    have hG : Continuous G :=
      H.continuous.comp ((((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_fst)).subtype_mk _).prodMk
        (continuous_projIcc.comp (by fun_prop)))
    refine ⟨⟨fun q => if (q.2 : ℝ) ≤ |q.1.2 - q.1.1| then F q else G q,
      Continuous.if_le hF hG (by fun_prop) (by fun_prop) fun q hq => ?_⟩, fun p => ?_,
      fun a t => ?_⟩
    · have hcq : c q = q.1.2 - q.1.1 := by
        simp only [c, hq]
        rw [min_eq_left (le_abs_self _), max_eq_right (neg_abs_le _)]
      simp only [F, G, hcq, hq, sub_self, sub_sub_cancel, Set.projIcc_left]
      exact (hH ⟨(q.1.1, q.1.1), rfl⟩).symm
    · have h0 : c (p, 0) = 0 := by simp [c]
      simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, abs_nonneg, if_true, F, h0, sub_zero]
    · obtain ⟨⟨x, y⟩, hxy⟩ := a
      obtain rfl : x = y := hxy
      by_cases ht : (t : ℝ) ≤ 0
      · have ht0 : t = 0 := le_antisymm ht t.2.1
        subst ht0
        have h0 : c ((x, x), 0) = 0 := by simp [c]
        simp only [ContinuousMap.coe_mk, sub_self, abs_zero, Set.Icc.coe_zero, le_refl,
          if_true, F, h0, sub_zero]
        exact (hH ⟨(x, x), rfl⟩).symm
      · simp only [ContinuousMap.coe_mk, sub_self, abs_zero, ht, if_false, G, sub_zero,
          Set.projIcc_val]

/-- `S^{V-V} = S⁰`: `V ⊓ Vᗮ = 0`. -/
theorem eq_zero_of_mem_inf_orthogonal {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (V : Submodule ℝ U) (c : ↥(V ⊓ Vᗮ)) : c = 0 :=
  Subtype.ext ((Submodule.mem_bot ℝ).1 ((Submodule.inf_orthogonal_eq_bot V).le c.2))

/-- On any prespectrum `i_{V,V}(x, a) = x`: `S^{V-V} = S⁰`, as `V ⊓ Vᗮ = 0`. -/
theorem structureMap_self_some {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {A : IndexingSet U} (X : Prespectrum A) (V : A) (h : V.1 ≤ V.1) (x : X.space V)
    (c : ↥(V.1 ⊓ V.1ᗮ)) : X.structureMap V V h (x, OnePoint.some c) = x := by
  obtain rfl : c = 0 := eq_zero_of_mem_inf_orthogonal V.1 c
  exact X.structureMap_self V x

/-- Every `i_{V,V}` is Σ-cofibrant (it is the identification `X_V ∧ S⁰ ≅ X_V`). -/
theorem sigmaCofibrant_self {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {A : IndexingSet U} (X : Prespectrum.{_, 0} A) (V : A) (h : V.1 ≤ V.1) (T : Type)
    [TopologicalSpace T] (t₀ : T) (f : C(X.space V, T))
    (H : C((X.space V × OnePoint ↥(V.1 ⊓ V.1ᗮ)) × I, T))
    (hw : ∀ p t, (p.1 = X.base V ∨ p.2 = ∞) → H (p, t) = t₀)
    (h0 : ∀ p, H (p, 0) = f (X.structureMap V V h p)) :
    ∃ H' : C(X.space V × I, T), (∀ y, H' (y, 0) = f y) ∧ (∀ t, H' (X.base V, t) = t₀) ∧
      ∀ p t, H' (X.structureMap V V h p, t) = H (p, t) := by
  refine ⟨H.comp ⟨fun q => ((q.1, OnePoint.some 0), q.2), by fun_prop⟩, fun y => ?_,
    fun t => hw _ t (Or.inl rfl), fun p t => ?_⟩
  · exact (h0 _).trans (congrArg f (structureMap_self_some X V h y 0))
  · obtain ⟨x, a⟩ := p
    induction a using OnePoint.rec with
    | infty =>
      change H ((X.structureMap V V h (x, ∞), OnePoint.some 0), t) = H ((x, ∞), t)
      rw [X.structureMap_infty, hw (X.base V, OnePoint.some 0) t (Or.inl rfl),
        hw (x, ∞) t (Or.inr rfl)]
    | coe c =>
      change H ((X.structureMap V V h (x, OnePoint.some c), OnePoint.some 0), t) =
        H ((x, OnePoint.some c), t)
      rw [structureMap_self_some, eq_zero_of_mem_inf_orthogonal V.1 c]

/-- The shift desuspension `F_ℝ S⁰` on the universe `ℝ` (indexing set of all its subspaces):
`X_V = {b : Bool // V = 0 → b = true}`, i.e. `X_0 = *` and `X_ℝ = S⁰ = Bool` (base `true`);
`i_{ℝ,ℝ}` is `S⁰ ∧ S⁰ ≅ S⁰` and `i_{0,ℝ}`, `i_{0,0}` are the maps out of the point. -/
def shiftDesuspension : Prespectrum.{0, 0} realIndexing where
  space V := {b : Bool // V.1 = ⊥ → b = true}
  base _ := ⟨true, fun _ => rfl⟩
  structureMap V W h :=
    ⟨fun p => ⟨p.2.elim true fun _ => p.1.1, fun hW => by
      obtain ⟨x, a⟩ := p
      induction a using OnePoint.rec with
      | infty => rfl
      | coe c => exact x.2 (le_bot_iff.1 (hW ▸ h))⟩, by
      by_cases hV : V.1 = ⊥
      · refine (continuous_const (y := (⟨true, fun _ => rfl⟩ :
          {b : Bool // W.1 = ⊥ → b = true}))).congr fun p => Subtype.ext ?_
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty => exact (rfl : true = true)
        | coe c => exact (x.2 hV).symm
      · have hV' : V.1 = ⊤ := (Ideal.eq_bot_or_top V.1).resolve_left hV
        have : Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
          rw [hV', Submodule.top_orthogonal_eq_bot, inf_bot_eq]
          infer_instance
        have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
        exact continuous_of_discreteTopology⟩
  structureMap_base V W h a := by
    refine Subtype.ext ?_
    induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The levels of `F_ℝ S⁰` are discrete. -/
instance (V : realIndexing) : DiscreteTopology (shiftDesuspension.space V) :=
  inferInstanceAs (DiscreteTopology {b : Bool // V.1 = ⊥ → b = true})

/-- The shift desuspension `F_ℝ S⁰` is an LEC prespectrum: `i_{0,ℝ}` is the inclusion of the
basepoint of `S⁰` (a based cofibration), `i_{V,V}` is `X_V ∧ S⁰ ≅ X_V`, and the levels are
discrete. -/
theorem shiftDesuspension_isLEC : shiftDesuspension.IsLEC where
  sigmaCofibrant V W h T _ t₀ f H hf hw h0 := by
    by_cases hV : V.1 = ⊥
    · have hpt : ∀ p, shiftDesuspension.structureMap V W h p = shiftDesuspension.base W := by
        rintro ⟨x, a⟩
        refine Subtype.ext ?_
        induction a using OnePoint.rec with
        | infty => rfl
        | coe c => exact x.2 hV
      refine ⟨f.comp ContinuousMap.fst, fun _ => rfl, fun _ => hf, fun p t => ?_⟩
      change f (shiftDesuspension.structureMap V W h p) = H (p, t)
      rw [hpt, hf]
      exact (hw p t (Or.inl (Subtype.ext (p.1.2 hV)))).symm
    · have hV' : V.1 = ⊤ := (Ideal.eq_bot_or_top V.1).resolve_left hV
      obtain rfl : V = W := Subtype.ext (le_antisymm h (hV' ▸ le_top))
      exact sigmaCofibrant_self _ V h T t₀ f H hw h0
  locallyEquiconnected _ := locallyEquiconnectedSpace_of_discrete _

/-- The shift desuspension `F_ℝ S⁰` is a CW prespectrum: LEC, and each level (`*`, `S⁰`) is a
discrete, hence Hausdorff CW, space. -/
theorem shiftDesuspension_isCW : shiftDesuspension.IsCW :=
  ⟨shiftDesuspension_isLEC, fun V => ⟨shiftDesuspension.space V, inferInstance, inferInstance,
    ⟨Topology.CWComplex.OfDiscreteClosed ⟨inferInstance⟩ isClosed_univ⟩,
    ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩⟩

/-- `i_{0,ℝ}` of `F_ℝ S⁰` is not onto: `X_ℝ = S⁰` has the non-base point `false`. -/
theorem shiftDesuspension_false_mem (V : realIndexing) (hV : V.1 ≠ ⊥) :
    ∃ x : shiftDesuspension.space V, x ≠ shiftDesuspension.base V :=
  ⟨⟨false, fun h => absurd h hV⟩, fun h => Bool.noConfusion (congrArg Subtype.val h)⟩

/-- The unit frame `c ↦ c e₀` in `J(ℝ, ℓ²)`, `ℓ² = ℓ²(ℕ, ℝ)`: a point of the Stiefel space of
1-frames in `ℓ²`. -/
def unitFrame : LinearIsometrySpace ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  ⟨{ toLinearMap := LinearMap.toSpanSingleton ℝ _ (lp.single 2 0 1)
     norm_map' := fun c => by
       simp [norm_smul, lp.norm_single (by norm_num : (0 : ENNReal) < 2)] }⟩

/-- `unitFrame` sends `1` to the basis vector `e₀`. -/
theorem unitFrame_one : unitFrame 1 = lp.single 2 0 1 := one_smul ℝ _

end HT.Witnesses.AlgebraicTopology.Spectrum.LEC

end

