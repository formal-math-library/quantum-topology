/-
Templates with all jets for a clean curve.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.JetTemplates
import Canon.Lemmas.BareCurves.Path.StandardPath

/-!
# Templates for a clean curve

Small combinations of finitely many fields of endomorphisms move the almost complex structure so
that the linearised equation of a clean curve is onto and has solutions with all first-order jets at
each point of a compact set.

## Main results

* `BareCurves.exists_isTemplate`: there are such fields, and further ones do no harm.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X]

omit [FiniteDimensional ℝ E] in
/-- Combinations of fields are combinations of the fields in a longer list. -/
theorem sum_sum_smul_structureAt {N N' : ℕ} {R : Fin N → EndoField E X}
    {R' : Fin N' → EndoField E X} {ι : Fin N → Fin N'} (hι : ∀ j, R' (ι j) = R j) (c : Fin N → ℝ)
    (x : X) :
    ∑ k, (∑ j with ι j = k, c j) • structureAt (R' k) x = ∑ j, c j • structureAt (R j) x := by
  rw [← Finset.sum_fiberwise _ ι]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← hι j, (Finset.mem_filter.1 hj).2]

/-- The derivative of the moved structures. -/
private theorem hasFDerivAt_movedField {N : ℕ} (R : Fin N → EndoField E X) (J' : EndoField E X)
    (x : X) (w : E) : ∃ D : (Fin N → ℝ) →L[ℝ] E,
      HasFDerivAt (fun c => structureAt (movedField R J' c) x w) D 0 ∧
        ∀ c, D c = (∑ j, c j • structureAt (R j) x) (structureAt J' x w) -
          structureAt J' x ((∑ j, c j • structureAt (R j) x) w) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_conjugateStructure (structureAt J' x)
  let B : (Fin N → ℝ) →L[ℝ] E →L[ℝ] E :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight (structureAt (R j) x)
  have hB (c : Fin N → ℝ) : B c = ∑ j, c j • structureAt (R j) x := by simp [B]
  rw [← B.map_zero] at hD
  have h2 := (hD.comp (0 : Fin N → ℝ) ((hasFDerivAt_const (structureAt J' x) _).prodMk
    B.hasFDerivAt)).clm_apply (hasFDerivAt_const w (0 : Fin N → ℝ))
  simp only [Function.comp_def, hB] at h2
  exact ⟨_, h2, fun c => by simp [hD', hB]⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E] in
/-- Templates have support off smaller sets, too. -/
theorem IsTemplate.mono {N : ℕ} {L L' : Set X} {R : Fin N → EndoField E X} (h : IsTemplate L' R)
    (hL : L ⊆ L') : IsTemplate L R :=
  ⟨h.isSmoothEndoAt, h.exists_support.imp fun _ hC => ⟨hC.1, hC.2.1.mono_right hL, hC.2.2⟩⟩

variable [T2Space X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J' : EndoField E X} {u : BareMap (range i)} {T : Set u.carrier}

/-- **Templates for a clean curve** in the open set `U`: the linearised equation is onto and has
solutions with all jets at the points of a compact set, also together with further templates. -/
theorem exists_isTemplate (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ' : IsAlmostComplexStructure J') (hσ' : σ.IsTamed J') (hu : IsClean E u) (hT : IsCompact T)
    (hT' : T ⊆ (𝓡∂ 2).boundary u.carrier ∨ T ⊆ (𝓡∂ 2).interior u.carrier)
    (hh : u.IsHolomorphic fun _ => J') {U : Set X} (hU : IsOpen U) (huU : ∀ p, u.toFun p ∈ U) :
    ∃ (N : ℕ) (R : Fin N → EndoField E X), IsTemplate (range i ∪ Uᶜ) R ∧
      ∀ (N' : ℕ) (R' : Fin N' → EndoField E X), IsTemplate (range i) R' → range R ⊆ range R' →
        IsOntoFor i (fun c _ => movedField R' J' c) 0 u.toFun ∧
          ∀ p ∈ T, HasJets i (fun c _ => movedField R' J' c) 0 u.toFun {p} := by
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin 1), ∀ p ∈ T, ∀ k, p ∈ (𝓡∂ 2).boundary u.carrier ↔ k ∈ B := by
    rcases hT' with h | h
    · exact ⟨univ, fun p hp k => by simp [h hp]⟩
    · exact ⟨∅, fun p hp k => by simpa using (𝓡∂ 2).compl_boundary.ge (h hp)⟩
  -- the curve passes through each window once
  let C (q : u.carrier) : Set u.carrier := connectedComponent q
  have hC (q) : IsOpen (C q) := BorderedRiemannSurface.isOpen_connectedComponent q
  let W (q : u.carrier) : Set X := (u.toFun '' (C q)ᶜ)ᶜ ∩ U
  have hWu (q) : u.toFun ⁻¹' W q = C q := by
    ext p
    simp [W, hu.2.1.mem_set_image, huU]
  have hqC (q) : q ∈ C q := mem_connectedComponent
  have hW (q) : connectedComponentIn (u.toFun ⁻¹' W q) q = C q := by
    rw [hWu, isPreconnected_connectedComponent.connectedComponentIn (hqC q)]
  obtain ⟨N, q, R, hR, hRj⟩ := exists_templates (P := ℝ) hi (isCompact_univ_pi fun _ : Fin 1 => hT)
    (B := B) (fun Q hQ => ⟨injective_of_subsingleton Q, fun k => hB _ (hQ k trivial) k⟩)
    (fun _ => hJ') (fun _ => .of_forall fun _ => rfl)
    (fun _ _ _ _ h => eq_zero_of_threefoldDeriv_eq hi hσ' h) hh isOpen_univ
    (fun p => ⟨p, mem_connectedComponent, trivial⟩) hc (W := W) fun q _ =>
      ⟨((hC q).isClosed_compl.isCompact.image u.continuous_toFun).isClosed.isOpen_compl.inter hU,
        (hWu q).ge (hqC q), hu.2.1.injOn⟩
  choose K hK hKW hRK using fun j => (hR j).2.2
  refine ⟨N, R, ⟨fun j => (hR j).2.1, ⋃ j, K j, isCompact_iUnion hK,
    disjoint_iUnion_left.2 fun j => disjoint_left.2 fun x hx =>
      not_or.2 ⟨(hKW j hx).2, not_not.2 (hKW j hx).1.2⟩,
      fun j x hx => hRK j x fun h => hx (mem_iUnion.2 ⟨j, h⟩)⟩, fun N' R' hR' hRR => ?_⟩
  choose ι hι using fun j => hRR (mem_range_self j)
  -- the equation for the fields `R'` contains that for the fields `R`
  have key (c : ℝ × (Fin N → ℝ)) (ζ : u.carrier → E) (p b) :
      sheetEquation (fun c _ => movedField R' J' c) 0 u.toFun (fun k => ∑ j with ι j = k, c.2 j) ζ
        p b =
      sheetEquation (fun (e : ℝ × (Fin N → ℝ)) _ => movedField R J' e.2) 0 u.toFun c ζ p b := by
    simp only [sheetEquation, movedField_zero, Prod.snd_zero]
    obtain ⟨D, hD, hDc⟩ := hasFDerivAt_movedField R J' (u.toFun p) (curveDeriv u.toFun p (turn b))
    obtain ⟨D', hD', hDc'⟩ :=
      hasFDerivAt_movedField R' J' (u.toFun p) (curveDeriv u.toFun p (turn b))
    have h3 : fderiv ℝ (fun e : ℝ × (Fin N → ℝ) => structureAt (movedField R J' e.2) (u.toFun p)
        (curveDeriv u.toFun p (turn b))) 0 c = D c.2 :=
      congrArg (fun L : ℝ × (Fin N → ℝ) →L[ℝ] E => L c)
        ((show HasFDerivAt _ D (0 : ℝ × (Fin N → ℝ)).2 from hD).comp _ hasFDerivAt_snd).fderiv
    rw [h3, hD'.fderiv, hDc, hDc', sum_sum_smul_structureAt hι]
  obtain ⟨-, ho, hj⟩ := hRj (fun _ _ => 1) (fun j p hp => by
    rw [hW, indicator_of_mem ((hWu _).le hp), Pi.one_apply]) (fun _ _ => J') rfl
      ⟨fun _ => isSmoothFamily_const hJ' 0, fun _ => .of_forall fun _ => rfl⟩
  simp only [mul_one] at ho hj
  replace ho : IsOntoFor i (fun (e : ℝ × (Fin N → ℝ)) _ => movedField R J' e.2) 0 u.toFun := ho
  refine ⟨fun f hf hfJ => ?_, fun p hp ξ hξ hξp => ?_⟩
  · obtain ⟨c, ξ, hξ, h⟩ := ho f hf fun p b => by
      simpa only [movedField_zero, Prod.snd_zero] using hfJ p b
    exact ⟨_, ξ, hξ, fun p b => (key c ξ p b).trans (h p b)⟩
  · have h := hj (fun _ => p) fun _ _ => hp
    simp only [range_const] at h
    replace h : HasJets i (fun (e : ℝ × (Fin N → ℝ)) _ => movedField R J' e.2) 0 u.toFun {p} := h
    obtain ⟨c, ζ, hζ, h1, h2⟩ := h ξ hξ (by simpa only [movedField_zero, Prod.snd_zero] using hξp)
    exact ⟨_, ζ, hζ, fun p b => (key c ζ p b).trans (h1 p b), h2⟩

end BareCurves
