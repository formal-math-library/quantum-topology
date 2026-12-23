import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Universal

/-!
# Function spectra along a single isometry

For a single linear isometry `Uⁿ⁺¹ → U` the values of the points of a function spectrum lie in fixed
levels, and continuity is continuity of maps to these levels.

## Main results

* `ComplementaryLemmas.FunctionSpectrum.exists_section_const`: continuous maps to a level are sections.
* `ComplementaryLemmas.FunctionSpectrum.continuous_const_iff`: a map from a compact Hausdorff space to a
  level of the function spectrum is continuous when its values are.
-/

universe u v w

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (imageLevel piLevel)

noncomputable section

namespace ComplementaryLemmas.FunctionSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A continuous map to a level is continuous on the Thom spaces of trivial bundles. -/
theorem continuous_elim_const {P : Type w} [TopologicalSpace P] [CompactSpace P]
    {Y : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
    {A W : (IndexingSet.univ : IndexingSet U)} (hW : P → A.1 ≤ W.1) {y : P → Y.space A}
    (hy : Continuous y) : Continuous fun q : OnePoint {p : P × W.1 // (p.2 : U) ∈ A.1ᗮ} =>
      q.elim (Y.base W) fun p => Y.structureMap A W (hW p.1.1)
        (y p.1.1, OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩) := by
  let B := {p : P × W.1 // (p.2 : U) ∈ A.1ᗮ}
  obtain hP | ⟨⟨p₀⟩⟩ := isEmpty_or_nonempty P
  · refine continuous_of_const fun p q => ?_
    induction p using OnePoint.rec with
    | infty => induction q using OnePoint.rec with
      | infty => rfl
      | coe q => exact hP.elim q.1.1
    | coe p => exact hP.elim p.1.1
  let j : B ≃ₜ P × ↥(W.1 ⊓ A.1ᗮ) :=
    { toFun := fun b => (b.1.1, ⟨b.1.2, b.1.2.2, b.2⟩)
      invFun := fun r => ⟨(r.1, ⟨r.2, r.2.2.1⟩), r.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc : Continuous fun b => (j b).2 := continuous_snd.comp j.continuous
  have hj : Continuous (OnePoint.map fun b => (j b).2) :=
    OnePoint.continuous_map hc ((Filter.hasBasis_coclosedCompact.tendsto_iff
      Filter.hasBasis_coclosedCompact).2 fun C hC => ⟨_, ⟨hC.1.preimage hc,
        (j.isCompact_preimage (s := Prod.snd ⁻¹' C)).2
          (Set.univ_prod (t := C) ▸ isCompact_univ.prod hC.2)⟩, fun _ => id⟩)
  let g : C(P × OnePoint B, Y.space W) := ⟨_, (Y.structureMap A W (hW p₀)).continuous.comp
    ((hy.comp continuous_fst).prodMk (hj.comp continuous_snd))⟩
  refine (continuous_elim_graph (continuous_fst.comp continuous_subtype_val) g
    fun p => Y.structureMap_infty _ _ _ _).congr fun q => ?_
  induction q using OnePoint.rec <;> rfl

variable {n : ℕ} {T : Type u} [TopologicalSpace T]
  {g : LinearIsometrySpace (PiLp 2 fun _ : Fin (n + 1) => U) U}
  {X : Fin n → Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  {V : (IndexingSet.univ : IndexingSet U)}

/-- For a single isometry the continuous maps to a level are sections. -/
theorem exists_section_const {τ : Test T X}
    {y : τ.P → Y.obj.space (imageLevel g (levels V τ.V))} (hy : Continuous y) :
    ∃ s : Sec (.const T g) Y τ V, ∀ p, s.eval p = y p :=
  ⟨_, eval_mk (ξ := .const T g) y (continuous_elim_const
    (ThomBundle.map_le_imageSpan ((ContinuousMap.const T g).comp τ.t) _) hy)⟩

/-- For a single isometry a map from a compact Hausdorff space to a level of the function spectrum
is continuous if and only if its values are. -/
theorem continuous_const_iff {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {φ : K → Point (.const T g) X Y V} : Continuous φ ↔ ∀ τ : Test T X,
      Continuous fun r : K × τ.P => (show Y.obj.space (imageLevel g (levels V τ.V)) from
        (φ r.1).val (τ.t r.2) τ.V (τ.x r.2)) := by
  constructor
  · intro h τ
    refine (((evaluation (.const T g) X Y).continuous_map (K × τ.P) (τ.t.comp .snd) (levels V τ.V)
      (imageLevel g (levels V τ.V)) (fun _ => le_rfl)
      ⟨fun r => consPoint (Z := functionObj (.const T g) X Y) (φ r.1) (τ.x r.2),
        continuous_pi (Fin.cases (h.comp continuous_fst) fun i =>
          (continuous_apply i).comp (τ.x.continuous.comp continuous_snd))⟩).comp
        (OnePoint.continuous_coe.comp ((continuous_id.prodMk continuous_const).subtype_mk
          fun _ => zero_mem _ : Continuous fun r : K × τ.P => (⟨(r, 0), zero_mem _⟩ :
            {p : (K × τ.P) × (imageLevel g (levels V τ.V)).1 //
              (p.2 : U) ∈ (imageLevel g (levels V τ.V)).1ᗮ})))).congr fun r => ?_
    exact (Y.obj.structureMap_self _ _).trans (Y.obj.structureMap_self _ _)
  · intro h
    refine continuous_point fun τ => continuous_induced_rng.2
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    let W := ThomBundle.imageSpan ((ContinuousMap.const T g).comp τ.t) (piLevel (levels V τ.V))
    let j : K × ThomBundle.Bundle ((ContinuousMap.const T g).comp τ.t) (piLevel (levels V τ.V)) W ≃ₜ
        {r : (K × τ.P) × W.1 // (r.2 : U) ∈ (imageLevel g (levels V τ.V)).1ᗮ} :=
      { toFun := fun r => ⟨((r.1, r.2.1.1), r.2.1.2), r.2.2⟩
        invFun := fun r => (r.1.1.1, ⟨(r.1.1.2, r.1.2), r.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ((continuous_elim_const (fun r => ThomBundle.map_le_imageSpan
      ((ContinuousMap.const T g).comp τ.t) _ r.2) (h τ)).comp (continuous_pair j)).congr ?_
    rintro ⟨k, q⟩
    refine Eq.trans ?_ (congrFun (thomFun_eval ((φ k).sec τ)) q)
    induction q using OnePoint.rec with
    | infty => rfl
    | coe b =>
      exact congrArg (fun y => Y.obj.structureMap _ W _ (y, OnePoint.some _))
        ((φ k).eval_sec τ b.1.1).symm

end ComplementaryLemmas.FunctionSpectrum
