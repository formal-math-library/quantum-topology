import Canon.CobordismProgram.Submanifolds.Proofs.Confined
import Canon.CobordismProgram.Submanifolds.Proofs.Pullback

/-!
# Translations of families of submanifolds

Members are translated with their values unchanged.  A family translated by a continuous function
of the parameter is a family; a translation which is defined on an open set of parameters and
pushes the members out of every bounded region towards its complement extends by empty members.

## Main definitions

* `CobordismProgram.Submanifolds.translate`: the translated member.

## Main results

* `CobordismProgram.Submanifolds.IsFamily.translate`: translations of families.
* `CobordismProgram.Submanifolds.IsFamily.translate_extend`: translations to infinity.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E}

/-- The member translated by `c`. -/
def translate (c : E) (μ : Member D) : Member D := fun e ↦ μ (e - c)

/-- Translation by zero changes nothing. -/
theorem translate_zero (μ : Member D) : translate 0 μ = μ :=
  funext fun e ↦ by rw [translate, sub_zero]

/-- The points of a translated member. -/
theorem carrier_translate (c : E) (μ : Member D) :
    carrier (translate c μ) = (fun e ↦ e - c) ⁻¹' carrier μ :=
  rfl

/-- The empty member translates to itself. -/
theorem translate_emptyMember (c : E) : translate c (emptyMember D) = emptyMember D :=
  rfl

variable {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']

/-- A function of the parameter alone is smooth along fibres. -/
theorem isSmoothAlongFibres_param {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : P → F} {O : Set P} (hc : ContinuousOn c O) :
    IsSmoothAlongFibres (fun q : E × P ↦ c q.2) (univ ×ˢ O) := by
  refine ⟨fun q _ ↦ contDiffAt_const (c := c q.2), fun i ↦ ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · refine (((continuousMultilinearCurryFin0 ℝ E F).symm.continuous).comp_continuousOn
      (hc.comp continuous_snd.continuousOn fun q hq ↦ hq.2)).congr fun q _ ↦ ?_
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  · exact continuousOn_const.congr fun q _ ↦
      congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) hi (c q.2) (E := E)) q.1

variable [FiniteDimensional ℝ E] {d : ℕ} {v : P → Member D}

/-- A translated family over an open set of parameters. -/
theorem IsFamily.translate_isFamilyOn (hv : IsFamily D d univ v) {f : P' → P} (hf : Continuous f)
    {O : Set P'} (hO : IsOpen O) {c : P' → E} (hc : ContinuousOn c O) {v' : P' → Member D}
    (hv' : ∀ s ∈ O, v' s = Submanifolds.translate (c s) (v (f s))) :
    IsFamilyOn D d (univ ×ˢ O) v' := by
  have hg : IsSmoothAlongFibres (fun q : E × P' ↦ q.1 + (-c q.2)) (univ ×ˢ O) :=
    (IsSmoothAlongFibres.of_contDiff (g := fun e : E ↦ e) contDiff_id).add
      (isSmoothAlongFibres_param hc.neg)
  have hd : ∀ q : E × P',
      fibreDeriv (fun q : E × P' ↦ q.1 + (-c q.2)) q = ContinuousLinearMap.id ℝ E :=
    fun q ↦ ((hasFDerivAt_id q.1).add_const (-c q.2)).fderiv
  refine (hv.isFamilyOn isOpen_univ fun _ _ ↦ ⟨trivial, trivial⟩).pullback isOpen_univ
    (isOpen_univ.prod hO) hf hg (fun q _ ↦ by rw [hd]; exact Function.bijective_id)
    (mapsTo_univ _ _) fun q hq ↦ ?_
  rw [hv' q.2 hq.2, pullValue, hd]
  have h : (ContinuousLinearMap.id ℝ E).inverse = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ E)
  rw [h, funext D.map_id, ← sub_eq_add_neg]
  exact (congrFun Option.map_id _).symm

/-- A family translated continuously in the parameter is a family. -/
theorem IsFamily.translate (hv : IsFamily D d univ v) (c : C(P, E)) :
    IsFamily D d univ fun s ↦ Submanifolds.translate (c s) (v s) :=
  IsFamily.of_isFamilyOn (fun _ ↦ subset_univ _) fun _ _ _ ↦
    ⟨univ ×ˢ univ, isOpen_univ.prod isOpen_univ, ⟨trivial, trivial⟩,
      hv.translate_isFamilyOn continuous_id isOpen_univ c.continuous.continuousOn fun _ _ ↦ rfl⟩

/-- Translations over an open set of parameters which push the members away from every point
towards the complement extend by empty members. -/
theorem IsFamily.translate_extend (hv : IsFamily D d univ v) {f : P' → P} (hf : Continuous f)
    {O : Set P'} (hO : IsOpen O) {c : P' → E} (hc : ContinuousOn c O) {v' : P' → Member D}
    (hv' : ∀ s ∈ O, v' s = Submanifolds.translate (c s) (v (f s)))
    (hout : ∀ s ∉ O, v' s = emptyMember D)
    (hesc : ∀ e, ∀ s ∉ O, ∀ᶠ q in 𝓝 (e, s), q.2 ∈ O → q.1 - c q.2 ∉ carrier (v (f q.2))) :
    IsFamily D d univ v' := by
  refine IsFamily.of_isFamilyOn (fun _ ↦ subset_univ _) fun e _ s ↦ ?_
  by_cases hs : s ∈ O
  · exact ⟨univ ×ˢ O, isOpen_univ.prod hO, ⟨trivial, hs⟩, hv.translate_isFamilyOn hf hO hc hv'⟩
  obtain ⟨W, hW, hWo, heW⟩ := eventually_nhds_iff.1 (hesc e s hs)
  refine ⟨W, hWo, heW, ((IsFamily.empty (D := D) (d := d) (U := univ) (P := P')).isFamilyOn hWo
    fun _ _ ↦ ⟨trivial, trivial⟩).congr hWo subset_rfl fun q hq ↦ ?_⟩
  by_cases hq' : q.2 ∈ O
  · rw [hv' q.2 hq']
    exact eq_none_of_notMem (hW q hq hq')
  · rw [hout q.2 hq']

end CobordismProgram.Submanifolds
