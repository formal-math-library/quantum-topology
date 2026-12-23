import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.ConjugationContinuity

/-!
# Coinduced 𝕃-spectra

For a compact group `G` and an `𝕃`-prespectrum `X` the spaces `C(G, X_V)` form an `𝕃`-prespectrum
again: `G` acts by translation, and a linear isometry `f` acts at `k` as its conjugate `k f k⁻¹`. It
is a spectrum if `X` is one. Evaluation at `1` is a nonequivariant map to `X`.

## Main definitions

* `ComplementaryLemmas.GLPrespectrum.coinduced`
* `ComplementaryLemmas.GLPrespectrum.coinducedEval`

## Main results

* `ComplementaryLemmas.GLPrespectrum.isSpectrum_coinduced`
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

section Action

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- The action of the group on the complement of `V` in `W`. -/
def actComplement (V W : 𝒰.indexingSet) (g : G) (a : ↥(W.1 ⊓ V.1ᗮ)) : ↥(W.1 ⊓ V.1ᗮ) :=
  ⟨𝒰.act g a, W.2.2 g _ a.2.1, (Submodule.mem_orthogonal V.1 _).2 fun v hv => by
    have e : v = 𝒰.act g (𝒰.act g⁻¹ v) := by
      simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
    rw [e, LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_right_of_mem_orthogonal (V.2.2 g⁻¹ v hv) a.2.2⟩

/-- The action on the sphere of a complement is jointly continuous. -/
theorem continuous_map_actComplement (V W : 𝒰.indexingSet) :
    Continuous fun q : G × OnePoint ↥(W.1 ⊓ V.1ᗮ) =>
      OnePoint.map (actComplement 𝒰 V W q.1) q.2 := by
  have := W.2.1
  refine OnePoint.continuous_map_uncurry ?_ fun s _ hs => ?_
  · exact ((isTameAction_act 𝒰).continuous_norm.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall 0
    refine ⟨Metric.closedBall 0 r, Metric.isClosed_closedBall, isCompact_closedBall 0 r,
      fun g x hx => ?_⟩
    have := mem_closedBall_zero_iff.1 (hr hx)
    exact mem_closedBall_zero_iff.2 (((𝒰.act g).norm_map x).symm.le.trans this)

variable {𝒰} {V W : 𝒰.indexingSet}

/-- The identity acts trivially on the sphere of a complement. -/
theorem map_actComplement_one (x : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    OnePoint.map (actComplement 𝒰 V W 1) x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (Subtype.ext (by simp only [actComplement, map_one]; rfl))

/-- The action on the sphere of a complement is associative. -/
theorem map_actComplement_mul (g h : G) (x : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    OnePoint.map (actComplement 𝒰 V W (g * h)) x =
      OnePoint.map (actComplement 𝒰 V W g) (OnePoint.map (actComplement 𝒰 V W h) x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (Subtype.ext (by simp only [actComplement, map_mul]; rfl))

namespace ThomPoint

/-- The conjugate of a translation. -/
theorem conj_translation (h : V.1 ≤ W.1) (a : ↥(W.1 ⊓ V.1ᗮ)) (g : G) :
    (translation h a).conj 𝒰.act 𝒰.act V.2.2 W.2.2 g = translation h (actComplement 𝒰 V W g a) := by
  refine ThomPoint.ext (fun x => ?_) rfl
  change 𝒰.act g (𝒰.act g⁻¹ x) = x
  simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]

end ThomPoint

end Action

namespace GLPrespectrum

variable {𝒰} (X : GLPrespectrum 𝒰)

/-- The conjugates of linear isometries act continuously on continuous families of points. -/
theorem continuous_isom_conj (V W : 𝒰.indexingSet) {K : Set (LinearIsometrySpace U U)}
    (hK : IsCompact K) :
    Continuous fun q : (OnePoint {p : ThomPoint V.1 W.1 // p.isometry ∈ K} × C(G, X.space V)) × G =>
      q.1.1.elim (X.base W) fun p =>
        X.isom (p.1.conj 𝒰.act 𝒰.act V.2.2 W.2.2 q.2) (q.1.2 q.2) := by
  have := V.2.1
  have := W.2.1
  obtain ⟨K', hK', h, hc⟩ := exists_isCompact_conj (isTameAction_act 𝒰) (isTameAction_act 𝒰) V.2.2
    W.2.2 hK
  refine ((X.continuous_isom V W K' hK').comp ((hc.comp (continuous_snd.prodMk
    (continuous_fst.comp continuous_fst))).prodMk (ContinuousEval.continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).congr fun q => ?_
  obtain ⟨⟨p, s⟩, k⟩ := q
  induction p using OnePoint.rec <;> rfl

/-- The coinduced `𝕃`-prespectrum `C(G, X)`. The group acts by translation, and a linear isometry
acts at `k` as its conjugate under `k`. -/
def coinduced : GLPrespectrum 𝒰 where
  space V := C(G, X.space V)
  base V := .const G (X.base V)
  structureMap V W h := .curry ⟨fun q : (C(G, X.space V) × OnePoint ↥(W.1 ⊓ V.1ᗮ)) × G =>
      X.structureMap V W h (q.1.1 q.2, OnePoint.map (actComplement 𝒰 V W q.2) q.1.2),
    (X.structureMap V W h).continuous.comp ((ContinuousEval.continuous_eval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        ((continuous_map_actComplement 𝒰 V W).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))⟩
  structureMap_base V W h a := ContinuousMap.ext fun k => X.structureMap_base V W h _
  structureMap_infty V W h s := ContinuousMap.ext fun k => X.structureMap_infty V W h _
  structureMap_self V s := ContinuousMap.ext fun k => by
    refine Eq.trans ?_ (X.structureMap_self V (s k))
    exact congrArg (fun a => X.structureMap V V le_rfl (s k, OnePoint.some a))
      (Subtype.ext (map_zero (𝒰.act k)))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ s a b := ContinuousMap.ext fun k => by
    refine (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ (s k) _ _).trans ?_
    exact congrArg (fun a => X.structureMap V₁ V₃ (h₁₂.trans h₂₃) (s k, OnePoint.some a))
      (Subtype.ext (map_add (𝒰.act k) _ _).symm)
  act V g s := s.comp ⟨fun k => k * g, continuous_mul_const g⟩
  continuous_act V := ContinuousMap.continuous_of_continuous_uncurry _
    (ContinuousEval.continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_fst.comp continuous_fst))))
  act_one V s := ContinuousMap.ext fun k => congrArg s (mul_one k)
  act_mul V g h s := ContinuousMap.ext fun k => congrArg s (mul_assoc k g h).symm
  act_base V g := rfl
  structureMap_act V W h g s a b hb := ContinuousMap.ext fun k =>
    congrArg (fun a => X.structureMap V W h (s (k * g), OnePoint.some a)) (Subtype.ext (by
      change 𝒰.act k b = 𝒰.act (k * g) a
      rw [hb, map_mul]
      rfl))
  isom {V W} p s := ⟨fun k => X.isom (p.conj 𝒰.act 𝒰.act V.2.2 W.2.2 k) (s k), by
    let z : OnePoint {q : ThomPoint V.1 W.1 // q.isometry ∈ ({p.isometry} : Set _)} :=
      .some ⟨p, rfl⟩
    exact (X.continuous_isom_conj V W isCompact_singleton).comp
      ((continuous_const (y := (z, s))).prodMk continuous_id)⟩
  isom_base p := ContinuousMap.ext fun k => X.isom_base _
  isom_translation h a s := ContinuousMap.ext fun k =>
    (congrArg (fun p => X.isom p (s k)) (ThomPoint.conj_translation h a k)).trans
      (X.isom_translation h _ (s k))
  isom_comp q p s := ContinuousMap.ext fun k =>
    (congrArg (fun p => X.isom p (s k)) (ThomPoint.conj_comp k q p)).trans (X.isom_comp _ _ (s k))
  isom_conj g p s := ContinuousMap.ext fun k =>
    congrArg (fun p => X.isom p (s (k * g))) (ThomPoint.conj_mul k g p).symm
  continuous_isom V W K hK := ContinuousMap.continuous_of_continuous_uncurry _
    ((X.continuous_isom_conj V W hK).congr fun q => by
      obtain ⟨⟨p, s⟩, k⟩ := q
      induction p using OnePoint.rec <;> rfl)

/-- Evaluation at `1`, a nonequivariant map. -/
def coinducedEval : X.coinduced ⟶ X where
  toHom :=
    { map := fun V => ⟨fun s : C(G, X.space V) => s 1,
        continuous_eval_const (F := C(G, X.space V)) 1⟩
      map_base := fun _ => rfl
      map_structureMap := fun V W h q =>
        congrArg (fun a => X.structureMap V W h ((show C(G, X.space V) from q.1) 1, a))
          (map_actComplement_one q.2) }
  map_isom p s := congrArg (fun p => X.isom p ((show C(G, X.space _) from s) 1)) p.conj_one

/-- The coinduced `𝕃`-prespectrum of a spectrum is a spectrum. -/
theorem isSpectrum_coinduced (hX : Prespectrum.IsSpectrum X.toPrespectrum) :
    Prespectrum.IsSpectrum X.coinduced.toPrespectrum := by
  intro V W h
  have := W.2.1
  let S := OnePoint ↥(W.1 ⊓ V.1ᗮ)
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : S) (X.base W) := (hX V W h).homeomorph
  let T := ContinuousMap.BasedMap (∞ : S) (ContinuousMap.const G (X.base W))
  have hb : Continuous fun q : (T × G) × S =>
      q.1.1.1 (OnePoint.map (actComplement 𝒰 V W q.1.2⁻¹) q.2) q.1.2 :=
    ContinuousEval.continuous_eval.comp ((ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_map_actComplement 𝒰 V W).comp
          ((continuous_snd.comp continuous_fst).inv.prodMk continuous_snd)))).prodMk
            (continuous_snd.comp continuous_fst))
  let b (q : T × G) : ContinuousMap.BasedMap (∞ : S) (X.base W) :=
    ⟨ContinuousMap.curry ⟨_, hb⟩ q, congrArg (fun s : C(G, X.space W) => s q.2) q.1.2⟩
  have hbc : Continuous b := (ContinuousMap.curry ⟨_, hb⟩).continuous.subtype_mk _
  let i : C(T, C(G, X.space V)) :=
    ContinuousMap.curry ⟨fun q => e.symm (b q), e.symm.continuous.comp hbc⟩
  refine isHomeomorph_iff_exists_inverse.2 ⟨?_, i, ?_, ?_, i.continuous⟩
  · exact (ContinuousMap.curry _).continuous.subtype_mk _
  · intro s
    refine ContinuousMap.ext fun k =>
      e.symm_apply_eq.2 (Subtype.ext (ContinuousMap.ext fun a => ?_))
    refine congrArg (fun a => X.structureMap V W h ((show C(G, X.space V) from s) k, a)) ?_
    rw [← map_actComplement_mul, mul_inv_cancel, map_actComplement_one]
  · intro t
    refine Subtype.ext (ContinuousMap.ext fun a => ContinuousMap.ext fun k => ?_)
    refine (congrArg (fun f : ContinuousMap.BasedMap (∞ : S) (X.base W) =>
      f.1 (OnePoint.map (actComplement 𝒰 V W k) a)) (e.apply_symm_apply (b (t, k)))).trans ?_
    refine congrArg (fun a => (show C(G, X.space W) from t.1 a) k) ?_
    rw [← map_actComplement_mul, inv_mul_cancel, map_actComplement_one]

end GLPrespectrum

end ComplementaryLemmas
