import Canon.Lemmas.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.FactorizationHomology.FramedOperad

/-!
# Translates and disjoint unions of framing graphs

A framing graph in `ℝ^r × ℝ^n` may be read in a larger `ℝ^r' × ℝ^n` and translated in the new
coordinates, and framing graphs in disjoint open sets together form a framing graph.

## Main results

* `FactorizationHomology.IsFramingGraphIn.translate`, `isFramingGraphIn_iUnion`.
-/

open Topology Set HigherBord
open scoped ContDiff

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The inclusion `toInf` is additive. -/
theorem toInf_map_add (r : ℕ) (p q : (Fin r → ℝ) × (Fin n → ℝ)) :
    toInf r n (p + q) = toInf r n p + toInf r n q := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases h : i < r <;> simp [toInf, extendZero, h]

/-- A set of triples is the framing graph of a framed submanifold of `ℝ^r × ℝ^n`, for the
given `r`. -/
def IsFramingGraphIn (r : ℕ) (G : FrGraph n) : Prop :=
  ∃ (M : Set ((Fin r → ℝ) × (Fin n → ℝ)))
    (φ : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ)),
    IsSubmanifold n M ∧
    IsHomeomorph (fun p : {p : M × ((Fin r → ℝ) × (Fin n → ℝ)) //
        p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin n → ℝ))} =>
      ((p.1.1, φ p.1.1 ⟨p.1.2, p.2⟩) : M × (Fin n → ℝ))) ∧
    G = {g | ∃ (y : M) (u : tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ))),
      g = (toInf r n y, toInf r n u, φ y u)}

theorem IsFramingGraphIn.isFramingGraph {r : ℕ} {G : FrGraph n} (h : IsFramingGraphIn r G) :
    IsFramingGraph G :=
  ⟨r, h⟩

/-- A framing graph in `ℝ^r × ℝ^n`, translated by a vector of `ℝ^r'` whose first `r` coordinates
vanish, is a framing graph in `ℝ^r' × ℝ^n`. -/
theorem IsFramingGraphIn.translate {r r' : ℕ} {G : FrGraph n} (h : IsFramingGraphIn r G)
    (hr : r ≤ r') (W : Fin r' → ℝ) (hW : ∀ i : Fin r', (i : ℕ) < r → W i = 0) :
    IsFramingGraphIn r' ((fun g => (g.1 + toInf r' n (W, 0), g.2)) '' G) := by
  obtain ⟨M, φ, hM, hφ, rfl⟩ := h
  let π := padCLM r' r n
  let σ := padCLM r r' n
  let W' : (Fin r' → ℝ) × (Fin n → ℝ) := (W, 0)
  have hπσ : ∀ x, π (σ x) = x := fun x => Prod.ext (funext fun i => by
    simp [π, σ, padCLM, i.2.trans_le hr]) rfl
  have hσhi : ∀ x, ∀ i : Fin r', r ≤ (i : ℕ) → (σ x).1 i = 0 := fun x i hi => by
    simp [σ, padCLM, not_lt.2 hi]
  have hπW : π W' = 0 := Prod.ext (funext fun i => by
    simp [π, W', padCLM, i.2.trans_le hr, hW]) rfl
  have hdec : ∀ p : (Fin r' → ℝ) × (Fin n → ℝ),
      (∀ i : Fin r', r ≤ (i : ℕ) → p.1 i = W i) → σ (π p) + W' = p := fun p hp =>
    Prod.ext (funext fun i => by
      by_cases hi : (i : ℕ) < r
      · simp [π, σ, W', padCLM, hi, hW i hi]
      · simp [π, σ, W', padCLM, hi, hp i (not_lt.1 hi)]) (by simp [π, σ, W', padCLM])
  have hdec₀ : ∀ v : (Fin r' → ℝ) × (Fin n → ℝ),
      (∀ i : Fin r', r ≤ (i : ℕ) → v.1 i = 0) → σ (π v) = v := fun v hv =>
    Prod.ext (funext fun i => by
      by_cases hi : (i : ℕ) < r
      · simp [π, σ, padCLM, hi]
      · simp [π, σ, padCLM, hi, hv i (not_lt.1 hi)]) (by simp [π, σ, padCLM])
  let M' : Set ((Fin r' → ℝ) × (Fin n → ℝ)) :=
    {p | π p ∈ M ∧ ∀ i : Fin r', r ≤ (i : ℕ) → p.1 i = W i}
  have hM' : ∀ p ∈ M', ∃ (c : ℕ) (F : (Fin r' → ℝ) × (Fin n → ℝ) → Fin c → ℝ),
      c + n = Module.finrank ℝ ((Fin r' → ℝ) × (Fin n → ℝ)) ∧ IsLocalEquation M' p F ∧
        ∀ v, fderiv ℝ F p v = 0 ↔
          π v ∈ tangentSpace M (π p) ∧ ∀ i : Fin r', r ≤ (i : ℕ) → v.1 i = 0 := by
    intro p hp
    obtain ⟨c, F, hc, hF⟩ := hM (π p) hp.1
    have hsmooth := hF.1
    let tl : Fin (r' - r) → Fin r' := fun a => ⟨r + a, by omega⟩
    let F' : (Fin r' → ℝ) × (Fin n → ℝ) → Fin (c + (r' - r)) → ℝ := fun z =>
      Fin.addCases (fun i => F (π z) i) (fun a => z.1 (tl a) - W (tl a))
    let L : ((Fin r' → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (c + (r' - r)) → ℝ) :=
      ContinuousLinearMap.pi (Fin.addCases
        (fun i => (ContinuousLinearMap.proj i).comp ((fderiv ℝ F (π p)).comp π))
        (fun a => (ContinuousLinearMap.proj (tl a)).comp (ContinuousLinearMap.fst ℝ _ _)))
    have hsm : ContDiff ℝ ∞ F' := contDiff_pi.2 fun i => by
      induction i using Fin.addCases with
      | left i =>
        simp only [F', Fin.addCases_left]
        exact ((contDiff_apply ℝ ℝ i).comp hsmooth).comp π.contDiff
      | right a =>
        simp only [F', Fin.addCases_right]
        exact ((contDiff_apply ℝ ℝ (tl a)).comp contDiff_fst).sub contDiff_const
    have hd : HasFDerivAt F' L p := hasFDerivAt_pi'.2 fun i => by
      induction i using Fin.addCases with
      | left i =>
        simp only [F', L, ContinuousLinearMap.proj_pi, Fin.addCases_left]
        exact ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt).comp p
          (((hsmooth.differentiable (by simp)) (π p)).hasFDerivAt.comp p π.hasFDerivAt)
      | right a =>
        simp only [F', L, ContinuousLinearMap.proj_pi, Fin.addCases_right]
        exact (((ContinuousLinearMap.proj (R := ℝ) (tl a)).comp
          (ContinuousLinearMap.fst ℝ _ (Fin n → ℝ))).hasFDerivAt (x := p)).sub_const _
    have hLl : ∀ v i, L v (Fin.castAdd _ i) = fderiv ℝ F (π p) (π v) i := fun v i => by
      simp [L, ContinuousLinearMap.pi_apply]
    have hLr : ∀ v a, L v (Fin.natAdd _ a) = v.1 (tl a) := fun v a => by
      simp [L, ContinuousLinearMap.pi_apply]
    have htl : ∀ i : Fin r', r ≤ (i : ℕ) → ∃ a, tl a = i := fun i hi =>
      ⟨⟨(i : ℕ) - r, by omega⟩, Fin.ext (show r + ((i : ℕ) - r) = i by omega)⟩
    refine ⟨c + (r' - r), F', ?_, ⟨hsm, ?_, ?_⟩, fun v => ?_⟩
    · simp only [Module.finrank_prod, Module.finrank_fin_fun] at hc ⊢
      omega
    · rw [hd.fderiv]
      intro b
      obtain ⟨e, he⟩ := hF.2.1 fun i => b (Fin.castAdd _ i)
      let v : (Fin r' → ℝ) × (Fin n → ℝ) := (fun i => if hi : (i : ℕ) < r then e.1 ⟨i, hi⟩ else
        b (Fin.natAdd c ⟨(i : ℕ) - r, by omega⟩), e.2)
      have hv : π v = e := Prod.ext (funext fun i => by
        simp [π, v, padCLM, i.2.trans_le hr]) rfl
      refine ⟨v, funext fun i => ?_⟩
      induction i using Fin.addCases with
      | left i => rw [hLl, hv, he]
      | right a =>
        rw [hLr]
        simp [v, tl, Nat.not_lt.2 (Nat.le_add_right r (a : ℕ))]
    · obtain ⟨U, hU, hpU, hMU⟩ := hF.2.2
      refine ⟨π ⁻¹' U, hU.preimage π.continuous, hpU, Set.ext fun z => ?_⟩
      constructor
      · rintro ⟨⟨hz, hzW⟩, hzU⟩
        refine ⟨funext fun i => ?_, hzU⟩
        induction i using Fin.addCases with
        | left i =>
          simp only [F', Fin.addCases_left]
          exact congrFun ((Set.ext_iff.1 hMU _).1 ⟨hz, hzU⟩).1 i
        | right a =>
          simp only [F', Fin.addCases_right, Pi.zero_apply]
          rw [hzW _ (Nat.le_add_right r (a : ℕ)), sub_self]
      · rintro ⟨hz, hzU⟩
        refine ⟨⟨((Set.ext_iff.1 hMU _).2 ⟨funext fun i => ?_, hzU⟩).1, fun i hi => ?_⟩, hzU⟩
        · simpa [F'] using congrFun (show F' z = 0 from hz) (Fin.castAdd _ i)
        · obtain ⟨a, rfl⟩ := htl i hi
          simpa [F', sub_eq_zero] using congrFun (show F' z = 0 from hz) (Fin.natAdd _ a)
    · rw [hd.fderiv, tangentSpace_eq_ker hF hp.1, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe]
      constructor
      · intro h
        refine ⟨funext fun i => (hLl v i).symm.trans (congrFun h _), fun i hi => ?_⟩
        obtain ⟨a, rfl⟩ := htl i hi
        exact (hLr v a).symm.trans (congrFun h _)
      · rintro ⟨h, h'⟩
        funext i
        induction i using Fin.addCases with
        | left i => exact (hLl v i).trans (congrFun h i)
        | right a => exact (hLr v a).trans (h' _ (Nat.le_add_right r (a : ℕ)))
  have hT : ∀ p ∈ M', ∀ v, v ∈ tangentSpace M' p ↔
      π v ∈ tangentSpace M (π p) ∧ ∀ i : Fin r', r ≤ (i : ℕ) → v.1 i = 0 := by
    intro p hp v
    obtain ⟨c, F, -, hF, hker⟩ := hM' p hp
    rw [tangentSpace_eq_ker hF hp, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hker]
  have hA : ∀ y ∈ M, σ y + W' ∈ M' := fun y hy =>
    ⟨by rw [map_add, hπσ, hπW, add_zero]; exact hy, fun i hi => by simp [hσhi y i hi, W']⟩
  have hσT : ∀ (p : M') (u : (Fin r → ℝ) × (Fin n → ℝ)),
      u ∈ tangentSpace M (π p) → σ u ∈ tangentSpace M' (p : (Fin r' → ℝ) × (Fin n → ℝ)) :=
    fun p u hu => (hT p p.2 _).2 ⟨by rw [hπσ]; exact hu, hσhi u⟩
  let τ : ∀ p : M', tangentSpace M' (p : (Fin r' → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ]
      tangentSpace M (π p) := fun p =>
    { toFun := fun v => ⟨π v, ((hT p p.2 v).1 v.2).1⟩
      invFun := fun u => ⟨σ u, hσT p u u.2⟩
      left_inv := fun v => Subtype.ext (hdec₀ v ((hT p p.2 v).1 v.2).2)
      right_inv := fun u => Subtype.ext (hπσ u)
      map_add' := fun a b => Subtype.ext (map_add π _ _)
      map_smul' := fun a b => Subtype.ext (map_smul π _ _) }
  let φ' : ∀ p : M', tangentSpace M' (p : (Fin r' → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
    fun p => (τ p).trans (φ ⟨π p, p.2.1⟩)
  have hφcongr : ∀ (y y' : M) (u : tangentSpace M (y : (Fin r → ℝ) × (Fin n → ℝ)))
      (u' : tangentSpace M (y' : (Fin r → ℝ) × (Fin n → ℝ))),
      (y : (Fin r → ℝ) × (Fin n → ℝ)) = y' → (u : (Fin r → ℝ) × (Fin n → ℝ)) = u' →
        φ y u = φ y' u' := by
    intro y y' u u' hy hu
    obtain rfl := Subtype.ext hy
    exact congrArg (φ y) (Subtype.ext hu)
  refine ⟨M', φ', fun p hp => (hM' p hp).imp fun c => fun ⟨F, hc, hF, _⟩ => ⟨F, hc, hF⟩, ?_, ?_⟩
  · let k : M' ≃ₜ M :=
      { toFun := fun p => ⟨π p, p.2.1⟩
        invFun := fun y => ⟨σ y + W', hA y y.2⟩
        left_inv := fun p => Subtype.ext (hdec p p.2.2)
        right_inv := fun y => Subtype.ext (by simp [hπσ, hπW])
        continuous_toFun := (π.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((σ.continuous.comp continuous_subtype_val).add continuous_const).subtype_mk _ }
    let T : {p : M' × ((Fin r' → ℝ) × (Fin n → ℝ)) //
          p.2 ∈ tangentSpace M' (p.1 : (Fin r' → ℝ) × (Fin n → ℝ))} ≃ₜ
        {p : M × ((Fin r → ℝ) × (Fin n → ℝ)) //
          p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin n → ℝ))} :=
      { toFun := fun p => ⟨(k p.1.1, π p.1.2), ((hT _ p.1.1.2 _).1 p.2).1⟩
        invFun := fun q => ⟨(k.symm q.1.1, σ q.1.2), hσT (k.symm q.1.1) _ (by
          rw [show π (k.symm q.1.1 : (Fin r' → ℝ) × (Fin n → ℝ)) = q.1.1 from
            congrArg Subtype.val (k.apply_symm_apply q.1.1)]
          exact q.2)⟩
        left_inv := fun p => Subtype.ext (Prod.ext (k.symm_apply_apply _)
          (hdec₀ _ ((hT _ p.1.1.2 _).1 p.2).2))
        right_inv := fun q => Subtype.ext (Prod.ext (k.apply_symm_apply _) (hπσ _))
        continuous_toFun := ((k.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (π.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
        continuous_invFun :=
          ((k.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (σ.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
    have hcomp := (k.symm.prodCongr (Homeomorph.refl (Fin n → ℝ))).isHomeomorph.comp
      (hφ.comp T.isHomeomorph)
    convert hcomp using 1
    funext p
    exact Prod.ext (k.symm_apply_apply p.1.1).symm rfl
  · have hsum : ∀ y, toInf r' n (σ y + W') = toInf r n y + toInf r' n (W, 0) := fun y => by
      rw [toInf_map_add, toInf_padCLM hr]
    ext g
    constructor
    · rintro ⟨_, ⟨y, u, rfl⟩, rfl⟩
      let p : M' := ⟨σ y + W', hA y y.2⟩
      have hp : π p = y := by simp [p, hπσ, hπW]
      refine ⟨p, ⟨σ u, hσT p u (by rw [hp]; exact u.2)⟩, ?_⟩
      refine Prod.ext (hsum y).symm (Prod.ext (toInf_padCLM hr _).symm ?_)
      exact hφcongr _ _ _ _ hp.symm (hπσ u).symm
    · rintro ⟨p, v, rfl⟩
      refine ⟨_, ⟨⟨π p, p.2.1⟩, τ p v, rfl⟩, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change toInf r n (π p) + toInf r' n (W, 0) = _
        rw [← hsum, hdec p p.2.2]
      · change toInf r n (π v) = _
        rw [← toInf_padCLM hr]
        exact congrArg _ (hdec₀ v ((hT p p.2 v).1 v.2).2)

/-- Framing graphs in pairwise disjoint open sets of one `ℝ^r × ℝ^n` together form a framing
graph there. -/
theorem isFramingGraphIn_iUnion {ι : Type*} {r : ℕ} (G : ι → FrGraph n)
    (h : ∀ i, IsFramingGraphIn r (G i)) (U : ι → Set ((Fin r → ℝ) × (Fin n → ℝ)))
    (hU : ∀ i, IsOpen (U i)) (hd : ∀ i i', i ≠ i' → Disjoint (U i) (U i'))
    (hsub : ∀ i, ∀ g ∈ G i, ∃ y ∈ U i, g.1 = toInf r n y) :
    IsFramingGraphIn r (⋃ i, G i) := by
  choose M φ hM hφ hG using h
  have hMU : ∀ i, M i ⊆ U i := fun i y hy => by
    obtain ⟨z, hz, hzy⟩ := hsub i _ (by rw [hG i]; exact ⟨⟨y, hy⟩, 0, rfl⟩)
    have hzy' : z = y := (toInf_injective r n hzy).symm
    exact hzy' ▸ hz
  have hinter : ∀ i, (⋃ j, M j) ∩ U i = M i := fun i => Set.ext fun y =>
    ⟨fun ⟨hy, hyU⟩ => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain rfl : j = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hd j i hne) (hMU j hj) hyU
      exact hj, fun hy => ⟨Set.mem_iUnion.2 ⟨i, hy⟩, hMU i hy⟩⟩
  have hT : ∀ i, ∀ y ∈ M i, tangentSpace (⋃ j, M j) y = tangentSpace (M i) y := fun i y hy => by
    rw [← hinter i, tangentSpace_inter_of_isOpen (hU i) (hMU i hy)]
  choose ix hix using fun y : (⋃ j, M j : Set ((Fin r → ℝ) × (Fin n → ℝ))) =>
    Set.mem_iUnion.1 y.2
  let Φ : ∀ y : (⋃ j, M j : Set ((Fin r → ℝ) × (Fin n → ℝ))),
      tangentSpace (⋃ j, M j) (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) := fun y =>
    (LinearEquiv.ofEq _ _ (hT _ _ (hix y))).trans (φ (ix y) ⟨y, hix y⟩)
  have hΦ : ∀ i (y : M i) (u : tangentSpace (M i) (y : (Fin r → ℝ) × (Fin n → ℝ))) hy hu,
      Φ ⟨y, hy⟩ ⟨u, hu⟩ = φ i y u := by
    intro i y u hy hu
    have hi : ix ⟨y, hy⟩ = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hd _ i hne) (hMU _ (hix ⟨y, hy⟩)) (hMU i y.2)
    have key : ∀ j (hj : (y : (Fin r → ℝ) × (Fin n → ℝ)) ∈ M j)
        (hu' : (u : (Fin r → ℝ) × (Fin n → ℝ)) ∈
          tangentSpace (M j) (y : (Fin r → ℝ) × (Fin n → ℝ))), j = i →
          φ j ⟨y, hj⟩ ⟨u, hu'⟩ = φ i y u := by
      rintro j hj hu' rfl
      rfl
    exact key _ (hix ⟨y, hy⟩) _ hi
  refine ⟨⋃ j, M j, Φ, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    obtain ⟨c, F, hc, hF⟩ := hM i y hi
    refine ⟨c, F, hc, hF.congr_inter (hU i) (hMU i hi) ?_⟩
    rw [hinter i, Set.inter_eq_left.2 (hMU i)]
  · let MV : ι → Type _ := fun i => M i × (Fin n → ℝ)
    let TV : ι → Type _ := fun i => {p : M i × ((Fin r → ℝ) × (Fin n → ℝ)) //
      p.2 ∈ tangentSpace (M i) (p.1 : (Fin r → ℝ) × (Fin n → ℝ))}
    let T := {p : (⋃ j, M j : Set ((Fin r → ℝ) × (Fin n → ℝ))) ×
      ((Fin r → ℝ) × (Fin n → ℝ)) //
        p.2 ∈ tangentSpace (⋃ j, M j) (p.1 : (Fin r → ℝ) × (Fin n → ℝ))}
    let a : (Σ i, TV i) → T := fun z => ⟨(⟨z.2.1.1, Set.mem_iUnion.2 ⟨z.1, z.2.1.1.2⟩⟩, z.2.1.2),
      (hT _ _ z.2.1.1.2).symm ▸ z.2.2⟩
    let b : (Σ i, MV i) → (⋃ j, M j : Set ((Fin r → ℝ) × (Fin n → ℝ))) × (Fin n → ℝ) :=
      fun z => (⟨z.2.1, Set.mem_iUnion.2 ⟨z.1, z.2.1.2⟩⟩, z.2.2)
    have hopen : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (q : β → α)
        (_ : IsEmbedding q) (O : Set α), IsOpen O → Set.range q = O → IsOpenMap q := by
      intro α β _ _ q hq O hO hr
      exact hq.isInducing.isOpenMap (hr ▸ hO)
    have ha : IsHomeomorph a := by
      refine ⟨continuous_sigma fun i => ?_, isOpenMap_sigma.2 fun i => ?_, ⟨?_, fun q => ?_⟩⟩
      · exact (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          _).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      · refine hopen _ ?_ {q | (q.1.1 : (Fin r → ℝ) × (Fin n → ℝ)) ∈ U i}
          ((hU i).preimage (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val))) (Set.ext fun q => ⟨?_, fun hq => ?_⟩)
        · refine IsEmbedding.of_comp ?_ (g := fun q : T => ((q.1.1 : (Fin r → ℝ) × (Fin n → ℝ)),
            q.1.2)) ?_ (((IsEmbedding.subtypeVal (p := (· ∈ M i))).prodMap
            (IsEmbedding.id (X := (Fin r → ℝ) × (Fin n → ℝ)))).comp IsEmbedding.subtypeVal)
          · exact (((continuous_subtype_val.comp
              (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
                (continuous_snd.comp continuous_subtype_val)).subtype_mk _
          · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
              (continuous_snd.comp continuous_subtype_val)
        · rintro ⟨z, rfl⟩
          exact hMU i z.1.1.2
        · have hy : (q.1.1 : (Fin r → ℝ) × (Fin n → ℝ)) ∈ M i := hinter i ▸ ⟨q.1.1.2, hq⟩
          exact ⟨⟨(⟨_, hy⟩, q.1.2), hT i _ hy ▸ q.2⟩,
            Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)⟩
      · rintro ⟨i, z⟩ ⟨i', z'⟩ h
        have h1 : (z.1.1 : (Fin r → ℝ) × (Fin n → ℝ)) = z'.1.1 :=
          congrArg (fun q : T => (q.1.1 : (Fin r → ℝ) × (Fin n → ℝ))) h
        obtain rfl : i = i' := by
          by_contra hne
          exact Set.disjoint_left.1 (hd i i' hne) (hMU i z.1.1.2) (h1 ▸ hMU i' z'.1.1.2)
        exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext (Subtype.ext h1)
          (congrArg (fun q : T => q.1.2) h :)))
      · exact ⟨⟨ix q.1.1, ⟨(⟨_, hix q.1.1⟩, q.1.2), hT _ _ (hix q.1.1) ▸ q.2⟩⟩,
          Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)⟩
    have hb : IsHomeomorph b := by
      refine ⟨continuous_sigma fun i => ?_, isOpenMap_sigma.2 fun i => ?_, ⟨?_, fun q => ?_⟩⟩
      · exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
      · refine hopen _ ?_ {q | (q.1 : (Fin r → ℝ) × (Fin n → ℝ)) ∈ U i}
          ((hU i).preimage (continuous_subtype_val.comp continuous_fst))
            (Set.ext fun q => ⟨?_, fun hq => ?_⟩)
        · refine IsEmbedding.of_comp ?_ (g := fun q :
              (⋃ j, M j : Set ((Fin r → ℝ) × (Fin n → ℝ))) × (Fin n → ℝ) =>
              ((q.1 : (Fin r → ℝ) × (Fin n → ℝ)), q.2)) ?_
            (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
          · exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
          · exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
        · rintro ⟨z, rfl⟩
          exact hMU i z.1.2
        · exact ⟨(⟨_, hinter i ▸ ⟨q.1.2, hq⟩⟩, q.2), rfl⟩
      · rintro ⟨i, z⟩ ⟨i', z'⟩ h
        have h1 : (z.1 : (Fin r → ℝ) × (Fin n → ℝ)) = z'.1 :=
          congrArg (fun q => ((Prod.fst q : (⋃ j, M j : Set ((Fin r → ℝ) × (Fin n → ℝ)))) :
            (Fin r → ℝ) × (Fin n → ℝ))) h
        obtain rfl : i = i' := by
          by_contra hne
          exact Set.disjoint_left.1 (hd i i' hne) (hMU i z.1.2) (h1 ▸ hMU i' z'.1.2)
        exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext h1) (congrArg Prod.snd h :))
      · exact ⟨⟨ix q.1, (⟨_, hix q.1⟩, q.2)⟩, rfl⟩
    have hS : IsHomeomorph (Sigma.map (β₁ := TV) (β₂ := MV) id fun i p =>
        ((p.1.1, φ i p.1.1 ⟨p.1.2, p.2⟩) : MV i)) :=
      IsHomeomorph.sigmaMap Function.bijective_id hφ
    let A := ha.homeomorph
    have hcomp := (hb.comp hS).comp A.symm.isHomeomorph
    convert hcomp using 1
    funext q
    obtain ⟨z, rfl⟩ := A.surjective q
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact Prod.ext rfl (hΦ z.1 z.2.1.1 ⟨z.2.1.2, z.2.2⟩ _ _)
  · ext g
    constructor
    · intro hg
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hg
      rw [hG i] at hi
      obtain ⟨y, u, rfl⟩ := hi
      exact ⟨⟨y, Set.mem_iUnion.2 ⟨i, y.2⟩⟩, ⟨u, (hT i y y.2).symm ▸ u.2⟩,
        Prod.ext rfl (Prod.ext rfl (hΦ i y u _ _).symm)⟩
    · rintro ⟨y, u, rfl⟩
      refine Set.mem_iUnion.2 ⟨ix y, ?_⟩
      rw [hG (ix y)]
      exact ⟨⟨y, hix y⟩, ⟨u, hT _ _ (hix y) ▸ u.2⟩, rfl⟩

end FactorizationHomology
