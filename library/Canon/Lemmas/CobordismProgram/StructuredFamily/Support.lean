/-
Structured families supported in finitely many coordinates.
-/
import Canon.Lemmas.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.SignedCount

/-!
# Structured families supported in finitely many coordinates

A structured family uses finitely many coordinates near each parameter.  When all its points have
vanishing coordinates from an index `n` on, the vertical vectors have too, so the local families
live in `ℝ^n` and glue to one family with one bundle map there.  Over a compact set of parameters
the coordinates of a structured family are always supported below some index.

## Main results

* `HigherBord.IsSubmersiveOnAt.comap_range`: a submanifold inside the range of an injective linear
  map is a submanifold of its source.
* `CobordismProgram.IsStructuredFamily.exists_isFamily_of_support`: a family supported below `n`
  is the graph of one family with a bundle map in every `ℝ^r`, `r ≥ n`.
* `CobordismProgram.IsStructuredFamily.exists_support_of_isCompact`: over a compact set of
  parameters a family is supported below some index.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A submanifold contained in the range of a linear map with a left inverse is a submanifold of
its source, submersed in the same way. -/
theorem IsSubmersiveOnAt.comap_range {d : ℕ} {M : Set E} (j : E' →L[ℝ] E) (L : E →L[ℝ] E')
    (hLj : ∀ y, L (j y) = y) (hM : ∀ e ∈ M, j (L e) = e) {G : Type*} [AddCommGroup G]
    [Module ℝ G] {p : E →ₗ[ℝ] G} {T : Submodule ℝ G} {x : E'}
    (h : IsSubmersiveOnAt d M p T (j x)) :
    IsSubmersiveOnAt d (j ⁻¹' M) (p.comp (j : E' →ₗ[ℝ] E)) T x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
  set D := fderiv ℝ F (j x)
  set Kr : Submodule ℝ E := LinearMap.ker (D : E →ₗ[ℝ] Fin c → ℝ)
  -- tangent vectors lie in the range
  have hKj : ∀ v ∈ Kr, j (L v) = v := by
    intro v hv
    obtain ⟨ε, hε, γ, -, hγM, h0, hγ⟩ :=
      hF.isLocalDefiningSubmersion.exists_smooth_curve hxM (by simpa [Kr, D] using hv)
    have h1 : HasDerivAt (fun τ => j (L (γ τ))) (j (L v)) 0 :=
      j.hasFDerivAt.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 hγ)
    exact h1.unique (hγ.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (neg_lt_zero.2 hε) hε) fun τ hτ => hM _ (hγM τ hτ)))
  -- the values of the derivative on the range
  set Im : Submodule ℝ (Fin c → ℝ) :=
    LinearMap.range ((D.comp j : E' →L[ℝ] Fin c → ℝ) : E' →ₗ[ℝ] Fin c → ℝ)
  set c' := Module.finrank ℝ Im
  obtain ⟨Cp, hCp⟩ := Im.exists_isCompl
  let Q : (Fin c → ℝ) →L[ℝ] (Fin c' → ℝ) := LinearMap.toContinuousLinearMap
    ((Module.finBasis ℝ Im).equivFun.toLinearMap ∘ₗ Im.projectionOnto Cp hCp)
  have hQ : ∀ y : E', Q (D (j y)) = 0 → D (j y) = 0 := by
    intro y hy
    have hmem : D (j y) ∈ Im := ⟨y, rfl⟩
    have h1 : (Im.projectionOnto Cp hCp) (D (j y)) = 0 :=
      (Module.finBasis ℝ Im).equivFun.injective (hy.trans (map_zero _).symm)
    have h2 := Submodule.projectionOnto_apply_left hCp (⟨_, hmem⟩ : Im)
    exact congrArg Subtype.val (h2.symm.trans h1)
  have hQs : ∀ a, ∃ y, Q (D (j y)) = a := by
    intro a
    obtain ⟨y, hy⟩ := ((Module.finBasis ℝ Im).equivFun.symm a).2
    refine ⟨y, ?_⟩
    have h2 := Submodule.projectionOnto_apply_left hCp ((Module.finBasis ℝ Im).equivFun.symm a)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hy
    show (Module.finBasis ℝ Im).equivFun (Im.projectionOnto Cp hCp (D (j y))) = a
    rw [hy, h2, LinearEquiv.apply_symm_apply]
  -- a projection onto the tangent space
  obtain ⟨Cq, hCq⟩ := Kr.exists_isCompl
  let P : E →L[ℝ] Kr := LinearMap.toContinuousLinearMap (Kr.projectionOnto Cq hCq)
  have hP : ∀ v : Kr, P v = v := fun v => Submodule.projectionOnto_apply_left hCq v
  have hbij : Function.Bijective (D.prod P) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun ⟨a, g⟩ => ?_⟩
    · have h1 : D v = 0 := congrArg Prod.fst hv
      have h2 : P v = 0 := congrArg Prod.snd hv
      have hvK : v ∈ Kr := h1
      exact congrArg Subtype.val ((hP ⟨v, hvK⟩).symm.trans h2)
    · obtain ⟨e, he⟩ := hF.2.1 a
      refine ⟨e + ((g - P e : Kr) : E), Prod.ext ?_ ?_⟩
      · show D (e + ((g - P e : Kr) : E)) = a
        rw [map_add, show D ((g - P e : Kr) : E) = 0 from (g - P e : Kr).2, add_zero]
        exact he
      · show P (e + ((g - P e : Kr) : E)) = g
        rw [map_add, hP, add_sub_cancel]
  let Φ : E' → (Fin c' → ℝ) × Kr := fun y => (Q (F (j y)), P (j y))
  let D' : E' →L[ℝ] (Fin c' → ℝ) × Kr := (Q.comp (D.comp j)).prod (P.comp j)
  have hbij' : Function.Bijective D' := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun ⟨a, g⟩ => ?_⟩
    · have h1 : D (j v) = 0 := hQ v (congrArg Prod.fst hv)
      have h2 : j v = 0 :=
        (injective_iff_map_eq_zero _).1 hbij.1 (j v)
          (Prod.ext h1 (congrArg Prod.snd hv :))
      rw [← hLj v, h2, map_zero]
    · obtain ⟨v, hv⟩ := hQs a
      set w : Kr := g - P (j v) with hw
      refine ⟨v + L w, Prod.ext ?_ ?_⟩
      · show Q (D (j (v + L w))) = a
        rw [map_add, hKj _ w.2, map_add, show D (w : E) = 0 from w.2, add_zero, hv]
      · show P (j (v + L w)) = g
        rw [map_add, hKj _ w.2, map_add, hP, hw, add_sub_cancel]
  have hFs : ContDiff ℝ ∞ fun y => Q (F (j y)) := Q.contDiff.comp (hF.1.comp j.contDiff)
  have hd : HasFDerivAt (fun y => Q (F (j y))) (Q.comp (D.comp j)) x :=
    Q.hasFDerivAt.comp x ((hF.1.differentiable (by simp) _).hasFDerivAt.comp x j.hasFDerivAt)
  have hΦs : ContDiffAt ℝ 1 Φ x :=
    ((hFs.of_le (by simp)).prodMk (P.comp j).contDiff).contDiffAt
  let A := ContinuousLinearEquiv.ofBijective D'
    (LinearMap.ker_eq_bot.2 hbij'.1) (LinearMap.range_eq_top.2 hbij'.2)
  have hΦ' : HasFDerivAt Φ (A : E' →L[ℝ] (Fin c' → ℝ) × Kr) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd.prodMk (P.comp j).hasFDerivAt
  let e := hΦs.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hxe : x ∈ e.source := hΦs.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  obtain ⟨V, B, ψ, hV, hxV, hB, hxB, hψx, hψd, hψ, hψV, -⟩ := hF.exists_graph hxM P hbij
  have hF0 : ∀ e' ∈ V ∩ M, e' = ψ (P e') := fun e' he' => ((hψV e' ⟨he'.2, he'.1⟩).2).symm
  obtain ⟨-, -, U, hU, hxU, hMU⟩ := id hF
  have hMF : ∀ e' ∈ M, e' ∈ U → F e' = 0 := fun e' h1 h2 =>
    ((Set.ext_iff.1 hMU e').1 ⟨h1, h2⟩).1
  have hψc : ContinuousAt (fun y => ψ (P (j y))) x :=
    ContinuousAt.comp' (g := ψ) (hψd.continuousOn.continuousAt (hB.mem_nhds hxB))
      (P.comp j).continuous.continuousAt
  have hev : ∀ᶠ y in 𝓝 x, P (j y) ∈ B ∧ ψ (P (j y)) ∈ U ∧ L (ψ (P (j y))) ∈ e.source ∧
      y ∈ e.source ∧ j y ∈ U := by
    refine ((P.comp j).continuous.continuousAt.eventually (hB.mem_nhds hxB)).and
      ((hψc.eventually (hU.mem_nhds (show ψ (P (j x)) ∈ U by rw [hψx]; exact hxU))).and
        (((L.continuous.continuousAt.comp hψc).eventually (e.open_source.mem_nhds
          (show L (ψ (P (j x))) ∈ e.source by rw [hψx, hLj]; exact hxe))).and
          (Filter.Eventually.and (show ∀ᶠ y in 𝓝 x, y ∈ e.source from e.open_source.mem_nhds hxe)
            (j.continuous.continuousAt.eventually (hU.mem_nhds hxU)))))
  obtain ⟨W, hWev, hW, hxW⟩ := _root_.mem_nhds_iff.1 hev
  refine ⟨hxM, c', fun y => Q (F (j y)), ?_, ⟨hFs, ?_, W, hW, hxW, ?_⟩, ?_, ?_⟩
  · have h1 := (LinearEquiv.ofBijective (D.prod P).toLinearMap hbij).finrank_eq
    have h2 := (LinearEquiv.ofBijective D'.toLinearMap hbij').finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
    omega
  · intro a
    obtain ⟨v, hv⟩ := hQs a
    exact ⟨v, by rw [hd.fderiv]; exact hv⟩
  · ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
    intro hy
    obtain ⟨hyB, hyU, hyes, hye, hyjU⟩ := hWev hy
    constructor
    · intro hyM
      rw [hMF _ hyM hyjU, map_zero]
    · intro hy0
      obtain ⟨⟨hψM, -⟩, hPψ⟩ := hψ _ hyB
      have hjψ : j (L (ψ (P (j y)))) = ψ (P (j y)) := hM _ hψM
      have he : e (L (ψ (P (j y)))) = e y := by
        show Φ (L (ψ (P (j y)))) = Φ y
        simp only [Φ, hjψ, hy0, hPψ, hMF _ hψM hyU, map_zero]
      have := e.injOn hyes hye he
      rw [← this, hjψ]
      exact hψM
  · intro v hv
    rw [hd.fderiv] at hv
    exact hmaps _ (hQ v hv)
  · intro w hw
    obtain ⟨v, hv, hpv⟩ := hT w hw
    have hvj : j (L v) = v := hKj v hv
    refine ⟨L v, ?_, ?_⟩
    · rw [hd.fderiv]
      show Q (D (j (L v))) = 0
      rw [hvj, show D v = 0 from hv, map_zero]
    · show p (j (L v)) = w
      rw [hvj, hpv]

end HigherBord

namespace CobordismProgram

open Bundle HigherBord

variable {r k l m d : ℕ} {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  {Ω : Set ((Fin k → ℝ) × ExtSimplex l)} {G : Set (GraphInf F E k l)} {n : ℕ}

/-- The points under `G` have no coordinates from `n` on. -/
def IsSupportedBelow (n : ℕ) (G : Set (GraphInf F E k l)) : Prop :=
  ∀ z ∈ G, ∀ i, n ≤ i → z.1.1.1 i = 0

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- Support below an index passes to larger indices and smaller sets. -/
theorem IsSupportedBelow.mono {G' : Set (GraphInf F E k l)} {n' : ℕ} (h : IsSupportedBelow n G)
    (hn : n ≤ n') (hG : G' ⊆ G) : IsSupportedBelow n' G' :=
  fun z hz i hi => h z (hG hz) i (hn.trans hi)

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- A union is supported below the larger index. -/
theorem IsSupportedBelow.union {G' : Set (GraphInf F E k l)} {n' : ℕ} (h : IsSupportedBelow n G)
    (h' : IsSupportedBelow n' G') : IsSupportedBelow (max n n') (G ∪ G') :=
  fun z hz i hi => hz.elim (fun hz => h z hz i ((le_max_left _ _).trans hi))
    fun hz => h' z hz i ((le_max_right _ _).trans hi)

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- Support below an index passes to pullbacks along maps of parameters. -/
theorem IsSupportedBelow.reparam (h : IsSupportedBelow n G)
    (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) :
    IsSupportedBelow n (reparamGraph P hP ⁻¹' G) :=
  fun z hz i hi => h (reparamGraph P hP z) hz i hi

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- The graph of a family in `ℝ^r` is supported below `r`. -/
theorem isSupportedBelow_bundleGraph {M : Set (Total r k l)}
    (f : verticalBundle M → TotalSpace F E) : IsSupportedBelow r (bundleGraph f) := by
  rintro z ⟨q, rfl⟩ i hi
  exact dif_neg (Nat.not_lt.2 hi)

namespace IsStructuredFamily

/-- A family in `ℝ^(r+1)` with vanishing last coordinate comes from one in `ℝ^r`. -/
theorem exists_destabilize {M : Set (Total (r + 1) k l)} {f : verticalBundle M → TotalSpace F E}
    (hM : IsFamily d Ω M) (hf : IsBundleMap F M f) (hz : ∀ x ∈ M, x.1 (Fin.last r) = 0) :
    ∃ (M' : Set (Total r k l)) (f' : verticalBundle M' → TotalSpace F E),
      IsFamily d Ω M' ∧ IsBundleMap F M' f' ∧ bundleGraph f' = bundleGraph f := by
  set M₀ : Set (Total r k l) := {y | ((Fin.snoc y.1 0 : Fin (r + 1) → ℝ), y.2) ∈ M}
  have hdrop : ∀ y : Total r k l,
      Total.dropLast ((Fin.snoc y.1 0 : Fin (r + 1) → ℝ), y.2) = y := fun y =>
    Prod.ext (funext fun i => by simp [Total.dropLast]) rfl
  have hsnoc : ∀ x : Total (r + 1) k l, x.1 (Fin.last r) = 0 →
      ((Fin.snoc x.dropLast.1 0 : Fin (r + 1) → ℝ), x.dropLast.2) = x := fun x hx =>
    Prod.ext (funext fun i => Fin.lastCases (by simp [hx]) (fun i => by simp [Total.dropLast]) i)
      rfl
  have hMeq : M = {x : Total (r + 1) k l | x.dropLast ∈ M₀ ∧ x.1 (Fin.last r) = 0} := by
    ext x
    refine ⟨fun hx => ⟨?_, hz x hx⟩, fun hx => hsnoc x hx.2 ▸ hx.1⟩
    show _ ∈ M
    rw [hsnoc x (hz x hx)]
    exact hx
  let j : Ambient r k l →L[ℝ] Ambient (r + 1) k l := LinearMap.toContinuousLinearMap
    { toFun := fun e => (Fin.snoc e.1 0, e.2)
      map_add' := fun e e' => Prod.ext (funext fun i => Fin.lastCases (by simp)
        (fun i => by simp) i) rfl
      map_smul' := fun c e => Prod.ext (funext fun i => Fin.lastCases (by simp)
        (fun i => by simp) i) rfl }
  have hjx : ∀ y : Total r k l,
      j y.toAmbient = Total.toAmbient ((Fin.snoc y.1 0 : Fin (r + 1) → ℝ), y.2) := fun _ => rfl
  have hM₀ : IsFamily d Ω M₀ := by
    refine ⟨fun y hy => hM.mem_domain _ hy, fun K hK hKc => ?_, fun y hy => ?_⟩
    · have e : M₀ ∩ Prod.snd ⁻¹' K = Total.dropLast '' (M ∩ Prod.snd ⁻¹' K) := by
        ext y
        constructor
        · rintro ⟨hy, hyK⟩
          exact ⟨_, ⟨hy, hyK⟩, hdrop y⟩
        · rintro ⟨x, ⟨hx, hxK⟩, rfl⟩
          exact ⟨by show _ ∈ M; rw [hsnoc x (hz x hx)]; exact hx, hxK⟩
      rw [e]
      exact (hM.isCompact_inter K hK hKc).image Total.continuous_dropLast
    · have e : Total.toAmbient '' M₀ = j ⁻¹' (Total.toAmbient '' M) := by
        ext e
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨_, hy, (hjx y).symm⟩
        · rintro ⟨x, hx, hxe⟩
          refine ⟨x.dropLast, ?_, ?_⟩
          · show _ ∈ M
            rw [hsnoc x (hz x hx)]
            exact hx
          · refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd hxe :)
            have h1 : x.1 i.castSucc = (Fin.snoc e.1 0 : Fin (r + 1) → ℝ) i.castSucc :=
              congrFun (congrArg Prod.fst hxe) i.castSucc
            simpa [Total.toAmbient, Total.dropLast] using h1
      rw [e]
      have hs := hM.submersion _ hy
      rw [← hjx] at hs
      refine (show simplexProj r k l =
        (simplexProj (r + 1) k l).comp (j : Ambient r k l →ₗ[ℝ] Ambient (r + 1) k l) from rfl) ▸
        hs.comap_range j (Ambient.dropLast r k l) (fun e => ?_) (fun e he => ?_)
      · exact Prod.ext (funext fun i => by simp [j, Ambient.dropLast]) rfl
      · obtain ⟨x, hx, rfl⟩ := he
        show j x.dropLast.toAmbient = _
        rw [hjx, hsnoc x (hz x hx)]
  clear_value M₀
  subst hMeq
  have hmem : ∀ (y : Total r k l) (v : (Fin r → ℝ) × (Fin k → ℝ)), y ∈ M₀ →
      v ∈ verticalSpace M₀ y →
      ((((Fin.snoc y.1 0 : Fin (r + 1) → ℝ), y.2), ((Fin.snoc v.1 0 : Fin (r + 1) → ℝ), v.2)) :
        Total (r + 1) k l × ((Fin (r + 1) → ℝ) × (Fin k → ℝ))) ∈
        verticalBundle {x : Total (r + 1) k l | x.dropLast ∈ M₀ ∧ x.1 (Fin.last r) = 0} := by
    intro y v hy hv
    have h1 : Total.dropLast ((Fin.snoc y.1 0 : Fin (r + 1) → ℝ), y.2) ∈ M₀ ∧
        (Fin.snoc y.1 0 : Fin (r + 1) → ℝ) (Fin.last r) = 0 := ⟨(hdrop y).symm ▸ hy, by simp⟩
    refine ⟨h1, (hM₀.mem_verticalSpace_stabilize h1 _).2 ⟨?_, by simp⟩⟩
    rw [hdrop]
    simpa using hv
  let φ : verticalBundle M₀ →
      verticalBundle {x : Total (r + 1) k l | x.dropLast ∈ M₀ ∧ x.1 (Fin.last r) = 0} :=
    fun q => ⟨_, hmem q.1.1 q.1.2 q.2.1 q.2.2⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (Continuous.finSnoc (A := fun _ => ℝ)
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)) continuous_const).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    · exact (Continuous.finSnoc (A := fun _ => ℝ)
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) continuous_const).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  obtain ⟨hfc, hL⟩ := hf
  refine ⟨M₀, f ∘ φ, hM₀, ⟨hfc.comp hφ, fun x => ?_⟩, ?_⟩
  · have hx : Total.dropLast ((Fin.snoc x.1.1 0 : Fin (r + 1) → ℝ), x.1.2) ∈ M₀ ∧
        (Fin.snoc x.1.1 0 : Fin (r + 1) → ℝ) (Fin.last r) = 0 := ⟨(hdrop _).symm ▸ x.2, by simp⟩
    obtain ⟨b, L, hLb⟩ := hL ⟨_, hx⟩
    let T : verticalSpace M₀ x.1 ≃ₗ[ℝ]
        verticalSpace {y : Total (r + 1) k l | y.dropLast ∈ M₀ ∧ y.1 (Fin.last r) = 0}
          ((Fin.snoc x.1.1 0 : Fin (r + 1) → ℝ), x.1.2) :=
      { toFun := fun v => ⟨((Fin.snoc v.1.1 0 : Fin (r + 1) → ℝ), v.1.2),
          (hmem x.1 v.1 x.2 v.2).2⟩
        map_add' := fun v w => Subtype.ext (Prod.ext (funext fun i => Fin.lastCases (by simp)
          (fun i => by simp) i) rfl)
        map_smul' := fun c v => Subtype.ext (Prod.ext (funext fun i => Fin.lastCases (by simp)
          (fun i => by simp) i) rfl)
        invFun := fun w => ⟨(fun i => w.1.1 i.castSucc, w.1.2),
          by simpa only [hdrop] using ((hM₀.mem_verticalSpace_stabilize hx w.1).1 w.2).1⟩
        left_inv := fun v => Subtype.ext (Prod.ext (funext fun i => by simp) rfl)
        right_inv := fun w => Subtype.ext (Prod.ext (funext fun i => Fin.lastCases
          (by simpa using ((hM₀.mem_verticalSpace_stabilize hx w.1).1 w.2).2.symm)
          (fun i => by simp) i) rfl) }
    exact ⟨b, T.trans L, fun v => hLb (T v)⟩
  · have hs : ∀ v : Fin r → ℝ, extendZero (r + 1) (Fin.snoc v 0) = extendZero r v := fun v => by
      rw [extendZero_succ _ (by simp)]
      exact congrArg (extendZero r) (funext fun i => by simp)
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨φ q, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext (hs _) rfl) (Prod.ext (hs _) rfl)) ?_
      rfl
    · rintro ⟨q, rfl⟩
      have hv := (hM₀.mem_verticalSpace_stabilize q.2.1 q.1.2).1 q.2.2
      refine ⟨⟨(q.1.1.dropLast, (fun i => q.1.2.1 i.castSucc, q.1.2.2)), q.2.1.1, hv.1⟩, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext (extendZero_succ _ q.2.1.2).symm rfl)
        (Prod.ext (extendZero_succ _ hv.2).symm rfl)) ?_
      exact congrArg f (Subtype.ext (Prod.ext (hsnoc _ q.2.1.2)
        (Prod.ext (funext fun i => Fin.lastCases (by simp [φ, hv.2]) (fun i => by simp [φ]) i) rfl)))

/-- A family supported below `n` is one in `ℝ^n`. -/
theorem exists_isFamily_eq {M : Set (Total r k l)} {f : verticalBundle M → TotalSpace F E}
    (hM : IsFamily d Ω M) (hf : IsBundleMap F M f) (hn : IsSupportedBelow n (bundleGraph f)) :
    ∃ (M' : Set (Total n k l)) (f' : verticalBundle M' → TotalSpace F E),
      IsFamily d Ω M' ∧ IsBundleMap F M' f' ∧ bundleGraph f' = bundleGraph f := by
  obtain ⟨M₁, f₁, hM₁, hf₁, e₁⟩ := exists_isFamily_ge hM hf _ (le_max_right n r)
  rw [← e₁] at hn ⊢
  clear e₁ hM hf f M
  have hns : n ≤ max n r := le_max_left _ _
  generalize max n r = s at M₁ f₁ hns
  induction s, hns using Nat.le_induction with
  | base => exact ⟨M₁, f₁, hM₁, hf₁, rfl⟩
  | succ s hs ih =>
    obtain ⟨M₂, f₂, hM₂, hf₂, e₂⟩ := exists_destabilize hM₁ hf₁ fun x hx => by
      have h := hn _ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩ s hs
      simpa [Total.toInf, extendZero, Fin.last] using h
    rw [← e₂] at hn ⊢
    obtain ⟨M₃, f₃, hM₃, hf₃, e₃⟩ := ih M₂ f₂ hn hM₂ hf₂
    exact ⟨M₃, f₃, hM₃, hf₃, e₃⟩

/-- **A structured family supported below `n` is one family with a bundle map in `ℝ^n`.** -/
theorem exists_isFamily_of_support (h : IsStructuredFamily F E d Ω G) (hΩ : IsOpen Ω)
    (hn : IsSupportedBelow n G) :
    ∃ (M : Set (Total n k l)) (f : verticalBundle M → TotalSpace F E),
      IsFamily d Ω M ∧ IsBundleMap F M f ∧ bundleGraph f = G := by
  have onU : ∀ K : Set (ExtSimplex l), IsCompact K → ∃ U : Set (ExtSimplex l), IsOpen U ∧ K ⊆ U ∧
      ∃ (M : Set (Total n k l)) (f : verticalBundle M → TotalSpace F E),
        IsFamily d (Ω ∩ Prod.snd ⁻¹' U) M ∧ IsBundleMap F M f ∧
          bundleGraph f = G ∩ {z | z.1.1.2.2 ∈ U} := fun K hK => by
    obtain ⟨U, hU, hKU, r, M, f, hM, hf, e⟩ := h.exists_of_isCompact hΩ hK
    obtain ⟨M', f', hM', hf', e'⟩ := exists_isFamily_eq hM hf
      (e.symm ▸ hn.mono le_rfl inter_subset_left)
    exact ⟨U, hU, hKU, M', f', hM', hf', e'.trans e⟩
  choose U hU hsU N g hN hg hgG using fun s => onU {s} isCompact_singleton
  set M : Set (Total n k l) := {x | x.toInf ∈ (fun z : GraphInf F E k l => z.1.1) '' G}
  have hI : ∀ (V : Set (ExtSimplex l)) (N : Set (Total n k l))
      (g : verticalBundle N → TotalSpace F E), bundleGraph g = G ∩ {z | z.1.1.2.2 ∈ V} →
      M ∩ Prod.snd ⁻¹' (Prod.snd ⁻¹' V) = N := by
    intro V N g e
    ext x
    rw [← Total.toInf_injective.mem_set_image (s := N), ← image_bundleGraph g, e]
    constructor
    · rintro ⟨⟨z, hz, hzx⟩, hxV⟩
      have hzV : z.1.1.2.2 = x.2.2 := congrArg (fun w => w.2.2) hzx
      exact ⟨z, ⟨hz, show z.1.1.2.2 ∈ V by rw [hzV]; exact hxV⟩, hzx⟩
    · rintro ⟨z, ⟨hz, hzV⟩, hzx⟩
      have hzx' : z.1.1.2.2 = x.2.2 := congrArg (fun w => w.2.2) hzx
      refine ⟨⟨z, hz, hzx⟩, ?_⟩
      show x.2.2 ∈ V
      rw [← hzx']
      exact hzV
  have hO : ∀ V : Set (ExtSimplex l), IsOpen V →
      IsOpen (Prod.snd ⁻¹' V : Set ((Fin k → ℝ) × ExtSimplex l)) :=
    fun V hV => hV.preimage continuous_snd
  have hmemN : ∀ x ∈ M, x ∈ N x.2.2 := fun x hx => by
    rw [← hI _ _ _ (hgG x.2.2)]
    exact ⟨hx, hsU _ rfl⟩
  have hM : IsFamily d Ω M := by
    refine ⟨fun x hx => ?_, fun K hK hKc => ?_, fun x hx => ?_⟩
    · exact ((hN x.2.2).mem_domain x (hmemN x hx)).1
    · obtain ⟨V, hV, hKV, N', g', hN', -, e'⟩ := onU _ (hKc.image continuous_snd)
      have e : M ∩ Prod.snd ⁻¹' K = N' ∩ Prod.snd ⁻¹' K := by
        rw [← hI V N' g' e']
        ext x
        exact ⟨fun hx => ⟨⟨hx.1, hKV ⟨x.2, hx.2, rfl⟩⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
      rw [e]
      exact hN'.isCompact_inter K (fun q hq => ⟨hK hq, hKV ⟨q, hq, rfl⟩⟩) hKc
    · obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_of_isOpen n (hO _ (hU x.2.2))
      refine ((hN x.2.2).submersion x (hmemN x hx)).congr_inter hWo ((hW x).2 (hsU _ rfl)) ?_
      rw [← hI _ _ _ (hgG x.2.2), image_inter_domain hW, inter_assoc, inter_self]
  have hv : ∀ (s : ExtSimplex l) (x : Total n k l), x ∈ N s →
      verticalSpace M x = verticalSpace (N s) x := fun s x hx => by
    conv_rhs => rw [← hI _ _ _ (hgG s)]
    exact (verticalSpace_inter_domain M (hO _ (hU s))
      ((hN s).mem_domain x hx).2).symm
  have hex : ∀ q : verticalBundle M, ∃ e : TotalSpace F E,
      ((q.1.1.toInf, (extendZero n q.1.2.1, q.1.2.2)), e) ∈ G := fun q =>
    ⟨_, ((Set.ext_iff.1 (hgG q.1.1.2.2) _).1
      ⟨⟨q.1, hmemN _ q.2.1, hv _ _ (hmemN _ q.2.1) ▸ q.2.2⟩, rfl⟩).1⟩
  choose f hf using hex
  have hfg : ∀ s (q : verticalBundle M) (hx : q.1.1 ∈ N s),
      f q = g s ⟨q.1, hx, hv s _ hx ▸ q.2.2⟩ := fun s q hx => by
    refine (bundleGraph_apply (q := ⟨q.1, hx, hv s _ hx ▸ q.2.2⟩) ?_).symm
    rw [hgG]
    exact ⟨hf q, ((hN s).mem_domain _ hx).2⟩
  refine ⟨M, f, hM, ⟨continuous_iff_continuousAt.2 fun q => ?_, fun x => ?_⟩, ?_⟩
  · set s := q.1.1.2.2
    have hop : IsOpen {q' : verticalBundle M | q'.1.1.2.2 ∈ U s} :=
      (hU s).preimage (continuous_snd.comp (continuous_snd.comp
        (continuous_fst.comp continuous_subtype_val)))
    refine ContinuousOn.continuousAt ?_ (hop.mem_nhds (show q.1.1.2.2 ∈ U s from hsU s rfl))
    rw [continuousOn_iff_continuous_domRestrict]
    have hqN : ∀ q' : {q' : verticalBundle M | q'.1.1.2.2 ∈ U s}, q'.1.1.1 ∈ N s := fun q' => by
      rw [← hI _ _ _ (hgG s)]
      exact ⟨q'.1.2.1, q'.2⟩
    have hj : Continuous fun q' : {q' : verticalBundle M | q'.1.1.2.2 ∈ U s} =>
        (⟨q'.1.1, hqN q', hv s _ (hqN q') ▸ q'.1.2.2⟩ : verticalBundle (N s)) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    exact ((hg s).1.comp hj).congr fun q' => (hfg s q'.1 (hqN q')).symm
  · obtain ⟨b, L, hLb⟩ := (hg x.1.2.2).2 ⟨x.1, hmemN _ x.2⟩
    obtain ⟨L', hL'⟩ := exists_linearEquiv_of_eq (hv _ x.1 (hmemN _ x.2)) L
    exact ⟨b, L', fun v => (hfg _ _ (hmemN _ x.2)).trans
      ((hLb ⟨v.1, hv _ x.1 (hmemN _ x.2) ▸ v.2⟩).trans (congrArg _ (hL' v).symm))⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact hf q
    · intro hz
      set s := z.1.1.2.2
      obtain ⟨q, hq⟩ := (Set.ext_iff.1 (hgG s) z).2 ⟨hz, hsU s rfl⟩
      have hqM : q.1.1 ∈ M := by
        exact ((Set.ext_iff.1 (hI _ _ _ (hgG s)) q.1.1).2 q.2.1).1
      refine ⟨⟨q.1, hqM, (hv s _ q.2.1).symm ▸ q.2.2⟩, ?_⟩
      rw [← hq]
      exact Prod.ext rfl (hfg s ⟨q.1, hqM, (hv s _ q.2.1).symm ▸ q.2.2⟩ q.2.1)

/-- A structured family supported below `n` is one family with a bundle map in every `ℝ^s`,
`s ≥ n`. -/
theorem exists_isFamily_of_support_ge (h : IsStructuredFamily F E d Ω G) (hΩ : IsOpen Ω)
    (hn : IsSupportedBelow n G) {s : ℕ} (hs : n ≤ s) :
    ∃ (M : Set (Total s k l)) (f : verticalBundle M → TotalSpace F E),
      IsFamily d Ω M ∧ IsBundleMap F M f ∧ bundleGraph f = G :=
  h.exists_isFamily_of_support hΩ (hn.mono hs subset_rfl)

/-- Over a compact set of parameters a structured family is supported below some index. -/
theorem exists_support_of_isCompact (h : IsStructuredFamily F E d Ω G) (hΩ : IsOpen Ω)
    {K : Set (ExtSimplex l)} (hK : IsCompact K) :
    ∃ n, IsSupportedBelow n (G ∩ {z | z.1.1.2.2 ∈ K}) := by
  obtain ⟨U, -, hKU, r, M, f, -, -, e⟩ := h.exists_of_isCompact hΩ hK
  exact ⟨r, (isSupportedBelow_bundleGraph f).mono le_rfl
    fun z hz => e.symm ▸ ⟨hz.1, hKU hz.2⟩⟩

/-- A structured family over one point is supported below some index. -/
theorem exists_support_zero {Ω : Set ((Fin k → ℝ) × ExtSimplex 0)}
    {G : Set (GraphInf F E k 0)} (h : IsStructuredFamily F E d Ω G) :
    ∃ n, IsSupportedBelow n G := by
  obtain ⟨r, M, f, -, -, rfl⟩ := h.exists_isFamily_zero
  exact ⟨r, isSupportedBelow_bundleGraph f⟩

end IsStructuredFamily

end CobordismProgram
