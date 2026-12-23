/-
Perturbations of an open and closed part of a symplectic manifold extend to the whole manifold.
-/
import Canon.Lemmas.BareCurves.Value.RestrictValue
import Canon.Lemmas.BareCurves.Value.SplitFamily

/-!
# Extension of perturbations

A perturbation of an almost complex structure on an open and closed part of a symplectic manifold
is extended to the whole manifold: only the bare maps to this part are perturbed.

## Main definitions

* `BareCurves.pushField φ J B`: the field `B` of endomorphisms, pushed forward by `φ`.
* `BareCurves.IsOpenPart.extendFamily`: the extension of a perturbation.

## Main results

* `BareCurves.IsOpenPart.isHolomorphic_extendFamily_iff`: its solutions in the open part.
* `BareCurves.IsOpenPart.hasWeight_extendFamily`: their weights.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type}
  [TopologicalSpace X'] [ChartedSpace E' X'] {φ : X' → X}

/-- The field `B` of endomorphisms of the tangent spaces of `X'`, pushed forward by `φ`, with the
values of `J` off the image of `φ`. -/
def pushField (φ : X' → X) (J : EndoField E X) (B : EndoField E' X') : EndoField E X :=
  extend φ (fun x => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x ∘L B x ∘L
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x).inverse : X' → E →L[ℝ] E) J

section Push

variable {J : EndoField E X} {B : EndoField E' X'}

theorem pushField_of_notMem {x : X} (hx : x ∉ range φ) : pushField φ J B x = J x :=
  extend_apply' _ _ _ hx

theorem pushField_apply (hφ : Injective φ) (x : X') : pushField φ J B (φ x) =
    mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x ∘L B x ∘L (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x).inverse :=
  hφ.extend_apply _ _ _

/-- The differential of `φ` carries `B` to the field that is pushed forward. -/
theorem mfderiv_pushField (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) (hφ' : Injective φ)
    (x : X') (v : TangentSpace 𝓘(ℝ, E') x) : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (B x v) =
      pushField φ J B (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v) := by
  rw [pushField_apply hφ']
  exact congrArg (fun v => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (B x v))
    ((hφ.isInvertible_mfderiv x).inverse_apply_self v).symm

theorem pushField_comp_self (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) (hφ' : Injective φ)
    {x : X} (hJ : (J x).comp (J x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hB : ∀ x, (B x).comp (B x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E') x)) :
    (pushField φ J B x).comp (pushField φ J B x) =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
  by_cases hx : x ∈ range φ
  · obtain ⟨x, rfl⟩ := hx
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := (hφ.isInvertible_mfderiv x).bijective.surjective v
    rw [ContinuousLinearMap.comp_apply, ← mfderiv_pushField hφ hφ', ← mfderiv_pushField hφ hφ']
    exact (congrArg _ (DFunLike.congr_fun (hB x) v)).trans (map_neg _ _)
  · rwa [pushField_of_notMem hx]

end Push

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ X] [CompleteSpace E] [IsManifold 𝓘(ℝ, E') ∞ X'] {F H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-- Smooth families of fields are pushed forward to smooth families. -/
theorem contMDiffAt_pushField (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) (hφ' : Injective φ)
    (J : EndoField E X) {B : Q → EndoField E' X'} {g : Q → X} {q₀ : Q}
    (hg : ContMDiffAt I 𝓘(ℝ, E) ∞ g q₀) (hq₀ : g q₀ ∈ range φ)
    (hB : ∀ f : Q → X', ContMDiffAt I 𝓘(ℝ, E') ∞ f q₀ →
      ContMDiffAt I (𝓘(ℝ, E').prod 𝓘(ℝ, E' →L[ℝ] E')) ∞ (fun q => Bundle.TotalSpace.mk'
        (E := fun x : X' => TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x) (E' →L[ℝ] E')
        (f q) (B q (f q))) q₀) :
    ContMDiffAt I (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E)
      (g q) (pushField φ J (B q) (g q))) q₀ := by
  obtain ⟨x₀, hx₀⟩ := hq₀
  let ρ := (hφ x₀).localInverse
  have hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ρ (g q₀) := hx₀ ▸ (hφ x₀).localInverse_contMDiffAt
  have hmem : g q₀ ∈ ρ.source := hx₀ ▸ (hφ x₀).localInverse_mem_source
  have hr {x : X} (hx : x ∈ ρ.source) : φ (ρ x) = x := (hφ x₀).localInverse_right_inv hx
  have hd {x : X} (hx : x ∈ ρ.source) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ρ x =
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (ρ x)).inverse := by
    have h1 : ρ ∘ φ =ᶠ[𝓝 (ρ x)] id := eventuallyEq_of_mem
      (ρ.open_target.mem_nhds (ρ.toOpenPartialHomeomorph.map_source hx))
      (hφ x₀).localInverse_eqOn_left
    have h2 := mfderiv_comp (ρ x) (I' := 𝓘(ℝ, E)) (g := ρ) (by
      rw [hr hx]
      exact (ρ.contMDiffOn_toFun.contMDiffAt (ρ.open_source.mem_nhds hx)).mdifferentiableAt
        (by simp)) (hφ.mdifferentiable (by simp) _)
    rw [h1.mfderiv_eq, mfderiv_id, hr hx] at h2
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (hφ.isInvertible_mfderiv (ρ x)).bijective.surjective v
    exact (DFunLike.congr_fun h2 w).symm.trans
      ((hφ.isInvertible_mfderiv (ρ x)).inverse_apply_self w).symm
  refine (StatementNotions.OpenModuli.contMDiffAt_conj_mfderiv (f := fun _ : Q => ρ) (g := g)
    (σ := fun q => B q (ρ (g q))) (hρ.comp (q₀, g q₀) contMDiffAt_snd) hg
      (hd hmem ▸ (hφ.isInvertible_mfderiv _).inverse)
        (hB _ (hρ.comp q₀ hg))).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds (ρ.open_source.mem_nhds hmem)] with q hq
  refine congrArg (Bundle.TotalSpace.mk' _ _) ?_
  rw [hd hq]
  let A : X → E →L[ℝ] E := pushField φ J (B q)
  exact (congrArg A (hr hq).symm).trans ((pushField_apply hφ' _).trans (congrArg
    (fun A : E' →L[ℝ] E => A ∘L B q (ρ (g q)) ∘L
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (ρ (g q))).inverse)
        (hφ.isInvertible_mfderiv (ρ (g q))).inverse_inverse.symm))

variable {J : EndoField E X}

theorem contMDiff_pushField {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) (hφ' : Injective φ)
    (hc : IsClosed (range φ)) (hJ : IsAlmostComplexStructure J) {B : S → EndoField E' X'}
    (hB : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E')) (𝓘(ℝ, E').prod 𝓘(ℝ, E' →L[ℝ] E')) ∞
      fun q : S × X' => Bundle.TotalSpace.mk'
        (E := fun x : X' => TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x) (E' →L[ℝ] E') q.2
        (B q.1 q.2)) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : S × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (pushField φ J (B q.1) q.2) := fun q => by
  by_cases hq : q.2 ∈ range φ
  · exact contMDiffAt_pushField hφ hφ' J (B := fun q : S × X => B q.1) contMDiffAt_snd hq
      fun f hf => (hB (q.1, f q)).comp q (contMDiffAt_fst.prodMk hf)
  · refine ((hJ.contMDiff q.2).comp q contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(hc.isOpen_compl.preimage continuous_snd).mem_nhds hq] with q hq
    exact congrArg (Bundle.TotalSpace.mk' _ _) (pushField_of_notMem hq)

theorem isAlmostComplexStructure_pushField (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ)
    (hφ' : Injective φ) (hc : IsClosed (range φ)) (hJ : IsAlmostComplexStructure J)
    {B : EndoField E' X'} (hB : IsAlmostComplexStructure B) :
    IsAlmostComplexStructure (pushField φ J B) where
  comp_self _ := pushField_comp_self hφ hφ' (hJ.comp_self _) hB.comp_self
  contMDiff x := by
    by_cases hx : x ∈ range φ
    · exact contMDiffAt_pushField hφ hφ' J (B := fun _ : X => B) contMDiffAt_id hx
        fun f hf => (hB.contMDiff (f x)).comp x hf
    · refine (hJ.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hc.isOpen_compl.mem_nhds hx] with x hx
      exact congrArg (Bundle.TotalSpace.mk' _ _) (pushField_of_notMem hx)

end Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E') ∞ X'] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {M' : Type}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {ψ : M' → M}

namespace IsOpenPart

variable (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)

/-- The bare maps near a map to an open part are maps to this part near it. -/
theorem eventually_pull {u : BareMap (range i)} (hu : ∀ p, u.toFun p ∈ range φ)
    {P : Finset u.carrier} {p : (Σ v : BareMap (range i'), u.carrier → v.carrier) → Prop}
    (hp : ∀ᶠ q in nearly σ' J' (h.pull u hu) P, p q) :
    ∀ᶠ q in nearly σ J u P, ∃ hq : ∀ x, q.1.toFun x ∈ range φ, p ⟨h.pull q.1 hq, q.2⟩ := by
  obtain ⟨⟨W, V⟩, ⟨hW, hV, huV⟩, hWV⟩ :=
    ((hasBasis_approach (h.pull u hu) P).inf_principal _).eventually_iff.1 hp
  have hφ {v : BareMap (range i)} (hv : ∀ p, v.toFun p ∈ range φ) (p) :
      φ ((h.pull v hv).toFun p) = v.toFun p := (hv p).choose_spec
  have hV' : IsOpen (Prod.map id φ '' V : Set (u.carrier × X)) :=
    (IsOpenMap.id.prodMap h.isOpenEmbedding.isOpenMap) _ hV
  filter_upwards [inter_mem_inf ((hasBasis_approach u P).mem_of_mem (i := (W, Prod.map id φ '' V))
    ⟨hW, hV', fun x => ⟨(x, (h.pull u hu).toFun x), huV x, Prod.ext rfl (hφ hu x)⟩⟩)
      (mem_principal_self _)] with q hq
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hq
  have hq (x) : q.1.toFun x ∈ range φ := by
    by_cases hx : x ∈ q.2 '' Wᶜ
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, -, hz⟩ := h2 y hy
      exact ⟨z.2, congrArg Prod.snd hz⟩
    · obtain ⟨y, -, z, -, hz⟩ := h3 x hx
      exact ⟨z.2, congrArg Prod.snd hz⟩
  have key {x y} (hxy : (x, q.1.toFun y) ∈ Prod.map id φ '' V) :
      (x, (h.pull q.1 hq).toFun y) ∈ V := by
    obtain ⟨⟨z, w⟩, hz, hz'⟩ := hxy
    obtain ⟨rfl, h5⟩ := Prod.ext_iff.1 hz'
    exact h.injective (h5.trans (hφ hq y).symm) ▸ hz
  refine ⟨hq, hWV ⟨⟨h1, fun x hx => key (h2 x hx), fun x hx => ?_⟩, ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := h3 x hx
    exact ⟨y, hy, key hxy⟩
  · exact h.isNearlyHolomorphic_push_iff.1 ((h.push_pull hq).symm ▸ h4)

include h in
/-- The distance of fields that are pushed forward. -/
theorem isWithin_pushField_iff {ε : ℝ} {x : X'} {A B : EndoField E' X'} :
    IsWithin σ J ε (φ x) (pushField φ J A (φ x)) (pushField φ J B (φ x)) ↔
      IsWithin σ' J' ε x (A x) (B x) := by
  refine (h.isLocalDiffeomorph.isInvertible_mfderiv x).bijective.surjective.forall.trans
    (forall_congr' fun v => ?_)
  have h1 : (pushField φ J A (φ x) - pushField φ J B (φ x))
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v) = mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x ((A x - B x) v) := by
    rw [sub_apply, ← mfderiv_pushField h.isLocalDiffeomorph h.injective,
      ← mfderiv_pushField h.isLocalDiffeomorph h.injective, ← map_sub, sub_apply]
  rw [h1, ← h.structure_eq, ← h.structure_eq, ← h.form_eq, ← h.form_eq]

include h in
/-- The structure of the open part is pushed forward to that of the whole manifold. -/
theorem pushField_structure : pushField φ J J' = J := funext fun x => by
  by_cases hx : x ∈ range φ
  · obtain ⟨x, rfl⟩ := hx
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := (h.isLocalDiffeomorph.isInvertible_mfderiv x).bijective.surjective v
    rw [← mfderiv_pushField h.isLocalDiffeomorph h.injective, h.structure_eq]
  · exact pushField_of_notMem hx

open Classical in
/-- A perturbation of an open and closed part, extended by `J`. -/
def extendFamily [CompleteSpace E] (hc : IsClosed (range φ)) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (Λ : StaticFamily σ' J' (range i')) : StaticFamily σ J (range i) where
  number := Λ.number
  number_pos := Λ.number_pos
  branch _ u k p := if hu : ∀ q, u.toFun q ∈ range φ then
    pushField φ J (Λ.branch () (h.pull u hu) k p) else J
  comp_self _ u k p x := by
    split_ifs with hu
    · exact pushField_comp_self h.isLocalDiffeomorph h.injective (hJ.comp_self x)
        (Λ.comp_self () (h.pull u hu) k p)
    · exact hJ.comp_self x
  contMDiff _ u k := by
    split_ifs with hu
    · exact contMDiff_pushField h.isLocalDiffeomorph h.injective hc hJ
        (Λ.contMDiff () (h.pull u hu) k)
    · exact hJ.contMDiff.comp contMDiff_snd
  exists_support := by
    obtain ⟨K, hK, hKL, h1⟩ := Λ.exists_support
    have hφ : IsClosedEmbedding φ := ⟨h.isOpenEmbedding.isEmbedding, hc⟩
    refine ⟨φ '' K, hφ.isClosedMap _ hK, ?_, fun _ u k p x hx => ?_⟩
    · rw [disjoint_left] at hKL ⊢
      rintro _ ⟨x, hx, rfl⟩ hx'
      exact hKL hx ((h.mem_range_iff x).1 hx')
    · split_ifs with hu
      · by_cases hx' : x ∈ range φ
        · obtain ⟨x, rfl⟩ := hx'
          have h2 := h1 () (h.pull u hu) k p x fun h2 => hx ⟨x, h2, rfl⟩
          refine Eq.trans ?_ (congrFun h.pushField_structure (φ x))
          rw [pushField_apply h.injective, pushField_apply h.injective, h2]
        · exact pushField_of_notMem hx'
      · rfl
  continuity _ u P O hO hPO K hK ε hε := by
    have hφ : IsClosedEmbedding φ := ⟨h.isOpenEmbedding.isEmbedding, hc⟩
    rw [nhds_discrete, pure_prod, eventually_map]
    by_cases hu : ∀ q, u.toFun q ∈ range φ
    · have h1 := Λ.continuity () (h.pull u hu) P O hO hPO _ (hφ.isCompact_preimage hK) ε hε
      rw [nhds_discrete, pure_prod, eventually_map] at h1
      filter_upwards [h.eventually_pull hu h1] with q ⟨hq, π, hπ⟩
      refine ⟨π, fun k p hp x hx => ?_⟩
      rw [dif_pos hq, dif_pos hu]
      by_cases hx' : x ∈ range φ
      · obtain ⟨x, rfl⟩ := hx'
        exact h.isWithin_pushField_iff.2 (hπ k p hp x hx)
      · rw [pushField_of_notMem hx', pushField_of_notMem hx']
        exact isWithin_self hσ ε x _
    · push Not at hu
      obtain ⟨q₀, hq₀⟩ := hu
      have := u.neBot_punctured q₀
      obtain ⟨q₁, hq₁, hP⟩ := (infinite_of_mem_nhds q₀ ((hc.isOpen_compl.preimage
        u.continuous_toFun).mem_nhds hq₀)).exists_notMem_finset P
      filter_upwards [eventually_apply_mem_iff u ⟨hc, h.isOpenEmbedding.isOpen_range⟩
        (isOpen_compl_singleton (x := q₁)) fun q hq h => hP (h ▸ hq)] with q hq
      refine ⟨1, fun k p hp x hx => ?_⟩
      rw [dif_neg fun h => hq₁ ((hq q₁ (by simp)).1 (h _)), dif_neg fun h => hq₁ (h q₁)]
      exact isWithin_self hσ ε x _

/-- The equation of a holomorphic map to an open part. -/
theorem isHolomorphic_pull_iff {u : BareMap (range i)} (hu : ∀ p, u.toFun p ∈ range φ)
    {B : u.carrier → EndoField E' X'} :
    (h.pull u hu).IsHolomorphic B ↔ u.IsHolomorphic fun p => pushField φ J (B p) := by
  let Q (f : u.carrier → X) : Prop := ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f ∧ ∀ p,
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 0 (1 : ℝ)) =
      pushField φ J (B p) (f p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) f p (EuclideanSpace.single 1 (1 : ℝ)))
  have h1 : φ ∘ (h.pull u hu).toFun = u.toFun := funext fun p => (hu p).choose_spec
  refine Iff.trans (Iff.trans ?_ (h.isHolomorphic_push_iff (u := h.pull u hu)
    (B := fun p => pushField φ J (B p))).symm) (iff_of_eq (congrArg Q h1))
  exact isHolomorphic_congr fun p =>
    eq_pullField h.isLocalDiffeomorph (mfderiv_pushField h.isLocalDiffeomorph h.injective _)

section Extend

variable [CompleteSpace E] {hc : IsClosed (range φ)} {hJ : IsAlmostComplexStructure J}
  {hσ : σ.IsTamed J} {Λ : StaticFamily σ' J' (range i')}

theorem extendFamily_branch {u : BareMap (range i)} (hu : ∀ p, u.toFun p ∈ range φ)
    (k : Fin Λ.number) (p : u.carrier) : (h.extendFamily hc hJ hσ Λ).branch () u k p =
      pushField φ J (Λ.branch () (h.pull u hu) k p) :=
  dif_pos hu

theorem isSmall_extendFamily {ε : ℝ} (hΛ : Λ.IsSmall ε) :
    (h.extendFamily hc hJ hσ Λ).IsSmall ε := fun _ u k p x => by
  show IsWithin σ J ε x ((h.extendFamily hc hJ hσ Λ).branch () u k p x) (J x)
  by_cases hu : ∀ p, u.toFun p ∈ range φ
  · have h1 := h.extendFamily_branch (hc := hc) (hJ := hJ) (hσ := hσ) (Λ := Λ) hu k p
    rw [h1]
    by_cases hx : x ∈ range φ
    · obtain ⟨x, rfl⟩ := hx
      have h1 := h.isWithin_pushField_iff.2 (hΛ () (h.pull u hu) k p x)
      rwa [h.pushField_structure] at h1
    · rw [pushField_of_notMem hx]
      exact isWithin_self hσ ε x _
  · have h1 : (h.extendFamily hc hJ hσ Λ).branch () u k p = J := dif_neg hu
    rw [h1]
    exact isWithin_self hσ ε x _

/-- The solutions of the extended perturbation in the open part. -/
theorem isHolomorphic_extendFamily_iff {u : BareMap (range i)} (hu : ∀ p, u.toFun p ∈ range φ)
    (k : Fin Λ.number) : u.IsHolomorphic ((h.extendFamily hc hJ hσ Λ).branch () u k) ↔
      (h.pull u hu).IsHolomorphic (Λ.branch () (h.pull u hu) k) := by
  refine Iff.trans ?_ (h.isHolomorphic_pull_iff hu).symm
  exact isHolomorphic_congr fun p => congrFun (h.extendFamily_branch hu k p) _

/-- The weights of the solutions of the extended perturbation in the open part. -/
theorem hasWeight_extendFamily {u : BareMap (range i)} (hu : ∀ p, u.toFun p ∈ range φ) {w : ℚ}
    (hw : HasWeight closes' Λ () (h.pull u hu) w) :
    HasWeight closes (h.extendFamily hc hJ hσ Λ) () u w := by
  obtain ⟨B, ε, hB, ⟨k₀, h3⟩, h4, rfl⟩ := hw
  obtain ⟨h1, O, huO, hO, h2⟩ := isFrozenNear_iff.1 hB
  refine ⟨fun k s => pushField φ J (B k s), ε, isFrozenNear_iff.2
    ⟨fun k hk => isAlmostComplexStructure_pushField h.isLocalDiffeomorph h.injective hc hJ
      (h1 k ((h.isHolomorphic_extendFamily_iff hu k).1 hk)),
      {v | ∃ hv : ∀ p, v.toFun p ∈ range φ, h.pull v hv ∈ O}, ⟨hu, huO⟩,
      fun v ⟨hv, hvO⟩ P => h.eventually_pull hv (hO _ hvO P), fun v ⟨hv, hvO⟩ => ?_⟩,
      ⟨k₀, (h.isHolomorphic_extendFamily_iff hu k₀).2 h3⟩, fun k hk => ?_, ?_⟩
  · obtain ⟨π, hπ⟩ := h2 _ hvO
    refine ⟨π, fun k hk p x hx => ?_⟩
    have h5 : connectedComponent (v.toFun p) ⊆ range φ :=
      IsClopen.connectedComponent_subset ⟨hc, h.isOpenEmbedding.isOpen_range⟩ (hv p)
    obtain ⟨x, rfl⟩ := h5 hx
    have h6 : x ∈ connectedComponent ((h.pull v hv).toFun p) :=
      (isPreconnected_connectedComponent.preimage_of_isOpenMap h.injective
        h.isOpenEmbedding.isOpenMap h5).subset_connectedComponent
          (by rw [mem_preimage, show φ ((h.pull v hv).toFun p) = v.toFun p from (hv p).choose_spec]
              exact mem_connectedComponent) hx
    have h7 := hπ k ((h.isHolomorphic_extendFamily_iff hu k).1 hk) p x h6
    refine (congrFun (h.extendFamily_branch hv (π k) p) _).trans ?_
    rw [pushField_apply h.injective, pushField_apply h.injective, h7]
  · have h5 : φ ∘ (h.pull u hu).toFun = u.toFun := funext fun p => (hu p).choose_spec
    have hk := (h.isHolomorphic_extendFamily_iff hu k).1 hk
    exact h5 ▸ (h.hasSignFor_comp_iff (h1 k hk) (isAlmostComplexStructure_pushField
      h.isLocalDiffeomorph h.injective hc hJ (h1 k hk)) (mfderiv_pushField h.isLocalDiffeomorph
        h.injective)).2 (h4 k hk)
  · exact congrArg (fun s : ℤ => (s : ℚ) / Λ.number) (finsum_congr fun k =>
      finsum_congr_Prop (propext (h.isHolomorphic_extendFamily_iff hu k).symm) fun _ => rfl)

end Extend

end IsOpenPart

end BareCurves
