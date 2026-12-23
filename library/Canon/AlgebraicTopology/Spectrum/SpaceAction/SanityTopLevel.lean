import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.Topology.Constructions.SmashProduct

/-!
# Shift desuspensions at the greatest level

Suppose that an indexing set `A` has a greatest member `V`, and let `X` be a based space. The
level at `W` of the shift desuspension `Σ_V X` is the loop space `Ω^{V - W} X`, and the structure
map `Ω^{V - W} X ∧ S^{W' - W} → Ω^{V - W'} X` sends `(ω, a)` to the loop `b ↦ ω(a + b)`. The
construction below assumes that no chain `W < W' < V` exists in `A`. This holds, for instance, for
the subspaces `0` and `ℝ` of `ℝ`: there the levels are `ΩX` at `0`, and at `ℝ` the space `X`,
seen as the based maps `S⁰ → X`.

Over an indexing set with greatest member `T`, a pairing of a spectrum `E` and a based space `X`
into a spectrum `Z` is given by a based map `E_T ∧ X → Z_T`.
-/

universe u v w

open CategoryTheory OnePoint
open Module Topology

namespace CoordinateFree.Sanity.TopLevel

variable {U : Type u} [NormedAddCommGroup U]
variable [InnerProductSpace ℝ U] {A : IndexingSet U}

instance finiteDimensional_diff (M N : A) : FiniteDimensional ℝ ↥(M.1 ⊓ N.1ᗮ) := by
  haveI finM := A.finiteDimensional_of_mem _ M.2
  exact Submodule.finiteDimensional_inf_left _ _

/-- The difference `M - M` has no element besides zero. -/
theorem diff_self_eq_zero (M : A) (x : ↥(M.1 ⊓ M.1ᗮ)) : x = 0 := by
  have hdis : Disjoint M.1 M.1ᗮ := disjoint_iff.2 (Submodule.inf_orthogonal_eq_bot M.1)
  have hx := Submodule.disjoint_def.1 hdis (x : U) x.2.1 x.2.2
  exact Subtype.ext hx

/-- The extension of `f : α × β → γ` to one-point compactifications that sends every pair with a
coordinate `∞` to `∞`. -/
def smashExtend {α β γ : Type*} (f : α × β → γ)
    (z : OnePoint α × OnePoint β) : OnePoint γ :=
  z.1.elim ∞ fun x => z.2.elim ∞ fun y => (f (x, y) : OnePoint γ)

theorem smashExtend_infty_right {α β γ : Type*} (f : α × β → γ)
    (c : OnePoint α) : smashExtend f (c, ∞) = ∞ := by
  induction c using OnePoint.rec <;> rfl

/-- The map `smashExtend f` is continuous if `f` is, provided that the preimage of every closed
compact set lies in a product of two closed compact sets. -/
theorem continuous_smashExtend {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {f : α × β → γ} (hf : Continuous f)
    (bound : ∀ C : Set γ, IsClosed C → IsCompact C →
      ∃ (C₁ : Set α) (C₂ : Set β), IsClosed C₁ ∧ IsCompact C₁ ∧
        IsClosed C₂ ∧ IsCompact C₂ ∧ f ⁻¹' C ⊆ C₁ ×ˢ C₂) :
    Continuous (smashExtend f) := by
  -- Where the value is `∞`, the complement of a product of compact sets is a neighbourhood.
  have far : ∀ z : OnePoint α × OnePoint β, smashExtend f z = ∞ →
      ContinuousAt (smashExtend f) z := by
    intro z hz
    unfold ContinuousAt
    rw [hz, hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨hC, hC'⟩
    obtain ⟨C₁, C₂, cl₁, cp₁, cl₂, cp₂, hsub⟩ := bound C hC hC'
    have closed₁ : IsClosed ((↑) '' C₁ : Set (OnePoint α)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨cl₁, cp₁⟩)
    have closed₂ : IsClosed ((↑) '' C₂ : Set (OnePoint β)) :=
      isOpen_compl_iff.1 (isOpen_compl_image_coe.2 ⟨cl₂, cp₂⟩)
    have outside : z ∉ ((↑) '' C₁ : Set (OnePoint α)) ×ˢ ((↑) '' C₂ : Set (OnePoint β)) := by
      rintro ⟨⟨x, -, hx⟩, y, -, hy⟩
      have hxy : z = ((x : OnePoint α), (y : OnePoint β)) := Prod.ext hx.symm hy.symm
      rw [hxy] at hz
      exact coe_ne_infty (f (x, y)) hz
    filter_upwards [(closed₁.prod closed₂).isOpen_compl.mem_nhds outside] with w hw
    obtain ⟨c, d⟩ := w
    change smashExtend f (c, d) ∈ ((↑) '' Cᶜ : Set (OnePoint γ)) ∪ {∞}
    induction c using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      induction d using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y =>
        refine Or.inl ⟨f (x, y), fun hin => ?_, rfl⟩
        have hxy : (x, y) ∈ C₁ ×ˢ C₂ := hsub hin
        exact hw ⟨⟨x, hxy.1, rfl⟩, ⟨y, hxy.2, rfl⟩⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨c, d⟩
  induction c using OnePoint.rec with
  | infty => exact far (∞, d) rfl
  | coe x =>
    induction d using OnePoint.rec with
    | infty => exact far ((x : OnePoint α), ∞) rfl
    | coe y =>
      have hnhds : 𝓝 ((x : OnePoint α), (y : OnePoint β)) =
          Filter.map (fun p : α × β => ((p.1 : OnePoint α), (p.2 : OnePoint β))) (𝓝 (x, y)) := by
        rw [nhds_prod_eq, nhds_prod_eq, nhds_coe_eq, nhds_coe_eq, Filter.prod_map_map_eq]
      have hfin : Filter.Tendsto (fun p : α × β => (f p : OnePoint γ)) (𝓝 (x, y))
          (𝓝 (f (x, y) : OnePoint γ)) :=
        (continuous_coe.comp hf).tendsto (x, y)
      unfold ContinuousAt
      rw [hnhds, Filter.tendsto_map'_iff]
      exact hfin

/-- Addition `(N - M) × (T - N) → T - M`, for levels `M ⊆ N ⊆ T`. -/
def diffAdd (T M N : A) (hMN : M.1 ≤ N.1) (hNT : N.1 ≤ T.1) :
    ↥(N.1 ⊓ M.1ᗮ) × ↥(T.1 ⊓ N.1ᗮ) → ↥(T.1 ⊓ M.1ᗮ) := fun p =>
  ⟨p.1 + p.2,
    add_mem (hNT p.1.2.1) p.2.2.1,
    add_mem p.1.2.2 (Submodule.orthogonal_le hMN p.2.2.2)⟩

theorem continuous_diffAdd (T M N : A) (hMN : M.1 ≤ N.1) (hNT : N.1 ≤ T.1) :
    Continuous (diffAdd T M N hMN hNT) := by
  have left : Continuous fun p : ↥(N.1 ⊓ M.1ᗮ) × ↥(T.1 ⊓ N.1ᗮ) => (p.1 : U) :=
    Continuous.comp continuous_subtype_val continuous_fst
  have right : Continuous fun p : ↥(N.1 ⊓ M.1ᗮ) × ↥(T.1 ⊓ N.1ᗮ) => (p.2 : U) :=
    Continuous.comp continuous_subtype_val continuous_snd
  exact Continuous.subtype_mk (left.add right) _

/-- Orthogonal vectors `x` and `y` are each at most as long as `x + y`. Hence addition pulls a
compact set back to a set with both coordinates bounded. -/
theorem diffAdd_proper (T M N : A) (hMN : M.1 ≤ N.1) (hNT : N.1 ≤ T.1)
    (C : Set ↥(T.1 ⊓ M.1ᗮ)) (_hC : IsClosed C) (hC' : IsCompact C) :
    ∃ (C₁ : Set ↥(N.1 ⊓ M.1ᗮ)) (C₂ : Set ↥(T.1 ⊓ N.1ᗮ)),
      IsClosed C₁ ∧ IsCompact C₁ ∧ IsClosed C₂ ∧
        IsCompact C₂ ∧ diffAdd T M N hMN hNT ⁻¹' C ⊆ C₁ ×ˢ C₂ := by
  have shorter : ∀ r s t : ℝ, 0 ≤ t → t * t = r * r + s * s → r ≤ t := by
    intro r s t ht hrst
    nlinarith [ht, mul_self_nonneg s]
  obtain ⟨ρ, hρ⟩ := hC'.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 ρ, Metric.closedBall 0 ρ,
    Metric.isClosed_closedBall, isCompact_closedBall _ _,
    Metric.isClosed_closedBall, isCompact_closedBall _ _, ?_⟩
  rintro ⟨x, y⟩ hxy
  have inBall := hρ hxy
  rw [mem_closedBall_zero_iff] at inBall
  have sumLe : ‖(x : U) + y‖ ≤ ρ := inBall
  have pyth : ‖(x : U) + y‖ * ‖(x : U) + y‖ =
      ‖(x : U)‖ * ‖(x : U)‖ + ‖(y : U)‖ * ‖(y : U)‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_real <|
      Submodule.inner_right_of_mem_orthogonal x.2.1 y.2.2
  have xLe : ‖(x : U)‖ ≤ ρ := (shorter _ _ _ (norm_nonneg _) pyth).trans sumLe
  have yLe : ‖(y : U)‖ ≤ ρ :=
    (shorter _ _ _ (norm_nonneg _) (pyth.trans (add_comm _ _))).trans sumLe
  refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
  · exact xLe
  · exact yLe

/-- The map `S^{N - M} ∧ S^{T - N} → S^{T - M}` of spheres given by addition. -/
def sphereSum (T M N : A) (hMN : M.1 ≤ N.1) (hNT : N.1 ≤ T.1) :
    C(OnePoint ↥(N.1 ⊓ M.1ᗮ) × OnePoint ↥(T.1 ⊓ N.1ᗮ), OnePoint ↥(T.1 ⊓ M.1ᗮ)) where
  toFun := smashExtend (diffAdd T M N hMN hNT)
  continuous_toFun :=
    continuous_smashExtend (continuous_diffAdd T M N hMN hNT) (diffAdd_proper T M N hMN hNT)

/-- There is exactly one point in `M - M`. -/
instance subsingleton_diff_self (M : A) : Subsingleton ↥(M.1 ⊓ M.1ᗮ) :=
  ⟨fun x y => (diff_self_eq_zero M x).trans (diff_self_eq_zero M y).symm⟩

/-- As `S^{M - M}` is `S⁰`, its topology is discrete. -/
instance discreteTopology_sphere_diff_self (M : A) :
    DiscreteTopology (OnePoint ↥(M.1 ⊓ M.1ᗮ)) := by
  haveI finSphere : Finite (OnePoint ↥(M.1 ⊓ M.1ᗮ)) :=
    inferInstanceAs (Finite (Option ↥(M.1 ⊓ M.1ᗮ)))
  infer_instance

/-- For every prespectrum, the adjoint structure map `E_M → Ω^{M - M} E_M = map_*(S⁰, E_M)` is a
homeomorphism, with evaluation at `0` as its inverse. -/
theorem isHomeomorph_adjointStructureMap_self
    (E : Prespectrum.{u, w} A) (M : A) (hM : M.1 ≤ M.1) :
    IsHomeomorph (E.adjointStructureMap M M hM) := by
  have back : ∀ ψ : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ M.1ᗮ)) (E.base M),
      E.adjointStructureMap M M hM (ψ.1 ((0 : ↥(M.1 ⊓ M.1ᗮ)) : OnePoint _)) = ψ := by
    intro ψ
    refine Subtype.ext (ContinuousMap.ext ?_)
    intro c
    induction c using OnePoint.rec with
    | infty => exact (E.structureMap_infty M M hM _).trans (Eq.symm ψ.2)
    | coe x =>
      rw [diff_self_eq_zero M x]
      exact E.structureMap_self M _
  let H : Homeomorph (E.space M)
      (ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ M.1ᗮ)) (E.base M)) :=
    { toFun := E.adjointStructureMap M M hM
      invFun := fun ψ => ψ.1 ((0 : ↥(M.1 ⊓ M.1ᗮ)) : OnePoint _)
      left_inv := fun x => E.structureMap_self M x
      right_inv := fun ψ => by exact back ψ
      continuous_toFun :=
        (E.structureMap M M hM).curry.continuous.subtype_mk _
      continuous_invFun :=
        (continuous_eval_const _).comp continuous_subtype_val }
  exact H.isHomeomorph

section Loop

variable (V : A)
variable (hV : ∀ M : A, M.1 ≤ V.1)
variable {X : Type v} [TopologicalSpace X]
variable (x₀ : X)

/-- Evaluation of loops at a sum: the map `(Ω^{V - M} X × S^{N - M}) × S^{V - N} → X` that sends
`((ω, a), b)` to `ω(a + b)`. -/
def evalSum (M N : A) (hMN : M.1 ≤ N.1) (hNV : N.1 ≤ V.1) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ M.1ᗮ)) x₀ ×
        OnePoint ↥(N.1 ⊓ M.1ᗮ)) × OnePoint ↥(V.1 ⊓ N.1ᗮ), X) where
  toFun p := p.1.1.1 (sphereSum V M N hMN hNV (p.1.2, p.2))
  continuous_toFun := continuous_eval.comp <|
    (continuous_subtype_val.comp <| continuous_fst.comp continuous_fst).prodMk <|
      (sphereSum V M N hMN hNV).continuous.comp <|
        (continuous_snd.comp continuous_fst).prodMk continuous_snd

/-- The prespectrum of loops below the greatest level `V`. Its level at `M` is the space
`Ω^{V - M} X = map_*(S^{V - M}, X)`; a structure map sends `(ω, a)` to `b ↦ ω(a + b)`. -/
def loopPre :
    Prespectrum.{u, max u v} A where
  space M :=
    ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ M.1ᗮ)) x₀
  base M := ⟨ContinuousMap.const _ x₀, rfl⟩
  structureMap M N hMN :=
    ⟨fun p =>
      ⟨(evalSum V x₀ M N hMN (hV N)).curry p,
        (congrArg p.1.1 (smashExtend_infty_right _ p.2)).trans p.1.2⟩,
      (evalSum V x₀ M N hMN (hV N)).curry.continuous.subtype_mk _⟩
  structureMap_base _ _ _ _ := Subtype.ext <| ContinuousMap.ext fun _ => rfl
  structureMap_infty _ _ _ ω := Subtype.ext <| ContinuousMap.ext fun _ => ω.2
  structureMap_self M ω := Subtype.ext <| ContinuousMap.ext fun c => by
    induction c using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg ω.1 (congrArg OnePoint.some (Subtype.ext (zero_add (x : U))))
  structureMap_trans K L M hKL hLM ω x y := Subtype.ext <| ContinuousMap.ext fun c => by
    induction c using OnePoint.rec with
    | infty => rfl
    | coe z =>
      exact congrArg ω.1 (congrArg OnePoint.some (Subtype.ext (add_assoc (x : U) y z).symm))

/-- If `M ⊆ N`, then `S^{M - N}` is `S⁰`, so its topology is discrete. -/
theorem discreteTopology_sphere_diff_of_le {M N : A} (hMN : M.1 ≤ N.1) :
    DiscreteTopology (OnePoint ↥(M.1 ⊓ N.1ᗮ)) := by
  have vanish : ∀ x : ↥(M.1 ⊓ N.1ᗮ), x = 0 := by
    intro x
    have hsub := diff_self_eq_zero N ⟨x.1, hMN x.2.1, x.2.2⟩
    have hval := congrArg Subtype.val hsub
    have hx : (x : U) = 0 := hval
    exact Subtype.ext hx
  haveI single : Subsingleton ↥(M.1 ⊓ N.1ᗮ) :=
    ⟨fun x y => (vanish x).trans (vanish y).symm⟩
  haveI finSphere : Finite (OnePoint ↥(M.1 ⊓ N.1ᗮ)) :=
    inferInstanceAs (Finite (Option ↥(M.1 ⊓ N.1ᗮ)))
  infer_instance

/-- The homeomorphism `X ≅ Ω⁰X = map_*(S⁰, X)` identifying `X` with the level `V` of the loop
prespectrum. The based map assigned to `x` has the value `x` at `0`. -/
noncomputable def levelTop :
    X ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) x₀ where
  toFun x := ⟨⟨fun c => c.elim x₀ fun _ => x, continuous_of_discreteTopology⟩, rfl⟩
  invFun ψ := ψ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint ↥(V.1 ⊓ V.1ᗮ))
  left_inv _ := rfl
  right_inv ψ := Subtype.ext <| ContinuousMap.ext fun c => by
    induction c using OnePoint.rec with
    | infty => exact ψ.2.symm
    | coe x =>
      rw [diff_self_eq_zero V x]
      rfl
  continuous_toFun :=
    (ContinuousMap.continuous_of_continuous_uncurry _ <|
      continuous_prod_of_discrete_right.2 fun c => by
        induction c using OnePoint.rec with
        | infty => exact continuous_const
        | coe x => exact continuous_id).subtype_mk _
  continuous_invFun :=
    (continuous_eval_const _).comp continuous_subtype_val

theorem levelTop_base :
    levelTop V x₀ x₀ = (loopPre V hV x₀).base V := by
  refine Subtype.ext (ContinuousMap.ext ?_)
  intro c
  induction c using OnePoint.rec <;> rfl

/-- The structure map into the level `V` is evaluation of loops, `σ(ω, c) = ω(c)`, once `Ω⁰X` is
identified with `X`. -/
theorem loopPre_structureMap_top
    (M : A) (ω : (loopPre V hV x₀).space M) (c : OnePoint ↥(V.1 ⊓ M.1ᗮ)) :
    (loopPre V hV x₀).structureMap M V (hV M) (ω, c) = levelTop V x₀ (ω.1 c) := by
  refine Subtype.ext (ContinuousMap.ext ?_)
  intro d
  induction d using OnePoint.rec with
  | infty => exact (congrArg ω.1 <| smashExtend_infty_right _ c).trans ω.2
  | coe y =>
    have hy : (y : U) = 0 := congrArg Subtype.val (diff_self_eq_zero V y)
    induction c using OnePoint.rec with
    | infty => rfl
    | coe x =>
      have hxy : (x : U) + y = x := by rw [hy, add_zero]
      refine congrArg ω.1 <| congrArg OnePoint.some <| Subtype.ext ?_
      exact hxy

/-- The loop prespectrum is a spectrum when the levels contain no chain `M < N < V`: into the
level `V`, the adjoint structure map is the homeomorphism `Ω^{V - M} X ≅ Ω^{V - M} Ω⁰ X`. -/
theorem isSpectrum_loopPre
    (noChain : ∀ M N : A, M.1 ≤ N.1 → M = N ∨ N = V) : Prespectrum.IsSpectrum
      (loopPre V hV x₀) := by
  intro M N hMN
  rcases noChain M N hMN with rfl | rfl
  · exact isHomeomorph_adjointStructureMap_self (loopPre V hV x₀) M hMN
  · -- The homeomorphism `X ≅ Ω⁰X` and its inverse act on loops by postcomposition.
    let post : Homeomorph ((loopPre N hV x₀).space M)
        (ContinuousMap.BasedMap (∞ : OnePoint ↥(N.1 ⊓ M.1ᗮ))
          ((loopPre N hV x₀).base N)) :=
      { toFun := fun ω =>
          ⟨(⟨levelTop N x₀, (levelTop N x₀).continuous⟩ : C(X, _)).comp ω.1,
            (congrArg (levelTop N x₀) ω.2).trans (levelTop_base N hV x₀)⟩
        invFun := fun ψ =>
          ⟨(⟨(levelTop N x₀).symm, (levelTop N x₀).symm.continuous⟩ : C(_, X)).comp ψ.1,
            congrArg (levelTop N x₀).symm ψ.2⟩
        left_inv := fun _ => Subtype.ext <| ContinuousMap.ext fun _ => rfl
        right_inv := fun ψ => Subtype.ext <| ContinuousMap.ext fun c =>
          (levelTop N x₀).apply_symm_apply (ψ.1 c)
        continuous_toFun :=
          ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _ }
    have agree : (loopPre N hV x₀).adjointStructureMap M N hMN = post := by
      funext ω
      refine Subtype.ext (ContinuousMap.ext fun c => ?_)
      exact loopPre_structureMap_top N hV x₀ M ω c
    rw [agree]
    exact post.isHomeomorph

/-- The unit `X → (Σ_V X)_V = Ω⁰X` of the loop prespectrum. For `a ≠ ∞`, the point `η(a, x)` is
the based map `S⁰ → X` with value `x` at `0`. -/
def loopUnit :
    ShiftDesuspensionHom V x₀ (loopPre V hV x₀) where
  map N hVN :=
    haveI discTop := discreteTopology_sphere_diff_of_le (M := V) (N := N) hVN
    haveI discLevel := discreteTopology_sphere_diff_of_le (hV N)
    ⟨fun p =>
      ⟨⟨fun c => c.elim x₀ fun _ => p.1.elim x₀ fun _ => p.2, continuous_of_discreteTopology⟩,
        rfl⟩,
      (ContinuousMap.continuous_of_continuous_uncurry _ <|
        continuous_prod_of_discrete_right.2 fun c => by
          induction c using OnePoint.rec with
          | infty => exact continuous_const
          | coe y =>
            refine continuous_prod_of_discrete_left.2 fun d => ?_
            induction d using OnePoint.rec with
            | infty => exact continuous_const
            | coe z => exact continuous_id).subtype_mk _⟩
  map_infty N hVN x := by
    refine Subtype.ext (ContinuousMap.ext ?_)
    intro c
    induction c using OnePoint.rec <;> rfl
  map_base N hVN d := by
    refine Subtype.ext (ContinuousMap.ext ?_)
    intro c
    induction c using OnePoint.rec with
    | infty => rfl
    | coe y => induction d using OnePoint.rec <;> rfl
  map_structureMap M N hVM hMN d a x := by
    refine Subtype.ext (ContinuousMap.ext ?_)
    intro c
    induction c using OnePoint.rec <;> rfl

section Universal

variable (E : Spectrum.{u, max u v} A)
variable (φ : ShiftDesuspensionHom V x₀ E.obj)

/-- The based map `X → E_V`, `x ↦ φ_V(0, x)`, which a map `(Σ_V X)_pre → E` gives at the
level `V`. -/
noncomputable def topMap :
    C(X, E.obj.space V) :=
  (φ.map V le_rfl).comp ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩

theorem topMap_base :
    topMap V x₀ E φ x₀ = E.obj.base V :=
  φ.map_base V le_rfl (OnePoint.some 0)

/-- The level at `M` of the map of spectra `Σ_V X → E` induced by `φ`. A loop `ω`, composed with
`x ↦ φ_V(0, x)`, becomes a loop in `E_V`; the value at `ω` is the point of `E_M` corresponding to
it under `E_M ≅ Ω^{V - M} E_V`. -/
noncomputable def loopHomMap (M : A) :
    C((loopPre V hV x₀).space M, E.obj.space M) :=
  ⟨fun ω => (IsHomeomorph.homeomorph _ (E.property M V (hV M))).symm
      ⟨(topMap V x₀ E φ).comp ω.1,
        (congrArg (topMap V x₀ E φ) ω.2).trans (topMap_base V x₀ E φ)⟩,
    (IsHomeomorph.homeomorph _ (E.property M V (hV M))).symm.continuous.comp
      (((ContinuousMap.continuous_postcomp _).comp
        continuous_subtype_val).subtype_mk _)⟩

theorem structureMap_loopHomMap
    (M : A) (ω : (loopPre V hV x₀).space M) (c : OnePoint ↥(V.1 ⊓ M.1ᗮ)) :
    E.obj.structureMap M V (hV M) (loopHomMap V hV x₀ E φ M ω, c) =
      topMap V x₀ E φ (ω.1 c) := by
  have cancel := (IsHomeomorph.homeomorph _ (E.property M V (hV M))).apply_symm_apply
    ⟨(topMap V x₀ E φ).comp ω.1,
      (congrArg (topMap V x₀ E φ) ω.2).trans (topMap_base V x₀ E φ)⟩
  exact congrArg (fun χ => χ.1 c) cancel

/-- The map of spectra `Σ_V X → E` with the levels `loopHomMap`. -/
noncomputable def loopHom :
    Prespectrum.Hom (loopPre V hV x₀) E.obj where
  map := loopHomMap V hV x₀ E φ
  map_base M := by
    refine (E.property M V (hV M)).injective ?_
    refine Subtype.ext (ContinuousMap.ext ?_)
    intro c
    have atBase := structureMap_loopHomMap V hV x₀ E φ M ((loopPre V hV x₀).base M) c
    exact atBase.trans
      ((topMap_base V x₀ E φ).trans (E.obj.structureMap_base M V (hV M) c).symm)
  map_structureMap M N hMN p := by
    rcases p with ⟨ω, c⟩
    -- Composing `ω` with `x ↦ φ_V(0, x)` gives a based loop.
    have based : topMap V x₀ E φ (ω.1 ∞) = E.obj.base V :=
      (congrArg (topMap V x₀ E φ) ω.2).trans (topMap_base V x₀ E φ)
    -- Two points of `E_N` agree once their loops in `E_V` do.
    refine (E.property N V (hV N)).injective ?_
    refine Subtype.ext (ContinuousMap.ext ?_)
    intro d
    change E.obj.structureMap N V (hV N)
        (loopHomMap V hV x₀ E φ N ((loopPre V hV x₀).structureMap M N hMN (ω, c)), d) =
      E.obj.structureMap N V (hV N)
        (E.obj.structureMap M N hMN (loopHomMap V hV x₀ E φ M ω, c), d)
    rw [structureMap_loopHomMap]
    induction c using OnePoint.rec with
    | infty =>
      rw [E.obj.structureMap_infty, E.obj.structureMap_base]
      exact based
    | coe y =>
      induction d using OnePoint.rec with
      | infty =>
        rw [E.obj.structureMap_infty]
        exact based
      | coe z =>
        rw [E.obj.structureMap_trans M N V hMN (hV N) _ y z]
        exact (structureMap_loopHomMap V hV x₀ E φ M ω _).symm

end Universal

/-- **The shift desuspension at the greatest level.** Let `V` be the greatest member of the
indexing set, and suppose that no members `M < N < V` exist. Then the loop spaces
`M ↦ Ω^{V - M} X` form the spectrum `Σ_V X`, and its unit at the level `V` is `X ≅ Ω⁰X`. -/
noncomputable def loopShiftDesuspension
    (noChain : ∀ M N : A, M.1 ≤ N.1 → M = N ∨ N = V) :
    ShiftDesuspension.{u, v, max u v} V x₀ :=
  { spectrum := ⟨loopPre V hV x₀, isSpectrum_loopPre V hV x₀ noChain⟩
    unit := loopUnit V hV x₀
    universal := fun E φ => by
      -- Evaluation at `0` turns the level `V` of the induced map into `x ↦ φ_V(0, x)`.
      have atTop : ∀ ω : (loopPre V hV x₀).space V,
          loopHomMap V hV x₀ E φ V ω = topMap V x₀ E φ (ω.1 (OnePoint.some 0)) := by
        intro ω
        exact (E.obj.structureMap_self V _).symm.trans
          (structureMap_loopHomMap V hV x₀ E φ V ω (OnePoint.some 0))
      refine ⟨ObjectProperty.homMk (loopHom V hV x₀ E φ), fun M hM => ?_, fun θ hθ => ?_⟩
      · -- To see that the induced map extends `φ`, it suffices to look at the level `V`.
        obtain rfl : M = V := Subtype.ext (le_antisymm (hV M) hM)
        refine ContinuousMap.ext ?_
        rintro ⟨c, x⟩
        induction c using OnePoint.rec with
        | infty =>
          have unitInfty :=
            congrArg (loopHomMap M hV x₀ E φ M) ((loopUnit M hV x₀).map_infty M hM x)
          have homBase := (loopHom M hV x₀ E φ).map_base M
          exact (unitInfty.trans homBase).trans (φ.map_infty M hM x).symm
        | coe y =>
          rw [diff_self_eq_zero M y]
          exact atTop _
      · -- The level `V` determines a map out of the loop spectrum.
        refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun M =>
          ContinuousMap.ext fun ω => ?_))
        refine (E.property M V (hV M)).injective ?_
        refine Subtype.ext (ContinuousMap.ext ?_)
        intro c
        change E.obj.structureMap M V (hV M) (θ.hom.map M ω, c) =
          E.obj.structureMap M V (hV M) (loopHomMap V hV x₀ E φ M ω, c)
        rw [structureMap_loopHomMap, ← θ.hom.map_structureMap M V (hV M) (ω, c),
          loopPre_structureMap_top]
        exact DFunLike.congr_fun (hθ V le_rfl) (OnePoint.some 0, ω.1 c) }

end Loop

section Smash

variable {T : A} (hT : ∀ W : A, W.1 ≤ T.1) {E Z : Spectrum.{u, w} A} {X : Type w}
  [TopologicalSpace X] {x₀ : X}

include hT in
/-- A point of a spectrum is determined by its images in the greatest level. -/
theorem ext_top {V : A} {y y' : Z.obj.space V}
    (h : ∀ a, Z.obj.structureMap V T (hT V) (y, a) = Z.obj.structureMap V T (hT V) (y', a)) :
    y = y' :=
  (Z.property V T (hT V)).injective (Subtype.ext (ContinuousMap.ext h))

variable (φ : ContinuousMap.BasedMap (SmashProduct.base (E.obj.base T) x₀) (Z.obj.base T))

/-- The loop `a ↦ φ(σ(e, a) ∧ x)` in the greatest level. -/
noncomputable def smashLoop (V : A) :
    C(E.obj.space V × X,
      ContinuousMap.BasedMap (∞ : OnePoint ↥(T.1 ⊓ V.1ᗮ)) (Z.obj.base T)) :=
  let c : C((E.obj.space V × X) × OnePoint ↥(T.1 ⊓ V.1ᗮ), Z.obj.space T) := φ.1.comp
    ⟨fun p => SmashProduct.mk _ x₀ (E.obj.structureMap V T (hT V) (p.1.1, p.2)) p.1.2,
      continuous_quot_mk.comp (((E.obj.structureMap V T (hT V)).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst))⟩
  have hc : ∀ p, c.curry p ∞ = Z.obj.base T := fun p =>
    (congrArg φ.1 (Quot.sound ⟨.inl (E.obj.structureMap_infty V T (hT V) p.1), .inl rfl⟩)).trans φ.2
  ⟨fun p => ⟨c.curry p, hc p⟩, c.curry.continuous.subtype_mk hc⟩

/-- The point of `Z_V ≅ Ω^{T - V} Z_T` given by the loop `a ↦ φ(σ(e, a) ∧ x)`. -/
noncomputable def smashLevel (V : A) : C(E.obj.space V × X, Z.obj.space V) :=
  ⟨fun p => (Z.property V T (hT V)).homeomorph.symm (smashLoop hT φ V p),
    (Z.property V T (hT V)).homeomorph.symm.continuous.comp (smashLoop hT φ V).continuous⟩

theorem structureMap_smashLevel (V : A) (e : E.obj.space V) (x : X)
    (a : OnePoint ↥(T.1 ⊓ V.1ᗮ)) :
    Z.obj.structureMap V T (hT V) (smashLevel hT φ V (e, x), a) =
      φ.1 (SmashProduct.mk _ x₀ (E.obj.structureMap V T (hT V) (e, a)) x) :=
  congrArg (fun ψ => ψ.1 a)
    ((Z.property V T (hT V)).homeomorph.apply_symm_apply (smashLoop hT φ V (e, x)))

theorem smash_eq_base {e : E.obj.space T} {x : X} (h : e = E.obj.base T ∨ x = x₀) :
    φ.1 (SmashProduct.mk _ x₀ e x) = Z.obj.base T :=
  (congrArg φ.1 (Quot.sound ⟨h, .inl rfl⟩)).trans φ.2

/-- The pairing of `E` and `X` into `Z` given by a based map `E_T ∧ X → Z_T` on the greatest
level. -/
noncomputable def smashPairing : SpacePairingHom E.obj x₀ Z.obj where
  map := smashLevel hT φ
  map_base_left V x := ext_top hT fun a => by
    rw [structureMap_smashLevel, Z.obj.structureMap_base]
    exact smash_eq_base φ (.inl (E.obj.structureMap_base V T (hT V) a))
  map_base_right V e := ext_top hT fun a => by
    rw [structureMap_smashLevel, Z.obj.structureMap_base]
    exact smash_eq_base φ (.inr rfl)
  map_structureMap V W h p x := ext_top hT fun b => by
    obtain ⟨e, a⟩ := p
    rw [structureMap_smashLevel]
    induction b using OnePoint.rec with
    | infty =>
      rw [Z.obj.structureMap_infty]
      exact smash_eq_base φ (.inl (E.obj.structureMap_infty W T (hT W) _))
    | coe b =>
      induction a using OnePoint.rec with
      | infty =>
        rw [Z.obj.structureMap_infty, Z.obj.structureMap_base, E.obj.structureMap_infty]
        exact smash_eq_base φ (.inl (E.obj.structureMap_base W T (hT W) _))
      | coe a =>
        rw [Z.obj.structureMap_trans, E.obj.structureMap_trans]
        exact (structureMap_smashLevel hT φ V e x _).symm

end Smash

section Real

/-- The whole line `ℝ`, as a level of the universe `ℝ` indexed on all its subspaces. -/
noncomputable abbrev realTop : IndexingSet.univ (U := ℝ) :=
  ⟨⊤, (inferInstance : FiniteDimensional ℝ ↥(⊤ : Submodule ℝ ℝ))⟩

/-- The zero subspace, as a level of the universe `ℝ` indexed on all its subspaces. -/
noncomputable abbrev realBot : IndexingSet.univ (U := ℝ) :=
  ⟨⊥, (inferInstance : FiniteDimensional ℝ ↥(⊥ : Submodule ℝ ℝ))⟩

theorem real_le_top (M : IndexingSet.univ (U := ℝ)) : M.1 ≤ realTop.1 := le_top

/-- Since `0` and `ℝ` are the only subspaces of `ℝ`, there is no chain `M < N < ℝ`. -/
theorem real_chain (M N : IndexingSet.univ (U := ℝ)) (hMN : M.1 ≤ N.1) :
    M = N ∨ N = realTop := by
  rcases eq_bot_or_eq_top N.1 with hN | hN
  · exact Or.inl (Subtype.ext (le_antisymm hMN (hN.le.trans bot_le)))
  · exact Or.inr (Subtype.ext hN)

variable {Z : Type v} [TopologicalSpace Z]
variable (z₀ : Z)

/-- The spectrum `Σ_ℝ Z` over the universe `ℝ` indexed on all its subspaces. Its level at `ℝ` is
`Z`, in the form `Ω⁰Z`, and its level at `0` is the loop space `Ω^ℝ Z`; evaluation of loops is the
structure map from the second to the first. -/
noncomputable def realLoopDesuspension :
    ShiftDesuspension.{0, v, v} realTop z₀ :=
  loopShiftDesuspension realTop real_le_top z₀ real_chain

/-- The difference `ℝ - 0` is `ℝ`. -/
noncomputable def realDiffBot :
    ↥(realTop.1 ⊓ realBot.1ᗮ) ≃ₜ ℝ :=
  (Homeomorph.setCongr
    (show ((realTop.1 ⊓ realBot.1ᗮ : Submodule ℝ ℝ) : Set ℝ) = Set.univ from by simp)).trans
      (Homeomorph.Set.univ ℝ)

/-- Precomposition with a homeomorphism `h : S ≅ T` identifies the based maps out of `S` with
those out of `T`. -/
def basedMapCongr {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (h : S ≃ₜ T) (s₀ : S) :
    ContinuousMap.BasedMap s₀ z₀ ≃ₜ ContinuousMap.BasedMap (h s₀) z₀ where
  toFun ψ := ⟨ψ.1.comp ⟨h.symm, h.symm.continuous⟩,
    (congrArg ψ.1 (h.symm_apply_apply s₀)).trans ψ.2⟩
  invFun χ := ⟨χ.1.comp ⟨h, h.continuous⟩, χ.2⟩
  left_inv ψ := by
    refine Subtype.ext (ContinuousMap.ext ?_)
    intro s
    exact congrArg ψ.1 (h.symm_apply_apply s)
  right_inv χ := by
    refine Subtype.ext (ContinuousMap.ext ?_)
    intro t
    exact congrArg χ.1 (h.apply_symm_apply t)
  continuous_toFun := ((ContinuousMap.continuous_precomp _).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((ContinuousMap.continuous_precomp _).comp
    continuous_subtype_val).subtype_mk _

/-- The level at `0` of the spectrum `Σ_ℝ Z` is the usual loop space `ΩZ`, the space of based maps
`S¹ = ℝ ∪ {∞} → Z`. -/
noncomputable def realLoopLevelBot : (realLoopDesuspension z₀).spectrum.obj.space realBot ≃ₜ
    ContinuousMap.BasedMap (∞ : OnePoint ℝ) z₀ :=
  basedMapCongr z₀ realDiffBot.onePointCongr ∞

end Real

end CoordinateFree.Sanity.TopLevel
