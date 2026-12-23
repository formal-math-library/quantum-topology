import Canon.AlgebraicTopology.Spectrum.Pullback.GPrespectrum
import Canon.Lemmas.ComplementaryLemmas.LoopColimit.CompactOpen

universe u

open OnePoint Topology CoordinateFree

noncomputable section

namespace SymmetricSpectrum

/-- The symmetric spectrum with every `Tₙ = Bool` (discrete, based at `false`), trivial
`Σₙ`-actions and null structure maps `σ(x, t) = false`. -/
def boolNull : SymmetricSpectrum.{0} where
  X _ := Bool
  cg _ := inferInstance
  wh _ _ _ := isClosed_discrete _
  base _ := false
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := false
  kcont_σ _ := Continuous.continuousGeneratedBy continuous_const
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant _ m _ _ _ p := by cases m <;> cases p <;> rfl

/-- The null loop `Sᵐ → Tₖ` of `boolNull`, constant at `false`. -/
def boolNullLoop (m k : ℕ) : ContinuousMap.BasedMap (∞ : sphere m) (boolNull.base k) :=
  ⟨ContinuousMap.const _ false, rfl⟩

/-- A k-space with a continuous injection into a weak Hausdorff space is weak Hausdorff. -/
theorem _root_.ComplementaryLemmas.weakHausdorffSpace_of_injective {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactlyGeneratedSpace X] [WeakHausdorffSpace.{u} Y] {f : X → Y}
    (hf : Continuous f) (hi : Function.Injective f) : WeakHausdorffSpace.{u} X := by
  have : IsGeneratedBy KTop.KTest.{u} X := (KTop.isGeneratedBy_iff X).2 inferInstance
  refine KTop.wh_of_isClosed_diag (GeneratedByTopCat.of X) ?_
  refine (WithGeneratedByTopology.isClosed_iff (X := KTop.KTest.{u}) (Y := X × X)).2 fun K g => ?_
  have h := KTop.isClosed_eq_of_wh K ⟨_, hf.comp (ContinuousMap.fst.comp g).continuous⟩
    ⟨_, hf.comp (ContinuousMap.snd.comp g).continuous⟩
  exact (congrArg IsClosed (Set.ext fun k => hi.eq_iff :
    {k | f (g k).1 = f (g k).2} = {k | (g k).1 = (g k).2})).mp h

/-- A loop `γ ∈ Ω⁰Tₖ` has a transition `γ' ∈ Ω¹Tₖ₊₁`, `γ'(v) = σ(γ(*), v)`: `t ↦ σ(x, t)` is
continuous on `S¹`, since `σ` is k-continuous and `t ↦ (x, t)` is a map from the compact
Hausdorff space `S¹`. -/
theorem exists_basedMap_σ_zero (T : SymmetricSpectrum.{u}) (k : ℕ)
    (γ : ContinuousMap.BasedMap (∞ : sphere 0) (T.base k)) :
    ∃ γ' : ContinuousMap.BasedMap (∞ : sphere (0 + 1)) (T.base (k + 1)),
      ∀ v : Fin (0 + 1) → ℝ, γ'.1 (v : sphere (0 + 1)) =
        T.σ k (γ.1 (Fin.init v : sphere 0))
          ((fun _ => v (Fin.last 0) : Fin 1 → ℝ) : sphere 1) := by
  have hσ : Continuous (T.σ k (γ.1 (Fin.elim0 : Fin 0 → ℝ))) :=
    (T.kcont_σ k (i := CompHaus.of (ULift.{u} (sphere 1)))
      ⟨fun p => (γ.1 (Fin.elim0 : Fin 0 → ℝ), ULift.down p), by fun_prop⟩).comp
      continuous_uliftUp
  refine ⟨⟨⟨T.σ k (γ.1 (Fin.elim0 : Fin 0 → ℝ)), hσ⟩, T.σ_infty k _⟩, fun v => ?_⟩
  have hv : v = fun _ => v (Fin.last 0) :=
    funext fun i => by rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0)]
  have h0 : (Fin.init v : Fin 0 → ℝ) = Fin.elim0 := funext fun i => i.elim0
  change T.σ k _ _ = _
  rw [h0, ← hv]

/-- The slice of a loop `γ ∈ Ωᵐ⁺¹Y` at a first coordinate `s`: `w ↦ γ(s, w)` is a loop in
`ΩᵐY` (`w ↦ (s, w)` is a closed embedding, so it extends to `Sᵐ → Sᵐ⁺¹` fixing `∞`). -/
theorem exists_basedMap_cons {Y : Type u} [TopologicalSpace Y] {y : Y} (m : ℕ)
    (γ : ContinuousMap.BasedMap (∞ : sphere (m + 1)) y) (s : ℝ) :
    ∃ δ : ContinuousMap.BasedMap (∞ : sphere m) y, ∀ w : Fin m → ℝ,
      δ.1 (w : sphere m) = γ.1 ((Fin.cons s w : Fin (m + 1) → ℝ) : sphere (m + 1)) := by
  have hc : Continuous (fun w : Fin m → ℝ => (Fin.cons s w : Fin (m + 1) → ℝ)) := by
    fun_prop
  have he : IsClosedEmbedding (fun w : Fin m → ℝ => (Fin.cons s w : Fin (m + 1) → ℝ)) :=
    Function.LeftInverse.isClosedEmbedding (f := fun v : Fin (m + 1) → ℝ => Fin.tail v)
      (fun w => Fin.tail_cons (α := fun _ => ℝ) s w) (by fun_prop) hc
  have hm : Continuous
      (OnePoint.map (fun w : Fin m → ℝ => (Fin.cons s w : Fin (m + 1) → ℝ))) :=
    OnePoint.continuous_map hc (by
      rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
      exact he.tendsto_cocompact)
  exact ⟨⟨γ.1.comp ⟨_, hm⟩, γ.2⟩, fun _ => rfl⟩

/-- Along the identity isometry the pullback `f*X` of Mandell–May I.7.3 has the levels of `X`:
`(id*X)(V) = X(V)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition I.7.3.
Catalogue: ht-def-pullback-prespectrum-f-x-along-a-linear-isometry. -/
theorem _root_.CoordinateFree.Prespectrum.pullback_id_space {U : Type u} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (X : Prespectrum.{u, u} (IndexingSet.univ (U := U)))
    (V : (IndexingSet.univ : IndexingSet U)) :
    (X.pullback (LinearIsometry.id : U →ₗᵢ[ℝ] U)).space V = X.space V := by
  have hV : IndexingSet.mapIsometry (LinearIsometry.id : U →ₗᵢ[ℝ] U) V = V :=
    Subtype.ext (Submodule.map_id V.1)
  exact congrArg X.space hV

/-- Mandell–May I.7.3: for a linear isometry `f : U → U`, `f*X` is a spectrum if `X` is.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition I.7.3.
Catalogue: ht-def-pullback-prespectrum-f-x-along-a-linear-isometry. -/
theorem _root_.CoordinateFree.Prespectrum.isSpectrum_pullback_self {U : Type u}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (f : U →ₗᵢ[ℝ] U)
    (X : Prespectrum.{u, u} (IndexingSet.univ (U := U))) (hX : Prespectrum.IsSpectrum X) :
    Prespectrum.IsSpectrum (X.pullback f) :=
  ((Spectrum.pullback f).obj ⟨X, hX⟩).2

/-- Every point of `Eₙ` is `ι_{n,m}(γ)` for some loop `γ ∈ ΩᵐTₙ₊ₘ` (the cocone is jointly
surjective, as for a colimit of spaces).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §I.8, unnumbered (prose, p. 27).
Catalogue: ht-con-the-spectrum-e-x. -/
theorem LoopColimitSpectrum.exists_ι_eq {T : SymmetricSpectrum.{u}} (E : T.LoopColimitSpectrum)
    (n : ℕ) (x : E.space n) : ∃ m k h γ, E.ι n m k h γ = x := by
  have := E.cg n
  have := E.wh n
  -- the points in the images of the cocone maps, with the k-topology of the subspace
  let S : Type u := {x : E.space n // ∃ m k h γ, E.ι n m k h γ = x}
  let Z : Type u := WithGeneratedByTopology KTop.KTest.{u} S
  have hZ : Continuous fun z : Z => (KTop.fromK z).1 :=
    continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv
  have : CompactlyGeneratedSpace Z := (KTop.isGeneratedBy_iff Z).1 inferInstance
  have : WeakHausdorffSpace.{u} Z := ComplementaryLemmas.weakHausdorffSpace_of_injective hZ
    (Subtype.val_injective.comp (WithGeneratedByTopology.equiv (X := KTop.KTest.{u})).injective)
  obtain ⟨e, he, -⟩ := E.isColimit n Z (fun m k h γ => KTop.toK ⟨E.ι n m k h γ, m, k, h, γ, rfl⟩)
    (fun m k h K f => (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTop.KTest.{u})
      (Y := K) _).2 ((E.continuous_ι n m k h f).subtype_mk _))
    (fun m k h γ γ' hγ => congrArg KTop.toK (Subtype.ext (E.ι_suspend n m k h γ γ' hγ)))
  have key : (⟨_, hZ.comp e.continuous⟩ : C(E.space n, E.space n)) = ContinuousMap.id _ :=
    (E.isColimit n (E.space n) (E.ι n) (E.continuous_ι n) (E.ι_suspend n)).unique
      (fun m k h γ => congrArg (fun z : Z => (KTop.fromK z).1) (he m k h γ)) fun _ _ _ _ => rfl
  obtain ⟨m, k, h, γ, hγ⟩ := (KTop.fromK (e x)).2
  exact ⟨m, k, h, γ, hγ.trans (DFunLike.congr_fun key x)⟩

/-- If every structure map of `T` is null, every cocone map `ι_{n,m}` is constant at the
basepoint: `γ` and the constant loop have the same transition `Ωᵐσ̃ γ = *`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §I.8, unnumbered (prose, p. 27).
Catalogue: ht-con-the-spectrum-e-x. -/
theorem LoopColimitSpectrum.ι_eq_base_of_null {T : SymmetricSpectrum.{u}}
    (hT : ∀ k x t, T.σ k x t = T.base (k + 1)) (E : T.LoopColimitSpectrum) (n m k : ℕ)
    (h : n + m = k) (γ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k)) :
    E.ι n m k h γ = E.base n := by
  rw [← E.ι_suspend n m k h γ ⟨ContinuousMap.const _ (T.base (k + 1)), rfl⟩
    (fun _ => (hT _ _ _).symm)]
  exact E.ι_base _ _ _ _

/-- Degenerate case: if every structure map of `T` is null (e.g. `T` a point), every `Eₙ` is a
point.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §I.8, unnumbered (prose, p. 27).
Catalogue: ht-con-the-spectrum-e-x. -/
theorem LoopColimitSpectrum.subsingleton_space_of_null {T : SymmetricSpectrum.{u}}
    (hT : ∀ k x t, T.σ k x t = T.base (k + 1)) (E : T.LoopColimitSpectrum) (n : ℕ) :
    Subsingleton (E.space n) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨m, k, h, γ, rfl⟩ := E.exists_ι_eq n x
  obtain ⟨m', k', h', γ', rfl⟩ := E.exists_ι_eq n y
  rw [E.ι_eq_base_of_null hT, E.ι_eq_base_of_null hT]

/-- `E(boolNull)` exists, with every `Eₙ` a point: the loops `Ω⁰Tₙ = Bool` are identified by
the null transitions, so the colimit of `Bool → Ω¹Tₙ₊₁ → ⋯` is a point and `ΩEₙ₊₁ = Eₙ`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §I.8, unnumbered (prose, p. 27).
Catalogue: ht-con-the-spectrum-e-x. -/
theorem nonempty_loopColimitSpectrum_boolNull : Nonempty boolNull.LoopColimitSpectrum := by
  refine ⟨{
    space := fun _ => PUnit
    cg := fun _ => inferInstance
    wh := fun _ => ⟨fun _ _ => isClosed_discrete _⟩
    base := fun _ => PUnit.unit
    ι := fun _ _ _ _ _ => PUnit.unit
    continuous_ι := fun _ _ _ _ _ _ => continuous_const
    ι_base := fun _ _ _ _ => rfl
    ι_suspend := fun _ _ _ _ _ _ _ => rfl
    isColimit := ?_
    loopEquiv := fun _ =>
      { toFun := fun _ => ⟨ContinuousMap.const _ PUnit.unit, rfl⟩
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl) }
    continuous_loopEquiv := fun _ _ _ => continuous_const
    continuous_loopEquiv_symm := fun _ _ _ => continuous_const
    loopEquiv_ι := fun _ _ _ _ _ _ _ _ => rfl }⟩
  intro n Z _ _ _ φ _ hc
  have hnull : ∀ m k (h : n + m = k), φ m k h (boolNullLoop m k) =
      φ 0 n (Nat.add_zero n) (boolNullLoop 0 n) := by
    intro m
    induction m with
    | zero => rintro k rfl; rfl
    | succ m ih =>
      intro k h
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨n + m, by omega⟩
      exact (hc m k (by omega) (boolNullLoop m k) (boolNullLoop (m + 1) (k + 1)) fun _ => rfl).trans
        (ih k (by omega))
  refine ⟨ContinuousMap.const _ (φ 0 n (Nat.add_zero n) (boolNullLoop 0 n)), fun m k h γ => ?_,
    fun e he => ContinuousMap.ext fun _ => he 0 n (Nat.add_zero n) (boolNullLoop 0 n)⟩
  exact ((hc m k h γ (boolNullLoop (m + 1) (k + 1)) fun _ => rfl).symm.trans
    (hnull (m + 1) (k + 1) (by omega))).symm

/-- The structure map `Eₙ ≅ ΩEₙ₊₁` of the spectrum `E` is based: it sends the basepoint of `Eₙ`
to the constant loop at the basepoint of `Eₙ₊₁` (the basepoint is `ι_{n,1}` of the constant loop,
whose slices are constant loops).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §I.8, unnumbered (prose, p. 27).
Catalogue: ht-con-the-spectrum-e-x. -/
theorem LoopColimitSpectrum.loopEquiv_base {T : SymmetricSpectrum.{u}}
    (E : T.LoopColimitSpectrum) (n : ℕ) :
    E.loopEquiv n (E.base n) = ⟨ContinuousMap.const _ (E.base (n + 1)), rfl⟩ := by
  apply Subtype.ext
  ext p
  induction p using OnePoint.rec with
  | infty => exact (E.loopEquiv n (E.base n)).2
  | coe x =>
    have hx : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [← E.ι_base n 1 (n + 1) rfl, hx]
    refine (E.loopEquiv_ι n 0 (n + 1) rfl ⟨ContinuousMap.const _ (T.base (n + 1)), rfl⟩ (x 0)
      ⟨ContinuousMap.const _ (T.base (n + 1)), rfl⟩ fun _ => rfl).trans ?_
    exact E.ι_base _ _ _ _

/-- The structure map `Eₙ ≅ ΩEₙ₊₁` is determined by the cocone: any map
`L : Eₙ → ΩEₙ₊₁` with `L[γ] = (s ↦ [γ(s, –)])` is `E.loopEquiv n` (the `ι_{n,m}` are jointly
surjective, and a loop in `Ω⁰Tₖ` is moved to `Ω¹Tₖ₊₁` by its transition).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §I.8, unnumbered (prose, p. 27).
Catalogue: ht-con-the-spectrum-e-x. -/
theorem LoopColimitSpectrum.eq_loopEquiv {T : SymmetricSpectrum.{u}}
    (E : T.LoopColimitSpectrum) (n : ℕ)
    (L : E.space n → ContinuousMap.BasedMap (∞ : sphere 1) (E.base (n + 1)))
    (hL : ∀ m k (h : n + (m + 1) = k)
      (γ : ContinuousMap.BasedMap (∞ : sphere (m + 1)) (T.base k)) (s : ℝ)
      (δ : ContinuousMap.BasedMap (∞ : sphere m) (T.base k)),
      (∀ w : Fin m → ℝ, δ.1 (w : sphere m) =
        γ.1 ((Fin.cons s w : Fin (m + 1) → ℝ) : sphere (m + 1))) →
      (L (E.ι n (m + 1) k h γ)).1 ((fun _ => s : Fin 1 → ℝ) : sphere 1) =
        E.ι (n + 1) m k (by omega) δ) :
    L = E.loopEquiv n := by
  have key : ∀ m k (h : n + (m + 1) = k)
      (γ : ContinuousMap.BasedMap (∞ : sphere (m + 1)) (T.base k)),
      L (E.ι n (m + 1) k h γ) = E.loopEquiv n (E.ι n (m + 1) k h γ) := by
    intro m k h γ
    apply Subtype.ext
    ext p
    induction p using OnePoint.rec with
    | infty => exact (L _).2.trans (E.loopEquiv n _).2.symm
    | coe x =>
      have hx : x = fun _ => x 0 := funext fun i => by rw [Subsingleton.elim i 0]
      obtain ⟨δ, hδ⟩ := exists_basedMap_cons m γ (x 0)
      rw [hx]
      exact (hL m k h γ (x 0) δ hδ).trans (E.loopEquiv_ι n m k h γ (x 0) δ hδ).symm
  refine funext fun x => ?_
  obtain ⟨m, k, h, γ, rfl⟩ := E.exists_ι_eq n x
  cases m with
  | succ m => exact key m k h γ
  | zero =>
    obtain ⟨γ', hγ'⟩ := T.exists_basedMap_σ_zero k γ
    rw [← E.ι_suspend n 0 k h γ γ' hγ']
    exact key 0 (k + 1) _ γ'

end SymmetricSpectrum

/-! ### Examples and uniqueness -/

namespace ComplementaryLemmas.LoopColimit

open KTop

variable {T : SymmetricSpectrum.{u}}

/-- The spectrum `E(T)` of a symmetric spectrum `T` whose structure maps `Tₖ → ΩTₖ₊₁` are
inclusions. -/
def loopColimitSpectrum (hT : IsInclusion T) : T.LoopColimitSpectrum where
  space := Level T
  cg := fun n => (isGeneratedBy_iff (Level T n)).1 inferInstance
  wh := fun _ => ⟨fun _ f => isClosed_range hT f⟩
  base := levelBase T
  ι := incl
  continuous_ι := fun _ _ _ h => kContinuous_incl h
  ι_base := fun _ _ _ h => incl_const h
  ι_suspend := fun n m k h γ γ' hγ => by rw [eq_suspend hγ, incl_suspend h]
  isColimit := fun n Z _ _ _ φ hφ hc => existsUnique_desc φ hφ fun m k h γ =>
    hc m k h γ (suspend γ) fun _ => rfl
  loopEquiv := loopEquiv hT
  continuous_loopEquiv := fun n => (continuous_loopEquiv hT n).continuousGeneratedBy
  continuous_loopEquiv_symm := fun n => kContinuous_loopEquiv_symm hT n
  loopEquiv_ι := fun n m k h γ s δ hδ => by
    have e : slice γ ((fun _ => s : Fin 1 → ℝ) : sphere 1) = δ := by
      refine Subtype.ext (ContinuousMap.ext fun p => ?_)
      induction p using OnePoint.rec with
      | infty => exact (slice γ _).2.trans δ.2.symm
      | coe w => rw [slice_apply, consPt_coe, hδ]
    rw [← e]
    exact congrArg (fun φ : LevelLoops T n => φ.1 _) (loopMap_incl h γ)

/-- **The sphere spectrum has a spectrum `E(S)`**, with `Eₙ = colimₘ ΩᵐSⁿ⁺ᵐ`. -/
theorem nonempty_loopColimitSpectrum_sphere : Nonempty sphereSpectrum.LoopColimitSpectrum :=
  ⟨loopColimitSpectrum isInclusion_sphereSpectrum⟩

/-- The spectrum `E(T)` is unique: exactly one homeomorphism between the `n`-th spaces of two such
spectra is compatible with the maps from the loop spaces. -/
theorem existsUnique_homeomorph (E E' : T.LoopColimitSpectrum) (n : ℕ) :
    ∃! e : E.space n ≃ₜ E'.space n, ∀ m k h γ, e (E.ι n m k h γ) = E'.ι n m k h γ := by
  have := E.cg n
  have := E.wh n
  have := E'.cg n
  have := E'.wh n
  obtain ⟨f, hf, -⟩ :=
    E.isColimit n (E'.space n) (E'.ι n) (E'.continuous_ι n) (E'.ι_suspend n)
  obtain ⟨g, hg, -⟩ := E'.isColimit n (E.space n) (E.ι n) (E.continuous_ι n) (E.ι_suspend n)
  refine ⟨⟨⟨f, g, fun x => ?_, fun x => ?_⟩, f.continuous, g.continuous⟩, hf, fun e he => ?_⟩
  · obtain ⟨m, k, h, γ, rfl⟩ := E.exists_ι_eq n x
    rw [hf, hg]
  · obtain ⟨m, k, h, γ, rfl⟩ := E'.exists_ι_eq n x
    rw [hg, hf]
  · refine Homeomorph.ext fun x => ?_
    obtain ⟨m, k, h, γ, rfl⟩ := E.exists_ι_eq n x
    exact (he m k h γ).trans (hf m k h γ).symm

/-- Based maps `Sᵐ → Tₖ` with the same image in `E(T)` agree when the structure maps of `T` are
inclusions. -/
theorem ι_injective (hT : IsInclusion T) (E : T.LoopColimitSpectrum) (n m k : ℕ) (h : n + m = k) :
    Function.Injective (E.ι n m k h) := fun γ δ e => by
  obtain ⟨f, hf, -⟩ := existsUnique_homeomorph E (loopColimitSpectrum hT) n
  exact incl_injective hT h ((hf m k h γ).symm.trans ((congrArg f e).trans (hf m k h δ)))

/-- The space `E₀` of the sphere spectrum has more than one point: the identity of `S⁰` is not the
base point. -/
theorem nontrivial_space_sphere (E : sphereSpectrum.LoopColimitSpectrum) :
    Nontrivial (E.space 0) := by
  refine ⟨E.ι 0 0 0 rfl ⟨ContinuousMap.id _, rfl⟩, E.base 0, fun h => ?_⟩
  rw [← E.ι_base 0 0 0 rfl] at h
  have h0 := congrArg (fun γ => γ.1 ((0 : Fin 0 → ℝ) : sphere 0))
    (ι_injective isInclusion_sphereSpectrum E 0 0 0 rfl h)
  exact coe_ne_infty _ h0

end ComplementaryLemmas.LoopColimit
