import Canon.AlgebraicTopology.Spectrum.EInfinityRing.ObstructionTheory
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadAlgebra

universe u v

open CategoryTheory CoordinateFree OnePoint

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.ObstructionTheory

section General

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- `f·1 = f` on `L[n]`. -/
theorem permRight_one {n : ℕ} (f : ℒ(n)) : f.permRight 1 = f := by
  obtain ⟨f⟩ := f
  simp only [LinearIsometrySpace.permRight, LinearIsometrySpace.mk.injEq]
  ext x
  rfl

/-- The identification `U¹ ≅ U`, `x ↦ x₀`, as a point of `L[1]`. -/
def iota : ℒ(1) := ⟨{
    toLinearMap := (LinearMap.proj 0).comp (WithLp.linearEquiv 2 ℝ (Fin 1 → U)).toLinearMap
    norm_map' := fun x => by
      rw [PiLp.norm_eq_of_L2 x, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      rfl }⟩

/-- `iota(V₀) = V₀`. -/
theorem iota_level (V : Fin 1 → 𝕌) : (IndexingSet.imageLevel (iota U) V).1 = (V 0).1 := by
  ext y
  simp only [IndexingSet.piLevel, Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact (z 0).2
  · intro hy
    exact ⟨_, ⟨fun i => ⟨y, Subsingleton.elim 0 i ▸ hy⟩, rfl⟩, rfl⟩

/-- The operations of the unit operad: one operation in arity `1`, none otherwise. -/
def unitOps : ℕ → Type
  | 1 => Unit
  | _ => Empty

instance (n : ℕ) : TopologicalSpace (unitOps n) := ⊥

instance (n : ℕ) : DiscreteTopology (unitOps n) := ⟨rfl⟩

instance : IsEmpty (unitOps 0) := inferInstanceAs (IsEmpty Empty)

instance (n : ℕ) : IsEmpty (unitOps (n + 2)) := inferInstanceAs (IsEmpty Empty)

/-- The augmentation of the unit operad: `1 ↦ iota`. -/
def unitAug : ∀ n, unitOps n → ℒ(n)
  | 1, _ => iota U
  | 0, e => isEmptyElim e
  | _ + 2, e => isEmptyElim e

/-- The unit operad `I` over `L`: `I[1] = {1}` over `U¹ ≅ U`, `I[n] = ∅` for `n ≠ 1`. -/
def unitSigma : SigmaObjectOverL.{u, 0} U where
  ops := unitOps
  act c _ := c
  act_one _ := rfl
  act_mul _ _ _ := rfl
  continuous_act _ := continuous_id
  aug n := ⟨unitAug U n, continuous_bot⟩
  aug_act {n} c σ := by
    match n, c with
    | 1, c =>
      obtain rfl := Subsingleton.elim σ 1
      exact (permRight_one U _).symm
    | 0, e => exact isEmptyElim e
    | _ + 2, e => exact isEmptyElim e

instance : IsEmpty ((unitSigma U).ops 0) := inferInstanceAs (IsEmpty Empty)

instance (n : ℕ) : IsEmpty ((unitSigma U).ops (n + 2)) := inferInstanceAs (IsEmpty Empty)

/-- The operation `1 ∈ I[1]` lies over `iota`. -/
theorem unit_level (t : (unitSigma U).ops 1) (V : Fin 1 → 𝕌) :
    (IndexingSet.imageLevel ((unitSigma U).aug 1 t) V).1 = (V 0).1 :=
  iota_level U V

variable {U}

/-- The identity multimap `X^(1) → iota*X`, `x at V ↦ i(x₀, 0)` at `W = V₀`. -/
def idSmash (X : Prespectrum.{u, v} 𝕌) : SmashPowerMap (iota U) X X where
  map V W h := (X.structureMap (V 0) W (h.trans (iota_level U V)).ge).comp
    ⟨fun x => (x 0, OnePoint.some 0), (continuous_apply 0).prodMk continuous_const⟩
  map_base V W h x i hx := by
    obtain rfl := Subsingleton.elim i 0
    change X.structureMap (V 0) W _ (x 0, OnePoint.some 0) = _
    rw [hx]
    exact X.structureMap_base _ _ _ _
  map_structureMap V V' hV W W' h h' hW x a b hb := by
    change X.structureMap (V' 0) W' _ (X.structureMap (V 0) (V' 0) (hV 0)
        (x 0, OnePoint.some (a 0)), OnePoint.some 0) =
      X.structureMap W W' hW (X.structureMap (V 0) W _ (x 0, OnePoint.some 0),
        OnePoint.some b)
    rw [X.structureMap_trans, X.structureMap_trans]
    congr 3
    refine Subtype.ext ?_
    change (a 0 : U) + 0 = 0 + (b : U)
    rw [add_zero, zero_add]
    exact hb.symm

/-- The Thom-space piece `{(1, w) : w ⊥ iota(⊕V)}` over a compact `K ∋ 1` is `W - V₀`. -/
def thomPiece (K : Set (unitOps 1)) (hK : () ∈ K) (V : Fin 1 → 𝕌) (W : 𝕌) :
    {p : unitOps 1 × W.1 // p.1 ∈ K ∧
      (p.2 : U) ∈ (IndexingSet.imageLevel (unitAug U 1 p.1) V).1ᗮ} ≃ₜ ↥(W.1 ⊓ (V 0).1ᗮ) where
  toFun p := ⟨p.1.2, p.1.2.2, unit_level U () V ▸ p.2.2⟩
  invFun y := ⟨((), ⟨y, y.2.1⟩), hK, (unit_level U () V).symm ▸ y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- The unit `η : I[1] ⋉ X^(1) → X`: the identity multimap at the operation `1`. -/
def unitHom (X : Prespectrum.{u, v} 𝕌) : TwistedSmashPowerHom ((unitSigma U).aug 1) X X where
  hom _ := idSmash X
  continuous_thom K _ V W hK := by
    by_cases hK1 : () ∈ K
    · have hle : (V 0).1 ≤ W.1 := unit_level U () V ▸ hK () hK1
      refine ((X.structureMap (V 0) W hle).continuous.comp
        (((continuous_apply 0).comp continuous_snd).prodMk
          ((thomPiece K hK1 V W).onePointCongr.continuous.comp continuous_fst))).congr ?_
      rintro ⟨q, x⟩
      induction q using OnePoint.rec with
      | infty => exact X.structureMap_infty _ _ _ _
      | coe p =>
        change X.structureMap (V 0) W hle (x 0, OnePoint.some _) =
          X.structureMap _ W _ (X.structureMap (V 0) _ _ (x 0, OnePoint.some 0),
            OnePoint.some _)
        rw [X.structureMap_trans]
        congr 3
        exact Subtype.ext (zero_add _).symm
    · refine (continuous_const (y := X.base W)).congr fun q => ?_
      obtain ⟨q, x⟩ := q
      induction q using OnePoint.rec with
      | infty => rfl
      | coe p => exact absurd p.2.1 hK1

/-- A statement about level families `V : Fin 1 → 𝕌` and points `x` of `∏ X_{Vᵢ}` holds once it
holds on the constant families `V = (v)`, `x = (y)`. -/
theorem fin_one_cases {X : Prespectrum.{u, v} 𝕌}
    (P : ∀ V : Fin 1 → 𝕌, (∀ i, X.space (V i)) → Prop)
    (hP : ∀ v (y : X.space v), P (fun _ => v) fun _ => y) V x : P V x := by
  suffices ∀ v V (hV : (fun _ : Fin 1 => v) = V) x, P V x from this _ V (funext fun i => by
    rw [Subsingleton.elim i 0]) x
  intro v V hV x
  subst hV
  convert hP v (x 0) using 1
  funext i
  rw [Subsingleton.elim i 0]

variable {X Y : Spectrum.{u, v} 𝕌}

/-- The map `X → Y` of a map `I[1] ⋉ X^(1) → Y`: its multimap at the operation `1` on
`V = (W)`, at level `W`. -/
def desc (g : TwistedSmashPowerHom ((unitSigma U).aug 1) X.obj Y.obj) : X ⟶ Y :=
  ObjectProperty.homMk
    { map := fun W => ((g.hom ()).map (fun _ => W) W (unit_level U () fun _ => W).symm).comp
        ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩
      map_base := fun W => (g.hom ()).map_base _ W _ _ 0 rfl
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          rw [X.obj.structureMap_infty, Y.obj.structureMap_infty]
          exact (g.hom ()).map_base _ W _ _ 0 rfl
        | coe a =>
          exact (g.hom ()).map_structureMap (fun _ => V) (fun _ => W) (fun _ => h) V W
            (unit_level U () fun _ => V).symm (unit_level U () fun _ => W).symm h (fun _ => x)
            (fun _ => a) a rfl }

/-- `desc g ∘ η = g`. -/
theorem desc_spec (g : TwistedSmashPowerHom ((unitSigma U).aug 1) X.obj Y.obj) (t : unitOps 1)
    (V : Fin 1 → 𝕌) (W : 𝕌) (h : W.1 = (IndexingSet.imageLevel ((unitSigma U).aug 1 t) V).1)
    (x : ∀ i, X.obj.space (V i)) :
    (desc g).hom.map W (((unitHom X.obj).hom t).map V W h x) = (g.hom t).map V W h x := by
  cases t
  revert W
  refine fin_one_cases (fun V x => ∀ W h, (desc g).hom.map W
    (((unitHom X.obj).hom ()).map V W h x) = (g.hom ()).map V W h x) ?_ V x
  intro v y W h
  obtain rfl : W = v := Subtype.ext (h.trans (unit_level U () _))
  change (g.hom ()).map _ W _ (fun _ => X.obj.structureMap W W _ (y, OnePoint.some 0)) = _
  rw [X.obj.structureMap_self]

/-- `desc g` is the only map with `φ ∘ η = g`. -/
theorem desc_unique (g : TwistedSmashPowerHom ((unitSigma U).aug 1) X.obj Y.obj) (φ : X ⟶ Y)
    (hφ : ∀ t V W h x, φ.hom.map W (((unitHom X.obj).hom t).map V W h x) =
      (g.hom t).map V W h x) : φ = desc g := by
  apply ObjectProperty.hom_ext
  apply Prespectrum.Hom.ext
  funext W
  ext x
  have := hφ () (fun _ => W) W (unit_level U () fun _ => W).symm fun _ => x
  change φ.hom.map W (X.obj.structureMap W W _ (x, OnePoint.some 0)) = _ at this
  rw [X.obj.structureMap_self] at this
  exact this

variable (X)

/-- `I[1] ⋉ X^(1) = X`, with unit the identity multimap. -/
def unitPower : TwistedSmashPower ((unitSigma U).aug 1) X where
  spectrum := X
  unit := unitHom X.obj
  universal _ g := ⟨desc g, desc_spec g, fun φ hφ => desc_unique g φ hφ⟩

/-- The unique map `∅ ⋉ X^(n) → Y`. -/
def emptyHom {T : Type*} [TopologicalSpace T] [IsEmpty T] {n : ℕ} (ξ : C(T, ℒ(n)))
    (X Y : Prespectrum.{u, v} 𝕌) : TwistedSmashPowerHom ξ X Y where
  hom t := isEmptyElim t
  continuous_thom _ _ _ _ _ := continuous_const.congr fun q => by
    obtain ⟨q, x⟩ := q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe q => exact isEmptyElim q.1.1

/-- The summand inclusions `ιₙ : I[n] ⋉ X^(n) → X` of `F_I(X) = X`. -/
def freeUnit : ∀ n, TwistedSmashPowerHom ((unitSigma U).aug n) X.obj X.obj
  | 1 => unitHom X.obj
  | 0 => emptyHom _ _ _
  | _ + 2 => emptyHom _ _ _

/-- Every map out of `I[1] ⋉ X^(1)` is `Σ₁`-invariant. -/
theorem isInvariant_one {Z : Prespectrum.{u, v} 𝕌}
    (g : TwistedSmashPowerHom ((unitSigma U).aug 1) X.obj Z) : g.IsInvariant := by
  intro σ c V W h h' x
  obtain rfl := Subsingleton.elim σ 1
  rfl

variable (U)

/-- The triple of the unit operad `I`: the identity monad, `I(X) = F_I(X) = X`. -/
def unitMonad : CategoryTheory.Monad (Spectrum.{u, v} 𝕌) :=
  CategoryTheory.Monad.id _

/-- The summand inclusions `ιₙ : I[n] ⋉ X^(n) → X` are natural in `X`. -/
theorem freeUnit_naturality {X Y : Spectrum.{u, v} 𝕌} (f : X ⟶ Y) : ∀ n c V W h x,
    f.hom.map W (((freeUnit X n).hom c).map V W h x) =
      ((freeUnit Y n).hom c).map V W h fun i => f.hom.map (V i) (x i) := by
  intro n c V W h x
  match n, c with
  | 1, c =>
    change f.hom.map W (X.obj.structureMap (V 0) W _ (x 0, OnePoint.some 0)) =
      Y.obj.structureMap (V 0) W _ (f.hom.map (V 0) (x 0), OnePoint.some 0)
    exact f.hom.map_structureMap _ _ _ _
  | 0, e => exact isEmptyElim e
  | _ + 2, e => exact isEmptyElim e

/-- The unit of the triple, the identity, is `ι₁` at the operation `1 ∈ I[1]`. -/
theorem freeUnit_one (X : Spectrum.{u, v} 𝕌) : ∀ (V : 𝕌) h (x : X.obj.space V),
    x = ((freeUnit X 1).hom ()).map (fun _ => V) V h fun _ => x :=
  fun V _ x => (X.obj.structureMap_self V x).symm

end General

open scoped Classical

local notation "𝕌ℝ" => (IndexingSet.univ : IndexingSet ℝ)

/-- `a ↦ [a ≠ ∞]` is continuous on the one-point compactification of a compact space, where `∞`
is isolated. -/
theorem continuous_decide_ne_infty {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    Continuous fun a : OnePoint X => decide (a ≠ ∞) := by
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · have : (fun a : OnePoint X => decide (a ≠ ∞)) ⁻¹' {false} = {∞} := by ext a; simp
    rw [this, OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)]
    simp [isCompact_univ]
  · have : (fun a : OnePoint X => decide (a ≠ ∞)) ⁻¹' {true} =
        Set.range ((↑) : X → OnePoint X) := by
      ext a; induction a using OnePoint.rec <;> simp
    rw [this]
    exact OnePoint.isOpenEmbedding_coe.isOpen_range

/-- The level `X_V` of `Ω^{ℝ-V} S⁰`: `S⁰ = {false, true}` at `V = ℝ`, the point `{false}` below. -/
abbrev BoolLevel (V : 𝕌ℝ) : Type := {b : Bool // b = true → V.1 = ⊤}

/-- The prespectrum `X_V = Ω^{ℝ-V} S⁰` over `U = ℝ`, `i(x, a) = x` for `a ≠ ∞`. -/
def boolPrespectrum : Prespectrum.{0, 0} 𝕌ℝ where
  space := BoolLevel
  base _ := ⟨false, fun h => absurd h Bool.false_ne_true⟩
  structureMap V W h :=
    { toFun := fun p => ⟨p.1.1 && decide (p.2 ≠ ∞), fun hb =>
        eq_top_mono h (p.1.2 (by simp only [Bool.and_eq_true] at hb; exact hb.1))⟩
      continuous_toFun := by
        refine continuous_prod_of_discrete_left.2 fun x => continuous_induced_rng.2 ?_
        show Continuous fun a : OnePoint ↥(W.1 ⊓ V.1ᗮ) => x.1 && decide (a ≠ ∞)
        by_cases hx : x.1 = true
        · have hV := x.2 hx
          have key : ∀ y : ℝ, y ∈ V.1ᗮ → y = 0 := by
            rw [hV, Submodule.top_orthogonal_eq_bot]; simp
          have : Subsingleton ↥(W.1 ⊓ V.1ᗮ) := ⟨fun a b =>
            Subtype.ext ((key _ a.2.2).trans (key _ b.2.2).symm)⟩
          have hf : (fun a : OnePoint ↥(W.1 ⊓ V.1ᗮ) => x.1 && decide (a ≠ ∞)) =
              fun a => decide (a ≠ ∞) := by funext a; simp [hx]
          exact hf ▸ continuous_decide_ne_infty
        · simp only [Bool.not_eq_true] at hx
          have hf : (fun a : OnePoint ↥(W.1 ⊓ V.1ᗮ) => x.1 && decide (a ≠ ∞)) =
              fun _ => false := by funext a; simp [hx]
          exact hf ▸ continuous_const }
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := Subtype.ext (by simp)
  structureMap_self _ _ := Subtype.ext (by simp)
  structureMap_trans _ _ _ _ _ _ _ _ := Subtype.ext (by simp)

instance (V : 𝕌ℝ) : DiscreteTopology (boolPrespectrum.space V) :=
  inferInstanceAs (DiscreteTopology (BoolLevel V))

/-- The value of `i_{V,W}`. -/
@[simp] theorem boolPrespectrum_structureMap_val (V W : 𝕌ℝ) (h : V.1 ≤ W.1)
    (p : boolPrespectrum.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    (boolPrespectrum.structureMap V W h p).1 = (p.1.1 && decide (p.2 ≠ ∞)) := rfl

/-- `X_V = Ω^{ℝ-V} S⁰` is a spectrum: `î_{V,W}` is inverted by evaluation at `0 ∈ S^{W-V}`. -/
theorem boolPrespectrum_isSpectrum : Prespectrum.IsSpectrum boolPrespectrum := by
  intro V W h
  have : FiniteDimensional ℝ V.1 := V.2
  have hconst : ∀ (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      (boolPrespectrum.base W)) (a : ↥(W.1 ⊓ V.1ᗮ)),
      φ.1 (a : OnePoint _) = φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _) :=
    fun φ a => PreconnectedSpace.constant inferInstance
      (φ.1.continuous.comp OnePoint.continuous_coe) (x := a) (y := 0)
  have hinv : ∀ φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      (boolPrespectrum.base W), (φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _)).1 = true → V.1 = ⊤ := by
    intro φ hφ
    by_contra hV
    have hS : W.1 ⊓ V.1ᗮ ≠ ⊥ := by
      intro hS
      have := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h
      rw [show V.1ᗮ ⊓ W.1 = ⊥ by rw [inf_comm]; exact hS, sup_bot_eq] at this
      exact hV (this.trans ((φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _)).2 hφ))
    have : Nontrivial ↥(W.1 ⊓ V.1ᗮ) := Submodule.nontrivial_iff_ne_bot.2 hS
    have h0 : φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _) = φ.1 ∞ :=
      PreconnectedSpace.constant inferInstance φ.1.continuous
    rw [h0, φ.2] at hφ
    exact Bool.false_ne_true hφ
  let e : boolPrespectrum.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      (boolPrespectrum.base W) :=
    { toFun := boolPrespectrum.adjointStructureMap V W h
      invFun := fun φ => ⟨(φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _)).1, hinv φ⟩
      left_inv := fun x => Subtype.ext (by
        change (boolPrespectrum.structureMap V W h
          (x, ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _))).1 = x.1
        simp)
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (boolPrespectrum.structureMap_infty V W h _).trans φ.2.symm
        | coe a =>
          refine Subtype.ext ?_
          change (boolPrespectrum.structureMap V W h (_, (a : OnePoint _))).1 = _
          rw [boolPrespectrum_structureMap_val, hconst φ a]
          simp)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
            (boolPrespectrum.base W) => φ.1 (OnePoint.some (0 : ↥(W.1 ⊓ V.1ᗮ))) :=
          (continuous_eval_const _).comp continuous_subtype_val
        exact continuous_subtype_val.comp h1 }
  exact e.isHomeomorph

/-- The spectrum `Ω^{ℝ-V} S⁰` over `U = ℝ` (`X_ℝ = S⁰`, `X_0 = *`). -/
def boolSpectrum : Spectrum.{0, 0} 𝕌ℝ := ⟨boolPrespectrum, boolPrespectrum_isSpectrum⟩

section Cotensor

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The cotensor `X^K` (levels `map(K, X_V)`) of a spectrum `X` by a locally compact space `K` is
a spectrum: `î_{V,W}` of `X^K` is `map(K, î_{V,W})` followed by the exchange
`map(K, Ω^{W-V} X_W) ≅ Ω^{W-V} map(K, X_W)` (exponential law, `K` and `S^{W-V}` locally
compact). -/
theorem cotensor_isSpectrum (X : Spectrum.{u, v} A) (K : Type) [TopologicalSpace K]
    [LocallyCompactSpace K] : Prespectrum.IsSpectrum (X.obj.cotensor K) := by
  intro V W h
  have : FiniteDimensional ℝ W.1 := A.finiteDimensional_of_mem _ W.2
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_of_le inf_le_left
  have e := X.property V W h
  let Φ : C(K, C(OnePoint ↥(W.1 ⊓ V.1ᗮ), X.obj.space W)) ≃ₜ
      C(OnePoint ↥(W.1 ⊓ V.1ᗮ), C(K, X.obj.space W)) :=
    Homeomorph.curry.symm.trans
      (((Homeomorph.prodComm _ _).arrowCongr (Homeomorph.refl _)).trans Homeomorph.curry)
  let g : C(X.obj.space V, C(OnePoint ↥(W.1 ⊓ V.1ᗮ), X.obj.space W)) :=
    ⟨fun x => (X.obj.adjointStructureMap V W h x).1, continuous_subtype_val.comp e.continuous⟩
  have hg : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨(Topology.IsEmbedding.subtypeVal.of_comp_iff).1 ?_, fun ψ => ?_⟩
  · exact Φ.isEmbedding.comp (ContinuousMap.isEmbedding_postcomp g hg)
  · let ζ := Φ.symm ψ.1
    have hζ : ∀ k, ζ k OnePoint.infty = X.obj.base W := fun k =>
      congrArg (fun f : C(K, X.obj.space W) => f k) ψ.2
    let z : C(K, X.obj.space V) := ⟨fun k => e.homeomorph.symm ⟨ζ k, hζ k⟩,
      e.homeomorph.symm.continuous.comp (ζ.continuous.subtype_mk _)⟩
    refine ⟨z, Subtype.ext (ContinuousMap.ext fun a => ContinuousMap.ext fun k => ?_)⟩
    exact congrArg (fun f : ContinuousMap.BasedMap _ _ => f.1 a)
      (e.homeomorph.apply_symm_apply ⟨ζ k, hζ k⟩)

/-- The spectrum `X^K`, `K` locally compact. -/
def cotensorSpectrum (X : Spectrum.{u, v} A) (K : Type) [TopologicalSpace K]
    [LocallyCompactSpace K] : Spectrum.{u, v} A :=
  ⟨X.obj.cotensor K, cotensor_isSpectrum X K⟩

end Cotensor

section SphereCotensor

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

local notation "𝕊" t:max => OnePoint (EuclideanSpace ℝ (Fin t))

/-- The structure map of an `I`-algebra is the identity (the unit law, `η = id`). -/
theorem unitMonad_algebra_a (E : (unitMonad.{u, v} U).Algebra) : E.a = 𝟙 E.A :=
  (Category.id_comp _).symm.trans E.unit

/-- Every map of spectra between `I`-algebras is a map of `I`-algebras. -/
def unitMonadHom {X Y : (unitMonad.{u, v} U).Algebra} (g : X.A ⟶ Y.A) : X ⟶ Y where
  f := g
  h := by
    rw [unitMonad_algebra_a Y, unitMonad_algebra_a X]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The `I`-algebra `E^K`: the spectrum `E^K` with the identity structure map. -/
def cotensorAlgebra (E : (unitMonad.{u, v} U).Algebra) (K : Type) [TopologicalSpace K]
    [LocallyCompactSpace K] : (unitMonad.{u, v} U).Algebra where
  A := cotensorSpectrum E.A K
  a := 𝟙 _
  unit := Category.comp_id _
  assoc := rfl

/-- The identity structure map on a spectrum, for a monad equal to that of `I`. -/
def unitStructureOfEq
    {M : CategoryTheory.Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))}
    (hM : M = unitMonad.{u, v} U)
    (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    {a : M.toFunctor.obj X ⟶ X //
      M.η.app X ≫ a = 𝟙 X ∧ M.μ.app X ≫ a = M.toFunctor.map a ≫ a} := by
  subst hM
  exact ⟨𝟙 _, Category.comp_id _, rfl⟩

/-- A spectrum as an algebra over a monad equal to that of `I`. -/
def unitAlgebraOfEq
    {M : CategoryTheory.Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))}
    (hM : M = unitMonad.{u, v} U)
    (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) : M.Algebra where
  A := X
  a := (unitStructureOfEq hM X).1
  unit := (unitStructureOfEq hM X).2.1
  assoc := (unitStructureOfEq hM X).2.2

/-- Every map of spectra is a map of algebras over a monad equal to that of `I`. -/
def unitHomOfEq
    {M : CategoryTheory.Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))}
    (hM : M = unitMonad.{u, v} U) {X Y : M.Algebra} (g : X.A ⟶ Y.A) : X ⟶ Y where
  f := g
  h := by
    subst hM
    exact (unitMonadHom (X := X) (Y := Y) g).h

open ComplementaryLemmas in
/-- The algebra `E^{S^t}` over `E`, for an operad monad `T` whose triple is that of the unit operad
`I`: the cotensor `E^{S^t}` (levels `map(S^t, E_V)`), the evaluations `ev_s` (maps of
`I`-algebras), and every map of spectra into `E^{S^t}` a map of `I`-algebras. -/
def sphereCotensor {C : OperadOverL.{u, 0} U} (T : ComplementaryLemmas.OperadMonad.{u, v, 0} C)
    (hT : T.toMonad = unitMonad.{u, v} U) (E : T.toMonad.Algebra) (t : ℕ) :
    T.SphereCotensor E t where
  alg := unitAlgebraOfEq hT (cotensorSpectrum E.A (𝕊 t))
  iso := Iso.refl _
  eval s := unitHomOfEq hT (ObjectProperty.homMk (E.A.obj.evalCotensor s))
  eval_f _ := (Category.id_comp _).symm
  lift _ g _ := ⟨unitHomOfEq hT g, rfl⟩

end SphereCotensor

/-- The `I`-algebra `Ω^{ℝ-V} S⁰` over `U = ℝ` (structure map the identity). -/
def boolAlgebra : (unitMonad.{0, 0} ℝ).Algebra where
  A := boolSpectrum
  a := 𝟙 _
  unit := Category.comp_id _
  assoc := rfl

open ComplementaryLemmas in
/-- The `I`-algebra `E^{S¹}` over `E = Ω^{ℝ-V} S⁰`, `U = ℝ`, for an operad monad `T` whose triple
is that of the unit operad `I`: levels `map(S¹, E_V)` (`map(S¹, S⁰)` at `V = ℝ`), the evaluations
`ev_s`, `s ∈ S¹`, maps of `I`-algebras, augmentation `ev_∞`. -/
def boolSphereCotensor {C : OperadOverL.{0, 0} ℝ} (T : ComplementaryLemmas.OperadMonad.{0, 0, 0} C)
    (hT : T.toMonad = unitMonad.{0, 0} ℝ) :
    T.SphereCotensor (unitAlgebraOfEq hT boolAlgebra.A) 1 :=
  sphereCotensor T hT (unitAlgebraOfEq hT boolAlgebra.A) 1

end HT.Witnesses.AlgebraicTopology.Spectrum.EInfinityRing.ObstructionTheory
