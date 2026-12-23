import Canon.AlgebraicTopology.Spectrum.Sequential.StableModelStructure
import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.Spectrum.StableModelStructureSanity

variable {A B C : Spectrum.{u}}

/-- `E⁰(f ≫ g) = E⁰f ∘ E⁰g`, pointwise. -/
theorem precomp_comp (f : A ⟶ B) (g : B ⟶ C) (E : Spectrum.{u}) (x : HomotopyClasses C E) :
    homotopyClassesPrecomp (f ≫ g) E x =
      homotopyClassesPrecomp f E (homotopyClassesPrecomp g E x) := by
  obtain ⟨b, rfl⟩ := Quot.exists_rep x
  exact congrArg (Quot.mk _) (Category.assoc f g b)

/-- `E⁰(𝟙 A) = id`, pointwise. -/
theorem precomp_id (E : Spectrum.{u}) (x : HomotopyClasses A E) :
    homotopyClassesPrecomp (𝟙 A) E x = x := by
  obtain ⟨b, rfl⟩ := Quot.exists_rep x
  exact congrArg (Quot.mk _) (Category.id_comp b)

/-- Homotopic maps induce the same map on homotopy classes. -/
theorem precomp_eq_of_homotopy {f f' : A ⟶ B} (H : Homotopy f f') (E : Spectrum.{u}) :
    homotopyClassesPrecomp f E = homotopyClassesPrecomp f' E := by
  funext x
  obtain ⟨b, rfl⟩ := Quot.exists_rep x
  exact Quot.sound ⟨H.postcomp b⟩

/-- Degenerate case: every isomorphism of spectra is a stable equivalence.
Catalogue: ht-def-stable-equivalence-of-non-symmetric-spectra. -/
theorem stableEquivalences_of_isIso (f : A ⟶ B) [IsIso f] : stableEquivalences f := by
  intro E
  intros
  refine Function.bijective_iff_has_inverse.mpr
    ⟨homotopyClassesPrecomp (inv f) E, fun x => ?_, fun x => ?_⟩
  · rw [← precomp_comp, IsIso.inv_hom_id, precomp_id]
  · rw [← precomp_comp, IsIso.hom_inv_id, precomp_id]

/-- Two out of three: if `f` and `f ≫ g` are stable equivalences, so is `g`.
Catalogue: ht-def-stable-equivalence-of-non-symmetric-spectra. -/
theorem stableEquivalences_of_comp (f : A ⟶ B) (g : B ⟶ C) (hf : stableEquivalences f)
    (hfg : stableEquivalences (f ≫ g)) : stableEquivalences g := by
  intro E
  have key : Function.Bijective (homotopyClassesPrecomp f E) →
      Function.Bijective (homotopyClassesPrecomp (f ≫ g) E) →
      Function.Bijective (homotopyClassesPrecomp g E) := fun h1 h2 => by
    have hc : homotopyClassesPrecomp (f ≫ g) E =
        homotopyClassesPrecomp f E ∘ homotopyClassesPrecomp g E :=
      funext fun x => precomp_comp f g E x
    rw [hc] at h2
    exact (h1.of_comp_iff' _).mp h2
  have h1 := hf E
  have h2 := hfg E
  intros
  apply key <;> apply_assumption <;> assumption

/-- Homotopy invariance: a map homotopic to a stable equivalence is a stable equivalence.
Catalogue: ht-def-stable-equivalence-of-non-symmetric-spectra. -/
theorem stableEquivalences_of_homotopy {f f' : A ⟶ B} (H : Homotopy f f')
    (hf : stableEquivalences f) : stableEquivalences f' := by
  intro E
  have h := hf E
  rw [precomp_eq_of_homotopy H E] at h
  exact h

/-- Agreement: a map of symmetric spectra is a level trivial fibration exactly when its underlying
map of spectra is one (HSS §4.2: the level notions of `Sp^N` are those of `Sp^Σ`).
Catalogue: ht-def-stable-cofibration-of-non-symmetric-spectra. -/
theorem levelTrivialFibrations_underlying_iff {X Y : SSet.SymmetricSpectrum.{u}} (g : X ⟶ Y) :
    SSet.SymmetricSpectrum.levelTrivialFibrations g ↔
      levelTrivialFibrations (SSet.SymmetricSpectrum.underlying.map g) :=
  Iff.rfl

/-- Stable cofibrations are stable under cobase change: in a pushout square the map opposite a
stable cofibration is a stable cofibration.
Catalogue: ht-def-stable-cofibration-of-non-symmetric-spectra. -/
theorem stableCofibrations_of_isPushout {P Q R S : Spectrum.{u}} {t : P ⟶ Q} {i : P ⟶ R}
    {i' : Q ⟶ S} {b : R ⟶ S} (sq : IsPushout t i i' b) (hi : stableCofibrations i) :
    stableCofibrations i' := by
  have : stableCofibrations.{u}.IsStableUnderCobaseChange := by
    unfold stableCofibrations; infer_instance
  exact MorphismProperty.of_isPushout sq hi

/-- A map that is both a stable cofibration and a level trivial fibration is an isomorphism (it
lifts against itself).
Catalogue: ht-def-stable-cofibration-of-non-symmetric-spectra. -/
theorem isIso_of_stableCofibrations_of_levelTrivialFibrations {f : A ⟶ B}
    (hc : stableCofibrations f) (ht : levelTrivialFibrations f) : IsIso f := by
  have := hc f ht
  have sq : CommSq (𝟙 A) f f (𝟙 B) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- Stable fibrations are stable under base change: in a pullback square the map opposite a
stable fibration is a stable fibration.
Catalogue: ht-def-stable-fibration-of-non-symmetric-spectra. -/
theorem stableFibrations_of_isPullback {P Q R S : Spectrum.{u}} {t : P ⟶ Q} {l : P ⟶ R}
    {r : Q ⟶ S} {b : R ⟶ S} (sq : IsPullback t l r b) (hr : stableFibrations r) :
    stableFibrations l := by
  have : stableFibrations.{u}.IsStableUnderBaseChange := by
    unfold stableFibrations; infer_instance
  exact MorphismProperty.of_isPullback sq hr

/-- A map that is at once a stable cofibration, a stable equivalence and a stable fibration is an
isomorphism (it lifts against itself).
Catalogue: ht-def-stable-fibration-of-non-symmetric-spectra. -/
theorem isIso_of_stableCofibrations_of_stableEquivalences_of_stableFibrations {f : A ⟶ B}
    (hc : stableCofibrations f) (he : stableEquivalences f) (hp : stableFibrations f) :
    IsIso f := by
  have := hp f ⟨hc, he⟩
  have sq : CommSq (𝟙 A) f f (𝟙 B) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩

/-- Degenerate case: every isomorphism of spectra is a stable cofibration.
Catalogue: ht-def-stable-cofibration-of-non-symmetric-spectra. -/
theorem stableCofibrations_of_isIso (f : A ⟶ B) [IsIso f] : stableCofibrations f :=
  MorphismProperty.llp_of_isIso _ f

/-- Degenerate case: every isomorphism of spectra is a stable fibration.
Catalogue: ht-def-stable-fibration-of-non-symmetric-spectra. -/
theorem stableFibrations_of_isIso (f : A ⟶ B) [IsIso f] : stableFibrations f :=
  MorphismProperty.rlp_of_isIso _ f

/-- Every level trivial fibration is a stable fibration (it lifts against every stable
cofibration, a fortiori against every stably trivial one).
Catalogue: ht-def-stable-fibration-of-non-symmetric-spectra. -/
theorem stableFibrations_of_levelTrivialFibrations {f : A ⟶ B} (hf : levelTrivialFibrations f) :
    stableFibrations f :=
  fun _ _ _ hi => hi.1 f hf

/-- The codiscrete simplicial set on `S`, whose `k`-simplices are `(k+1)`-tuples in `S`. -/
def codiscrete (S : Type u) : SSet.{u} where
  obj k := Fin (k.unop.len + 1) → S
  map θ := ↾fun x => x ∘ θ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map into `codiscrete S` with vertex function `g`. -/
def codiscreteLift (Y : SSet.{u}) {S : Type u} (g : Y _⦋0⦌ → S) : Y ⟶ codiscrete S where
  app k := ↾fun y i => g (Y.map (SimplexCategory.const ⦋0⦌ k.unop i).op y)
  naturality k k' θ := by
    ext y
    funext i
    change g (Y.map (SimplexCategory.const ⦋0⦌ k'.unop i).op (Y.map θ y)) =
      g (Y.map (SimplexCategory.const ⦋0⦌ k.unop (θ.unop.toOrderHom i)).op y)
    rw [← Functor.map_comp_apply]
    rfl

/-- `codiscreteLift Y g` has vertex function `g`. -/
theorem codiscreteLift_app_zero (Y : SSet.{u}) {S : Type u} (g : Y _⦋0⦌ → S) (y : Y _⦋0⦌) :
    (codiscreteLift Y g).app _ y 0 = g y := by
  change g (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = g y
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- A map into `codiscrete S` is determined by its vertex function. -/
theorem codiscrete_hom_ext {Y : SSet.{u}} {S : Type u} {φ ψ : Y ⟶ codiscrete S}
    (h : ∀ y : Y _⦋0⦌, φ.app _ y 0 = ψ.app _ y 0) : φ = ψ := by
  ext k y
  funext i
  have key : ∀ χ : Y ⟶ codiscrete S,
      χ.app k y i = χ.app _ (Y.map (SimplexCategory.const ⦋0⦌ k.unop i).op y) 0 := fun χ =>
    (congrFun (ConcreteCategory.congr_hom
      (χ.naturality (SimplexCategory.const ⦋0⦌ k.unop i).op) y) 0).symm
  exact (key φ).trans ((h _).trans (key ψ).symm)

/-- A constant map of simplicial sets takes the value `v` on vertices. -/
theorem const_app_zero {X Y : SSet.{u}} (v : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const v : X ⟶ Y).app _ x = v := by
  change Y.map _ v = v
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The vertex `false` of `codiscrete (ULift Bool)`. -/
def codiscreteBase : (codiscrete (ULift.{u} Bool)) _⦋0⦌ := fun _ => ⟨false⟩

/-- The levelwise-codiscrete spectrum on `ULift Bool`, based at `false`. -/
def codiscreteBool : Spectrum.{u} where
  X _ := codiscrete (ULift.{u} Bool)
  base _ := SSet.const codiscreteBase
  σ _ := SSet.const codiscreteBase
  σ_base _ := rfl
  σ_boundary _ := rfl

/-- The zero map `A → codiscreteBool`, levelwise constant at `false`. -/
def toCodiscreteBoolZero (A : Spectrum.{u}) : A ⟶ codiscreteBool.{u} where
  app _ := SSet.const codiscreteBase
  base _ := rfl
  σ _ := rfl

/-- Every vertex of `Xₙ ⊗ Δ[1]` is sent by `σₙ` to a base vertex of `Xₙ₊₁`, since it
lies in `Xₙ ⊗ ∂Δ[1]`. -/
theorem exists_base_eq_σ (X : Spectrum.{u}) (n : ℕ) (p : (X.X n ⊗ Δ[1]) _⦋0⦌) :
    ∃ q, (X.base (n + 1)).app _ q = (X.σ n).app _ p := by
  have hp : p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (Opposite.op ⦋0⦌) := by
    rw [boundary_obj_eq_univ 0 1]; trivial
  let x : (X.X n ⊗ (∂Δ[1] : SSet.{u})) _⦋0⦌ := (p.1, ⟨p.2, hp⟩)
  have h := congrArg (fun φ : X.X n ⊗ (∂Δ[1] : SSet.{u}) ⟶ X.X (n + 1) => φ.app _ x)
    (X.σ_boundary n)
  exact ⟨_, h.symm⟩

open scoped Classical in
/-- The vertex function of `Xₙ` that is `false` exactly on base vertices. -/
noncomputable def indicator (X : Spectrum.{u}) (n : ℕ) : X.X n _⦋0⦌ → ULift.{u} Bool :=
  fun x => ⟨decide (¬ ∃ q, (X.base n).app _ q = x)⟩

open scoped Classical in
/-- `indicator` vanishes on base vertices. -/
theorem indicator_base (X : Spectrum.{u}) (n : ℕ) (q : (𝟙_ SSet.{u}) _⦋0⦌) :
    indicator X n ((X.base n).app _ q) = ⟨false⟩ :=
  congrArg ULift.up (decide_eq_false (not_not.mpr ⟨q, rfl⟩))

/-- The indicator map `X → codiscreteBool`, `false` on base vertices and `true` on the
other vertices. -/
noncomputable def toCodiscreteBool (X : Spectrum.{u}) : X ⟶ codiscreteBool.{u} where
  app n := codiscreteLift _ (indicator X n)
  base n := by
    refine codiscrete_hom_ext fun q => ?_
    change (codiscreteLift _ (indicator X n)).app _ ((X.base n).app _ q) 0 =
      (SSet.const codiscreteBase : _ ⟶ codiscrete _).app _ q 0
    rw [codiscreteLift_app_zero, indicator_base, const_app_zero]
    rfl
  σ n := by
    refine codiscrete_hom_ext fun p => ?_
    obtain ⟨q, hq⟩ := exists_base_eq_σ X n p
    change (codiscreteLift _ (indicator X (n + 1))).app _ ((X.σ n).app _ p) 0 =
      (SSet.const codiscreteBase : _ ⟶ codiscrete _).app _
        ((codiscreteLift _ (indicator X n) ▷ Δ[1]).app _ p) 0
    rw [codiscreteLift_app_zero, ← hq, indicator_base, const_app_zero]
    rfl

/-- `ι₀` puts a vertex at the vertex `0` of `Δ[1]`. -/
theorem ι₀_app_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.stdSimplex.obj₀Equiv (SSet.ι₀.app _ x).2 = 0 := by
  change SSet.stdSimplex.obj₀Equiv ((SSet.const _ : X ⟶ Δ[1]).app _ x) = 0
  rw [const_app_zero, Equiv.apply_symm_apply]

/-- `ι₁` puts a vertex at the vertex `1` of `Δ[1]`. -/
theorem ι₁_app_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.stdSimplex.obj₀Equiv (SSet.ι₁.app _ x).2 = 1 := by
  change SSet.stdSimplex.obj₀Equiv ((SSet.const _ : X ⟶ Δ[1]).app _ x) = 1
  rw [const_app_zero, Equiv.apply_symm_apply]

/-- The level maps of the null-homotopy of `toCodiscreteBool X`: the map
`Xₙ ⊗ Δ[1] → codiscrete Bool` with vertex function `(x, 0) ↦ indicator x`, `(x, 1) ↦ false`. -/
noncomputable def indicatorLevel (X : Spectrum.{u}) (n : ℕ) :
    X.X n ⊗ Δ[1] ⟶ codiscrete (ULift.{u} Bool) :=
  codiscreteLift _ fun p =>
    if SSet.stdSimplex.obj₀Equiv p.2 = 1 then ⟨false⟩ else indicator X n p.1

/-- The null-homotopy `X ∧ Δ[1]₊ → codiscreteBool` of the indicator map `toCodiscreteBool X`
(`false` on base vertices, `true` elsewhere), ending at the zero map: levelwise the map with
vertex function `(x, 0) ↦ indicator x`, `(x, 1) ↦ false`. It is based, and compatible with the
structure maps because `σₙ` sends every vertex of `Xₙ ⊗ Δ[1]` to a base vertex. -/
noncomputable def indicatorNullHomotopy (X : Spectrum.{u}) :
    Homotopy (toCodiscreteBool X) (toCodiscreteBoolZero X) where
  app n :=
    { h := indicatorLevel X n
      h₀ := codiscrete_hom_ext fun y => by
        change (indicatorLevel X n).app _ (SSet.ι₀.app _ y) 0 =
          (codiscreteLift _ (indicator X n)).app _ y 0
        unfold indicatorLevel
        refine (codiscreteLift_app_zero _ _ (SSet.ι₀.app _ y)).trans ?_
        refine (if_neg ((ι₀_app_zero y).trans_ne zero_ne_one)).trans ?_
        exact (codiscreteLift_app_zero _ _ y).symm
      h₁ := codiscrete_hom_ext fun y => by
        change (indicatorLevel X n).app _ (SSet.ι₁.app _ y) 0 =
          (SSet.const codiscreteBase : _ ⟶ codiscrete _).app _ y 0
        unfold indicatorLevel
        refine (codiscreteLift_app_zero _ _ (SSet.ι₁.app _ y)).trans ?_
        refine (if_pos (ι₁_app_zero y)).trans ?_
        exact (congrFun (const_app_zero codiscreteBase y) 0).symm
      rel := by
        ext k ⟨⟨x, hx⟩, _⟩
        exact hx.elim }
  base n := by
    refine codiscrete_hom_ext fun q => ?_
    change (indicatorLevel X n).app _ ((X.base n ▷ Δ[1]).app _ q) 0 =
      (SSet.const codiscreteBase : _ ⟶ codiscrete _).app _ q.1 0
    rw [const_app_zero]
    unfold indicatorLevel
    rw [codiscreteLift_app_zero]
    split_ifs
    · rfl
    · exact indicator_base X n q.1
  σ n := by
    refine codiscrete_hom_ext fun r => ?_
    obtain ⟨q, hq⟩ := exists_base_eq_σ X n (r.1.1, r.2)
    change (SSet.const codiscreteBase : _ ⟶ codiscrete _).app _
        ((indicatorLevel X n ▷ Δ[1]).app _ r) 0 =
      (indicatorLevel X (n + 1)).app _ ((X.σ n).app _ (r.1.1, r.2), r.1.2) 0
    rw [const_app_zero]
    unfold indicatorLevel
    refine Eq.trans ?_ (codiscreteLift_app_zero _ _ _).symm
    split_ifs
    · rfl
    · exact (indicator_base X (n + 1) q).symm.trans (congrArg (indicator X (n + 1)) hq)

/-- `Δ[1]` pointed at its vertex `1`, a contractible pointed simplicial set. -/
def intervalAtOne : Under (𝟙_ SSet.{u}) :=
  Under.mk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : 𝟙_ SSet.{u} ⟶ Δ[1])

/-- The suspension spectrum `Σ^∞(Δ[1], 1)`; its structure maps `σⱼ` are the pushout inclusions
`Xⱼ ⊗ Δ[1] → Xⱼ ∧ S¹`, not constant. -/
noncomputable abbrev suspensionInterval : Spectrum.{u} :=
  suspensionSpectrum.obj intervalAtOne.{u}

/-- The model is non-degenerate: the indicator map out of `Σ^∞(Δ[1], 1)` is not the zero map
(it is `true` at the vertex `0` of level `0`), so the null-homotopy joins distinct maps. -/
theorem toCodiscreteBool_ne_zero :
    toCodiscreteBool suspensionInterval.{u} ≠ toCodiscreteBoolZero suspensionInterval.{u} := by
  intro h
  let v : suspensionInterval.{u}.X 0 _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have h0 := congrArg
    (fun φ : suspensionInterval.{u} ⟶ codiscreteBool.{u} => (Hom.app φ 0).app _ v 0) h
  change indicator suspensionInterval 0 _ = (SSet.const codiscreteBase : _ ⟶ codiscrete _).app _
    (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) 0 at h0
  rw [const_app_zero] at h0
  have hne : ¬ ∃ q, (suspensionInterval.{u}.base 0).app _ q = v := by
    rintro ⟨q, hq⟩
    change (SSet.const _ : 𝟙_ SSet.{u} ⟶ Δ[1]).app _ q =
      (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) at hq
    rw [const_app_zero] at hq
    exact one_ne_zero (SSet.stdSimplex.obj₀Equiv.symm.injective hq)
  classical
  exact hne (not_not.mp (decide_eq_false_iff_not.mp (congrArg ULift.down h0)))

/-- The null-homotopy of the indicator map
`Σ^∞(Δ[1], 1) → codiscreteBool`. Its target has constant structure maps, so it does not exercise
the `σ` clause of `Homotopy`; the model is `suspensionIntervalContraction` below. -/
noncomputable def suspensionIntervalNullHomotopy :
    Homotopy (toCodiscreteBool suspensionInterval.{u})
      (toCodiscreteBoolZero suspensionInterval.{u}) :=
  indicatorNullHomotopy _

/-- `− ⊗ Δ[1]` preserves colimits (it is isomorphic to `Δ[1] ⊗ −`, a left adjoint). -/
instance tensorRight_preservesColimitsOfShape (J : Type) [SmallCategory J] (Y : SSet.{u}) :
    PreservesColimitsOfShape J (tensorRight Y) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- The coordinate swap `((a, t), s) ↦ ((a, s), t)` of `(Y ⊗ Δ[1]) ⊗ Δ[1]`, the lift
permutation of the `σ` clause of `Homotopy`. -/
def swap12 (Y : SSet.{u}) : (Y ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Y ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- `swap12` is an involution. -/
theorem swap12_swap12 (Y : SSet.{u}) : swap12 Y ≫ swap12 Y = 𝟙 _ := rfl

/-- `swap12` carries `ι₀` to `ι₀ ▷ Δ[1]`. -/
theorem ι₀_swap12 (Y : SSet.{u}) : SSet.ι₀ ≫ swap12 Y = SSet.ι₀ ▷ Δ[1] := rfl

/-- `swap12` carries `ι₁` to `ι₁ ▷ Δ[1]`. -/
theorem ι₁_swap12 (Y : SSet.{u}) : SSet.ι₁ ≫ swap12 Y = SSet.ι₁ ▷ Δ[1] := rfl

/-- Maps out of `(P ⨿ Q) ⊗ Δ[1]` agree if they agree on both summands. -/
theorem coprod_whiskerRight_ext {P Q W : SSet.{u}} {φ ψ : (P ⨿ Q) ⊗ Δ[1] ⟶ W}
    (h₁ : (coprod.inl ▷ Δ[1]) ≫ φ = (coprod.inl ▷ Δ[1]) ≫ ψ)
    (h₂ : (coprod.inr ▷ Δ[1]) ≫ φ = (coprod.inr ▷ Δ[1]) ≫ ψ) : φ = ψ := by
  have hc := isColimitOfPreserves (tensorRight (Δ[1] : SSet.{u})) (coprodIsCoprod P Q)
  refine hc.hom_ext fun ⟨j⟩ => ?_
  cases j
  · exact h₁
  · exact h₂

/-- Level `j + 1` of `A` is `Aⱼ ∧ S¹`, the pushout collapsing `circleCollapse`, with `σⱼ`
and the base point as the pushout maps. -/
def LevelPushout (A : Spectrum.{u}) (j : ℕ) : Prop :=
  IsPushout (circleCollapse (A.X j) (A.base j)) (toUnit _) (A.σ j) (A.base (j + 1))

/-- A free spectrum, every level `j + 1` the pushout `Aⱼ ∧ S¹` (as `Σ^∞K`). -/
def IsFree (A : Spectrum.{u}) : Prop := ∀ j, LevelPushout A j

/-- `Σ^∞K` is free. -/
theorem isFree_suspensionSpectrum (K : Under (𝟙_ SSet.{u})) :
    IsFree (suspensionSpectrum.obj K) := fun _ => IsPushout.of_hasPushout _ _

/-- The pushout square of a level, tensored with `Δ[1]`. -/
theorem LevelPushout.whiskerRight {A : Spectrum.{u}} {j : ℕ} (hA : LevelPushout A j) :
    IsPushout (circleCollapse (A.X j) (A.base j) ▷ Δ[1]) (toUnit _ ▷ Δ[1]) (A.σ j ▷ Δ[1])
      (A.base (j + 1) ▷ Δ[1]) :=
  Functor.map_isPushout (tensorRight Δ[1]) hA

/-- A based map `g : Aⱼ → Eⱼ` extends over `Aⱼ₊₁` as `(a, s) ↦ σⱼ(g a, s)`. -/
noncomputable def stepMap {A E : Spectrum.{u}} {j : ℕ} (hA : LevelPushout A j)
    (g : A.X j ⟶ E.X j) (hg : A.base j ≫ g = E.base j) : A.X (j + 1) ⟶ E.X (j + 1) :=
  hA.desc ((g ▷ Δ[1]) ≫ E.σ j) (E.base (j + 1)) (by
    apply coprod.hom_ext
    · simp only [circleCollapse, coprod.inl_desc_assoc]
      rw [whisker_exchange_assoc, E.σ_boundary, comp_toUnit_assoc, comp_toUnit_assoc]
    · simp only [circleCollapse, coprod.inr_desc_assoc]
      rw [← comp_whiskerRight_assoc, hg, E.σ_base, comp_toUnit_assoc])

/-- Along `σⱼ`, `stepMap` restricts to `(a, s) ↦ σⱼ(g a, s)`. -/
theorem stepMap_σ {A E : Spectrum.{u}} {j : ℕ} (hA : LevelPushout A j)
    (g : A.X j ⟶ E.X j) (hg : A.base j ≫ g = E.base j) :
    A.σ j ≫ stepMap hA g hg = (g ▷ Δ[1]) ≫ E.σ j := hA.inl_desc _ _ _

/-- `stepMap` is based. -/
theorem stepMap_base {A E : Spectrum.{u}} {j : ℕ} (hA : LevelPushout A j)
    (g : A.X j ⟶ E.X j) (hg : A.base j ≫ g = E.base j) :
    A.base (j + 1) ≫ stepMap hA g hg = E.base (j + 1) := hA.inr_desc _ _ _

/-- The levels of the extension of a based map `A₀ → E₀` over a free spectrum. -/
noncomputable def extendLevel {A E : Spectrum.{u}} (hA : IsFree A) (g : A.X 0 ⟶ E.X 0)
    (hg : A.base 0 ≫ g = E.base 0) :
    (j : ℕ) → {φ : A.X j ⟶ E.X j // A.base j ≫ φ = E.base j} := fun j => match j with
  | 0 => ⟨g, hg⟩
  | j + 1 => ⟨stepMap (hA j) (extendLevel hA g hg j).1 (extendLevel hA g hg j).2,
      stepMap_base _ _ _⟩

/-- A based map `A₀ → E₀` out of level `0` of a free spectrum extends to a map. -/
noncomputable def extendHom {A E : Spectrum.{u}} (hA : IsFree A) (g : A.X 0 ⟶ E.X 0)
    (hg : A.base 0 ≫ g = E.base 0) : A ⟶ E where
  app j := (extendLevel hA g hg j).1
  base j := (extendLevel hA g hg j).2
  σ j := stepMap_σ (hA j) _ (extendLevel hA g hg j).2

/-- Maps out of a free spectrum are determined by level `0`. -/
theorem hom_ext_of_isFree {A E : Spectrum.{u}} (hA : IsFree A) {f g : A ⟶ E}
    (h : Hom.app f 0 = Hom.app g 0) : f = g := by
  apply Hom.ext
  funext j
  induction j with
  | zero => exact h
  | succ j ih =>
    refine (hA j).hom_ext ?_ ?_
    · rw [Hom.σ f j, Hom.σ g j, ih]
    · rw [Hom.base f, Hom.base g]

/-- A based homotopy `hⱼ : Aⱼ ⊗ Δ[1] → Eⱼ` extends over `Aⱼ₊₁ ⊗ Δ[1]` as
`((a, s), t) ↦ σⱼ(hⱼ(a, t), s)`: the structure maps of the target are used here. -/
noncomputable def stepHtpy {A E : Spectrum.{u}} {j : ℕ} (hA : LevelPushout A j)
    (h : A.X j ⊗ Δ[1] ⟶ E.X j) (hb : (A.base j ▷ Δ[1]) ≫ h = toUnit _ ≫ E.base j) :
    A.X (j + 1) ⊗ Δ[1] ⟶ E.X (j + 1) :=
  hA.whiskerRight.desc (swap12 _ ≫ (h ▷ Δ[1]) ≫ E.σ j) (toUnit _ ≫ E.base (j + 1)) (by
    apply coprod_whiskerRight_ext
    · have e : ((A.X j ◁ (∂Δ[1]).ι) ▷ Δ[1]) ≫ swap12 _ ≫ (h ▷ Δ[1]) =
          lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _) ≫
            (E.X j ◁ (∂Δ[1]).ι) := rfl
      rw [← comp_whiskerRight_assoc]
      simp only [circleCollapse, coprod.inl_desc]
      rw [reassoc_of% e, E.σ_boundary]
      simp only [comp_toUnit_assoc]
    · have e : ((A.base j ▷ Δ[1]) ▷ Δ[1]) ≫ swap12 _ ≫ (h ▷ Δ[1]) =
          swap12 _ ≫ ((((A.base j ▷ Δ[1]) ≫ h)) ▷ Δ[1]) := rfl
      rw [← comp_whiskerRight_assoc]
      simp only [circleCollapse, coprod.inr_desc]
      rw [reassoc_of% e, hb, comp_whiskerRight_assoc, E.σ_base]
      simp only [comp_toUnit_assoc])

/-- Along `σⱼ ▷ Δ[1]`, `stepHtpy` restricts to `((a, s), t) ↦ σⱼ(hⱼ(a, t), s)`. -/
theorem stepHtpy_σ {A E : Spectrum.{u}} {j : ℕ} (hA : LevelPushout A j)
    (h : A.X j ⊗ Δ[1] ⟶ E.X j) (hb : (A.base j ▷ Δ[1]) ≫ h = toUnit _ ≫ E.base j) :
    (A.σ j ▷ Δ[1]) ≫ stepHtpy hA h hb = swap12 _ ≫ (h ▷ Δ[1]) ≫ E.σ j :=
  hA.whiskerRight.inl_desc _ _ _

/-- `stepHtpy` is based. -/
theorem stepHtpy_base {A E : Spectrum.{u}} {j : ℕ} (hA : LevelPushout A j)
    (h : A.X j ⊗ Δ[1] ⟶ E.X j) (hb : (A.base j ▷ Δ[1]) ≫ h = toUnit _ ≫ E.base j) :
    (A.base (j + 1) ▷ Δ[1]) ≫ stepHtpy hA h hb = toUnit _ ≫ E.base (j + 1) :=
  hA.whiskerRight.inr_desc _ _ _

/-- The end `ι₀` (resp. `ι₁`) of `stepHtpy` is `stepMap` of the end of `h`. -/
theorem ι_stepHtpy {A E : Spectrum.{u}} {j : ℕ} (hA : LevelPushout A j)
    (h : A.X j ⊗ Δ[1] ⟶ E.X j) (hb : (A.base j ▷ Δ[1]) ≫ h = toUnit _ ≫ E.base j)
    (ι : ∀ {Y : SSet.{u}}, Y ⟶ Y ⊗ Δ[1]) (hι : ∀ {Y Z : SSet.{u}} (φ : Y ⟶ Z),
      φ ≫ ι = ι ≫ (φ ▷ Δ[1])) (hs : ι ≫ swap12 (A.X j) = ι ▷ Δ[1])
    (f : A ⟶ E) (hf : ι ≫ h = Hom.app f j) :
    ι ≫ stepHtpy hA h hb = Hom.app f (j + 1) := by
  refine hA.hom_ext ?_ ?_
  · rw [reassoc_of% (hι (A.σ j)), stepHtpy_σ, reassoc_of% hs, ← comp_whiskerRight_assoc, hf,
      Hom.σ f j]
  · rw [reassoc_of% (hι (A.base (j + 1))), stepHtpy_base, Hom.base f, ← Category.assoc,
      toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]

/-- The levels of the extension of a based homotopy of level `0`. -/
noncomputable def extendHtpyLevel {A E : Spectrum.{u}} (hA : IsFree A)
    (h₀ : A.X 0 ⊗ Δ[1] ⟶ E.X 0) (hb : (A.base 0 ▷ Δ[1]) ≫ h₀ = toUnit _ ≫ E.base 0) :
    (j : ℕ) → {h : A.X j ⊗ Δ[1] ⟶ E.X j // (A.base j ▷ Δ[1]) ≫ h = toUnit _ ≫ E.base j} :=
  fun j => match j with
  | 0 => ⟨h₀, hb⟩
  | j + 1 => ⟨stepHtpy (hA j) (extendHtpyLevel hA h₀ hb j).1 (extendHtpyLevel hA h₀ hb j).2,
      stepHtpy_base _ _ _⟩

/-- The end `ι₀` of every level of `extendHtpyLevel` is the level of `f`. -/
theorem ι₀_extendHtpyLevel {A E : Spectrum.{u}} (hA : IsFree A)
    (h₀ : A.X 0 ⊗ Δ[1] ⟶ E.X 0) (hb : (A.base 0 ▷ Δ[1]) ≫ h₀ = toUnit _ ≫ E.base 0)
    (f : A ⟶ E) (hf : SSet.ι₀ ≫ h₀ = Hom.app f 0) (j : ℕ) :
    SSet.ι₀ ≫ (extendHtpyLevel hA h₀ hb j).1 = Hom.app f j := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    exact ι_stepHtpy (hA j) _ (extendHtpyLevel hA h₀ hb j).2 SSet.ι₀
      (fun φ => (SSet.ι₀_comp φ).symm) (ι₀_swap12 _) f ih

/-- The end `ι₁` of every level of `extendHtpyLevel` is the level of `f`. -/
theorem ι₁_extendHtpyLevel {A E : Spectrum.{u}} (hA : IsFree A)
    (h₀ : A.X 0 ⊗ Δ[1] ⟶ E.X 0) (hb : (A.base 0 ▷ Δ[1]) ≫ h₀ = toUnit _ ≫ E.base 0)
    (f : A ⟶ E) (hf : SSet.ι₁ ≫ h₀ = Hom.app f 0) (j : ℕ) :
    SSet.ι₁ ≫ (extendHtpyLevel hA h₀ hb j).1 = Hom.app f j := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    exact ι_stepHtpy (hA j) _ (extendHtpyLevel hA h₀ hb j).2 SSet.ι₁
      (fun φ => (SSet.ι₁_comp φ).symm) (ι₁_swap12 _) f ih

/-- A based homotopy `A₀ ⊗ Δ[1] → E₀` between the level-`0` maps of `f, g : A → E`
extends, over a free spectrum `A`, to a homotopy of maps of spectra `f ≃ g`. -/
noncomputable def extendHomotopy {A E : Spectrum.{u}} (hA : IsFree A) (f g : A ⟶ E)
    (h₀ : A.X 0 ⊗ Δ[1] ⟶ E.X 0) (hb : (A.base 0 ▷ Δ[1]) ≫ h₀ = toUnit _ ≫ E.base 0)
    (hf : SSet.ι₀ ≫ h₀ = Hom.app f 0) (hg : SSet.ι₁ ≫ h₀ = Hom.app g 0) : Homotopy f g where
  app j :=
    { h := (extendHtpyLevel hA h₀ hb j).1
      h₀ := ι₀_extendHtpyLevel hA h₀ hb f hf j
      h₁ := ι₁_extendHtpyLevel hA h₀ hb g hg j
      rel := by
        ext k ⟨⟨x, hx⟩, _⟩
        exact hx.elim }
  base j := (extendHtpyLevel hA h₀ hb j).2
  σ j := by
    change _ = swap12 _ ≫ (A.σ j ▷ Δ[1]) ≫ stepHtpy (hA j) _ (extendHtpyLevel hA h₀ hb j).2
    rw [stepHtpy_σ, reassoc_of% (swap12_swap12 (A.X j))]

/-- The zero map `A → E`, levelwise the base point. -/
def zeroHom (A E : Spectrum.{u}) : A ⟶ E where
  app n := toUnit _ ≫ E.base n
  base n := by
    rw [← Category.assoc, toUnit_unique (A.base n ≫ toUnit _) (𝟙 _), Category.id_comp]
  σ n := by
    rw [comp_whiskerRight, Category.assoc, E.σ_base]
    simp only [comp_toUnit_assoc]

/-- `(a, t) ↦ a ⊔ t : Δ[1] ⊗ Δ[1] → Δ[1]`, the contraction of `Δ[1]` onto `1`. -/
def intervalMax : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun p => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ((SSet.stdSimplex.objEquiv p.1).toOrderHom ⊔ (SSet.stdSimplex.objEquiv p.2).toOrderHom))
  naturality _ _ _ := rfl

/-- `intervalMax` is the pointwise maximum of the two coordinates. -/
theorem intervalMax_apply {d : ℕ} (p : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋d⦌) (i : Fin (d + 1)) :
    intervalMax.app _ p i = p.1 i ⊔ p.2 i := rfl

/-- `intervalMax` is the identity at the end `t = 0`. -/
theorem intervalMax_ι₀ : SSet.ι₀ ≫ intervalMax.{u} = 𝟙 _ := by
  ext k x
  induction k using Opposite.rec with | op k => ?_
  induction k using SimplexCategory.rec with | _ d => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change intervalMax.app _ (SSet.ι₀.app _ x) i = x i
  rw [intervalMax_apply]
  simp only [Nat.reduceAdd, Monoidal.tensorObj_obj, ι₀_app_fst, ι₀_app_snd_apply, Fin.isValue,
    zero_le, sup_of_le_left]

/-- `intervalMax` is constant at the vertex `1` at the end `t = 1`. -/
theorem intervalMax_ι₁ :
    SSet.ι₁ ≫ intervalMax.{u} = toUnit _ ≫ intervalAtOne.{u}.hom := by
  ext k x
  induction k using Opposite.rec with | op k => ?_
  induction k using SimplexCategory.rec with | _ d => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  refine (intervalMax_apply _ i).trans ?_
  exact max_eq_right (Fin.le_last _)

/-- `intervalMax` keeps the base point `1` fixed. -/
theorem intervalMax_base :
    (intervalAtOne.{u}.hom ▷ Δ[1]) ≫ intervalMax.{u} = toUnit _ ≫ intervalAtOne.{u}.hom := by
  ext k x
  induction k using Opposite.rec with | op k => ?_
  induction k using SimplexCategory.rec with | _ d => ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  refine (intervalMax_apply _ i).trans ?_
  exact max_eq_left (Fin.le_last _)

/-- The contraction of `Σ^∞(Δ[1], 1)` onto its base point: a homotopy from the identity to the
zero map, at level `0` the contraction `(a, t) ↦ a ⊔ t` of `Δ[1]` onto `1`, and at level `j + 1`
the map `((a, s), t) ↦ σⱼ(Hⱼ(a, t), s)` through the (non-constant) structure maps of the target
`Σ^∞(Δ[1], 1)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 4.2.1, part 1 (homotopies
`X ∧ Δ[1]₊ → E`), with `Σ^∞ = F₀` of Definition 4.3.5. -/
noncomputable def suspensionIntervalContraction :
    Homotopy (𝟙 suspensionInterval.{u}) (zeroHom suspensionInterval suspensionInterval) :=
  extendHomotopy (isFree_suspensionSpectrum _) _ _ intervalMax intervalMax_base intervalMax_ι₀
    intervalMax_ι₁

/-- The contraction joins distinct maps: the identity of `Σ^∞(Δ[1], 1)` is not the zero map (they
differ at the vertex `0` of level `0`). -/
theorem suspensionInterval_id_ne_zeroHom :
    (𝟙 suspensionInterval.{u}) ≠ zeroHom suspensionInterval suspensionInterval := by
  intro h
  have h0 := congrArg (fun φ : suspensionInterval.{u} ⟶ suspensionInterval.{u} =>
    (Hom.app φ 0).app _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)) h
  have h1 : (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      SSet.stdSimplex.obj₀Equiv.symm 1 := h0.trans (const_app_zero _ _)
  exact zero_ne_one (SSet.stdSimplex.obj₀Equiv.symm.injective h1)

/-- The `0`-sphere as the constant simplicial set on `Bool`. -/
abbrev sphere : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The vertex `b` of `sphere`, as a map out of the unit. -/
def spherePt (b : Bool) : 𝟙_ SSet.{u} ⟶ sphere.{u} where
  app _ := ↾fun _ => ⟨b⟩

/-- `S⁰`, pointed at `false`. -/
def sphereZero : Under (𝟙_ SSet.{u}) := Under.mk (spherePt false)

/-- The map `S⁰ ⊗ Y → X` which is `p` on the sheet `true` and `q` on the sheet `false`. -/
def boolDesc {Y X : SSet.{u}} (p q : Y ⟶ X) : sphere ⊗ Y ⟶ X where
  app k := ↾fun x => if x.1.down then p.app k x.2 else q.app k x.2
  naturality k k' θ := by
    ext ⟨⟨b⟩, y⟩
    cases b
    · exact congrFun (congrArg (fun φ => φ.hom) (q.naturality θ)) y
    · exact congrFun (congrArg (fun φ => φ.hom) (p.naturality θ)) y

/-- The truncation `τ≥1X`, level `0` replaced by the point. -/
def truncOne (X : Spectrum.{u}) : Spectrum.{u} where
  X m := match m with
    | 0 => 𝟙_ SSet.{u}
    | m + 1 => X.X (m + 1)
  base m := match m with
    | 0 => 𝟙 _
    | m + 1 => X.base (m + 1)
  σ m := match m with
    | 0 => toUnit _ ≫ X.base 1
    | m + 1 => X.σ (m + 1)
  σ_base m := match m with
    | 0 => by dsimp only; rw [← Category.assoc, comp_toUnit]
    | m + 1 => X.σ_base (m + 1)
  σ_boundary m := match m with
    | 0 => by dsimp only; rw [← Category.assoc, comp_toUnit]
    | m + 1 => X.σ_boundary (m + 1)

/-- The inclusion `τ≥1X → X`. -/
def truncOneι (X : Spectrum.{u}) : truncOne X ⟶ X where
  app m := match m with
    | 0 => X.base 0
    | m + 1 => 𝟙 _
  base m := match m with
    | 0 => Category.id_comp _
    | m + 1 => Category.comp_id _
  σ m := match m with
    | 0 => (Category.comp_id _).trans (X.σ_base 0).symm
    | m + 1 => by erw [Category.comp_id]

/-- The sphere spectrum `Σ^∞S⁰`. -/
noncomputable abbrev sphereSpectrum : Spectrum.{u} := suspensionSpectrum.obj sphereZero.{u}

/-- Equal maps of simplicial sets agree on every simplex. -/
theorem app_congr {X Y : SSet.{u}} {φ ψ : X ⟶ Y} (h : φ = ψ) {k : SimplexCategoryᵒᵖ}
    (x : X.obj k) : φ.app k x = ψ.app k x := by rw [h]

/-- The vertex `0` of `Δ[1]` is the face `δ 1`. -/
theorem objEquiv_symm_δ_one :
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 1) : (Δ[1] : SSet.{u}) _⦋0⦌) =
      SSet.stdSimplex.obj₀Equiv.symm 0 :=
  SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl

/-- The vertex `1` of `Δ[1]` is the face `δ 0`. -/
theorem objEquiv_symm_δ_zero :
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0) : (Δ[1] : SSet.{u}) _⦋0⦌) =
      SSet.stdSimplex.obj₀Equiv.symm 1 :=
  SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl

/-- A homotopy of maps of simplicial sets joins the images of a vertex in `π₀`. -/
theorem π₀_mk_eq_of_homotopy {X Y : SSet.{u}} {φ ψ : X ⟶ Y} (H : SSet.Homotopy φ ψ)
    (x : X _⦋0⦌) : π₀.mk (φ.app _ x) = π₀.mk (ψ.app _ x) := by
  let s : (X ⊗ Δ[1]) _⦋1⦌ := (X.σ 0 x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  refine π₀.sound (Edge.mk (H.h.app _ s) ?_ ?_)
  · refine ((NatTrans.naturality_apply H.h (SimplexCategory.δ 1).op s).symm.trans ?_).trans
      (app_congr H.h₀ x)
    exact congrArg (H.h.app _) (Prod.ext (SSet.δ_comp_σ_succ_apply (S := X) 0 x)
      objEquiv_symm_δ_one)
  · refine ((NatTrans.naturality_apply H.h (SimplexCategory.δ 0).op s).symm.trans ?_).trans
      (app_congr H.h₁ x)
    exact congrArg (H.h.app _) (Prod.ext (SSet.δ_comp_σ_self_apply (S := X) 0 x)
      objEquiv_symm_δ_zero)

/-- Maps joined by a chain of homotopies join the images of a vertex in `π₀`. -/
theorem π₀_mk_eq_of_eqvGen {X Y : SSet.{u}} {φ ψ : X ⟶ Y}
    (h : Relation.EqvGen (fun a b : X ⟶ Y => Nonempty (SSet.Homotopy a b)) φ ψ)
    (x : X _⦋0⦌) : π₀.mk (φ.app _ x) = π₀.mk (ψ.app _ x) := by
  induction h with
  | rel _ _ H => exact π₀_mk_eq_of_homotopy H.some x
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For an Ω-spectrum `E`, `π₀(σ̃₀) : π₀E₀ → π₀ΩE₁` is injective (`σ̃₀` has a homotopy
retraction, tested against the Kan complex `E₀`). -/
theorem π₀_mk_eq_of_adjointStructureMap {E : Spectrum.{u}} (hE : IsOmegaSpectrum E)
    {v v' : E.X 0 _⦋0⦌}
    (h : π₀.mk ((adjointStructureMap E 0).app _ v) =
      π₀.mk ((adjointStructureMap E 0).app _ v')) : π₀.mk v = π₀.mk v' := by
  have := (hE 0).1
  obtain ⟨r, hr⟩ := ((hE 0).2 (E.X 0)).1 (𝟙 _)
  have e := congrArg (mapπ₀ r) h
  rw [mapπ₀_mk, mapπ₀_mk] at e
  exact (π₀_mk_eq_of_eqvGen hr v).symm.trans (e.trans (π₀_mk_eq_of_eqvGen hr v'))

/-- A map out of `sphere` is determined by its two vertices. -/
theorem sphere_hom_ext {X : SSet.{u}} {φ ψ : sphere.{u} ⟶ X}
    (h : ∀ b : Bool, φ.app (Opposite.op ⦋0⦌) (ULift.up b) = ψ.app _ (ULift.up b)) :
    φ = ψ := by
  ext k ⟨b⟩
  have e := fun χ : sphere.{u} ⟶ X =>
    NatTrans.naturality_apply χ (SimplexCategory.const k.unop ⦋0⦌ 0).op
      (show sphere.{u}.obj (Opposite.op ⦋0⦌) from ULift.up b)
  exact (e φ).trans ((congrArg _ (h b)).trans (e ψ).symm)

/-- The based map `S⁰ → X` which is `p` at `true` and `q` at `false`. -/
noncomputable def sphereMap {X : SSet.{u}} (p q : 𝟙_ SSet.{u} ⟶ X) : sphere.{u} ⟶ X :=
  (ρ_ _).inv ≫ boolDesc p q

/-- The map `Σ^∞S⁰ → E` sending the vertex `true` of level `0` to `v`. -/
noncomputable def sphereHom (E : Spectrum.{u}) (v : E.X 0 _⦋0⦌) : sphereSpectrum.{u} ⟶ E :=
  extendHom (isFree_suspensionSpectrum _) (sphereMap ((unitHomEquiv _).symm v) (E.base 0))
    (by ext k x; rfl)

/-- Every map `Σ^∞S⁰ → E` is `sphereHom` of its vertex. -/
theorem eq_sphereHom {E : Spectrum.{u}} (b : sphereSpectrum.{u} ⟶ E) :
    b = sphereHom E ((Hom.app b 0).app (Opposite.op ⦋0⦌) (ULift.up true)) := by
  refine hom_ext_of_isFree (isFree_suspensionSpectrum _) (sphere_hom_ext fun bb => ?_)
  cases bb
  · exact app_congr (Hom.base b 0) PUnit.unit
  · exact ((unitHomEquiv _).apply_symm_apply _).symm

/-- An edge `v → w` of `E₀` gives a homotopy `sphereHom E v ≃ sphereHom E w`. -/
noncomputable def sphereHomotopy (E : Spectrum.{u}) {v w : E.X 0 _⦋0⦌} (e : Edge v w) :
    Homotopy (sphereHom E v) (sphereHom E w) :=
  extendHomotopy (isFree_suspensionSpectrum _) _ _
    (boolDesc (yonedaEquiv.symm e.edge) (toUnit _ ≫ E.base 0)) (by ext k x; rfl)
    (sphere_hom_ext fun bb => by
      cases bb
      · rfl
      · refine Eq.trans ?_ (e.src_eq.trans ((unitHomEquiv _).apply_symm_apply v).symm)
        show (E.X 0).map _ e.edge = (E.X 0).map _ e.edge
        exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (E.X 0).map θ.op e.edge)
          (by ext i; fin_cases i; rfl))
    (sphere_hom_ext fun bb => by
      cases bb
      · rfl
      · refine Eq.trans ?_ (e.tgt_eq.trans ((unitHomEquiv _).apply_symm_apply w).symm)
        show (E.X 0).map _ e.edge = (E.X 0).map _ e.edge
        exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (E.X 0).map θ.op e.edge)
          (by ext i; fin_cases i; rfl))

/-- The face `δ 1 : Δ[0] → Δ[1]` is the constant map at the vertex `0`. -/
theorem map_δ_one_eq_const : SSet.stdSimplex.map (SimplexCategory.δ 1) =
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u})) :=
  yonedaEquiv.injective ((yonedaEquiv_map _).trans
    (objEquiv_symm_δ_one.trans
      (const_app_zero (X := (Δ[0] : SSet.{u})) _ (yonedaEquiv (𝟙 _))).symm))

/-- The face `δ 0 : Δ[0] → Δ[1]` is the constant map at the vertex `1`. -/
theorem map_δ_zero_eq_const : SSet.stdSimplex.map (SimplexCategory.δ 0) =
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ (Δ[1] : SSet.{u})) :=
  yonedaEquiv.injective ((yonedaEquiv_map _).trans
    (objEquiv_symm_δ_zero.trans
      (const_app_zero (X := (Δ[0] : SSet.{u})) _ (yonedaEquiv (𝟙 _))).symm))

/-- `τ≥1Σ^∞S⁰`, whose level `n ≥ 1` is `Sⁿ` and level `0` the point. -/
noncomputable abbrev truncSphere : Spectrum.{u} := truncOne sphereSpectrum.{u}

/-- The loop `s ↦ a₁(σ₀(true, s))` in `E₁`, a vertex of `ΩE₁`, of `a : τ≥1Σ^∞S⁰ → E`. -/
noncomputable def loopOf {E : Spectrum.{u}} (a : truncSphere.{u} ⟶ E) :
    (SSet.SymmetricSpectrum.loopLevel (E.X 1) (E.base 1)) _⦋0⦌ :=
  ⟨lift (toUnit _ ≫ spherePt true) (snd _ _) ≫ sphereSpectrum.σ 0 ≫ Hom.app a 1, by
    ext k ⟨x, s⟩
    exact (congrArg ((Hom.app a 1).app k)
      (app_congr (sphereSpectrum.{u}.σ_boundary 0)
        (show (sphereSpectrum.{u}.X 0 ⊗ (∂Δ[1] : SSet.{u})).obj k from (ULift.up true, s)))).trans
      (app_congr (Hom.base a 1) PUnit.unit)⟩

/-- A homotopy `a ≃ a'` of maps `τ≥1Σ^∞S⁰ → E` joins their loops in `π₀ΩE₁`. -/
theorem π₀_mk_loopOf_eq {E : Spectrum.{u}} {a a' : truncSphere.{u} ⟶ E} (H : Homotopy a a') :
    π₀.mk (loopOf a) = π₀.mk (loopOf a') := by
  let l : Δ[1] ⊗ Δ[1] ⟶ E.X 1 :=
    lift (lift (toUnit _ ≫ spherePt true) (snd _ _) ≫ sphereSpectrum.σ 0) (fst _ _) ≫
      (H.app 1).h
  have hl : (Δ[1] ◁ (∂Δ[1]).ι) ≫ l = toUnit _ ≫ E.base 1 := by
    ext k ⟨t, s⟩
    exact (congrArg (fun y => (H.app 1).h.app k (y, t))
      (app_congr (sphereSpectrum.{u}.σ_boundary 0)
        (show (sphereSpectrum.{u}.X 0 ⊗ (∂Δ[1] : SSet.{u})).obj k from (ULift.up true, s)))).trans
      (app_congr (H.base 1) (PUnit.unit, t))
  refine π₀.sound (Edge.mk ⟨l, hl⟩ (Subtype.ext ?_) (Subtype.ext ?_))
  · ext k ⟨x, s⟩
    refine Eq.trans ?_ (app_congr (H.app 1).h₀ _)
    exact congrArg (fun y => (H.app 1).h.app k (_, y)) (app_congr map_δ_one_eq_const x)
  · ext k ⟨x, s⟩
    refine Eq.trans ?_ (app_congr (H.app 1).h₁ _)
    exact congrArg (fun y => (H.app 1).h.app k (_, y)) (app_congr map_δ_zero_eq_const x)

/-- Maps `τ≥1Σ^∞S⁰ → E` joined by a chain of homotopies have loops joined in `π₀ΩE₁`. -/
theorem π₀_mk_loopOf_eq_of_eqvGen {E : Spectrum.{u}} {a a' : truncSphere.{u} ⟶ E}
    (h : Relation.EqvGen (fun f g : truncSphere.{u} ⟶ E => Nonempty (Homotopy f g)) a a') :
    π₀.mk (loopOf a) = π₀.mk (loopOf a') := by
  induction h with
  | rel _ _ H => exact π₀_mk_loopOf_eq H.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The loop of `τ≥1Σ^∞S⁰ → Σ^∞S⁰ → E` is `σ̃₀` of the vertex of `Σ^∞S⁰ → E`. -/
theorem loopOf_comp {E : Spectrum.{u}} (b : sphereSpectrum.{u} ⟶ E) :
    loopOf (truncOneι _ ≫ b) =
      (adjointStructureMap E 0).app _ ((Hom.app b 0).app (Opposite.op ⦋0⦌) (ULift.up true)) := by
  apply Subtype.ext
  ext k ⟨x, s⟩
  refine (app_congr (Hom.σ b 0) (show (sphereSpectrum.{u}.X 0 ⊗ Δ[1]).obj k from
    (ULift.up true, s))).trans ?_
  have e := NatTrans.naturality_apply (Hom.app b 0) (SSet.stdSimplex.objEquiv x).op
    (ULift.up true : sphere.{u}.obj (Opposite.op ⦋0⦌))
  exact congrArg (fun y => (E.σ 0).app k (y, s)) e

/-- Vertices of `E₀` joined in `π₀E₀` give homotopic maps `Σ^∞S⁰ → E`. -/
theorem mk_sphereHom_eq {E : Spectrum.{u}} {v v' : E.X 0 _⦋0⦌}
    (h : Relation.EqvGen π₀Rel v v') :
    (Quot.mk _ (sphereHom E v) : HomotopyClasses sphereSpectrum.{u} E) =
      Quot.mk _ (sphereHom E v') := by
  induction h with
  | rel _ _ e => exact Quot.sound ⟨sphereHomotopy E e.some⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For an Ω-spectrum `E`, `E⁰` of `τ≥1Σ^∞S⁰ → Σ^∞S⁰` is injective. -/
theorem injective_precomp_truncOneι {E : Spectrum.{u}} (hE : IsOmegaSpectrum E) :
    Function.Injective (homotopyClassesPrecomp (truncOneι sphereSpectrum.{u}) E) := by
  intro x y hxy
  obtain ⟨b, rfl⟩ := Quot.exists_rep x
  obtain ⟨b', rfl⟩ := Quot.exists_rep y
  have h := π₀_mk_loopOf_eq_of_eqvGen (Quot.eqvGen_exact (show (Quot.mk _ (truncOneι _ ≫ b) :
    HomotopyClasses truncSphere.{u} E) = Quot.mk _ (truncOneι _ ≫ b') from hxy))
  rw [loopOf_comp, loopOf_comp] at h
  calc (Quot.mk _ b : HomotopyClasses sphereSpectrum.{u} E) = Quot.mk _ (sphereHom E _) :=
        congrArg _ (eq_sphereHom b)
    _ = Quot.mk _ (sphereHom E _) :=
        mk_sphereHom_eq ((π₀.mk_eq_mk_iff _ _).mp (π₀_mk_eq_of_adjointStructureMap hE h))
    _ = Quot.mk _ b' := congrArg _ (eq_sphereHom b').symm

/-- `τ≥1Σ^∞S⁰ → Σ^∞S⁰` (`F₁S¹ → F₀S⁰`) is a stable equivalence exactly when `E⁰` of it is
surjective for every injective Ω-spectrum `E`: injectivity of `E⁰` is automatic, since `σ̃₀` of an
Ω-spectrum is injective on `π₀`.
Catalogue: ht-def-stable-equivalence-of-non-symmetric-spectra. -/
theorem stableEquivalences_truncOneι_sphere_iff :
    stableEquivalences (truncOneι sphereSpectrum.{u}) ↔
      ∀ E : Spectrum.{u}, IsInjective E → IsOmegaSpectrum E →
        Function.Surjective (homotopyClassesPrecomp (truncOneι sphereSpectrum.{u}) E) :=
  ⟨fun h E hi hE => (h E hi hE).2, fun h E hi hE => ⟨injective_precomp_truncOneι hE, h E hi hE⟩⟩

end SSet.Spectrum.StableModelStructureSanity

