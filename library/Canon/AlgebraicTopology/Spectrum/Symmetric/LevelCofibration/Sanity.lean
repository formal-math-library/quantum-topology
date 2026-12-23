import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelCofibration
import Canon.AlgebraicTopology.ModelCategory.TopCat.Cofibration.Sanity
import Mathlib.Topology.Instances.RatLemmas

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

namespace SSet.SymmetricSpectrum

namespace LevelCofibrationSanity

open SSet.modelCategoryQuillen in
/-- The vertex `0 : Δ[0] → Δ[1]` is not a Kan fibration (no lift in the square of the
horn `Λ[1, 0] ⊆ Δ[1]` against the identity of `Δ[1]`). -/
theorem not_fibration_vertex :
    ¬ Fibration (SSet.const (stdSimplex.obj₀Equiv.symm 0) : 𝟙_ SSet.{u} ⟶ Δ[1]) := by
  intro hp
  obtain ⟨φ, -, hφ⟩ := horn.IsCompatible.exists_lift (n := 0) (i := 0)
    (f := fun _ _ => toUnit _) True.intro (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
    (fun j hj => by
      obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [SSet.comp_const, Category.comp_id, stdSimplex.δ_one_eq_const])
  have h := congrArg (fun g => stdSimplex.δ (0 : Fin 2) ≫ g) hφ
  simp only [SSet.comp_const, Category.comp_id, stdSimplex.δ_zero_eq_const] at h
  have := congrArg (fun g => stdSimplex.obj₀Equiv (SSet.yonedaEquiv g)) h
  simp only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at this
  exact absurd (show (0 : Fin 2) = 1 from this) (by decide)

/-- The symmetric spectrum with every level `Δ[1]` based at the vertex `0`, trivial
`Σₙ`-actions and constant structure maps. -/
def intervalSpectrum : SSet.SymmetricSpectrum.{u} where
  X _ := Δ[1]
  base _ := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := toUnit _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0)
  σ_base _ := by rw [← Category.assoc, comp_toUnit]
  σ_boundary _ := by rw [← Category.assoc, comp_toUnit]
  equivariant n m γ τ k x v := by
    cases m with
    | zero => rfl
    | succ m => rfl

/-- The identity of a simplicial set is a weak equivalence. -/
theorem isWeakEquivalence_id (K : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 K) := fun _ _ =>
  ⟨fun g => ⟨g, by rw [Category.id_comp]; exact Relation.EqvGen.refl _⟩,
    fun h h' hh => by simpa only [Category.id_comp] using hh⟩

/-- Every map out of the trivial spectrum is `fromTrivial`. -/
theorem eq_fromTrivial {E : SSet.SymmetricSpectrum.{u}} (f : trivial.{u} ⟶ E) :
    f = fromTrivial E :=
  Hom.ext (funext fun n => (Category.id_comp _).symm.trans (f.base n))

/-- The codiscrete simplicial set on a type `S`: its `n`-simplices are all maps
`Fin (n + 1) → S`, with faces and degeneracies by precomposition. -/
def codiscrete (S : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → S
  map θ := ↾fun x => x ∘ θ.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map into `codiscrete S` with the given values on vertices. -/
def codiscreteLift {Y : SSet.{u}} {S : Type u} (g : Y _⦋0⦌ → S) : Y ⟶ codiscrete S where
  app n := ↾fun y k => g (Y.map (SimplexCategory.const ⦋0⦌ n.unop k).op y)
  naturality n m θ := by
    ext y
    funext k
    change g (Y.map _ (Y.map θ y)) = g (Y.map _ y)
    rw [← Functor.map_comp_apply]
    rfl

/-- A map into `codiscrete S` is determined by its values on vertices. -/
theorem codiscrete_hom_ext {Y : SSet.{u}} {S : Type u} {f f' : Y ⟶ codiscrete S}
    (h : ∀ y : Y _⦋0⦌, f.app _ y 0 = f'.app _ y 0) : f = f' := by
  ext n y
  funext k
  have e : ∀ f : Y ⟶ codiscrete S,
      f.app n y k = f.app _ (Y.map (SimplexCategory.const ⦋0⦌ n.unop k).op y) 0 := fun f => by
    rw [NatTrans.naturality_apply]
    rfl
  exact (e f).trans ((h _).trans (e f').symm)

/-- `codiscreteLift g` takes the value `g y` at the vertex `y`. -/
theorem codiscreteLift_app_zero {Y : SSet.{u}} {S : Type u} (g : Y _⦋0⦌ → S) (y : Y _⦋0⦌) :
    (codiscreteLift g).app _ y 0 = g y := by
  change g (Y.map _ y) = g y
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

/-- A map from a subcomplex `A ⊆ X` into `codiscrete S`, `S` inhabited, extends to `X`
(send the vertices outside `A` to a chosen point). -/
theorem exists_ι_comp_eq_codiscrete {X : SSet.{u}} (A : X.Subcomplex) {S : Type u} (s₀ : S)
    (t : (A : SSet) ⟶ codiscrete S) : ∃ l : X ⟶ codiscrete S, A.ι ≫ l = t := by
  classical
  refine ⟨codiscreteLift fun x => if h : x ∈ A.obj _ then t.app _ ⟨x, h⟩ 0 else s₀,
    codiscrete_hom_ext fun a => ?_⟩
  rw [SSet.comp_app, ConcreteCategory.comp_apply, codiscreteLift_app_zero]
  exact dif_pos a.2

open SSet.modelCategoryQuillen in
/-- The codiscrete simplicial set on an inhabited type is a Kan complex: `∗` has the right
lifting property against every horn inclusion. -/
theorem fibration_toUnit_codiscrete {S : Type u} (s₀ : S) :
    Fibration (toUnit (codiscrete S)) := by
  rw [fibration_iff]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨l, hl⟩ := exists_ι_comp_eq_codiscrete _ s₀ t
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := toUnit_unique _ _ }⟩⟩

/-- Any two maps into a codiscrete simplicial set are homotopic (the homotopy is `f` at
the vertex `0` of `Δ[1]` and `f'` at the vertex `1`). -/
def codiscreteHomotopy {Y : SSet.{u}} {S : Type u} (f f' : Y ⟶ codiscrete S) :
    SSet.Homotopy f f' where
  h := codiscreteLift fun p =>
    if stdSimplex.obj₀Equiv p.2 = 0 then f.app _ p.1 0 else f'.app _ p.1 0
  h₀ := codiscrete_hom_ext fun y => by
    rw [SSet.comp_app, ConcreteCategory.comp_apply, codiscreteLift_app_zero]
    simp
  h₁ := codiscrete_hom_ext fun y => by
    rw [SSet.comp_app, ConcreteCategory.comp_apply, codiscreteLift_app_zero]
    simp
  rel := codiscrete_hom_ext fun p => (p.1.2 : p.1.1 ∈ (⊥ : Y.Subcomplex).obj _).elim

/-- Postcomposing a simplicial homotopy gives a simplicial homotopy. -/
theorem nonempty_homotopy_comp {X Y K : SSet.{u}} {a b : X ⟶ Y} (H : SSet.Homotopy a b)
    (k : Y ⟶ K) : Nonempty (SSet.Homotopy (a ≫ k) (b ≫ k)) :=
  ⟨H.postcomp (RelativeMorphism.botEquiv.symm k) (Subcomplex.isInitialBot.hom_ext _ _)⟩

/-- Precomposing a simplicial homotopy gives a simplicial homotopy. -/
theorem nonempty_comp_homotopy {X Y K : SSet.{u}} {a b : Y ⟶ K} (H : SSet.Homotopy a b)
    (k : X ⟶ Y) : Nonempty (SSet.Homotopy (k ≫ a) (k ≫ b)) :=
  ⟨H.precomp (RelativeMorphism.botEquiv.symm k) (Subcomplex.isInitialBot.hom_ext _ _)⟩

/-- The codiscrete simplicial set on an inhabited type is weakly contractible: it is
homotopy equivalent to the point (every two maps into it are homotopic). -/
theorem isWeakEquivalence_toUnit_codiscrete {S : Type u} (s₀ : S) :
    SSet.IsWeakEquivalence (toUnit (codiscrete S)) := by
  intro K _
  let v : 𝟙_ SSet.{u} ⟶ codiscrete S := SSet.const fun _ => s₀
  have hv : v ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
  refine ⟨fun g => ⟨v ≫ g, .rel _ _ ?_⟩, fun h h' hh => ?_⟩
  · simpa using nonempty_homotopy_comp (codiscreteHomotopy (toUnit _ ≫ v) (𝟙 _)) g
  · have step : ∀ {a b : codiscrete S ⟶ K},
        Relation.EqvGen (fun a b : codiscrete S ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b →
        Relation.EqvGen (fun a b : 𝟙_ SSet.{u} ⟶ K ↦ Nonempty (SSet.Homotopy a b))
          (v ≫ a) (v ≫ b) := by
      intro a b hab
      induction hab with
      | rel _ _ hr => exact .rel _ _ (nonempty_comp_homotopy hr.some v)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [← Category.assoc, hv, Category.id_comp] using step hh

/-- The symmetric spectrum with every level the codiscrete simplicial set on `{0, 1}`
(`ULift Bool`), based at the vertex `0`, with trivial `Σₙ`-actions and constant structure
maps. -/
def codiscreteSpectrum : SSet.SymmetricSpectrum.{u} where
  X _ := codiscrete (ULift.{u} Bool)
  base _ := SSet.const fun _ => ⟨false⟩
  act _ := 1
  act_base _ _ := Category.comp_id _
  σ _ := toUnit _ ≫ SSet.const fun _ => ⟨false⟩
  σ_base _ := by rw [← Category.assoc, comp_toUnit]
  σ_boundary _ := by rw [← Category.assoc, comp_toUnit]
  equivariant n m γ τ k x v := by
    cases m with
    | zero => rfl
    | succ m => rfl

/-- The unique map `X → ∗` to the trivial spectrum, levelwise `Xₙ → ∗`. -/
def toTrivialSSet (X : SSet.SymmetricSpectrum.{u}) : X ⟶ trivial.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- `E → ∗` is a level trivial fibration, `E` the codiscrete spectrum: every level is a
Kan complex and weakly contractible. -/
theorem levelTrivialFibrations_toTrivialSSet_codiscreteSpectrum :
    levelTrivialFibrations (toTrivialSSet codiscreteSpectrum.{u}) :=
  fun _ => ⟨fibration_toUnit_codiscrete (⟨false⟩ : ULift.{u} Bool),
    isWeakEquivalence_toUnit_codiscrete (⟨false⟩ : ULift.{u} Bool)⟩

end LevelCofibrationSanity

open LevelCofibrationSanity

open SSet.modelCategoryQuillen in
/-- The identity of a symmetric spectrum is a level fibration.
Catalogue: ht-def-level-fibration. -/
theorem levelFibrations_id (X : SSet.SymmetricSpectrum.{u}) : levelFibrations (𝟙 X) :=
  fun n => show Fibration (𝟙 (X.X n)) from inferInstance

/-- Non-instance: `∗ → Δ[1]` (levelwise the vertex `0`) is not a level fibration; it is a level
monomorphism and a level weak equivalence, so a cofibration/fibration or fibration/equivalence
swap would make it one.
Catalogue: ht-def-level-fibration. -/
theorem not_levelFibrations_fromTrivial_interval :
    ¬ levelFibrations (fromTrivial intervalSpectrum.{u}) :=
  fun h => not_fibration_vertex (h 0)

open SSet.modelCategoryQuillen in
/-- The identity of a symmetric spectrum is a level trivial fibration.
Catalogue: ht-def-level-fibration. -/
theorem levelTrivialFibrations_id (X : SSet.SymmetricSpectrum.{u}) :
    levelTrivialFibrations (𝟙 X) :=
  fun n => ⟨show Fibration (𝟙 (X.X n)) from inferInstance, isWeakEquivalence_id _⟩

/-- Agreement: the level trivial fibrations are the level fibrations that are level equivalences
(`levelEquivalences` of the LevelEquivalence module).
Catalogue: ht-def-level-fibration. -/
theorem levelTrivialFibrations_eq_inf :
    levelTrivialFibrations.{u} = levelFibrations ⊓ levelEquivalences :=
  MorphismProperty.ext _ _ fun _ _ f => by
    rw [MorphismProperty.inf_iff]
    exact ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩, fun h n => ⟨h.1 n, h.2 n⟩⟩

/-- Non-instance: `∗ → Δ[1]` is not a level trivial fibration.
Catalogue: ht-def-level-fibration. -/
theorem not_levelTrivialFibrations_fromTrivial_interval :
    ¬ levelTrivialFibrations (fromTrivial intervalSpectrum.{u}) :=
  fun h => not_fibration_vertex (h 0).1

/-- Agreement: the projective cofibrations (left lifting property against the level trivial
fibrations) are HSS's stable cofibrations of Definition 3.4.1, declared in TopologicalModel.
Catalogue: ht-def-projective-cofibration. -/
theorem stableCofibrations_eq_llp_levelTrivialFibrations :
    stableCofibrations.{u} = levelTrivialFibrations.llp :=
  rfl

/-- Non-instance: `E → ∗` is not a projective (= stable) cofibration, `E` the spectrum with every
level the codiscrete simplicial set on `{0, 1}` (based at `0`, trivial actions, constant
structure maps). `E → ∗` is itself a level trivial fibration, so the square with top `𝟙 E` and
bottom `𝟙 ∗` would have a lift `∗ → E` through which `𝟙 E` factors; but level `0` of `E` has two
vertices.
Catalogue: ht-def-projective-cofibration. -/
theorem not_stableCofibrations_toTrivialSSet_codiscreteSpectrum :
    ¬ stableCofibrations (toTrivialSSet codiscreteSpectrum.{u}) := by
  intro h
  have := h _ levelTrivialFibrations_toTrivialSSet_codiscreteSpectrum
  have sq : CommSq (𝟙 codiscreteSpectrum) (toTrivialSSet codiscreteSpectrum)
    (toTrivialSSet codiscreteSpectrum) (𝟙 _) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have e := congrArg (fun f => (Hom.app f 0).app (op ⦋0⦌)) sq.fac_left
  have e₀ := ConcreteCategory.congr_hom e (fun _ => ⟨false⟩ : codiscreteSpectrum.X 0 _⦋0⦌)
  have e₁ := ConcreteCategory.congr_hom e (fun _ => ⟨true⟩ : codiscreteSpectrum.X 0 _⦋0⦌)
  have := congrArg ULift.down (congrFun (e₀.symm.trans e₁) 0)
  exact Bool.false_ne_true this

/-- Degenerate case: the trivial spectrum `∗` is projective (`∗ → ∗` is the identity).
Catalogue: ht-def-projective-symmetric-spectrum. -/
theorem isProjective_trivial : IsProjective trivial.{u} := by
  have : IsIso (fromTrivial trivial.{u}) := by
    rw [← eq_fromTrivial (𝟙 _)]
    infer_instance
  exact MorphismProperty.llp_of_isIso _ _

/-- Characterisation: `A` is projective iff every map from `A` to the target of a level trivial
fibration lifts along it (`∗` is initial).
Catalogue: ht-def-projective-symmetric-spectrum. -/
theorem isProjective_iff_lift (A : SSet.SymmetricSpectrum.{u}) :
    IsProjective A ↔ ∀ ⦃E B : SSet.SymmetricSpectrum.{u}⦄ (p : E ⟶ B),
      levelTrivialFibrations p → ∀ g : A ⟶ B, ∃ h : A ⟶ E, h ≫ p = g := by
  constructor
  · intro hA E B p hp g
    have := hA p hp
    have sq : CommSq (fromTrivial E) (fromTrivial A) p g :=
      ⟨(eq_fromTrivial _).trans (eq_fromTrivial _).symm⟩
    exact ⟨sq.lift, sq.fac_right⟩
  · intro h E B p hp
    refine ⟨fun {f g} _ => ?_⟩
    obtain ⟨l, hl⟩ := h p hp g
    exact ⟨⟨⟨l, (eq_fromTrivial _).trans (eq_fromTrivial _).symm, hl⟩⟩⟩

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

namespace LevelCofibrationSanity

/-- The identity map is a weak homotopy equivalence. -/
lemma isWeakHomotopyEquiv_id (X : Type u) [TopologicalSpace X] :
    (ContinuousMap.id X).IsWeakHomotopyEquiv := by
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨id, fun q => ?_, fun q => ?_⟩, fun n x =>
    Function.bijective_iff_has_inverse.2 ⟨id, fun q => ?_, fun q => ?_⟩⟩
  · induction q
    rfl
  · induction q
    rfl
  · exact Quotient.inductionOn q fun _ => rfl
  · exact Quotient.inductionOn q fun _ => rfl

/-- The trivial topological symmetric spectrum `∗`, every level the one-point space. -/
def trivialSpectrum : SymmetricSpectrum.{u} where
  X _ := PUnit
  cg _ := inferInstance
  wh _ _ _ := Set.Subsingleton.isClosed fun _ _ _ _ => rfl
  base _ := PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := PUnit.unit
  kcont_σ _ := (continuous_const (y := PUnit.unit)).continuousGeneratedBy
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant _ _ _ _ _ _ := rfl

/-- The unique map `∗ → X`, levelwise the basepoint. -/
def fromTrivialSpectrum (X : SymmetricSpectrum.{u}) : trivialSpectrum.{u} ⟶ X :=
  ⟨fun n => ContinuousMap.const _ (X.base n), fun _ => rfl, fun n γ _ => (X.act_base n γ).symm,
    fun n _ t => (X.σ_base n t).symm⟩

/-- Maps out of `∗` are unique (each is levelwise the basepoint). -/
theorem trivialSpectrum_hom_ext {X : SymmetricSpectrum.{u}} (f g : trivialSpectrum.{u} ⟶ X) :
    f = g :=
  Hom.ext (funext fun n => ContinuousMap.ext fun _ => (f.base n).trans (g.base n).symm)

/-- The levels `Z, ∗, ∗, …`. -/
def LevelZeroX (Z : Type) (n : ℕ) : Type :=
  Nat.casesOn n Z fun _ => PUnit

/-- The topology of the levels `Z, ∗, ∗, …`. -/
instance LevelZeroX.instTop (Z : Type) [TopologicalSpace Z] (n : ℕ) :
    TopologicalSpace (LevelZeroX Z n) :=
  Nat.casesOn (motive := fun n => TopologicalSpace (LevelZeroX Z n)) n
    (inferInstanceAs (TopologicalSpace Z)) fun _ => inferInstanceAs (TopologicalSpace PUnit)

/-- The symmetric spectrum with level `0` a pointed Hausdorff compactly generated space
`(Z, z)` and every higher level a point (trivial actions and structure maps). -/
def levelZero (Z : Type) [TopologicalSpace Z] [CompactlyGeneratedSpace.{0} Z] [T2Space Z]
    (z : Z) : SymmetricSpectrum.{0} where
  X := LevelZeroX Z
  cg n := by
    cases n
    · exact inferInstanceAs (CompactlyGeneratedSpace Z)
    · exact inferInstanceAs (CompactlyGeneratedSpace PUnit)
  wh n := by
    cases n
    · exact fun _ f => IsCompact.isClosed (X := Z) (isCompact_range f.continuous)
    · exact fun _ _ => Set.Subsingleton.isClosed (X := PUnit) fun _ _ _ _ => rfl
  base n := Nat.casesOn (motive := fun n => LevelZeroX Z n) n z fun _ => PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := PUnit.unit
  kcont_σ _ := (continuous_const (y := PUnit.unit)).continuousGeneratedBy
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant n m γ τ x p := by
    rcases m with _ | m
    · rw [Subsingleton.elim τ 1, map_one]
      rfl
    · rfl

/-- `ℚ` with the discrete topology. -/
def DiscreteRat := ℚ

instance : TopologicalSpace DiscreteRat := ⊥

instance : DiscreteTopology DiscreteRat := ⟨rfl⟩

/-- The spectrum with level `0` the rationals `ℚ` (based at `0`), higher levels a point. -/
def ratSpectrum : SymmetricSpectrum.{0} := levelZero ℚ 0

/-- The spectrum with level `0` the discrete rationals, higher levels a point. -/
def discreteRatSpectrum : SymmetricSpectrum.{0} := levelZero DiscreteRat (0 : ℚ)

/-- The identity of the rationals, discrete to usual topology, in level `0`. -/
def discreteRatMap : discreteRatSpectrum ⟶ ratSpectrum where
  app n := Nat.casesOn (motive := fun n => C(discreteRatSpectrum.X n, ratSpectrum.X n)) n
    (⟨fun q : DiscreteRat => (q : ℚ), continuous_of_discreteTopology⟩ : C(DiscreteRat, ℚ))
    fun _ => ContinuousMap.id PUnit
  base n := by cases n <;> rfl
  act n _ _ := by cases n <;> rfl
  σ _ _ _ := rfl

/-- A continuous map out of a preconnected space into a totally disconnected one is
constant. -/
lemma apply_eq_of_totallyDisconnected {Z Y : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    [TopologicalSpace Y] [TotallyDisconnectedSpace Y] (h : C(Z, Y)) (s t : Z) : h s = h t :=
  (isPreconnected_range h.continuous).subsingleton ⟨s, rfl⟩ ⟨t, rfl⟩

/-- A continuous bijection onto a totally disconnected space is a weak homotopy
equivalence (every path and every cube in the target is constant). -/
lemma isWeakHomotopyEquiv_of_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] (g : C(X, Y)) (hg : Function.Bijective g) :
    g.IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => induction b with | mk b =>
    obtain ⟨γ⟩ := Quotient.exact h
    have := apply_eq_of_totallyDisconnected γ.toContinuousMap 0 1
    simp only [Path.coe_toContinuousMap, Path.source, Path.target] at this
    rw [hg.1 this]
  · induction b with | mk b =>
    exact ⟨ZerothHomotopy.mk (Function.surjInv hg.2 b),
      congrArg ZerothHomotopy.mk (Function.surjInv_eq hg.2 b)⟩
  · induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    obtain ⟨H⟩ := Quotient.exact h
    refine congrArg _ (Subtype.ext (ContinuousMap.ext fun t => hg.1 ?_))
    have := apply_eq_of_totallyDisconnected H.toContinuousMap (0, t) (1, t)
    simpa using this
  · induction b using Quotient.inductionOn with | h r =>
    let p : C(Fin n → unitInterval, X) := ⟨fun t => Function.surjInv hg.2 (r.1 t),
      continuous_of_const fun s t => by rw [apply_eq_of_totallyDisconnected r.1 s t]⟩
    refine ⟨Quotient.mk _ ⟨p, fun t ht => ?_⟩, congrArg _ (Subtype.ext
      (ContinuousMap.ext fun t => Function.surjInv_eq hg.2 _))⟩
    refine hg.1 ((Function.surjInv_eq hg.2 _).trans (r.2 t ht))

/-- The singular simplicial set functor sends a continuous bijection onto a totally
disconnected space to an isomorphism (every singular simplex of the target is constant). -/
lemma isIso_toSSet_map {X Y : TopCat.{0}} [TotallyDisconnectedSpace Y] (g : X ⟶ Y)
    (hg : Function.Bijective g) : IsIso (TopCat.toSSet.map g) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  have key : ∀ x, Y.toSSetObjEquiv n ((TopCat.toSSet.map g).app n x) =
      g.hom.comp (X.toSSetObjEquiv n x) := fun _ => rfl
  refine ⟨fun x x' h => (X.toSSetObjEquiv n).injective (ContinuousMap.ext fun t => hg.1 ?_),
    fun y => ?_⟩
  · have := congrArg (Y.toSSetObjEquiv n) h
    rw [key, key] at this
    exact DFunLike.congr_fun this t
  · let c := Y.toSSetObjEquiv n y
    let k : C(stdSimplex ℝ (Fin (n.unop.len + 1)), X) := ⟨fun t => Function.surjInv hg.2 (c t),
      continuous_of_const fun s t => by rw [apply_eq_of_totallyDisconnected c s t]⟩
    refine ⟨(X.toSSetObjEquiv n).symm k, (Y.toSSetObjEquiv n).injective ?_⟩
    rw [key, Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun t => Function.surjInv_eq hg.2 _

open SSet.modelCategoryQuillen in
/-- The identity `ℚ_δ → ℚ` in level `0` is a level trivial fibration: in every level it
is a continuous bijection onto a totally disconnected space, so `Sing` of it is an isomorphism
and it is a weak homotopy equivalence. -/
theorem levelTrivialFibrations_discreteRatMap : levelTrivialFibrations discreteRatMap := by
  have hb : ∀ n, Function.Bijective (Hom.app discreteRatMap n) := fun n => by
    rcases n with _ | n
    · exact Function.bijective_id
    · exact Function.bijective_id
  have ht : ∀ n, TotallyDisconnectedSpace (ratSpectrum.X n) := fun n => by
    rcases n with _ | n
    · exact inferInstanceAs (TotallyDisconnectedSpace ℚ)
    · exact inferInstanceAs (TotallyDisconnectedSpace PUnit)
  refine ⟨fun n => ?_, fun n => isWeakHomotopyEquiv_of_bijective _ (hb n)⟩
  have := isIso_toSSet_map (Y := TopCat.of (ratSpectrum.X n))
    (TopCat.ofHom (Hom.app discreteRatMap n)) (hb n)
  exact (inferInstance : Fibration (TopCat.toSSet.map (TopCat.ofHom (Hom.app discreteRatMap n))))

/-- The spectrum `ratSpectrum` is not projective: its identity does not lift along
`discreteRatMap`, since the identity `ℚ → ℚ_δ` is not continuous. -/
theorem not_isProjective_ratSpectrum : ¬ IsProjective ratSpectrum := by
  intro h
  obtain ⟨l, hl⟩ := h discreteRatMap levelTrivialFibrations_discreteRatMap (𝟙 _)
  have hq : ∀ q : ℚ, ((Hom.app l 0 q : DiscreteRat) : ℚ) = q := fun q =>
    DFunLike.congr_fun (congrArg (fun f => Hom.app f 0) hl) q
  have ho : IsOpen ((Hom.app l 0) ⁻¹' {((0 : ℚ) : DiscreteRat)}) :=
    (isOpen_discrete (α := DiscreteRat) _).preimage (Hom.app l 0).continuous
  have he : (Hom.app l 0) ⁻¹' {((0 : ℚ) : DiscreteRat)} = ({0} : Set ℚ) := by
    ext q
    change ((Hom.app l 0 q : DiscreteRat) : ℚ) = (0 : ℚ) ↔ (q : ℚ) = (0 : ℚ)
    rw [hq q]
    exact Iff.rfl
  rw [he] at ho
  exact not_isOpen_singleton (0 : ℚ) ho

/-- The unique map `X → ∗` to the trivial spectrum, levelwise constant. -/
def toTrivialSpectrum (X : SymmetricSpectrum.{u}) : X ⟶ trivialSpectrum.{u} :=
  ⟨fun _ => ContinuousMap.const _ PUnit.unit, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end LevelCofibrationSanity

open LevelCofibrationSanity

open SSet.modelCategoryQuillen in
/-- Agreement: a map of topological symmetric spectra is a level fibration iff every `fₙ` is a
Quillen (Serre) fibration in the sense of `TopCat.quillenFibrationsOf`.
Catalogue: ht-def-level-fibration. -/
theorem levelFibrations_iff {X Y : SymmetricSpectrum.{u}} (f : X ⟶ Y) :
    levelFibrations f ↔
      ∀ n, TopCat.quillenFibrationsOf (𝟭 TopCat.{u}) (TopCat.ofHom (Hom.app f n)) :=
  forall_congr' fun _ => HomotopicalAlgebra.fibration_iff _

/-- The identity of a topological symmetric spectrum is a level fibration.
Catalogue: ht-def-level-fibration. -/
theorem levelFibrations_id (X : SymmetricSpectrum.{u}) : levelFibrations (𝟙 X) := by
  show SSet.SymmetricSpectrum.levelFibrations (singFunctor.map (𝟙 X))
  rw [singFunctor.map_id]
  exact SSet.SymmetricSpectrum.levelFibrations_id _

/-- The identity of a topological symmetric spectrum is a level trivial fibration.
Catalogue: ht-def-level-fibration. -/
theorem levelTrivialFibrations_id (X : SymmetricSpectrum.{u}) : levelTrivialFibrations (𝟙 X) :=
  ⟨levelFibrations_id X, fun n => isWeakHomotopyEquiv_id (X.X n)⟩

/-- Characterisation: level trivial fibrations are level equivalences.
Catalogue: ht-def-level-fibration. -/
theorem levelTrivialFibrations_le_levelEquivalences :
    levelTrivialFibrations.{u} ≤ levelEquivalences :=
  fun _ _ _ h => h.2

/-- Degenerate case: isomorphisms are projective cofibrations.
Catalogue: ht-def-projective-cofibration. -/
theorem projectiveCofibrations_of_isIso {A B : SymmetricSpectrum.{u}} (i : A ⟶ B) [IsIso i] :
    projectiveCofibrations i :=
  MorphismProperty.llp_of_isIso _ _

/-- Characterisation: a projective cofibration lifts against every level trivial fibration (the
lift is on the left: `i` is the left map of the square).
Catalogue: ht-def-projective-cofibration. -/
theorem hasLiftingProperty_of_projectiveCofibrations {A B E Y : SymmetricSpectrum.{u}}
    {i : A ⟶ B} {p : E ⟶ Y} (hi : projectiveCofibrations i) (hp : levelTrivialFibrations p) :
    HasLiftingProperty i p :=
  hi p hp

/-- Degenerate case: the trivial spectrum `∗` is projective.
Catalogue: ht-def-projective-symmetric-spectrum. -/
theorem isProjective_trivialSpectrum : IsProjective trivialSpectrum.{u} :=
  fun E _ _ _ _ => ⟨fromTrivialSpectrum E, trivialSpectrum_hom_ext _ _⟩

/-- Characterisation (the source's clause): `A` is projective iff `∗ → A` is a projective
cofibration.
Catalogue: ht-def-projective-symmetric-spectrum. -/
theorem isProjective_iff_projectiveCofibrations (A : SymmetricSpectrum.{u}) :
    IsProjective A ↔ projectiveCofibrations (fromTrivialSpectrum A) := by
  constructor
  · intro hA E B p hp
    refine ⟨fun {f g} _ => ?_⟩
    obtain ⟨l, hl⟩ := hA p hp g
    exact ⟨⟨⟨l, trivialSpectrum_hom_ext _ _, hl⟩⟩⟩
  · intro h E B p hp g
    have := h p hp
    have sq : CommSq (fromTrivialSpectrum E) (fromTrivialSpectrum A) p g :=
      ⟨trivialSpectrum_hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩

/-- Non-instance: `∗ → ℚ` (level `0` the rationals, every higher level a point) is not a
projective cofibration. It has no lift against the level trivial fibration `ℚ_δ → ℚ` (level `0`
the identity out of the discrete rationals, a continuous bijection onto a totally disconnected
space), since the identity `ℚ → ℚ_δ` is not continuous.
Catalogue: ht-def-projective-cofibration. -/
theorem not_projectiveCofibrations_fromTrivialSpectrum_ratSpectrum :
    ¬ projectiveCofibrations (fromTrivialSpectrum ratSpectrum) :=
  fun h => not_isProjective_ratSpectrum ((isProjective_iff_projectiveCofibrations _).2 h)

/-- Degenerate case: identities are level cofibrations (in every level a relative `Σₙ`-cell
complex with no cells).
Catalogue: ht-def-level-cofibration-2. -/
theorem levelCofibrations_id (X : SymmetricSpectrum.{0}) : levelCofibrations (𝟙 X) := fun n => by
  rw [CategoryTheory.Functor.map_id]
  exact Action.Sanity.basedCellCofibrations_id _

/-- Non-instance: the collapse `ℚ → ∗` (level `0` the rationals) is not a level cofibration. The
underlying map of a `Σ₀`-cofibration has the left lifting property against the indiscrete space
over the point, so it is injective (`Action.Sanity.injective_of_llp`); the collapse is not.
Catalogue: ht-def-level-cofibration-2. -/
theorem not_levelCofibrations_toTrivialSpectrum_ratSpectrum :
    ¬ levelCofibrations (toTrivialSpectrum ratSpectrum) := by
  intro h
  obtain ⟨Z, W, f', r, J, _, _, _, _, ⟨c⟩⟩ := h 0
  have hllp : (MorphismProperty.ofHoms fun p : Subgroup (ULift.{0} (Equiv.Perm (Fin 0))) × ℕ =>
      Action.copowerMap (_ ⧸ p.1) (TopCat.diskBoundaryInclusion.{0} p.2)).rlp.llp
        ((Under.forget _).map ((basedLevel 0).map (toTrivialSpectrum ratSpectrum))) :=
    MorphismProperty.of_retract (r.map (Under.forget _))
      (MorphismProperty.transfiniteCompositionsOfShape_le _ J _
        (MorphismProperty.TransfiniteCompositionOfShape.mem _
          ((RelativeCellComplex.transfiniteCompositionOfShape _ c).ofLE
            (MorphismProperty.pushouts_le_iff.2 (MorphismProperty.coproducts_le_llp_rlp _)))))
  have h01 : (0 : ℚ) = 1 := Action.Sanity.injective_of_llp _ (fun _ _ => rfl) hllp
    (a₁ := (0 : ℚ)) (a₂ := (1 : ℚ)) rfl
  exact zero_ne_one h01

end SymmetricSpectrum
