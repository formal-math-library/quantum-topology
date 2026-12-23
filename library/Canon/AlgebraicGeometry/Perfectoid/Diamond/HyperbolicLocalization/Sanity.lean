import Canon.AlgebraicGeometry.Perfectoid.Diamond.HyperbolicLocalization
import Canon.AlgebraicGeometry.Perfectoid.Diamond.SixFunctor.SheafTheory.Sanity
import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.LocalSystems
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Monodromic
import Canon.Lemmas.ComplementaryLemmas.PointSheaves.Kernels
import Canon.Lemmas.ComplementaryLemmas.ProfiniteVSite.LineAction
import Canon.Lemmas.ComplementaryLemmas.StableLifts.PartialSupports
import Canon.Lemmas.ComplementaryLemmas.StableLifts.SupportedImages
import Canon.Lemmas.ComplementaryLemmas.TwoFiberProduct.Cartesian
import Canon.Models.FurtherTheory.DerivedInfinityCategory.Rectification
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Defs
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.Algebra.Group.Action.Option
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

universe w u v u₂ v₂

noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory

namespace AlgebraicGeometry.Perfectoid.PerfdData.HyperbolicModel

/-- The one-point site with `𝒪 = ℚ`. -/
def qData : PerfdData.{0, 0, 0} (Discrete PUnit.{1}) where
  space := (Functor.const _).obj (TopCat.of PUnit)
  ring := (Functor.const _).obj (CommRingCat.of ℚ)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding _ _ := Topology.IsOpenEmbedding.id
  compactSpace _ := inferInstanceAs (CompactSpace PUnit)
  exists_point _ _ x _ _ := ⟨⟨⟨⟩⟩, x, 𝟙 _, 𝟙 _, Subsingleton.elim _ _, rfl, rfl⟩

/-- The point. -/
abbrev T0 : (Discrete PUnit.{1})ᵒᵖ := op ⟨⟨⟩⟩

/-- `ℙ¹ = Option ℚ` (`none = ∞`) on the point site. -/
abbrev P1 : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := (Functor.const _).obj (Option ℚ)

/-- The point as a presheaf. -/
abbrev pt1 : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

/-- `ℙ¹ → pt`. -/
abbrev toPt1 : P1 ⟶ pt1 := (Functor.const _).map (TypeCat.ofHom fun _ => ⟨⟩)

/-- The constant sub-presheaf `s ⊆ ℙ¹`. -/
def constSub (s : Set (Option ℚ)) : Subfunctor P1 := ⟨fun _ => s, fun _ _ hx => hx⟩

/-- `X_0^+ = 𝔸¹`, `X_1^+ = {∞}`. -/
def attrSet (i : Fin 2) : Set (Option ℚ) := {x | Option.isSome x ↔ i = 0}

/-- `X_0^- = {0}`, `X_1^- = ℙ¹ ∖ {0}`. -/
def repSet (i : Fin 2) : Set (Option ℚ) := {x | x = some 0 ↔ i = 0}

/-- `m⁺(r, x) = r x` on `ℙ¹` (`∞ ↦ ∞`). -/
def attrFun (r : ℚ) (x : Option ℚ) : Option ℚ := x.map (r * ·)

/-- `m⁻(r, x) = r⁻¹ x` on `ℙ¹`, `m⁻(0, x) = lim_{t → ∞} t • x`. -/
def repFun (r : ℚ) (x : Option ℚ) : Option ℚ :=
  if r = 0 then (if x = some 0 then some 0 else none) else x.map (r⁻¹ * ·)

theorem attrFun_units (t : ℚˣ) (x : Option ℚ) : attrFun t x = t • x := by
  cases x <;> simp [attrFun, Units.smul_def]

theorem attrFun_mul (t : ℚˣ) (r : ℚ) (x : Option ℚ) : attrFun (t * r) x = t • attrFun r x := by
  cases x <;> simp [attrFun, Units.smul_def, mul_assoc]

theorem repFun_units (t : ℚˣ) (x : Option ℚ) : repFun t x = t⁻¹ • x := by
  cases x <;> simp [repFun, Units.smul_def]

theorem repFun_mul (t : ℚˣ) (r : ℚ) (x : Option ℚ) : repFun (t * r) x = t⁻¹ • repFun r x := by
  by_cases hr : r = 0
  · subst hr
    rcases x with _ | q
    · simp [repFun]
    · by_cases hq : q = 0 <;> simp [repFun, hq]
  · rcases x with _ | q
    · simp [repFun, hr]
    · simp [repFun, hr, Units.smul_def]
      ring

theorem repFun_eq_some_zero_iff (r : ℚ) (x : Option ℚ) : repFun r x = some 0 ↔ x = some 0 := by
  unfold repFun
  split_ifs with hr hx
  · simp [hx]
  · simp [hx]
  · rcases x with _ | q <;> simp [hr]

theorem attrFun_mem (i : Fin 2) (r : ℚ) {x : Option ℚ} (hx : x ∈ attrSet i) :
    attrFun r x ∈ attrSet i := by
  simpa [attrSet, attrFun] using hx

theorem attrFun_fixed (r : ℚ) {x : Option ℚ} (hx : x = none ∨ x = some 0) : attrFun r x = x := by
  rcases hx with rfl | rfl <;> simp [attrFun]

theorem repFun_fixed (r : ℚ) {x : Option ℚ} (hx : x = none ∨ x = some 0) : repFun r x = x := by
  rcases hx with rfl | rfl <;> by_cases hr : r = 0 <;> simp [repFun, hr]

theorem repFun_mem (i : Fin 2) (r : ℚ) {x : Option ℚ} (hx : x ∈ repSet i) :
    repFun r x ∈ repSet i := by
  change repFun r x = some 0 ↔ i = 0
  rw [repFun_eq_some_zero_iff]
  exact hx

theorem mem_attrSet_zero (q : ℚ) : some q ∈ attrSet 0 := by simp [attrSet]

theorem none_mem_attrSet_one : none ∈ attrSet 1 := by simp [attrSet]

theorem mem_repSet_one (q : ℚ) (hq : q ≠ 0) : some q ∈ repSet 1 := by simp [repSet, hq]

theorem none_mem_repSet_one : none ∈ repSet 1 := by simp [repSet]

theorem attrSet_cover (x : Option ℚ) : ∃ i, x ∈ attrSet i := by
  rcases x with _ | q
  · exact ⟨1, none_mem_attrSet_one⟩
  · exact ⟨0, mem_attrSet_zero q⟩

theorem repSet_cover (x : Option ℚ) : ∃ i, x ∈ repSet i := by
  by_cases hx : x = some 0
  · exact ⟨0, by simp [repSet, hx]⟩
  · exact ⟨1, by simp [repSet, hx]⟩

theorem fin_two_aux : ∀ i j : Fin 2, i ≠ j → (i = 0 ↔ j = 0) → False := by decide

theorem smul_some_zero (t : ℚˣ) : (t • some (0 : ℚ) : Option ℚ) = some 0 := by
  simp

/-- On the point site every sub-presheaf is cut out by `∅` or `univ` (catches a locus condition
that ignores `Q`). Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem isLocusWithin_pt (Q : ∀ T : Discrete PUnit.{1}, Set (qData.space.obj T) → Prop)
    (h₀ : ∀ T, Q T ∅) (h₁ : ∀ T, Q T Set.univ) {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type}
    (H G : Subfunctor F) : qData.IsLocusWithin Q H G := by
  rintro ⟨⟨⟩⟩ s -
  by_cases hs : s ∈ G.obj T0
  · refine ⟨Set.univ, h₁ _, ?_⟩
    rintro ⟨⟨⟩⟩ g
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa using hs
  · refine ⟨∅, h₀ _, ?_⟩
    rintro ⟨⟨⟩⟩ g
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, hs, false_iff, Set.subset_empty_iff,
      Set.range_eq_empty_iff]
    exact fun h => (h.false PUnit.unit).elim

/-- `∅ ⊆ pt` is not cut out by `U = univ`: the membership condition is an `iff` (this rules out
a version of the definition that states only one direction, without the converse).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem not_isLocusWithin_bot :
    ¬ qData.IsLocusWithin (fun _ U => U = Set.univ) ⊤ (⊥ : Subfunctor pt1) := by
  intro h
  obtain ⟨U, hU, h'⟩ := h ⟨⟨⟩⟩ PUnit.unit trivial
  exact (h' ⟨⟨⟩⟩ (𝟙 _)).2 (by rw [hU]; exact Set.subset_univ _)

/-- `𝔾_m` scaling `ℙ¹`: `t • x = t x`, `t • ∞ = ∞`. -/
def scaling : GmAction qData toPt1 where
  act _ := inferInstanceAs (MulAction ℚˣ (Option ℚ))
  map_smul _ _ _ := rfl
  app_smul _ _ _ := rfl

/-- An action over `X` itself (`f = 𝟙`) is trivial: actions preserve the fibres of `f` (catches a
dropped fibre condition). Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem smul_eq_self_of_id (a : GmAction qData (𝟙 P1)) (t : (qData.ring.obj T0)ˣ)
    (x : P1.obj T0) : letI := a.act T0; t • x = x :=
  a.app_smul T0 t x

/-- The fixed points of scaling on `ℙ¹` are exactly `0` and `∞` (catches a fixed locus that is
everything, or that uses some instead of all units).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem mem_fixedLocus_scaling (T : (Discrete PUnit.{1})ᵒᵖ) (x : Option ℚ) :
    x ∈ scaling.fixedLocus.obj T ↔ x = none ∨ x = some 0 := by
  constructor
  · intro hx
    have h : (Units.mk0 (2 : ℚ) two_ne_zero • x : Option ℚ) = x := hx (𝟙 T) _
    rcases x with _ | q
    · exact Or.inl rfl
    · have : (2 : ℚ) * q = q := by simpa [Units.smul_def] using h
      exact Or.inr (congrArg some (by linarith))
  · rintro (rfl | rfl) T' g t
    · rfl
    · exact smul_some_zero t

/-- The inverse action: `2 ⋆ 1 = 1/2` (catches `inv` not inverting).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem inv_smul_scaling :
    SMul.smul (self := (scaling.inv.act T0).toSMul) (Units.mk0 (2 : ℚ) two_ne_zero)
      (some 1 : Option ℚ) = some (1 / 2) := by
  change ((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ • (some 1 : Option ℚ)) = some (1 / 2)
  simp [Units.smul_def]

/-- The extension `m⁺` on `X_i^+`. -/
def attrExtP1 (i : Fin 2) (T : (Discrete PUnit.{1})ᵒᵖ) (r : qData.ring.obj T)
    (x : (constSub (attrSet i)).obj T) : (constSub (attrSet i)).obj T :=
  ⟨attrFun r x.1, attrFun_mem i r x.2⟩

/-- The extension `m⁻` on `X_i^-`. -/
def repExtP1 (i : Fin 2) (T : (Discrete PUnit.{1})ᵒᵖ) (r : qData.ring.obj T)
    (x : (constSub (repSet i)).obj T) : (constSub (repSet i)).obj T :=
  ⟨repFun r x.1, repFun_mem i r x.2⟩

/-- Multiplication `𝔸¹ × X_i^+ → X_i^+` extends scaling (catches the wrong sign in the unit
clause). Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem isAttracting_attrExtP1 (i : Fin 2) :
    scaling.IsAttractingExtension (constSub (attrSet i)) (attrExtP1 i) :=
  ⟨fun _ t x => attrFun_units t x.1, fun _ t r x => attrFun_mul t r x.1, fun _ _ _ _ _ => rfl,
    fun T r x hx => attrFun_fixed r ((mem_fixedLocus_scaling T x.1).1 hx)⟩

/-- The inverse action has the same fixed points: `t⁻¹ • x = x` for all units `t` iff `t • x = x`
for all `t` (used by the repellers' projection law; catches `inv` changing the fixed locus).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem mem_inv_fixedLocus_iff {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C}
    {X S : Cᵒᵖ ⥤ Type v} {f : X ⟶ S} (a : GmAction P f) {T : Cᵒᵖ} (x : X.obj T) :
    x ∈ a.inv.fixedLocus.obj T ↔ x ∈ a.fixedLocus.obj T := by
  rw [ComplementaryLemmas.fixedLocus_inv]

/-- `(r, x) ↦ r⁻¹ x` is an extension for the inverse action on `X_i^-`.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem isRepelling_repExtP1 (i : Fin 2) :
    scaling.inv.IsAttractingExtension (constSub (repSet i)) (repExtP1 i) :=
  ⟨fun _ t x => repFun_units t x.1, fun _ t r x => repFun_mul t r x.1, fun _ _ _ _ _ => rfl,
    fun T r x hx => repFun_fixed r
      ((mem_fixedLocus_scaling T x.1).1 ((mem_inv_fixedLocus_iff scaling x.1).1 hx))⟩

/-- Multiplication is not a repelling extension (`(𝔸¹)⁻ × 𝔸¹ → 𝔸¹`) of scaling on `𝔸¹` (catches
`inv` not inverting, and a sign flip in the unit clause).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem not_isRepelling_mul :
    ¬ scaling.inv.IsAttractingExtension (constSub (attrSet 0)) (attrExtP1 0) := by
  intro h
  have h2 := h.1 T0 (Units.mk0 (2 : ℚ) two_ne_zero) ⟨some 1, mem_attrSet_zero 1⟩
  change attrFun 2 (some 1) = (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ • (some 1 : Option ℚ) at h2
  norm_num [attrFun, Units.smul_def] at h2

/-- The limit `lim_{t → 0} t • 3 = 0` on `𝔸¹` (catches a limit map at `r = 1`).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem limitMap_scaling :
    ((scaling.limitMap (isAttracting_attrExtP1 0)).app T0 ⟨some 3, mem_attrSet_zero 3⟩).1 =
      some 0 := by
  change attrFun 0 (some 3) = some 0
  simp [attrFun]

section Sigma

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {F Z H : Cᵒᵖ ⥤ Type v}
  {ι : Type} {G : ι → Subfunctor F} (p : ∀ i, (G i).toFunctor ⟶ Z)

variable (P) in
/-- The summand `Gᵢ → ⊔ᵢ Gᵢ`. -/
def sigmaIncl (i : ι) : (G i).toFunctor ⟶ (P.sigmaSubfunctor G p).toFunctor :=
  Subfunctor.lift (FunctorToTypes.prod.lift (G i).ι (p i))
    ((le_iSup (fun i => Subfunctor.range (FunctorToTypes.prod.lift (G i).ι (p i))) i).trans
      (Subfunctor.le_sheafify _ _))

/-- `⊔ᵢ Gᵢ` is the disjoint union in v-sheaves: maps `φᵢ : Gᵢ → H` to a v-sheaf `H` extend uniquely.
The images of the `pᵢ` are disjoint as v-sheaves: sections of `Gᵢ` and `Gⱼ` with the same image
exist only over spaces covered by the empty family. -/
theorem existsUnique_sigma_hom
    (hp : ∀ i j, i ≠ j → ∀ (T : Cᵒᵖ) (x : (G i).obj T) (y : (G j).obj T),
      (p i).app T x = (p j).app T y → ⊥ ∈ P.vTopology T.unop)
    (hH : Presieve.IsSheaf P.vTopology H) (φ : ∀ i, (G i).toFunctor ⟶ H) :
    ∃! ψ : (P.sigmaSubfunctor G p).toFunctor ⟶ H, ∀ i, sigmaIncl P p i ≫ ψ = φ i := by
  let W : Subfunctor (FunctorToTypes.prod F Z) :=
    ⨆ i, Subfunctor.range (FunctorToTypes.prod.lift (G i).ι (p i))
  let e (i : ι) : (G i).toFunctor ⟶ W.toFunctor :=
    Subfunctor.lift (FunctorToTypes.prod.lift (G i).ι (p i))
      (le_iSup (fun i => Subfunctor.range (FunctorToTypes.prod.lift (G i).ι (p i))) i)
  have hW (T : Cᵒᵖ) (w : W.toFunctor.obj T) :
      ∃ (i : ι) (x : (G i).toFunctor.obj T), (e i).app T x = w := by
    obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le w.2)
    exact ⟨i, x, Subtype.ext hx⟩
  have key {T : Cᵒᵖ} {i j : ι} (x : (G i).toFunctor.obj T) (y : (G j).toFunctor.obj T)
      (h : (e i).app T x = (e j).app T y) : (φ i).app T x = (φ j).app T y := by
    have h' := congrArg Subtype.val h
    obtain rfl | hij := eq_or_ne i j
    · obtain rfl : x = y := Subtype.ext (congrArg Prod.fst h')
      rfl
    · exact (hH _ (hp i j hij T x y (congrArg Prod.snd h'))).isSeparatedFor.ext fun _ _ h => h.elim
  choose i x hx using hW
  let ψ₀ : W.toFunctor ⟶ H :=
    { app T := TypeCat.ofHom fun w => (φ (i T w)).app T (x T w)
      naturality T T' g := by
        ext w
        refine (key _ ((G _).toFunctor.map g (x T w)) ?_).trans
          (NatTrans.naturality_apply (φ (i T w)) g (x T w))
        exact (hx T' _).trans ((congrArg (W.toFunctor.map g) (hx T w)).symm.trans
          (NatTrans.naturality_apply (e _) g _).symm) }
  have h₀ (j : ι) : e j ≫ ψ₀ = φ j := by
    ext T y
    exact key _ y (hx _ _)
  refine ⟨W.sheafifyLift ψ₀ hH, fun j => ?_, fun ψ hψ => W.to_sheafify_lift_unique hH _ _ ?_⟩
  · exact (congrArg (e j ≫ ·) (W.to_sheafifyLift ψ₀ hH)).trans (h₀ j)
  · rw [Subfunctor.to_sheafifyLift]
    ext T w
    exact (congrArg (ψ.app T ∘ (Subfunctor.homOfLe (W.le_sheafify P.vTopology)).app T)
      (hx T w).symm).trans (congrArg (fun φ => φ.app T (x T w)) (hψ (i T w)))

/-- `⊔ᵢ Gᵢ` is a v-sheaf if `F` and `Z` are. -/
theorem isSheaf_sigma (hF : Presieve.IsSheaf P.vTopology F) (hZ : Presieve.IsSheaf P.vTopology Z) :
    Presieve.IsSheaf P.vTopology (P.sigmaSubfunctor G p).toFunctor :=
  Subfunctor.sheafify_isSheaf _ <| (isSheaf_iff_isSheaf_of_type _ _).1 <|
    ObjectProperty.prop_of_isLimit _ (FunctorToTypes.binaryProductLimit F Z) <| by
      rintro (_ | _)
      exacts [(isSheaf_iff_isSheaf_of_type _ _).2 hF, (isSheaf_iff_isSheaf_of_type _ _).2 hZ]

end Sigma

section Pieces

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {X S H : Cᵒᵖ ⥤ Type v}
  {f : X ⟶ S} {a : GmAction P f} (d : AttractorRepellerDecomposition a)

/-- Different fixed pieces have common sections only over spaces that the empty family covers. -/
theorem bot_mem_vTopology {i j : Fin d.n} (hij : i ≠ j) {T : Cᵒᵖ} {x : X.obj T}
    (hi : x ∈ (a.fixedLocus ⊓ d.attr i).obj T) (hj : x ∈ (a.fixedLocus ⊓ d.attr j).obj T) :
    ⊥ ∈ P.vTopology T.unop :=
  P.vTopology.superset_covering (fun _ _ h => h) (d.disjoint i j hij T ⟨hi, hj⟩)

/-- `X⁺` is the disjoint union of the `X_i^+` in v-sheaves, `q⁺` is the inclusion on `X_i^+`, and
`p⁺` is the limit `x ↦ m⁺(0, x)`.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem exists_attractor_incl :
    ∃ e : ∀ i, (d.attr i).toFunctor ⟶ (ComplementaryLemmas.attractor d).toFunctor,
      (∀ i, e i ≫ d.attractorMap = (d.attr i).ι) ∧
      (∀ i, e i ≫ d.attractorProj ≫ a.fixedLocus.ι =
        a.limitMap (d.isAttracting i) ≫ (a.fixedLocus ⊓ d.attr i).ι) ∧
      ∀ H : Cᵒᵖ ⥤ Type v, Presieve.IsSheaf P.vTopology H → ∀ φ : ∀ i, (d.attr i).toFunctor ⟶ H,
        ∃! ψ : (ComplementaryLemmas.attractor d).toFunctor ⟶ H, ∀ i, e i ≫ ψ = φ i := by
  refine ⟨sigmaIncl P _, fun _ => rfl, fun _ => rfl, fun _ hH φ => existsUnique_sigma_hom _
    (fun i j hij T x y h => bot_mem_vTopology d hij ((a.limitMap (d.isAttracting i)).app T x).2 ?_)
    hH φ⟩
  have h' : ((a.limitMap (d.isAttracting i)).app T x).1 =
      ((a.limitMap (d.isAttracting j)).app T y).1 :=
    congrArg (fun z : a.fixedLocus.toFunctor.obj T => z.1) h
  exact h' ▸ ((a.limitMap (d.isAttracting j)).app T y).2

/-- `X⁻` is the disjoint union of the `X_i^-` in v-sheaves, `q⁻` is the inclusion on `X_i^-`, and
`p⁻` is the limit `x ↦ m⁻(0, x)`.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem exists_repeller_incl :
    ∃ e : ∀ i, (d.rep i).toFunctor ⟶ (ComplementaryLemmas.repeller d).toFunctor,
      (∀ i, e i ≫ d.repellerMap = (d.rep i).ι) ∧
      (∀ i, e i ≫ d.repellerProj ≫ a.fixedLocus.ι =
        a.inv.limitMap (d.isRepelling i) ≫ (a.inv.fixedLocus ⊓ d.rep i).ι) ∧
      ∀ H : Cᵒᵖ ⥤ Type v, Presieve.IsSheaf P.vTopology H → ∀ φ : ∀ i, (d.rep i).toFunctor ⟶ H,
        ∃! ψ : (ComplementaryLemmas.repeller d).toFunctor ⟶ H, ∀ i, e i ≫ ψ = φ i := by
  have hr {i : Fin d.n} {T : Cᵒᵖ} {x : X.obj T} (hx : x ∈ (a.inv.fixedLocus ⊓ d.rep i).obj T) :
      x ∈ (a.fixedLocus ⊓ d.attr i).obj T :=
    (d.fixedLocus_inf_attr i).ge T ⟨(ComplementaryLemmas.fixedLocus_inv a).le T hx.1, hx.2⟩
  refine ⟨sigmaIncl P _, fun _ => rfl, fun _ => rfl, fun _ hH φ => existsUnique_sigma_hom _
    (fun i j hij T x y h => bot_mem_vTopology d hij
      (hr ((a.inv.limitMap (d.isRepelling i)).app T x).2) ?_) hH φ⟩
  have h' : ((a.inv.limitMap (d.isRepelling i)).app T x).1 =
      ((a.inv.limitMap (d.isRepelling j)).app T y).1 :=
    congrArg (fun z : a.fixedLocus.toFunctor.obj T => z.1) h
  exact h' ▸ hr ((a.inv.limitMap (d.isRepelling j)).app T y).2

/-- `p⁺ ∘ i⁺ = id` and `q⁺ ∘ i⁺` is the inclusion `X^0 ⊆ X`.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem fixedToAttractor_comp_attractorProj : d.fixedToAttractor ≫ d.attractorProj = 𝟙 _ ∧
    d.fixedToAttractor ≫ d.attractorMap = a.fixedLocus.ι :=
  ⟨rfl, rfl⟩

/-- `p⁻ ∘ i⁻ = id` and `q⁻ ∘ i⁻` is the inclusion `X^0 ⊆ X`.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem fixedToRepeller_comp_repellerProj : d.fixedToRepeller ≫ d.repellerProj = 𝟙 _ ∧
    d.fixedToRepeller ≫ d.repellerMap = a.fixedLocus.ι :=
  ⟨rfl, rfl⟩

end Pieces

/-- `ActionCategory.mapMonoid` along `q ↦ 2q` sends `3` to `6`. Catalogue:
nt-def-hyperbolic-localization-functor. -/
theorem actionCategoryMap_double :
    ActionCategory.back ((ActionCategory.mapMonoid (fun q : ℚ => 2 * q) (MonoidHom.id ℚˣ)
      (fun m y => by simp only [Units.smul_def, MonoidHom.id_apply]; ring)).obj
        (ActionCategory.objEquiv ℚˣ ℚ 3)) = 6 := by
  change (2 : ℚ) * 3 = 6
  norm_num

/-- The class of `x ∈ ℙ¹` in `X/𝔾_m` over the point. -/
def qcls (x : Option ℚ) : scaling.quotientStack.obj T0 :=
  letI := scaling.act T0
  ActionCategory.objEquiv (qData.ring.obj T0)ˣ (P1.obj T0) x

/-- In `X/𝔾_m`, `1 → 2` is a morphism (scaling by `2`) (catches a discrete quotient).
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem quotientStack_nonempty_hom : Nonempty (qcls (some 1) ⟶ qcls (some 2)) :=
  ⟨⟨Units.mk0 (2 : ℚ) two_ne_zero, by
    change (Units.mk0 (2 : ℚ) two_ne_zero • (some 1 : Option ℚ)) = some 2
    simp [Units.smul_def]⟩⟩

/-- `X/𝔾_m` has no morphism `1 → ∞` (no unit moves `1` to `∞`) (catches a chaotic quotient).
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem quotientStack_isEmpty_hom : IsEmpty (qcls (some 1) ⟶ qcls none) :=
  ⟨fun u => by
    have h : ((@id ℚˣ u.1) • (some 1 : Option ℚ)) = none := u.2
    simp at h⟩

/-- `X → X/𝔾_m` sends `1` to the class of `1`.
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem quotientMap_obj :
    (scaling.quotientMap.app T0).toFunctor.obj (Discrete.mk (some 1 : Option ℚ)) =
      qcls (some 1) := rfl

section Generic

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, v} C} {X S : Cᵒᵖ ⥤ Type v}

/-- `γ^m(V) ⊆ V_n` for `m ≥ -n` (catches the exhaustion indexed the wrong way).
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem mem_exhaustion {L : P.PowerBoundedLocus} {f : X ⟶ S} (V : TranslationDomain P L f)
    {n : ℕ} {m : ℤ}
    (hm : -(n : ℤ) ≤ m) (T : Cᵒᵖ) (y : X.obj T) (hy : y ∈ V.V.obj T) :
    (V.γ ^ m).hom.app T y ∈ (V.exhaustion.obj n).obj.obj T := by
  apply Subfunctor.le_sheafify
  rw [Subfunctor.iSup_obj]
  refine Set.mem_iUnion.2 ⟨m, ?_⟩
  rw [Subfunctor.iSup_obj]
  refine Set.mem_iUnion.2 ⟨hm, ?_⟩
  have e : V.γ ^ (-m) * V.γ ^ m = 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero]
  have h := congrArg (fun φ : Aut X => φ.hom.app T y) e
  change (V.γ ^ (-m)).hom.app T ((V.γ ^ m).hom.app T y) ∈ V.V.obj T
  rw [show (V.γ ^ (-m)).hom.app T ((V.γ ^ m).hom.app T y) = y from h]
  exact hy

/-- The `V_n` exhaust `Y`: `Y = ⋃ₙ V_n` v-locally (catches a translation domain whose translates
need not cover `Y`, e.g. `γ = id` and a small `V`).
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem iSup_exhaustion {L : P.PowerBoundedLocus} {f : X ⟶ S} (V : TranslationDomain P L f) :
    (⨆ n, (V.exhaustion.obj n).obj).sheafify P.vTopology = ⊤ := by
  refine eq_top_iff.2 (V.iSup_translates.ge.trans fun T y hy =>
    P.vTopology.superset_covering (fun T' g hg => ?_) hy)
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le hg)
  refine (Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨m.natAbs, Subfunctor.le_sheafify _ _ _ ?_⟩)
  exact (Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨m, (Subfunctor.iSup_obj _ _).ge
    (Set.mem_iUnion.2 ⟨by omega, hm⟩)⟩)

section AuxiliaryFunctor

variable {L : P.PowerBoundedLocus} {f : X ⟶ S} (V : TranslationDomain P L f)
  {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)]
  {T : P.SheafTheory sm D} (E : ComplementaryLemmas.StableLift.{w}
    (ComplementaryLemmas.pushforwardSupported T (Functor.whiskerRight f typeToCat)))

/-- Partially supported sections are sections: there is a map `F → Rf_*`.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem nonempty_auxiliaryFunctor_hom :
    Nonempty (V.auxiliaryFunctor E ⟶ T.pushforward (Functor.whiskerRight f typeToCat)) :=
  ComplementaryLemmas.nonempty_colimit_hom_pushforward E V.exhaustion

/-- If `γ^m(V) = Y` for some `m ≥ 0`, then `F = Rf_*`.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem nonempty_auxiliaryFunctor_iso (m : ℕ) (h : V.V.preimage (V.γ ^ (-(m : ℤ))).hom = ⊤) :
    Nonempty (V.auxiliaryFunctor E ≅ T.pushforward (Functor.whiskerRight f typeToCat)) :=
  ComplementaryLemmas.nonempty_colimit_iso_pushforward E V.exhaustion fun n => eq_top_iff.2 <| by
    refine h.ge.trans (le_trans ?_ (Subfunctor.le_sheafify _ _))
    exact le_iSup₂ (f := fun (m : ℤ) (_ : -(n : ℤ) ≤ m) => V.V.preimage (V.γ ^ (-m)).hom)
      (m : ℤ) (by omega)

open scoped Simplicial in
/-- A map from a compact object of `D(S)` to `F(A)` comes from `Rf_*(j_{n!}(A|_{V_n}))` for some
`n`: its support is bounded on one side.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem exists_factor_auxiliaryFunctor {k : E.target _⦋0⦌}
    (hk : SSet.IsCardinalCompact.{0} Cardinal.aleph0 k) (A)
    (φ : E.targetEquiv.functor.obj (SSet.hoObj k) ⟶ (V.auxiliaryFunctor E).obj A) :
    ∃ (n : ℕ) (g : E.targetEquiv.functor.obj (SSet.hoObj k) ⟶
        (T.pushforward (Functor.whiskerRight f typeToCat)).obj
          (((T.supported X).obj (V.exhaustion.obj n)).obj A))
      (t : (T.supported X).obj (V.exhaustion.obj n) ⋙
        T.pushforward (Functor.whiskerRight f typeToCat) ⟶ V.auxiliaryFunctor E),
      g ≫ t.app A = φ :=
  E.exists_factor V.exhaustion hk A φ

end AuxiliaryFunctor

end Generic

/-- On the point site a v-covering sieve contains the identity (`∅` does not cover). -/
theorem id_mem_of_mem_vTopology {T : Discrete PUnit.{1}} {S : Sieve T}
    (hS : S ∈ qData.vTopology T) : S (𝟙 T) := by
  change qData.vPrecoverage.Saturate T S at hS
  induction hS with
  | of X R hR =>
    have hne : ∃ (Z : Discrete PUnit.{1}) (g : Z ⟶ X), R g := by
      rcases hR with ⟨-, h⟩ | ⟨Z, g, rfl, -⟩
      · obtain ⟨Z, g, hg, -⟩ := h (PUnit.unit : PUnit.{1})
        exact ⟨Z, g, hg⟩
      · exact ⟨Z, g, Presieve.singleton_self g⟩
    obtain ⟨Z, g, hg⟩ := hne
    exact ⟨Z, ⟨⟨Subsingleton.elim _ _⟩⟩, g, hg, Subsingleton.elim _ _⟩
  | top => trivial
  | pullback X S _ Y f ih => simpa using S.downward_closed ih f
  | transitive X S R _ _ ih ih' => simpa using ih' ih

/-- On the point site every sub-presheaf is open. -/
theorem isOpenSubfunctor_pt {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (G : Subfunctor F) :
    qData.IsOpenSubfunctor G := fun T s =>
  isLocusWithin_pt (fun _ => IsOpen) (fun _ => isOpen_empty) (fun _ => isOpen_univ) ⊤ G T s
    trivial

/-- On the point site a presheaf with exactly one section is quasicompact. -/
theorem isQuasiCompact_pt {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (x₀ : F.obj T0)
    (hF : ∀ T (a b : F.obj T), a = b) : qData.IsQuasiCompact F := by
  intro ι Xs s hs
  obtain ⟨_, _, _, ⟨i, -, -⟩, -⟩ := id_mem_of_mem_vTopology (hs ⟨⟨⟩⟩ x₀)
  refine ⟨{i}, fun T x => GrothendieckTopology.covering_of_eq_top _ ?_⟩
  exact Sieve.id_mem_iff_eq_top.1 ⟨T, 𝟙 T, 𝟙 T,
    ⟨⟨i, Finset.mem_singleton_self i⟩, ⟨⟨Subsingleton.elim _ _⟩⟩, hF _ _ _⟩, Category.id_comp _⟩

/-- `ℤ` on the point site, the annuli `{|ϖ|^{k+1} ≤ |x| ≤ |ϖ|^k}` of `𝔾_m`. -/
abbrev Zpre : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := (Functor.const _).obj ℤ

/-- `ℤ → pt`. -/
abbrev toPtZ : Zpre ⟶ pt1 := (Functor.const _).map (TypeCat.ofHom fun _ => ⟨⟩)

/-- A presheaf on the point site with at most one section is quasicompact. -/
theorem isQuasiCompact_pt_of_subsingleton {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type}
    (hF : ∀ T (a b : F.obj T), a = b) : qData.IsQuasiCompact F := by
  by_cases h : Nonempty (F.obj T0)
  · exact isQuasiCompact_pt h.some hF
  · intro ι Xs s _
    exact ⟨∅, fun ⟨⟨⟩⟩ x => (h ⟨x⟩).elim⟩

theorem pullback_sec_ext {C : Type u} [Category.{v} C] {G H F : Cᵒᵖ ⥤ Type v} {a : G ⟶ F}
    {b : H ⟶ F} {T : Cᵒᵖ} {z z' : (pullback a b).obj T}
    (h₁ : (pullback.fst a b).app T z = (pullback.fst a b).app T z')
    (h₂ : (pullback.snd a b).app T z = (pullback.snd a b).app T z') : z = z' := by
  have e₁ : ∀ w, ((Types.pullbackIsoPullback (a.app T) (b.app T)).hom
      ((pullbackObjIso a b T).hom w)).1.1 = (pullback.fst a b).app T w := fun w => by
    rw [Types.pullbackIsoPullback_hom_fst, ← pullbackObjIso_hom_comp_fst a b T]; rfl
  have e₂ : ∀ w, ((Types.pullbackIsoPullback (a.app T) (b.app T)).hom
      ((pullbackObjIso a b T).hom w)).1.2 = (pullback.snd a b).app T w := fun w => by
    rw [Types.pullbackIsoPullback_hom_snd, ← pullbackObjIso_hom_comp_snd a b T]; rfl
  apply (pullbackObjIso a b T).toEquiv.injective
  apply (Types.pullbackIsoPullback (a.app T) (b.app T)).toEquiv.injective
  exact Subtype.ext (Prod.ext ((e₁ z).trans (h₁.trans (e₁ z').symm))
    ((e₂ z).trans (h₂.trans (e₂ z').symm)))

/-- Every map of presheaves on the point site is quasiseparated (the fibres of its diagonal
over the point have at most one section). -/
theorem isQuasiSeparatedMap_pt {G F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (f : G ⟶ F) :
    qData.IsQuasiSeparatedMap f := fun X s _ => isQuasiCompact_pt_of_subsingleton fun T a b => by
  have hs : (pullback.snd (pullback.diagonal f) s).app T a =
      (pullback.snd (pullback.diagonal f) s).app T b := Subsingleton.elim (α := T.unop ⟶ X) _ _
  refine pullback_sec_ext ?_ hs
  have ha := congrArg (fun φ => φ.app T a) (pullback.condition (f := pullback.diagonal f) (g := s))
  have hb := congrArg (fun φ => φ.app T b) (pullback.condition (f := pullback.diagonal f) (g := s))
  simp only [NatTrans.comp_app_apply] at ha hb
  have key : ∀ z, (pullback.fst f f).app T ((pullback.diagonal f).app T
      ((pullback.fst (pullback.diagonal f) s).app T z)) =
      (pullback.fst (pullback.diagonal f) s).app T z := fun z => by
    rw [← NatTrans.comp_app_apply, pullback.diagonal_fst]; rfl
  rw [← key a, ← key b, ha, hb, hs]

/-- On the point site, `Spa(R, R°) → Spa(R, R⁺)` is the identity (every object is the
point, with `𝒪 = ℚ`). -/
def idLocus : qData.PowerBoundedLocus where
  obj X := X
  ι X := 𝟙 X
  isAffinoid h := h
  isIso_ring X := by rw [op_id, CategoryTheory.Functor.map_id]; infer_instance
  isEmbedding X := by
    haveI : Subsingleton (qData.space.obj X) := inferInstanceAs (Subsingleton PUnit)
    exact .of_subsingleton _
  minimal _ _ _ _ := ⟨⟨⟨Subsingleton.elim _ _⟩⟩, Subsingleton.elim _ _⟩

/-- Over the identity locus, partial properness is quasiseparatedness (the lift is the
given section). -/
theorem isPartiallyProper_idLocus {G F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type} (f : G ⟶ F)
    (hf : qData.IsQuasiSeparatedMap f) : idLocus.IsPartiallyProper f :=
  ⟨hf, fun X _ a b h => ⟨a, ⟨by simp only [idLocus, op_id, CategoryTheory.Functor.map_id]; rfl,
    by simp only [idLocus, op_id, CategoryTheory.Functor.map_id] at h; exact h⟩, fun c hc => by
      have h1 := hc.1
      simp only [idLocus, op_id, CategoryTheory.Functor.map_id] at h1
      exact h1⟩⟩

/-- The translation `+1` of the constant presheaf `ℤ`. -/
abbrev succIso (C : Type u) [Category.{v} C] : Aut ((Functor.const Cᵒᵖ).obj ℤ) :=
  (Functor.const Cᵒᵖ).mapIso (Equiv.addRight (1 : ℤ)).toIso

theorem succIso_zpow_app {C : Type u} [Category.{v} C] (k : ℤ) (T : Cᵒᵖ) (y : ℤ) :
    (succIso C ^ k).hom.app T y = y + k := by
  induction k using Int.induction_on generalizing y with
  | zero => rw [zpow_zero, add_zero]; rfl
  | succ i ih =>
    rw [zpow_add_one, Aut.Aut_mul_def]
    change (succIso C ^ (i : ℤ)).hom.app T (y + 1) = _
    rw [ih]
    exact (by omega : y + 1 + (i : ℤ) = y + ((i : ℤ) + 1))
  | pred i ih =>
    have e : succIso C ^ (-(i : ℤ) - 1) * succIso C = succIso C ^ (-(i : ℤ)) := by
      rw [← zpow_add_one, sub_add_cancel]
    have h := congrArg (fun φ : Aut ((Functor.const Cᵒᵖ).obj ℤ) => φ.hom.app T (y - 1)) e
    change (succIso C ^ (-(i : ℤ) - 1)).hom.app T (y - 1 + 1) =
      (succIso C ^ (-(i : ℤ))).hom.app T (y - 1) at h
    rw [sub_add_cancel, ih] at h
    rw [h]
    exact (by omega : y - 1 + -(i : ℤ) = y + (-(i : ℤ) - 1))

/-- The translates of `{0} ⊆ ℤ` cover `ℤ`. -/
theorem iSup_translates_succIso {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (V : Subfunctor ((Functor.const Cᵒᵖ).obj ℤ)) (hV : ∀ T, (0 : ℤ) ∈ V.obj T) :
    (⨆ m : ℤ, V.preimage (succIso C ^ (-m)).hom).sheafify J = ⊤ :=
  eq_top_iff.2 fun T (y : ℤ) _ => Subfunctor.le_sheafify _ _ _ <|
    (Subfunctor.iSup_obj _ _).ge <| Set.mem_iUnion.2 ⟨y, by
      change (succIso C ^ (-y)).hom.app T y ∈ V.obj T
      rw [succIso_zpow_app, add_neg_cancel]
      exact hV T⟩

/-- The translation `γ = +1` (the action of a pseudo-uniformizer `ϖ` on annuli). -/
def shiftZ : Aut Zpre := succIso _

/-- Fargues–Scholze, Proposition IV.6.9 (ii), discretised: `Y = ℤ` (the annuli of `𝔾_m`) over
the point, `γ = +1` (the pseudo-uniformizer), `V = {0}` the quasicompact open fundamental domain,
`Y = γ^ℤ · V`; `V_n = {m ≥ -n}`. -/
def translationDomainZ : TranslationDomain qData idLocus toPtZ where
  isPartiallyProper := isPartiallyProper_idLocus _ (isQuasiSeparatedMap_pt _)
  γ := shiftZ
  hom_comp := rfl
  V := ⟨fun _ => {(0 : ℤ)}, fun _ _ hx => hx⟩
  isOpen := isOpenSubfunctor_pt _
  isQuasiCompact :=
    isQuasiCompact_pt ⟨(0 : ℤ), rfl⟩ fun _ a b => Subtype.ext (a.2.trans b.2.symm)
  isOpen_translates _ := isOpenSubfunctor_pt _
  iSup_translates := iSup_translates_succIso _ _ fun _ => rfl

/-- The point `Y = S = pt`, `γ = id`, `V = Y` (the degenerate case `V_n = Y`). -/
def translationDomainPt : TranslationDomain qData idLocus (𝟙 pt1) where
  isPartiallyProper := isPartiallyProper_idLocus _ (isQuasiSeparatedMap_pt _)
  γ := 1
  hom_comp := Category.comp_id _
  V := ⊤
  isOpen := isOpenSubfunctor_pt _
  isQuasiCompact := isQuasiCompact_pt ⟨⟨⟩, trivial⟩ fun _ _ _ => Subtype.ext rfl
  isOpen_translates _ := isOpenSubfunctor_pt _
  iSup_translates := eq_top_iff.2 fun _ _ _ => Subfunctor.le_sheafify _ _ _ <|
    (Subfunctor.iSup_obj _ _).ge <| Set.mem_iUnion.2 ⟨0, trivial⟩

/-- `V_n = {m ≥ -n}` for `Y = ℤ`, `γ = +1`, `V = {0}` (catches `V_n` indexed the wrong way).
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem mem_exhaustion_Z (n : ℕ) (y : ℤ) :
    y ∈ (translationDomainZ.exhaustion.obj n).obj.obj T0 ↔ -(n : ℤ) ≤ y := by
  constructor
  · intro hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le (id_mem_of_mem_vTopology hy))
    obtain ⟨hnm, hm⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le hm)
    have h : y + -m = 0 := (succIso_zpow_app (-m) T0 y).symm.trans hm
    omega
  · intro hy
    have h := mem_exhaustion translationDomainZ hy T0 (0 : ℤ) (Set.mem_singleton (0 : ℤ))
    rwa [show (translationDomainZ.γ ^ y).hom.app T0 (0 : ℤ) = y from
      (succIso_zpow_app y T0 0).trans (zero_add y)] at h

/-- Finite sets, the empty set included. -/
structure FinSite where
  α : Type
  finite : Finite α

instance (X : FinSite) : Finite X.α := X.finite

instance : Category FinSite where
  Hom X Y := X.α → Y.α
  id _ := id
  comp f g := g ∘ f

instance (X : FinSite) : TopologicalSpace X.α := ⊥
instance (X : FinSite) : DiscreteTopology X.α := ⟨rfl⟩

/-- The point. -/
abbrev ptF : FinSite := ⟨PUnit, inferInstance⟩

/-- The point `k` of `T`. -/
abbrev ptMk {T : FinSite} (k : T.α) : ptF ⟶ T := fun _ => k

/-- `|T| = T`, discrete. -/
def fsSpace : FinSite ⥤ TopCat.{0} where
  obj X := TopCat.of X.α
  map f := TopCat.ofHom ⟨f, continuous_of_discreteTopology⟩

/-- `𝒪(T) = 𝔽₃^T`. -/
def fsRing : FinSiteᵒᵖ ⥤ CommRingCat.{0} where
  obj T := CommRingCat.of (T.unop.α → ZMod 3)
  map g := CommRingCat.ofHom (RingHom.pi fun k => Pi.evalRingHom (fun _ => ZMod 3) (g.unop k))

instance (X : FinSite) : DiscreteTopology (fsSpace.obj X) := inferInstanceAs (DiscreteTopology X.α)
instance (X : FinSite) : CompactSpace (fsSpace.obj X) := inferInstanceAs (CompactSpace X.α)

/-- The site of finite sets: open immersions the injections, every object affinoid. -/
def fsData : PerfdData.{1, 0, 0} FinSite where
  space := fsSpace
  ring := fsRing
  IsAffinoid _ := True
  openImmersion _ _ f := Function.Injective f
  isOpenEmbedding _ hf := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_of_discreteTopology hf fun _ _ => isOpen_discrete _
  compactSpace _ := inferInstanceAs (CompactSpace _)
  exists_point _ _ x y h := ⟨ptF, ⟨⟩, fun _ => x, fun _ => y, funext fun _ => h, rfl, rfl⟩

instance (X : FinSite) : DiscreteTopology (fsData.space.obj X) :=
  inferInstanceAs (DiscreteTopology X.α)

instance {F : FinSiteᵒᵖ ⥤ Type} {X : FinSite} (f : yoneda.obj X ⟶ F) :
    DiscreteTopology (fsData.UnderlyingSpace f) :=
  ⟨eq_bot_of_singletons_open fun _ => isOpen_coinduced.2 (isOpen_discrete _)⟩

theorem exists_of_mem_vTopology {T : FinSite} {S : Sieve T} (hS : S ∈ fsData.vTopology T)
    (k : T.α) : ∃ (Z : FinSite) (g : Z ⟶ T), S g ∧ k ∈ Set.range g := by
  change fsData.vPrecoverage.Saturate T S at hS
  induction hS with
  | of X R hR =>
    rcases hR with ⟨-, h⟩ | ⟨Z, g, rfl, -, -, hg⟩
    · obtain ⟨Z, g, hg, hk⟩ := h k
      exact ⟨Z, g, ⟨Z, 𝟙 _, g, hg, Category.id_comp _⟩, hk⟩
    · exact ⟨Z, g, ⟨Z, 𝟙 _, g, Presieve.singleton_self g, Category.id_comp _⟩, hg k⟩
  | top => exact ⟨_, 𝟙 _, trivial, k, rfl⟩
  | pullback X S _ Y f ih =>
    obtain ⟨Z, g, hg, k', hk'⟩ := ih (f k)
    refine ⟨ptF, ptMk k, ?_, ⟨⟩, rfl⟩
    have e : ptMk k ≫ f = ptMk k' ≫ g := funext fun _ => hk'.symm
    change S (ptMk k ≫ f)
    rw [e]
    exact S.downward_closed hg _
  | transitive X S R _ _ ih ih' =>
    obtain ⟨Z, g, hg, k', rfl⟩ := ih k
    obtain ⟨Z', g', hg', k'', rfl⟩ := ih' hg k'
    exact ⟨Z', g' ≫ g, hg', k'', rfl⟩

theorem mem_vTopology_of_pt {T : FinSite} (S : Sieve T) (h : ∀ k : T.α, S (ptMk k)) :
    S ∈ fsData.vTopology T := by
  let R : Presieve T := fun Z _ => Subsingleton Z.α ∧ Nonempty Z.α
  have hR : fsData.vPrecoverage.Saturate T (Sieve.generate R) :=
    .of T R (Or.inl ⟨fun Z g hg a b _ => @Subsingleton.elim _ hg.1 a b,
      fun k => ⟨ptF, ptMk k, ⟨(inferInstance : Subsingleton PUnit), ⟨⟨⟩⟩⟩, ⟨⟩, rfl⟩⟩)
  refine fsData.vTopology.superset_covering ?_ hR
  rintro Z _ ⟨W, a, g, ⟨hg, ⟨w⟩⟩, rfl⟩
  have e : g = (fun _ => ⟨⟩ : W ⟶ ptF) ≫ ptMk (g w) := funext fun w' => congrArg g
    (@Subsingleton.elim _ hg w' w)
  rw [e]
  exact S.downward_closed (S.downward_closed (h _) _) _

instance (X Y : FinSite) : Finite (X ⟶ Y) := inferInstanceAs (Finite (X.α → Y.α))
instance (X Y : FinSite) : Finite ((yoneda.obj Y).obj (op X)) :=
  inferInstanceAs (Finite (X.α → Y.α))

instance {α : Type*} [TopologicalSpace α] [DiscreteTopology α] (r : α → α → Prop) :
    DiscreteTopology (Quot r) :=
  ⟨eq_bot_of_singletons_open fun _ => isOpen_coinduced.2 (isOpen_discrete _)⟩

theorem eq_of_eqvGen {α : Type*} {r : α → α → Prop} (h : ∀ a b, r a b → a = b) {a b : α}
    (hab : Relation.EqvGen r a b) : a = b := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem finite_pullback_obj {G H F : FinSiteᵒᵖ ⥤ Type} (a : G ⟶ F) (b : H ⟶ F) (T : FinSiteᵒᵖ)
    [Finite (G.obj T)] [Finite (H.obj T)] : Finite ((pullback a b).obj T) :=
  Finite.of_injective (fun z => ((pullback.fst a b).app T z, (pullback.snd a b).app T z))
    fun _ _ h => pullback_sec_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem exists_eq_of_jointlyCovers {F : FinSiteᵒᵖ ⥤ Type} {ι : Type*} {X : ι → FinSite}
    {s : ∀ i, F.obj (op (X i))} (hs : fsData.JointlyCovers F X s) (e : F.obj (op ptF)) :
    ∃ (i : ι) (h : ptF ⟶ X i), F.map h.op (s i) = e := by
  obtain ⟨Z, _, ⟨Z', h, g', ⟨i, h'', hh⟩, rfl⟩, k, -⟩ := exists_of_mem_vTopology (hs ptF e) ⟨⟩
  refine ⟨i, ptMk k ≫ h ≫ h'', ?_⟩
  have e1 : (ptMk k ≫ h) ≫ g' = 𝟙 ptF := funext fun _ => rfl
  rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hh,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e1,
    op_id, Functor.map_id_apply]

theorem isQuasiCompact_of_finite {F : FinSiteᵒᵖ ⥤ Type} [Finite (F.obj (op ptF))] :
    fsData.IsQuasiCompact F := by
  intro ι X s hs
  choose i h hh using exists_eq_of_jointlyCovers hs
  have := Fintype.ofFinite (F.obj (op ptF))
  classical
  refine ⟨Finset.univ.image i, fun T x => mem_vTopology_of_pt _ fun k => ?_⟩
  exact ⟨ptF, 𝟙 _, ptMk k, ⟨⟨i (F.map (ptMk k).op x), Finset.mem_image_of_mem _
    (Finset.mem_univ _)⟩, h _, hh _⟩, Category.id_comp _⟩

theorem finite_of_isQuasiCompact {F : FinSiteᵒᵖ ⥤ Type} (hF : fsData.IsQuasiCompact F) :
    Finite (F.obj (op ptF)) := by
  obtain ⟨t, ht⟩ := hF (ULift.{1} (F.obj (op ptF))) (fun _ => ptF) (fun e => e.down)
    fun T x => mem_vTopology_of_pt _ fun k => ⟨ptF, 𝟙 _, ptMk k,
      ⟨⟨F.map (ptMk k).op x⟩, 𝟙 _, by rw [op_id, Functor.map_id_apply]⟩,
      Category.id_comp _⟩
  refine Finite.of_surjective (fun j : t => j.1.down) fun e => ?_
  obtain ⟨j, h, hh⟩ := exists_eq_of_jointlyCovers ht e
  refine ⟨j, ?_⟩
  have e1 : h = 𝟙 ptF := funext fun _ => rfl
  rw [← hh, e1, op_id, Functor.map_id_apply]

theorem isSheaf_yoneda (Y : FinSite) : Presheaf.IsSheaf fsData.vTopology (yoneda.obj Y) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T S hS x hx
  choose Z g hg k' hk' using exists_of_mem_vTopology hS
  have key : ∀ {W₁ W₂ : FinSite} (f₁ : W₁ ⟶ T) (f₂ : W₂ ⟶ T) (h₁ : S f₁) (h₂ : S f₂)
      (a : W₁.α) (b : W₂.α), f₁ a = f₂ b → x f₁ h₁ a = x f₂ h₂ b := fun f₁ f₂ h₁ h₂ a b e =>
    congr_fun (hx (ptMk a) (ptMk b) h₁ h₂ (funext fun _ => e)) ⟨⟩
  refine ⟨fun k => x (g k) (hg k) (k' k), fun W f hf => funext fun w =>
    key _ _ _ _ _ _ (hk' (f w)), fun t' ht' => funext fun k => ?_⟩
  have := congr_fun (ht' (g k) (hg k)) (k' k)
  change t' (g k (k' k)) = _ at this
  rw [hk' k] at this
  exact this

theorem isSheaf_pullback {G H F : FinSiteᵒᵖ ⥤ Type} (a : G ⟶ F) (b : H ⟶ F)
    (hG : Presheaf.IsSheaf fsData.vTopology G) (hH : Presheaf.IsSheaf fsData.vTopology H)
    (hF : Presheaf.IsSheaf fsData.vTopology F) : Presheaf.IsSheaf fsData.vTopology (pullback a b) :=
  ObjectProperty.prop_of_isLimit _ (limit.isLimit (cospan a b))
    (by rintro (_ | _ | _) <;> assumption)

theorem hom_ext_ptF {G : FinSiteᵒᵖ ⥤ Type} (a b : G ⟶ yoneda.obj ptF) : a = b := by
  ext T z
  funext _
  rfl

/-- `Y × T`. -/
abbrev prodF (Y T : FinSite) : FinSite := ⟨Y.α × T.α, inferInstance⟩

/-- `Y × T → Y`. -/
abbrev prodFst (Y T : FinSite) : prodF Y T ⟶ Y := Prod.fst

/-- `Y × T → T`. -/
abbrev prodSnd (Y T : FinSite) : prodF Y T ⟶ T := Prod.snd

theorem lift_app_eq {Y T : FinSite} {S : FinSiteᵒᵖ ⥤ Type} {f : yoneda.obj Y ⟶ S}
    {s : yoneda.obj T ⟶ S} (h : yoneda.map (prodFst Y T) ≫ f = yoneda.map (prodSnd Y T) ≫ s)
    {U : FinSiteᵒᵖ} (z : (pullback f s).obj U) :
    (pullback.lift _ _ h).app U (fun k => ((pullback.fst f s).app U z k,
      (pullback.snd f s).app U z k) : U.unop ⟶ prodF Y T) = z := by
  refine pullback_sec_ext ?_ ?_
  · rw [← NatTrans.comp_app_apply, pullback.lift_fst]; rfl
  · rw [← NatTrans.comp_app_apply, pullback.lift_snd]; rfl

theorem lift_app_inj {Y T : FinSite} {S : FinSiteᵒᵖ ⥤ Type} {f : yoneda.obj Y ⟶ S}
    {s : yoneda.obj T ⟶ S} (h : yoneda.map (prodFst Y T) ≫ f = yoneda.map (prodSnd Y T) ≫ s)
    {U : FinSiteᵒᵖ} {a b : U.unop ⟶ prodF Y T}
    (hab : (pullback.lift _ _ h).app U a = (pullback.lift _ _ h).app U b) : a = b := by
  have h1 := congrArg ((pullback.fst f s).app U) hab
  have h2 := congrArg ((pullback.snd f s).app U) hab
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_fst] at h1
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_snd] at h2
  exact funext fun w => Prod.ext (congr_fun h1 w) (congr_fun h2 w)

theorem isLocallySurjective_lift {Y T : FinSite} {S : FinSiteᵒᵖ ⥤ Type} {f : yoneda.obj Y ⟶ S}
    {s : yoneda.obj T ⟶ S} (h : yoneda.map (prodFst Y T) ≫ f = yoneda.map (prodSnd Y T) ≫ s) :
    Presheaf.IsLocallySurjective fsData.vTopology (pullback.lift _ _ h) :=
  ⟨fun _ => fsData.vTopology.superset_covering (fun _ _ _ => ⟨_, lift_app_eq h _⟩)
    (fsData.vTopology.top_mem _)⟩

theorem isSpatial_of {F : FinSiteᵒᵖ ⥤ Type} (hF : Presheaf.IsSheaf fsData.vTopology F)
    [Finite (F.obj (op ptF))] {Y : FinSite} (y : yoneda.obj Y ⟶ F)
    (hy : Presheaf.IsLocallySurjective fsData.vTopology y) : fsData.IsSpatial F := by
  refine ⟨hF, isQuasiCompact_of_finite, fun G H a b hG hH => ?_, Y, y, hy, ?_⟩
  · have := finite_of_isQuasiCompact hG
    have := finite_of_isQuasiCompact hH
    have := finite_pullback_obj a b (op ptF)
    exact isQuasiCompact_of_finite
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ _ => isOpen_discrete _) ?_
  intro q u hq _
  induction q using Quot.ind with | mk p => ?_
  change Y.α at p
  let G : Subfunctor F := ⟨fun T => {z | ∀ k : T.unop.α, F.map (ptMk k).op z =
    y.app (op ptF) (ptMk p)}, fun {T T'} g z hz k => by
      rw [← Functor.map_comp_apply]; exact hz (g.unop k)⟩
  have := Fintype.ofFinite (F.obj (op ptF))
  refine ⟨{Quot.mk _ p}, ⟨G, fun T z => ⟨{k | F.map (ptMk k).op z = y.app (op ptF) (ptMk p)},
    isOpen_discrete _, fun T' g => ⟨fun h _ ⟨k, hk⟩ => ?_, fun h k => ?_⟩⟩,
    @isQuasiCompact_of_finite _ (inferInstanceAs (Finite (G.obj (op ptF)))), ?_⟩, rfl,
    Set.singleton_subset_iff.2 hq⟩
  · subst hk
    have := h k
    rw [← Functor.map_comp_apply] at this
    exact this
  · have := h ⟨k, rfl⟩
    change F.map (ptMk k).op (F.map g.op z) = _
    rw [← Functor.map_comp_apply]
    exact this
  · refine Set.ext fun q => ⟨fun hq => ?_, fun ⟨x, ⟨T, t, g, hx, hg⟩, hq⟩ => ?_⟩
    · rw [Set.mem_singleton_iff.1 hq]
      refine ⟨p, ⟨ptF, ⟨⟩, ptMk p, rfl, fun k => ?_⟩, rfl⟩
      exact (NatTrans.naturality_apply y (ptMk k).op (ptMk p)).symm
    · subst hq hx
      refine Set.mem_singleton_iff.2 (Quot.sound ⟨ptF, ⟨⟩, ptMk (g t), ptMk p, ?_, rfl, rfl⟩)
      exact (NatTrans.naturality_apply y (ptMk t).op g).trans (hg t)

theorem isProper_toPtF (Y : FinSite) (f : yoneda.obj Y ⟶ yoneda.obj ptF) : fsData.IsProper f := by
  refine ⟨fun X s _ => ?_, ⟨fun X s _ => ?_, fun T a b h => ?_, ?_⟩, ?_⟩
  · have := finite_pullback_obj f s (op ptF)
    exact isQuasiCompact_of_finite
  · have := finite_pullback_obj (pullback.diagonal f) s (op ptF)
    exact isQuasiCompact_of_finite
  · have := congrArg ((pullback.fst f f).app T) h
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.diagonal_fst] at this
    exact this
  · let hc : yoneda.map (prodFst Y Y) ≫ f = yoneda.map (prodSnd Y Y) ≫ f := hom_ext_ptF _ _
    refine ⟨Y, 𝟙 _, prodF Y Y, pullback.lift _ _ hc, ⟨fun _ => fsData.vTopology.superset_covering
      (fun _ _ _ => ⟨_, rfl⟩) (fsData.vTopology.top_mem _)⟩, isLocallySurjective_lift hc,
      Quot.lift (fun p => Quot.mk _ (p, p)) fun p q ⟨T, t, a, b, hab, ha, hb⟩ => ?_,
      fun W w a b h => ?_, ?_⟩
    · obtain rfl : a = b := hab
      rw [← ha, ← hb]
    · refine Quot.sound ⟨W, w, fun w' => (a w', a w'), b, ?_, rfl, rfl⟩
      refine Eq.trans ?_ h
      refine pullback_sec_ext ?_ ?_
      · rw [← NatTrans.comp_app_apply, pullback.lift_fst, ← NatTrans.comp_app_apply,
          Category.id_comp,
          pullback.diagonal_fst]; rfl
      · rw [← NatTrans.comp_app_apply, pullback.lift_snd, ← NatTrans.comp_app_apply,
          Category.id_comp,
          pullback.diagonal_snd]; rfl
    · refine .of_continuous_injective_isClosedMap continuous_of_discreteTopology ?_
        fun _ _ => isClosed_discrete _
      intro q q' hq
      induction q using Quot.ind with | mk p => ?_
      induction q' using Quot.ind with | mk p' => ?_
      have := eq_of_eqvGen (fun _ _ ⟨T, t, a, b, hab, ha, hb⟩ => by
        rw [← ha, ← hb, lift_app_inj hc hab]) (Quot.eqvGen_exact hq)
      exact congrArg _ (congrArg Prod.fst this)
  · intro F' g _ X x hx
    let hc : yoneda.map (prodFst Y X) ≫ f = (yoneda.map (prodSnd Y X) ≫ x) ≫ g := hom_ext_ptF _ _
    refine ⟨prodF Y X, pullback.lift _ _ hc, ⟨fun {U} z => fsData.vTopology.superset_covering
      ?_ (hx.imageSieve_mem ((pullback.snd f g).app _ z))⟩,
      Quot.lift (fun p => Quot.mk _ p.2) fun p q ⟨T, t, a, b, hab, ha, hb⟩ => ?_,
      fun W w a b h => ?_, fun _ _ => isClosed_discrete _⟩
    · rintro Z h ⟨w, hw⟩
      refine ⟨fun k => ((pullback.fst f g).app _ z (h k), w k), pullback_sec_ext ?_ ?_⟩
      · rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.naturality_apply]; rfl
      · rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.naturality_apply, ← hw]; rfl
    · subst ha hb
      refine Quot.sound ⟨T, t, a ≫ prodSnd Y X, b ≫ prodSnd Y X, ?_, rfl, rfl⟩
      have := congrArg ((pullback.snd f g).app _) hab
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_snd] at this
      exact this
    · refine Quot.sound ⟨W, w, a ≫ prodSnd Y X, b, ?_, rfl, rfl⟩
      rw [pullback.lift_snd] at h
      exact h

theorem isSpatial_pullback_toPtF {Y : FinSite} (f : yoneda.obj Y ⟶ yoneda.obj ptF) (T : FinSite)
    (s : yoneda.obj T ⟶ yoneda.obj ptF) : fsData.IsSpatial (pullback f s) :=
  have := finite_pullback_obj f s (op ptF)
  isSpatial_of (isSheaf_pullback f s (isSheaf_yoneda Y) (isSheaf_yoneda T) (isSheaf_yoneda ptF))
    _ (isLocallySurjective_lift (hom_ext_ptF (yoneda.map (prodFst Y T) ≫ f) _))

/-- `ℙ¹(𝔽₃) = Option (ZMod 3)` (`none = ∞`) as a finite set. -/
abbrev P1F : FinSite := ⟨Option (ZMod 3), inferInstance⟩

/-- `ℙ¹ → pt` on the finite-set site. -/
abbrev toPtF : yoneda.obj P1F ⟶ yoneda.obj ptF := yoneda.map (fun _ => ⟨⟩ : P1F ⟶ ptF)

/-- `𝔾_m` scaling `ℙ¹(𝔽₃)` pointwise over the finite-set site. -/
def scalingF : GmAction fsData toPtF where
  act T := inferInstanceAs (MulAction (T.unop.α → ZMod 3)ˣ (T.unop.α → Option (ZMod 3)))
  map_smul _ _ _ := rfl
  app_smul _ _ _ := rfl

/-- `X_0^+ = 𝔸¹`, `X_1^+ = {∞}`. -/
def attrSetF (i : Fin 2) : Set (Option (ZMod 3)) := {x | Option.isSome x ↔ i = 0}

/-- `X_0^- = {0}`, `X_1^- = ℙ¹ ∖ {0}`. -/
def repSetF (i : Fin 2) : Set (Option (ZMod 3)) := {x | x = some 0 ↔ i = 0}

/-- `m⁺(r, x) = r x`. -/
def attrFunF (r : ZMod 3) (x : Option (ZMod 3)) : Option (ZMod 3) := x.map (r * ·)

/-- `m⁻(r, x) = r⁻¹ x = r x` on `𝔽₃^×`, `m⁻(0, x) = lim_{t → ∞} t • x`. -/
def repFunF (r : ZMod 3) (x : Option (ZMod 3)) : Option (ZMod 3) :=
  if r = 0 then (if x = some 0 then some 0 else none) else x.map (r * ·)

def ptSub (A : Set (Option (ZMod 3))) : Subfunctor (yoneda.obj P1F) :=
  ⟨fun _ => {x | ∀ k, x k ∈ A}, fun g _ hx k => hx (g.unop k)⟩

theorem two_smul_eq_iff : ∀ v : Option (ZMod 3), (2 : ZMod 3) • v = v ↔ v = none ∨ v = some 0 := by
  decide

theorem smul_fixed : ∀ (c : ZMod 3) (v : Option (ZMod 3)), v = none ∨ v = some 0 → c • v = v := by
  decide

theorem attrFunF_units : ∀ (t : ZMod 3) (x : Option (ZMod 3)), attrFunF t x = t • x := by
  decide

theorem attrFunF_mul : ∀ (t r : ZMod 3) (x : Option (ZMod 3)),
    attrFunF (t * r) x = t • attrFunF r x := by decide

theorem repFunF_units : ∀ (t s : ZMod 3) (x : Option (ZMod 3)), t * s = 1 →
    repFunF t x = s • x := by
  decide

theorem repFunF_mul : ∀ (t s r : ZMod 3) (x : Option (ZMod 3)), t * s = 1 →
    repFunF (t * r) x = s • repFunF r x := by decide

theorem attrFunF_mem : ∀ (i : Fin 2) (r : ZMod 3) (x : Option (ZMod 3)), x ∈ attrSetF i →
    attrFunF r x ∈ attrSetF i := by simp only [attrSetF, repSetF, Set.mem_ofPred_eq]; decide

theorem repFunF_mem : ∀ (i : Fin 2) (r : ZMod 3) (x : Option (ZMod 3)), x ∈ repSetF i →
    repFunF r x ∈ repSetF i := by simp only [attrSetF, repSetF, Set.mem_ofPred_eq]; decide

theorem attrFunF_fixed : ∀ (r : ZMod 3) (x : Option (ZMod 3)), x = none ∨ x = some 0 →
    attrFunF r x = x := by decide

theorem repFunF_fixed : ∀ (r : ZMod 3) (x : Option (ZMod 3)), x = none ∨ x = some 0 →
    repFunF r x = x := by decide

theorem attrSetF_iff_repSetF : ∀ (i : Fin 2) (x : Option (ZMod 3)), x = none ∨ x = some 0 →
    (x ∈ attrSetF i ↔ x ∈ repSetF i) := by simp only [attrSetF, repSetF, Set.mem_ofPred_eq]; decide

theorem attrSetF_disjoint : ∀ (i j : Fin 2) (x : Option (ZMod 3)), i ≠ j → x ∈ attrSetF i →
    x ∈ attrSetF j → False := by simp only [attrSetF, repSetF, Set.mem_ofPred_eq]; decide

theorem attrSetF_cover : ∀ x : Option (ZMod 3), ∃ i, x ∈ attrSetF i := by
  simp only [attrSetF, repSetF, Set.mem_ofPred_eq]; decide

theorem repSetF_cover : ∀ x : Option (ZMod 3), ∃ i, x ∈ repSetF i := by
  simp only [attrSetF, repSetF, Set.mem_ofPred_eq]; decide

/-- The unit `2` of `𝒪(T) = 𝔽₃^T`. -/
def twoUnit (α : Type) : (α → ZMod 3)ˣ :=
  ⟨fun _ => 2, fun _ => 2, funext fun _ => show (2 : ZMod 3) * 2 = 1 by decide,
    funext fun _ => show (2 : ZMod 3) * 2 = 1 by decide⟩

theorem mem_fixedLocus_scalingF (T : FinSiteᵒᵖ) (x : T.unop.α → Option (ZMod 3)) :
    x ∈ scalingF.fixedLocus.obj T ↔ ∀ k, x k = none ∨ x k = some 0 := by
  refine ⟨fun hx k => (two_smul_eq_iff (x k)).1 (congr_fun (hx (𝟙 T) (twoUnit _)) k),
    fun hx T' g t => funext fun k => smul_fixed _ _ (hx (g.unop k))⟩

theorem isLocusWithin_inf_ptSub (Q : ∀ T : FinSite, Set (fsData.space.obj T) → Prop)
    (hQ : ∀ T U, Q T U) (H : Subfunctor (yoneda.obj P1F)) (A : Set (Option (ZMod 3))) :
    fsData.IsLocusWithin Q H (H ⊓ ptSub A) := fun T s hs =>
  ⟨{k | s k ∈ A}, hQ _ _, fun T' g => ⟨fun h _ ⟨k, hk⟩ => hk ▸ h.2 k,
    fun h => ⟨H.map g.op hs, fun k => h ⟨k, rfl⟩⟩⟩⟩

/-- The extension `m⁺` on `X_i^+`, pointwise. -/
def attrExtF (i : Fin 2) (T : FinSiteᵒᵖ) (r : fsData.ring.obj T) (x : (ptSub (attrSetF i)).obj T) :
    (ptSub (attrSetF i)).obj T :=
  ⟨fun k => attrFunF ((r : T.unop.α → ZMod 3) k) (x.1 k), fun k => attrFunF_mem i _ _ (x.2 k)⟩

/-- The extension `m⁻` on `X_i^-`, pointwise. -/
def repExtF (i : Fin 2) (T : FinSiteᵒᵖ) (r : fsData.ring.obj T) (x : (ptSub (repSetF i)).obj T) :
    (ptSub (repSetF i)).obj T :=
  ⟨fun k => repFunF ((r : T.unop.α → ZMod 3) k) (x.1 k), fun k => repFunF_mem i _ _ (x.2 k)⟩

theorem isAttracting_attrExtF (i : Fin 2) :
    scalingF.IsAttractingExtension (ptSub (attrSetF i)) (attrExtF i) :=
  ⟨fun _ t x => funext fun k => attrFunF_units _ _,
    fun _ t r x => funext fun k => attrFunF_mul _ _ _, fun _ _ _ _ _ => rfl,
    fun T r x hx => funext fun k => attrFunF_fixed _ _ ((mem_fixedLocus_scalingF T x.1).1 hx k)⟩

theorem isRepelling_repExtF (i : Fin 2) :
    scalingF.inv.IsAttractingExtension (ptSub (repSetF i)) (repExtF i) :=
  ⟨fun _ t x => funext fun k => repFunF_units _ _ _ (congr_fun t.mul_inv k),
    fun _ t r x => funext fun k => repFunF_mul _ _ _ _ (congr_fun t.mul_inv k),
    fun _ _ _ _ _ => rfl,
    fun T r x hx => funext fun k => repFunF_fixed _ _
      ((mem_fixedLocus_scalingF T x.1).1 ((mem_inv_fixedLocus_iff scalingF x.1).1 hx) k)⟩

/-- `ℙ¹(𝔽₃) = 𝔸¹ ⊔ {∞}` (attractors of `0`, `∞`) `= {0} ⊔ (ℙ¹ ∖ {0})` (repellers), over the
finite-set site, where `ℙ¹ → pt` is proper with spatial base changes. -/
def decP1 : AttractorRepellerDecomposition scalingF where
  n := 2
  attr i := ptSub (attrSetF i)
  rep i := ptSub (repSetF i)
  attrExt := attrExtF
  repExt := repExtF
  isAttracting := isAttracting_attrExtF
  isRepelling := isRepelling_repExtF
  isLocallyClosed_attr i := by
    simpa using isLocusWithin_inf_ptSub
      (fun _ U => IsLocallyClosed U ∧ StableUnderGeneralization U) (fun _ _ =>
        ⟨(isOpen_discrete _).isLocallyClosed, (isOpen_discrete _).stableUnderGeneralization⟩) ⊤
      (attrSetF i)
  isLocallyClosed_rep i := by
    simpa using isLocusWithin_inf_ptSub
      (fun _ U => IsLocallyClosed U ∧ StableUnderGeneralization U) (fun _ _ =>
        ⟨(isOpen_discrete _).isLocallyClosed, (isOpen_discrete _).stableUnderGeneralization⟩) ⊤
      (repSetF i)
  fixedLocus_inf_attr i := by
    refine Subfunctor.ext (funext fun T => Set.ext fun x => ?_)
    change x ∈ scalingF.fixedLocus.obj T ∧ (∀ k, x k ∈ attrSetF i) ↔
      x ∈ scalingF.fixedLocus.obj T ∧ ∀ k, x k ∈ repSetF i
    rw [mem_fixedLocus_scalingF]
    exact ⟨fun h => ⟨h.1, fun k => (attrSetF_iff_repSetF i _ (h.1 k)).1 (h.2 k)⟩,
      fun h => ⟨h.1, fun k => (attrSetF_iff_repSetF i _ (h.1 k)).2 (h.2 k)⟩⟩
  isClopen i := isLocusWithin_inf_ptSub _ (fun _ _ => isClopen_discrete _) _ _
  disjoint i j hij _ _ hx := mem_vTopology_of_pt _ fun k =>
    (attrSetF_disjoint i j _ hij (hx.1.2 k) (hx.2.2 k)).elim
  fixedLocus_le T x hx := mem_vTopology_of_pt _ fun k => by
    obtain ⟨i, hi⟩ := attrSetF_cover (x k)
    exact (Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2
      ⟨i, scalingF.fixedLocus.map (ptMk k).op hx, fun _ => hi⟩)
  coversPoints_attr T s k :=
    (attrSetF_cover (s k)).imp fun _ hi => ⟨ptF, ptMk k, fun _ => hi, ⟨⟩, rfl⟩
  coversPoints_rep T s k :=
    (repSetF_cover (s k)).imp fun _ hi => ⟨ptF, ptMk k, fun _ => hi, ⟨⟩, rfl⟩
  isProper := isProper_toPtF _ _
  isSpatial_pullback T _ := isSpatial_pullback_toPtF _ T

/-- `ℙ¹` decomposes into two pieces, one for each of the fixed points `0`, `∞`, on a site that
contains the empty space (catches pieces required to be disjoint over the empty space, where each of
them has exactly one section: then there is at most one piece).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem exists_decomposition_scalingF_two :
    ∃ d : AttractorRepellerDecomposition scalingF, d.n = 2 :=
  ⟨decP1, rfl⟩

/-- Different fixed pieces have no common section over a space with a point (catches `disjoint`
dropped). Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem isEmpty_space_of_mem_of_mem {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C}
    {X S : Cᵒᵖ ⥤ Type v} {f : X ⟶ S} {a : GmAction P f} (d : AttractorRepellerDecomposition a)
    {i j : Fin d.n} (hij : i ≠ j) {T : Cᵒᵖ} {x : X.obj T}
    (hi : x ∈ (a.fixedLocus ⊓ d.attr i).obj T) (hj : x ∈ (a.fixedLocus ⊓ d.attr j).obj T) :
    IsEmpty (P.space.obj T.unop) :=
  ⟨fun t => by
    obtain ⟨_, _, _, h, -⟩ := P.vTopology_jointlySurjective (d.disjoint i j hij T ⟨hi, hj⟩) t
    exact h⟩

/-- `ℙ¹ → pt` is not proper on the point site: its diagonal has no presentation by the point, as
`ℙ¹` has more than one section (catches the properness field dropped).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem not_isProper_toPt1 : ¬ qData.IsProper toPt1 := by
  rintro ⟨-, ⟨-, -, Y, y, -, -, hy, -⟩, -⟩
  obtain ⟨a, ha⟩ := id_mem_of_mem_vTopology (hy.imageSieve_mem (U := ⟨⟨⟩⟩) (some 0 : Option ℚ))
  obtain ⟨b, hb⟩ := id_mem_of_mem_vTopology (hy.imageSieve_mem (U := ⟨⟨⟩⟩) (some 1 : Option ℚ))
  rw [Subsingleton.elim (α := (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ Y) a b, hb] at ha
  simp at ha

/-- Scaling on `ℙ¹(ℚ)` over the point site has no attractor–repeller decomposition: the standing
hypothesis that `f` is proper excludes, in particular, `X_0^+ = X_0^- = ℙ¹` with `m⁺(r, x) = r x`
(where Lemma IV.6.3 fails). Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem isEmpty_attractorRepellerDecomposition_scaling :
    IsEmpty (AttractorRepellerDecomposition scaling) :=
  ⟨fun d => not_isProper_toPt1 d.isProper⟩

/-- `some q ∈ X_0^+`. -/
theorem mem_attrSetF_zero (q : ZMod 3) : some q ∈ attrSetF 0 := by simp [attrSetF]

theorem none_mem_attrSetF_one : none ∈ attrSetF 1 := by
  simp only [attrSetF, Set.mem_ofPred_eq]; decide

theorem some_one_mem_repSetF_one : some 1 ∈ repSetF 1 := by
  simp only [repSetF, Set.mem_ofPred_eq]; decide

theorem none_mem_repSetF_one : none ∈ repSetF 1 := by
  simp only [repSetF, Set.mem_ofPred_eq]; decide

/-- The point of `X⁺` given by a point of `X_i^+`. -/
abbrev attrPt (i : Fin 2) (x : Option (ZMod 3)) (hx : x ∈ attrSetF i) :
    (ComplementaryLemmas.attractor decP1).toFunctor.obj (op ptF) :=
  (sigmaIncl fsData _ i).app _ ⟨fun _ => x, fun _ => hx⟩

/-- The point of `X⁻` given by a point of `X_i^-`. -/
abbrev repPt (i : Fin 2) (x : Option (ZMod 3)) (hx : x ∈ repSetF i) :
    (ComplementaryLemmas.repeller decP1).toFunctor.obj (op ptF) :=
  (sigmaIncl fsData _ i).app _ ⟨fun _ => x, fun _ => hx⟩

/-- A fixed point of `ℙ¹`. -/
abbrev fixPt (x : Option (ZMod 3)) (hx : x = none ∨ x = some 0) :
    scalingF.fixedLocus.toFunctor.obj (op ptF) :=
  ⟨fun _ => x, (mem_fixedLocus_scalingF _ _).2 fun _ => hx⟩

/-- `p⁺(1) = 0`: `1 ∈ 𝔸¹` flows to `0` as `t → 0` (catches `p⁺` evaluating the extension at
`r = 1`, i.e. the identity). Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem attractorProj_decP1 : decP1.attractorProj.app (op ptF)
    (attrPt 0 (some 1) (mem_attrSetF_zero 1)) = fixPt (some 0) (Or.inr rfl) :=
  Subtype.ext (funext fun _ => (by decide : attrFunF 0 (some 1) = some 0))

/-- `p⁻(1) = ∞`: `1 ∈ ℙ¹ ∖ {0}` flows to `∞` as `t → ∞` (catches `p⁻` built from the attracting
action). Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem repellerProj_decP1 : decP1.repellerProj.app (op ptF)
    (repPt 1 (some 1) some_one_mem_repSetF_one) = fixPt none (Or.inl rfl) :=
  Subtype.ext (funext fun _ => (by decide : repFunF 0 (some 1) = none))

open ComplementaryLemmas.PointSheaves (IsPoint Sh theory kernels classes Vec family value pointEquiv
  nonempty_value_push nonempty_push_iso_star stabilizerPreserving_whiskerRight)
open ComplementaryLemmas.FunctorSheaves (pushAdj)

/-- The point is a point of the site of finite sets. -/
theorem isPoint_ptF : IsPoint fsData ptF :=
  ⟨isQuasiCompact_of_finite, fun _ => finite_of_isQuasiCompact⟩

/-- Every map of the site of finite sets is smooth. -/
abbrev smoothF : CohomologicalSmoothness FinSite :=
  ⟨fun _ => True, fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩

/-- `Rf_!` on vector spaces over the points of a stack, the direct sums over the fibres. -/
abbrev linK : CompactifiableKernels (theory fsData smoothF isPoint_ptF) :=
  kernels fsData smoothF isPoint_ptF

/-- `L⁺(A)_y` is the direct sum of the `A_x` over the `x ∈ X⁺` with `p⁺(x) = y` (catches `L⁺` built
from the repellers). Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem nonempty_value_hyperbolicLocalizationPlus (A : Sh ptF (yoneda.obj P1F ⋙ typeToCat))
    (y : scalingF.fixedLocus.toFunctor.obj (op ptF)) : Nonempty
      (value ((decP1.hyperbolicLocalizationPlus linK
        (stabilizerPreserving_whiskerRight ptF _)).obj A) y ≅
          ∐ fun x : {x // decP1.attractorProj.app _ x = y} =>
            value A (decP1.attractorMap.app _ x.1)) :=
  nonempty_value_push decP1.attractorProj _ y

instance : (linK.lowerShriek (Functor.whiskerRight decP1.repellerMap typeToCat)
    (stabilizerPreserving_whiskerRight ptF _)).IsLeftAdjoint :=
  ⟨_, ⟨pushAdj Vec _⟩⟩

/-- `L⁻(A)_y` is the product (here a direct sum) of the `A_x` over the `x ∈ X⁻` with `p⁻(x) = y`
(catches `L⁻` built from the attractors). Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem nonempty_value_hyperbolicLocalizationMinus (A : Sh ptF (yoneda.obj P1F ⋙ typeToCat))
    (y : scalingF.fixedLocus.toFunctor.obj (op ptF)) : Nonempty
      (value ((decP1.hyperbolicLocalizationMinus linK
        (stabilizerPreserving_whiskerRight ptF _)).obj A) y ≅
          ∐ fun x : {x // decP1.repellerProj.app _ x = y} =>
            value A (decP1.repellerMap.app _ x.1)) := by
  have e₁ := (Adjunction.ofIsLeftAdjoint (linK.lowerShriek _ (stabilizerPreserving_whiskerRight ptF
    decP1.repellerMap))).rightAdjointUniq (pushAdj Vec _)
  have fin : Finite (((classes ptF).obj
      ((ComplementaryLemmas.repeller decP1).toFunctor ⋙ typeToCat)).obj ⟨⟨⟩⟩) :=
    have : Finite ((FunctorToTypes.prod (yoneda.obj P1F) scalingF.fixedLocus.toFunctor).obj
        (op ptF)) :=
      inferInstanceAs (Finite ((PUnit → Option (ZMod 3)) × {y : PUnit → Option (ZMod 3) // _}))
    have : Finite ((ComplementaryLemmas.repeller decP1).toFunctor.obj (op ptF)) :=
      inferInstanceAs (Finite {x // x ∈ (ComplementaryLemmas.repeller decP1).obj (op ptF)})
    .of_equiv _ (pointEquiv ptF _).symm
  obtain ⟨e₂⟩ := nonempty_push_iso_star ((classes ptF).map
    (Functor.whiskerRight decP1.repellerProj typeToCat)) fun _ => inferInstanceAs (Finite {_x // _})
  obtain ⟨e₃⟩ := nonempty_value_push decP1.repellerProj ((ComplementaryLemmas.FunctorSheaves.pull Vec
    ((classes ptF).map (Functor.whiskerRight decP1.repellerMap typeToCat))).obj A) y
  exact ⟨((Functor.isoWhiskerLeft _ e₂.symm ≪≫ Functor.isoWhiskerRight e₁ _).app A).app _ ≪≫ e₃⟩

/-- The skyscraper at `1 ∈ ℙ¹(𝔽₃)`. -/
def sky1 : Sh ptF (yoneda.obj P1F ⋙ typeToCat) :=
  family fun x : ptF ⟶ P1F => if x ⟨⟩ = some 1 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit

/-- `L⁺(δ₁)` does not vanish at `0 = p⁺(1)`.
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem not_isZero_hyperbolicLocalizationPlus_sky1 :
    ¬ IsZero (value ((decP1.hyperbolicLocalizationPlus linK
      (stabilizerPreserving_whiskerRight ptF _)).obj sky1) (fixPt (some 0) (Or.inr rfl))) := by
  classical
  intro h
  obtain ⟨e⟩ := nonempty_value_hyperbolicLocalizationPlus sky1 (fixPt (some 0) (Or.inr rfl))
  let x : {x // decP1.attractorProj.app _ x = fixPt (some 0) (Or.inr rfl)} :=
    ⟨attrPt 0 (some 1) (mem_attrSetF_zero 1), attractorProj_decP1⟩
  have h₁ := (h.of_iso e.symm).eq_of_src (Sigma.π _ x) 0
  have h₂ : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by
    have h₃ := (Sigma.ι_π_eq_id (fun x : {x // decP1.attractorProj.app _ x =
      fixPt (some 0) (Or.inr rfl)} => value sky1 (decP1.attractorMap.app _ x.1)) x).symm
    rw [h₁, comp_zero] at h₃
    exact h₃
  exact one_ne_zero (α := ℚ) (congrArg (fun k => k.hom (1 : ℚ)) h₂)

/-- `L⁻(δ₁)` vanishes at `0`, the only point of `X⁻` over `0` (catches `L⁻` and `L⁺` exchanged).
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem isZero_hyperbolicLocalizationMinus_sky1 :
    IsZero (value ((decP1.hyperbolicLocalizationMinus linK
      (stabilizerPreserving_whiskerRight ptF _)).obj sky1) (fixPt (some 0) (Or.inr rfl))) := by
  obtain ⟨e⟩ := nonempty_value_hyperbolicLocalizationMinus sky1 (fixPt (some 0) (Or.inr rfl))
  refine .of_iso ((IsZero.iff_id_eq_zero _).2
    (Sigma.hom_ext _ _ fun x => IsZero.eq_of_src ?_ _ _)) e
  obtain ⟨⟨z, hz⟩, h⟩ := x
  obtain ⟨Z, g, hg, k, -⟩ := exists_of_mem_vTopology hz ⟨⟩
  obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le hg)
  have h₁ : x.1 k = z.1 ⟨⟩ := congrArg (fun w => w.1 k) hx
  have h₂ : repFunF 0 (x.1 k) = some 0 := (congrArg (fun w => w.2.1 k) hx).trans
    (congrArg (fun w => w.1 ⟨⟩) h)
  have hz' : z.1 ⟨⟩ = some 0 := h₁.symm.trans
    ((by decide : ∀ v : Option (ZMod 3), repFunF 0 v = some 0 → v = some 0) _ h₂)
  change IsZero (if z.1 ⟨⟩ = some 1 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit)
  rw [hz', if_neg (by decide)]
  exact ModuleCat.isZero_of_subsingleton _

/-- Sets, the finite ones affinoid. -/
structure SetSite where
  α : Type

instance : Category SetSite where
  Hom X Y := X.α → Y.α
  id _ := id
  comp f g := g ∘ f

instance (X : SetSite) : TopologicalSpace X.α := ⊥
instance (X : SetSite) : DiscreteTopology X.α := ⟨rfl⟩

/-- The point. -/
abbrev ptS : SetSite := ⟨PUnit⟩

/-- The point `k` of `T`. -/
abbrev ptMkS {T : SetSite} (k : T.α) : ptS ⟶ T := fun _ => k

/-- `|T| = T`, discrete. -/
def ssSpace : SetSite ⥤ TopCat.{0} where
  obj X := TopCat.of X.α
  map f := TopCat.ofHom ⟨f, continuous_of_discreteTopology⟩

/-- `𝒪(T) = 𝔽₃^T`. -/
def ssRing : SetSiteᵒᵖ ⥤ CommRingCat.{0} where
  obj T := CommRingCat.of (T.unop.α → ZMod 3)
  map g := CommRingCat.ofHom (RingHom.pi fun k => Pi.evalRingHom (fun _ => ZMod 3) (g.unop k))

instance (X : SetSite) : DiscreteTopology (ssSpace.obj X) := inferInstanceAs (DiscreteTopology X.α)

/-- The site of sets: open immersions the injections, the affinoids the finite sets (so `ℕ`
is neither affinoid nor quasicompact). -/
def ssData : PerfdData.{1, 0, 0} SetSite where
  space := ssSpace
  ring := ssRing
  IsAffinoid X := Finite X.α
  openImmersion _ _ f := Function.Injective f
  isOpenEmbedding _ hf := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_of_discreteTopology hf fun _ _ => isOpen_discrete _
  compactSpace h := @Finite.compactSpace _ _ h
  exists_point _ _ x y h := ⟨ptS, ⟨⟩, fun _ => x, fun _ => y, funext fun _ => h, rfl, rfl⟩

instance (X : SetSite) : DiscreteTopology (ssData.space.obj X) :=
  inferInstanceAs (DiscreteTopology X.α)

instance {F : SetSiteᵒᵖ ⥤ Type} {X : SetSite} (f : yoneda.obj X ⟶ F) :
    DiscreteTopology (ssData.UnderlyingSpace f) :=
  ⟨eq_bot_of_singletons_open fun _ => isOpen_coinduced.2 (isOpen_discrete _)⟩

theorem exists_of_mem_vTopologyS {T : SetSite} {S : Sieve T} (hS : S ∈ ssData.vTopology T)
    (k : T.α) : ∃ (Z : SetSite) (g : Z ⟶ T), S g ∧ k ∈ Set.range g := by
  change ssData.vPrecoverage.Saturate T S at hS
  induction hS with
  | of X R hR =>
    rcases hR with ⟨-, h⟩ | ⟨Z, g, rfl, -, -, hg⟩
    · obtain ⟨Z, g, hg, hk⟩ := h k
      exact ⟨Z, g, ⟨Z, 𝟙 _, g, hg, Category.id_comp _⟩, hk⟩
    · exact ⟨Z, g, ⟨Z, 𝟙 _, g, Presieve.singleton_self g, Category.id_comp _⟩, hg k⟩
  | top => exact ⟨_, 𝟙 _, trivial, k, rfl⟩
  | pullback X S _ Y f ih =>
    obtain ⟨Z, g, hg, k', hk'⟩ := ih (f k)
    refine ⟨ptS, ptMkS k, ?_, ⟨⟩, rfl⟩
    have e : ptMkS k ≫ f = ptMkS k' ≫ g := funext fun _ => hk'.symm
    change S (ptMkS k ≫ f)
    rw [e]
    exact S.downward_closed hg _
  | transitive X S R _ _ ih ih' =>
    obtain ⟨Z, g, hg, k', rfl⟩ := ih k
    obtain ⟨Z', g', hg', k'', rfl⟩ := ih' hg k'
    exact ⟨Z', g' ≫ g, hg', k'', rfl⟩

theorem mem_vTopology_of_ptS {T : SetSite} (S : Sieve T) (h : ∀ k : T.α, S (ptMkS k)) :
    S ∈ ssData.vTopology T := by
  let R : Presieve T := fun Z _ => Subsingleton Z.α ∧ Nonempty Z.α
  have hR : ssData.vPrecoverage.Saturate T (Sieve.generate R) :=
    .of T R (Or.inl ⟨fun Z g hg a b _ => @Subsingleton.elim _ hg.1 a b,
      fun k => ⟨ptS, ptMkS k, ⟨(inferInstance : Subsingleton PUnit), ⟨⟨⟩⟩⟩, ⟨⟩, rfl⟩⟩)
  refine ssData.vTopology.superset_covering ?_ hR
  rintro Z _ ⟨W, a, g, ⟨hg, ⟨w⟩⟩, rfl⟩
  have e : g = (fun _ => ⟨⟩ : W ⟶ ptS) ≫ ptMkS (g w) := funext fun w' => congrArg g
    (@Subsingleton.elim _ hg w' w)
  rw [e]
  exact S.downward_closed (S.downward_closed (h _) _) _

instance (Y : SetSite) [Finite Y.α] : Finite ((yoneda.obj Y).obj (op ptS)) :=
  inferInstanceAs (Finite (PUnit → Y.α))

theorem finite_pullback_objS {G H F : SetSiteᵒᵖ ⥤ Type} (a : G ⟶ F) (b : H ⟶ F) (T : SetSiteᵒᵖ)
    [Finite (G.obj T)] [Finite (H.obj T)] : Finite ((pullback a b).obj T) :=
  Finite.of_injective (fun z => ((pullback.fst a b).app T z, (pullback.snd a b).app T z))
    fun _ _ h => pullback_sec_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem exists_eq_of_jointlyCoversS {F : SetSiteᵒᵖ ⥤ Type} {ι : Type*} {X : ι → SetSite}
    {s : ∀ i, F.obj (op (X i))} (hs : ssData.JointlyCovers F X s) (e : F.obj (op ptS)) :
    ∃ (i : ι) (h : ptS ⟶ X i), F.map h.op (s i) = e := by
  obtain ⟨Z, _, ⟨Z', h, g', ⟨i, h'', hh⟩, rfl⟩, k, -⟩ := exists_of_mem_vTopologyS (hs ptS e) ⟨⟩
  refine ⟨i, ptMkS k ≫ h ≫ h'', ?_⟩
  have e1 : (ptMkS k ≫ h) ≫ g' = 𝟙 ptS := funext fun _ => rfl
  rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hh,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e1,
    op_id, Functor.map_id_apply]

theorem isQuasiCompact_of_finiteS {F : SetSiteᵒᵖ ⥤ Type} [Finite (F.obj (op ptS))] :
    ssData.IsQuasiCompact F := by
  intro ι X s hs
  choose i h hh using exists_eq_of_jointlyCoversS hs
  have := Fintype.ofFinite (F.obj (op ptS))
  classical
  refine ⟨Finset.univ.image i, fun T x => mem_vTopology_of_ptS _ fun k => ?_⟩
  exact ⟨ptS, 𝟙 _, ptMkS k, ⟨⟨i (F.map (ptMkS k).op x), Finset.mem_image_of_mem _
    (Finset.mem_univ _)⟩, h _, hh _⟩, Category.id_comp _⟩

theorem finite_of_isQuasiCompactS {F : SetSiteᵒᵖ ⥤ Type} (hF : ssData.IsQuasiCompact F) :
    Finite (F.obj (op ptS)) := by
  obtain ⟨t, ht⟩ := hF (ULift.{1} (F.obj (op ptS))) (fun _ => ptS) (fun e => e.down)
    fun T x => mem_vTopology_of_ptS _ fun k => ⟨ptS, 𝟙 _, ptMkS k,
      ⟨⟨F.map (ptMkS k).op x⟩, 𝟙 _, by rw [op_id, Functor.map_id_apply]⟩,
      Category.id_comp _⟩
  refine Finite.of_surjective (fun j : t => j.1.down) fun e => ?_
  obtain ⟨j, h, hh⟩ := exists_eq_of_jointlyCoversS ht e
  refine ⟨j, ?_⟩
  have e1 : h = 𝟙 ptS := funext fun _ => rfl
  rw [← hh, e1, op_id, Functor.map_id_apply]

theorem isSheaf_yonedaS (Y : SetSite) : Presheaf.IsSheaf ssData.vTopology (yoneda.obj Y) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T S hS x hx
  choose Z g hg k' hk' using exists_of_mem_vTopologyS hS
  have key : ∀ {W₁ W₂ : SetSite} (f₁ : W₁ ⟶ T) (f₂ : W₂ ⟶ T) (h₁ : S f₁) (h₂ : S f₂)
      (a : W₁.α) (b : W₂.α), f₁ a = f₂ b → x f₁ h₁ a = x f₂ h₂ b := fun f₁ f₂ h₁ h₂ a b e =>
    congr_fun (hx (ptMkS a) (ptMkS b) h₁ h₂ (funext fun _ => e)) ⟨⟩
  refine ⟨fun k => x (g k) (hg k) (k' k), fun W f hf => funext fun w =>
    key _ _ _ _ _ _ (hk' (f w)), fun t' ht' => funext fun k => ?_⟩
  have := congr_fun (ht' (g k) (hg k)) (k' k)
  change t' (g k (k' k)) = _ at this
  rw [hk' k] at this
  exact this

theorem isSheaf_pullbackS {G H F : SetSiteᵒᵖ ⥤ Type} (a : G ⟶ F) (b : H ⟶ F)
    (hG : Presheaf.IsSheaf ssData.vTopology G) (hH : Presheaf.IsSheaf ssData.vTopology H)
    (hF : Presheaf.IsSheaf ssData.vTopology F) : Presheaf.IsSheaf ssData.vTopology (pullback a b) :=
  ObjectProperty.prop_of_isLimit _ (limit.isLimit (cospan a b))
    (by rintro (_ | _ | _) <;> assumption)

theorem hom_ext_ptS {G : SetSiteᵒᵖ ⥤ Type} (a b : G ⟶ yoneda.obj ptS) : a = b := by
  ext T z
  funext _
  rfl

/-- `Y × T`. -/
abbrev prodS (Y T : SetSite) : SetSite := ⟨Y.α × T.α⟩

/-- `Y × T → Y`. -/
abbrev prodFstS (Y T : SetSite) : prodS Y T ⟶ Y := Prod.fst

/-- `Y × T → T`. -/
abbrev prodSndS (Y T : SetSite) : prodS Y T ⟶ T := Prod.snd

theorem lift_app_eqS {Y T : SetSite} {S : SetSiteᵒᵖ ⥤ Type} {f : yoneda.obj Y ⟶ S}
    {s : yoneda.obj T ⟶ S} (h : yoneda.map (prodFstS Y T) ≫ f = yoneda.map (prodSndS Y T) ≫ s)
    {U : SetSiteᵒᵖ} (z : (pullback f s).obj U) :
    (pullback.lift _ _ h).app U (fun k => ((pullback.fst f s).app U z k,
      (pullback.snd f s).app U z k) : U.unop ⟶ prodS Y T) = z := by
  refine pullback_sec_ext ?_ ?_
  · rw [← NatTrans.comp_app_apply, pullback.lift_fst]; rfl
  · rw [← NatTrans.comp_app_apply, pullback.lift_snd]; rfl

theorem lift_app_injS {Y T : SetSite} {S : SetSiteᵒᵖ ⥤ Type} {f : yoneda.obj Y ⟶ S}
    {s : yoneda.obj T ⟶ S} (h : yoneda.map (prodFstS Y T) ≫ f = yoneda.map (prodSndS Y T) ≫ s)
    {U : SetSiteᵒᵖ} {a b : U.unop ⟶ prodS Y T}
    (hab : (pullback.lift _ _ h).app U a = (pullback.lift _ _ h).app U b) : a = b := by
  have h1 := congrArg ((pullback.fst f s).app U) hab
  have h2 := congrArg ((pullback.snd f s).app U) hab
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_fst] at h1
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_snd] at h2
  exact funext fun w => Prod.ext (congr_fun h1 w) (congr_fun h2 w)

theorem isLocallySurjective_liftS {Y T : SetSite} {S : SetSiteᵒᵖ ⥤ Type} {f : yoneda.obj Y ⟶ S}
    {s : yoneda.obj T ⟶ S} (h : yoneda.map (prodFstS Y T) ≫ f = yoneda.map (prodSndS Y T) ≫ s) :
    Presheaf.IsLocallySurjective ssData.vTopology (pullback.lift _ _ h) :=
  ⟨fun _ => ssData.vTopology.superset_covering (fun _ _ _ => ⟨_, lift_app_eqS h _⟩)
    (ssData.vTopology.top_mem _)⟩

theorem isSpatial_ofS {F : SetSiteᵒᵖ ⥤ Type} (hF : Presheaf.IsSheaf ssData.vTopology F)
    [Finite (F.obj (op ptS))] {Y : SetSite} (y : yoneda.obj Y ⟶ F)
    (hy : Presheaf.IsLocallySurjective ssData.vTopology y) : ssData.IsSpatial F := by
  refine ⟨hF, isQuasiCompact_of_finiteS, fun G H a b hG hH => ?_, Y, y, hy, ?_⟩
  · have := finite_of_isQuasiCompactS hG
    have := finite_of_isQuasiCompactS hH
    have := finite_pullback_objS a b (op ptS)
    exact isQuasiCompact_of_finiteS
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ _ => isOpen_discrete _) ?_
  intro q u hq _
  induction q using Quot.ind with | mk p => ?_
  change Y.α at p
  let G : Subfunctor F := ⟨fun T => {z | ∀ k : T.unop.α, F.map (ptMkS k).op z =
    y.app (op ptS) (ptMkS p)}, fun {T T'} g z hz k => by
      rw [← Functor.map_comp_apply]; exact hz (g.unop k)⟩
  have := Fintype.ofFinite (F.obj (op ptS))
  refine ⟨{Quot.mk _ p}, ⟨G, fun T z => ⟨{k | F.map (ptMkS k).op z = y.app (op ptS) (ptMkS p)},
    isOpen_discrete _, fun T' g => ⟨fun h _ ⟨k, hk⟩ => ?_, fun h k => ?_⟩⟩,
    @isQuasiCompact_of_finiteS _ (inferInstanceAs (Finite (G.obj (op ptS)))), ?_⟩, rfl,
    Set.singleton_subset_iff.2 hq⟩
  · subst hk
    have := h k
    rw [← Functor.map_comp_apply] at this
    exact this
  · have := h ⟨k, rfl⟩
    change F.map (ptMkS k).op (F.map g.op z) = _
    rw [← Functor.map_comp_apply]
    exact this
  · refine Set.ext fun q => ⟨fun hq => ?_, fun ⟨x, ⟨T, t, g, hx, hg⟩, hq⟩ => ?_⟩
    · rw [Set.mem_singleton_iff.1 hq]
      refine ⟨p, ⟨ptS, ⟨⟩, ptMkS p, rfl, fun k => ?_⟩, rfl⟩
      exact (NatTrans.naturality_apply y (ptMkS k).op (ptMkS p)).symm
    · subst hq hx
      refine Set.mem_singleton_iff.2 (Quot.sound ⟨ptS, ⟨⟩, ptMkS (g t), ptMkS p, ?_, rfl, rfl⟩)
      exact (NatTrans.naturality_apply y (ptMkS t).op g).trans (hg t)

theorem isProper_toPtS (Y : SetSite) [Finite Y.α] (f : yoneda.obj Y ⟶ yoneda.obj ptS) :
    ssData.IsProper f := by
  refine ⟨fun X s hX => ?_, ⟨fun X s hX => ?_, fun T a b h => ?_, ?_⟩, ?_⟩
  · have := finite_of_isQuasiCompactS hX
    have := finite_pullback_objS f s (op ptS)
    exact isQuasiCompact_of_finiteS
  · have := finite_of_isQuasiCompactS hX
    have := finite_pullback_objS (pullback.diagonal f) s (op ptS)
    exact isQuasiCompact_of_finiteS
  · have := congrArg ((pullback.fst f f).app T) h
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.diagonal_fst] at this
    exact this
  · let hc : yoneda.map (prodFstS Y Y) ≫ f = yoneda.map (prodSndS Y Y) ≫ f := hom_ext_ptS _ _
    refine ⟨Y, 𝟙 _, prodS Y Y, pullback.lift _ _ hc, ⟨fun _ => ssData.vTopology.superset_covering
      (fun _ _ _ => ⟨_, rfl⟩) (ssData.vTopology.top_mem _)⟩, isLocallySurjective_liftS hc,
      Quot.lift (fun p => Quot.mk _ (p, p)) fun p q ⟨T, t, a, b, hab, ha, hb⟩ => ?_,
      fun W w a b h => ?_, ?_⟩
    · obtain rfl : a = b := hab
      rw [← ha, ← hb]
    · refine Quot.sound ⟨W, w, fun w' => (a w', a w'), b, ?_, rfl, rfl⟩
      refine Eq.trans ?_ h
      refine pullback_sec_ext ?_ ?_
      · rw [← NatTrans.comp_app_apply, pullback.lift_fst, ← NatTrans.comp_app_apply,
          Category.id_comp,
          pullback.diagonal_fst]; rfl
      · rw [← NatTrans.comp_app_apply, pullback.lift_snd, ← NatTrans.comp_app_apply,
          Category.id_comp,
          pullback.diagonal_snd]; rfl
    · refine .of_continuous_injective_isClosedMap continuous_of_discreteTopology ?_
        fun _ _ => isClosed_discrete _
      intro q q' hq
      induction q using Quot.ind with | mk p => ?_
      induction q' using Quot.ind with | mk p' => ?_
      have := eq_of_eqvGen (fun _ _ ⟨T, t, a, b, hab, ha, hb⟩ => by
        rw [← ha, ← hb, lift_app_injS hc hab]) (Quot.eqvGen_exact hq)
      exact congrArg _ (congrArg Prod.fst this)
  · intro F' g _ X x hx
    let hc : yoneda.map (prodFstS Y X) ≫ f = (yoneda.map (prodSndS Y X) ≫ x) ≫ g :=
      hom_ext_ptS _ _
    refine ⟨prodS Y X, pullback.lift _ _ hc, ⟨fun {U} z => ssData.vTopology.superset_covering
      ?_ (hx.imageSieve_mem ((pullback.snd f g).app _ z))⟩,
      Quot.lift (fun p => Quot.mk _ p.2) fun p q ⟨T, t, a, b, hab, ha, hb⟩ => ?_,
      fun W w a b h => ?_, fun _ _ => isClosed_discrete _⟩
    · rintro Z h ⟨w, hw⟩
      refine ⟨fun k => ((pullback.fst f g).app _ z (h k), w k), pullback_sec_ext ?_ ?_⟩
      · rw [← NatTrans.comp_app_apply, pullback.lift_fst, NatTrans.naturality_apply]; rfl
      · rw [← NatTrans.comp_app_apply, pullback.lift_snd, NatTrans.naturality_apply, ← hw]; rfl
    · subst ha hb
      refine Quot.sound ⟨T, t, a ≫ prodSndS Y X, b ≫ prodSndS Y X, ?_, rfl, rfl⟩
      have := congrArg ((pullback.snd f g).app _) hab
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_snd] at this
      exact this
    · refine Quot.sound ⟨W, w, a ≫ prodSndS Y X, b, ?_, rfl, rfl⟩
      rw [pullback.lift_snd] at h
      exact h

theorem isSpatial_pullback_toPtS {Y : SetSite} [Finite Y.α] (f : yoneda.obj Y ⟶ yoneda.obj ptS)
    (T : SetSite) (hT : ssData.IsAffinoid T) (s : yoneda.obj T ⟶ yoneda.obj ptS) :
    ssData.IsSpatial (pullback f s) :=
  have : Finite T.α := hT
  have := finite_pullback_objS f s (op ptS)
  isSpatial_ofS (isSheaf_pullbackS f s (isSheaf_yonedaS Y) (isSheaf_yonedaS T)
    (isSheaf_yonedaS ptS)) _
    (isLocallySurjective_liftS (hom_ext_ptS (yoneda.map (prodFstS Y T) ≫ f) _))

/-- `ℙ¹(𝔽₃)` on the site of sets. -/
abbrev P1S : SetSite := ⟨Option (ZMod 3)⟩

/-- `ℕ` on the site of sets, neither affinoid nor quasicompact. -/
abbrev natS : SetSite := ⟨ℕ⟩

/-- `ℙ¹ → pt`. -/
abbrev toPtS : yoneda.obj P1S ⟶ yoneda.obj ptS := yoneda.map (fun _ => ⟨⟩ : P1S ⟶ ptS)

/-- `ℕ → pt`. -/
abbrev natToPtS : yoneda.obj natS ⟶ yoneda.obj ptS := yoneda.map (fun _ => ⟨⟩ : natS ⟶ ptS)

/-- `ℙ¹ ×_pt ℕ` is not quasicompact, hence not spatial (its sections over the point
surject onto `ℕ`). -/
theorem not_isSpatial_pullback_natS : ¬ ssData.IsSpatial (pullback toPtS natToPtS) := by
  rintro ⟨-, hqc, -⟩
  have := finite_of_isQuasiCompactS hqc
  have hs : Function.Surjective ((pullback.snd toPtS natToPtS).app (op ptS)) := fun k => by
    let hc : yoneda.map (ptMkS (none : Option (ZMod 3))) ≫ toPtS =
        yoneda.map (ptMkS (k ⟨⟩ : ℕ)) ≫ natToPtS := hom_ext_ptS _ _
    refine ⟨(pullback.lift _ _ hc).app (op ptS) (𝟙 ptS), ?_⟩
    rw [← NatTrans.comp_app_apply, pullback.lift_snd]
    exact funext fun _ => rfl
  have : Finite (PUnit.{1} → ℕ) := Finite.of_surjective _ hs
  exact (Infinite.not_finite : ¬ Finite ℕ) (Finite.of_surjective (fun g : PUnit.{1} → ℕ => g ⟨⟩)
    fun k => ⟨fun _ => k, rfl⟩)

/-- `𝔾_m` scaling `ℙ¹(𝔽₃)` pointwise over the site of sets. -/
def scalingS : GmAction ssData toPtS where
  act T := inferInstanceAs (MulAction (T.unop.α → ZMod 3)ˣ (T.unop.α → Option (ZMod 3)))
  map_smul _ _ _ := rfl
  app_smul _ _ _ := rfl

def ptSubS (A : Set (Option (ZMod 3))) : Subfunctor (yoneda.obj P1S) :=
  ⟨fun _ => {x | ∀ k, x k ∈ A}, fun g _ hx k => hx (g.unop k)⟩

theorem mem_fixedLocus_scalingS (T : SetSiteᵒᵖ) (x : T.unop.α → Option (ZMod 3)) :
    x ∈ scalingS.fixedLocus.obj T ↔ ∀ k, x k = none ∨ x k = some 0 :=
  ⟨fun hx k => (two_smul_eq_iff (x k)).1 (congr_fun (hx (𝟙 T) (twoUnit _)) k),
    fun hx _ g _ => funext fun k => smul_fixed _ _ (hx (g.unop k))⟩

theorem isLocusWithin_inf_ptSubS (Q : ∀ T : SetSite, Set (ssData.space.obj T) → Prop)
    (hQ : ∀ T U, Q T U) (H : Subfunctor (yoneda.obj P1S)) (A : Set (Option (ZMod 3))) :
    ssData.IsLocusWithin Q H (H ⊓ ptSubS A) := fun _ s hs =>
  ⟨{k | s k ∈ A}, hQ _ _, fun _ g => ⟨fun h _ ⟨k, hk⟩ => hk ▸ h.2 k,
    fun h => ⟨H.map g.op hs, fun k => h ⟨k, rfl⟩⟩⟩⟩

/-- The extension `m⁺` on `X_i^+`, pointwise. -/
def attrExtS (i : Fin 2) (T : SetSiteᵒᵖ) (r : ssData.ring.obj T)
    (x : (ptSubS (attrSetF i)).obj T) : (ptSubS (attrSetF i)).obj T :=
  ⟨fun k => attrFunF ((r : T.unop.α → ZMod 3) k) (x.1 k), fun k => attrFunF_mem i _ _ (x.2 k)⟩

/-- The extension `m⁻` on `X_i^-`, pointwise. -/
def repExtS (i : Fin 2) (T : SetSiteᵒᵖ) (r : ssData.ring.obj T)
    (x : (ptSubS (repSetF i)).obj T) : (ptSubS (repSetF i)).obj T :=
  ⟨fun k => repFunF ((r : T.unop.α → ZMod 3) k) (x.1 k), fun k => repFunF_mem i _ _ (x.2 k)⟩

theorem isAttracting_attrExtS (i : Fin 2) :
    scalingS.IsAttractingExtension (ptSubS (attrSetF i)) (attrExtS i) :=
  ⟨fun _ _ _ => funext fun _ => attrFunF_units _ _,
    fun _ _ _ _ => funext fun _ => attrFunF_mul _ _ _, fun _ _ _ _ _ => rfl,
    fun T _ x hx => funext fun k => attrFunF_fixed _ _ ((mem_fixedLocus_scalingS T x.1).1 hx k)⟩

theorem isRepelling_repExtS (i : Fin 2) :
    scalingS.inv.IsAttractingExtension (ptSubS (repSetF i)) (repExtS i) :=
  ⟨fun _ t _ => funext fun k => repFunF_units _ _ _ (congr_fun t.mul_inv k),
    fun _ t _ _ => funext fun k => repFunF_mul _ _ _ _ (congr_fun t.mul_inv k),
    fun _ _ _ _ _ => rfl,
    fun T _ x hx => funext fun k => repFunF_fixed _ _
      ((mem_fixedLocus_scalingS T x.1).1 ((mem_inv_fixedLocus_iff scalingS x.1).1 hx) k)⟩

/-- `ℙ¹(𝔽₃) = 𝔸¹ ⊔ {∞} = {0} ⊔ (ℙ¹ ∖ {0})` over the site of all sets, where `ℕ` is
neither affinoid nor quasicompact; the base changes of `ℙ¹ → pt` to the affinoids (the finite
sets) are spatial. -/
def decP1S : AttractorRepellerDecomposition scalingS where
  n := 2
  attr i := ptSubS (attrSetF i)
  rep i := ptSubS (repSetF i)
  attrExt := attrExtS
  repExt := repExtS
  isAttracting := isAttracting_attrExtS
  isRepelling := isRepelling_repExtS
  isLocallyClosed_attr i := by
    simpa using isLocusWithin_inf_ptSubS
      (fun _ U => IsLocallyClosed U ∧ StableUnderGeneralization U) (fun _ _ =>
        ⟨(isOpen_discrete _).isLocallyClosed, (isOpen_discrete _).stableUnderGeneralization⟩) ⊤
      (attrSetF i)
  isLocallyClosed_rep i := by
    simpa using isLocusWithin_inf_ptSubS
      (fun _ U => IsLocallyClosed U ∧ StableUnderGeneralization U) (fun _ _ =>
        ⟨(isOpen_discrete _).isLocallyClosed, (isOpen_discrete _).stableUnderGeneralization⟩) ⊤
      (repSetF i)
  fixedLocus_inf_attr i := by
    refine Subfunctor.ext (funext fun T => Set.ext fun x => ?_)
    change x ∈ scalingS.fixedLocus.obj T ∧ (∀ k, x k ∈ attrSetF i) ↔
      x ∈ scalingS.fixedLocus.obj T ∧ ∀ k, x k ∈ repSetF i
    rw [mem_fixedLocus_scalingS]
    exact ⟨fun h => ⟨h.1, fun k => (attrSetF_iff_repSetF i _ (h.1 k)).1 (h.2 k)⟩,
      fun h => ⟨h.1, fun k => (attrSetF_iff_repSetF i _ (h.1 k)).2 (h.2 k)⟩⟩
  isClopen i := isLocusWithin_inf_ptSubS _ (fun _ _ => isClopen_discrete _) _ _
  disjoint i j hij _ _ hx := mem_vTopology_of_ptS _ fun k =>
    (attrSetF_disjoint i j _ hij (hx.1.2 k) (hx.2.2 k)).elim
  fixedLocus_le T x hx := mem_vTopology_of_ptS _ fun k => by
    obtain ⟨i, hi⟩ := attrSetF_cover (x k)
    exact (Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2
      ⟨i, scalingS.fixedLocus.map (ptMkS k).op hx, fun _ => hi⟩)
  coversPoints_attr T s k :=
    (attrSetF_cover (s k)).imp fun _ hi => ⟨ptS, ptMkS k, fun _ => hi, ⟨⟩, rfl⟩
  coversPoints_rep T s k :=
    (repSetF_cover (s k)).imp fun _ hi => ⟨ptS, ptMkS k, fun _ => hi, ⟨⟩, rfl⟩
  isProper := isProper_toPtS _ _
  isSpatial_pullback := isSpatial_pullback_toPtS _

/-- `ℙ¹(𝔽₃)` has an attractor–repeller decomposition over the site of sets, although the
base change of `ℙ¹ → pt` along the non-affinoid, non-quasicompact `ℕ` is not spatial: the
spatiality field is tested on affinoids only (catches `isSpatial_pullback` over every `T`, under
which no decomposition of `ℙ¹ → pt` exists here).
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem nonempty_attractorRepellerDecomposition_scalingS :
    Nonempty (AttractorRepellerDecomposition scalingS) ∧
      ¬ ssData.IsSpatial (pullback toPtS natToPtS) :=
  ⟨⟨{ decP1S with isSpatial_pullback := fun T hT s => isSpatial_pullback_toPtS _ T hT s }⟩,
    not_isSpatial_pullback_natS⟩

/-- `|Spa(R, R°)| = pt ↦ η` (the open rank-one point of the Sierpiński space `Prop`). -/
def etaMap : TopCat.of PUnit.{1} ⟶ TopCat.of Prop := TopCat.ofHom ⟨fun _ => True, continuous_const⟩

/-- `|Spa(k, k⁺)| = pt ↦ s` (the closed point of `Prop`). -/
def sMap : TopCat.of PUnit.{1} ⟶ TopCat.of Prop := TopCat.ofHom ⟨fun _ => False, continuous_const⟩

/-- `ℤ/9 → ℤ/3`, the ring map to the residue ring of the closed point. -/
def resMap : CommRingCat.of (ZMod 9) ⟶ CommRingCat.of (ZMod 3) :=
  CommRingCat.ofHom (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3))

/-- The site `left → one ← right`: `one = Spa(R, R⁺)` with two points (`η` open, `s`
closed), `left = Spa(R, R°) = {η}`, `right = {s}`; `𝒪 = ℤ/9` on `one` and `left`, `ℤ/3` on
`right`; open immersions the identities. -/
def csData : PerfdData.{0, 0, 0} WalkingCospan where
  space := cospan etaMap sMap
  ring := (cospan (𝟙 (op (CommRingCat.of (ZMod 9)))) resMap.op).leftOp
  IsAffinoid _ := True
  openImmersion X Y _ := X = Y
  isOpenEmbedding {X Y} f h := by
    subst h
    obtain rfl : f = 𝟙 X := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id]
    exact Topology.IsOpenEmbedding.id
  compactSpace {X} _ := by
    rcases X with _ | _ | _
    · exact inferInstanceAs (CompactSpace Prop)
    · exact inferInstanceAs (CompactSpace PUnit)
    · exact inferInstanceAs (CompactSpace PUnit)
  exists_point {X Y Z} (f g : WidePullbackShape.Hom _ _) x y h := by
    rcases X with _ | _ | _ <;> rcases Y with _ | _ | _ <;> rcases Z with _ | _ | _ <;>
      cases f <;> cases g
    all_goals first
      | exact ⟨_, x, 𝟙 _, 𝟙 _, Subsingleton.elim _ _, rfl, Subsingleton.elim _ _⟩
      | exact ⟨_, x, 𝟙 _, 𝟙 _, Subsingleton.elim _ _, rfl, h⟩
      | exact ⟨_, y, WalkingCospan.Hom.inl, 𝟙 _, Subsingleton.elim _ _, h.symm, rfl⟩
      | exact ⟨_, y, WalkingCospan.Hom.inr, 𝟙 _, Subsingleton.elim _ _, h.symm, rfl⟩
      | exact ⟨_, x, 𝟙 _, WalkingCospan.Hom.inl, Subsingleton.elim _ _, rfl, h⟩
      | exact ⟨_, x, 𝟙 _, WalkingCospan.Hom.inr, Subsingleton.elim _ _, rfl, h⟩
      | exact ⟨_, x, 𝟙 _, 𝟙 _, Subsingleton.elim _ _, rfl, rfl⟩
      | exact absurd (show True = False from h) (by simp)
      | exact absurd (show False = True from h) (by simp)

instance : Subsingleton (csData.space.obj WalkingCospan.left) :=
  inferInstanceAs (Subsingleton PUnit)

instance : Subsingleton (csData.space.obj WalkingCospan.right) :=
  inferInstanceAs (Subsingleton PUnit)

/-- A point of `|T|`. -/
def csPt (T : WalkingCospan) : csData.space.obj T := by
  rcases T with _ | _ | _
  exacts [(True : Prop), PUnit.unit, PUnit.unit]

/-- `X ↦ X°` on objects: `one° = left`, `left° = left`, `right° = right`. -/
def csLocusObj : WalkingCospan → WalkingCospan
  | none => WalkingCospan.left
  | some j => (some j : WalkingCospan)

/-- `X° → X`. -/
def csLocusι (X : WalkingCospan) : csLocusObj X ⟶ X := by
  rcases X with _ | _ | _
  exacts [WalkingCospan.Hom.inl, 𝟙 _, 𝟙 _]

/-- `Spa(R, R°) = left → one = Spa(R, R⁺)`, a proper subspace with the same ring `ℤ/9`;
the identity on `left` and on `right` (whose ring `ℤ/3` is not that of `one`). -/
def csLocus : csData.PowerBoundedLocus where
  obj := csLocusObj
  ι := csLocusι
  isAffinoid _ := trivial
  isIso_ring X := by
    rcases X with _ | _ | _
    · exact (inferInstance : IsIso (𝟙 (CommRingCat.of (ZMod 9))))
    · change IsIso (csData.ring.map (𝟙 WalkingCospan.left).op)
      rw [op_id, CategoryTheory.Functor.map_id]
      infer_instance
    · change IsIso (csData.ring.map (𝟙 WalkingCospan.right).op)
      rw [op_id, CategoryTheory.Functor.map_id]
      infer_instance
  isEmbedding X := by
    rcases X with _ | _ | _
    · exact @Topology.IsEmbedding.of_subsingleton _ _ _ _
        (inferInstanceAs (Subsingleton PUnit)) _
    · exact @Topology.IsEmbedding.of_subsingleton _ _ _ _
        (inferInstanceAs (Subsingleton PUnit)) _
    · exact @Topology.IsEmbedding.of_subsingleton _ _ _ _
        (inferInstanceAs (Subsingleton PUnit)) _
  minimal {X Y} g _ _ hiso := by
    rcases g with _ | _ | _
    · exact ⟨csLocusι _, Subsingleton.elim _ _⟩
    · exact ⟨𝟙 _, Subsingleton.elim _ _⟩
    · exfalso
      have : IsIso resMap := hiso
      have h := (ConcreteCategory.bijective_of_isIso resMap).1
        (a₁ := (3 : ZMod 9)) (a₂ := 0) (by decide)
      exact absurd h (by decide)

theorem id_mem_of_mem_vTopologyC {T : WalkingCospan} {S : Sieve T}
    (hS : S ∈ csData.vTopology T) : S (𝟙 T) := by
  change csData.vPrecoverage.Saturate T S at hS
  induction hS with
  | of X R hR =>
    have : ∃ (Z : WalkingCospan) (g : Z ⟶ X), R g ∧ Z = X := by
      rcases hR with ⟨hR, h⟩ | ⟨Z, g, rfl, -, -, hg⟩
      · obtain ⟨Z, g, hg, -⟩ := h (csPt X)
        exact ⟨Z, g, hg, hR g hg⟩
      · refine ⟨Z, g, Presieve.singleton_self g, ?_⟩
        rcases g with _ | _ | _
        · rfl
        · obtain ⟨_, h⟩ := hg (False : Prop)
          exact absurd (show True = False from h) (by simp)
        · obtain ⟨_, h⟩ := hg (True : Prop)
          exact absurd (show False = True from h) (by simp)
    obtain ⟨Z, g, hg, rfl⟩ := this
    exact ⟨Z, 𝟙 Z, g, hg, Subsingleton.elim _ _⟩
  | top => trivial
  | pullback X S _ Y f ih => simpa using S.downward_closed ih f
  | transitive X S R _ _ ih ih' => simpa using ih' ih

theorem mem_vTopologyC_of_id {T : WalkingCospan} {S : Sieve T} (h : S (𝟙 T)) :
    S ∈ csData.vTopology T := by
  rw [Sieve.id_mem_iff_eq_top.1 h]
  exact csData.vTopology.top_mem T

theorem isQuasiCompact_of_finiteC {F : WalkingCospanᵒᵖ ⥤ Type} [∀ T, Finite (F.obj T)] :
    csData.IsQuasiCompact F := by
  intro ι X s hs
  have key : ∀ (T : WalkingCospan) (x : F.obj (op T)),
      ∃ (i : ι) (h : T ⟶ X i), F.map h.op (s i) = x := by
    intro T x
    obtain ⟨Z, h, g, ⟨i, h', hh⟩, e⟩ := id_mem_of_mem_vTopologyC (hs T x)
    refine ⟨i, h ≫ h', ?_⟩
    rw [op_comp, Functor.map_comp_apply, hh, ← Functor.map_comp_apply, ← op_comp, e, op_id,
      Functor.map_id_apply]
  choose i h hh using key
  classical
  have := Fintype.ofFinite (Σ T : WalkingCospan, F.obj (op T))
  refine ⟨Finset.univ.image fun p : (Σ T : WalkingCospan, F.obj (op T)) => i p.1 p.2,
    fun T x => ?_⟩
  apply mem_vTopologyC_of_id
  refine ⟨T, 𝟙 _, 𝟙 _, ⟨⟨i T x, Finset.mem_image.2 ⟨⟨T, x⟩, Finset.mem_univ _, rfl⟩⟩,
    h _ _, ?_⟩, Category.id_comp _⟩
  rw [hh, op_id, Functor.map_id_apply]

/-- Membership in `G` does not change under restriction. -/
def IsRestrictionInvariant {F : WalkingCospanᵒᵖ ⥤ Type} (G : Subfunctor F) : Prop :=
  ∀ ⦃T T' : WalkingCospan⦄ (g : T' ⟶ T) (s : F.obj (op T)),
    F.map g.op s ∈ G.obj (op T') ↔ s ∈ G.obj (op T)

theorem isOpenSubfunctor_of_invariant {F : WalkingCospanᵒᵖ ⥤ Type} (G : Subfunctor F)
    (hG : IsRestrictionInvariant G) : csData.IsOpenSubfunctor G := fun T s => by
  by_cases hs : s ∈ G.obj (op T)
  · exact ⟨Set.univ, isOpen_univ, fun T' g => iff_of_true ((hG g s).2 hs) (Set.subset_univ _)⟩
  · exact ⟨∅, isOpen_empty, fun T' g => iff_of_false (fun h => hs ((hG g s).1 h))
      fun h => h ⟨csPt T', rfl⟩⟩

theorem isRestrictionInvariant_preimage {F : WalkingCospanᵒᵖ ⥤ Type} {G : Subfunctor F}
    (hG : IsRestrictionInvariant G) (φ : F ⟶ F) : IsRestrictionInvariant (G.preimage φ) :=
  fun T T' g s => by
    change φ.app _ (F.map g.op s) ∈ G.obj _ ↔ φ.app _ s ∈ G.obj _
    rw [NatTrans.naturality_apply]
    exact hG g _

theorem isRestrictionInvariant_iSup {F : WalkingCospanᵒᵖ ⥤ Type} {ι : Sort*}
    {G : ι → Subfunctor F} (hG : ∀ i, IsRestrictionInvariant (G i)) :
    IsRestrictionInvariant (⨆ i, G i) := fun T T' g s => by
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact exists_congr fun i => hG i g s

theorem sheafify_eq_self {F : WalkingCospanᵒᵖ ⥤ Type} (G : Subfunctor F) :
    G.sheafify csData.vTopology = G := by
  refine le_antisymm (fun T x hx => ?_) (G.le_sheafify _)
  have h := id_mem_of_mem_vTopologyC hx
  simpa using h

/-- `ℤ` (the annuli of `𝔾_m`) on the cospan site. -/
abbrev ZC : WalkingCospanᵒᵖ ⥤ Type := (Functor.const _).obj ℤ

/-- The point on the cospan site. -/
abbrev ptC : WalkingCospanᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

/-- `ℤ → pt`. -/
abbrev toPtC : ZC ⟶ ptC := (Functor.const _).map (TypeCat.ofHom fun _ => ⟨⟩)

/-- `h_{Spa(R, R°)} → pt`. -/
abbrev leftToPt : yoneda.obj WalkingCospan.left ⟶ ptC :=
  { app _ := TypeCat.ofHom fun _ => ⟨⟩ }

/-- The translation `γ = +1`. -/
def shiftC : Aut ZC := succIso _

theorem isQuasiSeparatedMap_cs {G F : WalkingCospanᵒᵖ ⥤ Type} (f : G ⟶ F) :
    csData.IsQuasiSeparatedMap f := fun X s _ => by
  have : ∀ T, Finite ((pullback (pullback.diagonal f) s).obj T) := fun T =>
    have : Finite ((yoneda.obj X).obj T) :=
      @Finite.of_subsingleton _ (inferInstanceAs (Subsingleton (T.unop ⟶ X)))
    Finite.of_injective ((pullback.snd (pullback.diagonal f) s).app T) fun a b hs => by
      refine pullback_sec_ext ?_ hs
      have ha := congrArg (fun φ => φ.app T a)
        (pullback.condition (f := pullback.diagonal f) (g := s))
      have hb := congrArg (fun φ => φ.app T b)
        (pullback.condition (f := pullback.diagonal f) (g := s))
      simp only [NatTrans.comp_app_apply] at ha hb
      have key : ∀ z, (pullback.fst f f).app T ((pullback.diagonal f).app T
          ((pullback.fst (pullback.diagonal f) s).app T z)) =
          (pullback.fst (pullback.diagonal f) s).app T z := fun z => by
        rw [← NatTrans.comp_app_apply, pullback.diagonal_fst]; rfl
      rw [← key a, ← key b, ha, hb, hs]
  exact isQuasiCompact_of_finiteC

/-- The sections lying over the closed point `right` only. -/
def closedPtSub : Subfunctor ZC where
  obj T := {_y | T.unop = WalkingCospan.right}
  map {T T'} g _ hx := by
    obtain ⟨T⟩ := T
    obtain ⟨T'⟩ := T'
    obtain ⟨g⟩ := g
    change T = _ at hx
    subst hx
    rcases g with _ | _ | _
    rfl

/-- The sub-presheaf of `ℤ` over the closed point `s` alone is not open (`{s}` is not open
in the Sierpiński space `|one|`). -/
theorem not_isOpenSubfunctor_closedPtSub : ¬ csData.IsOpenSubfunctor closedPtSub := by
  intro h
  obtain ⟨U, hU, hs⟩ := h WalkingCospan.one (0 : ℤ)
  have hF : (False : Prop) ∈ U := ((hs WalkingCospan.right WalkingCospan.Hom.inr).1 rfl)
    ⟨PUnit.unit, rfl⟩
  have hT : (True : Prop) ∉ U := fun hT => by
    have hl := (hs WalkingCospan.left WalkingCospan.Hom.inl).2 (by rintro _ ⟨_, rfl⟩; exact hT)
    change WalkingCospan.left = WalkingCospan.right at hl
    cases hl
  have : U = Set.univ := by
    have hU' : @IsOpen Prop sierpinskiSpace U := hU
    have h2 := hU'.mem_nhds hF
    rw [nhds_false] at h2
    exact Filter.mem_top.1 h2
  exact hT (this ▸ Set.mem_univ _)

/-- Over `one° = left → one`, `ℤ → pt` is partially proper: a section over `Spa(R, R°)` extends
uniquely (by itself) to `Spa(R, R⁺)`.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem isPartiallyProper_toPtC : csLocus.IsPartiallyProper toPtC :=
  ⟨isQuasiSeparatedMap_cs _, fun _ _ a _ _ => ⟨a, ⟨rfl, rfl⟩, fun _ hc => hc.1⟩⟩

/-- `Spa(R, R°) → pt` is not partially proper over `one° = left → one`: the identity section over
`Spa(R, R°)` has no extension to `Spa(R, R⁺)`.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem not_isPartiallyProper_leftToPt : ¬ csLocus.IsPartiallyProper leftToPt := fun h => by
  obtain ⟨c, -⟩ := h.existsUnique_lift WalkingCospan.one trivial (𝟙 WalkingCospan.left) ⟨⟩ rfl
  change WalkingCospan.one ⟶ WalkingCospan.left at c
  nomatch c

/-- No translation domain exists for `Y = Spa(R, R°) → pt`, which is not partially proper, although
`γ = 1`, `V = Y` satisfy every other field (catches the partial-properness field dropped).
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem isEmpty_translationDomain_leftToPt :
    IsEmpty (TranslationDomain csData csLocus leftToPt) :=
  ⟨fun V => not_isPartiallyProper_leftToPt V.isPartiallyProper⟩

/-- `Y = ℤ` (the annuli of `𝔾_m`) over the cospan site with the locus `one° = left → one`,
`γ = +1`, `V = {0}`; `ℤ → pt` is partially proper there and `Spa(R, R°) → pt` is not
(`not_isPartiallyProper_leftToPt`). -/
def translationDomainW : TranslationDomain csData csLocus toPtC where
  isPartiallyProper := isPartiallyProper_toPtC
  γ := shiftC
  hom_comp := rfl
  V := ⟨fun _ => {(0 : ℤ)}, fun _ _ hx => hx⟩
  isOpen := isOpenSubfunctor_of_invariant _ fun _ _ _ _ => Iff.rfl
  isQuasiCompact := @isQuasiCompact_of_finiteC _ fun _ =>
    inferInstanceAs (Finite ({(0 : ℤ)} : Set ℤ))
  isOpen_translates _ := by
    rw [sheafify_eq_self]
    exact isOpenSubfunctor_of_invariant _ (isRestrictionInvariant_iSup fun _ =>
      isRestrictionInvariant_iSup fun _ =>
        isRestrictionInvariant_preimage (fun _ _ _ _ => Iff.rfl) _)
  iSup_translates := iSup_translates_succIso _ _ fun _ => rfl

/-- On the cospan site openness is a real condition: no translation domain for `ℤ → pt` has as `V`
the sub-presheaf over the closed point `s` alone, as `{s}` is not open in `|one|` (catches the
openness of `V` dropped, or tested pointwise without the topology).
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem translationDomain_V_ne_closedPtSub (V : TranslationDomain csData csLocus toPtC) :
    V.V ≠ closedPtSub := fun h => not_isOpenSubfunctor_closedPtSub (h ▸ V.isOpen)

end AlgebraicGeometry.Perfectoid.PerfdData.HyperbolicModel

namespace ComplementaryLemmas.ProjectiveLine

open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData ProfiniteVSite OnePoint

variable (K : Type) [NontriviallyNormedField K] [ProperSpace K] [TotallyDisconnectedSpace K]

/-- Example: the multiplicative group acts on the projective line over profinite sets. -/
def scaling : GmAction (perfdData K) (X := yoneda.obj (projectiveLine K)) (S := pt)
    { app _ := TypeCat.ofHom fun _ => PUnit.unit } where
  act T := lineAction T.unop
  map_smul _ _ _ := rfl
  app_smul _ _ _ := rfl

variable {K}

theorem mem_fixedLocus {T : Profinite.{0}} (x : T ⟶ projectiveLine K) :
    x ∈ (scaling K).fixedLocus.obj (op T) ↔ ∀ t, lineValue x t = (0 : K) ∨ lineValue x t = ∞ := by
  constructor
  · intro h t
    obtain ⟨u, hu⟩ := exists_unit_ne_one (K := K) T
    exact (scale_eq_self_iff (hu t) _).1 (congrArg (fun y : T ⟶ projectiveLine K => lineValue y t)
      (h (𝟙 _) u))
  · intro h T' g u
    exact line_ext fun t => scale_of_fixed (ringValue u.1 t) (h (g.unop t))

theorem isLocusWithin_mapsTo {H : Subfunctor (yoneda.obj (projectiveLine K))} (s : Set (OnePoint K))
    (h : ∀ (T : Profinite.{0}) (x : T ⟶ projectiveLine K), x ∈ H.obj (op T) →
      IsClopen {t | lineValue x t ∈ s}) :
    (perfdData K).IsLocusWithin (fun _ => IsClopen) H (H ⊓ mapsTo s) :=
  fun T x hx => ⟨_, h T x hx, fun _ g => ⟨fun hg => Set.range_subset_iff.2 hg.2,
    fun hg => ⟨H.map g.op hx, fun t => hg ⟨t, rfl⟩⟩⟩⟩

theorem isLocallyClosed_mapsTo {s : Set (OnePoint K)} (hs : IsLocallyClosed s) :
    (perfdData K).IsLocusWithin (fun _ U => IsLocallyClosed U ∧ StableUnderGeneralization U) ⊤
      (mapsTo s) :=
  fun T x _ => ⟨_, ⟨hs.preimage (continuous_lineValue x), fun a b h h' => by
      have h₁ {a b : T} (h : a ⤳ b) : a = b := h.eq
      rwa [h₁ h]⟩,
    fun T' g => ⟨fun hg => Set.range_subset_iff.2 hg, fun hg t => hg ⟨t, rfl⟩⟩⟩

/-- The action extends to all functions on the affine line and at `∞`. -/
def extend (i : Fin 2) (T : Profinite.{0}ᵒᵖ) (r : (perfdData K).ring.obj T)
    (x : (mapsTo (linePiece (K := K) i)).obj T) : (mapsTo (linePiece (K := K) i)).obj T :=
  ⟨ofLineValue (fun t => scale (ringValue r t) (lineValue x.1 t))
    (continuous_scale_of_mem (continuous_ringValue r) (continuous_lineValue x.1) x.2),
    fun t => scale_mem_linePiece _ (x.2 t)⟩

theorem isAttractingExtension_extend (i : Fin 2) :
    (scaling K).IsAttractingExtension (mapsTo (linePiece i)) (extend i) :=
  ⟨fun _ _ _ => rfl, fun _ u r x => line_ext fun t =>
    scale_mul (ringValue u.1 t) (ringValue r t) (lineValue x.1 t), fun _ _ _ _ _ => rfl,
      fun _ _ x hx => line_ext fun t => scale_of_fixed _ ((mem_fixedLocus x.1).1 hx t)⟩

/-- The inverse action extends to all functions at `0` and on the complement of `0`. -/
def extendInverse (i : Fin 2) (T : Profinite.{0}ᵒᵖ) (r : (perfdData K).ring.obj T)
    (x : (mapsTo (inverse ⁻¹' linePiece (K := K) i)).obj T) :
    (mapsTo (inverse ⁻¹' linePiece (K := K) i)).obj T :=
  ⟨ofLineValue (fun t => inverse (scale (ringValue r t) (inverse (lineValue x.1 t))))
    (continuous_inverse.comp (continuous_scale_of_mem (continuous_ringValue r)
      (continuous_inverse.comp (continuous_lineValue x.1)) x.2)), fun t => by
        change inverse (inverse (scale (ringValue r t) (inverse (lineValue x.1 t)))) ∈ linePiece i
        rw [inverse_inverse]
        exact scale_mem_linePiece _ (x.2 t)⟩

theorem isAttractingExtension_extendInverse (i : Fin 2) :
    (scaling K).inv.IsAttractingExtension (mapsTo (inverse ⁻¹' linePiece i)) (extendInverse i) := by
  have h (T : Profinite.{0}) (u : ((perfdData K).ring.obj (op T))ˣ) (t : T) (y : OnePoint K) :
      inverse (scale (ringValue u.1 t) y) = scale (ringValue u⁻¹.1 t) (inverse y) := by
    rw [ringValue_unit_inv, inverse_scale (ringValue_unit_ne_zero u t)]
  refine ⟨fun T u x => line_ext fun t => ?_, fun T u r x => line_ext fun t => ?_,
    fun _ _ _ _ _ => rfl, fun T r x hx => line_ext fun t => ?_⟩
  · exact (h _ u t _).trans (congrArg _ (inverse_inverse _))
  · exact (congrArg inverse (scale_mul (ringValue u.1 t) (ringValue r t) _)).trans (h _ u t _)
  · exact (congrArg inverse (scale_of_fixed _ (inverse_fixed
      ((mem_fixedLocus x.1).1 ((fixedLocus_inv (scaling K)).le T hx) t)))).trans (inverse_inverse _)

theorem fixedLocus_inf (i : Fin 2) : (scaling K).fixedLocus ⊓ mapsTo (linePiece i) =
    (scaling K).fixedLocus ⊓ mapsTo (inverse ⁻¹' linePiece i.rev) := by
  have h {x : OnePoint K} (hx : x = (0 : K) ∨ x = ∞) :
      x ∈ linePiece i ↔ inverse x ∈ linePiece i.rev := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl := hx
    · exact iff_of_true (coe_mem_linePiece 0) (inverse_zero (K := K) ▸ infty_mem_linePiece)
    · exact iff_of_false (fun h => absurd (h.1 rfl) (by decide))
        fun h => absurd (h.2 rfl) (coe_ne_infty 0)
    · exact iff_of_false (fun h => absurd (h.2 rfl) (coe_ne_infty 0))
        fun h => absurd (h.1 inverse_zero) (by decide)
    · exact iff_of_true infty_mem_linePiece (coe_mem_linePiece 0)
  refine Subfunctor.ext (funext fun T => Set.ext fun x => and_congr_right fun hx => ?_)
  exact forall_congr' fun t => h ((mem_fixedLocus x).1 hx t)

theorem isClopen_fixed {T : Profinite.{0}} {x : T ⟶ projectiveLine K}
    (hx : x ∈ (scaling K).fixedLocus.obj (op T)) (i : Fin 2) :
    IsClopen {t | lineValue x t ∈ linePiece i} := by
  have h (i : Fin 2) : IsClosed (lineValue x ⁻¹' linePiece i) := by
    have h₁ := ((Set.toFinite {((0 : K) : OnePoint K), ∞}).inter_of_left
      (linePiece i)).isClosed.preimage (continuous_lineValue x)
    rwa [Set.preimage_inter, Set.inter_eq_right.2] at h₁
    exact fun t _ => (mem_fixedLocus x).1 hx t
  have h' : IsClosed (lineValue x ⁻¹' (linePiece i)ᶜ) := compl_linePiece (K := K) i ▸ h i.rev
  exact ⟨h i, isClosed_compl_iff.1 h'⟩

variable (K) in
/-- Example: the projective line over profinite sets, with the affine line and `∞` as attractors,
and with `0` and its complement as repellers. -/
def decomposition : AttractorRepellerDecomposition (scaling K) where
  n := 2
  attr i := mapsTo (linePiece i)
  rep i := mapsTo (inverse ⁻¹' linePiece i.rev)
  attrExt := extend
  repExt i := extendInverse i.rev
  isAttracting := isAttractingExtension_extend
  isRepelling i := isAttractingExtension_extendInverse i.rev
  isLocallyClosed_attr i := isLocallyClosed_mapsTo (isLocallyClosed_linePiece i)
  isLocallyClosed_rep i :=
    isLocallyClosed_mapsTo ((isLocallyClosed_linePiece i.rev).preimage continuous_inverse)
  fixedLocus_inf_attr := fixedLocus_inf
  isClopen i := isLocusWithin_mapsTo _ fun T x hx => isClopen_fixed hx i
  disjoint i j hij T x hx := mem_vTopology_of_values (x := x) (ι := PEmpty) PEmpty.elim
    (fun t => (hij (eq_of_mem_linePiece (hx.1.2 t) (hx.2.2 t))).elim) fun i => i.elim
  fixedLocus_le T x hx := mem_vTopology_of_values (x := x) (ι := Bool)
    (Bool.rec ((0 : K) : OnePoint K) ∞) (fun t => ((mem_fixedLocus x).1 hx t).elim
      (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩) fun b W g hg => by
        obtain ⟨i, hi⟩ := exists_mem_linePiece (Bool.rec ((0 : K) : OnePoint K) ∞ b)
        exact (Subfunctor.iSup_obj _ _).ge (Set.mem_iUnion.2 ⟨i, (scaling K).fixedLocus.map g.op hx,
          fun w => (hg w).symm ▸ hi⟩)
  coversPoints_attr T x t := (exists_mem_linePiece (lineValue x t)).imp fun i hi =>
    ⟨_, point t, fun _ => hi, PUnit.unit, rfl⟩
  coversPoints_rep T x t := by
    obtain ⟨i, hi⟩ := exists_mem_linePiece (inverse (lineValue x t))
    exact ⟨i.rev, _, point t, fun _ => (Fin.rev_rev i).symm ▸ hi, PUnit.unit, rfl⟩
  isProper := isProper_yoneda _
  isSpatial_pullback T _ s := isSpatial_pullback _ s

/-- Over profinite sets, the projective line over `ℚ_p` has a decomposition whose attractors are the
affine line and `∞`. They do not cover it in the v-topology: `ℚ_p` is not compact.
Catalogue: nt-def-attractor-repeller-decomposition-for-a-gm-action. -/
theorem exists_range_attr (p : ℕ) [Fact p.Prime] :
    ∃ d : AttractorRepellerDecomposition (scaling ℚ_[p]),
      Set.range d.attr = {mapsTo {∞}ᶜ, mapsTo {∞}} := by
  refine ⟨decomposition ℚ_[p], ?_⟩
  rw [← linePiece_zero, ← linePiece_one]
  exact Set.ext fun H => Fin.exists_fin_two.trans (or_congr eq_comm eq_comm)

end ComplementaryLemmas.ProjectiveLine

namespace ComplementaryLemmas.IntegerTranslation

open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData HyperbolicModel
open DerivedFunctors

attribute [local instance] HasDerivedCategory.standard

instance : Nonempty (qData.space.obj PointSite.point) := ⟨PUnit.unit⟩

/-- For the translation of the integers and `V = {0}` the functor `F` is neither zero nor `Rf_*`:
its sections have supports that are bounded below.
Catalogue: nt-con-the-auxiliary-functor-f-via-a-colimit-over-exhausting-transl. -/
theorem exists_auxiliaryFunctor (k : Type) [Field k] [Countable k]
    (sm : CohomologicalSmoothness (Discrete PUnit.{1})) :
    ∃ E : StableLift.{1} (pushforwardSupported (PointSite.theory (sm := sm) qData k)
        (Functor.whiskerRight toPtZ typeToCat)),
      (∃ A, ¬ IsZero ((translationDomainZ.auxiliaryFunctor E).obj A)) ∧
        IsEmpty (translationDomainZ.auxiliaryFunctor E ≅
          (PointSite.theory (sm := sm) qData k).pushforward
            (Functor.whiskerRight toPtZ typeToCat)) := by
  have : Unique (pt1.obj (op PointSite.point)) := PUnit.instUnique
  obtain ⟨E⟩ := nonempty_stableLift_pointTheory (sm := sm) (P := qData) (k := k) _ _
    (Functor.whiskerRight toPtZ typeToCat) (InfinityCat.isLocalizationAt_derivedOfFibrant _)
  let Z : Set ℤ := Set.Iio 0
  refine ⟨E, exists_not_isZero_colimit E translationDomainZ.exhaustion 0
    ⟨(0 : ℤ), (mem_exhaustion_Z 0 0).2 le_rfl⟩, isEmpty_colimit_iso_pushforward E
      translationDomainZ.exhaustion (Z := Z) (Set.Iio_infinite (0 : ℤ)) fun n => ?_⟩
  exact (Set.finite_Icc (-(n : ℤ)) 0).subset fun (y : ℤ) hy =>
    ⟨(mem_exhaustion_Z n y).1 hy.2, le_of_lt (show y < 0 from hy.1)⟩

end ComplementaryLemmas.IntegerTranslation

namespace ComplementaryLemmas.Monodromic

open CategoryTheory.Pretriangulated DerivedFunctors
open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData

section Thick

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, v} C} {X S : Cᵒᵖ ⥤ Type v} {f : X ⟶ S}
  (a : GmAction P f) {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X, Preadditive (D X)] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)] (T : P.SheafTheory sm D)

/-- The monodromic objects form a thick subcategory.
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem isThick_monodromic : (a.monodromic T).IsThick := by
  have hiso : (a.monodromic T).IsClosedUnderIsomorphisms :=
    ⟨fun e hX Q hQ h => Q.prop_of_iso e (hX Q hQ h)⟩
  exact
    { exists_zero := ⟨_, isZero_zero _, fun Q _ _ => Q.prop_zero⟩
      isStableUnderShiftBy n := ⟨fun X hX Q hQ h => Q.le_shift n X (hX Q hQ h)⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ Q hQ h =>
        Q.ext_of_isTriangulatedClosed₂ T hT (h₁ Q hQ h) (h₃ Q hQ h)
      of_retract := fun r hX Q hQ h => Q.prop_of_retract r (hX Q hQ h) }

/-- Objects pulled back from `X/𝔾_m` are monodromic.
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem monodromic_pullback (B : D a.quotientStack) :
    a.monodromic T ((T.pullback a.quotientMap).obj B) :=
  fun _ _ h => h _ (Functor.obj_mem_essImage _ B)

end Thick

section Localization

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, v} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory (D X)]
  {T : P.SheafTheory sm D} (K : CompactifiableKernels T)

/-- `Re_!` is the pullback along the inverse of an isomorphism `e`. -/
theorem nonempty_lowerShriek_iso_pullback {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (e : X ≅ Y)
    (he : K.IsCompactifiable e.hom) : Nonempty (K.lowerShriek e.hom he ≅ T.pullback e.inv) := by
  have c : e.inv ≫ e.hom = 𝟙 Y ≫ 𝟙 Y := e.inv_hom_id.trans (Category.comp_id _).symm
  have h : IsTwoCartesian e.inv (𝟙 Y) e.hom (𝟙 Y) :=
    TwoFiberProduct.isTwoCartesian_of_comm c fun S => by
      have : (e.hom.app S).toFunctor.IsEquivalence :=
        (Cat.equivOfIso (e.app S)).isEquivalence_functor
      have : ((𝟙 Y : Y ⟶ Y).app S).toFunctor.IsEquivalence := inferInstanceAs (𝟭 _).IsEquivalence
      exact .of_isEquivalence fun {y y'} m => TwoFiberProduct.map_eqToHom
        (congrArg (fun k => (k.app S).toFunctor) c) m
        (congrArg (fun k => (k.app S).toFunctor.obj y) c)
        (congrArg (fun k => (k.app S).toFunctor.obj y') c)
  obtain ⟨b⟩ := K.nonempty_baseChange h he
  obtain ⟨i⟩ := K.nonempty_lowerShriek_id Y
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (T.pullbackId Y).symm ≪≫ b ≪≫
    Functor.isoWhiskerLeft _ i ≪≫ Functor.rightUnitor _⟩

variable [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ] [∀ X, Preadditive (D X)]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  {X S : Cᵒᵖ ⥤ Type v} {f : X ⟶ S} {a : GmAction P f} (d : AttractorRepellerDecomposition a)
  (hp : K.IsCompactifiable (Functor.whiskerRight d.attractorProj typeToCat))

/-- If `𝔾_m` acts trivially on `X`, then `X^0 = X` and `L_{X/S}` is the identity.
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem nonempty_hyperbolicLocalization_iso (hX : Presieve.IsSheaf P.vTopology X)
    (h : a.fixedLocus = ⊤) : Nonempty (d.hyperbolicLocalization a T K hp ≅
      (a.monodromic T).ι ⋙ T.pullback (Functor.whiskerRight a.fixedLocus.ι typeToCat)) := by
  have e : d.attractorProj ≫ d.fixedToAttractor = 𝟙 _ := by
    ext T ⟨⟨x, y⟩, hxy⟩
    refine Subtype.ext (Prod.ext ((hX _ hxy).isSeparatedFor.ext fun T' g hg => ?_) rfl)
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).le hg)
    have h₁ : z.1 = X.map g.op x := congrArg Prod.fst hz
    have h₂ : (d.attrExt i _ 0 z).1 = X.map g.op y.1 := congrArg (fun w => w.2.1) hz
    exact h₂.symm.trans (((d.isAttracting i).2.2.2 _ 0 z (h ▸ trivial)).trans h₁)
  let i : (attractor d).toFunctor ≅ a.fixedLocus.toFunctor :=
    ⟨d.attractorProj, d.fixedToAttractor, e, rfl⟩
  obtain ⟨b⟩ := nonempty_lowerShriek_iso_pullback K
    (Functor.isoWhiskerRight i typeToCat) hp
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ b ≪≫ (T.pullbackComp _ _).symm)⟩

end Localization

section Translation

variable {C : Type v} [SmallCategory C] (P : PerfdData.{v, v, v} C)

/-- Example: the multiplicative group acts on itself by translations. -/
def translation : GmAction P (S := (Functor.const Cᵒᵖ).obj PUnit)
    { app T := TypeCat.ofHom fun _ : (multiplicativeGroup P).obj T => PUnit.unit } where
  act T := inferInstanceAs (MulAction (P.ring.obj T)ˣ (P.ring.obj T)ˣ)
  map_smul f t x := map_mul (Units.map (P.ring.map f).hom.toMonoidHom) t x
  app_smul _ _ _ := rfl

/-- Its quotient map, on points. -/
abbrev quotientPoints : (allPoints C).obj (multiplicativeGroup P ⋙ typeToCat) ⥤
    (allPoints C).obj (translation P).quotientStack :=
  ((allPoints C).map (translation P).quotientMap).toFunctor

/-- Over a final object of the site, the unit becomes initial in the quotient. -/
def isInitialQuotient {T : C} (hT : IsTerminal T) :
    IsInitial ((quotientPoints P).obj (pointOf (1 : (P.ring.obj (op T))ˣ))) :=
  IsInitial.ofUniqueHom
    (fun y => ⟨(hT.from _).op, (uniqueTorsorHom (G := (P.ring.obj y.base)ˣ) _ _).default⟩)
    fun y _ => Grothendieck.ext _ _ (Quiver.Hom.unop_inj (hT.hom_ext _ _))
      ((uniqueTorsorHom (G := (P.ring.obj y.base)ˣ) _ _).instSubsingleton.elim _ _)

end Translation

universe w'

/-- A unipotent local system of rank two on the multiplicative group is monodromic, although it is
not a retract of an object pulled back from the quotient by the translations.
Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem monodromic_circleUnipotent (k : Type) [Field k]
    [∀ X : Cat.{0, 0}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{0} k)] :
    (translation circleSite).monodromic (circleTheory k)
        ((DerivedCategory.singleFunctor _ 0).obj (circleUnipotent k)) ∧
      ∀ N, IsEmpty (Retract ((DerivedCategory.singleFunctor _ 0).obj (circleUnipotent k))
        (((circleTheory k).pullback (translation circleSite).quotientMap).obj N)) :=
  ⟨fun Q _ h => prop_circleUnipotent k (q := quotientPoints circleSite) Q h, fun N =>
    isEmpty_retract_circleUnipotent k (isInitialQuotient circleSite isTerminalOne) N⟩

/-- A local system of rank one on the multiplicative group is not monodromic if its monodromy is not
one. Catalogue: nt-def-hyperbolic-localization-functor. -/
theorem not_monodromic_circleCharacter (k : Type) [Field k]
    [∀ X : Cat.{0, 0}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{0} k)] {a : kˣ} (ha : a ≠ 1) :
    ¬ (translation circleSite).monodromic (localSystemTheory k)
      ((DerivedCategory.singleFunctor _ 0).obj (circleCharacter a)) := fun h => by
  obtain ⟨Q, h₁, h₂, h₃⟩ :=
    exists_isThick_not_circleCharacter k (isInitialQuotient circleSite isTerminalOne) ha
  exact h₃ (h Q h₁ h₂)

end ComplementaryLemmas.Monodromic
