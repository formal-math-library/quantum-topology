import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveSpectrum
import Canon.AlgebraicTopology.Spectrum.Sequential
import Canon.AlgebraicTopology.Spectrum.Diagram.GammaSpace
import Mathlib.Algebra.Category.Grp.Zero

section

open CategoryTheory Limits MonoidalCategory Topology OnePoint Opposite
open FinBasedSet

noncomputable section

universe w v u

namespace TopSpectrum.Sanity

/-- The sphere spectrum `𝕊`, `𝕊ₙ = Sⁿ`, `σ(t, x) = x ∧ t` (`sphereSmash`). -/
def sphereSpectrum : TopSpectrum.{0} where
  X n := sphere n
  cg _ := inferInstance
  wh _ := ⟨fun _ f => (isCompact_range f.continuous).isClosed⟩
  base _ := ∞
  σ n t x := sphereSmash n 1 (x, t)
  kcont_σ n := Continuous.continuousGeneratedBy ((sphereSmash n 1).continuous.comp continuous_swap)
  σ_infty _ x := by cases x <;> rfl
  σ_base _ _ := rfl

/-- The levels `S⁰, S¹, ∗, ∗, …`. -/
def truncLevels : ℕ → TopCat.{0}
  | 0 => TopCat.of (sphere 0)
  | 1 => TopCat.of (sphere 1)
  | _ + 2 => TopCat.of PUnit

/-- `S¹ × S⁰ → S¹`, `(t, x) ↦ x ∧ t`: `t` on the non-base point, `∞` else. -/
def smashZero (t : sphere 1) (x : sphere 0) : sphere 1 := Option.elim x ∞ fun _ => t

/-- `smashZero` is continuous (`S⁰` is discrete). -/
theorem continuous_smashZero : Continuous fun p : sphere 1 × sphere 0 => smashZero p.1 p.2 :=
  have : DiscreteTopology (sphere 0) := by
    have : Finite (sphere 0) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
    infer_instance
  continuous_prod_of_discrete_right.2 fun x => by
    cases x with
    | none => exact continuous_const
    | some _ => exact continuous_id

/-- The topological spectrum `S⁰, S¹, ∗, ∗, …` (the first two levels of `𝕊`), with
`σ₀(t, x) = x ∧ t`. -/
def twoStageTop : TopSpectrum.{0} where
  X n := truncLevels n
  cg
    | 0 => inferInstanceAs (CompactlyGeneratedSpace (sphere 0))
    | 1 => inferInstanceAs (CompactlyGeneratedSpace (sphere 1))
    | _ + 2 => inferInstanceAs (CompactlyGeneratedSpace PUnit)
  wh
    | 0 => show WeakHausdorffSpace (sphere 0) from
        ⟨fun _ f => (isCompact_range f.continuous).isClosed⟩
    | 1 => show WeakHausdorffSpace (sphere 1) from
        ⟨fun _ f => (isCompact_range f.continuous).isClosed⟩
    | _ + 2 => show WeakHausdorffSpace PUnit from
        ⟨fun _ f => (isCompact_range f.continuous).isClosed⟩
  base
    | 0 => (∞ : sphere 0)
    | 1 => (∞ : sphere 1)
    | _ + 2 => PUnit.unit
  σ
    | 0 => smashZero
    | 1 => fun _ _ => PUnit.unit
    | _ + 2 => fun _ _ => PUnit.unit
  kcont_σ
    | 0 => Continuous.continuousGeneratedBy continuous_smashZero
    | 1 => Continuous.continuousGeneratedBy continuous_const
    | _ + 2 => Continuous.continuousGeneratedBy continuous_const
  σ_infty
    | 0, x => by cases x <;> rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  σ_base
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- The truncation `𝕊 → (S⁰, S¹, ∗, ∗, …)`: the identity in levels `0` and `1`, constant above.
It is stated as a `TopSpectrum.Hom`, that is, a morphism `sphereSpectrum ⟶ twoStageTop` of
`instCategory`. -/
def sphereTruncation : TopSpectrum.Hom sphereSpectrum twoStageTop where
  app
    | 0 => ContinuousMap.id (sphere 0)
    | 1 => ContinuousMap.id (sphere 1)
    | _ + 2 => ContinuousMap.const _ PUnit.unit
  base
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  σ
    | 0, t, x => by
      cases x with
      | none => rfl
      | some a => cases t with
        | none => rfl
        | some b =>
          refine congrArg Option.some (funext fun i => ?_)
          show Fin.append a b i = b i
          rw [Fin.append_left_nil] <;> rfl
    | 1, _, _ => rfl
    | _ + 2, _, _ => rfl

open Simplicial

/-- The topological spectrum underlying a symmetric spectrum of spaces (forget the
`Σₙ`-actions, write `σ` with the circle factor first). -/
def ofSymmetric (X : SymmetricSpectrum.{u}) : TopSpectrum.{u} where
  X := X.X
  cg := X.cg
  wh n := ⟨X.wh n⟩
  base := X.base
  σ n t x := X.σ n x t
  kcont_σ n _ f := X.kcont_σ n ((ContinuousMap.prodSwap).comp f)
  σ_infty n x := X.σ_infty n x
  σ_base n t := X.σ_base n t

/-- Every level of a topological spectrum is `T1` (levels are weak Hausdorff, as objects of
`T*`). -/
theorem t1Space_level (X : TopSpectrum.{u}) (n : ℕ) : T1Space (X.X n) :=
  ⟨fun x => by
    have h := (X.wh n).isClosed_range (CompHaus.of (ULift.{u} PUnit)) (ContinuousMap.const _ x)
    have h' : Set.range (fun _ : ULift.{u} PUnit => x) = {x} := Set.range_const
    rw [← h']
    exact h⟩

/-- A levelwise based map `𝕊 → 𝕊` that is the identity in level `0` and constant above is not a
map of spectra: the structure-map square fails at `(t, x) = (0, 0) ∈ S¹ × S⁰`. -/
theorem not_exists_hom_id_zero_const :
    ¬ ∃ f : sphereSpectrum ⟶ sphereSpectrum,
      (∀ x, Hom.app f 0 x = x) ∧ ∀ n x, Hom.app f (n + 1) x = ∞ := by
  rintro ⟨f, h0, h⟩
  let t : sphere 1 := ((0 : Fin 1 → ℝ) : sphere 1)
  let x : sphere 0 := ((0 : Fin 0 → ℝ) : sphere 0)
  exact OnePoint.infty_ne_coe _ ((h 0 _).symm.trans ((Hom.σ f 0 t x).trans
    (congrArg (sphereSpectrum.σ 0 t) (h0 x))))

section Sequential

/-- The circle coordinate `c : I → S¹` (`I/∂I ≅ S¹`) is onto. -/
theorem circleCoord_surjective : Function.Surjective SymmetricSpectrum.circleCoord.1 := by
  intro t
  obtain ⟨q, rfl⟩ := circleHomeomorph.surjective t
  induction q using Quotient.inductionOn with
  | h p =>
    refine ⟨unitInterval.symm (stdSimplexHomeomorphUnitInterval p), ?_⟩
    show circleHomeomorph (Quotient.mk _ _) = _
    rw [unitInterval.symm_symm, Homeomorph.symm_apply_apply]

/-- The circle coordinate identifies exactly the two endpoints of `I`. -/
theorem circleCoord_eq_circleCoord {s s' : unitInterval}
    (h : SymmetricSpectrum.circleCoord.1 s = SymmetricSpectrum.circleCoord.1 s') :
    s = s' ∨ (s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1) := by
  have h' := Quotient.exact (circleHomeomorph.injective h)
  rcases h' with h' | ⟨hs, hs'⟩
  · exact Or.inl (unitInterval.symm_bijective.injective
      (stdSimplexHomeomorphUnitInterval.symm.injective h'))
  · right
    have key : ∀ r : unitInterval, ¬(0 < (stdSimplexHomeomorphUnitInterval.symm
        (unitInterval.symm r)).1 0 ∧ 0 < (stdSimplexHomeomorphUnitInterval.symm
        (unitInterval.symm r)).1 1) → r = 0 ∨ r = 1 := by
      intro r hr
      by_contra hne
      push Not at hne
      refine hr ⟨?_, ?_⟩
      · have : (0 : ℝ) < r := unitInterval.pos_iff_ne_zero.2 hne.1
        show (0 : ℝ) < 1 - (1 - (r : ℝ))
        linarith
      · have : (r : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hne.2
        show (0 : ℝ) < 1 - (r : ℝ)
        linarith
    exact ⟨key s hs, key s' hs'⟩

/-- `id × c : Eₙ × I → Eₙ × S¹` is a quotient map (`c` is a closed map, `I` compact). -/
theorem isQuotientMap_prodMap_circleCoord (Z : Type*) [TopologicalSpace Z] :
    IsQuotientMap ((ContinuousMap.id Z).prodMap SymmetricSpectrum.circleCoord.1) :=
  IsClosedMap.isQuotientMap
    (isProperMap_id.prodMap SymmetricSpectrum.circleCoord.1.continuous.isProperMap).isClosedMap
    ((ContinuousMap.id Z).prodMap SymmetricSpectrum.circleCoord.1).continuous
    (Function.surjective_id.prodMap circleCoord_surjective)

end Sequential

/-- The homotopy groups of the underlying topological spectrum of a symmetric spectrum `X` are
Schwede's naive homotopy groups `π̂_k X` (HSS 3.1.9 is stated uniformly for both). -/
theorem homotopyGroup_ofSymmetric (X : SymmetricSpectrum.{u}) (k : ℤ) :
    (ofSymmetric X).homotopyGroup k = X.naiveHomotopyGroup k :=
  rfl

theorem subsingleton_homotopyGroup {N Z : Type*} [TopologicalSpace Z] [Subsingleton Z] (z : Z) :
    Subsingleton (HomotopyGroup N Z z) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    congrArg (Quotient.mk _) (GenLoop.ext p q fun _ => Subsingleton.elim _ _)⟩

/-- A spectrum whose levels are points has `π_k X = 0` for every `k ∈ ℤ`. -/
theorem isZero_homotopyGroup (X : TopSpectrum.{u}) [∀ n, Subsingleton (X.X n)] (k : ℤ) :
    IsZero (X.homotopyGroup k) := by
  rw [IsZero.iff_id_eq_zero]
  refine colimit.hom_ext fun j => ?_
  have : Subsingleton (Additive (HomotopyGroup (Fin (k.toNat + j + 2))
      (X.X ((-k).toNat + j + 2)) (X.base _))) :=
    subsingleton_homotopyGroup (X.base _)
  exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (Additive (HomotopyGroup
    (Fin (k.toNat + j + 2)) (X.X ((-k).toNat + j + 2)) (X.base _))))).eq_of_src _ _

/-- The spectrum of simplicial sets with every level `Δ[0]`. -/
def pointSpectrum : SSet.Spectrum.{u} where
  X _ := Δ[0]
  base _ := SSet.stdSimplex.isTerminalObj₀.from _
  σ _ := SSet.stdSimplex.isTerminalObj₀.from _
  σ_base _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  σ_boundary _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The topological spectrum with every level a point. -/
def pointTopSpectrum : TopSpectrum.{u} where
  X _ := PUnit
  cg _ := inferInstance
  wh _ := ⟨fun _ f => (isCompact_range f.continuous).isClosed⟩
  base _ := PUnit.unit
  σ _ _ _ := PUnit.unit
  kcont_σ _ := Continuous.continuousGeneratedBy continuous_const
  σ_infty _ _ := rfl
  σ_base _ _ := rfl

/-- Degenerate witness: the realization of the point spectrum (every level `|Δ[0]| ≅ ∗`). -/
def pointRealization : pointSpectrum.{u}.Realization where
  spectrum := pointTopSpectrum
  levelHomeo n :=
    let _ : Subsingleton |pointSpectrum.{u}.X n| :=
      inferInstanceAs (Subsingleton |(Δ[0] : SSet.{u})|)
    { toFun _ := PUnit.unit
      invFun _ := (default : |(Δ[0] : SSet.{u})|)
      left_inv _ := Subsingleton.elim _ _
      right_inv _ := rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  levelHomeo_base _ := rfl
  levelHomeo_σ _ _ := rfl

/-- Every level of a realization of the point spectrum is a point (`|Δ[0]| ≅ Δ⁰`). -/
theorem subsingleton_realization_level (R : pointSpectrum.{u}.Realization) (n : ℕ) :
    Subsingleton (R.spectrum.X n) := by
  have : Subsingleton |pointSpectrum.{u}.X n| := inferInstanceAs (Subsingleton |(Δ[0] : SSet.{u})|)
  exact (R.levelHomeo n).symm.injective.subsingleton

/-- The homotopy groups of the point spectrum of simplicial sets vanish. -/
theorem isZero_realization_homotopyGroup (R : pointSpectrum.{u}.Realization) (k : ℤ) :
    IsZero (R.homotopyGroup k) := by
  have := subsingleton_realization_level R
  exact isZero_homotopyGroup R.spectrum k

/-- An isomorphism in `Sp^N` is a levelwise isomorphism. -/
theorem isIso_app_of_isIso {X Y : SSet.Spectrum.{u}} (f : X ⟶ Y) [IsIso f] (n : ℕ) :
    IsIso (SSet.Spectrum.Hom.app f n) :=
  ⟨⟨SSet.Spectrum.Hom.app (inv f) n,
    congrArg (fun g : X ⟶ X => SSet.Spectrum.Hom.app g n) (IsIso.hom_inv_id f),
    congrArg (fun g : Y ⟶ Y => SSet.Spectrum.Hom.app g n) (IsIso.inv_hom_id f)⟩⟩

/-- A levelwise isomorphism in `Sp^N` is an isomorphism (converse of `isIso_app_of_isIso`). -/
theorem isIso_of_isIso_app {X Y : SSet.Spectrum.{u}} (f : X ⟶ Y)
    [∀ n, IsIso (SSet.Spectrum.Hom.app f n)] : IsIso f :=
  ⟨⟨⟨fun n => inv (SSet.Spectrum.Hom.app f n),
    fun n => (IsIso.comp_inv_eq _).2 (SSet.Spectrum.Hom.base f n).symm,
    fun n => by
      rw [IsIso.comp_inv_eq, Category.assoc, SSet.Spectrum.Hom.σ f n, ← Category.assoc,
        ← comp_whiskerRight, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]⟩,
    SSet.Spectrum.Hom.ext (funext fun n => IsIso.hom_inv_id (SSet.Spectrum.Hom.app f n)),
    SSet.Spectrum.Hom.ext (funext fun n => IsIso.inv_hom_id (SSet.Spectrum.Hom.app f n))⟩⟩

/-- `π_k f` sends the class of `p : (I^{k+n}, ∂) → (Xₙ, ∗)` in `π_k X` to the class of `fₙ ∘ p`. -/
theorem homotopyGroupFunctor_map_ι {X Y : TopSpectrum.{u}} (f : X ⟶ Y) (k : ℤ) (j : ℕ)
    (p : GenLoop (Fin (k.toNat + j + 2)) (X.X ((-k).toNat + j + 2)) (X.base _))
    (q : GenLoop (Fin (k.toNat + j + 2)) (Y.X ((-k).toNat + j + 2)) (Y.base _))
    (hq : ∀ t, q t = Hom.app f _ (p t)) :
    (homotopyGroupFunctor k).map f (colimit.ι (X.homotopyLevels k) j (Additive.ofMul ⟦p⟧)) =
      colimit.ι (Y.homotopyLevels k) j (Additive.ofMul ⟦q⟧) := by
  change (colimit.ι (X.homotopyLevels k) j ≫ colimMap (homotopyLevelsMap f k)) _ = _
  rw [ι_colimMap]
  exact congrArg (colimit.ι (Y.homotopyLevels k) j) (congrArg (fun l => Additive.ofMul
    (Quotient.mk _ l : HomotopyGroup _ _ _)) (GenLoop.ext _ _ fun t => (hq t).symm))

end TopSpectrum.Sanity

namespace CategoryTheory.IsConnectiveCover.Sanity

variable {C : Type u} [Category.{v} C] (π : ℤ → C ⥤ AddCommGrpCat.{w})

/-- If `X` is already `(n-1)`-connected, `𝟙 : X → X` is its connective cover. -/
theorem isConnectiveCover_id {n : ℤ} {X : C} (hX : ∀ k < n, IsZero ((π k).obj X)) :
    IsConnectiveCover π n (𝟙 X) :=
  ⟨hX, fun _ _ => ⟨fun a b h => by simpa using h, fun g => ⟨g, Category.comp_id g⟩⟩⟩

/-- A connective cover `q : X⟨n⟩ → X` of an `(n-1)`-connected `X` is an isomorphism. -/
theorem isIso_of_isConnectiveCover {n : ℤ} {X' X : C} {q : X' ⟶ X}
    (hq : IsConnectiveCover π n q) (hX : ∀ k < n, IsZero ((π k).obj X)) : IsIso q := by
  obtain ⟨g, hg⟩ := (hq.2 X hX).2 (𝟙 X)
  have hg' : g ≫ q = 𝟙 X := hg
  refine ⟨⟨g, (hq.2 X' hq.1).1 ?_, hg'⟩⟩
  show (q ≫ g) ≫ q = 𝟙 X' ≫ q
  rw [Category.assoc, hg', Category.comp_id, Category.id_comp]

/-- Non-instance: if `π_k X ≠ 0` for some `k < n`, then `𝟙 X` is not a connective cover. -/
theorem not_isConnectiveCover_id {n k : ℤ} (hk : k < n) {X : C} (hX : ¬ IsZero ((π k).obj X)) :
    ¬ IsConnectiveCover π n (𝟙 X) :=
  fun h => hX (h.1 k hk)

end CategoryTheory.IsConnectiveCover.Sanity

namespace ReducedGammaObject.Sanity

open Simplicial

/-- The constant functor at the point `Δ[0]` is a Γ-simplicial set. -/
theorem exists_const_stdSimplex_zero :
    ∃ Y : SSet.GammaSpace.{u}, Y.obj = (Functor.const FinBasedSet).obj Δ[0] :=
  ⟨⟨_, ⟨SSet.stdSimplex.isTerminalObj₀⟩⟩, rfl⟩

/-- Non-instance: the constant functor at `Δ[1]` is not a Γ-simplicial set (`Δ[1]` has two
vertices, so it is not a point). -/
theorem not_exists_const_stdSimplex_one :
    ¬ ∃ Y : SSet.GammaSpace.{u}, Y.obj = (Functor.const FinBasedSet).obj Δ[1] := by
  rintro ⟨⟨Y, ⟨h⟩⟩, rfl⟩
  exact absurd (h.hom_ext (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))) (by decide)

/-- A topological space is terminal in `TopCat` iff it has exactly one point. -/
theorem nonempty_isTerminal_iff (T : TopCat.{u}) : Nonempty (IsTerminal T) ↔ Nonempty (Unique T) :=
  ⟨fun ⟨h⟩ => by
    let _ : Unique (TopCat.of PUnit.{u + 1}) := inferInstanceAs (Unique PUnit)
    exact ⟨(TopCat.homeoOfIso (h.uniqueUpToIso TopCat.isTerminalPUnit)).toEquiv.unique⟩,
   fun ⟨_⟩ => ⟨IsTerminal.ofUniqueHom (fun _ => TopCat.ofHom (ContinuousMap.const _ default))
     fun _ _ => by ext; exact Subsingleton.elim _ _⟩⟩

/-- Agreement: Γ-objects in `TopCat` are exactly the Γ-spaces `GammaSpace` (`X(0₊)` one point). -/
theorem exists_topCat_iff (X : FinBasedSet ⥤ TopCat.{u}) :
    (∃ Y : ReducedGammaObject TopCat.{u}, Y.obj = X) ↔ ∃ Y : GammaSpace.{u}, Y.obj = X :=
  ⟨fun ⟨Y, hY⟩ => ⟨⟨X, (nonempty_isTerminal_iff _).1 (hY ▸ Y.property)⟩, rfl⟩,
   fun ⟨Y, hY⟩ => ⟨⟨X, (nonempty_isTerminal_iff _).2 (hY ▸ Y.property)⟩, rfl⟩⟩

/-- A pointed simplicial set is levelwise a subsingleton iff its underlying simplicial
set is terminal. -/
theorem forall_subsingleton_iff_isTerminal (K : PointedSSet.{0}) :
    (∀ q, Subsingleton (K.right.obj q)) ↔ Nonempty (IsTerminal K.right) := by
  constructor
  · intro h
    have : ∀ q, IsIso (K.hom.app q) := fun q =>
      (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, (h q).elim _ _⟩⟩
    have : IsIso K.hom := NatIso.isIso_of_isIso_app _
    exact ⟨CartesianMonoidalCategory.isTerminalTensorUnit.ofIso (asIso K.hom)⟩
  · rintro ⟨h⟩ q
    exact ⟨fun x y => yonedaEquiv.symm.injective (h.hom_ext _ _)⟩

/-- Agreement (objects): the reducedness condition of `GammaSSet` (`Y(0₊)` levelwise a point) is
the terminality of `Y(0₊)` after forgetting the basepoint. -/
theorem forall_subsingleton_iff_isTerminal_forget (Y : FinBasedSet ⥤ PointedSSet.{0}) :
    (∀ q, Subsingleton ((Y.obj (FinBasedSet.plus 0)).right.obj q)) ↔
      Nonempty (IsTerminal ((Y ⋙ Under.forget _).obj (FinBasedSet.plus 0))) :=
  forall_subsingleton_iff_isTerminal _

/-- Agreement: a based functor `Y : Γ → S*` is an F-sset (`GammaSSet`) iff `Y` with basepoints
forgotten is a Γ-simplicial set (`SSet.GammaSpace`). -/
theorem exists_gammaSSet_iff (Y : FinBasedSet ⥤ PointedSSet.{0}) :
    (∃ Z : GammaSSet, Z.obj = Y) ↔ ∃ Z : SSet.GammaSpace.{0}, Z.obj = Y ⋙ Under.forget _ :=
  ⟨fun ⟨Z, hZ⟩ => ⟨⟨_, (forall_subsingleton_iff_isTerminal_forget Y).1 (hZ ▸ Z.property)⟩, rfl⟩,
   fun ⟨Z, hZ⟩ => ⟨⟨Y, (forall_subsingleton_iff_isTerminal_forget Y).2 (hZ ▸ Z.property)⟩, rfl⟩⟩

/-- The functor `GammaSSet ⥤ SSet.GammaSpace.{0}`, `Y ↦ Y ⋙ Under.forget` (basepoints
forgotten). -/
def gammaSSetToGammaSpace : GammaSSet ⥤ SSet.GammaSpace.{0} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
      (Functor.whiskeringRight _ _ _).obj (Under.forget _)) fun Y =>
    (forall_subsingleton_iff_isTerminal_forget Y.obj).1 Y.property

/-- A natural transformation between F-ssets with basepoints forgotten preserves the
basepoints (they are the images of the point `Y(0₊)`). -/
theorem hom_comp_app (Y Y' : GammaSSet) (α : Y.obj ⋙ Under.forget _ ⟶ Y'.obj ⋙ Under.forget _)
    (A : FinBasedSet) : (Y.obj.obj A).hom ≫ α.app A = (Y'.obj.obj A).hom := by
  have h' : IsTerminal ((Y'.obj.obj (FinBasedSet.plus 0)).right) :=
    ((forall_subsingleton_iff_isTerminal _).1 Y'.property).some
  have nat : (Y.obj.map (FinBasedSet.fromZero A)).right ≫ α.app A =
      α.app _ ≫ (Y'.obj.map (FinBasedSet.fromZero A)).right :=
    α.naturality (FinBasedSet.fromZero A)
  have t : (Y.obj.obj (FinBasedSet.plus 0)).hom ≫ α.app _ =
      (Y'.obj.obj (FinBasedSet.plus 0)).hom :=
    h'.hom_ext _ _
  have w := Under.w (Y.obj.map (FinBasedSet.fromZero A))
  have w' := Under.w (Y'.obj.map (FinBasedSet.fromZero A))
  have key : ∀ {P₀ P Q₀ Q : SSet.{0}} (p : 𝟙_ _ ⟶ P₀) (q : 𝟙_ _ ⟶ Q₀) (f : P₀ ⟶ P)
      (g : Q₀ ⟶ Q) (a₀ : P₀ ⟶ Q₀) (a : P ⟶ Q), f ≫ a = a₀ ≫ g → p ≫ a₀ = q →
        (p ≫ f) ≫ a = q ≫ g := by
    intro _ _ _ _ p q f g a₀ a h₁ h₂
    rw [Category.assoc, h₁, ← Category.assoc, h₂]
  rw [← w, ← w']
  exact key _ _ _ _ _ _ nat t

instance : gammaSSetToGammaSpace.Faithful where
  map_injective h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A =>
    Under.UnderMorphism.ext (congrArg (fun φ => φ.hom.app A) h)))

instance : gammaSSetToGammaSpace.Full where
  map_surjective {Y Y'} α := ⟨ObjectProperty.homMk
    { app A := Under.homMk (α.hom.app A) (hom_comp_app Y Y' α.hom A)
      naturality _ _ g := Under.UnderMorphism.ext (α.hom.naturality g) }, rfl⟩

instance : gammaSSetToGammaSpace.EssSurj where
  mem_essImage X := by
    have h : IsTerminal (X.obj.obj (FinBasedSet.plus 0)) := X.property.some
    let Y : FinBasedSet ⥤ PointedSSet.{0} := X.obj.toUnder (𝟙_ SSet.{0})
      (fun A => h.from _ ≫ X.obj.map (FinBasedSet.fromZero A)) fun {A B} g => by
        rw [Category.assoc, ← X.obj.map_comp]
        congr 2
        refine ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun a => ?_))
        obtain rfl : a = none := Subsingleton.elim (α := Option (Fin 0)) _ _
        exact g.hom.map_point
    exact ⟨⟨Y, (forall_subsingleton_iff_isTerminal _).2 ⟨h⟩⟩,
      ⟨ObjectProperty.isoMk _ (Iso.refl _)⟩⟩

instance : gammaSSetToGammaSpace.IsEquivalence where

/-- Agreement: forgetting basepoints is an equivalence from the library's F-ssets `GammaSSet`
(MMSS (19.7), pointed values, `Y(0₊)` levelwise a point) to the Γ-simplicial sets
`SSet.GammaSpace.{0}` (Schwede §7.4). -/
theorem isEquivalence_gammaSSetToGammaSpace : gammaSSetToGammaSpace.IsEquivalence :=
  inferInstance

end ReducedGammaObject.Sanity

end
end
