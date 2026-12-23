import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Canon.AlgebraicTopology.Spectrum.SmashProduct.Sanity
import Canon.AlgebraicTopology.Spectrum.SpaceAction.SanityTopLevel
import Canon.Lemmas.SphereCells.Cofiber
import Canon.Lemmas.SphereCells.Levels
import Canon.Lemmas.Spectrum.SmashWithSpaceValues
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Tests for smash products and function spectra with a space
-/

universe u u' v w w'

open CategoryTheory OnePoint Module Topology

namespace CoordinateFree.Sanity

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- `ℝ⁰` is a point. -/
instance instSubsingletonEuclideanSpaceFinZero : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  ⟨fun _ _ => WithLp.ofLp_injective 2 (funext fun i : Fin 0 => i.elim0)⟩

/-- `S⁰` is finite. -/
instance instFiniteSphereZero : Finite (Sphere 0) :=
  inferInstanceAs (Finite (Option (EuclideanSpace ℝ (Fin 0))))

/-- The non-base point of `S⁰`. -/
def sphereZeroPt : Sphere 0 := OnePoint.some 0

theorem sphereZero_cases (x : Sphere 0) : x = ∞ ∨ x = sphereZeroPt := by
  induction x using OnePoint.rec with
  | infty => exact .inl rfl
  | coe v => exact .inr (congrArg OnePoint.some (Subsingleton.elim v 0))

/-- Postcomposition of `g : (E ∧ X)_pre → Y` with `f : Y → Z`. -/
def spaceSmashComp {A : IndexingSet U} {E : Prespectrum.{u, w} A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} {Y Z : Prespectrum.{u, w'} A} (g : SpacePairingHom E x₀ Y)
    (f : Y ⟶ Z) : SpacePairingHom E x₀ Z where
  map V := (f.map V).comp (g.map V)
  map_base_left V x := by simp [g.map_base_left, f.map_base]
  map_base_right V e := by simp [g.map_base_right, f.map_base]
  map_structureMap V W h p x := by
    simp only [ContinuousMap.comp_apply, g.map_structureMap, f.map_structureMap]

/-- Smashing with a one-point space gives an initial spectrum (`E ∧ * = *`). -/
theorem SmashWithSpace.subsingleton_hom_of_subsingleton {A : IndexingSet U} {E : Spectrum.{u, w} A}
    {X : Type v} [TopologicalSpace X] [Subsingleton X] {x₀ : X} (P : SmashWithSpace E x₀)
    (Y : Spectrum.{u, max w v} A) : Subsingleton (P.spectrum ⟶ Y) := by
  refine ⟨fun f₁ f₂ => ?_⟩
  obtain ⟨f, -, hf⟩ := P.universal Y (spaceSmashComp P.unit f₁.hom)
  refine (hf f₁ fun V => rfl).trans (hf f₂ fun V => ?_).symm
  ext ⟨e, x⟩
  rw [Subsingleton.elim x x₀]
  simp [spaceSmashComp, P.unit.map_base_right, f₁.hom.map_base, f₂.hom.map_base]

/-- A pairing `(E ∧ X)_pre → Y` with `X` a one-point space is constant at the base points: on the
level of pairings, `E ∧ * = *`. -/
theorem SpacePairingHom.map_eq_base_of_subsingleton {A : IndexingSet U} {E : Prespectrum.{u, w} A}
    {X : Type v} [TopologicalSpace X] [Subsingleton X] {x₀ : X} {Y : Prespectrum.{u, w'} A}
    (g : SpacePairingHom E x₀ Y) (V : A) (p : E.space V × X) : g.map V p = Y.base V :=
  (congrArg (fun x => g.map V (p.1, x)) (Subsingleton.elim p.2 x₀)).trans (g.map_base_right V p.1)

/-- The map `E_V ∧ S⁰ → E_V`, `(e, ∞) ↦ *`, `(e, x) ↦ e` otherwise. -/
def sphereZeroSmashUnit {A : IndexingSet U} (E : Prespectrum.{u, w} A) :
    SpacePairingHom E (∞ : Sphere 0) E where
  map V := ⟨fun p => p.2.elim (E.base V) fun _ => p.1,
    continuous_prod_of_discrete_right.2 fun x => by
      induction x using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  map_base_left V x := by induction x using OnePoint.rec <;> rfl
  map_base_right V e := rfl
  map_structureMap V W h p x := by
    induction x using OnePoint.rec with
    | infty => exact (E.structureMap_base V W h p.2).symm
    | coe _ => rfl

/-- `S⁰ ∧ S⁰ ≅ S⁰`, for every spectrum: `E` with `(e, x) ↦ e` is `E ∧ S⁰`. -/
theorem spaceSmash_sphereZero_universal {A : IndexingSet U} (E Y : Spectrum.{u, w} A)
    (g : SpacePairingHom E.obj (∞ : Sphere 0) Y.obj) :
    ∃! f : E ⟶ Y, ∀ V, (f.hom.map V).comp ((sphereZeroSmashUnit E.obj).map V) = g.map V := by
  refine ⟨ObjectProperty.homMk (⟨fun V => (g.map V).comp
      ⟨fun e => (e, sphereZeroPt), continuous_id.prodMk continuous_const⟩,
      fun V => g.map_base_left V _, fun V W h p => g.map_structureMap V W h p _⟩ :
        Prespectrum.Hom E.obj Y.obj), fun V => ?_, fun f hf => ?_⟩
  · ext ⟨e, x⟩
    rcases sphereZero_cases x with rfl | rfl
    · exact (g.map_base_left V _).trans (g.map_base_right V e).symm
    · rfl
  · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun e => ?_))
    exact DFunLike.congr_fun (hf V) (e, sphereZeroPt)

/-- `E ∧ S⁰ ≅ E` for every `P : SmashWithSpace E S⁰` (in particular `S ∧ S⁰ ≅ S`). -/
theorem SmashWithSpace.nonempty_iso_sphereZero {A : IndexingSet U} {E : Spectrum.{u, w} A}
    (P : SmashWithSpace E (∞ : Sphere 0)) : Nonempty (P.spectrum ≅ E) := by
  obtain ⟨f, hf, -⟩ := P.universal E (sphereZeroSmashUnit E.obj)
  obtain ⟨k, hk, -⟩ := spaceSmash_sphereZero_universal E P.spectrum P.unit
  refine ⟨⟨f, k, ?_, ?_⟩⟩
  · obtain ⟨i, -, hiu⟩ := P.universal P.spectrum P.unit
    refine (hiu _ fun V => ?_).trans (hiu _ fun V => rfl).symm
    show (k.hom.map V).comp ((f.hom.map V).comp (P.unit.map V)) = _
    rw [hf V, hk V]
  · obtain ⟨i, -, hiu⟩ := spaceSmash_sphereZero_universal E E (sphereZeroSmashUnit E.obj)
    refine (hiu _ fun V => ?_).trans (hiu _ fun V => rfl).symm
    show (f.hom.map V).comp ((k.hom.map V).comp ((sphereZeroSmashUnit E.obj).map V)) = _
    rw [hk V, hf V]

/-- The function spectrum of a one-point space is terminal (`F(*, E) = *`). -/
theorem function_subsingleton_hom_of_subsingleton {A : IndexingSet U} (E : Prespectrum.{u, w} A)
    {X : Type v} [TopologicalSpace X] [Subsingleton X] (x₀ : X)
    (Y : Prespectrum.{u, max v w} A) : Subsingleton (Y ⟶ E.function x₀) :=
  ⟨fun f₁ f₂ => Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun y =>
    Subtype.ext (ContinuousMap.ext fun x => by
      rw [Subsingleton.elim x x₀]
      exact (f₁.map V y).2.trans (f₂.map V y).2.symm))⟩

/-- `F(S⁰, E) ≅ E` as prespectra, by evaluation at the non-base point. -/
theorem function_sphereZero_iso {A : IndexingSet U} (E : Prespectrum.{u, w} A) :
    Nonempty (E.function (∞ : Sphere 0) ≅ E) :=
  ⟨{ hom := ⟨fun V => ⟨fun f => f.1 sphereZeroPt,
          (continuous_eval_const sphereZeroPt).comp continuous_subtype_val⟩,
        fun _ => rfl, fun _ _ _ _ => rfl⟩
     inv := ⟨fun V => ⟨fun e => ⟨⟨fun x => x.elim (E.base V) fun _ => e,
          continuous_of_discreteTopology⟩, rfl⟩,
          (ContinuousMap.continuous_of_continuous_uncurry _
            (continuous_prod_of_discrete_right.2 fun x => by
              induction x using OnePoint.rec with
              | infty => exact continuous_const
              | coe _ => exact continuous_id)).subtype_mk _⟩,
        fun V => Subtype.ext (ContinuousMap.ext fun x => by
          induction x using OnePoint.rec <;> rfl),
        fun V W h p => Subtype.ext (ContinuousMap.ext fun x => by
          induction x using OnePoint.rec with
          | infty => exact (E.structureMap_base V W h p.2).symm
          | coe _ => rfl)⟩
     hom_inv_id := Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun f =>
        Subtype.ext (ContinuousMap.ext fun x => by
          induction x using OnePoint.rec with
          | infty => exact f.2.symm
          | coe v => exact congrArg f.1 (congrArg OnePoint.some (Subsingleton.elim 0 v))))
     inv_hom_id := Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl) }⟩

/-- Postcomposition of `g : (Σ^∞_V X)_pre → Y` with `f : Y → Z`. -/
def shiftDesuspensionComp {A : IndexingSet U} {V : A} {X : Type v} [TopologicalSpace X]
    {x₀ : X} {Y Z : Prespectrum.{u, w} A} (g : ShiftDesuspensionHom V x₀ Y) (f : Y ⟶ Z) :
    ShiftDesuspensionHom V x₀ Z where
  map W h := (f.map W).comp (g.map W h)
  map_infty W h x := by simp [g.map_infty, f.map_base]
  map_base W h p := by simp [g.map_base, f.map_base]
  map_structureMap W W' h h' p a x :=
    (congrArg (f.map W') (g.map_structureMap W W' h h' p a x)).trans (f.map_structureMap W W' h' _)

/-- The map `(Σ^∞_V X)_pre → Y` of a based map `φ : X → Y_V`: `g_W(p, x) = i_{V,W}(φ x, p)`. -/
def shiftDesuspensionOfMap {A : IndexingSet U} (Y : Prespectrum.{u, w} A) (V : A) {X : Type v}
    [TopologicalSpace X] {x₀ : X} (φ : ContinuousMap.BasedMap x₀ (Y.base V)) :
    ShiftDesuspensionHom V x₀ Y where
  map W h := ⟨fun p => Y.structureMap V W h (φ.1 p.2, p.1),
    (Y.structureMap V W h).continuous.comp
      ((φ.1.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  map_infty W h x := Y.structureMap_infty V W h _
  map_base W h p := by
    show Y.structureMap V W h (φ.1 x₀, p) = Y.base W
    rw [φ.2]; exact Y.structureMap_base V W h p
  map_structureMap W W' h h' p a x := (Y.structureMap_trans V W W' h h' (φ.1 x) p a).symm

/-- A map `(Σ^∞_V X)_pre → Y` is determined by `x ↦ g_V(0, x)` (`0` the non-base point of
`S^{V-V} = S⁰`). -/
theorem ShiftDesuspensionHom.ext_level {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} {Y : Prespectrum.{u, w} A} {g₁ g₂ : ShiftDesuspensionHom V x₀ Y}
    (h : ∀ x, g₁.map V le_rfl (OnePoint.some 0, x) = g₂.map V le_rfl (OnePoint.some 0, x)) :
    g₁ = g₂ := by
  ext W hW ⟨p, x⟩
  induction p using OnePoint.rec with
  | infty => rw [g₁.map_infty, g₂.map_infty]
  | coe p =>
    have key : ∀ g : ShiftDesuspensionHom V x₀ Y, g.map W hW (OnePoint.some p, x) =
        Y.structureMap V W hW (g.map V le_rfl (OnePoint.some 0, x), OnePoint.some p) := fun g => by
      convert g.map_structureMap V W le_rfl hW 0 p x using 4
      exact Subtype.ext (zero_add p.1).symm
    rw [key g₁, key g₂, h]

/-- `Σ^∞_V` is left adjoint to `Y ↦ Y_V`: `SA(Σ^∞_V X, Y) ≃ map_*(X, Y_V)`, `f ↦ f_V ∘ η_V(0, -)`.
At `V = 0` this is the universal property `SA(Σ^∞X, Y) ≃ map_*(X, Y_0)` of `Σ^∞ X`. -/
theorem ShiftDesuspension.bijective_eval {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} (E : ShiftDesuspension.{u, v, w} V x₀) (Y : Spectrum.{u, w} A) :
    Function.Bijective fun f : E.spectrum ⟶ Y =>
      (⟨(f.hom.map V).comp ((E.unit.map V le_rfl).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩),
        by simp [E.unit.map_base, f.hom.map_base]⟩ : ContinuousMap.BasedMap x₀ (Y.obj.base V)) := by
  constructor
  · intro f₁ f₂ hf
    have e : shiftDesuspensionComp E.unit f₁.hom = shiftDesuspensionComp E.unit f₂.hom :=
      ShiftDesuspensionHom.ext_level fun x => DFunLike.congr_fun (congrArg Subtype.val hf) x
    obtain ⟨f, -, huniq⟩ := E.universal Y (shiftDesuspensionComp E.unit f₁.hom)
    exact (huniq f₁ fun W h => rfl).trans (huniq f₂ fun W h => by rw [e]; rfl).symm
  · intro φ
    obtain ⟨f, hf, -⟩ := E.universal Y (shiftDesuspensionOfMap Y.obj V φ)
    exact ⟨f, Subtype.ext (ContinuousMap.ext fun x =>
      (DFunLike.congr_fun (hf V le_rfl) (OnePoint.some 0, x)).trans
        (Y.obj.structureMap_self V (φ.1 x)))⟩

/-- `S⁰` is `Σ^∞` of the two-point space `S⁰`. -/
theorem intSphereSpectrum_zero (A : IndexingSet U) :
    IntSphereSpectrum.{u, w} A 0 = SuspensionSpectrum.{u, 0, w} A (∞ : Sphere 0) ∧
      Nat.card (Sphere 0) = 2 := by
  refine ⟨rfl, ?_⟩
  change Nat.card (Option (EuclideanSpace ℝ (Fin 0))) = 2
  rw [Finite.card_option, Nat.card_of_subsingleton (0 : EuclideanSpace ℝ (Fin 0))]

/-- `Sphere q` is the round `q`-sphere: `S^q = ℝ^q ∪ {∞}` is homeomorphic to the unit sphere of
`ℝ^{q+1}`, for every `q`. -/
theorem sphere_homeomorph_sphere (q : ℕ) :
    Nonempty (Sphere q ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp)⟩

/-- Two models of the sphere spectrum `Sⁿ`, `n ∈ ℤ`, are isomorphic: for `n < 0` neither the level nor
the sphere that is desuspended there matters. -/
theorem IntSphereSpectrum.nonempty_iso {A : IndexingSet U} :
    ∀ {n : ℤ} (S S' : IntSphereSpectrum.{u, w} A n), Nonempty (S.spectrum ≅ S'.spectrum)
  | .ofNat _, S, S' => (SuspensionSpectrum.existsUnique_iso A S S').exists.nonempty
  | .negSucc q, ⟨⟨(V, k), hV⟩, P⟩, ⟨⟨(V', k'), hV'⟩, P'⟩ => by
    have h : finrank ℝ V.1 = q + 1 + k := hV
    have h' : finrank ℝ V'.1 = q + 1 + k' := hV'
    exact P.isFreeAt.nonempty_iso_of_finrank_eq (by simp only; omega) P'.isFreeAt

/-- `S^{-(q+1)}` corepresents the `V`-th space at every level `V` of dimension `q + 1`: for one point
`x` of `(S^{-(q+1)})_V` and every spectrum `Y`, `f ↦ f_V(x)` is a bijection
`SA(S^{-(q+1)}, Y) ≃ Y_V`. -/
theorem IntSphereSpectrum.exists_bijective_eval_negSucc {A : IndexingSet U} {q : ℕ}
    (S : IntSphereSpectrum.{u, w} A (Int.negSucc q)) (V : A) (hV : finrank ℝ V.1 = q + 1) :
    ∃ x : S.spectrum.obj.space V, ∀ Y : Spectrum.{u, w} A,
      Function.Bijective fun f : S.spectrum ⟶ Y => f.hom.map V x := by
  obtain ⟨⟨⟨V', k⟩, hV'⟩, P⟩ := S
  have := A.finiteDimensional_of_mem V.1 V.2
  have := A.finiteDimensional_of_mem V'.1 V'.2
  obtain ⟨W, hW, hle⟩ := A.exists_le (V.1 ⊔ V'.1) inferInstance
  have := A.finiteDimensional_of_mem W hW
  have hd := Submodule.finrank_mono (le_sup_left.trans hle)
  simp only at hV'
  obtain ⟨_, h⟩ := P.isFreeAt.exists_of_le (W := ⟨W, hW⟩) (m := finrank ℝ W - finrank ℝ V.1)
    (le_sup_right.trans hle) (by simp only; omega)
  exact h.exists_bijective_eval (le_sup_left.trans hle) (by simp only; omega)

/-- The map `(Σ^∞_V S⁰)_pre → Y` of `g : S^{-V}_pre → Y`: `(p, ∞) ↦ *`, `(p, x) ↦ g_W(p)`. -/
def shiftDesuspensionHomOfSphereHom {A : IndexingSet U} {V : A} {Y : Prespectrum.{u, w} A}
    (g : SphereHom V Y) : ShiftDesuspensionHom V (∞ : Sphere 0) Y where
  map W h := ⟨fun p => p.2.elim (Y.base W) fun _ => g.map W h p.1,
    continuous_prod_of_discrete_right.2 fun x => by
      induction x using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact (g.map W h).continuous⟩
  map_infty W h x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe _ => exact g.map_infty W h
  map_base W h p := rfl
  map_structureMap W W' h h' p a x := by
    induction x using OnePoint.rec with
    | infty => exact (Y.structureMap_base W W' h' _).symm
    | coe _ => exact g.map_structureMap W W' h h' p a

/-- The map `S^{-V}_pre → Y` of `g : (Σ^∞_V S⁰)_pre → Y`: `p ↦ g_W(p, pt)`. -/
def sphereHomOfShiftDesuspensionHom {A : IndexingSet U} {V : A} {Y : Prespectrum.{u, w} A}
    (g : ShiftDesuspensionHom V (∞ : Sphere 0) Y) : SphereHom V Y where
  map W h := (g.map W h).comp ⟨fun p => (p, sphereZeroPt), continuous_id.prodMk continuous_const⟩
  map_infty W h := g.map_infty W h sphereZeroPt
  map_structureMap W W' h h' p a := g.map_structureMap W W' h h' p a sphereZeroPt

/-- The library's `S^{-V}` is the shift desuspension of `S⁰` at `V`. -/
def SphereSpectrum.shiftDesuspension {A : IndexingSet U} {V : A} (T : SphereSpectrum.{u, w} V) :
    ShiftDesuspension.{u, 0, w} V (∞ : Sphere 0) where
  spectrum := T.spectrum
  unit := shiftDesuspensionHomOfSphereHom T.unit
  universal Y g := by
    obtain ⟨f, hf, hu⟩ := T.universal Y (sphereHomOfShiftDesuspensionHom g)
    refine ⟨f, fun W h => ContinuousMap.ext fun q => ?_, fun f' hf' => hu f' fun W h =>
      ContinuousMap.ext fun p => DFunLike.congr_fun (hf' W h) (p, sphereZeroPt)⟩
    obtain ⟨p, x⟩ := q
    rcases sphereZero_cases x with rfl | rfl
    · exact (f.hom.map_base W).trans (g.map_base W h p).symm
    · exact DFunLike.congr_fun (hf W h) p

/-- `S^{-(q+1)}` agrees with the library's `S^{-V}` at every `(q+1)`-dimensional level `V`. -/
theorem IntSphereSpectrum.nonempty_iso_sphereSpectrum {A : IndexingSet U} {q : ℕ}
    (S : IntSphereSpectrum.{u, w} A (Int.negSucc q)) {V : A} (hV : finrank ℝ V.1 = q + 1)
    (T : SphereSpectrum.{u, w} V) : Nonempty (S.spectrum ≅ T.spectrum) :=
  IntSphereSpectrum.nonempty_iso S
    (⟨⟨(V, 0), hV⟩, SphereSpectrum.shiftDesuspension T⟩ :
      IntSphereSpectrum.{u, w} A (Int.negSucc q))

/-- The level `0` of the indexing set `U`. -/
abbrev levelZero : (IndexingSet.univ (U := U)) :=
  ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ U))⟩

theorem mem_levelZero_orthogonal (x : U) : x ∈ (levelZero (U := U)).1ᗮ :=
  (Submodule.mem_orthogonal _ _).2 fun y hy => by
    rw [(Submodule.mem_bot ℝ).1 hy, inner_zero_left]

/-- Postcomposition of `g : Σ^∞_pre X → Y` with `f : Y → Z`. -/
def suspensionHomComp {A : IndexingSet U} {X : Type v} [TopologicalSpace X] {x₀ : X}
    {Y Z : Prespectrum.{u, w} A} (g : SuspensionHom x₀ Y) (f : Y ⟶ Z) : SuspensionHom x₀ Z where
  map V := (f.map V).comp (g.map V)
  map_infty V x := by simp [g.map_infty, f.map_base]
  map_base V p := by simp [g.map_base, f.map_base]
  map_structureMap V W h v a x :=
    (congrArg (f.map W) (g.map_structureMap V W h v a x)).trans (f.map_structureMap V W h _)

/-- `S` is generated by one point: a map out of `S` is determined by the image of the non-base
point of `S⁰` at level `0`. -/
theorem ZeroSphereSpectrum.hom_ext (E : ZeroSphereSpectrum.{u, w} (IndexingSet.univ (U := U)))
    {Y : Spectrum.{u, w} (IndexingSet.univ (U := U))} {f₁ f₂ : E.spectrum ⟶ Y}
    (h : f₁.hom.map levelZero (E.unit.map levelZero (OnePoint.some 0, sphereZeroPt)) =
      f₂.hom.map levelZero (E.unit.map levelZero (OnePoint.some 0, sphereZeroPt))) :
    f₁ = f₂ := by
  change SuspensionSpectrum.spectrum E ⟶ Y at f₁ f₂
  obtain ⟨f, -, hf⟩ := E.universal Y (suspensionHomComp E.unit f₁.hom)
  refine (hf f₁ fun V => rfl).trans (hf f₂ fun V => ContinuousMap.ext fun q => ?_).symm
  obtain ⟨p, x⟩ := q
  show f₂.hom.map V (E.unit.map V (p, x)) = f₁.hom.map V (E.unit.map V (p, x))
  rcases sphereZero_cases x with rfl | rfl
  · rw [E.unit.map_base, f₁.hom.map_base, f₂.hom.map_base]
  · induction p using OnePoint.rec with
    | infty => rw [E.unit.map_infty, f₁.hom.map_base, f₂.hom.map_base]
    | coe v =>
      have key : E.unit.map V (OnePoint.some v, sphereZeroPt) =
          (SuspensionSpectrum.spectrum E).obj.structureMap levelZero V bot_le
            (E.unit.map levelZero (OnePoint.some 0, sphereZeroPt),
              OnePoint.some ⟨v.1, v.2, mem_levelZero_orthogonal v.1⟩) := by
        convert E.unit.map_structureMap levelZero V bot_le 0
          ⟨v.1, v.2, mem_levelZero_orthogonal v.1⟩ sphereZeroPt using 4
        exact Subtype.ext (zero_add v.1).symm
      rw [key, f₁.hom.map_structureMap, f₂.hom.map_structureMap]
      exact congrArg (fun z => Y.obj.structureMap levelZero V bot_le (z, _)) h.symm

/-- `S` is freely generated by one point at level `0`: every `y ∈ Y_0` is `f_0(η_0(0, pt))` for
some `f : S → Y`. With `ZeroSphereSpectrum.hom_ext`, `f ↦ f_0(η_0(0, pt))` is `SA(S, Y) ≃ Y_0`. -/
theorem ZeroSphereSpectrum.exists_hom (E : ZeroSphereSpectrum.{u, w} (IndexingSet.univ (U := U)))
    {Y : Spectrum.{u, w} (IndexingSet.univ (U := U))} (y : Y.obj.space levelZero) :
    ∃ f : E.spectrum ⟶ Y,
      f.hom.map levelZero (E.unit.map levelZero (OnePoint.some 0, sphereZeroPt)) = y := by
  change ∃ f : SuspensionSpectrum.spectrum E ⟶ Y, _
  let e : ∀ V : (IndexingSet.univ (U := U)), OnePoint ↥V.1 → OnePoint ↥(V.1 ⊓ levelZero.1ᗮ) :=
    fun V => OnePoint.map fun v => ⟨v.1, v.2, mem_levelZero_orthogonal v.1⟩
  have he : ∀ V, Continuous (e V) := fun V =>
    (Homeomorph.setCongr (Set.ext fun v => ⟨fun hv => ⟨hv, mem_levelZero_orthogonal v⟩,
      fun hv => hv.1⟩ : (V.1 : Set U) = ((V.1 ⊓ levelZero.1ᗮ : Submodule ℝ U) : Set U))
      ).onePointCongr.continuous
  let φ : Sphere 0 → Y.obj.space levelZero := fun x => x.elim (Y.obj.base levelZero) fun _ => y
  let g : SuspensionHom (∞ : Sphere 0) Y.obj :=
    { map := fun V => ⟨fun p => Y.obj.structureMap levelZero V bot_le (φ p.2, e V p.1),
        (Y.obj.structureMap levelZero V bot_le).continuous.comp
          (((continuous_of_discreteTopology (f := φ)).comp continuous_snd).prodMk
            ((he V).comp continuous_fst))⟩
      map_infty := fun V x => Y.obj.structureMap_infty _ _ _ _
      map_base := fun V v => Y.obj.structureMap_base _ _ _ _
      map_structureMap := fun V W h v a x =>
        (Y.obj.structureMap_trans levelZero V W bot_le h (φ x)
          ⟨v.1, v.2, mem_levelZero_orthogonal v.1⟩ a).symm }
  obtain ⟨f, hf, -⟩ := E.universal Y g
  exact ⟨f, (DFunLike.congr_fun (hf levelZero) (OnePoint.some 0, sphereZeroPt)).trans
    (Y.obj.structureMap_self levelZero y)⟩

/-- `Σ^∞X` on `U` is left adjoint to `Y ↦ Y_0`: `f ↦ (x ↦ f_0(η_0(0, x)))` is a bijection
`SA(Σ^∞X, Y) ≃ map_*(X, Y_0)`. -/
theorem SuspensionSpectrum.bijective_evalZero {X : Type v} [TopologicalSpace X] {x₀ : X}
    (E : SuspensionSpectrum.{u, v, w} (IndexingSet.univ (U := U)) x₀)
    (Y : Spectrum.{u, w} (IndexingSet.univ (U := U))) :
    Function.Bijective fun f : E.spectrum ⟶ Y =>
      (⟨(f.hom.map levelZero).comp ((E.unit.map levelZero).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩),
        by simp [E.unit.map_base, f.hom.map_base]⟩ :
        ContinuousMap.BasedMap x₀ (Y.obj.base levelZero)) := by
  constructor
  · intro f₁ f₂ hf
    have h : ∀ x, f₁.hom.map levelZero (E.unit.map levelZero (OnePoint.some 0, x)) =
        f₂.hom.map levelZero (E.unit.map levelZero (OnePoint.some 0, x)) := fun x =>
      DFunLike.congr_fun (congrArg Subtype.val hf) x
    obtain ⟨f, -, hfu⟩ := E.universal Y (suspensionHomComp E.unit f₁.hom)
    refine (hfu f₁ fun V => rfl).trans (hfu f₂ fun V => ContinuousMap.ext fun q => ?_).symm
    obtain ⟨p, x⟩ := q
    show f₂.hom.map V (E.unit.map V (p, x)) = f₁.hom.map V (E.unit.map V (p, x))
    induction p using OnePoint.rec with
    | infty => rw [E.unit.map_infty, f₁.hom.map_base, f₂.hom.map_base]
    | coe v =>
      have key : E.unit.map V (OnePoint.some v, x) =
          E.spectrum.obj.structureMap levelZero V bot_le
            (E.unit.map levelZero (OnePoint.some 0, x),
              OnePoint.some ⟨v.1, v.2, mem_levelZero_orthogonal v.1⟩) := by
        convert E.unit.map_structureMap levelZero V bot_le 0
          ⟨v.1, v.2, mem_levelZero_orthogonal v.1⟩ x using 4
        exact Subtype.ext (zero_add v.1).symm
      rw [key, f₁.hom.map_structureMap, f₂.hom.map_structureMap]
      exact congrArg (fun z => Y.obj.structureMap levelZero V bot_le (z, _)) (h x).symm
  · intro φ
    let e : ∀ V : (IndexingSet.univ (U := U)), OnePoint ↥V.1 → OnePoint ↥(V.1 ⊓ levelZero.1ᗮ) :=
      fun V => OnePoint.map fun v => ⟨v.1, v.2, mem_levelZero_orthogonal v.1⟩
    have he : ∀ V, Continuous (e V) := fun V =>
      (Homeomorph.setCongr (Set.ext fun v => ⟨fun hv => ⟨hv, mem_levelZero_orthogonal v⟩,
        fun hv => hv.1⟩ : (V.1 : Set U) = ((V.1 ⊓ levelZero.1ᗮ : Submodule ℝ U) : Set U))
        ).onePointCongr.continuous
    let g : SuspensionHom x₀ Y.obj :=
      { map := fun V => ⟨fun p => Y.obj.structureMap levelZero V bot_le (φ.1 p.2, e V p.1),
          (Y.obj.structureMap levelZero V bot_le).continuous.comp
            ((φ.1.continuous.comp continuous_snd).prodMk ((he V).comp continuous_fst))⟩
        map_infty := fun V x => Y.obj.structureMap_infty _ _ _ _
        map_base := fun V v => by
          show Y.obj.structureMap levelZero V bot_le (φ.1 x₀, e V v) = _
          rw [φ.2]; exact Y.obj.structureMap_base _ _ _ _
        map_structureMap := fun V W h v a x =>
          (Y.obj.structureMap_trans levelZero V W bot_le h (φ.1 x)
            ⟨v.1, v.2, mem_levelZero_orthogonal v.1⟩ a).symm }
    obtain ⟨f, hf, -⟩ := E.universal Y g
    exact ⟨f, Subtype.ext (ContinuousMap.ext fun x =>
      (DFunLike.congr_fun (hf levelZero) (OnePoint.some 0, x)).trans
        (Y.obj.structureMap_self levelZero (φ.1 x)))⟩

/-- `S^q` (`q ≥ 0`) on `U` corepresents based maps out of the `q`-sphere at level `0`:
`f ↦ (x ↦ f_0(η_0(0, x)))` is a bijection `SA(S^q, Y) ≃ map_*(S^q, Y_0)`. -/
theorem IntSphereSpectrum.bijective_eval_ofNat (q : ℕ)
    (S : IntSphereSpectrum.{u, w} (IndexingSet.univ (U := U)) (q : ℤ))
    (Y : Spectrum.{u, w} (IndexingSet.univ (U := U))) :
    Function.Bijective fun f : S.spectrum ⟶ Y =>
      (⟨(f.hom.map levelZero).comp
          (((show SuspensionSpectrum.{u, 0, w} _ (∞ : Sphere q) from S).unit.map levelZero).comp
            ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩),
        (congrArg (f.hom.map levelZero) (SuspensionHom.map_base _ _ _)).trans
          (f.hom.map_base levelZero)⟩ :
        ContinuousMap.BasedMap (∞ : Sphere q) (Y.obj.base levelZero)) :=
  SuspensionSpectrum.bijective_evalZero S Y

noncomputable section

namespace PrepWitness

/-- Over a one-member indexing set, `W - V = V ∩ Vᗮ = 0`. -/
instance subsingleton_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
  obtain rfl := Subsingleton.elim V W
  refine ⟨fun a b => Subtype.ext ?_⟩
  have key : ∀ x : ↥(V.1 ⊓ V.1ᗮ), (x : U) = 0 := fun x =>
    (Submodule.mem_bot ℝ).1 ((Submodule.inf_orthogonal_eq_bot V.1) ▸ x.2)
  rw [key a, key b]

/-- Over a one-member indexing set, `S^{W-V} = S⁰` is discrete. -/
instance discrete_sphere_diff {A : IndexingSet U} [Subsingleton A] (V W : A) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- Over a one-member indexing set every prespectrum is a spectrum: `S^{V-V} = S⁰`, and
`î_{V,V}` is inverted by evaluation at `0 ∈ S⁰`. -/
theorem isSpectrum_of_subsingleton {A : IndexingSet U} [Subsingleton A] (X : Prespectrum A) :
    Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

theorem le_of_subsingleton {A : IndexingSet U} [Subsingleton A] (V W : A) : V.1 ≤ W.1 :=
  (congrArg Subtype.val (Subsingleton.elim V W)).le

section Smash

variable {Z : Type*} [TopologicalSpace Z] (z₀ : Z) {X : Type*} [TopologicalSpace X] (x₀ : X)

/-- A point of `Z × X` on the wedge `Z × {x₀} ∪ {z₀} × X`. -/
def IsWedge (p : Z × X) : Prop := p.1 = z₀ ∨ p.2 = x₀

/-- The relation collapsing the wedge to a point. -/
def smashSetoid : Setoid (Z × X) where
  r p q := p = q ∨ (IsWedge z₀ x₀ p ∧ IsWedge z₀ x₀ q)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun
        | .inl h => .inl h.symm
        | .inr h => .inr ⟨h.2, h.1⟩
      trans := fun
        | .inl rfl, h => h
        | h, .inl rfl => h
        | .inr h₁, .inr h₂ => .inr ⟨h₁.1, h₂.2⟩ }

/-- The smash product `Z ∧ X = Z × X / (Z ∨ X)`, with the quotient topology. -/
abbrev SmashSpace : Type _ := Quotient (smashSetoid z₀ x₀)

/-- The class of `(z, x)` in `Z ∧ X`. -/
def smashMk (p : Z × X) : SmashSpace z₀ x₀ := Quotient.mk _ p

omit [TopologicalSpace Z] [TopologicalSpace X] in
theorem smashMk_wedge {p q : Z × X} (hp : IsWedge z₀ x₀ p) (hq : IsWedge z₀ x₀ q) :
    smashMk z₀ x₀ p = smashMk z₀ x₀ q :=
  Quotient.sound (.inr ⟨hp, hq⟩)

end Smash

/-- The indexing set `{ℝ}` in `U = ℝ`. -/
def topIndexing : IndexingSet ℝ where
  carrier := {⊤}
  finiteDimensional_of_mem _ _ := inferInstance
  exists_le _ _ := ⟨⊤, rfl, le_top⟩

instance topIndexing_subsingleton : Subsingleton topIndexing :=
  ⟨fun V W => Subtype.ext (V.2.trans W.2.symm)⟩

/-- The member `ℝ` of `{ℝ}`. -/
def lineTop : topIndexing := ⟨⊤, rfl⟩

end PrepWitness

end

noncomputable section

namespace PrepWitness

/-- The prespectrum with every level the based space `(Z, z₀)`, `i_{V,W}(z, a) = z` for
`a ≠ ∞`. -/
def pointedPre (A : IndexingSet U) [Subsingleton A] {Z : Type*} [TopologicalSpace Z]
    (z₀ : Z) : Prespectrum A where
  space _ := Z
  base _ := z₀
  structureMap V W _ := ⟨fun p => p.2.elim z₀ fun _ => p.1, by
    have := discrete_sphere_diff V W
    exact continuous_prod_of_discrete_right.2 fun a => by
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The spectrum with every level the based space `(Z, z₀)`. -/
def pointedSpectrum (A : IndexingSet U) [Subsingleton A] {Z : Type*} [TopologicalSpace Z]
    (z₀ : Z) : Spectrum A :=
  ⟨pointedPre A z₀, isSpectrum_of_subsingleton _⟩

section Smash

variable {Z : Type*} [TopologicalSpace Z] (z₀ : Z) {X : Type*} [TopologicalSpace X] (x₀ : X)

/-- `E ∧ X` for the spectrum `E` with level `(Z, z₀)`: the spectrum with level `Z ∧ X`, the
unit `η` being the quotient map `Z × X → Z ∧ X`. -/
def smashOfPointed (A : IndexingSet U) [Subsingleton A] :
    SmashWithSpace (pointedSpectrum A z₀) x₀ where
  spectrum := pointedSpectrum A (smashMk z₀ x₀ (z₀, x₀))
  unit :=
    { map := fun _ => ⟨smashMk z₀ x₀, continuous_quotient_mk'⟩
      map_base_left := fun _ _ => smashMk_wedge z₀ x₀ (.inl rfl) (.inl rfl)
      map_base_right := fun _ _ => smashMk_wedge z₀ x₀ (.inr rfl) (.inl rfl)
      map_structureMap := fun V W h p x => by
        obtain ⟨z, a⟩ := p
        induction a using OnePoint.rec with
        | infty => exact smashMk_wedge z₀ x₀ (.inl rfl) (.inl rfl)
        | coe _ => rfl }
  universal Y g := by
    have resp : ∀ V (p q : Z × X), smashSetoid z₀ x₀ p q → g.map V p = g.map V q := by
      have hw : ∀ V (p : Z × X), IsWedge z₀ x₀ p → g.map V p = Y.obj.base V := by
        rintro V ⟨z, x⟩ (h | h)
        · exact (congrArg (fun z => g.map V (z, x)) h).trans (g.map_base_left V x)
        · exact (congrArg (fun x => g.map V (z, x)) h).trans (g.map_base_right V z)
      rintro V p q (rfl | ⟨hp, hq⟩)
      · rfl
      · exact (hw V p hp).trans (hw V q hq).symm
    let F : Prespectrum.Hom (pointedSpectrum A (smashMk z₀ x₀ (z₀, x₀))).obj Y.obj :=
      { map := fun V => ⟨Quotient.lift (g.map V) (resp V),
          (g.map V).continuous.quotient_lift (resp V)⟩
        map_base := fun V => g.map_base_left V x₀
        map_structureMap := fun V W h p => by
          obtain ⟨q, a⟩ := p
          induction q using Quotient.ind with
          | _ p =>
          obtain ⟨z, x⟩ := p
          induction a using OnePoint.rec with
          | infty =>
            exact (g.map_base_left W x₀).trans (Y.obj.structureMap_infty V W h _).symm
          | coe a => exact g.map_structureMap V W h (z, OnePoint.some a) x }
    refine ⟨ObjectProperty.homMk F, fun V => rfl, fun f hf => ?_⟩
    refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun q => ?_))
    induction q using Quotient.ind with
    | _ p => exact DFunLike.congr_fun (hf V) p

end Smash

section ShiftDesuspension

variable {A : IndexingSet U} [Subsingleton A] {X : Type*} [TopologicalSpace X] (x₀ : X)

/-- `Σ^∞_V X` is the spectrum with level `X`, the unit being `η_W(a, x) = x` for `a ≠ ∞`. -/
def shiftDesuspensionOfPointed (V : A) : ShiftDesuspension V x₀ where
  spectrum := pointedSpectrum A x₀
  unit :=
    { map := fun W _ => ⟨fun p => p.1.elim x₀ fun _ => p.2, by
        have := discrete_sphere_diff V W
        exact continuous_prod_of_discrete_left.2 fun a => by
          induction a using OnePoint.rec with
          | infty => exact continuous_const
          | coe _ => exact continuous_id⟩
      map_infty := fun _ _ _ => rfl
      map_base := fun _ _ p => by induction p using OnePoint.rec <;> rfl
      map_structureMap := fun _ _ _ _ _ _ _ => rfl }
  universal Y g := by
    have hg : ∀ W h (p : ↥(W.1 ⊓ V.1ᗮ)) x,
        g.map W h (OnePoint.some p, x) = g.map W (le_of_subsingleton V W) (OnePoint.some 0, x) :=
      fun W h p x => by rw [@Subsingleton.elim _ (subsingleton_diff V W) p 0]
    let F : Prespectrum.Hom (pointedSpectrum A x₀).obj Y.obj :=
      { map := fun W => (g.map W (le_of_subsingleton V W)).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩
        map_base := fun W => g.map_base W _ _
        map_structureMap := fun W W' h p => by
          obtain ⟨x, a⟩ := p
          induction a using OnePoint.rec with
          | infty => exact (g.map_base W' _ _).trans (Y.obj.structureMap_infty W W' h _).symm
          | coe a =>
            exact (hg W' ((le_of_subsingleton V W).trans h) _ x).symm.trans
              (g.map_structureMap W W' (le_of_subsingleton V W) h 0 a x) }
    refine ⟨ObjectProperty.homMk F, fun W h => ContinuousMap.ext fun q => ?_, fun f hf => ?_⟩
    · obtain ⟨a, x⟩ := q
      induction a using OnePoint.rec with
      | infty => exact (g.map_base W _ _).trans (g.map_infty W h x).symm
      | coe a => exact (hg W h a x).symm
    · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun W =>
        ContinuousMap.ext fun x => ?_))
      exact DFunLike.congr_fun (hf W (le_of_subsingleton V W)) (OnePoint.some 0, x)

end ShiftDesuspension

section Function

variable {A' : IndexingSet U'} [Subsingleton A']
  {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] (y₀ : Y)
  {Z : Type*} [TopologicalSpace Z] (z₀ : Z)

end Function

/-- The spectrum over `{ℝ}` with level the circle `S¹ = ℝ ∪ {∞}`, based at `∞`. -/
def circleSpectrum : Spectrum topIndexing :=
  @pointedSpectrum _ _ _ topIndexing topIndexing_subsingleton _ _ (∞ : Sphere 1)

end PrepWitness

open PrepWitness in
/-- The suspension `ΣE = E ∧ S¹` of the spectrum `E` over `{ℝ}` with level `S¹`: the spectrum
with level the smash product `S¹ ∧ S¹ = S¹ × S¹ / (S¹ ∨ S¹)`, with its universal property.
Catalogue: ht-def-smash-product-of-a-spectrum-with-a-based-space. -/
def circleSuspension_prepWitness : SmashWithSpace circleSpectrum (∞ : Sphere 1) :=
  smashOfPointed (∞ : Sphere 1) (∞ : Sphere 1) topIndexing

open PrepWitness in
/-- The unit `(E ∧ S¹)_pre → E ∧ S¹`, levelwise the quotient map `S¹ × S¹ → S¹ ∧ S¹`, of the
suspension of the spectrum over `{ℝ}` with level `S¹`.
Catalogue: ht-def-smash-product-of-a-spectrum-with-a-based-space. -/
def circleSmashUnit_prepWitness :
    SpacePairingHom circleSpectrum.obj (∞ : Sphere 1) circleSuspension_prepWitness.spectrum.obj :=
  circleSuspension_prepWitness.unit

open PrepWitness in
/-- The shift desuspension `Σ^∞_ℝ S¹` over `{ℝ}`: the spectrum with level `S¹`, with its
universal property (left adjoint to evaluation at `ℝ`).
Catalogue: ht-def-shift-desuspension-functor. -/
def circleDesusp_prepWitness : ShiftDesuspension lineTop (∞ : Sphere 1) :=
  shiftDesuspensionOfPointed (∞ : Sphere 1) lineTop

open PrepWitness in
/-- The unit `(Σ^∞_ℝ S¹)_pre → Σ^∞_ℝ S¹`, `(a, x) ↦ x` for `a ≠ ∞`.
Catalogue: ht-def-shift-desuspension-functor. -/
def circleDesuspUnit_prepWitness :
    ShiftDesuspensionHom lineTop (∞ : Sphere 1)
      circleDesusp_prepWitness.spectrum.obj :=
  circleDesusp_prepWitness.unit

open PrepWitness in
end

/-- `Σ^∞X` on an indexing set `A` with a zero member `Z` is left adjoint to `Y ↦ Y_Z`:
`f ↦ (x ↦ f_Z(η_Z(0, x)))` is a bijection `SA(Σ^∞X, Y) ≃ map_*(X, Y_Z)`. -/
theorem SuspensionSpectrum.bijective_eval_of_eq_bot {A : IndexingSet U} (Z : A) (hZ : Z.1 = ⊥)
    {X : Type v} [TopologicalSpace X] {x₀ : X} (E : SuspensionSpectrum.{u, v, w} A x₀)
    (Y : Spectrum.{u, w} A) :
    Function.Bijective fun f : E.spectrum ⟶ Y =>
      (⟨(f.hom.map Z).comp ((E.unit.map Z).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩),
        (congrArg (f.hom.map Z) (E.unit.map_base Z _)).trans (f.hom.map_base Z)⟩ :
        ContinuousMap.BasedMap x₀ (Y.obj.base Z)) := by
  have hle : ∀ V : A, Z.1 ≤ V.1 := fun V => hZ ▸ bot_le
  have hmem : ∀ x : U, x ∈ Z.1ᗮ := fun x => by
    rw [hZ, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  constructor
  · intro f₁ f₂ hf
    have h : ∀ x, f₁.hom.map Z (E.unit.map Z (OnePoint.some 0, x)) =
        f₂.hom.map Z (E.unit.map Z (OnePoint.some 0, x)) := fun x =>
      DFunLike.congr_fun (congrArg Subtype.val hf) x
    obtain ⟨f, -, hfu⟩ := E.universal Y (suspensionHomComp E.unit f₁.hom)
    refine (hfu f₁ fun V => rfl).trans (hfu f₂ fun V => ContinuousMap.ext fun q => ?_).symm
    obtain ⟨p, x⟩ := q
    show f₂.hom.map V (E.unit.map V (p, x)) = f₁.hom.map V (E.unit.map V (p, x))
    induction p using OnePoint.rec with
    | infty => rw [E.unit.map_infty, f₁.hom.map_base, f₂.hom.map_base]
    | coe v =>
      have key : E.unit.map V (OnePoint.some v, x) =
          E.spectrum.obj.structureMap Z V (hle V)
            (E.unit.map Z (OnePoint.some 0, x), OnePoint.some ⟨v.1, v.2, hmem v.1⟩) := by
        convert E.unit.map_structureMap Z V (hle V) 0 ⟨v.1, v.2, hmem v.1⟩ x using 4
        exact Subtype.ext (zero_add v.1).symm
      rw [key, f₁.hom.map_structureMap, f₂.hom.map_structureMap]
      exact congrArg (fun z => Y.obj.structureMap Z V (hle V) (z, _)) (h x).symm
  · intro φ
    let e : ∀ V : A, OnePoint ↥V.1 → OnePoint ↥(V.1 ⊓ Z.1ᗮ) :=
      fun V => OnePoint.map fun v => ⟨v.1, v.2, hmem v.1⟩
    have he : ∀ V, Continuous (e V) := fun V =>
      (Homeomorph.setCongr (Set.ext fun v => ⟨fun hv => ⟨hv, hmem v⟩,
        fun hv => hv.1⟩ : (V.1 : Set U) = ((V.1 ⊓ Z.1ᗮ : Submodule ℝ U) : Set U))
        ).onePointCongr.continuous
    let g : SuspensionHom x₀ Y.obj :=
      { map := fun V => ⟨fun p => Y.obj.structureMap Z V (hle V) (φ.1 p.2, e V p.1),
          (Y.obj.structureMap Z V (hle V)).continuous.comp
            ((φ.1.continuous.comp continuous_snd).prodMk ((he V).comp continuous_fst))⟩
        map_infty := fun V x => Y.obj.structureMap_infty _ _ _ _
        map_base := fun V v => by
          show Y.obj.structureMap Z V (hle V) (φ.1 x₀, e V v) = _
          rw [φ.2]; exact Y.obj.structureMap_base _ _ _ _
        map_structureMap := fun V W h v a x =>
          (Y.obj.structureMap_trans Z V W (hle V) h (φ.1 x) ⟨v.1, v.2, hmem v.1⟩ a).symm }
    obtain ⟨f, hf, -⟩ := E.universal Y g
    exact ⟨f, Subtype.ext (ContinuousMap.ext fun x =>
      (DFunLike.congr_fun (hf Z) (OnePoint.some 0, x)).trans
        (Y.obj.structureMap_self Z (φ.1 x)))⟩

namespace PrepWitness

/-- A member of `{ℝ}` is all of `ℝ`: `V ≅ ℝ`. -/
noncomputable def lineLevelHomeomorph (V : topIndexing) : ↥V.1 ≃ₜ ℝ :=
  (Homeomorph.setCongr (show (V.1 : Set ℝ) = Set.univ from by
    rw [show V.1 = ⊤ from V.2]; rfl)).trans (Homeomorph.Set.univ ℝ)

/-- Over `{ℝ}`, `W - V = 0`. -/
theorem lineLevel_orthogonal_eq_zero {V W : topIndexing} (a : ↥(W.1 ⊓ V.1ᗮ)) : (a : ℝ) = 0 := by
  obtain ⟨x, -, hx⟩ := a
  have h : V.1 = ⊤ := V.2
  rw [h, Submodule.top_orthogonal_eq_bot] at hx
  exact (Submodule.mem_bot ℝ).1 hx

end PrepWitness

/-- `S^{-V} = Σ^∞_V S⁰` corepresents `Y ↦ Y_V`: `f ↦ f_V(η_V(0, pt))` is a bijection
`SA(Σ^∞_V S⁰, Y) ≃ Y_V`. -/
theorem ShiftDesuspension.bijective_eval_sphereZero {A : IndexingSet U} {V : A}
    (E : ShiftDesuspension.{u, 0, w} V (∞ : Sphere 0)) (Y : Spectrum.{u, w} A) :
    Function.Bijective fun f : E.spectrum ⟶ Y =>
      f.hom.map V (E.unit.map V le_rfl (OnePoint.some 0, sphereZeroPt)) := by
  have he : Function.Bijective
      fun φ : ContinuousMap.BasedMap (∞ : Sphere 0) (Y.obj.base V) => φ.1 sphereZeroPt := by
    refine ⟨fun φ₁ φ₂ h => Subtype.ext (ContinuousMap.ext fun x => ?_), fun y =>
      ⟨⟨⟨fun x => x.elim (Y.obj.base V) fun _ => y, continuous_of_discreteTopology⟩, rfl⟩,
        rfl⟩⟩
    rcases sphereZero_cases x with rfl | rfl
    · exact φ₁.2.trans φ₂.2.symm
    · exact h
  exact he.comp (ShiftDesuspension.bijective_eval E Y)

/-- `Σ^∞_V S⁰` has a universal element at the level `V`: for one point `x` of its `V`-th space
and every spectrum `Y`, `f ↦ f_V(x)` is a bijection `SA(Σ^∞_V S⁰, Y) ≃ Y_V`. -/
theorem ShiftDesuspension.exists_forall_bijective_eval {A : IndexingSet U} {V : A}
    (E : ShiftDesuspension.{u, 0, w} V (∞ : Sphere 0)) :
    ∃ x : E.spectrum.obj.space V, ∀ Y : Spectrum.{u, w} A,
      Function.Bijective fun f : E.spectrum ⟶ Y => f.hom.map V x :=
  ⟨_, fun Y => ShiftDesuspension.bijective_eval_sphereZero E Y⟩

/-- Any two models of the sphere spectrum `S` are uniquely isomorphic: exactly one isomorphism of
their spectra carries one unit `η : Σ^∞_pre S⁰ → S` to the other. -/
theorem ZeroSphereSpectrum.existsUnique_iso {A : IndexingSet U}
    (E E' : ZeroSphereSpectrum.{u, w} A) :
    ∃! e : E.spectrum ≅ E'.spectrum, ∀ V, (e.hom.hom.map V).comp (E.unit.map V) = E'.unit.map V :=
  SuspensionSpectrum.existsUnique_iso A E E'

/-- `S` corepresents the space at a zero level: on an indexing set `A` with `0 ∈ A`,
`f ↦ f_0(η_0(0, pt))` is a bijection `SA(S, Y) ≃ Y_0`. -/
theorem ZeroSphereSpectrum.bijective_eval_of_eq_bot {A : IndexingSet U} (Z : A) (hZ : Z.1 = ⊥)
    (E : ZeroSphereSpectrum.{u, w} A) (Y : Spectrum.{u, w} A) :
    Function.Bijective fun f : E.spectrum ⟶ Y =>
      f.hom.map Z (E.unit.map Z (OnePoint.some 0, sphereZeroPt)) := by
  have he : Function.Bijective
      fun φ : ContinuousMap.BasedMap (∞ : Sphere 0) (Y.obj.base Z) => φ.1 sphereZeroPt := by
    refine ⟨fun φ₁ φ₂ h => Subtype.ext (ContinuousMap.ext fun x => ?_), fun y =>
      ⟨⟨⟨fun x => x.elim (Y.obj.base Z) fun _ => y, continuous_of_discreteTopology⟩, rfl⟩,
        rfl⟩⟩
    rcases sphereZero_cases x with rfl | rfl
    · exact φ₁.2.trans φ₂.2.symm
    · exact h
  exact he.comp (SuspensionSpectrum.bijective_eval_of_eq_bot Z hZ E Y)

open PrepWitness in
/-- The sphere spectrum `S = Σ^∞ S⁰` over `{ℝ}`: the spectrum with level `S¹ = ℝ ∪ {∞}`, the unit
being `η_V(p, x) = p` for `x ≠ ∞` (`S^V ∧ S⁰ = S^V = S¹`), with its universal property.
Catalogue: ht-not-notational-convention-s-for-the-sphere-spectrum-s-0-for-the. -/
noncomputable def sphereSpectrumLine_prepWitness : ZeroSphereSpectrum.{0, 0} topIndexing :=
  { spectrum := pointedSpectrum topIndexing (∞ : OnePoint ℝ)
    unit :=
      { map := fun V => ⟨fun p => p.2.elim ∞ fun _ => (lineLevelHomeomorph V).onePointCongr p.1,
          continuous_prod_of_discrete_right.2 fun x => by
            induction x using OnePoint.rec with
            | infty => exact continuous_const
            | coe _ => exact (lineLevelHomeomorph V).onePointCongr.continuous⟩
        map_infty := fun V x => by induction x using OnePoint.rec <;> rfl
        map_base := fun V v => rfl
        map_structureMap := fun V W h v a x => by
          induction x using OnePoint.rec with
          | infty => rfl
          | coe _ =>
            show OnePoint.some ((v : ℝ) + (a : ℝ)) = OnePoint.some (v : ℝ)
            rw [lineLevel_orthogonal_eq_zero a, add_zero] }
    universal := fun Y g => by
      let F : Prespectrum.Hom (pointedSpectrum topIndexing (∞ : OnePoint ℝ)).obj Y.obj :=
        { map := fun V => (g.map V).comp
            ⟨fun z => ((lineLevelHomeomorph V).onePointCongr.symm z, sphereZeroPt),
              (lineLevelHomeomorph V).onePointCongr.symm.continuous.prodMk continuous_const⟩
          map_base := fun V => g.map_infty V _
          map_structureMap := fun V W h p => by
            obtain ⟨z, b⟩ := p
            induction b using OnePoint.rec with
            | infty => exact (g.map_infty W _).trans (Y.obj.structureMap_infty V W h _).symm
            | coe b =>
              induction z using OnePoint.rec with
              | infty =>
                exact (g.map_infty W _).trans
                  ((congrArg (fun y => Y.obj.structureMap V W h (y, OnePoint.some b))
                    (g.map_infty V _)).trans (Y.obj.structureMap_base V W h _)).symm
              | coe r =>
                refine Eq.trans ?_ (g.map_structureMap V W h
                  ((lineLevelHomeomorph V).symm r) b sphereZeroPt)
                show g.map W (OnePoint.some ((lineLevelHomeomorph W).symm r), sphereZeroPt) = _
                congr 3
                exact Subtype.ext (by
                  show r = r + (b : ℝ)
                  rw [lineLevel_orthogonal_eq_zero b, add_zero]) }
      refine ⟨ObjectProperty.homMk F, fun V => ContinuousMap.ext fun q => ?_, fun f hf => ?_⟩
      · obtain ⟨p, x⟩ := q
        rcases sphereZero_cases x with rfl | rfl
        · exact (g.map_infty V _).trans (g.map_base V p).symm
        · show g.map V ((lineLevelHomeomorph V).onePointCongr.symm
            ((lineLevelHomeomorph V).onePointCongr p), sphereZeroPt) = _
          rw [Homeomorph.symm_apply_apply]
      · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
          ContinuousMap.ext fun z => ?_))
        refine Eq.trans ?_
          (DFunLike.congr_fun (hf V) ((lineLevelHomeomorph V).onePointCongr.symm z, sphereZeroPt))
        exact congrArg (f.hom.map V)
          ((lineLevelHomeomorph V).onePointCongr.apply_symm_apply z).symm }

/-- The type of models of `S` is inhabited: over the indexing set `{ℝ}` of `ℝ` there is a sphere
spectrum, with level the circle. -/
theorem ZeroSphereSpectrum.nonempty_line :
    Nonempty (ZeroSphereSpectrum.{0, 0} PrepWitness.topIndexing) :=
  ⟨sphereSpectrumLine_prepWitness⟩

/-- Every member of `{ℝ}` is a line: `dim V = 1`. -/
theorem PrepWitness.finrank_topIndexing (V : PrepWitness.topIndexing) : finrank ℝ V.1 = 1 := by
  rw [show V.1 = ⊤ from V.2, finrank_top, Module.finrank_self]

/-- A suspension spectrum of a based space is one of every homeomorphic space. -/
def SuspensionSpectrum.ofHomeomorph {A : IndexingSet U} {X : Type v} {X' : Type w}
    [TopologicalSpace X] [TopologicalSpace X'] {x₀ : X} {x₀' : X'} (e : X ≃ₜ X') (he : e x₀ = x₀')
    (E : SuspensionSpectrum.{u, v, u'} A x₀) : SuspensionSpectrum.{u, w, u'} A x₀' where
  spectrum := E.spectrum
  unit :=
    { map := fun V => (E.unit.map V).comp (.prodMap (.id _) e.symm)
      map_infty := fun V _ => E.unit.map_infty V _
      map_base := fun V v => (congrArg (fun x => E.unit.map V (v, x))
        (e.symm_apply_eq.2 he.symm)).trans (E.unit.map_base V v)
      map_structureMap := fun V W h v a _ => E.unit.map_structureMap V W h v a _ }
  universal Y g := by
    obtain ⟨f, hf, hu⟩ := E.universal Y
      { map := fun V => (g.map V).comp (.prodMap (.id _) e)
        map_infty := fun V _ => g.map_infty V _
        map_base := fun V v => (congrArg (fun x => g.map V (v, x)) he).trans (g.map_base V v)
        map_structureMap := fun V W h v a _ => g.map_structureMap V W h v a _ }
    refine ⟨f, fun V => ContinuousMap.ext fun p => ?_, fun f' hf' => hu f' fun V =>
      ContinuousMap.ext fun p => ?_⟩
    · exact (DFunLike.congr_fun (hf V) (p.1, e.symm p.2)).trans
        (congrArg (fun x => g.map V (p.1, x)) (e.apply_symm_apply p.2))
    · exact (congrArg (fun x => f'.hom.map V (E.unit.map V (p.1, x)))
        (e.symm_apply_apply p.2)).symm.trans (DFunLike.congr_fun (hf' V) (p.1, e p.2))

/-- **Every sphere spectrum `Sⁿ`, `n ∈ ℤ`, exists over every indexing set** of an infinite-dimensional
space: the set may consist of subspaces of even dimension, say. -/
theorem IntSphereSpectrum.nonempty (hU : ¬ FiniteDimensional ℝ U) (A : IndexingSet U) :
    ∀ n : ℤ, Nonempty (IntSphereSpectrum.{u, u} A n)
  | .ofNat q => by
    obtain ⟨E, -⟩ := exists_suspensionSpectrum_eq A (ULift.up.{u} (∞ : Sphere q))
    exact ⟨SuspensionSpectrum.ofHomeomorph Homeomorph.ulift rfl E⟩
  | .negSucc q => by
    obtain ⟨V, hV⟩ : ∃ V : (IndexingSet.univ : IndexingSet U), finrank ℝ V.1 = q + 1 := by
      induction q + 1 with
      | zero => exact ⟨levelZero, finrank_bot ℝ U⟩
      | succ n ih =>
        obtain ⟨V, hV⟩ := ih
        obtain ⟨W, -, hW⟩ := exists_level_succ hU V
        exact ⟨W, hW.trans (congrArg (· + 1) hV)⟩
    obtain ⟨W, hW, hle⟩ := A.exists_le V.1 V.2
    have := A.finiteDimensional_of_mem W hW
    have hd := Submodule.finrank_mono hle
    obtain ⟨_, _, h⟩ := exists_isFreeAt (⟨W, hW⟩ : A) (∞ : Sphere (finrank ℝ W - (q + 1)))
    exact ⟨(⟨⟨(⟨W, hW⟩, finrank ℝ W - (q + 1)), by simp only; omega⟩, h.shiftDesuspension⟩ :
      IntSphereSpectrum.{u, u} A (Int.negSucc q))⟩

/-- Where the members of `A` have dimension at most `q` there is no model of `S^{-(q+1)}`: the type is
empty, so a statement quantified over it holds vacuously. This happens only in finite-dimensional
spaces.
Catalogue: ht-def-sphere-spectrum. -/
theorem IntSphereSpectrum.isEmpty_negSucc {A : IndexingSet U} {q : ℕ}
    (hA : ∀ V : A, finrank ℝ V.1 ≤ q) :
    IsEmpty (IntSphereSpectrum.{u, w} A (Int.negSucc q)) :=
  ⟨fun S => by
    have := hA S.1.1.1
    have := S.1.2
    omega⟩

/-- At the edge: over `{ℝ}` in `U = ℝ` there is no model of `S^{-2}`, as `{ℝ}` has no plane.
Catalogue: ht-def-sphere-spectrum. -/
theorem IntSphereSpectrum.isEmpty_line_negTwo :
    IsEmpty (IntSphereSpectrum.{0, 0} PrepWitness.topIndexing (-2)) :=
  IntSphereSpectrum.isEmpty_negSucc (q := 1) fun V => (PrepWitness.finrank_topIndexing V).le

/-- Inside the domain: over `{ℝ}` in `U = ℝ` there is a model of `S^{-1} = Σ^∞_ℝ S⁰` at the line
`ℝ`; its level is the two-point space `S⁰`.
Catalogue: ht-def-sphere-spectrum. -/
theorem IntSphereSpectrum.nonempty_line_negOne :
    Nonempty (IntSphereSpectrum.{0, 0} PrepWitness.topIndexing (-1)) :=
  ⟨(⟨⟨(PrepWitness.lineTop, 0), PrepWitness.finrank_topIndexing _⟩,
    PrepWitness.shiftDesuspensionOfPointed (∞ : Sphere 0) PrepWitness.lineTop⟩ :
      IntSphereSpectrum.{0, 0} PrepWitness.topIndexing (Int.negSucc 0))⟩

/-- Two models of `Σ_V X` are uniquely isomorphic: exactly one isomorphism of their spectra
carries one unit to the other. -/
theorem ShiftDesuspension.existsUnique_iso {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} (E E' : ShiftDesuspension.{u, v, w} V x₀) :
    ∃! e : E.spectrum ≅ E'.spectrum,
      ∀ W h, (e.hom.hom.map W).comp (E.unit.map W h) = E'.unit.map W h := by
  obtain ⟨f, hf, hfu⟩ := E.universal E'.spectrum E'.unit
  obtain ⟨k, hk, -⟩ := E'.universal E.spectrum E.unit
  have hid : ∀ (F : ShiftDesuspension.{u, v, w} V x₀) (g : F.spectrum ⟶ F.spectrum),
      (∀ W h, (g.hom.map W).comp (F.unit.map W h) = F.unit.map W h) → g = 𝟙 _ :=
    fun F g hg => by
      obtain ⟨i, -, hiu⟩ := F.universal F.spectrum F.unit
      exact (hiu g hg).trans (hiu (𝟙 _) fun W h => rfl).symm
  refine ⟨⟨f, k, hid E _ fun W h => ?_, hid E' _ fun W h => ?_⟩, hf, fun e he => ?_⟩
  · show (k.hom.map W).comp ((f.hom.map W).comp (E.unit.map W h)) = _
    rw [hf W h, hk W h]
  · show (f.hom.map W).comp ((k.hom.map W).comp (E'.unit.map W h)) = _
    rw [hk W h, hf W h]
  · exact Iso.ext ((hfu e.hom he).trans (hfu f hf).symm)

/-- An isomorphism of spectra is a homeomorphism at every level. -/
def Spectrum.levelHomeomorph {A : IndexingSet U} {Y Z : Spectrum.{u, w} A} (e : Y ≅ Z) (W : A) :
    Y.obj.space W ≃ₜ Z.obj.space W where
  toFun := e.hom.hom.map W
  invFun := e.inv.hom.map W
  left_inv y := congrArg (fun f : Y ⟶ Y => f.hom.map W y) e.hom_inv_id
  right_inv z := congrArg (fun f : Z ⟶ Z => f.hom.map W z) e.inv_hom_id
  continuous_toFun := (e.hom.hom.map W).continuous
  continuous_invFun := (e.inv.hom.map W).continuous

/-- The universe `ℝ` indexed on all its subspaces has the two levels `0 ≠ ℝ`, and every based
space `X` has a shift desuspension `Σ_ℝ X` over it. -/
theorem ShiftDesuspension.nonempty_real {X : Type v} [TopologicalSpace X] (x₀ : X) :
    Nonempty (ShiftDesuspension.{0, v, v} TopLevel.realTop x₀) ∧
      TopLevel.realBot ≠ TopLevel.realTop :=
  ⟨⟨TopLevel.realLoopDesuspension x₀⟩, fun h => bot_ne_top (congrArg Subtype.val h)⟩

/-- **`Σ_ℝ X` over the universe `ℝ` indexed on all its subspaces.** In every model, the level at
`ℝ` is `X`, with the unit the identity; the level at `0` is the space `ΩX` of based loops
`S¹ = ℝ ∪ {∞} → X`; and the structure map `(Σ_ℝ X)_0 ∧ S^ℝ → (Σ_ℝ X)_ℝ` evaluates a loop. -/
theorem ShiftDesuspension.exists_homeomorph_real {X : Type v} [TopologicalSpace X] {x₀ : X}
    (E : ShiftDesuspension.{0, v, v} TopLevel.realTop x₀) :
    ∃ (e₀ : E.spectrum.obj.space TopLevel.realBot ≃ₜ
        ContinuousMap.BasedMap (∞ : OnePoint ℝ) x₀)
      (e₁ : E.spectrum.obj.space TopLevel.realTop ≃ₜ X),
      (∀ x, e₁ (E.unit.map TopLevel.realTop le_rfl (OnePoint.some 0, x)) = x) ∧
        ∀ (y : E.spectrum.obj.space TopLevel.realBot)
          (a : ↥(TopLevel.realTop.1 ⊓ TopLevel.realBot.1ᗮ)),
          e₁ (E.spectrum.obj.structureMap TopLevel.realBot TopLevel.realTop le_top
            (y, OnePoint.some a)) = (e₀ y).1 (OnePoint.some (a : ℝ)) := by
  obtain ⟨e, he, -⟩ := ShiftDesuspension.existsUnique_iso E (TopLevel.realLoopDesuspension x₀)
  refine ⟨(Spectrum.levelHomeomorph e TopLevel.realBot).trans (TopLevel.realLoopLevelBot x₀),
    (Spectrum.levelHomeomorph e TopLevel.realTop).trans
      (TopLevel.levelTop TopLevel.realTop x₀).symm, fun x => ?_, fun y a => ?_⟩
  · exact congrArg (TopLevel.levelTop TopLevel.realTop x₀).symm
      (DFunLike.congr_fun (he TopLevel.realTop le_rfl) (OnePoint.some 0, x))
  · have h1 := e.hom.hom.map_structureMap TopLevel.realBot TopLevel.realTop le_top
      (y, OnePoint.some a)
    have h2 := TopLevel.loopPre_structureMap_top TopLevel.realTop TopLevel.real_le_top x₀
      TopLevel.realBot (e.hom.hom.map TopLevel.realBot y) (OnePoint.some a)
    exact (congrArg (TopLevel.levelTop TopLevel.realTop x₀).symm (h1.trans h2)).trans
      ((TopLevel.levelTop TopLevel.realTop x₀).symm_apply_apply _)

/-- Over the universe `ℝ` indexed on all its subspaces there is a model of `S^{-1} = Σ_ℝ S⁰`:
its level at `ℝ` is `S⁰` and its level at `0` is the loop space `ΩS⁰`. -/
theorem IntSphereSpectrum.nonempty_real_negOne :
    Nonempty (IntSphereSpectrum.{0, 0} (IndexingSet.univ (U := ℝ)) (-1)) :=
  ⟨(⟨⟨(TopLevel.realTop, 0), (finrank_top ℝ ℝ).trans (Module.finrank_self ℝ)⟩,
    TopLevel.realLoopDesuspension (∞ : Sphere 0)⟩ :
      IntSphereSpectrum.{0, 0} (IndexingSet.univ (U := ℝ)) (Int.negSucc 0))⟩

open PrepWitness in
/-- A pairing with a space that is not discrete: the unit `S¹ × S¹ → S¹ ∧ S¹` of the suspension
of the spectrum over `{ℝ}` with level the circle identifies two pairs exactly when they are equal
or both lie on the wedge `S¹ ∨ S¹`. -/
theorem SpacePairingHom.circle_map_eq_iff (V : topIndexing) (p q : Sphere 1 × Sphere 1) :
    circleSmashUnit_prepWitness.map V p = circleSmashUnit_prepWitness.map V q ↔
      p = q ∨ ((p.1 = ∞ ∨ p.2 = ∞) ∧ (q.1 = ∞ ∨ q.2 = ∞)) :=
  Quotient.eq

open PrepWitness in
/-- The levelwise smash is universal for pairings: every pairing `(E ∧ S¹)_pre → Y` out of the
spectrum `E` over `{ℝ}` with level the circle factors through the quotient maps
`S¹ × S¹ → S¹ ∧ S¹` by exactly one map of spectra. -/
theorem SpacePairingHom.circle_existsUnique (Y : Spectrum.{0, 0} topIndexing)
    (g : SpacePairingHom circleSpectrum.obj (∞ : Sphere 1) Y.obj) :
    ∃! f : circleSuspension_prepWitness.spectrum ⟶ Y,
      ∀ V, (f.hom.map V).comp (circleSmashUnit_prepWitness.map V) = g.map V :=
  circleSuspension_prepWitness.universal Y g

/-- A map `(Σ_V X)_pre → Y` into any prespectrum is the same as a based map `X → Y_V`:
`g ↦ (x ↦ g_V(0, x))` is a bijection, with inverse `φ ↦ (g_W(p, x) = i_{V,W}(φ x, p))`. -/
theorem ShiftDesuspensionHom.bijective_level {A : IndexingSet U} {V : A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} (Y : Prespectrum.{u, w} A) :
    Function.Bijective fun g : ShiftDesuspensionHom V x₀ Y =>
      (⟨(g.map V le_rfl).comp
          ⟨fun x => (OnePoint.some 0, x), continuous_const.prodMk continuous_id⟩,
        g.map_base V le_rfl _⟩ : ContinuousMap.BasedMap x₀ (Y.base V)) := by
  constructor
  · intro g₁ g₂ h
    exact ShiftDesuspensionHom.ext_level fun x => DFunLike.congr_fun (congrArg Subtype.val h) x
  · intro φ
    exact ⟨shiftDesuspensionOfMap Y V φ,
      Subtype.ext (ContinuousMap.ext fun x => Y.structureMap_self V (φ.1 x))⟩

/-- Over the universe `ℝ^∞`, indexed on all finite-dimensional subspaces, every based space has a
shift desuspension at every `V`, whose unit identifies no point off the wedge with the base point
at any level `W ⊇ V`, and the structure map from any such level to a further one `W' ⊇ W` keeps
these points off the base point: so `Σ_V X` is not trivial as soon as `X` is not. -/
theorem ShiftDesuspension.exists_realInfty :
    IsUniverse Models.RealInfty ∧
      ∀ (V : (IndexingSet.univ : IndexingSet Models.RealInfty)) (X : Type) [TopologicalSpace X]
        (x₀ : X), ∃ E : ShiftDesuspension.{0, 0, 0} V x₀,
          ∀ x ≠ x₀, ∀ (W W' : (IndexingSet.univ : IndexingSet Models.RealInfty)) (h : V.1 ≤ W.1)
            (h' : W.1 ≤ W'.1) (p : ↥(W.1 ⊓ V.1ᗮ)) (a : ↥(W'.1 ⊓ W.1ᗮ)),
            E.unit.map W h (OnePoint.some p, x) ≠ E.spectrum.obj.base W ∧
              E.spectrum.obj.structureMap W W' h'
                (E.unit.map W h (OnePoint.some p, x), OnePoint.some a) ≠
                E.spectrum.obj.base W' :=
  ⟨Models.isUniverse_realInfty, fun V _ _ x₀ =>
    ⟨.ofSpectrification V x₀, fun x hx W W' h h' p a =>
      ⟨ShiftDesuspension.unit_ne_base _ hx h p, fun e =>
        ShiftDesuspension.unit_ne_base (ShiftDesuspension.ofSpectrification V x₀) hx (h.trans h') _
          (((ShiftDesuspension.ofSpectrification V x₀).unit.map_structureMap W W' h h' p a x).trans
            e)⟩⟩⟩

/-- Two models of `E ∧ X` are uniquely isomorphic: exactly one isomorphism of their spectra carries
every `e ∧ x` to `e ∧ x`. -/
theorem SmashWithSpace.existsUnique_iso {A : IndexingSet U} {E : Spectrum.{u, w} A} {X : Type v}
    [TopologicalSpace X] {x₀ : X} (P P' : SmashWithSpace E x₀) :
    ∃! i : P.spectrum ≅ P'.spectrum,
      ∀ V e x, i.hom.hom.map V (P.unit.map V (e, x)) = P'.unit.map V (e, x) := by
  let f := P.map P' (𝟙 E) ⟨.id X, rfl⟩
  let k := P'.map P (𝟙 E) ⟨.id X, rfl⟩
  refine ⟨⟨f, k, ?_, ?_⟩, P.map_unit P' (𝟙 E) ⟨.id X, rfl⟩, fun i hi => Iso.ext ?_⟩
  · exact (P.map_comp P' P _ _ _ _).symm.trans P.map_id
  · exact (P'.map_comp P P' _ _ _ _).symm.trans P'.map_id
  · exact P.hom_ext fun V e x => (hi V e x).trans (P.map_unit P' (𝟙 E) ⟨.id X, rfl⟩ V e x).symm

/-- The smash product is functorial: for `f : E → E'` and a based map `φ : X → X'` exactly one map
of spectra `E ∧ X → E' ∧ X'` sends every `e ∧ x` to `f(e) ∧ φ(x)`. -/
theorem SmashWithSpace.existsUnique_map {A : IndexingSet U} {E E' : Spectrum.{u, w} A}
    {X X' : Type v} [TopologicalSpace X] [TopologicalSpace X'] {x₀ : X} {x₀' : X'}
    (P : SmashWithSpace E x₀) (P' : SmashWithSpace E' x₀') (f : E ⟶ E')
    (φ : ContinuousMap.BasedMap x₀ x₀') :
    ∃! k : P.spectrum ⟶ P'.spectrum,
      ∀ V e x, k.hom.map V (P.unit.map V (e, x)) = P'.unit.map V (f.hom.map V e, φ.1 x) :=
  ⟨P.map P' f φ, P.map_unit P' f φ,
    fun _ hk => P.hom_ext fun V e x => (hk V e x).trans (P.map_unit P' f φ V e x).symm⟩

/-- A pairing `(E ∧ X)_pre → Y` with `X` locally compact is a map of prespectra `E → F(X, Y)`,
`e ↦ (x ↦ g(e, x))`, into the levelwise based mapping spaces. -/
theorem SpacePairingHom.exists_hom_function {A : IndexingSet U} {E Y : Prespectrum.{u, w} A}
    {X : Type w} [TopologicalSpace X] [LocallyCompactSpace X] {x₀ : X}
    (g : SpacePairingHom E x₀ Y) :
    ∃ f : E ⟶ Y.function x₀, ∀ V e x, (f.map V e).1 x = g.map V (e, x) :=
  ⟨SpacePairingHom.equivFunction g, fun _ _ _ => rfl⟩

/-- For a locally compact based space `X` the smash products `E ∧ X` are the values of a functor
that is left adjoint to the functor `F(X, -)` of based mapping spaces. -/
theorem SmashWithSpace.exists_adjunction (A : IndexingSet U) {X : Type u} [TopologicalSpace X]
    [LocallyCompactSpace X] (x₀ : X) :
    ∃ (L R : Spectrum.{u, u} A ⥤ Spectrum.{u, u} A) (_ : L ⊣ R),
      (∀ E, ∃ P : SmashWithSpace E x₀, P.spectrum = L.obj E) ∧
        ∀ Y, (R.obj Y).obj = Y.obj.function x₀ :=
  ⟨SmashWithSpace.functor x₀, SmashWithSpace.functionFunctor x₀,
    SmashWithSpace.functionAdjunction x₀, fun E => ⟨.ofSpectrification E x₀, rfl⟩, fun _ => rfl⟩

/-- `(E ∧ X) ∧ Y = E ∧ (X ∧ Y)` for compact Hausdorff based spaces `X` and `Y`, for all models:
exactly one isomorphism sends every `(e ∧ x) ∧ y` to `e ∧ (x ∧ y)`. -/
theorem SmashWithSpace.existsUnique_assoc {A : IndexingSet U} {E : Spectrum.{u, w} A}
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] {x₀ : X} {y₀ : Y} (P : SmashWithSpace E x₀)
    (Q : SmashWithSpace P.spectrum y₀) (R : SmashWithSpace E (SmashProduct.base x₀ y₀)) :
    ∃! i : Q.spectrum ≅ R.spectrum, ∀ V e x y,
      i.hom.hom.map V (Q.unit.map V (P.unit.map V (e, x), y)) =
        R.unit.map V (e, SmashProduct.mk x₀ y₀ x y) := by
  obtain ⟨i, hi, hi'⟩ := SmashWithSpace.existsUnique_iso (P.assoc Q) R
  refine ⟨i, fun V e x y => hi V e (SmashProduct.mk x₀ y₀ x y), fun k hk => hi' k fun V e q => ?_⟩
  induction q using Quot.ind with
  | mk q => exact hk V e q.1 q.2

/-- `S ∧ X = Σ^∞X` for a locally compact based space `X`, for all models: exactly one isomorphism
sends every `v ∧ x`, with `v` a point of the sphere `S^V`, to `v ∧ x`. -/
theorem SmashWithSpace.existsUnique_sphere {A : IndexingSet U} {X : Type w} [TopologicalSpace X]
    [LocallyCompactSpace X] {x₀ : X} (S : SuspensionSpectrum.{u, 0, w} A (∞ : Sphere 0))
    (P : SmashWithSpace S.spectrum x₀) (T : SuspensionSpectrum.{u, w, w} A x₀) :
    ∃! i : P.spectrum ≅ T.spectrum, ∀ V v x,
      i.hom.hom.map V (P.unit.map V (S.unit.map V (v, sphereZeroPt), x)) = T.unit.map V (v, x) := by
  obtain ⟨i, hi, hi'⟩ := SuspensionSpectrum.existsUnique_iso A (P.suspension S) T
  exact ⟨i, fun V v x => DFunLike.congr_fun (hi V) (v, x),
    fun k hk => hi' k fun V => ContinuousMap.ext fun p => hk V p.1 p.2⟩

/-- Over the universe `ℝ^∞`, indexed on all finite-dimensional subspaces, every spectrum has a smash
product with every based space `X`. In the smash products with the sphere spectrum the points
`v ∧ x`, with `v` in the sphere `S^V`, are identified exactly as in the space `S^V ∧ X`. -/
theorem SmashWithSpace.exists_realInfty :
    IsUniverse Models.RealInfty ∧
      (∀ (E : Spectrum.{0, 0} (IndexingSet.univ (U := Models.RealInfty))) (X : Type)
        [TopologicalSpace X] (x₀ : X), Nonempty (SmashWithSpace E x₀)) ∧
      ∃ S : SuspensionSpectrum.{0, 0, 0} (IndexingSet.univ (U := Models.RealInfty)) (∞ : Sphere 0),
        ∀ (X : Type) [TopologicalSpace X] (x₀ : X) (P : SmashWithSpace S.spectrum x₀) V v v' x x',
          P.unit.map V (S.unit.map V (v, sphereZeroPt), x) =
              P.unit.map V (S.unit.map V (v', sphereZeroPt), x') ↔
            SmashProduct.mk ∞ x₀ v x = SmashProduct.mk ∞ x₀ v' x' :=
  ⟨Models.isUniverse_realInfty, fun E _ _ x₀ => ⟨.ofSpectrification E x₀⟩,
    FoundationalLemmas.SphereLSpectrum.suspensionSphereZero _,
    fun _ _ _ P _ _ _ _ _ => P.sphere_unit_eq_iff⟩

open TopLevel in
/-- Over an indexing set with greatest member `T`, the smash product `E ∧ X` is the shift
desuspension `Σ_T (E_T ∧ X)` of the space `E_T ∧ X`. -/
noncomputable def SmashWithSpace.shiftOfTop {A : IndexingSet U} {T : A} (hT : ∀ W : A, W.1 ≤ T.1)
    {E : Spectrum.{u, w} A} {X : Type w} [TopologicalSpace X] {x₀ : X} (P : SmashWithSpace E x₀) :
    ShiftDesuspension.{u, w, w} T (SmashProduct.base (E.obj.base T) x₀) where
  spectrum := P.spectrum
  unit := shiftDesuspensionOfMap P.spectrum.obj T ⟨(Prespectrum.spaceSmashDesc P.unit).map T,
    (Prespectrum.spaceSmashDesc P.unit).map_base T⟩
  universal Z g := by
    let φ : ContinuousMap.BasedMap (SmashProduct.base (E.obj.base T) x₀) (Z.obj.base T) :=
      ⟨(g.map T le_rfl).comp ⟨fun q => (OnePoint.some 0, q), by fun_prop⟩, g.map_base T le_rfl _⟩
    have hφ : ∀ V e x a, Z.obj.structureMap V T (hT V)
        (((P.homEquiv Z).symm (smashPairing hT φ)).hom.map V (P.unit.map V (e, x)), a) =
          φ.1 (SmashProduct.mk _ x₀ (E.obj.structureMap V T (hT V) (e, a)) x) := fun V e x a => by
      rw [P.homEquiv_symm_unit]
      exact structureMap_smashLevel hT φ V e x a
    refine ⟨(P.homEquiv Z).symm (smashPairing hT φ), fun W h => ?_, fun f hf => ?_⟩
    · refine congrFun (congrFun (congrArg ShiftDesuspensionHom.map (ShiftDesuspensionHom.ext_level
        (g₁ := shiftDesuspensionComp _ ((P.homEquiv Z).symm (smashPairing hT φ)).hom) (g₂ := g)
        fun q => ?_)) W) h
      induction q using Quot.ind with
      | mk q =>
        refine (congrArg (((P.homEquiv Z).symm (smashPairing hT φ)).hom.map T)
          (P.spectrum.obj.structureMap_self T (P.unit.map T q))).trans ?_
        refine (Z.obj.structureMap_self T _).symm.trans ((hφ T q.1 q.2 (OnePoint.some 0)).trans ?_)
        exact congrArg (fun e => φ.1 (SmashProduct.mk _ x₀ e q.2)) (E.obj.structureMap_self T q.1)
    · refine P.hom_ext fun V e x => ext_top hT fun a => ?_
      rw [hφ]
      refine (f.hom.map_structureMap V T (hT V) (P.unit.map V (e, x), a)).symm.trans ?_
      refine (congrArg (f.hom.map T) ((P.unit.map_structureMap V T (hT V) (e, a) x).symm.trans
        (P.spectrum.obj.structureMap_self T _).symm)).trans ?_
      exact DFunLike.congr_fun (hf T le_rfl) (OnePoint.some 0, SmashProduct.mk _ x₀ _ x)

/-- **`E ∧ X` over the universe `ℝ` indexed on all its subspaces.** In every model, the level at `ℝ`
is the space `E_ℝ ∧ X`; the level at `0` is the space `Ω(E_ℝ ∧ X)` of based loops; and the structure
map `(E ∧ X)_0 ∧ S^ℝ → (E ∧ X)_ℝ` evaluates a loop. -/
theorem SmashWithSpace.exists_homeomorph_real {E : Spectrum.{0, w} (IndexingSet.univ (U := ℝ))}
    {X : Type w} [TopologicalSpace X] {x₀ : X} (P : SmashWithSpace E x₀) :
    ∃ (e₀ : P.spectrum.obj.space TopLevel.realBot ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ℝ)
        (SmashProduct.base (E.obj.base TopLevel.realTop) x₀))
      (e₁ : P.spectrum.obj.space TopLevel.realTop ≃ₜ
        SmashProduct (E.obj.base TopLevel.realTop) x₀),
      (∀ e x, e₁ (P.unit.map TopLevel.realTop (e, x)) = SmashProduct.mk _ x₀ e x) ∧
        ∀ (y : P.spectrum.obj.space TopLevel.realBot)
          (a : ↥(TopLevel.realTop.1 ⊓ TopLevel.realBot.1ᗮ)),
          e₁ (P.spectrum.obj.structureMap TopLevel.realBot TopLevel.realTop le_top
            (y, OnePoint.some a)) = (e₀ y).1 (OnePoint.some (a : ℝ)) := by
  obtain ⟨e₀, e₁, h₁, h₀⟩ :=
    ShiftDesuspension.exists_homeomorph_real (SmashWithSpace.shiftOfTop TopLevel.real_le_top P)
  refine ⟨e₀, e₁, fun e x => ?_, h₀⟩
  exact (congrArg e₁ (P.spectrum.obj.structureMap_self _ _).symm).trans
    (h₁ (SmashProduct.mk _ x₀ e x))

end CoordinateFree.Sanity
