import Canon.AlgebraicTopology.Spectrum.HInfinity.Basic
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.ZMod.Defs

universe u v

open CategoryTheory Bundle Topology

noncomputable section

namespace CoordinateFree.Sanity

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- The topology of `S_U(E, F)` is the one induced by the levels `f ↦ (f_V)_V` into
`∏_V map(E_V, F_V)`. -/
theorem homSpace_isInducing {A : IndexingSet U} (E F : Spectrum.{u, v} A) :
    IsInducing fun f : (Spectrum.homSpace E F).right => fun V => (f : E ⟶ F).hom.map V :=
  ⟨induced_compose⟩

/-- The basepoint of `S_U(E, F)` is a zero map: `* ≫ g = *`. -/
theorem homSpace_pt_comp {A : IndexingSet U} (E F G : Spectrum.{u, v} A) (g : F ⟶ G) :
    ((Spectrum.homSpace E F).pt : E ⟶ F) ≫ g = (Spectrum.homSpace E G).pt :=
  ObjectProperty.hom_ext _
    (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun _ => g.hom.map_base V))

/-- `S_U(E, F)` is a point when every level of `F` is a point. -/
theorem homSpace_subsingleton {A : IndexingSet U} (E F : Spectrum.{u, v} A)
    (hF : ∀ V, Subsingleton (F.obj.space V)) : Subsingleton (Spectrum.homSpace E F).right :=
  ⟨fun _ _ => ObjectProperty.hom_ext _
    (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun _ => (hF V).elim _ _))⟩

/-- Precomposition with `h : E' → E` is a continuous map `S_U(E, F) → S_U(E', F)`. -/
theorem continuous_homSpace_precomp {A : IndexingSet U} {E' E : Spectrum.{u, v} A}
    (F : Spectrum.{u, v} A) (h : E' ⟶ E) :
    Continuous fun f : (Spectrum.homSpace E F).right =>
      ((h ≫ (f : E ⟶ F) : E' ⟶ F) : (Spectrum.homSpace E' F).right) :=
  continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun V =>
    (ContinuousMap.continuous_precomp (h.hom.map V)).comp
      ((continuous_apply V).comp (continuous_induced_dom.comp continuous_induced_dom))))

/-- Precomposition with `h : E' → E` is based: `h ≫ * = *`. -/
theorem homSpace_precomp_pt {A : IndexingSet U} {E' E : Spectrum.{u, v} A}
    (F : Spectrum.{u, v} A) (h : E' ⟶ E) :
    h ≫ ((Spectrum.homSpace E F).pt : E ⟶ F) = (Spectrum.homSpace E' F).pt :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl))

/-- Postcomposition with `g : F → F'` is a continuous map `S_U(E, F) → S_U(E, F')`. -/
theorem continuous_homSpace_postcomp {A : IndexingSet U} (E : Spectrum.{u, v} A)
    {F F' : Spectrum.{u, v} A} (g : F ⟶ F') :
    Continuous fun f : (Spectrum.homSpace E F).right =>
      (((f : E ⟶ F) ≫ g : E ⟶ F') : (Spectrum.homSpace E F').right) :=
  continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun V =>
    (ContinuousMap.continuous_postcomp (g.hom.map V)).comp
      ((continuous_apply V).comp (continuous_induced_dom.comp continuous_induced_dom))))

/-- Precomposition `f ↦ h ≫ f` as a continuous map `S_U(E, F) → S_U(E', F)`. -/
def precompCM {A : IndexingSet U} {E' E : Spectrum.{u, v} A} (F : Spectrum.{u, v} A)
    (h : E' ⟶ E) : C(E ⟶ F, E' ⟶ F) :=
  ⟨fun f => h ≫ f, continuous_homSpace_precomp F h⟩

/-- Over the empty base the Thom space is the point `∞`, so every Thom spectrum `X^{ξ - W}` is
initial: there is exactly one map from it to any spectrum. -/
theorem thomSpectrum_unique_hom {B : Type*} [TopologicalSpace B] [IsEmpty B] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] (W : 𝕌) (T : ThomSpectrum F E W)
    (Y : Spectrum 𝕌) : Nonempty (Unique (T.spectrum ⟶ Y)) := by
  have hpt : ∀ x : ThomSpace F E, x = none := fun x => by
    cases x with
    | none => rfl
    | some v => exact isEmptyElim v.proj
  let g : ShiftDesuspensionHom (X := ThomSpace F E) W none Y.obj :=
    { map V _ := ContinuousMap.const _ (Y.obj.base V)
      map_infty _ _ _ := rfl
      map_base _ _ _ := rfl
      map_structureMap V V' _ h' _ a _ := (Y.obj.structureMap_base V V' h' _).symm }
  have key : ∀ f : T.spectrum ⟶ Y, ∀ V h, (f.hom.map V).comp (T.unit.map V h) = g.map V h :=
    fun f V h => ContinuousMap.ext fun q => by
      obtain ⟨p, x⟩ := q
      change f.hom.map V (T.unit.map V h (p, x)) = Y.obj.base V
      rw [hpt x, T.unit.map_base V h p]
      exact f.hom.map_base V
  obtain ⟨f, hf, -⟩ := T.universal Y g
  exact ⟨⟨⟨f⟩, fun f' => (T.universal Y g).unique (key f') hf⟩⟩

/-- Over a point, with rank zero, `Tξ = S⁰`, so maps `X^{ξ - W} → Y` are the points of `Y_W`: a
non-base point `y ∈ Y_W` gives a map other than the zero map. So a Thom spectrum over a nonempty
base is not the zero spectrum. -/
theorem thomSpectrum_point_exists_ne (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Unique F] (W : 𝕌) (T : ThomSpectrum F (Bundle.Trivial Unit F) W) (Y : Spectrum 𝕌)
    (y : Y.obj.space W) (hy : y ≠ Y.obj.base W) : ∃ f g : T.spectrum ⟶ Y, f ≠ g := by
  have : DiscreteTopology (ThomSpace F (Bundle.Trivial Unit F)) := by
    have : Subsingleton (TotalSpace F (Bundle.Trivial Unit F)) :=
      ⟨fun ⟨a, x⟩ ⟨b, z⟩ => by rw [Subsingleton.elim x z]⟩
    exact discreteTopology_iff_forall_isOpen.2 fun s => ⟨isOpen_discrete _, fun _ _ =>
      ⟨Set.univ, Filter.univ_mem, Set.univ, isCompact_univ, fun _ _ _ => trivial⟩⟩
  let g₀ : ShiftDesuspensionHom (X := ThomSpace F (Bundle.Trivial Unit F)) W none Y.obj :=
    { map V _ := ContinuousMap.const _ (Y.obj.base V)
      map_infty _ _ _ := rfl
      map_base _ _ _ := rfl
      map_structureMap V V' _ h' _ _ _ := (Y.obj.structureMap_base V V' h' _).symm }
  have hc : ∀ V (h : W.1 ≤ V.1), Continuous fun q : OnePoint ↥(V.1 ⊓ W.1ᗮ) ×
      ThomSpace F (Bundle.Trivial Unit F) =>
        Option.elim q.2 (Y.obj.base V) fun _ => Y.obj.structureMap W V h (y, q.1) :=
    fun V h => continuous_prod_of_discrete_right.2 fun x => by
      cases x with
      | none => exact continuous_const
      | some _ =>
        exact (Y.obj.structureMap W V h).continuous.comp (continuous_const.prodMk continuous_id)
  let g₁ : ShiftDesuspensionHom (X := ThomSpace F (Bundle.Trivial Unit F)) W none Y.obj :=
    { map V h := ⟨_, hc V h⟩
      map_infty V h x := by
        cases x with
        | none => rfl
        | some _ => exact Y.obj.structureMap_infty W V h y
      map_base _ _ _ := rfl
      map_structureMap V V' h h' p a x := by
        cases x with
        | none => exact (Y.obj.structureMap_base V V' h' _).symm
        | some _ => exact (Y.obj.structureMap_trans W V V' h h' y p a).symm }
  obtain ⟨f₀, hf₀, -⟩ := T.universal Y g₀
  obtain ⟨f₁, hf₁, -⟩ := T.universal Y g₁
  refine ⟨f₀, f₁, fun h => hy ?_⟩
  have e₀ := congrArg (fun k => k (OnePoint.some 0, some default)) (hf₀ W le_rfl)
  have e₁ := congrArg (fun k => k (OnePoint.some 0, some default)) (hf₁ W le_rfl)
  simp only [ContinuousMap.comp_apply] at e₀ e₁
  rw [h, e₁] at e₀
  exact (Y.obj.structureMap_self W y).symm.trans e₀

open Representation in
/-- Over the free `Σ₂`-space `Σ₂`, the fibre of `V_std` is `ℂ²`: `[1, e₀] ≠ [1, e₁]`. -/
theorem standardBundle_free_ne :
    (Quotient.mk _ (1, MonoidAlgebra.single 0 1) : standardBundle 2 (Equiv.Perm (Fin 2))) ≠
      Quotient.mk _ (1, MonoidAlgebra.single 1 1) := by
  intro h
  obtain ⟨g, hg⟩ := Quotient.exact h
  simp only [Prod.mk.injEq, smul_eq_mul, mul_one] at hg
  obtain ⟨rfl, hg⟩ := hg
  rw [map_one, Module.End.one_apply, MonoidAlgebra.single_left_inj one_ne_zero] at hg
  exact absurd hg (by decide)

open Representation in
/-- Over the one-point `Σ₂`-space, `Σ₂` permutes the coordinates of `V_std`: `[*, e₀] = [*, e₁]`. -/
theorem standardBundle_point_swap :
    (Quotient.mk _ ((), MonoidAlgebra.single 0 1) : standardBundle 2 Unit) =
      Quotient.mk _ ((), MonoidAlgebra.single 1 1) :=
  Quotient.sound ⟨Equiv.swap 0 1, by
    simp only [ofMulAction_single, Equiv.Perm.smul_def, Equiv.swap_apply_left]⟩

open Representation in
/-- Over the one-point `ℤ/2`-space, `ℤ/2` permutes the basis of `V_reg = ℂ[ℤ/2]`:
`[*, δ₀] = [*, δ₁]`. -/
theorem regularBundle_point :
    (Quotient.mk _ ((), MonoidAlgebra.single 1 1) : regularBundle (Multiplicative (ZMod 2)) Unit) =
      Quotient.mk _ ((), MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) :=
  Quotient.sound ⟨Multiplicative.ofAdd 1, by simp only [smul_eq_mul, ofMulAction_single, mul_one]⟩

section Fiber

variable {G : Type*} [Group G] {W : Type*} [AddCommMonoid W] [Module ℂ W]
  (ρ : Representation ℂ G W) (P : Type*) [MulAction G P] [IsCancelSMul G P]

open Representation in
/-- `w ↦ [p, w]` is `w ↦ [b.out, ρ(g) w]` for `b.out = g • p`. -/
theorem fiberMk_eq (p : P) {b : MulAction.orbitRel.Quotient G P}
    (hp : Quotient.mk (MulAction.orbitRel G P) p = b) :
    ∃ g : G, ∀ w : W, BorelBundle.fiberMk ρ P p hp w =
      BorelBundle.fiberEquiv ρ P (Quotient.out b) (Quotient.out_eq b) (ρ g w) := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
    (Quotient.exact ((Quotient.out_eq b).trans hp.symm))
  exact ⟨g, fun w => Subtype.ext (Quotient.sound ⟨g, by rw [hg]⟩)⟩

open Representation in
/-- For every point `p` over `b` (not only the chosen one), `w ↦ [p, w]` is additive for the
transported structure on `π⁻¹(b)`. -/
theorem fiberMk_add (p : P) {b : MulAction.orbitRel.Quotient G P}
    (hp : Quotient.mk (MulAction.orbitRel G P) p = b) (w w' : W) :
    BorelBundle.fiberMk ρ P p hp (w + w') =
      BorelBundle.fiberMk ρ P p hp w + BorelBundle.fiberMk ρ P p hp w' := by
  obtain ⟨g, hg⟩ := fiberMk_eq ρ P p hp
  rw [hg, hg, hg, map_add, Equiv.add_def, Equiv.symm_symm, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

open Representation in
/-- For every point `p` over `b` (not only the chosen one), `w ↦ [p, w]` is `ℂ`-linear for the
transported structure on `π⁻¹(b)`: the linear structure does not depend on the representative. -/
theorem fiberMk_smul (p : P) {b : MulAction.orbitRel.Quotient G P}
    (hp : Quotient.mk (MulAction.orbitRel G P) p = b) (c : ℂ) (w : W) :
    BorelBundle.fiberMk ρ P p hp (c • w) = c • BorelBundle.fiberMk ρ P p hp w := by
  obtain ⟨g, hg⟩ := fiberMk_eq ρ P p hp
  rw [hg, hg, map_smul, Equiv.smul_def, Equiv.symm_symm, Equiv.symm_apply_apply]

end Fiber

open Representation in
/-- The fibres of `V_std` over `BΣₙ` are `n`-dimensional complex vector spaces. -/
theorem finrank_standardFiber (n : ℕ) (P : Type*) [TopologicalSpace P]
    [MulAction (Equiv.Perm (Fin n)) P] [ContinuousConstSMul (Equiv.Perm (Fin n)) P]
    [IsCancelSMul (Equiv.Perm (Fin n)) P]
    (b : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) P) :
    Module.finrank ℂ (standardFiber n P b) = n := by
  rw [← ((BorelBundle.fiberEquiv _ P (Quotient.out b) (Quotient.out_eq b)).symm.linearEquiv
    ℂ).symm.finrank_eq, (MonoidAlgebra.coeffLinearEquiv ℂ).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_fin]

open Representation in
/-- The fibres of `V_reg` over `BA` are `|A|`-dimensional complex vector spaces. -/
theorem finrank_regularFiber (A : Type*) [CommGroup A] [Fintype A] (P : Type*)
    [TopologicalSpace P] [MulAction A P] [ContinuousConstSMul A P] [IsCancelSMul A P]
    (b : MulAction.orbitRel.Quotient A P) :
    Module.finrank ℂ (regularFiber A P b) = Fintype.card A := by
  rw [← ((BorelBundle.fiberEquiv _ P (Quotient.out b) (Quotient.out_eq b)).symm.linearEquiv
    ℂ).symm.finrank_eq, (MonoidAlgebra.coeffLinearEquiv ℂ).finrank_eq,
    Module.finrank_finsupp_self]

variable [IsUniverse U]

variable {SH : Type*} [Category SH] {L : Spectrum.{u, v} 𝕌 ⥤ SH}

end CoordinateFree.Sanity
