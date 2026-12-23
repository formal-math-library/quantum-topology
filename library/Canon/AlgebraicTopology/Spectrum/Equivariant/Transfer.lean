import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Canon.AlgebraicTopology.Spectrum.Global.Basic
import Mathlib.Topology.Connected.PathConnected


open CategoryTheory OnePoint
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

noncomputable section

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G]

def restrict (H : Subgroup G) : OrthogonalGSpectrum.{u} G ⥤ OrthogonalGSpectrum.{u} H :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Action.res _ H.subtype) fun X n =>
    (X.property n).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

instance : DiscreteTopology (𝕊 0) :=
  haveI : Finite (Fin 0 → ℝ) := Finite.of_subsingleton
  haveI : Finite (𝕊 0) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
  Finite.instDiscreteTopology


variable (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))

abbrev Frame.zero : Frame U ρU where
  n := 0
  v := Fin.elim0
  orthonormal := ⟨fun i => i.elim0, fun i => i.elim0⟩
  ρ := 1
  frame_equivariant g y := by
    simp only [Finset.univ_eq_empty, MonoidHom.one_apply, OneMemClass.coe_one, Matrix.one_mulVec,
      Finset.sum_empty, map_zero]

def GMap.ofFixed (X : OrthogonalGSpectrum.{u} G) (x : X.obj.V.X 0)
    (hx : ∀ g, (X.obj.ρ g).f 0 x = x) : GMap X (1 : G →* O(0)) where
  toFun w := w.elim (X.obj.V.base 0) fun _ => x
  continuous_toFun := continuous_of_discreteTopology
  map_infty := rfl
  equivariant g w := by
    induction w using OnePoint.rec with
    | infty =>
      simp only [MonoidHom.one_apply, OneMemClass.coe_one, OnePoint.map_infty, elim_infty,
        diagonalAct, (X.obj.ρ g).f_base, X.obj.V.act_base]
    | coe v =>
      simp only [MonoidHom.one_apply, OneMemClass.coe_one, map_some, Matrix.one_mulVec, elim_some,
        diagonalAct, hx, X.obj.V.act_one]

variable {U ρU}

structure SuspensionSpectrum (Y : Type u) [TopologicalSpace Y] [MulAction G Y] where
  spectrum : OrthogonalGSpectrum.{u} G
  unit : C(Y, spectrum.obj.V.X 0)
  unit_smul : ∀ (g : G) y, (spectrum.obj.ρ g).f 0 (unit y) = unit (g • y)
  level_bijective : ∀ n, Function.Bijective fun p : Option (Y × (Fin n → ℝ)) =>
    p.elim (spectrum.obj.V.base n) fun q => spectrum.obj.V.σ 0 n n (zero_add n) (unit q.1) q.2
  level_quotient : ∀ n, Topology.IsQuotientMap fun p : 𝕊 n × (Y ⊕ Unit) =>
    Sum.elim (fun y => spectrum.obj.V.σ 0 n n (zero_add n) (unit y) p.1)
      (fun _ => spectrum.obj.V.base n) p.2

def SuspensionSpectrum.stabilizationMap {Y : Type u} [TopologicalSpace Y] [MulAction G Y]
    (S : SuspensionSpectrum.{u} Y) (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ρU : G →* (U ≃ₗᵢ[ℝ] U)) :
    ZerothHomotopy (MulAction.fixedPoints G Y) → S.spectrum.stableHomotopyGroupZero U ρU :=
  let f := fun y : MulAction.fixedPoints G Y => GMap.ofFixed S.spectrum (S.unit y)
    fun g => (S.unit_smul g y).trans (congrArg S.unit (y.2 g))
  Quotient.lift (fun y => Quot.mk _ ⟨Frame.zero U ρU, f y⟩) fun a b hab =>
    Quot.sound (.homotopy _ _ _ ⟨fun p => (f (hab.somePath p.1)).toFun p.2,
      continuous_prod_of_discrete_right.2 fun w => by
        induction w using OnePoint.rec with
        | infty => exact continuous_const
        | coe v => exact S.unit.continuous.comp (continuous_subtype_val.comp (Path.continuous _)),
      fun _ => rfl, fun t g w => (f _).equivariant g w,
      fun w => congrArg (fun y => (f y).toFun w) hab.somePath.source,
      fun w => congrArg (fun y => (f y).toFun w) hab.somePath.target⟩)

/-- `U`, with the action `ρU` of `G`, is a *complete `G`-universe*: `ρU` is the action of a
`G`-universe (so it is continuous, `U` has countably infinite dimension and is the union of its
finite-dimensional invariant subspaces), and every finite-dimensional orthogonal representation of
`G` embeds in `U` by an equivariant linear isometry. The source takes `G` compact Lie; here `G` is
any group with a topology. -/
def IsCompleteUniverse (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ρU : G →* (U ≃ₗᵢ[ℝ] U)) : Prop :=
  ∃ 𝒰 : CoordinateFree.GUniverse G U, 𝒰.act = ρU ∧ 𝒰.IsComplete

def SuspensionSpectrum.stabilizationMapComplete {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] (S : SuspensionSpectrum.{u} Y) (U : Type) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U)) (_hU : IsCompleteUniverse U ρU) :
    ZerothHomotopy (MulAction.fixedPoints G Y) → S.spectrum.stableHomotopyGroupZero U ρU :=
  S.stabilizationMap U ρU

end OrthogonalGSpectrum
