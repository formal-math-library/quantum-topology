import Canon.Lemmas.Covering.Equivariant
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Tactic.Group

/-!
# Classification of quotient covering maps by their holonomy

Let `p : E → X` and `p' : E' → X` be quotient covering maps for actions of the same group `G`
(`IsQuotientCoveringMap`: regular coverings, principal bundles with discrete structure group).
For a point `e` of the fibre over `x`, Mathlib's
`IsQuotientCoveringMap.fundamentalGroupToMulOpposite` is the holonomy homomorphism
`FundamentalGroup X x →* Gᵐᵒᵖ` at `e`.

Over a path-connected and locally path-connected base this file proves:

* a continuous `G`-equivariant map over the base is determined by its value at one point
  (`IsQuotientCoveringMap.eq_of_equivariant`);
* such a map sending `e` to `e'` exists if and only if the holonomies at `e` and `e'` agree
  (`IsQuotientCoveringMap.exists_equivariant_map_iff`);
* such a map exists at all if and only if the two holonomies are conjugate
  (`IsQuotientCoveringMap.exists_equivariant_iff_conj`);
* the equivariant continuous self-maps over the base correspond to the centraliser of the image
  of the holonomy (`IsQuotientCoveringMap.selfMapEquivCentralizer`).
-/

open Topology unitInterval

namespace IsCoveringMap

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X}

/-- The monodromy of a covering map along (the class of) a path is the end point of any
continuous lift of the path starting at the given point of the fibre. -/
theorem monodromy_mk_eq_of_lift (cov : IsCoveringMap p) {x y : X} (γ : Path x y) (e : p ⁻¹' {x})
    {Γ : I → E} (hΓ : Continuous Γ) (hΓp : ∀ t, p (Γ t) = γ t) (hΓ0 : Γ 0 = e) :
    (cov.monodromy (Path.Homotopic.Quotient.mk γ) e : E) = Γ 1 := by
  have h0 : (γ : C(I, X)) 0 = p e := by simpa using e.2.symm
  have := (cov.eq_liftPath_iff (γ := γ) (e := e) h0).mpr ⟨hΓ, funext hΓp, hΓ0⟩
  rw [this]
  rfl

/-- Monodromy does not see a change of the end points of a path class along equalities. -/
theorem monodromy_cast (cov : IsCoveringMap p) {x y x' y' : X} (γ : Path.Homotopic.Quotient x y)
    (hx : x' = x) (hy : y' = y) (a : p ⁻¹' {x'}) :
    (cov.monodromy (γ.cast hx hy) a : E) = cov.monodromy γ ⟨a, a.2.trans hx⟩ := by
  subst hx hy
  simp

/-- A continuous map between covering spaces over the same base commutes with monodromy. -/
theorem map_monodromy (cov : IsCoveringMap p) (cov' : IsCoveringMap p') {φ : E → E'}
    (hφ : Continuous φ) (hφp : ∀ a, p' (φ a) = p a) {x y : X}
    (γ : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    φ (cov.monodromy γ e) = cov'.monodromy γ ⟨φ e, (hφp e).trans e.2⟩ := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  have h0 : (γ : C(I, X)) 0 = p e := by simpa using e.2.symm
  symm
  rw [cov'.monodromy_mk_eq_of_lift γ ⟨φ e, (hφp e).trans e.2⟩
    (Γ := φ ∘ cov.liftPath γ e h0) (hφ.comp (cov.liftPath γ e h0).continuous)
    (fun t => by
      rw [Function.comp_apply, hφp]
      exact congr_fun (cov.liftPath_lifts γ e h0) t)
    (by simp [cov.liftPath_zero])]
  rfl

/-- Monodromy along a path that stays inside the target of a local inverse of the covering map
is given by that local inverse. -/
theorem monodromy_mk_eq_symm_apply (cov : IsCoveringMap p) (f : OpenPartialHomeomorph E X)
    (hf : ∀ z ∈ f.source, p z = f z) {a : E} (ha : a ∈ f.source) {y : X} (γ : Path (p a) y)
    (hγ : ∀ t, γ t ∈ f.target) :
    (cov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨a, rfl⟩ : E) = f.symm y := by
  have hc : Continuous (fun t : I => f.symm (γ t)) :=
    f.continuousOn_symm.comp_continuous γ.continuous hγ
  rw [cov.monodromy_mk_eq_of_lift γ ⟨a, rfl⟩ hc
    (fun t => by rw [hf _ (f.map_target (hγ t)), f.right_inv (hγ t)])
    (by simp [hf a ha, f.left_inv ha])]
  simp

/-- A map between covering spaces of a locally path-connected space that commutes with the
projections and with monodromy along all paths is continuous. -/
theorem continuous_of_map_monodromy [LocallyPathConnectedSpace X] (cov : IsCoveringMap p)
    (cov' : IsCoveringMap p') {φ : E → E'} (hφp : ∀ a, p' (φ a) = p a)
    (hφ : ∀ (a : E) (y : X) (γ : Path.Homotopic.Quotient (p a) y),
      φ (cov.monodromy γ ⟨a, rfl⟩) = cov'.monodromy γ ⟨φ a, hφp a⟩) :
    Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨f, ha, hf⟩ := cov.isLocalHomeomorph a
  obtain ⟨f', ha', hf'⟩ := cov'.isLocalHomeomorph (φ a)
  have hxf : p a ∈ f.target := by rw [hf]; exact f.map_source ha
  have hxf' : p a ∈ f'.target := by rw [← hφp a, hf']; exact f'.map_source ha'
  set U : Set X := f.target ∩ f'.target with hU
  have hUo : IsOpen U := f.open_target.inter f'.open_target
  have hxU : p a ∈ U := ⟨hxf, hxf'⟩
  set V : Set X := pathComponentIn U (p a) with hV
  have hVo : IsOpen V := hUo.pathComponentIn (p a)
  have hxV : p a ∈ V := mem_pathComponentIn_self hxU
  have hW : f.source ∩ p ⁻¹' V ∈ 𝓝 a :=
    Filter.inter_mem (f.open_source.mem_nhds ha) ((hVo.preimage cov.continuous).mem_nhds hxV)
  have key : ∀ b ∈ f.source ∩ p ⁻¹' V, φ b = f'.symm (p b) := by
    rintro b ⟨hb, hbV⟩
    obtain ⟨γ, hγ⟩ : JoinedIn U (p a) (p b) := hbV
    have h1 : (cov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨a, rfl⟩ : E) = b := by
      rw [cov.monodromy_mk_eq_symm_apply f (fun z _ => congr_fun hf z) ha γ (fun t => (hγ t).1),
        hf, f.left_inv hb]
    have h2 : (cov'.monodromy (Path.Homotopic.Quotient.mk γ) ⟨φ a, hφp a⟩ : E') =
        f'.symm (p b) := by
      have := cov'.monodromy_mk_eq_symm_apply f' (fun z _ => congr_fun hf' z) ha'
        (γ.cast (hφp a) rfl) (fun t => (hγ t).2)
      rw [← this, ← cov'.monodromy_cast (Path.Homotopic.Quotient.mk γ) (hφp a) rfl ⟨φ a, rfl⟩]
      rfl
    rw [← h2, ← hφ a (p b) (Path.Homotopic.Quotient.mk γ), h1]
  have hc : ContinuousAt (fun b => f'.symm (p b)) a :=
    (f'.continuousAt_symm hxf').comp cov.continuous.continuousAt
  exact hc.congr (Filter.eventuallyEq_of_mem hW (fun b hb => (key b hb).symm))

end IsCoveringMap

namespace IsQuotientCoveringMap

open MulOpposite

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X} {G : Type*} [Group G] [MulAction G E] [MulAction G E']

section Basic

variable (hp : IsQuotientCoveringMap p G)
include hp

/-- Monodromy commutes with the group action, stated for points of the total space. -/
theorem monodromy_smul {x y : X} (γ : Path.Homotopic.Quotient x y) (a : p ⁻¹' {x}) (g : G) :
    (hp.isCoveringMap.monodromy γ ⟨g • (a : E), (hp.map_smul g).trans a.2⟩ : E) =
      g • (hp.isCoveringMap.monodromy γ a : E) :=
  congr_arg Subtype.val (hp.monodromy_toPermFiber (g := g) (γ := γ) (e := a))

/-- Two path classes with the same end points move a point of the fibre to points that differ by
the holonomy of the loop formed by the two classes. -/
theorem monodromy_eq_smul_monodromy {x y : X} (e : p ⁻¹' {x})
    (γ γ' : Path.Homotopic.Quotient x y) :
    (hp.isCoveringMap.monodromy γ' e : E) =
      (hp.fundamentalGroupToMulOpposite e (FundamentalGroup.fromPath (γ'.trans γ.symm))).unop •
        (hp.isCoveringMap.monodromy γ e : E) := by
  have h1 : γ' = (γ'.trans γ.symm).trans γ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  conv_lhs => rw [h1, hp.isCoveringMap.monodromy_trans_apply]
  rw [← hp.monodromy_smul γ e]
  congr 2
  exact Subtype.ext (hp.unop_fundamentalGroupToMulOpposite_smul
    (γ := FundamentalGroup.fromPath (γ'.trans γ.symm))).symm

/-- Over a path-connected base every point of the total space is a translate of a point reached
from a given point `e` by monodromy. -/
theorem exists_smul_monodromy_eq [PathConnectedSpace X] {x y : X} (e : p ⁻¹' {x})
    (a : p ⁻¹' {y}) :
    ∃ (γ : Path.Homotopic.Quotient x y) (h : G),
      h • (hp.isCoveringMap.monodromy γ e : E) = a := by
  let γ : Path.Homotopic.Quotient x y := .mk (PathConnectedSpace.somePath x y)
  exact ⟨γ, hp.fiberEquivGroup (hp.isCoveringMap.monodromy γ e) a,
    hp.fiberEquivGroup_smul_self _⟩

/-- The holonomy at a translated base point is the conjugate holonomy. -/
theorem fundamentalGroupToMulOpposite_smul {x : X} (e : p ⁻¹' {x}) (g : G)
    (γ : FundamentalGroup X x) :
    hp.fundamentalGroupToMulOpposite ⟨g • (e : E), (hp.map_smul g).trans e.2⟩ γ =
      (op g)⁻¹ * hp.fundamentalGroupToMulOpposite e γ * op g := by
  rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff, hp.monodromy_smul,
    ← hp.unop_fundamentalGroupToMulOpposite_smul]
  simp [mul_smul]

end Basic

end IsQuotientCoveringMap

namespace IsQuotientCoveringMap

open MulOpposite

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X} {G : Type*} [Group G] [MulAction G E] [MulAction G E']

section Map

variable (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G)

/-- A continuous equivariant map over the base carries the holonomy at a point to the holonomy
at its image. -/
theorem fundamentalGroupToMulOpposite_eq_of_map {φ : E → E'} (hφ : Continuous φ)
    (hφp : ∀ a, p' (φ a) = p a) (hφG : ∀ (g : G) (a : E), φ (g • a) = g • φ a) {x : X}
    (e : p ⁻¹' {x}) (he' : φ e ∈ p' ⁻¹' {x}) :
    hp.fundamentalGroupToMulOpposite e = hp'.fundamentalGroupToMulOpposite ⟨φ e, he'⟩ := by
  ext γ
  symm
  refine hp'.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr ?_
  have h1 := hp.isCoveringMap.map_monodromy hp'.isCoveringMap hφ hφp γ e
  rw [← hφG, hp.unop_fundamentalGroupToMulOpposite_smul]
  exact h1

include hp hp' in
/-- Over a path-connected base, two continuous equivariant maps over the base that agree at one
point are equal. -/
theorem eq_of_equivariant [PathConnectedSpace X] {φ ψ : E → E'} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hφp : ∀ a, p' (φ a) = p a) (hψp : ∀ a, p' (ψ a) = p a)
    (hφG : ∀ (g : G) (a : E), φ (g • a) = g • φ a) (hψG : ∀ (g : G) (a : E), ψ (g • a) = g • ψ a)
    {e : E} (h : φ e = ψ e) : φ = ψ := by
  funext a
  obtain ⟨γ, g, hg⟩ :=
    exists_smul_monodromy_eq hp (⟨e, rfl⟩ : p ⁻¹' {p e}) (⟨a, rfl⟩ : p ⁻¹' {p a})
  have hg' : a = g • (hp.isCoveringMap.monodromy γ ⟨e, rfl⟩ : E) := hg.symm
  rw [hg', hφG, hψG, hp.isCoveringMap.map_monodromy hp'.isCoveringMap hφ hφp,
    hp.isCoveringMap.map_monodromy hp'.isCoveringMap hψ hψp]
  congr 3
  exact Subtype.ext h

variable [PathConnectedSpace X] {x : X} (e : p ⁻¹' {x}) (e' : p' ⁻¹' {x})

/-- Auxiliary construction for `exists_equivariant_map`: the map determined by sending the
translate by `h` of the point reached from `e` along a path class to the translate by `h` of the
point reached from `e'` along the same class. -/
noncomputable def mapOfFiberPoints (a : E) : E' :=
  hp.fiberEquivGroup
      (hp.isCoveringMap.monodromy (.mk (PathConnectedSpace.somePath x (p a))) e) ⟨a, rfl⟩ •
    (hp'.isCoveringMap.monodromy (.mk (PathConnectedSpace.somePath x (p a))) e' : E')

variable (H : hp.fundamentalGroupToMulOpposite e = hp'.fundamentalGroupToMulOpposite e')
include H

/-- The auxiliary map does not depend on the path class used to reach the fibre of `a`, when the
two holonomies agree. -/
theorem mapOfFiberPoints_apply (a : E) (γ : Path.Homotopic.Quotient x (p a)) :
    mapOfFiberPoints hp hp' e e' a =
      hp.fiberEquivGroup (hp.isCoveringMap.monodromy γ e) ⟨a, rfl⟩ •
        (hp'.isCoveringMap.monodromy γ e' : E') := by
  set γ₀ : Path.Homotopic.Quotient x (p a) := .mk (PathConnectedSpace.somePath x (p a))
  set c : G := (hp.fundamentalGroupToMulOpposite e
    (FundamentalGroup.fromPath (γ.trans γ₀.symm))).unop with hc
  have h1 : (hp.isCoveringMap.monodromy γ e : E) = c • (hp.isCoveringMap.monodromy γ₀ e : E) :=
    hp.monodromy_eq_smul_monodromy e γ₀ γ
  have h2 : (hp'.isCoveringMap.monodromy γ e' : E') =
      c • (hp'.isCoveringMap.monodromy γ₀ e' : E') := by
    rw [hc, H]
    exact hp'.monodromy_eq_smul_monodromy e' γ₀ γ
  set h : G := hp.fiberEquivGroup (hp.isCoveringMap.monodromy γ e) ⟨a, rfl⟩ with hh
  set h₀ : G := hp.fiberEquivGroup (hp.isCoveringMap.monodromy γ₀ e) ⟨a, rfl⟩ with hh₀
  have e1 : h • (hp.isCoveringMap.monodromy γ e : E) = a := hp.fiberEquivGroup_smul_self _
  have e2 : h₀ • (hp.isCoveringMap.monodromy γ₀ e : E) = a := hp.fiberEquivGroup_smul_self _
  have e3 : h₀ = h * c := by
    have := hp.isCancelSMul
    apply IsCancelSMul.right_cancel _ _ (hp.isCoveringMap.monodromy γ₀ e : E)
    rw [e2, mul_smul, ← h1, e1]
  change h₀ • (hp'.isCoveringMap.monodromy γ₀ e' : E') = _
  rw [h2, e3, mul_smul]

/-- Value of the auxiliary map at a point written as a translate of a point reached by monodromy
from `e`. -/
theorem mapOfFiberPoints_eq_of_eq_smul (a : E) {y : X} (γ : Path.Homotopic.Quotient x y) (h : G)
    (ha : a = h • (hp.isCoveringMap.monodromy γ e : E)) :
    mapOfFiberPoints hp hp' e e' a = h • (hp'.isCoveringMap.monodromy γ e' : E') := by
  have hy : p a = y := by
    rw [ha]; exact (hp.map_smul h).trans (hp.isCoveringMap.monodromy γ e).2
  subst hy
  rw [mapOfFiberPoints_apply hp hp' e e' H _ γ]
  congr 1
  rw [hp.fiberEquivGroup_eq_iff]
  exact ha

/-- The auxiliary map sends the translate by `h` of the point reached from `e` along `γ` to the
translate by `h` of the point reached from `e'` along `γ`. -/
theorem mapOfFiberPoints_smul_monodromy {y : X} (γ : Path.Homotopic.Quotient x y) (h : G) :
    mapOfFiberPoints hp hp' e e' (h • (hp.isCoveringMap.monodromy γ e : E)) =
      h • (hp'.isCoveringMap.monodromy γ e' : E') :=
  mapOfFiberPoints_eq_of_eq_smul hp hp' e e' H _ γ h rfl

end Map

end IsQuotientCoveringMap

namespace IsQuotientCoveringMap

open MulOpposite

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X} {G : Type*} [Group G] [MulAction G E] [MulAction G E']

section Classification

variable (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G)

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] {x : X}
  (e : p ⁻¹' {x}) (e' : p' ⁻¹' {x})

/-- **Existence of bundle maps.** Over a path-connected, locally path-connected base, if the
holonomies of two quotient covering maps at points `e`, `e'` over the same base point agree,
then there is a continuous equivariant map over the base sending `e` to `e'`. -/
theorem exists_equivariant_map
    (H : hp.fundamentalGroupToMulOpposite e = hp'.fundamentalGroupToMulOpposite e') :
    ∃ φ : E → E', Continuous φ ∧ (∀ a, p' (φ a) = p a) ∧
      (∀ (g : G) (a : E), φ (g • a) = g • φ a) ∧ φ e = e' := by
  set φ : E → E' := mapOfFiberPoints hp hp' e e' with hφdef
  have spec : ∀ {y : X} (γ : Path.Homotopic.Quotient x y) (h : G),
      φ (h • (hp.isCoveringMap.monodromy γ e : E)) =
        h • (hp'.isCoveringMap.monodromy γ e' : E') :=
    fun γ h => mapOfFiberPoints_smul_monodromy hp hp' e e' H γ h
  have hφp : ∀ a, p' (φ a) = p a := by
    intro a
    obtain ⟨γ, h, hh⟩ := exists_smul_monodromy_eq hp e (⟨a, rfl⟩ : p ⁻¹' {p a})
    have ha : a = h • (hp.isCoveringMap.monodromy γ e : E) := hh.symm
    rw [ha, spec, hp'.map_smul, hp.map_smul]
    exact (hp'.isCoveringMap.monodromy γ e').2.trans (hp.isCoveringMap.monodromy γ e).2.symm
  have hφG : ∀ (g : G) (a : E), φ (g • a) = g • φ a := by
    intro g a
    obtain ⟨γ, h, hh⟩ := exists_smul_monodromy_eq hp e (⟨a, rfl⟩ : p ⁻¹' {p a})
    have ha : a = h • (hp.isCoveringMap.monodromy γ e : E) := hh.symm
    rw [ha, ← mul_smul, spec, spec, mul_smul]
  have hφe : φ e = e' := by
    have := spec (Path.Homotopic.Quotient.refl x) 1
    rw [hp.isCoveringMap.monodromy_refl, hp'.isCoveringMap.monodromy_refl] at this
    simpa using this
  have hmon : ∀ (x₁ : X) (a : p ⁻¹' {x₁}) (y : X) (δ : Path.Homotopic.Quotient x₁ y),
      φ (hp.isCoveringMap.monodromy δ a) =
        hp'.isCoveringMap.monodromy δ ⟨φ a, (hφp a).trans a.2⟩ := by
    intro x₁ a y δ
    obtain ⟨γ, h, hh⟩ := exists_smul_monodromy_eq hp e a
    have ha : a = ⟨h • (hp.isCoveringMap.monodromy γ e : E),
        (hp.map_smul h).trans (hp.isCoveringMap.monodromy γ e).2⟩ := Subtype.ext hh.symm
    subst ha
    rw [hp.monodromy_smul, ← hp.isCoveringMap.monodromy_trans_apply, spec,
      hp'.isCoveringMap.monodromy_trans_apply, ← hp'.monodromy_smul]
    congr 2
    exact Subtype.ext (spec γ h).symm
  refine ⟨φ, ?_, hφp, hφG, hφe⟩
  exact hp.isCoveringMap.continuous_of_map_monodromy hp'.isCoveringMap hφp
    (fun a y γ => hmon (p a) ⟨a, rfl⟩ y γ)

/-- **Pointed classification.** Over a path-connected, locally path-connected base, a continuous
equivariant map over the base sending `e` to `e'` exists if and only if the holonomies at `e` and
`e'` agree. -/
theorem exists_equivariant_map_iff :
    (∃ φ : E → E', Continuous φ ∧ (∀ a, p' (φ a) = p a) ∧
      (∀ (g : G) (a : E), φ (g • a) = g • φ a) ∧ φ e = e') ↔
    hp.fundamentalGroupToMulOpposite e = hp'.fundamentalGroupToMulOpposite e' := by
  constructor
  · rintro ⟨φ, hφ, hφp, hφG, hφe⟩
    have := hp.fundamentalGroupToMulOpposite_eq_of_map hp' hφ hφp hφG e
      (by rw [hφe]; exact e'.2)
    rw [this]
    congr 1
    exact Subtype.ext hφe
  · exact exists_equivariant_map hp hp' e e'

/-- **Classification up to isomorphism.** Over a path-connected, locally path-connected base, a
continuous equivariant map over the base between two quotient covering maps for the same group
exists if and only if their holonomies (at any points over a common base point) are conjugate. -/
theorem exists_equivariant_iff_conj :
    (∃ φ : E → E', Continuous φ ∧ (∀ a, p' (φ a) = p a) ∧
      (∀ (g : G) (a : E), φ (g • a) = g • φ a)) ↔
    ∃ c : Gᵐᵒᵖ, ∀ γ : FundamentalGroup X x,
      hp.fundamentalGroupToMulOpposite e γ = c⁻¹ * hp'.fundamentalGroupToMulOpposite e' γ * c := by
  constructor
  · rintro ⟨φ, hφ, hφp, hφG⟩
    have hφe : φ e ∈ p' ⁻¹' {x} := (hφp e).trans e.2
    obtain ⟨g, hg⟩ := hp'.apply_eq_iff_mem_orbit.mp (hφe.trans e'.2.symm)
    refine ⟨op g, fun γ => ?_⟩
    rw [hp.fundamentalGroupToMulOpposite_eq_of_map hp' hφ hφp hφG e hφe,
      ← hp'.fundamentalGroupToMulOpposite_smul e' g γ]
    congr 2
    exact Subtype.ext hg.symm
  · rintro ⟨c, hc⟩
    obtain ⟨φ, hφ, hφp, hφG, -⟩ := exists_equivariant_map hp hp' e
      ⟨c.unop • (e' : E'), (hp'.map_smul c.unop).trans e'.2⟩ (by
        ext γ
        rw [hc γ, hp'.fundamentalGroupToMulOpposite_smul e' c.unop γ]
        simp)
    exact ⟨φ, hφ, hφp, hφG⟩

end Classification

end IsQuotientCoveringMap

namespace IsQuotientCoveringMap

open MulOpposite

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {p : E → X} {G : Type*} [Group G] [MulAction G E]

section Automorphisms

variable (hp : IsQuotientCoveringMap p G) {x : X} (e : p ⁻¹' {x})

include hp in
/-- A point of the fibre is translated by `g` to a point with the same holonomy exactly when
`op g` centralises the image of the holonomy. -/
theorem fundamentalGroupToMulOpposite_smul_eq_iff (g : G) :
    hp.fundamentalGroupToMulOpposite ⟨g • (e : E), (hp.map_smul g).trans e.2⟩ =
        hp.fundamentalGroupToMulOpposite e ↔
      op g ∈ Subgroup.centralizer (Set.range (hp.fundamentalGroupToMulOpposite e)) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨γ, rfl⟩
    have := DFunLike.congr_fun h γ
    rw [hp.fundamentalGroupToMulOpposite_smul e g γ] at this
    calc hp.fundamentalGroupToMulOpposite e γ * op g
        = op g * ((op g)⁻¹ * hp.fundamentalGroupToMulOpposite e γ * op g) := by group
      _ = op g * hp.fundamentalGroupToMulOpposite e γ := by rw [this]
  · intro h
    ext γ
    rw [hp.fundamentalGroupToMulOpposite_smul e g γ, mul_assoc, h _ ⟨γ, rfl⟩, ← mul_assoc,
      inv_mul_cancel, one_mul]

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Automorphisms and the centraliser of the holonomy.** Over a path-connected, locally
path-connected base, the continuous equivariant self-maps over the base of a quotient covering
map correspond bijectively to the centraliser of the image of the holonomy at `e`: the map `φ`
corresponds to `op g` for the unique `g` with `φ e = g • e`. -/
noncomputable def selfMapEquivCentralizer :
    {φ : E → E // Continuous φ ∧ (∀ a, p (φ a) = p a) ∧ ∀ (g : G) (a : E), φ (g • a) = g • φ a} ≃
      Subgroup.centralizer (Set.range (hp.fundamentalGroupToMulOpposite e)) where
  toFun φ :=
    ⟨op (hp.fiberEquivGroup e ⟨φ.1 e, (φ.2.2.1 e).trans e.2⟩), by
      rw [← hp.fundamentalGroupToMulOpposite_smul_eq_iff e]
      rw [hp.fundamentalGroupToMulOpposite_eq_of_map hp φ.2.1 φ.2.2.1 φ.2.2.2 e
        ((φ.2.2.1 e).trans e.2)]
      congr 1
      exact Subtype.ext (hp.fiberEquivGroup_smul_self e)⟩
  invFun c :=
    ⟨(hp.exists_equivariant_map hp e ⟨c.1.unop • (e : E), (hp.map_smul c.1.unop).trans e.2⟩
        ((hp.fundamentalGroupToMulOpposite_smul_eq_iff e c.1.unop).mpr c.2).symm).choose,
      (hp.exists_equivariant_map hp e ⟨c.1.unop • (e : E), (hp.map_smul c.1.unop).trans e.2⟩
        ((hp.fundamentalGroupToMulOpposite_smul_eq_iff e c.1.unop).mpr c.2).symm).choose_spec.1,
      (hp.exists_equivariant_map hp e ⟨c.1.unop • (e : E), (hp.map_smul c.1.unop).trans e.2⟩
        ((hp.fundamentalGroupToMulOpposite_smul_eq_iff e c.1.unop).mpr c.2).symm).choose_spec.2.1,
      (hp.exists_equivariant_map hp e ⟨c.1.unop • (e : E), (hp.map_smul c.1.unop).trans e.2⟩
        ((hp.fundamentalGroupToMulOpposite_smul_eq_iff e c.1.unop).mpr c.2).symm).choose_spec.2.2.1⟩
  left_inv φ := by
    apply Subtype.ext
    set c : G := hp.fiberEquivGroup e ⟨φ.1 e, (φ.2.2.1 e).trans e.2⟩ with hc
    have hce : c • (e : E) = φ.1 e := hp.fiberEquivGroup_smul_self e
    have hspec := (hp.exists_equivariant_map hp e
      ⟨c • (e : E), (hp.map_smul c).trans e.2⟩
      ((hp.fundamentalGroupToMulOpposite_smul_eq_iff e c).mpr (by
        rw [← hp.fundamentalGroupToMulOpposite_smul_eq_iff e]
        rw [hp.fundamentalGroupToMulOpposite_eq_of_map hp φ.2.1 φ.2.2.1 φ.2.2.2 e
          ((φ.2.2.1 e).trans e.2)]
        congr 1
        exact Subtype.ext hce)).symm).choose_spec
    exact hp.eq_of_equivariant hp hspec.1 φ.2.1 hspec.2.1 φ.2.2.1 hspec.2.2.1 φ.2.2.2
      (e := (e : E)) (hspec.2.2.2.trans hce)
  right_inv c := by
    apply Subtype.ext
    have hspec := (hp.exists_equivariant_map hp e
      ⟨c.1.unop • (e : E), (hp.map_smul c.1.unop).trans e.2⟩
      ((hp.fundamentalGroupToMulOpposite_smul_eq_iff e c.1.unop).mpr c.2).symm).choose_spec
    change op (hp.fiberEquivGroup e ⟨_, _⟩) = c.1
    rw [← MulOpposite.unop_inj, unop_op, hp.fiberEquivGroup_eq_iff]
    exact hspec.2.2.2

/-- The element of the centraliser attached to an equivariant self-map `φ` is `op g` with
`φ e = g • e`. -/
theorem unop_selfMapEquivCentralizer_smul
    (φ : {φ : E → E // Continuous φ ∧ (∀ a, p (φ a) = p a) ∧
      ∀ (g : G) (a : E), φ (g • a) = g • φ a}) :
    (hp.selfMapEquivCentralizer e φ : Gᵐᵒᵖ).unop • (e : E) = φ.1 e :=
  hp.fiberEquivGroup_smul_self e

/-- The correspondence `selfMapEquivCentralizer` turns composition of self-maps into
multiplication in `Gᵐᵒᵖ`. -/
theorem selfMapEquivCentralizer_comp
    (φ ψ : {φ : E → E // Continuous φ ∧ (∀ a, p (φ a) = p a) ∧
      ∀ (g : G) (a : E), φ (g • a) = g • φ a}) :
    (hp.selfMapEquivCentralizer e
        ⟨φ.1 ∘ ψ.1, φ.2.1.comp ψ.2.1, fun a => (φ.2.2.1 _).trans (ψ.2.2.1 a),
          fun g a => by simp [ψ.2.2.2, φ.2.2.2]⟩ : Gᵐᵒᵖ) =
      hp.selfMapEquivCentralizer e φ * hp.selfMapEquivCentralizer e ψ := by
  apply MulOpposite.unop_injective
  have := hp.isCancelSMul
  apply IsCancelSMul.right_cancel _ _ (e : E)
  rw [hp.unop_selfMapEquivCentralizer_smul e, MulOpposite.unop_mul, mul_smul,
    hp.unop_selfMapEquivCentralizer_smul e φ, ← φ.2.2.2,
    hp.unop_selfMapEquivCentralizer_smul e ψ]
  rfl

end Automorphisms

end IsQuotientCoveringMap
