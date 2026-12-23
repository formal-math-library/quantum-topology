/-
The map of bases of a map of principal bundles; composition; morphisms and pull-backs.
-/
import Canon.FiniteGauge.BundleMap
import Canon.FiniteGauge.Pullback
import Canon.Lemmas.FiniteGauge.Classification
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Maps of principal bundles: the induced map of bases

A map of principal `Γ`-bundles `φ : P' → P` carries fibres to fibres, so it induces a continuous
map `φ.base` of the bases.  Maps of bundles compose, the map of bases of a composite being the
composite.  The maps of bundles over one base that induce the identity are the morphisms of
bundles.  A map of bundles `P' → P` identifies `P'` with the pull-back of `P` along the map of
bases, and every such identification comes from one map.  When the total spaces have charts for
which the projections are local diffeomorphisms, a map of bundles is as smooth as its map of
bases.

## Main definitions

* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.base`: the induced map of bases.
* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.id`, `.comp`: identity and composition.
* `FiniteGauge.PrincipalBundleB.Hom.toContinuousBundleMap`: a morphism as a map of bundles.
* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.toHom`: a map of bundles over the identity as a
  morphism.
* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.ofPullback`: the map of bundles `f^*P → P`.
* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.toPullback`: the morphism `P' → f^*P` of a map
  of bundles `P' → P` over `f`.
* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.contMDiff_toFun_iff`: a map of bundles is of
  class `C^n` exactly when its map of bases is.
-/

universe u u' u'' v

namespace FiniteGauge

namespace PrincipalBundleB

open CategoryTheory Topology

namespace ContinuousBundleMap

section Base

variable {Γ : Type v} [Group Γ] {X' : Type u'} [TopologicalSpace X'] {X : Type u}
  [TopologicalSpace X] {X'' : Type u''} [TopologicalSpace X'']
  {P' : PrincipalBundleB Γ X'} {P : PrincipalBundleB Γ X} {P'' : PrincipalBundleB Γ X''}

/-- A map of bundles sends points of one fibre to points of one fibre. -/
theorem proj_eq_of_proj_eq (φ : ContinuousBundleMap P' P) {p q : P'.TotalSpace}
    (h : P'.proj p = P'.proj q) : P.proj (φ.toFun p) = P.proj (φ.toFun q) := by
  obtain ⟨g, rfl⟩ := P'.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp h
  rw [φ.map_smul', P.isQuotientCoveringMap.map_smul]

/-- The map of bases induced by a map of bundles: it sends the image of a point `p` of the
first bundle to the image of `φ p`. -/
noncomputable def base (φ : ContinuousBundleMap P' P) : C(X', X) where
  toFun x := P.proj (φ.toFun (Function.surjInv P'.isQuotientCoveringMap.surjective x))
  continuous_toFun := by
    rw [P'.isQuotientCoveringMap.toIsQuotientMap.continuous_iff]
    have h : (fun x => P.proj (φ.toFun (Function.surjInv P'.isQuotientCoveringMap.surjective x))) ∘
        P'.proj = P.proj ∘ φ.toFun :=
      funext fun p => φ.proj_eq_of_proj_eq (Function.surjInv_eq _ _)
    rw [h]
    exact P.isQuotientCoveringMap.toIsQuotientMap.continuous.comp φ.continuous_toFun

/-- The map of bases sends the image of `p` to the image of `φ p`. -/
theorem base_proj (φ : ContinuousBundleMap P' P) (p : P'.TotalSpace) :
    φ.base (P'.proj p) = P.proj (φ.toFun p) :=
  φ.proj_eq_of_proj_eq (Function.surjInv_eq _ _)

/-- The map of bases is the only map through which the map of bundles projects. -/
theorem eq_base (φ : ContinuousBundleMap P' P) (f : X' → X)
    (hf : ∀ p, P.proj (φ.toFun p) = f (P'.proj p)) : f = φ.base := by
  funext x
  obtain ⟨p, rfl⟩ := P'.isQuotientCoveringMap.surjective x
  rw [← hf, base_proj]

/-- A map of bundles restricts to a bijection from each fibre of the first bundle onto the
fibre of the second over the image point. -/
theorem bijOn_fiber (φ : ContinuousBundleMap P' P) (x : X') :
    Set.BijOn φ.toFun (P'.proj ⁻¹' {x}) (P.proj ⁻¹' {φ.base x}) := by
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun e he => ?_⟩
  · rw [Set.mem_preimage, Set.mem_singleton_iff] at hp ⊢
    rw [← hp, base_proj]
  · rw [Set.mem_preimage, Set.mem_singleton_iff] at hp hq
    obtain ⟨g, hg⟩ := P'.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp (hp.trans hq.symm)
    have hg' : g • q = p := hg
    have h1 : g • φ.toFun q = φ.toFun q := by rw [← φ.map_smul', hg']; exact h
    rw [← hg', P.isQuotientCoveringMap.eq_one_of_smul_eq h1, one_smul]
  · rw [Set.mem_preimage, Set.mem_singleton_iff] at he
    obtain ⟨p, rfl⟩ := P'.isQuotientCoveringMap.surjective x
    rw [base_proj] at he
    obtain ⟨g, hg⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp he
    refine ⟨g • p, ?_, ?_⟩
    · rw [Set.mem_preimage, Set.mem_singleton_iff, P'.isQuotientCoveringMap.map_smul]
    · rw [φ.map_smul']
      exact hg

/-- The identity map of a bundle. -/
def id (P : PrincipalBundleB Γ X) : ContinuousBundleMap P P where
  toFun := _root_.id
  continuous_toFun := continuous_id
  map_smul' _ _ := rfl

/-- The composite of two maps of bundles, the first applied first. -/
def comp (φ : ContinuousBundleMap P'' P') (ψ : ContinuousBundleMap P' P) :
    ContinuousBundleMap P'' P where
  toFun := ψ.toFun ∘ φ.toFun
  continuous_toFun := ψ.continuous_toFun.comp φ.continuous_toFun
  map_smul' g p := by simp only [Function.comp_apply, φ.map_smul', ψ.map_smul']

/-- The identity of a bundle induces the identity of the base. -/
theorem base_id (P : PrincipalBundleB Γ X) : ((id P).base : X → X) = _root_.id :=
  ((id P).eq_base _root_.id fun _ => rfl).symm

/-- The map of bases of a composite is the composite of the maps of bases. -/
theorem base_comp (φ : ContinuousBundleMap P'' P') (ψ : ContinuousBundleMap P' P) :
    ((φ.comp ψ).base : X'' → X) = ψ.base ∘ φ.base :=
  ((φ.comp ψ).eq_base (ψ.base ∘ φ.base) fun p => by
    rw [Function.comp_apply, base_proj, base_proj]
    rfl).symm

end Base

section Hom

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {P Q : PrincipalBundleB Γ X}

/-- A map of bundles over one base which induces the identity of the base, as a morphism. -/
def toHom (φ : ContinuousBundleMap P Q) (h : ∀ p, Q.proj (φ.toFun p) = P.proj p) : P ⟶ Q where
  toFun := φ.toFun
  continuous_toFun := φ.continuous_toFun
  map_smul' := φ.map_smul'
  proj_toFun := h

/-- A map of bundles over one base induces the identity of the base exactly when it commutes
with the projections. -/
theorem base_eq_id_iff (φ : ContinuousBundleMap P Q) :
    (φ.base : X → X) = _root_.id ↔ ∀ p, Q.proj (φ.toFun p) = P.proj p :=
  ⟨fun h p => by rw [← base_proj, h]; rfl, fun h => (φ.eq_base _root_.id h).symm⟩

end Hom

end ContinuousBundleMap

section Hom

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {P Q : PrincipalBundleB Γ X}

/-- A morphism of bundles over one base, as a map of bundles. -/
def Hom.toContinuousBundleMap (f : P ⟶ Q) : ContinuousBundleMap P Q where
  toFun := Hom.toFun f
  continuous_toFun := Hom.continuous_toFun f
  map_smul' := Hom.map_smul' f

/-- A morphism of bundles induces the identity of the base. -/
theorem Hom.base_toContinuousBundleMap (f : P ⟶ Q) :
    ((Hom.toContinuousBundleMap f).base : X → X) = id :=
  (ContinuousBundleMap.base_eq_id_iff _).mpr (Hom.proj_toFun f)

end Hom

namespace ContinuousBundleMap

section Pullback

variable {Γ : Type v} [Group Γ] {X' X : Type u} [TopologicalSpace X'] [TopologicalSpace X]
  {P' : PrincipalBundleB Γ X'} {P : PrincipalBundleB Γ X}

/-- The map of bundles from the pull-back `f^*P` to `P`: the second coordinate. -/
def ofPullback (P : PrincipalBundleB Γ X) (f : C(X', X)) :
    ContinuousBundleMap (P.pullback f) P where
  toFun := fun q : {q : X' × P.TotalSpace // f q.1 = P.proj q.2} => q.1.2
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  map_smul' _ _ := rfl

/-- The map of bundles `f^*P → P` induces `f` on the bases. -/
theorem base_ofPullback (P : PrincipalBundleB Γ X) (f : C(X', X)) :
    ((ofPullback P f).base : X' → X) = f :=
  ((ofPullback P f).eq_base f fun q => q.2.symm).symm

/-- A map of bundles `P' → P` whose map of bases is `f`, as a morphism from `P'` to the
pull-back `f^*P`: it sends `p` to the pair of the image of `p` in the base and of `φ p`. -/
def toPullback (φ : ContinuousBundleMap P' P) (f : C(X', X))
    (hf : ∀ p, P.proj (φ.toFun p) = f (P'.proj p)) : P' ⟶ P.pullback f where
  toFun p := ⟨(P'.proj p, φ.toFun p), (hf p).symm⟩
  continuous_toFun := Continuous.subtype_mk
    (P'.isQuotientCoveringMap.toIsQuotientMap.continuous.prodMk φ.continuous_toFun) _
  map_smul' g p := Subtype.ext
    (Prod.ext (P'.isQuotientCoveringMap.map_smul g) (φ.map_smul' g p))
  proj_toFun _ := rfl

/-- A map of bundles is the morphism to the pull-back followed by the map out of the
pull-back. -/
theorem toPullback_comp_ofPullback (φ : ContinuousBundleMap P' P) (f : C(X', X))
    (hf : ∀ p, P.proj (φ.toFun p) = f (P'.proj p)) :
    (Hom.toContinuousBundleMap (φ.toPullback f hf)).comp (ofPullback P f) = φ :=
  rfl

/-- A map of bundles `P' → P` identifies `P'` with the pull-back of `P` along the map of
bases. -/
theorem nonempty_iso_pullback_base (φ : ContinuousBundleMap P' P) :
    Nonempty (P' ≅ P.pullback φ.base) := by
  have := isIso_hom (φ.toPullback φ.base fun p => (φ.base_proj p).symm)
  exact ⟨asIso (φ.toPullback φ.base fun p => (φ.base_proj p).symm)⟩

/-- There is a map of bundles `P' → P` over a given continuous map `f` of the bases exactly when
`P'` is isomorphic to the pull-back of `P` along `f`. -/
theorem exists_base_eq_iff_nonempty_iso_pullback (f : C(X', X)) :
    (∃ φ : ContinuousBundleMap P' P, φ.base = f) ↔ Nonempty (P' ≅ P.pullback f) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact φ.nonempty_iso_pullback_base
  · rintro ⟨e⟩
    refine ⟨(Hom.toContinuousBundleMap e.hom).comp (ofPullback P f), ?_⟩
    apply ContinuousMap.ext
    intro x
    have h := base_comp (Hom.toContinuousBundleMap e.hom) (ofPullback P f)
    rw [Hom.base_toContinuousBundleMap, base_ofPullback] at h
    exact congrFun h x

end Pullback

section Smooth

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) {Γ : Type v} [Group Γ]
  {X' : Type u'} [TopologicalSpace X'] [ChartedSpace H' X'] {X : Type u} [TopologicalSpace X]
  [ChartedSpace H X] {P' : PrincipalBundleB Γ X'} {P : PrincipalBundleB Γ X}
  [ChartedSpace H' P'.TotalSpace] [ChartedSpace H P.TotalSpace]

/-- When the total spaces of two bundles have charts for which the projections are local
diffeomorphisms, a map of bundles is of class `C^n` exactly when the map it induces on the bases
is. -/
theorem contMDiff_toFun_iff (hP' : IsLocalDiffeomorph I' I' n P'.proj)
    (hP : IsLocalDiffeomorph I I n P.proj) (φ : ContinuousBundleMap P' P) :
    ContMDiff I' I n φ.toFun ↔ ContMDiff I' I n φ.base := by
  constructor
  · intro hφ x
    obtain ⟨p, rfl⟩ := P'.isQuotientCoveringMap.surjective x
    obtain ⟨Ψ, hΨ, hΨeq⟩ := hP' p
    have hx : P'.proj p ∈ Ψ.target := hΨeq hΨ ▸ Ψ.map_source hΨ
    have heq : (φ.base : X' → X) =ᶠ[𝓝 (P'.proj p)] fun y => P.proj (φ.toFun (Ψ.symm y)) := by
      filter_upwards [Ψ.open_target.mem_nhds hx] with y hy
      have h1 : P'.proj (Ψ.symm y) = y := (hΨeq (Ψ.map_target hy)).trans (Ψ.right_inv hy)
      rw [← φ.base_proj, h1]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have h2 : ContMDiffAt I' I' n Ψ.symm (P'.proj p) :=
      Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds hx)
    exact ((hP.contMDiff.comp hφ) _).comp _ h2
  · intro hb p
    obtain ⟨Φ, hΦ, hΦeq⟩ := hP (φ.toFun p)
    have hnear : ∀ᶠ e in 𝓝 p, φ.toFun e ∈ Φ.source :=
      φ.continuous_toFun.continuousAt (Φ.open_source.mem_nhds hΦ)
    have hproj : ∀ e, φ.toFun e ∈ Φ.source → Φ (φ.toFun e) = φ.base (P'.proj e) := fun e he =>
      (hΦeq he).symm.trans (φ.base_proj e).symm
    have heq : φ.toFun =ᶠ[𝓝 p] fun e => Φ.symm (φ.base (P'.proj e)) := by
      filter_upwards [hnear] with e he
      rw [← hproj e he]
      exact (Φ.left_inv he).symm
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have h2 : ContMDiffAt I I n Φ.symm (φ.base (P'.proj p)) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (hproj p hΦ ▸ Φ.map_source hΦ))
    exact h2.comp p ((hb.comp hP'.contMDiff) p)

end Smooth

end ContinuousBundleMap

end PrincipalBundleB

end FiniteGauge
