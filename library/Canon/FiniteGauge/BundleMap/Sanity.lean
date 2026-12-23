/-
Tests for continuous maps of principal bundles with discrete structure group.
-/
import Canon.FiniteGauge.BundleMap
import Canon.FiniteGauge.GaugeTransformation
import Canon.FiniteGauge.PrincipalBundle.Sanity
import Canon.Lemmas.FiniteGauge.BundleMap
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for `FiniteGauge.PrincipalBundleB.ContinuousBundleMap`

* General properties: a map of bundles descends to a continuous map of the bases, the only map
  through which it projects; it restricts to a bijection between fibres; maps of bundles
  compose, and the maps of bases compose with them.
* Morphisms: over one base, the maps of bundles that induce the identity of the base are the
  morphisms of bundles; each of them has an inverse of the same kind; the gauge transformations
  of a bundle are its maps to itself that induce the identity.
* Pull-backs: a map of bundles identifies the first bundle with the pull-back of the second
  along the map of bases, and there is a map over a given map of bases exactly when the first
  bundle is isomorphic to that pull-back.
* Examples: every continuous map of bases lifts to a map of the trivial bundles; the source's
  squaring map of the trivial bundle with group of two elements over the circle, which induces
  squaring on the circle and is not a morphism; the maps from the trivial bundle over a point to
  itself are as many as the elements of the group.
* Non-examples: forgetting the group coordinate of a trivial bundle, and right multiplication by
  an element that is not central, are continuous maps of the total space that are not maps of
  bundles; a bundle with a map to a trivial bundle is trivial, so the connected double cover of
  the circle has no map of bundles to a trivial bundle.
* Smoothness: between bundles over manifolds whose projections are local diffeomorphisms, the
  smooth maps of the total spaces that commute with the action are the continuous maps of
  bundles with a smooth map of bases.
-/

namespace FiniteGauge

universe u u' u'' v

namespace PrincipalBundleB

open CategoryTheory MulOpposite Topology

section General

variable {Γ : Type v} [Group Γ] {X' : Type u'} [TopologicalSpace X'] {X : Type u}
  [TopologicalSpace X] {X'' : Type u''} [TopologicalSpace X'']
  {P' : PrincipalBundleB Γ X'} {P : PrincipalBundleB Γ X} {P'' : PrincipalBundleB Γ X''}

/-- A map of bundles descends to the bases: there is a continuous map of the bases through which
it projects. -/
theorem ContinuousBundleMap.exists_continuousMap_proj_eq (φ : ContinuousBundleMap P' P) :
    ∃ f : C(X', X), ∀ p, P.proj (φ.toFun p) = f (P'.proj p) :=
  ⟨φ.base, fun p => (φ.base_proj p).symm⟩

/-- The map of the bases through which a map of bundles projects is unique. -/
theorem ContinuousBundleMap.existsUnique_proj_eq (φ : ContinuousBundleMap P' P) :
    ∃! f : X' → X, ∀ p, P.proj (φ.toFun p) = f (P'.proj p) :=
  ⟨φ.base, fun p => (φ.base_proj p).symm, fun f hf => φ.eq_base f hf⟩

/-- The induced map of bases sends the image of a point to the image of its image. -/
theorem ContinuousBundleMap.base_apply_proj (φ : ContinuousBundleMap P' P) (p : P'.TotalSpace) :
    φ.base (P'.proj p) = P.proj (φ.toFun p) :=
  φ.base_proj p

/-- A map of bundles restricts to a bijection from each fibre of the first bundle onto the fibre
of the second bundle over the image point: the fibres are copies of the group, and the map
commutes with the group. -/
theorem ContinuousBundleMap.bijOn_toFun_fiber (φ : ContinuousBundleMap P' P) (x : X') :
    Set.BijOn φ.toFun (P'.proj ⁻¹' {x}) (P.proj ⁻¹' {φ.base x}) :=
  φ.bijOn_fiber x

/-- A map of bundles whose map of bases is injective is injective. -/
theorem ContinuousBundleMap.injective_toFun_of_injective_base (φ : ContinuousBundleMap P' P)
    (h : Function.Injective φ.base) : Function.Injective φ.toFun := by
  intro p q hpq
  have hx : P'.proj p = P'.proj q := h (by rw [φ.base_proj, φ.base_proj, hpq])
  exact (φ.bijOn_fiber (P'.proj p)).injOn rfl hx.symm hpq

/-- A map of bundles is injective on every fibre: two points of one fibre with the same image
are equal. -/
theorem ContinuousBundleMap.injOn_toFun_fiber (φ : ContinuousBundleMap P' P) (x : X') :
    Set.InjOn φ.toFun (P'.proj ⁻¹' {x}) :=
  (φ.bijOn_fiber x).injOn

/-- The identity of the total space of a bundle is a map of bundles. -/
theorem ContinuousBundleMap.exists_toFun_eq_id (P : PrincipalBundleB Γ X) :
    ∃ φ : ContinuousBundleMap P P, ∀ p, φ.toFun p = p :=
  ⟨ContinuousBundleMap.id P, fun _ => rfl⟩

/-- The identity of a bundle is a map of bundles, inducing the identity of the base. -/
theorem ContinuousBundleMap.base_id_apply (P : PrincipalBundleB Γ X) (x : X) :
    (ContinuousBundleMap.id P).base x = x :=
  congrFun (ContinuousBundleMap.base_id P) x

/-- Maps of bundles compose, and the induced maps of the bases compose with them. -/
theorem ContinuousBundleMap.base_comp_apply (φ : ContinuousBundleMap P'' P')
    (ψ : ContinuousBundleMap P' P) (x : X'') : (φ.comp ψ).base x = ψ.base (φ.base x) :=
  congrFun (ContinuousBundleMap.base_comp φ ψ) x

end General

section Morphisms

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {P Q : PrincipalBundleB Γ X}

/-- The morphisms of bundles over one base are the maps of bundles that induce the identity of
the base. -/
theorem ContinuousBundleMap.exists_hom_toFun_eq_iff (φ : ContinuousBundleMap P Q) :
    (∃ f : P ⟶ Q, Hom.toFun f = φ.toFun) ↔ ∀ x, φ.base x = x := by
  constructor
  · rintro ⟨f, hf⟩ x
    have h := (ContinuousBundleMap.base_eq_id_iff φ).mpr fun p => by
      rw [← hf]; exact Hom.proj_toFun f p
    exact congrFun h x
  · intro h
    exact ⟨φ.toHom ((ContinuousBundleMap.base_eq_id_iff φ).mp (funext h)), rfl⟩

/-- Every morphism of bundles is a map of bundles. -/
theorem exists_bundleMap_toFun_eq_hom (f : P ⟶ Q) :
    ∃ φ : ContinuousBundleMap P Q, φ.toFun = Hom.toFun f ∧ ∀ x, φ.base x = x :=
  ⟨Hom.toContinuousBundleMap f, rfl, fun x => congrFun (Hom.base_toContinuousBundleMap f) x⟩

/-- A map of bundles that induces the identity of the base is invertible, and its inverse is
again a map of bundles that induces the identity of the base. -/
theorem ContinuousBundleMap.exists_inverse_of_base_eq_id (φ : ContinuousBundleMap P Q)
    (h : ∀ x, φ.base x = x) :
    ∃ ψ : ContinuousBundleMap Q P, (∀ q, φ.toFun (ψ.toFun q) = q) ∧
      (∀ p, ψ.toFun (φ.toFun p) = p) ∧ ∀ x, ψ.base x = x := by
  let f : P ⟶ Q := φ.toHom ((ContinuousBundleMap.base_eq_id_iff φ).mp (funext h))
  have := hom_isIso f
  refine ⟨Hom.toContinuousBundleMap (inv f), fun q => ?_, fun p => ?_,
    fun x => congrFun (Hom.base_toContinuousBundleMap (inv f)) x⟩
  · exact congrFun (congrArg Hom.toFun (IsIso.inv_hom_id f)) q
  · exact congrFun (congrArg Hom.toFun (IsIso.hom_inv_id f)) p

/-- Two bundles over one base are equivalent, that is, joined by a morphism, exactly when there
is a map of bundles between them that induces the identity of the base. -/
theorem nonempty_hom_iff_exists_bundleMap :
    Nonempty (P ⟶ Q) ↔ ∃ φ : ContinuousBundleMap P Q, ∀ x, φ.base x = x :=
  ⟨fun ⟨f⟩ => ⟨Hom.toContinuousBundleMap f, fun x => congrFun (Hom.base_toContinuousBundleMap f) x⟩,
    fun ⟨φ, h⟩ => ⟨φ.toHom ((ContinuousBundleMap.base_eq_id_iff φ).mp (funext h))⟩⟩

/-- The gauge transformations of a bundle are its maps of bundles to itself that induce the
identity of the base. -/
theorem isGaugeTransformation_iff_exists_bundleMap (ψ : P.TotalSpace → P.TotalSpace) :
    P.IsGaugeTransformation ψ ↔ ∃ φ : ContinuousBundleMap P P, φ.toFun = ψ ∧ ∀ x, φ.base x = x := by
  constructor
  · rintro ⟨hc, hs, hp⟩
    exact ⟨⟨ψ, hc, hs⟩, rfl, fun x => congrFun
      ((ContinuousBundleMap.base_eq_id_iff (⟨ψ, hc, hs⟩ : ContinuousBundleMap P P)).mpr hp) x⟩
  · rintro ⟨φ, rfl, h⟩
    exact ⟨φ.continuous_toFun, φ.map_smul',
      (ContinuousBundleMap.base_eq_id_iff φ).mp (funext h)⟩

end Morphisms

section Pullback

variable {Γ : Type v} [Group Γ] {X' X : Type u} [TopologicalSpace X'] [TopologicalSpace X]
  {P' : PrincipalBundleB Γ X'} {P : PrincipalBundleB Γ X}

/-- A map of bundles identifies the first bundle with the pull-back of the second along the map
of bases. -/
theorem ContinuousBundleMap.nonempty_iso_pullback (φ : ContinuousBundleMap P' P) :
    Nonempty (P' ≅ P.pullback φ.base) :=
  φ.nonempty_iso_pullback_base

/-- There is a map of bundles over a given continuous map of the bases exactly when the first
bundle is isomorphic to the pull-back of the second along that map. -/
theorem exists_bundleMap_base_eq_iff (f : C(X', X)) :
    (∃ φ : ContinuousBundleMap P' P, φ.base = f) ↔ Nonempty (P' ≅ P.pullback f) :=
  ContinuousBundleMap.exists_base_eq_iff_nonempty_iso_pullback f

/-- The pull-back of a bundle along a continuous map has a map of bundles to the bundle. -/
theorem nonempty_bundleMap_pullback (P : PrincipalBundleB Γ X) (f : C(X', X)) :
    Nonempty (ContinuousBundleMap (P.pullback f) P) :=
  ⟨ContinuousBundleMap.ofPullback P f⟩

/-- The pull-back of a bundle maps to the bundle, over the map along which it is pulled back. -/
theorem exists_bundleMap_pullback (P : PrincipalBundleB Γ X) (f : C(X', X)) :
    ∃ φ : ContinuousBundleMap (P.pullback f) P, φ.base = f :=
  ⟨ContinuousBundleMap.ofPullback P f, ContinuousMap.ext fun x =>
    congrFun (ContinuousBundleMap.base_ofPullback P f) x⟩

end Pullback

section Trivial

variable {Γ : Type v} [Group Γ] {X' : Type u'} [TopologicalSpace X'] {X : Type u}
  [TopologicalSpace X]

/-- Example: a continuous map `f` of the bases lifts to the map `(x, γ) ↦ (f x, γ)` of the
trivial bundles. -/
def trivialMap (f : C(X', X)) : ContinuousBundleMap (trivial Γ X') (trivial Γ X) where
  toFun := fun p : X' × Γ => ((f p.1, p.2) : X × Γ)
  continuous_toFun := by
    let _ : TopologicalSpace Γ := ⊥
    exact (f.continuous.comp continuous_fst).prodMk continuous_snd
  map_smul' := fun _ _ => rfl

/-- The lift of a map of the bases to the trivial bundles induces that map on the bases. -/
theorem base_trivialMap (f : C(X', X)) : (trivialMap (Γ := Γ) f).base = f :=
  ContinuousMap.ext fun x => (congrFun ((trivialMap f).eq_base f fun _ => rfl) x).symm

/-- Example: for every continuous map `f` of the bases, `(x, γ) ↦ (f x, γ)` is a map of the
trivial bundles. -/
theorem exists_bundleMap_trivial (f : C(X', X)) :
    ∃ φ : ContinuousBundleMap (trivial Γ X') (trivial Γ X),
      ∀ p : X' × Γ, φ.toFun p = ((f p.1, p.2) : X × Γ) :=
  ⟨trivialMap f, fun _ => rfl⟩

/-- A bundle with a map of bundles to a trivial bundle is trivial. -/
theorem ContinuousBundleMap.nonempty_iso_trivial {P' : PrincipalBundleB Γ X'}
    (φ : ContinuousBundleMap P' (trivial Γ X)) : Nonempty (P' ≅ trivial Γ X') := by
  let _ : TopologicalSpace Γ := ⊥
  let f : P' ⟶ trivial Γ X' :=
    { toFun := fun p => ((P'.proj p, (show X × Γ from φ.toFun p).2) : X' × Γ)
      continuous_toFun := P'.isQuotientCoveringMap.toIsQuotientMap.continuous.prodMk
        (continuous_snd.comp φ.continuous_toFun)
      map_smul' := fun g p => Prod.ext (P'.isQuotientCoveringMap.map_smul g)
        (congrArg (fun q : X × Γ => q.2) (φ.map_smul' g p))
      proj_toFun := fun _ => rfl }
  have := hom_isIso f
  exact ⟨asIso f⟩

/-- A map of bundles out of the trivial bundle over a point is determined by the image of one
point. -/
theorem ContinuousBundleMap.eq_of_apply_one_eq {P : PrincipalBundleB Γ X}
    (φ ψ : ContinuousBundleMap (trivial Γ PUnit.{u' + 1}) P)
    (h : φ.toFun ((PUnit.unit, 1) : PUnit × Γ) = ψ.toFun ((PUnit.unit, 1) : PUnit × Γ)) :
    φ = ψ := by
  apply ContinuousBundleMap.ext
  funext p
  have hp : p = op (show PUnit × Γ from p).2 •
      (show (trivial Γ PUnit.{u' + 1}).TotalSpace from ((PUnit.unit, 1) : PUnit × Γ)) :=
    Prod.ext rfl (one_mul _).symm
  rw [hp, φ.map_smul', ψ.map_smul', h]

/-- Value: the maps of bundles from the trivial bundle over a point to itself are the left
multiplications, as many as the elements of the group. -/
theorem card_bundleMap_trivial_punit :
    Nat.card (ContinuousBundleMap (trivial Γ PUnit.{u + 1}) (trivial Γ PUnit.{u + 1})) =
      Nat.card Γ := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  refine Nat.card_congr
    { toFun := fun φ => (show PUnit × Γ from φ.toFun ((PUnit.unit, 1) : PUnit × Γ)).2
      invFun := fun γ =>
        { toFun := fun p : PUnit × Γ => ((PUnit.unit, γ * p.2) : PUnit × Γ)
          continuous_toFun := continuous_const.prodMk
            ((continuous_of_discreteTopology (f := fun h : Γ => γ * h)).comp continuous_snd)
          map_smul' := fun a (p : PUnit × Γ) =>
            Prod.ext rfl (show γ * (p.2 * a.unop) = γ * p.2 * a.unop from
              (mul_assoc γ p.2 a.unop).symm) }
      left_inv := fun φ => ContinuousBundleMap.eq_of_apply_one_eq _ _ (Prod.ext rfl (mul_one _))
      right_inv := fun γ => mul_one γ }

/-- Non-example: forgetting the group coordinate, `(x, γ) ↦ (x, 1)`, is continuous and induces
the identity of the base, but does not commute with a non-trivial group: it is not a map of
bundles. -/
theorem not_exists_bundleMap_forget [Nontrivial Γ] [Nonempty X] :
    ¬ ∃ φ : ContinuousBundleMap (trivial Γ X) (trivial Γ X),
        ∀ p : X × Γ, φ.toFun p = ((p.1, 1) : X × Γ) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have h := φ.map_smul' (op g) (show (trivial Γ X).TotalSpace from ((x, 1) : X × Γ))
  have h1 : φ.toFun (op g • (show (trivial Γ X).TotalSpace from ((x, 1) : X × Γ))) =
      ((x, 1) : X × Γ) := hφ _
  have h2 : φ.toFun (show (trivial Γ X).TotalSpace from ((x, 1) : X × Γ)) =
      ((x, 1) : X × Γ) := hφ _
  rw [h1, h2] at h
  have h3 : (1 : Γ) = 1 * g := congrArg (fun q : X × Γ => q.2) h
  exact hg (by simpa using h3.symm)

/-- Non-example: right multiplication by `g` on the trivial bundle over a non-empty base is a
map of bundles only when `g` is central. -/
theorem exists_bundleMap_eq_smul_iff [Nonempty X] (g : Γ) :
    (∃ φ : ContinuousBundleMap (trivial Γ X) (trivial Γ X), ∀ p, φ.toFun p = op g • p) ↔
      g ∈ Subgroup.center Γ := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    rw [Subgroup.mem_center_iff]
    intro h
    have h1 := φ.map_smul' (op h) (show (trivial Γ X).TotalSpace from ((x, 1) : X × Γ))
    rw [hφ, hφ] at h1
    have h2 : (1 * h) * g = (1 * g) * h := congrArg (fun q : X × Γ => q.2) h1
    simpa using h2
  · intro hg
    refine ⟨Hom.toContinuousBundleMap (trivialLeftMul g), fun p => ?_⟩
    exact Prod.ext rfl ((Subgroup.mem_center_iff.mp hg (show X × Γ from p).2).symm)

end Trivial

section Circle

/-- The source's example: on the trivial bundle with the group of two elements over the circle,
`(z, g) ↦ (z², g)` is a map of bundles; it induces `z ↦ z²` on the circle, so it is not a
morphism of bundles. -/
theorem exists_bundleMap_circle_sq :
    ∃ φ : ContinuousBundleMap (trivial (Multiplicative (ZMod 2)) Circle)
        (trivial (Multiplicative (ZMod 2)) Circle),
      (∀ p : Circle × Multiplicative (ZMod 2),
        φ.toFun p = ((p.1 ^ 2, p.2) : Circle × Multiplicative (ZMod 2))) ∧
      (∀ z : Circle, φ.base z = z ^ 2) ∧
      ¬ ∃ f : trivial (Multiplicative (ZMod 2)) Circle ⟶ trivial (Multiplicative (ZMod 2)) Circle,
        Hom.toFun f = φ.toFun := by
  let sq : C(Circle, Circle) := ⟨fun z => z ^ 2, continuous_pow 2⟩
  have hbase : ∀ z : Circle, (trivialMap (Γ := Multiplicative (ZMod 2)) sq).base z = z ^ 2 :=
    fun z => congrFun (congrArg DFunLike.coe (base_trivialMap sq)) z
  refine ⟨trivialMap sq, fun _ => rfl, hbase, ?_⟩
  rintro ⟨f, hf⟩
  have h1 : ∀ z : Circle, (trivialMap (Γ := Multiplicative (ZMod 2)) sq).base z = z := fun z =>
    ((ContinuousBundleMap.exists_hom_toFun_eq_iff _).mp ⟨f, hf⟩) z
  have h2 : Circle.exp Real.pi ^ 2 = Circle.exp Real.pi := (hbase _).symm.trans (h1 _)
  have h3 : Circle.exp Real.pi = 1 := by
    have h4 : Circle.exp Real.pi * Circle.exp Real.pi = Circle.exp Real.pi * 1 := by
      rw [mul_one, ← pow_two, h2]
    exact mul_left_cancel h4
  have h5 : ((Circle.exp Real.pi : Circle) : ℂ) = 1 := by rw [h3]; rfl
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h5
  norm_num at h5

/-- Non-example: the connected double cover of the circle has no map of bundles to a trivial
bundle, over any base. -/
theorem isEmpty_bundleMap_circleDoubleCover_trivial (X : Type) [TopologicalSpace X] :
    IsEmpty (ContinuousBundleMap circleDoubleCover (trivial CircleTwoTorsion X)) :=
  ⟨fun φ => circleDoubleCover_not_trivial φ.nonempty_iso_trivial⟩

end Circle

section Smooth

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞) {Γ : Type v} [Group Γ]
  {X' : Type u'} [TopologicalSpace X'] [ChartedSpace H' X'] {X : Type u} [TopologicalSpace X]
  [ChartedSpace H X] {P' : PrincipalBundleB Γ X'} {P : PrincipalBundleB Γ X}
  [ChartedSpace H' P'.TotalSpace] [ChartedSpace H P.TotalSpace]

/-- Smooth maps of bundles: between bundles over manifolds whose projections are local
diffeomorphisms, the smooth maps of the total spaces that commute with the action are exactly
the continuous maps of bundles whose map of bases is smooth. -/
theorem exists_bundleMap_toFun_eq_iff_contMDiff (hP' : IsLocalDiffeomorph I' I' n P'.proj)
    (hP : IsLocalDiffeomorph I I n P.proj) (f : P'.TotalSpace → P.TotalSpace)
    (hsmul : ∀ (g : Γᵐᵒᵖ) (p : P'.TotalSpace), f (g • p) = g • f p) :
    (∃ φ : ContinuousBundleMap P' P, φ.toFun = f ∧ ContMDiff I' I n φ.base) ↔
      ContMDiff I' I n f :=
  ⟨fun ⟨φ, hφ, hb⟩ =>
      hφ ▸ (ContinuousBundleMap.contMDiff_toFun_iff I' I n hP' hP φ).mpr hb,
    fun hf => ⟨⟨f, hf.continuous, hsmul⟩, rfl,
      (ContinuousBundleMap.contMDiff_toFun_iff I' I n hP' hP
        ⟨f, hf.continuous, hsmul⟩).mp hf⟩⟩

end Smooth

end PrincipalBundleB

end FiniteGauge
