/-
Tests for maps of principal bundles with discrete structure group over manifolds.
-/
import Canon.FiniteGauge.SmoothBundleMap
import Canon.FiniteGauge.BundleMap.Sanity
import Canon.Lemmas.FiniteGauge.SmoothBundleMap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `FiniteGauge.PrincipalBundleB.SmoothBundleMap`

* Smoothness: whatever charts the total spaces carry for which the projections are local
  diffeomorphisms, the maps of bundles are the smooth maps of the total spaces that commute
  with the action; the charts lifted from the bases are of this kind and make the total spaces
  manifolds; the maps of bundles are also the continuous maps commuting with the action, that
  is the maps of `FiniteGauge.PrincipalBundleB.ContinuousBundleMap`, that lie over a smooth map
  of the bases, so the local inverses chosen for the charts do not matter.
* General properties: a map of bundles descends to a smooth map of the bases, the only map
  through which it projects; it restricts to a bijection between fibres; the identity is a map
  of bundles and maps of bundles compose.
* Morphisms: over one base, the maps of bundles that induce the identity of the base are the
  morphisms of bundles; each of them has an inverse of the same kind; the gauge transformations
  of a bundle are its maps to itself that induce the identity.
* Pull-backs: there is a map of bundles over a given smooth map of the bases exactly when the
  first bundle is isomorphic to the pull-back of the second along that map.
* Examples: a map `f` of the bases lifts to a map `(x, γ) ↦ (f x, γ)` of the trivial bundles
  exactly when `f` is smooth; the source's squaring map of the trivial bundle with group of two
  elements over the circle, which induces squaring on the circle and is not a morphism; the maps
  from the trivial bundle over a point to itself are as many as the elements of the group.
* Non-examples: `(x, γ) ↦ (|x|, γ)` over the line is continuous and commutes with the action,
  but is not smooth; forgetting the group coordinate of a trivial bundle, and right
  multiplication by an element that is not central, do not commute with the action; a bundle
  with a map to a trivial bundle is trivial, so the connected double cover of the circle has no
  map of bundles to a trivial bundle.
-/

namespace FiniteGauge

universe u u' u'' v

namespace PrincipalBundleB

open CategoryTheory MulOpposite Topology

open scoped Manifold ContDiff

section General

variable {Γ : Type v} [Group Γ] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type u'}
  [TopologicalSpace M'] [ChartedSpace H' M'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type u''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {P' : PrincipalBundleB Γ M'} {P : PrincipalBundleB Γ M} {P'' : PrincipalBundleB Γ M''}

/-- A map of bundles is continuous. -/
theorem SmoothBundleMap.continuous (φ : SmoothBundleMap I' I P' P) : Continuous φ.toFun :=
  φ.continuous_toFun

/-- The map of the bases through which a map of bundles projects is unique. -/
theorem SmoothBundleMap.existsUnique_proj_eq (φ : SmoothBundleMap I' I P' P) :
    ∃! f : M' → M, ∀ p, P.proj (φ.toFun p) = f (P'.proj p) :=
  ⟨φ.toContinuousBundleMap.base, fun p => (φ.toContinuousBundleMap.base_proj p).symm,
    fun f hf => φ.toContinuousBundleMap.eq_base f hf⟩

/-- A map of bundles restricts to a bijection from each fibre of the first bundle onto the fibre
of the second bundle through the image point: the fibres are copies of the group, and the map
commutes with the group. -/
theorem SmoothBundleMap.bijOn_toFun_fiber (φ : SmoothBundleMap I' I P' P) (p : P'.TotalSpace) :
    Set.BijOn φ.toFun (P'.proj ⁻¹' {P'.proj p}) (P.proj ⁻¹' {P.proj (φ.toFun p)}) := by
  have h := φ.toContinuousBundleMap.bijOn_fiber (P'.proj p)
  rwa [φ.toContinuousBundleMap.base_proj] at h

/-- A map of bundles is injective on every fibre: two points of one fibre with the same image
are equal. -/
theorem SmoothBundleMap.injOn_toFun_fiber (φ : SmoothBundleMap I' I P' P) (x : M') :
    Set.InjOn φ.toFun (P'.proj ⁻¹' {x}) :=
  (φ.toContinuousBundleMap.bijOn_fiber x).injOn

/-- The identity of the total space of a bundle is a map of bundles. -/
theorem SmoothBundleMap.exists_toFun_eq_id (I : ModelWithCorners ℝ E H)
    (P : PrincipalBundleB Γ M) : ∃ φ : SmoothBundleMap I I P P, ∀ p, φ.toFun p = p :=
  ⟨SmoothBundleMap.id I P, fun _ => rfl⟩

/-- Maps of bundles compose. -/
theorem SmoothBundleMap.exists_toFun_eq_comp (φ : SmoothBundleMap I'' I' P'' P')
    (ψ : SmoothBundleMap I' I P' P) :
    ∃ χ : SmoothBundleMap I'' I P'' P, ∀ p, χ.toFun p = ψ.toFun (φ.toFun p) :=
  ⟨φ.comp ψ, fun _ => rfl⟩

variable [IsManifold I' ∞ M'] [IsManifold I ∞ M]

/-- The source's maps of bundles, given back: whatever charts the total spaces carry, provided
the projections are local diffeomorphisms for them, the maps of bundles are the smooth maps of
the total spaces that commute with the action. -/
theorem exists_smoothBundleMap_toFun_eq_iff_contMDiff [ChartedSpace H' P'.TotalSpace]
    [ChartedSpace H P.TotalSpace] (hP' : IsLocalDiffeomorph I' I' ∞ P'.proj)
    (hP : IsLocalDiffeomorph I I ∞ P.proj) (f : P'.TotalSpace → P.TotalSpace)
    (hsmul : ∀ (g : Γᵐᵒᵖ) (p : P'.TotalSpace), f (g • p) = g • f p) :
    (∃ φ : SmoothBundleMap I' I P' P, φ.toFun = f) ↔ ContMDiff I' I ∞ f := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact (ContinuousBundleMap.contMDiff_toFun_iff I' I ∞ hP' hP φ.toContinuousBundleMap).mpr
      φ.contMDiff_base
  · intro hf
    exact ⟨(⟨f, hf.continuous, hsmul⟩ : ContinuousBundleMap P' P).toSmoothBundleMap
      ((ContinuousBundleMap.contMDiff_toFun_iff I' I ∞ hP' hP
        ⟨f, hf.continuous, hsmul⟩).mp hf), rfl⟩

/-- The charts lifted from the bases are charts of this kind: over manifolds they make the total
spaces manifolds and the projections local diffeomorphisms.  For them the maps of bundles are,
as they are defined, the smooth maps of the total spaces that commute with the action. -/
theorem isLocalDiffeomorph_proj_and_exists_smoothBundleMap_toFun_eq_iff
    (f : P'.TotalSpace → P.TotalSpace)
    (hsmul : ∀ (g : Γᵐᵒᵖ) (p : P'.TotalSpace), f (g • p) = g • f p) :
    letI := P'.chartedSpaceTotalSpace H'
    letI := P.chartedSpaceTotalSpace H
    (IsManifold I' ∞ P'.TotalSpace ∧ IsLocalDiffeomorph I' I' ∞ P'.proj) ∧
      (IsManifold I ∞ P.TotalSpace ∧ IsLocalDiffeomorph I I ∞ P.proj) ∧
        ((∃ φ : SmoothBundleMap I' I P' P, φ.toFun = f) ↔ ContMDiff I' I ∞ f) :=
  ⟨⟨P'.isManifold_totalSpace I' ∞, P'.isLocalDiffeomorph_proj I' ∞⟩,
    ⟨P.isManifold_totalSpace I ∞, P.isLocalDiffeomorph_proj I ∞⟩,
    fun ⟨φ, hφ⟩ => hφ ▸ φ.contMDiff_toFun, fun hf => ⟨⟨f, hf, hsmul⟩, rfl⟩⟩

/-- A map of bundles descends to the bases: there is a smooth map of the bases through which it
projects. -/
theorem SmoothBundleMap.exists_contMDiff_proj_eq (φ : SmoothBundleMap I' I P' P) :
    ∃ f : M' → M, ContMDiff I' I ∞ f ∧ ∀ p, P.proj (φ.toFun p) = f (P'.proj p) :=
  ⟨φ.toContinuousBundleMap.base, φ.contMDiff_base,
    fun p => (φ.toContinuousBundleMap.base_proj p).symm⟩

/-- The maps of bundles are the continuous maps of the total spaces that commute with the action
and lie over a smooth map of the bases.  So they do not depend on the local inverses of the
projections chosen for the charts of the total spaces. -/
theorem exists_smoothBundleMap_toFun_eq_iff (f : P'.TotalSpace → P.TotalSpace) :
    (∃ φ : SmoothBundleMap I' I P' P, φ.toFun = f) ↔
      Continuous f ∧ (∀ (g : Γᵐᵒᵖ) (p : P'.TotalSpace), f (g • p) = g • f p) ∧
        ∃ b : M' → M, ContMDiff I' I ∞ b ∧ ∀ p, P.proj (f p) = b (P'.proj p) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.continuous_toFun, φ.map_smul', φ.exists_contMDiff_proj_eq⟩
  · rintro ⟨hc, hs, b, hb, hproj⟩
    have hbase : b = (⟨f, hc, hs⟩ : ContinuousBundleMap P' P).base :=
      (⟨f, hc, hs⟩ : ContinuousBundleMap P' P).eq_base b hproj
    exact ⟨(⟨f, hc, hs⟩ : ContinuousBundleMap P' P).toSmoothBundleMap (hbase ▸ hb), rfl⟩

/-- The maps of bundles over manifolds are the continuous maps of bundles
(`FiniteGauge.PrincipalBundleB.ContinuousBundleMap`) that lie over a smooth map of the bases. -/
theorem exists_smoothBundleMap_toFun_eq_iff_exists_bundleMap (f : P'.TotalSpace → P.TotalSpace) :
    (∃ φ : SmoothBundleMap I' I P' P, φ.toFun = f) ↔
      ∃ ψ : ContinuousBundleMap P' P, ψ.toFun = f ∧
        ∃ b : M' → M, ContMDiff I' I ∞ b ∧ ∀ p, P.proj (f p) = b (P'.proj p) := by
  rw [exists_smoothBundleMap_toFun_eq_iff]
  exact ⟨fun ⟨hc, hs, h⟩ => ⟨⟨f, hc, hs⟩, rfl, h⟩,
    fun ⟨ψ, hψ, h⟩ => hψ ▸ ⟨ψ.continuous_toFun, ψ.map_smul', hψ ▸ h⟩⟩

end General

section Morphisms

variable {Γ : Type v} [Group Γ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M] {P Q : PrincipalBundleB Γ M}

/-- The morphisms of bundles over one base are the maps of bundles that induce the identity of
the base. -/
theorem SmoothBundleMap.exists_hom_toFun_eq_iff (φ : SmoothBundleMap I I P Q) :
    (∃ f : P ⟶ Q, Hom.toFun f = φ.toFun) ↔ ∀ p, Q.proj (φ.toFun p) = P.proj p :=
  ⟨fun ⟨f, hf⟩ p => by rw [← hf]; exact Hom.proj_toFun f p,
    fun h => ⟨φ.toContinuousBundleMap.toHom h, rfl⟩⟩

variable [IsManifold I ∞ M]

/-- Every morphism of bundles over a manifold is a map of bundles: it is smooth. -/
theorem exists_smoothBundleMap_toFun_eq_hom (f : P ⟶ Q) :
    ∃ φ : SmoothBundleMap I I P Q, φ.toFun = Hom.toFun f :=
  ⟨Hom.toSmoothBundleMap I f, rfl⟩

/-- A map of bundles that induces the identity of the base is invertible, and its inverse is
again a map of bundles that induces the identity of the base. -/
theorem SmoothBundleMap.exists_inverse_of_proj_eq (φ : SmoothBundleMap I I P Q)
    (h : ∀ p, Q.proj (φ.toFun p) = P.proj p) :
    ∃ ψ : SmoothBundleMap I I Q P, (∀ q, φ.toFun (ψ.toFun q) = q) ∧
      (∀ p, ψ.toFun (φ.toFun p) = p) ∧ ∀ q, P.proj (ψ.toFun q) = Q.proj q := by
  let f : P ⟶ Q := φ.toContinuousBundleMap.toHom h
  have := hom_isIso f
  refine ⟨Hom.toSmoothBundleMap I (inv f), fun q => ?_, fun p => ?_,
    fun q => Hom.proj_toFun (inv f) q⟩
  · exact congrFun (congrArg Hom.toFun (IsIso.inv_hom_id f)) q
  · exact congrFun (congrArg Hom.toFun (IsIso.hom_inv_id f)) p

/-- Two bundles over one base are equivalent, that is, joined by a morphism, exactly when there
is a map of bundles between them that induces the identity of the base. -/
theorem nonempty_hom_iff_exists_smoothBundleMap :
    Nonempty (P ⟶ Q) ↔ ∃ φ : SmoothBundleMap I I P Q, ∀ p, Q.proj (φ.toFun p) = P.proj p :=
  ⟨fun ⟨f⟩ => ⟨Hom.toSmoothBundleMap I f, Hom.proj_toFun f⟩,
    fun ⟨φ, h⟩ => ⟨φ.toContinuousBundleMap.toHom h⟩⟩

/-- The gauge transformations of a bundle are its maps of bundles to itself that induce the
identity of the base. -/
theorem isGaugeTransformation_iff_exists_smoothBundleMap (ψ : P.TotalSpace → P.TotalSpace) :
    P.IsGaugeTransformation ψ ↔
      ∃ φ : SmoothBundleMap I I P P, φ.toFun = ψ ∧ ∀ p, P.proj (φ.toFun p) = P.proj p := by
  constructor
  · rintro ⟨hc, hs, hp⟩
    exact ⟨Hom.toSmoothBundleMap I (⟨ψ, hc, hs, hp⟩ : P ⟶ P), rfl, hp⟩
  · rintro ⟨φ, rfl, h⟩
    exact ⟨φ.continuous_toFun, φ.map_smul', h⟩

end Morphisms

section Pullback

variable {Γ : Type v} [Group Γ] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M' M : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P' : PrincipalBundleB Γ M'} {P : PrincipalBundleB Γ M}

/-- The pull-back of a bundle along a smooth map has a map of bundles to the bundle. -/
theorem nonempty_smoothBundleMap_pullback (P : PrincipalBundleB Γ M) (f : C(M', M))
    (hf : ContMDiff I' I ∞ f) : Nonempty (SmoothBundleMap I' I (P.pullback f) P) :=
  ⟨SmoothBundleMap.ofPullback P f hf⟩

/-- There is a map of bundles over a given smooth map of the bases exactly when the first bundle
is isomorphic to the pull-back of the second along that map. -/
theorem exists_smoothBundleMap_proj_eq_iff (f : C(M', M)) (hf : ContMDiff I' I ∞ f) :
    (∃ φ : SmoothBundleMap I' I P' P, ∀ p, P.proj (φ.toFun p) = f (P'.proj p)) ↔
      Nonempty (P' ≅ P.pullback f) := by
  constructor
  · rintro ⟨φ, h⟩
    exact (ContinuousBundleMap.exists_base_eq_iff_nonempty_iso_pullback f).mp
      ⟨φ.toContinuousBundleMap,
        ContinuousMap.ext fun x => (congrFun (φ.toContinuousBundleMap.eq_base f h) x).symm⟩
  · intro h
    obtain ⟨ψ, rfl⟩ := (ContinuousBundleMap.exists_base_eq_iff_nonempty_iso_pullback f).mpr h
    exact ⟨ψ.toSmoothBundleMap hf, fun p => (ψ.base_proj p).symm⟩

end Pullback

section Trivial

variable {Γ : Type v} [Group Γ] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type u'}
  [TopologicalSpace M'] [ChartedSpace H' M'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A bundle with a map of bundles to a trivial bundle is trivial. -/
theorem SmoothBundleMap.nonempty_iso_trivial {P' : PrincipalBundleB Γ M'}
    (φ : SmoothBundleMap I' I P' (trivial Γ M)) : Nonempty (P' ≅ trivial Γ M') := by
  let _ : TopologicalSpace Γ := ⊥
  let f : P' ⟶ trivial Γ M' :=
    { toFun := fun p => ((P'.proj p, (show M × Γ from φ.toFun p).2) : M' × Γ)
      continuous_toFun := P'.isQuotientCoveringMap.toIsQuotientMap.continuous.prodMk
        (continuous_snd.comp φ.continuous_toFun)
      map_smul' := fun g p => Prod.ext (P'.isQuotientCoveringMap.map_smul g)
        (congrArg (fun q : M × Γ => q.2) (φ.map_smul' g p))
      proj_toFun := fun _ => rfl }
  have := hom_isIso f
  exact ⟨asIso f⟩

/-- Non-example: forgetting the group coordinate, `(x, γ) ↦ (x, 1)`, induces the identity of
the base, but does not commute with a non-trivial group: it is not a map of bundles. -/
theorem not_exists_smoothBundleMap_forget [Nontrivial Γ] [Nonempty M] :
    ¬ ∃ φ : SmoothBundleMap I I (trivial Γ M) (trivial Γ M),
        ∀ p : M × Γ, φ.toFun p = ((p.1, 1) : M × Γ) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have h := φ.map_smul' (op g) (show (trivial Γ M).TotalSpace from ((x, 1) : M × Γ))
  have h1 : φ.toFun (op g • (show (trivial Γ M).TotalSpace from ((x, 1) : M × Γ))) =
      ((x, 1) : M × Γ) := hφ _
  have h2 : φ.toFun (show (trivial Γ M).TotalSpace from ((x, 1) : M × Γ)) =
      ((x, 1) : M × Γ) := hφ _
  rw [h1, h2] at h
  have h3 : (1 : Γ) = 1 * g := congrArg (fun q : M × Γ => q.2) h
  exact hg (by simpa using h3.symm)

variable [IsManifold I' ∞ M'] [IsManifold I ∞ M]

/-- Example and non-example: a map `f` of the bases lifts to a map `(x, γ) ↦ (f x, γ)` of the
trivial bundles exactly when `f` is smooth. -/
theorem exists_smoothBundleMap_trivial_iff (f : M' → M) :
    (∃ φ : SmoothBundleMap I' I (trivial Γ M') (trivial Γ M),
      ∀ p : M' × Γ, φ.toFun p = ((f p.1, p.2) : M × Γ)) ↔ ContMDiff I' I ∞ f := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hbase : f = φ.toContinuousBundleMap.base :=
      φ.toContinuousBundleMap.eq_base f fun p => congrArg (fun q : M × Γ => q.1) (hφ p)
    rw [hbase]
    exact φ.contMDiff_base
  · intro hf
    exact ⟨(trivialMap (Γ := Γ) ⟨f, hf.continuous⟩).toSmoothBundleMap
      (by rw [base_trivialMap]; exact hf), fun _ => rfl⟩

/-- Non-example: right multiplication by `g` on the trivial bundle over a non-empty base is a
map of bundles only when `g` is central. -/
theorem exists_smoothBundleMap_eq_smul_iff [Nonempty M] (g : Γ) :
    (∃ φ : SmoothBundleMap I I (trivial Γ M) (trivial Γ M), ∀ p, φ.toFun p = op g • p) ↔
      g ∈ Subgroup.center Γ := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨x⟩ := ‹Nonempty M›
    rw [Subgroup.mem_center_iff]
    intro h
    have h1 := φ.map_smul' (op h) (show (trivial Γ M).TotalSpace from ((x, 1) : M × Γ))
    rw [hφ, hφ] at h1
    have h2 : (1 * h) * g = (1 * g) * h := congrArg (fun q : M × Γ => q.2) h1
    simpa using h2
  · intro hg
    refine ⟨Hom.toSmoothBundleMap I (trivialLeftMul g), fun p => ?_⟩
    exact Prod.ext rfl ((Subgroup.mem_center_iff.mp hg (show M × Γ from p).2).symm)

end Trivial

section Line

variable {Γ : Type v} [Group Γ]

/-- Non-example: over the line, `(x, γ) ↦ (|x|, γ)` is a continuous map of the total space of
the trivial bundle which commutes with the action, but it is not smooth: it is not a map of
bundles. -/
theorem not_exists_smoothBundleMap_abs :
    (∃ φ : ContinuousBundleMap (trivial Γ ℝ) (trivial Γ ℝ),
      ∀ p : ℝ × Γ, φ.toFun p = ((|p.1|, p.2) : ℝ × Γ)) ∧
    ¬ ∃ φ : SmoothBundleMap 𝓘(ℝ) 𝓘(ℝ) (trivial Γ ℝ) (trivial Γ ℝ),
        ∀ p : ℝ × Γ, φ.toFun p = ((|p.1|, p.2) : ℝ × Γ) := by
  refine ⟨⟨trivialMap ⟨fun x : ℝ => |x|, continuous_abs⟩, fun _ => rfl⟩, fun h => ?_⟩
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun x : ℝ => |x| :=
    (exists_smoothBundleMap_trivial_iff (Γ := Γ) (I' := 𝓘(ℝ)) (I := 𝓘(ℝ)) fun x : ℝ => |x|).mp h
  exact not_differentiableAt_abs_zero
    ((contMDiff_iff_contDiff.mp h1).differentiable (by simp) 0)

end Line

section Point

variable {Γ : Type v} [Group Γ]

/-- A map of bundles out of the trivial bundle over a point is determined by the image of one
point. -/
theorem SmoothBundleMap.eq_of_apply_one_eq
    (φ ψ : SmoothBundleMap 𝓘(ℝ, PUnit.{u + 1}) 𝓘(ℝ, PUnit.{u + 1}) (trivial Γ PUnit.{u + 1})
      (trivial Γ PUnit.{u + 1}))
    (h : φ.toFun ((PUnit.unit, 1) : PUnit × Γ) = ψ.toFun ((PUnit.unit, 1) : PUnit × Γ)) :
    φ = ψ := by
  apply SmoothBundleMap.ext
  funext p
  have hp : p = op (show PUnit × Γ from p).2 •
      (show (trivial Γ PUnit.{u + 1}).TotalSpace from ((PUnit.unit, 1) : PUnit × Γ)) :=
    Prod.ext rfl (one_mul _).symm
  rw [hp, φ.map_smul', ψ.map_smul', h]

/-- Value: the maps of bundles from the trivial bundle over a point to itself are the left
multiplications, as many as the elements of the group. -/
theorem card_smoothBundleMap_trivial_punit :
    Nat.card (SmoothBundleMap 𝓘(ℝ, PUnit.{u + 1}) 𝓘(ℝ, PUnit.{u + 1}) (trivial Γ PUnit.{u + 1})
      (trivial Γ PUnit.{u + 1})) = Nat.card Γ := by
  refine Nat.card_congr
    { toFun := fun φ => (show PUnit × Γ from φ.toFun ((PUnit.unit, 1) : PUnit × Γ)).2
      invFun := fun γ => Hom.toSmoothBundleMap 𝓘(ℝ, PUnit.{u + 1}) (trivialLeftMul γ)
      left_inv := fun φ => SmoothBundleMap.eq_of_apply_one_eq _ _ (Prod.ext rfl (mul_one _))
      right_inv := fun γ => mul_one γ }

end Point

section Circle

/-- The source's example: on the trivial bundle with the group of two elements over the circle,
`(z, g) ↦ (z², g)` is a map of bundles; it induces `z ↦ z²` on the circle, so it is not a
morphism of bundles. -/
theorem exists_smoothBundleMap_circle_sq :
    ∃ φ : SmoothBundleMap (𝓡 1) (𝓡 1) (trivial (Multiplicative (ZMod 2)) Circle)
        (trivial (Multiplicative (ZMod 2)) Circle),
      (∀ p : Circle × Multiplicative (ZMod 2),
        φ.toFun p = ((p.1 ^ 2, p.2) : Circle × Multiplicative (ZMod 2))) ∧
      (∀ p : Circle × Multiplicative (ZMod 2),
        (trivial (Multiplicative (ZMod 2)) Circle).proj (φ.toFun p) = p.1 ^ 2) ∧
      ¬ ∃ f : trivial (Multiplicative (ZMod 2)) Circle ⟶ trivial (Multiplicative (ZMod 2)) Circle,
        Hom.toFun f = φ.toFun := by
  obtain ⟨φ, hφ⟩ := (exists_smoothBundleMap_trivial_iff (Γ := Multiplicative (ZMod 2))
    (I' := 𝓡 1) (I := 𝓡 1) fun z : Circle => z ^ 2).mpr (contMDiff_pow 2)
  have hproj : ∀ p : Circle × Multiplicative (ZMod 2),
      (trivial (Multiplicative (ZMod 2)) Circle).proj (φ.toFun p) = p.1 ^ 2 := fun p =>
    congrArg (fun q : Circle × Multiplicative (ZMod 2) => q.1) (hφ p)
  refine ⟨φ, hφ, hproj, ?_⟩
  rintro ⟨f, hf⟩
  have h1 := (SmoothBundleMap.exists_hom_toFun_eq_iff (𝓡 1) φ).mp ⟨f, hf⟩
    ((Circle.exp Real.pi, 1) : Circle × Multiplicative (ZMod 2))
  have h2 : Circle.exp Real.pi ^ 2 = Circle.exp Real.pi := (hproj _).symm.trans h1
  have h3 : Circle.exp Real.pi = 1 := by
    have h4 : Circle.exp Real.pi * Circle.exp Real.pi = Circle.exp Real.pi * 1 := by
      rw [mul_one, ← pow_two, h2]
    exact mul_left_cancel h4
  have h5 : ((Circle.exp Real.pi : Circle) : ℂ) = 1 := by rw [h3]; rfl
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h5
  norm_num at h5

/-- Non-example: the connected double cover of the circle has no map of bundles to a trivial
bundle, over any manifold and whatever the charts of the circle. -/
theorem isEmpty_smoothBundleMap_circleDoubleCover_trivial {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    [ChartedSpace H' (AddCircle (1 : ℝ))] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] :
    IsEmpty (SmoothBundleMap I' I circleDoubleCover (trivial CircleTwoTorsion M)) :=
  ⟨fun φ => circleDoubleCover_not_trivial φ.nonempty_iso_trivial⟩

end Circle

end PrincipalBundleB

end FiniteGauge
