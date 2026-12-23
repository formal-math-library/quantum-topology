import Canon.Lemmas.AlgebraicGeometry.LocalIdeal
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Exhaustion
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.PointSheaf

/-!
# Bounded points with given coordinates form a closed condition

Fix a point `x` of `X^I` over `Spec R` and a submodule `N` with finite projective quotient.  An
ideal of `R` decides after which changes of the base `x` carries a trivialised torsor in the band
of width `m` with twist coordinates `N`.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.exists_ideal_isBandCoords`
* `AlgebraicGeometry.BeilinsonDrinfeld.IsBandCoords.point_unique`: the point is determined by its
  coordinates.
* `AlgebraicGeometry.BeilinsonDrinfeld.IsBandCoords.coords_unique`: so are the coordinates by the
  point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped TensorProduct
open Grassmannian (extendSubmodule)
open HopfAlgebra (InBand)

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Finite I] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {R : Type u} [CommRing R] [Algebra k R] {𝒲 : ChartFamily X}
  {M L : ℕ} {s : ∀ h, Fin M → 𝒲.A h} {m : ℕ} {𝔐 : HopfAlgebra.MatrixModel k H}

omit [IsSeparated X.hom] in
/-- Changes of the base compose on points of the power. -/
theorem basePoint_basePoint (R' R'' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] [CommRing R''] [Algebra k R''] [Algebra R R''] [IsScalarTower k R R'']
    [Algebra R' R''] [IsScalarTower k R' R''] [IsScalarTower R R' R'']
    (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I) :
    basePoint R'' (basePoint R' x) = basePoint R'' x := by
  rw [basePoint, basePoint, basePoint, ← Category.assoc, ← algHomEquivSpec_comp]
  congr 2
  exact AlgHom.ext fun r => (IsScalarTower.algebraMap_apply R R' R'' r).symm

/-- Bounded points with the same point of the power and the same coordinates are equal where a
chart exists. -/
theorem Point.eq_of_isBandCoords (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    {a b : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R)).asOver (Spec (.of k)))}
    (hx : a.x = b.x) (hC : Nonempty (Chart 𝒲 a.x))
    {N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)}
    (ha : IsBandCoords 𝔐 s m a.cls N) (hb : IsBandCoords 𝔐 s m b.cls N) : a = b := by
  obtain ⟨x, c⟩ := a
  obtain ⟨y, d⟩ := b
  obtain rfl : x = y := hx
  obtain ⟨C⟩ := hC
  exact congrArg (Point.mk x) (ha.cls_eq hs hL hb C)

/-- Where charts cover the power, the complement of the graphs is flatly dense. -/
theorem isFlatlyDense_offGraphs_of_cover
    (h𝒲 : ∀ z : (power X I).left, ∃ (R₀ : CommAlgCat.{u} k)
      (x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I),
      IsOpenImmersion x₀.left ∧ z ∈ Set.range x₀.left ∧ Nonempty (Chart 𝒲 x₀))
    (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I) :
    BeilinsonDrinfeldGrassmannian.IsFlatlyDense (offGraphs x) := by
  obtain ⟨d, g, hg, hC⟩ := exists_chart_away h𝒲 x
  exact isFlatlyDense_offGraphs hg x hC

namespace IsBandCoords

variable (h𝒲 : ∀ z : (power X I).left, ∃ (R₀ : CommAlgCat.{u} k)
  (x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I),
  IsOpenImmersion x₀.left ∧ z ∈ Set.range x₀.left ∧ Nonempty (Chart 𝒲 x₀))
  {a b : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R)).asOver (Spec (.of k)))}
  {N N' : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)}

include h𝒲 in
/-- **A bounded point is determined by its point of the power and its coordinates.** -/
theorem point_unique (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L) (hx : a.x = b.x)
    (ha : IsBandCoords 𝔐 s m a.cls N) (hb : IsBandCoords 𝔐 s m b.cls N) : a = b := by
  obtain ⟨d, g, hg, hC⟩ := exists_chart_away h𝒲 a.x
  have : IsAffine ((Spec (.of H)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of H)))
  refine Point.ext_of_span hg (isFlatlyDense_offGraphs hg a.x hC) fun j => ?_
  exact Point.eq_of_isBandCoords hs hL (congrArg (awayMap (g j) ≫ ·) hx) (hC j)
    (ha.baseChange (Localization.Away (g j))) (hb.baseChange (Localization.Away (g j)))

include h𝒲 in
/-- **The coordinates of a bounded point are unique.** -/
theorem coords_unique (ha : IsBandCoords 𝔐 s m a.cls N) (ha' : IsBandCoords 𝔐 s m a.cls N') :
    N = N' := by
  obtain ⟨d, g, hg, hC⟩ := exists_chart_away h𝒲 a.x
  refine Grassmannian.eq_of_forall_extend_eq hg fun j => ?_
  obtain ⟨C⟩ := hC j
  exact (ha.coords_eq _ C).symm.trans (ha'.coords_eq _ C)

end IsBandCoords

/-- Over a base with a chart, bounded points with given coordinates are classes in that chart with
the band and those coordinates. -/
theorem exists_isBandCoords_iff (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}
    {N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)}
    {y : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I} (hy : y = x) (C : Chart 𝒲 y) :
    (∃ pt : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R)).asOver (Spec (.of k))),
      pt.x = x ∧ IsBandCoords 𝔐 s m pt.cls N) ↔
    ∃ cls, InBand C.eqn m (C.lattice 𝔐 cls) ∧ C.coords s m (C.lattice 𝔐 cls) = N := by
  subst hy
  constructor
  · rintro ⟨⟨z, c⟩, hz, h⟩
    obtain rfl : z = y := hz
    exact ⟨c, IsBandCoords.of_chart (pt := ⟨z, c⟩) h C⟩
  · rintro ⟨cls, hband, hcoords⟩
    refine ⟨⟨y, cls⟩, rfl, ?_⟩
    have key : ∀ (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
        (C' : Chart 𝒲 (basePoint R' y)),
        InBand C'.eqn m (C'.lattice 𝔐 (baseClass R' cls)) ∧
          C'.coords s m (C'.lattice 𝔐 (baseClass R' cls)) = extendSubmodule R' N := by
      intro R' _ _ _ _ C'
      obtain ⟨E, hE, hEc⟩ := Chart.exists_baseChange (p := ⟨y, cls⟩) hs hL C hband R'
      obtain ⟨h₁, h₂⟩ := Chart.inBand_coords_of_eq hs rfl E C' hE
      exact ⟨h₁, h₂.trans (hEc.trans (congrArg (extendSubmodule R') hcoords))⟩
    exact ⟨fun R' _ _ _ _ C' => (key R' C').1, fun R' _ _ _ _ C' => (key R' C').2⟩

/-- A chart over a change of the base gives one over every further change. -/
theorem nonempty_chart_basePoint {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}
    (R' R'' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    [CommRing R''] [Algebra k R''] [Algebra R R''] [IsScalarTower k R R''] [Algebra R' R'']
    [IsScalarTower R R' R''] (C : Chart 𝒲 (basePoint R' x)) :
    Nonempty (Chart 𝒲 (basePoint R'' x)) := by
  have : IsScalarTower k R' R'' := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k R R', ← IsScalarTower.algebraMap_apply R R' R'',
      IsScalarTower.algebraMap_apply k R R'']
  rw [← basePoint_basePoint R' R'' x]
  exact nonempty_chart_comp C (IsScalarTower.toAlgHom k R' R'')

variable (h𝒲 : ∀ z : (power X I).left, ∃ (R₀ : CommAlgCat.{u} k)
  (x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I),
  IsOpenImmersion x₀.left ∧ z ∈ Set.range x₀.left ∧ Nonempty (Chart 𝒲 x₀))

/-- The inverse image of a point of a member of a cover along a map to an algebra. -/
theorem map_away_isBandCoords {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}
    {N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)} {r : R}
    {a : Point X ((Spec (.of H)).asOver (Spec (.of k))) I
      ((Spec (.of (Localization.Away r))).asOver (Spec (.of k)))}
    (hax : a.x = basePoint (Localization.Away r) x)
    (ha : IsBandCoords 𝔐 s m a.cls (extendSubmodule (Localization.Away r) N))
    {T : Type u} [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    (φ : Localization.Away r →ₐ[k] T) (hφ : ∀ t, φ (algebraMap R _ t) = algebraMap R T t) :
    (a.map (algHomEquivSpec φ)).x = basePoint T x ∧
      IsBandCoords 𝔐 s m (a.map (algHomEquivSpec φ)).cls (extendSubmodule T N) := by
  let _ : Algebra (Localization.Away r) T := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Localization.Away r) T :=
    IsScalarTower.of_algebraMap_eq fun t => (φ.commutes t).symm
  have : IsScalarTower R (Localization.Away r) T :=
    IsScalarTower.of_algebraMap_eq fun t => (hφ t).symm
  have e : IsScalarTower.toAlgHom k (Localization.Away r) T = φ := AlgHom.ext fun _ => rfl
  refine ⟨?_, ?_⟩
  · show algHomEquivSpec φ ≫ a.x = _
    rw [hax, ← e]
    exact basePoint_basePoint (Localization.Away r) T x
  · rw [← Grassmannian.extendSubmodule_extendSubmodule (A := R) (B := Localization.Away r) T N,
      ← e]
    exact ha.baseChange T

include h𝒲 in
/-- **Bounded points with given coordinates glue.** -/
theorem exists_isBandCoords_of_away (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I)
    (N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)) {d : ℕ} {g : Fin d → R}
    (hg : Ideal.span (Set.range g) = ⊤)
    (hC : ∀ j, Nonempty (Chart 𝒲 (basePoint (Localization.Away (g j)) x)))
    (h : ∀ j, ∃ a : Point X ((Spec (.of H)).asOver (Spec (.of k))) I
        ((Spec (.of (Localization.Away (g j)))).asOver (Spec (.of k))),
      a.x = basePoint (Localization.Away (g j)) x ∧
        IsBandCoords 𝔐 s m a.cls (extendSubmodule (Localization.Away (g j)) N)) :
    ∃ pt : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R)).asOver (Spec (.of k))),
      pt.x = x ∧ IsBandCoords 𝔐 s m pt.cls N := by
  choose a hax ha using h
  have : IsAffine ((Spec (.of H)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of H)))
  have : Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom := by
    show Flat (Spec.map (CommRingCat.ofHom (algebraMap k H)))
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  obtain ⟨p, hp⟩ := Point.exists_glue hg (isFlatlyDense_offGraphs_of_cover h𝒲) a
    fun i j T _ _ f f' hff => by
      let _ : Algebra R T := (f.comp (IsScalarTower.toAlgHom k R _)).toRingHom.toAlgebra
      have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun t =>
        ((f.comp (IsScalarTower.toAlgHom k R _)).commutes t).symm
      obtain ⟨hxi, hi⟩ := map_away_isBandCoords (hax i) (ha i) f fun t => rfl
      obtain ⟨hxj, hj⟩ := map_away_isBandCoords (hax j) (ha j) f'
        fun t => (AlgHom.congr_fun hff t).symm
      exact hi.point_unique h𝒲 hs hL (hxi.trans hxj.symm) hj
  have hpx : p.x = x := (isOpenFamily_awayMap (k := k) hg).hom_ext fun j =>
    (congrArg Point.x (hp j)).trans (hax j)
  subst hpx
  let C := fun j => (hC j).some
  have key : ∀ j, InBand (C j).eqn m
        ((C j).lattice 𝔐 (p.baseChange (Localization.Away (g j))).cls) ∧
      (C j).coords s m ((C j).lattice 𝔐 (p.baseChange (Localization.Away (g j))).cls) =
        extendSubmodule (Localization.Away (g j)) N := fun j => by
    have h := (ha j).of_eq (R' := Localization.Away (g j)) (pt' := p.baseChange _)
      ((hp j).trans (Point.baseChange_self (a j)).symm) (C j)
    rwa [Grassmannian.extendSubmodule_self] at h
  exact ⟨p, rfl, IsBandCoords.of_away hs hL hg C (fun j => (key j).1) fun j => (key j).2⟩

include h𝒲 in
/-- **Bounded points with given coordinates form a closed condition.** -/
theorem exists_ideal_isBandCoords
    (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    (x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I)
    (N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R))
    [Module.Projective R ((ULift.{u} (Fin M) × Fin 𝔐.n → R) ⧸ N)] :
    ∃ J : Ideal R, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B],
      (∃ cls : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
          (openInclusion (offGraphs (basePoint B x))),
        IsBandCoords 𝔐 s m cls (extendSubmodule B N)) ↔ J ≤ RingHom.ker (algebraMap R B) := by
  classical
  obtain ⟨d, g, hg, hC⟩ := exists_chart_away h𝒲 x
  -- the condition
  let P : ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B], Prop :=
    fun B _ _ _ _ => ∃ pt : Point X ((Spec (.of H)).asOver (Spec (.of k))) I
        ((Spec (.of B)).asOver (Spec (.of k))),
      pt.x = basePoint B x ∧ IsBandCoords 𝔐 s m pt.cls (extendSubmodule B N)
  let P' : ∀ (B : Type u) [CommRing B] [Algebra R B], Prop := fun B _ _ =>
    let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
    P B
  have hP' : ∀ (B : Type u) [CommRing B] [i₁ : Algebra k B] [Algebra R B] [IsScalarTower k R B],
      P' B ↔ P B := fun B _ i₁ _ _ => by
    obtain rfl : i₁ = ((algebraMap R B).comp (algebraMap k R)).toAlgebra :=
      Algebra.algebra_ext _ _ fun a => IsScalarTower.algebraMap_apply k R B a
    exact Iff.rfl
  refine (Algebra.exists_ideal_of_localizationSpan g P' hg (fun B _ _ => ?_) fun j => ?_).imp
    fun J hJ B _ _ _ _ => Iff.trans ?_ ((hP' B).symm.trans (hJ B))
  rotate_right
  · -- classes are points over the given point
    refine ⟨fun ⟨cls, h⟩ => ⟨⟨basePoint B x, cls⟩, rfl, h⟩, ?_⟩
    rintro ⟨⟨z, cls⟩, hz, h⟩
    obtain rfl : z = basePoint B x := hz
    exact ⟨cls, h⟩
  · -- locality
    let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
    let b : Fin d → B := fun j => algebraMap R B (g j)
    have hb : Ideal.span (Set.range b) = ⊤ := by
      rw [show Set.range b = algebraMap R B '' Set.range g from Set.range_comp _ g,
        ← Ideal.map_span, hg, Ideal.map_top]
    have hP : ∀ j, P' (Localization.Away (b j)) ↔ P (Localization.Away (b j)) := fun j => hP' _
    rw [hP' B]
    simp only [b] at hP ⊢
    simp only [hP]
    constructor
    · rintro ⟨pt, hx, hpt⟩ j
      refine ⟨pt.baseChange _, ?_, ?_⟩
      · show basePoint _ pt.x = _
        rw [hx, basePoint_basePoint]
      · rw [← Grassmannian.extendSubmodule_extendSubmodule (A := R) (B := B)]
        exact hpt.baseChange _
    · intro h
      refine exists_isBandCoords_of_away h𝒲 hs hL _ _ hb (fun j => ?_) fun j => ?_
      · obtain ⟨C⟩ := hC j
        let _ : Algebra (Localization.Away (g j)) (Localization.Away (b j)) :=
          (IsLocalization.Away.lift (g j) (g := algebraMap R (Localization.Away (b j))) (by
            rw [IsScalarTower.algebraMap_apply R B (Localization.Away (b j))]
            exact IsLocalization.Away.algebraMap_isUnit (b j))).toAlgebra
        have : IsScalarTower R (Localization.Away (g j)) (Localization.Away (b j)) :=
          IsScalarTower.of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq (g j) _ r).symm
        rw [basePoint_basePoint]
        exact nonempty_chart_basePoint (Localization.Away (g j)) (Localization.Away (b j)) C
      · obtain ⟨a, hax, ha⟩ := h j
        refine ⟨a, ?_, ?_⟩
        · rw [hax, basePoint_basePoint]
        · rwa [Grassmannian.extendSubmodule_extendSubmodule]
  · -- on a member of the cover
    obtain ⟨C⟩ := hC j
    have := Grassmannian.projective_quotient_extendSubmodule N (Localization.Away (g j))
    obtain ⟨J, hJ⟩ := C.exists_ideal_coords hs 𝔐 hL (extendSubmodule (Localization.Away (g j)) N)
    refine ⟨J, fun B _ _ _ _ => ?_⟩
    let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
    have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower k (Localization.Away (g j)) B := IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply k R (Localization.Away (g j)),
        ← IsScalarTower.algebraMap_apply R (Localization.Away (g j)) B,
        IsScalarTower.algebraMap_apply k R B]
    let _ : Algebra C.S (B ⊗[Localization.Away (g j)] C.S) := Algebra.TensorProduct.rightAlgebra
    have : IsScalarTower k C.S (B ⊗[Localization.Away (g j)] C.S) :=
      IsScalarTower.of_algebraMap_eq fun r => by
        rw [IsScalarTower.algebraMap_apply k (Localization.Away (g j)) (B ⊗[_] C.S),
          IsScalarTower.algebraMap_apply k (Localization.Away (g j)) C.S,
          ← IsScalarTower.algebraMap_apply (Localization.Away (g j)) C.S (B ⊗[_] C.S)]
    rw [hP' B, ← hJ B (B ⊗[Localization.Away (g j)] C.S),
      Grassmannian.extendSubmodule_extendSubmodule]
    exact exists_isBandCoords_iff hs hL (basePoint_basePoint (Localization.Away (g j)) B x)
      (C.ofIsPushout B (B ⊗[Localization.Away (g j)] C.S))

end AlgebraicGeometry.BeilinsonDrinfeld
