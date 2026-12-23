import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Point
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Bounded
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartRestrict
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.StableChart

/-!
# Bounded points under change of the base

The inverse image of a bounded point with twist coordinates is bounded with the image
coordinates.  The equation of the graphs in the chart on a pushout is the image of the equation.

## Main definitions

* `AlgebraicGeometry.BeilinsonDrinfeld.Point.baseChange`: the inverse image of a point.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.Chart.eqn_ofIsPushout`
* `AlgebraicGeometry.BeilinsonDrinfeld.IsBandCoords.of_eq`
* `AlgebraicGeometry.BeilinsonDrinfeld.IsBandCoords.baseChange`
* `AlgebraicGeometry.BeilinsonDrinfeld.IsBandCoords.cls_eq`: coordinates determine the trivialised torsor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open BeilinsonDrinfeldGrassmannian (graphPoly sectionOfIsPushout)
open Grassmannian (extendSubmodule)

namespace HopfAlgebra

variable {S K : Type*} [CommRing S] [CommRing K] [Algebra S K] {f : S} {n : ℕ}

/-- Bands grow with their width. -/
theorem InBand.mono_width {N N' : ℕ} {Λ : Submodule S (Fin n → K)} (h : InBand f N Λ) (hN : N ≤ N') :
    InBand f N' Λ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨fun s => ?_, fun w hw i => ?_⟩
  · convert h.lower (fun i => f ^ d * s i) using 1
    funext i
    rw [pow_add, mul_assoc]
  · obtain ⟨t, ht⟩ := h.upper hw i
    exact ⟨f ^ d * t, by rw [map_mul, ht, pow_add, map_mul]; ring⟩

end HopfAlgebra

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Finite I]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The equation of the graphs in the chart on a pushout is the image of the equation. -/
theorem Chart.eqn_ofIsPushout {𝒲 : ChartFamily X}
    {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I} (C : Chart 𝒲 x) (R' S' : Type u)
    [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] [CommRing S'] [Algebra k S']
    [Algebra R' S'] [IsScalarTower k R' S'] [Algebra C.S S'] [IsScalarTower k C.S S']
    [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R C.S S']
    [Algebra.IsPushout R R' C.S S'] :
    (C.ofIsPushout R' S').eqn = algebraMap C.S S' C.eqn := by
  have hsec : (@Finset.univ I (Fintype.ofFinite I)).toList.map
      (fun i => sectionOfIsPushout R' S' (C.σ i)) = C.sections.map (sectionOfIsPushout R' S') := by
    rw [sections, List.map_map]
    rfl
  show Polynomial.aeval (algebraMap C.S S' C.coordinate)
    (graphPoly (algebraMap C.S S' C.coordinate) ((@Finset.univ I (Fintype.ofFinite I)).toList.map
      fun i => sectionOfIsPushout R' S' (C.σ i))) = _
  rw [hsec, BeilinsonDrinfeldGrassmannian.graphPoly_map_of_forall (x := C.coordinate) _
    (sectionOfIsPushout R' S') (fun t => by
      rw [BeilinsonDrinfeldGrassmannian.sectionOfIsPushout_algebraMap]) C.sections,
    Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]

variable [IsSeparated X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

namespace Point

/-- The inverse image of a point along a change of the base. -/
abbrev baseChange (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    (pt : Point X G I ((Spec (.of R)).asOver (Spec (.of k)))) :
    Point X G I ((Spec (.of R')).asOver (Spec (.of k))) :=
  pt.map (algHomEquivSpec (IsScalarTower.toAlgHom k R R'))

/-- Changes of the base compose. -/
theorem baseChange_baseChange (R' R'' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] [CommRing R''] [Algebra k R''] [Algebra R R''] [IsScalarTower k R R'']
    [Algebra R' R''] [IsScalarTower k R' R''] [IsScalarTower R R' R'']
    (pt : Point X G I ((Spec (.of R)).asOver (Spec (.of k)))) :
    (pt.baseChange R').baseChange R'' = pt.baseChange R'' := by
  rw [baseChange, baseChange, map_map, ← algHomEquivSpec_comp]
  congr 2
  exact AlgHom.ext fun r => (IsScalarTower.algebraMap_apply R R' R'' r).symm

/-- No change of the base. -/
theorem baseChange_self (pt : Point X G I ((Spec (.of R)).asOver (Spec (.of k)))) :
    pt.baseChange R = pt := by
  rw [baseChange, show IsScalarTower.toAlgHom k R R = AlgHom.id k R from AlgHom.ext fun _ => rfl,
    algHomEquivSpec_id, map_id]

end Point

namespace IsBandCoords

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {𝔐 : HopfAlgebra.MatrixModel k H} {𝒲 : ChartFamily X} {M : ℕ} {s : ∀ h, Fin M → 𝒲.A h} {m : ℕ}
  {pt : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R)).asOver (Spec (.of k)))}
  {N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)}

/-- Charts at any point equal to an inverse image see the band and the coordinates. -/
theorem of_eq (h : IsBandCoords 𝔐 s m pt.cls N) {R' : Type u} [CommRing R'] [Algebra k R']
    [Algebra R R'] [IsScalarTower k R R']
    {pt' : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R')).asOver (Spec (.of k)))}
    (he : pt' = pt.baseChange R') (C : Chart 𝒲 pt'.x) :
    HopfAlgebra.InBand C.eqn m (C.lattice 𝔐 pt'.cls) ∧
      C.coords s m (C.lattice 𝔐 pt'.cls) = extendSubmodule R' N := by
  subst he
  exact ⟨h.inBand R' C, h.coords_eq R' C⟩

/-- In a chart at the point itself. -/
theorem of_chart (h : IsBandCoords 𝔐 s m pt.cls N) (C : Chart 𝒲 pt.x) :
    HopfAlgebra.InBand C.eqn m (C.lattice 𝔐 pt.cls) ∧
      C.coords s m (C.lattice 𝔐 pt.cls) = N := by
  have := h.of_eq (R' := R) (Point.baseChange_self pt).symm C
  rwa [Grassmannian.extendSubmodule_self] at this

/-- **Bounded points pass to every new base.** -/
theorem baseChange (h : IsBandCoords 𝔐 s m pt.cls N) (R' : Type u) [CommRing R'] [Algebra k R']
    [Algebra R R'] [IsScalarTower k R R'] :
    IsBandCoords 𝔐 s m (pt.baseChange R').cls (extendSubmodule R' N) := by
  have key : ∀ (R'' : Type u) [CommRing R''] [Algebra k R''] [Algebra R' R'']
      [IsScalarTower k R' R''] (C : Chart 𝒲 (basePoint R'' (pt.baseChange R').x)),
      HopfAlgebra.InBand C.eqn m (C.lattice 𝔐 (baseClass R'' (pt.baseChange R').cls)) ∧
        C.coords s m (C.lattice 𝔐 (baseClass R'' (pt.baseChange R').cls)) =
          extendSubmodule R'' (extendSubmodule R' N) := by
    intro R'' _ _ _ _ C
    let _ : Algebra R R'' := ((algebraMap R' R'').comp (algebraMap R R')).toAlgebra
    have : IsScalarTower R R' R'' := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower k R R'' := IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply R R' R'', ← IsScalarTower.algebraMap_apply k R R',
        ← IsScalarTower.algebraMap_apply k R' R'']
    rw [Grassmannian.extendSubmodule_extendSubmodule]
    exact h.of_eq (pt' := (pt.baseChange R').baseChange R'')
      (Point.baseChange_baseChange R' R'' pt) C
  exact ⟨fun R'' _ _ _ _ C => (key R'' C).1, fun R'' _ _ _ _ C => (key R'' C).2⟩

/-- **On a chart, points with the same coordinates are equal.** -/
theorem cls_eq {L : ℕ} (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}
    {c c' : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
      (openInclusion (offGraphs x))}
    (h : IsBandCoords 𝔐 s m c N) (h' : IsBandCoords 𝔐 s m c' N) (C : Chart 𝒲 x) :
    c = c' := by
  obtain ⟨hb, hc⟩ := IsBandCoords.of_chart (pt := ⟨x, c⟩) h C
  obtain ⟨hb', hc'⟩ := IsBandCoords.of_chart (pt := ⟨x, c'⟩) h' C
  have hproj := C.isBandDivisor.projective_quotient (2 * m)
  obtain ⟨σ, hσ⟩ := BeilinsonDrinfeldGrassmannian.exists_isTwistSection
    (R := R) (g := C.eqn ^ (2 * m)) (e := fun c : ULift.{u} (Fin M) => C.a (s C.h c.down))
    fun z => by
      obtain ⟨b, t, hz⟩ := C.exists_eq_sum_twist hs hL z
      refine ⟨fun c => b c.down, t, ?_⟩
      rw [hz]
      congr 1
      exact (Equiv.ulift.sum_comp fun c => b c • C.a (s C.h c)).symm
  have hmem : ∀ {Λ : Submodule C.S (Fin 𝔐.n → C.K)}, HopfAlgebra.InBand C.eqn m Λ →
      ∀ v : Fin 𝔐.n → C.S,
        C.eqn ^ (2 * m) • v ∈ Λ.comap (HopfAlgebra.divPow C.K C.eqn 𝔐.n m) := fun hΛ v => by
    rw [Submodule.mem_comap, BeilinsonDrinfeldGrassmannian.divPow_smul]
    exact hΛ.lower v
  have hcomap := (hσ.twistSubmodule_inj (hmem hb) (hmem hb')).1 (hc.trans hc'.symm)
  have hmap : ∀ {Λ : Submodule C.S (Fin 𝔐.n → C.K)}, HopfAlgebra.InBand C.eqn m Λ →
      (Λ.comap (HopfAlgebra.divPow C.K C.eqn 𝔐.n m)).map (HopfAlgebra.divPow C.K C.eqn 𝔐.n m) = Λ :=
    fun hΛ => by rw [Submodule.map_comap_eq, HopfAlgebra.range_divPow, inf_eq_right.2 hΛ.upper]
  refine (C.existsUnique_lattice_eq 𝔐 (C.isFrameLattice_lattice 𝔐 c)
    (C.isAdmissible_lattice 𝔐 c)).unique rfl ?_
  rw [← hmap hb', ← hcomap, hmap hb]

end IsBandCoords

end AlgebraicGeometry.BeilinsonDrinfeld
