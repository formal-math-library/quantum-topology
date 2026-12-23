import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Locality
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.BandLocal
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartClosed
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ChartExists
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Compare
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Every point is bounded

Whether a point lies in a band with given twist coordinates is decided by one chart on each member
of an open cover of the base, as bands and submodules with projective quotient are local and charts
compare.  As every lattice lies in some band, every point is in some band, with twist coordinates
that have projective quotient.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.IsBandCoords.of_away`: the local criterion.
* `AlgebraicGeometry.BeilinsonDrinfeld.exists_inBand_away`: every point is in a band locally.
* `AlgebraicGeometry.BeilinsonDrinfeld.exists_isBandCoords`: the twist coordinates glue.
* `AlgebraicGeometry.BeilinsonDrinfeld.IsBandCoords.exists_of_le`: the bands increase.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped TensorProduct
open Grassmannian (extendSubmodule)
open HopfAlgebra (InBand)

namespace AlgebraicGeometry.BeilinsonDrinfeld

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Finite I] {R : Type u} [CommRing R] [Algebra k R] {𝒲 : ChartFamily X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {𝔐 : HopfAlgebra.MatrixModel k H} {M L m : ℕ} {s : ∀ h, Fin M → 𝒲.A h}

/-- Charts at equal points see the same band and coordinates. -/
theorem Chart.inBand_coords_of_eq (hs : 𝒲.IsTwist L s)
    {p p' : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R)).asOver (Spec (.of k)))}
    (he : p = p') (C : Chart 𝒲 p.x) (C' : Chart 𝒲 p'.x)
    (h : InBand C.eqn m (C.lattice 𝔐 p.cls)) :
    InBand C'.eqn m (C'.lattice 𝔐 p'.cls) ∧
      C'.coords s m (C'.lattice 𝔐 p'.cls) = C.coords s m (C.lattice 𝔐 p.cls) := by
  subst he
  exact ⟨(C.inBand_lattice_iff C').2 h, Chart.coords_lattice_eq C' hs h⟩

/-- A chart with a band gives one after every change of the base, with the image coordinates. -/
theorem Chart.exists_baseChange (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    {p : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R)).asOver (Spec (.of k)))}
    (C : Chart 𝒲 p.x) (h : InBand C.eqn m (C.lattice 𝔐 p.cls)) (R' : Type u) [CommRing R']
    [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] :
    ∃ C' : Chart 𝒲 (p.baseChange R').x, InBand C'.eqn m (C'.lattice 𝔐 (p.baseChange R').cls) ∧
      C'.coords s m (C'.lattice 𝔐 (p.baseChange R').cls) =
        extendSubmodule R' (C.coords s m (C.lattice 𝔐 p.cls)) := by
  let : Algebra C.S (R' ⊗[R] C.S) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower k C.S (R' ⊗[R] C.S) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k R (R' ⊗[R] C.S), IsScalarTower.algebraMap_apply k R C.S,
      ← IsScalarTower.algebraMap_apply R C.S (R' ⊗[R] C.S)]
  exact ⟨C.ofIsPushout R' (R' ⊗[R] C.S),
    C.inBand_lattice_ofIsPushout 𝔐 R' (R' ⊗[R] C.S) p.cls h,
    C.coords_lattice_ofIsPushout hs 𝔐 R' (R' ⊗[R] C.S) hL p.cls h⟩

variable {ι : Type*} [Finite ι] {g : ι → R}

omit [Finite ι] in
/-- **The band in a chart is local on the base.** -/
theorem Chart.inBand_of_away (hg : Ideal.span (Set.range g) = ⊤)
    {x : (Spec (.of R)).asOver (Spec (.of k)) ⟶ power X I}
    {cls : TrivialisedTorsor.Class ((Spec (.of H)).asOver (Spec (.of k)))
      (openInclusion (offGraphs x))} (C : Chart 𝒲 x)
    (D : ∀ j, Chart 𝒲 (basePoint (Localization.Away (g j)) x)) [∀ j, Algebra C.S (D j).S]
    [∀ j, IsScalarTower k C.S (D j).S]
    [∀ j, IsLocalization.Away (algebraMap R C.S (g j)) (D j).S]
    (hφ : ∀ j, algHomEquivSpec (IsScalarTower.toAlgHom k C.S (D j).S) ≫
        chartMap R (𝒲.w C.h) C.a =
      chartMap (Localization.Away (g j)) (𝒲.w (D j).h) (D j).a ≫
        X ◁ algHomEquivSpec (IsScalarTower.toAlgHom k R (Localization.Away (g j))))
    (heqn : ∀ j, (D j).eqn = algebraMap C.S (D j).S C.eqn)
    (h : ∀ j, InBand (D j).eqn m ((D j).lattice 𝔐 (baseClass (Localization.Away (g j)) cls))) :
    InBand C.eqn m (C.lattice 𝔐 cls) := by
  choose Φ hΦ using fun j => C.exists_outsideMap (C' := D j) rfl (hφ j)
  refine HopfAlgebra.inBand_of_forall_inBand_mapLattice (fun j => algebraMap R C.S (g j)) ?_
    (S' := fun j => (D j).S) (K' := fun j => (D j).K) Φ hΦ C.eqn fun j => ?_
  · simpa [Ideal.map_span, ← Set.range_comp, Ideal.map_top, Function.comp_def] using
      congrArg (Ideal.map (algebraMap R C.S)) hg
  · rw [← C.lattice_pullbackOpen 𝔐 rfl (hφ j) (hΦ j) cls, ← heqn j]
    exact h j

omit [Finite ι] in
/-- **The band and the coordinates in a chart are local on the base.** -/
theorem Chart.inBand_coords_of_away (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    (hg : Ideal.span (Set.range g) = ⊤)
    {p : Point X ((Spec (.of H)).asOver (Spec (.of k))) I ((Spec (.of R)).asOver (Spec (.of k)))}
    (C : Chart 𝒲 p.x) {N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)}
    (h : ∀ j (C' : Chart 𝒲 (p.baseChange (Localization.Away (g j))).x),
      InBand C'.eqn m (C'.lattice 𝔐 (p.baseChange (Localization.Away (g j))).cls) ∧
        C'.coords s m (C'.lattice 𝔐 (p.baseChange (Localization.Away (g j))).cls) =
          extendSubmodule (Localization.Away (g j)) N) :
    InBand C.eqn m (C.lattice 𝔐 p.cls) ∧ C.coords s m (C.lattice 𝔐 p.cls) = N := by
  classical
  let S' : ι → Type u := fun j => Localization.Away (algebraMap R C.S (g j))
  let _ : ∀ j, Algebra (Localization.Away (g j)) (S' j) := fun j =>
    (IsLocalization.Away.map (Localization.Away (g j)) (S' j) (algebraMap R C.S) (g j)).toAlgebra
  have : ∀ j, IsScalarTower R (Localization.Away (g j)) (S' j) := fun j =>
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq]
      exact IsScalarTower.algebraMap_apply R C.S (S' j) r
  have : ∀ j, IsScalarTower k (Localization.Away (g j)) (S' j) := fun j =>
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply k R (Localization.Away (g j)),
        ← IsScalarTower.algebraMap_apply R (Localization.Away (g j)) (S' j),
        ← IsScalarTower.algebraMap_apply k R (S' j)]
  have : ∀ j, Algebra.IsPushout R (Localization.Away (g j)) C.S (S' j) := fun j => by
    have : IsLocalization (Algebra.algebraMapSubmonoid C.S (Submonoid.powers (g j))) (S' j) := by
      rw [Algebra.algebraMapSubmonoid_powers]
      infer_instance
    exact (Algebra.isPushout_of_isLocalization (Submonoid.powers (g j)) (Localization.Away (g j))
      C.S (S' j)).symm
  let D := fun j => C.ofIsPushout (Localization.Away (g j)) (S' j)
  let : ∀ j, Algebra C.S (D j).S := fun j => (inferInstance : Algebra C.S (S' j))
  have : ∀ j, IsScalarTower k C.S (D j).S := fun j =>
    (inferInstance : IsScalarTower k C.S (S' j))
  have : ∀ j, IsLocalization.Away (algebraMap R C.S (g j)) (D j).S := fun j =>
    (inferInstance : IsLocalization.Away (algebraMap R C.S (g j)) (S' j))
  have hband : InBand C.eqn m (C.lattice 𝔐 p.cls) :=
    C.inBand_of_away hg D (fun j => C.algHomEquivSpec_comp_chartMap _ (S' j))
      (fun j => C.eqn_ofIsPushout _ (S' j)) fun j => (h j (D j)).1
  refine ⟨hband, Grassmannian.eq_of_forall_extend_eq hg fun j => ?_⟩
  exact (C.coords_lattice_ofIsPushout hs 𝔐 (Localization.Away (g j)) (S' j) hL p.cls
    hband).symm.trans (h j (D j)).2

variable {pt : Point X ((Spec (.of H)).asOver (Spec (.of k))) I
  ((Spec (.of R)).asOver (Spec (.of k)))}

omit [Finite ι] in
/-- **One chart on each member of a cover decides the band and the coordinates.** -/
theorem IsBandCoords.of_away (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    (hg : Ideal.span (Set.range g) = ⊤)
    (C : ∀ j, Chart 𝒲 (pt.baseChange (Localization.Away (g j))).x)
    (hb : ∀ j, InBand (C j).eqn m ((C j).lattice 𝔐 (pt.baseChange (Localization.Away (g j))).cls))
    {N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)}
    (hc : ∀ j, (C j).coords s m ((C j).lattice 𝔐 (pt.baseChange (Localization.Away (g j))).cls) =
      extendSubmodule (Localization.Away (g j)) N) :
    IsBandCoords 𝔐 s m pt.cls N := by
  suffices key : ∀ (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
      (D : Chart 𝒲 (pt.baseChange R').x), InBand D.eqn m (D.lattice 𝔐 (pt.baseChange R').cls) ∧
        D.coords s m (D.lattice 𝔐 (pt.baseChange R').cls) = extendSubmodule R' N from
    ⟨fun R' _ _ _ _ D => (key R' D).1, fun R' _ _ _ _ D => (key R' D).2⟩
  intro R' _ _ _ _ D
  have hg' : Ideal.span (Set.range fun j => algebraMap R R' (g j)) = ⊤ := by
    simpa [Ideal.map_span, ← Set.range_comp, Ideal.map_top, Function.comp_def] using
      congrArg (Ideal.map (algebraMap R R')) hg
  refine D.inBand_coords_of_away hs hL hg' fun j E => ?_
  let B := Localization.Away (algebraMap R R' (g j))
  let : Algebra (Localization.Away (g j)) B :=
    (IsLocalization.Away.map (Localization.Away (g j)) B (algebraMap R R') (g j)).toAlgebra
  have : IsScalarTower R (Localization.Away (g j)) B := IsScalarTower.of_algebraMap_eq fun r => by
    rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq]
    exact IsScalarTower.algebraMap_apply R R' B r
  have : IsScalarTower k (Localization.Away (g j)) B := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k R (Localization.Away (g j)),
      ← IsScalarTower.algebraMap_apply R (Localization.Away (g j)) B,
      ← IsScalarTower.algebraMap_apply k R B]
  obtain ⟨E', hE', hEc⟩ := (C j).exists_baseChange hs hL (hb j) B
  have he :
      (pt.baseChange (Localization.Away (g j))).baseChange B = (pt.baseChange R').baseChange B :=
    (Point.baseChange_baseChange _ _ pt).trans (Point.baseChange_baseChange _ _ pt).symm
  obtain ⟨h₁, h₂⟩ := Chart.inBand_coords_of_eq hs he E' E hE'
  refine ⟨h₁, h₂.trans (hEc.trans ?_)⟩
  rw [hc j, Grassmannian.extendSubmodule_extendSubmodule,
    Grassmannian.extendSubmodule_extendSubmodule]

/-- **Coordinates in a band on the members of a cover glue.** -/
theorem exists_isBandCoords (hs : 𝒲.IsTwist L s) (hL : 2 * m * Nat.card I ≤ L)
    (hg : Ideal.span (Set.range g) = ⊤)
    (C : ∀ j, Chart 𝒲 (pt.baseChange (Localization.Away (g j))).x)
    (hb : ∀ j, InBand (C j).eqn m ((C j).lattice 𝔐 (pt.baseChange (Localization.Away (g j))).cls)) :
    ∃ N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R),
      Module.Projective R ((ULift.{u} (Fin M) × Fin 𝔐.n → R) ⧸ N) ∧
        IsBandCoords 𝔐 s m pt.cls N := by
  obtain ⟨N, ⟨hproj, hN⟩, -⟩ := Grassmannian.existsUnique_projective_of_locally hg
    (fun j => (C j).coords s m ((C j).lattice 𝔐 (pt.baseChange (Localization.Away (g j))).cls))
    (fun j => ((C j).finite_projective_quotient_coords hs hL (hb j)
      ((C j).isFrameLattice_lattice 𝔐 _)).2)
    fun i j B _ _ _ _ _ _ => by
      let : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
      have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
      have : ∀ l, ∀ [Algebra (Localization.Away (g l)) B]
          [IsScalarTower R (Localization.Away (g l)) B],
          IsScalarTower k (Localization.Away (g l)) B := fun l _ _ =>
        IsScalarTower.of_algebraMap_eq fun a => by
          rw [IsScalarTower.algebraMap_apply k R (Localization.Away (g l)),
            ← IsScalarTower.algebraMap_apply R (Localization.Away (g l)) B,
            ← IsScalarTower.algebraMap_apply k R B]
      have := this i
      have := ‹∀ l, _› j
      obtain ⟨E, hE, hEc⟩ := (C i).exists_baseChange hs hL (hb i) B
      obtain ⟨E', hE', hEc'⟩ := (C j).exists_baseChange hs hL (hb j) B
      rw [← hEc, ← hEc']
      exact (Chart.inBand_coords_of_eq hs ((Point.baseChange_baseChange _ _ pt).trans
        (Point.baseChange_baseChange _ _ pt).symm) E E' hE).2.symm
  exact ⟨N, hproj, IsBandCoords.of_away hs hL hg C hb fun j => (hN j).symm⟩

omit [Finite ι] in
/-- **Every point is in a band on a cover of the base.** -/
theorem exists_inBand_away
    (h𝒲 : ∀ z : (power X I).left, ∃ (R₀ : CommAlgCat.{u} k)
      (x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I),
      IsOpenImmersion x₀.left ∧ z ∈ Set.range x₀.left ∧ Nonempty (Chart 𝒲 x₀)) :
    ∃ (m n : ℕ) (g : Fin n → R), Ideal.span (Set.range g) = ⊤ ∧
      ∀ j, ∃ C : Chart 𝒲 (pt.baseChange (Localization.Away (g j))).x,
        InBand C.eqn m (C.lattice 𝔐 (pt.baseChange (Localization.Away (g j))).cls) := by
  obtain ⟨n, g, hg, hC⟩ := exists_chart_away h𝒲 pt.x
  let C := fun j => (hC j).some
  choose b hb using fun j => HopfAlgebra.IsFrameLattice.exists_inBand (C j).eqn
    ((C j).isFrameLattice_lattice 𝔐 (pt.baseChange (Localization.Away (g j))).cls)
  exact ⟨Finset.univ.sup b, n, g, hg, fun j =>
    ⟨C j, (hb j).mono_width (Finset.le_sup (Finset.mem_univ j))⟩⟩

omit [Finite ι] in
/-- **A point in a band has coordinates in every larger band.** -/
theorem IsBandCoords.exists_of_le
    (h𝒲 : ∀ z : (power X I).left, ∃ (R₀ : CommAlgCat.{u} k)
      (x₀ : (Spec (.of R₀)).asOver (Spec (.of k)) ⟶ power X I),
      IsOpenImmersion x₀.left ∧ z ∈ Set.range x₀.left ∧ Nonempty (Chart 𝒲 x₀))
    {m' M' L' : ℕ} {s' : ∀ h, Fin M' → 𝒲.A h} (hs' : 𝒲.IsTwist L' s')
    (hL' : 2 * m' * Nat.card I ≤ L') (hle : m ≤ m')
    {N : Submodule R (ULift.{u} (Fin M) × Fin 𝔐.n → R)} (h : IsBandCoords 𝔐 s m pt.cls N) :
    ∃ N' : Submodule R (ULift.{u} (Fin M') × Fin 𝔐.n → R),
      Module.Projective R ((ULift.{u} (Fin M') × Fin 𝔐.n → R) ⧸ N') ∧
        IsBandCoords 𝔐 s' m' pt.cls N' := by
  obtain ⟨n, g, hg, hC⟩ := exists_chart_away h𝒲 pt.x
  exact exists_isBandCoords hs' hL' hg (fun j => (hC j).some)
    fun j => (h.inBand _ (hC j).some).mono_width hle

end AlgebraicGeometry.BeilinsonDrinfeld
