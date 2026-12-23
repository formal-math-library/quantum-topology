/-
Lemmas for the examples of structures on trivial families of Euclidean spaces.
-/
import Canon.Bordism.Higher.LinearAction
import Canon.Geometry.Manifold.StructuredManifold.Site

/-!
# Lemmas for the examples of structures on trivial families

The matrix `-1` acts on `ℝ^n` as `v ↦ -v`; a continuous family of multiples of vectors is a
continuous map to the total space of the trivial bundle over a point; and the whole of `ℝ^m` is
a cartesian space, to which every point gives a constant smooth map, and every cartesian space
contracts to each of its points.

## Main definitions

* `HigherBord.wholeSpace m`: the cartesian space `ℝ^m`.
* `HigherBord.constMap U V v`: the constant smooth map from `U` to `V` with value `v`.
-/

open CategoryTheory Bundle
open scoped Manifold ContDiff

namespace HigherBord

variable {n : ℕ}

/-- The matrix `-1` gives the automorphism `v ↦ -v` of `ℝ^n`. -/
theorem generalLinearEquiv_neg_one (v : EuclideanSpace ℝ (Fin n)) :
    generalLinearEquiv (-1 : Matrix.GeneralLinearGroup (Fin n) ℝ) v = -v := by
  rw [generalLinearEquiv_apply, Units.val_neg, Units.val_one, Matrix.neg_mulVec,
    Matrix.one_mulVec]
  rfl

/-- The inverse of the matrix `-1` gives the automorphism `v ↦ -v` of `ℝ^n`. -/
theorem generalLinearEquiv_neg_one_inv (v : EuclideanSpace ℝ (Fin n)) :
    generalLinearEquiv (-1 : Matrix.GeneralLinearGroup (Fin n) ℝ)⁻¹ v = -v := by
  rw [inv_neg_one, generalLinearEquiv_neg_one]

/-- A continuous family of multiples of vectors is a continuous map to the total space of the
trivial bundle with fibre `ℝ^n` over a point. -/
theorem continuous_mk_trivial_smul {Y : Type} [TopologicalSpace Y] {c : Y → ℝ}
    {w : Y → EuclideanSpace ℝ (Fin n)} (hc : Continuous c) (hw : Continuous w) :
    Continuous fun y : Y =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) PUnit.unit (c y • w y) :
        TotalSpace (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))) := by
  rw [(Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff]
  exact (continuous_const (y := PUnit.unit)).prodMk (hc.smul hw)

/-- Let `Ψ` be a map from `Q × W` to `T` such that `(q, w) ↦ (q, Ψ (q, w))` is a homeomorphism
onto its image, and let `κ` be a continuous map from `P` to `Q`.  Then
`(p, w) ↦ (p, Ψ (κ p, w))` is a homeomorphism onto its image: a family of embeddings of `W`
pulls back to a family of embeddings. -/
theorem isInducing_graph_comp {P Q W T : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace W] [TopologicalSpace T] {Ψ : Q × W → T}
    (hΨ : Topology.IsInducing fun z : Q × W => (z.1, Ψ z)) {κ : P → Q} (hκ : Continuous κ) :
    Topology.IsInducing fun z : P × W => (z.1, Ψ (κ z.1, z.2)) := by
  have hΨc : Continuous Ψ := continuous_snd.comp hΨ.continuous
  have h1 : Topology.IsInducing fun z : P × W => ((z.1, (κ z.1, z.2)) : P × (Q × W)) := by
    refine Topology.IsInducing.of_comp
      (continuous_fst.prodMk ((hκ.comp continuous_fst).prodMk continuous_snd))
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd) :
        Continuous fun y : P × (Q × W) => (y.1, y.2.2)) ?_
    exact Topology.IsInducing.id
  refine Topology.IsInducing.of_comp
    (continuous_fst.prodMk (hΨc.comp ((hκ.comp continuous_fst).prodMk continuous_snd)))
    (continuous_fst.prodMk ((hκ.comp continuous_fst).prodMk continuous_snd) :
      Continuous fun y : P × T => ((y.1, (κ y.1, y.2)) : P × (Q × T))) ?_
  exact (Topology.IsInducing.id.prodMap hΨ).comp h1

/-- The multiples of the tangent vectors by a nowhere vanishing continuous function form a
homeomorphism from `Y × ℝ^n` onto its image in the product of `Y` with the total space of the
trivial bundle with fibre `ℝ^n` over a point: dividing by the function is a continuous
inverse. -/
theorem isInducing_mk_trivial_smul {Y : Type} [TopologicalSpace Y] {c : Y → ℝ}
    (hc : Continuous c) (h0 : ∀ y, c y ≠ 0) :
    Topology.IsInducing fun z : Y × EuclideanSpace ℝ (Fin n) =>
      (z.1, (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) PUnit.unit (c z.1 • z.2) :
        TotalSpace (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))))) := by
  refine Topology.IsInducing.of_comp
    (continuous_fst.prodMk (continuous_mk_trivial_smul (hc.comp continuous_fst) continuous_snd))
    ((continuous_fst.prodMk (((hc.comp continuous_fst).inv₀ fun y => h0 y.1).smul
        (continuous_snd.comp ((Bundle.Trivial.isInducing_toProd PUnit.{1}
          (EuclideanSpace ℝ (Fin n))).continuous.comp continuous_snd)))) :
      Continuous fun y : Y × TotalSpace (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) =>
        ((y.1, (c y.1)⁻¹ • y.2.snd) : Y × EuclideanSpace ℝ (Fin n))) ?_
  have h : ((fun y : Y × TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) =>
      ((y.1, (c y.1)⁻¹ • y.2.snd) : Y × EuclideanSpace ℝ (Fin n))) ∘
      fun z : Y × EuclideanSpace ℝ (Fin n) =>
        (z.1, (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) PUnit.unit (c z.1 • z.2) :
          TotalSpace (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))))) = id := by
    funext z
    exact Prod.ext rfl (inv_smul_smul₀ (h0 z.1) z.2)
  rw [h]
  exact Topology.IsInducing.id

/-- A coordinate of the vector of a point of the total space of the trivial bundle with fibre
`ℝ^n` over a point depends continuously on the point. -/
theorem continuous_snd_apply_trivial (i : Fin n) :
    Continuous fun e : TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) => e.snd i :=
  (EuclideanSpace.proj i).continuous.comp (continuous_snd.comp
    (Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous)

/-- The corestriction of the identity of `ℝ^m` to the whole space, as an open subset, is
smooth. -/
theorem contMDiff_mk_top (m : ℕ) :
    ContMDiff (𝓡 m) (𝓡 m) ∞ (fun x => ⟨x, trivial⟩ :
      EuclideanSpace ℝ (Fin m) → (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))) :=
  fun x => (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 m) (I' := 𝓡 m) ⊤ _ x).1 contMDiffAt_id

/-- The cartesian space `ℝ^m`: the whole of `ℝ^m` as an open subset of itself. -/
noncomputable abbrev wholeSpace (m : ℕ) : CartesianSpace where
  dim := m
  carrier := ⊤
  diffeomorphic := ⟨
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := contMDiff_mk_top m }⟩

/-- The constant smooth map from a cartesian space `U` to a cartesian space `V` with value a
point `v` of `V`. -/
noncomputable def constMap (U V : CartesianSpace) (v : V.carrier) : U ⟶ V :=
  ⟨fun _ => v, contMDiff_const⟩

/-- The constant map takes its value everywhere. -/
theorem constMap_apply (U V : CartesianSpace) (v : V.carrier) (u : U.carrier) :
    constMap U V v u = v :=
  rfl

/-- A cartesian space contracts to each of its points: there is a homotopy from the constant
map at the point to the identity. -/
theorem exists_contraction (S : CartesianSpace) (u₀ : S.carrier) :
    ∃ c : C(unitInterval × S.carrier, S.carrier), (∀ u, c (0, u) = u₀) ∧ ∀ u, c (1, u) = u := by
  obtain ⟨φ⟩ := S.diffeomorphic
  refine ⟨⟨fun q => φ.symm ((1 - (q.1 : ℝ)) • φ u₀ + (q.1 : ℝ) • φ q.2), ?_⟩, fun u => ?_,
    fun u => ?_⟩
  · have h1 := φ.symm.continuous
    have h2 := φ.continuous
    fun_prop
  · simp
  · simp

end HigherBord
