/-
The cohomology of a real vector space relative to its nonzero vectors.
-/
import Canon.Lemmas.FurtherNotions.SphereSuspension
import Mathlib.Analysis.Convex.Contractible

/-!
# The cohomology of `(V, V ∖ 0)`

The nonzero vectors of a normed space `V` deform onto its unit sphere, and `V` is contractible.  So
the cohomology of `(V, V ∖ 0)` is that of the sphere, one degree higher.

## Main results

* `ComplementaryLemmas.nonempty_puncturedPair_addEquiv`: for `V` of dimension `k + 1`, the group of
  `(V, V ∖ 0)` of degree `n + k + 1` is the group of a point of degree `n`.
-/

universe u

open CategoryTheory Opposite TopPair
open FurtherNotions.ReducedSphere
open FoundationalLemmas.EilenbergSteenrodValues (unitSphere)
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

variable (V : Type u) [NormedAddCommGroup V]

/-- A normed space with its nonzero vectors. -/
abbrev puncturedPair : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of V) {v | v ≠ 0}

variable [NormedSpace ℝ V]

/-- The unit sphere in the nonzero vectors. -/
def sphereToPunctured : unitSphere V ⟶ (puncturedPair V).snd :=
  TopCat.ofHom ⟨fun v => ⟨v.1, ne_zero_of_mem_unit_sphere v⟩, continuous_subtype_val.subtype_mk _⟩

/-- The direction of a nonzero vector. -/
def puncturedToSphere : (puncturedPair V).snd ⟶ unitSphere V :=
  TopCat.ofHom ⟨fun v => ⟨‖v.1‖⁻¹ • v.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v.2)])⟩,
    ((continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.2 v.2).smul
      continuous_subtype_val).subtype_mk _⟩

theorem sphereToPunctured_puncturedToSphere :
    sphereToPunctured V ≫ puncturedToSphere V = 𝟙 _ := by
  ext v : 1
  apply Subtype.ext
  show ‖(v.1 : V)‖⁻¹ • (v.1 : V) = v.1
  simp [mem_sphere_zero_iff_norm.1 v.2]

/-- The nonzero vectors deform onto the sphere. -/
theorem nonempty_homotopy_puncturedToSphere :
    Nonempty (TopCat.Homotopy (puncturedToSphere V ≫ sphereToPunctured V) (𝟙 _)) := by
  have h (p : I × (puncturedPair V).snd) :
      0 < (1 - (p.1 : ℝ)) * ‖(p.2.1 : V)‖⁻¹ + p.1 := by
    have hv : 0 < ‖(p.2.1 : V)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 p.2.2)
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using p.2.2
    · nlinarith
  have hn : Continuous fun p : I × (puncturedPair V).snd => ‖(p.2.1 : V)‖⁻¹ :=
    (continuous_subtype_val.comp continuous_snd).norm.inv₀ fun p => norm_ne_zero_iff.2 p.2.2
  have ht : Continuous fun p : I × (puncturedPair V).snd => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ⟨{
    toFun := fun p => ⟨((1 - (p.1 : ℝ)) * ‖(p.2.1 : V)‖⁻¹ + p.1) • p.2.1,
      smul_ne_zero (h p).ne' p.2.2⟩
    continuous_toFun := ((((continuous_const.sub ht).mul hn).add ht).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    map_zero_left := fun v => Subtype.ext (by
      show ((1 - (0 : ℝ)) * ‖(v.1 : V)‖⁻¹ + 0) • v.1 = ‖(v.1 : V)‖⁻¹ • v.1
      simp)
    map_one_left := fun v => Subtype.ext (by
      show ((1 - (1 : ℝ)) * ‖(v.1 : V)‖⁻¹ + 1) • v.1 = v.1
      simp) }⟩

variable {V} {T : CohomologyTheory.{u}} {n : ℤ}

/-- The classes of `(V, V ∖ 0)` are those of the sphere that vanish at a point, one degree lower. -/
theorem nonempty_reduced_addEquiv_puncturedPair (v : unitSphere V) :
    Nonempty (reduced T n v ≃+ (T.A (n + 1)).obj (op (puncturedPair V))) := by
  obtain ⟨F⟩ := nonempty_homotopy_puncturedToSphere V
  obtain ⟨e₁⟩ := nonempty_addEquiv_of_bijective (T := T) (n := n) (f := sphereToPunctured V)
    (pull_bijective_of_homotopy (g := puncturedToSphere V)
      (by rw [sphereToPunctured_puncturedToSphere]; exact TopCat.Homotopy.refl _) F) v
  obtain ⟨y, ⟨G⟩⟩ := id_nullhomotopic V
  obtain ⟨e₂⟩ := nonempty_addEquiv_of_fst (T := T) (n := n) (puncturedPair V) G
    (sphereToPunctured V v)
  exact ⟨e₁.symm.trans e₂⟩

/-- For `V` of dimension `k + 1` the group of `(V, V ∖ 0)` of degree `n + k + 1` is that of a point
of degree `n`. -/
theorem nonempty_puncturedPair_addEquiv {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : CohomologyTheory.{u}) (n : ℤ) {k : ℕ} (hV : Module.finrank ℝ V = k + 1) :
    Nonempty ((T.A (n + k + 1)).obj (op (puncturedPair V)) ≃+
      (incl.op ⋙ T.A n).obj (op (TopCat.of PUnit))) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  let L : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin (k + 1))) :=
    ((stdOrthonormalBasis ℝ V).reindex ((finCongr hV).trans Equiv.ulift.symm)).repr
  let i : unitSphere V ≅ euclideanSphere.{u} k :=
    TopCat.isoOfHomeo (L.toHomeomorph.subtype fun x => by simp)
  let w : euclideanSphere.{u} k := ⟨EuclideanSpace.single ⟨0⟩ 1, by simp⟩
  obtain ⟨e₁⟩ := nonempty_reduced_addEquiv_puncturedPair (T := T) (n := n + k) (i.inv w)
  obtain ⟨e₂⟩ := nonempty_addEquiv_of_iso (T := T) (n := n + k) i (i.inv w) w
  obtain ⟨e₃⟩ := nonempty_euclideanSphere_addEquiv (T := T) (n := n) k w
  exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

end ComplementaryLemmas
