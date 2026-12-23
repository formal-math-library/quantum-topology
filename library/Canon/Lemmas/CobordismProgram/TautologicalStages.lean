/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.Topology.GrassmannianStages
import Mathlib.Topology.CompactOpen

/-!
# The tautological bundle as a union

The tautological bundle over `BO(d)` is the union of the tautological bundles over the Grassmannians
of the spaces `ℝ^q`: the pairs of a plane of `ℝ^q` and a vector of it, in the product of the
Grassmannian with `ℝ^q`.

## Main results

* `CobordismProgram.TangentialFibre.isEmbedding_stage`: the bundle over the planes of `ℝ^q`.
* `CobordismProgram.TangentialFibre.isOpen_iff_stages`: its topology is the weak one for these
  bundles.
-/

open Bundle Topology TopCat Set CobordismProgram.Theta

namespace CobordismProgram.TangentialFibre

variable {d : ℕ}

/-- Over the planes of `ℝ^q` the tautological bundle is the space of the pairs of a plane and a
vector of it, as a subspace of the product with `ℝ^q`. -/
theorem isEmbedding_stage (q : ℕ) :
    IsEmbedding fun p : {p : TotalSpace (EuclideanSpace ℝ (Fin d))
        (TangentialFibre (.id (infiniteGrassmannian d))) // p.proj ∈ grassmannianStage d q} =>
      ((⟨p.1.proj, p.2⟩ : grassmannianStage d q), fun m : Fin q => vec p.1.snd m) := by
  let j (x : grassmannianStage d q × (Fin q → ℝ)) : infiniteGrassmannian d × (ℕ → ℝ) :=
    (x.1, fun m => if h : m < q then x.2 ⟨m, h⟩ else 0)
  have hj (p : {p : TotalSpace (EuclideanSpace ℝ (Fin d))
        (TangentialFibre (.id (infiniteGrassmannian d))) // p.proj ∈ grassmannianStage d q}) :
      j (⟨p.1.proj, p.2⟩, fun m => vec p.1.snd m) = incl p.1 := by
    refine Prod.ext rfl (funext fun m => ?_)
    by_cases h : m < q
    · exact dif_pos h
    · exact (dif_neg h).trans
        (mem_range_finiteCoordinates_iff.1 (p.2 (vec_mem p.1.snd)) m (not_lt.1 h)).symm
  have hinj : Function.Injective (incl (θ := .id (infiniteGrassmannian d))) := by
    rintro ⟨x, v⟩ ⟨x', v'⟩ h
    obtain rfl : x = x' := congrArg Prod.fst h
    exact congrArg _ (vec_injective (DFunLike.coe_injective (congrArg Prod.snd h)))
  refine ⟨.of_comp (g := j) ?_ ?_ ?_, fun p p' hp => Subtype.ext (hinj ?_)⟩
  · exact ((FiberBundle.continuous_proj _ _).comp continuous_subtype_val |>.subtype_mk _).prodMk
      (continuous_pi fun m => (continuous_apply (m : ℕ)).comp
        ((continuous_vec _).comp continuous_subtype_val))
  · refine (continuous_subtype_val.comp continuous_fst).prodMk (continuous_pi fun m => ?_)
    split_ifs
    exacts [(continuous_apply _).comp continuous_snd, continuous_const]
  · rw [show j ∘ _ = incl ∘ Subtype.val from funext hj]
    exact (IsInducing.induced incl).comp .subtypeVal
  · rw [← hj, ← hj]
    exact congrArg j hp

/-- The map from the orthonormal frames of all spaces `ℝ^q` to their planes is a quotient map. -/
theorem isQuotientMap_plane : IsQuotientMap
    fun v : Σ q, {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} => plane d v.1 v.2 :=
  ⟨isCoinducing_iff.2 fun U => isOpen_sigma_iff.trans (isOpen_iff U).symm,
    fun W => (exists_plane_eq W).elim fun q ⟨v, hv⟩ => ⟨⟨q, v⟩, hv⟩⟩

/-- **The tautological bundle as a union.**  A set of the total space is open if and only if its
part over the planes of `ℝ^q` is open there for every `q`. -/
theorem isOpen_iff_stages {U : Set (TotalSpace (EuclideanSpace ℝ (Fin d))
      (TangentialFibre (.id (infiniteGrassmannian d))))} :
    IsOpen U ↔ ∀ q, IsOpen ((↑) ⁻¹' U : Set {p : TotalSpace (EuclideanSpace ℝ (Fin d))
      (TangentialFibre (.id (infiniteGrassmannian d))) // p.proj ∈ grassmannianStage d q}) := by
  refine ⟨fun h q => h.preimage continuous_subtype_val,
    fun h => isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
  obtain ⟨r, b, hb⟩ := exists_mem_chartSet p.proj
  let e := triv (.id (infiniteGrassmannian d)) b
  have hV : IsOpen {x | x.1 ∈ chartSet b ∧ e.invFun x ∈ U} := by
    refine isOpen_iff_continuous_mem.2 (isQuotientMap_plane.continuous_lift_prod_left ?_)
    refine isOpen_iff_continuous_mem.1 ((Homeomorph.sigmaProdDistrib ..).symm.isOpen_preimage.1
      (isOpen_sigma_iff.2 fun q => ?_))
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (h q)
    have hc : ContinuousOn (fun x : {v : Fin d → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} ×
        EuclideanSpace ℝ (Fin d) => e.invFun (plane d q x.1, x.2))
        ((plane d q ⁻¹' chartSet b) ×ˢ univ) :=
      (continuousOn_ofCoords (.id _) b).comp
        ((continuous_plane q).prodMap continuous_id).continuousOn fun x hx => ⟨hx.1, trivial⟩
    convert hc.isOpen_inter_preimage
      (((isOpen_chartSet b).preimage (continuous_plane q)).prod isOpen_univ) hO using 1
    ext x
    have hx := Set.ext_iff.1 hOU
      ⟨e.invFun (plane d q x.1, x.2), range_plane d q ▸ mem_range_self x.1⟩
    exact ⟨fun h => ⟨⟨h.1, trivial⟩, hx.2 h.2⟩, fun h => ⟨h.1.1, hx.1 h.2⟩⟩
  refine Filter.mem_of_superset
    ((e.continuousOn_toFun.isOpen_inter_preimage e.open_source hV).mem_nhds ⟨hb, hb, ?_⟩) ?_
  · exact (e.left_inv' hb).symm ▸ hp
  · rintro x ⟨hx, -, hx'⟩
    exact e.left_inv' hx ▸ hx'

end CobordismProgram.TangentialFibre
