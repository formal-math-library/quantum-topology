/-
Lemmas only: the homology of a level as the sum of the homologies of its degrees.
-/
import Canon.Lemmas.Grid.TileSurface.SupportedHomology
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Mathlib.Algebra.DirectSum.Module

/-!
# Levels without degrees

When a differential lowers a degree by one, the cycles on a set of basis vectors modulo the
boundaries from the same set are the sum over the degrees of the graded groups
(`FarFloer.Signs.nonempty_directSum_supportedHomology_addEquiv`).
-/

open Finsupp Grid Grid.Diagram
open scoped DirectSum

namespace FarFloer.Signs

variable {α k : Type*} [CommRing k] {D : (α →₀ k) →ₗ[k] (α →₀ k)} {deg : α → ℤ} {C : Set α}

/-- The boundary of the part of one degree is the part one degree lower of the boundary. -/
theorem supportedPart_boundary
    (hdeg : ∀ x ∈ C, D (single x 1) ∈ supported k k {y | y ∈ C ∧ deg y = deg x - 1})
    {v : α →₀ k} (hv : v ∈ supported k k C) (d : ℤ) :
    D (supportedPart {x | x ∈ C ∧ deg x = d + 1} v) =
      supportedPart {x | x ∈ C ∧ deg x = d} (D v) := by
  classical
  rw [supported_eq_span_single] at hv
  refine Submodule.span_induction (p := fun v _ =>
    D (supportedPart {x | x ∈ C ∧ deg x = d + 1} v) =
      supportedPart {x | x ∈ C ∧ deg x = d} (D v)) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : deg x = d + 1
    · have h' : deg x - 1 = d := by omega
      rw [supportedPart_eq_self (single_mem_supported k (1 : k)
          (show x ∈ {y | y ∈ C ∧ deg y = d + 1} from ⟨hx, h⟩)),
        supportedPart_eq_self (h' ▸ hdeg x hx)]
    · rw [supportedPart_eq_zero (t := {x})
        (Set.disjoint_singleton_right.2 fun hm => h hm.2) (single_mem_supported k (1 : k) rfl),
        map_zero, supportedPart_eq_zero ?_ (hdeg x hx)]
      exact Set.disjoint_left.2 fun y hy hy' => h (by
        have := hy.2
        have := hy'.2
        omega)
  · simp
  · intro a b _ _ ha hb
    simp only [map_add, ha, hb]
  · intro c a _ ha
    simp only [map_smul, ha]

/-- **The sum over the degrees.** -/
theorem nonempty_directSum_supportedHomology_addEquiv [Finite α]
    (hdeg : ∀ x ∈ C, D (single x 1) ∈ supported k k {y | y ∈ C ∧ deg y = deg x - 1}) :
    Nonempty ((⨁ d, supportedHomology D {x | x ∈ C ∧ deg x = d} {x | x ∈ C ∧ deg x = d + 1}) ≃+
      supportedHomology D C C) := by
  classical
  have := Fintype.ofFinite α
  have hsub : ∀ d, supported k k {x | x ∈ C ∧ deg x = d} ≤ supported k k C :=
    fun d => supported_mono fun x hx => hx.1
  let ι : ∀ d, supportedHomology D {x | x ∈ C ∧ deg x = d} {x | x ∈ C ∧ deg x = d + 1} →+
      supportedHomology D C C := fun d =>
    (Submodule.mapQ _ _ (Submodule.inclusion (inf_le_inf_left _ (hsub d))) fun z hz => by
      rw [Submodule.mem_comap, Submodule.mem_map] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.mem_map]
      exact ⟨w, hsub (d + 1) hw, hwz⟩).toAddMonoidHom
  let f : (⨁ d, supportedHomology D {x | x ∈ C ∧ deg x = d} {x | x ∈ C ∧ deg x = d + 1}) →+
      supportedHomology D C C := DirectSum.toAddMonoid ι
  -- the classes of the parts of one cycle
  let S := (Finset.univ : Finset α).image deg
  have hsum : ∀ v ∈ supported k k C, ∑ d ∈ S, supportedPart {x | x ∈ C ∧ deg x = d} v = v := by
    intro v hv
    ext x
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (deg x)]
    · by_cases hx : x ∈ C
      · simp [supportedPart_apply, hx]
      · simp [supportedPart_apply, hx,
          (Finsupp.mem_supported' k v).1 hv x hx]
    · intro d _ hd
      simp [supportedPart_apply, hd.symm]
    · exact fun h => absurd (Finset.mem_image_of_mem deg (Finset.mem_univ x)) h
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero f).2 fun u hu => ?_
    choose z hz using fun d => Submodule.Quotient.mk_surjective _ (u d)
    have hu' : f u = Submodule.Quotient.mk
        (∑ d ∈ DFinsupp.support u, ⟨(z d : α →₀ k), (inf_le_inf_left _ (hsub d)) (z d).2⟩) := by
      conv_lhs => rw [← DirectSum.sum_support_of u]
      rw [← Submodule.mkQ_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [f, DirectSum.toAddMonoid_of]
      rw [← hz d]
      rfl
    rw [hu', supportedHomology_mk_eq_zero, AddSubmonoidClass.coe_finsetSum] at hu
    obtain ⟨w, hw, hwu⟩ := hu
    refine DFinsupp.ext fun d => ?_
    by_cases hd : d ∈ DFinsupp.support u
    · rw [← hz d]
      refine (supportedHomology_mk_eq_zero _).2
        ⟨supportedPart {x | x ∈ C ∧ deg x = d + 1} w, supportedPart_mem _ _, ?_⟩
      rw [supportedPart_boundary hdeg hw, hwu, map_sum, Finset.sum_eq_single d]
      · exact supportedPart_eq_self (z d).2.2
      · intro e _ he
        exact supportedPart_eq_zero (Set.disjoint_left.2 fun x hx hx' => he (hx'.2.symm.trans hx.2))
          (z e).2.2
      · exact fun h => absurd hd h
    · exact DFinsupp.notMem_support_iff.1 hd
  · intro y
    obtain ⟨⟨v, hv₁, hv₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hcyc : ∀ d, D (supportedPart {x | x ∈ C ∧ deg x = d} v) = 0 := fun d => by
      have h := supportedPart_boundary hdeg hv₂ (d - 1)
      rw [sub_add_cancel] at h
      rw [h, LinearMap.mem_ker.1 hv₁, map_zero]
    refine ⟨∑ d ∈ S, DirectSum.of _ d
      (Submodule.Quotient.mk ⟨_, LinearMap.mem_ker.2 (hcyc d), supportedPart_mem _ v⟩), ?_⟩
    simp only [map_sum, f, DirectSum.toAddMonoid_of, ι, LinearMap.toAddMonoidHom_coe,
      Submodule.mapQ_apply]
    simp only [← Submodule.mkQ_apply, ← map_sum]
    congr 1
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum v hv₂

end FarFloer.Signs
