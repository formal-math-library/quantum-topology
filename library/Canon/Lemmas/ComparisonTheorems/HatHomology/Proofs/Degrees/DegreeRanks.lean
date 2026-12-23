/-
Lemmas only: the ranks of the homology of a graded complex, in every degree and modulo two.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.CyclesModBoundaries
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.HomogeneousMap
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.SupportedExtension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Ranks of graded complexes

A free module on finitely many generators with degrees has a differential that lowers the degrees by
one.  Its homology is the product of the parts in the single degrees.  If the homology over the
integers is free, its ranks are those of the homology modulo two.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_supportedHomology_univ_equiv_pi`: the homology in all degrees.
* `ComparisonTheorems.HatHomology.finrank_supportedHomology_eq`: ranks over an algebra.
-/

open Finsupp Module FurtherNotions.SignedKnotFloer
open FurtherNotions.KnotFloer (nonempty_cyclesModBoundaries_equiv)

noncomputable section

namespace ComparisonTheorems.HatHomology

section Pi

variable {α k : Type*} [CommRing k] {D : (α →₀ k) →ₗ[k] (α →₀ k)} {M : α → ℤ}

/-- **The homology in all degrees** is the product of those in the single degrees. -/
theorem nonempty_supportedHomology_univ_equiv_pi [Finite α]
    (hD : ∀ x, D (single x 1) ∈ supported k k {y | M y = M x - 1}) :
    Nonempty (supportedHomology D Set.univ Set.univ ≃ₗ[k]
      ∀ m : Set.range M, supportedHomology D {x | M x = m} {x | M x = (m : ℤ) + 1}) := by
  classical
  have := Fintype.ofFinite α
  have : Fintype (Set.range M) := Fintype.ofFinite _
  have hpart : ∀ (m : ℤ) v, supportedPart {x | M x = m} (D v) =
      D (supportedPart {x | M x = m + 1} v) := fun m v => by
    have := supportedPart_of_homogeneous (f := D) (N := M) (N' := M) (c := -1)
      (by simpa [sub_eq_add_neg] using hD) (m + 1) v
    rwa [add_neg_cancel_right] at this
  have hker : ∀ (m : ℤ) v, D v = 0 → D (supportedPart {x | M x = m} v) = 0 := fun m v hv => by
    have := hpart (m - 1) v
    rwa [hv, map_zero, sub_add_cancel, eq_comm] at this
  have hsum : ∀ v : α →₀ k, ∑ m : Set.range M, supportedPart {x | M x = m} v = v := fun v => by
    ext x
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (⟨M x, x, rfl⟩ : Set.range M)]
    · simp [supportedPart_apply]
    · intro m _ hm
      rw [supportedPart_apply, filter_apply_neg]
      exact fun h => hm (Subtype.ext h.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  let φ : ∀ m : Set.range M, supportedHomology D Set.univ Set.univ →ₗ[k]
      supportedHomology D {x | M x = m} {x | M x = (m : ℤ) + 1} := fun m =>
    Submodule.mapQ _ _ ((supportedPart {x | M x = m}).restrict fun v hv =>
      ⟨hker m v hv.1, supportedPart_mem _ v⟩) fun v hv => by
        obtain ⟨w, -, hw⟩ := hv
        exact ⟨supportedPart {x | M x = (m : ℤ) + 1} w, supportedPart_mem _ w, by
          rw [← hpart, hw]
          rfl⟩
  refine ⟨LinearEquiv.ofBijective (LinearMap.pi φ) ⟨?_, fun h => ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    choose w hw hwv using fun m => (supportedHomology_mk_eq_zero _).1 (congrFun hv m)
    refine (supportedHomology_mk_eq_zero v).2 ⟨∑ m, w m, by simp [supported_univ], ?_⟩
    rw [map_sum, ← hsum v]
    exact Finset.sum_congr rfl fun m _ => hwv m
  · choose v hv using fun m => Submodule.Quotient.mk_surjective _ (h m)
    refine ⟨Submodule.Quotient.mk ⟨∑ m, (v m : α →₀ k), ?_, by simp [supported_univ]⟩,
      funext fun m => ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
      exact Finset.sum_eq_zero fun m _ => (v m).2.1
    · rw [← hv m]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change supportedPart {x | M x = m} (∑ m, (v m : α →₀ k)) = v m
      rw [map_sum, Finset.sum_eq_single m]
      · exact supportedPart_eq_self (v m).2.2
      · intro m' _ hm
        exact supportedPart_eq_zero (Set.disjoint_left.2 fun x hx hx' =>
          hm (Subtype.ext (hx'.symm.trans hx))) (v m').2.2
      · exact fun h => absurd (Finset.mem_univ _) h

/-- In a degree without generators there is no homology. -/
theorem subsingleton_supportedHomology_of_notMem {m : ℤ} (hm : m ∉ Set.range M) (t : Set α) :
    Subsingleton (supportedHomology D {x | M x = m} t) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hv : (v : α →₀ k) = 0 := support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun x hx =>
    hm ⟨x, v.2.2 hx⟩)
  rw [show v = 0 from Subtype.ext hv, Submodule.Quotient.mk_zero]

/-- **The degrees of free homology**: if the homology over a principal ideal domain is free, so are
its parts in the single degrees, and their ranks add up to its rank. -/
theorem free_and_finsum_finrank [Finite α] [IsDomain k] [IsPrincipalIdealRing k]
    (hD : ∀ x, D (single x 1) ∈ supported k k {y | M y = M x - 1})
    [Module.Free k (supportedHomology D Set.univ Set.univ)] :
    (∀ m, Module.Free k (supportedHomology D {x | M x = m} {x | M x = m + 1})) ∧
      ∑ᶠ m, finrank k (supportedHomology D {x | M x = m} {x | M x = m + 1}) =
        finrank k (supportedHomology D Set.univ Set.univ) := by
  classical
  obtain ⟨e⟩ := nonempty_supportedHomology_univ_equiv_pi hD
  have hfree : ∀ m, Module.Free k (supportedHomology D {x | M x = m} {x | M x = m + 1}) := by
    intro m
    by_cases hm : m ∈ Set.range M
    · have := Function.Injective.moduleIsTorsionFree (R := k)
        (fun v => e.symm (Pi.single ⟨m, hm⟩ v)) (e.symm.injective.comp (Pi.single_injective _))
        fun r v => by rw [← map_smul, ← Pi.single_smul]
      infer_instance
    · have := subsingleton_supportedHomology_of_notMem (D := D) hm {x | M x = m + 1}
      infer_instance
  refine ⟨hfree, ?_⟩
  have : Fintype (Set.range M) := Fintype.ofFinite _
  rw [e.finrank_eq, finrank_pi_fintype,
    finsum_eq_sum_of_support_subset (s := (Set.range M).toFinset) _ fun m hm => by
      by_contra h
      have := subsingleton_supportedHomology_of_notMem (D := D) (by simpa using h) {x | M x = m + 1}
      exact hm finrank_zero_of_subsingleton]
  exact Finset.sum_subtype _ (fun m => Set.mem_toFinset) _

end Pi

section ModTwo

variable {ι α R : Type*} [AddCommGroup ι] [Finite α] [CommRing R] [Nontrivial R] {e : ι}
  {T : ι → Set α} {d : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)} {δ : (α →₀ R) →ₗ[R] (α →₀ R)}

/-- **Ranks over an algebra.**  When the homology of a complex over the integers is free, its ranks
are those of the homology with coefficients in any ring. -/
theorem finrank_supportedHomology_eq (hd : IsComplex d (fun m => supported ℤ ℤ (T m)) e)
    (hδ : ∀ x y, δ (single x 1) y = (d (single x 1) y : R))
    (hfree : ∀ m, Module.Free ℤ (supportedHomology d (T m) (T (m + e)))) (m : ι) :
    finrank R (supportedHomology δ (T m) (T (m + e))) =
      finrank ℤ (supportedHomology d (T m) (T (m + e))) := by
  let r : ι → ℕ := fun m => finrank ℤ (supportedHomology d (T m) (T (m + e)))
  let β := Σ m : ι, Fin (r m)
  let T' : ι → Set β := fun m => {p | p.1 = m}
  have hb : ∀ m, Function.Bijective fun i : Fin (r m) => (⟨⟨m, i⟩, rfl⟩ : T' m) := fun m =>
    ⟨fun i j h => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2, fun ⟨⟨m', i⟩, h⟩ => by
      change m' = m at h
      subst h
      exact ⟨i, rfl⟩⟩
  have (m : ι) : Finite (T' m) := Finite.of_surjective _ (hb m).2
  have (m : ι) : Fintype (T' m) := Fintype.ofFinite _
  have hcard : ∀ m, Fintype.card (T' m) = r m := fun m => by
    rw [← Fintype.card_of_bijective (hb m), Fintype.card_fin]
  obtain ⟨f⟩ := nonempty_supportedHomology_linearEquiv (R := R) (d' := 0) (δ' := 0)
    (fun m => Set.toFinite (T m)) (fun m => Set.toFinite (T' m)) hd
    ⟨fun _ _ _ _ _ => zero_mem _, fun _ _ _ => rfl⟩ hδ (fun _ _ => by simp) (fun m => by
      obtain ⟨f⟩ := nonempty_cyclesModBoundaries_equiv (R := ℤ) (d := 0) (S := T' m)
        (B := T' (m + e)) (fun _ _ => rfl) fun _ _ => rfl
      have := hfree m
      exact ⟨(LinearEquiv.ofFinrankEq _ _ (by rw [finrank_finsupp_self, hcard])).trans f.symm⟩) m
  obtain ⟨f'⟩ := nonempty_cyclesModBoundaries_equiv (R := R) (d := 0) (S := T' m)
    (B := T' (m + e)) (fun _ _ => rfl) fun _ _ => rfl
  rw [(f.trans f').finrank_eq, finrank_finsupp_self, hcard]

end ModTwo

end ComparisonTheorems.HatHomology

end
