/-
The coproduct of the completed quantum group is the extension by continuity.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.EndomorphismTrace
import Canon.Lemmas.QuantumGroup.QuantumWeyl.TensorSimpleSpan
import Canon.QuantumGroup.QuantumWeylGroup

/-!
# The coproduct of the completed quantum group

Snyder and Tingley complete the quantum group, and its tensor square, in the topologies given by the
matrix elements of the finite-dimensional modules. The coproduct extends by continuity. This file
proves that `QuantumGroup.Uq.IsCoproduct` is that extension.

## Main results

* `Checks.CompletionCoproduct.exists_smul_eq`: the quantum group is dense in its completion.
* `Checks.CompletionCoproduct.isCoproduct_iff`: `Y` is the coproduct of `W` exactly when, for all
  `x` and `y`, every `u` of the quantum group that is close enough to `W` acts on `V_x ⊗ V_y` as
  `Y x y`.
-/

open QuantumGroup Uq
open scoped TensorProduct

namespace Checks.CompletionCoproduct

variable {I : Type*} [Fintype I] {C : CartanDatum I} {K : Type*} [Field K] {q : Kˣ}

variable (C) in
/-- The dominant weights. -/
abbrev Weight := {x : I → ℤ // C.IsDominant x}

variable (C q) in
/-- The quantum group. -/
abbrev U := Uq K q (RootDatum.rootLattice C)

variable (q) in
/-- The simple module of highest weight `z`. -/
abbrev V (z : Weight C) := SimpleModule q (RootDatum.rootLattice C) (C.weight z.1)

/-- On finitely many of the modules `V_z` an element of the completion is the action of an element
of the quantum group. -/
theorem exists_smul_eq (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (S : Finset (Weight C)) (W : Completion K q C) :
    ∃ u : U C q, ∀ z ∈ S, Algebra.lsmul K K _ u = W z := by
  classical
  let M := ∀ z : S, V q z.1
  have hs (z : S) : IsSimpleModule (U C q) (V q z.1) := isSimpleModule_simpleModule
    (Uq.serreDatum_wt_ne_one (k := K) hq (LatticeDatum.separates_rootLattice C hC))
  have hf (z : S) : FiniteDimensional K (V q z.1) := finiteDimensional_simpleModule hC hq z.1.2
  -- every endomorphism of the module `M` commutes with `W`
  have key (g : Module.End (U C q) M) (m : M) : (fun z : S => W z.1 (g m z)) =
      g fun z => W z.1 (m z) := by
    funext z
    let c (i : S) : (V q i.1) →ₗ[U C q] V q z.1 :=
      LinearMap.proj z ∘ₗ g ∘ₗ LinearMap.single (U C q) (fun i : S => V q i.1) i
    have hdec (m : M) : g m z = ∑ i, c i (m i) := by
      conv_lhs => rw [← Finset.univ_sum_single m, map_sum, Finset.sum_apply]
      rfl
    have hoff (i : S) (hi : i ≠ z) (v : V q i.1) : c i v = 0 := by
      have h0 : c i (simpleVac q _ _) = 0 := by
        by_contra hne
        refine hi (Subtype.ext (Subtype.ext (eq_of_mem_highestSpace_simpleModule hC hq i.1.2 z.1.2
          (mem_highestSpace.2 ⟨Uq.map_mem_weightSpace (c i) (K_smul_simpleVac q _ _), fun j => ?_⟩)
          hne).1))
        rw [← map_smul, E_smul_simpleVac, map_zero]
      obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
        ((span_simpleVac q _ _).ge (Submodule.mem_top (x := v)))
      rw [map_smul, h0, smul_zero]
    obtain ⟨a, ha⟩ := exists_smul_of_linearMap_simpleModule hC hq z.1.2 (c z)
    have hg (m : M) : g m z = a • m z := by
      rw [hdec, Finset.sum_eq_single z (fun i _ hi => hoff i hi _)
        fun h => absurd (Finset.mem_univ z) h, ha]
    rw [hg, hg, map_smul]
  let f : Module.End (Module.End (U C q) M) M :=
    { toFun := fun m z => W z.1 (m z)
      map_add' := fun m m' => funext fun z => map_add (W z.1) _ _
      map_smul' := fun g m => key g m }
  obtain ⟨b, hb⟩ := Module.Finite.fg_top (R := K) (M := M)
  obtain ⟨u, hu⟩ := jacobson_density f b
  have hfu : (f.restrictScalars K : M →ₗ[K] M) = Algebra.lsmul K K M u :=
    LinearMap.ext_on hb fun m hm => hu m hm
  refine ⟨u, fun z hz => LinearMap.ext fun v => ?_⟩
  have h := congrFun (LinearMap.congr_fun hfu (Pi.single ⟨z, hz⟩ v)) ⟨z, hz⟩
  change W z (Pi.single (M := fun i : S => V q i.1) ⟨z, hz⟩ v ⟨z, hz⟩) =
    u • Pi.single (M := fun i : S => V q i.1) ⟨z, hz⟩ v ⟨z, hz⟩ at h
  rw [Pi.single_eq_same] at h
  exact h.symm

/-- The family `Y` is the coproduct of `W` exactly when for all `x`, `y` there are finitely many
dominant weights `z` such that every `u` of the quantum group that acts as `W` on these `V_z` acts
on `V_x ⊗ V_y` as `Y x y`. -/
theorem isCoproduct_iff (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (W : Completion K q C)
    (Y : ∀ x y : Weight C, Module.End K ((V q x) ⊗[K] V q y)) :
    IsCoproduct W Y ↔ ∀ x y : Weight C, ∃ S : Finset (Weight C), ∀ u : U C q,
      (∀ z ∈ S, Algebra.lsmul K K _ u = W z) →
        Hopf.tensorRep (Algebra.lsmul K K (V q x)) (Algebra.lsmul K K (V q y)) u = Y x y := by
  classical
  refine ⟨fun h x y => ?_, fun h x y => ⟨fun z φ hφ => ?_,
    span_range_isRepHom_tensorRep_eq_top h2 hC hq x y⟩⟩
  · have hx := finiteDimensional_simpleModule (k := K) (q := q) hC hq x.2
    have hy := finiteDimensional_simpleModule (k := K) (q := q) hC hq y.2
    obtain ⟨T, hT, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1
      ((h x y).2.symm ▸ Module.Finite.fg_top (R := K) (M := (V q x) ⊗[K] V q y))
    choose z φ hφ v hv using fun t : T => hT t.2
    refine ⟨Finset.univ.image z, fun u hu =>
      LinearMap.ext_on (hspan.symm.trans (h x y).2) fun t ht => ?_⟩
    have h1 := LinearMap.congr_fun (hφ ⟨t, ht⟩ u) (v ⟨t, ht⟩)
    have h2 := LinearMap.congr_fun ((h x y).1 _ _ (hφ ⟨t, ht⟩)) (v ⟨t, ht⟩)
    rw [← hu _ (Finset.mem_image_of_mem z (Finset.mem_univ _))] at h2
    have h3 := hv ⟨t, ht⟩
    exact (congrArg _ h3).symm.trans ((h1.symm.trans h2.symm).trans (congrArg _ h3))
  · obtain ⟨S, hS⟩ := h x y
    obtain ⟨u, hu⟩ := exists_smul_eq hC hq (insert z S) W
    rw [← hS u fun z' hz' => hu z' (Finset.mem_insert_of_mem hz'),
      ← hu z (Finset.mem_insert_self z S)]
    exact (hφ u).symm

end Checks.CompletionCoproduct
