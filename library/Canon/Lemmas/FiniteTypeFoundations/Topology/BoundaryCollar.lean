/-
Collars of the boundary of cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Collars of cobordisms

Every cobordism has an open collar of its boundary that extends the parametrisation.

## Main result

* `FiniteTypeFoundations.Cobordism.exists_collar`.
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- Every cobordism has a collar that starts with the parametrisation of its boundary. -/
theorem Cobordism.exists_collar (M : Cobordism g f) :
    ∃ c : modelSurface g f × ℝ → M.carrier,
      IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c) ∧ ∀ x, c (x, 0) = M.param x := by
  have := M.compactSpace
  obtain ⟨k, hk, hk0, -, hko⟩ := TopManifold.exists_boundaryCollar (n := 3) M.isTopologicalManifold
  have hmem : ∀ x, M.param x ∈ TopManifold.boundary 3 M.carrier := fun x =>
    (show TopManifold.manifoldBoundary 3 M.carrier = TopManifold.boundary 3 M.carrier from rfl) ▸
      M.range_param ▸ mem_range_self x
  let r : C(modelSurface g f × ℝ, TopManifold.boundary 3 M.carrier × I) :=
    ⟨fun q => (⟨M.param q.1, hmem q.1⟩, projIcc 0 1 zero_le_one q.2),
      ((M.param.continuous.comp continuous_fst).subtype_mk _).prodMk
        (continuous_projIcc.comp continuous_snd)⟩
  refine ⟨fun q => k (r q), ⟨⟨?_, ?_⟩, ?_⟩, fun x => ?_⟩
  · refine hk.isInducing.comp ⟨?_⟩
    have e1 : IsInducing fun q : (univ ×ˢ Ico (0 : ℝ) 1 : Set (modelSurface g f × ℝ)) =>
        (M.param q.1.1, q.1.2) :=
      (M.isEmbedding_param.isInducing.prodMap IsInducing.id).comp IsInducing.subtypeVal
    have e2 : (fun q : (univ ×ˢ Ico (0 : ℝ) 1 : Set (modelSurface g f × ℝ)) =>
        (M.param q.1.1, q.1.2)) =
        (fun p : TopManifold.boundary 3 M.carrier × I => (p.1.1, (p.2 : ℝ))) ∘
          (fun q => r q.1) := funext fun q => by
      refine Prod.ext rfl ?_
      show q.1.2 = _
      simp only [r, ContinuousMap.coe_mk, Function.comp_apply]
      rw [projIcc_of_mem _ ⟨q.2.2.1, q.2.2.2.le⟩]
    rw [e2] at e1
    exact (IsInducing.of_comp (r.continuous.comp continuous_subtype_val)
      (by fun_prop) e1).eq_induced
  · rintro ⟨⟨x, s⟩, hs⟩ ⟨⟨y, t⟩, ht⟩ h
    have h' := hk.injective h
    simp only [r, ContinuousMap.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at h'
    rw [projIcc_of_mem _ ⟨hs.2.1, hs.2.2.le⟩, projIcc_of_mem _ ⟨ht.2.1, ht.2.2.le⟩] at h'
    obtain rfl := M.isEmbedding_param.injective h'.1
    obtain rfl : s = t := congrArg Subtype.val h'.2
    rfl
  · refine (congrArg IsOpen ?_).mpr hko
    ext z
    constructor
    · rintro ⟨⟨⟨x, s⟩, hs⟩, rfl⟩
      refine ⟨r (x, s), ?_, rfl⟩
      show ((projIcc 0 1 zero_le_one s : I) : ℝ) < 1
      rw [projIcc_of_mem _ ⟨hs.2.1, hs.2.2.le⟩]
      exact hs.2.2
    · rintro ⟨⟨⟨y, hy⟩, s⟩, hs, rfl⟩
      obtain ⟨x, rfl⟩ := (show y ∈ range M.param by rw [M.range_param]; exact hy)
      refine ⟨⟨(x, (s : ℝ)), mem_univ _, s.2.1, hs⟩, ?_⟩
      show k (r (x, (s : ℝ))) = k (⟨M.param x, hy⟩, s)
      simp [r]
  · show k (r (x, 0)) = M.param x
    simpa [r, projIcc_left] using hk0 ⟨M.param x, hmem x⟩

end FiniteTypeFoundations

end
