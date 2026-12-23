/-
The index of a linear map on sections that is realised by a Fredholm operator.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.DomainIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.IndexCount

/-!
# The index of a realised map

A linear map on a space of good sections may be realised by a Fredholm operator between Banach
spaces.  Then the operator gives the index of the map.

## Main result

* `FarFloer.Taubes.hasIndexOn_of_realises`
-/

open FurtherProofs.InstantonKnot

noncomputable section

namespace FarFloer.Taubes

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} {P : WeakSpaces U E F} {D : X → X}
  {L : E →L[ℝ] F}

/-- **The index of a map** that is realised by a Fredholm operator. -/
theorem hasIndexOn_of_realises (h : P.Realises D L) (hL : L.IsFredholm) :
    HasIndexOn U D L.toLinearMap.index := by
  refine ⟨h.isLinearMap, ?_⟩
  have := hL.finite_ker
  have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
  let G := (h.isLinearMap.mk' _).submoduleComap U
  let i : G.ker →ₗ[ℝ] F := P.value ∘ₗ Submodule.subtype _ ∘ₗ G.ker.subtype
  let j : L.ker →ₗ[ℝ] F := P.incl.toLinearMap ∘ₗ L.ker.subtype
  have hi : Function.Injective i :=
    P.value_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hj : Function.Injective j := P.incl_injective.comp Subtype.val_injective
  have hij : i.range = j.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨x, hx, hx'⟩ := h.exists_weak u.1.1 0 (congrArg (fun u : U => (u : X)) u.2)
      exact ⟨⟨x, hx'.trans (map_zero _)⟩, hx⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨u, hu, hu'⟩ := h.exists_good x.1 0 (x.2.trans (map_zero _).symm)
      exact ⟨⟨⟨u, show D u ∈ U from hu' ▸ U.zero_mem⟩, Subtype.ext hu'⟩, hu.symm⟩
  let e : G.ker ≃ₗ[ℝ] L.ker := (LinearEquiv.ofInjective i hi).trans
    ((LinearEquiv.ofEq _ _ hij).trans (LinearEquiv.ofInjective j hj).symm)
  let g : (U ⧸ G.range) →ₗ[ℝ] F ⧸ L.range := Submodule.mapQ _ _ P.value <| by
    rintro _ ⟨u, rfl⟩
    obtain ⟨x, -, hx⟩ := h.exists_weak u.1 (G u) rfl
    exact ⟨x, hx⟩
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun q hq => ?_, fun q => ?_⟩
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
      obtain ⟨u, -, hu⟩ := h.exists_good x y hx
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨u, show D u ∈ U from hu ▸ y.2⟩,
        Subtype.ext hu⟩
    · obtain ⟨y, hy⟩ := P.surjective_mkQ_value hL q
      exact ⟨Submodule.mkQ _ y, hy⟩
  refine ⟨.equiv e.symm, .equiv (LinearEquiv.ofBijective g hg).symm, ?_⟩
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, e.finrank_eq,
    (LinearEquiv.ofBijective g hg).finrank_eq]

end FarFloer.Taubes
