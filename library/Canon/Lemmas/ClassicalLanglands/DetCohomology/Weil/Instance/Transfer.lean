import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Cover
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.LocalFrames
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# Frames on a chart from frames over its ring

Frames of a module over the ring of a chart give frames of its change of rings to the overlap on
the image of the chart.

## Main statements

* `DetCohomology.Weil.rangeSubmodule`.
* `DetCohomology.Weil.exists_cover_of_frames`.
-/

universe u

namespace DetCohomology.Weil

variable {R B P : Type u} [CommRing R] [CommRing B] [CommRing P] [Algebra R B] [Algebra R P]
  (g : B →ₐ[R] P) {M M' : Type u} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module P M']

/-- The image of a semilinear map as a module over the image of the rings. -/
def rangeSubmodule (j : M →+ M') (hj : ∀ (b : B) x, j (b • x) = g b • j x) :
    Submodule g.range M' where
  carrier := Set.range j
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add j x y⟩
  zero_mem' := ⟨0, map_zero j⟩
  smul_mem' := by
    rintro ⟨_, b, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨b • x, hj b x⟩

/-- Scaled frames over the ring of the chart whose multipliers generate the unit ideal give a
cover of the image, with the same elements and multipliers. -/
theorem exists_cover_of_frames (j : M →+ M') (hj : g.toRingHom.IsBaseChangeMap j) {r N : ℕ}
    {f : Fin N → B} (hf : Ideal.span (Set.range f) = ⊤) {e : Fin N → Fin r → M}
    {φ : Fin N → Fin r → M →ₗ[B] B} (h : ∀ k, IsScaledFrame (f k) (e k) (φ k)) :
    ∃ φ' : Fin N → Fin r → M' →ₗ[P] P, (∀ k i x, φ' k i (j x) = g (φ k i x)) ∧
      (∀ k i, ∀ y ∈ rangeSubmodule g j hj.map_smul, φ' k i y ∈ g.range) ∧
      (∀ k i l, φ' k i (j (e k l)) = if i = l then g (f k) else 0) ∧
      (∀ k y, g (f k) • y = ∑ i, φ' k i y • j (e k i)) ∧
      Ideal.span (Set.range fun k => g.rangeRestrict (f k)) = ⊤ := by
  choose φ' hφ' _ using fun k i => hj.existsUnique P
    ((g.toRingHom.toAddMonoidHom).comp (φ k i).toAddMonoidHom) fun b x => by
      simp [smul_eq_mul]
  have hφ : ∀ k i x, φ' k i (j x) = g (φ k i x) := hφ'
  refine ⟨φ', hφ, ?_, fun k i l => ?_, fun k => ?_, ?_⟩
  · rintro k i _ ⟨x, rfl⟩
    exact ⟨φ k i x, (hφ k i x).symm⟩
  · rw [hφ, (h k).φ_e]
    split <;> simp
  · have e₀ : g (f k) • LinearMap.id = ∑ i, (φ' k i).smulRight (j (e k i)) :=
      hj.hom_ext fun x => ?_
    · exact fun y => by simpa using LinearMap.congr_fun e₀ y
    · simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smulRight_apply, hφ]
      refine (hj.map_smul (f k) x).symm.trans ?_
      rw [(h k).smul_eq x, map_sum]
      exact Finset.sum_congr rfl fun i _ => hj.map_smul _ _
  · rw [Ideal.eq_top_iff_one]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1
      (show (1 : B) ∈ Ideal.span (Set.range f) by rw [hf]; trivial)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => g.rangeRestrict (c k), ?_⟩
    rw [← map_one g.rangeRestrict, ← hc, map_sum]
    simp

end DetCohomology.Weil
