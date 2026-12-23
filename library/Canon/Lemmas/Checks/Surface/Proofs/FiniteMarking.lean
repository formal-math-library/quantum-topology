/-
Mapping class groups with finitely many marked points.
-/
import Canon.Bridge.Proofs.Export.Invariant.SphereFour.NielsenThurston

/-!
# Finitely many marked points

An isotopy through diffeomorphisms that preserve a finite set of marked points fixes each of them.
So on a compact manifold without boundary `Surface.Mod` is also the group of the marked
diffeomorphisms modulo the isotopies that fix the marked points.

## Main results

* `Checks.FiniteMarking.modEquiv`: the isomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Checks.FiniteMarking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation I S} {P : Set S}

omit [BoundarylessManifold I S] in
/-- An isotopy that preserves finitely many marked points fixes each of them. -/
theorem isSmoothlyIsotopicToId_of_mem (hP : P.Finite) {f : Surface.diffeoGroup o P}
    (hf : f ∈ Surface.smoothIsotopicToOne o P) :
    Canon.IsSmoothlyIsotopicToId I P (f : S ≃ₜ S) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := hf
  let Φ : ℝ → (S ≃ₘ⟮I, I⟯ S) := fun t =>
    { toEquiv := (F (1 - t)).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup (hF _)
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup (hF _) }
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × S => (1 - p.1, p.2)) :=
    (((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × S => Φ p.1 p.2 := hs.comp hτ
  have hΦ0 : ∀ x, Φ 0 x = x := fun x => by
    change F (1 - 0) x = x
    rw [sub_zero, h1]
    rfl
  refine ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, hΦ, Canon.contMDiff_symm_family Φ hΦ,
    fun t x => (Φ t).symm_apply_apply x, fun t x => (Φ t).apply_symm_apply x, fun t p hp => ?_, hΦ0,
    fun x => ?_⟩
  · have hc : Continuous fun t : ℝ => Φ t p :=
      hΦ.continuous.comp (continuous_id.prodMk continuous_const)
    have hsub : Set.range (fun t : ℝ => Φ t p) ⊆ P := by
      rintro _ ⟨t, rfl⟩
      exact (hF (1 - t)).2.subset (Set.mem_image_of_mem _ hp)
    have := hP.to_subtype
    exact (totallyDisconnectedSpace_subtype_iff.1 inferInstance _ hsub (isPreconnected_range hc)
      (Set.mem_range_self t) (Set.mem_range_self 0)).trans (hΦ0 p)
  · change F (1 - 1) x = _
    rw [sub_self, h0]

variable (o) in
/-- With finitely many marked points on a compact manifold without boundary, the mapping class
group is that of the marked diffeomorphisms modulo the isotopies that fix the marked points. -/
def modEquiv (hP : P.Finite) : Surface.Mod o P ≃* Canon.MappingClassGroup o.toOther P :=
  QuotientGroup.congr (Surface.smoothIsotopicToOne o P) (Canon.isotopicToIdSubgroup o.toOther P)
    (Surface.diffeoGroupEquivOther o P) (by
      ext g
      obtain ⟨f, rfl⟩ := (Surface.diffeoGroupEquivOther o P).surjective g
      refine ⟨fun ⟨f', hf', hff'⟩ => ?_, fun h => ⟨f, ?_, rfl⟩⟩
      · obtain rfl : f' = f := (Surface.diffeoGroupEquivOther o P).injective hff'
        exact isSmoothlyIsotopicToId_of_mem hP hf'
      · exact (QuotientGroup.eq_one_iff f).1
          (Export.SphereFour.mk_eq_one_of_isSmoothlyIsotopicToId f h))

/-- On representatives the identification is the identity. -/
theorem modEquiv_mk (hP : P.Finite) (f : Surface.diffeoGroup o P) :
    modEquiv o hP (QuotientGroup.mk f) =
      Canon.MappingClassGroup.mk o.toOther P (Surface.diffeoGroupEquivOther o P f) :=
  rfl

end Checks.FiniteMarking
