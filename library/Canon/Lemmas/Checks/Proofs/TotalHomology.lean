/-
The total Heegaard Floer groups are the sums of the groups of the spin-c structures.
-/
import Canon.Lemmas.Checks.Proofs.SpinClassSum
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.CircleValue

/-!
# The total Floer groups as sums over the `Spin^c` structures

* `Checks.isTotalPlusHomology_iff_directSum`: the total plus homology of a closed oriented
  three-manifold is the sum of the plus homologies of its `Spin^c` structures.
* `Checks.isTotalHatHomology_iff_directSum`: the same for hat homology.
-/

open HeegaardFloer FurtherTheorems.ZeroSurgery
open scoped Manifold ContDiff DirectSum Polynomial

noncomputable section

namespace Checks

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The total plus homology is the direct sum over all `Spin^c` structures** `s` of the plus
homology on the generators of `s`, for an admissible diagram and a generic path. -/
theorem isTotalPlusHomology_iff_directSum (V : ModuleCat (ZMod 2)[X]) :
    IsTotalPlusHomology o V ↔ ∃ D : AnalyticDiagram o, D.IsAdmissible ∧
      D.HoldsForGenericPath fun J => Nonempty ((⨁ s : Manifold.VectorFieldClass (𝓡 3) M,
        D.homology J .plus (D.spinGenerators s)) ≃ₗ[(ZMod 2)[X]] V) := by
  refine exists_congr fun D => and_congr_right fun _ => iff_of_eq (congrArg _ (funext fun J => ?_))
  obtain ⟨e⟩ := nonempty_homology_univ_equiv_directSum D J .plus
  exact propext ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The homology of the hat flavour is that of the counts without drop. -/
theorem nonempty_levelHomology_hat_addEquiv {G G' : Type*} [Finite G] (e : G ≃ G')
    {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ZMod 2} (hc : ∀ x y, c x y 0 = c' (e x) (e y)) :
    Nonempty (differentialHomology (Finsupp.linearCombination (ZMod 2) fun x =>
      ∑ᶠ y, Finsupp.single y (c' x y)) ≃+ levelHomology c Flavour.hat.levels) := by
  let _ : Unique Flavour.hat.levels := ⟨⟨0, rfl⟩, fun i => Subtype.ext i.2⟩
  let E : G × Flavour.hat.levels ≃ G' := (Equiv.prodUnique G Flavour.hat.levels).trans e
  have h0 : lowerLevel (ZMod 2) G Flavour.hat.levels = 0 := by
    refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
    have h : (i : ℤ) - 1 ∉ Flavour.hat.levels := fun h => by
      have h₀ : (i : ℤ) = 0 := i.2
      have h₁ : (i : ℤ) - 1 = 0 := h
      omega
    simp [lowerLevel, h]
  refine nonempty_differentialHomology_addEquiv (h0 ▸ Commute.zero_left _)
    (Finsupp.domLCongr E) fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single p r =>
    have hL := fun q (a : ZMod 2) => Finsupp.domLCongr_single (R := ZMod 2) E q a
    rw [hL, levelDifferential, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul]
    refine congrArg (r • ·) (Eq.symm ?_)
    refine (map_finsum (Finsupp.domLCongr E) (Set.toFinite _)).trans ?_
    refine finsum_eq_of_bijective E E.bijective fun q => (hL q _).trans ?_
    have h : (p.2 : ℤ) - q.2 = 0 := by rw [Subsingleton.elim p.2 q.2, sub_self]
    exact congrArg (Finsupp.single (e q.1)) ((congrArg (c p.1 q.1) h).trans (hc p.1 q.1))

omit [CompactSpace M] in
/-- The hat flavour of a diagram on all generators is its hat homology. -/
theorem nonempty_hatFloerHomology_addEquiv (D : AnalyticDiagram o) (J : D.StructurePath) :
    Nonempty (hatFloerHomology (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      (fun _ : Fin 1 => D.basepoint) J ≃+ D.homology J .hat Set.univ) := by
  have := FloerAnalysis.AnalyticBridge.finite_generator D
  refine nonempty_levelHomology_hat_addEquiv (Equiv.Set.univ D.Generator) fun x y => ?_
  simp only [levelCount, lt_irrefl, if_false, Set.range_const, Set.mem_singleton_iff, forall_eq]
  rfl

/-- **The total hat homology is the direct sum over all `Spin^c` structures** `s` of the hat
homology on the generators of `s`, for an admissible diagram and a generic path. -/
theorem isTotalHatHomology_iff_directSum (V : ModuleCat (ZMod 2)) :
    IsTotalHatHomology o V ↔ ∃ D : AnalyticDiagram o, D.IsAdmissible ∧
      D.HoldsForGenericPath fun J => Nonempty ((⨁ s : Manifold.VectorFieldClass (𝓡 3) M,
        D.homology J .hat (D.spinGenerators s)) ≃+ V) := by
  refine exists_congr fun D => and_congr_right fun _ => iff_of_eq (congrArg _ (funext fun J => ?_))
  obtain ⟨e⟩ := nonempty_homology_univ_equiv_directSum D J .hat
  obtain ⟨e'⟩ := nonempty_hatFloerHomology_addEquiv D J
  exact propext ⟨fun ⟨f⟩ => ⟨(e.symm.toAddEquiv.trans e'.symm).trans f.toAddEquiv⟩,
    fun ⟨f⟩ => ⟨((e'.trans e.toAddEquiv).trans f).toLinearEquiv (ZMod.map_smul _)⟩⟩

end Checks
