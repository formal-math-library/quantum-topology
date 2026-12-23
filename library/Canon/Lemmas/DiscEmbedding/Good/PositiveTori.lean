/-
Dual tori which all preserve the orientations.
-/
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Grope.DualTori
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleStage
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Positive dual tori

A dual torus which reverses the orientations preserves them once the coordinate along the torus
is conjugated, and it stays a dual torus: the lattice is invariant under conjugation and the two
null-homotopic curves are only reversed or moved along the torus.

## Main results

* `DiscEmbedding.DualTori.exists_positive`: dual tori all preserving the orientations.
-/

open Set Complex Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J 1 M]
  {ι : Type*} {X : Set M} {D : PlumbedDiscs J M ι}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

/-- A torus with first coordinate conjugated in place of one reversing the orientations. -/
theorem IsTube.preservesAt_or_flip {R : ℂ × ℂ → M} (hR : IsTube J gaussLattice R) :
    (∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o R p) ∨
      ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
        (fun q => R (sheetFlip false q.1, sheetFlip true q.2)) p := by
  have hd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J R p := fun p =>
    hR.contMDiff.mdifferentiableAt (by simp)
  have hconst : ∀ o' : Manifold.Orientation J M,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o' R 0 →
      ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o' R p := fun o' h p =>
    h.of_isPreconnected isPreconnected_univ (fun q _ => hR.contMDiff.contMDiffAt.of_le (by simp))
      (fun q _ => hR.bijective_mfderiv q) (mem_univ 0) (mem_univ p)
  refine (Manifold.Orientation.preservesAt_or_neg _ o (hR.bijective_mfderiv 0)).imp
    (hconst o) fun h p => ?_
  set A : ℂ × ℂ →L[ℝ] ℂ × ℂ := (flipCLM false).prodMap (flipCLM true)
  have hA : (fun q : ℂ × ℂ => (sheetFlip false q.1, sheetFlip true q.2)) = A :=
    funext fun q => Prod.ext (flipCLM_apply false q.1).symm (flipCLM_apply true q.2).symm
  rw [show (fun q : ℂ × ℂ => R (sheetFlip false q.1, sheetFlip true q.2)) = R ∘ A from
    congrArg (R ∘ ·) hA]
  refine preservesAt_comp_of_det_neg (hconst (-o) h _) ?_ A.differentiableAt (hd _)
  rw [A.fderiv]
  show LinearMap.det ((flipCLM false : ℂ →ₗ[ℝ] ℂ).prodMap (flipCLM true : ℂ →ₗ[ℝ] ℂ)) < 0
  rw [LinearMap.det_prodMap,
    show (flipCLM false : ℂ →ₗ[ℝ] ℂ) = Complex.conjAe.toLinearMap from
      LinearMap.ext fun z => (flipCLM_apply false z).trans (by simp [sheetFlip]),
    show (flipCLM true : ℂ →ₗ[ℝ] ℂ) = LinearMap.id from
      LinearMap.ext fun z => (flipCLM_apply true z).trans (by simp [sheetFlip]),
    LinearMap.det_id, Complex.det_conjAe]
  norm_num

/-- **Positive dual tori.** Some dual tori of the same discs all preserve the orientations. -/
theorem DualTori.exists_positive (T : DualTori J X D) :
    ∃ T' : DualTori J X D,
      ∀ i p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (T'.torus i) p := by
  classical
  have hone : (1 : ℂ) ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  have hI : Complex.I ∈ gaussLattice := AddSubgroup.subset_closure (by simp)
  let R : ι → ℂ × ℂ → M := fun i =>
    if ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (T.torus i) p then
      T.torus i else fun q => T.torus i (sheetFlip false q.1, sheetFlip true q.2)
  have hR : ∀ i, R i = T.torus i ∨
      R i = fun q => T.torus i (sheetFlip false q.1, sheetFlip true q.2) :=
    fun i => by simp only [R]; split_ifs <;> simp
  have hpt : ∀ i (z w : ℂ), ∃ z', R i (z, w) = T.torus i (z', w) ∧
      (z ∈ gaussLattice ↔ z' ∈ gaussLattice) ∧ (z = 0 → z' = 0) := fun i z w => by
    rcases hR i with h | h <;> rw [h]
    · exact ⟨z, rfl, Iff.rfl, id⟩
    · exact ⟨sheetFlip false z, by simp [sheetFlip], (sheetFlip_mem_gaussLattice_iff false z).symm,
        fun hz => by simp [hz, sheetFlip]⟩
  have hzero : ∀ i w, R i (0, w) = T.torus i (0, w) := fun i w => by
    obtain ⟨z', h, -, hz⟩ := hpt i 0 w
    rw [h, hz rfl]
  have htube : ∀ i, IsTube J gaussLattice (R i) := fun i => by
    rcases hR i with h | h <;> rw [h]
    exacts [T.isTube i, (T.isTube i).comp_sheetFlip false true]
  have hoff : ∀ i p, R i p ∉ X := fun i p => by
    obtain ⟨z', h, -⟩ := hpt i p.1 p.2
    exact h ▸ T.notMem i _
  have hY : ∀ i p, R i p ∈ J.interior M \ X := fun i p =>
    ⟨(htube i).mem_interior p, hoff i p⟩
  have hnull : ∀ (i : ι) (d c : ℂ), d = 1 ∨ d = Complex.I → d ∈ gaussLattice →
      IsNullIn (J.interior M \ X) (T.torus i) c d 0 → IsNullIn (J.interior M \ X) (R i) c d 0 := by
    intro i d c hd hdm h
    rcases hR i with hi | hi <;> rw [hi]
    · exact h
    · exact (h.comp_sheetFlip continuous_id (mapsTo_id _) hd false true).translate
        ((T.isTube i).comp_sheetFlip false true) (fun p => congrFun hi p ▸ hY i p) hdm c 0
  refine ⟨{
      torus := R
      isTube := htube
      notMem := hoff
      thin := fun K hK hKc => ?_
      mem_support := fun i z w hw h => ?_
      mem_disc := fun i w hw => (hzero i w).symm ▸ T.mem_disc i w hw
      disc_eq := fun i j w hw h => T.disc_eq i j w hw (hzero i w ▸ h)
      level := fun i k z z' w w' hw h => ?_
      disjoint := fun i k hik p q hp h => ?_
      null_fst := fun i => hnull i 1 _ (Or.inl rfl) hone (T.null_fst i)
      null_snd := fun i => hnull i _ _ (Or.inr rfl) hI (T.null_snd i) }, fun i => ?_⟩
  · obtain ⟨N, hN⟩ := T.thin K hK hKc
    exact ⟨N, fun i z w hw => by obtain ⟨z', h, -⟩ := hpt i z w; exact h ▸ hN i z' w hw⟩
  · obtain ⟨z', hz, hiff, -⟩ := hpt i z w
    exact hiff.2 (T.mem_support i z' w hw (hz ▸ h))
  · obtain ⟨a, ha, -⟩ := hpt i z w
    obtain ⟨b, hb, -⟩ := hpt k z' w'
    exact T.level i k a b w w' hw (ha ▸ hb ▸ h)
  · obtain ⟨a, ha, -⟩ := hpt i p.1 p.2
    obtain ⟨b, hb, -⟩ := hpt k q.1 q.2
    exact T.disjoint i k hik (a, p.2) (b, q.2) hp (ha ▸ hb ▸ h)
  · show ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (R i) p
    simp only [R]
    split_ifs with h
    · exact h
    · exact (T.isTube i).preservesAt_or_flip.resolve_left h

end DiscEmbedding
