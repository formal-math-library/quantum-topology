/-
The Spin^c classes of a rational homology sphere read by the turns of a map to the circle.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists

/-!
# Classes as turn labels

Let a map of the Heegaard surface to the circle be `1` on the lower circles, have degree one on
some loop and degree a multiple of `N` along each upper circle.  On a rational homology sphere
whose first homology has `N` elements the label of a generator, the turns modulo `N` of its lifts
along the upper circles, reaches every residue and two generators have the same label exactly
when they have the same class.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.4 and Lemma 2.19.

## Main results

* `FloerAnalysis.SpinClass.exists_classes_of_surgeryLabel`: the classes as labels.
-/

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer Bruschlinsky FloerAnalysis.Surgery

noncomputable section

namespace FloerAnalysis.SpinClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The classes are the labels.** -/
theorem exists_classes_of_surgeryLabel (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {f : C(D.Surface, Circle)}
    (hf : ∀ i z, f (D.lower i z) = 1) {l : C(Circle, D.Surface)}
    (hl : Circle.degree (f.comp l) = 1) {H : Fin D.genus → ℝ → ℝ}
    (hH : ∀ j, IsCircleLift f (D.upper j) (H j)) {n : Fin D.genus → ℤ}
    (hn : ∀ j θ, H j (θ + 2 * π) = H j θ + n j * (2 * π)) {N : ℕ}
    (hN : ∀ j, (n j : ZMod N) = 0) (hcard : Manifold3.firstHomologyOrder Y = N) :
    ∃ t : ZMod N → Manifold.VectorFieldClass (𝓡 3) Y, Bijective t ∧
      ∀ (i : ZMod N) (x : D.Generator),
        x ∈ D.spinGenerators (t i) ↔ surgeryLabel N D.upper H x = i := by
  have : T2Space D.Surface := D.isDiagram.complexStructure.isEmbedding.t2Space
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨a, b, u, lab, hab, -, hfin, hlabN, -, hodd, hturns⟩ :=
    CrossingRing.exists_label_turns_of_isRationalHomologySphere hY D hg
  have hb' : ∀ j z, b j z = D.upper j z := fun j z => congrFun (hab j).2.1 z
  have hdeg : ∀ j, Circle.degree (f.comp (b j)) = n j := fun j =>
    Circle.degree_eq_of_lift (F := H j) (hH j).1
      (fun θ => by rw [(hH j).2 θ, ContinuousMap.comp_apply, hb']) (t := 0) (hn j 0)
  have hNpos : N ≠ 0 := by
    have := hfin
    rw [← hcard, ← hlabN]
    exact Nat.card_pos.ne'
  have : NeZero N := ⟨hNpos⟩
  set L : D.Generator → ZMod N := fun x => surgeryLabel N D.upper H x
  -- the label of a generator from angles
  have hangle : ∀ x : D.Generator, ∃ (θ : Fin D.genus → ℝ) (k : Fin D.genus → ℤ),
      SymmetricProductSpace.mk (fun j => D.upper j (Circle.exp (θ j))) = (x : D.SymProduct) ∧
      (∀ j, H j (θ j) = k j * (2 * π)) ∧ L x = ∑ j, (k j : ZMod N) := fun x => by
    choose θ hθ using fun j => Circle.exp_surjective (torusParam D.upper x.1 j)
    have hx : SymmetricProductSpace.mk (fun j => D.upper j (Circle.exp (θ j))) =
        (x : D.SymProduct) := by
      simpa only [hθ] using mk_torusParam x.2.2
    obtain ⟨e, he⟩ : IsCrossingTuple (range ∘ D.lower) D.upper (torusParam D.upper x.1) :=
      mk_mem_torus_iff.1 (by rw [mk_torusParam x.2.2]; exact x.2.1)
    choose k hk using fun j => (hH j).exists_eq_int_mul (θ := θ j) (by
      obtain ⟨z, hz⟩ := he j
      rw [hθ, ← hz]
      exact hf _ z)
    exact ⟨θ, k, hx, hk, (congrArg (surgeryLabel N D.upper H) hx.symm).trans
      (surgeryLabel_eq_sum hb hn hN hk)⟩
  -- every residue is a label
  obtain ⟨x₀⟩ : Nonempty D.Generator := by
    have := hfin
    obtain ⟨x, -⟩ := Set.nonempty_of_ncard_ne_zero (hodd 0).pos.ne'
    exact ⟨x⟩
  have hLsurj : Surjective L := fun r => by
    obtain ⟨y, hy⟩ := hturns N f hf (fun j => by rw [hdeg]; exact hN j) l hl x₀ (r - L x₀)
    obtain ⟨θ, k, hθ, hk, hLx⟩ := hangle x₀
    obtain ⟨θ', k', hθ', hk', hLy⟩ := hangle y
    have h := hy θ θ' hθ hθ' hb.continuous (∑ j, (k' j - k j)) (by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [CrossingRing.displacement_curvePath_eq f _ (hH j).1 (hH j).2, hk, hk']
      field_simp)
    refine ⟨y, ?_⟩
    push_cast at h
    rw [Finset.sum_sub_distrib, ← hLx, ← hLy, sub_left_inj] at h
    exact h
  -- the label of a class
  choose rep hrep using fun s => spinGenerators_nonempty D hY hg s
  set g : Manifold.VectorFieldClass (𝓡 3) Y → ZMod N := fun s => L (rep s)
  have hg' : ∀ s, ∀ x ∈ D.spinGenerators s, g s = L x := fun s x hx => by
    obtain ⟨φ⟩ := joined_of_mem_spinGenerators D hx (hrep s)
    exact surgeryLabel_eq_of_whitneyClass ha hb hf hH hn hN φ
  have hgsurj : Surjective g := fun r => by
    obtain ⟨x, rfl⟩ := hLsurj r
    obtain ⟨s, hs, -⟩ := existsUnique_mem_spinGenerators D x
    exact ⟨s, hg' s x hs⟩
  obtain ⟨w, hw⟩ := exists_isCompatibleField D
  obtain ⟨hfinC, hle⟩ := card_vectorFieldClass_le hY D hg hw
  have := hfinC
  have hgbij : Bijective g := hgsurj.bijective_of_nat_card_le <| by
    rw [Nat.card_zmod]
    exact hle.trans hcard.le
  let e := Equiv.ofBijective g hgbij
  refine ⟨e.symm, e.symm.bijective, fun i x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hg' _ x h).symm.trans (e.apply_symm_apply i)
  · obtain ⟨s, hs, -⟩ := existsUnique_mem_spinGenerators D x
    rwa [← h, show surgeryLabel N D.upper H x = e s from (hg' s x hs).symm, e.symm_apply_apply]

end FloerAnalysis.SpinClass
