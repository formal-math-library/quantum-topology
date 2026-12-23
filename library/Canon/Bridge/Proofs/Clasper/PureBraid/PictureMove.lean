/-
A rooted picture carried into a manifold gives `C_k`-equivalent links, towards Habiro's Theorem
5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.PureBraid.SlabCarried
import Canon.Bridge.Proofs.Clasper.RootedSlab.PictureExists

/-!
# Surgery in a chart with a rooted picture

Let `E` embed the model into a manifold, and let a link run through the slab of a product chart
in vertical lines over the points of a rooted picture of degree `k`, over its hole or outside.
The surgery map of the picture, carried by `E` and extended by the identity, then changes the
link by `C_k`-equivalence.

## Main results

* `Clasper.RootedSlab.IsRootPicture.isCkEquivalent_of_slabChart`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

open Canon.BraidWord (strand)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a n : ℕ}
  {o : Canon.ManifoldOrientation J M} {ι : Type*} {k : ℕ} {τ : ι → ℝ × ℂ → ℝ × ℂ} {r : ι}
  {Z : Set ℂ} {f : ℝ × ℂ → ℝ × ℂ}

/-- **A surgery with a rooted picture is a `C_k`-equivalence.**  Here the link meets the slab of
the chart `E ∘ Θ.map` in the segments over the points `(i + 1, 0)`, which lie over the points
`p i` of the picture. -/
theorem IsRootPicture.isCkEquivalent_of_slabChart (hpic : IsRootPicture k τ r Z f)
    (Θ : ProductChart) {E : ℝ × ℂ → M} (hE : Injective E) {L L' : Canon.ProperLink J M c a}
    (h : Canon.IsSlabChart o n (E ∘ Θ.map) L) {p : Fin n → ℂ}
    (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) (hrange : range p ⊆ Z ∪ hole ∪ outer)
    (hZ : Z ⊆ range p) (hcirc : ∀ i t, L'.circle i t = extend E (E ∘ f) id (L.circle i t))
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, L'.arc i t = extend E (E ∘ f) id (L.arc i t)) :
    L'.IsCkEquivalent o k L := by
  obtain ⟨ν, S, hf, hS⟩ := hpic.exchange
  obtain ⟨X, hX⟩ := hpic.exists_isPicture Θ hp hrange
  refine h.isCkEquivalent_of_carried (w := 2 * k) le_rfl (S := Canon.SlabTangle.straight n 0)
    (fun q t _ => (Canon.BraidWord.strand_nil q t).symm)
    (hpic.congruent Θ n p X hrange hZ hX) (g := extend E (E ∘ f) id) (K := Θ.inv '' S)
    ?_ (fun x hx => ?_) (fun q => ?_) hcirc harc
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := Θ.covers _ (hS hy).1.le
    have h2 : Θ.height (Θ.inv y 2) = Θ.height z :=
      (congrArg Prod.fst (Θ.map_inv y)).trans hzy.symm
    rwa [Θ.height.injective h2]
  · by_cases hr : ∃ q, E q = x
    · obtain ⟨q, rfl⟩ := hr
      rw [hE.extend_apply, comp_apply, hf.apply_of_notMem q fun hq => hx ?_]
      exact ⟨_, mem_image_of_mem _ hq, congrArg E (Θ.map_inv q)⟩
    · exact extend_apply' _ _ _ hr
  · have hseg : strand ([] : Canon.BraidWord n) q = (Canon.SlabTangle.straight n 0).toFun q :=
      funext fun t => Canon.BraidWord.strand_nil q t
    rw [hseg, image_comp, image_comp, image_image (g := extend E (E ∘ f) id),
      show (fun x => extend E (E ∘ f) id (E x)) = E ∘ f from
        funext fun x => hE.extend_apply _ _ _,
      image_comp E f, ← hX.2 q]

end Clasper.RootedSlab
