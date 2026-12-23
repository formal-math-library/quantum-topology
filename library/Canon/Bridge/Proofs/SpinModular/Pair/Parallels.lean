import Canon.Bridge.Proofs.SpinModular.Pair.Cylinder
import Canon.Bridge.Proofs.SpinModular.Pair.ParallelCores
import Canon.Bridge.Proofs.SpinModular.Pair.SphereFormula
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Straight parallels and the Kirby colour

The value with a link in the Kirby colour depends on its curves and framing numbers alone, and
straight parallels in tubes, framed horizontally, have the value of the components framed by the
tubes.

## Main results

* `Canon.RibbonValue.valueWithLoops_parallels`
* `Canon.RibbonValue.kirbyValue_congr_framingNumber`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace RibbonValue

universe w v u

open Skein.RibbonLevel

variable {n : ℕ} {τ : Fin n → ℝ × ℂ → E3} (hθ : IsTubeSystem τ)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- So their values with weighted colours are equal. -/
theorem valueWithLoops_parallels {ι : Type*} [Fintype ι] (G : ClosedGraph C)
    (hG : ∀ j q, τ j q ∉ G.1.image) (L : FramedLink (𝓡 3) E3)
    (e : Fin n ≃ Fin L.numComponents)
    (hL : ∀ j t, L.band (e j) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (col : ι → C) (w : ι → k) :
    valueWithLoops k G (parallels hθ) col (fun _ => w) =
      valueWithLoops k G L col fun _ => w := by
  classical
  have hd : Disjoint (parallels hθ).image G.1.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hG j _ hx'
  have hd' : Disjoint L.image G.1.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [hL] at hx'
    exact hG j _ hx'
  rw [valueWithLoops_of_disjoint hd, valueWithLoops_of_disjoint hd']
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun f => ?_
  exact congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ fun i => by simp [Equiv.arrowCongr_apply])
    (value_eq_of_isIsotopic (withLoops_parallels_isIsotopic hθ G hG L e hL _ hd hd'))

variable [Fintype (SimpleClass C)]

/-- The value with a link in the Kirby colour depends on its curves and framing numbers alone. -/
theorem kirbyValue_congr_framingNumber (G : ClosedGraph C) (A B : SpatialFramedLink)
    (e : Fin A.numComponents ≃ Fin B.numComponents) (hc : ∀ i t, B.curve (e i) t = A.curve i t)
    (hn : ∀ i, B.framingNumber (e i) = A.framingNumber i) :
    valueWithLoops k G A.toFramedLink (fun s : SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) =
      valueWithLoops k G B.toFramedLink (fun s : SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) := by
  classical
  have hw : ∀ i, IsFraming (A.curve i) (B.framing (e i)) := fun i =>
    funext (hc i) ▸ B.isFraming (e i)
  let A' : SpatialFramedLink := ⟨A.toLink, fun i => B.framing (e i), hw⟩
  have hb : ∀ i, B.toFramedLink.band (e i) = A'.toFramedLink.band i := fun i =>
    funext fun t => by
      show (⟨B.curve (e i) t, _⟩ : TangentBundle (𝓡 3) E3) = ⟨A.curve i t, _⟩
      rw [hc]
  refine Eq.trans ?_ (valueWithLoops_reindex (G := G) (L := A'.toFramedLink) (L' := B.toFramedLink)
    e hb (fun s : SimpleClass C => s.rep) fun _ s => qdim k s.rep).symm
  have hn' : ∀ i, A'.framingNumber i = A.framingNumber i := fun i => by
    rw [← hn i]
    have hp : ∀ ε, A'.pushOff i ε = B.pushOff (e i) ε := fun ε => funext fun t => by
      show A.curve i t + ε • B.framing (e i) t = B.curve (e i) t + ε • B.framing (e i) t
      rw [hc]
    simp only [SpatialFramedLink.framingNumber, hp,
      show A'.curve i = B.curve (e i) from (funext (hc i)).symm]
  have him : A'.toFramedLink.image = A.toFramedLink.image := by
    rw [A'.toFramedLink_image_eq, A.toFramedLink_image_eq]
  by_cases hd : Disjoint A.toFramedLink.image G.1.image
  · have hd' : Disjoint A'.toFramedLink.image G.1.image := him ▸ hd
    rw [valueWithLoops_of_disjoint hd, valueWithLoops_of_disjoint hd']
    refine Finset.sum_congr rfl fun f _ => congrArg (_ * ·) (value_eq_of_isIsotopic ?_)
    exact withLoops_isIsotopic_of_framings G A _ hw (fun i =>
      SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq (L := A.toLink) A.isFraming hw i
        (hn' i).symm) _ hd hd'
  · simp only [valueWithLoops, dif_neg hd, dif_neg (him.symm ▸ hd :
      ¬ Disjoint A'.toFramedLink.image G.1.image)]

end RibbonValue

end Canon

end
