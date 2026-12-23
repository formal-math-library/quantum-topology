/-
The maps of the diagrams of moving strands.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Graphs
import Canon.Lasagna.SphereProduct.Proofs.Shapes.LayerDiagrams
import Canon.Lemmas.Lasagna.CableBraid.Reduction.MixedLoops

/-!
# Maps of moving strands

The diagram of strands that move as a pure braid over the radii from `1/2` has in every bidegree
the map of the class of the braid, so it is injective.

## Main results

* `Lasagna.Theory.totalMap_strands_apply`: the map.
* `Lasagna.Theory.injective_totalMap_strands`: it is injective.
* `Lasagna.IsBraidPath.mk_comp_time`: a braid run with another time has the same class.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {γ : Strand k → ℝ → ℂ}

/-- **The map of moving strands** is that of the class of the braid. -/
theorem Theory.totalMap_strands_apply (A : Theory.{v} R N)
    (h : IsBraidPath (1 : CablePerm k) γ)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : E.surface.HasShape T (Shape.strands k γ (Icc (1 / 2) 1))) (d : ℤ × ℤ)
    (x : A.space (cable T k) d) :
    A.totalMap E (DirectSum.of (fun p => A.space (cable T k) p) d x) =
      DirectSum.of (fun p => A.space (cable T k) p) d
        (A.classMap T (Path.Homotopic.Quotient.mk h.toPath) d x) := by
  rw [Theory.totalMap_of]
  exact Theory.diagramValue_eq_classMap h rfl
    (Shape.isBraid_of_hasShape T ⟨1, γ, h⟩ hb hS).isBraidDiagram d x

/-- **Moving strands are injective.** -/
theorem Theory.injective_totalMap_strands (A : Theory.{v} R N)
    (h : IsBraidPath (1 : CablePerm k) γ)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hS : E.surface.HasShape T (Shape.strands k γ (Icc (1 / 2) 1))) :
    Function.Injective (A.totalMap E) := by
  obtain ⟨γ', h', hq⟩ :=
    exists_isBraidPath_mk_eq (Path.Homotopic.Quotient.mk h.toPath).symm
  obtain ⟨E', hb', hS'⟩ := Shape.exists_strandDiagram T ⟨by norm_num, by norm_num⟩ γ' h'.1
    (Equiv.refl _) (fun _ => ⟨rfl, rfl⟩) (fun a => (h'.2.1 a).1)
    (fun a => (h'.2.1 a).2.trans (congrArg _ (CablePerm.onStrands_one a))) h'.2.2.2
  refine Function.LeftInverse.injective (g := A.totalMap E') fun v => ?_
  rw [← LinearMap.comp_apply]
  suffices A.totalMap E' ∘ₗ A.totalMap E = LinearMap.id by rw [this, LinearMap.id_apply]
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.id_apply,
    A.totalMap_strands_apply h hb hS, A.totalMap_strands_apply h' hb' hS', hq]
  rw [← LinearMap.comp_apply, ← Theory.classMap_loop_trans, Path.Homotopic.Quotient.trans_symm,
    Theory.classMap_refl, LinearMap.id_apply]

/-- A braid run with another time has the same class. -/
theorem IsBraidPath.mk_comp_time {σ : CablePerm k} (h : IsBraidPath σ γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hmem : ∀ r, φ r ∈ Icc (1 / 2 : ℝ) 1) (h0 : φ (1 / 2) = 1 / 2)
    (h1 : φ 1 = 1) :
    ∃ h' : IsBraidPath σ fun a r => γ a (φ r),
      Path.Homotopic.Quotient.mk h'.toPath = Path.Homotopic.Quotient.mk h.toPath := by
  have h' : IsBraidPath σ fun a r => γ a (φ r) := isBraidPath_of_mem
    (fun a => (h.1 a).comp hφ) (fun a => ⟨by rw [h0, (h.2.1 a).1], by rw [h1, (h.2.1 a).2]⟩)
    fun r _ => h.mem_strandConfigurations (hmem r)
  refine ⟨h', ?_⟩
  let g : unitInterval → unitInterval := fun u => ⟨2 * φ ((1 + u) / 2) - 1,
    by linarith [(hmem (((1 : ℝ) + u) / 2)).1], by linarith [(hmem (((1 : ℝ) + u) / 2)).2]⟩
  have hg : Continuous g := Continuous.subtype_mk ((continuous_const.mul (hφ.continuous.comp
    ((continuous_const.add continuous_subtype_val).div_const 2))).sub continuous_const) _
  have g0 : g 0 = 0 := Subtype.ext (by
    show 2 * φ ((1 + (0 : ℝ)) / 2) - 1 = 0
    rw [add_zero, h0]; norm_num)
  have g1 : g 1 = 1 := Subtype.ext (by
    show 2 * φ ((1 + (1 : ℝ)) / 2) - 1 = 1
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, h1]; norm_num)
  rw [show h'.toPath = h.toPath.reparam g hg g0 g1 from Path.ext (funext fun u => Subtype.ext
    (funext fun a => by
      show γ a (φ ((1 + u) / 2)) = γ a ((1 + (2 * φ ((1 + u) / 2) - 1)) / 2)
      ring_nf))]
  exact (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ _ hg g0 g1⟩).symm

end Lasagna

end
