/-
The collar obstruction to orienting a bordism.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Unoriented.Bend
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.ProdSum

/-!
# The collar obstruction to orienting a bordism

An unoriented bordism between the manifolds under two closed oriented manifolds need not be the
bordism under an oriented one, even when its manifold is orientable: the collars of an oriented
bordism preserve orientation, and this constrains the ends.  If the manifold of the bordism is
connected and, for some orientation of it, the incoming collar preserves orientation at one
boundary point and reverses it at another, then no orientation makes it an oriented bordism
between the given oriented ends.

## Main results

* `BordismB.not_equiv_forget_of_preservesAt_of_preservesAt_neg`: the collar obstruction.
* `Manifold.Orientation.preservesAt_elimCollar_inl`,
  `Manifold.Orientation.preservesAt_elimCollar_inr`: the collar of a disjoint union made of two
  collars preserves orientation at a point of a summand when the collar of that summand does.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

namespace Orientation

universe u v w

variable {E H E₁ H₁ E₂ H₂ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
  {J : ModelWithCorners ℝ E₁ H₁} {P : Type w} [TopologicalSpace P] [ChartedSpace H₁ P]
  [IsManifold J 1 P] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {K : ModelWithCorners ℝ E₂ H₂} {A : Type w} [TopologicalSpace A] [ChartedSpace H₂ A]
  [IsManifold K 1 A] {oP : Orientation J P} {o : Orientation I M} {o' : Orientation I M'}
  {oA : Orientation K A} {f : P × M → A} {g : P × M' → A}

/-- The map `P × (M ⊕ M') → A` made of `f` and `g` preserves orientation at a point over the
left summand as soon as `f` preserves orientation there. -/
theorem preservesAt_elimCollar_inl {p : P} {x : M} (hf : (oP.prod o).PreservesAt oA f (p, x)) :
    (oP.prod (o.sum o')).PreservesAt oA (elimCollar f g) (p, Sum.inl x) := by
  obtain ⟨B, hB, h'⟩ := hf
  exact ⟨B, fun v => by rw [← mfderiv_comp_prodMap_id_inl]; exact hB v, h'⟩

/-- The map `P × (M ⊕ M') → A` made of `f` and `g` preserves orientation at a point over the
right summand as soon as `g` preserves orientation there. -/
theorem preservesAt_elimCollar_inr {p : P} {x : M'} (hg : (oP.prod o').PreservesAt oA g (p, x)) :
    (oP.prod (o.sum o')).PreservesAt oA (elimCollar f g) (p, Sum.inr x) := by
  obtain ⟨B, hB, h'⟩ := hg
  exact ⟨B, fun v => by rw [← mfderiv_comp_prodMap_id_inr]; exact hB v, h'⟩

end Orientation

end Manifold

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- **The collar obstruction.**  Let `V` be an unoriented bordism between the manifolds under
the closed oriented manifolds `M` and `N`, with connected manifold, and let `o₀` be an
orientation of it.  If the incoming collar of `V` preserves orientation at a boundary point `p`
and reverses it at a boundary point `q`, then `V` is not equivalent to the bordism under any
oriented bordism from `M` to `N`. -/
theorem not_equiv_forget_of_preservesAt_of_preservesAt_neg
    (V : Unoriented.BordismB M.forget N.forget) [PreconnectedSpace V.carrier]
    (o₀ : Manifold.Orientation (𝓡∂ (m + 1)) V.carrier)
    {p q : EuclideanHalfSpace 1 × M.carrier} (hp0 : p.1.1 0 = 0) (hq0 : q.1.1 0 = 0)
    (hp : (halfLine.prod M.orientation).PreservesAt o₀ V.inCollar p)
    (hq : (halfLine.prod M.orientation).PreservesAt (-o₀) V.inCollar q) (W : BordismB M N) :
    ¬ V.Equiv W.forget := by
  rintro ⟨ψ, ⟨ε, hε, hin⟩, -⟩
  have hψd : ∀ z, MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ψ z := fun z =>
    (ψ.contMDiff z).mdifferentiableAt (by simp)
  have key : ∀ (r : EuclideanHalfSpace 1 × M.carrier), r.1.1 0 = 0 →
      ∀ o₁ : Manifold.Orientation (𝓡∂ (m + 1)) V.carrier,
        (halfLine.prod M.orientation).PreservesAt o₁ V.inCollar r →
          o₁.PreservesAt W.orientation ψ (V.inCollar r) := by
    intro r hr o₁ h₁
    have hopen : IsOpen {s : EuclideanHalfSpace 1 × M.carrier | s.1.1 0 < ε} := by
      have hc : Continuous fun s : EuclideanHalfSpace 1 × M.carrier => s.1.1 0 := by fun_prop
      exact isOpen_lt hc continuous_const
    have heq : W.inCollar =ᶠ[𝓝 r] ψ ∘ V.inCollar := by
      filter_upwards [hopen.mem_nhds (show r.1.1 0 < ε by rw [hr]; exact hε)] with s hs
      exact (hin s hs).symm
    have hcomp := (W.preserves_inCollar r).congr_of_eventuallyEq heq
    exact h₁.of_comp_right hcomp (hψd _)
      ((V.isLocalDiffeomorph_inCollar r).contMDiffAt.mdifferentiableAt (by simp))
  have h1 := key p hp0 o₀ hp
  have h2 : o₀.PreservesAt (-W.orientation) ψ (V.inCollar q) := (key q hq0 (-o₀) hq).of_neg_left
  have h3 : o₀.PreservesAt W.orientation ψ (V.inCollar q) :=
    h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun z _ => ψ.isLocalDiffeomorph z) (Set.mem_univ _) (Set.mem_univ _)
  exact h3.not_neg h2

end BordismB
