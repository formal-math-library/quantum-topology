/-
An ideal triangulation on the Farey set with the reversed cyclic order.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.FareySet.OrientationDichotomy
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The Farey set with the reversed cyclic order

The mirror image of an ideal triangulation of a surface reads the sides of every face in the
opposite order.  It lifts to the same pairs of cusps for the reversed cyclic order, so an ideal
triangulation on a Farey set gives one on the Farey set with the reversed order.

## Main results

* `FareySet.crosses_dual_iff`: linking does not depend on the direction of the cyclic order.
* `FareySet.IdealTriangulation.nonempty_dual`: the ideal triangulation for the reversed order.
-/

open Filter Topology
open scoped ComplexConjugate

namespace FareySet

/-- Pairs are linked for the reversed cyclic order when they are linked for the order. -/
theorem crosses_dual_iff {C : Type*} [CircularOrder C] {s t : Sym2 Cᵒᵈ} :
    Crosses s t ↔
      Crosses (Sym2.map OrderDual.ofDual s) (Sym2.map OrderDual.ofDual t) := by
  constructor
  · rintro ⟨a, b, c, d, rfl, rfl, h1, h2⟩
    exact ⟨b.ofDual, a.ofDual, c.ofDual, d.ofDual, Sym2.eq_swap, rfl, h1, h2⟩
  · rintro ⟨a, b, c, d, hs, ht, h1, h2⟩
    refine ⟨OrderDual.toDual b, OrderDual.toDual a, OrderDual.toDual c, OrderDual.toDual d, ?_, ?_,
      h1, h2⟩
    · refine Sym2.map.injective OrderDual.ofDual.injective ?_
      rw [hs]
      exact Sym2.eq_swap
    · exact Sym2.map.injective OrderDual.ofDual.injective ht

namespace IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- The reflection of the triangle sends the vertex `j` to the vertex `1 - j`. -/
theorem tendsto_mirror_vertexFilter (j : Fin 3) :
    Tendsto Surface.IdealTriangulation.mirror (vertexFilter j) (vertexFilter (1 - j)) := by
  have e : ∀ j : Fin 3, Equiv.swap (0 : Fin 3) 1 (1 - j) = j := by decide
  refine tendsto_comap_iff.2 ?_
  have : ((fun z : Surface.idealTriangle => (z : Fin 3 → ℝ) (1 - j)) ∘
      Surface.IdealTriangulation.mirror) = fun z : Surface.idealTriangle => (z : Fin 3 → ℝ) j := by
    funext z
    simp [e]
  rw [this]
  exact tendsto_comap

/-- An ideal triangulation on a Farey set gives one, with the same indices, on the Farey set with
the reversed cyclic order. -/
theorem nonempty_dual (T : IdealTriangulation G p cusp ι) :
    Nonempty (IdealTriangulation G p (fun c : Cᵒᵈ => cusp c.ofDual) ι) := by
  set d : Sym2 Cᵒᵈ → Sym2 C := Sym2.map OrderDual.ofDual with hd
  have hdi : Function.Injective d := Sym2.map.injective OrderDual.ofDual.injective
  have hds : Function.Surjective d := fun s => by
    refine ⟨Sym2.map OrderDual.toDual s, ?_⟩
    induction s using Sym2.ind with | h a b => rfl
  have hsmul : ∀ (g : G) (s : Sym2 Cᵒᵈ),
      d (Sym2.map (fun x => g • x) s) = Sym2.map (fun x => g • x) (d s) := fun g s => by
    induction s using Sym2.ind with | h a b => rfl
  refine ⟨{
    disjoint_cusp := fun a b h => T.disjoint_cusp _ _ fun e => h (OrderDual.ofDual.injective e)
    cusp_neBot := fun c => T.cusp_neBot _
    tendsto_cusp := fun c => T.tendsto_cusp _
    exists_isPreconnected_cusp := fun c => T.exists_isPreconnected_cusp _
    map_smul_cusp := fun g c => T.map_smul_cusp g _
    exists_le_cusp := fun F h1 h2 h3 =>
      (T.exists_le_cusp F h1 h2 h3).elim fun c hc => ⟨OrderDual.toDual c, hc⟩
    isQuotientCoveringMap := T.isQuotientCoveringMap
    exists_disc := ?_
    eq_one_of_smul_eq := fun g a b h ha hb => T.eq_one_of_smul_eq g a.ofDual b.ofDual
      (fun e => h (OrderDual.ofDual.injective e)) ha hb
    eq_one_of_pow_eq_one := T.eq_one_of_pow_eq_one
    btw_smul := fun g a b c h => T.btw_smul g _ _ _ h
    label := fun s => T.label (d s)
    label_smul := fun g s => (congrArg T.label (hsmul g s)).trans (T.label_smul g _)
    exists_smul_eq := fun s t i hs ht => by
      obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hs ht
      exact ⟨g, hdi ((hsmul g s).trans hg)⟩
    exists_label_eq := fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      obtain ⟨t, rfl⟩ := hds s
      exact ⟨t, hs⟩
    label_eq_none_of_isDiag := fun s hs => T.label_eq_none_of_isDiag _ (by
      induction s using Sym2.ind with | h a b => simpa [hd] using hs)
    not_crosses := fun s t hs ht h => T.not_crosses _ _ hs ht (crosses_dual_iff.1 h)
    finite_crosses := fun s => ((T.finite_crosses (d s)).preimage hdi.injOn).subset
      fun t ht => ⟨ht.1, crosses_dual_iff.1 ht.2⟩
    exists_crosses := fun s hs hn => ?_
    exists_three := T.exists_three
    exists_surface := ?_ }⟩
  · obtain ⟨h, θ, hc, hi, hlt, hlim, hθ⟩ := T.exists_disc
    refine ⟨fun e => conj (h e), fun c => -θ c.ofDual, Complex.continuous_conj.comp hc,
      fun a b hab => hi ((starRingEnd ℂ).injective hab),
      fun e => (RCLike.norm_conj _).trans_lt (hlt e), fun c => ?_, fun a b c => ?_⟩
    · rw [Real.Angle.toCircle_neg, Circle.coe_inv_eq_conj]
      exact (Complex.continuous_conj.tendsto _).comp (hlim _)
    · rw [sbtw_neg_angle]
      exact hθ _ _ _
  · obtain ⟨t, ht, hct⟩ := T.exists_crosses (d s) (fun e => hs (by
      induction s using Sym2.ind with | h a b => simpa [hd] using e)) hn
    obtain ⟨t, rfl⟩ := hds t
    exact ⟨t, ht, crosses_dual_iff.2 hct⟩
  · obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
    set π' : Cᵒᵈ × Cᵒᵈ × Cᵒᵈ → Fin n × Fin 3 := fun t =>
      ((π (t.1.ofDual, t.2.2.ofDual, t.2.1.ofDual)).1,
        1 - (π (t.1.ofDual, t.2.2.ofDual, t.2.1.ofDual)).2) with hπ'
    have hcor : ∀ v x y : Cᵒᵈ, IsCorner (fun s => T.label (d s)) v x y →
        IsCorner T.label v.ofDual y.ofDual x.ofDual := fun v x y ⟨h, e1, e2, e3⟩ =>
      ⟨(show sbtw y.ofDual x.ofDual v.ofDual from h).cyclic_right, by rwa [Sym2.eq_swap],
        by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩
    have hrot : ∀ v x y : C, IsCorner T.label v x y →
        π (y, v, x) = ((π (v, x, y)).1, (π (v, x, y)).2 + 2) := fun v x y h => by
      have hh : IsCorner T.label x y v := ⟨h.1.cyclic_left, h.2.2.1, h.2.2.2, h.2.1⟩
      rw [h2 x y v hh, h2 v x y h, add_assoc]
      rfl
    refine ⟨n, T₀.mirrored, π', fun v x y h => ?_, fun v x y h => ?_, fun c => ?_,
      fun v x y v' x' y' h h' => ?_, fun v x y h => ?_⟩
    · have hc := hcor v x y h
      have hc' : IsCorner T.label x.ofDual v.ofDual y.ofDual :=
        ⟨hc.1.cyclic_right, hc.2.2.2, hc.2.1, hc.2.2.1⟩
      show T.label s(v.ofDual, x.ofDual) = _
      rw [Sym2.eq_swap, h1 _ _ _ hc', hrot _ _ _ hc]
      have e : ∀ k : Fin 3, -(1 - k) = k + 2 := by decide
      simp [hπ', e]
    · have hc := hcor v x y h
      have e : ∀ k : Fin 3, 1 - (k + 2) = 1 - k + 1 := by decide
      simp [hπ', hrot _ _ _ hc, e]
    · obtain ⟨v, y, x, h, hp⟩ := h3 (c.1, 1 - c.2)
      refine ⟨OrderDual.toDual v, OrderDual.toDual x, OrderDual.toDual y,
        ⟨h.1.cyclic_left, ?_, ?_, ?_⟩, ?_⟩
      · show (T.label s(v, x)).isSome = true
        rw [Sym2.eq_swap]; exact h.2.2.2
      · show (T.label s(x, y)).isSome = true
        rw [Sym2.eq_swap]; exact h.2.2.1
      · show (T.label s(y, v)).isSome = true
        rw [Sym2.eq_swap]; exact h.2.1
      · simp [hπ', hp]
    · have e : ∀ k l : Fin 3, 1 - k = 1 - l → k = l := by decide
      refine (show π' (v, x, y) = π' (v', x', y') ↔ π (v.ofDual, y.ofDual, x.ofDual) =
        π (v'.ofDual, y'.ofDual, x'.ofDual) from ⟨fun hh => Prod.ext (Prod.ext_iff.1 hh).1
          (e _ _ (Prod.ext_iff.1 hh).2), fun hh => by simp [hπ', hh]⟩).trans
        ((h4 _ _ _ _ _ _ (hcor v x y h) (hcor v' x' y' h')).trans ?_)
      simp only [Prod.smul_mk, Prod.mk.injEq]
      exact exists_congr fun g => ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩
    · have hc := hcor v x y h
      obtain ⟨L, hLc, hLp, hv, hy, hx⟩ := h5 _ _ _ hc
      have e1 : ∀ k : Fin 3, 1 - (1 - k + 1) = k + 2 := by decide
      have e2 : ∀ k : Fin 3, 1 - (1 - k + 2) = k + 1 := by decide
      have e0 : ∀ k : Fin 3, 1 - (1 - k) = k := by decide
      refine ⟨fun z => L (Surface.IdealTriangulation.mirror z),
        hLc.comp Surface.IdealTriangulation.mirror.continuous, fun z => ?_, ?_, ?_, ?_⟩
      · rw [Surface.IdealTriangulation.mirrored_faceMap, hLp]
      · refine hv.comp ?_
        have := tendsto_mirror_vertexFilter
          (1 - (π (v.ofDual, y.ofDual, x.ofDual)).2)
        rwa [e0] at this
      · refine hx.comp ?_
        have := tendsto_mirror_vertexFilter
          (1 - (π (v.ofDual, y.ofDual, x.ofDual)).2 + 1)
        rwa [e1] at this
      · refine hy.comp ?_
        have := tendsto_mirror_vertexFilter
          (1 - (π (v.ofDual, y.ofDual, x.ofDual)).2 + 2)
        rwa [e2] at this

end IdealTriangulation

end FareySet
