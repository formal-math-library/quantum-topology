/-
From a map of corners to the universal covering space of a triangulated surface, with its cusps.
-/
import Canon.Lemmas.FareySet.DualTree
import Canon.Lemmas.FareySet.LiftedCover

/-!
# The universal covering space given by a map of corners

Let `label` give an index to some pairs of points of a cyclically ordered set `C` on which a
group `G` acts, with the laws of an ideal triangulation, let `T₀` be an ideal triangulation of a
space `S`, and let `π` be a map from the corners of the lifted faces onto the corners of the
faces of `T₀` which respects the indices of the first sides and the order of the corners of a
face, two corners having the same image exactly when they are translates of each other.

The corners then contain a lift of every face of `T₀`, and the space glued from the translates
of these lifts is the universal covering space of `S`: its projection to `S` is the quotient map
of the free and properly discontinuous action of `G`, its cusps are the points of `C`
(`FareySet.IdealTriangulation.exists_cover_of_corner_map`), and it is simply connected
(`FareySet.simplyConnectedSpace_liftedSide`).

## Main statements

* `FareySet.IdealTriangulation.exists_universalCover_of_corner_map`: a map of corners gives a
  simply connected space with an action of `G`, a quotient covering map to `S`, the filters of
  the neighbourhoods of the cusps, and continuous lifts of the faces which tend to the cusps.
-/

open Surface Surface.IdealRealization Filter Topology

namespace FareySet

namespace IdealTriangulation

universe u

variable {G : Type u} {C ι : Type*} [Group G] [MulAction G C] [CircularOrder C]
  [IsFareyAction G C] {label : Sym2 C → Option ι}

/-- **The universal covering space, with its cusps.**  Let the labelling `label` of pairs of
cusps have the laws of an ideal triangulation, and let `π` map its corners onto the corners of
the faces of an ideal triangulation `T₀` of a space `S` with the four properties of a lift.
Then there are a simply connected space `E` with an action of `G`, a map `p : E → S` and a
filter `cusp c` on `E` for every cusp `c`, such that:

* `p` is the quotient map of the action, every point having a neighbourhood that the elements
  other than the identity move off itself (`p` is the universal covering map of `S`, and `G` is
  its group of deck transformations);
* the filters `cusp c` are proper and pairwise disjoint, `g • cusp c = cusp (g • c)`, and `p`
  leaves every compact subset of `S` along each of them; conversely every proper filter with a
  basis of connected sets along which `p` leaves every compact subset of `S` is finer than some
  `cusp c`;
* every filter `cusp c` has a basis of connected sets, and a continuous injective map of `E` to
  the open unit disc runs into a point of the unit circle along each `cusp c`, three cusps being
  in strict cyclic order exactly when their points are;
* every corner `(v, x, y)` of the labelling, which `π` sends to the vertex `k` of the face `f`,
  has a continuous lift through `p` of the characteristic map of `f` which tends to `cusp v`,
  `cusp x`, `cusp y` as the barycentric coordinate at the vertex `k`, `k + 1`, `k + 2` tends to
  `1`. -/
theorem exists_universalCover_of_corner_map
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c)
    {S : Type*} [TopologicalSpace S] {n : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3)
    (h1 : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2))
    (h2 : ∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1))
    (h3 : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c)
    (h4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : SimplyConnectedSpace E) (_ : MulAction G E)
      (p : E → S) (cusp : C → Filter E),
      IsQuotientCoveringMap p G ∧
      (∀ c : C, (cusp c).NeBot) ∧
      (∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d)) ∧
      (∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c)) ∧
      (∀ c : C, Tendsto p (cusp c) (cocompact S)) ∧
      (∀ l : Filter E, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
        Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c) ∧
      (∀ c : C, ∀ A ∈ cusp c, ∃ B ∈ cusp c, B ⊆ A ∧ IsPreconnected B) ∧
      (∃ (d : E → ℂ) (θ : C → Real.Angle), Continuous d ∧ Function.Injective d ∧
        (∀ e, ‖d e‖ < 1) ∧ (∀ c : C, Tendsto d (cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
        ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) ∧
      ∀ v x y : C, IsCorner label v x y →
        ∃ L : idealTriangle → E, Continuous L ∧
          (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
          Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 1))
            (cusp v) ∧
          Tendsto L
            (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 1))
            (cusp x) ∧
          Tendsto L
            (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 1))
            (cusp y) := by
  obtain ⟨c0, hcorner, huniq, p, cusp, hp, rest⟩ := exists_cover_of_corner_map label_smul
    exists_smul_eq label_eq_none_of_isDiag not_crosses finite_crosses exists_crosses exists_three
    T₀ π h1 h2 h3 h4
  have hne : Nonempty (Fin n) := by
    obtain ⟨v, x, y, hvxy, -⟩ := exists_isCorner_of_cusp not_crosses finite_crosses
      exists_crosses exists_three exists_three.choose
    exact ⟨(π (v, x, y)).1⟩
  exact ⟨IdealRealization (liftedSide G c0), inferInstance,
    simplyConnectedSpace_liftedSide label_eq_none_of_isDiag not_crosses finite_crosses
      exists_crosses (fun g f => isCorner_smul label_smul g (hcorner f)) huniq,
    inferInstance, p, cusp, hp, rest⟩

end IdealTriangulation

end FareySet
