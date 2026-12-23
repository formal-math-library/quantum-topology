/-
The covering space of the surface under a lifted triangulation, with its cusps.
-/
import Canon.Lemmas.FareySet.LiftedCusp
import Canon.Lemmas.FareySet.LiftedDisc
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The covering space of the surface under a lifted triangulation

Let `label` give an index to some pairs of points of a cyclically ordered set `C` on which a
group `G` acts, with the laws of an ideal triangulation, and let the corners of the lifted faces
map onto the corners of the faces of an ideal triangulation `T₀` of a space `S`, two corners
having the same image exactly when they are translates of each other.  This file assembles the
covering space of `S` which this describes: the space glued from the lifted faces, with the
action of `G`, its projection to `S`, the neighbourhoods of its cusps, and the lifts of the
faces of `T₀`.

## Main statement

* `FareySet.IdealTriangulation.exists_cover_of_corner_map`: there is a lift `c0 f` of every face
  of `T₀` such that the space glued from the translates `g • c0 f` has a projection to `S` which
  is a quotient covering map for the action of `G`, and a family of filters indexed by the cusps
  which are proper, pairwise disjoint, permuted by `G` as the cusps are, and along which the
  projection leaves every compact set, every end of the glued space over a puncture being one
  of them; each of these filters has a basis of connected sets, and the glued space is drawn in
  the open unit disc with the cusps on the unit circle in their cyclic order; every corner of
  the labelling has a continuous lift of the characteristic map of its face which tends to the
  three cusps of the corner at the three vertices of the triangle.
-/

open Surface Surface.IdealRealization Filter Topology

namespace FareySet

namespace IdealTriangulation

variable {G C ι : Type*} [Group G] [MulAction G C] [CircularOrder C] [IsFareyAction G C]
  {label : Sym2 C → Option ι}

/-- **The covering space under a lifted triangulation.**  Let the labelling `label` of pairs of
cusps have the laws of an ideal triangulation, and let `π` map its corners onto the corners of
the faces of an ideal triangulation `T₀` of a space `S` with the four properties of a lift.
Then there is a lift `c0 f` of every face `f`, a corner of the labelling, such that every corner
is the corner at the vertex `k` of the translate `g • c0 f` for exactly one `(g, f, k)`, and such
that the space `E` glued from these translates has:

* a projection `p : E → S` which is the quotient map of the action of `G` by translation of the
  triangles, every point having a neighbourhood that the elements other than the identity move
  off itself;
* for every cusp `c` a proper filter `cusp c` on `E`, these filters being pairwise disjoint,
  with `g • cusp c = cusp (g • c)`, and `p` leaving every compact subset of `S` along each of
  them; conversely every proper filter on `E` with a basis of connected sets along which `p`
  leaves every compact subset of `S` is finer than some `cusp c`;
* a basis of connected sets for every filter `cusp c`, and a continuous injective map of `E` to
  the open unit disc that runs into a point of the unit circle along each `cusp c`, three cusps
  being in strict cyclic order exactly when their points are;
* for every corner `(v, x, y)`, which `π` sends to the vertex `k` of the face `f`, a continuous
  lift through `p` of the characteristic map of `f` which tends to `cusp v`, `cusp x`, `cusp y`
  as the barycentric coordinate at the vertex `k`, `k + 1`, `k + 2` tends to `1`. -/
theorem exists_cover_of_corner_map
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
    ∃ c0 : Fin n → C × C × C,
      (∀ f, IsCorner label (c0 f).1 (c0 f).2.1 (c0 f).2.2) ∧
      (∀ v x y : C, IsCorner label v x y →
        ∃! q : G × Fin n × Fin 3, cornerAt (q.1 • c0 q.2.1) q.2.2 = (v, x, y)) ∧
      ∃ (p : IdealRealization (liftedSide G c0) → S)
        (cusp : C → Filter (IdealRealization (liftedSide G c0))),
        IsQuotientCoveringMap p G ∧
        (∀ c : C, (cusp c).NeBot) ∧
        (∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d)) ∧
        (∀ (g : G) (c : C),
          map (fun e : IdealRealization (liftedSide G c0) => g • e) (cusp c) = cusp (g • c)) ∧
        (∀ c : C, Tendsto p (cusp c) (cocompact S)) ∧
        (∀ l : Filter (IdealRealization (liftedSide G c0)), l.NeBot →
          (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) → Tendsto p l (cocompact S) →
          ∃ c : C, l ≤ cusp c) ∧
        (∀ c : C, ∀ A ∈ cusp c, ∃ B ∈ cusp c, B ⊆ A ∧ IsPreconnected B) ∧
        (∃ (d : IdealRealization (liftedSide G c0) → ℂ) (θ : C → Real.Angle), Continuous d ∧
          Function.Injective d ∧ (∀ e, ‖d e‖ < 1) ∧
          (∀ c : C, Tendsto d (cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
          ∀ a b c : C, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) ∧
        ∀ v x y : C, IsCorner label v x y →
          ∃ L : idealTriangle → IdealRealization (liftedSide G c0), Continuous L ∧
            (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
            Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 1))
              (cusp v) ∧
            Tendsto L
              (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 1))
              (cusp x) ∧
            Tendsto L
              (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 1))
              (cusp y) := by
  obtain ⟨c0, hcorner, hat, hside, huniq⟩ := exists_section_of_corner_map (G := G) π h1 h2 h3 h4
  have hsec : IsFaceSection G label c0 :=
    { label_smul := label_smul
      not_crosses := not_crosses
      isCorner := hcorner
      injective := fun g g' f f' k k' e => by
        have hc : IsCorner label (cornerAt (g • c0 f) k).1 (cornerAt (g • c0 f) k).2.1
            (cornerAt (g • c0 f) k).2.2 :=
          isCorner_cornerAt (p := g • c0 f) (isCorner_smul label_smul g (hcorner f)) k
        obtain ⟨q, -, hq⟩ := huniq _ _ _ hc
        have e1 := hq (g, f, k) rfl
        have e2 := hq (g', f', k') e.symm
        have e3 : (g, f, k) = (g', f', k') := e1.trans e2.symm
        simp only [Prod.mk.injEq] at e3
        exact e3 }
  have hcov : IsTranslateCover T₀.side (liftedSide G c0) :=
    isTranslateCover_liftedSide label_smul exists_smul_eq label_eq_none_of_isDiag hside
  have hV := hsec.isVertexLabelling
  have hproj : ∀ (q : G × Fin n) (x : idealTriangle), ∃ f : Fin n,
      hcov.proj (IdealRealization.mk (liftedSide G c0) q x) = IdealRealization.mk T₀.side f x :=
    fun q _ => ⟨q.2, rfl⟩
  have hsurj : ∀ v x y : C, IsCorner label v x y →
      ∃ (q : G × Fin n) (k : Fin 3), cornerAt (q.1 • c0 q.2) k = (v, x, y) := by
    intro v x y hvxy
    obtain ⟨⟨g, f, k⟩, hq, -⟩ := huniq v x y hvxy
    exact ⟨(g, f), k, hq⟩
  refine ⟨c0, hcorner, huniq, T₀.toHomeomorph ∘ hcov.proj, hV.cusp,
    (hcov.isQuotientCoveringMap (smul_mk_liftedSide c0) T₀.sideLeTwo).homeomorph_comp
      T₀.toHomeomorph, fun c => ?_, fun c d hcd => hV.disjoint_cusp hcd,
    fun g c => hsec.map_smul_cusp g c,
    fun c => T₀.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp
      (hV.tendsto_cusp hproj c), fun l hl hconn hlim => ?_,
    hsec.exists_isPreconnected_mem_cusp finite_crosses exists_crosses hsurj,
    hsec.exists_disc label_eq_none_of_isDiag finite_crosses exists_crosses exists_three hsurj,
    fun v x y hvxy => ?_⟩
  · obtain ⟨v, x, y, hvxy, hc⟩ := exists_isCorner_of_cusp not_crosses finite_crosses
      exists_crosses exists_three c
    obtain ⟨⟨g, f, k⟩, hq, -⟩ := huniq v x y hvxy
    simp only at hq
    refine hV.cusp_neBot ?_
    rcases hc with rfl | rfl | rfl
    · exact ⟨(g, f), k, congrArg Prod.fst hq⟩
    · exact ⟨(g, f), k + 1, congrArg (fun q : C × C × C => q.2.1) hq⟩
    · exact ⟨(g, f), k + 2, congrArg (fun q : C × C × C => q.2.2) hq⟩
  · refine hV.exists_le_cusp hproj hconn ?_
    have hcomp := T₀.toHomeomorph.symm.isClosedEmbedding.tendsto_cocompact.comp hlim
    have e : (T₀.toHomeomorph.symm ∘ T₀.toHomeomorph ∘ hcov.proj) = hcov.proj := by
      funext z
      simp
    rwa [e] at hcomp
  · obtain ⟨⟨g, f, k⟩, hq, -⟩ := huniq v x y hvxy
    simp only at hq
    have hπ : π (v, x, y) = (f, k) := by
      rw [← hat f k]
      refine ((h4 _ _ _ v x y (isCorner_cornerAt (hcorner f) k) hvxy).2 ⟨g, ?_⟩).symm
      rw [← cornerAt_smul]
      exact hq
    rw [hπ]
    exact ⟨IdealRealization.mk (liftedSide G c0) (g, f), continuous_mk _ _, fun z => rfl,
      hV.tendsto_mk_cusp (f := (g, f)) (congrArg Prod.fst hq),
      hV.tendsto_mk_cusp (f := (g, f)) (congrArg (fun q : C × C × C => q.2.1) hq),
      hV.tendsto_mk_cusp (f := (g, f)) (congrArg (fun q : C × C × C => q.2.2) hq)⟩

end IdealTriangulation

end FareySet
