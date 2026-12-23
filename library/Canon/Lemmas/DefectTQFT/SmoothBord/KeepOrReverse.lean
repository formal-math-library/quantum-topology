/-
Homeomorphisms of connected triangulated manifolds keep the orientation or reverse it.
-/
import Canon.Lemmas.DefectTQFT.Bord.TopIsoOfEqOn
import Canon.Lemmas.DefectTQFT.SmoothBord.ManifoldCharts

/-!
# Homeomorphisms of connected manifolds

A homeomorphism of connected oriented manifolds keeps the orientation or reverses it.

## Main result

* `DefectTQFT.StratifiedComplex.isTopIso_or_isTopIso_reverse`
-/

open Set Filter Topology SignedModel OrientedStratified MaximalAtlas
open scoped Manifold

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {P Q : StratifiedComplex (bulkLabels.{u} n) 0}

/-- A complex without decoration is all of its greatest stratum. -/
theorem isPart_id (P : StratifiedComplex (bulkLabels.{u} n) 0) : P.IsPart (n + 0) id := by
  have h (x : P.Space) : x ∈ P.indexSet n := by
    obtain ⟨⟨_, ⟨⟨⟩, rfl⟩⟩, h⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
    exact ⟨_, h, Fin.val_last n⟩
  have ho : IsOpen (P.indexSet n) := eq_univ_of_forall h ▸ isOpen_univ
  exact ⟨h, .of_comp _ ho.isOpenEmbedding_subtypeVal .id⟩

/-- A plain manifold has oriented charts. -/
theorem exists_isOriented_id (hn : 0 < n)
    (hP : ∀ v ∈ P.vertices, IsModelledAt (DefectData.closed.{u} n).adjacency P v) (x : P.Space) :
    ∃ e : OpenPartialHomeomorph P.Space (SignedModel (fullSpace n)),
      x ∈ e.source ∧ P.IsOriented id e := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  obtain ⟨k, hk, e, he, ho⟩ := exists_isOriented
    (hP v (mem_vertices_of_mem x.2.2.2.1 hv)) (w := ⟨x, P.isPart_id.mem_indexSet x⟩)
    ((x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 hv))
  obtain rfl : k = n := hk
  have : Nonempty P.Space := ⟨x⟩
  exact ⟨P.isPart_id.isOpenEmbedding.toOpenPartialHomeomorph _ ≫ₕ e, ⟨trivial, he⟩,
    ho.comp_isOpenEmbedding P.isPart_id.isOpenEmbedding⟩

/-- **A homeomorphism of connected manifolds** keeps the orientation or reverses it. -/
theorem isTopIso_or_isTopIso_reverse (hn : 0 < n)
    (hP : ∀ v ∈ P.vertices, IsModelledAt (DefectData.closed.{u} n).adjacency P v)
    (hQ : ∀ v ∈ Q.vertices, IsModelledAt (DefectData.closed.{u} n).adjacency Q v)
    [PreconnectedSpace P.Space] (g : P.Space ≃ₜ Q.Space) :
    IsTopIso g ∨ IsTopIso (Q := Q.reverse) g := by
  have hl : ∀ x, Q.labelAt (g x) = P.labelAt x := fun x => by
    obtain ⟨⟨_, ⟨⟨⟩, rfl⟩⟩, h⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
    obtain ⟨⟨_, ⟨⟨⟩, rfl⟩⟩, h'⟩ := Option.isSome_iff_exists.1 (g x).2.2.2.1
    exact h'.trans h.symm
  have hcard : ∀ {R : StratifiedComplex (bulkLabels.{u} n) 0} {k s}, s.card = k + 1 → R.IsTop s →
      k = n := fun {R k s} hs ⟨⟨_, ⟨⟨⟩, rfl⟩⟩, _, h⟩ => by simp at h; omega
  let a := orientedAtlas rfl P.isPart_id (exists_isOriented_id hn hP)
  let b := orientedAtlas rfl Q.isPart_id (exists_isOriented_id hn hQ)
  have ha : ∀ e ∈ a.charts, P.IsOriented id e := fun e he => (mem_orientedAtlas rfl _ _).1 he
  have hb : ∀ e ∈ b.charts, Q.IsOriented id e := fun e he => (mem_orientedAtlas rfl _ _).1 he
  have hT : IsClopen {z | a.IsIsoAt b g z} :=
    ⟨isClosed_iff_frequently.2 fun z hz => isIsoAt_of_frequently g.continuous g.injective hz,
      isOpen_iff_mem_nhds.2 fun z ⟨e, he, e', he', hz, h⟩ =>
        mem_of_superset (e.open_source.mem_nhds hz) fun y hy => ⟨e, he, e', he', hy, h⟩⟩
  rcases isClopen_iff.1 hT with h | h
  · refine .inr ⟨hl, fun {k s t} hs ht hsP htQ x hx hgx => ?_⟩
    obtain rfl := hcard hs hsP
    obtain ⟨e, -, he⟩ := hsP.exists_isOriented hs
    have hg := (hsP.isPart hs).comp g hl
    obtain ⟨U, f, hU, hxU, hc, hi, hf⟩ := hg.exists_injOn_simplexCoords (he ⟨x, hx⟩).1
      (by simp [fullSpace]) ht (by
        filter_upwards [hg.eventually_support_eq (z := ⟨x, hx⟩) (hgx.symm ▸ htQ)] with y hy
        exact hy.trans hgx)
    simp only [(he _).2] at hxU hf
    obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hc hi hxU
    have hf' : ∀ᶠ y in 𝓝 x, P.support y.1 = s →
        simplexCoords ht (g y).1 = f (simplexCoords hs y.1) := by
      rw [(IsInducing.subtypeVal (t := {x : P.Space | P.support x.1 = s})).nhds_eq_comap] at hf
      exact (eventually_comap.1 hf).mono fun y hy hys => hy ⟨y, hys⟩ rfl
    refine ⟨f, ?_, hf'⟩
    have hτ' : τ ≠ P.orient s * Q.orient t := fun hτ' => h.le (isIsoAt_of_hasLocalDegree ha hb
      g.continuous g.injective hs ht hsP htQ hx hgx (hτ' ▸ hτ) (by
        filter_upwards [hf', P.isPart_id.eventually_support_eq (z := x) (hx.symm ▸ hsP)]
          with y h1 h2 using h1 (h2.trans hx)))
    rwa [orient_reverse (isTop_reverse.1 htQ), mul_neg, ← Int.units_ne_iff_eq_neg.1 hτ']
  · refine .inl ⟨hl, fun {k s t} hs ht hsP htQ x hx hgx => ?_⟩
    obtain rfl := hcard hs hsP
    obtain ⟨e, he, hxe⟩ := a.exists_mem_source x
    exact exists_hasLocalDegree_of_isOriented P.isPart_id (ha e he)
      (isOriented_of_isIsoAt le_rfl he fun z _ =>
        ⟨Q.Space, inferInstance, b, id, g, hb, h.ge trivial, .rfl⟩) hxe hs ht hsP htQ hx hgx

end DefectTQFT.StratifiedComplex
