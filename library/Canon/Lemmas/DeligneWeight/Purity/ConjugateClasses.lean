/-
Conjugation of the cohomology of a graded piece, computed on other complexes.
-/
import Canon.Lemmas.DeligneWeight.Algebra.Hodge

/-!
# Conjugate classes

The complex conjugation of the cohomology of a variety acts on the weight spectral sequence of its
logarithmic forms, through the complex of the truncated smooth forms.  On a graded piece it can also
be computed on the forms that are the residues.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv.conjugation f g c`: the automorphism of
  the spectral sequence of `K` that the automorphism `c` of `L` gives, along quasi-isomorphisms `f`
  and `g` from a third complex to `K` and `L`.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv.mem_rel_conjugation_iff`: the conjugate
  classes of a graded piece have conjugate residues.
-/

namespace FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇

variable {K : FilteredComplex.{u₁}} {L : FilteredComplex.{u₂}} {M : FilteredComplex.{u₃}}
  {f : Hom M K} {g : Hom M L} {c : Hom L L} {n m : ℤ}

/-- The **automorphism of the spectral sequence** of `K` that the automorphism `c` of `L` gives,
along quasi-isomorphisms from `M` to both. -/
def conjugation (hf : f.IsQuasiIso) (hg : g.IsQuasiIso) (hc : c.IsQuasiIso) : SpectralEquiv K K :=
  ((ofHom f hf).symm.trans (ofHom g hg)).trans
    ((ofHom c hc).trans ((ofHom g hg).symm.trans (ofHom f hf)))

variable {hf : f.IsQuasiIso} {hg : g.IsQuasiIso} {hc : c.IsQuasiIso}

/-- Two classes correspond to each other if they come from classes of `M` that do so in `L`. -/
theorem mem_rel_conjugation {x y : K} : (x, y) ∈ (conjugation hf hg hc).rel n m ↔
    ∃ u ∈ M.cocycles n m (m - 1), ∃ v ∈ M.cocycles n m (m - 1),
      x - f u ∈ K.coboundaries n m (m - 1) ∧ y - f v ∈ K.coboundaries n m (m - 1) ∧
        g v - c (g u) ∈ L.coboundaries n m (m - 1) := by
  constructor
  · rintro ⟨s, ⟨u, hxu, hus⟩, t, hst, v, hvt, hvy⟩
    obtain ⟨hu, hxu⟩ := mem_graph.1 hxu
    obtain ⟨hv, hvy⟩ := mem_graph.1 hvy
    refine ⟨u, hu, v, hv, hxu, hvy, ?_⟩
    have := sub_mem (add_mem (mem_graph.1 hst).2 (c.map_mem_coboundaries (mem_graph.1 hus).2))
      (mem_graph.1 hvt).2
    convert this using 1
    rw [map_sub]
    abel
  · rintro ⟨u, hu, v, hv, hxu, hyv, h⟩
    refine ⟨g u, ⟨u, mem_graph.2 ⟨hu, hxu⟩, mem_graph.2 ⟨hu, by simp⟩⟩, c (g u),
      mem_graph.2 ⟨g.map_mem_cocycles hu, by simp⟩, v, mem_graph.2 ⟨hv, ?_⟩, mem_graph.2 ⟨hv, hyv⟩⟩
    simpa using neg_mem h

variable {R : FilteredComplex.{u₄}} {P : FilteredComplex.{u₅}} {Q : FilteredComplex.{u₆}}
  {N : FilteredComplex.{u₇}} {p : Hom R K} {r : Hom R N} {q : Hom Q L} {s : Hom Q N} {a : Hom P M}
  {b : Hom P R} {e : Hom P Q} {cQ : Hom Q Q} {cN : Hom N N} {x y : R}

/-- If two classes of a graded piece are conjugate, so are their residues.  The residues of `K` are
given by `R`, those of `L` by `Q`, and they agree on `M`, where `P` gives them. -/
theorem sub_mem_coboundaries_of_conjugation (hpa : ∀ x, p (b x) = f (a x))
    (hqa : ∀ x, q (e x) = g (a x)) (hrs : ∀ x, r (b x) = s (e x)) (hqc : ∀ x, q (cQ x) = c (q x))
    (hsc : ∀ x, s (cQ x) = cN (s x)) (ha : a.BijectiveBetween (m - 1) m)
    (hp : p.BijectiveBetween (m - 1) m) (hq : q.BijectiveBetween (m - 1) m)
    (hx : x ∈ R.cocycles n m (m - 1)) (hy : y ∈ R.cocycles n m (m - 1))
    (h : (p x, p y) ∈ (conjugation hf hg hc).rel n m) :
    r y - cN (r x) ∈ N.coboundaries n m (m - 1) := by
  obtain ⟨u, hu, v, hv, hxu, hyv, huv⟩ := mem_rel_conjugation.1 h
  -- the residues of a class of `R` are those of a class of `P`
  have key {x u} (hx : x ∈ R.cocycles n m (m - 1)) (hu : u ∈ M.cocycles n m (m - 1))
      (hxu : p x - f u ∈ K.coboundaries n m (m - 1)) : ∃ z ∈ P.cocycles n m (m - 1),
        u - a z ∈ M.coboundaries n m (m - 1) ∧ r x - s (e z) ∈ N.coboundaries n m (m - 1) := by
    obtain ⟨z, hz, h⟩ := ha.exists_lift _ _ hu
    refine ⟨z, hz, h, ?_⟩
    have h' := hp.mem_coboundaries _ _ (sub_mem hx (b.map_mem_cocycles hz)) <| by
      have := add_mem hxu (f.map_mem_coboundaries h)
      rwa [map_sub, sub_add_sub_cancel, ← hpa, ← map_sub] at this
    have := r.map_mem_coboundaries h'
    rwa [map_sub, hrs] at this
  obtain ⟨z, hz, huz, hxz⟩ := key hx hu hxu
  obtain ⟨w, hw, hvw, hyw⟩ := key hy hv hyv
  have h' := hq.mem_coboundaries _ _
    (sub_mem (e.map_mem_cocycles hw) (cQ.map_mem_cocycles (e.map_mem_cocycles hz))) <| by
      have := add_mem (sub_mem huv (g.map_mem_coboundaries hvw))
        (c.map_mem_coboundaries (g.map_mem_coboundaries huz))
      convert this using 1
      simp only [map_sub, hqc, hqa]
      abel
  have := sub_mem (add_mem hyw (s.map_mem_coboundaries h')) (cN.map_mem_coboundaries hxz)
  convert this using 1
  simp only [map_sub, hsc]
  abel

/-- **Two classes of a graded piece are conjugate if and only if their residues are.** -/
theorem mem_rel_conjugation_iff (hpa : ∀ x, p (b x) = f (a x)) (hqa : ∀ x, q (e x) = g (a x))
    (hrs : ∀ x, r (b x) = s (e x)) (hqc : ∀ x, q (cQ x) = c (q x))
    (hsc : ∀ x, s (cQ x) = cN (s x)) (ha : a.BijectiveBetween (m - 1) m)
    (hp : p.BijectiveBetween (m - 1) m) (hq : q.BijectiveBetween (m - 1) m)
    (hr : r.BijectiveBetween (m - 1) m) (hx : x ∈ R.cocycles n m (m - 1))
    (hy : y ∈ R.cocycles n m (m - 1)) :
    (p x, p y) ∈ (conjugation hf hg hc).rel n m ↔ r y - cN (r x) ∈ N.coboundaries n m (m - 1) := by
  refine ⟨sub_mem_coboundaries_of_conjugation hpa hqa hrs hqc hsc ha hp hq hx hy, fun h => ?_⟩
  obtain ⟨z, hz, hxz, -⟩ := (conjugation hf hg hc).exists_right (by omega) (p.map_mem_cocycles hx)
  obtain ⟨w, hw, hzw⟩ := hp.exists_lift _ _ hz
  have h' := sub_mem_coboundaries_of_conjugation hpa hqa hrs hqc hsc ha hp hq hx hw <|
    (conjugation hf hg hc).mem_rel_of_sub_mem hxz (by simp) (by simpa using neg_mem hzw)
  have hyw := hr.mem_coboundaries _ _ (sub_mem hy hw) <| by
    have := sub_mem h h'
    rwa [sub_sub_sub_cancel_right, ← map_sub] at this
  refine (conjugation hf hg hc).mem_rel_of_sub_mem hxz (by simp) ?_
  have := sub_mem (p.map_mem_coboundaries hyw) hzw
  convert this using 1
  rw [map_sub]
  abel

end FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv
