import Canon.Garside.Basic
import Canon.Geometry.Metric.OrthoschemeComplex
import Canon.Lemmas.Braid.DualGarside
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Bundled

/-!
# The orthoscheme complex of the dual Garside structure of the braid group

Brady and McCammond attach to the braid group a piecewise Euclidean simplicial complex. Its
vertices are the braids. Its simplices are the chains, for the prefix order of the monoid of
products of band generators, that lie between some braid `a` and `a * δ`. A chain gets the shape
of an orthoscheme, the exponent sum being the rank (`Geometry.OrthoschemeComplex`).

## Main definitions

* `Braid.dualPrefixLE g h`: the prefix order.
* `Braid.dualComplex n`: the simplicial complex of chains.
* `Braid.OrthoschemeComplex n`: its geometric realisation as one space with the length metric of
  the orthoscheme shapes; the braid group acts on its points by left multiplication.
-/

namespace Braid

variable {n : ℕ}

/-- The prefix order of the dual structure: `g ≼ h` when `g⁻¹ * h` is a product of band
generators, that is, when `g` divides `h` on the left. On the monoid presented by the band
generators, which embeds in the braid group, it is division on the left
(`Braid.dualPrefixLE_toBraidGroup_iff`). On the left divisors of `δ` it is the refinement order of
the noncrossing partitions (`Braid.DualSimples.exists_equiv_noncrossingPartition`).

See more: birman-brendle-braids-survey p.69
Convention: left division is taken among all braids, by the monoid of products of band generators; on that monoid it is the source's left division. -/
def dualPrefixLE (g h : BraidGroup n) : Prop :=
  g⁻¹ * h ∈ bandSubmonoid n

theorem dualPrefixLE_trans {g h k : BraidGroup n} (h₁ : dualPrefixLE g h)
    (h₂ : dualPrefixLE h k) : dualPrefixLE g k := by
  unfold dualPrefixLE at *
  rw [show g⁻¹ * k = g⁻¹ * h * (h⁻¹ * k) by group]
  exact mul_mem h₁ h₂

theorem dualPrefixLE_refl (g : BraidGroup n) : dualPrefixLE g g := by
  rw [dualPrefixLE, inv_mul_cancel]
  exact one_mem _

/-- A piece of an interval below `δ` is again below `δ`. -/
theorem mem_simples_of_between {a b x y : BraidGroup n}
    (hab : a⁻¹ * b ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hax : dualPrefixLE a x) (hxy : dualPrefixLE x y) (hyb : dualPrefixLE y b) :
    x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  refine ⟨hxy, ?_⟩
  have h : (x⁻¹ * y)⁻¹ * dualGarside n =
      y⁻¹ * b * ((a⁻¹ * b)⁻¹ * dualGarside n) *
        ((dualGarside n)⁻¹ * (a⁻¹ * x) * dualGarside n) := by group
  rw [h]
  exact mul_mem (mul_mem hyb hab.2) (DualGarside.dualGarside_inv_conj_mem hax)

/-- A finite set of braids that is totally ordered by the prefix order and non-empty has a least
element. -/
theorem exists_least_of_chain {t : Finset (BraidGroup n)} (ht : t.Nonempty)
    (h : ∀ x ∈ t, ∀ y ∈ t, dualPrefixLE x y ∨ dualPrefixLE y x) :
    ∃ a ∈ t, ∀ x ∈ t, dualPrefixLE a x := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton c => exact ⟨c, by simp, by simp [dualPrefixLE_refl]⟩
  | cons c s hc hs ih =>
    obtain ⟨a, ha, hle⟩ := ih fun x hx y hy =>
      h x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy)
    rcases h c (Finset.mem_cons_self c s) a (Finset.mem_cons_of_mem ha) with hca | hac
    · refine ⟨c, Finset.mem_cons_self c s, fun x hx => ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact dualPrefixLE_refl _
      · exact dualPrefixLE_trans hca (hle x hx)
    · refine ⟨a, Finset.mem_cons_of_mem ha, fun x hx => ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact hac
      · exact hle x hx

/-- A finite set of braids that is totally ordered by the prefix order and non-empty has a
greatest element. -/
theorem exists_greatest_of_chain {t : Finset (BraidGroup n)} (ht : t.Nonempty)
    (h : ∀ x ∈ t, ∀ y ∈ t, dualPrefixLE x y ∨ dualPrefixLE y x) :
    ∃ b ∈ t, ∀ x ∈ t, dualPrefixLE x b := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton c => exact ⟨c, by simp, by simp [dualPrefixLE_refl]⟩
  | cons c s hc hs ih =>
    obtain ⟨b, hb, hle⟩ := ih fun x hx y hy =>
      h x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy)
    rcases h c (Finset.mem_cons_self c s) b (Finset.mem_cons_of_mem hb) with hcb | hbc
    · refine ⟨b, Finset.mem_cons_of_mem hb, fun x hx => ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact hcb
      · exact hle x hx
    · refine ⟨c, Finset.mem_cons_self c s, fun x hx => ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      · exact dualPrefixLE_refl _
      · exact dualPrefixLE_trans (hle x hx) hbc

/-- The simplicial complex of the dual structure on the braid group: a non-empty finite set of
braids is a simplex when it is totally ordered by the prefix order and, for its least element `a`
and its greatest element `b`, the braid `a⁻¹ * b` is a simple element, that is, `b ≼ a * δ`. The
simplices are the translates of the chains in the interval from `1` to `δ`:
`Braid.OrthoschemeComplex.mem_dualComplex_iff_exists_chain`, each braid of the interval being a
noncrossing partition. Its quotient by the braid group, which it covers, is the one-vertex complex
of the source (`Braid.OrthoschemeComplex.exists_isometryEquiv_gluedComplex`, for the complexes as
metric spaces, and `Braid.OrthoschemeComplex.exists_image_eq_iff`, for their simplices).

See more: brady-mccammond-braids-posets-orthoschemes p.27
Convention: the one-vertex complex of the source is given by its universal cover, whose vertices are the braids and whose simplices are the translates of the chains in the interval from `1` to `δ`. -/
def dualComplex (n : ℕ) : AbstractSimplicialComplex (BraidGroup n) where
  faces := {t | (∀ x ∈ t, ∀ y ∈ t, dualPrefixLE x y ∨ dualPrefixLE y x) ∧
    ∃ a ∈ t, ∃ b ∈ t, (∀ x ∈ t, dualPrefixLE a x ∧ dualPrefixLE x b) ∧
      a⁻¹ * b ∈ Garside.simples (bandGenerators n) (dualGarside n)}
  isRelLowerSet_faces := by
    rintro t ⟨htot, a, ha, b, hb, hbet, hab⟩
    refine ⟨⟨a, ha⟩, fun u hut hu => ⟨fun x hx y hy => htot x (hut hx) y (hut hy), ?_⟩⟩
    have hu' := fun x (hx : x ∈ u) y (hy : y ∈ u) => htot x (hut hx) y (hut hy)
    obtain ⟨a', ha', hle⟩ := exists_least_of_chain hu hu'
    obtain ⟨b', hb', hge⟩ := exists_greatest_of_chain hu hu'
    exact ⟨a', ha', b', hb', fun x hx => ⟨hle x hx, hge x hx⟩,
      mem_simples_of_between hab (hbet a' (hut ha')).1 (hle b' hb') (hbet b' (hut hb')).2⟩
  singleton_mem v := by
    refine ⟨fun x hx y hy => ?_, v, by simp, v, by simp, fun x hx => ?_, ?_⟩
    · rw [Finset.mem_singleton] at hx hy
      subst hx hy
      exact (or_self_iff).2 (dualPrefixLE_refl _)
    · rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨dualPrefixLE_refl _, dualPrefixLE_refl _⟩
    · rw [inv_mul_cancel]
      refine ⟨one_mem _, ?_⟩
      rw [inv_one, one_mul]
      exact dualGarside_mem_bandSubmonoid n

theorem mem_dualComplex_iff {t : Finset (BraidGroup n)} :
    t ∈ (dualComplex n).faces ↔ (∀ x ∈ t, ∀ y ∈ t, dualPrefixLE x y ∨ dualPrefixLE y x) ∧
      ∃ a ∈ t, ∃ b ∈ t, (∀ x ∈ t, dualPrefixLE a x ∧ dualPrefixLE x b) ∧
        a⁻¹ * b ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  Iff.rfl

/-- The image of a simplex under left multiplication by a braid is a simplex. -/
theorem dualComplex_smul_mem [DecidableEq (BraidGroup n)] (g : BraidGroup n)
    {t : Finset (BraidGroup n)} (ht : t ∈ (dualComplex n).faces) :
    t.image (g * ·) ∈ (dualComplex n).faces := by
  obtain ⟨htot, a, ha, b, hb, hbet, hab⟩ := ht
  have key : ∀ x y : BraidGroup n, (g * x)⁻¹ * (g * y) = x⁻¹ * y := fun x y => by group
  refine ⟨?_, g * a, Finset.mem_image_of_mem _ ha, g * b, Finset.mem_image_of_mem _ hb, ?_, ?_⟩
  · simp only [Finset.forall_mem_image, dualPrefixLE, key]
    exact htot
  · simp only [Finset.forall_mem_image, dualPrefixLE, key]
    exact hbet
  · rw [key]
    exact hab

/-- The height of a braid in the dual structure: its exponent sum, as an integer. For `g ≼ h`
the difference of the heights is the length of `g⁻¹ * h` as a product of band generators, so
the height is a rank function of the prefix order. -/
def dualRank (g : BraidGroup n) : ℤ :=
  Multiplicative.toAdd (BraidGroup.exponentSum n g)

/-- The orthoscheme complex of the braid group on `n` strands: the orthoscheme complex of
`dualComplex n` ranked by the exponent sum, as a space with the orthoscheme metric. It is the
universal cover of the one-vertex complex glued from the orthoscheme complex of the noncrossing
partitions: by `Braid.OrthoschemeComplex.exists_isometryEquiv_gluedComplex` its quotient by the
braid group is isometric to that complex, compatibly with the covering. Where a type is expected it
stands for the type of its points, on which the braid group acts.

See more: brady-mccammond-braids-posets-orthoschemes p.27
Convention: the universal cover is taken in place of the one-vertex complex, as for `dualComplex`. -/
noncomputable def OrthoschemeComplex (n : ℕ) : CategoryTheory.Bundled PseudoEMetricSpace :=
  Geometry.OrthoschemeComplex (dualComplex n) dualRank

namespace OrthoschemeComplex

/-- The orthoscheme metric of the complex: the metric of `Geometry.OrthoschemeComplex` for the
height. So the simplex of a chain with bottom vertex `a` is the orthoscheme in which the vertex
`g` is the corner numbered by the number of band generators in a product equal to `a⁻¹ * g`. An edge
from `g` to `g * s`, where `s` is a simple element, has length the square root of the length of `s`
(`Braid.OrthoschemeComplex.edist_vertex_mul_simple`); and the values are the distances of one metric
space on the points (`Published.Links.OrthoschemeMetric.eq_metricSpace_iff`). The metric is the
largest one on the points in which the simplex of every chain is the standard orthoscheme of its
lengths in band generators: `Braid.OrthoschemeComplex.eq_instPseudoEMetricSpace_iff`.

See more: brady-mccammond-braids-posets-orthoschemes p.14 -/
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace (OrthoschemeComplex n) :=
  inferInstanceAs (PseudoEMetricSpace (Geometry.OrthoschemeComplex (dualComplex n) dualRank))

/-- The point with the coordinates of `p` moved along left multiplication by `g`. -/
noncomputable def translate (g : BraidGroup n) (p : OrthoschemeComplex n) :
    OrthoschemeComplex n where
  weight := p.weight.embDomain ⟨(g * ·), mul_right_injective g⟩
  weight_nonneg x := by
    by_cases hx : x ∈ Set.range (g * ·)
    · obtain ⟨y, rfl⟩ := hx
      exact (Finsupp.embDomain_apply_self (⟨(g * ·), mul_right_injective g⟩) p.weight y).symm ▸
        p.weight_nonneg y
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hx]
  sum_weight := by
    rw [Finsupp.sum, Finsupp.support_embDomain, Finset.sum_map]
    simp only [Finsupp.embDomain_apply_self]
    exact p.sum_weight
  support_mem := by
    classical
    rw [Finsupp.support_embDomain, Finset.map_eq_image]
    exact dualComplex_smul_mem g p.support_mem

/-- The braid group acts on its orthoscheme complex by left multiplication on the vertices,
extended linearly to each simplex. These are exactly the deck transformations
(`Braid.OrthoschemeComplex.exists_isCoveringMap_comp_eq_iff`) over the complex with one vertex that
arises from the orthoscheme complex of the noncrossing partitions by gluing equally labelled faces
(`Braid.OrthoschemeComplex.exists_isometryEquiv_gluedComplex`).

See more: brady-mccammond-braids-posets-orthoschemes p.28 -/
noncomputable instance instMulAction : MulAction (BraidGroup n) (OrthoschemeComplex n) where
  smul := translate
  one_smul p := by
    apply Geometry.OrthoschemeComplex.Point.ext
    show p.weight.embDomain _ = _
    rw [Finsupp.embDomain_eq_mapDomain]
    simp only [Function.Embedding.coeFn_mk, one_mul]
    exact Finsupp.mapDomain_id
  mul_smul g h p := by
    apply Geometry.OrthoschemeComplex.Point.ext
    show p.weight.embDomain _ = (p.weight.embDomain _).embDomain _
    simp only [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      Function.Embedding.coeFn_mk]
    congr 1
    funext x
    exact mul_assoc g h x

end OrthoschemeComplex

end Braid
