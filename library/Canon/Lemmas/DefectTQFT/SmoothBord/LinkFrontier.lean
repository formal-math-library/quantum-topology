/-
The strata of links of vertices in open parts of complexes.
-/
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.DefectTQFT.SmoothBord.TwoCofaces
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance

/-!
# Strata of links

If two labelled complexes have a common open part, in which a vertex of the one is a modelled vertex
of the other, then the link of the first vertex satisfies the frontier condition, and the simplices
of codimension one in its strata have two cofaces.

## Main results

* `DefectTQFT.StratifiedComplex.frontier_link`
* `DefectTQFT.StratifiedComplex.IsOpenPart.isClosedFacets_link`
-/

open Filter Topology OrientedStratified
open FurtherTheory.PointDefects

universe u

namespace DefectTQFT.StratifiedComplex

/-- A complex satisfies the frontier condition at modelled vertices. -/
theorem IsModelledAt.label_eq_or_lt {n c : ℕ} {D : DefectData.{u} n}
    {Q : StratifiedComplex D.Label c} {w : ℕ} (hQ : IsModelledAt D.adjacency Q w) {s t : Finset ℕ}
    {x y : Σ i, D.Label i} (hs : Q.label s = some x) (hts : t ⊆ s) (ht : Q.label t = some y)
    (hw : w ∈ t) : y = x ∨ y.1 < x.1 := by
  have hF : (Q.link w).Frontier := frontier_of_isModelledAt D.exists_isDefectSphere _
    fun _ ha => isModelledAt_link hQ ha
  obtain ⟨a, o, ha, -, ⟨-, -, ⟨e⟩⟩ | ⟨i, b, ε, S, rfl, -, -, -, -, ⟨e⟩⟩⟩ := hQ <;>
    exact frontier_at ha e (hF.of_iso e.symm) (fun _ _ hu => index_lt_of_label_joinSphere hu) hs hts
      ht hw

variable {n c d : ℕ} {Z : Type} [TopologicalSpace Z] {R : Stratification fullSpace d Z} {z : Z}
  {v w : ℕ}

/-- Near a vertex of an open part of a complex there are points of the open part inside every
simplex at the vertex. -/
theorem frequently_support_apply_eq {L : Fin (n + 1) → Type u} {K : StratifiedComplex L c}
    {f : Z → K.Space} (hf : IsOpenEmbedding f) {s : Finset ℕ} (hs : s ∈ K.faces)
    (hz : K.support (f z).1 ⊆ s) : ∃ᶠ y in 𝓝 z, K.support (f y).1 = s := by
  have h := frequently_support_eq hs hz
  rwa [← hf.map_nhds_eq, frequently_map] at h

/-- **The link satisfies the frontier condition.** -/
theorem frontier_link {D : DefectData.{u} n} {K Q : StratifiedComplex D.Label c}
    {l : Z → Σ i, D.Label i} {f : Z → K.Space} {f' : Z → Q.Space} (hf : K.IsOpenPart R l f)
    (hf' : Q.IsOpenPart R l f') (hz : (f z).1 = Pi.single v 1) (hz' : (f' z).1 = Pi.single w 1)
    (hQ : IsModelledAt D.adjacency Q w) : (K.link v).Frontier := by
  intro s t x y hs hts ht
  change (if _ then none else _) = some x at hs
  change (if _ then none else _) = some y at ht
  split_ifs at hs ht with hvs hvt
  obtain ⟨p, hp, hwp⟩ := ((frequently_support_apply_eq hf.isOpenEmbedding (s := insert v t)
    (mem_faces.2 (ht ▸ rfl)) (z := z) (by simp [support_eq_singleton hz])).and_eventually
      (hf'.isOpenEmbedding.continuous.continuousAt.eventually
        (eventually_support_subset (f' z)))).exists
  obtain ⟨q, hq, hpq⟩ := ((frequently_support_apply_eq hf.isOpenEmbedding (s := insert v s)
    (mem_faces.2 (hs ▸ rfl)) (hp.trans_subset (Finset.insert_subset_insert v hts))).and_eventually
      (hf'.isOpenEmbedding.continuous.continuousAt.eventually
        (eventually_support_subset (f' p)))).exists
  have h {p : Z} : Q.label (Q.support (f' p).1) = K.label (K.support (f p).1) :=
    (hf'.labelAt_eq p).trans (hf.labelAt_eq p).symm
  refine hQ.label_eq_or_lt (h.trans (hq ▸ hs)) hpq (h.trans (hp ▸ ht)) (hwp ?_)
  rw [support_eq_singleton hz']
  exact Finset.mem_singleton_self w

/-- **The simplices of codimension one in the strata of the link have two cofaces**, if the link
satisfies the frontier condition. -/
theorem IsOpenPart.isClosedFacets_link {L : Fin (n + 1) → Type u} {K : StratifiedComplex L c}
    {l : Z → Σ i, L i} {f : Z → K.Space} (hf : K.IsOpenPart R l f)
    (hz : (f z).1 = Pi.single v 1) (hK : (K.link v).Frontier) : (K.link v).IsClosedFacets := by
  intro s x hs hsx
  have hs' : (if v ∈ s ∨ s = ∅ then none else K.label (insert v s)) = some x := hs
  split_ifs at hs' with hvs
  rw [not_or, ← ne_eq, ← Finset.nonempty_iff_ne_empty] at hvs
  have hc : (insert v s).card = s.card + 1 := Finset.card_insert_of_notMem hvs.1
  obtain ⟨y, hy⟩ := (frequently_support_apply_eq hf.isOpenEmbedding (s := insert v s)
    (mem_faces.2 (hs' ▸ rfl)) (z := z) (by simp [support_eq_singleton hz])).exists
  have hyR : y ∈ R.stratum (s.card + 1) := by
    rw [hf.mem_stratum_iff]
    exact ⟨x, (congrArg K.label hy).trans hs', by omega⟩
  obtain ⟨e, he, hye⟩ := (R.strataAtlas (s.card + 1)).exists_mem_source ⟨y, hyR⟩
  have h := (hf.isOriented_stratum he).hasTwoCofaces (hf.isPart _) hye (by simp [fullSpace]) ?_
    ((congrArg Finset.card hy).trans hc)
  · have h1 := (sameCofaces_link hs' (Finset.mem_insert_self v s) (by omega)
      (by rw [Finset.erase_insert hvs.1]; exact hvs.2)).symm.hasTwoCofaces (hy ▸ h)
    rwa [Finset.erase_insert hvs.1] at h1
  · filter_upwards [(hf.isPart (s.card + 1)).continuous.continuousAt.eventually
      (eventually_support_subset (f y))] with q hq
    obtain ⟨x', hx', hi⟩ := (hf.isPart _).mem_indexSet q
    have hq' : insert v s ⊆ K.support (f q).1 := hy.symm.trans_subset hq
    have hvq : v ∈ K.support (f q).1 := hq' (Finset.mem_insert_self v s)
    have hsq : s ⊆ (K.support (f q).1).erase v :=
      Finset.subset_erase.2 ⟨(Finset.subset_insert v s).trans hq', hvs.1⟩
    have h1 : (K.link v).label ((K.support (f q).1).erase v) = some x' := by
      refine (if_neg ?_).trans ((congrArg K.label (Finset.insert_erase hvq)).trans hx')
      rintro (h | h)
      · exact Finset.notMem_erase v _ h
      · exact (hvs.2.mono hsq).ne_empty h
    rcases hK h1 hsq hs with rfl | h
    · exact hx'.trans ((congrArg K.label hy).trans hs').symm
    · have : (x.1 : ℕ) < x'.1 := h
      omega

end DefectTQFT.StratifiedComplex
