/-
Composites of homeomorphisms of labelled complexes that keep labels and orientations.
-/
import Canon.Lemmas.DefectTQFT.Bord.TopIsoIsotopy

/-!
# Composites of homeomorphisms that keep labels and orientations

The inside of a simplex that is top in its stratum is an open part of the stratum, for which the
coordinates of the simplex form an oriented chart.  So a homeomorphism that keeps the labels keeps
the orientations if it carries oriented charts to oriented charts.

## Main results

* `DefectTQFT.StratifiedComplex.IsTopIso.of_isOriented`: this criterion.
* `DefectTQFT.StratifiedComplex.Iso.isTopIso`: isomorphisms keep labels and orientations.
* `DefectTQFT.StratifiedComplex.IsTopIso.trans`, `DefectTQFT.StratifiedComplex.IsTopIso.symm`:
  composites and inverses.
-/

open Filter Topology SignedModel OrientedStratified
open scoped Manifold

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P Q R : StratifiedComplex L c} {s : Finset ℕ}

/-- The coordinates of the inside of a simplex form a chart. -/
theorem exists_simplexChart (hs : s.card = k + 1) (hsP : s ∈ P.faces) (σ : ℤˣ) :
    ∃ e : OpenPartialHomeomorph {x : P.Space // P.support x.1 = s} (SignedModel (fullSpace k)),
      ∀ x, x ∈ e.source ∧ e x = (σ, ⟨simplexCoords hs x.1.1, trivial⟩) := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_support_eq hsP
  -- the points with given coordinates
  let b : (Fin k → ℝ) → Fin (k + 1) → ℝ := fun v => Fin.cons (1 - ∑ i, v i) v
  let γ : (Fin k → ℝ) → ℕ → ℝ := fun v u => ∑ j, if s.orderEmbOfFin hs j = u then b v j else 0
  have hb : Continuous b := continuous_pi (Fin.cases (continuous_const.sub
    (continuous_finsetSum _ fun i _ => continuous_apply i)) fun i => continuous_apply i)
  have hγ : ∀ v j, γ v (s.orderEmbOfFin hs j) = b v j := fun v j => by simp [γ]
  have hγc : Continuous γ := continuous_pi fun u => continuous_finsetSum _ fun j _ => by
    split_ifs <;> fun_prop
  have h0 : ∀ v, ∀ u ∉ s, γ v u = 0 := fun v u hu => Finset.sum_eq_zero fun j _ =>
    if_neg fun h : s.orderEmbOfFin hs j = u => hu (h ▸ Finset.orderEmbOfFin_mem s hs j)
  have hmem : ∀ v, (∀ j, 0 < b v j) → γ v ∈ P.points := fun v hv =>
    mem_points_of_mem_faces hsP (fun u => Finset.sum_nonneg fun j _ => by
      split_ifs <;> [exact (hv j).le; exact le_rfl]) (h0 v) (by
        conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
        simp [hγ, b, Fin.sum_univ_succ])
  have hsupp : ∀ v (hv : ∀ j, 0 < b v j), P.support (γ v) = s := fun v hv => by
    ext u
    rw [← ne_zero_iff_mem_support ⟨γ v, hmem v hv⟩]
    refine ⟨fun h => by_contra fun hu => h (h0 v u hu), fun hu => ?_⟩
    obtain ⟨j, rfl⟩ : u ∈ Set.range (s.orderEmbOfFin hs) := by rwa [Finset.range_orderEmbOfFin]
    exact (hγ v j).trans_ne (hv j).ne'
  have hbx : ∀ x : P.Space, P.support x.1 = s → ∀ j,
      b (simplexCoords hs x.1) j = x.1 (s.orderEmbOfFin hs j) := fun x hx => by
    refine Fin.cases ?_ fun i => rfl
    have h := sum_eq_one P x (subset_vertexFinset hsP) hx.subset
    conv_lhs at h => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    rw [Fin.sum_univ_succ] at h
    exact sub_eq_of_eq_add h.symm
  have hpos : ∀ x : P.Space, P.support x.1 = s → ∀ j, 0 < b (simplexCoords hs x.1) j :=
    fun x hx j => (hbx x hx j).symm ▸ (x.2.1 _).lt_of_ne'
      ((ne_zero_iff_mem_support x _).2 (hx.symm ▸ Finset.orderEmbOfFin_mem s hs j))
  let U : Set (SignedModel (fullSpace k)) := {p | p.1 = σ ∧ ∀ j, 0 < b p.2 j}
  let δ : SignedModel (fullSpace k) → {x : P.Space // P.support x.1 = s} := fun p =>
    if h : ∀ j, 0 < b p.2 j then ⟨⟨γ p.2, hmem _ h⟩, hsupp _ h⟩ else ⟨x₀, hx₀⟩
  have hδ : ∀ p (h : ∀ j, 0 < b p.2 j), δ p = ⟨⟨γ p.2, hmem _ h⟩, hsupp _ h⟩ := fun p h => dif_pos h
  have hU : IsOpen U := by
    have e : U = Prod.fst ⁻¹' {σ} ∩ ⋂ j, {p : SignedModel (fullSpace k) | 0 < b p.2 j} := by
      ext p
      simp [U]
    rw [e]
    exact ((isOpen_discrete _).preimage continuous_fst).inter (isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (by fun_prop))
  have hφ : Continuous fun x : {x : P.Space // P.support x.1 = s} => simplexCoords hs x.1.1 :=
    continuous_pi fun i => (continuous_apply _).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  refine ⟨{
    toFun := fun x => (σ, ⟨simplexCoords hs x.1.1, trivial⟩)
    invFun := δ
    source := Set.univ
    target := U
    map_source' := fun x _ => ⟨rfl, hpos x.1 x.2⟩
    map_target' := fun _ _ => trivial
    left_inv' := fun x _ => (hδ _ (hpos x.1 x.2)).trans (Subtype.ext (eq_of_simplexCoords_eq hs
      (hsupp _ (hpos x.1 x.2)).subset x.2.subset hsP (funext fun i => hγ _ i.succ)))
    right_inv' := fun p hp => Prod.ext hp.1.symm (Subtype.ext (by
      rw [hδ p hp.2]
      exact funext fun i => hγ _ i.succ))
    open_source := isOpen_univ
    open_target := hU
    continuousOn_toFun := (continuous_const.prodMk (hφ.subtype_mk _)).continuousOn
    continuousOn_invFun := continuousOn_iff_continuous_domRestrict.2 (by
      have e : U.domRestrict δ = fun p => ⟨⟨γ p.1.2, hmem _ p.2.2⟩, hsupp _ p.2.2⟩ :=
        funext fun p => hδ _ p.2.2
      rw [e]
      fun_prop) }, fun x => ⟨trivial, rfl⟩⟩

/-- The inside of a simplex that is top in its stratum is an open part of the stratum. -/
theorem IsTop.isPart (hT : P.IsTop s) (hs : s.card = k + 1) :
    P.IsPart (k + c) (Subtype.val : {x : P.Space // P.support x.1 = s} → P.Space) := by
  obtain ⟨y, hy, hc⟩ := hT
  have hmem : ∀ x : {x : P.Space // P.support x.1 = s}, x.1 ∈ P.indexSet (k + c) := fun x =>
    ⟨y, (congrArg P.label x.2).trans hy, by omega⟩
  refine ⟨hmem, ⟨IsEmbedding.inclusion (s := {x : P.Space | P.support x.1 = s})
    fun x hx => hmem ⟨x, hx⟩, ?_⟩⟩
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, rfl⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_support_subset x.1)]
    with z hz
  obtain ⟨w, hw, hwk⟩ := z.2
  have := P.card_le hw
  rw [x.2] at hz
  exact ⟨⟨z.1, (Finset.eq_of_subset_of_card_le hz (by omega)).symm⟩, rfl⟩

/-- The inside of a simplex that is top in its stratum has an oriented chart. -/
theorem IsTop.exists_isOriented (hT : P.IsTop s) (hs : s.card = k + 1) :
    ∃ e : OpenPartialHomeomorph {x : P.Space // P.support x.1 = s} (SignedModel (fullSpace k)),
      P.IsOriented Subtype.val e ∧
        ∀ x, x ∈ e.source ∧ e x = (P.orient s, ⟨simplexCoords hs x.1.1, trivial⟩) := by
  obtain ⟨e, he⟩ := exists_simplexChart hs hT.mem_faces (P.orient s)
  refine ⟨e, fun s' hs' _ z _ hz _ => ?_, he⟩
  obtain rfl : s = s' := z.2.symm.trans hz
  refine ⟨id, ?_, Eventually.of_forall fun y => ?_⟩
  · rw [(he z).2, Int.units_mul_self]
    exact hasLocalDegree_id _
  · rw [(he y).2]
    rfl

/-- A homeomorphism that keeps labels keeps orientations if it carries oriented charts of the top
simplices to oriented charts. -/
theorem IsTopIso.of_isOriented {g : P.Space ≃ₜ Q.Space} (hl : ∀ x, Q.labelAt (g x) = P.labelAt x)
    (h : ∀ {k s}, s.card = k + 1 → P.IsTop s →
      ∀ e : OpenPartialHomeomorph {x : P.Space // P.support x.1 = s} (SignedModel (fullSpace k)),
        P.IsOriented Subtype.val e → Q.IsOriented (g ∘ Subtype.val) e) : IsTopIso g := by
  refine ⟨hl, fun {k s t} hs ht hsT htT x hx hgx => ?_⟩
  obtain ⟨e, he', he⟩ := hsT.exists_isOriented hs
  obtain ⟨f, hf, hfx⟩ := h hs hsT e he' ht htT ⟨x, hx⟩ (he _).1 hgx (by simp [fullSpace])
  simp only [(he _).2] at hf hfx
  have hn := IsInducing.subtypeVal.nhds_eq_comap (⟨x, hx⟩ : {x : P.Space // P.support x.1 = s})
  exact ⟨f, mul_comm (Q.orient t) _ ▸ hf,
    (eventually_comap.1 (hn ▸ hfx)).mono fun y hy hys => hy ⟨y, hys⟩ rfl⟩

/-- **Isomorphisms** keep labels and orientations. -/
theorem Iso.isTopIso (e : Iso P Q) : IsTopIso e.toHomeomorph :=
  .of_isOriented e.labelAt_eq fun hs hT _ he => he.comp_iso (hT.isPart hs) e

/-- The identity keeps labels and orientations. -/
theorem IsTopIso.refl (P : StratifiedComplex L c) : IsTopIso (Homeomorph.refl P.Space) :=
  .of_isOriented (fun _ => rfl) fun _ _ _ he => he

/-- **Composites** of homeomorphisms that keep labels and orientations do so. -/
theorem IsTopIso.trans {g : P.Space ≃ₜ Q.Space} {h : Q.Space ≃ₜ R.Space} (hg : IsTopIso g)
    (hh : IsTopIso h) : IsTopIso (g.trans h) :=
  .of_isOriented (fun x => (hh.labelAt_eq _).trans (hg.labelAt_eq x)) fun hs hT _ he =>
    hh.isOriented ((hT.isPart hs).comp g hg.labelAt_eq) (hg.isOriented (hT.isPart hs) he)

/-- **Inverses** of homeomorphisms that keep labels and orientations do so. -/
theorem IsTopIso.symm {g : P.Space ≃ₜ Q.Space} (hg : IsTopIso g) : IsTopIso g.symm :=
  .of_isOriented (fun x => (hg.labelAt_eq _).symm.trans (by rw [g.apply_symm_apply]))
    fun hs hT _ he => hg.isOriented_symm (hT.isPart hs) he

end DefectTQFT.StratifiedComplex
