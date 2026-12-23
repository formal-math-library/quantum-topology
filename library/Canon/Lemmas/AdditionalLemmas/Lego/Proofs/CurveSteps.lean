/-
Curves of a torus with two punctures which do not separate, off a given curve.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CrossingLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BandCurves
import Canon.Lemmas.FurtherTheory.CutPieces.Minimal

/-!
# Curves off a given curve

A curve which does not separate a surface and lies in one side of another curve does not separate
this side.  Curves of this kind in different sides do not separate together.  On a torus with two
punctures there is no room for two such curves: a curve which does not separate is a maximal cut
system.

## Main results

* `AdditionalLemmas.Lego.isPreconnected_compl_union`: sets in different sides.
* `AdditionalLemmas.Lego.isPreconnected_sdiff`: sets in one side.
* `AdditionalLemmas.Lego.exists_cutVertex`: the cut system of a curve.
-/

noncomputable section

open Set Function Surface Topology
open Canon (SimpleClosedCurve ManifoldOrientation CutVertex NonseparatingCurve)
open scoped Manifold ContDiff

namespace AdditionalLemmas.Lego

section Sides

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {γ : SimpleClosedCurve (𝓡 2) M} {e : ℝ × ℝ → M} {U V X Y : Set M}

/-- A set in one side of a curve and a set in the other side, neither of which separates its side,
do not separate the surface. -/
theorem isPreconnected_compl_union (h : γ.AreSides e U V) (hX : IsClosed X) (hY : IsClosed Y)
    (hXU : X ⊆ U) (hYV : Y ⊆ V) (hU : IsPreconnected (U \ X)) (hV : IsPreconnected (V \ Y)) :
    IsPreconnected (X ∪ Y)ᶜ := by
  have key : ∀ {e : ℝ × ℝ → M} {U V X : Set M}, γ.AreSides e U V → IsClosed X → X ⊆ U →
      IsPreconnected (U \ X) → IsPreconnected (U \ X ∪ γ.range) := fun {e U V X} h hX hXU hU => by
    refine hU.subset_closure subset_union_left (union_subset subset_closure fun z hz => ?_)
    have hzX : z ∈ Xᶜ := fun h' => h.left_subset (hXU h') hz
    have := hX.isOpen_compl.inter_closure ⟨hzX, (h.closure_eq ▸ .inr hz : z ∈ closure U)⟩
    rwa [inter_comm] at this
  have := (key h hX hXU hU).union (γ 0) (.inr ⟨0, rfl⟩) (.inr ⟨0, rfl⟩) (key h.symm hY hYV hV)
  refine (congrArg IsPreconnected (Set.ext fun z => ?_)).mp this
  have hz : z ∈ U ∪ V ↔ z ∉ γ.range := by rw [h.union_eq]; rfl
  have hUV : z ∈ U → z ∉ V := fun h1 h2 => disjoint_left.1 h.disjoint h1 h2
  have hX' := @hXU z
  have hY' := @hYV z
  simp only [mem_union, mem_sdiff, mem_compl_iff] at hz ⊢
  tauto

/-- **A set which does not separate the surface** and lies in one side of a curve does not separate
this side. -/
theorem isPreconnected_sdiff (h : γ.AreSides e U V) (hX : IsClosed X) (hXU : X ⊆ U)
    (hc : IsPreconnected Xᶜ) : IsPreconnected (U \ X) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  obtain ⟨δ, hδ, hoff⟩ := exists_width h.isAnnularBand hX fun t ht =>
    h.left_subset (hXU ht) ⟨t, (h.core t).symm⟩
  -- half a strip round the curve
  set S := e '' (univ ×ˢ Ioo 0 δ) with hS
  have hSU : S ⊆ U \ X := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    refine ⟨h.pos_subset ⟨q, ⟨trivial, hq.1⟩, rfl⟩, fun hqX => ?_⟩
    exact (hoff q hqX).not_gt ((abs_of_pos hq.1).trans_lt hq.2)
  have hSc : IsPreconnected S :=
    (h.isAnnularBand.isConnected_image_prod (isConnected_Ioo hδ)).isPreconnected
  have h0 : e (0, δ / 2) ∈ S := ⟨_, ⟨trivial, half_pos hδ, half_lt_self hδ⟩, rfl⟩
  refine isPreconnected_of_forall (e (0, δ / 2)) fun y hy => ⟨connectedComponentIn (U \ X) y,
    connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hy,
    isPreconnected_connectedComponentIn⟩
  by_contra hK
  have hKS : ∀ z ∈ connectedComponentIn (U \ X) y, z ∉ S := fun z hz hzS =>
    hK (connectedComponentIn_eq hz ▸ hSc.subset_connectedComponentIn hzS hSU h0)
  have hKU : connectedComponentIn (U \ X) y ⊆ U :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  have hXK : Xᶜ ⊆ connectedComponentIn (U \ X) y := by
    refine hc.subset_of_closure_inter_subset (h.isOpen_left.sdiff hX).connectedComponentIn
      ⟨y, hy.2, mem_connectedComponentIn hy⟩ fun z ⟨hz, hzX⟩ => ?_
    by_cases hzγ : z ∈ γ.range
    · obtain ⟨t, rfl⟩ := hzγ
      obtain ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, hqK⟩ := mem_closure_iff.1 hz (e '' (univ ×ˢ Ioo (-δ) δ))
        (h.isAnnularBand.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
        ⟨(t, 0), ⟨trivial, neg_neg_of_pos hδ, hδ⟩, h.core t⟩
      rcases lt_trichotomy q.2 0 with h1 | h1 | h1
      · exact absurd (h.neg_subset ⟨q, ⟨trivial, h1⟩, rfl⟩) (disjoint_left.1 h.disjoint (hKU hqK))
      · exact absurd ⟨q.1, (h.core q.1).symm.trans (congrArg e (Prod.ext rfl h1.symm))⟩
          (h.left_subset (hKU hqK))
      · exact absurd ⟨q, ⟨trivial, h1, hq.2⟩, rfl⟩ (hKS _ hqK)
    · rcases h.union_eq.ge hzγ with h1 | h1
      · obtain ⟨w, hw, hwK⟩ := mem_closure_iff.1 hz _
          (h.isOpen_left.sdiff hX).connectedComponentIn (mem_connectedComponentIn ⟨h1, hzX⟩)
        rw [connectedComponentIn_eq hwK, ← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn ⟨h1, hzX⟩
      · obtain ⟨w, hw, hwK⟩ := mem_closure_iff.1 hz V h.isOpen_right h1
        exact absurd hw (disjoint_left.1 h.disjoint (hKU hwK))
  obtain ⟨v, hv⟩ := h.isConnected_right.nonempty
  exact disjoint_left.1 h.disjoint (hKU (hXK fun h1 => disjoint_left.1 h.disjoint (hXU h1) hv)) hv

end Sides

variable {P : Finset (standard 1)}

/-- **Curves which do not separate** a torus with two punctures are maximal cut systems. -/
theorem exists_cutVertex (hP : P.card = 2) {c : SimpleClosedCurve (𝓡 2) (puncturedTorus P)}
    (hc : IsConnected c.rangeᶜ) :
    ∃ x : CutVertex 1 (puncturedTorus P), x.curve = fun _ => c := by
  have hS : IsOfType (standard 1) 1 0 0 := isOfType_standard_iff.2 rfl
  have := hS.compactSpace
  have := hS.connectedSpace
  have hv : IsOpenEmbedding (Subtype.val : puncturedTorus P → standard 1) :=
    (puncturedTorus P).isOpen.isOpenEmbedding_subtypeVal
  refine ⟨⟨fun _ => c, ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩,
    fun γ hγ hpre => ?_⟩, rfl⟩
  · rwa [iUnion_const]
  -- two disjoint curves which do not separate together
  let d : Bool → Set (standard 1) := fun b => Subtype.val '' (bif b then c else γ).range
  have hO : IsOpen (⋃ b, d b)ᶜ := (isClosed_iUnion_of_finite fun b =>
    ((SimpleClosedCurve.isCompact_range _).image hv.continuous).isClosed).isOpen_compl
  obtain ⟨p, hp, q, -, hpq⟩ := Finset.one_lt_card.1 (hP ▸ one_lt_two)
  have : Nontrivial (standard 1) := ⟨p, q, hpq⟩
  have hd : (⋃ b, d b)ᶜ ∩ (univ \ ↑P) = Subtype.val '' ((⋃ _ : Fin 1, c.range)ᶜ \ γ.range) := by
    ext x
    constructor
    · rintro ⟨hx, -, hxP⟩
      refine ⟨⟨x, hxP⟩, ⟨fun h => ?_, fun h => ?_⟩, rfl⟩
      · exact hx (mem_iUnion.2 ⟨true, _, (iUnion_const c.range).subset h, rfl⟩)
      · exact hx (mem_iUnion.2 ⟨false, _, h, rfl⟩)
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      refine ⟨fun h => ?_, trivial, y.2⟩
      obtain ⟨b, z, hz, e⟩ := mem_iUnion.1 h
      obtain rfl := Subtype.val_injective e
      cases b
      exacts [hy' hz, hy (mem_iUnion.2 ⟨0, hz⟩)]
  have hU : IsConnected (⋃ b, d b)ᶜ := by
    refine ⟨⟨p, fun h => ?_⟩, (hpre.image _ hv.continuous.continuousOn).subset_closure
      (hd ▸ inter_subset_left)
      (hd ▸ (dense_univ.sdiff_finite P.finite_toSet).open_subset_closure_inter hO)⟩
    obtain ⟨b, y, -, rfl⟩ := mem_iUnion.1 h
    exact y.2 hp
  obtain ⟨h, hh, -⟩ := FurtherTheory.CutPieces.exists_isOfType_compl hS (c := d)
    (fun b => (SimpleClosedCurve.isSimpleClosedCurve_range _).image hv.isEmbedding)
    (fun b b' hb => by
      refine (disjoint_image_iff hv.injective).2 ?_
      cases b <;> cases b'
      exacts [absurd rfl hb, (hγ 0).symm, hγ 0, absurd rfl hb]) hU
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hh
  omega

end AdditionalLemmas.Lego
