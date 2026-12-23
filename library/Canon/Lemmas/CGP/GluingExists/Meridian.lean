/-
Meridian discs of a joined drawing.
-/
import Canon.Lemmas.CGP.GluingExists.Fibre
import Canon.Lemmas.RibbonGraph.TransverseDisc

/-!
# Meridian discs of a joined drawing

A ribbon of a joined drawing is not contained in the part of the segments at the seam: it has a
point in the lowest quarter or in the upper half which comes from an inner point of a ribbon of
one of the two drawings.  A small disc across that ribbon, retracted, is a meridian disc of the
ribbon of the joined drawing.

## Main results

* `CGP.GluingExists.exists_meridianDisc_of_retract`: discs of a retracted drawing.
* `CGP.GluingExists.Seams.exists_mem_dom_notMem`: a ribbon leaves the seam.
* `CGP.GluingExists.Seams.exists_meridian`: every ribbon of a joined drawing has a meridian disc
  shared with one of the two drawings.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP.GluingExists

variable {r : ℕ} [NeZero r]

/-- If near a point of a ribbon a drawing is another drawing retracted, then a small disc across
the ribbon of the other drawing retracts to a meridian disc of the ribbon. -/
theorem exists_meridianDisc_of_retract {E E' F F' : Boundary (WeightModuleB r)}
    (D : Diagram E E') (P : Diagram F F') {k c : ℝ} (hk : 0 < k) {ρ : Fin D.graph.ribbons}
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {y : ℝ × ℝ × ℝ} (hy : retract k c y = D.strand ρ s)
    (hend : ∀ b : Fin P.graph.ribbons × Bool, P.strand b.1 (level b.2) ≠ y)
    (hfig : {z ∈ D.figure.1 | z.1 = D.strand ρ s} ⊆
      retractPoint k c '' {w ∈ P.figure.1 | w.1 = y})
    {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hmem : D.strand ρ s ∈ V)
    (hsupp : ∀ q, retract k c q ∈ V → retract k c q ∈ D.support → q ∈ P.support) :
    ∃ (ρ' : Fin P.graph.ribbons) (u v : ℝ × ℝ × ℝ), P.IsMeridianDisc ρ' y u v ∧
      P.colouring.ribbon ρ' = D.colouring.ribbon ρ ∧
      D.IsMeridianDisc ρ (D.strand ρ s) (retract k 0 u) (retract k 0 v) ∧
      ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → retract k c (y + a • u + b • v) ∈ V ∧
        retract k c (y + a • u + b • v) = D.strand ρ s + a • retract k 0 u + b • retract k 0 v := by
  obtain ⟨w, ⟨⟨ρ', s', hs', a₀, ha₀, b₀, -, c₀, rfl⟩, hw⟩, e⟩ := hfig
    (show ((D.strand ρ s, ((1 : ℝ) * outward (D.graph.dir ρ)) • deriv (D.strand ρ) s,
        (1 : ℝ) • D.framing ρ s + (0 : ℝ) • deriv (D.strand ρ) s, D.colouring.ribbon ρ) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∈
          {z ∈ D.figure.1 | z.1 = D.strand ρ s} from
      ⟨⟨ρ, s, Ioo_subset_Icc_self hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩)
  obtain rfl : P.strand ρ' s' = y := hw
  have hcol : P.colouring.ribbon ρ' = D.colouring.ribbon ρ := congrArg (fun z => z.2.2.2) e
  have hvel : retract k 0 ((a₀ * outward (P.graph.dir ρ')) • deriv (P.strand ρ') s') =
      ((1 : ℝ) * outward (D.graph.dir ρ)) • deriv (D.strand ρ) s := congrArg (fun z => z.2.1) e
  have hs'' : s' ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs'.1 fun h => hend (ρ', false) (by simp [level, ← h]),
      lt_of_le_of_ne hs'.2 fun h => hend (ρ', true) (by simp [level, h])⟩
  have hc : Continuous (retract k c) := by unfold retract; fun_prop
  obtain ⟨u, v, havoid, hdet, hU⟩ := P.exists_transverse_disc_at ρ' hs'' (hV.preimage hc)
    (show retract k c (P.strand ρ' s') ∈ V from hy.symm ▸ hmem)
  have hlin : ∀ a b : ℝ, retract k c (P.strand ρ' s' + a • u + b • v) =
      D.strand ρ s + a • retract k 0 u + b • retract k 0 v := fun a b => by
    rw [← hy]
    simp only [retract, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    exact ⟨trivial, trivial, by ring⟩
  refine ⟨ρ', u, v, ⟨s', hs'', rfl, havoid, hdet⟩, hcol, ⟨s, hs, rfl, ?_, ?_⟩,
    fun a b hab => ⟨hU a b hab, hlin a b⟩⟩
  · intro a b hab h
    rw [← hlin] at h
    exact havoid a b hab (hsupp _ (hU a b hab) h)
  · rw [one_mul] at hvel
    have e3 : det3 (retract k 0 u) (retract k 0 v)
        (retract k 0 ((a₀ * outward (P.graph.dir ρ')) • deriv (P.strand ρ') s')) =
        k * a₀ * det3 u v (outward (P.graph.dir ρ') • deriv (P.strand ρ') s') := by
      simp only [det3, retract, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [← hvel, e3]
    positivity

variable {R S T : DecoratedSurface r}
  {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
  {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {P : CobordismGraph (S := R) (S' := S) W₁}
  {Q : CobordismGraph (S := S) (S' := T) W₂}

namespace Seams

variable (A : Seams j₁ j₂ P Q)

/-- **A ribbon leaves the seam**: an inner point of it is in the lowest quarter or in the upper
half, off the redrawn parts, and outside any given finite set. -/
theorem exists_mem_dom_notMem (ρ : Fin A.drawing.graph.ribbons) {F : Set (ℝ × ℝ × ℝ)}
    (hF : F.Finite) :
    ∃ s ∈ Ioo (0 : ℝ) 1, A.drawing.strand ρ s ∈ A.lowDom ∪ A.highDom ∧
      A.drawing.strand ρ s ∉ F := by
  set γ := A.drawing.strand ρ
  have hγ : Continuous γ := (A.drawing.strand_contDiff ρ).continuous
  suffices h : ∃ s ∈ Ioo (0 : ℝ) 1, γ s ∈ A.lowDom ∪ A.highDom by
    obtain ⟨s, hs, hsd⟩ := h
    have hinj : InjOn γ (Ioo (0 : ℝ) 1 ∩ γ ⁻¹' (A.lowDom ∪ A.highDom)) := by
      intro a ha b hb e
      rcases (A.drawing.strand_injective ρ ρ a b (Ioo_subset_Icc_self ha.1)
        (Ioo_subset_Icc_self hb.1) e).2 with h | ⟨-, h⟩
      · exact h
      · refine absurd h (abs_lt.2 ⟨?_, ?_⟩).ne <;> linarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]
    obtain ⟨-, ⟨t, ht, rfl⟩, htF⟩ := (((infinite_of_mem_nhds s ((isOpen_Ioo.inter
      ((A.isOpen_lowDom.union A.isOpen_highDom).preimage hγ)).mem_nhds ⟨hs, hsd⟩)).image
      hinj).sdiff hF).nonempty
    exact ⟨t, ht.1, ht.2, htF⟩
  by_contra hno
  push Not at hno
  have : Finite ↥S.marks := S.finite_marks.to_subtype
  have hcore : ∀ i, Continuous (A.core i) := fun i => by
    have := (A.path_smooth i).1.continuous
    unfold core
    fun_prop
  set K : Set (ℝ × ℝ × ℝ) := ⋃ i, A.core i ''
    (Icc (A.joint i).lo (A.joint i).hi ∩ {z | |(A.joint i).level z| ≤ A.width})
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.inter_right (isClosed_le ((A.joint i).contDiff_level.continuous.abs)
      continuous_const)).image (hcore i)).isClosed
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    refine fun s hs => closure_minimal (fun t ht => ?_) (hKc.preimage hγ) hs
    have hsupp : γ t ∈ A.drawing.support :=
      Or.inl (mem_iUnion.2 ⟨ρ, t, Ioo_subset_Icc_self ht, rfl⟩)
    have hcube : γ t ∈ openCube :=
      A.drawing.strand_mem_openCube ρ t (Ioo_subset_Icc_self ht) fun e _ he => by
        cases e <;> simp [level] at he <;> linarith [ht.1, ht.2]
    rcases A.support_cases ⟨hsupp, hcube⟩ with ⟨y, -, -, h⟩ | ⟨y, -, -, h⟩ | ⟨i, z, hz, e⟩
    · exact absurd (Or.inl h) (hno t ht)
    · exact absurd (Or.inr h) (hno t ht)
    refine mem_iUnion.2 ⟨i, z, ⟨hz, show |(A.joint i).level z| ≤ A.width from
      abs_le.2 ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩⟩, e⟩
    · exact hno t ht (Or.inl (e ▸ A.mem_lowDom_of_joint ((A.joint i).core_mem z hz) h))
    · exact hno t ht (Or.inr (e ▸ A.mem_highDom_of_joint ((A.joint i).core_mem z hz) h))
  -- the highest point of the ribbon on one segment
  obtain ⟨i, z₀, ⟨hz₀, -⟩, e₀⟩ := mem_iUnion.1 (hK (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hZ : IsCompact (Icc (A.joint i).lo (A.joint i).hi ∩
      A.core i ⁻¹' (γ '' Icc (0 : ℝ) 1)) :=
    isCompact_Icc.inter_right ((isCompact_Icc.image hγ).isClosed.preimage (hcore i))
  obtain ⟨z₁, ⟨hz₁, s₁, hs₁, e₁⟩, hmax⟩ := hZ.exists_isGreatest
    ⟨z₀, hz₀, 1 / 2, ⟨by norm_num, by norm_num⟩, e₀.symm⟩
  have hlev : |(A.joint i).level z₁| ≤ A.width := by
    obtain ⟨k, z, ⟨hz, hzw⟩, ek⟩ := mem_iUnion.1 (hK s₁ hs₁)
    rw [e₁] at ek
    obtain rfl : z = z₁ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ek
    obtain rfl : k = i := by
      by_contra hne
      exact Set.disjoint_left.1 (A.disjoint_region hne)
        ((A.joint k).dom_subset (show A.core i z ∈ (A.joint k).dom from
          ek ▸ ((A.joint k).core_mem z hz : A.core k z ∈ _))).1
        ((A.joint i).dom_subset ((A.joint i).core_mem z hz₁)).1
    exact hzw
  have hlt : z₁ < (A.joint i).hi := lt_of_le_of_ne hz₁.2 fun h => by
    rw [h] at hlev
    linarith [(A.joint i).level_hi, (abs_le.1 hlev).2]
  -- above it other ribbons follow the segment
  set O : Set (ℝ × ℝ × ℝ) :=
    ⋃ r : {r : Fin A.drawing.graph.ribbons // r ≠ ρ}, A.drawing.strand r '' Icc 0 1
  have hO : IsClosed O := isClosed_iUnion_of_finite fun r =>
    (isCompact_Icc.image (A.drawing.strand_contDiff r.1).continuous).isClosed
  have h₁ : A.core i z₁ ∈ O := by
    refine closure_minimal (s := Ioc z₁ (A.joint i).hi) (fun z hz => ?_)
      (hO.preimage (hcore i)) (by rw [closure_Ioc hlt.ne]; exact left_mem_Icc.2 hlt.le)
    have hzI : z ∈ Icc (A.joint i).lo (A.joint i).hi := ⟨hz₁.1.trans hz.1.le, hz.2⟩
    obtain ⟨r', s', hs', a, -, b, -, c, e⟩ := A.core_mem_figure i hzI
    have e' : A.core i z = A.drawing.strand r' s' := congrArg Prod.fst e
    refine mem_iUnion.2 ⟨⟨r', fun hr => ?_⟩, s', hs', e'.symm⟩
    exact not_le.2 hz.1 (hmax ⟨hzI, s', hs', by rw [e', hr]⟩)
  obtain ⟨⟨r', hr'⟩, s', hs', e'⟩ := mem_iUnion.1 h₁
  exact hr' (A.drawing.strand_injective r' ρ s' s₁ hs' hs₁ (e'.trans e₁.symm)).1

/-- **Meridians of the joined drawing.**  Every ribbon of the joined drawing has a meridian disc
in the neighbourhood which the embedding carries to the image of a meridian disc of one of the two
drawings, about a ribbon of the same colour. -/
theorem exists_meridian (ρ : Fin A.drawing.graph.ribbons) :
    ∃ (h : A.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ), A.drawing.IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ A.nhd) ∧
      ((∃ (h' : P.nhd.Nonempty) (ρ' : Fin P.diagram.graph.ribbons) (p' u' v' : ℝ × ℝ × ℝ),
          P.diagram.IsMeridianDisc ρ' p' u' v' ∧
          (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p' + a • u' + b • v' ∈ P.nhd) ∧
          P.diagram.colouring.ribbon ρ' = A.drawing.colouring.ribbon ρ ∧
          ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
            A.chart h (p + a • u + b • v) = j₁ (P.chart h' (p' + a • u' + b • v'))) ∨
        ∃ (h' : Q.nhd.Nonempty) (ρ' : Fin Q.diagram.graph.ribbons) (p' u' v' : ℝ × ℝ × ℝ),
          Q.diagram.IsMeridianDisc ρ' p' u' v' ∧
          (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p' + a • u' + b • v' ∈ Q.nhd) ∧
          Q.diagram.colouring.ribbon ρ' = A.drawing.colouring.ribbon ρ ∧
          ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
            A.chart h (p + a • u + b • v) = j₂ (Q.chart h' (p' + a • u' + b • v'))) := by
  obtain ⟨s, hs, hd, hF⟩ := A.exists_mem_dom_notMem ρ
    ((finite_range fun b : Fin P.diagram.graph.ribbons × Bool =>
      quarter (P.diagram.strand b.1 (level b.2))).union
    (finite_range fun b : Fin Q.diagram.graph.ribbons × Bool =>
      squeeze true (Q.diagram.strand b.1 (level b.2))))
  rw [mem_union, not_or] at hF
  rcases hd with hd | hd
  · have hy : quarter (lowCoord (A.drawing.strand ρ s)) = A.drawing.strand ρ s := by
      simp [quarter, lowCoord]
    obtain ⟨ρ', u, v, hP, hcol, hD, hV⟩ := exists_meridianDisc_of_retract A.drawing P.diagram
      (by norm_num : (0 : ℝ) < 1 / 4) hs ((quarter_eq_retract _).symm.trans hy)
      (fun b e => hF.1 ⟨b, (congrArg quarter e).trans hy⟩)
      ((A.figure_at_low hd.1.2.2.2).le.trans_eq' (by rw [hy])) A.isOpen_lowDom hd
      fun q hq hqs => by
        have hz := A.lt_of_mem_lowDom hq
        rw [← quarter_eq_retract] at hz hqs
        rcases A.mem_support_iff.1 hqs with ⟨y, hy', e⟩ | ⟨i, t, ht, e⟩ | ⟨y, hy', e⟩
        · rwa [← lowCoord_quarter q, ← e, lowCoord_quarter]
        · have : t = (quarter q).2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
          linarith [ht.1]
        · have : (1 + y.2.2) / 2 = (quarter q).2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
          rcases mem_openCube_or_face Q.diagram hy' with hc | ⟨top, a, -, rfl⟩
          · linarith [hc.2.1]
          · cases top <;> simp [level] at this <;> linarith
    have hPn : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
        lowCoord (A.drawing.strand ρ s) + a • u + b • v ∈ P.nhd := fun a b hab => by
      have h := (hV a b hab).1.1.1
      rwa [← quarter_eq_retract, lowCoord_quarter] at h
    have h' : P.nhd.Nonempty := ⟨_, hd.1.1⟩
    have hn : A.nhd.Nonempty := ⟨_, Or.inl (Or.inl hd)⟩
    refine ⟨hn, _, _, _, hD, fun a b hab => ?_,
      Or.inl ⟨h', ρ', _, u, v, hP, hPn, hcol, fun a b hab => ?_⟩⟩
    · exact (hV a b hab).2 ▸ Or.inl (Or.inl (hV a b hab).1)
    · rw [← (hV a b hab).2, A.chart_low _ h' (hV a b hab).1, ← quarter_eq_retract,
        lowCoord_quarter]
  · have hy : squeeze true (highCoord (A.drawing.strand ρ s)) = A.drawing.strand ρ s := by
      simp [squeeze, highCoord, level]
    obtain ⟨ρ', u, v, hQ, hcol, hD, hV⟩ := exists_meridianDisc_of_retract A.drawing Q.diagram
      (by norm_num : (0 : ℝ) < 1 / 2) hs ((squeeze_eq_retract _).symm.trans hy)
      (fun b e => hF.2 ⟨b, (congrArg (squeeze true) e).trans hy⟩)
      ((A.figure_at_high hd.1.2.2.1).le.trans_eq' (by rw [hy])) A.isOpen_highDom hd
      fun q hq hqs => by
        have hz := A.lt_of_mem_highDom hq
        rw [← squeeze_eq_retract] at hz hqs
        rcases A.mem_support_iff.1 hqs with ⟨y, hy', e⟩ | ⟨i, t, ht, e⟩ | ⟨y, hy', e⟩
        · have : y.2.2 / 4 = (squeeze true q).2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
          rcases mem_openCube_or_face P.diagram hy' with hc | ⟨top, a, -, rfl⟩
          · linarith [hc.2.2]
          · cases top <;> simp [level] at this <;> linarith
        · have : t = (squeeze true q).2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
          linarith [ht.2]
        · rwa [← squeeze_injective true e]
    have hQn : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
        highCoord (A.drawing.strand ρ s) + a • u + b • v ∈ Q.nhd := fun a b hab => by
      have h := (hV a b hab).1.1.1
      rwa [← squeeze_eq_retract, highCoord_squeeze] at h
    have h' : Q.nhd.Nonempty := ⟨_, hd.1.1⟩
    have hn : A.nhd.Nonempty := ⟨_, Or.inl (Or.inr hd)⟩
    refine ⟨hn, _, _, _, hD, fun a b hab => ?_,
      Or.inr ⟨h', ρ', _, u, v, hQ, hQn, hcol, fun a b hab => ?_⟩⟩
    · exact (hV a b hab).2 ▸ Or.inl (Or.inr (hV a b hab).1)
    · rw [← (hV a b hab).2, A.chart_high _ h' (hV a b hab).1, ← squeeze_eq_retract,
        highCoord_squeeze]

end Seams

end CGP.GluingExists
