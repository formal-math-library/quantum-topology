/-
The paths of the pairs of a triangle along a side.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.EdgeTurns
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.EdgeIsotopy
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.PairTurns
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Segments

/-!
# Pairs along a side

The pairs of a triangle over the middle of a side lie over the pairs of its fibre in the planes at
the two ends.  An isotopy of the edge, in either direction, gives paths of the one pair to the
other in the circle, whose turns in any coordinate of the circle are the turns along the side.

## Main results

* `Canon.ShadowRow.bijOn_fibrePoint_planePair`: the pair over the middle of a side.
* `Canon.ShadowRow.exists_sidePath`: the paths.
-/

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {A : E → Bool → Set E}
  (hcard : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) {t : Finset E}

include hcard

/-- The points of a piece of a triangle over the middle of a side are over the whole fibre. -/
theorem bijOn_fibrePoint_side {v a c : E} (ht : ({v, a, c} : Finset E) ∈ facesAt K X v 3) :
    BijOn (fibrePoint K {v, a, c}) (levelFibre K X {v, a} ∩ levelPiece K X {v, a, c})
      (levelFibre K X {v, a, c}) := by
  obtain ⟨hA, hB, -, hu⟩ := pair_mem_facesAt ht
  have hb := bijOn_pathPlace hcard ht hA hB hu
  have hmem : ∀ y ∈ levelFibre K X {v, a} ∩ levelPiece K X {v, a, c},
      y ∈ cornerPiece K X v ∩ levelPiece K X {v, a, c} := fun y hy =>
    ⟨levelFibre_subset_cornerPiece hA hy.1, hy.2⟩
  refine ⟨fun y hy => (hb.mapsTo (hmem y hy)).2, fun y hy z hz e => ?_, fun z hz => ?_⟩
  · refine hb.injOn (hmem y hy) (hmem z hz) (Prod.ext ?_ e)
    show pathPlace K {v, a, c} {v, a} {v, c} y = pathPlace K {v, a, c} {v, a} {v, c} z
    rw [(mem_levelFibre_iff_pathPlace hcard ht hA hB hu (hmem y hy)).1 hy.1,
      (mem_levelFibre_iff_pathPlace hcard ht hA hB hu (hmem z hz)).1 hz.1]
  · obtain ⟨y, hy, e⟩ := hb.surjOn
      (show ((0 : ℝ), z) ∈ _ from ⟨⟨le_rfl, zero_le_one⟩, hz⟩)
    exact ⟨y, ⟨(mem_levelFibre_iff_pathPlace hcard ht hA hB hu hy).2 (congrArg Prod.fst e), hy.2⟩,
      congrArg Prod.snd e⟩

/-- The pair of a triangle over the middle of a side lies over the pair in its fibre. -/
theorem bijOn_fibrePoint_planePair {v : E} (ht : t ∈ facesAt K X v 3) {w : E} (hw : w ∈ t) (hne : v ≠ w)
    (hfull : ∀ b, ∀ x ∈ levelPiece K X t, fibrePoint K t x ∈ A v b ↔ x ∈ A v b) :
    BijOn (fibrePoint K t) (planePair K X A v w t)
      (levelFibre K X t ∩ (A v true ∩ A v false)) := by
  obtain ⟨z, hz⟩ : ∃ z, ({v, w, z} : Finset E) = t := by
    have hsub : ({v, w} : Finset E) ⊆ t := by simp [Finset.insert_subset_iff, ht.2.1, hw]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1
      (show (t \ {v, w}).card = 1 by
        rw [Finset.card_sdiff_of_subset hsub, ht.2.2, Finset.card_pair hne])
    refine ⟨z, ?_⟩
    rw [← Finset.union_sdiff_of_subset hsub, hz]
    ext; simp
  subst hz
  have hb := bijOn_fibrePoint_side hcard ht
  refine ⟨fun y hy => ⟨hb.mapsTo hy.1, (hfull true y hy.1.2).2 hy.2.1,
    (hfull false y hy.1.2).2 hy.2.2⟩, hb.injOn.mono fun y hy => hy.1, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hb.surjOn hx.1
  exact ⟨y, ⟨hy, (hfull true y hy.2).1 hx.2.1, (hfull false y hy.2).1 hx.2.2⟩, rfl⟩

/-- **The paths along a side.**  An isotopy of the edge `v w`, in one direction, gives paths in the
coordinate `ν` from the pair of `t` at `v` to that at `w`, whose turns in any coordinate are the
turns along the side. -/
theorem exists_sidePath [FiniteDimensional ℝ E] (hK : K.faces.Finite) {v w : E} (hne : v ≠ w) (ht : t ∈ facesAt K X v 3)
    (hw : w ∈ t) (hfull : ∀ u ∈ t, ∀ b, ∀ x ∈ levelPiece K X t,
      fibrePoint K t x ∈ A u b ↔ x ∈ A u b)
    {Ψ : E → E → ℝ → E → E}
    (hΨ : ∀ p q, ({p, q} : Finset E) ∈ (restrict K X).faces → WellOrderingRel p q →
      IsEdgeIsotopy K X A p q (Ψ p q))
    {ν : E → Circle} (hν : ContinuousOn ν (levelFibre K X t)) (hνi : InjOn ν (levelFibre K X t))
    {p₀ p₁ q₀ q₁ : E} (hp : levelFibre K X t ∩ (A v true ∩ A v false) = {p₀, p₁}) (hp' : p₀ ≠ p₁)
    (hq : levelFibre K X t ∩ (A w true ∩ A w false) = {q₀, q₁}) (hq' : q₀ ≠ q₁) :
    ∃ x : Fin 2 → ℝ → Circle, (∀ i, ContinuousOn (x i) (Icc 0 1)) ∧
      ({x 0 0, x 1 0} : Set Circle) = {ν p₀, ν p₁} ∧ ({x 0 1, x 1 1} : Set Circle) = {ν q₀, ν q₁} ∧
      x 0 1 ≠ x 1 1 ∧
      turnsAlong (fun σ => x 0 σ * x 1 σ) 0 1 = edgeTurns K X A ν Ψ v w t ∧
      ∀ (B : Circle → Circle) (ν' : E → Circle), Continuous B →
        (∀ z ∈ levelFibre K X t, ν' z = B (ν z)) →
        turnsAlong (fun σ => B (x 0 σ) * B (x 1 σ)) 0 1 = edgeTurns K X A ν' Ψ v w t := by
  have hf : ({v, w} : Finset E) ∈ (restrict K X).faces :=
    (restrict K X).down_closed ht.1 (by simp [Finset.insert_subset_iff, ht.2.1, hw]) ⟨v, by simp⟩
  -- one direction
  have key : ∀ (v w : E), v ≠ w → t ∈ facesAt K X v 3 → w ∈ t →
      ({v, w} : Finset E) ∈ (restrict K X).faces → WellOrderingRel v w →
      ∀ p₀ p₁ q₀ q₁, levelFibre K X t ∩ (A v true ∩ A v false) = {p₀, p₁} → p₀ ≠ p₁ →
        levelFibre K X t ∩ (A w true ∩ A w false) = {q₀, q₁} → q₀ ≠ q₁ →
      ∃ y₀ y₁ : E, planePair K X A v w t = {y₀, y₁} ∧ y₀ ≠ y₁ ∧
        (∀ y ∈ ({y₀, y₁} : Set E),
          ContinuousOn (fun σ => ν (fibrePoint K t (Ψ v w σ y))) (Icc 0 1) ∧
          ∀ σ ∈ Icc (0 : ℝ) 1, fibrePoint K t (Ψ v w σ y) ∈ levelFibre K X t) ∧
        ({fibrePoint K t (Ψ v w 0 y₀), fibrePoint K t (Ψ v w 0 y₁)} : Set E) = {p₀, p₁} ∧
        ({fibrePoint K t (Ψ v w 1 y₀), fibrePoint K t (Ψ v w 1 y₁)} : Set E) = {q₀, q₁} ∧
        fibrePoint K t (Ψ v w 0 y₀) ≠ fibrePoint K t (Ψ v w 0 y₁) ∧
        fibrePoint K t (Ψ v w 1 y₀) ≠ fibrePoint K t (Ψ v w 1 y₁) := by
    intro v w hne ht hw hf hlt p₀ p₁ q₀ q₁ hp hp' hq hq'
    have hE := hΨ v w hf hlt
    have hv := bijOn_fibrePoint_planePair hcard ht hw hne (hfull v ht.2.1)
    have htw : t ∈ facesAt K X w 3 := ⟨ht.1, hw, ht.2.2⟩
    have hwb := bijOn_fibrePoint_planePair hcard htw ht.2.1 hne.symm (hfull w hw)
    rw [hp] at hv
    rw [hq] at hwb
    obtain ⟨y₀, hy₀, e₀⟩ := hv.surjOn (show p₀ ∈ ({p₀, p₁} : Set E) from .inl rfl)
    obtain ⟨y₁, hy₁, e₁⟩ := hv.surjOn (show p₁ ∈ ({p₀, p₁} : Set E) from .inr rfl)
    have hpair : planePair K X A v w t = {y₀, y₁} := by
      refine Subset.antisymm (fun y hy => ?_) (by rintro y (rfl | rfl) <;> assumption)
      rcases hv.mapsTo hy with h | h
      exacts [.inl (hv.injOn hy hy₀ (h.trans e₀.symm)), .inr (hv.injOn hy hy₁ (h.trans e₁.symm))]
    have hy : y₀ ≠ y₁ := fun e => hp' (e₀ ▸ e₁ ▸ e ▸ rfl)
    have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hm₀ := hE.image_planePair ht hw hy₀
    have hm₁ := hE.image_planePair ht hw hy₁
    have hne₁ : fibrePoint K t (Ψ v w 1 y₀) ≠ fibrePoint K t (Ψ v w 1 y₁) := fun e =>
      hy ((hE.bijOn 1 h01).injOn hy₀.1.1 hy₁.1.1 (hwb.injOn hm₀ hm₁ e))
    refine ⟨y₀, y₁, hpair, hy, fun y hy => ?_, ?_, ?_, ?_, hne₁⟩
    · rw [← hpair] at hy
      obtain ⟨⟨hyF, hyt⟩, -⟩ := hy
      have hmt : ∀ σ ∈ Icc (0 : ℝ) 1, Ψ v w σ y ∈ levelPiece K X t := fun σ hσ =>
        hE.keeps t ht hw σ hσ ⟨hyF, hyt⟩
      have hfib : ∀ σ ∈ Icc (0 : ℝ) 1, fibrePoint K t (Ψ v w σ y) ∈ levelFibre K X t :=
        fun σ hσ => (fibrePoint_spec ht.1.2 ⟨v, ht.2.1⟩ (hmt σ hσ)).1
      refine ⟨hν.comp (((continuousOn_fibrePoint hK t).mono fun x hx => hx.1.1).comp
        (hE.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun σ hσ => ⟨hσ, hyF⟩) hmt) hfib, hfib⟩
    · rw [hE.zero _ hy₀.1.1, hE.zero _ hy₁.1.1, e₀, e₁]
    · have a := hwb.mapsTo hm₀
      have b := hwb.mapsTo hm₁
      simp only [mem_insert_iff, mem_singleton_iff] at a b
      rcases a with a | a <;> rcases b with b | b <;> rw [a, b] at hne₁ ⊢ <;>
        first | exact absurd rfl hne₁ | exact pair_comm _ _
    · rw [hE.zero _ hy₀.1.1, hE.zero _ hy₁.1.1, e₀, e₁]
      exact hp'
  rcases trichotomous_of WellOrderingRel v w with hlt | he | hgt
  · obtain ⟨y₀, y₁, hpair, hy, hcont, h0, h1, -, hne₁⟩ :=
      key v w hne ht hw hf hlt p₀ p₁ q₀ q₁ hp hp' hq hq'
    set x : Fin 2 → ℝ → Circle := fun i σ => ν (fibrePoint K t (Ψ v w σ (![y₀, y₁] i))) with hx
    have hx0 : x 0 = fun σ => ν (fibrePoint K t (Ψ v w σ y₀)) := rfl
    have hx1 : x 1 = fun σ => ν (fibrePoint K t (Ψ v w σ y₁)) := rfl
    have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine ⟨x, fun i => ?_, ?_, ?_, fun e => hne₁ (hνi ((hcont y₀ (.inl rfl)).2 1 h1I)
      ((hcont y₁ (.inr rfl)).2 1 h1I) e), ?_, fun B ν' hB hν' => ?_⟩
    · fin_cases i
      exacts [(hcont y₀ (.inl rfl)).1, (hcont y₁ (.inr rfl)).1]
    · rw [← image_pair, ← h0, image_pair]; rfl
    · rw [← image_pair, ← h1, image_pair]; rfl
    · rw [edgeTurns_of_rel hlt, sideTurns_eq_turnsAlong]
      refine congrArg (fun f => turnsAlong f 0 1) (funext fun σ => ?_)
      rw [pairAngle, hpair, finprod_mem_pair hy, hx0, hx1]
    · rw [edgeTurns_of_rel hlt, sideTurns_eq_turnsAlong]
      refine turnsAlong_congr fun σ hσ => ?_
      rw [uIcc_of_le zero_le_one] at hσ
      rw [pairAngle, hpair, finprod_mem_pair hy, hx0, hx1,
        hν' _ ((hcont y₀ (.inl rfl)).2 σ hσ), hν' _ ((hcont y₁ (.inr rfl)).2 σ hσ)]
  · exact absurd he hne
  · obtain ⟨y₀, y₁, hpair, hy, hcont, h0, h1, hne₀, -⟩ := key w v hne.symm ⟨ht.1, hw, ht.2.2⟩
      ht.2.1 (Finset.pair_comm v w ▸ hf) hgt q₀ q₁ p₀ p₁ hq hq' hp hp'
    set z : Fin 2 → ℝ → Circle := fun i σ => ν (fibrePoint K t (Ψ w v σ (![y₀, y₁] i))) with hz
    have hrev : MapsTo (fun σ : ℝ => 1 - σ) (Icc 0 1) (Icc 0 1) := fun σ hσ => by
      constructor <;> linarith [hσ.1, hσ.2]
    have hzc : ∀ i, ContinuousOn (z i) (Icc 0 1) := fun i => by
      fin_cases i
      exacts [(hcont y₀ (.inl rfl)).1, (hcont y₁ (.inr rfl)).1]
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    -- the paths run back
    have hback : ∀ f : ℝ → Circle, ContinuousOn f (Icc 0 1) →
        turnsAlong (fun σ => f (1 - σ)) 0 1 = -turnsAlong f 0 1 := fun f hf => by
      obtain ⟨L, hL, hLe⟩ := exists_turns
        (f := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict f)) hf.domRestrict.Icc_extend'
      have he : ∀ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * L s) = f s := fun s hs => by
        rw [hLe, IccExtend_of_mem _ _ hs]; rfl
      rw [turnsAlong_eq (L := fun σ => L (1 - σ)) (hL.comp (by fun_prop)).continuousOn
          fun σ hσ => he _ (hrev (uIcc_of_le zero_le_one (α := ℝ) ▸ hσ)),
        turnsAlong_eq hL.continuousOn fun σ hσ => he _ (uIcc_of_le zero_le_one (α := ℝ) ▸ hσ)]
      norm_num
    refine ⟨fun i σ => z i (1 - σ), fun i => (hzc i).comp (by fun_prop) hrev, ?_, ?_, ?_, ?_,
      fun B ν' hB hν' => ?_⟩
    · simp only [sub_zero]
      rw [← image_pair, ← h1, image_pair]; rfl
    · simp only [sub_self]
      rw [← image_pair, ← h0, image_pair]; rfl
    · simp only [sub_self]
      exact fun e => hne₀ (hνi ((hcont y₀ (.inl rfl)).2 0 h0I) ((hcont y₁ (.inr rfl)).2 0 h0I) e)
    · rw [hback (fun σ => z 0 σ * z 1 σ) ((hzc 0).mul (hzc 1)), edgeTurns_swap hne.symm,
        edgeTurns_of_rel hgt, sideTurns_eq_turnsAlong]
      refine congrArg (fun f => -turnsAlong f 0 1) (funext fun σ => ?_)
      rw [pairAngle, hpair, finprod_mem_pair hy]
      rfl
    · rw [hback (fun σ => B (z 0 σ) * B (z 1 σ))
        ((hB.comp_continuousOn (hzc 0)).mul (hB.comp_continuousOn (hzc 1))),
        edgeTurns_swap hne.symm, edgeTurns_of_rel hgt, sideTurns_eq_turnsAlong, neg_inj]
      refine turnsAlong_congr fun σ hσ => ?_
      rw [uIcc_of_le zero_le_one] at hσ
      rw [pairAngle, hpair, finprod_mem_pair hy, hν' _ ((hcont y₀ (.inl rfl)).2 σ hσ),
        hν' _ ((hcont y₁ (.inr rfl)).2 σ hσ)]
      rfl

end Canon.ShadowRow

end
