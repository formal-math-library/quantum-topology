/-
What prepared networks and model fragments show in the rectangle of a frame.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ModelCrossing
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.StandardColumns

/-!
# The contents of a frame

In the rectangle of a frame in which the fragments are replaced, a prepared network and a model
show the classes of the standard columns and of points of graphs over the levels, framed upwards.

## Main definitions

* `DefectTQFT.FRS.pointClass`: the coloured points with given position, direction and framing.
* `DefectTQFT.FRS.BulkFrame.contents`: the classes of columns and graphs in a frame.
* `DefectTQFT.FRS.middlePlaces`, `DefectTQFT.FRS.modelPlaces`: the graphs of the two networks.

## Main results

* `DefectTQFT.FRS.Network.IsPrepared.frameFigure_eq`, `DefectTQFT.FRS.frameFigure_fragmentModel`:
  the figures over the rectangle.
* `DefectTQFT.FRS.Network.IsPrepared.frameCoupons_eq`, `DefectTQFT.FRS.frameCoupons_fragmentModel`:
  the coupons meeting it.
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (level unitSquare)
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The places of the middle line of a prepared network in the rectangle, with their slopes. -/
def middlePlaces : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.1 = 2 ∧ p.1.2 ∈ Ioc (-9) 1 ∪ Ico 2 7 ∧ p.2 = 0}

/-- The places of the slice ribbons of a model in the rectangle, with their slopes. -/
def modelPlaces (a : ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | ∃ r : ExitRibbon, (r ≠ .left ∧ r ≠ .right) ∧
    p.1.2 ∈ Icc r.modelSpan.1 r.modelSpan.2 ∩ Ioo (-9) 7 ∧ p.1.1 = r.modelPlace a p.1.2 ∧
    p.2 = deriv (r.modelPlace a) p.1.2}

theorem middlePlaces_subset {p : (ℝ × ℝ) × ℝ} (hp : p ∈ middlePlaces) : p.1 ∈ coreRect := by
  obtain ⟨h1, h2, -⟩ := hp
  refine ⟨h1 ▸ ⟨by norm_num, by norm_num⟩, ?_⟩
  rcases h2 with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem modelPlaces_subset {a : ℝ → ℝ} (ha : IsBend a) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ modelPlaces a) : p.1 ∈ coreRect := by
  obtain ⟨r, -, ⟨hy, hy'⟩, hx, -⟩ := hp
  obtain ⟨h1, h2⟩ := r.modelPlace_mem ha hy
  exact ⟨hx ▸ ⟨by linarith, by linarith⟩, hy'⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ} {a : ℝ → ℝ}

/-- The coloured points at `x` with direction along `V` and framing in the class of `ν`. -/
def pointClass (x : X.carrier × ℝ) (V ν : EuclideanSpace ℝ (Fin 2) × ℝ) (c : C) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ, z = ⟨x, α • V, β • ν + γ • V, c⟩}

omit [RightRigidCategory C] in
theorem fst_of_mem_pointClass {x : X.carrier × ℝ} {V ν : EuclideanSpace ℝ (Fin 2) × ℝ} {c : C}
    {z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C} (hz : z ∈ pointClass x V ν c) : z.1 = x := by
  obtain ⟨_, _, _, _, _, rfl⟩ := hz
  rfl

omit [RightRigidCategory C] in
/-- Equivalent direction and framing give the same class. -/
theorem pointClass_congr (x : X.carrier × ℝ) (V ν : EuclideanSpace ℝ (Fin 2) × ℝ) (c : C)
    {l β : ℝ} (hl : 0 < l) (hβ : 0 < β) (γ : ℝ) :
    pointClass x (l • V) (β • ν + γ • V) c = pointClass x V ν c := by
  ext z
  constructor
  · rintro ⟨α', hα, β', hβ', γ', rfl⟩
    refine ⟨α' * l, mul_pos hα hl, β' * β, mul_pos hβ' hβ, β' * γ + γ' * l, ?_⟩
    rw [smul_smul, smul_add, smul_smul, smul_smul, smul_smul, add_smul, add_assoc]
  · rintro ⟨α', hα, β', hβ', γ', rfl⟩
    refine ⟨α' / l, div_pos hα hl, β' / β, div_pos hβ' hβ, (γ' - β' / β * γ) / l, ?_⟩
    simp only [smul_add, smul_smul, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hβ.ne', sub_smul,
      add_assoc, add_sub_cancel]

namespace BulkFrame

variable (D) {b : X.Bulk}

/-- The class of a point of a graph in the slice with the given slope, framed upwards. -/
def planarClass (F : BulkFrame X b) (p : (ℝ × ℝ) × ℝ) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  pointClass (F p.1, 0) (F.diff p.1 (p.2, 1), 0) (0, 1) A

/-- The class of a point of a standard column. -/
def columnClass (F : BulkFrame X b) (m κ : ℝ) (above : Bool) (s : ℝ) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  pointClass (F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above s)
    (curveVelocity (F.columnStrand (Real.sqrt (D.height (X.bulkPt b))) m above) s)
    (F.columnFraming κ above s) (if above then X.bulkLeft b else X.bulkRight b)

/-- The classes of the columns and of the given places. -/
def contents (F : BulkFrame X b) (m κ : ℝ) (P : Set ((ℝ × ℝ) × ℝ)) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | (∃ p ∈ P, z ∈ F.planarClass p) ∨
    ∃ above, ∃ s ∈ Ioc (0 : ℝ) 1, z ∈ F.columnClass D m κ above s}

end BulkFrame

namespace Network

variable {K N : Network X}

theorem pointClass_subset {h : X.carrier → ℝ} (r : Fin K.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hlt : (K.strand r s).2 ^ 2 < h (K.strand r s).1) :
    pointClass (K.strand r s) (curveVelocity (K.strand r) s) (K.framing r s)
      (K.colouring.ribbon r) ⊆ K.strandFigure h :=
  fun _ ⟨α, hα, β, hβ, γ, e⟩ => ⟨r, s, hs, hlt, α, hα, β, hβ, γ, e⟩

/-- A network which shows in the rectangle just the columns and the given places. -/
theorem frameFigure_eq_contents (h₀ : IsColumnData D F m κ) (b : X.Bulk) {P : Set ((ℝ × ℝ) × ℝ)}
    (hP : ∀ p ∈ P, p.1 ∈ coreRect)
    (hplace : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (K.strand r s).1 ∈ F b '' coreRect →
      (∃ p ∈ P, K.strand r s = (F b p.1, 0)) ∨ ∃ above, ∃ s' ∈ Icc (0 : ℝ) 1, K.strand r s =
        (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s')
    (hplanar : ∀ p ∈ P, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, K.strand r s = (F b p.1, 0) ∧
      K.framing r s = (0, 1) ∧ K.colouring.ribbon r = A ∧
      ∃ l : ℝ, 0 < l ∧
        curveVelocity (K.strand r) s = ((F b).diff p.1 (l * p.2, l), 0))
    (hcolumn : ∀ above, ∃ r,
      K.colouring.ribbon r = (if above then X.bulkLeft b else X.bulkRight b) ∧
      EqOn (K.strand r) ((F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above)
        (Icc 0 1) ∧
      EqOn (K.framing r) ((F b).columnFraming (κ b) above) (Icc 0 1)) :
    {z ∈ K.strandFigure D.height | z.1.1 ∈ F b '' coreRect} =
      (F b).contents D (m b) (κ b) P := by
  have hpl : ∀ p ∈ P, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, K.strand r s = (F b p.1, 0) ∧
      pointClass (K.strand r s) (curveVelocity (K.strand r) s) (K.framing r s)
        (K.colouring.ribbon r) = (F b).planarClass p := fun p hp => by
    obtain ⟨r, s, hs, he, hν, hA, l, hl, hv⟩ := hplanar p hp
    refine ⟨r, s, hs, he, ?_⟩
    have hv' : ((F b).diff p.1 (l * p.2, l), (0 : ℝ)) =
        l • (((F b).diff p.1 (p.2, 1), 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
      rw [Prod.smul_mk, smul_zero, ← map_smul]
      simp
    rw [he, hν, hA, hv, hv', BulkFrame.planarClass]
    simpa using pointClass_congr (F b p.1, (0 : ℝ)) ((F b).diff p.1 (p.2, 1), (0 : ℝ))
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) A hl one_pos 0
  have hco : ∀ above, ∀ s ∈ Icc (0 : ℝ) 1, ∃ r, K.strand r s =
      (F b).columnStrand (Real.sqrt (D.height (X.bulkPt b))) (m b) above s ∧
      pointClass (K.strand r s) (curveVelocity (K.strand r) s) (K.framing r s)
        (K.colouring.ribbon r) = (F b).columnClass D (m b) (κ b) above s := fun above s hs => by
    obtain ⟨r, hc, e1, e2⟩ := hcolumn above
    exact ⟨r, e1 hs, by rw [e1 hs, e2 hs, hc, curveVelocity_congr e1 hs]; rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨⟨r, s, hs, hlt, hz⟩, hmem⟩
    have hz' : z ∈ pointClass (K.strand r s) (curveVelocity (K.strand r) s) (K.framing r s)
        (K.colouring.ribbon r) := hz
    rw [fst_of_mem_pointClass hz'] at hmem
    rcases hplace r s hs hmem with ⟨p, hp, he⟩ | ⟨above, s', hs', he⟩
    · obtain ⟨r', s', hs', he', hcl⟩ := hpl p hp
      obtain ⟨rfl, rfl⟩ := K.strand_injective r r' s hs s' hs' (he.trans he'.symm)
      exact Or.inl ⟨p, hp, hcl ▸ hz'⟩
    · obtain ⟨r', he', hcl⟩ := hco above s' hs'
      obtain ⟨rfl, rfl⟩ := K.strand_injective r r' s hs s' hs' (he.trans he'.symm)
      refine Or.inr ⟨above, s, ⟨hs.1.lt_of_ne fun e => hlt.ne ?_, hs.2⟩, hcl ▸ hz'⟩
      rw [he', ← e]
      show (columnSide above * columnHeight _ _ 0) ^ 2 =
        D.height (F b (columnSlot above * columnProfile 0, columnProfile 0))
      rw [columnHeight_zero, columnProfile_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero,
        mul_pow, show F b (0, 0) = X.bulkPt b from (F b).map_zero,
        Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
      cases above <;> simp [columnSide]
  · rintro z (⟨p, hp, hz⟩ | ⟨above, s, hs, hz⟩)
    · obtain ⟨r, s, hs, he, hcl⟩ := hpl p hp
      rw [← hcl] at hz
      refine ⟨pointClass_subset r hs ?_ hz, ?_⟩
      · rw [he]
        simpa using (sq_nonneg (m b)).trans_lt (h₀.below b _ (coreRect_subset (hP p hp)))
      · rw [fst_of_mem_pointClass hz, he]
        exact mem_image_of_mem _ (hP p hp)
    · have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      obtain ⟨r, he, hcl⟩ := hco above s hs'
      rw [← hcl] at hz
      have hg := columnProfile_mem_Icc hs'
      have hcore : (columnSlot above * columnProfile s, columnProfile s) ∈ coreRect := by
        refine ⟨?_, ⟨by linarith [hg.1], by linarith [hg.2]⟩⟩
        cases above <;> simp [columnSlot] <;> constructor <;> linarith [hg.1, hg.2]
      refine ⟨pointClass_subset r hs' ?_ hz, ?_⟩
      · rw [he]
        rcases hs.2.lt_or_eq with h | rfl
        · exact ((F b).columnStrand_side (h₀.pos b) (h₀.below b) ⟨hs.1, h⟩).2
        · show (columnSide above * columnHeight _ _ 1) ^ 2 < _
          rw [columnHeight_one, mul_zero, zero_pow two_ne_zero]
          exact (sq_nonneg (m b)).trans_lt (h₀.below b _ (coreRect_subset hcore))
      · rw [fst_of_mem_pointClass hz, he]
        exact mem_image_of_mem _ hcore

/-- A planar point in a clear frame is on the middle line, off the interior of the field. -/
theorem IsPrepared.middle_place (hN : N.IsPrepared D depth proj F) {r : Fin N.graph.ribbons}
    (hr : N.IsPlanar r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {b : X.Bulk} {q : ℝ × ℝ}
    (hq : q ∈ frameRect) (he : (N.strand r s).1 = F b q) : q.1 = 2 ∧ (q.2 ≤ 1 ∨ 2 ≤ q.2) := by
  by_cases hf : q ∈ fieldRect
  · obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
    have hq' : ((q.1 / 4, q.2 - 1) : ℝ × ℝ) ∈ unitSquare :=
      ⟨⟨by linarith [hf.1.1], by linarith [hf.1.2]⟩, by linarith [hf.2.1], by linarith [hf.2.2]⟩
    obtain ⟨e, top, hleg, rfl, -⟩ := N.strand_plaque r c s hs _ hq' (Prod.ext (by
      rw [he, (hN.clear b).field c hk _ hq']
      congr 1
      ext
      · simp
        ring
      · simp) (hN.slice r hr _ hs))
    obtain ⟨u, m', v, t, hlb, hlt, -⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
    have hend : (N.graph.legs c !e)[if e then 1 else 0]? = some (r, e) →
        q = (2, if e then 1 else 2) := fun hg => by
      obtain ⟨-, h, -⟩ := hN.exists_middle hk e hg
      refine (F b).injOn ((F b).rect_subset hq) ((F b).rect_subset
        ⟨⟨by norm_num, by norm_num⟩, by cases e <;> norm_num⟩) ?_
      rw [← he]
      exact congrArg Prod.fst h
    cases top
    · simp only [hlb, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hleg
      rcases hleg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨c, hk, by simp [hlb]⟩ (hr b true)
      · rw [hend (by simp [hlb])]
        simp
      · exact absurd ⟨c, hk, by simp [hlb]⟩ (hr b false)
    · simp only [hlt, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hleg
      obtain ⟨rfl, rfl⟩ := hleg
      rw [hend (by simp [hlt])]
      simp
  · have hsh : F b q ∈ N.shadow := he ▸ Or.inr (mem_iUnion₂.2 ⟨r, hr, s, hs, rfl⟩)
    have h2 := (((hN.clear b).shadow q hq).1 hsh).resolve_left hf
    refine ⟨h2, (le_or_gt q.2 1).imp_right fun h => ?_⟩
    by_contra hlt
    exact hf ⟨by rw [h2]; norm_num, h.le, (not_le.1 hlt).le⟩

/-- **A prepared network shows in the rectangle the middle line and the two columns.** -/
theorem IsPrepared.frameFigure_eq (hN : N.IsPrepared D depth proj F)
    (hcol : N.HasStandardColumns D F m κ) (h₀ : IsColumnData D F m κ) (b : X.Bulk) :
    {z ∈ N.strandFigure D.height | z.1.1 ∈ F b '' coreRect} =
      (F b).contents D (m b) (κ b) middlePlaces := by
  refine frameFigure_eq_contents h₀ b (fun p => middlePlaces_subset) ?_ ?_ fun above => ?_
  · intro r s hs hmem
    obtain ⟨q, hq, he⟩ := hmem
    by_cases hr : N.IsPlanar r
    · obtain ⟨h1, h2⟩ := hN.middle_place hr hs (coreRect_subset hq) he.symm
      refine Or.inl ⟨(q, 0), ⟨h1, ?_, rfl⟩, Prod.ext he.symm (hN.slice r hr s hs)⟩
      exact h2.imp (fun h => ⟨hq.2.1, h⟩) fun h => ⟨h, hq.2.2⟩
    · simp only [IsPlanar, not_forall, not_not] at hr
      obtain ⟨b', above, hv⟩ := hr
      obtain rfl := (hN.clear b).vertical b' above r hv s hs
        ⟨q, coreRect_subset hq, he⟩
      exact Or.inr ⟨above, s, hs, (hcol b' above r hv s hs).1⟩
  · rintro ⟨⟨x, y⟩, w⟩ ⟨rfl, hy, rfl⟩
    obtain ⟨c, hk, -⟩ := hN.assembled.2.1 b
    obtain ⟨u, m', v, t, hlb, hlt, -, hmA, -, htA, -⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
    obtain ⟨e, r, hr, hA, hspan, hne, hne'⟩ : ∃ (e : Bool) (r : Fin N.graph.ribbons),
        (N.graph.legs c !e)[if e then 1 else 0]? = some (r, e) ∧ N.colouring.ribbon r = A ∧
          y ∈ middleSpan e ∧ y ≠ -12 ∧ y ≠ 10 := by
      rcases hy with hy | hy
      · exact ⟨true, m', by simp [hlb], hmA, by
          simp only [middleSpan, if_true, mem_Icc]; constructor <;> linarith [hy.1, hy.2],
          by linarith [hy.1], by linarith [hy.2]⟩
      · exact ⟨false, t, by simp [hlt], htA, by
          simp only [middleSpan, Bool.false_eq_true, if_false, mem_Icc]
          constructor <;> linarith [hy.1, hy.2], by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨-, -, hmid⟩ := hN.exists_middle hk e hr
    obtain ⟨s, hs, l, hl, hf, hν, hv⟩ := hmid y hspan hne hne'
    exact ⟨r, s, hs, hf, hν, hA, l, hl, by rw [hv, mul_zero]⟩
  · obtain ⟨r, hr⟩ := hN.exists_isVertical b above
    exact ⟨r, hr.colour hN.assembled, fun s hs => (hcol b above r hr s hs).1,
      fun s hs => (hcol b above r hr s hs).2⟩

end Network

/-- **A model shows in the rectangle its graphs and the two columns.** -/
theorem frameFigure_fragmentModel (ha : IsBend a) (h₀ : IsColumnData D F m κ) (b : X.Bulk) :
    {z ∈ (fragmentModel ha h₀).strandFigure D.height | z.1.1 ∈ F b '' coreRect} =
      (F b).contents D (m b) (κ b) (modelPlaces a) := by
  refine Network.frameFigure_eq_contents h₀ b (fun p => modelPlaces_subset ha) ?_ ?_ fun above => ?_
  · intro ρ s hs hmem
    obtain ⟨b', r, rfl⟩ := exists_fragmentRibbon ha h₀ ρ
    obtain ⟨q, hq, -, he, hcase⟩ := exists_modelPoint ha h₀ b' r hs
    obtain ⟨q', hq', he'⟩ := hmem
    obtain rfl : b' = b := by
      by_contra hne
      exact (h₀.disjoint b' b hne).ne_of_mem (mem_image_of_mem _ ((F b').rect_subset hq))
        (mem_image_of_mem _ ((F b).rect_subset (coreRect_subset hq'))) (he.symm.trans he'.symm)
    obtain rfl := (F b').injOn ((F b').rect_subset hq)
      ((F b').rect_subset (coreRect_subset hq')) (he.symm.trans he'.symm)
    obtain ⟨hstr, -, -⟩ := fragmentModel_strand ha h₀ b' r
    cases hr : r.side with
    | none =>
      rcases hcase with ⟨-, hqe⟩ | ⟨hn, -⟩
      swap
      · exact absurd hr hn
      have hlev : q.2 = r.modelLevel s := congrArg Prod.snd hqe
      refine Or.inl ⟨(q, deriv (r.modelPlace a) q.2), ⟨r, ExitRibbon.side_none_iff.1 hr,
        ⟨hlev ▸ r.modelLevel_mem hs, hq'.2⟩, ?_, rfl⟩, ?_⟩
      · rw [hlev]
        exact congrArg Prod.fst hqe
      · rw [hstr]
        simp [BulkFrame.fragmentStrand, hr, hqe]
    | some above =>
      exact Or.inr ⟨above, s, hs, by rw [hstr]; simp [BulkFrame.fragmentStrand, hr]⟩
  · rintro ⟨⟨x, y⟩, w⟩ ⟨r, hr, ⟨hy, -⟩, hx, hw⟩
    obtain ⟨hstr, hfr, hc⟩ := fragmentModel_strand ha h₀ b r
    have hrn := ExitRibbon.side_none_iff.2 hr
    have hL : 0 < r.modelSpan.2 - r.modelSpan.1 := sub_pos.2 r.modelSpan_lt
    set s := (y - r.modelSpan.1) / (r.modelSpan.2 - r.modelSpan.1)
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hy.1) hL.le, (div_le_one hL).2 (sub_le_sub_right hy.2 _)⟩
    have hlev : r.modelLevel s = y := by
      simp only [ExitRibbon.modelLevel, s, div_mul_cancel₀ _ hL.ne']
      ring
    have hcurve : r.modelCurve a s = (x, y) := by
      rw [ExitRibbon.modelCurve, hlev]
      exact Prod.ext hx.symm rfl
    have hm := (F b).rect_subset (r.modelCurve_mem_frameRect ha hs)
    have hd := r.hasDerivAt_modelCurve ha s
    have hdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => F b (r.modelCurve a s))
        (Icc 0 1) s :=
      ((((F b).contMDiffOn.contMDiffAt ((F b).isOpen_dom.mem_nhds hm)).mdifferentiableAt
        (by simp)).comp _ hd.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt
    have hstr' : (fragmentModel ha h₀).strand (fragmentRibbon ha h₀ b r) =
        fun s => (F b (r.modelCurve a s), (0 : ℝ)) := by
      rw [hstr]
      simp [BulkFrame.fragmentStrand, hrn]
    refine ⟨fragmentRibbon ha h₀ b r, s, hs, by rw [hstr']; simp [hcurve],
      by rw [hfr]; simp [BulkFrame.fragmentFraming, hrn], ?_, _, hL, ?_⟩
    · rw [hc]
      cases r <;> first | rfl | exact absurd rfl hr.1 | exact absurd rfl hr.2
    · rw [hstr', curveVelocity_slice hs hdiff]
      refine Prod.ext ?_ rfl
      show _ = (F b).diff (x, y) _
      erw [(F b).mfderivWithin_curve hs hd hm]
      rw [hcurve, hlev, show w = _ from hw]
      simp
  · obtain ⟨r, hr, hcl⟩ : ∃ r : ExitRibbon, r.side = some above ∧
        (exitSketch A (X.bulkField b)).colour r =
          if above then X.bulkLeft b else X.bulkRight b := by
      cases above
      exacts [⟨.right, rfl, rfl⟩, ⟨.left, rfl, rfl⟩]
    obtain ⟨hstr, hfr, hc⟩ := fragmentModel_strand ha h₀ b r
    exact ⟨fragmentRibbon ha h₀ b r, hc.trans hcl,
      fun s _ => by rw [hstr]; simp [BulkFrame.fragmentStrand, hr],
      fun s _ => by rw [hfr]; simp [BulkFrame.fragmentFraming, hr]⟩

/-- The parametrised squares meeting the rectangle. -/
theorem Network.frameCoupons_eq {K : Network X} {b : X.Bulk} {ι : Type*}
    (g : ι → unitSquare → X.carrier × ℝ) (μ' : ι → Arrow C)
    (hfrom : ∀ c, (∃ q ∈ unitSquare, K.plaque c q ∈ F b '' coreRect) → ∃ i,
      (fun q : unitSquare => (K.plaque c (q : ℝ × ℝ), (0 : ℝ))) = g i ∧
        Arrow.mk (K.colouring.coupon c) = μ' i)
    (hto : ∀ i, ∃ c, (fun q : unitSquare => (K.plaque c (q : ℝ × ℝ), (0 : ℝ))) = g i ∧
      Arrow.mk (K.colouring.coupon c) = μ' i)
    (hin : ∀ i q, (g i q).1 ∈ F b '' coreRect) :
    {w ∈ K.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' coreRect} =
      {w | ∃ i, w.2 = μ' i ∧ RibbonGraphB.IsSameCoupon (g i) w.1} := by
  ext w
  constructor
  · rintro ⟨⟨c, hw, hsame⟩, q, hq⟩
    obtain ⟨ρ, hρ, -⟩ := id hsame
    rw [hρ q] at hq
    obtain ⟨i, e1, e2⟩ := hfrom c ⟨_, (ρ q).2, hq⟩
    exact ⟨i, hw.trans e2, e1 ▸ hsame⟩
  · rintro ⟨i, hw, hsame⟩
    obtain ⟨c, e1, e2⟩ := hto i
    refine ⟨⟨c, hw.trans e2.symm, e1.symm ▸ hsame⟩, ?_⟩
    obtain ⟨ρ, hρ, -⟩ := hsame
    let q₀ : unitSquare := ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    exact ⟨q₀, by rw [hρ q₀]; exact hin i _⟩

/-- **A prepared network has in the rectangle the square of the field.** -/
theorem Network.IsPrepared.frameCoupons_eq {N : Network X} (hN : N.IsPrepared D depth proj F)
    (b : X.Bulk) :
    {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' coreRect} =
      {w | ∃ _ : Unit,
        w.2 = Arrow.mk ((α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ X.bulkField b) ∧
        RibbonGraphB.IsSameCoupon
          (fun q : unitSquare => (F b (4 * (q : ℝ × ℝ).1, 1 + (q : ℝ × ℝ).2), (0 : ℝ))) w.1} := by
  obtain ⟨c, hk, huniq⟩ := hN.assembled.2.1 b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcolour⟩ := exists_fieldRibbons hk (hN.assembled.1 c)
  have he : (fun q : unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))) = fun q : unitSquare =>
      (F b (4 * (q : ℝ × ℝ).1, 1 + (q : ℝ × ℝ).2), (0 : ℝ)) :=
    funext fun q => by rw [(hN.clear b).field c hk _ q.2]
  refine Network.frameCoupons_eq (fun _ => _) (fun _ => _) (fun c' hc' => ?_)
    (fun _ => ⟨c, he, hcolour⟩) fun _ q => ?_
  · obtain ⟨q, hq, hmem⟩ := hc'
    obtain rfl : c' = c := huniq c' <| by
      by_contra hne
      exact ((hN.clear b).coupon c' hne).notMem_of_mem_left (mem_image_of_mem _ hq)
        (image_mono coreRect_subset hmem)
    exact ⟨(), he, hcolour⟩
  · exact mem_image_of_mem _ ⟨⟨by linarith [q.2.1.1], by linarith [q.2.1.2]⟩,
      by linarith [q.2.2.1], by linarith [q.2.2.2]⟩

/-- **A model has in the rectangle its seven squares.** -/
theorem frameCoupons_fragmentModel (ha : IsBend a) (h₀ : IsColumnData D F m κ) (b : X.Bulk) :
    {w ∈ (fragmentModel ha h₀).couponFigure | ∃ q, (w.1 q).1 ∈ F b '' coreRect} =
      {w | ∃ c : ExitCoupon, w.2 = Arrow.mk ((exitSketch A (X.bulkField b)).morph c) ∧
        RibbonGraphB.IsSameCoupon
          (fun q : unitSquare => (F b (c.modelSquare (q : ℝ × ℝ)), (0 : ℝ))) w.1} := by
  have hsq : ∀ (c : ExitCoupon) {q : ℝ × ℝ}, q ∈ unitSquare → c.modelSquare q ∈ coreRect := by
    intro c q hq
    obtain ⟨hx, hy⟩ := c.modelSquare_mem hq
    have := chartEps_le
    have := chartEps_pos
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases c <;> simp only [ExitCoupon.rect, mem_Icc] at hx hy <;>
      linarith [hx.1, hx.2, hy.1, hy.2]
  have hto : ∀ c : ExitCoupon, (fun q : unitSquare =>
      ((fragmentModel ha h₀).plaque (fragmentCoupon ha h₀ b c) (q : ℝ × ℝ), (0 : ℝ))) =
      fun q : unitSquare => (F b (c.modelSquare (q : ℝ × ℝ)), (0 : ℝ)) := fun c =>
    funext fun q => by rw [(fragmentModel_plaque ha h₀ b c).1]
  refine Network.frameCoupons_eq _ _ (fun c' hc' => ?_)
    (fun c => ⟨_, hto c, fragmentModel_coupon ha h₀ b c⟩)
    fun c q => mem_image_of_mem _ (hsq c q.2)
  obtain ⟨b', c, rfl⟩ := exists_fragmentCoupon ha h₀ c'
  obtain ⟨q, hq, q', hq', he⟩ := hc'
  rw [(fragmentModel_plaque ha h₀ b' c).1] at he
  obtain rfl : b' = b := by
    by_contra hne
    exact (h₀.disjoint b' b hne).ne_of_mem
      (mem_image_of_mem _ ((F b').rect_subset (coreRect_subset (hsq c hq))))
      (mem_image_of_mem _ ((F b).rect_subset (coreRect_subset hq'))) he.symm
  exact ⟨c, hto c, fragmentModel_coupon ha h₀ b' c⟩

end DefectTQFT.FRS

end
