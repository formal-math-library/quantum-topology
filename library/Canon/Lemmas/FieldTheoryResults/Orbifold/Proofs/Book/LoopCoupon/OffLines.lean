/-
Diagrams with straight ribbons at slots, split into the slots and the rest.
-/
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.Straighten

/-!
# The part of a diagram off straight slot lines

When a diagram between two copies of a boundary, with all its points at slots, shows straight
ribbons over the slots, each of these is one whole ribbon of it.  So the rest of its figure lies
in a compact part of the open cube that misses the lines, and the figure is this rest with the
lines.

## Main definitions

* `FieldTheoryResults.Orbifold.offLines`: the part of a figure off the lines over given places.
* `FieldTheoryResults.Orbifold.LiesIn`: the points of a figure lie in a set.

## Main results

* `FieldTheoryResults.Orbifold.exists_clearance`: the splitting.
-/

open CategoryTheory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] {n : ℕ}

/-- The part of a figure whose ribbon points are not over the places `a`, with all coupons. -/
def offLines (a : Fin n → ℝ × ℝ) (T : Figure C) : Figure C :=
  ({z ∈ T.1 | (z.1.1, z.1.2.1) ∉ range a}, T.2)

/-- All points of ribbons and coupons of a figure lie in `K`. -/
def LiesIn (T : Figure C) (K : Set (ℝ × ℝ × ℝ)) : Prop :=
  (∀ z ∈ T.1, z.1 ∈ K) ∧ ∀ w ∈ T.2, ∀ q, w.1 q ∈ K

/-- A figure in a set lies in every larger set. -/
theorem LiesIn.mono {T : Figure C} {K K' : Set (ℝ × ℝ × ℝ)} (h : LiesIn T K) (hK : K ⊆ K') :
    LiesIn T K' :=
  ⟨fun z hz => hK (h.1 z hz), fun w hw q => hK (h.2 w hw q)⟩

/-- The image of a figure in a set lies in the image of the set. -/
theorem LiesIn.map {T : Figure C} {K : Set (ℝ × ℝ × ℝ)} (h : LiesIn T K)
    (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : LiesIn (T.map f) (f '' K) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem f (h.1 z hz)
  · rintro _ ⟨w, hw, rfl⟩ q
    exact mem_image_of_mem f (h.2 w hw q)

/-- The lines over the places have nothing off them. -/
theorem offLines_lineFigures (a : Fin n → ℝ × ℝ) (σ : ℝ) (col : Fin n → C) :
    offLines a (⨆ j, lineFigure (fun _ => a j) σ (col j)) = ⊥ := by
  refine Prod.ext (eq_empty_of_forall_notMem ?_) ?_
  · rintro z ⟨hz, hz'⟩
    rw [Prod.fst_iSup, iSup_eq_iUnion] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨s, -, x, -, y, -, e, rfl⟩ := hj
    exact hz' ⟨j, rfl⟩
  · show (⨆ j, lineFigure (fun _ => a j) σ (col j)).2 = ∅
    rw [Prod.snd_iSup, iSup_eq_iUnion]
    exact iUnion_eq_empty.2 fun j => rfl

/-- Taking the part off the lines commutes with unions. -/
theorem offLines_sup (a : Fin n → ℝ × ℝ) (S T : Figure C) :
    offLines a (S ⊔ T) = offLines a S ⊔ offLines a T := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  show z ∈ S.1 ∪ T.1 ∧ _ ↔ _
  exact or_and_right

variable [MonoidalCategory C] [RightRigidCategory C] {B : Boundary C} {a : Fin n → ℝ × ℝ} {d : Bool} {col : Fin n → C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The velocity of a straight line over a place. -/
theorem deriv_line (p : ℝ × ℝ) (t : ℝ) :
    deriv (fun z : ℝ => ((p.1, p.2, z) : ℝ × ℝ × ℝ)) t = (0, 0, 1) :=
  ((hasDerivAt_const t p.1).prodMk ((hasDerivAt_const t p.2).prodMk (hasDerivAt_id t))).deriv

/-- Every point of a straight line in a figure is a point of a ribbon with the colour, the
direction and the framing of the line. -/
theorem exists_strand_eq {D : Diagram B B} {G : Figure C}
    (hD : D.figure = G ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (col j)) (j : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = ((a j).1, (a j).2, t) ∧
      ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ c : ℝ,
        (x * outward (D.graph.dir r)) • deriv (D.strand r) s = ((0 : ℝ), (0 : ℝ), outward d) ∧
        y • D.framing r s + c • deriv (D.strand r) s = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
        D.colouring.ribbon r = col j := by
  have hz : ((((a j).1, (a j).2, t) : ℝ × ℝ × ℝ), ((0 : ℝ), (0 : ℝ), outward d),
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)), col j) ∈ D.figure.1 := by
    rw [hD]
    refine Or.inr ?_
    rw [Prod.fst_iSup, iSup_eq_iUnion]
    refine mem_iUnion.2 ⟨j, t, ht, 1, one_pos, 1, one_pos, 0, ?_⟩
    simp [deriv_line]
  obtain ⟨r, s, hs, x, hx, y, hy, c, he⟩ := hz
  simp only [Prod.mk.injEq] at he
  exact ⟨r, s, hs, he.1.symm, x, hx, y, hy, c, he.2.1.symm, he.2.2.1.symm, he.2.2.2.symm⟩

/-- **A straight line of a figure is one ribbon**, with both ends free. -/
theorem exists_lineRibbon {D : Diagram B B} {G : Figure C}
    (hD : D.figure = G ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (col j)) (j : Fin n) :
    ∃ r, D.graph.annular r = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = ((a j).1, (a j).2, t)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ((D.strand r s).1, (D.strand r s).2.1) = a j) ∧
      ∀ c top e, (r, e) ∉ D.graph.legs c top := by
  classical
  let F : Fin D.graph.ribbons → Set ℝ := fun r =>
    {t | ((a j).1, (a j).2, t) ∈ D.strand r '' Icc 0 1}
  have hF : ∀ r, IsClosed (F r) := fun r =>
    (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed.preimage
      (by fun_prop : Continuous fun t : ℝ => (((a j).1, (a j).2, t) : ℝ × ℝ × ℝ))
  obtain ⟨r₀, s₀, hs₀, h₀, -⟩ := exists_strand_eq hD j ⟨le_rfl, zero_le_one (α := ℝ)⟩
  have hall : Icc (0 : ℝ) 1 ⊆ F r₀ := by
    have hcov : Icc (0 : ℝ) 1 ⊆ F r₀ ∪ ⋃ r : {r // r ≠ r₀}, F r.1 := fun t ht => by
      obtain ⟨r, s, hs, hst, -⟩ := exists_strand_eq hD j ht
      by_cases hr : r = r₀
      · exact Or.inl (hr ▸ ⟨s, hs, hst⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨r, hr⟩, s, hs, hst⟩)
    by_contra hne
    obtain ⟨t, ht, htn⟩ := not_subset.1 hne
    have hd : ∀ u, u ∈ F r₀ → u ∉ ⋃ r : {r // r ≠ r₀}, F r.1 := by
      rintro u ⟨s, hs, hsu⟩ hu
      obtain ⟨⟨r, hr⟩, s', hs', hsu'⟩ := mem_iUnion.1 hu
      exact hr (D.strand_injective r r₀ s' s hs' hs (hsu'.trans hsu.symm)).1
    obtain ⟨u, -, hu, hu'⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hF r₀)
      (isClosed_iUnion_of_finite fun r : {r // r ≠ r₀} => hF r.1) hcov ⟨0, ⟨le_rfl, zero_le_one⟩, s₀, hs₀, h₀⟩
      ⟨t, ht, (hcov ht).resolve_left htn⟩
    exact hd u hu hu'
  -- the two ends of the line are free ends
  have hend : ∀ (t : Bool) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      D.strand r₀ s = ((a j).1, (a j).2, level t) →
      ∃ e, D.graph.IsFree (r₀, e) ∧ s = level e := by
    intro t s hs hst
    by_contra hne
    push Not at hne
    have := (D.strand_mem_openCube r₀ s hs fun e he => hne e he).2
    rw [hst] at this
    cases t <;> simp [level] at this
  obtain ⟨e₀, he₀, rfl⟩ := hend false s₀ hs₀ (by simpa [level] using h₀)
  obtain ⟨s₁, hs₁, h₁⟩ := hall (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  obtain ⟨e₁, he₁, rfl⟩ := hend true s₁ hs₁ (by simpa [level] using h₁)
  have hne : e₀ ≠ e₁ := by
    rintro rfl
    rw [h₀] at h₁
    simp at h₁
  have hinj : InjOn (D.strand r₀) (Icc 0 1) := fun s hs s' hs' h => by
    rcases (D.strand_injective r₀ r₀ s s' hs hs' h).2 with e | ⟨e, -⟩
    · exact e
    · rw [he₀.1] at e
      simp at e
  refine ⟨r₀, he₀.1, hall, fun s hs => ?_, fun c top e => ?_⟩
  · -- the line is on one side of a parameter off it
    by_contra hoff
    have hcont := (D.strand_contDiff r₀).continuous
    have hcl : ∀ u v : ℝ, IsClosed {t : ℝ | ((a j).1, (a j).2, t) ∈ D.strand r₀ '' Icc u v} :=
      fun u v => (isCompact_Icc.image hcont).isClosed.preimage
        (by fun_prop : Continuous fun t : ℝ => (((a j).1, (a j).2, t) : ℝ × ℝ × ℝ))
    obtain ⟨t, ht, ⟨u, hu, hut⟩, ⟨v, hv, hvt⟩⟩ := isPreconnected_closed_iff.1
        (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) _ _ (hcl 0 s) (hcl s 1)
      (fun t ht => by
        obtain ⟨u, hu, hut⟩ := hall ht
        rcases le_total u s with h | h
        · exact Or.inl ⟨u, ⟨hu.1, h⟩, hut⟩
        · exact Or.inr ⟨u, ⟨h, hu.2⟩, hut⟩)
      (by
        cases e₀ <;> cases e₁ <;> first | exact absurd rfl hne | skip
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, hs.1⟩, by simpa [level] using h₀⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, hs.1⟩, by simpa [level] using h₁⟩)
      (by
        cases e₀ <;> cases e₁ <;> first | exact absurd rfl hne | skip
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨hs.2, le_rfl⟩, by simpa [level] using h₁⟩
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨hs.2, le_rfl⟩, by simpa [level] using h₀⟩)
    obtain rfl : u = v :=
      hinj ⟨hu.1, hu.2.trans hs.2⟩ ⟨hs.1.trans hv.1, hv.2⟩ (hut.trans hvt.symm)
    obtain rfl : u = s := le_antisymm hu.2 hv.1
    exact hoff (by rw [hut])
  · by_cases h : e = e₀
    · exact h ▸ he₀.2 c top
    · rw [(show ∀ x y z : Bool, y ≠ z → x ≠ y → x = z by decide) e e₀ e₁ hne h]
      exact he₁.2 c top

/-- **The splitting of a diagram at straight slot lines.**  If all points of the boundary are at
the places `a` and the figure has straight ribbons over them, then the figure is these ribbons
with a part that lies in a compact subset of the open cube off the lines. -/
theorem exists_clearance (hB : ∀ z ∈ B.pts, z.1 ∈ range a)
    {D : Diagram B B} {G : Figure C}
    (hD : D.figure = G ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (col j)) :
    ∃ K : Set (ℝ × ℝ × ℝ), IsCompact K ∧ K ⊆ openCube ∧ (∀ p ∈ K, (p.1, p.2.1) ∉ range a) ∧
      LiesIn (offLines a G) K ∧
      D.figure = offLines a G ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (col j) := by
  classical
  -- each line is the image of one ribbon, with both ends free
  choose r hann hsurj hover hlegs using exists_lineRibbon (D := D) hD
  -- the compact rest
  let K : Set (ℝ × ℝ × ℝ) :=
    (⋃ s : {s // s ∉ range r}, D.strand s.1 '' Icc 0 1) ∪ ⋃ c, D.plaque c '' unitSquare
  have hrib : ∀ (s : Fin D.graph.ribbons), ∀ u ∈ Icc (0 : ℝ) 1,
      ((D.strand s u).1, (D.strand s u).2.1) ∈ range a → s ∈ range r := by
    rintro s u hu ⟨j, hj⟩
    obtain ⟨v, hv, hvu⟩ := hsurj j (D.strand s u).2.2
      (D.mem_openSquare_and_mem_Icc_of_mem_support (D.strand_mem_support s hu)).2
    refine ⟨j, (D.strand_injective _ _ v u hv hu (hvu.trans ?_)).1⟩
    rw [hj]
  have hKa : ∀ p ∈ K, (p.1, p.2.1) ∉ range a := by
    rintro p (hp | hp) hpa
    · obtain ⟨⟨s, hs⟩, u, hu, rfl⟩ := mem_iUnion.1 hp
      exact hs (hrib s u hu hpa)
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨j, hj⟩ := hpa
      have := (D.mem_openSquare_and_mem_Icc_of_mem_support (D.plaque_mem_support c hq)).2
      obtain ⟨v, hv, hvu⟩ := hsurj j _ this
      obtain ⟨e, top, he, -⟩ := D.strand_plaque (r j) c v q hv hq (hvu.trans (by rw [hj]))
      exact hlegs j c top e he
  have hKo : K ⊆ openCube := by
    rintro p (hp | hp)
    · obtain ⟨⟨s, hs⟩, u, hu, rfl⟩ := mem_iUnion.1 hp
      refine D.strand_mem_openCube s u hu fun e he he' => hs ?_
      obtain ⟨top, z, hz, -, -, hv⟩ := D.free_end (s, e) he
      refine hrib s u hu ?_
      rw [he', hv.1]
      exact hB z (by cases top <;> exact hz)
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact D.plaque_mem_openCube c q hq
  have hin : LiesIn (offLines a D.figure) K := by
    refine ⟨?_, ?_⟩
    · rintro z ⟨⟨s, u, hu, x, -, y, -, c, rfl⟩, hz⟩
      refine Or.inl (mem_iUnion.2 ⟨⟨s, ?_⟩, mem_image_of_mem _ hu⟩)
      rintro ⟨j, rfl⟩
      exact hz ⟨j, (hover j u hu).symm⟩
    · rintro _ ⟨c, rfl⟩ q
      exact Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩)
  have hoff : offLines a D.figure = offLines a G := by
    rw [hD, offLines_sup, offLines_lineFigures, sup_bot_eq]
  refine ⟨K, ?_, hKo, hKa, hoff ▸ hin, ?_⟩
  · exact (isCompact_iUnion fun s : {s // s ∉ range r} =>
        isCompact_Icc.image (D.strand_contDiff s.1).continuous).union
      (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
        (D.plaque_contDiff c).continuous)
  rw [← hoff]
  refine le_antisymm (Prod.le_def.2 ⟨fun z hz => ?_, fun w hw => Or.inl hw⟩)
    (sup_le (Prod.le_def.2 ⟨fun z hz => hz.1, le_rfl⟩) (le_sup_right.trans hD.ge))
  by_cases hza : (z.1.1, z.1.2.1) ∈ range a
  · obtain ⟨s, u, hu, x, hx, y, hy, c, rfl⟩ := hz
    obtain ⟨j, hj⟩ := hza
    simp only at hj
    have ht := (D.mem_openSquare_and_mem_Icc_of_mem_support (D.strand_mem_support s hu)).2
    obtain ⟨r', u', hu', h', x', hx', y', hy', c', hd', hf', hc'⟩ := exists_strand_eq hD j ht
    obtain ⟨rfl, huu⟩ := D.strand_injective r' s u' u hu' hu (h'.trans (by rw [hj]))
    have hr' : D.graph.annular r' = false := by
      obtain ⟨j', rfl⟩ := hrib r' u hu ⟨j, hj⟩
      exact hann j'
    obtain rfl : u' = u := huu.resolve_right fun h => by
      rw [hr'] at h
      simp at h
    refine Or.inr ?_
    rw [Prod.fst_iSup, iSup_eq_iUnion]
    refine mem_iUnion.2 ⟨j, (D.strand r' u').2.2, ht, x / x', div_pos hx hx', y / y',
      div_pos hy hy', (c - y / y' * c') / (x' * outward (D.graph.dir r') * outward d), ?_⟩
    have hσ : outward d * outward d = 1 := by cases d <;> simp [outward]
    set δ := deriv (D.strand r') u'
    set μ := x' * outward (D.graph.dir r')
    have hδ : (μ * outward d) • δ = (0, 0, 1) := by
      rw [mul_comm, mul_smul, hd']
      simp [hσ]
    simp only [deriv_line, hc']
    refine Prod.ext (by rw [hj]) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * outward (D.graph.dir r')) • δ = (x / x' * outward d) • _
      rw [← hδ, smul_smul]
      congr 1
      simp only [μ]
      field_simp
      linear_combination -outward (D.graph.dir r') * hσ
    · show y • D.framing r' u' + c • δ = (y / y') • _ + _ • _
      rw [← hδ, ← hf', smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul,
        div_mul_cancel₀ _ hy'.ne']
      congr 2
      have hμ : μ * outward d ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero hx'.ne' ?_) ?_
        · cases D.graph.dir r' <;> simp [outward]
        · cases d <;> simp [outward]
      rw [div_mul_cancel₀ _ hμ]
      ring
  · exact Or.inl ⟨hz, hza⟩

end FieldTheoryResults.Orbifold

end
