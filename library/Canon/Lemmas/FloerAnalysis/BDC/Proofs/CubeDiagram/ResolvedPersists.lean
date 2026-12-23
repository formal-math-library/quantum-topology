/-
A resolution in a code without some crossings.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Persists
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedMirror

/-!
# A resolution in a code without some crossings

A strip whose circle keeps its crossings and its arcs has the same crosscut and leaves out the
same part of the circle in any cells of the smaller code: the arcs there are the old ones, only
parametrised differently.

## Main results

* `FloerAnalysis.BDC.CellModel.exists_reparam`: a path between the ends of an arc is the arc.
* `FloerAnalysis.BDC.IsResolution.exists_persists`: the resolution in the smaller code.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ}

/-- The part of the lower circle that is left out by the other choice at a strip. -/
def secondPart (hc : IsDartCode edge circ) (o : Fin m × ZMod 4)
    (arc : Fin m × ZMod 4 → ℝ → Y) (L k : ℕ) (t₀ t₁ : ℝ) : Set Y :=
  deletedPart (isDartCode_mirror hc) (mirrorDart hc o k) (fun d => arc (mirrorEnd d)) (L - k) t₁ t₀

/-- A continuous increasing function of the unit interval maps subintervals onto subintervals. -/
theorem image_subinterval {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1))
    (hm : StrictMonoOn φ (Icc 0 1)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    φ '' Icc u v = Icc (φ u) (φ v) ∧ φ '' Ioc u v = Ioc (φ u) (φ v) ∧
      φ '' Ico u v = Ico (φ u) (φ v) := by
  have hs : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hv
  have hmu := hm.mono hs
  have hcu := hc.mono hs
  refine ⟨Subset.antisymm ?_ (intermediate_value_Icc huv hcu),
    Subset.antisymm ?_ (intermediate_value_Ioc huv hcu),
    Subset.antisymm ?_ (intermediate_value_Ico huv hcu)⟩
  · exact hmu.monotoneOn.image_Icc_subset
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmu (left_mem_Icc.2 huv) (Ioc_subset_Icc_self hx) hx.1,
      hmu.monotoneOn (Ioc_subset_Icc_self hx) (right_mem_Icc.2 huv) hx.2⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmu.monotoneOn (left_mem_Icc.2 huv) (Ico_subset_Icc_self hx) hx.1,
      hmu (Ico_subset_Icc_self hx) (right_mem_Icc.2 huv) hx.2⟩

namespace CellModel

variable [T2Space Y] (C : CellModel S a b w edge circ P pt c arc)
include C

/-- A closed arc is closed. -/
theorem isClosed_arc (d : Fin m × ZMod 4) : IsClosed (arc d '' Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn (C.continuous_arc d)).isClosed

omit [T2Space Y] in
/-- A point of a closed arc that is no crossing is on the open arc. -/
theorem mem_open_arc {d : Fin m × ZMod 4} {y : Y} (hy : y ∈ arc d '' Icc 0 1)
    (hp : y ∉ range pt) : y ∈ arc d '' Ioo 0 1 := by
  obtain ⟨t, ht, rfl⟩ := hy
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => hp ⟨d.1, ?_⟩,
    lt_of_le_of_ne ht.2 fun e => hp ⟨(edge d).1, ?_⟩⟩, rfl⟩
  · rw [← e, C.arc_zero]
  · rw [e, C.arc_one]

/-- A path on the circles without crossings runs along one open arc. -/
theorem exists_arc_of_path {f : ℝ → Y} (hf : ContinuousOn f (Ioo 0 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ (range a ∪ range b) \ range pt) :
    ∃ d, ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ arc d '' Ioo 0 1 := by
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hcov : ∀ t : Ioo (0 : ℝ) 1, ∃ d, f t ∈ arc d '' Ioo 0 1 := fun t => by
    rcases C.cover (h t t.2).1 with hp | hd
    exacts [absurd hp (h t t.2).2, mem_iUnion.1 hd]
  obtain ⟨d, hd⟩ := hcov ⟨1 / 2, by norm_num⟩
  refine ⟨d, fun t ht => ?_⟩
  let g : Ioo (0 : ℝ) 1 → Y := fun t => f t
  have hg : Continuous g := hf.domRestrict
  let A : Set (Ioo (0 : ℝ) 1) := g ⁻¹' (arc d '' Icc 0 1)
  let B : Set (Ioo (0 : ℝ) 1) :=
    ⋃ d' ∈ {d' | d' ≠ d ∧ d' ≠ edge d}, g ⁻¹' (arc d' '' Icc 0 1)
  have hA : IsClosed A := (C.isClosed_arc d).preimage hg
  have hB : IsClosed B :=
    (Set.toFinite _).isClosed_biUnion fun d' _ => (C.isClosed_arc d').preimage hg
  have hAB : Aᶜ = B := by
    ext t
    constructor
    · intro ht'
      obtain ⟨d', hd'⟩ := hcov t
      refine mem_biUnion (x := d') ⟨?_, ?_⟩ (image_mono Ioo_subset_Icc_self hd')
      · rintro rfl
        exact ht' (image_mono Ioo_subset_Icc_self hd')
      · rintro rfl
        obtain ⟨s, hs, e⟩ := hd'
        refine ht' ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
        rw [← C.arc_edge d s (Ioo_subset_Icc_self hs)]
        exact e
    · intro ht' hA'
      simp only [B, mem_iUnion, exists_prop] at ht'
      obtain ⟨d', ⟨h1, h2⟩, hd'⟩ := ht'
      exact disjoint_left.1 (C.disjoint_arc d d' h1 h2) (C.mem_open_arc hA' (h t t.2).2)
        (C.mem_open_arc hd' (h t t.2).2)
  have hclopen : IsClopen A := ⟨hA, isClosed_compl_iff.1 (hAB ▸ hB)⟩
  have := hclopen.eq_univ ⟨⟨1 / 2, by norm_num⟩, image_mono Ioo_subset_Icc_self hd⟩
  exact C.mem_open_arc (show (⟨t, ht⟩ : Ioo (0 : ℝ) 1) ∈ A by rw [this]; trivial) (h t ht).2

/-- **A path between the ends of a lower arc is the arc**, when no other lower arc has these
ends. -/
theorem exists_reparam {d : Fin m × ZMod 4} (hcol : endColour d = false)
    (hne : (edge d).1 ≠ d.1) (hback : (edge (turn d)).1 ≠ (edge d).1) {f : ℝ → Y}
    (hf : ContinuousOn f (Icc 0 1)) (hinj : InjOn f (Icc 0 1)) (h0 : f 0 = pt d.1)
    (h1 : f 1 = pt (edge d).1) (hmem : ∀ t ∈ Ioo (0 : ℝ) 1, f t ∈ range a \ range pt) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f t = arc d (φ t) := by
  have hptinj := C.readOff.crossings.1
  obtain ⟨d₀, hd₀⟩ := C.exists_arc_of_path (hf.mono Ioo_subset_Icc_self) fun t ht =>
    ⟨Or.inl (hmem t ht).1, (hmem t ht).2⟩
  have hends : f '' Icc 0 1 ⊆ arc d₀ '' Icc 0 1 := by
    have hsub : f '' Ioo 0 1 ⊆ arc d₀ '' Icc 0 1 :=
      image_subset_iff.2 fun t ht => image_mono Ioo_subset_Icc_self (hd₀ t ht)
    refine (Subset.trans ?_ (closure_minimal hsub (C.isClosed_arc d₀)))
    rw [← closure_Ioo (zero_ne_one' ℝ)] at hf ⊢
    exact hf.image_closure
  have hend : ∀ p, pt p ∈ arc d₀ '' Icc 0 1 → p = d₀.1 ∨ p = (edge d₀).1 := by
    rintro p ⟨t, ht, e⟩
    rcases ht.1.eq_or_lt with rfl | h0'
    · exact Or.inl (hptinj (e.symm.trans (C.arc_zero d₀)))
    rcases ht.2.eq_or_lt with rfl | h1'
    · exact Or.inr (hptinj (e.symm.trans (C.arc_one d₀)))
    · exact absurd ⟨p, e.symm⟩ (C.arc_notMem d₀ t ⟨h0', h1'⟩)
  have e0 := hend d.1 (h0 ▸ hends ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)
  have e1 := hend (edge d).1 (h1 ▸ hends ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
  obtain ⟨d', hsub, e0', e1'⟩ : ∃ d', f '' Icc 0 1 ⊆ arc d' '' Icc 0 1 ∧
      d.1 = d'.1 ∧ (edge d).1 = (edge d').1 := by
    rcases e0 with e0 | e0
    · exact ⟨d₀, hends, e0, e1.resolve_left fun e => hne (e.trans e0.symm)⟩
    · refine ⟨edge d₀, fun y hy => ?_, e0, ?_⟩
      · obtain ⟨s, hs, e⟩ := hends hy
        refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
        rw [C.arc_edge d₀ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩, sub_sub_cancel]
        exact e
      · rw [C.edge_edge]
        exact e1.resolve_right fun e => hne (e.trans e0.symm)
  have hcol' : endColour d' = false := by
    have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨hta, htp⟩ := hmem _ ht
    obtain ⟨s, hs, e⟩ := C.mem_open_arc (hsub ⟨_, Ioo_subset_Icc_self ht, rfl⟩) htp
    by_contra hb
    rw [Bool.not_eq_false] at hb
    exact C.arc_notMem_other (d := d') hs (by rw [hb, cond_true, e]; exact hta)
  obtain rfl : d' = d := by
    have key : ∀ i j : ZMod 4, decide (i = 1 ∨ i = 3) = false → decide (j = 1 ∨ j = 3) = false →
        j = i ∨ j = i + 2 := by decide
    rcases key d.2 d'.2 hcol hcol' with e | e
    · exact Prod.ext e0'.symm e
    · exact absurd (show (edge (turn d)).1 = (edge d).1 by
        rw [show turn d = d' from Prod.ext e0' e.symm]; exact e1'.symm) hback
  have hinja : InjOn (arc d') (Icc 0 1) := by
    intro s hs t ht e
    have hint : ∀ x ∈ Icc (0 : ℝ) 1, x = 0 ∨ x = 1 ∨ x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
      rcases hx.1.eq_or_lt with e | e
      · exact Or.inl e.symm
      rcases hx.2.eq_or_lt with e' | e'
      exacts [Or.inr (Or.inl e'), Or.inr (Or.inr ⟨e, e'⟩)]
    rcases hint s hs with rfl | rfl | hs' <;> rcases hint t ht with rfl | rfl | ht'
    · rfl
    · exact absurd (hptinj (by rwa [C.arc_zero, C.arc_one] at e)).symm hne
    · exact absurd ⟨_, by rw [← e, C.arc_zero]⟩ (C.arc_notMem d' t ht')
    · exact absurd (hptinj (by rwa [C.arc_zero, C.arc_one] at e)) hne
    · rfl
    · exact absurd ⟨_, by rw [← e, C.arc_one]⟩ (C.arc_notMem d' t ht')
    · exact absurd ⟨_, by rw [e, C.arc_zero]⟩ (C.arc_notMem d' s hs')
    · exact absurd ⟨_, by rw [e, C.arc_one]⟩ (C.arc_notMem d' s hs')
    · exact C.injOn_arc d' hs' ht' e
  set φ := fun t => invFunOn (arc d') (Icc 0 1) (f t)
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1 ∧ arc d' (φ t) = f t := fun t ht =>
    have h := hsub ⟨t, ht, rfl⟩
    ⟨invFunOn_mem h, invFunOn_eq h⟩
  have hcont : ContinuousOn φ (Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun A hA => ⟨Icc 0 1 ∩ f ⁻¹' (arc d' '' (A ∩ Icc 0 1)),
      hf.preimage_isClosed_of_isClosed isClosed_Icc
        (((isCompact_Icc.inter_left hA).image_of_continuousOn
          ((C.continuous_arc d').mono inter_subset_right)).isClosed), ?_⟩
    ext t
    constructor
    · rintro ⟨ht, hI⟩
      exact ⟨⟨hI, φ t, ⟨ht, (hφ t hI).1⟩, (hφ t hI).2⟩, hI⟩
    · rintro ⟨⟨hI, s, hs, e⟩, -⟩
      refine ⟨?_, hI⟩
      rw [mem_preimage, hinja (hφ t hI).1 hs.2 ((hφ t hI).2.trans e.symm)]
      exact hs.1
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have r0 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have q0 : φ 0 = 0 :=
    hinja (hφ 0 l0).1 l0 ((hφ 0 l0).2.trans (h0.trans (C.arc_zero d').symm))
  have q1 : φ 1 = 1 :=
    hinja (hφ 1 r0).1 r0 ((hφ 1 r0).2.trans (h1.trans (C.arc_one d').symm))
  refine ⟨φ, hcont, ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one
    (by rw [q0, q1]; exact zero_le_one) hcont fun s hs t ht e => hinj hs ht ?_, q0, q1,
    fun t ht => (hφ t ht).2.symm⟩
  rw [← (hφ s hs).2, e, (hφ t ht).2]

end CellModel

omit [TopologicalSpace Y] in
/-- The arcs of a circle with other parameters have the same deleted part. -/
theorem deletedPart_congr {m' : ℕ} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
    {circ' : Fin m' × Bool → Fin g} {hc' : IsDartCode edge' circ'} {o' : Fin m' × ZMod 4}
    {arc' : Fin m' × ZMod 4 → ℝ → Y} (φ : ℕ → ℝ → ℝ)
    (hφ : ∀ i ≤ k, ContinuousOn (φ i) (Icc 0 1) ∧ StrictMonoOn (φ i) (Icc 0 1) ∧ φ i 0 = 0 ∧
      φ i 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, arc (pos hc o i) t = arc' (pos hc' o' i) (φ i t))
    (h₀ : t₀ ∈ Icc (0 : ℝ) 1) (h₁ : t₁ ∈ Icc (0 : ℝ) 1) :
    deletedPart hc' o' arc' k (φ 0 t₀) (φ k t₁) = deletedPart hc o arc k t₀ t₁ := by
  have himg : ∀ i ≤ k, ∀ s ⊆ Icc (0 : ℝ) 1,
      arc (pos hc o i) '' s = arc' (pos hc' o' i) '' (φ i '' s) := fun i hi s hs => by
    rw [image_image]
    exact image_congr fun t ht => (hφ i hi).2.2.2.2 t (hs ht)
  obtain ⟨a1, a2, -, a4, -⟩ := hφ 0 (Nat.zero_le k)
  obtain ⟨b1, b2, b3, -, -⟩ := hφ k le_rfl
  simp only [deletedPart]
  refine congrArg₂ _ (congrArg₂ _ ?_ (iUnion₂_congr fun i hi => ?_)) ?_
  · rw [himg 0 (Nat.zero_le k) _ fun t ht => ⟨h₀.1.trans ht.1.le, ht.2⟩,
      (image_subinterval a1 a2 h₀.1 h₀.2 le_rfl).2.1, a4]
  · obtain ⟨c1, c2, c3, c4, -⟩ := hφ i hi.2.le
    rw [himg i hi.2.le _ subset_rfl, (image_subinterval c1 c2 le_rfl zero_le_one le_rfl).1, c3, c4]
  · rw [himg k le_rfl _ fun t ht => ⟨ht.1, ht.2.le.trans h₁.2⟩,
      (image_subinterval b1 b2 le_rfl h₁.1 h₁.2).2.2, b3]

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
include R

/-- **The resolution in a code without crossings off the circle of the strip**, with the same
parts left out. -/
theorem exists_persists [T2Space Y] {m' : ℕ} {e : Fin m' → Fin m}
    {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4} {circ' : Fin m' × Bool → Fin g}
    {hc' : IsDartCode edge' circ'} {P' : Finset (Fin m' × ZMod 4)} {o' : Fin m' × ZMod 4}
    {a' : Fin g × Circle → Y} {c' : Fin m' → OpenPartialHomeomorph S ℂ}
    {arc' : Fin m' × ZMod 4 → ℝ → Y}
    (C' : CellModel S a' b w edge' circ' P' (pt ∘ e) c' arc')
    (h' : IsStrip hc' o' P' L k N) (hsat' : ∀ d, faceNext edge' d ∈ P' ↔ d ∈ P')
    (hpos : ∀ i, liftDart e (pos hc' o' i) = pos hc o i)
    (hkept : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc (pos hc o i) t ∈ range a')
    (hreg : cornerRegion (range a' ∪ range b) c' (corner hc' o' k 0) =
      cornerRegion (range a ∪ range b) c (corner hc o k 0)) :
    ∃ t₀' t₁', IsResolution S a' b w P' (pt ∘ e) c' arc' hc' o' L k N γ t₀' t₁' ∧
      deletedPart hc' o' arc' k t₀' t₁' = deletedPart hc o arc k t₀ t₁ ∧
      secondPart hc' o' arc' L k t₀' t₁' = secondPart hc o arc L k t₀ t₁ := by
  have h := R.strip
  have C := R.cells
  have h2 := R.two_le
  have hL := h.lt_right
  have hN := h.one_le
  have hep : ∀ i, e (Gadget.pt hc' o' i) = Gadget.pt hc o i := fun i => congrArg Prod.fst (hpos i)
  have hstep : ∀ i, (edge' (pos hc' o' i)).1 = Gadget.pt hc' o' (i + 1) := fun i => by
    rw [Gadget.pt, pos_succ]
  have hold : ∀ i, i < L → ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, arc (pos hc o i) t = arc' (pos hc' o' i) (φ t) := by
    intro i hi
    have hmod : ∀ j, j ≤ L → Gadget.pt hc o j = Gadget.pt hc o (if j = L then 0 else j) := by
      intro j hj
      split_ifs with e
      · rw [e, Gadget.pt, Gadget.pt, h.period]
        rfl
      · rfl
    have hne : Gadget.pt hc o i ≠ Gadget.pt hc o (i + 1) := fun e => by
      rw [hmod (i + 1) hi] at e
      have := h.pt_inj _ _ hi (by split_ifs <;> omega) e
      split_ifs at this <;> omega
    have hback : ∀ n, n + 2 = i + L + 1 → Gadget.pt hc o n ≠ Gadget.pt hc o (i + 1) := by
      intro n hn e
      rcases le_or_gt L n with hnL | hnL
      · rw [show n = n - L + L by omega, Gadget.pt, h.pos_add_period, ← Gadget.pt,
          hmod (i + 1) hi] at e
        have := h.pt_inj _ _ (by omega) (by split_ifs <;> omega) e
        split_ifs at this <;> omega
      · rw [hmod (i + 1) hi] at e
        have := h.pt_inj _ _ hnL (by split_ifs <;> omega) e
        split_ifs at this <;> omega
    have hinj : InjOn (arc (pos hc o i)) (Icc 0 1) := by
      intro s hs t ht q
      have e1 : arc (pos hc o i) 1 = pt (Gadget.pt hc o (i + 1)) := by
        rw [C.arc_one, edge_pos hc o]
        rfl
      have e0 : arc (pos hc o i) 0 = pt (Gadget.pt hc o i) := C.arc_zero _
      rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
      · rfl
      · rcases ht.2.eq_or_lt with rfl | ht1
        · exact absurd (C.readOff.crossings.1 (e0.symm.trans (q.trans e1))) hne
        · exact absurd ⟨_, e0.symm.trans q⟩ (C.arc_notMem _ t ⟨ht0, ht1⟩)
      · rcases hs.2.eq_or_lt with rfl | hs1
        · exact absurd (C.readOff.crossings.1 (e0.symm.trans (q.symm.trans e1))) hne
        · exact absurd ⟨_, e0.symm.trans q.symm⟩ (C.arc_notMem _ s ⟨hs0, hs1⟩)
      · rcases hs.2.eq_or_lt with rfl | hs1 <;> rcases ht.2.eq_or_lt with rfl | ht1
        · rfl
        · exact absurd ⟨_, e1.symm.trans q⟩ (C.arc_notMem _ t ⟨ht0, ht1⟩)
        · exact absurd ⟨_, e1.symm.trans q.symm⟩ (C.arc_notMem _ s ⟨hs0, hs1⟩)
        · exact C.injOn_arc _ ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ q
    refine C'.exists_reparam ((colour_pos hc' o' i).trans h'.colour) ?_ ?_
      (C.continuous_arc _) hinj ?_ ?_ fun t ht => ⟨hkept i t ht, ?_⟩
    · intro e'
      rw [hstep] at e'
      exact hne (by rw [← hep, ← hep (i + 1), e']; rfl)
    · rw [hstep]
      intro e'
      have q : pos hc' o' (i + L) = pos hc' o' i := h'.pos_add_period i
      obtain ⟨n, hn⟩ : ∃ n, i + L = n + 1 := ⟨i + L - 1, by omega⟩
      have hturn : turn (pos hc' o' i) = edge' (pos hc' o' n) := by
        rw [← q, hn, pos_succ]
        refine Prod.ext rfl ?_
        have : ∀ l : ZMod 4, l + 2 + 2 = l := by decide
        exact this _
      rw [hturn, hc'.edge_edge] at e'
      refine hback n (by omega) ?_
      rw [← hep, ← hep (i + 1), ← e']
      rfl
    · rw [C.arc_zero, comp_apply]
      exact congrArg pt (hep i).symm
    · rw [C.arc_one, edge_pos hc o, hstep, comp_apply]
      exact congrArg pt (hep (i + 1)).symm
    · exact fun ⟨p, e'⟩ => C.arc_notMem _ t ht ⟨e p, e'⟩
  choose! φ hφ using hold
  set ψ : ℕ → ℝ → ℝ := fun i => φ (i % L)
  have hmodp : ∀ {m₀ : ℕ} {edge₀ : Fin m₀ × ZMod 4 → Fin m₀ × ZMod 4}
      {circ₀ : Fin m₀ × Bool → Fin g} {hc₀ : IsDartCode edge₀ circ₀} {o₀ : Fin m₀ × ZMod 4}
      {P₀ : Finset (Fin m₀ × ZMod 4)}, IsStrip hc₀ o₀ P₀ L k N →
      ∀ i, pos hc₀ o₀ i = pos hc₀ o₀ (i % L) := fun h₀ i =>
    (Function.Periodic.map_mod_nat h₀.pos_add_period i).symm
  have hψ : ∀ i, ContinuousOn (ψ i) (Icc 0 1) ∧ StrictMonoOn (ψ i) (Icc 0 1) ∧ ψ i 0 = 0 ∧
      ψ i 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, arc (pos hc o i) t = arc' (pos hc' o' i) (ψ i t) := by
    intro i
    rw [hmodp h i, hmodp h' i]
    exact hφ _ (Nat.mod_lt _ (by omega))
  have hin : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ψ i t ∈ Ioo (0 : ℝ) 1 := fun i t ht => by
    obtain ⟨-, hm, e0, e1, -⟩ := hψ i
    have h1 := hm (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
    have h2 := hm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
    rw [e0] at h1
    rw [e1] at h2
    exact ⟨h1, h2⟩
  have hI₀ := Ioo_subset_Icc_self R.mem₀
  have hI₁ := Ioo_subset_Icc_self R.mem₁
  refine ⟨ψ 0 t₀, ψ k t₁,
    { cells := C', strip := h', sat := hsat'
      continuousOn := R.continuousOn, injOn := R.injOn
      mem₀ := hin 0 _ R.mem₀, mem₁ := hin k _ R.mem₁
      zero := R.zero.trans ((hψ 0).2.2.2.2 _ hI₀)
      one := R.one.trans ((hψ k).2.2.2.2 _ hI₁)
      inner := fun t ht => hreg ▸ R.inner t ht },
    deletedPart_congr ψ (fun i _ => hψ i) hI₀ hI₁, ?_⟩
  have key := deletedPart_congr (hc := isDartCode_mirror hc) (o := mirrorDart hc o k)
    (hc' := isDartCode_mirror hc') (o' := mirrorDart hc' o' k) (k := L - k)
    (arc := fun d => arc (mirrorEnd d)) (arc' := fun d => arc' (mirrorEnd d))
    (fun i => ψ (k + i)) (fun i _ => by
      simp only [pos_mirror, mirrorEnd_mirrorEnd]
      exact hψ (k + i)) hI₁ hI₀
  have hper : ψ (k + (L - k)) = ψ 0 := by
    simp [ψ, show k + (L - k) = L by omega]
  simp only [Nat.add_zero, hper] at key
  exact key

end IsResolution

end FloerAnalysis.BDC

end
