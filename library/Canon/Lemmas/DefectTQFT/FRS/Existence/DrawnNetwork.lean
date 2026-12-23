/-
The drawn network of a layout.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Drawing
import Canon.Lemmas.DefectTQFT.FRS.Existence.LayoutShadow
import Canon.Lemmas.DefectTQFT.FRS.Existence.Sites

/-!
# The drawn network of a layout

The network of a layout, with the ribbons at bulk insertions lifted to columns and the legs of
negative boundary germs turned as given families of curves and framings say, is a network of the
prescription; every world sheet has such networks.

## Main definitions

* `DefectTQFT.FRS.Layout.drawnNetwork`: the network with given curves and framings.

## Main results

* `DefectTQFT.FRS.Layout.isFRS_drawn`: it is a network of the prescription, in its collar.
* `DefectTQFT.FRS.exists_isFRS_network`: networks of the prescription exist.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Bundle
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

omit [RightRigidCategory C] in
/-- The vertical framing of a regular curve of the slice is smooth. -/
theorem isSmoothFraming_slice {g : ℝ → X.carrier}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc 0 1) s 1 ≠ 0) :
    Network.IsSmoothFraming (fun s => (g s, (0 : ℝ))) fun _ => (0, 1) := by
  refine ⟨?_, fun s hs => ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2).tangent ∞
        (fun s : ℝ => (⟨g s, 0⟩ : TangentBundle (𝓡∂ 2) X.carrier)) (Icc 0 1) :=
      (Bundle.contMDiff_zeroSection ℝ (fun x : X.carrier => TangentSpace (𝓡∂ 2) x)
        (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).comp_contMDiffOn hg
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := X.carrier)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).comp_contMDiffOn
      (h1.prodMk (contMDiffOn_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  · rw [curveVelocity_slice hs ((hg s hs).mdifferentiableWithinAt (by simp))]
    exact linearIndependent_slice (hreg s hs)

namespace Layout

variable {c : BoundaryCollar X.carrier} (L : Layout c)

theorem strand_eq (x : L.gluing.Ribbon) :
    L.network.strand (L.ribbon x) = fun s => (L.gluing.core x s, (0 : ℝ)) :=
  funext (L.gluing.network_strand x)

theorem strand_slice (r : Fin L.network.graph.ribbons) (s : ℝ) : (L.network.strand r s).2 = 0 :=
  rfl

/-- A ribbon stands over one bulk insertion on one side only. -/
theorem isVertical_unique {p p' : X.Bulk} {above above' : Bool}
    {r : Fin L.network.graph.ribbons} (h : L.network.IsVertical p above r)
    (h' : L.network.IsVertical p' above' r) : p = p' ∧ above = above' := by
  obtain ⟨d, hd, hget⟩ := h
  obtain ⟨d', hd', hget'⟩ := h'
  obtain rfl := (L.network.graph.eq_of_mem_legs (List.mem_of_getElem? hget)
    (List.mem_of_getElem? hget')).1
  obtain rfl : p = p' := by simpa [hd'] using hd.symm
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hget
  obtain ⟨hlt', he'⟩ := List.getElem?_eq_some_iff.1 hget'
  have := (List.Nodup.getElem_inj_iff (L.network.graph.legs_nodup d false)).1 (he.trans he'.symm)
  exact ⟨rfl, by cases above <;> cases above' <;> simp_all⟩

/-- Over a bulk insertion stands one ribbon on each side. -/
theorem isVertical_eq {p : X.Bulk} {above : Bool} {r r' : Fin L.network.graph.ribbons}
    (h : L.network.IsVertical p above r) (h' : L.network.IsVertical p above r') : r = r' := by
  obtain ⟨d, hd, hget⟩ := h
  obtain ⟨d', hd', hget'⟩ := h'
  obtain rfl := (L.isAssembled.2.1 p).unique hd hd'
  exact (Prod.mk.inj (Option.some.inj (hget.symm.trans hget'))).1

/-- A ribbon is the leg of one boundary field only, and is not vertical. -/
theorem isBoundaryLeg_unique {b b' : X.Bdry} {r : Fin L.network.graph.ribbons}
    (h : L.network.IsBoundaryLeg b r) (h' : L.network.IsBoundaryLeg b' r) : b = b' := by
  obtain ⟨d, hd, hget⟩ := h
  obtain ⟨d', hd', hget'⟩ := h'
  obtain rfl := (L.network.graph.eq_of_mem_legs (List.mem_of_getElem? hget)
    (List.mem_of_getElem? hget')).1
  simpa [hd'] using hd.symm

theorem leg_core {b : X.Bdry} {r : Fin L.network.graph.ribbons}
    (h : L.network.IsBoundaryLeg b r) : ∃ i ρ, r = L.ribbon (.inl ⟨i, ρ⟩) ∧
      (L.piece i).part.IsLeg b ρ ∧ (L.piece i).part.core ρ 0 = X.bdryPt b ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, (L.piece i).part.core ρ s ∈ (𝓡∂ 2).interior X.carrier := by
  obtain ⟨x, rfl⟩ := L.gluing.ribbonEquiv.surjective r
  obtain ⟨i, ρ, rfl, hρ⟩ := (L.isBoundaryLeg_iff b x).1 h
  refine ⟨i, ρ, rfl, hρ, ?_⟩
  rcases (L.piece i).inner ρ with ⟨⟨p, above, hv⟩, -⟩ | ⟨b', hb', h0, hs⟩ | ⟨-, hleg, -⟩
  · exact absurd h (fun _ => absurd ((L.isVertical_iff p above _).2 ⟨i, ρ, rfl, hv⟩)
      ((Network.IsBoundaryLeg.isPlanar h) p above))
  · obtain rfl := L.isBoundaryLeg_unique h ((L.isBoundaryLeg_iff b' _).2 ⟨i, ρ, rfl, hb'⟩)
    exact ⟨h0, fun s hs' => (hs s (Ioc_subset_Icc_self hs')).2.2 hs'.1⟩
  · exact absurd hρ (hleg b)

/-- The planar ribbons lie inside after their start. -/
theorem strand_interior {r : Fin L.network.graph.ribbons} (hr : L.network.IsPlanar r) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : (L.network.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier := by
  have hdeep : ∀ x, 1 ≤ c.depth x → x ∈ (𝓡∂ 2).interior X.carrier := fun x hx => by
    rw [← (𝓡∂ 2).compl_boundary]
    intro hb
    obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hb
    rw [c.depth_point le_rfl two_pos.le] at hx
    exact absurd hx (by norm_num)
  obtain ⟨⟨i, ρ⟩ | σ, rfl⟩ := L.gluing.ribbonEquiv.surjective r <;> rw [L.strand_ribbon]
  · rcases (L.piece i).inner ρ with ⟨⟨p, above, h⟩, -⟩ | ⟨b, -, -, h⟩ | ⟨-, -, h⟩
    · exact absurd ((L.isVertical_iff p above _).2 ⟨i, ρ, rfl, h⟩) (hr p above)
    · exact (h s (Ioc_subset_Icc_self hs)).2.2 hs.1
    · exact hdeep _ (h s (Ioc_subset_Icc_self hs)).2.le
  · exact hdeep _ (c.range_push.le (mem_range_self _))

omit [RightRigidCategory C] in
theorem core_smooth (x : L.gluing.Ribbon) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (L.gluing.core x) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.gluing.core x) (Icc 0 1) s 1 ≠ 0 := by
  rcases x with r | σ
  · exact ⟨(L.gluing.part r.1).core_smooth r.2, (L.gluing.part r.1).core_regular r.2⟩
  · exact ⟨L.gluing.seg_smooth σ, L.gluing.seg_regular σ⟩

end Layout

namespace Layout

variable {c : BoundaryCollar X.carrier} (L : Layout c) {D : Double X}
  {Φ : X.Bulk → ℝ × ℝ → X.carrier} {O : X.Bulk → Set (ℝ × ℝ)}
  {f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}

/-- The curves of the drawn network: those of the pieces, and the segments in the slice. -/
def drawnStrand (f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ)
    (r : Fin L.network.graph.ribbons) : ℝ → X.carrier × ℝ :=
  Sum.elim (fun z => f z.1 z.2) (fun σ s => (c.push (L.curve σ s), (0 : ℝ)))
    (L.gluing.ribbonEquiv.symm r)

/-- The framings of the drawn network: those of the pieces, and upright along the segments. -/
def drawnFraming (ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (r : Fin L.network.graph.ribbons) : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
  Sum.elim (fun z => ν z.1 z.2) (fun _ _ => (0, 1)) (L.gluing.ribbonEquiv.symm r)

@[simp]
theorem drawnStrand_inl (i : L.Site) (ρ : (L.piece i).part.Inner) :
    L.drawnStrand f (L.ribbon (.inl ⟨i, ρ⟩)) = f i ρ := by
  simp [drawnStrand]

@[simp]
theorem drawnStrand_inr (σ : L.Seg) :
    L.drawnStrand f (L.ribbon (.inr σ)) = fun s => (c.push (L.curve σ s), (0 : ℝ)) := by
  simp [drawnStrand]

@[simp]
theorem drawnFraming_inl (i : L.Site) (ρ : (L.piece i).part.Inner) :
    L.drawnFraming ν (L.ribbon (.inl ⟨i, ρ⟩)) = ν i ρ := by
  simp [drawnFraming]

@[simp]
theorem drawnFraming_inr (σ : L.Seg) :
    L.drawnFraming ν (L.ribbon (.inr σ)) = fun _ => (0, 1) := by
  simp [drawnFraming]

/-- A vertical ribbon is drawn as a column. -/
theorem column_drawn (h : ∀ i, (L.piece i).part.IsDrawn D Φ O (f i) (ν i)) {p : X.Bulk}
    {above : Bool} {r : Fin L.network.graph.ribbons} (hp : L.network.IsVertical p above r) :
    L.network.IsLift r (if above then 1 else -1) (Φ p '' O p) (L.drawnStrand f r)
      (L.drawnFraming ν r) ∧
    IsColumn D.height (X.bulkPt p) (Φ p) above (L.drawnStrand f r) (L.drawnFraming ν r) ∧
    ∀ m ∈ D.surface.marks, D.incl m.pt = L.drawnStrand f r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
      (L.drawnStrand f r s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (L.drawnFraming ν r s).1 =
        β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
          EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨x, rfl⟩ := L.gluing.ribbonEquiv.surjective r
  obtain ⟨i, ρ, rfl, hρ⟩ := (L.isVertical_iff p above x).1 hp
  obtain ⟨hf, hν, hmem, hside, hinj, hend, hvel, hν1, hcol, hmark⟩ :=
    (h i).column p above ρ hρ
  rw [L.drawnStrand_inl, L.drawnFraming_inl]
  exact ⟨⟨(L.isFree_iff _ _).2 ⟨rfl, Or.inl ⟨p, above, hp⟩⟩, hf, hν, hmem, hside, hinj,
    hend.trans (L.gluing.network_strand (.inl ⟨i, ρ⟩) 1).symm,
    (L.strand_eq _).symm ▸ hvel, hν1⟩, hcol, hmark⟩

/-- A planar ribbon is drawn in the slice. -/
theorem planar_drawn (h : ∀ i, (L.piece i).part.IsDrawn D Φ O (f i) (ν i))
    {r : Fin L.network.graph.ribbons} (hr : L.network.IsPlanar r) :
    L.drawnStrand f r = L.network.strand r ∧
      Network.IsSmoothFraming (L.drawnStrand f r) (L.drawnFraming ν r) ∧
      (∀ e, ¬ L.network.graph.IsFree (r, e) → L.drawnFraming ν r (level e) = (0, 1)) ∧
      ((∀ b, L.network.IsBoundaryLeg b r →
        IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) →
          L.drawnFraming ν r = fun _ => (0, 1)) ∧
      ∀ b, L.network.IsBoundaryLeg b r →
        ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        IsHalfTwist X.orientation (L.drawnStrand f r) (L.drawnFraming ν r) ∧
          ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (L.drawnFraming ν r s).1 = 0 := by
  obtain ⟨⟨i, ρ⟩ | σ, rfl⟩ := L.gluing.ribbonEquiv.surjective r
  · rw [L.drawnStrand_inl, L.drawnFraming_inl]
    have hv : ∀ p above, ¬ (L.piece i).part.IsVertical p above ρ := fun p above hp =>
      hr p above ((L.isVertical_iff p above _).2 ⟨i, ρ, rfl, hp⟩)
    have hleg : ∀ {b}, (L.piece i).part.IsLeg b ρ → L.network.IsBoundaryLeg b
        (L.ribbon (.inl ⟨i, ρ⟩)) := fun hb => (L.isBoundaryLeg_iff _ _).2 ⟨i, ρ, rfl, hb⟩
    have hleg' : ∀ {b}, L.network.IsBoundaryLeg b (L.ribbon (.inl ⟨i, ρ⟩)) →
        (L.piece i).part.IsLeg b ρ := fun hb => by
      obtain ⟨i', ρ', e, hρ'⟩ := (L.isBoundaryLeg_iff _ _).1 hb
      cases e
      exact hρ'
    have hstrand : f i ρ = L.network.strand (L.ribbon (.inl ⟨i, ρ⟩)) :=
      ((h i).planar ρ hv).trans (L.strand_eq (.inl ⟨i, ρ⟩)).symm
    have hst : (∀ b, L.network.IsBoundaryLeg b (L.ribbon (.inl ⟨i, ρ⟩)) →
        IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) →
          ν i ρ = fun _ => (0, 1) := fun hpos =>
      (h i).straight ρ hv fun b hb => hpos b (hleg hb)
    refine ⟨hstrand, ?_, fun e he => ?_, hst, fun b hb hneg => ?_⟩
    · rw [(h i).planar ρ hv]
      by_cases hpos : ∀ b, L.network.IsBoundaryLeg b (L.ribbon (.inl ⟨i, ρ⟩)) →
          IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)
      · rw [hst hpos]
        exact isSmoothFraming_slice (L.core_smooth (.inl ⟨i, ρ⟩)).1
          (L.core_smooth (.inl ⟨i, ρ⟩)).2
      · simp only [not_forall] at hpos
        obtain ⟨b, hb, hneg⟩ := hpos
        exact ((h i).twist b ρ (hleg' hb) hneg).1
    · by_cases hpos : ∀ b, L.network.IsBoundaryLeg b (L.ribbon (.inl ⟨i, ρ⟩)) →
          IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)
      · rw [hst hpos]
      · simp only [not_forall] at hpos
        obtain ⟨b, hb, hneg⟩ := hpos
        cases e
        · exact absurd ((L.isFree_iff _ _).2 ⟨rfl, Or.inr ⟨b, hb⟩⟩) he
        · exact ((h i).twist b ρ (hleg' hb) hneg).2.2.1
    · obtain ⟨-, htw, -, hev⟩ := (h i).twist b ρ (hleg' hb) hneg
      rw [(h i).planar ρ hv]
      exact ⟨htw, hev⟩
  · rw [L.drawnStrand_inr, L.drawnFraming_inr]
    refine ⟨(L.strand_eq (.inr σ)).symm, isSmoothFraming_slice (L.core_smooth (.inr σ)).1
      (L.core_smooth (.inr σ)).2, fun _ _ => rfl, fun _ => rfl, fun b hb _ => ?_⟩
    obtain ⟨i', ρ', e, -⟩ := (L.isBoundaryLeg_iff b _).1 hb
    simp at e

variable (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
  (h : ∀ i, (L.piece i).part.IsDrawn D Φ O (f i) (ν i))

open scoped Classical in
/-- **The network of a layout with drawn pieces.** -/
def drawnNetwork : Network X :=
  L.network.redrawn (fun r s _ => L.strand_slice r s) (L.drawnStrand f) (L.drawnFraming ν)
    (fun r => if ∃ p, L.network.IsVertical p true r then 1 else -1)
    (fun r => ⋃ (p) (above) (_ : L.network.IsVertical p above r), Φ p '' O p)
    {r | ¬ L.network.IsPlanar r}
    (fun r hr => by
      simp only [Set.mem_ofPred, Network.IsPlanar, not_forall, not_not] at hr
      obtain ⟨p, above, hp⟩ := hr
      convert (L.column_drawn h hp).1 using 1
      · cases above
        · refine if_neg fun ⟨p', hp'⟩ => ?_
          exact Bool.false_ne_true (L.isVertical_unique hp hp').2
        · exact if_pos ⟨p, hp⟩
      · refine Subset.antisymm (iUnion₂_subset fun p' above' => iUnion_subset fun hp' => ?_)
          fun x hx => mem_iUnion₂.2 ⟨p, above, mem_iUnion.2 ⟨hp, hx⟩⟩
        rw [(L.isVertical_unique hp hp').1])
    (fun r hr =>
      have hp := L.planar_drawn h (not_not.1 hr)
      ⟨hp.1, hp.2.1, hp.2.2.1⟩)
    fun r hr r' hr' hne => by
      simp only [Set.mem_ofPred, Network.IsPlanar, not_forall, not_not] at hr hr'
      obtain ⟨p, above, hp⟩ := hr
      obtain ⟨p', above', hp'⟩ := hr'
      have hval : ∀ {q : X.Bulk} {a : Bool} {r}, L.network.IsVertical q a r →
          (if ∃ p, L.network.IsVertical p true r then (1 : ℝ) else -1) =
            if a then 1 else -1 := fun {q a r} hq => by
        cases a
        · exact if_neg fun ⟨q', hq'⟩ => Bool.false_ne_true (L.isVertical_unique hq hq').2
        · exact if_pos ⟨q, hq⟩
      by_cases hpp : p = p'
      · subst hpp
        have : above ≠ above' := fun e => hne (L.isVertical_eq hp (e ▸ hp'))
        left
        rw [hval hp, hval hp']
        cases above <;> cases above' <;> first | exact absurd rfl this | norm_num
      · refine Or.inr (disjoint_left.2 fun x hx hx' => ?_)
        simp only [mem_iUnion] at hx hx'
        obtain ⟨q, a, hq, hxq⟩ := hx
        obtain ⟨q', a', hq', hxq'⟩ := hx'
        rw [(L.isVertical_unique hq hp).1] at hxq
        rw [(L.isVertical_unique hq' hp').1] at hxq'
        exact disjoint_left.1 (hΦd p p' hpp) hxq hxq'

/-- The inner ribbons of the drawn network are the curves of the pieces. -/
theorem drawnNetwork_strand_inl (i : L.Site) (ρ : (L.piece i).part.Inner) :
    (L.drawnNetwork hΦd h).strand (L.ribbon (.inl ⟨i, ρ⟩)) = f i ρ :=
  L.drawnStrand_inl i ρ

/-- Their framings are those of the pieces. -/
theorem drawnNetwork_framing_inl (i : L.Site) (ρ : (L.piece i).part.Inner) :
    (L.drawnNetwork hΦd h).framing (L.ribbon (.inl ⟨i, ρ⟩)) = ν i ρ :=
  L.drawnFraming_inl i ρ

/-- The segments of the drawn network lie in the slice. -/
theorem drawnNetwork_strand_inr (σ : L.Seg) :
    (L.drawnNetwork hΦd h).strand (L.ribbon (.inr σ)) =
      fun s => (c.push (L.curve σ s), (0 : ℝ)) :=
  L.drawnStrand_inr σ

/-- They are framed upright. -/
theorem drawnNetwork_framing_inr (σ : L.Seg) :
    (L.drawnNetwork hΦd h).framing (L.ribbon (.inr σ)) = fun _ => (0, 1) :=
  L.drawnFraming_inr σ

/-- **The drawn network is one of the prescription**, in its collar. -/
theorem isFRS_drawn (hΦ : ∀ p, IsFieldChart p (Φ p) (O p)) :
    (L.drawnNetwork hΦd h).IsFRS D ∧
    (L.drawnNetwork hΦd h).IsShiftedBoundary c.depth c.proj := by
  set N := L.drawnNetwork hΦd h
  set f' := L.drawnStrand f
  set ν' := L.drawnFraming ν
  have hrest : ∀ r, L.network.IsPlanar r → _ := fun r hr => L.planar_drawn h hr
  have hlift : ∀ r p above, L.network.IsVertical p above r → _ := fun r p above hp =>
    L.column_drawn h hp
  have hplanar : ∀ {r}, N.IsPlanar r → f' r = L.network.strand r := fun {r} hr =>
    (hrest r hr).1
  have hshadow : N.shadow = L.network.shadow := by
    refine congrArg₂ (· ∪ ·) rfl (iUnion₂_congr fun r hr => ?_)
    show (fun s => (f' r s).1) '' Icc 0 1 = _
    rw [hplanar hr]
  have hmod : ∀ {r}, N.EndsAsModule r → f' r = L.network.strand r := fun {r} hr => by
    obtain ⟨x, rfl⟩ := L.gluing.ribbonEquiv.surjective r
    obtain ⟨τ, rfl, -⟩ := (L.endsAsModule_iff x).1 hr
    exact hplanar (L.isPlanar_seg τ)
  have hleg : ∀ {b r}, N.IsBoundaryLeg b r → f' r = L.network.strand r := fun h =>
    hplanar h.isPlanar
  have hline : ∀ x, L.network.IsOnBoundaryLine x → N.IsOnBoundaryLine x := fun x hx =>
    hx.imp_left fun ⟨r, hr, hrx⟩ => ⟨r, hr, show x ∈ (fun s => (f' r s).1) '' _ by
      rwa [hmod hr]⟩
  have hshift : N.IsShiftedBoundary c.depth c.proj := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := L.isShiftedBoundary
    refine ⟨fun x hx => hline x (h1 x hx), fun r hr s hs => ?_, h3, fun b x hx => ?_,
      fun x hx => ?_⟩
    · show c.depth (f' r s).1 = 1
      rw [hmod hr]
      exact h2 r hr s hs
    · refine (h4 b x hx).imp_left fun ⟨r, hr, hrx⟩ => ⟨r, hr, ?_⟩
      show x ∈ (fun s => (f' r s).1) '' _
      rwa [hleg hr]
    · refine (h5 x (hshadow ▸ hx)).imp (hline x) fun ⟨b, r, hr, hrx⟩ => ⟨b, r, hr, ?_⟩
      show x ∈ (fun s => (f' r s).1) '' _
      rwa [hleg hr]
  refine ⟨⟨L.isAssembled, ⟨fun r hr => ?_, fun r hr hpos s _ => ?_, fun b r hr => ?_, Φ, O,
    hΦd, fun p => ?_⟩, c.depth, c.proj, c.isCollar, hshift, hshadow ▸ L.hasDiscFaces⟩, hshift⟩
  · show (∀ s ∈ Icc (0 : ℝ) 1, (f' r s).2 = 0) ∧ ∀ s ∈ Ioc (0 : ℝ) 1, (f' r s).1 ∈ _
    rw [hplanar hr]
    exact ⟨fun s _ => L.strand_slice r s, fun s hs => L.strand_interior hr hs⟩
  · show ν' r s = (0, 1)
    exact congrFun ((hrest r hr).2.2.2.1 hpos) s
  · refine ⟨?_, fun hneg => ((hrest r hr.isPlanar).2.2.2.2 b hr hneg).1⟩
    show f' r 0 = _
    rw [hleg hr]
    obtain ⟨i, ρ, rfl, -, h0, -⟩ := L.leg_core hr
    exact (L.gluing.network_strand _ 0).trans (congrArg (fun y => (y, (0 : ℝ))) h0)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hΦ p
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun d hd => ?_, fun above r h =>
      (hlift r p above h).2.1⟩
    obtain ⟨i, d, rfl⟩ := L.exists_coupon d
    have hd' : (L.piece i).part.kind d = .bulkField p := (L.kind_coupon i d).symm.trans hd
    exact fun q hq => (congrFun (L.plaque_coupon i d) q).trans
      ((h i).field p d hd' q hq)

end Layout

/-- **Networks of the prescription exist** on every world sheet, over each of its doubles. -/
theorem exists_isFRS_network (D : Double X) : ∃ N : Network X, N.IsFRS D := by
  obtain ⟨c, L, Φ, O, hΦd, hΦ, hcols, htw⟩ := exists_layout D
  choose f ν h using fun i => (L.piece i).part.exists_isDrawn (fun p d hd =>
    hcols i p ((L.piece i).bulk_at p d (Or.inl hd))) (htw i)
  exact ⟨_, (L.isFRS_drawn hΦd h hΦ).1⟩

end DefectTQFT.FRS

end
