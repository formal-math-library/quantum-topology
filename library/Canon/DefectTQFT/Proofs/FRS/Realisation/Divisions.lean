/-
All drawings of one net have equal vectors, whatever the division.
-/
import Canon.DefectTQFT.Proofs.FRS.Realisation.LocalStep
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Subdivide.Insert

/-!
# Independence of the division

Given that divided nets can be drawn, that disc contents may be exchanged and that a vertex may be
inserted on the boundary, all carried drawings of one net have equal vectors: edges slide along
their segments, vertices are inserted inside small discs, and two divisions have a common
refinement.

## Main definitions

* `DefectTQFT.FRS.CanInsertOnBoundary Z P`: a vertex inserted on the boundary keeps the vector.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_drawing`: admissible divisions are drawn.
* `DefectTQFT.FRS.IsDrawnAlong.haveEqualVectors_of_net`: independence of the division.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- Drawings of a net and of the net with one more vertex on the boundary have equal vectors. -/
def CanInsertOnBoundary (Z : RTTheory k θ d) (P : Model D) : Prop :=
  ∀ {G V E : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier} {K K' : Network X}
    {x : X.carrier}, Net.IsNet G → x ∈ (𝓡∂ 2).boundary X.carrier → x ∉ V →
    IsDrawnAlong P G V E disc K → K.IsInRegion D → (∃ M, IsCarried D K M) →
    IsDrawnAlong P G (insert x V) E disc' K' → K'.IsInRegion D → (∃ M, IsCarried D K' M) →
    HaveEqualVectors Z.map Z.unit D K K'

variable {Z : RTTheory k θ d} {P : Model D} {G V E V' E' : Set X.carrier}
  {disc disc' : X.carrier → Net.Disc X.carrier} {K K' : Network X}

namespace IsDrawnAlong

/-- Of the points of a division only the bulk insertion is in a zone. -/
theorem eq_bulkPt_of_mem_zone (hK : IsDrawnAlong P G V E disc K) {b : X.Bulk} {q : X.carrier}
    (hq : q ∈ V ∪ E) (h : q ∈ (P.zone b).carrier) : q = X.bulkPt b := by
  by_contra hne
  exact disjoint_left.1 (hK.apart q hq _ (hK.bulkPt_mem_union b) hne)
    ((disc q).openPart_subset_carrier (hK.mem_openPart hq))
    ((disc _).openPart_subset_carrier (hK.zone_subset b h))

/-- **A division off the zones is drawn.** -/
theorem exists_drawing (hdraw : CanDraw P) (hG : Net.IsNet G) (hK : IsDrawnAlong P G V E disc K)
    (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M) (hdiv : IsDivision (markSet X) G V' E')
    (hzone : ∀ b, ∀ q ∈ V' ∪ E', q ∈ (P.zone b).carrier → q = X.bulkPt b) :
    ∃ disc₁ K₁, IsDrawnAlong P G V' E' disc₁ K₁ ∧ K₁.IsInRegion D ∧ ∃ M, IsCarried D K₁ M := by
  have hfin : ((V' ∪ E') \ range X.bulkPt).Finite := (hdiv.finite.union hdiv.finite').sdiff
  obtain ⟨U, t, hU⟩ := hK.exists_bulkDiscs hG hfin.isCompact
    fun b => disjoint_left.2 fun q hq hq' => hq'.2 ⟨b, (hzone b q hq'.1 hq).symm⟩
  have hsub : ∀ b, (U b).carrier ⊆ (disc (X.bulkPt b)).carrier := fun b => (hU b).1.2.2.2.1
  obtain ⟨disc₁, K₁, h, hr, hc, -⟩ := hdraw hK hKr hKc hG hdiv (fun _ => univ)
    (fun _ _ => univ_mem) U t (fun b => ⟨(hU b).1.1, (hU b).1.2.1, (hU b).1.2.2.1,
      (hsub b).trans (hK.inner _ (hK.bulkPt_mem_union b) (X.bulkPt_interior b)),
      fun q hq => by
        by_contra hne
        by_cases hb : q ∈ range X.bulkPt
        · obtain ⟨b', rfl⟩ := hb
          exact disjoint_left.1 (hK.apart _ (hK.bulkPt_mem_union b') _ (hK.bulkPt_mem_union b) hne)
            ((disc _).openPart_subset_carrier (hK.mem_openPart (hK.bulkPt_mem_union b')))
            (hsub b hq.2)
        · exact disjoint_left.1 (hU b).1.2.2.2.2.1 hq.2 ⟨hq.1, hb⟩,
      fun x hx => hK.zone_rest b x (hsub b hx), (hU b).1.2.2.2.2.2.1, (hU b).1.2.2.2.2.2.2⟩)
    (fun b b' hne => (hK.apart _ (hK.bulkPt_mem_union b) _ (hK.bulkPt_mem_union b')
      fun e => hne (X.bulkPt_injective e)).mono (hsub b) (hsub b'))
    fun b => (hU b).2
  exact ⟨disc₁, K₁, h, hr, hc⟩

/-- Around a straight inner point off the zones a disc with the net in one line misses given
points. -/
theorem exists_lineDisc (hK : IsDrawnAlong P G V E disc K) (hG : Net.IsNet G) {x : X.carrier}
    (hx : x ∈ G \ V) (hxi : x ∈ (𝓡∂ 2).interior X.carrier)
    (hxz : ∀ b, x ∉ (P.zone b).carrier) {Q : Set X.carrier} (hQ : Q.Finite) (hxQ : x ∉ Q) :
    ∃ W : Net.Disc X.carrier, W.centrePt = x ∧
      (∃ (m : ℕ) (φ : Fin m → ℝ → ℝ), Net.IsStar G W φ) ∧ Net.CutsCleanly ∅ G W ∧
      W.carrier ⊆ (𝓡∂ 2).interior X.carrier ∧ (∀ b, Disjoint (P.zone b).carrier W.carrier) ∧
      Disjoint W.carrier Q := by
  obtain ⟨W, τ, rfl, hW⟩ := hK.division.straight x hx
  obtain ⟨r, hr, hle, hsub⟩ := W.exists_shrink_subset
    (U := (⋃ b, (P.zone b).carrier)ᶜ ∩ Qᶜ ∩ (𝓡∂ 2).interior X.carrier)
    (inter_mem (inter_mem ((isClosed_iUnion_of_finite fun b =>
      (P.zone b).isClosed_carrier).isOpen_compl.mem_nhds (by simpa using hxz))
      (hQ.isClosed.isOpen_compl.mem_nhds hxQ))
      (((𝓡∂ 2).isOpen_interior (M := X.carrier) (n := ∞) (by simp)).mem_nhds hxi))
  have hlt : r / 2 < W.radius := by linarith
  refine ⟨W.shrink (r / 2) (half_pos hr) hlt.le, rfl, ⟨_, _, hW.shrink _ _⟩,
    hW.cutsCleanly_shrink hG.isClosed (by simp) _ hlt,
    fun y hy => (hsub _ (half_pos hr) hlt.le (by linarith) hy).2,
    fun b => disjoint_left.2 fun y hy hy' =>
      (hsub _ (half_pos hr) hlt.le (by linarith) hy').1.1 (mem_iUnion.2 ⟨b, hy⟩),
    disjoint_left.2 fun y hy => (hsub _ (half_pos hr) hlt.le (by linarith) hy).1.2⟩

/-- **Divisions which differ in a disc with one line have equal vectors.** -/
theorem haveEqualVectors_of_line (hdisc : IsDiscInvariant Z.map Z.unit D) (hex : CanExchange Z P)
    (hdraw : CanDraw P) (hG : Net.IsNet G) (hK : IsDrawnAlong P G V E disc K)
    (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M) (hK' : IsDrawnAlong P G V' E' disc' K')
    (hK'r : K'.IsInRegion D) (hK'c : ∃ M, IsCarried D K' M) {W : Net.Disc X.carrier} {m : ℕ}
    {φ : Fin m → ℝ → ℝ} (hW : Net.IsStar G W φ) (hcut : Net.CutsCleanly ∅ G W)
    (hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hzone : ∀ b, Disjoint (P.zone b).carrier W.carrier) (hWV : Disjoint W.carrier V)
    (hoff : Disjoint (V ∪ E) W.rim) (hoff' : Disjoint (V' ∪ E') W.rim)
    (hsame : ∀ q ∉ W.carrier, (q ∈ V ↔ q ∈ V') ∧ (q ∈ E ↔ q ∈ E')) :
    HaveEqualVectors Z.map Z.unit D K K' := by
  obtain ⟨p, hp, hpr⟩ := hW.exists_mem_rim
  have hlink : ∀ x ∈ G ∩ W.carrier, ∃ p ∈ G ∩ W.rim, Net.Linked G W x p := fun x hx =>
    ⟨p, ⟨hp.1, hpr⟩, hW.isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn hx
      Subset.rfl hp⟩
  refine hK.haveEqualVectors_of_local hdisc hex hdraw hG hG hKr hKc hK' hK'r hK'c W hint hzone
    hoff hoff' hsame (fun _ _ => Eventually.of_forall fun _ => Iff.rfl) (fun x hx hxW _ => ?_)
    hcut hcut hlink hlink fun _ _ _ _ => Iff.rfl
  obtain ⟨S, h1, h2, h3, h4, h5⟩ :=
    hK.division.exists_reach hG hWV hW.isPreconnected_inter_openPart hx hxW
  exact ⟨S, h1, h2, h3, h4, h5.mono (inter_subset_inter_right _ subset_union_left)⟩

/-- **An edge slides along its segment outside the zones.** -/
theorem haveEqualVectors_of_slide (hdisc : IsDiscInvariant Z.map Z.unit D) (hex : CanExchange Z P)
    (hdraw : CanDraw P) (hG : Net.IsNet G) (hK : IsDrawnAlong P G V E disc K)
    (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M) {e e' : X.carrier} (he : e ∈ E)
    (he' : e' ∈ connectedComponentIn (G \ V) e)
    (hK' : IsDrawnAlong P G V (insert e' (E \ {e})) disc' K') (hK'r : K'.IsInRegion D)
    (hK'c : ∃ M, IsCarried D K' M) : HaveEqualVectors Z.map Z.unit D K K' := by
  classical
  have hdiv := hK.division
  have heV : e ∈ G \ V := ⟨hdiv.subset' he, disjoint_right.1 hdiv.disjoint he⟩
  obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG heV (hdiv.edge_interior e he)
  have hone : ∀ q ∈ E, q ∈ connectedComponentIn (G \ V) e → q = e := fun q hq hqe =>
    (mem_singleton_iff.1 (he₀ ▸ ⟨hq, hqe⟩ : q ∈ ({e₀} : Set X.carrier))).trans
      (mem_singleton_iff.1
        (he₀ ▸ ⟨he, mem_connectedComponentIn heV⟩ : e ∈ ({e₀} : Set X.carrier))).symm
  obtain ⟨γ, hγ, -, -, hr⟩ := hdiv.exists_arc hG heV
  set T := {s ∈ Ioo (0 : ℝ) 1 | ∀ b, γ s ∉ (P.zone b).carrier}
  have hT : T.OrdConnected := by
    refine ⟨fun u hu w hw s hs => ⟨⟨hu.1.1.trans_le hs.1, hs.2.trans_lt hw.1.2⟩, fun b => ?_⟩⟩
    obtain ⟨m, φ, hφ⟩ := hK.star _ (hK.bulkPt_mem_union b)
    have hzr : (P.zone b).radius ≤ (disc (X.bulkPt b)).radius := (hK.zone_lt_disc b).le
    have hW := hφ.shrink (P.zone b).radius_pos hzr
    have hcarr : ((disc (X.bulkPt b)).shrink _ (P.zone b).radius_pos hzr).carrier =
        (P.zone b).carrier := by
      obtain ⟨h1, h2⟩ := hK.zone_chart b
      exact congrArg Net.Disc.carrier (Net.Disc.eq_of_eq h1 h2 rfl)
    have hc : ((disc (X.bulkPt b)).shrink _ (P.zone b).radius_pos hzr).centrePt = X.bulkPt b :=
      hK.centre _ (hK.bulkPt_mem_union b)
    have hb : X.bulkPt b ∈ V := hdiv.marks (Or.inl ⟨b, rfl⟩)
    have hord := hW.ordConnected_notMem (V := V) (hc.symm ▸ hb)
      (fun q hq => hc.symm ▸ hK.eq_bulkPt_of_mem_zone (Or.inl hq.1) (hcarr ▸ hq.2)) hγ hr
    rw [hcarr] at hord
    exact (hord.out ⟨hu.1, hu.2 b⟩ ⟨hw.1, hw.2 b⟩ hs).2
  have hS : _root_.IsPreconnected (γ '' T) := hT.isPreconnected.image γ
    (hγ.smooth.continuousOn.mono fun s hs => Ioo_subset_Icc_self hs.1)
  have hmem : ∀ y ∈ γ '' T, y ∈ connectedComponentIn (G \ V) e ∧
      ∀ b, y ∉ (P.zone b).carrier := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hr ▸ mem_image_of_mem γ hs.1, hs.2⟩
  have hin : ∀ y ∈ connectedComponentIn (G \ V) e, (∀ b, y ∉ (P.zone b).carrier) → y ∈ γ '' T := by
    intro y hy hyz
    obtain ⟨s, hs, rfl⟩ := hr.symm.le hy
    exact ⟨s, ⟨hs, hyz⟩, rfl⟩
  have hzone : ∀ q ∈ E, ∀ b, q ∉ (P.zone b).carrier := fun q hq b h =>
    disjoint_right.1 hdiv.disjoint hq
      (hK.eq_bulkPt_of_mem_zone (Or.inr hq) h ▸ hdiv.marks (Or.inl ⟨b, rfl⟩))
  have hex' : ∀ y ∈ γ '' T, ∃ d₁ K₁, IsDrawnAlong P G V (insert y (E \ {e})) d₁ K₁ ∧
      K₁.IsInRegion D ∧ ∃ M, IsCarried D K₁ M := fun y hy => by
    refine hK.exists_drawing hdraw hG hKr hKc (hdiv.slide hG he (hmem y hy).1) fun b q hq h => ?_
    rcases hq with hq | rfl | hq
    exacts [hK.eq_bulkPt_of_mem_zone (Or.inl hq) h, absurd h ((hmem _ hy).2 b),
      absurd h (hzone q hq.1 b)]
  set R : X.carrier → X.carrier → Prop := fun y z =>
    ∀ d₁ K₁ d₂ K₂, IsDrawnAlong P G V (insert y (E \ {e})) d₁ K₁ → K₁.IsInRegion D →
      (∃ M, IsCarried D K₁ M) → IsDrawnAlong P G V (insert z (E \ {e})) d₂ K₂ →
      K₂.IsInRegion D → (∃ M, IsCarried D K₂ M) → HaveEqualVectors Z.map Z.unit D K₁ K₂
  have hloc : ∀ y ∈ γ '' T, ∀ᶠ z in 𝓝[γ '' T] y, R y z := fun y hy => by
    have hyG := connectedComponentIn_subset _ _ (hmem y hy).1
    obtain ⟨W, hWc, ⟨m, φ, hW⟩, hcut, hint, hWz, hWQ⟩ := hK.exists_lineDisc hG hyG
      (Net.segment_subset_interior hdiv.straight (hdiv.edge_interior e he) (hmem y hy).1)
      (hmem y hy).2 (Q := V ∪ E \ {e}) (hdiv.finite.union hdiv.finite'.sdiff)
      fun h => h.elim hyG.2 fun h' => h'.2 (hone y h'.1 (hmem y hy).1)
    have hyW : y ∈ W.openPart := hWc ▸ W.centrePt_mem_openPart
    filter_upwards [mem_nhdsWithin_of_mem_nhds (W.isOpen_openPart.mem_nhds hyW)] with z hzW
    intro d₁ K₁ d₂ K₂ h₁ h₁r h₁c h₂ h₂r h₂c
    have hoff : ∀ a ∈ W.openPart, Disjoint (V ∪ insert a (E \ {e})) W.rim := fun a ha =>
      disjoint_left.2 fun q hq hqr => by
        rcases hq with hq | rfl | hq
        · exact disjoint_left.1 hWQ (W.rim_subset_carrier hqr) (Or.inl hq)
        · exact (mem_ball.1 ha.2).ne (mem_sphere.1 hqr.2)
        · exact disjoint_left.1 hWQ (W.rim_subset_carrier hqr) (Or.inr hq)
    refine h₁.haveEqualVectors_of_line hdisc hex hdraw hG h₁r h₁c h₂ h₂r h₂c hW hcut hint hWz
      (hWQ.mono_right subset_union_left) (hoff y hyW) (hoff z hzW) fun q hq => ⟨Iff.rfl, ?_⟩
    have hne : q ≠ y ∧ q ≠ z := ⟨fun h => hq (h ▸ W.openPart_subset_carrier hyW),
      fun h => hq (h ▸ W.openPart_subset_carrier hzW)⟩
    simp [hne.1, hne.2]
  have key : R e e' := hS.induction₂ R hloc
    (fun x y z _ hy _ hxy hyz d₁ K₁ d₂ K₂ h₁ h₁r h₁c h₂ h₂r h₂c => by
      obtain ⟨d₃, K₃, h₃, h₃r, h₃c⟩ := hex' y hy
      exact (hxy d₁ K₁ d₃ K₃ h₁ h₁r h₁c h₃ h₃r h₃c).trans
        (hyz d₃ K₃ d₂ K₂ h₃ h₃r h₃c h₂ h₂r h₂c))
    (fun x y _ _ hxy d₁ K₁ d₂ K₂ h₁ h₁r h₁c h₂ h₂r h₂c =>
      (hxy d₂ K₂ d₁ K₁ h₂ h₂r h₂c h₁ h₁r h₁c).symm)
    (hin e (mem_connectedComponentIn heV) (hzone e he))
    (hin e' he' fun b h => disjoint_right.1 hK'.division.disjoint (mem_insert _ _)
      (hK'.eq_bulkPt_of_mem_zone (Or.inr (mem_insert _ _)) h ▸ hdiv.marks (Or.inl ⟨b, rfl⟩)))
  have hE : insert e (E \ {e}) = E := by simp [he]
  exact key disc K disc' K' (hE.symm ▸ hK) hKr hKc hK' hK'r hK'c

/-- **All drawings of divisions with the same vertices have equal vectors.** -/
theorem haveEqualVectors_of_vertices (hdisc : IsDiscInvariant Z.map Z.unit D)
    (hex : CanExchange Z P) (hdraw : CanDraw P) (hG : Net.IsNet G)
    (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M)
    (hK' : IsDrawnAlong P G V E' disc' K') (hK'r : K'.IsInRegion D)
    (hK'c : ∃ M, IsCarried D K' M) : HaveEqualVectors Z.map Z.unit D K K' := by
  induction hn : (E' \ E).ncard using Nat.strong_induction_on generalizing E disc K with
  | _ n ih =>
  have hd' := hK'.division
  have hd := hK.division
  rcases (E' \ E).eq_empty_or_nonempty with h | ⟨e', he', hne⟩
  · have hEE : E' = E := (sdiff_eq_empty.1 h).antisymm fun e he => by
      have heV : e ∈ G \ V := ⟨hd.subset' he, disjoint_right.1 hd.disjoint he⟩
      obtain ⟨e₁, he₁⟩ := hd'.exists_edge hG heV (hd.edge_interior e he)
      obtain ⟨e₂, he₂⟩ := hd.exists_edge hG heV (hd.edge_interior e he)
      have h₁ : e₁ ∈ E' ∩ connectedComponentIn (G \ V) e := he₁ ▸ rfl
      have h2 : e ∈ ({e₂} : Set X.carrier) := he₂ ▸ ⟨he, mem_connectedComponentIn heV⟩
      have h3 : e₁ ∈ ({e₂} : Set X.carrier) := he₂ ▸ ⟨sdiff_eq_empty.1 h h₁.1, h₁.2⟩
      exact ((mem_singleton_iff.1 h3).trans (mem_singleton_iff.1 h2).symm) ▸ h₁.1
    subst hEE
    exact hK.haveEqualVectors_of_division hex hdraw hG hKr hKc hK' hK'r hK'c
  · have he'V : e' ∈ G \ V := ⟨hd'.subset' he', disjoint_right.1 hd'.disjoint he'⟩
    obtain ⟨e, he⟩ := hd.exists_edge hG he'V (hd'.edge_interior e' he')
    have hee : e ∈ E ∩ connectedComponentIn (G \ V) e' := he ▸ rfl
    have hcomp : e' ∈ connectedComponentIn (G \ V) e :=
      connectedComponentIn_eq hee.2 ▸ mem_connectedComponentIn he'V
    obtain ⟨d₁, K₁, h₁, h₁r, h₁c⟩ := hK.exists_drawing hdraw hG hKr hKc
      (hd.slide hG hee.1 hcomp) fun b q hq h => by
        rcases hq with hq | rfl | hq
        exacts [hK.eq_bulkPt_of_mem_zone (Or.inl hq) h,
          hK'.eq_bulkPt_of_mem_zone (Or.inr he') h, hK.eq_bulkPt_of_mem_zone (Or.inr hq.1) h]
    refine (hK.haveEqualVectors_of_slide hdisc hex hdraw hG hKr hKc hee.1 hcomp h₁ h₁r h₁c).trans
      (ih _ (hn ▸ ncard_lt_ncard ⟨fun q hq => ⟨hq.1, fun hqE => hq.2 (mem_insert_of_mem _
        ⟨hqE, fun hqe => ?_⟩)⟩, fun hss => (hss ⟨he', hne⟩).2 (mem_insert _ _)⟩
        (hd'.finite'.sdiff)) h₁ h₁r h₁c rfl)
    obtain ⟨e₁, he₁⟩ := hd'.exists_edge hG he'V (hd'.edge_interior e' he')
    have h1 : q ∈ ({e₁} : Set X.carrier) := he₁ ▸ ⟨hq.1, (hqe : q = e) ▸ hee.2⟩
    have h2 : e' ∈ ({e₁} : Set X.carrier) := he₁ ▸ ⟨he', mem_connectedComponentIn he'V⟩
    exact hq.2 ((mem_singleton_iff.1 h1).trans (mem_singleton_iff.1 h2).symm ▸ mem_insert _ _)

/-- **A vertex may be inserted** outside the zones. -/
theorem exists_insert (hdisc : IsDiscInvariant Z.map Z.unit D) (hex : CanExchange Z P)
    (hdraw : CanDraw P) (hbdry : CanInsertOnBoundary Z P) (hG : Net.IsNet G)
    (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M)
    {x : X.carrier} (hx : x ∈ G \ V) (hxz : ∀ b, x ∉ (P.zone b).carrier) :
    ∃ E₁ disc₁ K₁, IsDrawnAlong P G (insert x V) E₁ disc₁ K₁ ∧ K₁.IsInRegion D ∧
      (∃ M, IsCarried D K₁ M) ∧ HaveEqualVectors Z.map Z.unit D K K₁ := by
  have hdiv := hK.division
  by_cases hxi : x ∈ (𝓡∂ 2).interior X.carrier
  swap
  · have hxb : x ∈ (𝓡∂ 2).boundary X.carrier := by
      rwa [← ModelWithCorners.compl_boundary, notMem_compl_iff] at hxi
    obtain ⟨d₁, K₁, h₁, h₁r, h₁c⟩ := hK.exists_drawing hdraw hG hKr hKc
      (hdiv.insert_boundary hG hxb) fun b q hq h => by
        rcases hq with (rfl | hq) | hq
        exacts [absurd h (hxz b), hK.eq_bulkPt_of_mem_zone (Or.inl hq) h,
          hK.eq_bulkPt_of_mem_zone (Or.inr hq) h]
    exact ⟨E, d₁, K₁, h₁, h₁r, h₁c, hbdry hG hxb hx.2 hK hKr hKc h₁ h₁r h₁c⟩
  obtain ⟨e, he⟩ := hdiv.exists_edge hG hx hxi
  have hee : e ∈ E ∩ connectedComponentIn (G \ V) x := he ▸ rfl
  have hσ := connectedComponentIn_eq hee.2
  have heV : e ∈ G \ V := ⟨hdiv.subset' hee.1, disjoint_right.1 hdiv.disjoint hee.1⟩
  obtain ⟨γ, hγ, hγ0, hγ1, hr⟩ := hdiv.exists_arc hG heV
  obtain ⟨s₀, hs₀, hs₀e⟩ := hr.symm.le (hσ ▸ mem_connectedComponentIn hx :
    x ∈ connectedComponentIn (G \ V) e)
  obtain ⟨W, hWc, ⟨m, φ, hW⟩, hcut, hint, hWz, hWQ⟩ := hK.exists_lineDisc hG hx hxi hxz
    (Q := V ∪ E \ {e}) (hdiv.finite.union hdiv.finite'.sdiff)
    fun h => h.elim hx.2 fun h' => h'.2 (mem_singleton_iff.1
      (he ▸ ⟨h'.1, mem_connectedComponentIn hx⟩ : x ∈ ({e} : Set X.carrier)))
  have hxW : x ∈ W.openPart := hWc ▸ W.centrePt_mem_openPart
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ioo_mem_nhds hs₀.1 hs₀.2)
    ((hγ.smooth.continuousOn.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)).preimage_mem_nhds
      (W.isOpen_openPart.mem_nhds (hs₀e.symm ▸ hxW))))
  have hside : ∀ u, |u - s₀| < η → u ∈ Ioo (0 : ℝ) 1 ∧ γ u ∈ W.openPart := fun u hu =>
    hηW (by rwa [mem_ball, Real.dist_eq])
  obtain ⟨h1I, h1W⟩ := hside (s₀ - η / 2) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨h2I, h2W⟩ := hside (s₀ + η / 2) (by rw [abs_lt]; constructor <;> linarith)
  set y₁ := γ (s₀ - η / 2) with hy₁
  set y₂ := γ (s₀ + η / 2) with hy₂
  have hzW : ∀ b, ∀ y ∈ W.openPart, y ∉ (P.zone b).carrier := fun b y hy h =>
    disjoint_left.1 (hWz b) h (W.openPart_subset_carrier hy)
  have hσ₁ : y₁ ∈ connectedComponentIn (G \ V) e := hr ▸ mem_image_of_mem γ h1I
  obtain ⟨d₁, K₁, h₁, h₁r, h₁c⟩ := hK.exists_drawing hdraw hG hKr hKc
    (hdiv.slide hG hee.1 hσ₁) fun b q hq h => by
      rcases hq with hq | rfl | hq
      exacts [hK.eq_bulkPt_of_mem_zone (Or.inl hq) h, absurd h (hzW b _ h1W),
        hK.eq_bulkPt_of_mem_zone (Or.inr hq.1) h]
  have hins := hdiv.insert_interior hG hγ hee.1 hγ0 hγ1 hr h1I.1
    (s₀ := s₀) (s₂ := s₀ + η / 2) (by linarith) (by linarith) h2I.2
  rw [hs₀e] at hins
  obtain ⟨d₂, K₂, h₂, h₂r, h₂c⟩ := hK.exists_drawing hdraw hG hKr hKc hins fun b q hq h => by
    rcases hq with (rfl | hq) | rfl | rfl | hq
    exacts [absurd h (hxz b), hK.eq_bulkPt_of_mem_zone (Or.inl hq) h, absurd h (hzW b _ h1W),
      absurd h (hzW b _ h2W), hK.eq_bulkPt_of_mem_zone (Or.inr hq.1) h]
  refine ⟨_, d₂, K₂, h₂, h₂r, h₂c, (hK.haveEqualVectors_of_slide hdisc hex hdraw hG hKr hKc
    hee.1 hσ₁ h₁ h₁r h₁c).trans (h₁.haveEqualVectors_of_line hdisc hex hdraw hG h₁r h₁c h₂ h₂r h₂c
      hW hcut hint hWz (hWQ.mono_right subset_union_left) ?_ ?_ fun q hq => ?_)⟩
  · refine disjoint_left.2 fun q hq hqr => ?_
    rcases hq with hq | rfl | hq
    exacts [disjoint_left.1 hWQ (W.rim_subset_carrier hqr) (Or.inl hq),
      (mem_ball.1 h1W.2).ne (mem_sphere.1 hqr.2),
      disjoint_left.1 hWQ (W.rim_subset_carrier hqr) (Or.inr hq)]
  · refine disjoint_left.2 fun q hq hqr => ?_
    rcases hq with (rfl | hq) | rfl | rfl | hq
    exacts [(mem_ball.1 hxW.2).ne (mem_sphere.1 hqr.2),
      disjoint_left.1 hWQ (W.rim_subset_carrier hqr) (Or.inl hq),
      (mem_ball.1 h1W.2).ne (mem_sphere.1 hqr.2), (mem_ball.1 h2W.2).ne (mem_sphere.1 hqr.2),
      disjoint_left.1 hWQ (W.rim_subset_carrier hqr) (Or.inr hq)]
  · have hne : q ≠ x ∧ q ≠ y₁ ∧ q ≠ y₂ := ⟨fun h => hq (h ▸ W.openPart_subset_carrier hxW),
      fun h => hq (h ▸ W.openPart_subset_carrier h1W),
      fun h => hq (h ▸ W.openPart_subset_carrier h2W)⟩
    simp [← hy₁, ← hy₂, hne.1, hne.2.1, hne.2.2]

/-- **Any finite set of points of the net outside the zones may be inserted.** -/
theorem exists_grow (hdisc : IsDiscInvariant Z.map Z.unit D) (hex : CanExchange Z P)
    (hdraw : CanDraw P) (hbdry : CanInsertOnBoundary Z P) (hG : Net.IsNet G)
    (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M)
    {Q : Set X.carrier} (hQ : Q.Finite) (hQG : Q ⊆ G)
    (hQz : ∀ q ∈ Q, q ∉ V → ∀ b, q ∉ (P.zone b).carrier) :
    ∃ E₁ disc₁ K₁, IsDrawnAlong P G (V ∪ Q) E₁ disc₁ K₁ ∧ K₁.IsInRegion D ∧
      (∃ M, IsCarried D K₁ M) ∧ HaveEqualVectors Z.map Z.unit D K K₁ := by
  induction Q, hQ using Set.Finite.induction_on with
  | empty => exact ⟨E, disc, K, by rwa [union_empty], hKr, hKc, HaveEqualVectors.refl Z K⟩
  | @insert x Q _ _ ih =>
    obtain ⟨E₁, d₁, K₁, h₁, h₁r, h₁c, hv⟩ := ih (fun q hq => hQG (mem_insert_of_mem _ hq))
      fun q hq => hQz q (mem_insert_of_mem _ hq)
    by_cases hxV : x ∈ V ∪ Q
    · exact ⟨E₁, d₁, K₁, by rwa [union_insert, insert_eq_of_mem hxV], h₁r, h₁c, hv⟩
    obtain ⟨E₂, d₂, K₂, h₂, h₂r, h₂c, hv₂⟩ := h₁.exists_insert hdisc hex hdraw hbdry hG h₁r h₁c
      ⟨hQG (mem_insert _ _), hxV⟩ (hQz x (mem_insert _ _) fun h => hxV (Or.inl h))
    exact ⟨E₂, d₂, K₂, by rwa [union_insert], h₂r, h₂c, hv.trans hv₂⟩

/-- **Independence of the division**: all carried drawings of one net have equal vectors. -/
theorem haveEqualVectors_of_net (hdisc : IsDiscInvariant Z.map Z.unit D) (hex : CanExchange Z P)
    (hdraw : CanDraw P) (hbdry : CanInsertOnBoundary Z P) (hG : Net.IsNet G)
    (hK : IsDrawnAlong P G V E disc K) (hKr : K.IsInRegion D) (hKc : ∃ M, IsCarried D K M)
    (hK' : IsDrawnAlong P G V' E' disc' K') (hK'r : K'.IsInRegion D)
    (hK'c : ∃ M, IsCarried D K' M) : HaveEqualVectors Z.map Z.unit D K K' := by
  have hsub : ∀ {V₁ E₁ V₂ E₂ : Set X.carrier} {d₂ : X.carrier → Net.Disc X.carrier}
      {N : Network X}, IsDivision (markSet X) G V₁ E₁ → IsDrawnAlong P G V₂ E₂ d₂ N →
      ∀ q ∈ V₂, q ∉ V₁ → ∀ b, q ∉ (P.zone b).carrier := fun h₁ h₂ q hq hq₁ b h =>
    hq₁ (h₁.marks (Or.inl ⟨b, (h₂.eq_bulkPt_of_mem_zone (Or.inl hq) h).symm⟩))
  obtain ⟨E₁, d₁, K₁, h₁, h₁r, h₁c, hv⟩ := hK.exists_grow hdisc hex hdraw hbdry hG hKr hKc
    hK'.division.finite hK'.division.subset (hsub hK.division hK')
  obtain ⟨E₂, d₂, K₂, h₂, h₂r, h₂c, hv'⟩ := hK'.exists_grow hdisc hex hdraw hbdry hG hK'r hK'c
    hK.division.finite hK.division.subset (hsub hK'.division hK)
  exact (hv.trans (h₁.haveEqualVectors_of_vertices hdisc hex hdraw hG h₁r h₁c
    (union_comm V' V ▸ h₂) h₂r h₂c)).trans hv'.symm

end IsDrawnAlong

end DefectTQFT.FRS

end
