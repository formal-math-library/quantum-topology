import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Value.Ends
import Canon.Lemmas.BordismPresentation.StringNet.Value.Split

/-!
# Uniqueness of values

With central endomorphisms of the unit the values of a graph in a piece of a disc differ by a
rotation only, and on given legs there is one.  Small pieces hold at most one vertex and no whole
edge, and two values of a larger piece are split by one generic line near its middle.

## Main results

* `BordismPresentation.StringNets.turned_of_hasValue`: two values differ by a rotation.
* `BordismPresentation.StringNets.HasValue.eq`: the value on given legs is unique.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h : ℂ → S} {Q : Set ℂ}

/-- All values of a piece differ by rotations. -/
def HasTurnedValues (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) : Prop :=
  ∀ x y : Σ L : List (Leg C), legCalculus.Val L,
    HasValue G h Q x.1 x.2 → HasValue G h Q y.1 y.2 → Turned x y

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

omit [PivotalCategoryB C] [T2Space S] in
/-- Small pieces hold at most one vertex and no whole edge. -/
theorem exists_small (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : Set ℂ, Q ⊆ unitSquare → (∀ z ∈ Q, ∀ w ∈ Q, dist z w < δ) →
      (∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w) ∧
        ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q := by
  set F : Set S := range G.vertex ∪ range (fun e => G.edge e (1 / 3)) ∪
    range (fun e => G.edge e (2 / 3))
  have hF : F.Finite := ((finite_range _).union (finite_range _)).union (finite_range _)
  have hZ : (unitSquare ∩ h ⁻¹' F).Finite := Set.Finite.of_finite_image
    (hF.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)) (hd.injOn.mono inter_subset_left)
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ unitSquare ∩ h ⁻¹' F, ∀ w ∈ unitSquare ∩ h ⁻¹' F, z ≠ w → δ ≤ dist z w := by
    have hP : (((unitSquare ∩ h ⁻¹' F) ×ˢ (unitSquare ∩ h ⁻¹' F)) ∩ {p | p.1 ≠ p.2}).Finite :=
      (hZ.prod hZ).subset inter_subset_left
    rcases eq_empty_or_nonempty
        (((unitSquare ∩ h ⁻¹' F) ×ˢ (unitSquare ∩ h ⁻¹' F)) ∩ {p | p.1 ≠ p.2}) with he | hne
    · exact ⟨1, one_pos, fun z hz w hw hne => absurd
        (show (z, w) ∈ _ ∩ {p : ℂ × ℂ | p.1 ≠ p.2} from ⟨mk_mem_prod hz hw, hne⟩)
        (eq_empty_iff_forall_notMem.1 he _)⟩
    · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ (fun p : ℂ × ℂ => dist p.1 p.2) hP hne
      exact ⟨dist p.1 p.2, dist_pos.2 hp.2, fun z hz w hw hzw => hmin (z, w) ⟨⟨hz, hw⟩, hzw⟩⟩
  refine ⟨δ, hδ, fun Q hQ hsmall => ⟨fun v w hv hw => ?_, fun e he => ?_⟩⟩
  · obtain ⟨z, hz, hzv⟩ := hv
    obtain ⟨z', hz', hzw⟩ := hw
    refine G.vertex_injective (hzv.symm.trans (Eq.trans ?_ hzw))
    by_contra hne
    exact (hsmall z hz z' hz').not_ge (hsep z ⟨hQ hz, .inl (.inl ⟨v, hzv.symm⟩)⟩ z'
      ⟨hQ hz', .inl (.inl ⟨w, hzw.symm⟩)⟩ fun e' => hne (congrArg h e'))
  · have h13 : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have h23 : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨z, hz, hze⟩ := he ⟨_, Ioo_subset_Icc_self h13, rfl⟩
    obtain ⟨z', hz', hze'⟩ := he ⟨_, Ioo_subset_Icc_self h23, rfl⟩
    have heq : z = z' := by
      by_contra hne
      exact (hsmall z hz z' hz').not_ge (hsep z ⟨hQ hz, .inl (.inr ⟨e, hze.symm⟩)⟩ z'
        ⟨hQ hz', .inr ⟨e, hze'.symm⟩⟩ hne)
    have := G.edge_injOn e h13 h23 (hze.symm.trans ((congrArg h heq).trans hze'))
    norm_num at this

/-- The values of a piece with at most one vertex and no whole edge differ by rotations. -/
theorem hasTurnedValues_forest (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hone : ∀ v w, G.vertex v ∈ h '' Q → G.vertex w ∈ h '' Q → v = w)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) : HasTurnedValues G.toGraphData h Q := by
  rintro ⟨L, c⟩ ⟨L', c'⟩ hv hv'
  rcases eq_empty_or_nonempty (interior Q) with hi | hi
  · rw [eq_of_interior_eq_empty hi hv, eq_of_interior_eq_empty hi hv']
    exact Turned.refl _
  obtain ⟨a, ht⟩ := exists_turned
    ((hasLegs_of_hasValue G hd hv hQ).isRotated G hi (hasLegs_of_hasValue G hd hv' hQ)) c
  obtain rfl : c' = a := hasValue_forest_unique hC G hd hQ hone hwhole hv' (ht.hasValue hv)
  exact ht

/-- **A generic line splits two values alike**: if on both sides of all lines of one direction
between two of them the values differ by rotations only, so they do on the piece. -/
theorem hasTurnedValues_of_cuts (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {n : ℂ} (hn : n ≠ 0) {lo hi : ℝ} (hlt : lo < hi)
    (hsides : ∀ b ∈ Ioo lo hi, HasTurnedValues G.toGraphData h (Q ∩ lowerSide n b) ∧
      HasTurnedValues G.toGraphData h (Q ∩ upperSide n b)) :
    HasTurnedValues G.toGraphData h Q := by
  rintro ⟨L, c⟩ ⟨L', c'⟩ hv hv'
  rcases eq_empty_or_nonempty (interior Q) with hi0 | hi0
  · rw [eq_of_interior_eq_empty hi0 hv, eq_of_interior_eq_empty hi0 hv']
    exact Turned.refl _
  have H := hasLegs_of_hasValue G hd hv hQ
  have H' := hasLegs_of_hasValue G hd hv' hQ
  have hLL : L ~r L' := H.isRotated G hi0 H'
  obtain ⟨B, hB, hsp⟩ := exists_split hC G hd hQ hv
  obtain ⟨B', hB', hsp'⟩ := exists_split hC G hd hQ hv'
  obtain ⟨b, hb, hgen⟩ :=
    (Ioo_infinite hlt).exists_notMem_finite ((hB.union hB').image fun z => (conj n * z).re)
  have havoid : ∀ z ∈ B ∪ B', (conj n * z).re ≠ b := fun z hz e => hgen ⟨z, hz, e⟩
  by_cases hl : ∃ m ∈ interior Q, (conj n * m).re = b
  · -- both values are split by the line
    obtain ⟨V, X, W, a₁, a₂, hc, h₁, h₂, ht⟩ :=
      hsp n b hn hl fun z hz => havoid z (.inl hz)
    obtain ⟨V', X', W', a₁', a₂', hc', h₁', h₂', ht'⟩ :=
      hsp' n b hn hl fun z hz => havoid z (.inr hz)
    have hr : V ++ W ~r L := ht.isRotated
    have hr' : V' ++ W' ~r L' := ht'.isRotated
    obtain ⟨memV, memW⟩ := mem_iff_of_split G hd hQ hc h₁ h₂ hr
    obtain ⟨memV', memW'⟩ := mem_iff_of_split G hd hQ hc' h₁' h₂' hr'
    have hnd := List.nodup_append.1 (hr.perm.nodup_iff.2 H.nodup.of_map)
    have hnd' := List.nodup_append.1 (hr'.perm.nodup_iff.2 H'.nodup.of_map)
    have hpV : V.Perm V' := (List.perm_ext_iff_of_nodup hnd.1 hnd'.1).2 fun z => by
      rw [memV, memV', hLL.mem_iff]
    have hpW : W.Perm W' := (List.perm_ext_iff_of_nodup hnd.2.1 hnd'.2.1).2 fun z => by
      rw [memW, memW', hLL.mem_iff]
    have H₁ := hasLegs_of_hasValue G hd h₁ (hQ.inter_lowerSide n b)
    have H₁' := hasLegs_of_hasValue G hd h₁' (hQ.inter_lowerSide n b)
    have hr₁ : V ++ X ~r V' ++ X' := ((hsides b hb).1 ⟨_, a₁⟩ ⟨_, a₁'⟩ h₁ h₁').isRotated
    have hpX : X.Perm X' := (List.perm_ext_iff_of_nodup (List.nodup_append.1 H₁.nodup.of_map).2.1
      (List.nodup_append.1 H₁'.nodup.of_map).2.1).2 fun z => by
        constructor
        · intro hz
          exact (List.mem_append.1 (hr₁.mem_iff.1 (List.mem_append_right _ hz))).resolve_left
            fun hzV => hc'.off_line z (List.mem_append_left _ hzV) (hc.interior_line z hz).2
        · intro hz
          exact (List.mem_append.1 (hr₁.mem_iff.2 (List.mem_append_right _ hz))).resolve_left
            fun hzV => hc.off_line z (List.mem_append_left _ hzV) (hc'.interior_line z hz).2
    obtain ⟨rfl, rfl, rfl⟩ := hc.eq hQ hl hc'
      (fun x hx => H.mem_frontier x (hr.mem_iff.1 hx)) ((hr.perm.map _).nodup_iff.2 H.nodup)
      hpV hpX hpW
    have H₂ := hasLegs_of_hasValue G hd h₂ (hQ.inter_upperSide n b)
    obtain rfl := Turned.eq H₁.nodup.of_map ((hsides b hb).1 ⟨_, a₁⟩ ⟨_, a₁'⟩ h₁ h₁')
    obtain rfl := Turned.eq H₂.nodup.of_map ((hsides b hb).2 ⟨_, a₂⟩ ⟨_, a₂'⟩ h₂ h₂')
    exact ht.symm.trans ht'
  · -- the piece lies on one side
    push Not at hl
    have hcl : Q ⊆ closure (interior Q) := fun z hz => by
      rw [hQ.convex.closure_interior_eq_closure_of_nonempty_interior hi0]
      exact subset_closure hz
    have hcont : Continuous fun z : ℂ => (conj n * z).re :=
      Complex.continuous_re.comp (continuous_const.mul continuous_id)
    have hside : interior Q ⊆ {z | (conj n * z).re < b} ∨
        interior Q ⊆ {z | b < (conj n * z).re} := by
      rcases hQ.convex.interior.isPreconnected.subset_or_subset (isOpen_lt hcont continuous_const)
        (isOpen_lt continuous_const hcont) (disjoint_left.2 fun z (h1 : (conj n * z).re < b)
            (h2 : b < (conj n * z).re) =>
          lt_asymm h1 h2)
        (fun z hz => (hl z hz).lt_or_gt) with hside | hside
      exacts [.inl hside, .inr hside]
    rcases hside with hside | hside
    · have e : Q ∩ lowerSide n b = Q := inter_eq_left.2 fun z hz =>
        (isClosed_lowerSide n b).closure_subset_iff.2 (fun w hw => show (conj n * w).re ≤ b from
          le_of_lt (show (conj n * w).re < b from hside hw)) (hcl hz)
      exact (e ▸ (hsides b hb).1) _ _ hv hv'
    · have e : Q ∩ upperSide n b = Q := inter_eq_left.2 fun z hz =>
        (upperSide_eq_lowerSide n b ▸ isClosed_lowerSide (-n) (-b)).closure_subset_iff.2
          (fun w hw => show b ≤ (conj n * w).re from
            le_of_lt (show b < (conj n * w).re from hside hw)) (hcl hz)
      exact (e ▸ (hsides b hb).2) _ _ hv hv'

/-- **Two values of a piece differ by a rotation.** -/
theorem turned_of_hasValue (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {L L' : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    {c' : 𝟙_ C ⟶ legsObj L'} (hv : HasValue G.toGraphData h Q L c)
    (hv' : HasValue G.toGraphData h Q L' c') :
    Turned (⟨L, c⟩ : Σ L : List (Leg C), legCalculus.Val L) ⟨L', c'⟩ := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_small G hd
  have main : ∀ (k : ℕ) (Q : Set ℂ), IsPiece Q → ∀ x₀ y₀ : ℝ,
      (∀ z ∈ Q, z.re ∈ Icc x₀ (x₀ + δ / 4 * (3 / 2) ^ k) ∧
        z.im ∈ Icc y₀ (y₀ + δ / 4 * (3 / 2) ^ k)) → HasTurnedValues G.toGraphData h Q := by
    intro k
    induction k with
    | zero =>
      intro Q hQ x₀ y₀ hbox
      obtain ⟨hone, hwhole⟩ := hsmall Q hQ.subset fun z hz w hw => by
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hbox z hz
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hbox w hw
        have := Complex.norm_le_abs_re_add_abs_im (z - w)
        simp only [Complex.sub_re, Complex.sub_im, pow_zero, mul_one] at this a2 a4 b2 b4
        rw [dist_eq_norm]
        have : |z.re - w.re| ≤ δ / 4 := abs_le.2 ⟨by linarith, by linarith⟩
        have : |z.im - w.im| ≤ δ / 4 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      exact hasTurnedValues_forest hC G hd hQ hone hwhole
    | succ k ih =>
      intro Q hQ x₀ y₀ hbox
      set r := δ / 4 * (3 / 2) ^ k with hr
      have hr0 : 0 < r := by positivity
      have hr' : δ / 4 * (3 / 2) ^ (k + 1) = 3 / 2 * r := by rw [hr, pow_succ]; ring
      rw [hr'] at hbox
      -- halve the height
      have hy : ∀ Q : Set ℂ, IsPiece Q → ∀ x₁ : ℝ, (∀ z ∈ Q, z.re ∈ Icc x₁ (x₁ + r) ∧
          z.im ∈ Icc y₀ (y₀ + 3 / 2 * r)) → HasTurnedValues G.toGraphData h Q := by
        intro Q hQ x₁ hb
        refine hasTurnedValues_of_cuts hC G hd hQ Complex.I_ne_zero
          (lo := y₀ + r / 2) (hi := y₀ + r) (by linarith) fun b hbI =>
            ⟨ih _ (hQ.inter_lowerSide _ b) x₁ y₀ fun z hz => ⟨(hb z hz.1).1, ?_⟩,
              ih _ (hQ.inter_upperSide _ b) x₁ (y₀ + r / 2) fun z hz => ⟨(hb z hz.1).1, ?_⟩⟩
        · have h1 : (conj Complex.I * z).re ≤ b := hz.2
          simp at h1
          exact ⟨(hb z hz.1).2.1, by linarith [hbI.2]⟩
        · have h1 : b ≤ (conj Complex.I * z).re := hz.2
          simp at h1
          exact ⟨by linarith [hbI.1], by linarith [(hb z hz.1).2.2]⟩
      refine hasTurnedValues_of_cuts hC G hd hQ one_ne_zero
        (lo := x₀ + r / 2) (hi := x₀ + r) (by linarith) fun b hbI =>
          ⟨hy _ (hQ.inter_lowerSide _ b) x₀ fun z hz => ⟨?_, (hbox z hz.1).2⟩,
            hy _ (hQ.inter_upperSide _ b) (x₀ + r / 2) fun z hz => ⟨?_, (hbox z hz.1).2⟩⟩
      · have h1 : (conj (1 : ℂ) * z).re ≤ b := hz.2
        simp at h1
        exact ⟨(hbox z hz.1).1.1, by linarith [hbI.2]⟩
      · have h1 : b ≤ (conj (1 : ℂ) * z).re := hz.2
        simp at h1
        exact ⟨by linarith [hbI.1], by linarith [(hbox z hz.1).1.2]⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 / δ) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 : 1 ≤ δ / 4 * (3 / 2) ^ k := by
    have := (div_lt_iff₀ hδ).1 hk
    linarith
  refine main k Q hQ 0 0 (fun z hz => ?_) ⟨L, c⟩ ⟨L', c'⟩ hv hv'
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hQ.subset hz
  exact ⟨⟨a1, by linarith⟩, a3, by linarith⟩

/-- **The value on given legs is unique.** -/
theorem HasValue.eq (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {L : List (Leg C)} {c c' : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h Q L c) (hv' : HasValue G.toGraphData h Q L c') : c = c' :=
  Turned.eq (hasLegs_of_hasValue G hd hv hQ).nodup.of_map
    (turned_of_hasValue hC G hd hQ hv hv')

end BordismPresentation.StringNets
