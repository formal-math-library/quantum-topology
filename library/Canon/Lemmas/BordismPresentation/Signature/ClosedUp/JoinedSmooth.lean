/-
The closed-up 3-manifolds of two factors sit smoothly in that of their horizontal composite.
-/
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Charts
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.SurfaceMap
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Collared
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Smoothness of the maps of a joined closed-up 3-manifold

For collared gluings of the sources and of the targets, the two maps which join the closed-up
3-manifolds of `x` and `y` to that of a horizontal composite (`BordismB.CSig.IsJoinedClosedUp`)
are orientation-preserving local diffeomorphisms off the middle cylinder.  Off the faces they are
composites of such maps.  Across a face they carry the chart of the factor to the chart of the
composite: over a bounding 3-manifold this is where the collars of the gluing have to be those of
the pieces.

## Main results

* `BordismB.CSig.IsJoinedClosedUp.locally_left`, `locally_right`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace BordismPresentation.Signature

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
  {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
  {oP : Manifold.Orientation I P}

omit [FiniteDimensional ℝ E] in
/-- A map which carries one orientation-preserving local diffeomorphism to another is one. -/
theorem locally_of_comp {j : M → N} {j' : M → P} {β : N → P} {w : M}
    (hj : IsLocalDiffeomorphAt I I ∞ j w ∧ oM.PreservesAt oN j w)
    (hj' : IsLocalDiffeomorphAt I I ∞ j' w ∧ oM.PreservesAt oP j' w)
    (h : ∀ u, β (j u) = j' u) :
    IsLocalDiffeomorphAt I I ∞ β (j w) ∧ oN.PreservesAt oP β (j w) :=
  have hd := isLocalDiffeomorphAt_of_eventually_comp_eq hj.1 hj'.1 (Eventually.of_forall h)
  ⟨hd, hj.2.of_comp_right (by rw [show β ∘ j = j' from funext h]; exact hj'.2)
    (hd.mdifferentiableAt (by simp)) (hj.1.mdifferentiableAt (by simp))⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

/-- A map which near a seam carries a chart across it to a chart across a seam, and which
preserves orientation at points of the chart arbitrarily near, is an orientation-preserving local
diffeomorphism there. -/
theorem locally_of_seam {χ : ℝ × F → N} {χ' : ℝ × F' → P} {c : W → F} {ψ : W → F'} {w : W}
    {β : N → P} (hc : IsLocalDiffeomorphAt J J ∞ c w) (hψ : IsLocalDiffeomorphAt J J ∞ ψ w)
    (hχ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ χ (0, c w))
    (hχ' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ χ' (0, ψ w))
    (hev : ∀ᶠ q in 𝓝 ((0 : ℝ), w), β (χ (q.1, c q.2)) = χ' (q.1, ψ q.2))
    {L : Filter ℝ} [L.NeBot] (hL : L ≤ 𝓝 0)
    (hoff : ∀ᶠ s in L, oN.PreservesAt oP β (χ (s, c w))) :
    IsLocalDiffeomorphAt I I ∞ β (χ (0, c w)) ∧ oN.PreservesAt oP β (χ (0, c w)) := by
  have hid : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) 0 :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0
  have hd : IsLocalDiffeomorphAt I I ∞ β (χ (0, c w)) :=
    isLocalDiffeomorphAt_of_eventually_comp_eq (j := χ ∘ Prod.map id c)
      (j' := χ' ∘ Prod.map id ψ) (w := ((0 : ℝ), w))
      (IsLocalDiffeomorphAt.comp I N (hid.prodMap hc) (g := χ) hχ)
      (IsLocalDiffeomorphAt.comp I P (hid.prodMap hψ) (g := χ') hχ') hev
  refine ⟨hd, Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) hd (mem_closure_of_tendsto (b := L) (f := fun s => χ (s, c w)) ?_ hoff)⟩
  exact (hχ.contMDiffAt.continuousAt.tendsto.comp
    ((continuous_id.prodMk continuous_const).tendsto' 0 _ rfl)).mono_left hL

end Comp

/-- A point of the half line at a positive height is not its end. -/
theorem halfLineMk_ne_zero {s : ℝ} (hs : 0 < s) :
    (halfLineMk s : EuclideanHalfSpace 1) ≠ halfLineMk 0 := fun h => hs.ne'
  ((halfLineCoord_mk_of_nonneg hs.le).symm.trans
    ((congrArg halfLineCoord h).trans (halfLineCoord_mk_of_nonneg le_rfl)))

/-- Heights near zero are small on the half line. -/
theorem eventually_halfLineMk_lt {W : Type*} [TopologicalSpace W] {ε : ℝ} (hε : 0 < ε) (w : W) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), w), (halfLineMk q.1).1 0 < ε ∧ (halfLineMk (-q.1)).1 0 < ε ∧
      q.1 < ε ∧ -ε < q.1 := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (neg_neg_of_pos hε) hε)] with q hq
  exact ⟨(halfLineCoord_mk q.1).trans_lt (max_lt hq.2 hε),
    (halfLineCoord_mk (-q.1)).trans_lt (max_lt (neg_lt.1 hq.1) hε), hq.2, hq.1⟩

end BordismPresentation.Signature

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)
open BordismPresentation.Signature (locally_comp locally_of_comp locally_of_seam halfLineMk_ne_zero
  eventually_halfLineMk_lt)

variable {A B C : Obj} {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier} {l₂ : g'.bounding.carrier → h'.bounding.carrier}

/-- The three pieces cover the closed-up surface. -/
theorem Hom.incl_cases (h : Hom A C) (q : h.closed.carrier) :
    q ∈ range h.inclIn ∨ q ∈ range h.inclBordism ∨ q ∈ range h.inclOut := by
  obtain ⟨G, a, b, c, hG, hC, hI, hS⟩ := h.isClosedUp
  rcases hC.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | hm
  · rcases hG.range_union.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨p, congrFun hI p⟩
    · exact Or.inr (Or.inl ⟨p, congrFun hS p⟩)
  · exact Or.inr (Or.inr hm)

/-- Off its boundary the first bounding 3-manifold goes into that of the composite, off the
boundary, by an orientation-preserving local diffeomorphism. -/
theorem Hom.IsGluing.locally_left (hh : f.IsGluing g h a₁ a₂ k₁ k₂) {p : f.bounding.carrier}
    (hp : ∀ q, p ≠ f.bounding.targetCollar (halfLineMk 0, q)) :
    (IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ k₁ p ∧
        f.bounding.orientation.PreservesAt h.bounding.orientation k₁ p) ∧
      ∀ q, k₁ p ≠ h.bounding.targetCollar (halfLineMk 0, q) := by
  obtain ⟨hS, hK, eI, eS₁, eS₂, eO⟩ := hh
  refine ⟨hK.2.2.2.1 p fun ⟨z, hz, he⟩ => hp (f.inclOut z.2) (he.symm.trans
    (congrArg f.collarOut (eq_halfLineMk_zero_prod hz))), fun q he => ?_⟩
  have hne : ∀ r, k₁ p ≠ k₂ r := fun r hr => by
    obtain ⟨y, hy, -⟩ := (hK.2.2.1.2 _ _).1 hr
    exact hp _ hy
  rcases h.incl_cases q with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact hp _ (hK.2.1.1 (he.trans (eI r)))
  · rcases hS.exists_eq r with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact hp _ (hK.2.1.1 (he.trans (eS₁ r)))
    · exact hne _ (he.trans (eS₂ r))
  · exact hne _ (he.trans (eO r))

/-- Off its boundary the second bounding 3-manifold goes into that of the composite, off the
boundary, by an orientation-preserving local diffeomorphism. -/
theorem Hom.IsGluing.locally_right (hh : f.IsGluing g h a₁ a₂ k₁ k₂) {p : g.bounding.carrier}
    (hp : ∀ q, p ≠ g.bounding.targetCollar (halfLineMk 0, q)) :
    (IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ k₂ p ∧
        g.bounding.orientation.PreservesAt h.bounding.orientation k₂ p) ∧
      ∀ q, k₂ p ≠ h.bounding.targetCollar (halfLineMk 0, q) := by
  obtain ⟨hS, hK, eI, eS₁, eS₂, eO⟩ := hh
  refine ⟨hK.2.2.2.2.1 p fun ⟨z, hz, he⟩ => hp (g.inclIn z.2) (he.symm.trans
    (congrArg g.collarIn (eq_halfLineMk_zero_prod hz))), fun q he => ?_⟩
  have hne : ∀ r, k₁ r ≠ k₂ p := fun r hr => by
    obtain ⟨y, -, hy⟩ := (hK.2.2.1.2 _ _).1 hr
    exact hp _ hy
  rcases h.incl_cases q with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact hne _ (he.trans (eI r)).symm
  · rcases hS.exists_eq r with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact hne _ (he.trans (eS₁ r)).symm
    · exact hp _ (hK.2.1.2 (he.trans (eS₂ r)))
  · exact hp _ (hK.2.1.2 (he.trans (eO r)))

namespace IsJoinedClosedUp

variable {x : TwoHom f f'} {y : TwoHom g g'} {Z : TwoBordism h.bordism h'.bordism}
  {V : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : h.bounding.carrier → V.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → V.carrier} {iX : Z.carrier → V.carrier}
  {iOut : (TwoBordism.cylinder C.bounding.reverse).carrier → V.carrier}
  {iT : h'.bounding.carrier → V.carrier}
  {j : x.bordism.carrier → Z.carrier} {j' : y.bordism.carrier → Z.carrier}
  {β : x.closed.carrier → V.carrier} {γ : y.closed.carrier → V.carrier}

/-- **The closed-up 3-manifold of the first factor sits smoothly in that of the composite** off
the middle cylinder. -/
theorem locally_left (hh : f.IsCollaredGluing g h a₁ a₂ k₁ k₂)
    (hh' : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂)
    (hZ : TwoBordism.IsHorizontalGluing x.bordism y.bordism Z a₁ a₂ b₁ b₂ j j')
    (hV : IsClosedUpBordism Z V iS iIn iX iOut iT)
    (hJ : IsJoinedClosedUp x y V iS iIn iX iOut iT k₁ k₂ l₁ l₂ j j' β γ) {d : x.closed.carrier}
    (hd : d ∉ range x.inclOut) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ β d ∧
        x.closed.orientation.PreservesAt V.orientation β d := by
  obtain ⟨-, -, eI, eS₁, -, -⟩ := hh.isGluing
  obtain ⟨-, -, eI', eS₁', -, -⟩ := hh'.isGluing
  obtain ⟨hA, hB, hZs, ⟨εi, hεi, hin⟩, ⟨εo, hεo, hout⟩, ⟨εs, hεs, hsrc⟩, ⟨εt, hεt, htgt⟩⟩ := hZ
  obtain ⟨⟨xSI, xSX, xSO⟩, ⟨xTI, xTX, xTO⟩, xIX, xXO⟩ := x.isClosedUp.faces
  let Good : x.closed.carrier → Prop := fun d =>
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ β d ∧
        x.closed.orientation.PreservesAt V.orientation β d
  -- the two bounding 3-manifolds off their boundaries
  have hS : ∀ p, (∀ q, p ≠ f.bounding.targetCollar (halfLineMk 0, q)) → Good (x.inclSource p) :=
    fun p hp => locally_of_comp (x.isClosedUp.locally_source hp) (locally_comp
      (hV.locally_source (hh.isGluing.locally_left hp).2) (hh.isGluing.locally_left hp).1)
      hJ.left_source
  have hT : ∀ p, (∀ q, p ≠ f'.bounding.targetCollar (halfLineMk 0, q)) → Good (x.inclTarget p) :=
    fun p hp =>
      have hk := hh'.isGluing.locally_left hp
      locally_of_comp (x.isClosedUp.locally_target hp)
        (locally_comp (hV.locally_target hk.2) ⟨hk.1.1, hk.1.2.neg_neg⟩) hJ.left_target
  -- their boundaries
  have hS₀ : ∀ z, z ∉ range f.inclOut → Good (x.inclSource (f.boundaryIncl z)) := by
    intro z hz
    obtain ⟨G, w₀, c, ψ, rfl, hc, hψ, hcases⟩ := exists_surface_map_left hA hz
    obtain ⟨χ, ε, hε, hχ, χ₁, χ₂⟩ := x.isClosedUp.exists_source_chart
    obtain ⟨χ', ε', hε', hχ', χ₁', χ₂'⟩ := hV.exists_source_chart
    have hgerm : ∀ᶠ q in 𝓝 ((0 : ℝ), w₀), ∀ r,
        h.boundaryIncl r = k₁ (f.boundaryIncl (c q.2)) →
          h.bounding.targetCollar (halfLineMk (-q.1), r) =
            k₁ (f.bounding.targetCollar (halfLineMk (-q.1), c q.2)) := by
      have hmap : ContinuousAt (fun q : ℝ × G.carrier => (halfLineMk (-q.1), c q.2)) (0, w₀) :=
        (continuous_halfLineMk.comp (continuous_neg.comp continuous_fst)).continuousAt.prodMk
          (hc.contMDiffAt.continuousAt.comp' continuous_snd.continuousAt)
      have hl := hh.eventually_left (c w₀) hz
      refine hmap.eventually (p := fun z => ∀ r, h.boundaryIncl r = k₁ (f.boundaryIncl z.2) →
        h.bounding.targetCollar (z.1, r) = k₁ (f.bounding.targetCollar z)) ?_
      simpa using hl
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), w₀), β (χ (q.1, c q.2)) = χ' (q.1, ψ q.2) := by
      filter_upwards [hgerm, eventually_halfLineMk_lt
        (lt_min (lt_min hε hε') hεs) w₀] with q hq hlt
      rcases le_or_gt q.1 0 with hs | hs
      · rw [χ₁ _ _ hs, χ₁' _ _ hs, hJ.left_source]
        refine congrArg iS (hq _ ?_).symm
        rcases hcases q.2 with ⟨p, e, e'⟩ | ⟨p, e, e'⟩ <;> rw [e, e']
        exacts [eI p, eS₁ p]
      · have hx := χ₂ q.1 hs (hlt.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hv := χ₂' q.1 hs (hlt.2.2.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        rcases hcases q.2 with ⟨p, e, e'⟩ | ⟨p, e, e'⟩ <;> rw [e, e']
        · exact (congrArg β (hx.1 p)).trans ((hJ.left_in _).trans (hv.1 p).symm)
        · refine (congrArg β (hx.2.1 p)).trans ((hJ.left_bordism _).trans ?_)
          exact (congrArg iX ((hsrc _ (hlt.1.trans_le (min_le_right _ _))).1 p)).trans
            (hv.2.1 _).symm
    have hoff : ∀ᶠ s in 𝓝[<] (0 : ℝ),
        x.closed.orientation.PreservesAt V.orientation β (χ (s, c w₀)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [χ₁ _ _ (le_of_lt hs)]
      exact (hS _ fun q he => halfLineMk_ne_zero (neg_pos.2 hs)
        (congrArg Prod.fst (f.bounding.injective_targetCollar he))).2
    have key := locally_of_seam hc hψ (hχ _) (hχ' _) hev nhdsWithin_le_nhds hoff
    rwa [χ₁ 0 _ le_rfl, neg_zero] at key
  have hT₀ : ∀ z, z ∉ range f'.inclOut → Good (x.inclTarget (f'.boundaryIncl z)) := by
    intro z hz
    obtain ⟨G, w₀, c, ψ, rfl, hc, hψ, hcases⟩ := exists_surface_map_left hB hz
    obtain ⟨χ, ε, hε, hχ, χ₁, χ₂⟩ := x.isClosedUp.exists_target_chart
    obtain ⟨χ', ε', hε', hχ', χ₁', χ₂'⟩ := hV.exists_target_chart
    have hgerm : ∀ᶠ q in 𝓝 ((0 : ℝ), w₀), ∀ r,
        h'.boundaryIncl r = l₁ (f'.boundaryIncl (c q.2)) →
          h'.bounding.targetCollar (halfLineMk q.1, r) =
            l₁ (f'.bounding.targetCollar (halfLineMk q.1, c q.2)) := by
      have hmap : ContinuousAt (fun q : ℝ × G.carrier => (halfLineMk q.1, c q.2)) (0, w₀) :=
        (continuous_halfLineMk.comp continuous_fst).continuousAt.prodMk
          (hc.contMDiffAt.continuousAt.comp' continuous_snd.continuousAt)
      exact hmap.eventually (hh'.eventually_left (c w₀) hz)
    have hval : ∀ w, h'.boundaryIncl (ψ w) = l₁ (f'.boundaryIncl (c w)) := fun w => by
      rcases hcases w with ⟨p, e, e'⟩ | ⟨p, e, e'⟩ <;> rw [e, e']
      exacts [eI' p, eS₁' p]
    have hzero : χ (0, c w₀) = x.inclTarget (f'.boundaryIncl (c w₀)) := by
      have h₀ := χ₂ 0 le_rfl (neg_neg_of_pos hε)
      rcases hcases w₀ with ⟨p, e, -⟩ | ⟨p, e, -⟩ <;> rw [e]
      · rw [h₀.1, neg_zero, cylinderOutCollar_zero]
        exact (xTI p).symm
      · rw [h₀.2.1, neg_zero]
        exact (xTX p).symm
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), w₀), β (χ (q.1, c q.2)) = χ' (q.1, ψ q.2) := by
      filter_upwards [hgerm, eventually_halfLineMk_lt
        (lt_min (lt_min hε hε') hεt) w₀] with q hq hlt
      rcases lt_or_ge 0 q.1 with hs | hs
      · rw [χ₁ _ _ hs, χ₁' _ _ hs, hJ.left_target]
        exact congrArg iT (hq _ (hval q.2)).symm
      · have hx := χ₂ q.1 hs (lt_of_le_of_lt
          (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hlt.2.2.2)
        have hv := χ₂' q.1 hs (lt_of_le_of_lt
          (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) hlt.2.2.2)
        rcases hcases q.2 with ⟨p, e, e'⟩ | ⟨p, e, e'⟩ <;> rw [e, e']
        · exact (congrArg β (hx.1 p)).trans ((hJ.left_in _).trans (hv.1 p).symm)
        · refine (congrArg β (hx.2.1 p)).trans ((hJ.left_bordism _).trans ?_)
          exact (congrArg iX ((htgt _ (hlt.2.1.trans_le (min_le_right _ _))).1 p)).trans
            (hv.2.1 _).symm
    have hoff : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        x.closed.orientation.PreservesAt V.orientation β (χ (s, c w₀)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [χ₁ _ _ hs]
      exact (hT _ fun q he => halfLineMk_ne_zero hs
        (congrArg Prod.fst (f'.bounding.injective_targetCollar he))).2
    exact hzero ▸ locally_of_seam hc hψ (hχ _) (hχ' _) hev nhdsWithin_le_nhds hoff
  have hS₁ : ∀ z, x.inclSource (f.boundaryIncl z) = d → Good d := by
    rintro z rfl
    exact hS₀ z fun ⟨o, ho⟩ => hd ⟨_, (xSO o).symm.trans (by rw [ho])⟩
  have hT₁ : ∀ z, x.inclTarget (f'.boundaryIncl z) = d → Good d := by
    rintro z rfl
    exact hT₀ z fun ⟨o, ho⟩ => hd ⟨_, (xTO o).symm.trans (by rw [ho])⟩
  -- the side over the first object
  have hside : ∀ z, (cylinderDiffeomorph A.manifold z).1 ≠ 0 →
      (cylinderDiffeomorph A.manifold z).1 ≠ 1 →
        Good (x.inclIn ((TwoBordism.cylinder A.bounding).outCollar (halfLineMk 0, z))) := by
    intro z h0 h1
    obtain ⟨χ, hχ, χ₁, χ₂⟩ := x.isClosedUp.exists_in_chart
    obtain ⟨χ', hχ', χ₁', χ₂'⟩ := hV.exists_in_chart
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), z), β (χ (q.1, id q.2)) = χ' (q.1, id q.2) := by
      filter_upwards [eventually_halfLineMk_lt hεi z] with q hlt
      rcases le_or_gt q.1 0 with hs | hs
      · rw [χ₁ _ _ hs, χ₁' _ _ hs, hJ.left_in]
      · rw [χ₂ _ _ hs, χ₂' _ _ hs, hJ.left_bordism]
        exact congrArg iX (hin (_, _) hlt.1)
    have hoff : ∀ᶠ s in 𝓝[<] (0 : ℝ),
        x.closed.orientation.PreservesAt V.orientation β (χ (s, id z)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [χ₁ _ _ (le_of_lt hs)]
      have h2 : (sideCollar A.bounding.outCollar
          (halfLineMk (-s), cylinderDiffeomorph A.manifold z)).2 ∉ range A.bounding.outEnd :=
        fun ⟨e, he⟩ => halfLineMk_ne_zero (neg_pos.2 hs)
          (congrArg Prod.fst (A.bounding.injective_outCollar he)).symm
      exact (locally_of_comp (x.isClosedUp.locally_in h0 h1 h2) (hV.locally_in h0 h1 h2)
        hJ.left_in).2
    have hid : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞
        (id : (BordismB.cylinder A.manifold).carrier → _) z :=
      (Diffeomorph.refl (𝓡∂ (1 + 1)) _ ∞).isLocalDiffeomorph z
    have key := locally_of_seam hid hid (hχ _ h0 h1) (hχ' _ h0 h1) hev nhdsWithin_le_nhds hoff
    rwa [χ₁ 0 _ le_rfl, neg_zero] at key
  -- the cylinder
  have hI : ∀ q, x.inclIn q = d → Good d := by
    rintro ⟨u, p⟩ rfl
    rcases eq_or_ne u 0 with rfl | h0
    · exact hS₁ _ (xSI p)
    rcases eq_or_ne u 1 with rfl | h1
    · exact hT₁ _ (xTI p)
    by_cases h2 : p ∈ range A.bounding.outEnd
    · obtain ⟨w, rfl⟩ := h2
      have hz := (cylinderDiffeomorph A.manifold).apply_symm_apply (u, w)
      have key := hside ((cylinderDiffeomorph A.manifold).symm (u, w)) (by rw [hz]; exact h0)
        (by rw [hz]; exact h1)
      have he : (TwoBordism.cylinder A.bounding).outCollar
          (halfLineMk 0, (cylinderDiffeomorph A.manifold).symm (u, w)) =
            (u, A.bounding.outEnd w) := congrArg
        (fun r => sideCollar A.bounding.outCollar (halfLineMk 0, r)) hz
      rwa [he] at key
    · exact locally_of_comp (M := (TwoBordism.cylinder A.bounding).carrier)
        (x.isClosedUp.locally_in (q := (u, p)) h0 h1 h2)
        (hV.locally_in (q := (u, p)) h0 h1 h2) hJ.left_in
  rcases x.isClosedUp.eq_cases d with ⟨p, rfl⟩ | ⟨q, hq⟩ | ⟨b, rfl⟩ | hm | ⟨p, rfl⟩
  · by_cases hp : ∃ q, p = f.bounding.targetCollar (halfLineMk 0, q)
    · obtain ⟨q, rfl⟩ := hp
      exact hS₁ q rfl
    · exact hS p (not_exists.1 hp)
  · exact hI q hq
  · by_cases hs : ∃ z, b = x.bordism.sourceCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := hs
      exact hS₁ _ (xSX z)
    by_cases ht : ∃ z, b = x.bordism.targetCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := ht
      exact hT₁ _ (xTX z)
    by_cases hi : ∃ z, b = x.bordism.inCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := hi
      obtain ⟨⟨u, w⟩, rfl⟩ := (cylinderDiffeomorph A.manifold).symm.surjective z
      exact hI _ (xIX u w)
    by_cases ho : ∃ z, b = x.bordism.outCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := ho
      obtain ⟨⟨u, w⟩, rfl⟩ := (cylinderDiffeomorph B.manifold).symm.surjective z
      exact absurd ⟨_, (xXO u w).symm⟩ hd
    have hb : b ∉ x.bordism.outCollar '' {p | p.1.1 0 = 0} := fun ⟨z, hz, he⟩ =>
      ho ⟨z.2, he.symm.trans (congrArg _ (eq_halfLineMk_zero_prod hz))⟩
    have hne : ∀ r, j b ≠ j' r := fun r hr => by
      obtain ⟨w, hw, -⟩ := (hZs.2.2.1.2 _ _).1 hr
      exact ho ⟨w, hw⟩
    refine locally_of_comp (x.isClosedUp.locally_bordism (not_exists.1 hs) (not_exists.1 ht)
      (not_exists.1 hi) (not_exists.1 ho)) (locally_comp (hV.locally_bordism (fun z he => ?_)
        (fun z he => ?_) (fun z he => ?_) fun z he => ?_) (hZs.2.2.2.1 b hb)) hJ.left_bordism
    · rcases hA.exists_eq z with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact hs ⟨r, hZs.2.1.1 (he.trans ((hsrc _ (halfLineMk_zero_lt hεs r)).1 r).symm)⟩
      · exact hne _ (he.trans ((hsrc _ (halfLineMk_zero_lt hεs r)).2 r).symm)
    · rcases hB.exists_eq z with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ht ⟨r, hZs.2.1.1 (he.trans ((htgt _ (halfLineMk_zero_lt hεt r)).1 r).symm)⟩
      · exact hne _ (he.trans ((htgt _ (halfLineMk_zero_lt hεt r)).2 r).symm)
    · exact hi ⟨z, hZs.2.1.1 (he.trans (hin (_, z) (halfLineMk_zero_lt hεi z)).symm)⟩
    · exact hne _ (he.trans (hout (_, z) (halfLineMk_zero_lt hεo z)).symm)
  · exact absurd hm hd
  · by_cases hp : ∃ q, p = f'.bounding.targetCollar (halfLineMk 0, q)
    · obtain ⟨q, rfl⟩ := hp
      exact hT₁ q rfl
    · exact hT p (not_exists.1 hp)

/-- **The closed-up 3-manifold of the second factor sits smoothly in that of the composite** off
the middle cylinder. -/
theorem locally_right (hh : f.IsCollaredGluing g h a₁ a₂ k₁ k₂)
    (hh' : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂)
    (hZ : TwoBordism.IsHorizontalGluing x.bordism y.bordism Z a₁ a₂ b₁ b₂ j j')
    (hV : IsClosedUpBordism Z V iS iIn iX iOut iT)
    (hJ : IsJoinedClosedUp x y V iS iIn iX iOut iT k₁ k₂ l₁ l₂ j j' β γ) {d : y.closed.carrier}
    (hd : d ∉ range y.inclIn) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ γ d ∧
        y.closed.orientation.PreservesAt V.orientation γ d := by
  obtain ⟨-, -, -, -, eS₂, eO⟩ := hh.isGluing
  obtain ⟨-, -, -, -, eS₂', eO'⟩ := hh'.isGluing
  obtain ⟨hA, hB, hZs, ⟨εi, hεi, hin⟩, ⟨εo, hεo, hout⟩, ⟨εs, hεs, hsrc⟩, ⟨εt, hεt, htgt⟩⟩ := hZ
  obtain ⟨⟨ySI, ySX, ySO⟩, ⟨yTI, yTX, yTO⟩, yIX, yXO⟩ := y.isClosedUp.faces
  let Good : y.closed.carrier → Prop := fun d =>
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ γ d ∧
        y.closed.orientation.PreservesAt V.orientation γ d
  -- the two bounding 3-manifolds off their boundaries
  have hS : ∀ p, (∀ q, p ≠ g.bounding.targetCollar (halfLineMk 0, q)) → Good (y.inclSource p) :=
    fun p hp => locally_of_comp (y.isClosedUp.locally_source hp) (locally_comp
      (hV.locally_source (hh.isGluing.locally_right hp).2) (hh.isGluing.locally_right hp).1)
      hJ.right_source
  have hT : ∀ p, (∀ q, p ≠ g'.bounding.targetCollar (halfLineMk 0, q)) → Good (y.inclTarget p) :=
    fun p hp =>
      have hk := hh'.isGluing.locally_right hp
      locally_of_comp (y.isClosedUp.locally_target hp)
        (locally_comp (hV.locally_target hk.2) ⟨hk.1.1, hk.1.2.neg_neg⟩) hJ.right_target
  -- their boundaries
  have hS₀ : ∀ z, z ∉ range g.inclIn → Good (y.inclSource (g.boundaryIncl z)) := by
    intro z hz
    obtain ⟨H, w₀, c, ψ, rfl, hc, hψ, hcases⟩ := exists_surface_map_right hA hz
    obtain ⟨χ, ε, hε, hχ, χ₁, χ₂⟩ := y.isClosedUp.exists_source_chart
    obtain ⟨χ', ε', hε', hχ', χ₁', χ₂'⟩ := hV.exists_source_chart
    have hgerm : ∀ᶠ q in 𝓝 ((0 : ℝ), w₀), ∀ r,
        h.boundaryIncl r = k₂ (g.boundaryIncl (c q.2)) →
          h.bounding.targetCollar (halfLineMk (-q.1), r) =
            k₂ (g.bounding.targetCollar (halfLineMk (-q.1), c q.2)) := by
      have hmap : ContinuousAt (fun q : ℝ × H.carrier => (halfLineMk (-q.1), c q.2)) (0, w₀) :=
        (continuous_halfLineMk.comp (continuous_neg.comp continuous_fst)).continuousAt.prodMk
          (hc.contMDiffAt.continuousAt.comp' continuous_snd.continuousAt)
      have hl := hh.eventually_right (c w₀) hz
      refine hmap.eventually (p := fun z => ∀ r, h.boundaryIncl r = k₂ (g.boundaryIncl z.2) →
        h.bounding.targetCollar (z.1, r) = k₂ (g.bounding.targetCollar z)) ?_
      simpa using hl
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), w₀), γ (χ (q.1, c q.2)) = χ' (q.1, ψ q.2) := by
      filter_upwards [hgerm, eventually_halfLineMk_lt
        (lt_min (lt_min hε hε') hεs) w₀] with q hq hlt
      rcases le_or_gt q.1 0 with hs | hs
      · rw [χ₁ _ _ hs, χ₁' _ _ hs, hJ.right_source]
        refine congrArg iS (hq _ ?_).symm
        rcases hcases q.2 with ⟨p, e, e'⟩ | ⟨p, e, e'⟩ <;> rw [e, e']
        exacts [eS₂ p, eO p]
      · have hx := χ₂ q.1 hs (hlt.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hv := χ₂' q.1 hs (hlt.2.2.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        rcases hcases q.2 with ⟨p, e, e'⟩ | ⟨p, e, e'⟩ <;> rw [e, e']
        · refine (congrArg γ (hx.2.1 p)).trans ((hJ.right_bordism _).trans ?_)
          exact (congrArg iX ((hsrc _ (hlt.1.trans_le (min_le_right _ _))).2 p)).trans
            (hv.2.1 _).symm
        · exact (congrArg γ (hx.2.2 p)).trans ((hJ.right_out _).trans (hv.2.2 p).symm)
    have hoff : ∀ᶠ s in 𝓝[<] (0 : ℝ),
        y.closed.orientation.PreservesAt V.orientation γ (χ (s, c w₀)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [χ₁ _ _ (le_of_lt hs)]
      exact (hS _ fun q he => halfLineMk_ne_zero (neg_pos.2 hs)
        (congrArg Prod.fst (g.bounding.injective_targetCollar he))).2
    have key := locally_of_seam hc hψ (hχ _) (hχ' _) hev nhdsWithin_le_nhds hoff
    rwa [χ₁ 0 _ le_rfl, neg_zero] at key
  have hT₀ : ∀ z, z ∉ range g'.inclIn → Good (y.inclTarget (g'.boundaryIncl z)) := by
    intro z hz
    obtain ⟨H, w₀, c, ψ, rfl, hc, hψ, hcases⟩ := exists_surface_map_right hB hz
    obtain ⟨χ, ε, hε, hχ, χ₁, χ₂⟩ := y.isClosedUp.exists_target_chart
    obtain ⟨χ', ε', hε', hχ', χ₁', χ₂'⟩ := hV.exists_target_chart
    have hgerm : ∀ᶠ q in 𝓝 ((0 : ℝ), w₀), ∀ r,
        h'.boundaryIncl r = l₂ (g'.boundaryIncl (c q.2)) →
          h'.bounding.targetCollar (halfLineMk q.1, r) =
            l₂ (g'.bounding.targetCollar (halfLineMk q.1, c q.2)) := by
      have hmap : ContinuousAt (fun q : ℝ × H.carrier => (halfLineMk q.1, c q.2)) (0, w₀) :=
        (continuous_halfLineMk.comp continuous_fst).continuousAt.prodMk
          (hc.contMDiffAt.continuousAt.comp' continuous_snd.continuousAt)
      exact hmap.eventually (hh'.eventually_right (c w₀) hz)
    have hval : ∀ w, h'.boundaryIncl (ψ w) = l₂ (g'.boundaryIncl (c w)) := fun w => by
      rcases hcases w with ⟨p, e, e'⟩ | ⟨p, e, e'⟩ <;> rw [e, e']
      exacts [eS₂' p, eO' p]
    have hzero : χ (0, c w₀) = y.inclTarget (g'.boundaryIncl (c w₀)) := by
      have h₀ := χ₂ 0 le_rfl (neg_neg_of_pos hε)
      rcases hcases w₀ with ⟨p, e, -⟩ | ⟨p, e, -⟩ <;> rw [e]
      · rw [h₀.2.1, neg_zero]
        exact (yTX p).symm
      · rw [h₀.2.2, neg_zero]
        exact (congrArg y.inclOut (cylinderOutCollar_zero p)).trans (yTO p).symm
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), w₀), γ (χ (q.1, c q.2)) = χ' (q.1, ψ q.2) := by
      filter_upwards [hgerm, eventually_halfLineMk_lt
        (lt_min (lt_min hε hε') hεt) w₀] with q hq hlt
      rcases lt_or_ge 0 q.1 with hs | hs
      · rw [χ₁ _ _ hs, χ₁' _ _ hs, hJ.right_target]
        exact congrArg iT (hq _ (hval q.2)).symm
      · have hx := χ₂ q.1 hs (lt_of_le_of_lt
          (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hlt.2.2.2)
        have hv := χ₂' q.1 hs (lt_of_le_of_lt
          (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) hlt.2.2.2)
        rcases hcases q.2 with ⟨p, e, e'⟩ | ⟨p, e, e'⟩ <;> rw [e, e']
        · refine (congrArg γ (hx.2.1 p)).trans ((hJ.right_bordism _).trans ?_)
          exact (congrArg iX ((htgt _ (hlt.2.1.trans_le (min_le_right _ _))).2 p)).trans
            (hv.2.1 _).symm
        · exact (congrArg γ (hx.2.2 p)).trans ((hJ.right_out _).trans (hv.2.2 p).symm)
    have hoff : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        y.closed.orientation.PreservesAt V.orientation γ (χ (s, c w₀)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [χ₁ _ _ hs]
      exact (hT _ fun q he => halfLineMk_ne_zero hs
        (congrArg Prod.fst (g'.bounding.injective_targetCollar he))).2
    exact hzero ▸ locally_of_seam hc hψ (hχ _) (hχ' _) hev nhdsWithin_le_nhds hoff
  have hS₁ : ∀ z, y.inclSource (g.boundaryIncl z) = d → Good d := by
    rintro z rfl
    exact hS₀ z fun ⟨o, ho⟩ => hd ⟨_, (ySI o).symm.trans (by rw [ho])⟩
  have hT₁ : ∀ z, y.inclTarget (g'.boundaryIncl z) = d → Good d := by
    rintro z rfl
    exact hT₀ z fun ⟨o, ho⟩ => hd ⟨_, (yTI o).symm.trans (by rw [ho])⟩
  -- the side over the last object
  have hside : ∀ z, (cylinderDiffeomorph C.manifold z).1 ≠ 0 →
      (cylinderDiffeomorph C.manifold z).1 ≠ 1 →
        Good (y.inclBordism (y.bordism.outCollar (halfLineMk 0, z))) := by
    intro z h0 h1
    obtain ⟨χ, ε, hε, hχ, χ₁, χ₂⟩ := y.isClosedUp.exists_out_chart
    obtain ⟨χ', ε', hε', hχ', χ₁', χ₂'⟩ := hV.exists_out_chart
    have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), z), γ (χ (q.1, id q.2)) = χ' (q.1, id q.2) := by
      filter_upwards [eventually_halfLineMk_lt (lt_min (lt_min hε hε') hεo) z] with q hlt
      rcases le_or_gt q.1 0 with hs | hs
      · rw [χ₁ _ _ hs (lt_of_le_of_lt
            (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))) hlt.2.2.2),
          χ₁' _ _ hs (lt_of_le_of_lt
            (neg_le_neg ((min_le_left _ _).trans (min_le_right _ _))) hlt.2.2.2),
          hJ.right_bordism]
        exact congrArg iX (hout (_, _) (hlt.2.1.trans_le (min_le_right _ _)))
      · rw [χ₂ _ _ hs, χ₂' _ _ hs, hJ.right_out]
    have hoff : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        y.closed.orientation.PreservesAt V.orientation γ (χ (s, id z)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [χ₂ _ _ hs]
      have h2 : (sideCollar C.bounding.reverse.inCollar
          (halfLineMk s, cylinderDiffeomorph C.manifold z)).2 ∉ range C.bounding.outEnd :=
        fun ⟨e, he⟩ => halfLineMk_ne_zero hs
          (congrArg Prod.fst (C.bounding.injective_outCollar he)).symm
      exact (locally_of_comp (y.isClosedUp.locally_out h0 h1 h2) (hV.locally_out h0 h1 h2)
        hJ.right_out).2
    have hid : IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞
        (id : (BordismB.cylinder C.manifold).carrier → _) z :=
      (Diffeomorph.refl (𝓡∂ (1 + 1)) _ ∞).isLocalDiffeomorph z
    have key := locally_of_seam hid hid (hχ _ h0 h1) (hχ' _ h0 h1) hev nhdsWithin_le_nhds hoff
    rwa [χ₁ 0 _ le_rfl (neg_neg_of_pos hε), neg_zero] at key
  -- the cylinder
  have hO : ∀ q, y.inclOut q = d → Good d := by
    rintro ⟨u, p⟩ rfl
    rcases eq_or_ne u 0 with rfl | h0
    · exact hS₁ _ (ySO p)
    rcases eq_or_ne u 1 with rfl | h1
    · exact hT₁ _ (yTO p)
    by_cases h2 : p ∈ range C.bounding.outEnd
    · obtain ⟨w, rfl⟩ := h2
      have hz := (cylinderDiffeomorph C.manifold).apply_symm_apply (u, w)
      exact yXO u w ▸ hside ((cylinderDiffeomorph C.manifold).symm (u, w))
        (by rw [hz]; exact h0) (by rw [hz]; exact h1)
    · exact locally_of_comp (M := (TwoBordism.cylinder C.bounding.reverse).carrier)
        (y.isClosedUp.locally_out (q := (u, p)) h0 h1 h2)
        (hV.locally_out (q := (u, p)) h0 h1 h2) hJ.right_out
  rcases y.isClosedUp.eq_cases d with ⟨p, rfl⟩ | hm | ⟨b, rfl⟩ | ⟨q, hq⟩ | ⟨p, rfl⟩
  · by_cases hp : ∃ q, p = g.bounding.targetCollar (halfLineMk 0, q)
    · obtain ⟨q, rfl⟩ := hp
      exact hS₁ q rfl
    · exact hS p (not_exists.1 hp)
  · exact absurd hm hd
  · by_cases hs : ∃ z, b = y.bordism.sourceCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := hs
      exact hS₁ _ (ySX z)
    by_cases ht : ∃ z, b = y.bordism.targetCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := ht
      exact hT₁ _ (yTX z)
    by_cases ho : ∃ z, b = y.bordism.outCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := ho
      obtain ⟨⟨u, w⟩, rfl⟩ := (cylinderDiffeomorph C.manifold).symm.surjective z
      exact hO _ (yXO u w).symm
    by_cases hi : ∃ z, b = y.bordism.inCollar (halfLineMk 0, z)
    · obtain ⟨z, rfl⟩ := hi
      obtain ⟨⟨u, w⟩, rfl⟩ := (cylinderDiffeomorph B.manifold).symm.surjective z
      exact absurd ⟨_, yIX u w⟩ hd
    have hb : b ∉ y.bordism.inCollar '' {p | p.1.1 0 = 0} := fun ⟨z, hz, he⟩ =>
      hi ⟨z.2, he.symm.trans (congrArg _ (eq_halfLineMk_zero_prod hz))⟩
    have hne : ∀ r, j r ≠ j' b := fun r hr => by
      obtain ⟨w, -, hw⟩ := (hZs.2.2.1.2 _ _).1 hr
      exact hi ⟨w, hw⟩
    refine locally_of_comp (y.isClosedUp.locally_bordism (not_exists.1 hs) (not_exists.1 ht)
      (not_exists.1 hi) (not_exists.1 ho)) (locally_comp (hV.locally_bordism (fun z he => ?_)
        (fun z he => ?_) (fun z he => ?_) fun z he => ?_) (hZs.2.2.2.2.1 b hb)) hJ.right_bordism
    · rcases hA.exists_eq z with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact hne _ (((hsrc _ (halfLineMk_zero_lt hεs r)).1 r).trans he.symm)
      · exact hs ⟨r, hZs.2.1.2 (he.trans ((hsrc _ (halfLineMk_zero_lt hεs r)).2 r).symm)⟩
    · rcases hB.exists_eq z with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact hne _ (((htgt _ (halfLineMk_zero_lt hεt r)).1 r).trans he.symm)
      · exact ht ⟨r, hZs.2.1.2 (he.trans ((htgt _ (halfLineMk_zero_lt hεt r)).2 r).symm)⟩
    · exact hne _ ((hin (_, z) (halfLineMk_zero_lt hεi z)).trans he.symm)
    · exact ho ⟨z, hZs.2.1.2 (he.trans (hout (_, z) (halfLineMk_zero_lt hεo z)).symm)⟩
  · exact hO q hq
  · by_cases hp : ∃ q, p = g'.bounding.targetCollar (halfLineMk 0, q)
    · obtain ⟨q, rfl⟩ := hp
      exact hT₁ q rfl
    · exact hT p (not_exists.1 hp)

end IsJoinedClosedUp

end BordismB.CSig

end
