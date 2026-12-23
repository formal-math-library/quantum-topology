/-
The framed link of a surgery presentation without arcs and the diagram that presents it.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.BoxLinking
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedLinking
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ToLink
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Tangle.ClosedLinkIsotopy

/-!
# Closed surgery presentations as framed links

The circles of a framed tangle, in the coordinates of its box, form a framed link of `ℝ³` with
the framings on the diagonal of their linking matrix; that matrix is its linking matrix, and a
q-tangle diagram presenting the framed tangle, read as a diagram of a link, presents it.

## Main results

* `FiniteTypeFoundations.circleFramedLink3`.
* `FiniteTypeFoundations.IsCircleLinkingMatrix.linkingMatrix_eq`.
* `FiniteTypeFoundations.QTangleDecomposition.exists_parenthesizedDiagram_presents`.
-/

open Set Filter Topology Kontsevich
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {a k : ℕ}

/-- The circles of a framed tangle as a link of `ℝ³`, framed by the diagonal of a matrix. -/
def circleFramedLink3 (S : FramedTangleB a k) (Lk : Matrix (Fin k) (Fin k) ℤ) :
    Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k :=
  ⟨circleLink3 S.toTangleB, fun i => Lk i i⟩

/-- The linking number of two different circles is unchanged by small pushes. -/
theorem eventually_gaussLinking_push_eq (S : FramedTangleB a k) {i j : Fin k}
    (hij : i ≠ j) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), GaussLinking.gaussLinking 1 (S.circle i)
      (fun t => S.circle j t + ε • S.circleFrame j t) =
        GaussLinking.gaussLinking 1 (S.circle i) (S.circle j) := by
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s t, S.circle i s ≠ S.circle j t + ε • S.circleFrame j t := by
    filter_upwards [eventually_forall_push_ne
      (γ := fun _ t => S.circle i t) (γ' := fun _ t => S.circle j t)
      (ν := fun _ t => S.circleFrame j t)
      ((S.circle_contDiff i).continuous.comp continuous_snd)
      ((S.circle_contDiff j).continuous.comp continuous_snd)
      ((S.circleFrame_contDiff j).continuous.comp continuous_snd)
      (fun _ => S.circle_periodic i) (fun _ => S.circle_periodic j)
      (fun _ => S.circleFrame_periodic j)
      (fun _ _ s t e => hij (S.circle_eq_imp e).1)] with ε hε s t
    exact hε 0 (left_mem_Icc.2 zero_le_one) s t
  obtain ⟨ε₀, hε₀, hne'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hne
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have key := GaussLinking.gaussLinking_eq_of_disjoint_on_uIcc (T := 1)
    (c₁ := fun _ => S.circle i) (c₂ := fun e t => S.circle j t + e • S.circleFrame j t)
    (((contDiff_infty.1 (S.circle_contDiff i) 2)).comp contDiff_snd)
    ((((contDiff_infty.1 (S.circle_contDiff j) 2)).comp contDiff_snd).add
      (contDiff_fst.smul (((contDiff_infty.1 (S.circleFrame_contDiff j) 2)).comp contDiff_snd)))
    (fun _ => S.circle_periodic i)
    (fun e t => by rw [S.circle_periodic j, S.circleFrame_periodic j]) (u := ε) (u' := 0)
    (fun e he s t h => by
      rw [uIcc_of_ge hε.1.le] at he
      rcases he.1.eq_or_lt with rfl | hpos
      · rw [zero_smul, add_zero] at h
        exact hij (S.circle_eq_imp h).1
      · exact hne' ⟨hpos, he.2.trans hε.2⟩ s t h)
  simpa using key

/-- The diagonal of the linking matrix of the circles holds their self-linking numbers. -/
theorem IsCircleLinkingMatrix.diag_eq_round {S : FramedTangleB a k}
    {Lk : Matrix (Fin k) (Fin k) ℤ} (h : IsCircleLinkingMatrix S Lk) (j : Fin k) :
    Lk j j = round (S.selfLinking j) := by
  obtain ⟨ε₀, hε₀, h⟩ := h
  obtain ⟨ε, h1, h2⟩ :=
    ((Ioo_mem_nhdsGT hε₀ : Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ)) |>
      fun hm => (S.eventually_pushOffLinking_eq j).and (Filter.eventually_iff.2 hm)).exists
  rw [h ε h2 j j, curveLinkingNumber_eq, ← h1]
  rfl

/-- **The linking matrix of the circles is that of their framed link.** -/
theorem IsCircleLinkingMatrix.linkingMatrix_eq {S : FramedTangleB a k}
    {Lk : Matrix (Fin k) (Fin k) ℤ} (h : IsCircleLinkingMatrix S Lk) :
    (circleFramedLink3 S Lk).toSphere.toLink.linkingMatrix (circleFramedLink3 S Lk).framing =
      Lk := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Knot.Link.linkingMatrix_apply_self]
    rfl
  rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij]
  show Knot.Link.sphereLinkingNumber (circleLink3 S.toTangleB).toSphere i j = _
  rw [Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber, if_neg hij]
  obtain ⟨ε₀, hε₀, h⟩ := h
  obtain ⟨ε, h1, h2⟩ := ((eventually_gaussLinking_push_eq S hij).and
    (Filter.eventually_iff.2 (Ioo_mem_nhdsGT hε₀ : Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ)))).exists
  rw [h ε h2 i j, curveLinkingNumber_eq, h1, ← curveLinkingNumber_toSpace]
  congr 1 <;> exact funext fun t => (ofBoxSpace_apply _).trans rfl

/-- The links of the circles of two framed tangles which differ by the parametrisation are
isotopic component by component. -/
private theorem isotopicB_of_isNumberedReparam {T T' : FramedTangleB a k}
    (h : IsNumberedReparam T T') :
    T.toTangleB.circleLink.IsotopicB T'.toTangleB.circleLink := by
  obtain ⟨φ, ψ, hV, -, -⟩ := h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine Knot.Link.isotopic_of_reparam
    (fun j t => 2 * Real.pi * ψ j (t / (2 * Real.pi))) (fun j => ?_) (fun j t => ?_)
    (fun j t => ?_) (fun j t => ?_)
  · exact contDiff_const.mul ((hV.circle_diffeo j).contDiff.comp (contDiff_id.div_const _))
  · have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
    have hψ : HasDerivAt (ψ j) (deriv (ψ j) (t / (2 * Real.pi))) (t / (2 * Real.pi)) :=
      ((hV.circle_diffeo j).contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    have hall : HasDerivAt (fun t : ℝ => 2 * Real.pi * ψ j (t / (2 * Real.pi)))
        (2 * Real.pi * (deriv (ψ j) (t / (2 * Real.pi)) * (1 / (2 * Real.pi)))) t :=
      (hψ.comp t hd).const_mul _
    rw [hall.deriv]
    have := (hV.circle_diffeo j).deriv_pos (t / (2 * Real.pi))
    positivity
  · have h1 : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
      field_simp
    show 2 * Real.pi * ψ j ((t + 2 * Real.pi) / (2 * Real.pi)) = _
    rw [h1, hV.circle_add_one j]
    ring
  · show T'.circle j (t / (2 * Real.pi)) =
      T.circle j (2 * Real.pi * ψ j (t / (2 * Real.pi)) / (2 * Real.pi))
    have h1 := hV.circle_eq j (t / (2 * Real.pi))
    rw [show (1 : Equiv.Perm (Fin k)) j = j from rfl] at h1
    rw [h1]
    congr 1
    field_simp

/-- Reparametrising keeps the self-linking numbers. -/
theorem selfLinking_of_isNumberedReparam {T T' : FramedTangleB a k}
    (h : IsNumberedReparam T T') (j : Fin k) : T'.selfLinking j = T.selfLinking j := by
  obtain ⟨φ, ψ, hV, -, hc⟩ := h
  exact FramedTangleB.selfLinking_eq_of_isReparamVia hV (fun i t => hc i t) j

namespace QTangleDecomposition

variable {X : Type} {D : QTangleDecomposition X}

/-- The points of a tangle which a diagram draws lie strictly between its outer cuts. -/
private theorem mem_Ioo_of_windows {T : TangleB 0 k} {z₀ zₙ : ℝ}
    (htop : T.IsWordIn 0 T.width z₀ T.height [] [])
    (hbot : T.IsWordIn 0 T.width 0 zₙ [] []) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    zₙ < p.2.2 ∧ p.2.2 < z₀ := by
  rw [TangleB.carrier_eq_image_jets] at hp
  obtain ⟨J, hJ, rfl⟩ := hp
  obtain ⟨c, s, rfl⟩ := CutWalk.exists_circle_of_mem_jets hJ
  set h : ℝ → ℝ := T.circleHeight c with hdef
  have hcont : Continuous h :=
    continuous_iff_continuousAt.2 fun t => (CutWalk.hasDerivAt_circleHeight T c t).continuousAt
  have hper : Function.Periodic h 1 := fun t => by
    show (T.circle c (t + 1)).2.2 = (T.circle c t).2.2
    rw [T.circle_periodic c t]
  have hrange := hper.compact_of_continuous one_ne_zero hcont
  have hne : (range h).Nonempty := range_nonempty h
  obtain ⟨tM, htM⟩ := hrange.sSup_mem hne
  obtain ⟨tm, htm⟩ := hrange.sInf_mem hne
  have hmax : ∀ t, h t ≤ h tM := fun t =>
    htM ▸ le_csSup hrange.bddAbove (mem_range_self t)
  have hmin : ∀ t, h tm ≤ h t := fun t =>
    htm ▸ csInf_le hrange.bddBelow (mem_range_self t)
  constructor
  · refine lt_of_lt_of_le ?_ (hmin s)
    by_contra hle
    obtain ⟨l, hl⟩ := hbot.forall_isLevelWord_of_nil (h tm)
      ⟨(T.height_circle_mem_Ioo c tm).1.le, not_lt.1 hle⟩
    exact CutWalk.vert_ne_zero_of_isLevelWord hl (IsLocalMin.hasDerivAt_eq_zero
      (Filter.Eventually.of_forall hmin) (CutWalk.hasDerivAt_circleHeight T c tm))
  · refine lt_of_le_of_lt (hmax s) ?_
    by_contra hle
    obtain ⟨l, hl⟩ := htop.forall_isLevelWord_of_nil (h tM)
      ⟨not_lt.1 hle, (T.height_circle_mem_Ioo c tM).2.le⟩
    exact CutWalk.vert_ne_zero_of_isLevelWord hl (IsLocalMax.hasDerivAt_eq_zero
      (Filter.Eventually.of_forall hmax) (CutWalk.hasDerivAt_circleHeight T c tM))

/-- A drawn tangle reads as a word. -/
private theorem exists_isWordIn {T : TangleB 0 k} {n : ℕ} {z : ℕ → ℝ}
    (hz : ∀ j < n, z (j + 1) < z j) (h0 : 0 < z n) (hH : z 0 < T.height)
    (htop : T.IsWordIn 0 T.width (z 0) T.height [] [])
    (hbot : T.IsWordIn 0 T.width 0 (z n) [] [])
    (hlev : ∀ j < n, ∃ w, T.IsWordIn 0 T.width (z (j + 1)) (z j) [] w) :
    ∃ w, T.IsMorseWord w := by
  have key : ∀ d, ∀ j, n = j + d → 0 < z j ∧ ∃ w, T.IsWordIn 0 T.width 0 (z j) [] w := by
    intro d
    induction d with
    | zero => rintro j rfl; exact ⟨h0, _, hbot⟩
    | succ d ih =>
      intro j hj
      obtain ⟨hp, w, hw⟩ := ih (j + 1) (by omega)
      obtain ⟨w', hw'⟩ := hlev j (by omega)
      have hlt := hz j (by omega)
      exact ⟨hp.trans hlt, _, hw.append hp.le hlt.le hw'⟩
  obtain ⟨hp, w, hw⟩ := key n 0 (by omega)
  exact ⟨_, hw.append hp.le hH.le htop⟩

/-- **The diagram of a closed presentation presents its link.** A q-tangle diagram between empty
words presenting a framed tangle without arcs is, as a diagram of a link, one of the framed link
of the circles. -/
theorem exists_parenthesizedDiagram_presents {e : X ≃ Fin 0 ⊕ Fin k} {S : FramedTangleB 0 k}
    {Lk : Matrix (Fin k) (Fin k) ℤ} (hD : D.Presents e S) (ht : D.top = 1) (hb : D.bottom = 1)
    (hLk : IsCircleLinkingMatrix S Lk) :
    ∃ P : ParenthesizedDiagram k, P.slices = D.levels ∧
      (∀ i, P.walk i = D.walk (e.symm (Sum.inr i))) ∧ P.Presents (circleFramedLink3 S Lk) := by
  obtain ⟨T, T₁, hTb, ⟨hcl, z, hz, hz0, hzH, htop, hbot, hwin, hlev⟩, hT₁, F, hF, hF0, hF1⟩ := hD
  have hc : ∀ x, D.closed x = true := fun x => by
    rw [hcl]
    rcases he : e x with i | i
    · exact i.elim0
    · rfl
  obtain ⟨P, hPs, hPw⟩ :=
    D.exists_parenthesizedDiagram ((Equiv.emptySum (Fin 0) (Fin k)).symm.trans e.symm) ht hb hc
  have hPw' : ∀ i, P.walk i = D.walk (e.symm (Sum.inr i)) := hPw
  have hlen : P.levels.length = D.levels.length := by
    simp [ParenthesizedDiagram.levels, Level.shapes, hPs]
  have hj : D.levels.map Level.top ++ [1] = 1 :: D.levels.map Level.bottom := by
    have := D.joins
    rwa [ht, hb] at this
  have hsigns : ∀ j, P.signs j = ((QTangle.dirs D.top D.levels).getD j []).map not := fun j => by
    rw [ht, QTangle.dirs_one hj, ← hPs]
    rfl
  have hslab : ∀ j (hj' : j < D.levels.length),
      P.slab j (P.levels[j]'(hlen.symm ▸ hj')) = levelSlab D.levels[j] := by
    intro j hj'
    have hl : P.levels[j]'(hlen.symm ▸ hj') = D.levels[j].shape := by
      simp [ParenthesizedDiagram.levels, Level.shapes, hPs]
    have habove : P.signs j = (Level.signList D.levels[j].top).map not := by
      rw [hsigns, ht, QTangle.getD_dirs_top hj hj']
    have hbelow : P.signs (j + 1) = (Level.signList D.levels[j].bottom).map not := by
      rw [hsigns, ht, QTangle.getD_dirs_bottom hj']
    have hup : ∀ m i, (!P.isUp (m, i)) = (P.signs m).getD i true := fun m i => by
      simp only [ParenthesizedDiagram.isUp, ParenthesizedDiagram.signs,
        List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (P.dirs[m]?.getD [])[i]? <;> simp
    have hup' : ∀ m i, P.isUp (m, i) = !(P.signs m).getD i true := fun m i => by
      rw [← hup, Bool.not_not]
    rw [hl]
    unfold levelSlab
    cases D.levels[j].shape <;>
      simp only [ParenthesizedDiagram.slab, hup] <;>
      simp only [hup', habove, hbelow]
  have hdraws : P.Draws T.toTangleB := by
    refine ⟨z, ?_, fun p hp => ?_, fun j => ?_⟩
    · rwa [hlen]
    · rw [hlen]
      exact mem_Ioo_of_windows htop hbot hp
    · have hj' : (j : ℕ) < D.levels.length := hlen ▸ j.2
      obtain ⟨h1, h2⟩ := hlev ⟨j, hj'.trans (Nat.lt_succ_self _)⟩
      refine ⟨by rw [hsigns]; exact h1, ?_, fun c i hi => ?_⟩
      · have h3 := hwin ⟨j, hj'⟩
        rw [Fin.getElem_fin, hslab j hj']
        exact h3
      · rw [hPw'] at hi
        obtain ⟨t, -, h3, h4⟩ := h2 (e.symm (Sum.inr c)) i hi
        rw [e.apply_symm_apply] at h3 h4
        exact ⟨_, mem_range_self t, h3, h4⟩
  obtain ⟨w, hw⟩ := exists_isWordIn hz hz0 hzH htop hbot fun j hj' => ⟨_, hwin ⟨j, hj'⟩⟩
  have hself : ∀ j, S.selfLinking j = (P.selfWrithe j : ℝ) := fun j => by
    rw [hdraws.selfWrithe_eq_boardNumber hw j, (TangleB.boardNumber_of_isBlackboard hTb).2 j,
      selfLinking_of_isNumberedReparam hF1, hF.selfLinking_eq j 1 0,
      selfLinking_of_isNumberedReparam hF0, hT₁.selfLinking_eq]
  refine ⟨P, hPs, hPw', fun j => ?_, T.toTangleB, circleLink3 T.toTangleB, hdraws,
    fun j t => ofBoxSpace_apply _, ?_⟩
  · show Lk j j = _
    rw [hLk.diag_eq_round, hself, round_intCast]
  · obtain ⟨G, hG, -, hG0, hG1⟩ := hT₁.isotopic_circleFramedLink
    have hrescale : T.toTangleB.circleLink.IsotopicB T₁.toTangleB.circleLink := by
      refine ⟨fun u => (G u).toLink, fun i => ?_, ?_, ?_⟩
      · exact (hG i).contMDiff.comp
          (contMDiff_fst.prodMk_space contMDiff_snd)
      · show (G 0).toLink = _
        rw [hG0]
        exact Knot.Link.ext fun _ _ => rfl
      · show (G 1).toLink = _
        rw [hG1]
        exact Knot.Link.ext fun _ _ => rfl
    exact ((hrescale.trans ((isotopicB_of_isNumberedReparam hF0).trans
      (hF.1.isotopic_circleLink.trans (isotopicB_of_isNumberedReparam hF1)))).map ofBoxSpace
        ofBoxSpace.contDiff.contMDiff ofBoxSpace_injective fun x => by
          rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]
          exact ofBoxSpace_injective).symm

end QTangleDecomposition

end FiniteTypeFoundations
