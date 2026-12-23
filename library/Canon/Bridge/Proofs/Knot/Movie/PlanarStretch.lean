import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RelabelledEnds

/-!
# Isotopies of the plane over long stretches

Two isotopies of the plane one after the other are one: the curves of the second are run through
at the pace with which those of the first end. So over any stretch of times of general position
any two drawings of the end slices differ by one isotopy of the plane and one relabelling.

## Main definitions

* `Canon.Link.repace`, `Canon.LinkDiagram.Drawing.repace`: the same link and the same drawing
  with the components run through at other paces.

## Main results

* `Canon.LinkCobordism.IsPlanarIsotopyPiece.trans`;
* `Canon.LinkCobordism.exists_isPlanarIsotopyPiece_of_isGenericOver`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- A link with each component run through at another pace. -/
def Link.repace (L : Link) (φ : Fin L.numComponents → CircleReparam) : Link where
  numComponents := L.numComponents
  curve i := L.curve i ∘ (φ i).toFun
  smooth i := (L.smooth i).comp (φ i).smooth
  periodic i t := by
    show L.curve i ((φ i).toFun (t + 1)) = L.curve i ((φ i).toFun t)
    rw [(φ i).map_add_one, L.periodic i]
  deriv_ne_zero i t := by
    rw [((((L.smooth i).differentiable (by simp) _).hasDerivAt).scomp t
      ((φ i).differentiable t).hasDerivAt).deriv]
    exact smul_ne_zero ((φ i).deriv_pos t).ne' (L.deriv_ne_zero i _)
  eq_imp i j s t h := by
    obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ h
    exact ⟨rfl, k, (φ i).strictMono.injective (hk.trans ((φ i).map_add_int s k).symm)⟩

theorem Link.curve_repace_symm (L : Link) (φ : Fin L.numComponents → CircleReparam)
    (i : Fin L.numComponents) (t : ℝ) :
    (L.repace φ).curve i ((φ i).symm.toFun t) = L.curve i t :=
  congrArg (L.curve i) ((φ i).toFun_symm t)

/-- The same drawing on the link run through at other paces. -/
def LinkDiagram.Drawing.repace {D : LinkDiagram} {K : Link} (V : D.Drawing K)
    (φ : Fin K.numComponents → CircleReparam) : D.Drawing (K.repace φ) :=
  V.reparam (M := K.repace φ) (e := Equiv.refl (Fin K.numComponents))
    (h := fun i => (φ i).symm) (K.curve_repace_symm φ)

namespace LinkCobordism

open LinkHomology

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {a b m : ℝ} {D D' D'' : LinkDiagram}
  {L L' L'' : Link}

/-- A slice is one also at other paces. -/
theorem IsSliceAt.repace {t : ℝ} {K : Link} (h : T.IsSliceAt t K)
    (φ : Fin K.numComponents → CircleReparam) : T.IsSliceAt t (K.repace φ) :=
  h.of_reparam (L := K.repace φ) (Equiv.refl _) φ fun _ _ => rfl

/-- Two isotopies of the plane one after the other are one, with the composite relabelling. -/
theorem IsPlanarIsotopyPiece.trans {V : D.Drawing L} {V' : D'.Drawing L'} {V'' : D''.Drawing L''}
    {M : D.Relabelling D'} {N : D'.Relabelling D''} (h : T.IsPlanarIsotopyPiece a m V V' M)
    (h' : T.IsPlanarIsotopyPiece m b V' V'' N) :
    ∃ P : D.Relabelling D'', T.IsPlanarIsotopyPiece a b V V'' P := by
  obtain ⟨γ, U, hU, hUf⟩ := h
  obtain ⟨γ', U', hU', hUf'⟩ := h'
  let P : D.Relabelling D'' :=
    { crossing := M.crossing.trans N.crossing
      circle := M.circle.trans N.circle
      isPositive_eq := fun c => (N.isPositive_eq (M.crossing c)).trans (M.isPositive_eq c)
      edge_eq := fun x => by
        have h1 := N.edge_eq (Prod.map M.crossing id x)
        rw [← M.edge_eq x] at h1
        exact h1 }
  refine ⟨P, ?_⟩
  choose φ hφ using fun i => γ.final_eq i
  -- the slices and drawings of both stretches
  let pace : ∀ τ, Fin (γ'.link τ).numComponents → CircleReparam := fun τ j =>
    φ (γ.final.symm ((γ'.component τ).symm j))
  let X : ℝ → Σ' K : Link, (Fin L.numComponents ≃ Fin K.numComponents) ×' D.Drawing K := fun τ =>
    if τ ≤ m then ⟨γ.link τ, γ.component τ, U τ⟩
    else ⟨(γ'.link τ).repace (pace τ), γ.final.trans (γ'.component τ),
      ((U' τ).pullback M).repace (pace τ)⟩
  have hX₁ : ∀ τ ≤ m, X τ = ⟨γ.link τ, γ.component τ, U τ⟩ := fun τ hτ => if_pos hτ
  have hX₂ : ∀ τ, m < τ → X τ = ⟨(γ'.link τ).repace (pace τ), γ.final.trans (γ'.component τ),
      ((U' τ).pullback M).repace (pace τ)⟩ := fun τ hτ => if_neg hτ.not_ge
  let C : Fin L.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i q =>
    (γ'.link q.1).curve (γ'.component q.1 (γ.final i)) ((φ i).toFun q.2)
  -- the curves on the second stretch
  have hsecond : ∀ i, ∀ τ ∈ Icc m b, ∀ s, (X τ).1.curve ((X τ).2.1 i) s = C i (τ, s) := by
    intro i τ hτ s
    rcases hτ.1.eq_or_lt with e | hlt
    · subst e
      rw [hX₁ m le_rfl, show C i (m, s) = L'.curve (γ.final i) ((φ i).toFun s) from
        γ'.start_eq _ _]
      exact (hφ i s).symm
    · rw [hX₂ τ hlt]
      show (γ'.link τ).curve (γ'.component τ (γ.final i))
        ((φ (γ.final.symm ((γ'.component τ).symm (γ'.component τ (γ.final i))))).toFun s) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hfirst : ∀ i, ∀ τ ∈ Icc a m, ∀ s,
      (X τ).1.curve ((X τ).2.1 i) s = (γ.link τ).curve (γ.component τ i) s :=
    fun i τ hτ s => by rw [hX₁ τ hτ.2]
  have hIcc : Icc a b ×ˢ (univ : Set ℝ) = Icc a m ×ˢ univ ∪ Icc m b ×ˢ univ := by
    rw [← union_prod, Icc_union_Icc_eq_Icc γ.le γ'.le]
  let δ : T.Sweep a b L L'' :=
    { le := γ.le.trans γ'.le
      link := fun τ => (X τ).1
      component := fun τ => (X τ).2.1
      final := γ.final.trans γ'.final
      start_eq := fun i s => by rw [hX₁ a γ.le]; exact γ.start_eq i s
      final_eq := fun i => by
        obtain ⟨ψ, hψ⟩ := γ'.final_eq (γ.final i)
        refine ⟨(φ i).trans ψ, fun s => ?_⟩
        rw [hsecond i b (right_mem_Icc.2 γ'.le) s]
        exact hψ _
      continuousOn := fun i => by
        rw [hIcc]
        refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
          (isClosed_Icc.prod isClosed_univ)
        · exact (γ.continuousOn i).congr fun q hq => hfirst i q.1 hq.1 q.2
        · refine ContinuousOn.congr ?_ fun q hq => hsecond i q.1 hq.1 q.2
          exact (γ'.continuousOn (γ.final i)).comp
            (continuousOn_fst.prodMk ((φ i).smooth.continuous.comp continuous_snd).continuousOn)
            fun q hq => ⟨hq.1, mem_univ _⟩
      continuousOn_deriv := fun i => by
        rw [hIcc]
        refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_univ)
          (isClosed_Icc.prod isClosed_univ)
        · exact (γ.continuousOn_deriv i).congr fun q hq =>
            congrArg (fun F => deriv F q.2) (funext (hfirst i q.1 hq.1))
        · have hc : ContinuousOn (fun q : ℝ × ℝ => deriv (φ i).toFun q.2 •
              deriv ((γ'.link q.1).curve (γ'.component q.1 (γ.final i))) ((φ i).toFun q.2))
              (Icc m b ×ˢ univ) :=
            (((φ i).smooth.continuous_deriv (by simp)).comp continuous_snd).continuousOn.smul
              ((γ'.continuousOn_deriv (γ.final i)).comp
                (continuousOn_fst.prodMk ((φ i).smooth.continuous.comp continuous_snd).continuousOn)
                fun q hq => ⟨hq.1, mem_univ _⟩)
          refine hc.congr fun q hq => ?_
          refine Eq.trans (congrArg (fun F => deriv F q.2) (funext (hsecond i q.1 hq.1))) ?_
          refine HasDerivAt.deriv ?_
          exact ((((γ'.link q.1).smooth (γ'.component q.1 (γ.final i))).differentiable (by simp)
            ((φ i).toFun q.2)).hasDerivAt).scomp q.2
            ((φ i).differentiable q.2).hasDerivAt
      isSliceAt := fun τ hτ => by
        rcases le_or_gt τ m with hle | hlt
        · rw [hX₁ τ hle]
          exact γ.isSliceAt τ ⟨hτ.1, hle⟩
        · rw [hX₂ τ hlt]
          exact (γ'.isSliceAt τ ⟨hlt.le, hτ.2⟩).repace _ }
  have hpt : ∀ c, ∀ τ ∈ Icc m b, (X τ).2.2.crossingPoint c =
      (U' τ).crossingPoint (M.crossing c) := fun c τ hτ => by
    rcases hτ.1.eq_or_lt with e | hlt
    · subst e
      rw [hX₁ m le_rfl]
      exact (hU c).2.2.trans (hU' (M.crossing c)).2.1.symm
    · rw [hX₂ τ hlt]
      exact LinkDiagram.Drawing.crossingPoint_reparam _ _ c
  refine ⟨δ, fun τ => (X τ).2.2, fun c => ⟨?_, ?_, ?_⟩, fun k => ⟨fun τ hτ => ?_, ?_⟩⟩
  · rw [← Icc_union_Icc_eq_Icc γ.le γ'.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (hU c).1.congr fun τ hτ => ?_
      show (X τ).2.2.crossingPoint c = _
      rw [hX₁ τ hτ.2]
    · exact (hU' (M.crossing c)).1.congr fun τ hτ => hpt c τ hτ
  · show (X a).2.2.crossingPoint c = _
    rw [hX₁ a γ.le]
    exact (hU c).2.1
  · exact (hpt c b (right_mem_Icc.2 γ'.le)).trans (hU' (M.crossing c)).2.2
  · show ((X τ).2.2.freeCircle k).1 = (X τ).2.1 _
    rcases le_or_gt τ m with hle | hlt
    · rw [hX₁ τ hle]
      exact (hUf k).1 τ ⟨hτ.1, hle⟩
    · rw [hX₂ τ hlt]
      show ((U' τ).freeCircle (M.circle k)).1 = γ'.component τ (γ.final _)
      rw [(hUf' (M.circle k)).1 τ ⟨hlt.le, hτ.2⟩, (hUf k).2]
  · show ((V''.freeCircle (N.circle (M.circle k))).1 : Fin L''.numComponents) =
      γ'.final (γ.final _)
    rw [(hUf' (M.circle k)).2, (hUf k).2]

/-- Over a stretch of times of general position any two drawings of the end slices differ by one
isotopy of the plane. -/
theorem exists_isPlanarIsotopyPiece_of_isGenericOver (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1)
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) (V : D.Drawing L) (V' : D'.Drawing L')
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') :
    ∃ M, T.IsPlanarIsotopyPiece a b V V' M := by
  choose δ hδ hpiece using fun τ : Icc a b =>
    T.exists_planarIsotopyPiece_near (hsub τ.2) (hgen τ τ.2)
  obtain ⟨u, hu₀, hum, ⟨n₀, hn₀⟩, huc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab.le
    (c := fun τ : Icc a b => Subtype.val ⁻¹' Metric.ball (τ : ℝ) (δ τ))
    (fun τ => Metric.isOpen_ball.preimage continuous_subtype_val)
    fun τ _ => mem_iUnion.2 ⟨τ, Metric.mem_ball_self (hδ τ)⟩
  suffices key : ∀ n, (u n : ℝ) = a ∨ ∀ {E : LinkDiagram} {K : Link} (W : E.Drawing K),
      T.IsSliceAt (u n) K → ∃ M, T.IsPlanarIsotopyPiece a (u n) V W M by
    rcases key n₀ with he | he
    · exact absurd ((hn₀ n₀ le_rfl).symm.trans he) hab.ne'
    · have hb : (u n₀ : ℝ) = b := hn₀ n₀ le_rfl
      rw [hb] at he
      exact he V' hL'
  intro n
  induction n with
  | zero => exact .inl hu₀
  | succ n ih =>
    rcases eq_or_lt_of_le (Subtype.coe_le_coe.2 (hum n.le_succ)) with he | hlt
    · rwa [← he]
    obtain ⟨τ, hτ⟩ := huc n
    have hin : ∀ v ∈ Icc (u n : ℝ) (u (n + 1)), v ∈ Icc a b := fun v hv =>
      ⟨(u n).2.1.trans hv.1, hv.2.trans (u (n + 1)).2.2⟩
    have hnear : Icc (u n : ℝ) (u (n + 1)) ⊆ Icc (τ - δ τ : ℝ) (τ + δ τ) ∩ Icc 0 1 := fun v hv => by
      have hb : v ∈ Metric.ball (τ : ℝ) (δ τ) :=
        hτ (show (⟨v, hin v hv⟩ : Icc a b) ∈ Icc (u n) (u (n + 1)) from hv)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      exact ⟨⟨by linarith, by linarith⟩, hsub (hin v hv)⟩
    refine .inr fun {E K} W hK => ?_
    rcases ih with he | ih
    · obtain ⟨M₀, hM₀⟩ := hpiece τ (u n) (u (n + 1)) hlt hnear (fun v hv => hgen v (hin v hv)) V W
        (by rw [he]; exact hL) hK
      rw [he] at hM₀
      exact ⟨M₀, hM₀⟩
    obtain ⟨D₁, K₁, hK₁, ⟨W₁⟩⟩ := T.exists_drawing_of_isGenericOver (hsub (u n).2) (hgen _ (u n).2)
    obtain ⟨M₁, hM₁⟩ := ih W₁ hK₁
    obtain ⟨M₂, hM₂⟩ := hpiece τ (u n) (u (n + 1)) hlt hnear (fun v hv => hgen v (hin v hv)) W₁ W
      hK₁ hK
    exact hM₁.trans hM₂

end LinkCobordism

end Canon

end
