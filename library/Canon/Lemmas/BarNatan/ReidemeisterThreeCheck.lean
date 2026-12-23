import Canon.Lemmas.BarNatan.CircleCube
import Canon.Lemmas.BarNatan.ReidemeisterThreeTable

/-!
# The identities of the third Reidemeister move

The cubes of models of the two triangles of the third Reidemeister move have one circle each
(`BarNatan.IsTriModel.hasCircle`), so that the identities `BarNatan.TriCheck` between cobordisms
follow from the signs of the two cubes, which the kernel compares (`BarNatan.triCheck`).
-/

namespace BarNatan

/-- Changing the smoothings of some crossings takes the ends of an edge of the cube to states that
differ in one crossing. -/
theorem exists_beq_eq_update (o : Fin 3 → Bool) {s s' : Fin 3 → Bool} (h : IsCubeEdge s s') :
    ∃ c, s c = false ∧ s' c = true ∧
      (fun i => s i == o i) = Function.update (fun i => s' i == o i) c (!(s' c == o c)) ∧
      (fun i => s' i == o i) = Function.update (fun i => s i == o i) c (!(s c == o c)) := by
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  refine ⟨c, hc, Function.update_self .., funext fun i => ?_, funext fun i => ?_⟩ <;>
    rcases eq_or_ne i c with rfl | hi <;> simp [*]

/-- Changing the smoothings of some crossings takes an edge of the cube to an edge, in one
direction or the other. -/
theorem isCubeEdge_beq (o s s' : Fin 3 → Bool) (h : IsCubeEdge s s') :
    IsCubeEdge (fun c => s c == o c) (fun c => s' c == o c) ∨
      IsCubeEdge (fun c => s' c == o c) fun c => s c == o c := by
  obtain ⟨c, hc, hc', h1, h2⟩ := exists_beq_eq_update o h
  rcases ho : o c
  · refine Or.inr ?_
    rw [h1, hc', ho]
    exact isCubeEdge_update (by rw [hc', ho]; rfl)
  · refine Or.inl ?_
    rw [h2, hc, ho]
    exact isCubeEdge_update (by rw [hc, ho]; rfl)

/-- **The cube of models of a triangle has one circle** as soon as the model `u₀` has one loop and
the others have none, the neighbours of `u₀` have its arcs, and the edges join the loop to a
different arc at each of the three crossings. -/
theorem IsTriModel.hasCircle {A : ArcDiagram (Fin 3) (fun _ => 4) 6}
    {V : (Fin 3 → Bool) → Smoothing 6} (hV : IsTriModel A V) (hA : A.IsDrawable) (o : Fin 3 → Bool)
    (cob : ∀ s s' : Fin 3 → Bool, Cobordism (V fun c => s c == o c) (V fun c => s' c == o c))
    (hcob : ∀ s s', IsCubeEdge s s' → hV.cob _ _ = cob s s') (e : Fin 3 → Fin 6)
    {u₀ : Fin 3 → Bool}
    (hbot : ∀ {u u'}, u = u₀ → ∀ {c}, u c ≠ u' c → ∀ m,
      (hV.cob u u').rel.r (Sum.inr (Sum.inl m)) (Sum.inl (e c)))
    (htop : ∀ {u u'}, u' = u₀ → ∀ {c}, u c ≠ u' c → ∀ m,
      (hV.cob u u').rel.r (Sum.inr (Sum.inr m)) (Sum.inl (e c)))
    (h₀ : Fintype.card (V u₀).Loop = 1) (h₁ : ∀ u, u ≠ u₀ → Fintype.card (V u).Loop = 0)
    (h₂ : ∀ c q, (V (Function.update u₀ c (!u₀ c))).pair q = (V u₀).pair q)
    (h₃ : ∀ c c', c ≠ c' → ¬ (e c = e c' ∨ e c = (V u₀).pair (e c')))
    {bot circ top : Fin 3 → Bool} (hcirc : (fun c => circ c == o c) = u₀)
    (hb : IsCubeEdge bot circ) (ht : IsCubeEdge circ top) :
    ∃ x y, (CobCube.mk (fun s => V fun c => s c == o c) cob).HasCircle bot circ top x y := by
  have hinj : ∀ s s' : Fin 3 → Bool, (fun c => s c == o c) = (fun c => s' c == o c) → s = s' := by
    intro s s' h
    funext c
    have := congrFun h c
    revert this
    cases s c <;> cases s' c <;> cases o c <;> simp
  have hne : ∀ {s s' : Fin 3 → Bool} {c}, s c = false → s' c = true →
      (s c == o c) ≠ (s' c == o c) := by
    intro s s' c h h'
    rw [h, h']
    cases o c <;> decide
  have hr : ∀ {s s' : Fin 3 → Bool} (_ : IsCubeEdge s s') {x y}, (hV.cob (fun c => s c == o c)
      fun c => s' c == o c).rel.r x y → (cob s s').rel.r x y := fun h _ _ h' => hcob _ _ h ▸ h'
  obtain ⟨c, hc, hc', hbc, -⟩ := exists_beq_eq_update o hb
  obtain ⟨d, hd, hd', -, htd⟩ := exists_beq_eq_update o ht
  subst hcirc
  refine ⟨e d, e c, ⟨⟨fun s s' h => ?_, fun s s' h => ?_⟩, hb, ht, fun s hs =>
    Fintype.card_eq_zero_iff.1 (h₁ _ fun h => hs (hinj _ _ h)), h₀, fun q => ?_, fun q => ?_,
    fun l => ?_, fun l => ?_, h₃ c d fun h => ?_, fun s hs l => ?_, fun s hs l => ?_⟩⟩
  · exact (congrArg Cobordism.closed (hcob s s' h)).symm.trans (hV.closed_cob _ _)
  · refine (congrArg Cobordism.degree (hcob s s' h)).symm.trans ((hV.degree_cob hA _ _).trans
      ((Finset.sum_congr rfl fun i _ => ?_).trans (sum_ite_eq_neg_one_of_isCubeEdge h)))
    cases s i <;> cases s' i <;> cases o i <;> rfl
  · change (V fun c => bot c == o c).pair q = _
    rw [hbc]
    exact h₂ c q
  · change (V fun c => top c == o c).pair q = _
    rw [htd]
    exact h₂ d q
  · exact hr hb (htop rfl (hne hc hc') l)
  · exact hr ht (hbot rfl (hne hd hd') l)
  · rw [h, hd] at hc'
    exact Bool.false_ne_true hc'
  · obtain ⟨i, hi, hi', -⟩ := exists_beq_eq_update o hs
    exact ⟨e i, hr hs (htop rfl (hne hi hi') l)⟩
  · obtain ⟨i, hi, hi', -⟩ := exists_beq_eq_update o hs
    exact ⟨e i, hr hs (hbot rfl (hne hi hi') l)⟩

/-- The edges of the circle of a triangle of three strands at three heights. -/
theorem isCubeEdge_triangleEdge (o : Fin 3 → Bool) (ho : o 0 = o 1 ∨ o 1 = o 2) :
    IsCubeEdge (triangleEdge o false) (triangleCircle o) ∧
      IsCubeEdge (triangleCircle o) (triangleEdge o true) := by
  revert o
  decide +kernel

/-- The state with the circle, its even strands being over, is `010`. -/
theorem triangleCircle_beq (o : Fin 3 → Bool) :
    (fun c => triangleCircle o c == o c) = ![false, true, false] := by
  funext c
  fin_cases c
  · exact Bool.not_beq_self (o 0)
  · exact beq_self_eq_true (o 1)
  · exact Bool.not_beq_self (o 2)

/-- The cube of models of the triangle before the move has one circle. -/
theorem triCubeL_hasCircle (o : Fin 3 → Bool) {bot top : Fin 3 → Bool}
    (hb : IsCubeEdge bot (triangleCircle o)) (ht : IsCubeEdge (triangleCircle o) top) :
    ∃ x y, (triCubeL o).HasCircle bot (triangleCircle o) top x y :=
  triModelL_isTriModel.hasCircle triArcs_isDrawable o (triCubeL o).cob
    (fun s s' h => triModelL_cob_eq _ _ (isCubeEdge_beq o s s' h)) ![3, 0, 1]
    triCobL_rel_bot triCobL_rel_top rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (triangleCircle_beq o) hb ht

/-- The cube of models of the triangle after the move has one circle. -/
theorem triCubeR_hasCircle (o : Fin 3 → Bool) {bot top : Fin 3 → Bool}
    (hb : IsCubeEdge bot (triangleCircle o)) (ht : IsCubeEdge (triangleCircle o) top) :
    ∃ x y, (triCubeR o).HasCircle bot (triangleCircle o) top x y :=
  triModelR_isTriModel.hasCircle triArcs'_isDrawable o (triCubeR o).cob
    (fun s s' h => triModelR_cob_eq _ _ (isCubeEdge_beq o s s' h)) ![0, 2, 4]
    triCobR_rel_bot triCobR_rel_top rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (triangleCircle_beq o) hb ht

/-- The correspondence between the states of the two triangles that are not contracted is an
involution that keeps their heights and their arcs. -/
theorem triangleIdent_spec (o : Fin 3 → Bool) (ho : o 0 = o 1 ∨ o 1 = o 2) (a : Fin 3 → Bool)
    (ha : ¬ CobCube.Contracted
      (some (triangleEdge o false, triangleCircle o, triangleEdge o true)) a) :
    ¬ CobCube.Contracted (some (triangleEdge o false, triangleCircle o, triangleEdge o true))
        (triangleIdent o a) ∧ triangleIdent o (triangleIdent o a) = a ∧
      cubeHeight (triangleIdent o a) = cubeHeight a ∧
      (triangleSign o a = 1 ∨ triangleSign o a = -1) ∧
      ∀ q, ((triCubeL o).X a).pair q = ((triCubeR o).X (triangleIdent o a)).pair q := by
  revert o a
  decide +kernel

/-- The signs of the reduced differentials of the two triangles agree. -/
theorem signCheck_triangle (o : Fin 3 → Bool) (ho : o 0 = o 1 ∨ o 1 = o 2) :
    CobCube.SignCheck (triangleEdge o false) (triangleCircle o) (triangleEdge o true)
      (some (triangleEdge o false, triangleCircle o, triangleEdge o true)) (triangleIdent o)
      (triangleSign o) := by
  revert o
  decide +kernel

/-- **The identities of the third Reidemeister move** hold for every three strands at three
heights. -/
theorem triCheck (o : Fin 3 → Bool) (ho : o 0 = o 1 ∨ o 1 = o 2) : TriCheck o := by
  obtain ⟨hb, ht⟩ := isCubeEdge_triangleEdge o ho
  obtain ⟨x, y, hL⟩ := triCubeL_hasCircle o hb ht
  obtain ⟨x', y', hR⟩ := triCubeR_hasCircle o hb ht
  obtain ⟨h1, h2⟩ := hL.checks_of_involution hR (triangleIdent_spec o ho) (signCheck_triangle o ho)
  exact ⟨x, y, x', y', hL.sideCheck, hR.sideCheck, h1, h2, hL.degree, hR.degree⟩

end BarNatan
