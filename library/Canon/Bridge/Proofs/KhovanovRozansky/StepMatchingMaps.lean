import Canon.Bridge.Proofs.KhovanovRozansky.DressedMorse
import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingTranslate
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseSaddle

/-!
# Maps of Morse moves on a matching that is seen through relabellings

If a matching of translated diagrams seen through relabellings is made by a birth, a death or a
saddle, it has a chain map that gives the unit, the trace or the saddle map of the codes and is
dressed to one of the birth, death or saddle.

## Main results

* `Canon.Bridge.KhovanovRozansky.exists_isUnitMap_undress`,
  `Canon.Bridge.KhovanovRozansky.exists_isTraceMap_undress`,
  `Canon.Bridge.KhovanovRozansky.exists_isSaddleMap_undress`.
-/

noncomputable section

open MvPolynomial

namespace Canon

open LinkHomology.KhovanovRozansky
open LinkHomology.KhovanovRozansky.LinkMarking (renameChains renameChains_baseChain
  renameChains_addArc renameChains_smul)

variable {D D' S T : LinkDiagram}

namespace LinkHomology.KhovanovRozansky.DiagramMatching

variable (pre : D.Relabelling S) (post : T.Relabelling D') (L : DiagramMatching S T) {n : ℕ}
  {p : ZMod 2} {q : ℤ}

/-- Every chain map of a dressed matching is a dressed chain map. -/
theorem exists_dressMap_eq_of_isChainMap
    {g : (dress pre post L).marking.Chain →ₗ[ℚ] (dress pre post L).marking'.Chain}
    (hg : (dress pre post L).IsChainMap n p q g) :
    ∃ f, L.IsChainMap n p q f ∧ dressMap pre post L f = g := by
  have h₀ := (LinkMarking.isHomotopyEquivalence_renameChains L.circleMarks_pos
    (LinkMarking.circleMarks_codeMatch_pos pre.inverse L.circleMarks_pos)
      (preRelabelling pre L) n).1
  have h₁ := (LinkMarking.isHomotopyEquivalence_renameChains_symm (postRelabelling post L)
    L.circleMarks_pos' (LinkMarking.circleMarks_codeMatch_pos post L.circleMarks_pos') n).1
  let R₀ := LinkMarking.replacementOf L.circleMarks_pos
    (LinkMarking.circleMarks_codeMatch_pos pre.inverse L.circleMarks_pos) (preRelabelling pre L)
  have c₁ := hg.comp (L := R₀) rfl h₀
  have c₂ := h₁.comp (L := R₀.trans (dress pre post L) rfl) rfl c₁
  simp only [zero_add, add_zero] at c₂
  have hf : L.IsChainMap n p q ((renameChains (postRelabelling post L)).symm.toLinearMap
      ∘ₗ g ∘ₗ (renameChains (preRelabelling pre L)).toLinearMap) :=
    IsChainMap.restrict
      (L := (R₀.trans (dress pre post L) rfl).trans (postReplacement post L).symm rfl)
      c₂ (σ := L.crossings) (hσ := fun c c' h => ?_) (hslot := L.slot_eq) (harc := L.arc_eq)
      (fun m m' h => ?_) (fun j j' h => ?_)
  · refine ⟨_, hf, LinearMap.ext fun v => ?_⟩
    obtain ⟨v, rfl⟩ := (renameChains (preRelabelling pre L)).surjective v
    rw [dressMap_apply]
    exact (renameChains (postRelabelling post L)).apply_symm_apply _
  · refine (PEquiv.mem_trans _ _ _ _).2 ⟨post.crossing c', (PEquiv.mem_trans _ _ _ _).2
      ⟨pre.crossing.symm c, rfl, (mem_crossings_dress pre post L _ _).2
        ⟨c', by rwa [Equiv.apply_symm_apply], rfl⟩⟩, (PEquiv.mem_iff_mem _).2 rfl⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨(postRelabelling post L).mark m',
      (PEquiv.mem_trans _ _ _ _).2 ⟨(preRelabelling pre L).mark m, rfl,
        (mem_marks_dress pre post L m m').2 h⟩, (PEquiv.mem_iff_mem _).2 rfl⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨(postRelabelling post L).arc j',
      (PEquiv.mem_trans _ _ _ _).2 ⟨(preRelabelling pre L).arc j, rfl,
        (mem_arcs_dress pre post L j j').2 h⟩, (PEquiv.mem_iff_mem _).2 rfl⟩

/-- The marks at the ends of an arc before a relabelling. -/
theorem get_eq_of_get_arc {E E' : LinkDiagram} {μ : LinkMarking E} {μ' : LinkMarking E'}
    (R : Marking.Relabelling μ μ') {j : Fin μ.arcs.length} {u u' : μ.InternalMark}
    (h : μ'.arcs.get (R.arc j) = (X (R.mark u), X (R.mark u'))) :
    μ.arcs.get j = (X u, X u') := by
  rw [R.get_arc, Prod.ext_iff] at h
  exact Prod.ext (rename_injective _ R.mark.injective (h.1.trans (rename_X _ _).symm))
    (rename_injective _ R.mark.injective (h.2.trans (rename_X _ _).symm))

end LinkHomology.KhovanovRozansky.DiagramMatching

namespace Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky.DiagramMatching (dress dressMap preRelabelling postRelabelling
  halfTripleSum)

variable {A B : Σ P : Diagram.PD, P.Orientation} {n : ℕ}
  {m : _root_.KhovanovRozansky.LinkMarking A} {m' : _root_.KhovanovRozansky.LinkMarking B}
  {h₁ : ∀ k, 0 < (toLinkMarking A.2 m).circleMarks k}
  {h₂ : ∀ k, 0 < (toLinkMarking B.2 m').circleMarks k}
  {σ : Fin A.1.numCrossings ≃. Fin B.1.numCrossings}
  {τ : (toLinkMarking A.2 m).InternalMark ≃. (toLinkMarking B.2 m').InternalMark}
  {α : Fin (toLinkMarking A.2 m).arcs.length ≃. Fin (toLinkMarking B.2 m').arcs.length}
  {h₃ h₄ h₅}

/-- A matching dressed to one of a birth has a unit map dressed to its unit. -/
theorem exists_isUnitMap_undress {E : LinkDiagram}
    {pre : E.Relabelling (A.1.toLinkDiagram A.2)}
    {post : (B.1.toLinkDiagram B.2).Relabelling E.addCircle}
    (hL : (dress pre post
      ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).IsMadeBy
        (.birth E)) :
    ∃ f, DiagramMatching.IsChainMap (D := A.1.toLinkDiagram A.2) (D' := B.1.toLinkDiagram B.2)
        ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
        n 1 ((1 - (n : ℤ)) * (LinkHomology.MovieStep.birth E).degree) f ∧
      (discMatching m m' σ τ α).IsUnitMap n (transferMap n h₁ h₂ f) ∧
      (dress pre post
        ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).IsUnitMap
          (dressMap pre post
            ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ f) := by
  obtain ⟨g, hg⟩ := DiagramMatching.exists_isUnitMap hL
  obtain ⟨f, hf, rfl⟩ :=
    DiagramMatching.exists_dressMap_eq_of_isChainMap pre post _ (hg.isChainMap (n := n))
  refine ⟨f, hf, ?_, hg⟩
  obtain ⟨-, -, j, hj, hbase⟩ := hg
  obtain ⟨u, j₀, hu, -, hget, huniq, -⟩ := DiagramMatching.IsBirth.exists_loop hL
  obtain rfl := huniq j hj
  obtain ⟨j, rfl⟩ := (postRelabelling post _).arc.surjective j
  obtain ⟨u, rfl⟩ := (postRelabelling post _).mark.surjective u
  refine one_smul ℚ (transferMap n h₁ h₂ f) ▸ isUnitMap_transferMap n hf.1
    ((DiagramMatching.dress_arcs_symm_eq_none pre post _ j).1 hj)
    ((DiagramMatching.dress_marks_symm_eq_none pre post _ u).1 hu)
    (DiagramMatching.get_eq_of_get_arc _ hget) (r := 1) (a := 1) (.inl (one_mul 1)) ?_
  refine (renameChains (postRelabelling post _)).injective
    (((DiagramMatching.dressMap_baseChain pre post _).symm.trans hbase).trans ?_)
  rw [one_smul, renameChains_addArc, renameChains_baseChain]
  rfl

/-- A matching dressed to one of a death has a trace map dressed to its trace. -/
theorem exists_isTraceMap_undress {E : LinkDiagram}
    {pre : E.addCircle.Relabelling (A.1.toLinkDiagram A.2)}
    {post : (B.1.toLinkDiagram B.2).Relabelling E}
    (hL : (dress pre post
      ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).IsMadeBy
        (.death E)) :
    ∃ f, DiagramMatching.IsChainMap (D := A.1.toLinkDiagram A.2) (D' := B.1.toLinkDiagram B.2)
        ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
        n 1 ((1 - (n : ℤ)) * (LinkHomology.MovieStep.death E).degree) f ∧
      (discMatching m m' σ τ α).IsTraceMap n (transferMap n h₁ h₂ f) ∧
      (dress pre post
        ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).IsCounitMap n
          ((n : ℚ) + 1)⁻¹ (dressMap pre post
            ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ f) := by
  obtain ⟨g, hg⟩ := DiagramMatching.exists_isCounitMap hL n (ζ := ((n : ℚ) + 1)⁻¹)
    (inv_ne_zero (by positivity))
  obtain ⟨f, hf, rfl⟩ :=
    DiagramMatching.exists_dressMap_eq_of_isChainMap pre post _ hg.isChainMap
  let L : DiagramMatching (A.1.toLinkDiagram A.2) (B.1.toLinkDiagram B.2) :=
    ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  refine ⟨f, hf, ?_, hg⟩
  obtain ⟨-, -, -, j, u, hj, hu, hval⟩ := hg
  obtain ⟨u₀, j₀, -, -, hget, hjuniq, huuniq⟩ := DiagramMatching.exists_loop_of_death hL
  obtain rfl := hjuniq j hj
  obtain rfl := huuniq u hu
  obtain ⟨j, rfl⟩ := (preRelabelling pre _).arc.surjective j
  obtain ⟨u, rfl⟩ := (preRelabelling pre _).mark.surjective u
  refine one_smul ℚ (transferMap n h₁ h₂ f) ▸ isTraceMap_transferMap n hf.1
    ((DiagramMatching.dress_arcs_eq_none pre post _ j).1 hj)
    ((DiagramMatching.dress_marks_eq_none pre post _ u).1 hu)
    (DiagramMatching.get_eq_of_get_arc _ hget) (r := 1) (ζ := ((n : ℚ) + 1)⁻¹)
    (.inl (by rw [one_mul, inv_mul_cancel₀ (by positivity)])) fun k => ⟨?_, ?_⟩
  · refine (renameChains (postRelabelling post L)).injective
      ((DiagramMatching.dressMap_apply pre post L f _).symm.trans ?_)
    rw [map_zero]
    refine Eq.trans (congrArg _ ?_) (hval k).1
    rw [renameChains_smul, map_pow, rename_X, renameChains_baseChain]
    rfl
  · refine (renameChains (postRelabelling post L)).injective
      ((DiagramMatching.dressMap_apply pre post L f _).symm.trans ?_)
    refine Eq.trans (Eq.trans (congrArg _ ?_) (hval k).2) ?_
    · rw [renameChains_smul, map_pow, rename_X, renameChains_addArc, renameChains_baseChain]
      rfl
    · split
      · rw [map_smul, renameChains_baseChain]
        rfl
      · exact (map_zero _).symm

/-- The four ends of two different arcs are different. -/
theorem injective_arcEnds {J : Type*} {a b : J} (h : a ≠ b) :
    Function.Injective (![(a, true), (b, false), (b, true), (a, false)] : Fin 4 → J × Bool) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [h, h.symm]

/-- Exchanged arcs of a matching of codes, seen through relabellings. -/
theorem hasExchangedArcs_dress {S T : LinkDiagram}
    {pre : S.Relabelling (A.1.toLinkDiagram A.2)} {post : (B.1.toLinkDiagram B.2).Relabelling T}
    (hd : (dress pre post
      ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).HasDistinctBoundary)
    {j₁ j₂ : Fin m.linkArcs.length} {j₁' j₂' : Fin m'.linkArcs.length} {x : Fin 4 → m.MarkVar}
    {x' : Fin 4 → m'.MarkVar} (hne : j₁ ≠ j₂)
    (hj₁ : (discMatching m m' σ τ α).positions (.inr (.inl j₁)) = none)
    (hj₂ : (discMatching m m' σ τ α).positions (.inr (.inl j₂)) = none)
    (hj₁' : (discMatching m m' σ τ α).positions.symm (.inr (.inl j₁')) = none)
    (hj₂' : (discMatching m m' σ τ α).positions.symm (.inr (.inl j₂')) = none)
    (hxx : ∀ i, x' i ∈ (discMatching m m' σ τ α).marks (x i))
    (e₁ : m.linkArcs.get j₁ = (x 3, x 0)) (e₂ : m.linkArcs.get j₂ = (x 1, x 2))
    (e₁' : m'.linkArcs.get j₁' = (x' 1, x' 0)) (e₂' : m'.linkArcs.get j₂' = (x' 3, x' 2)) :
    (dress pre post
      ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄,
        h₅⟩).HasExchangedArcs := by
  let L : DiagramMatching (A.1.toLinkDiagram A.2) (B.1.toLinkDiagram B.2) :=
    ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  let R := preRelabelling pre L
  let R' := postRelabelling post L
  let u : Fin 4 → (dress pre post L).marking.InternalMark :=
    fun i => R.mark ((internalMarkEquiv A.2 m).symm (x i))
  let u' : Fin 4 → (dress pre post L).marking'.InternalMark :=
    fun i => R'.mark ((internalMarkEquiv B.2 m').symm (x' i))
  have get : ∀ (a : Fin m.linkArcs.length) (i k : Fin 4), m.linkArcs.get a = (x i, x k) →
      (dress pre post L).marking.arcs.get (R.arc (arcEquiv m a)) = (X (u k), X (u i)) := by
    intro a i k e
    refine (R.get_arc _).trans ((congrArg (Prod.map (rename R.mark) (rename R.mark))
      ((get_arcEquiv m a).trans (congrArg (arcVariables A.2 m) e))).trans ?_)
    exact Prod.ext (rename_X _ _) (rename_X _ _)
  have get' : ∀ (a : Fin m'.linkArcs.length) (i k : Fin 4), m'.linkArcs.get a = (x' i, x' k) →
      (dress pre post L).marking'.arcs.get (R'.arc (arcEquiv m' a)) = (X (u' k), X (u' i)) := by
    intro a i k e
    refine (R'.get_arc _).trans ((congrArg (Prod.map (rename R'.mark) (rename R'.mark))
      ((get_arcEquiv m' a).trans (congrArg (arcVariables B.2 m') e))).trans ?_)
    exact Prod.ext (rename_X _ _) (rename_X _ _)
  have hu : ∀ i, u' i ∈ (dress pre post L).marks (u i) := fun i =>
    (DiagramMatching.mem_marks_dress pre post L _ _).2 (mem_markMatching.1 (hxx i))
  have n₁ := (DiagramMatching.dress_arcs_eq_none pre post L _).2
    (positionMatching_arc_eq_none.1 hj₁)
  have n₂ := (DiagramMatching.dress_arcs_eq_none pre post L _).2
    (positionMatching_arc_eq_none.1 hj₂)
  refine ⟨_, _, _, _, u, u', ?_, n₁, n₂,
    (DiagramMatching.dress_arcs_symm_eq_none pre post L _).2
      (symm_positionMatching_arc_eq_none.1 hj₁'),
    (DiagramMatching.dress_arcs_symm_eq_none pre post L _).2
      (symm_positionMatching_arc_eq_none.1 hj₂'),
    hu, get _ _ _ e₁, get _ _ _ e₂, get' _ _ _ e₁', get' _ _ _ e₂'⟩
  let e : Fin 4 → {j : Fin (dress pre post L).marking.arcs.length //
      (dress pre post L).arcs j = none} × Bool :=
    ![(⟨_, n₁⟩, true), (⟨_, n₂⟩, false), (⟨_, n₂⟩, true), (⟨_, n₁⟩, false)]
  have hend : ∀ i, (dress pre post L).innerEnd (.inr (e i)) = X (u i) := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst (get _ _ _ e₁)
    · exact congrArg Prod.snd (get _ _ _ e₂)
    · exact congrArg Prod.fst (get _ _ _ e₂)
    · exact congrArg Prod.snd (get _ _ _ e₁)
  have he : Function.Injective e := injective_arcEnds fun h =>
    hne ((arcEquiv m).injective (R.arc.injective (congrArg Subtype.val h)))
  exact fun i k h => he (Sum.inr_injective
    (hd (.inr (e i)) (.inr (e k)) _ _ (hu i) (hend i) ((hend k).trans (h ▸ rfl))))

/-- A matching dressed to one of a saddle that exchanges arcs has a saddle map dressed to the
saddle's. -/
theorem exists_isSaddleMap_undress_of_hasExchangedArcs {S : LinkDiagram} {b : S.SaddleBand}
    {pre : S.Relabelling (A.1.toLinkDiagram A.2)}
    {post : (B.1.toLinkDiagram B.2).Relabelling (S.saddle b)}
    (hL : (dress pre post
      ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).IsMadeBy
        (.saddle S b))
    (hx : (dress pre post ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄,
      h₅⟩).HasExchangedArcs) :
    ∃ f, DiagramMatching.IsChainMap (D := A.1.toLinkDiagram A.2) (D' := B.1.toLinkDiagram B.2)
        ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
        n 1 ((1 - (n : ℤ)) * (LinkHomology.MovieStep.saddle S b).degree) f ∧
      (discMatching m m' σ τ α).IsSaddleMap n 0 (transferMap n h₁ h₂ f) ∧
      (dress pre post
        ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).IsSaddleMap n
          (dressMap pre post
            ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ f) := by
  obtain ⟨g, hg⟩ := DiagramMatching.exists_isSaddleMap (L := dress pre post _) hL hx n
  obtain ⟨f, hf, rfl⟩ :=
    DiagramMatching.exists_dressMap_eq_of_isChainMap pre post _ hg.isChainMap
  refine ⟨f, hf, ?_, hg⟩
  obtain ⟨-, -, j₁, j₂, j₁', j₂', x, y, a, ha, hj₁, hj₂, hj₁', hj₂', hxy, g₁, g₂, g₁', g₂',
    f₀, f₁₂, f₁, f₂⟩ := hg
  have ha₀ : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  obtain ⟨hne, hne'⟩ := DiagramMatching.IsSaddleMap.arcs_ne ha₀ hxy g₁ g₂ g₁' g₂' f₁₂
  let L : DiagramMatching (A.1.toLinkDiagram A.2) (B.1.toLinkDiagram B.2) :=
    ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  obtain ⟨x, rfl⟩ : ∃ x₀, x = (preRelabelling pre L).mark ∘ x₀ :=
    ⟨_, funext fun i => ((preRelabelling pre L).mark.apply_symm_apply (x i)).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y₀, y = (postRelabelling post L).mark ∘ y₀ :=
    ⟨_, funext fun i => ((postRelabelling post L).mark.apply_symm_apply (y i)).symm⟩
  obtain ⟨j₁, rfl⟩ := (preRelabelling pre L).arc.surjective j₁
  obtain ⟨j₂, rfl⟩ := (preRelabelling pre L).arc.surjective j₂
  obtain ⟨j₁', rfl⟩ := (postRelabelling post L).arc.surjective j₁'
  obtain ⟨j₂', rfl⟩ := (postRelabelling post L).arc.surjective j₂'
  refine one_smul ℚ (transferMap n h₁ h₂ f) ▸ isSaddleMap_transferMap n hf.1 (r := 1) (a := a)
    (by rw [one_mul]; exact ha) (fun h => hne (congrArg _ h))
    (fun h => hne' (congrArg _ h))
    ((DiagramMatching.dress_arcs_eq_none pre post L _).1 hj₁)
    ((DiagramMatching.dress_arcs_eq_none pre post L _).1 hj₂)
    ((DiagramMatching.dress_arcs_symm_eq_none pre post L _).1 hj₁')
    ((DiagramMatching.dress_arcs_symm_eq_none pre post L _).1 hj₂')
    (fun i => (DiagramMatching.mem_marks_dress pre post L _ _).1 (hxy i))
    (DiagramMatching.get_eq_of_get_arc _ g₁) (DiagramMatching.get_eq_of_get_arc _ g₂)
    (DiagramMatching.get_eq_of_get_arc _ g₁') (DiagramMatching.get_eq_of_get_arc _ g₂') ?_
  intro e v w w₁ w₂ w₁₂
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (renameChains (postRelabelling post L)).injective ?_
  · refine ((DiagramMatching.dressMap_baseChain pre post L).symm.trans f₀).trans ?_
    simp only [L, e, w, w₁, w₂, map_smul, map_add, map_sub, renameChains_smul, renameChains_addArc,
      renameChains_baseChain, rename_halfTripleSum, rename_X]
    rfl
  · refine ((DiagramMatching.dressMap_addArc_addArc pre post L _ _).symm.trans f₁₂).trans ?_
    simp only [L, w, w₁, w₂, map_smul, map_add, renameChains_addArc, renameChains_baseChain]
    rfl
  · refine ((DiagramMatching.dressMap_addArc pre post L _).symm.trans f₁).trans ?_
    simp only [L, e, w, w₁, w₁₂, map_smul, map_neg, map_add, renameChains_smul, renameChains_addArc,
      renameChains_baseChain, rename_halfTripleSum, rename_X]
    rfl
  · refine ((DiagramMatching.dressMap_addArc pre post L _).symm.trans f₂).trans ?_
    simp only [L, e, w, w₁, w₁₂, map_smul, map_sub, map_add, renameChains_smul, renameChains_addArc,
      renameChains_baseChain, rename_halfTripleSum, rename_X]
    rfl

/-- A matching dressed to one of a saddle has a saddle map dressed to the saddle's, if it has one
at all. -/
theorem exists_isSaddleMap_undress {S : LinkDiagram} {b : S.SaddleBand}
    {pre : S.Relabelling (A.1.toLinkDiagram A.2)}
    {post : (B.1.toLinkDiagram B.2).Relabelling (S.saddle b)}
    (hL : (dress pre post
      ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).IsMadeBy
        (.saddle S b))
    {g₀ : m.Chain n →ₗ[ℚ] m'.Chain n} {r₀ : MvPolynomial (Fin 4) ℚ}
    (hg₀ : (discMatching m m' σ τ α).IsSaddleMap n r₀ g₀) :
    ∃ f, DiagramMatching.IsChainMap (D := A.1.toLinkDiagram A.2) (D' := B.1.toLinkDiagram B.2)
        ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
        n 1 ((1 - (n : ℤ)) * (LinkHomology.MovieStep.saddle S b).degree) f ∧
      (discMatching m m' σ τ α).IsSaddleMap n 0 (transferMap n h₁ h₂ f) ∧
      (dress pre post
        ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩).IsSaddleMap n
          (dressMap pre post
            ⟨toLinkMarking A.2 m, toLinkMarking B.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ f) :=
  have ⟨_, _, _, _, _, _, _, _, _, hne, _, hj₁, hj₂, hj₁', hj₂', hxx, e₁, e₂, e₁', e₂', _⟩ := hg₀
  exists_isSaddleMap_undress_of_hasExchangedArcs hL
    (hasExchangedArcs_dress hL.1.2.2.1 hne hj₁ hj₂ hj₁' hj₂' hxx e₁ e₂ e₁' e₂')

end Bridge.KhovanovRozansky

end Canon

end
