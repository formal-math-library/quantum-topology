import Canon.Export.CGP.CylinderTwist.Statements
import Canon.Export.CGP.SubstitutionRelation.Proofs
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.Export.CGP.LinkUnion
import Canon.Lemmas.Export.CGP.AdmissibleSubstitution
import Canon.Lemmas.Export.CGP.ValueSubstitution

/-!
# Cylinder twists away from surgery loops: proof

Every recolouring of the loops of a union of one of the two graphs with the link is pictured in the
cube of the twist, so the values are linearly related as the twist and the identity are.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB QuantumGroup UnrolledSl2

noncomputable section

namespace Export

variable {r : ℕ} [NeZero r]

/-- The evaluation of a repeated composite with a scalar endomorphism. -/
theorem eval_iterate_comp {A : FreeMonoidalCategory (WeightModuleB r × Bool)}
    {D : RibbonDiagramB (WeightModuleB r) A A} {a : ℂ}
    (hD : RibbonDiagramB.eval (WeightModuleB.twist r) D = a • 𝟙 (RibbonDiagramB.obj A)) (k : ℕ) :
    RibbonDiagramB.eval (WeightModuleB.twist r)
        ((fun E => E.comp D)^[k] (RibbonDiagramB.id A)) = a ^ k • 𝟙 (RibbonDiagramB.obj A) := by
  induction k with
  | zero => exact (pow_zero a).symm ▸ (one_smul ℂ _).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', RibbonDiagramB.eval, ih, hD, Linear.smul_comp,
      Category.id_comp, smul_smul, pow_succ]

variable {A : FreeMonoidalCategory (WeightModuleB r × Bool)} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
  {E : Fin 2 → Diagram (boundary A) (boundary A)} {T : Fin 2 → CGP.ClosedDiagram r} {m : ℕ}
  {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}

/-- The link misses both of two graphs that differ in a cube which the link misses. -/
theorem isDisjointFrom_of_isCubePicture
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    (hd : IsDisjointFrom (T 0) L)
    (haway : ∀ i t, surfacePt (spaceCoords (L.toFun i t)) ∉ ε '' Icc 0 1) :
    IsDisjointFrom (T 1) L := by
  intro i t
  refine ⟨(hd i t).1, fun hp => (hd i t).2 ?_⟩
  set K := ε '' Icc 0 1
  have ho : (T 1).figure.toSurface.outside K = (T 0).figure.toSurface.outside K := by
    simpa only [Diagram.figure_toSurface] using h.outside_eq 1 0
  rcases hp with hp | hp
  · obtain ⟨ρ, u, hu, e⟩ := mem_iUnion.1 hp
    have hz : ((spaceCoords (L.toFun i t)),
        (1 * outward ((T 1).graph.dir ρ)) • deriv ((T 1).strand ρ) u,
        (1 : ℝ) • (T 1).framing ρ u + (0 : ℝ) • deriv ((T 1).strand ρ) u,
        (T 1).colouring.ribbon ρ) ∈ (T 1).figure.1 :=
      ⟨ρ, u, hu, 1, one_pos, 1, one_pos, 0, by rw [e]⟩
    obtain ⟨⟨y, hy, e'⟩, -⟩ := (congrArg Prod.fst ho).subset
      (show (surfacePt _, _) ∈ _ from ⟨⟨_, hz, rfl⟩, haway i t⟩)
    have e₁ : y.1 = spaceCoords (L.toFun i t) := surfacePt_injective (congrArg Prod.fst e')
    exact e₁ ▸ fst_mem_support hy
  · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hp
    let w : (unitSquare → (ℝ × ℝ) × ℝ) × Arrow (WeightModuleB r) :=
      (fun q => surfacePt ((T 1).plaque c q.1), Arrow.mk ((T 1).colouring.coupon c))
    have hw : w ∈ (T 1).figure.toSurface.2 := ⟨_, ⟨c, rfl⟩, rfl⟩
    by_cases hdj : Disjoint (range w.1) K
    · obtain ⟨⟨y, ⟨c', rfl⟩, e'⟩, -⟩ := (congrArg Prod.snd ho).subset
        (show w ∈ ((T 1).figure.toSurface.outside K).2 from ⟨hw, hdj⟩)
      refine .inr (mem_iUnion.2 ⟨c', q, hq, ?_⟩)
      exact (surfacePt_injective (congrFun (congrArg Prod.fst e') ⟨q, hq⟩)).trans e
    · refine absurd ?_ (haway i t)
      have hin : w ∈ ((T 1).toSurface.figure.inside K).2 :=
        ⟨by rw [Diagram.figure_toSurface]; exact hw, Set.not_disjoint_iff_nonempty_inter.1 hdj⟩
      rw [h.inside_eq 1] at hin
      obtain ⟨y, ⟨c', rfl⟩, e'⟩ := hin
      refine ⟨(E 1).plaque c' q, ?_, ?_⟩
      · obtain ⟨⟨hx, hy⟩, hz⟩ := (E 1).plaque_mem_openCube c' q hq
        exact ⟨⟨hx.1.le, hy.1.le, hz.1.le⟩, ⟨hx.2.le, hy.2.le, hz.2.le⟩⟩
      · exact (congrFun (congrArg Prod.fst e') ⟨q, hq⟩).trans (congrArg surfacePt e)

/-- Recolourings of unions of the two graphs with the link are pictured in the cube. -/
theorem isCubePicture_withLoops
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    (haway : ∀ i t, surfacePt (spaceCoords (L.toFun i t)) ∉ ε '' Icc 0 1)
    {V : Fin m → WeightModuleB r} {R : Fin 2 → CGP.ClosedDiagram r}
    (hR : ∀ j, ∃ c Λ κ, IsWithLoops (T j) L c Λ κ ∧ Λ.IsRecolouring κ V (R j)) :
    SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (R i).toSurface := by
  choose c Λ κ hΛ hR using hR
  set K := ε '' Icc 0 1
  have hcoup : ∀ j, (R j).figure.2 = (T j).figure.2 := fun j =>
    (hR j).1.trans (Prod.ext_iff.1 (hΛ j).2.2).2
  refine ⟨h.cube, fun i => ?_, fun i j => ?_⟩
  · rw [← h.inside_eq i, Diagram.figure_toSurface, Diagram.figure_toSurface]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
    · rintro ⟨⟨y, hy, rfl⟩, hin⟩
      rcases ((hΛ i).mem_recolouring_iff (hR i) y).1 hy with hy | ⟨l, s, -, a, -, b, -, e, rfl⟩
      · exact ⟨⟨y, hy, rfl⟩, hin⟩
      · exact absurd hin (haway l _)
    · rintro ⟨⟨y, hy, rfl⟩, hin⟩
      exact ⟨⟨y, ((hΛ i).mem_recolouring_iff (hR i) y).2 (.inl hy), rfl⟩, hin⟩
    · simp only [SurfaceFigure.inside, Figure.toSurface, hcoup]
  · simp only [Diagram.figure_toSurface]
    have ho : ∀ i j, (T i).figure.toSurface.outside K = (T j).figure.toSurface.outside K :=
      fun i j => by simpa only [Diagram.figure_toSurface] using h.outside_eq i j
    refine Prod.ext ?_ ?_
    · suffices hsub : ∀ i j, ((R i).figure.toSurface.outside K).1 ⊆
          ((R j).figure.toSurface.outside K).1 from (hsub i j).antisymm (hsub j i)
      intro i j
      rintro _ ⟨⟨y, hy, rfl⟩, hout⟩
      refine ⟨⟨y, ((hΛ j).mem_recolouring_iff (hR j) y).2 ?_, rfl⟩, hout⟩
      refine (((hΛ i).mem_recolouring_iff (hR i) y).1 hy).imp_left fun hy => ?_
      obtain ⟨⟨y', hy', e⟩, -⟩ := (congrArg Prod.fst (ho i j)).subset
        (show (surfacePt y.1, y.2) ∈ _ from ⟨⟨_, hy, rfl⟩, hout⟩)
      have e₂ : y'.2 = y.2 := by simpa using congrArg Prod.snd e
      exact (Prod.ext (surfacePt_injective (congrArg Prod.fst e)) e₂ : y' = y) ▸ hy'
    · have ho2 := congrArg Prod.snd (ho i j)
      simpa only [SurfaceFigure.outside, Figure.toSurface, hcoup] using ho2

/-- A power of the twist has an admissible row only when its ends have. -/
theorem adm_of_hasAdm_twistPower {I : ObjectProperty (WeightModuleB r)}
    (A : FreeMonoidalCategory (WeightModuleB r × Bool)) (n : ℤ)
    (h : HasAdm I (twistPower A n)) : Adm I A := by
  have key : ∀ D : RibbonDiagramB (WeightModuleB r) A A, (HasAdm I D → Adm I A) → ∀ k : ℕ,
      HasAdm I ((fun E => E.comp D)^[k] (RibbonDiagramB.id A)) → Adm I A := by
    intro D hD k
    induction k with
    | zero => exact fun h => ((hasAdm_id I A).1 h).elim id id
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fun h => h.elim ih hD
  unfold twistPower at h
  split_ifs at h
  · exact key _ (fun h => ((hasAdm_twist I A).1 h).elim id id) _ h
  · exact key _ (fun h => ((hasAdm_twistInv I A).1 h).elim id id) _ h

/-- Two closed diagrams that differ in a cube by parts without admissible rows of their own have
values together, and the values satisfy the relations of the parts. -/
theorem exists_value_iff_and_relation (hr : 2 ≤ r)
    {X : FreeMonoidalCategory (WeightModuleB r × Bool)}
    {D : Fin 2 → RibbonDiagramB (WeightModuleB r) X X}
    (hD : ∀ i, HasAdm (isProjective (WeightModuleB r)) (D i) →
      Adm (isProjective (WeightModuleB r)) X ∨ Adm (isProjective (WeightModuleB r)) X)
    {F : Fin 2 → Diagram (boundary X) (boundary X)}
    (hF : ∀ i, ∃ E₀ : Diagram (boundary X) (boundary X),
      (F i).IsDeformableTo E₀ ∧ E₀.figure = (D i).figure)
    {R : Fin 2 → CGP.ClosedDiagram r}
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (F i).figure) fun i => (R i).toSurface) :
    (∀ i j, (∃ x, CGP.IsRenormalizedValue r (R i) x) → ∃ x, CGP.IsRenormalizedValue r (R j) x) ∧
      ∀ a x : Fin 2 → ℂ, (∀ i, CGP.IsRenormalizedValue r (R i) (x i)) →
        ∑ i, a i • RibbonDiagramB.eval (WeightModuleB.twist r) (D i) = 0 →
        ∑ i, a i * x i = 0 := by
  classical
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have hpres : ∀ i, ∃ G, (R i).IsPresentedBy G := fun i => by
    obtain ⟨G, D₁, hD₁, hdef⟩ := Diagram.exists_isDeformableTo_drawn
      (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) (R i)
    exact ⟨G, D₁, hD₁, hdef.symm⟩
  choose G hG using hpres
  have hiff : ∀ i, (∃ x, CGP.IsRenormalizedValue r (R i) x) ↔
      HasAdm (isProjective (WeightModuleB r)) (G i) := by
    refine fun i => ⟨?_, fun hA => ?_⟩
    · rintro ⟨x, -, t', ht', G', hG', -, V, hV, S, hS, -⟩
      obtain ⟨ψ, hψ, -⟩ := exists_mem_marks_closure ht'.1 ⟨V, hV⟩ S
      have hA : HasAdm (isProjective (WeightModuleB r)) G' :=
        (hasAdm_iff_of_isotopic hS).1 ((marks_nonempty_iff _).1 ⟨ψ, hψ⟩)
      have := (hasAdm_iff_of_parts ht.1.1 (T := ![R i, R i]) (D := ![D i, D i])
        (E := ![F i, F i]) (ε := ε) (fun j => by fin_cases j <;> exact hD i)
        (fun j => by fin_cases j <;> exact hF i)
        ⟨h.cube, fun j => by fin_cases j <;> exact h.inside_eq i,
          fun j l => by fin_cases j <;> fin_cases l <;> rfl⟩
        (G := ![G', G i]) (Fin.forall_fin_two.2 ⟨hG', hG i⟩) 0 1)
      exact this.1 hA
    · obtain ⟨V, hV, S, hS⟩ := exists_closure_isotopic_of_hasAdm (G i) hA
      exact ⟨_, hr, t, ht, G i, hG i, ht.1, V, hV, S, hS, rfl⟩
  refine ⟨fun i j hi => (hiff j).2 ((hasAdm_iff_of_parts ht.1.1 hD hF h hG i j).1
    ((hiff i).1 hi)), fun a x hx hsum => ?_⟩
  have hA : ∀ i, ∃ V hV S, IsotopicB (closure S) (G i) := fun i =>
    exists_closure_isotopic_of_hasAdm (G i) ((hiff i).1 ⟨_, hx i⟩)
  choose V hV S hS using hA
  have hy : ∀ i, CGP.IsRenormalizedValue r (R i) (t ⟨V i, hV i⟩ (RibbonDiagramB.eval _ (S i))) :=
    fun i => ⟨hr, t, ht, G i, hG i, ht.1, V i, hV i, S i, hS i, rfl⟩
  obtain rfl : x = fun i => t ⟨V i, hV i⟩ (RibbonDiagramB.eval _ (S i)) :=
    funext fun i => (hx i).unique (hy i)
  exact sum_mul_eq_zero_of_parts ht.1.1 ht.1 hD hF h hG a _
    (fun i => ⟨ht.1, V i, hV i, S i, hS i, rfl⟩) hsum

/-- **Cylinder twists.** A twist of strands in a cube that the coloured loops miss multiplies the
value with the loops by the power of the twist scalar.

Route: instead of the older theorem over older graphs, the union of a graph with the link
(`exists_isWithLoops`) recoloured by each family of modules is pictured in the cube
(`IsWithLoops.mem_recolouring_iff`), and the linearity of the renormalised invariant in a cube,
wherever the projective edge lies (`exists_value_iff_and_relation`), gives the relation term by
term; a projective strand in the cube gives the values (`exists_value_and_sum_mul_eq_zero`). -/
theorem valueWithLoops_cylinderTwist_proved {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (T T' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) (s : List (WeightModuleB r × Bool))
    (A : FreeMonoidalCategory (WeightModuleB r × Bool))
    (hA : A = s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)
    {θ : ℂ} (hθ0 : θ ≠ 0)
    (hθ : RibbonDiagramB.eval (WeightModuleB.twist r) (RibbonDiagramB.twist A) =
      θ • 𝟙 (RibbonDiagramB.obj A))
    (n : ℤ)
    (hT : IsDrawnInSpaceCube ε
      ![RibbonDiagramB.id A, twistPower A n]
      ![T, T'])
    {m : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (hdisj : IsDisjointFrom T L)
    (haway : ∀ i t, ((L.toFun i t 0, L.toFun i t 1), L.toFun i t 2) ∉ ε '' Set.Icc 0 1)
    (Ω : Fin m → WeightModuleB r →₀ ℂ) :
    ((∃ e ∈ s, Projective e.1) → ∃ x, IsValueWithLoops r T L Ω x) ∧
      ((∃ x, IsValueWithLoops r T L Ω x) ↔ ∃ x', IsValueWithLoops r T' L Ω x') ∧
      ∀ x x' : ℂ, IsValueWithLoops r T L Ω x → IsValueWithLoops r T' L Ω x' →
        x' = θ ^ n * x := by
  classical
  obtain ⟨hcube, hin, hout⟩ := hT
  choose E E' hdef hfig hins using hin
  have h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure)
      fun i => ((![T, T'] : Fin 2 → CGP.ClosedDiagram r) i).toSurface := ⟨hcube, hins, hout⟩
  have hE : ∀ i, ∃ E₀, (E i).IsDeformableTo E₀ ∧ E₀.figure = _ := fun i =>
    ⟨E' i, hdef i, hfig i⟩
  have hinv : RibbonDiagramB.eval (WeightModuleB.twist r) (RibbonDiagramB.twistInv A) =
      θ⁻¹ • 𝟙 (RibbonDiagramB.obj A) := by
    rw [eval_twist] at hθ
    rw [eval_twistInv]
    have e := (WeightModuleB.twist r).hom_inv_id_app (RibbonDiagramB.obj A)
    rw [hθ, Linear.smul_comp] at e
    erw [Category.id_comp] at e
    exact (inv_smul_smul₀ hθ0 _).symm.trans (congrArg (θ⁻¹ • ·) e)
  have heval : RibbonDiagramB.eval (WeightModuleB.twist r)
      (twistPower A n) = θ ^ n • 𝟙 (RibbonDiagramB.obj A) := by
    rw [twistPower]
    split_ifs with hn
    · rw [eval_iterate_comp hθ, ← zpow_natCast, Int.natAbs_of_nonneg hn]
    · rw [eval_iterate_comp hinv, ← zpow_natCast, inv_zpow, ← zpow_neg,
        show -((n.natAbs : ℕ) : ℤ) = n by omega]
  have hd : ∀ j, IsDisjointFrom ((![T, T'] : Fin 2 → CGP.ClosedDiagram r) j) L :=
    Fin.forall_fin_two.2 ⟨hdisj, isDisjointFrom_of_isCubePicture h hdisj haway⟩
  have hD : ∀ i, HasAdm (isProjective (WeightModuleB r))
      ((![RibbonDiagramB.id A, twistPower A n] : Fin 2 → RibbonDiagramB _ A A) i) →
      Adm (isProjective (WeightModuleB r)) A ∨ Adm (isProjective (WeightModuleB r)) A :=
    Fin.forall_fin_two.2
      ⟨fun h => (hasAdm_id _ A).1 h, fun h => Or.inl (adm_of_hasAdm_twistPower A n h)⟩
  -- values pass from either union to the other
  have hpass : ∀ i j, (∃ x, IsValueWithLoops r
        ((![T, T'] : Fin 2 → CGP.ClosedDiagram r) i) L Ω x) →
      ∃ x, IsValueWithLoops r ((![T, T'] : Fin 2 → CGP.ClosedDiagram r) j) L Ω x := by
    intro i j hi
    rcases eq_or_ne i j with rfl | hij
    · exact hi
    obtain ⟨x, c, Λ, κ, hΛ, -, v, hv, -⟩ := hi
    choose Λ₀ κ₀ hΛ₀ using fun l => exists_isWithLoops _ L (hd l) c
    choose R₀ hR₀ using fun l V => (Λ₀ l).exists_isRecolouring_of_annular (κ₀ l) (hΛ₀ l).1
      (fun p => ((hΛ₀ l).2.1 p).1) V
    have hex : ∀ V ∈ Fintype.piFinset fun p => (Ω p).support,
        ∃ y, CGP.IsRenormalizedValue r (R₀ j V) y := fun V hV => by
      obtain ⟨R, hR, hRv⟩ := hv V hV
      have hall := (exists_value_iff_and_relation hr hD hE (R := Function.update (R₀ · V) i R)
        (isCubePicture_withLoops h haway (V := V) fun l => by
          rcases eq_or_ne l i with rfl | hl
          · exact ⟨c, Λ, κ, hΛ, by rw [Function.update_self]; exact hR⟩
          · exact ⟨c, _, _, hΛ₀ l, by rw [Function.update_of_ne hl]; exact hR₀ l V⟩)).1 i j
        ⟨v V, by rw [Function.update_self]; exact hRv⟩
      rwa [Function.update_of_ne hij.symm] at hall
    choose y hy using hex
    exact ⟨_, c, Λ₀ j, κ₀ j, hΛ₀ j, hr, fun V => if hV : _ then y V hV else 0,
      fun V hV => ⟨R₀ j V, hR₀ j V, by simp only [dif_pos hV]; exact hy V hV⟩, rfl⟩
  refine ⟨fun ⟨e, he, hp⟩ => ?_, ⟨hpass 0 1, hpass 1 0⟩, fun x x' hx hx' => ?_⟩
  · have hP : ∃ e ∈ ends A ++ ends A, Projective e.1 :=
      ⟨e, List.mem_append_left _ (by rw [hA, ends_foldr_row]; exact he), hp⟩
    choose Λ₀ κ₀ hΛ₀ using fun l => exists_isWithLoops _ L (hd l) (fun _ => e.1)
    choose R₀ hR₀ using fun l V => (Λ₀ l).exists_isRecolouring_of_annular (κ₀ l) (hΛ₀ l).1
      (fun p => ((hΛ₀ l).2.1 p).1) V
    have hex : ∀ V, ∀ l, ∃ x, CGP.IsRenormalizedValue r (R₀ l V) x := fun V =>
      (exists_value_and_sum_mul_eq_zero hr hP hE
        (isCubePicture_withLoops h haway fun l => ⟨_, _, _, hΛ₀ l, hR₀ l V⟩)).1
    choose v₀ hv₀ using hex
    exact ⟨_, _, Λ₀ 0, κ₀ 0, hΛ₀ 0, hr, fun V => v₀ V 0,
      fun V _ => ⟨_, hR₀ 0 V, hv₀ V 0⟩, rfl⟩
  obtain ⟨c, Λ, κ, hΛ, -, v, hv, rfl⟩ := hx
  obtain ⟨c', Λ', κ', hΛ', -, v', hv', rfl⟩ := hx'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  obtain ⟨R, hR, hRv⟩ := hv V hV
  obtain ⟨R', hR', hRv'⟩ := hv' V hV
  have hpic := isCubePicture_withLoops (V := V) h haway
    (R := ![R, R'])
    (Fin.forall_fin_two.2 ⟨⟨c, Λ, κ, hΛ, hR⟩, ⟨c', Λ', κ', hΛ', hR'⟩⟩)
  have e := (exists_value_iff_and_relation hr hD hE hpic).2 ![θ ^ n, -1] ![v V, v' V]
    (Fin.forall_fin_two.2 ⟨hRv, hRv'⟩) (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, heval]
      rw [eval_id, neg_one_smul, add_neg_cancel])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  linear_combination -(∏ i, Ω i (V i)) * e

end Export

end
