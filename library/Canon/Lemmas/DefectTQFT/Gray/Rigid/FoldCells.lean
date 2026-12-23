import Canon.Lemmas.DefectTQFT.Gray.Presented
import Canon.Lemmas.DefectTQFT.Gray.Rigid.FoldChart
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightCells

/-!
# Rigidity of cells over folds and Zs

The fold of a word is carried to the parallel surfaces of the word by the prism over a
homeomorphism of the plane which keeps the square but turns its boundary, so two cells over it
with the same ends are equal; so are two cells over a Z, and the triangulator is a cell over a Z.

## Main results

* `DefectTQFT.FoldedSequence.exists_coev_straightening`.
* `DefectTQFT.DualPresentation.IsCell.eq_fold`, `DefectTQFT.DualPresentation.IsCell.eq_zorro`,
  `DefectTQFT.DualPresentation.isCell_triangulator`.
-/

open Set CategoryTheory Filter Topology

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}

/-- A homeomorphism that keeps the open square keeps the closed one. -/
theorem square_iff_of_Ioo_iff {K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (h : ∀ p : ℝ × ℝ,
      ((K p).1 ∈ Ioo 0 1 ∧ (K p).2 ∈ Ioo 0 1) ↔ (p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1))
    (p : ℝ × ℝ) :
    ((K p).1 ∈ Icc 0 1 ∧ (K p).2 ∈ Icc 0 1) ↔ (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1) := by
  have e : K ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 1) = Ioo 0 1 ×ˢ Ioo 0 1 := Set.ext h
  have h' := congrArg closure e
  rw [← K.preimage_closure, closure_prod_eq, closure_Ioo zero_ne_one] at h'
  exact Set.ext_iff.1 h' p

namespace FoldedSequence

/-- The prism over a homeomorphism of the plane which keeps the square carries the fold of a word to
its parallel surfaces, keeping the marks and the orientations. -/
theorem exists_coev_straightening (f : SurfaceWord A.data a b) :
    ∃ K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine K ∧ IsPiecewiseAffine K.symm ∧
      (∀ p : ℝ × ℝ,
        ((K p).1 ∈ Ioo 0 1 ∧ (K p).2 ∈ Ioo 0 1) ↔ (p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1)) ∧
      KeepsMarks (prismMap K) {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
        (productMark FoldedLabel.glyph (coev f)) fun q => f.drawing (q 0) := by
  rcases Nat.eq_zero_or_pos f.letters.length with h0 | h0
  · refine ⟨Homeomorph.refl _, IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ => Iff.rfl,
      prismMap_refl ▸ KeepsMarks.refl fun q _ => ?_⟩
    refine (StepSequence.drawingAt_of_length_eq_zero FoldedLabel.glyph (coev f)
      ((length_gens_coevList (A := A) f.letters f.isChain).trans h0) _ _).trans ?_
    obtain ⟨l, hl⟩ := f
    obtain rfl := List.length_eq_zero_iff.1 h0
    cases hl
    rfl
  obtain ⟨K, leg, hK, hK', hleg, hsq, hbent, hlegs, hfar⟩ :=
    exists_foldChart (glyph := FoldedLabel.glyph (A := A)) (fun _ => rfl) f h0
  refine ⟨K, hK, hK', hsq, SurfaceWord.keepsMarks_prismMap_of_bentOn f (leg := leg)
    (d := fun x y => (coev f).drawing FoldedLabel.glyph x y) hK hK' (fun q hq h => ?_)
    (fun v hv => ((hbent (v 0, v 1) ⟨hv 0, hv 1⟩).stratum_eq).symm)
    (fun v hv _ _ => ⟨hv 0, hv 1⟩) (fun v hv hn => absurd (hv 1) hn) hleg.continuous hbent hlegs
    fun q x => eventually_productMark_eq_of_surface (coev f) q⟩
  -- the affine map `(a, b, c) ↦ (b, b - a + 1, c)` undoes the chart on an open set
  let L : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v => ![v 1, v 1 - v 0 + 1, v 2]
  have hL : IsPiecewiseAffine L := IsPiecewiseAffine.pi fun i => by
    fin_cases i
    exacts [IsPiecewiseAffine.id.apply 1,
      ((IsPiecewiseAffine.id.apply 1).sub (IsPiecewiseAffine.id.apply 0)).add
        (IsPiecewiseAffine.const 1), IsPiecewiseAffine.id.apply 2]
  have hLinj : Function.Injective L := fun v w e => by
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    simp [L] at e0 e1 e2
    funext i
    fin_cases i
    exacts [by simpa using (by linarith : v 0 = w 0), e0, e2]
  have hLsum : ∀ w ∈ stdSimplex ℝ (Fin 4), ∀ r : Fin 4 → Fin 3 → ℝ,
      L (∑ a, w a • r a) = ∑ a, w a • L (r a) := fun w hw r => by
    have h1 := hw.2
    simp only [Fin.sum_univ_four] at h1
    funext i
    fin_cases i <;> simp [L, Fin.sum_univ_four]
    linear_combination -h1
  have hid : EqOn (L ∘ prismMap K) id ({v : Fin 3 → ℝ | v 0 < -3} ∩ {v | v 1 ∈ Ioo (0 : ℝ) 1}) :=
    fun v ⟨hv0, hv1⟩ => by
      show L ![(K (v 0, v 1)).1, (K (v 0, v 1)).2, v 2] = v
      rw [hfar (v 0, v 1) hv0 hv1]
      funext i
      fin_cases i <;> simp [L]
      ring
  have key := det_pos_of_eqOn_open (f := L ∘ prismMap K) (hL.comp (isPiecewiseAffine_prismMap hK))
    (hLinj.comp (prismMap K).injective)
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      (isOpen_Ioo.preimage (continuous_apply 1)))
    ⟨![-4, 1 / 2, 0], by norm_num, by norm_num⟩ hid q
    (fun w hw => by
      simp only [Function.comp_apply]
      rw [hq w hw]
      exact hLsum w hw fun a => prismMap K (q a)) h
  convert key using 2
  simp [Matrix.det_fin_three, L]
  ring

end FoldedSequence

namespace DualPresentation

variable {P : DualPresentation A}

/-- Rigidity: two cells over a Z with the same ends are equal. -/
theorem IsCell.eq_zorro (f : SurfaceWord A.data a b)
    {X' : FoldedSequence (f.comp (.id b)) ((SurfaceWord.id a).comp f)}
    {s t : DefectObj.empty D ⟶ P.sphere (FoldedSequence.zorro f) X'}
    (hs : P.IsCell s) (ht : P.IsCell t) : s = t := by
  obtain ⟨θ, -, -, hθ⟩ := exists_isDiagramMap_zorro_straight f
  exact IsCell.eq_of_straight f hθ
    (isTame_productMark FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph _ _)
    (isTame_productMark FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph _ _) hs ht

/-- The triangulator of the dual data of a presentation is a cell. -/
theorem isCell_triangulator (f : SurfaceWord A.data a b) :
    P.IsCell (P.dualGrayBordisms.triangulatorBall f) := by
  obtain ⟨θ, hθ, hθ', h⟩ := exists_isDiagramMap_zorro_straight f
  exact P.isCell_triangulatorBall f hθ hθ' h
    (isTame_productMark FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph _ _)

/-- Rigidity: two cells over a fold with the same ends are equal. -/
theorem IsCell.eq_fold (f : SurfaceWord A.data a b)
    {X' : FoldedSequence (SurfaceWord.id b) (f.reverse.comp f)}
    {s t : DefectObj.empty D ⟶ P.sphere (FoldedSequence.coev f) X'}
    (hs : P.IsCell s) (ht : P.IsCell t) : s = t := by
  obtain ⟨K, hK, hK', hsq, hkeep⟩ := FoldedSequence.exists_coev_straightening f
  set X := FoldedSequence.coev f
  set C : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
  have hcl := square_iff_of_Ioo_iff hsq
  have hC : ∀ q, prismMap K q ∈ C ↔ q ∈ C := fun q => by
    simp only [C, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    show ((K (q 0, q 1)).1 ∈ _ ∧ (K (q 0, q 1)).2 ∈ _ ∧ q 2 ∈ _) ↔ _
    rw [← and_assoc, hcl (q 0, q 1), and_assoc]
    rfl
  have himage : prismMap K '' C = C := subset_antisymm (image_subset_iff.2 fun q hq => (hC q).2 hq)
    fun q hq => ⟨(prismMap K).symm q, (hC _).1 (by rwa [Homeomorph.apply_symm_apply]),
      Homeomorph.apply_symm_apply _ _⟩
  have hvol := (SurfaceWord.isRegularPicture_straight f C).isTame.isVolume
  obtain ⟨τs, hs⟩ := hs
  obtain ⟨τt, ht⟩ := ht
  -- both cells pushed to the parallel surfaces
  have push : ∀ {r : DefectObj.empty D ⟶ P.sphere X X'} {τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)},
      P.IsProductCell r X (Homeomorph.refl _) τ →
      IsPicturedHom r C (fun q => f.drawing (q 0)) (fun _ => 0) fun x =>
        prismMap K (turnFace true τ (turnFace false (Homeomorph.refl _)
          ((P.sphereChart X X').toHomeomorph x).1)) := by
    intro r τ h
    obtain ⟨V, hV, hp⟩ := h.pictured
    exact ⟨V, hV, (hp.push hkeep himage hvol).congr_places (fun x => isEmpty_empty.elim x)
      fun x => rfl⟩
  -- from the top of the one cell to that of the other
  let g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := K.symm.trans (τs.symm.trans (τt.trans K))
  have pa : ∀ {η : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, IsDiagramMap η X' X →
      IsPiecewiseAffine η ∧ IsPiecewiseAffine η.symm := fun {η} hη =>
    ⟨isPiecewiseAffine_of_prismMap hη.keeps.isPiecewiseAffine,
      isPiecewiseAffine_of_prismMap (θ := η.symm) hη.keeps.isPiecewiseAffine_symm⟩
  have hg : IsPiecewiseAffine g :=
    hK.comp ((pa ht.top).1.comp ((pa hs.top).2.comp hK'))
  have hg' : IsPiecewiseAffine g.symm :=
    hK.comp ((pa hs.top).1.comp ((pa ht.top).2.comp hK'))
  have hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p := fun p hp => by
    have hr : (K.symm p).1 ∉ Ioo (0 : ℝ) 1 ∨ (K.symm p).2 ∉ Ioo (0 : ℝ) 1 :=
      not_and_or.1 fun h => not_and_or.2 hp (K.apply_symm_apply p ▸ (hsq (K.symm p)).2 h)
    simp only [g, Homeomorph.trans_apply]
    rw [τs.symm_apply_eq.2 (hs.top.outside _ hr).symm, ht.top.outside _ hr,
      K.apply_symm_apply]
  have hstr : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 1 → p.2 ∈ Icc 0 1 →
      (f.drawing (g p).1).stratum = (f.drawing p.1).stratum := fun p hp1 hp2 => by
    set r := K.symm p
    have hr : r.1 ∈ Icc (0 : ℝ) 1 ∧ r.2 ∈ Icc (0 : ℝ) 1 :=
      (hcl r).1 (by simp only [r, K.apply_symm_apply]; exact ⟨hp1, hp2⟩)
    have hu : (τs.symm r).1 ∈ Icc (0 : ℝ) 1 ∧ (τs.symm r).2 ∈ Icc (0 : ℝ) 1 :=
      (mem_square_of_fixed hs.top.outside).1 (by rw [τs.apply_symm_apply]; exact hr)
    have hr' := (mem_square_of_fixed ht.top.outside).2 hu
    have hK : ∀ v : ℝ × ℝ, v.1 ∈ Icc (0 : ℝ) 1 ∧ v.2 ∈ Icc (0 : ℝ) 1 →
        (f.drawing (K v).1).stratum = (X.drawing FoldedLabel.glyph v.1 v.2).stratum := fun v hv =>
      hkeep.stratum_eq ![v.1, v.2, 0] fun i => by
        fin_cases i
        exacts [hv.1, hv.2, left_mem_Icc.2 zero_le_one]
    have e1 : _ = _ := hs.top.keeps.stratum_eq ![(τs.symm r).1, (τs.symm r).2, 0] (mem_univ _)
    have e2 : _ = _ := ht.top.keeps.stratum_eq ![(τs.symm r).1, (τs.symm r).2, 0] (mem_univ _)
    simp [prismMap, productMark] at e1 e2
    calc (f.drawing (g p).1).stratum = _ := hK _ hr'
      _ = _ := e2
      _ = (X.drawing FoldedLabel.glyph r.1 r.2).stratum := e1.symm
      _ = _ := (hK r hr).symm
      _ = _ := by rw [K.apply_symm_apply]
  have mem : ∀ x, prismMap K (turnFace true τs (turnFace false (Homeomorph.refl _)
      ((P.sphereChart X X').toHomeomorph x).1)) ∈ cubeBoundary := fun x => by
    have hm := turnFace_mem_cubeBoundary hs.top.outside true (turnFace_mem_cubeBoundary
      (θ := Homeomorph.refl _) (fun _ _ => rfl) false ((P.sphereChart X X').toHomeomorph x).2)
    set q := turnFace true τs (turnFace false (Homeomorph.refl _)
      ((P.sphereChart X X').toHomeomorph x).1)
    obtain ⟨hq, i, hi⟩ := hm
    refine ⟨(hC q).2 hq, ?_⟩
    by_contra hne
    push Not at hne
    have hin : ∀ j, prismMap K q j ∈ Ioo (0 : ℝ) 1 := fun j =>
      ⟨((hC q).2 hq j).1.lt_of_ne (hne j).1.symm, ((hC q).2 hq j).2.lt_of_ne (hne j).2⟩
    have h01 := (hsq (q 0, q 1)).1 ⟨hin 0, hin 1⟩
    fin_cases i
    · rcases hi with e | e <;> simp at e <;> simp [e] at h01
    · rcases hi with e | e <;> simp at e <;> simp [e] at h01
    · have h2 : q 2 ∈ Ioo (0 : ℝ) 1 := hin 2
      rcases hi with e | e <;> simp at e <;> simp [e] at h2
  refine ((push hs).turn_straight f true g hg hg' hfix hstr one_pos le_rfl
    (fun x => isEmpty_empty.elim x) mem).unique ?_
  convert push ht using 1
  funext x
  set q := turnFace false (Homeomorph.refl (ℝ × ℝ)) ((P.sphereChart X X').toHomeomorph x).1
  by_cases h1 : q 2 = 1
  · simp [turnFace, prismMap, g, h1]
  · simp [turnFace, prismMap, h1]

end DualPresentation

end DefectTQFT

end
