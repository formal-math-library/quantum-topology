import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.RegularLevels

/-!
# Smooth cuts model continuous ones

A continuous family of long manifolds with chains of regular cuts, smooth on some faces, deforms
to a smooth one: first the cuts move to smooth functions so near that they stay regular and in
order, then the family is smoothed keeping it regular at them.  So the smooth families over
extended simplices with chains of smooth regular cuts model, in each degree, the continuous ones,
and their diagonal models all long manifolds.

## Main definitions

* `CobordismProgram.CutsResolution.cutsModel`: the model of smooth and continuous families with
  cuts.
* `CobordismProgram.CutsResolution.smoothCuts`: the simplicial space of smooth families with
  chains of smooth cuts.
* `CobordismProgram.CutsResolution.restrictCuts`: restriction to topological simplices.

## Main results

* `CobordismProgram.CutsResolution.exists_cutsSmoothing`
* `CobordismProgram.CutsResolution.isWeakEquivalence_forgetSmoothCuts`
-/

open CategoryTheory Opposite Set Filter HigherBord CobordismProgram.Submanifolds Canon.Bordism
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismProgram.CutsResolution

open Smoothing Bisimplicial

variable {r d l p : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))}

/-- A family of long manifolds with smooth regular cuts is smooth. -/
def IsSmoothCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d p : ℕ)
    (v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member D) : Prop :=
  (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v ∧
    (∀ i, ExtSimplex.IsSmooth fun s ↦ (v s).1 i) ∧
    IsSmoothFamilyOn d (coordGraph fun s ↦ (v s).2) univ

/-- Smooth families with cuts pull back along affine maps of extended simplices. -/
theorem IsSmoothCuts.comp {l' : ℕ} {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member D}
    (hv : IsSmoothCuts D d p v) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsSmoothCuts D d p (v ∘ ExtSimplex.map f) := by
  refine ⟨(cutsClass _ _ p).comp hv.1 ⟨_, ExtSimplex.continuous_map f⟩, fun i ↦ ?_, ?_⟩
  · obtain ⟨G, hG, hGv⟩ := hv.2.1 i
    exact ⟨G ∘ ExtSimplex.pushforward f, hG.comp (ExtSimplex.pushforward f).contDiff,
      fun s ↦ hGv (ExtSimplex.map f s)⟩
  · exact (IsSmoothLongFamily.comp (B := ∅)
      ⟨isMember_longClass_empty_iff.2 hv.1.2.2.2, hv.2.2⟩ f).2

/-- A continuous family of long manifolds with cuts, smooth on some faces, deforms to a smooth
one, keeping it over the hyperplanes of these faces. -/
theorem exists_cutsSmoothing (F : Finset (Fin (l + 1)))
    {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member D}
    (hv : (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v)
    (hF : ∀ j ∈ F, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ range f →
      IsSmoothCuts D d p (v ∘ ExtSimplex.map f)) :
    ∃ W : ExtSimplex l × I → (Fin (p + 1) → ℝ) × Member D,
      (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember W ∧ (∀ s, W (s, 0) = v s) ∧
      IsSmoothCuts D d p (fun s ↦ W (s, 1)) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  classical
  obtain ⟨hcont, hopen, hmono, hfam⟩ := hv
  have hcut : ∀ i, Continuous fun s ↦ (v s).1 i := fun i ↦ (continuous_apply i).comp hcont
  have : PreconnectedSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).symm.surjective.denseRange.preconnectedSpace
      (ExtSimplex.chart l).symm.continuous
  have : LocallyCompactSpace (ExtSimplex l) :=
    (ExtSimplex.chart l).isClosedEmbedding.locallyCompactSpace
  let s₀ : ExtSimplex l := ExtSimplex.vertex 0
  -- equal cuts are equal everywhere, others differ everywhere
  have heq : ∀ i j, (v s₀).1 i = (v s₀).1 j → ∀ s, (v s).1 i = (v s).1 j := fun i j h ↦
    eq_univ_iff_forall.1 ((isClopen_iff.1 ⟨isClosed_eq (hcut i) (hcut j), hopen i j⟩).resolve_left
      (Set.nonempty_iff_ne_empty.1 ⟨s₀, h⟩))
  have hlt : ∀ i j, (v s₀).1 i < (v s₀).1 j → ∀ s, (v s).1 i < (v s).1 j := fun i j h s ↦ by
    have hij : i ≤ j := le_of_not_gt fun hji ↦ ((hmono s₀).1 hji.le).not_gt h
    refine lt_of_le_of_ne ((hmono s).1 hij) fun he ↦ ?_
    exact h.ne (eq_univ_iff_forall.1 ((isClopen_iff.1
      ⟨isClosed_eq (hcut i) (hcut j), hopen i j⟩).resolve_left
        (Set.nonempty_iff_ne_empty.1 ⟨s, he⟩)) s₀)
  let rep : Fin (p + 1) → Fin (p + 1) := fun i ↦
    ({j | (v s₀).1 j = (v s₀).1 i} : Finset _).min' ⟨i, by simp⟩
  have hrep : ∀ i, (v s₀).1 (rep i) = (v s₀).1 i := fun i ↦
    (Finset.mem_filter.1 (({j | (v s₀).1 j = (v s₀).1 i} : Finset _).min'_mem _)).2
  have hrep' : ∀ i s, (v s).1 (rep i) = (v s).1 i := fun i ↦ heq _ _ (hrep i)
  have hrepeq : ∀ i j, (v s₀).1 i = (v s₀).1 j → rep i = rep j := fun i j h ↦ by
    simp only [rep, h]
  -- smooth the cuts, keeping them regular and in order
  let P : Set (ExtSimplex l × (Fin (p + 1) → ℝ)) :=
    {x | (∀ i, HasRegularLevel (x.2 (rep i)) (v x.1).2) ∧
      ∀ i j, (v s₀).1 i < (v s₀).1 j → x.2 (rep i) < x.2 (rep j)}
  have hP : IsOpen P := by
    refine IsOpen.inter (s := {x | ∀ i, HasRegularLevel (x.2 (rep i)) (v x.1).2})
      (t := {x : ExtSimplex l × (Fin (p + 1) → ℝ) |
        ∀ i j, (v s₀).1 i < (v s₀).1 j → x.2 (rep i) < x.2 (rep j)}) ?_ ?_
    · rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      show IsOpen ((fun x : ExtSimplex l × (Fin (p + 1) → ℝ) ↦ (x.1, x.2 (rep i))) ⁻¹'
        {x : ExtSimplex l × ℝ | HasRegularLevel x.2 (v x.1).2})
      exact (isOpen_setOf_isRegularAt hfam).preimage
        (continuous_fst.prodMk ((continuous_apply (rep i)).comp continuous_snd))
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    by_cases h : (v s₀).1 i < (v s₀).1 j
    · simpa [h] using isOpen_lt (f := fun x : ExtSimplex l × (Fin (p + 1) → ℝ) ↦ x.2 (rep i))
        ((continuous_apply (rep i)).comp continuous_snd)
        ((continuous_apply (rep j)).comp continuous_snd)
    · simp [h]
  have haP : ∀ s, (s, (v s).1) ∈ P := fun s ↦
    ⟨fun i ↦ (hmono s).2 _, fun i j h ↦ hlt _ _ (by rwa [hrep, hrep]) s⟩
  obtain ⟨a, ha, haF, hseg⟩ := exists_smooth_approximation_faces F hcont
    (fun j hj γ hγ hγj ↦ contDiff_pi.2 fun i ↦ by
      rcases l with _ | l
      · exact absurd ((γ 0).2.symm.trans ((Fin.sum_univ_one _).trans
          (Fin.fin_one_eq_zero j ▸ hγj 0))) one_ne_zero
      have h := (hF j hj l (Fin.succAboveOrderEmb j).toOrderHom
        fun ⟨k, hk⟩ ↦ Fin.succAbove_ne j k hk).2.1 i
      choose γ' h1 h2 using fun x ↦ ExtSimplex.exists_map_eq
        (f := ⇑(Fin.succAboveOrderEmb j).toOrderHom) (Fin.succAboveOrderEmb j).injective (γ x)
        fun k hk ↦ by
          obtain rfl : k = j := by
            by_contra h
            exact hk (Fin.exists_succAbove_eq h)
          exact hγj x
      have hγ' : ContDiff ℝ ∞ fun x ↦ (γ' x).1 := by
        simp only [h2]
        exact contDiff_pi.2 fun k ↦ (contDiff_apply ℝ ℝ _).comp hγ
      convert h.contDiff_comp hγ' using 1
      funext x
      exact congrArg (fun s ↦ (v s).1 i) (h1 x).symm)
    hP haP
  have hac : Continuous a := continuous_of_isSmooth ha
  have ha1 : ∀ s, (s, a s) ∈ P := fun s ↦ by
    simpa using hseg s 1 (right_mem_Icc.2 zero_le_one)
  -- smooth the family, keeping it regular at the smooth cuts
  let B : Set (ExtSimplex l × ℝ) := ⋃ i, {x | x.2 = a x.1 (rep i)}
  have hB : IsClosed B := isClosed_iUnion_of_finite fun i ↦
    isClosed_eq continuous_snd ((continuous_apply _).comp (hac.comp continuous_fst))
  obtain ⟨W, hW, hW0, hW1, hWreg, hWfix⟩ := exists_longSmoothing F hB hfam
    (fun s e he (hx : (s, e 0) ∈ B) ↦ by
      obtain ⟨i, hi : e 0 = a s (rep i)⟩ := mem_iUnion.1 hx
      exact (ha1 s).1 i e he hi)
    fun j hj m f hf ↦
      ⟨isMember_longClass_empty_iff.2 (hF j hj m f hf).1.2.2.2, (hF j hj m f hf).2.2⟩
  let t₁ : I → I := fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let t₂ : I → I := fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have ht₁ : Continuous t₁ := continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have ht₂ : Continuous t₂ := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have ht₁₁ : t₁ 1 = 1 := projIcc_of_right_le _ (by norm_num)
  have ht₂₁ : t₂ 1 = 1 := projIcc_of_right_le _ (by norm_num)
  have ht : ∀ t, t₂ t = 0 ∨ t₁ t = 1 := fun t ↦ by
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · exact Or.inl (projIcc_of_le_left _ (by linarith))
    · exact Or.inr (projIcc_of_right_le _ h)
  let A : ExtSimplex l × I → Fin (p + 1) → ℝ := fun q i ↦
    (v q.1).1 (rep i) + (t₁ q.2 : ℝ) • (a q.1 (rep i) - (v q.1).1 (rep i))
  have hA : Continuous A := continuous_pi fun i ↦
    ((hcut _).comp continuous_fst).add ((continuous_subtype_val.comp (ht₁.comp continuous_snd)).smul
      (((continuous_apply _).comp (hac.comp continuous_fst)).sub ((hcut _).comp continuous_fst)))
  have hAP : ∀ q : ExtSimplex l × I,
      (q.1, (v q.1).1 + (t₁ q.2 : ℝ) • (a q.1 - (v q.1).1)) ∈ P :=
    fun q ↦ hseg q.1 _ (t₁ q.2).2
  have hAlt : ∀ q i j, (v s₀).1 i < (v s₀).1 j → A q i < A q j := fun q i j h ↦ (hAP q).2 i j h
  have hAeq : ∀ q i j, (v s₀).1 i = (v s₀).1 j → A q i = A q j := fun q i j h ↦ by
    simp only [A, hrepeq i j h]
  have hAW : (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember
      fun q : ExtSimplex l × I ↦ (A q, W (q.1, t₂ q.2)) := by
    refine ⟨hA, fun i j ↦ ?_, fun q ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩,
      (confinedClass D d 1).comp hW ⟨fun q : ExtSimplex l × I ↦ (q.1, t₂ q.2),
        continuous_fst.prodMk (ht₂.comp continuous_snd)⟩⟩
    · rcases lt_trichotomy ((v s₀).1 i) ((v s₀).1 j) with h | h | h
      · convert isOpen_empty using 1
        exact eq_empty_of_forall_notMem fun q hq ↦ (hAlt q i j h).ne hq
      · convert isOpen_univ using 1
        exact eq_univ_of_forall fun q ↦ hAeq q i j h
      · convert isOpen_empty using 1
        exact eq_empty_of_forall_notMem fun q hq ↦ (hAlt q j i h).ne' hq
    · rcases ((hmono s₀).1 hij).lt_or_eq with h | h
      · exact (hAlt q i j h).le
      · exact (hAeq q i j h).le
    · rcases ht q.2 with h | h
      · show HasRegularLevel _ (W (q.1, t₂ q.2))
        rw [h, hW0]
        exact (hAP q).1 i
      · intro e he (hx : e 0 = A q i)
        refine hWreg (q.1, t₂ q.2) e he (mem_iUnion.2 ⟨i, hx.trans ?_⟩)
        show (v q.1).1 (rep i) + (t₁ q.2 : ℝ) • (a q.1 (rep i) - (v q.1).1 (rep i)) = _
        simp [h]
  let c₁ : C(ExtSimplex l, ExtSimplex l × I) :=
    ⟨fun s ↦ (s, 1), continuous_id.prodMk continuous_const⟩
  refine ⟨_, hAW, fun s ↦ ?_, ⟨(cutsClass _ _ p).comp hAW c₁, fun i ↦ ?_, ?_⟩,
    fun j hj s t hs ↦ ?_⟩
  · show (A (s, 0), W (s, t₂ 0)) = v s
    rw [show t₂ 0 = 0 from projIcc_of_le_left _ (by norm_num), hW0]
    refine Prod.ext (funext fun i ↦ ?_) rfl
    show (v s).1 (rep i) + (t₁ 0 : ℝ) • _ = (v s).1 i
    simp [t₁, hrep']
  · obtain ⟨G, hG, hGa⟩ := ha
    refine ⟨fun x ↦ G x (rep i), (contDiff_apply ℝ ℝ _).comp hG, fun s ↦ ?_⟩
    show G s.1 (rep i) = A (s, 1) i
    simp [A, ht₁₁, hGa]
  · show IsSmoothFamilyOn d (coordGraph fun s ↦ W (s, t₂ 1)) univ
    rw [ht₂₁]
    exact hW1.2
  · refine Prod.ext (funext fun i ↦ ?_) (hWfix j hj s _ hs)
    show (v s).1 (rep i) + (t₁ t : ℝ) • (a s (rep i) - (v s).1 (rep i)) = (v s).1 i
    simp [haF j hj s hs, hrep']

/-- Long manifolds with chains of cuts form a model of smooth and continuous families. -/
def cutsModel (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d p : ℕ) : FamilyModel where
  Member := (Fin (p + 1) → ℝ) × Member D
  IsFamily v := (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v
  isFamily_comp hv φ := (cutsClass _ _ p).comp hv φ
  isFamily_glue C hC hcov hv := (cutsClass _ _ p).glue C hC hcov hv
  IsSmooth v := IsSmoothCuts D d p v
  isFamily_of_isSmooth hv := hv.1
  isSmooth_comp hv f := hv.comp f
  IsRoomy _ := True
  isRoomy_comp _ _ := trivial
  isRoomy_glue _ _ _ _ := trivial
  shrink _ μ := μ
  shrink_zero _ := rfl
  isFamily_shrink hv _ := hv
  isSmooth_shrink hv _ := hv
  isRoomy_shrink_one _ := trivial
  isRoomy_shrink _ _ _ := trivial
  exists_smoothing F hv _ hF := by
    obtain ⟨W, hW, h0, h1, hW'⟩ := exists_cutsSmoothing F hv hF
    exact ⟨W, hW, h0, h1, trivial, hW'⟩

/-- The simplicial space of smooth families of long manifolds with chains of smooth cuts. -/
def smoothCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj p := (cutsModel D d p.unop.len).smooth
  map θ :=
    { app := fun _ ↦ ↾fun v ↦ ⟨fun s ↦ ((v.1 s).1 ∘ θ.unop.toOrderHom, (v.1 s).2),
        ⟨continuous_pi fun i ↦ (continuous_apply (θ.unop.toOrderHom i)).comp v.2.1.1,
          fun _ _ ↦ v.2.1.2.1 _ _,
          fun s ↦ ⟨(v.2.1.2.2.1 s).1.comp θ.unop.toOrderHom.monotone,
            fun _ ↦ (v.2.1.2.2.1 s).2 _⟩, v.2.1.2.2.2⟩,
        fun _ ↦ v.2.2.1 _, v.2.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction to topological simplices of smooth families with cuts. -/
def restrictCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))) (d : ℕ) :
    smoothCuts D d ⟶ cutsSpaces (confinedClass D d 1) HasRegularLevel where
  app p := (cutsModel D d p.unop.len).restrict
  naturality _ _ _ := rfl

/-- In each degree smooth families with cuts model the continuous ones. -/
theorem isWeakEquivalence_restrictCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1))))
    (d : ℕ) (p : SimplexCategoryᵒᵖ) : Canon.IsWeakEquivalence ((restrictCuts D d).app p) :=
  (cutsModel D d p.unop.len).isWeakEquivalence_restrict

/-- **Smooth families with chains of smooth regular cuts model all long manifolds.** -/
theorem isWeakEquivalence_forgetSmoothCuts (D : FieldKind (EuclideanSpace ℝ (Fin (r + 1))))
    (d : ℕ) : Canon.IsWeakEquivalence
      (diag.map (restrictCuts D d) ≫ forgetCuts (confinedClass D d 1) HasRegularLevel) :=
  ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_diag_map _ fun p ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_restrictCuts D d p))).comp
      (isWeakEquivalence_forgetCuts_confined D d)

end CobordismProgram.CutsResolution
