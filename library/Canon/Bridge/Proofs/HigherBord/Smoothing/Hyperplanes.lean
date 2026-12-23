import Canon.Bridge.Proofs.HigherBord.Comparison.Retraction
import Canon.Bridge.Proofs.HigherBord.Smoothing.Approximation

/-!
# Smoothness relative to face hyperplanes

An extended simplex is charted by its coordinates other than the zeroth.  A map which is jointly
smooth on some face hyperplanes is smooth relative to their union: near a point of the union the
retractions onto the intersections of the hyperplanes through it combine, by inclusion and
exclusion, to the identity on the union.  So a function which is smooth on these hyperplanes has
smooth approximations equal to it there.

## Main definitions

* `HigherBord.ExtSimplex.chart`: the chart.
* `HigherBord.faceUnion`: the union of some face hyperplanes in the chart.

## Main results

* `HigherBord.isRelSmooth_faceUnion`
* `HigherBord.exists_smooth_approximation_faces`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {l : ℕ}

/-- The coordinates other than the zeroth chart the extended simplex. -/
noncomputable def ExtSimplex.chart (l : ℕ) : ExtSimplex l ≃ₜ (Fin l → ℝ) where
  toFun s i := s.1 i.succ
  invFun v := ⟨Fin.cons (1 - ∑ i, v i) v, by simp [Fin.sum_univ_succ]⟩
  left_inv s := ExtSimplex.ext <| funext <| Fin.cases (by
    have h := s.2
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero]
    linarith) fun i ↦ by simp
  right_inv v := funext fun i ↦ by simp
  continuous_toFun := continuous_pi fun i ↦ (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi <| Fin.cases
    (by simp only [Fin.cons_zero]; fun_prop)
    fun i ↦ by simpa using continuous_apply i) _

/-- The inverse of the chart is smooth. -/
theorem ExtSimplex.contDiff_chart_symm :
    ContDiff ℝ ∞ fun v : Fin l → ℝ ↦ ((chart l).symm v).1 :=
  contDiff_pi.2 <| Fin.cases
    (by simpa [chart] using contDiff_const.sub (ContDiff.sum fun i _ ↦ contDiff_apply ℝ ℝ i))
    fun i ↦ by simpa [chart] using contDiff_apply ℝ ℝ i

/-- A smooth function on an extended simplex is smooth along a smooth map into it. -/
theorem ExtSimplex.IsSmooth.contDiff_comp {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ExtSimplex l → F} (hg : IsSmooth g)
    {γ : X → ExtSimplex l} (hγ : ContDiff ℝ ∞ fun x ↦ (γ x).1) : ContDiff ℝ ∞ (g ∘ γ) := by
  obtain ⟨G, hG, hGg⟩ := hg
  rw [show g ∘ γ = fun x ↦ G (γ x).1 from funext fun x ↦ (hGg (γ x)).symm]
  exact hG.comp hγ

/-- The union of the face hyperplanes opposite to some vertices, in the chart. -/
def faceUnion (F : Finset (Fin (l + 1))) : Set (Fin l → ℝ) :=
  {v | ∃ j ∈ F, ((ExtSimplex.chart l).symm v).1 j = 0}

theorem isClosed_faceUnion (F : Finset (Fin (l + 1))) : IsClosed (faceUnion F) := by
  rw [show faceUnion F = ⋃ j ∈ F, {v | ((ExtSimplex.chart l).symm v).1 j = 0} by
    ext v
    simp [faceUnion]]
  exact F.finite_toSet.isClosed_biUnion fun j _ ↦ isClosed_eq
    ((continuous_apply j).comp (continuous_subtype_val.comp (ExtSimplex.chart l).symm.continuous))
    continuous_const

/-- The retraction onto the intersection of the hyperplanes opposite to the vertices in `J`,
along the directions towards the vertex `k`. -/
noncomputable def faceProjection (J : Finset (Fin (l + 1))) (k : Fin (l + 1))
    (s : ExtSimplex l) : ExtSimplex l :=
  ⟨fun i ↦ (if i ∈ J then 0 else s.1 i) + if i = k then ∑ j ∈ J, s.1 j else 0, by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _),
      Finset.sum_ite, Finset.sum_const_zero, zero_add,
      show (Finset.univ.filter fun i ↦ i ∉ J) = Jᶜ by ext; simp, Finset.sum_compl_add_sum]
    exact s.2⟩

theorem faceProjection_apply_mem {J : Finset (Fin (l + 1))} {k : Fin (l + 1)} (hk : k ∉ J)
    (s : ExtSimplex l) {j : Fin (l + 1)} (hj : j ∈ J) : (faceProjection J k s).1 j = 0 := by
  show (if j ∈ J then (0 : ℝ) else s.1 j) + (if j = k then _ else 0) = 0
  rw [if_pos hj, if_neg (fun h : j = k ↦ hk (h ▸ hj)), add_zero]

theorem contDiff_faceProjection {J : Finset (Fin (l + 1))} {k : Fin (l + 1)} :
    ContDiff ℝ ∞ fun v : Fin l → ℝ ↦
      (faceProjection J k ((ExtSimplex.chart l).symm v)).1 := by
  refine contDiff_pi.2 fun i ↦ ?_
  have h : ∀ j, ContDiff ℝ ∞ fun v : Fin l → ℝ ↦ ((ExtSimplex.chart l).symm v).1 j := fun j ↦
    (contDiff_apply ℝ ℝ j).comp ExtSimplex.contDiff_chart_symm
  show ContDiff ℝ ∞ fun v : Fin l → ℝ ↦
    (if i ∈ J then (0 : ℝ) else ((ExtSimplex.chart l).symm v).1 i) +
      if i = k then ∑ j ∈ J, ((ExtSimplex.chart l).symm v).1 j else 0
  refine ContDiff.add ?_ ?_
  · split_ifs
    · exact contDiff_const
    · exact h i
  · split_ifs
    · exact ContDiff.sum fun j _ ↦ h j
    · exact contDiff_const

/-- Adding a vertex whose coordinate vanishes does not change a retraction. -/
theorem faceProjection_insert {J : Finset (Fin (l + 1))} {k j : Fin (l + 1)}
    (hk : k ∉ insert j J) {s : ExtSimplex l} (hj : s.1 j = 0) :
    faceProjection (insert j J) k s = faceProjection J k s := by
  by_cases hjJ : j ∈ J
  · simp [Finset.insert_eq_of_mem hjJ]
  refine ExtSimplex.ext (funext fun i ↦ congrArg₂ (· + ·) ?_ ?_)
  · by_cases hi : i = j
    · subst hi
      simp [hjJ, hj]
    · simp [hi]
  · rw [Finset.sum_insert hjJ, hj, zero_add]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [FiniteDimensional ℝ E] in
/-- A map which is jointly smooth along smooth maps into some face hyperplanes is smooth relative
to their union. -/
theorem isRelSmooth_faceUnion (F : Finset (Fin (l + 1))) {g : E × (Fin l → ℝ) → X}
    {W : Set (E × (Fin l → ℝ))}
    (hg : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) →
      ContDiffOn ℝ ∞ (fun x : E × (Fin l → ℝ) ↦ g (x.1, ExtSimplex.chart l (γ x.2)))
        ((fun x : E × (Fin l → ℝ) ↦ (x.1, ExtSimplex.chart l (γ x.2))) ⁻¹' W)) :
    IsRelSmooth g W (faceUnion F) := by
  classical
  intro v₀ ⟨j₀, hj₀F, hj₀⟩
  set s₀ := (ExtSimplex.chart l).symm v₀ with hs₀
  obtain ⟨k, hk⟩ : ∃ k, s₀.1 k ≠ 0 := by
    by_contra h
    exact one_ne_zero (s₀.2.symm.trans (Finset.sum_eq_zero fun i _ ↦
      not_not.1 fun hi ↦ h ⟨i, hi⟩))
  let J₀ : Finset (Fin (l + 1)) := F.filter fun j ↦ s₀.1 j = 0
  have hkJ₀ : k ∉ J₀ := fun h ↦ hk (Finset.mem_filter.1 h).2
  let S : Finset (Finset (Fin (l + 1))) := J₀.powerset.erase ∅
  let e : Fin S.card ≃ {J // J ∈ S} := S.equivFin.symm
  have hkS : ∀ J : {J // J ∈ S}, k ∉ J.1 := fun J h ↦
    hkJ₀ (Finset.mem_powerset.1 (Finset.mem_erase.1 J.2).2 h)
  let ψ : Fin S.card → (Fin l → ℝ) → Fin l → ℝ := fun i v ↦
    ExtSimplex.chart l (faceProjection (e i).1 k ((ExtSimplex.chart l).symm v))
  let c : Fin S.card → ℝ := fun i ↦ (-1) ^ ((e i).1.card + 1)
  -- an alternating sum over the non-empty subsets
  have halt : ∀ (A : Type) [AddCommGroup A] [Module ℝ A] (f : Finset (Fin (l + 1)) → A)
      (j : Fin (l + 1)), j ∈ J₀ → (∀ J ⊆ J₀.erase j, f (insert j J) = f J) →
      ∑ i, c i • f (e i).1 = f ∅ := by
    intro A _ _ f j hj hf
    have h1 : ∑ i, c i • f (e i).1 = ∑ J ∈ S, ((-1 : ℝ) ^ (J.card + 1)) • f J :=
      (Equiv.sum_comp e fun J ↦ ((-1 : ℝ) ^ (J.1.card + 1)) • f J.1).trans (Finset.sum_attach S
        fun J ↦ ((-1 : ℝ) ^ (J.card + 1)) • f J)
    have h2 : ∑ J ∈ J₀.powerset, ((-1 : ℝ) ^ (J.card + 1)) • f J = 0 := by
      rw [← Finset.insert_erase hj, Finset.sum_powerset_insert (Finset.notMem_erase j J₀),
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJ' := Finset.mem_powerset.1 hJ
      rw [hf J hJ', Finset.card_insert_of_notMem fun h ↦ Finset.notMem_erase j J₀ (hJ' h),
        ← add_smul, pow_succ (-1 : ℝ) (J.card + 1), mul_neg_one, add_neg_cancel, zero_smul]
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset J₀)] at h2
    simp only [Finset.card_empty, zero_add, pow_one, neg_smul, one_smul] at h2
    rw [h1]
    exact (neg_add_eq_zero.1 h2).symm
  have hc : ∑ i, c i = 1 := by
    simpa using halt ℝ (fun _ ↦ (1 : ℝ)) j₀ (Finset.mem_filter.2 ⟨hj₀F, hj₀⟩) fun _ _ ↦ rfl
  let O : Set (Fin l → ℝ) :=
    {v | ∀ i, s₀.1 i ≠ 0 → ((ExtSimplex.chart l).symm v).1 i ≠ 0}
  refine ⟨S.card, c, ψ, O, ?_, fun i hi ↦ hi, hc, fun i ↦ ⟨?_, ?_, ?_⟩, fun v hv x hx ↦ ?_⟩
  · simp only [O, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun
      ((continuous_apply i).comp
        (continuous_subtype_val.comp (ExtSimplex.chart l).symm.continuous)) continuous_const
  · show ExtSimplex.chart l _ = v₀
    conv_rhs => rw [← (ExtSimplex.chart l).apply_symm_apply v₀]
    refine congrArg _ (ExtSimplex.ext (funext fun i' ↦ ?_))
    have hzero : ∀ j ∈ (e i).1, s₀.1 j = 0 := fun j hj ↦ (Finset.mem_filter.1
      (Finset.mem_powerset.1 (Finset.mem_erase.1 (e i).2).2 hj)).2
    show (if i' ∈ (e i).1 then (0 : ℝ) else s₀.1 i') +
      (if i' = k then ∑ j ∈ (e i).1, s₀.1 j else 0) = s₀.1 i'
    rw [Finset.sum_eq_zero hzero, ite_self, add_zero]
    split_ifs with h
    · exact (hzero i' h).symm
    · rfl
  · exact (ExtSimplex.chart l).continuous.comp
      (Continuous.subtype_mk contDiff_faceProjection.continuous _)
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 (e i).2).1
    exact hg j (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_erase.1 (e i).2).2 hj)).1
      (fun v ↦ faceProjection (e i).1 k ((ExtSimplex.chart l).symm v))
      contDiff_faceProjection fun v ↦ faceProjection_apply_mem (hkS (e i)) _ hj
  · obtain ⟨hvO, j, hjF, hj⟩ := hv
    have hjJ₀ : j ∈ J₀ := Finset.mem_filter.2 ⟨hjF, not_not.1 fun h ↦ hvO j h hj⟩
    let f : Finset (Fin (l + 1)) → X := fun J ↦ if hJ : k ∉ J then
      g (x, ExtSimplex.chart l (faceProjection J k ((ExtSimplex.chart l).symm v))) else 0
    have hf : ∀ i, g (x, ψ i v) = f (e i).1 := fun i ↦ by
      simp only [f, dif_pos (hkS (e i))]
      rfl
    simp only [hf]
    rw [halt X f j hjJ₀ fun J hJ ↦ ?_]
    · simp only [f, Finset.notMem_empty, not_false_iff, dif_pos]
      congr 2
      conv_rhs => rw [← (ExtSimplex.chart l).apply_symm_apply v]
      refine congrArg _ (ExtSimplex.ext (funext fun i' ↦ ?_))
      show (if i' ∈ (∅ : Finset _) then (0 : ℝ) else _) +
        (if i' = k then ∑ j ∈ (∅ : Finset (Fin (l + 1))), _ else 0) = _
      simp
    · have hk1 : k ∉ J := fun h ↦ hkJ₀ (Finset.erase_subset _ _ (hJ h))
      have hk2 : k ∉ insert j J := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h ↦ hkJ₀ (h ▸ hjJ₀), hk1⟩
      simp only [f, dif_pos hk1, dif_pos hk2]
      rw [faceProjection_insert hk2 hj]

/-- A continuous function on an extended simplex which is smooth on some face hyperplanes has a
smooth approximation equal to it there, along the segment to which an open condition holds. -/
theorem exists_smooth_approximation_faces (F : Finset (Fin (l + 1))) {f : ExtSimplex l → X}
    (hf : Continuous f)
    (hfF : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) → ContDiff ℝ ∞ (f ∘ γ))
    {P : Set (ExtSimplex l × X)} (hP : IsOpen P) (hfP : ∀ s, (s, f s) ∈ P) :
    ∃ f' : ExtSimplex l → X, ExtSimplex.IsSmooth f' ∧
      (∀ j ∈ F, ∀ s, s.1 j = 0 → f' s = f s) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, (s, f s + t • (f' s - f s)) ∈ P := by
  let E₀ := Fin 0 → ℝ
  let g : E₀ × (Fin l → ℝ) → X := fun x ↦ f ((ExtSimplex.chart l).symm x.2)
  have hg : IsSmoothAlongFibres g univ := by
    refine IsSmoothAlongFibres.congr
      (IsSmoothAlongFibres.of_contDiff_param (F := X) (g := fun x : E₀ × X ↦ x.2) contDiff_snd
        (hf.comp (ExtSimplex.chart l).symm.continuous) univ) isOpen_univ fun _ _ ↦ rfl
  have hrel : IsRelSmooth g univ (faceUnion F) := isRelSmooth_faceUnion F fun j hj γ hγ hγj ↦ by
    rw [preimage_univ, contDiffOn_univ]
    have h := (hfF j hj γ hγ hγj).comp (contDiff_snd (𝕜 := ℝ) (E := E₀) (F := Fin l → ℝ))
    convert h using 1
    funext x
    simp [g]
  let Ω : Set ((E₀ × (Fin l → ℝ)) × (X × (E₀ →L[ℝ] X) × (E₀ →L[ℝ] E₀ →L[ℝ] X))) :=
    {p | ((ExtSimplex.chart l).symm p.1.2, p.2.1) ∈ P}
  have hΩ : IsOpen Ω := hP.preimage
    (((ExtSimplex.chart l).symm.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_fst.comp continuous_snd))
  obtain ⟨g', hg', heq, hseg⟩ := exists_smoothApproximation isOpen_univ hg (isClosed_faceUnion F)
    hrel hΩ fun q _ ↦ hfP _
  refine ⟨fun s ↦ g' (0, ExtSimplex.chart l s), ⟨fun x ↦ g' (0, fun i ↦ x i.succ), ?_,
    fun s ↦ rfl⟩, fun j hj s hs ↦ ?_, fun s t ht ↦ ?_⟩
  · exact (contDiffOn_univ.1 hg').comp
      (contDiff_const.prodMk (contDiff_pi.2 fun i ↦ contDiff_apply ℝ ℝ i.succ))
  · refine (heq (x := ((0 : E₀), ExtSimplex.chart l s)) ⟨trivial, j, hj, ?_⟩).trans ?_
    · rw [Homeomorph.symm_apply_apply]
      exact hs
    · show f _ = f s
      rw [Homeomorph.symm_apply_apply]
  · have := hseg ((0 : E₀), ExtSimplex.chart l s) trivial t ht
    simpa [Ω, g, fibreJet] using this

end HigherBord
