import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Cell
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Smash
import Canon.Lemmas.FoundationalLemmas.GeneratedSpectrum

/-!
# Operations on the points of the wedge of the powers of a spectrum

For `c ∈ C(k)` and points `(cᵢ; xᵢ₁, …) + wᵢ`, `i = 1, …, k`, of the wedge `⋁ C(n) ⋉ X^(n) / Σₙ`
there is the point `(c(c₁, …, cₖ); x₁₁, …) + c(w₁, …, wₖ)`.

## Main definitions

* `ComplementaryLemmas.Wedge.Cell.comp`: this point.

## Main statements

* `ComplementaryLemmas.Wedge.Cell.Shift.comp`: it is compatible with the structure maps.
-/

universe u

open CoordinateFree FoundationalLemmas
open ComplementaryLemmas.FunctionSpectrum (apply_mem_imageLevel imageLevel_mono mem_piLevel)
open CoordinateFree.IndexingSet (imageLevel piLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.Wedge

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {C : OperadOverL.{u, u} U}
  {X : Spectrum.{u, u} (allLevels U)} {k : ℕ}

/-- `(a₁₁, …)` for the families `aᵢ`. -/
def flatten {A : Type*} {js : Fin k → ℕ} (a : ∀ i, Fin (js i) → A) (m : Fin (∑ i, js i)) : A :=
  a (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2

theorem flatten_apply {A : Type*} {js : Fin k → ℕ} (a : ∀ i, Fin (js i) → A) (i : Fin k)
    (l : Fin (js i)) : flatten a (finSigmaFinEquiv ⟨i, l⟩) = a i l :=
  congrArg (fun s : Σ i, Fin (js i) => a s.1 s.2) (finSigmaFinEquiv.symm_apply_apply ⟨i, l⟩)

theorem aug_comp_flatten {js : Fin k → ℕ} (c : C.ops k) (d : ∀ i, C.ops (js i))
    (a : ∀ i, Fin (js i) → U) : C.aug _ (C.comp js c d) (toLp 2 (flatten a)) =
      C.aug k c (toLp 2 fun i => C.aug _ (d i) (toLp 2 (a i))) := by
  rw [C.aug_comp]
  refine congrArg (C.aug k c) (PiLp.ext fun i => congrArg (C.aug _ (d i)) (PiLp.ext fun l => ?_))
  exact flatten_apply a i l

theorem imageLevel_comp {js : Fin k → ℕ} (c : C.ops k) (d : ∀ i, C.ops (js i))
    (V : ∀ i, Fin (js i) → allLevels U) : imageLevel (C.aug _ (C.comp js c d)) (flatten V) =
      imageLevel (C.aug k c) fun i => imageLevel (C.aug _ (d i)) (V i) :=
  (LevelPoint.mapIsometry_comp (C.aug_comp js c d) (flatten V)).trans <| congrArg
    (imageLevel (C.aug k c)) <| funext fun i => congrArg (imageLevel (C.aug _ (d i))) <|
      funext fun l => flatten_apply V i l

/-- `(c(c₁, …, cₖ); x₁₁, …)` for `(cᵢ; xᵢ₁, …)`. -/
def Word.comp (c : C.ops k) (g : Fin k → Word C X) : Word C X :=
  ⟨∑ i, (g i).1, C.comp _ c fun i => (g i).2.1, flatten fun i => (g i).2.2⟩

theorem Word.level_comp (c : C.ops k) (g : Fin k → Word C X) :
    (Word.comp c g).level = imageLevel (C.aug k c) fun i => (g i).level :=
  imageLevel_comp c _ fun i l => ((g i).2.2 l).1

/-- The point `(c(c₁, …, cₖ); x₁₁, …) + c(w₁, …, wₖ)` for points `(cᵢ; xᵢ₁, …) + wᵢ`. -/
def Cell.comp (c : C.ops k) (g : Fin k → Cell C X) : Cell C X where
  word := .comp c fun i => (g i).word
  level := imageLevel (C.aug k c) fun i => (g i).level
  le := by
    rw [Word.level_comp]
    exact imageLevel_mono _ fun i => (g i).le
  vec := ⟨C.aug k c (toLp 2 fun i => ((g i).vec : U)), by
    rw [Word.level_comp]
    exact apply_mem_imageLevel _ fun i => (g i).vec.2⟩

theorem Cell.isBase_comp (c : C.ops k) {g : Fin k → Cell C X} {i : Fin k} (h : (g i).IsBase) :
    (Cell.comp c g).IsBase := by
  obtain ⟨l, hl⟩ := h
  refine ⟨finSigmaFinEquiv ⟨i, l⟩, ?_⟩
  have : (Cell.comp c g).word.2.2 (finSigmaFinEquiv ⟨i, l⟩) = (g i).word.2.2 l :=
    flatten_apply (fun i => (g i).word.2.2) i l
  rw [this, hl]

theorem Cell.Shift.comp (c : C.ops k) {g g' : Fin k → Cell C X} {e : Fin k → U}
    (h : ∀ i, (g i).Shift (e i) (g' i)) :
    (Cell.comp c g).Shift (C.aug k c (toLp 2 e)) (Cell.comp c g') where
  le := imageLevel_mono _ fun i => (h i).le
  mem := apply_mem_imageLevel _ fun i => (h i).mem
  word := by
    choose σ x a hx hv hw using fun i => (h i).word
    refine ⟨finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight σ).trans finSigmaFinEquiv),
      flatten x, flatten a, fun m => hx _ _, ?_, ?_⟩
    · have e₁ : C.aug _ (C.comp _ c fun i => (g i).word.2.1) (toLp 2 (flatten a)) =
        C.aug k c (toLp 2 fun i => C.aug _ (g i).word.2.1 (toLp 2 (a i))) := aug_comp_flatten c _ a
      refine Eq.trans ?_ (congrArg (· + C.aug k c (toLp 2 fun i => ((g' i).vec : U))) e₁.symm)
      refine ((C.aug k c).toLinearIsometry.map_add _ _).symm.trans
        (Eq.trans ?_ ((C.aug k c).toLinearIsometry.map_add _ _))
      exact congrArg (C.aug k c) (PiLp.ext hv)
    · have e₁ : (Cell.comp c g').word = Word.comp c fun i => ⟨(g i).word.1,
        C.act (g i).word.2.1 (σ i), fun l => x i (σ i l)⟩ := congrArg (Word.comp c) (funext hw)
      refine e₁.trans (congrArg (Sigma.mk _) (Prod.ext ?_ (funext fun m => ?_)))
      · exact C.comp_relabel_right _ _ (fun i => (σ i).symm) c fun i => (g i).word.2.1
      · exact (flatten_apply x _ _).symm

section Family

variable {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P] (c : C(P, C.ops k))
  (χ : Fin k → Chart C X) {S : allLevels U}
  (hS : ∀ p, (imageLevel (C.aug k (c p)) fun i => (χ i).level).1 ≤ S.1)

/-- The operations of a compact family on families of points. -/
def Chart.comp : Chart C X where
  n := ∑ i, (χ i).n
  Q := P × ∀ i, (χ i).Q
  op := ⟨fun q => C.comp _ (c q.1) fun i => (χ i).op (q.2 i), C.continuous_comp _ _ (c.comp .fst)
    ⟨fun q : P × ∀ i, (χ i).Q => fun i => (χ i).op (q.2 i), by fun_prop⟩⟩
  V := flatten fun i => (χ i).V
  x := ⟨fun q m => (χ (finSigmaFinEquiv.symm m).1).x (q.2 _) (finSigmaFinEquiv.symm m).2,
    continuous_pi fun m => (continuous_apply _).comp ((χ _).x.continuous.comp
      ((continuous_apply _).comp continuous_snd))⟩
  level := S
  le q := (congrArg Subtype.val (imageLevel_comp _ _ _)).trans_le
    ((imageLevel_mono _ fun i => (χ i).le _).trans (hS q.1))

/-- `((p, v), (qᵢ, wᵢ)) ↦ (p, q, v + c_p(w₁, …, wₖ))`. -/
def addVectors (z : ThomBundle.Bundle ((C.aug k).comp c) (piLevel fun i => (χ i).level) S ×
    ∀ i, (χ i).Bundle) : (Chart.comp c χ hS).Bundle :=
  ⟨((z.1.1.1, fun i => (z.2 i).1.1), ⟨(z.1.1.2 : U) + C.aug k (c z.1.1.1)
    (toLp 2 fun i => ((z.2 i).1.2 : U)), add_mem z.1.1.2.2
      (hS _ ⟨_, mem_piLevel.2 fun i => (z.2 i).1.2.2, rfl⟩)⟩), by
    have h := congrArg Subtype.val (imageLevel_comp (c z.1.1.1) (fun i => (χ i).op (z.2 i).1.1)
      fun i => (χ i).V)
    refine (congrArg (fun L : Submodule ℝ U => _ ∈ Lᗮ) h).mpr (add_mem
      (Submodule.orthogonal_le (imageLevel_mono _ fun i => (χ i).le _) z.1.2) ?_)
    exact (apply_mem_imageLevel _ fun i => ⟨(z.2 i).1.2.2, (z.2 i).2⟩).2⟩

theorem continuous_addVectors : Continuous (addVectors c χ hS) := by
  have hL : FiniteDimensional ℝ (piLevel fun i => (χ i).level).1 := (piLevel fun i => (χ i).level).2
  refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk
    (Continuous.add (by fun_prop) ?_) _)) _
  refine (continuous_linearIsometrySpace_apply_norm (piLevel fun i => (χ i).level).1).comp
    (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (f := fun z : ThomBundle.Bundle
      ((C.aug k).comp c) (piLevel fun i => (χ i).level) S × (∀ i, (χ i).Bundle) =>
        toLp 2 fun i => ((z.2 i).1.2 : U)) ?_ fun z => mem_piLevel.2 fun i => (z.2 i).1.2.2))
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

omit [T2Space P] in
/-- The vectors of bounded length in a bundle over a compact space are a compact set. -/
theorem isCompact_ball {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ξ : C(P, LinearIsometrySpace V U)) (L : allLevels V) (W : allLevels U) (r : ℝ) :
    IsCompact {z : ThomBundle.Bundle ξ L W | ‖(z.1.2 : U)‖ ≤ r} := by
  have : FiniteDimensional ℝ W.1 := W.2
  have h := (ThomBundle.isClosed_bundle ξ L W).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ.prod (isCompact_closedBall (0 : W.1) r))
  refine (congrArg IsCompact (Set.ext fun z => ?_)).mpr h
  simp

theorem tendsto_addVectors : Filter.Tendsto (addVectors c χ hS) (Filter.coclosedCompact _)
    (Filter.coclosedCompact _) := by
  refine Filter.hasBasis_coclosedCompact.tendsto_iff Filter.hasBasis_coclosedCompact |>.2 ?_
  rintro T ⟨hT, hTc⟩
  refine ⟨addVectors c χ hS ⁻¹' T, ⟨hT.preimage (continuous_addVectors c χ hS), ?_⟩, fun p hp => hp⟩
  obtain ⟨r, hr⟩ := ((hTc.image (continuous_subtype_val.comp
    (continuous_snd.comp continuous_subtype_val))).isBounded).subset_closedBall (0 : U)
  refine ((isCompact_ball ((C.aug k).comp c) (piLevel fun i => (χ i).level) S r).prod
    (isCompact_univ_pi fun i => isCompact_ball ((C.aug (χ i).n).comp (χ i).op) (piLevel (χ i).V)
      (χ i).level r)).of_isClosed_subset (hT.preimage (continuous_addVectors c χ hS)) fun z hz => ?_
  have hz' := mem_closedBall_zero_iff.1 (hr ⟨addVectors c χ hS z, hz, rfl⟩)
  let w : PiLp 2 fun _ : Fin k => U := toLp 2 fun i => ((z.2 i).1.2 : U)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (z.1.2 (C.aug k (c z.1.1.1) w) ⟨w, mem_piLevel.2 fun i => (z.2 i).1.2.2, rfl⟩)
  have hz'' : ‖C.aug k (c z.1.1.1) w + (z.1.1.2 : U)‖ ≤ r :=
    (congrArg norm (add_comm _ _)).trans_le hz'
  have hw := ((C.aug k (c z.1.1.1)).toLinearIsometry.norm_map w).symm
  refine ⟨((mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_).trans hz'', fun i _ =>
    (PiLp.norm_apply_le w i).trans (hw.trans_le
      (((mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 ?_).trans hz''))⟩
  · exact h ▸ le_add_of_nonneg_left (mul_self_nonneg _)
  · exact h ▸ le_add_of_nonneg_right (mul_self_nonneg _)

/-- The operations of a compact family are continuous on families of points. -/
theorem continuous_comp : Continuous fun q : OnePoint (ThomBundle.Bundle ((C.aug k).comp c)
    (piLevel fun i => (χ i).level) S) × ∀ i, OnePoint (χ i).Bundle =>
      q.1.elim ((wedge C X).obj.base S) fun z => (wedge C X).obj.structureMap _ S (hS z.1.1)
        ((Cell.comp (c z.1.1) fun i => (χ i).cell (q.2 i)).point,
          OnePoint.some ⟨z.1.2, z.1.2.2, z.2⟩) := by
  have hm := (OnePoint.continuous_map (continuous_addVectors c χ hS)
    (tendsto_addVectors c χ hS)).comp (SpectrumGenerators.continuous_onePointSmash.comp
      (continuous_fst.prodMk (continuous_smash.comp continuous_snd)))
  refine ((Chart.comp c χ hS).continuous_point.comp hm).congr fun q => ?_
  obtain ⟨a, b⟩ := q
  induction a using OnePoint.rec with
  | infty => exact Cell.IsBase.point_eq ⟨(0 : Fin 1), rfl⟩
  | coe z =>
    change ((Chart.comp c χ hS).cell (OnePoint.map (addVectors c χ hS) ((smash b).elim
      OnePoint.infty fun b => OnePoint.some (z, b)))).point = _
    obtain ⟨b, rfl⟩ | ⟨i, hi⟩ := eq_coe_or_infty b
    · rw [smash_coe]
      have h : (Cell.comp (c z.1.1) fun i => (χ i).cell (OnePoint.some (b i))).Shift z.1.2
          ((Chart.comp c χ hS).cell (OnePoint.some (addVectors c χ hS (z, b)))) :=
        .of_word (by rfl) (hS _) ⟨z.1.2.2, z.2⟩ (add_comm _ _)
      obtain ⟨_, _, e⟩ := h.isShift
      exact e.symm
    · rw [smash_infty hi]
      have h : ((χ i).cell (b i)).IsBase := by
        rw [hi]
        exact ⟨(0 : Fin 1), rfl⟩
      refine Eq.trans (Cell.IsBase.point_eq ⟨(0 : Fin 1), rfl⟩) (Eq.symm ?_)
      refine (congrArg (fun y => (wedge C X).obj.structureMap _ S (hS z.1.1)
        (y, OnePoint.some ⟨z.1.2, z.1.2.2, z.2⟩)) ?_).trans
          ((wedge C X).obj.structureMap_base _ _ _ _)
      exact Cell.IsBase.point_eq (Cell.isBase_comp _ (g := fun i => (χ i).cell (b i)) h)

end Family

end ComplementaryLemmas.Wedge
