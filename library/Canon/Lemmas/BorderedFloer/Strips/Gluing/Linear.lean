/-
The linearised operator on a glued space of sections and its uniform inverse.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Basic
import Canon.Lemmas.FloerAnalysis.GLUB.AugmentedOperator

/-!
# The glued linear operator

An operator on each level agrees at the end, up to `ε`, with one operator of the neck, as an
operator on sections read there and on sections inserted there.  Then applying the operators to
the two levels commutes with gluing up to a multiple of `ε`.  So if they are isomorphisms after
completion by maps that do not see the end, patching their inverses gives an approximate inverse
of the glued operator, completed by both maps, and the glued operator is an isomorphism with a
bound that does not depend on the neck.

## Main definitions

* `BorderedFloer.Strips.Gluing.End.IsBoundedOn`: bounds of an end.
* `BorderedFloer.Strips.Gluing.IsEndOperator`: agreement with the operator of the neck.
* `BorderedFloer.Strips.Gluing.gluedOperator`: the operator of the glued surface.

## Main results

* `BorderedFloer.Strips.Gluing.norm_glue_comm_le`: the operators almost commute with gluing.
* `BorderedFloer.Strips.Gluing.exists_inverse_glued`: the uniform inverse.
-/

noncomputable section

namespace BorderedFloer.Strips.Gluing

open ContinuousLinearMap

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {W V X X₁ X₂ Z Z₁ Z₂ F₁ F₂ : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {ρ : A →ₐ[ℝ] W →L[ℝ] W} {σ : A →ₐ[ℝ] V →L[ℝ] V} {U U₁ U₂ : Ideal A} {φ χ₁ χ₂ : A}

/-- Reading, inserting and cutting off by the functions of `s` are bounded by `c`. -/
structure End.IsBoundedOn (e : End ρ U X) (s : Set A) (c : ℝ) : Prop where
  norm_out_le : ‖e.out‖ ≤ c
  norm_inn_le : ‖e.inn‖ ≤ c
  norm_cut_le : ∀ a ∈ s, ‖ρ a‖ ≤ c

variable (φ χ₁ χ₂) in
/-- The functions by which the first piece is cut off in gluing. -/
def cutSet : Set A :=
  {1 - φ, χ₁ * (1 - φ), χ₂ * φ}

/-- The norm of inserting a section that was read and cut off. -/
theorem norm_inn_cut_out_le {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {i : W →L[ℝ] P} {o : Q →L[ℝ] W} {a : A} {c : ℝ}
    (hi : ‖i‖ ≤ c) (ho : ‖o‖ ≤ c) (ha : ‖ρ a‖ ≤ c) (x : Q) :
    ‖i (ρ a (o x))‖ ≤ c ^ 3 * ‖x‖ :=
  calc ‖i (ρ a (o x))‖ ≤ c * (c * (c * ‖x‖)) :=
        le_of_opNorm_le_of_le i hi (le_of_opNorm_le_of_le _ ha (le_of_opNorm_le o ho x))
    _ = c ^ 3 * ‖x‖ := by ring

/-- The gluing is bounded by the bounds of the ends. -/
theorem norm_glue_le {e₁ : End ρ U₁ X₁} {e₂ : End ρ U₂ X₂} {c : ℝ}
    (h₁ : e₁.IsBoundedOn (cutSet φ χ₁ χ₂) c)
    (h₂ : e₂.IsBoundedOn (cutSet (1 - φ) χ₂ χ₁) c) :
    ‖glue φ χ₁ χ₂ e₁ e₂‖ ≤ 1 + 2 * c ^ 3 := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h₁.norm_out_le
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have hx₁ : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have hx₂ : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
  have ha₁ : ‖ρ (1 - φ)‖ ≤ c := h₁.norm_cut_le _ (by simp [cutSet])
  have ha₂ : ‖ρ (1 - (1 - φ))‖ ≤ c := h₂.norm_cut_le _ (by simp [cutSet])
  have hν : ‖ρ (χ₁ * (1 - φ))‖ ≤ c := h₁.norm_cut_le _ (by simp [cutSet])
  have hμ : ‖ρ (χ₂ * φ)‖ ≤ c := h₁.norm_cut_le _ (by simp [cutSet])
  have hc₃ : c ^ 3 * ‖x.1‖ ≤ c ^ 3 * ‖x‖ ∧ c ^ 3 * ‖x.2‖ ≤ c ^ 3 * ‖x‖ :=
    ⟨by gcongr, by gcongr⟩
  rw [glue_apply]
  refine max_le ?_ ?_
  · refine (norm_add_le _ _).trans ?_
    rw [End.mul_apply]
    have := norm_sub_le x.1 (e₁.inn (ρ (1 - φ) (e₁.out x.1)))
    linarith [norm_inn_cut_out_le h₁.norm_inn_le h₁.norm_out_le ha₁ x.1,
      norm_inn_cut_out_le h₁.norm_inn_le h₂.norm_out_le hν x.2, hc₃.1, hc₃.2]
  · refine (norm_add_le _ _).trans ?_
    rw [End.mul_apply]
    have := norm_sub_le x.2 (e₂.inn (ρ (1 - (1 - φ)) (e₂.out x.2)))
    linarith [norm_inn_cut_out_le h₂.norm_inn_le h₁.norm_out_le hμ x.1,
      norm_inn_cut_out_le h₂.norm_inn_le h₂.norm_out_le ha₂ x.2, hc₃.1, hc₃.2]

/-- An operator `d` is within `ε` of the operator `T` of the neck at the end, cut off by the
functions of `s`: on sections read there and on sections inserted there. -/
structure IsEndOperator (e : End ρ U X) (f : End σ U Z) (T : W →L[ℝ] V) (d : X →L[ℝ] Z)
    (s : Set A) (ε : ℝ) : Prop where
  norm_out_sub_le : ∀ a ∈ s, ∀ x, ‖σ a (f.out (d x)) - σ a (T (e.out x))‖ ≤ ε * ‖x‖
  norm_inn_sub_le : ∀ a ∈ s, ∀ w, ‖d (e.inn (ρ a w)) - f.inn (σ a (T w))‖ ≤ ε * ‖w‖

/-- The error of an operator at one neck piece, from a piece `x` to another. -/
theorem norm_cross_le {Q R : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {U' : Ideal A} {e : End ρ U X} {e' : End ρ U' Q}
    {f : End σ U Z} {f' : End σ U' R} {T : W →L[ℝ] V} {d : X →L[ℝ] Z} {d' : Q →L[ℝ] R}
    {s s' : Set A} {ε c : ℝ} (hd : IsEndOperator e f T d s ε)
    (hd' : IsEndOperator e' f' T d' s' ε) (ho : ‖e'.out‖ ≤ c) (hi : ‖f.inn‖ ≤ c) (hε : 0 ≤ ε)
    {a : A} (ha : a ∈ s) (ha' : a ∈ s') (x : Q) :
    ‖d (e.inn (ρ a (e'.out x))) - f.inn (σ a (f'.out (d' x)))‖ ≤ 2 * c * ε * ‖x‖ := by
  have hc : 0 ≤ c := (norm_nonneg _).trans ho
  calc _ ≤ ‖d (e.inn (ρ a (e'.out x))) - f.inn (σ a (T (e'.out x)))‖ +
        ‖f.inn (σ a (T (e'.out x))) - f.inn (σ a (f'.out (d' x)))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε * (c * ‖x‖) + c * (ε * ‖x‖) := by
        refine add_le_add ((hd.norm_inn_sub_le a ha _).trans
          (mul_le_mul_of_nonneg_left (le_of_opNorm_le _ ho x) hε)) ?_
        rw [← map_sub, ← norm_neg, ← map_neg, neg_sub]
        exact le_of_opNorm_le_of_le _ hi (hd'.norm_out_sub_le a ha' x)
    _ = 2 * c * ε * ‖x‖ := by ring

variable (e₁ : End ρ U₁ X₁) (e₂ : End ρ U₂ X₂) (f₁ : End σ U₁ Z₁) (f₂ : End σ U₂ Z₂)

/-- Applying the operators of the pieces almost commutes with gluing. -/
theorem norm_glue_comm_le {T : W →L[ℝ] V} {d₁ : X₁ →L[ℝ] Z₁} {d₂ : X₂ →L[ℝ] Z₂} {c ε : ℝ}
    (hε : 0 ≤ ε) (hd₁ : IsEndOperator e₁ f₁ T d₁ (cutSet φ χ₁ χ₂) ε)
    (hd₂ : IsEndOperator e₂ f₂ T d₂ (cutSet (1 - φ) χ₂ χ₁) ε)
    (he₁ : ‖e₁.out‖ ≤ c) (he₂ : ‖e₂.out‖ ≤ c) (hf₁ : ‖f₁.inn‖ ≤ c) (hf₂ : ‖f₂.inn‖ ≤ c)
    (x : X₁ × X₂) :
    ‖d₁.prodMap d₂ (glue φ χ₁ χ₂ e₁ e₂ x) - glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x)‖ ≤
      4 * c * ε * ‖x‖ := by
  have hc : 0 ≤ c := (norm_nonneg _).trans he₁
  have hν₁ : χ₁ * (1 - φ) ∈ cutSet φ χ₁ χ₂ := by simp [cutSet]
  have hν₂ : χ₁ * (1 - φ) ∈ cutSet (1 - φ) χ₂ χ₁ := by simp [cutSet]
  have hμ₁ : χ₂ * φ ∈ cutSet φ χ₁ χ₂ := by simp [cutSet]
  have hμ₂ : χ₂ * φ ∈ cutSet (1 - φ) χ₂ χ₁ := by simp [cutSet]
  have ha₁ : 1 - φ ∈ cutSet φ χ₁ χ₂ := by simp [cutSet]
  have ha₂ : 1 - (1 - φ) ∈ cutSet (1 - φ) χ₂ χ₁ := by simp [cutSet]
  have hx₁ : 2 * c * ε * ‖x.1‖ ≤ 2 * c * ε * ‖x‖ :=
    mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity)
  have hx₂ : 2 * c * ε * ‖x.2‖ ≤ 2 * c * ε * ‖x‖ :=
    mul_le_mul_of_nonneg_left (norm_snd_le x) (by positivity)
  simp only [coe_prodMap', glue_apply, Prod.map, Prod.mk_sub_mk, End.mul_apply, map_add, map_sub]
  refine max_le ?_ ?_
  · refine le_trans (le_of_eq (congrArg _ (show _ =
      (d₁ (e₁.inn (ρ (χ₁ * (1 - φ)) (e₂.out x.2))) -
          f₁.inn (σ (χ₁ * (1 - φ)) (f₂.out (d₂ x.2)))) -
        (d₁ (e₁.inn (ρ (1 - φ) (e₁.out x.1))) -
          f₁.inn (σ (1 - φ) (f₁.out (d₁ x.1)))) by
        simp only [map_sub, sub_apply]; abel))) ((norm_sub_le _ _).trans ?_)
    linarith [norm_cross_le hd₁ hd₂ he₂ hf₁ hε hν₁ hν₂ x.2,
      norm_cross_le hd₁ hd₁ he₁ hf₁ hε ha₁ ha₁ x.1]
  · refine le_trans (le_of_eq (congrArg _ (show _ =
      (d₂ (e₂.inn (ρ (χ₂ * φ) (e₁.out x.1))) - f₂.inn (σ (χ₂ * φ) (f₁.out (d₁ x.1)))) -
        (d₂ (e₂.inn (ρ (1 - (1 - φ)) (e₂.out x.2))) -
          f₂.inn (σ (1 - (1 - φ)) (f₂.out (d₂ x.2)))) by
        simp only [map_sub, sub_apply]; abel))) ((norm_sub_le _ _).trans ?_)
    linarith [norm_cross_le hd₂ hd₁ he₁ hf₂ hε hμ₂ hμ₁ x.1,
      norm_cross_le hd₂ hd₂ he₂ hf₂ hε ha₂ ha₂ x.2]

variable (φ χ₁ χ₂) in
/-- The operator of the glued surface. -/
def gluedOperator (h : IsSplit U₁ U₂ φ χ₁ χ₂) (d₁ : X₁ →L[ℝ] Z₁) (d₂ : X₂ →L[ℝ] Z₂) :
    gluedSpace φ χ₁ χ₂ e₁ e₂ →L[ℝ] gluedSpace φ χ₁ χ₂ f₁ f₂ :=
  (toGlued f₁ f₂ h).comp ((d₁.prodMap d₂).comp (gluedSpace φ χ₁ χ₂ e₁ e₂).subtypeL)

/-- **Uniform inverse.**  If the operators of the levels, completed by maps `l₁`, `l₂` that do not
see the ends, have inverses bounded by `M`, and they are within a small `ε` of one operator of
the neck at the ends, then the glued operator completed by both maps is an isomorphism, with
bound `2 (1 + 2 c ^ 3) M`. -/
theorem exists_inverse_glued [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Z₁]
    [CompleteSpace Z₂] [CompleteSpace F₁] [CompleteSpace F₂] (h : IsSplit U₁ U₂ φ χ₁ χ₂)
    {T : W →L[ℝ] V} {d₁ : X₁ →L[ℝ] Z₁} {d₂ : X₂ →L[ℝ] Z₂} {l₁ : X₁ →L[ℝ] F₁}
    {l₂ : X₂ →L[ℝ] F₂} (a₁ : X₁ ≃L[ℝ] Z₁ × F₁) (a₂ : X₂ ≃L[ℝ] Z₂ × F₂)
    (ha₁ : ∀ x, a₁ x = (d₁ x, l₁ x)) (ha₂ : ∀ x, a₂ x = (d₂ x, l₂ x)) {c M ε : ℝ}
    (hM₁ : ‖(a₁.symm : Z₁ × F₁ →L[ℝ] X₁)‖ ≤ M) (hM₂ : ‖(a₂.symm : Z₂ × F₂ →L[ℝ] X₂)‖ ≤ M)
    (he₁ : e₁.IsBoundedOn (cutSet φ χ₁ χ₂) c) (he₂ : e₂.IsBoundedOn (cutSet (1 - φ) χ₂ χ₁) c)
    (hf₁ : f₁.IsBoundedOn (cutSet φ χ₁ χ₂) c) (hf₂ : f₂.IsBoundedOn (cutSet (1 - φ) χ₂ χ₁) c)
    (hd₁ : IsEndOperator e₁ f₁ T d₁ (cutSet φ χ₁ χ₂) ε)
    (hd₂ : IsEndOperator e₂ f₂ T d₂ (cutSet (1 - φ) χ₂ χ₁) ε)
    (hl₁ : ∀ a ∈ cutSet φ χ₁ χ₂, ∀ w, l₁ (e₁.inn (ρ a w)) = 0)
    (hl₂ : ∀ a ∈ cutSet (1 - φ) χ₂ χ₁, ∀ w, l₂ (e₂.inn (ρ a w)) = 0)
    (hε : 0 ≤ ε) (hsmall : (1 + 2 * c ^ 3) * M * (4 * c * ε) ≤ 1 / 2) :
    ∃ E : gluedSpace φ χ₁ χ₂ e₁ e₂ ≃L[ℝ] gluedSpace φ χ₁ χ₂ f₁ f₂ × (F₁ × F₂),
      (∀ g, E g = (gluedOperator φ χ₁ χ₂ e₁ e₂ f₁ f₂ h d₁ d₂ g,
        (l₁ (g : X₁ × X₂).1, l₂ (g : X₁ × X₂).2))) ∧
      ‖(E.symm : gluedSpace φ χ₁ χ₂ f₁ f₂ × (F₁ × F₂) →L[ℝ] gluedSpace φ χ₁ χ₂ e₁ e₂)‖ ≤
        2 * ((1 + 2 * c ^ 3) * M) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans he₁.norm_out_le
  have hM : 0 ≤ M := (norm_nonneg _).trans hM₁
  have hcomm := norm_glue_comm_le e₁ e₂ f₁ f₂ hε hd₁ hd₂ he₁.norm_out_le he₂.norm_out_le
    hf₁.norm_inn_le hf₂.norm_inn_le
  have hle := le_of_opNorm_le _ (norm_glue_le he₁ he₂)
  have hlf := le_of_opNorm_le _ (norm_glue_le hf₁ hf₂)
  set L : gluedSpace φ χ₁ χ₂ e₁ e₂ →L[ℝ] gluedSpace φ χ₁ χ₂ f₁ f₂ × (F₁ × F₂) :=
    (gluedOperator φ χ₁ χ₂ e₁ e₂ f₁ f₂ h d₁ d₂).prod
      ((l₁.prodMap l₂).comp (gluedSpace φ χ₁ χ₂ e₁ e₂).subtypeL) with hL
  set Q : gluedSpace φ χ₁ χ₂ f₁ f₂ × (F₁ × F₂) →L[ℝ] X₁ × X₂ :=
    ((a₁.symm : Z₁ × F₁ →L[ℝ] X₁).comp
        (((fst ℝ Z₁ Z₂).comp ((gluedSpace φ χ₁ χ₂ f₁ f₂).subtypeL.comp (fst ℝ _ _))).prod
          ((fst ℝ F₁ F₂).comp (snd ℝ _ _)))).prod
      ((a₂.symm : Z₂ × F₂ →L[ℝ] X₂).comp
        (((snd ℝ Z₁ Z₂).comp ((gluedSpace φ χ₁ χ₂ f₁ f₂).subtypeL.comp (fst ℝ _ _))).prod
          ((snd ℝ F₁ F₂).comp (snd ℝ _ _)))) with hQ
  have hQn : ∀ y, ‖Q y‖ ≤ M * ‖y‖ := fun y => by
    have hy : ‖(y.1 : Z₁ × Z₂)‖ ≤ ‖y‖ ∧ ‖y.2‖ ≤ ‖y‖ := ⟨norm_fst_le y, norm_snd_le y⟩
    have h₁ : ‖((y.1 : Z₁ × Z₂).1, y.2.1)‖ ≤ ‖y‖ :=
      max_le ((norm_fst_le (y.1 : Z₁ × Z₂)).trans hy.1) ((norm_fst_le y.2).trans hy.2)
    have h₂ : ‖((y.1 : Z₁ × Z₂).2, y.2.2)‖ ≤ ‖y‖ :=
      max_le ((norm_snd_le (y.1 : Z₁ × Z₂)).trans hy.1) ((norm_snd_le y.2).trans hy.2)
    exact max_le (le_of_opNorm_le_of_le (a₁.symm : Z₁ × F₁ →L[ℝ] X₁) hM₁ h₁)
      (le_of_opNorm_le_of_le (a₂.symm : Z₂ × F₂ →L[ℝ] X₂) hM₂ h₂)
  have hlglue : ∀ x, l₁ (glue φ χ₁ χ₂ e₁ e₂ x).1 = l₁ x.1 ∧
      l₂ (glue φ χ₁ χ₂ e₁ e₂ x).2 = l₂ x.2 := fun x => by
    rw [glue_apply, End.mul_apply, End.mul_apply, map_add l₁, map_add l₂, map_sub l₁, map_sub l₂,
      hl₁ _ (show 1 - φ ∈ _ by simp [cutSet]), hl₁ _ (show χ₁ * (1 - φ) ∈ _ by simp [cutSet]),
      hl₂ _ (show 1 - (1 - φ) ∈ _ by simp [cutSet]), hl₂ _ (show χ₂ * φ ∈ _ by simp [cutSet])]
    simp
  set P := (toGlued e₁ e₂ h).comp Q
  have hPn : ‖P‖ ≤ (1 + 2 * c ^ 3) * M := opNorm_le_bound _ (by positivity) fun y => by
    refine (hle (Q y)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQn y) (by positivity)
  have hPL : ‖P.comp L - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2 := by
    refine opNorm_le_bound _ (by norm_num) fun g => ?_
    set x : X₁ × X₂ := g.1
    set δ : Z₁ × Z₂ := glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x) - d₁.prodMap d₂ x with hδ
    have hδn : ‖δ‖ ≤ 4 * c * ε * ‖x‖ := by
      have := hcomm x
      rw [(mem_gluedSpace e₁ e₂).1 g.2] at this
      rwa [hδ, norm_sub_rev]
    have key : (((P.comp L - ContinuousLinearMap.id ℝ (gluedSpace φ χ₁ χ₂ e₁ e₂)) g :
          gluedSpace φ χ₁ χ₂ e₁ e₂) : X₁ × X₂) =
        glue φ χ₁ χ₂ e₁ e₂ (a₁.symm (δ.1, 0), a₂.symm (δ.2, 0)) := by
      have e1 : a₁.symm ((glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x)).1, l₁ x.1) =
          a₁.symm (δ.1, 0) + x.1 := a₁.injective (by
          rw [map_add, a₁.apply_symm_apply, a₁.apply_symm_apply, ha₁]; simp [hδ])
      have e2 : a₂.symm ((glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x)).2, l₂ x.2) =
          a₂.symm (δ.2, 0) + x.2 := a₂.injective (by
          rw [map_add, a₂.apply_symm_apply, a₂.apply_symm_apply, ha₂]; simp [hδ])
      have hx : glue φ χ₁ χ₂ e₁ e₂ x = x := (mem_gluedSpace e₁ e₂).1 g.2
      calc _ = glue φ χ₁ χ₂ e₁ e₂
            (a₁.symm ((glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x)).1, l₁ x.1),
              a₂.symm ((glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x)).2, l₂ x.2)) - x := rfl
        _ = _ := by rw [e1, e2, ← Prod.mk_add_mk, map_add, hx, add_sub_cancel_right]
    rw [Submodule.coe_norm, key]
    refine (hle _).trans ?_
    have hn₁ : ‖(δ.1, (0 : F₁))‖ = ‖δ.1‖ := by simp [Prod.norm_def]
    have hn₂ : ‖(δ.2, (0 : F₂))‖ = ‖δ.2‖ := by simp [Prod.norm_def]
    calc (1 + 2 * c ^ 3) * ‖(a₁.symm (δ.1, 0), a₂.symm (δ.2, 0))‖
        ≤ (1 + 2 * c ^ 3) * (M * (4 * c * ε * ‖x‖)) := by
          gcongr
          exact max_le (le_of_opNorm_le_of_le _ hM₁ (hn₁.le.trans
              ((norm_fst_le δ).trans hδn)))
            (le_of_opNorm_le_of_le _ hM₂ (hn₂.le.trans ((norm_snd_le δ).trans hδn)))
      _ = (1 + 2 * c ^ 3) * M * (4 * c * ε) * ‖x‖ := by ring
      _ ≤ 1 / 2 * ‖g‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hLP : ‖L.comp P - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2 := by
    refine opNorm_le_bound _ (by norm_num) fun y => ?_
    set x := Q y with hx
    have hd : d₁.prodMap d₂ x = y.1 ∧ l₁ x.1 = y.2.1 ∧ l₂ x.2 = y.2.2 := by
      have h1 := a₁.apply_symm_apply ((y.1 : Z₁ × Z₂).1, y.2.1)
      have h2 := a₂.apply_symm_apply ((y.1 : Z₁ × Z₂).2, y.2.2)
      rw [ha₁] at h1; rw [ha₂] at h2
      obtain ⟨p1, q1⟩ := Prod.mk.injEq .. ▸ h1
      obtain ⟨p2, q2⟩ := Prod.mk.injEq .. ▸ h2
      exact ⟨Prod.ext p1 p2, q1, q2⟩
    have hfix : glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x) = y.1 := by
      rw [hd.1]; exact (mem_gluedSpace f₁ f₂).1 y.1.2
    have key : (((L.comp P - ContinuousLinearMap.id ℝ (gluedSpace φ χ₁ χ₂ f₁ f₂ × (F₁ × F₂))) y).1 :
          Z₁ × Z₂) =
        glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ (glue φ χ₁ χ₂ e₁ e₂ x) -
          glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x)) := by
      rw [map_sub, glue_glue f₁ f₂ h, hfix]
      rfl
    have key₂ : ((L.comp P -
        ContinuousLinearMap.id ℝ (gluedSpace φ χ₁ χ₂ f₁ f₂ × (F₁ × F₂))) y).2 = 0 := by
      calc _ = (l₁ (glue φ χ₁ χ₂ e₁ e₂ x).1, l₂ (glue φ χ₁ χ₂ e₁ e₂ x).2) - y.2 := rfl
        _ = 0 := by rw [(hlglue x).1, (hlglue x).2, hd.2.1, hd.2.2, Prod.mk.eta, sub_self]
    rw [Prod.norm_def, key₂, norm_zero, Submodule.coe_norm, key]
    refine max_le ((hlf _).trans ?_) (by positivity)
    calc (1 + 2 * c ^ 3) * ‖d₁.prodMap d₂ (glue φ χ₁ χ₂ e₁ e₂ x) -
          glue φ χ₁ χ₂ f₁ f₂ (d₁.prodMap d₂ x)‖
        ≤ (1 + 2 * c ^ 3) * (4 * c * ε * (M * ‖y‖)) := by
          gcongr
          exact (hcomm x).trans (mul_le_mul_of_nonneg_left (hQn y) (by positivity))
      _ = (1 + 2 * c ^ 3) * M * (4 * c * ε) * ‖y‖ := by ring
      _ ≤ 1 / 2 * ‖y‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  obtain ⟨E, hE, hEn⟩ := FloerAnalysis.GLUB.exists_inverse_of_norm_comp_sub_id L P hPL hLP
  exact ⟨E, fun g => congrArg (fun k => k g) hE, hEn.trans
    (mul_le_mul_of_nonneg_left hPn zero_le_two)⟩

end BorderedFloer.Strips.Gluing
