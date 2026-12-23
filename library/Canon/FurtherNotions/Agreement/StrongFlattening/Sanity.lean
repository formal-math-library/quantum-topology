/-
Tests for strong flattenings of labelled 3-cycles.
-/
import Canon.Lemmas.FurtherNotions.Agreement.LabelledCycle
import Canon.Lemmas.FurtherNotions.Agreement.LabelledGluings
import Canon.Lemmas.FurtherNotions.Agreement.LabelledPoints
import Canon.Lemmas.FurtherNotions.Agreement.StrongFlattening
import Canon.FurtherNotions.Agreement.StrongFlattening
import Canon.RingTheory.KTheory.StrongFlattening.Sanity

/-!
# Tests for strong flattenings of labelled 3-cycles

* The labels give each edge one element of `PSL(2, ℂ)`; real projective space has labels, the gluing
  of the figure-eight knot complement has none.  All points at infinity but finitely many are
  separated by them.
* A strong flattening of a labelled cycle is a strong flattening of its gluing by flattenings of the
  shapes that the labels give.  It exists for every point that the labels separate, and its class
  lies in the extended Bloch group.
* Paths that turn back must be left out of the condition on parities: along such a path the parity
  is the number of turnings.
* All strong flattenings of real projective space, where the condition on parities matters, and of
  the double of a tetrahedron.
-/

noncomputable section

open FlattenedBloch OrderedGluingSanity
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace FurtherNotions.LabelledCycleSanity

/-- A flattening is its shape and its two integers. -/
theorem ext {F G : Flattening} (hz : F.z = G.z) (hp : F.p = G.p) (hq : F.q = G.q) : F = G := by
  cases F
  cases G
  cases hz
  cases hp
  cases hq
  rfl

/-! ### Labels -/

/-- The labels `a` and `b` at the ends of an edge give the element `a⁻¹ b`, the same one in all
tetrahedra at that edge. -/
theorem inv_mul_label_eq (K : LabelledCycle) {e e' : Fin K.numTet × Fin 4 × Fin 4}
    (h : K.EdgeGlued e e') : (K.label e.1 e.2.1)⁻¹ * K.label e.1 e.2.2 =
      (K.label e'.1 e'.2.1)⁻¹ * K.label e'.1 e'.2.2 := by
  induction h with
  | rel x y h =>
    obtain ⟨i, k, l, hk, hl, rfl⟩ := h
    obtain ⟨g, hg⟩ := K.exists_mul_label (x.1, i)
    rw [hk, hl, ← hg k, ← hg l]
    group
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Two tetrahedra at a common face that has the same number in both are ordered oppositely to each
other, so they have opposite signs. -/
theorem sign_eq_neg (K : LabelledCycle) (t t' : Fin K.numTet) (i : Fin 4)
    (h : K.partner (t, i) = (t', i)) : K.sign t' = -K.sign t := by
  have h' := K.isOrientation.2 (t, i)
  rw [h, ← neg_mul] at h'
  exact mul_right_cancel₀ (pow_ne_zero _ (by decide)) h'

/-- The gluing of the figure-eight knot complement has no labels: those at the ends of one of its
edges would have to be equal. -/
theorem ne_figureEight (K : LabelledCycle) : K.toOrderedGluing ≠ figureEight := by
  obtain ⟨G, ε, hε, g, hg, hG⟩ := K
  rintro rfl
  have h := inv_mul_label_eq ⟨figureEight, ε, hε, g, hg, hG⟩
    ((NormalPathSanity.edgeGlued_figureEight_iff ((0 : Fin 2), 0, 2) ((0 : Fin 2), 1, 2) (by decide)
      (by decide)).2 rfl)
  exact absurd (hg _ (inv_injective (mul_right_cancel h))) (show (0 : Fin 4) ≠ 1 by decide)

/-- The labels act as the matrices that they come from. -/
theorem exists_matrix (K : LabelledCycle) : ∃ g : Fin K.numTet → Fin 4 → SL(2, ℂ), ∀ z t i,
    K.label t i = g t i ∧ K.idealVertex (OnePoint.equivProjectivization ℂ z) t i =
      Hyperbolic.moebiusAtInfinity (g t i) z := by
  obtain ⟨g, h₁, -, h₂⟩ := K.exists_matrix
  exact ⟨g, fun z t i => ⟨(h₁ t i).symm, by rw [h₂, Equiv.symm_apply_apply]⟩⟩

/-- Only finitely many points at infinity are not separated by the labels. -/
theorem finite_setOf_not_injective (K : LabelledCycle) :
    {z | ∃ t, ¬ Function.Injective (K.idealVertex z t)}.Finite :=
  K.finite_setOf_not_injective

/-! ### Strong flattenings -/

/-- **Agreement.** A strong flattening of a labelled cycle is a strong flattening of its gluing by
flattenings of the cross-ratios that the labels give. -/
theorem isStrongFlattening_iff (K : LabelledCycle) (z : ℙ ℂ (Fin 2 → ℂ))
    (F : Fin K.numTet → Flattening) :
    K.IsStrongFlattening z F ↔
      (∀ t, ∃ h : Function.Injective (K.idealVertex z t),
        (F t).z = PreBloch.shape (K.idealVertex z t) h) ∧
      FlattenedBloch.IsStrongFlattening K.toOrderedGluing K.sign F :=
  K.isStrongFlattening_iff z F

/-- For every point at infinity that the labels separate there is a strong flattening, and the class
of each of them lies in the extended Bloch group. -/
theorem exists_isStrongFlattening (K : LabelledCycle) (z : ℙ ℂ (Fin 2 → ℂ))
    (h : ∀ t, Function.Injective (K.idealVertex z t)) :
    (∃ F, K.IsStrongFlattening z F) ∧
      ∀ F, K.IsStrongFlattening z F → flatteningClass K.sign F ∈ blochGroup := by
  obtain ⟨g, -, hg, hz⟩ := K.exists_matrix
  simp only [isStrongFlattening_iff]
  have e : K.idealVertex z =
      StrongFlatteningSanity.labelPoints g ((OnePoint.equivProjectivization ℂ).symm z) :=
    funext fun t => funext fun i => hz z t i
  generalize K.idealVertex z = v at h e
  subst e
  obtain ⟨⟨F, hF, hF'⟩, h'⟩ := StrongFlatteningSanity.isStrongFlattening_labelled K.isOrientation hg
    _ h
  exact ⟨⟨F, fun t => ⟨h t, hF t⟩, hF'⟩, fun F hF => h' F (fun t => (hF.1 t).2) hF.2⟩

/-- A common factor on the left of the labels of each tetrahedron changes no strong flattening. -/
theorem isStrongFlattening_translate_iff (K : LabelledCycle) (g : Fin K.numTet → PSL(2, ℂ))
    (z : ℙ ℂ (Fin 2 → ℂ)) (F : Fin K.numTet → Flattening) :
    (K.translate g).IsStrongFlattening z F ↔ K.IsStrongFlattening z F :=
  K.isStrongFlattening_translate_iff g z F

/-- Along a closed normal path that may turn back the parity of the edges passed is the number of
its turnings. -/
theorem parityAlong_eq_turns (K : LabelledCycle) {z : ℙ ℂ (Fin 2 → ℂ)}
    {F : Fin K.numTet → Flattening} (h : K.IsStrongFlattening z F) {m : ℕ}
    {γ : Fin (m + 1) → Fin K.numTet × Fin 4 × Fin 4} (hγ : K.IsNormalPath γ) :
    Agreement.parityAlong F γ = Agreement.turns γ :=
  (Agreement.forall_parityAlong_eq_zero_iff F).1 (fun m γ hγ hne => by
    rw [Agreement.parityAlong_eq_sum F hne]
    exact ((isStrongFlattening_iff K z F).1 h).2.2.2.2 m γ hγ hne) m γ hγ

/-- Paths that turn back must be left out: with them no flattenings at all have parity zero along
every closed normal path. -/
theorem exists_parityAlong_eq_one (K : LabelledCycle) (F : Fin K.numTet → Flattening)
    (t : Fin K.numTet) : ∃ γ : Fin 6 → Fin K.numTet × Fin 4 × Fin 4,
      K.IsNormalPath γ ∧ Agreement.parityAlong F γ = 1 :=
  Agreement.exists_parityAlong_eq_one F t

/-! ### Real projective space -/

/-- The point `1` at infinity. -/
def one : ℙ ℂ (Fin 2 → ℂ) :=
  OnePoint.equivProjectivization ℂ ((1 : ℂ) : OnePoint ℂ)

/-- Real projective space with labels whose monodromy is a half turn. -/
def projectiveCycle : LabelledCycle where
  toOrderedGluing := projectiveSpace
  sign _ := 1
  isOrientation := isOrientation_projectiveSpace
  label := projectiveLabel
  label_injective := projectiveLabel_injective
  exists_mul_label := exists_mul_projectiveLabel

/-- Real projective space has labels, although two of its edges are loops. -/
theorem exists_toOrderedGluing_eq : ∃ K : LabelledCycle, K.toOrderedGluing = projectiveSpace :=
  ⟨projectiveCycle, rfl⟩

/-- The labels send `1` to `1`, `-1`, `-i`, `i` and to `1`, `-1`, `i`, `-i`. -/
theorem idealVertex_projectiveCycle (t : Fin projectiveCycle.numTet) :
    projectiveCycle.idealVertex one t = fun i => (projectivePoint t i : OnePoint ℂ) :=
  funext fun i => projectiveLabel_smul t i

/-- The orders of the vertices in the four passages around an edge that joins the two vertices. -/
def aroundOrder : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩]

/-- The orders of the vertices in the two passages of a path that is not null-homotopic. -/
def throughOrder : Fin 2 → Equiv.Perm (Fin 4) :=
  ![⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
    ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩]

/-- **All strong flattenings of the labelled projective space.** -/
theorem isStrongFlattening_projectiveCycle_iff (F : Fin projectiveCycle.numTet → Flattening) :
    projectiveCycle.IsStrongFlattening one F ↔
      ∃ p q : ℤ, Odd p ∧ F = projectiveFlattening p q := by
  constructor
  · intro h
    have hz : ∀ t, (F t).z.1 = -1 := fun t => by
      have h' := h.shape_eq t
      rw [idealVertex_projectiveCycle] at h'
      obtain ⟨h₁, h₂⟩ := h'
      exact congrArg Subtype.val (h₂.trans (shape_projectivePoint t h₁))
    have e₁ := h.star_eq_zero (![0, 1] : Fin 2 → Fin 2) (fun _ => 1) (by
      unfold OrderedGluing.IsLinkCurve OrderedGluing.IsNormalPath; decide)
    have e₂ := h.star_eq_zero (![0, 1, 0, 1] : Fin 4 → Fin 2) aroundOrder (by
      unfold OrderedGluing.IsLinkCurve OrderedGluing.IsNormalPath; decide)
    have e₃ := h.parity_eq_zero (![0, 1] : Fin 2 → Fin 2) throughOrder (by
      unfold OrderedGluing.IsNormalPath; decide)
    have hs : ∀ k, Equiv.Perm.sign (aroundOrder k) = -1 := by decide
    simp only [hs] at e₂
    simp [Fin.sum_univ_two, projectiveCycle, Flattening.edgeParam, edgePair] at e₁
    simp [Fin.sum_univ_four, projectiveCycle, Flattening.edgeParam, edgePair, aroundOrder] at e₂
    simp [Fin.sum_univ_two, Flattening.edgeParity, edgePair, throughOrder, Flattening.parity] at e₃
    have h₀ : ∀ n : ℤ, (n : ℂ) * (Real.pi * Complex.I) = 0 → n = 0 := fun n hn => by
      simpa [Real.pi_ne_zero] using hn
    have l : Complex.log (-1) = Real.pi * Complex.I := Complex.log_neg_one
    have z₀ : (F (0 : Fin 2)).z.1 = -1 := hz _
    have z₁ : (F (1 : Fin 2)).z.1 = -1 := hz _
    have i₁ : (F (0 : Fin 2)).p + (F (1 : Fin 2)).p + 2 = 0 := h₀ _ (by
      simp [Flattening.logParam, z₀, z₁, l] at e₁
      push_cast
      linear_combination e₁)
    have i₂ : (F (0 : Fin 2)).q - (F (1 : Fin 2)).q - (F (1 : Fin 2)).p - 1 = 0 := h₀ _ (by
      simp [Flattening.logParam, z₀, z₁, l] at e₂
      push_cast
      linear_combination (-1 / 2) * e₂)
    refine ⟨(F (0 : Fin 2)).p, (F (0 : Fin 2)).q, ?_, ?_⟩
    · rw [← ZMod.intCast_eq_one_iff_odd]
      have i₃ := congrArg (Int.cast : ℤ → ZMod 2) i₂
      push_cast at i₃
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination e₃ - i₃ -
        (((F (1 : Fin 2)).p : ZMod 2) + ((F (1 : Fin 2)).q : ZMod 2) + 2) * h2
    · funext t
      revert t
      show ∀ t : Fin 2, _
      exact Fin.forall_fin_two.2 ⟨ext (Subtype.ext z₀) rfl rfl,
        ext (Subtype.ext z₁) (by show _ = -2 - _; omega)
          (by show _ = _ + _ + (1 : ℤ); omega)⟩
  · rintro ⟨p, q, hp, rfl⟩
    have h := (isStrongFlattening_projectiveFlattening p q).2 hp
    refine ⟨fun t => ?_, fun {m} t π hγ => ?_, h.2.1, fun {m} t π hγ => ?_⟩
    · rw [idealVertex_projectiveCycle]
      exact ⟨OnePoint.coe_injective.comp (projectivePoint_injective t),
        projectiveFlattening_z p q t _⟩
    · cases m with
      | zero => simp
      | succ m =>
        have hπ : ∀ σ : Equiv.Perm (Fin 4), edgePair (σ 0) (σ 1) = edgePair (σ 2) (σ 3) := by
          decide
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
          (h.2.2.2 m _ hγ fun k => (π k).injective.ne (by decide))
        exact congrArg _ (hπ (π k))
    · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (sum_link_projectiveSpace p q t π hγ)
      show ((1 : ℤ) * _) • (1 : ℤ) • _ = _
      rw [one_mul, one_smul]

/-! ### The double of a tetrahedron -/

/-- The double of a tetrahedron with the same labels on both tetrahedra. -/
def doubleCycle (g : Fin 4 → PSL(2, ℂ)) (hg : Function.Injective g) : LabelledCycle where
  toOrderedGluing := double
  sign := StrongFlatteningSanity.signs
  isOrientation := NormalPathSanity.isOrientation_double.1
  label _ := g
  label_injective _ := hg
  exists_mul_label f := ⟨1, fun k => by rw [one_mul]; rfl⟩

/-- The orders of the vertices in the two passages around the edge from `σ 0` to `σ 1`. -/
def edgeOrder (σ : Equiv.Perm (Fin 4)) : Fin 2 → Equiv.Perm (Fin 4) :=
  ![σ, σ * Equiv.swap 2 3]

/-- The path around an edge of the double is in the star of its end. -/
theorem isLinkCurve_edgeOrder : ∀ σ : Equiv.Perm (Fin 4), double.IsLinkCurve
    (fun k => ((![0, 1] : Fin 2 → Fin 2) k, edgeOrder σ k 2, edgeOrder σ k 3))
    fun k => edgeOrder σ k 0 := by
  unfold OrderedGluing.IsLinkCurve OrderedGluing.IsNormalPath
  decide

/-- **All strong flattenings of the labelled double**: both tetrahedra carry one flattening, and it
is one of the cross-ratio of the points to which the labels send `z`. -/
theorem isStrongFlattening_doubleCycle_iff (g : Fin 4 → PSL(2, ℂ)) (hg : Function.Injective g)
    (z : ℙ ℂ (Fin 2 → ℂ)) (F : Fin 2 → Flattening) :
    (doubleCycle g hg).IsStrongFlattening z F ↔ F 0 = F 1 ∧
      ∃ h : Function.Injective fun i => (OnePoint.equivProjectivization ℂ).symm (g i • z),
        (F 0).z = PreBloch.shape _ h := by
  constructor
  · intro h
    obtain ⟨h₀, e₀⟩ := h.shape_eq (0 : Fin 2)
    obtain ⟨h₁, e₁⟩ := h.shape_eq (1 : Fin 2)
    refine ⟨?_, h₀, e₀⟩
    have hz : (F 0).z = (F 1).z := e₀.trans e₁.symm
    have l : ∀ σ : Equiv.Perm (Fin 4),
        (F 0).edgeParam (σ 0) (σ 1) = (F 1).edgeParam (σ 0) (σ 1) := fun σ => by
      have h' := h.star_eq_zero _ _ (isLinkCurve_edgeOrder σ)
      have s₀ : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 0 := by decide
      have s₁ : (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 := by decide
      have hs : Equiv.Perm.sign (σ * Equiv.swap 2 3) = -Equiv.Perm.sign σ := by
        rw [map_mul, Equiv.Perm.sign_swap (by decide), mul_neg_one]
      rw [Fin.sum_univ_two] at h'
      change ((1 : ℤ) * Equiv.Perm.sign σ) • (1 : ℤ) • (F 0).edgeParam (σ 0) (σ 1) +
        ((-1 : ℤ) * Equiv.Perm.sign (σ * Equiv.swap 2 3)) • (-1 : ℤ) •
          (F 1).edgeParam (σ (Equiv.swap 2 3 0)) (σ (Equiv.swap 2 3 1)) = 0 at h'
      rw [hs, s₀, s₁] at h'
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] at h' <;>
        simp at h'
      · linear_combination h'
      · linear_combination -h'
    have l₀ : (F 0).edgeParam 0 1 = (F 1).edgeParam 0 1 := l 1
    have l₁ : (F 0).edgeParam 0 3 = (F 1).edgeParam 0 3 := l (Equiv.swap 1 3)
    simp [Flattening.edgeParam, edgePair, Flattening.logParam, hz] at l₀ l₁
    exact ext hz l₀ l₁
  · rintro ⟨hF, h, e⟩
    refine (isStrongFlattening_iff (doubleCycle g hg) z F).2 ?_
    have hF' : F = fun _ => F 0 := funext <| Fin.forall_fin_two.2 ⟨rfl, hF.symm⟩
    rw [hF']
    exact ⟨fun t => ⟨h, e⟩, (StrongFlatteningSanity.isStrongFlattening_double (F 0)).1⟩

/-- The double of the tetrahedron with the vertices `0`, `1`, `2`, `3` has the strong flattenings
`(3/4; p, q)`, `(3/4; p, q)`. -/
theorem isStrongFlattening_translationLabel_iff (F : Fin 2 → Flattening) :
    (doubleCycle translationLabel translationLabel_injective).IsStrongFlattening
        (OnePoint.equivProjectivization ℂ ((0 : ℂ) : OnePoint ℂ)) F ↔
      F 0 = F 1 ∧ (F 0).z.1 = 3 / 4 := by
  rw [isStrongFlattening_doubleCycle_iff]
  simp only [translationLabel_smul]
  refine and_congr_right fun _ => ⟨?_, fun h =>
    ⟨injective_natCast, Subtype.ext (h.trans shape_translationLabel.symm)⟩⟩
  rintro ⟨_, h⟩
  rw [h, shape_translationLabel]

end FurtherNotions.LabelledCycleSanity

end
