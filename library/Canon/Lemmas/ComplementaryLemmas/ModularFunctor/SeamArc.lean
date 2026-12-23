import Canon.AlgebraicTopology.TQFT.ModularFunctor.BasicData
import Canon.Lemmas.ComplementaryLemmas.LogChange
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PantsPairGluing

/-!
# Seams of glued surfaces and the moves that carry seams to seams

Two pairs of pants are glued along their circles `0`.  The seams `2` and `0` of the two copies fit
together to arcs that cross the joining circle, the seams `1` do not meet it.  The move `F` carries
the latter to the former.  In every representative of its mapping class this can be seen from the
change of the logarithm of a function without zeros, which depends on the homotopy class only.

## Main results

* `ComplementaryLemmas.eq_of_isotopic_param`: isotopic homeomorphisms agree on the boundary circles.
* `ComplementaryLemmas.incl_eq_iff`: which points become equal in a surface glued from two parts.
* `ComplementaryLemmas.exists_logChange_fMove`: the winding of the image of the seam `1` under a move `F`.
-/

open Set Topology ExtendedSurface ModularFunctor StandardSurfaceConstruction unitInterval
open ModularFunctor.LabelSet

noncomputable section

namespace ComplementaryLemmas

variable {L : Type} [ModularFunctor.LabelSet L]

section Isotopy

variable {Y₁ Y₂ : ExtendedSurface} [Finite Y₂.boundaryIndex] {f g : Homeo Y₁ Y₂}

/-- An isotopy does not move the points of the boundary circles. -/
theorem isotopy_param {H : ContinuousMap.Homotopy
      (⟨f.toHomeomorph, f.toHomeomorph.continuous⟩ : C(Y₁.carrier, Y₂.carrier))
      ⟨g.toHomeomorph, g.toHomeomorph.continuous⟩}
    (hH : ∀ s, ∃ k : Homeo Y₁ Y₂, ∀ x, H (s, x) = k.toHomeomorph x) (i : Y₁.boundaryIndex)
    (t : stdPLCircle) (s s' : I) : H (s, Y₁.param i t) = H (s', Y₁.param i t) := by
  have : T2Space Y₂.carrier := (IsoLaws_h.2.2.2 _).2
  refine isPreconnected_univ.constant_of_mapsTo (T := range fun j => Y₂.param j t) ?_
    (f := fun s => H (s, Y₁.param i t)) (by fun_prop) (fun s _ => ?_) (mem_univ s) (mem_univ s')
  · exact (Set.finite_range _).isDiscrete
  · obtain ⟨k, hk⟩ := hH s
    obtain ⟨j, hj⟩ := k.map_param i
    exact ⟨j, ((hk _).trans (hj t)).symm⟩

/-- Isotopic homeomorphisms agree on the boundary circles. -/
theorem eq_of_isotopic_param (h : Isotopic f g) (i : Y₁.boundaryIndex) (t : stdPLCircle) :
    f.toHomeomorph (Y₁.param i t) = g.toHomeomorph (Y₁.param i t) := by
  obtain ⟨H, hH⟩ := h
  simpa using isotopy_param hH i t 0 1

/-- The change of the logarithm of a function along the image of an arc between boundary circles
depends on the isotopy class only. -/
theorem logChange_of_isotopic (h : Isotopic f g) {φ : Y₂.carrier → ℂ} (hφ : Continuous φ)
    (hφ0 : ∀ x, φ x ≠ 0) {γ : I → Y₁.carrier} (hγ : Continuous γ) {i j : Y₁.boundaryIndex}
    {s t : stdPLCircle} (h0 : γ 0 = Y₁.param i s) (h1 : γ 1 = Y₁.param j t) :
    logChange (fun u => φ (f.toHomeomorph (γ u))) =
      logChange fun u => φ (g.toHomeomorph (γ u)) := by
  obtain ⟨H, hH⟩ := h
  have key := logChange_square (F := fun p : I × I => φ (H (p.1, γ p.2))) (by fun_prop)
    fun p => hφ0 _
  have c0 : (fun s => φ (H (s, γ 0))) = fun _ => φ (H (0, γ 0)) := funext fun s => by
    rw [h0, isotopy_param hH]
  have c1 : (fun s => φ (H (s, γ 1))) = fun _ => φ (H (0, γ 1)) := funext fun s => by
    rw [h1, isotopy_param hH]
  simp only [c0, c1, logChange_const _ (hφ0 _), sub_self, ContinuousMap.Homotopy.apply_one,
    ContinuousMap.Homotopy.apply_zero, ContinuousMap.coe_mk] at key
  exact (sub_eq_zero.1 key).symm

end Isotopy

section Gluing

variable {Y₁ Y₂ : ExtendedSurface} {i₁ : Y₁.boundaryIndex} {i₂ : Y₂.boundaryIndex}
  {l : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex → L} (G : PairGluing Y₁ Y₂ i₁ i₂ l)

/-- The map to the glued surface is continuous. -/
theorem continuous_incl : Continuous G.incl :=
  G.equiv.symm.continuous.comp ((G.surface.gluingMap _).continuous.comp G.split.symm.continuous)

/-- The map to the glued surface is onto. -/
theorem surjective_incl : Function.Surjective G.incl :=
  G.equiv.symm.surjective.comp (Quot.mk_surjective.comp G.split.symm.surjective)

/-- Corresponding points of the two glued circles become equal. -/
theorem incl_glued_param (t : stdPLCircle) : G.incl (.inl (Y₁.param i₁ t)) =
    G.incl (.inr (Y₂.param i₂ (stdPLCircle.reflect t))) := by
  classical
  have hne : G.circle (.inl i₁) ≠ G.circle (.inr i₂) := G.circle.injective.ne Sum.inl_ne_inr
  refine congrArg G.equiv.symm (Quot.sound ⟨G.circle (.inl i₁), ⟨?_, ?_⟩, t, stdPLCircle.reflect t,
    stdPLCircle.reflectLinear_apply _, ?_, ?_⟩)
  · rw [Equiv.swap_apply_left]
    exact hne.symm
  · exact Equiv.swap_apply_self ..
  · rw [Homeomorph.symm_apply_eq, G.split_param]
    rfl
  · rw [Homeomorph.symm_apply_eq, Equiv.swap_apply_left, G.split_param]
    rfl

/-- The points that are glued to each other. -/
inductive Glued (i₁ : Y₁.boundaryIndex) (i₂ : Y₂.boundaryIndex) :
    Y₁.carrier ⊕ Y₂.carrier → Y₁.carrier ⊕ Y₂.carrier → Prop
  | refl (y) : Glued i₁ i₂ y y
  | inl (t) : Glued i₁ i₂ (.inl (Y₁.param i₁ t)) (.inr (Y₂.param i₂ (stdPLCircle.reflect t)))
  | inr (t) : Glued i₁ i₂ (.inr (Y₂.param i₂ (stdPLCircle.reflect t))) (.inl (Y₁.param i₁ t))

/-- The relation is symmetric. -/
theorem Glued.symm {a b : Y₁.carrier ⊕ Y₂.carrier} (h : Glued i₁ i₂ a b) : Glued i₁ i₂ b a := by
  cases h with
  | refl => exact .refl _
  | inl t => exact .inr t
  | inr t => exact .inl t

/-- The relation is transitive. -/
theorem Glued.trans {a b c : Y₁.carrier ⊕ Y₂.carrier} (h : Glued i₁ i₂ a b)
    (h' : Glued i₁ i₂ b c) : Glued i₁ i₂ a c := by
  have hr : Function.Injective stdPLCircle.reflect := fun s t hst => by
    rw [← stdPLCircle.reflect_reflect s, hst, stdPLCircle.reflect_reflect]
  cases h with
  | refl => exact h'
  | inl t =>
    generalize hb : (Sum.inr (Y₂.param i₂ (stdPLCircle.reflect t)) : Y₁.carrier ⊕ Y₂.carrier) = b
      at h'
    cases h' with
    | refl => exact hb ▸ .inl t
    | inl t' => exact absurd hb Sum.inr_ne_inl
    | inr t' => rw [hr (Y₂.param_injective i₂ (Sum.inr_injective hb))]; exact .refl _
  | inr t =>
    generalize hb : (Sum.inl (Y₁.param i₁ t) : Y₁.carrier ⊕ Y₂.carrier) = b at h'
    cases h' with
    | refl => exact hb ▸ .inr t
    | inl t' => rw [Y₁.param_injective i₁ (Sum.inl_injective hb)]; exact .refl _
    | inr t' => exact absurd hb Sum.inl_ne_inr

/-- Two points become equal if and only if they are equal or corresponding points of the glued
circles. -/
theorem incl_eq_iff (y y' : Y₁.carrier ⊕ Y₂.carrier) :
    G.incl y = G.incl y' ↔ Glued i₁ i₂ y y' := by
  classical
  constructor
  · intro h
    have h' := Quot.eqvGen_exact (G.equiv.symm.injective h)
    suffices H : ∀ z z', Relation.EqvGen (G.surface.GluingRel
        (Equiv.swap (G.circle (.inl i₁)) (G.circle (.inr i₂)))) z z' →
        Glued i₁ i₂ (G.split z) (G.split z') by
      simpa using H _ _ h'
    intro z z' hz
    induction hz with
    | rel z z' hz =>
      obtain ⟨i, hi, s, t, hst, rfl, rfl⟩ := hz
      obtain rfl : t = stdPLCircle.reflect s :=
        Subtype.ext (hst.trans (stdPLCircle.reflectLinear_apply _).symm)
      by_cases h1 : i = G.circle (.inl i₁)
      · subst h1
        rw [Equiv.swap_apply_left, G.split_param, G.split_param]
        exact .inl s
      by_cases h2 : i = G.circle (.inr i₂)
      · subst h2
        rw [Equiv.swap_apply_right, G.split_param, G.split_param]
        have := Glued.inr (Y₁ := Y₁) (Y₂ := Y₂) (i₁ := i₁) (i₂ := i₂) (stdPLCircle.reflect s)
        rwa [stdPLCircle.reflect_reflect] at this
      exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hi.1
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · rintro (- | t | t)
    exacts [rfl, incl_glued_param G t, (incl_glued_param G t).symm]

/-- Points of different parts are glued on the two circles only. -/
theorem glued_inl_inr {x : Y₁.carrier} {y : Y₂.carrier} (h : Glued i₁ i₂ (.inl x) (.inr y)) :
    ∃ t, x = Y₁.param i₁ t ∧ y = Y₂.param i₂ (stdPLCircle.reflect t) := by
  cases h with
  | inl t => exact ⟨t, rfl, rfl⟩

/-- Points of the first part are not glued to each other. -/
theorem glued_inl_inl {x x' : Y₁.carrier} (h : Glued i₁ i₂ (.inl x) (.inl x')) : x = x' := by
  cases h with
  | refl => rfl

/-- Points of the second part are not glued to each other. -/
theorem glued_inr_inr {y y' : Y₂.carrier} (h : Glued i₁ i₂ (.inr y) (.inr y')) : y = y' := by
  cases h with
  | refl => rfl

/-- The glued surface has finitely many circles if the two parts have. -/
theorem finite_boundaryIndex_glued [Finite Y₁.boundaryIndex] [Finite Y₂.boundaryIndex]
    (t : stdPLCircle) : Finite G.glued.toExtendedSurface.boundaryIndex := by
  obtain ⟨-, -, -, -, h⟩ := G.isGluingVia
  choose c _ hc using h
  have : Finite G.surface.boundaryIndex := .of_equiv _ G.circle
  exact .of_injective c fun j j' hj => TwoPants.circle_eq_of_param_eq _ (s := t) (t := t)
    (G.equiv.injective ((hc j t).trans (hj ▸ (hc j' t).symm)))

/-- The outer circles of the two parts are circles of the glued surface. -/
theorem exists_incl_eq_param (i : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex) (h1 : i ≠ .inl i₁)
    (h2 : i ≠ .inr i₂) : ∃ j, ∀ t, G.incl (i.map (Y₁.param · t) (Y₂.param · t)) =
      G.glued.toExtendedSurface.param j t := by
  obtain ⟨j, hj⟩ := G.exists_param_eq i h1 h2
  refine ⟨j, fun t => ?_⟩
  rw [PairGluing.incl, Homeomorph.symm_apply_eq, hj, ← G.split_param, Homeomorph.symm_apply_apply]

end Gluing

section Seam

variable {P : StandardSurface 3} (S : P.Seams)

/-- The reflection changes the sign of the angle. -/
theorem reflect_circle_symm (x : ℝ) : stdPLCircle.reflect (P.circle.symm (Circle.exp x)) =
    P.circle.symm (Circle.exp (-x)) := by
  refine P.circle.injective (Circle.ext ?_)
  rw [P.circle_reflect, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Circle.exp_neg,
    Circle.coe_inv_eq_conj]

/-- The two ends of a seam on a circle are different points. -/
theorem angle_ne : P.circle.symm (Circle.exp S.angle) ≠ P.circle.symm (Circle.exp (-S.angle)) := by
  intro h
  have h1 := congrArg (fun w : Circle => (w : ℂ).im) (P.circle.symm.injective h)
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h1
  have h2 := Real.sin_pos_of_pos_of_lt_pi S.angle_mem.1 S.angle_mem.2
  rw [Real.sin_neg] at h1
  linarith

/-- Two seams have no common point. -/
theorem seam_eq_seam {j k : Fin 3} {u v : I} (h : S.seam j u = S.seam k v) : j = k ∧ u = v := by
  obtain rfl : j = k := by
    by_contra hjk
    exact Set.disjoint_left.1 (S.pairwise_disjoint hjk) ⟨u, rfl⟩ ⟨v, h.symm⟩
  exact ⟨rfl, (S.isEmbedding j).injective h⟩

/-- The seams `0` and `2` end on the circle `0`. -/
theorem seam_eq_param_zero {j : Fin 3} {u : I} {t : stdPLCircle}
    (h : S.seam j u = P.param (P.numbering 0) t) :
    (j = 0 ∧ u = 0 ∧ t = P.circle.symm (Circle.exp S.angle)) ∨
      (j = 2 ∧ u = 1 ∧ t = P.circle.symm (Circle.exp (-S.angle))) := by
  rcases S.seam_interior j u _ t h with rfl | rfl
  · rw [S.seam_zero] at h
    obtain rfl := P.numbering.injective (TwoPants.circle_eq_of_param_eq _ h)
    exact .inl ⟨rfl, rfl, (P.param_injective _ h).symm⟩
  · rw [S.seam_one] at h
    have h1 := P.numbering.injective (TwoPants.circle_eq_of_param_eq _ h)
    obtain rfl : j = 2 := by
      revert h1
      fin_cases j <;> simp
    exact .inr ⟨rfl, rfl, (P.param_injective _ h).symm⟩

/-- A point of the first or of the second copy. -/
def copySide {α : Type*} (e : Bool) (x : α) : α ⊕ α := bif e then .inl x else .inr x

variable {l l' : P.boundaryIndex ⊕ P.boundaryIndex → L}
  (G : PairGluing P.toExtendedSurface P.toExtendedSurface (P.numbering 0) (P.numbering 0) l)
  (G' : PairGluing P.toExtendedSurface P.toExtendedSurface (P.numbering 0) (P.numbering 0) l')

/-- The common points of the seams of the two copies in the glued surface. -/
theorem incl_copySide_seam {e e' : Bool} {j k : Fin 3} {u v : I}
    (h : G.incl (copySide e (S.seam j u)) = G.incl (copySide e' (S.seam k v))) :
    (e = e' ∧ j = k ∧ u = v) ∨
      (e ≠ e' ∧ ((j = 0 ∧ u = 0 ∧ k = 2 ∧ v = 1) ∨ (j = 2 ∧ u = 1 ∧ k = 0 ∧ v = 0))) := by
  have key : ∀ {j k : Fin 3} {u v : I},
      Glued (P.numbering 0) (P.numbering 0) (.inl (S.seam j u)) (.inr (S.seam k v)) →
      (j = 0 ∧ u = 0 ∧ k = 2 ∧ v = 1) ∨ (j = 2 ∧ u = 1 ∧ k = 0 ∧ v = 0) := fun h => by
    obtain ⟨t, h1, h2⟩ := glued_inl_inr h
    rcases seam_eq_param_zero S h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases seam_eq_param_zero S h2 with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩ <;>
      rw [reflect_circle_symm] at h3
    · exact absurd h3.symm (angle_ne S)
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl, rfl, rfl⟩
    · rw [neg_neg] at h3
      exact absurd h3 (angle_ne S)
  rw [incl_eq_iff] at h
  cases e <;> cases e'
  · exact .inl ⟨rfl, seam_eq_seam S (glued_inr_inr h)⟩
  · refine .inr ⟨by simp, ?_⟩
    rcases key h.symm with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    exacts [.inr ⟨h3, h4, h1, h2⟩, .inl ⟨h3, h4, h1, h2⟩]
  · exact .inr ⟨by simp, key h⟩
  · exact .inl ⟨rfl, seam_eq_seam S (glued_inl_inl h)⟩

/-- The seam `2` of one copy goes on as the seam `0` of the other. -/
theorem incl_copySide_seam_join (e : Bool) :
    G.incl (copySide e (S.seam 2 1)) = G.incl (copySide (!e) (S.seam 0 0)) := by
  have h0 := S.seam_zero 0
  have h2 : S.seam 2 1 = P.param (P.numbering 0) (P.circle.symm (Circle.exp (-S.angle))) :=
    S.seam_one 2
  cases e
  · have := incl_glued_param G (P.circle.symm (Circle.exp S.angle))
    rw [reflect_circle_symm] at this
    simpa only [copySide, h0, h2, cond_false, cond_true, Bool.not_false] using this.symm
  · have := incl_glued_param G (P.circle.symm (Circle.exp (-S.angle)))
    rw [reflect_circle_symm, neg_neg] at this
    simpa only [copySide, h0, h2, cond_false, cond_true, Bool.not_true] using this

/-- A map of glued surfaces goes with the move `F` on the outer circles. -/
def FollowsF (h : G.glued.toExtendedSurface.carrier → G'.glued.toExtendedSurface.carrier) : Prop :=
  ∀ k : Fin 3 ⊕ Fin 3, k ≠ .inl 0 → k ≠ .inr 0 → ∀ t,
    h (G.incl (k.map (fun j => P.param (P.numbering j) t) fun j => P.param (P.numbering j) t)) =
      G'.incl ((fMoveCircle k).map (fun j => P.param (P.numbering j) t)
        fun j => P.param (P.numbering j) t)

variable {G G'}

/-- **A move that carries seams to seams** takes the seam that does not meet the joining circle to
one that crosses it: the logarithm of a function changes along the image of the seam `1` of one
copy as along the seam `2` of the other copy, followed by the seam `0` of the first. -/
theorem logChange_seam {h : G.glued.toExtendedSurface.carrier → G'.glued.toExtendedSurface.carrier}
    (hc : Continuous h) (hF : FollowsF G G' h) (hS : h '' G.seamSet S S = G'.seamSet S S)
    {f : G'.glued.toExtendedSurface.carrier → ℂ} (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0)
    (e : Bool) : logChange (fun u => f (h (G.incl (copySide (!e) (S.seam 1 u))))) =
      logChange (fun u => f (G'.incl (copySide e (S.seam 2 u)))) +
        logChange fun u => f (G'.incl (copySide (!e) (S.seam 0 u))) := by
  have : CompactSpace G'.glued.toExtendedSurface.carrier := (IsoLaws_h.2.2.2 _).1
  have : T2Space G'.glued.toExtendedSurface.carrier := (IsoLaws_h.2.2.2 _).2
  have hside (e : Bool) : Continuous (copySide e : P.carrier → P.carrier ⊕ P.carrier) := by
    cases e
    exacts [continuous_inr, continuous_inl]
  have harc : ∀ (q : Bool × Fin 3), Continuous fun u => G'.incl (copySide q.1 (S.seam q.2 u)) :=
    fun q => (continuous_incl G').comp ((hside _).comp (S.seam _).continuous)
  refine logChange_eq_add hf hf0 (harc (e, 2)) (harc (!e, 0))
    (hc.comp ((continuous_incl G).comp ((hside _).comp (S.seam _).continuous)))
    (fun u v huv => ?_) (fun u v huv => ?_) (incl_copySide_seam_join S G' e) (fun u v huv => ?_)
    (R := ⋃ q ∈ {q : Bool × Fin 3 | q ≠ (e, 2) ∧ q ≠ (!e, 0)},
      range fun u => G'.incl (copySide q.1 (S.seam q.2 u)))
    ((Set.toFinite _).isClosed_biUnion fun q _ => (isCompact_range (harc q)).isClosed)
    (fun u hu => ?_) (fun u hu => ?_) (fun u => ?_) ?_ ?_
  · rcases incl_copySide_seam S G' huv with ⟨-, -, h⟩ | ⟨h, -⟩
    exacts [h, absurd rfl h]
  · rcases incl_copySide_seam S G' huv with ⟨-, -, h⟩ | ⟨h, -⟩
    exacts [h, absurd rfl h]
  · rcases incl_copySide_seam S G' huv with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h1, -, h2⟩⟩
    exacts [absurd h (Bool.self_ne_not e), absurd h (by decide), ⟨h1, h2⟩]
  · obtain ⟨⟨d, j⟩, ⟨hq, hq'⟩, v, hv⟩ := mem_iUnion₂.1 hu
    rcases incl_copySide_seam S G' hv with ⟨h1, h2, -⟩ | ⟨h, ⟨h1, -⟩ | ⟨-, -, h1, -⟩⟩
    · exact hq (Prod.ext h1 h2)
    · exact hq' (Prod.ext (Bool.eq_not.2 h) h1)
    · exact absurd h1 (by decide)
  · obtain ⟨⟨d, j⟩, ⟨hq, hq'⟩, v, hv⟩ := mem_iUnion₂.1 hu
    rcases incl_copySide_seam S G' hv with ⟨h1, h2, -⟩ | ⟨h, ⟨-, -, h1, -⟩ | ⟨h1, -⟩⟩
    · exact hq' (Prod.ext h1 h2)
    · exact absurd h1 (by decide)
    · exact hq (Prod.ext (by cases e <;> cases d <;> simp_all) h1)
  · have hmem : h (G.incl (copySide (!e) (S.seam 1 u))) ∈ G'.seamSet S S := by
      rw [← hS]
      refine mem_image_of_mem h (mem_image_of_mem G.incl ?_)
      cases e
      exacts [.inl ⟨_, mem_iUnion.2 ⟨1, u, rfl⟩, rfl⟩, .inr ⟨_, mem_iUnion.2 ⟨1, u, rfl⟩, rfl⟩]
    obtain ⟨q, v, hv⟩ : ∃ (q : Bool × Fin 3) (v : I), G'.incl (copySide q.1 (S.seam q.2 v)) =
        h (G.incl (copySide (!e) (S.seam 1 u))) := by
      obtain ⟨y, hy, hy'⟩ := hmem
      rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hx
        exact ⟨(true, j), v, hy'⟩
      · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hx
        exact ⟨(false, j), v, hy'⟩
    by_cases h1 : q = (e, 2)
    · exact .inl (.inl ⟨v, by rw [← hv, h1]⟩)
    by_cases h2 : q = (!e, 0)
    · exact .inl (.inr ⟨v, by rw [← hv, h2]⟩)
    exact .inr (mem_iUnion₂.2 ⟨q, ⟨h1, h2⟩, v, hv⟩)
  · rw [S.seam_zero, S.seam_zero]
    cases e
    exacts [hF (.inl 1) (by simp) (by simp) _, hF (.inr 1) (by simp) (by simp) _]
  · rw [S.seam_one, S.seam_one]
    cases e
    exacts [hF (.inl 2) (by simp) (by simp) _, hF (.inr 2) (by simp) (by simp) _]

end Seam

/-- **The move `F` carries a seam that does not meet the joining circle to one that crosses it**:
this holds, up to homotopy, for every homeomorphism in its mapping class. -/
theorem exists_logChange_fMove {P : StandardSurface 3} {a b c d : L} (F : FMove P a b c d)
    {k : Homeo F.source.glued.toExtendedSurface F.target.glued.toExtendedSurface}
    (hk : (Quot.mk _ k : MappingClass _ _) = F.move.toExtendedMorphism.mappingClass) :
    ∃ S : P.Seams, ∀ (e : Bool) (f : F.target.glued.toExtendedSurface.carrier → ℂ), Continuous f →
      (∀ x, f x ≠ 0) →
      logChange (fun u => f (k.toHomeomorph (F.source.incl (copySide (!e) (S.seam 1 u))))) =
        logChange (fun u => f (F.target.incl (copySide e (S.seam 2 u)))) +
          logChange fun u => f (F.target.incl (copySide (!e) (S.seam 0 u))) := by
  obtain ⟨S, h, hh, hF, hS⟩ := F.map_seams
  refine ⟨S, fun e f hf hf0 => ?_⟩
  have hiso : Isotopic k h :=
    (isotopyLaws.1 _ _).eqvGen_iff.1 (Quot.eqvGen_exact (hk.trans hh.symm))
  have : Finite P.boundaryIndex := .of_equiv _ P.numbering
  have := finite_boundaryIndex_glued F.target (P.circle.symm 1)
  have hside : Continuous (copySide (!e) : P.carrier → P.carrier ⊕ P.carrier) := by
    cases e
    exacts [continuous_inl, continuous_inr]
  have hend : ∀ j : Fin 3, j ≠ 0 → ∀ t, ∃ i,
      F.source.incl (copySide (!e) (P.param (P.numbering j) t)) =
        F.source.glued.toExtendedSurface.param i t := fun j hj t => by
    have hj' : P.numbering j ≠ P.numbering 0 := P.numbering.injective.ne hj
    cases e
    · obtain ⟨i, hi⟩ := exists_incl_eq_param F.source (.inl (P.numbering j))
        (fun h => hj' (Sum.inl_injective h)) Sum.inl_ne_inr
      exact ⟨i, hi t⟩
    · obtain ⟨i, hi⟩ := exists_incl_eq_param F.source (.inr (P.numbering j))
        Sum.inr_ne_inl fun h => hj' (Sum.inr_injective h)
      exact ⟨i, hi t⟩
  obtain ⟨i, hi⟩ := hend 1 (by decide) (P.circle.symm (Circle.exp S.angle))
  obtain ⟨j, hj⟩ := hend 2 (by decide) (P.circle.symm (Circle.exp (-S.angle)))
  rw [logChange_of_isotopic hiso hf hf0 (γ := fun u => F.source.incl (copySide (!e) (S.seam 1 u)))
    ((continuous_incl F.source).comp (hside.comp (S.seam 1).continuous)) (i := i) (j := j)
    ((congrArg (fun x => F.source.incl (copySide (!e) x)) (S.seam_zero 1)).trans hi)
    ((congrArg (fun x => F.source.incl (copySide (!e) x)) (S.seam_one 1)).trans hj)]
  exact logChange_seam S h.toHomeomorph.continuous hF hS hf hf0 e

end ComplementaryLemmas
