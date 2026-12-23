/-
Composition of top-substantial series with identity struts, and the transport.
-/
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.StackProduct
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SeriesTranslation
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The transport of a composite

For series `id * U` and `id * V` with `U`, `V` without struts the composite in the category of
top-substantial diagrams is `id` times the stack of `U` and `V`: the translation rule moves the
identity struts out of the pairing.  The transport thus carries composition to the product.

## Main results

* `TsA.component_comp_id_mul`: the strut-free part of the composite.
* `SymplecticJacobi.Series.component_chiInverseSPhi`: a term of the transport from a truncation.
* `SymplecticJacobi.Series.component_chiInverseSPhi_comp`: composition goes to the product.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts SymplecticJacobi

variable {C D : Type} {g : ℕ}

namespace DiagramSpace

/-- A product has no strut exactly when the factors have none. -/
theorem keepY_mul_eq (x y : DiagramSpace ℚ C) :
    keepY C (x * y) = keepY C x * keepY C y := by
  refine LinearMap.congr_fun₂ (f := (mulHom ℚ C).compr₂ (keepY C))
    (g := (mulHom ℚ C).compl₁₂ (keepY C) (keepY C))
    (hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulHom_of_of, keep_of]
  by_cases hs : (G.sum H).LegsOnVertices
  · have hG : G.LegsOnVertices := fun l => by
      obtain ⟨p, hp⟩ := hs (Sum.inl l)
      rcases hq : G.pair (Sum.inr l) with q | q
      · exact ⟨q, rfl⟩
      · have h := (Diagram.sum_pair_inl G H (Sum.inr l)).symm
        rw [hq, Diagram.sumEquiv_inl_inr, Diagram.sumEquiv_inl_inr, hp] at h
        simp at h
    have hH : H.LegsOnVertices := fun l => by
      obtain ⟨p, hp⟩ := hs (Sum.inr l)
      rcases hq : H.pair (Sum.inr l) with q | q
      · exact ⟨q, rfl⟩
      · have h := (Diagram.sum_pair_inr G H (Sum.inr l)).symm
        rw [hq, Diagram.sumEquiv_inr_inr, Diagram.sumEquiv_inr_inr, hp] at h
        simp at h
    rw [if_pos ((isSubstantial_univ_iff _ _).2 hs), if_pos ((isSubstantial_univ_iff _ _).2 hG),
      if_pos ((isSubstantial_univ_iff _ _).2 hH), mulHom_of_of]
  · rw [if_neg (mt (isSubstantial_univ_iff _ _).1 hs)]
    split_ifs with hG hH
    · exact absurd (((isSubstantial_univ_iff _ _).1 hG).sum ((isSubstantial_univ_iff _ _).1 hH)) hs
    all_goals simp

/-- A strut is no diagram without struts. -/
theorem keepY_strut (a b : C) : keepY C (strut ℚ a b) = 0 := by
  rw [strut_eq, keep_of, if_neg]
  rw [isSubstantial_univ_iff]
  intro h
  obtain ⟨p, hp⟩ := h (Sum.inl ())
  exact p.1.elim0

/-- A combination without struts is substantial for all colours. -/
theorem keepY_mem_substantialPart (T : Set C) (x : DiagramSpace ℚ C) :
    keepY C x ∈ substantialPart ℚ T := by
  have key : (substantialPart ℚ T).mkQ.comp (keepY C) = 0 := by
    refine hom_ext fun n L _ _ G col => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, keep_of]
    split_ifs with h
    · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact of_mem_substantialPart fun l l' hl hT => h l l' hl ⟨trivial, trivial⟩
    · exact map_zero _
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun key x)

/-- The colours of two factors as those of the pairing that composes them. -/
def composeColours (g : ℕ) :
    (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g) :=
  Sum.elim (pairingInl ∘ Sum.swap) pairingInr

theorem rightWeight_crossWeight_composeColours :
    (fun z => rightWeight (crossWeight ℚ (Fin g)) (z.map (composeColours g))) = stackWeight g := by
  funext z
  induction z using Sym2.ind with
  | _ a b =>
    rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
      simp [composeColours, pairingInl, pairingInr, crossWeight_mk, stackWeight, stackWeight.pair,
        eq_comm]

variable (g) in
/-- The change of colours that takes the identity struts out of a pairing. -/
abbrev linkShift : (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g) →
    (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g) → ℚ :=
  shiftColours (crossWeight ℚ (Fin g)) (fun _ => 1) id id

/-- Only the glued colours give glued colours, each only itself. -/
theorem linkShift_apply (d d' : (Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) :
    linkShift g d d' = (if d' = d then 1 else 0) +
      Sum.elim (fun _ => 0) (fun s => if d' = Sum.inl (Sum.swap s) then 1 else 0) d := by
  rcases d with c | s
  · simp [linkShift, shiftColours, shiftMatrix, Pi.single_apply]
  · rw [linkShift, shiftColours, Pi.add_apply]
    congr 1
    · simp [Pi.single_apply]
    simp only [shiftMatrix, Matrix.of_apply, id, rightWeight_inr, crossWeight_mk, Sum.elim_inr,
      one_mul]
    rw [Finset.sum_eq_single (Sum.swap s)]
    · simp [eq_comm]
    · intro i _ hi
      have : ¬ Sum.swap i = s := fun h => hi (by rw [← h, Sum.swap_swap])
      simp [this]
    · simp

theorem mixWeight_linkShift :
    mixWeight (linkShift g) (rightWeight (crossWeight ℚ (Fin g))) =
      rightWeight (crossWeight ℚ (Fin g)) := by
  classical
  funext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [mixWeight_mk, Finset.sum_eq_single (a, b)]
    · rcases a with a | a <;> rcases b with b | b <;> simp [linkShift_apply]
    · rintro ⟨p, q⟩ _ hpq
      rcases p with p | p <;> rcases q with q | q <;> try simp
      rcases a with a | a <;> rcases b with b | b <;> simp [linkShift_apply] at hpq ⊢
      · tauto
    · simp

/-- Keeping the left colours after the change recolours. -/
theorem keepLeft_mix_linkShift (z : DiagramSpace ℚ ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g))) :
    keepLeft ℚ (mix (linkShift g) z) = recolour ℚ (Sum.elim id Sum.swap) z := by
  classical
  refine LinearMap.congr_fun
    (f := (keepLeft ℚ).toLinearMap.comp (mix (linkShift g)).toLinearMap)
    (g := (recolour ℚ (Sum.elim id Sum.swap)).toLinearMap) (hom_ext fun n L _ _ G col => ?_) z
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of]
  rw [show mix (linkShift g) (of ℚ G col) = mixHom (linkShift g) (of ℚ G col) from rfl,
    mixHom_of, map_sum, Finset.sum_eq_single (Sum.inl ∘ Sum.elim id Sum.swap ∘ col)]
  · rw [map_smul, Finset.prod_eq_one, one_smul]
    · exact keepLeft_of G _
    · intro l _
      rcases hl : col l with c | s <;> simp [linkShift_apply, hl]
  · intro f _ hf
    by_cases hp : ∏ l, linkShift g (col l) (f l) = 0
    · rw [hp, zero_smul, map_zero]
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hf
    have := Finset.prod_ne_zero_iff.mp hp l (Finset.mem_univ l)
    rcases hc : f l with c | s
    · exfalso
      rcases hcl : col l with c' | s' <;> simp [linkShift_apply, hc, hcl] at this hl <;> tauto
    · rw [map_smul, keepLeft_of_inr G f hc, smul_zero]
  · simp

/-- **The pairing past the identity struts is the stack.** -/
theorem recolour_swap_wick_linkShift (x y : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    recolour ℚ Sum.swap (wick 0 (crossWeight ℚ (Fin g)) (mix (linkShift g)
      (recolour ℚ pairingInl (recolour ℚ Sum.swap (keepY _ x)) *
        recolour ℚ pairingInr (keepY _ y)))) = stackGlue x y := by
  have h : recolour ℚ pairingInl (recolour ℚ Sum.swap (keepY _ x)) *
      recolour ℚ pairingInr (keepY _ y) = recolour ℚ (composeColours g)
        (recolour ℚ Sum.inl (keepY _ x) * recolour ℚ Sum.inr (keepY _ y)) := by
    simp only [map_mul, recolour_recolour_apply]
    rfl
  rw [wick_apply, glueExp_mix, mixWeight_linkShift, keepLeft_mix_linkShift, h, glueExp_recolour,
    rightWeight_crossWeight_composeColours, recolour_recolour_apply, recolour_recolour_apply,
    stackGlue_apply]
  refine congrArg (fun u => recolour ℚ u _) (funext fun z => ?_)
  rcases z with (i | i) | (i | i) <;> rfl

end DiagramSpace

namespace JacobiSeries

variable {C' S : Type}

/-- A series without struts is substantial for all colours. -/
theorem yPart_mem_substantial (T : Set C) (x : JacobiSeries ℚ C) :
    yPart ℚ C x ∈ substantial ℚ T :=
  mem_substantial.2 fun d => by
    rw [yPart, GradedCompletion.component_mapL]
    exact DiagramSpace.keepY_mem_substantialPart T _

/-- A truncation of a series without struts. -/
theorem truncation_yPart (x : JacobiSeries ℚ C) (M : ℕ) :
    truncation (yPart ℚ C x) M = DiagramSpace.keepY C (truncation x M) := by
  simp only [truncation, map_sum, yPart, GradedCompletion.component_mapL]

variable [Fintype S]

/-- **The pairing of series is a gluing of their union**, as soon as no strut joins two glued
colours in either of them. -/
theorem pairing_eq_wick {X : JacobiSeries ℚ (C ⊕ S)} {Y : JacobiSeries ℚ (C' ⊕ S)}
    (hX : X ∈ substantial ℚ (Set.range Sum.inr)) (hY : Y ∈ substantial ℚ (Set.range Sum.inr)) :
    pairing ℚ C C' S X Y = wick (DiagramSpace.crossWeight ℚ S)
      (recolour ℚ DiagramSpace.pairingInl X * recolour ℚ DiagramSpace.pairingInr Y) := by
  have hP : ∀ {A : Type} {u : A ⊕ S → (C ⊕ C') ⊕ (S ⊕ S)} (Z : JacobiSeries ℚ (A ⊕ S)),
      u ⁻¹' Set.range Sum.inr ⊆ Set.range Sum.inr → Z ∈ substantial ℚ (Set.range Sum.inr) →
      recolour ℚ u Z ∈ substantial ℚ (Set.range Sum.inr) :=
    fun Z hu hZ => recolour_mem_substantial _ hu hZ
  have hX' := hP X (u := DiagramSpace.pairingInl)
    (by rintro (a | a) ⟨b, hb⟩ <;> simp [DiagramSpace.pairingInl] at hb ⊢) hX
  have hY' := hP Y (u := DiagramSpace.pairingInr)
    (by rintro (a | a) ⟨b, hb⟩ <;> simp [DiagramSpace.pairingInr] at hb ⊢) hY
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairing_of_lt Y hX (Nat.lt_succ_self (4 * n)), DiagramSpace.pairing_eq_wick,
    component_wick_mul _ hX' hY' (Nat.lt_succ_self (4 * n)) le_rfl, truncation_recolour,
    truncation_recolour]

end JacobiSeries

namespace TsA

open DiagramSpace (keepY stackGlue)

/-- The strut part of the identity. -/
theorem keepY_component_id (g d : ℕ) :
    keepY _ (GradedCompletion.component _ d (TsA.id ℚ g).1) = if d = 0 then 1 else 0 := by
  rw [TsA.id, JacobiSeries.component_exp_ofHomogeneous, map_smul]
  split_ifs with h
  · subst h
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul,
      DiagramSpace.one_def, DiagramSpace.keep_of, if_pos]
    exact fun l => l.elim0
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [pow_succ', DiagramSpace.keepY_mul_eq, map_sum]
    simp [DiagramSpace.keepY_strut]

/-- **The strut-free part of a composite** of two series made of identity struts and diagrams
without struts. -/
theorem component_comp_id_mul (u v : TsA ℚ g g)
    (hu : u.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ u.1)
    (hv : v.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ v.1) {n M : ℕ} (hM : 4 * n < M) :
    keepY _ (GradedCompletion.component _ n (TsA.comp u v).1) =
      keepY _ (DiagramSpace.degreeProj n
        (stackGlue (JacobiSeries.truncation u.1 M) (JacobiSeries.truncation v.1 M))) := by
  set U := JacobiSeries.yPart ℚ _ u.1 with hU
  set V := JacobiSeries.yPart ℚ _ v.1 with hV
  set P := JacobiSeries.recolour ℚ (DiagramSpace.pairingInl (C' := Fin g))
      (JacobiSeries.recolour ℚ Sum.swap U) *
    JacobiSeries.recolour ℚ (DiagramSpace.pairingInr (C := Fin g)) V with hP
  have hPs : P ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
    rw [hP, hU, hV, JacobiSeries.recolour_recolour_apply]
    exact JacobiSeries.mul_mem_substantial
      (JacobiSeries.recolour_mem_substantial _ (Set.subset_univ _)
        (JacobiSeries.yPart_mem_substantial _ _))
      (JacobiSeries.recolour_mem_substantial _ (Set.subset_univ _)
        (JacobiSeries.yPart_mem_substantial _ _))
  have hX : JacobiSeries.recolour ℚ Sum.swap u.1 ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) u.2
  have hY : v.1 ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
    rw [hv]
    refine JacobiSeries.mul_mem_substantial (JacobiSeries.exp_mem_substantial ?_)
      (JacobiSeries.yPart_mem_substantial _ _)
    exact JacobiSeries.ofHomogeneous_mem_substantial 1
      (Submodule.sum_mem _ fun _ _ => DiagramSpace.strut_mem_substantialPart (by simp))
  have hrec : ∀ {C D : Type} (u : C → D) (a : DiagramSpace.degreePart ℚ C 1)
      (b : DiagramSpace.degreePart ℚ D 1)
      (_ : (b : DiagramSpace ℚ D) = DiagramSpace.recolour ℚ u a),
      JacobiSeries.recolour ℚ u (GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 a)) =
        GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 b) := fun u a b h =>
    (JacobiSeries.recolour_exp_ofHomogeneous u a).trans
      (congrArg _ (congrArg _ (Subtype.ext h.symm)))
  have hE : JacobiSeries.recolour ℚ (DiagramSpace.pairingInl (C' := Fin g))
        (JacobiSeries.recolour ℚ Sum.swap (TsA.id ℚ g).1) *
      JacobiSeries.recolour ℚ (DiagramSpace.pairingInr (C := Fin g)) (TsA.id ℚ g).1 =
      JacobiSeries.shiftExp (fun _ : Fin g ⊕ Fin g => (1 : ℚ)) _root_.id _root_.id := by
    rw [JacobiSeries.recolour_recolour_apply, TsA.id,
      hrec _ _
        ⟨∑ i : Fin g, DiagramSpace.strut ℚ (Sum.inr (Sum.inl i)) (Sum.inl (Sum.inl i)),
          Submodule.sum_mem _ fun _ _ => DiagramSpace.strut_mem_degreePart _ _⟩ ?_,
      hrec _ _
        ⟨∑ i : Fin g, DiagramSpace.strut ℚ (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inr i)),
          Submodule.sum_mem _ fun _ _ => DiagramSpace.strut_mem_degreePart _ _⟩ ?_,
      ← GradedCompletion.exp_add, JacobiSeries.shiftExp, ← map_add]
    · exact congrArg _ (congrArg _ (Subtype.ext (by
        simp [DiagramSpace.shiftStruts, Fintype.sum_sum_type])))
    · rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one]
    · rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one]
    · exact Commute.all _ _
    · simp [map_sum, DiagramSpace.recolour_strut, DiagramSpace.pairingInr,
        DiagramSpace.strut_comm (Sum.inl _)]
    · simp [map_sum, DiagramSpace.recolour_strut, DiagramSpace.pairingInl]
  have hsplit : JacobiSeries.recolour ℚ (DiagramSpace.pairingInl (C' := Fin g))
        (JacobiSeries.recolour ℚ Sum.swap u.1) *
      JacobiSeries.recolour ℚ (DiagramSpace.pairingInr (C := Fin g)) v.1 =
      JacobiSeries.shiftExp (fun _ : Fin g ⊕ Fin g => (1 : ℚ)) _root_.id _root_.id * P := by
    conv_lhs => rw [hu, hv]
    rw [map_mul, map_mul, map_mul, mul_mul_mul_comm, hE]
  have hq : JacobiSeries.recolour ℚ Sum.swap (JacobiSeries.shiftQuadExp
      (DiagramSpace.crossWeight ℚ (Fin g)) (fun _ : Fin g ⊕ Fin g => (1 : ℚ)) _root_.id _root_.id) =
      (TsA.id ℚ g).1 := by
    refine hrec _ _ _ ?_
    simp [DiagramSpace.shiftQuad, DiagramSpace.crossWeight_mk, Fintype.sum_sum_type,
      DiagramSpace.recolour_strut, DiagramSpace.strut_comm (Sum.inl _) (Sum.inr _), ← two_smul ℚ,
      Finset.smul_sum, smul_smul]
  have hR : GradedCompletion.component _ n
      (JacobiSeries.recolour ℚ Sum.swap (JacobiSeries.wick (DiagramSpace.crossWeight ℚ (Fin g))
        (JacobiSeries.mix (DiagramSpace.linkShift g) P))) =
      DiagramSpace.degreeProj n
        (stackGlue (JacobiSeries.truncation u.1 M) (JacobiSeries.truncation v.1 M)) := by
    have hmix : JacobiSeries.mix (DiagramSpace.linkShift g) P ∈
        JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
      rw [JacobiSeries.mem_substantial] at hPs ⊢
      intro d
      rw [JacobiSeries.mix, GradedCompletion.component_map]
      exact DiagramSpace.mix_mem_substantialPart _
        (DiagramSpace.shiftColours_eq_zero _ _ _ _) (hPs d)
    rw [JacobiSeries.recolour, GradedCompletion.component_map,
      JacobiSeries.component_wick _ hmix hM, hP, map_mul, JacobiSeries.truncation_mul,
      JacobiSeries.truncation_mix, JacobiSeries.truncation_mix, ← map_mul,
      DiagramSpace.degreeProj_wick_degreeTrunc _ hM (DiagramSpace.mix_mem_substantialPart _
        (DiagramSpace.shiftColours_eq_zero _ _ _ _) ?_), JacobiSeries.truncation_recolour,
      JacobiSeries.truncation_recolour, JacobiSeries.truncation_recolour, hU, hV,
      JacobiSeries.truncation_yPart, JacobiSeries.truncation_yPart,
      ← DiagramSpace.degreeProj_recolour, DiagramSpace.recolour_swap_wick_linkShift]
    refine DiagramSpace.mul_mem_substantialPart ?_ ?_ <;>
      refine JacobiSeries.truncation_mem_substantialPart ?_ _ <;>
      simp only [hU, hV, JacobiSeries.recolour_recolour_apply]
    all_goals
      exact JacobiSeries.recolour_mem_substantial _ (Set.subset_univ _)
        (JacobiSeries.yPart_mem_substantial _ _)
  change keepY _ (GradedCompletion.component _ n (JacobiSeries.recolour ℚ Sum.swap _)) = _
  rw [JacobiSeries.pairing_eq_wick hX hY, hsplit, JacobiSeries.wick_shiftExp_mul _ _ _ _
    hPs, map_mul, hq, GradedCompletion.component_mul, map_sum,
    Finset.sum_eq_single ((0, n) : ℕ × ℕ)]
  · rw [DiagramSpace.keepY_mul_eq, keepY_component_id, if_pos rfl, one_mul, hR]
  · intro p hp hne
    rw [DiagramSpace.keepY_mul_eq, keepY_component_id, if_neg, zero_mul]
    intro h
    exact hne (Prod.ext h (by simpa [h] using Finset.mem_antidiagonal.mp hp))
  · simp

end TsA

namespace SymplecticJacobi

open DiagramSpace (keepY)

variable {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H)

/-- Only the diagrams without struts are transported. -/
theorem Space.chiInverseSPhi_keepY (x : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    Space.chiInverseSPhi ω α β (keepY _ x) = Space.chiInverseSPhi ω α β x := by
  rw [Space.chiInverseSPhi_eq_colourMap, Space.chiInverseSPhi_eq_colourMap,
    DiagramSpace.keepY_keepY]

/-- A diagram of degree above `2 k` has no transport of internal degree `k`. -/
theorem Space.degreeProj_chiInverseSPhi_degreeTrunc {k N : ℕ} (hN : 2 * k < N)
    (x : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    Space.degreeProj k (Space.chiInverseSPhi ω α β (DiagramSpace.degreeTrunc ℚ _ N x)) =
      Space.degreeProj k (Space.chiInverseSPhi ω α β x) := by
  refine LinearMap.congr_fun (f := (Space.degreeProj k ∘ₗ Space.chiInverseSPhi ω α β).comp
    (DiagramSpace.degreeTrunc ℚ _ N)) (g := Space.degreeProj k ∘ₗ Space.chiInverseSPhi ω α β)
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, DiagramSpace.degreeTrunc_of]
  split_ifs with h
  · rfl
  rw [map_zero, map_zero, Space.degreeProj_chiInverseSPhi, DiagramSpace.keep_of]
  split_ifs with hn
  swap
  · rw [map_zero]
  rw [← Space.chiInverseSPhi_keepY, DiagramSpace.keep_of, if_neg, map_zero]
  intro hG
  have := ((DiagramSpace.isSubstantial_univ_iff _ _).1 hG).card_le
  simp only [Fintype.card_fin, Nat.card_fin] at *
  omega

/-- **A term of the transport** from any long enough truncation. -/
theorem Series.component_chiInverseSPhi (x : JacobiSeries ℚ (Fin g ⊕ Fin g)) (k : ℕ) {M : ℕ}
    (hM : 2 * k < M) :
    (Series.chiInverseSPhi ω α β x).component k =
      Space.degreeProj k (Space.chiInverseSPhi ω α β (JacobiSeries.truncation x M)) := by
  rw [← Space.degreeProj_chiInverseSPhi_degreeTrunc ω α β (show 2 * k < 2 * k + 1 by omega),
    JacobiSeries.degreeTrunc_truncation x (show 2 * k + 1 ≤ M by omega), JacobiSeries.truncation,
    map_sum, map_sum]
  change ∑ d ∈ Finset.range (2 * k + 1), Space.chiInverseSPhi ω α β
    (GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ k x)) = _
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL,
    Space.degreeProj_chiInverseSPhi]

/-- Only the part without struts is transported. -/
theorem Series.chiInverseSPhi_yPart (x : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
    Series.chiInverseSPhi ω α β (JacobiSeries.yPart ℚ _ x) = Series.chiInverseSPhi ω α β x := by
  refine funext fun k => Subtype.ext ?_
  change (Series.chiInverseSPhi ω α β (JacobiSeries.yPart ℚ _ x)).component k =
    (Series.chiInverseSPhi ω α β x).component k
  rw [Series.component_chiInverseSPhi ω α β _ k (Nat.lt_succ_self _),
    Series.component_chiInverseSPhi ω α β x k (Nat.lt_succ_self _), JacobiSeries.truncation_yPart,
    Space.chiInverseSPhi_keepY]

/-- **The transport of a composite is the product of the transports.** -/
theorem Series.component_chiInverseSPhi_comp (hω : ∀ x, ω x x = 0)
    (hαα : ∀ i j, ω (α i) (α j) = 0) (hββ : ∀ i j, ω (β i) (β j) = 0)
    (hαβ : ∀ i j, ω (α i) (β j) = if i = j then 1 else 0) (k : ℕ) (u v : TsA ℚ g g)
    (hu : u.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ u.1)
    (hv : v.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ v.1) :
    (Series.chiInverseSPhi ω α β (TsA.comp u v).1).component k =
      ∑ i ∈ Finset.range (k + 1), Space.star ω ((Series.chiInverseSPhi ω α β u.1).component i)
        ((Series.chiInverseSPhi ω α β v.1).component (k - i)) := by
  have hk : ∀ d ∈ Finset.range (2 * k + 1), 4 * d < 8 * k + 1 := fun d hd => by
    have := Finset.mem_range.mp hd
    omega
  rw [Series.component_chiInverseSPhi ω α β _ k (Nat.lt_succ_self (2 * k)),
    JacobiSeries.truncation, ← Space.chiInverseSPhi_keepY, map_sum,
    Finset.sum_congr rfl fun d hd => TsA.component_comp_id_mul u v hu hv (hk d hd), ← map_sum,
    Space.chiInverseSPhi_keepY]
  rw [show ∑ d ∈ Finset.range (2 * k + 1), DiagramSpace.degreeProj d (DiagramSpace.stackGlue
      (JacobiSeries.truncation u.1 (8 * k + 1)) (JacobiSeries.truncation v.1 (8 * k + 1))) =
      DiagramSpace.degreeTrunc ℚ _ (2 * k + 1) (DiagramSpace.stackGlue
        (JacobiSeries.truncation u.1 (8 * k + 1)) (JacobiSeries.truncation v.1 (8 * k + 1))) by
    simp [DiagramSpace.degreeTrunc],
    Space.degreeProj_chiInverseSPhi_degreeTrunc ω α β (Nat.lt_succ_self _),
    Space.chiInverseSPhi_stackGlue ω α β hω hαα hββ hαβ, Space.degreeProj_star]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [← Series.component_chiInverseSPhi ω α β u.1 i (by omega),
    ← Series.component_chiInverseSPhi ω α β v.1 (k - i) (by omega)]

end SymplecticJacobi

end FiniteTypeFoundations

end
