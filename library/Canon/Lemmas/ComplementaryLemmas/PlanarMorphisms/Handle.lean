/-
Handles on cobordisms placed into the holes of planar arc diagrams.
-/
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Renaming
import Canon.Lemmas.BarNatan.KhovanovDetect

/-!
# Handles on loops

A handle on a product cobordism placed into a hole of a planar arc diagram is a handle on the
composed cobordism.  In the cobordism categories the product cobordism of a smoothing with a handle
on the cylinder over a loop depends on the loop: closed up by a planar arc diagram, two such
cobordisms are told apart by Khovanov's topological field theory.

## Main results

* `ComplementaryLemmas.PlanarMorphisms.map_handleIn`: a handle in a hole is a handle on the composed
  cobordism.
* `ComplementaryLemmas.PlanarMorphisms.homMk_handleAt_injective`: handles on different loops are different
  morphisms.
-/

open CategoryTheory BarNatan

namespace ComplementaryLemmas.PlanarMorphisms

variable {k : ℕ}

/-- The product cobordism of a smoothing with a handle on the component through the port `x`. -/
def handleAt (O : Smoothing k) (x : Port O O) : Cobordism O O where
  __ := Cobordism.id O
  genus y := if (Cobordism.id O).rel.r y x then 1 else 0
  genus_congr _ _ h := if_congr
    ⟨fun hx => (Cobordism.id O).rel.trans ((Cobordism.id O).rel.symm h) hx,
      fun hy => (Cobordism.id O).rel.trans h hy⟩ rfl rfl

/-- A handle lowers the weight of its component by two. -/
theorem handleAt_weight (O : Smoothing k) (x y : Port O O) :
    (handleAt O x).weight y = if (Cobordism.id O).rel.r y x then -2 else 0 := by
  have h := Cobordism.partWeight_id_cls O y
  unfold partWeight at h
  change 2 - 2 * ((if (Cobordism.id O).rel.r y x then 1 else 0 : ℕ) : ℤ) -
    circleCount O O ((Cobordism.id O).cls y) -
      (pointCount ((Cobordism.id O).cls y) / 2 : ℕ) = _
  split_ifs <;> omega

section Hole

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (D : ArcDiagram ι ks k)
  (O : ∀ i, Smoothing (ks i)) (s : Σ i, Port (O i) (O i))

/-- The product cobordisms of the smoothings `O i`, with one handle on the component through the
port `s.2` of the hole `s.1`. -/
def handleIn : ∀ i, Cobordism (O i) (O i) :=
  Function.update (fun i => Cobordism.id (O i)) s.1 (handleAt (O s.1) s.2)

omit [Fintype ι] in
theorem handleIn_self : handleIn O s s.1 = handleAt (O s.1) s.2 :=
  Function.update_self _ _ _

omit [Fintype ι] in
theorem handleIn_of_ne {i : ι} (h : i ≠ s.1) : handleIn O s i = Cobordism.id (O i) :=
  Function.update_of_ne h _ _

/-- A handle does not change the components of the composed surface. -/
theorem mapGlue_handleIn : D.mapGlue (handleIn O s) = D.mapGlue fun i => Cobordism.id (O i) := by
  have h : ∀ i, (handleIn O s i).rel = (Cobordism.id (O i)).rel := fun i => by
    by_cases hi : i = s.1
    · subst hi
      rw [handleIn_self]
      rfl
    · rw [handleIn_of_ne O s hi]
  exact congrArg Relation.EqvGen.setoid (funext₂ fun u v => propext (or_congr_left
    (exists_congr fun i => exists₂_congr fun p p' =>
      and_congr_right' (and_congr_right' (iff_of_eq (congrArg (fun R => R.r p p') (h i)))))))

/-- The pieces of a component of the composed surface have total weight `-2` if the handle lies on
it, and `0` otherwise. -/
theorem mapWeight_handleIn (u : D.MapVertex O O) :
    D.mapWeight (handleIn O s) (D.mapCls (handleIn O s) u) =
      if (D.mapGlue fun i => Cobordism.id (O i)).r u (D.holePort O O s.1 s.2) then -2 else 0 := by
  unfold ArcDiagram.mapWeight
  rw [Finset.sum_eq_single s.1]
  · rw [handleIn_self]
    split_ifs with h
    · rw [Finset.sum_eq_single ((handleAt (O s.1) s.2).cls s.2)]
      · rw [Cobordism.partWeight_cls, handleAt_weight]
        exact if_pos ((Cobordism.id (O s.1)).rel.refl s.2)
      · intro r hr hne
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
        rw [Cobordism.partWeight_cls, handleAt_weight]
        exact if_neg fun hp => hne ((handleAt (O s.1) s.2).cls_eq_of_rel hp)
      · refine fun hr => (hr (Finset.mem_image_of_mem _ (Finset.mem_filter.2
          ⟨Finset.mem_univ _, (D.mem_mapCls _).2 ?_⟩))).elim
        rw [mapGlue_handleIn]
        exact h
    · refine Finset.sum_eq_zero fun r hr => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
      rw [Cobordism.partWeight_cls, handleAt_weight]
      refine if_neg fun hps => h ?_
      have h₁ := (D.mem_mapCls _).1 (Finset.mem_filter.1 hp).2
      rw [mapGlue_handleIn] at h₁
      exact (D.mapGlue _).trans h₁ (Relation.EqvGen.rel _ _ (Or.inl ⟨s.1, p, s.2, rfl, rfl, hps⟩))
  · intro i _ hi
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
    rw [Cobordism.partWeight_cls, handleIn_of_ne O s hi]
    exact Cobordism.partWeight_id_cls (O i) p
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **A handle on a cobordism in a hole is a handle on the composed cobordism**: if the place of the
handle lies on the component of the port `y`, the composed cobordism is the product cobordism with a
handle on that component. -/
theorem map_handleIn (hD : D.IsDrawable) {y : Port (D.smoothing O) (D.smoothing O)}
    (hy : (D.mapGlue fun i => Cobordism.id (O i)).r (D.outPort O O y) (D.holePort O O s.1 s.2)) :
    D.map (handleIn O s) = handleAt (D.smoothing O) y := by
  have hO := hD.smoothing_pair O
  have hr : ∀ a b, (D.mapGlue fun i => Cobordism.id (O i)).r (D.outPort O O a) (D.outPort O O b) ↔
      (Cobordism.id (D.smoothing O)).rel.r a b := fun a b =>
    ⟨fun h => D.idLabel_eq_of_mapGlue_id hO h, fun h => D.mapGlue_id_of_idLabel_eq h⟩
  refine Cobordism.ext' (fun a b => ?_) (fun a => ?_) (Finset.sum_eq_zero fun i _ => ?_)
  · change (D.mapGlue (handleIn O s)).r _ _ ↔ _
    rw [mapGlue_handleIn]
    exact hr a b
  · obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
    have hK : D.mapCls (handleIn O s) (D.outPort O O a) =
        D.mapCls (fun i => Cobordism.id (O i)) (D.outPort O O a) := Finset.ext fun v => by
      rw [D.mem_mapCls, D.mem_mapCls, mapGlue_handleIn]
    have h₁ := D.two_mul_mapGenus t ht hO hO (handleIn O s) (D.outPort O O a)
    have h₂ := D.two_mul_mapGenus t ht hO hO (fun i => Cobordism.id (O i)) (D.outPort O O a)
    have h₃ : D.mapGenus (fun i => Cobordism.id (O i))
        (D.mapCls (fun i => Cobordism.id (O i)) (D.outPort O O a)) = 0 :=
      congrFun (congrArg Cobordism.genus (D.map_id hO)) a
    have h₄ : (D.mapGlue fun i => Cobordism.id (O i)).r (D.outPort O O a)
        (D.holePort O O s.1 s.2) ↔ (Cobordism.id (D.smoothing O)).rel.r a y :=
      ⟨fun h => (hr a y).1 ((D.mapGlue _).trans h ((D.mapGlue _).symm hy)),
        fun h => (D.mapGlue _).trans ((hr a y).2 h) hy⟩
    rw [mapWeight_handleIn, hK, if_congr h₄ rfl rfl] at h₁
    rw [D.mapWeight_id, h₃] at h₂
    change D.mapGenus (handleIn O s) (D.mapCls (handleIn O s) (D.outPort O O a)) =
      if (Cobordism.id (D.smoothing O)).rel.r a y then 1 else 0
    rw [hK]
    split_ifs at h₁ ⊢ <;> omega
  · by_cases hi : i = s.1
    · subst hi
      rw [handleIn_self]
      rfl
    · rw [handleIn_of_ne O s hi]
      rfl

end Hole

section Closing

open Finset

/-- The planar arc diagram that closes up a disk along the arcs of the smoothing `O`: it has no
marked point on the outer circle, and it joins two marked points of its one hole when `O` does. -/
def closing (O : Smoothing k) : ArcDiagram (Fin 1) (fun _ => k) 0 where
  pair := Sum.elim (fun q => q.elim0) fun y => Sum.inr ⟨y.1, O.pair y.2⟩
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · exact congrArg Sum.inr (congrArg (Sigma.mk i) (O.pair_pair p))
  pair_ne := by
    rintro (q | ⟨i, p⟩) h
    · exact q.elim0
    · exact O.pair_ne p (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
  loops := 0

/-- Closing up a disk along the arcs of a smoothing is planar. -/
theorem isDrawable_closing (O : Smoothing k) : (closing O).IsDrawable := by
  refine ArcDiagram.isDrawable_of_forall_exists_potential fun z hz _ hin => ?_
  set f : Fin k → ℚ := fun p => (z (Sum.inr ⟨0, p⟩) : ℚ) with hf
  have hfp : ∀ p, f (O.pair p) = -f p := by
    intro p
    have h2 : z (Sum.inr ⟨0, O.pair p⟩) = -z (Sum.inr ⟨0, p⟩) := hz (Sum.inr ⟨0, p⟩)
    simp only [hf, h2, Int.cast_neg]
  have hsum : ∑ p, f p = 0 := by
    simp only [hf]
    exact_mod_cast hin 0
  have hco := O.noncrossing.sum_Iic_sub_sum_Iic O.pair_pair O.pair_ne f hfp
  refine ⟨Sum.elim (fun q => q.elim0) fun y => -∑ j ∈ Iic (O.pair y.2), f j, ?_, ?_⟩
  · rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · have h := sum_Iic_finRotate_symm f hsum (finRotate k (O.pair p))
      rw [Equiv.symm_apply_apply] at h
      change -∑ j ∈ Iic (O.pair (finRotate k (O.pair p))), f j = -∑ j ∈ Iic (O.pair p), f j
      rw [h]
      linarith [hco (finRotate k (O.pair p))]
  · rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · obtain rfl := Subsingleton.elim 0 i
      change f p = -∑ j ∈ Iic (O.pair p), f j - -∑ j ∈ Iic (O.pair (O.pair p)), f j
      rw [O.pair_pair]
      linarith [hco p]

/-- The matrix entry of a product cobordism with a handle on the cylinder over the loop `l`, from
the state in which all loops carry `v₊` to the state in which `m` alone carries `v₋`, is not zero
exactly for `m = l`. -/
theorem khovanovEntry_handleAt_ne_zero_iff (O : Smoothing 0) (l m : O.Loop) :
    (handleAt O (Sum.inr (Sum.inr l))).khovanovEntry ∅ {m} ≠ 0 ↔ m = l := by
  have key : ∀ j : O.Loop, Cobordism.markFactor
      (({Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} : Finset (Port O O)).sup
        (handleAt O (Sum.inr (Sum.inr l))).genus)
      (Cobordism.markCount ∅ {m} {Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)}) =
      if j = l then (if j = m then 2 else 0) else if j = m then 0 else 1 := by
    intro j
    have hg : ∀ x : O.Loop ⊕ O.Loop, (handleAt O (Sum.inr (Sum.inr l))).genus (Sum.inr x) =
        if Sum.elim id id x = l then 1 else 0 := fun x => by
      refine if_congr ?_ rfl rfl
      rw [Cobordism.id_rel_inr_iff]
      rfl
    have hm : Cobordism.markCount ∅ {m} ({Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)} :
        Finset (Port O O)) = if j = m then 0 else 1 := by
      by_cases h : j = m <;> simp [Cobordism.markCount, filter_eq', h]
    rw [sup_insert, sup_singleton, hg, hg, hm]
    rcases eq_or_ne j m with rfl | h₂ <;> rcases eq_or_ne j l with rfl | h₁ <;>
      simp [Cobordism.markFactor, *]
  change (∏ r ∈ univ.image (Cobordism.id O).cls, _) * 1 ≠ 0 ↔ _
  rw [mul_one, Cobordism.image_cls_id, prod_ne_zero_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have h₁ := h _ (mem_image_of_mem _ (mem_univ l))
    rw [key, if_pos rfl] at h₁
    by_contra hne
    exact h₁ (if_neg (Ne.symm hne))
  · rintro rfl r hr
    obtain ⟨j, -, rfl⟩ := mem_image.1 hr
    rw [key]
    split_ifs <;> norm_num

/-- **Handles on different loops are different morphisms** of `Cob3l k`. -/
theorem homMk_handleAt_injective (O : Smoothing k) :
    Function.Injective fun l : O.Loop => Cob3l.homMk (handleAt O (Sum.inr (Sum.inr l))) := by
  intro l l' h
  have hD := isDrawable_closing O
  let up : O.Loop → ((closing O).smoothing fun _ => O).Loop := fun l => Sum.inr (Sum.inl ⟨0, l⟩)
  have hmap : ∀ l : O.Loop, ((closing O).map fun _ => handleAt O (Sum.inr (Sum.inr l))) =
      handleAt ((closing O).smoothing fun _ => O) (Sum.inr (Sum.inr (up l))) := fun l => by
    have h₁ : (fun _ => handleAt O (Sum.inr (Sum.inr l))) =
        handleIn (fun _ : Fin 1 => O) ⟨0, Sum.inr (Sum.inr l)⟩ := funext fun i => by
      obtain rfl := Subsingleton.elim 0 i
      exact (handleIn_self (fun _ : Fin 1 => O) ⟨0, Sum.inr (Sum.inr l)⟩).symm
    rw [h₁]
    exact map_handleIn _ _ _ hD (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, l, rfl, rfl⟩))))))
  have h₂ : Cob3l.homMk ((closing O).map fun _ => handleAt O (Sum.inr (Sum.inr l))) =
      Cob3l.homMk ((closing O).map fun _ => handleAt O (Sum.inr (Sum.inr l'))) :=
    ((closing O).coblOp_map hD fun _ => handleAt O (Sum.inr (Sum.inr l))).symm.trans
      ((congrArg (fun f => ((closing O).coblOp hD).map (X := fun _ => Cob3l.of O)
        (Y := fun _ => Cob3l.of O) fun _ => f) h).trans
        ((closing O).coblOp_map hD fun _ => handleAt O (Sum.inr (Sum.inr l'))))
  rw [hmap, hmap] at h₂
  have h₃ := congrArg (fun f => Cob3l.khovanovCoeff f ∅ {up l}) h₂
  simp only [Cob3l.khovanovCoeff_homMk] at h₃
  have h₄ : up l = up l' := (khovanovEntry_handleAt_ne_zero_iff _ _ _).1
    (h₃ ▸ (khovanovEntry_handleAt_ne_zero_iff _ _ _).2 rfl)
  exact eq_of_heq (Sigma.mk.inj (Sum.inl_injective (Sum.inr_injective h₄))).2

end Closing

end ComplementaryLemmas.PlanarMorphisms
