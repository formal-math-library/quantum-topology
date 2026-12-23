/-
The operations of an open theory are cyclically symmetric.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.ClosedJoin
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Zigzag

/-!
# Cyclic symmetry of an open theory

An operation followed by the pairing is the disc of a closed path beside intervals, and turning
that disc by one place is the rotation of the intervals, up to the sign of turning.

* `closedOperation_apply`: the composite as the action of one morphism.
* `cyclic`: the law of the extended category.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open CellList (glueChain)

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- A permutation inside a tensor product, beside intervals. -/
theorem beside_permHom_comp (α : List (L × L)) {β β' δ : List (L × L)} (ρ : IntervalPerm β β')
    (f : (openObject β' : Open K d L) ⟶ openObject δ) :
    appendInv α β ≫ tensorHom (𝟙 (openObject α : Open K d L)) (permHom ρ ≫ f) ≫ appendHom α δ =
      permHom ((IntervalPerm.refl α).append ρ) ≫ appendInv α β' ≫
        tensorHom (𝟙 (openObject α : Open K d L)) f ≫ appendHom α δ := by
  have hinv : ∀ β : List (L × L), (appendHom α β : tensorObj (openObject α : Open K d L)
      (openObject β) ⟶ _) ≫ appendInv α β = 𝟙 _ := fun β =>
    (relabelHom_comp (X := tensorObj (openObject α) (openObject β)) (Y := openObject (α ++ β))
      (Z := tensorObj (openObject α) (openObject β)) _ _).trans
        ((congrArg _ (BoundaryIso.self_trans_symm _)).trans (relabelHom_refl _))
  refine eq_of_appendHom ?_
  rw [← Category.assoc, hinv, Category.id_comp, ← tensorHom_id_comp, Category.assoc,
    ← Category.assoc (appendHom α β), ← tensorHom_permHom_appendHom, permHom_refl]
  simp only [Category.assoc]
  rw [← Category.assoc (appendHom α β') (appendInv α β'), hinv, Category.id_comp]

variable (M : LeftModule.{u, u, u, u} K (Open K d L))

/-- A disc feeding another one at its first slots, as the action of one morphism. -/
theorem permMap_discMap_actBetween_nil (hM : IsHSplit M) (g h : Disc L) (α R : List (L × L))
    (hh : g.target ++ R = h.source) {γ : List (L × L)}
    (eB : (α ++ g.target) ++ R = α ++ h.source) (eC : α ++ h.target = γ)
    (x : M.obj (openObject ((α ++ g.source) ++ R))) :
    permMap M (IntervalPerm.ofEq eC) (discMap M h α (permMap M (IntervalPerm.ofEq eB)
        ((intervalFunctor M hM).actBetween (discMap M) g α R x))) =
      ((h.weight * g.weight : ℤ) : K) • M.act (permHom (IntervalPerm.ofEq
        (show (α ++ g.source) ++ R = α ++ (([] ++ g.source) ++ R) from List.append_assoc _ _ _)) ≫
          appendInv α (([] ++ g.source) ++ R) ≫
            tensorHom (𝟙 (openObject α : Open K d L)) (joinHom g h [] R hh) ≫
              appendHom α h.target ≫ permHom (IntervalPerm.ofEq eC)) x := by
  rw [actBetween_apply, discMap_apply]
  simp only [map_smul, smul_smul, ← M.act_comp, Category.assoc, Int.cast_mul]
  rw [mul_comm]
  refine congrArg (fun φ => _ • M.act φ x) ?_
  have e₀ : (α ++ g.source) ++ R = ((α ++ []) ++ g.source) ++ R := by simp
  have hj := congrArg (fun φ => permHom (IntervalPerm.ofEq e₀) ≫ φ ≫
    permHom (IntervalPerm.ofEq eC)) (joinBeside_eq (K := K) (d := d) g h α [] R hh)
  simp only [joinBeside, betweenHom_ofEq g (List.append_nil α).symm, Category.assoc,
    permHom_comp_assoc] at hj
  refine Eq.trans ?_ (Eq.trans hj ?_)
  · rw [show ∀ {δ ε : List (L × L)} (p : δ = ε) (q : ε = δ),
      (IntervalPerm.ofEq p).trans (IntervalPerm.ofEq q) = IntervalPerm.refl _ from
        fun _ _ => IntervalPerm.ext_pos fun _ => rfl, permHom_refl, Category.id_comp]
    refine congrArg (betweenHom g α R ≫ ·) (congrArg (· ≫ _) ?_)
    exact congrArg _ (IntervalPerm.ext_pos fun _ => rfl)
  · exact congrArg (· ≫ _) (congrArg _ (IntervalPerm.ext_pos fun _ => rfl))

/-- An operation followed by the pairing, as the action of one morphism. -/
theorem closedOperation_apply (hM : IsHSplit M) (P : List L) (hP : 3 ≤ P.length) (α : List (L × L))
    (x : M.obj (openObject ((α ++ arcs P) ++ [closing P (List.ne_nil_of_length_pos (by omega))]))) :
    (intervalFunctor M hM).closedOperation (discMap M) P hP α x =
      ((Disc.mult P hP).weight : K) • M.act (permHom (IntervalPerm.ofEq (List.append_assoc α _ _)) ≫
        appendInv α (arcs P ++ [closing P (List.ne_nil_of_length_pos (by omega))]) ≫
          tensorHom (𝟙 (openObject α : Open K d L)) (closedJoinHom P hP) ≫ appendHom α [] ≫
            permHom (IntervalPerm.ofEq (List.append_nil α))) x := by
  refine (permMap_discMap_actBetween_nil M hM (Disc.mult P hP) (.pairing
    (P.head (List.ne_nil_of_length_pos (by omega)))
      (P.getLast (List.ne_nil_of_length_pos (by omega)))) α
    [closing P (List.ne_nil_of_length_pos (by omega))] rfl (List.append_assoc α _ _)
    (List.append_nil α) x).trans ?_
  refine congrArg (fun w : ℤ => (w : K) • _) (one_mul _)

/-- Turning an operation followed by the pairing. -/
theorem closedJoinHom_rotate (a c : L) (P : List L) (h : 3 ≤ (a :: c :: P).length)
    (h' : 3 ≤ ((c :: P) ++ [a]).length) :
    (closedJoinHom (a :: c :: P) h : (openObject (arcs (a :: c :: P) ++
        [closing (a :: c :: P) (List.cons_ne_nil _ _)]) : Open K d L) ⟶ openObject []) =
      ((((P.length : ℤ) + 1).negOnePow : ℤ) : K) •
        (permHom (rotation a c P) ≫ closedJoinHom ((c :: P) ++ [a]) h') := by
  have hP : P ≠ [] := by
    rintro rfl
    simp at h
  refine InducedCategory.hom_ext ?_
  let β := arcs ((c :: P) ++ [a]) ++ [closing ((c :: P) ++ [a]) (by simp)]
  show _ = ((((P.length : ℤ) + 1).negOnePow : ℤ) : K) • glueChain K d
    (openBoundary (arcs (a :: c :: P) ++ [closing (a :: c :: P) (List.cons_ne_nil _ _)]))
    (openBoundary β) (openBoundary []) (surfaceRelabel K d (rotation a c P).boundaryIso)
    ((closedJoinHom ((c :: P) ++ [a]) h' : (openObject β : Open K d L) ⟶ openObject []).hom :
      SurfaceChains K d (openBoundary β) (openBoundary []))
  rw [closedJoinHom_hom, closedJoinHom_hom]
  refine Eq.trans ?_ (congrArg (_ • ·) (LinearMap.map_smul _ _ _).symm)
  have hlen : ((((c :: P) ++ [a]).length : ℕ) : ℤ) = ((a :: c :: P).length : ℕ) := by simp
  rw [hlen]
  rw [closedDisc_rotate a c P hP]
  refine ((chains_smul_smul _ _ _).trans (congrArg (· • _) (mul_comm _ _))).trans
    ((chains_smul_smul _ _ _).symm.trans ?_)
  congr 2
  by_cases hs : (closedDisc ((c :: P) ++ [a]) (by simp)).IsNodal
  · rw [surfaceRelabel, glueChain_chainClass (isNodal_relabelling_iso _) hs,
      CellList.glueSum_relabelling_iso_left _ hs]
  · have hs' : ¬(CellList.reindex (rotation a c P).boundaryIso.symm (BoundaryIso.refl _)
        (closedDisc ((c :: P) ++ [a]) (by simp))).IsNodal := fun e => hs (by
      have := e.reindex (rotation a c P).boundaryIso (BoundaryIso.refl _)
      rwa [CellList.reindex_reindex, BoundaryIso.symm_trans_self, BoundaryIso.refl_trans,
        CellList.reindex_refl] at this)
    rw [chainClass_eq_zero hs', chainClass_eq_zero hs]
    exact (LinearMap.map_zero _).symm

/-- The action of a composite is linear in a factor inside a tensor product. -/
theorem act_smul_inside {A B X Y Y' C D : Open K d L} (c : K) (p : A ⟶ B)
    (q : B ⟶ tensorObj X Y) (f : Y ⟶ Y') (r : tensorObj X Y' ⟶ C) (t : C ⟶ D) (x : M.obj A) :
    M.act (p ≫ q ≫ tensorHom (𝟙 X) (c • f) ≫ r ≫ t) x =
      c • M.act (p ≫ q ≫ tensorHom (𝟙 X) f ≫ r ≫ t) x := by
  simp only [map_smul, Linear.smul_comp, Linear.comp_smul, LinearMap.smul_apply]

/-- The rotation beside intervals. -/
theorem beside_rotation (a c : L) (P : List L) (α : List (L × L))
    (f : (openObject (arcs ((c :: P) ++ [a]) ++ [closing ((c :: P) ++ [a]) (by simp)]) :
      Open K d L) ⟶ openObject []) :
    permHom (IntervalPerm.ofEq (List.append_assoc α (arcs (a :: c :: P))
        [closing (a :: c :: P) (List.cons_ne_nil _ _)])) ≫
      appendInv α (arcs (a :: c :: P) ++ [closing (a :: c :: P) (List.cons_ne_nil _ _)]) ≫
        tensorHom (𝟙 (openObject α : Open K d L)) (permHom (rotation a c P) ≫ f) ≫
          appendHom α [] ≫ permHom (IntervalPerm.ofEq (List.append_nil α)) =
      (permHom (IntervalFunctor.rotateFirst a c P α) :
        (openObject ((α ++ arcs (a :: c :: P)) ++
          [closing (a :: c :: P) (List.cons_ne_nil _ _)]) : Open K d L) ⟶
        openObject ((α ++ arcs ((c :: P) ++ [a])) ++ [closing ((c :: P) ++ [a]) (by simp)])) ≫
        permHom (IntervalPerm.ofEq (List.append_assoc α _ _)) ≫
          appendInv α (arcs ((c :: P) ++ [a]) ++ [closing ((c :: P) ++ [a]) (by simp)]) ≫
            tensorHom (𝟙 (openObject α : Open K d L)) f ≫ appendHom α [] ≫
              permHom (IntervalPerm.ofEq (List.append_nil α)) := by
  have hb := beside_permHom_comp α (rotation a c P) f
  have assoc₃ : ∀ {A B C E F : Open K d L} (q : A ⟶ B) (r : B ⟶ C) (t : C ⟶ E) (v : E ⟶ F),
      q ≫ r ≫ t ≫ v = (q ≫ r ≫ t) ≫ v := fun _ _ _ _ => by simp only [Category.assoc]
  refine (congrArg (permHom (IntervalPerm.ofEq (List.append_assoc α (arcs (a :: c :: P))
    [closing (a :: c :: P) (List.cons_ne_nil _ _)])) ≫ ·) ((assoc₃ _ _ _ _).trans
      (congrArg (· ≫ _) hb))).trans ?_
  simp only [Category.assoc, permHom_comp_assoc]
  refine Eq.trans ?_ (permHom_comp_assoc (IntervalFunctor.rotateFirst a c P α) _ _).symm
  refine congrArg (· ≫ _) (congrArg _ (IntervalPerm.ext_pos fun i => ?_))
  have h := i.isLt
  have e₁ := pos_rotateFirst a c P [] (i := ⟨i.val - α.length, by
    simp only [List.length_append, length_arcs, List.length_cons, List.length_nil] at h ⊢
    omega⟩)
  simp only [List.length_append, length_arcs, List.length_cons, List.length_nil] at h e₁
  simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
    IntervalPerm.pos_refl]
  refine Eq.trans ?_ (pos_rotateFirst a c P α i).symm
  by_cases h₁ : i.val < α.length
  · exact (dif_pos h₁).trans (if_pos h₁).symm
  · refine (dif_neg h₁).trans ?_
    refine (congrArg (α.length + ·) e₁).trans ?_
    grind

/-- The pairing of an operation with one more interval is cyclically invariant. -/
theorem cyclic (hM : IsHSplit M) (a c : L) (P : List L) (h : 3 ≤ (a :: c :: P).length)
    (h' : 3 ≤ ((c :: P) ++ [a]).length) (α : List (L × L))
    (x : M.obj (openObject ((α ++ arcs (a :: c :: P)) ++
      [((a :: c :: P).getLast (List.cons_ne_nil _ _), a)]))) :
    (intervalFunctor M hM).closedOperation (discMap M) (a :: c :: P) h α x =
      ((P.length : ℤ) + 1).negOnePow •
        (intervalFunctor M hM).closedOperation (discMap M) ((c :: P) ++ [a]) h' α
          (permMap M (IntervalFunctor.rotateFirst a c P α) x) := by
  refine (closedOperation_apply M hM (a :: c :: P) h α x).trans ?_
  refine Eq.trans ?_ (congrArg (fun z : M.obj (openObject α) =>
    ((P.length : ℤ) + 1).negOnePow • z) (closedOperation_apply M hM ((c :: P) ++ [a]) h' α
      (permMap M (IntervalFunctor.rotateFirst a c P α) x)).symm)
  have hw : (Disc.mult (a :: c :: P) h).weight = (Disc.mult ((c :: P) ++ [a]) h').weight := by
    simp [Disc.weight]
  rw [hw, closedJoinHom_rotate a c P h h']
  refine (congrArg (fun z : M.obj (openObject α) =>
    ((Disc.mult ((c :: P) ++ [a]) h').weight : K) • z)
      (act_smul_inside M _ _ _ _ _ _ x)).trans ?_
  rw [smul_comm, Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  refine congrArg (fun z : M.obj (openObject α) =>
    ((((P.length : ℤ) + 1).negOnePow : ℤ) : K) •
      ((Disc.mult ((c :: P) ++ [a]) h').weight : K) • z) ?_
  exact (congrArg (fun φ => M.act φ x) (beside_rotation a c P α _)).trans (M.act_comp _ _ x)

end ChainFactorization.TheoryCalabiYau
