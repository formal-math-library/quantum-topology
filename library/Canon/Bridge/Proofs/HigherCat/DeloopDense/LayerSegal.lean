import Canon.Bridge.Proofs.HigherCat.DeloopDense.Marks
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The layers split into the steps of the new direction

For a symmetric monoidal `C` the value at the layered multi-index maps by the edges of the spine
of the new entry by a weak equivalence to the product of the values at the insertions.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_pi_lift_gamma`: maps of `Γ` that split the points.
* `HigherCat.Bridge.isWeakEquivalence_spine`: the layers.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace HigherCat.Bridge

open InfinityCat

variable {k : ℕ}

/-- Maps `f j : ⟨p⟩ ⟶ ⟨q⟩` of `Γ` that split the `p` points into copies of the `q` points induce
a weak equivalence into the product. -/
theorem isWeakEquivalence_pi_lift_gamma {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k}
    (hC : IsSymmetricMonoidal C) (hK : ∀ (a : SegalGamma) b, SSet.KanComplex ((C.obj a).obj b))
    {n p q : ℕ} (f : Fin n → (@Quiver.Hom SegalGamma _ p q)) (e : Fin n × Fin q ≃ Fin p)
    (he : ∀ j c, f j ≫ SegalGamma.segalMorphism q c = SegalGamma.segalMorphism p (e (j, c)))
    (b : (Fin k → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun j => (C.map (f j)).app b) := by
  let S : ∀ _j : Fin n, (C.obj q).obj b ⟶ ∏ᶜ fun _ : Fin q => (C.obj (1 : ℕ)).obj b :=
    fun _ => Pi.lift fun c => (C.map (SegalGamma.segalMorphism q c)).app b
  let r : (∏ᶜ fun _ : Fin p => (C.obj (1 : ℕ)).obj b) ⟶
      ∏ᶜ fun _ : Fin n => ∏ᶜ fun _ : Fin q => (C.obj (1 : ℕ)).obj b :=
    Pi.lift fun j => Pi.lift fun c => Pi.π _ (e (j, c))
  have : IsIso r := by
    refine ⟨Pi.lift fun i => Pi.π _ (e.symm i).1 ≫ Pi.π _ (e.symm i).2, ?_, ?_⟩
    · refine Pi.hom_ext _ _ fun i => ?_
      simp [r]
    · refine Pi.hom_ext _ _ fun j => Pi.hom_ext _ _ fun c => ?_
      simp only [r, Category.assoc, limit.lift_π, Fan.mk_π_app, Category.id_comp]
      rw [e.symm_apply_apply]
  have : ∀ _j : Fin n, SSet.KanComplex ((C.obj q).obj b) := fun _ => hK _ _
  have : SSet.KanComplex ((C.obj (1 : ℕ)).obj b) := hK _ _
  have hKp := kanComplex_pi fun _ : Fin q => (C.obj (1 : ℕ)).obj b
  refine IsWeakEquivalence.of_comp_right
    (@isWeakEquivalence_pi_map (Fin n) (fun _ => (C.obj q).obj b)
      (fun _ => ∏ᶜ fun _ : Fin q => (C.obj (1 : ℕ)).obj b) _ (fun _ => hK _ _) (fun _ => hKp) S
      fun _ => hC.2 q b) ?_
  have h : (Pi.lift fun j => (C.map (f j)).app b) ≫ Limits.Pi.map S =
      (Pi.lift fun i => (C.map (SegalGamma.segalMorphism p i)).app b) ≫ r := by
    refine Pi.hom_ext _ _ fun j => Pi.hom_ext _ _ fun c => ?_
    simp only [r, S, Category.assoc, Pi.map_π, limit.lift_π, Fan.mk_π_app, limit.lift_π_assoc]
    rw [← NatTrans.comp_app, ← C.map_comp, he]
  rw [h]
  exact (hC.2 p b).comp (isWeakEquivalence_of_isIso r)

variable {m : ℕ}

/-- An edge of the spine followed by the projection to a cell is the projection to that cell in
its layer. -/
theorem spine_comp_segalMorphism {n : ℕ} (K : Fin (m + k) → SimplexCategory) (j : Fin n)
    (c : DeltaN.Cell (head K).shape) :
    ((pointedIndex (m + 1) k).map
        ((layerEdge m k (SimplexCategory.mkOfSucc j)).app ((1 : Fin 2), op K))).1 ≫
        SegalGamma.segalMorphism _ (DeltaN.cellEquiv _ (layerCell m k ⦋1⦌ K c 0)) =
      SegalGamma.segalMorphism _ (DeltaN.cellEquiv _ (layerCell m k ⦋n⦌ K c j)) := by
  refine gammaHom_ext fun i => ?_
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv _).surjective i
  obtain ⟨c', t, rfl⟩ := exists_layerCell_eq m k ⦋n⦌ K d
  refine (gamma_comp_apply _ _ _).trans ((congrArg _ (layerEdge_cellMark _ c' t)).trans ?_)
  have hl : layerCell m k ⦋1⦌ K c' 0 = layerCell m k ⦋1⦌ K c 0 ↔ c' = c := by
    refine ⟨fun e => funext fun i => Fin.ext ?_, fun e => e ▸ rfl⟩
    have e' := congrArg Fin.val (congrFun e i.castSucc)
    rwa [val_layerCell_castSucc, val_layerCell_castSucc] at e'
  have hn : layerCell m k ⦋n⦌ K c' t = layerCell m k ⦋n⦌ K c j ↔ c' = c ∧ t = j := by
    refine ⟨fun e => ⟨funext fun i => Fin.ext ?_, Fin.ext ?_⟩, fun e => e.1 ▸ e.2 ▸ rfl⟩
    · have e' := congrArg Fin.val (congrFun e i.castSucc)
      rwa [val_layerCell_castSucc, val_layerCell_castSucc] at e'
    · have e' := congrArg Fin.val (congrFun e (Fin.last m))
      rwa [val_layerCell_last, val_layerCell_last] at e'
  simp only [spine_covers_iff]
  show (if (ite (t = j) (cellMark (layerCell m k ⦋1⦌ K c' 0)) 0).val =
      (DeltaN.cellEquiv _ (layerCell m k ⦋1⦌ K c 0)).succ.val then (1 : Fin 2) else 0) =
    if (DeltaN.cellEquiv _ (layerCell m k ⦋n⦌ K c' t)).succ.val =
      (DeltaN.cellEquiv _ (layerCell m k ⦋n⦌ K c j)).succ.val then (1 : Fin 2) else 0
  refine if_congr ?_ rfl rfl
  simp only [Fin.val_succ, Nat.add_right_cancel_iff, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq,
    hn]
  by_cases ht : t = j
  · simp only [ht, if_true, cellMark, Fin.val_succ, Nat.add_right_cancel_iff, Fin.val_inj,
      EmbeddingLike.apply_eq_iff_eq, hl, and_true]
  · simp only [ht, if_false, Fin.val_zero, and_false, iff_false]
    exact Nat.succ_ne_zero _ ∘ Eq.symm

/-- The layered cells are the pairs of a step of the new entry and an old cell. -/
noncomputable def layerEquiv (n : ℕ) (K : Fin (m + k) → SimplexCategory) :
    Fin n × Fin (cellCount ((layerIndex m k ⦋1⦌).obj K)) ≃
      Fin (cellCount ((layerIndex m k ⦋n⦌).obj K)) := by
  refine Equiv.ofBijective (fun p => DeltaN.cellEquiv _ (layerCell m k ⦋n⦌ K
    (fun i => Fin.cast (congrArg SimplexCategory.len (layerIndex_obj_castSucc m k ⦋1⦌ K i))
      ((DeltaN.cellEquiv (head ((layerIndex m k ⦋1⦌).obj K)).shape).symm p.2 i.castSucc)) p.1))
    ⟨?_, ?_⟩
  · rintro ⟨j, c⟩ ⟨j', c'⟩ e
    have e' := (DeltaN.cellEquiv _).injective e
    obtain ⟨d, s, hd⟩ := exists_layerCell_eq m k ⦋1⦌ K ((DeltaN.cellEquiv _).symm c)
    obtain ⟨d', s', hd'⟩ := exists_layerCell_eq m k ⦋1⦌ K ((DeltaN.cellEquiv _).symm c')
    have hl := congrArg Fin.val (congrFun e' (Fin.last m))
    rw [val_layerCell_last, val_layerCell_last] at hl
    refine Prod.ext (Fin.ext hl) ((DeltaN.cellEquiv _).symm.injective (funext fun i => ?_))
    induction i using Fin.lastCases with
    | last =>
      rw [← hd, ← hd']
      exact Fin.ext ((val_layerCell_last _ _ _ _ _ _).trans
        ((congrArg Fin.val (Subsingleton.elim (α := Fin 1) s s')).trans
          (val_layerCell_last _ _ _ _ _ _).symm))
    | cast i =>
      have hi := congrArg Fin.val (congrFun e' i.castSucc)
      rw [val_layerCell_castSucc, val_layerCell_castSucc] at hi
      exact Fin.ext hi
  · intro x
    obtain ⟨d, hd⟩ := (DeltaN.cellEquiv _).surjective x
    obtain ⟨c, t, rfl⟩ := exists_layerCell_eq m k ⦋n⦌ K d
    refine ⟨(t, DeltaN.cellEquiv _ (layerCell m k ⦋1⦌ K c 0)), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (congrArg (fun c => DeltaN.cellEquiv _ (layerCell m k ⦋n⦌ K c t))
      (funext fun i => Fin.ext (val_layerCell_castSucc _ _ _ _ _ _ _))).trans hd

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}

/-- The edges of the spine split the value at the layers. -/
theorem isWeakEquivalence_spine (hC : IsSymmetricMonoidalComplete C) (n : ℕ)
    (d : PointedIndex m k) :
    IsWeakEquivalence (Pi.lift fun j : Fin n => (Functor.uncurry.obj C).map
      ((pointedIndex (m + 1) k).map ((layerEdge m k (SimplexCategory.mkOfSucc j)).app d))) := by
  have hK : ∀ (a : SegalGamma) b, SSet.KanComplex ((C.obj a).obj b) :=
    fun a b => (hC.2 a).2.1 b.unop
  let f := fun j : Fin n =>
    (pointedIndex (m + 1) k).map ((layerEdge m k (SimplexCategory.mkOfSucc j)).app d)
  have h : ∀ j, IsIso (f j).2 := fun j => isIso_layerEdge_snd _ d
  let Q := (pointedIndex (m + 1) k).obj ((layerFunctor m k ⦋1⦌).obj d)
  let P := (pointedIndex (m + 1) k).obj ((layerFunctor m k ⦋n⦌).obj d)
  have : ∀ _j : Fin n, SSet.KanComplex ((C.obj Q.1).obj P.2) := fun _ => hK _ _
  have : ∀ _j : Fin n, SSet.KanComplex ((C.obj Q.1).obj Q.2) := fun _ => hK _ _
  have heq : (Pi.lift fun j => (Functor.uncurry.obj C).map (f j)) =
      (Pi.lift fun j => (C.map (f j).1).app P.2) ≫ Limits.Pi.map fun j =>
        ((C.obj Q.1).map (f j).2 : (C.obj Q.1).obj P.2 ⟶ (C.obj Q.1).obj Q.2) := by
    refine Pi.hom_ext _ _ fun j => ?_
    erw [limit.lift_π, Category.assoc, Limits.Pi.map_π, limit.lift_π_assoc]
    rfl
  show IsWeakEquivalence (Pi.lift fun j => (Functor.uncurry.obj C).map (f j))
  rw [heq]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_pi_map fun j => isWeakEquivalence_of_isIso _)
  obtain ⟨ε, K⟩ := d
  clear h heq this
  revert ε
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · intro f Q P _
    refine isWeakEquivalence_pi_lift_gamma hC.1 hK _ ((Equiv.prodComm _ _).trans ?_) ?_ _
    · exact Equiv.equivOfIsEmpty (Fin 0 × Fin n) (Fin 0)
    · exact fun _ c => Fin.elim0 c
  · intro f Q P _
    refine isWeakEquivalence_pi_lift_gamma hC.1 hK _ (layerEquiv n K.unop) (fun j c => ?_) _
    obtain ⟨c₀, s, hd⟩ := exists_layerCell_eq m k ⦋1⦌ K.unop ((DeltaN.cellEquiv _).symm c)
    obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : DeltaN.cellEquiv _ (layerCell m k ⦋1⦌ K.unop c₀ 0) = c := by
      rw [hd, Equiv.apply_symm_apply]
    refine (spine_comp_segalMorphism K.unop j c₀).trans (congrArg _ ?_)
    refine congrArg (fun c => DeltaN.cellEquiv _ (layerCell m k ⦋n⦌ K.unop c j))
      (funext fun i => Fin.ext ?_)
    rw [Equiv.symm_apply_apply]
    exact (val_layerCell_castSucc m k ⦋1⦌ K.unop c₀ 0 i).symm

end HigherCat.Bridge
