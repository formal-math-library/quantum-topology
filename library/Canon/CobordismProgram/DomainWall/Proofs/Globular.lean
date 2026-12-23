import Canon.CobordismLow.Powers.Proofs.Principle
import Canon.CobordismProgram.Wall.Proofs.Continuous.Comparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EssentiallyConstant

/-!
# Bordisms with a domain wall are globular

When an index vanishes the intervals of the later directions may be widened linearly to the whole
box.  A side condition is kept by this as soon as over the cuts of a direction it implies the
conditions over those of the later ones, as it does for the wall: a point where the wall is left
keeping the times from a direction on leaves it keeping fewer of them.  So the bordisms with such
a side condition are essentially constant above a vanishing index, and so are the bordisms with a
domain wall.

## Main results

* `CobordismProgram.Excision.isWeakEquivalence_sideSub_map_toZeroAbove`
* `CobordismProgram.Wall.isEssentiallyConstant_freeze_pBordFrWallGamma`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow (Opens.fieldBord Opens.value)
open Canon.MultiSimplicialSpace (zeroAbove toZeroAbove fromZeroAbove)

noncomputable section

namespace CobordismProgram.Excision

variable {n : ℕ} {D : FieldType n} {S : Side D}

/-- A side condition which passes from a direction to the later ones is kept when the intervals
above a vanishing index are widened. -/
theorem IsAdmissible.spreadAbove
    (hS : ∀ {i j : Fin n}, i ≤ j → ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (x : StructuredFamily (fieldStructure D) m k a) (p : x.family.total),
      S.overCut i x p → S.overCut j x p)
    {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a} (hσ : IsAdmissible S σ) (i : Fin n)
    (hk : k i = 0) (u : C(TopologicalSimplex a.len, unitInterval)) :
    IsAdmissible S (σ.spreadAbove i hk u) := by
  have alike : ∀ p : σ.family.total,
      CobordismLow.Tower.IsAlikeAt σ p (σ.spreadAbove i hk u) p := fun p ↦
    ⟨rfl, Filter.Eventually.of_forall fun _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩
  refine ⟨fun p ↦ (S.isPointProperty_everywhere.congr (alike p)).2 (hσ.1 p),
    fun j y p hp ↦ ((S.isPointProperty_overCut j).congr (alike p)).2 ?_⟩
  by_cases hj : i < j
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    refine hS hj.le σ p (hσ.2 i 0 p ?_)
    have h := (σ.family.isBordismFamily β).mem_box p.1 hβ i
    rw [show Fin.last (k i) = 0 from Fin.ext hk] at h
    exact Ioo_subset_Icc_self h
  · simp only [StructuredFamily.spreadAbove, BordismFamily.spreadAbove,
      IntervalGrid.spreadAbove, if_neg hj] at hp
    exact hσ.2 j y p hp

/-- The families with such a side condition are essentially constant above a vanishing index. -/
theorem isWeakEquivalence_sideSub_map_toZeroAbove
    (hS : ∀ {i j : Fin n}, i ≤ j → ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (x : StructuredFamily (fieldStructure D) m k a) (p : x.family.total),
      S.overCut i x p → S.overCut j x p)
    (m : HigherCat.SegalGamma) (i : Fin n) (k : MultiSimplex n) (hk : k i = ⦋0⦌) :
    Canon.IsWeakEquivalence ((sideSub S).toDiagram.map
      (X := (m, op (zeroAbove i k))) (Y := (m, op k)) (𝟙 m, (toZeroAbove i k).op)) := by
  let F := (sideSub S).toDiagram
  let a : ((m, op (zeroAbove i k)) : CobordismLow.Powers.Index n) ⟶ (m, op k) :=
    (𝟙 m, (toZeroAbove i k).op)
  let b : ((m, op k) : CobordismLow.Powers.Index n) ⟶ (m, op (zeroAbove i k)) :=
    (𝟙 m, (fromZeroAbove i k).op)
  have hk0 : (k i).len = 0 := by simp [hk]
  let H : F.obj (m, op k) ⊗ Δ[1] ⟶ F.obj (m, op k) :=
    { app := fun L ↦ ↾fun x ↦
        ⟨StructuredFamily.spreadAbove x.1.1 i hk0 (edgeParam x.2),
          IsAdmissible.spreadAbove hS x.1.2 i hk0 _⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
        refine Eq.trans ?_
          (StructuredFamily.spreadAbove_reindex x.1.1 i hk0 (edgeParam x.2) f.unop).symm
        show StructuredFamily.spreadAbove _ i hk0 (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
        rw [edgeParam_map]
        rfl }
  have hba : b ≫ a = (𝟙 m, (toZeroAbove i k ≫ fromZeroAbove i k).op) :=
    Prod.ext (Category.comp_id _) rfl
  have hab : a ≫ b = 𝟙 _ :=
    Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj
      (MultiSimplicialSpace.fromZeroAbove_toZeroAbove i k))
  have h₀ : SSet.ι₀ ≫ H = 𝟙 _ := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ Subtype.ext <| StructuredFamily.spreadAbove_eq_self x.1 i hk0 _ fun j _ t p ↦ by
      have aux : ∀ u a b : ℝ, u = 0 → u * a = u * b := fun u a b h ↦ by simp [h]
      exact ⟨aux _ _ _ ((edgeParam_const 0 p).trans Nat.cast_zero),
        aux _ _ _ ((edgeParam_const 0 p).trans Nat.cast_zero)⟩
  have hae : F.map a ≫ SSet.ι₁ ≫ H = F.map a := SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext <| by
      have e := CobordismLow.Opens.fieldBord_map_apply (D := D) a (L := L) y.1
      refine (congrArg (fun z ↦ StructuredFamily.spreadAbove z i hk0 _) e).trans
        (Eq.trans ?_ e.symm)
      refine StructuredFamily.spreadAbove_eq_self _ i hk0 _ fun j hj t p ↦ ?_
      have h0 : (zeroAbove i k j).len = 0 := by simp [zeroAbove, hj]
      let g := (toZeroAbove i k j).toOrderHom
      have hg : ∀ q q', g q = g q' := fun q q' ↦ Fin.ext (by omega)
      let y' : StructuredFamily (fieldStructure D) m (fun j ↦ (zeroAbove i k j).len) L.unop := y.1
      constructor
      · exact congrArg (fun q ↦ (_ : ℝ) * (y'.family.intervals j).lo q
          (TopologicalSimplex.map (𝟙 L.unop) p)) (hg t 0)
      · exact congrArg (fun q ↦ (_ : ℝ) * (y'.family.intervals j).hi q
          (TopologicalSimplex.map (𝟙 L.unop) p)) (hg t (Fin.last _))
  refine Canon.IsWeakEquivalence.of_isHomotopic (g := (SSet.ι₁ ≫ H) ≫ F.map b)
    (IsHomotopic.of_eq ?_) ?_
  · rw [← Category.assoc, hae, ← F.map_comp, hab, F.map_id]
  · refine (IsHomotopic.of_eq ?_).trans (IsHomotopic.of_homotopy H h₀ rfl).symm
    rw [Category.assoc, ← F.map_comp, hba]
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    have hu : edgeParam (SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const L.unop ⦋1⦌ (1 : Fin 2)) : (Δ[1] : SSet.{0}).obj L) =
          ContinuousMap.const _ 1 := ContinuousMap.ext fun p ↦ Subtype.ext
      ((edgeParam_const 1 p).trans (by simp))
    refine Eq.trans (CobordismLow.Opens.fieldBord_map_apply _ _) ?_
    show StructuredFamily.reindex (StructuredFamily.spreadAbove x.1 i hk0 (edgeParam _)) _ _ _ =
      StructuredFamily.spreadAbove x.1 i hk0 (edgeParam _)
    erw [hu]
    refine StructuredFamily.reindex_spreadAbove_one x.1 i hk0 _ fun j ↦ ?_
    by_cases h : i < j
    · exact Or.inl h
    · right
      show (toZeroAbove i k j ≫ fromZeroAbove i k j).toOrderHom = OrderHom.id
      simp only [fromZeroAbove, toZeroAbove, dif_neg h]
      erw [eqToHom_trans, eqToHom_refl]
      rfl

end CobordismProgram.Excision

namespace CobordismProgram.Wall

open CobordismProgram.Excision (sideSub)

variable (n : ℕ)

/-- The bordisms with a domain wall are globular. -/
theorem isEssentiallyConstant_freeze_pBordFrWallGamma (m : HigherCat.SegalGamma) (i : Fin (n + 1))
    (k : Fin (n + 1) → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i k).op ⋙
      (PBordFrWallGamma n (n + 1)).obj m) := by
  intro l
  let F := Functor.uncurry.obj (PBordFrWallGamma n (n + 1))
  let M := (HigherCat.freezeFunctor i k).obj l
  have hM : M i = ⦋0⦌ := by
    simp only [M, HigherCat.freezeFunctor, Functor.pi'_obj, if_neg (lt_irrefl i), if_true]
    rfl
  change HigherCat.IsWeakEquivalence (((PBordFrWallGamma n (n + 1)).obj m).map
    ((HigherCat.freezeFunctor i k).map (HigherCat.toZero l)).op)
  -- freezing is the projection setting the later indices to zero
  have key : ∀ M : Fin (n + 1) → SimplexCategory, M i = ⦋0⦌ →
      HigherCat.IsWeakEquivalence (((PBordFrWallGamma n (n + 1)).obj m).map
        (toZeroAbove i M).op) := fun M hM ↦ by
    let a : ((m, op (zeroAbove i M)) : CobordismLow.Powers.Index (n + 1)) ⟶ (m, op M) :=
      (𝟙 m, (toZeroAbove i M).op)
    have hw : ∀ d, Canon.IsWeakEquivalence ((toWallSide n).app d) := fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toWallSide_app n d)
    have hv := Excision.isWeakEquivalence_sideSub_map_toZeroAbove (S := wallSide n)
      (fun {_ _} hij {_ _ _} x p (h : leavesWall n _ x p) h0 c w ↦ (h h0 c w).imp fun v hv ↦
        ⟨hv.1, hv.2.1, fun i' hi' ↦ hv.2.2 i' (hij.trans hi')⟩) m i M hM
    rw [← HigherCat.Bridge.isWeakEquivalence_iff]
    have h : Canon.IsWeakEquivalence (F.map a) := by
      refine (Canon.IsWeakEquivalence.comp_iff_left (hw (m, op M))).1 ?_
      rw [(toWallSide n).naturality a, Canon.IsWeakEquivalence.comp_iff_right (hw _)]
      exact hv
    refine (congrArg Canon.IsWeakEquivalence ?_).mp h
    exact (congrArg (· ≫ _) (NatTrans.congr_app
      ((PBordFrWallGamma n (n + 1)).map_id m) _)).trans (Category.id_comp _)
  have e : (HigherCat.freezeFunctor i k).obj (HigherCat.zeroIndex (n + 1)) = zeroAbove i M :=
    funext fun j ↦ by
      simp only [zeroAbove, M, HigherCat.freezeFunctor, Functor.pi'_obj]
      split_ifs with h₁ h₂ h₃ <;> first | rfl | omega
  have eM : (HigherCat.freezeFunctor i k).map (HigherCat.toZero l) ≫ eqToHom e =
      toZeroAbove i M := funext fun j ↦ by
    rw [Pi.comp_apply, Functor.eqToHom_proj, toZeroAbove]
    by_cases hj : j < i
    · rw [dif_neg (not_lt.2 hj.le)]
      have key : ∀ {G : (Fin (n + 1) → SimplexCategory) ⥤ SimplexCategory}
          (_ : G = (Functor.const _).obj (k j)) (h : G.obj l = G.obj (HigherCat.zeroIndex (n + 1))),
          G.map (HigherCat.toZero l) = eqToHom h := by
        rintro G rfl h
        rfl
      simp only [HigherCat.freezeFunctor, Functor.pi'_map, key (if_pos hj) (by simp [if_pos hj])]
      exact eqToHom_trans _ _
    · have : Subsingleton (M j ⟶ zeroAbove i M j) := by
        rw [show zeroAbove i M j = ⦋0⦌ by
          rcases (not_lt.1 hj).eq_or_lt with h | h
          · rw [zeroAbove, if_neg (by omega), ← h, hM]
          · exact if_pos h]
        infer_instance
      exact Subsingleton.elim _ _
  have he : ∀ {a b : Fin (n + 1) → SimplexCategory} (q : a = b),
      HigherCat.IsWeakEquivalence
        (((PBordFrWallGamma n (n + 1)).obj m).map (eqToHom q).op) := by
    rintro a _ rfl
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    exact HigherCat.isWeakEquivalence_id _
  have h := key M hM
  rw [← eM, op_comp, Functor.map_comp] at h
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.comp_iff_right
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (he e))).1
        ((HigherCat.Bridge.isWeakEquivalence_iff _).2 h)))

end CobordismProgram.Wall
