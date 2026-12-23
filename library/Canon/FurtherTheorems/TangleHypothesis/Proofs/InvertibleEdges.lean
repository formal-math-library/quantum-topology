import Canon.FurtherTheorems.TangleHypothesis.Proofs.EdgeProducts
import Canon.FurtherTheorems.TangleHypothesis.Proofs.Evaluation
import Canon.FurtherTheorems.TangleHypothesis.Proofs.JointEval

/-!
# Exponentials of a monoidal target by a diagram with adjoints

Let `Z` be an injectively fibrant multi-simplicial space which is Segal in all directions, complete
in the direction `i`, and contractible where an index before `i` vanishes.  When the `i`-cells of
`A` have adjoints in every exponential of `Z` to which `A` maps, each edge of the exponential of
`Z` by `A` in the direction `i` is invertible.

## Main results

* `FurtherTheorems.TangleHypothesis.isInvertibleEdge_expAlong`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (lift toUnit)

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon CobordismProgram.Powers
open Canon.MultiSimplicialSpace
open HigherCat (NUpleSimplicialSpace)
open HigherCat.Bridge (HasAdjointCells cellPoint)

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- The value of an exponential at a point of the exponent, on points. -/
theorem expEval_app {J : Type} [SmallCategory J] (Z W : J ⥤ SSet.{0}) (p : J) (w : (W.obj p) _⦋0⦌)
    (z : ((diagramExp W Z).obj p) _⦋0⦌) : (expEval Z W p w).app (op ⦋0⦌) z =
      (((ihom.ev W).app Z).app p).app (op ⦋0⦌)
        ((w, z) : (W.obj p).obj (op ⦋0⦌) × ((diagramExp W Z).obj p).obj (op ⦋0⦌)) :=
  congrArg ((((ihom.ev W).app Z).app p).app (op ⦋0⦌)) (Prod.ext (by
    change (SSet.const w).app (op ⦋0⦌) z = w
    simp) rfl)

variable {N : ℕ} {i : Fin N} {Z A W : MultiSimplicialSpace.{0} N}

/-- The values of a map into an exponential are invertible when those at the cells are. -/
theorem isInvertibleEdge_expEval (hi : 0 < (i : ℕ)) (hZ : IsInjectivelyFibrant Z)
    (hS : ∀ j l, (Z.direction j l).IsSegalSpace)
    (h₀ : ∀ (l : MultiSimplex N) (j : Fin N), j < i → l j = ⦋0⦌ →
      IsWeakEquivalence (toUnit (Z.obj (op l))))
    (hC : ∀ l, (Z.direction i l).IsCompleteSegalSpace)
    (hW : ∀ {l l' : MultiSimplex N} (g : l ⟶ l'), (∀ j, i ≤ j → IsIso (g j)) → IsIso (W.map g.op))
    (u : A ⟶ diagramExp W Z)
    (hu : ∀ c : (A.obj (op (MultiSimplex.cell i N))) _⦋0⦌,
      HasAdjointCells (NUpleSimplicialSpace.cells i (diagramExp W Z))
        (cellPoint ((u.app _).app (op ⦋0⦌) c)))
    (l : MultiSimplex N) (hl : ∀ j, i ≤ j → l j = ⦋0⦌) (y : (A.obj (op l)) _⦋0⦌)
    (k : MultiSimplex N) (a : (directionFunctor i k).obj ⦋1⦌ ⟶ l)
    (ha : ∀ j < i, ∃ h, a j = eqToHom h)
    (w : (W.obj (op ((directionFunctor i k).obj ⦋1⦌))) _⦋0⦌) :
    (Z.direction i k).IsInvertibleEdge ((expEval Z W _ w).app (op ⦋0⦌)
      (((diagramExp W Z).map a.op).app (op ⦋0⦌) ((u.app _).app (op ⦋0⦌) y))) := by
  suffices H : ∀ (T : ℕ) (l : MultiSimplex N) (hl : ∀ j, i ≤ j → l j = ⦋0⦌)
      (hT : ∀ j < i, T ≤ j → l j = ⦋1⦌) (y : (A.obj (op l)) _⦋0⦌)
      (k : MultiSimplex N) (a : (directionFunctor i k).obj ⦋1⦌ ⟶ l)
      (ha : ∀ j < i, ∃ h, a j = eqToHom h)
      (w : (W.obj (op ((directionFunctor i k).obj ⦋1⦌))) _⦋0⦌),
      (Z.direction i k).IsInvertibleEdge ((expEval Z W _ w).app (op ⦋0⦌)
        (((diagramExp W Z).map a.op).app (op ⦋0⦌) ((u.app _).app (op ⦋0⦌) y))) from
    H i l hl (fun j hj hj' => absurd hj (not_lt.2 (Fin.le_def.2 hj'))) y k a ha w
  intro T
  induction T with
  | zero =>
    intro l hl hT y k a ha w
    obtain rfl : l = MultiSimplex.cell i N := funext fun j => SimplexCategory.ext (by
      rw [cell_len]
      split_ifs with hj
      · exact congrArg SimplexCategory.len (hT j hj (Nat.zero_le _))
      · exact congrArg SimplexCategory.len (hl j (not_lt.1 hj)))
    rw [expEval_app]
    exact isInvertibleEdge_eval_of_hasAdjointsAt i hi hZ hS hC h₀ k a ha hW w _ (hu y)
  | succ T ih =>
    intro l hl hT y k a ha w
    by_cases hTi : T < i
    · let t : Fin N := ⟨T, hTi.trans i.2⟩
      have hti : t < i := hTi
      obtain ⟨k, n, rfl⟩ : ∃ k₀ n, k = (directionFunctor t k₀).obj ⦋n⦌ := ⟨k, (k t).len, by
        rw [directionFunctor_obj]
        exact (Function.update_eq_self t k).symm⟩
      refine isInvertibleEdge_of_edges hti.ne (hS t) (fun l => h₀ l t hti) hC k n _ fun g => ?_
      let G : (directionFunctor i ((directionFunctor t k).obj ⦋1⦌)).obj ⦋1⦌ ⟶
          (directionFunctor i ((directionFunctor t k).obj ⦋n⦌)).obj ⦋1⦌ :=
        (directionHom i ((directionFunctor t k).map g)).app ⦋1⦌
      let l' : MultiSimplex N := fun j =>
        if j < i then (directionFunctor i ((directionFunctor t k).obj ⦋1⦌)).obj ⦋1⦌ j else ⦋0⦌
      let a' : (directionFunctor i ((directionFunctor t k).obj ⦋1⦌)).obj ⦋1⦌ ⟶ l' := fun j =>
        if h : j < i then eqToHom (if_pos h).symm else SimplexCategory.const _ _ 0
      let g' : l' ⟶ l := fun j =>
        if h : j < i then eqToHom (if_pos h) ≫ (G ≫ a) j else SimplexCategory.const _ _ 0
      have e : a' ≫ g' = G ≫ a := funext fun j => by
        by_cases h : j < i
        · have h₁ : a' j = eqToHom (if_pos h).symm := dif_pos h
          have h₂ : g' j = eqToHom (if_pos h) ≫ (G ≫ a) j := dif_pos h
          change a' j ≫ g' j = _
          rw [h₁, h₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · have : Subsingleton ((directionFunctor i ((directionFunctor t k).obj ⦋1⦌)).obj ⦋1⦌ j ⟶
              l j) := by
            rw [hl j (not_lt.1 h)]
            infer_instance
          exact Subsingleton.elim _ _
      have hT' : ∀ j < i, T ≤ j → l' j = ⦋1⦌ := fun j hj hTj => by
        refine (if_pos hj).trans ((directionFunctor_obj_of_ne hj.ne _).trans ?_)
        by_cases hjt : j = t
        · subst hjt
          exact directionFunctor_obj_self _
        · obtain ⟨h, -⟩ := ha j hj
          rw [directionFunctor_obj_of_ne hj.ne] at h
          refine (directionFunctor_obj_of_ne hjt _).trans
            ((directionFunctor_obj_of_ne hjt _).symm.trans (h.trans (hT j hj ?_)))
          exact Nat.lt_of_le_of_ne hTj fun h => hjt (Fin.ext h.symm)
      have key := ih l' (fun j hj => if_neg (not_lt.2 hj)) hT' ((A.map g'.op).app (op ⦋0⦌) y)
        ((directionFunctor t k).obj ⦋1⦌) a' (fun j hj => ⟨_, dif_pos hj⟩)
        ((W.map G.op).app (op ⦋0⦌) w)
      refine (congrArg (Z.direction i ((directionFunctor t k).obj ⦋1⦌)).IsInvertibleEdge ?_).mp key
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (map_comp_expEval Z W G.op (w := w) rfl) (op ⦋0⦌))
          (((diagramExp W Z).map a.op).app (op ⦋0⦌) ((u.app _).app (op ⦋0⦌) y))
      refine Eq.trans (congrArg ((expEval Z W _ _).app (op ⦋0⦌)) ?_) h₁
      have h₂ : ∀ {p q r : MultiSimplex N} (b : p ⟶ q) (c : q ⟶ r)
          (z : ((diagramExp W Z).obj (op r)) _⦋0⦌),
          ((diagramExp W Z).map b.op).app (op ⦋0⦌) (((diagramExp W Z).map c.op).app (op ⦋0⦌) z) =
            ((diagramExp W Z).map (b ≫ c).op).app (op ⦋0⦌) z := fun b c z =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((diagramExp W Z).map_comp c.op b.op) (op ⦋0⦌)) z).symm
      have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality g'.op) (op ⦋0⦌)) y
      refine (congrArg (((diagramExp W Z).map a'.op).app (op ⦋0⦌)) h₃).trans ?_
      exact (h₂ a' g' _).trans ((congrArg (fun b => ((diagramExp W Z).map (Quiver.Hom.op b)).app
        (op ⦋0⦌) ((u.app (op l)).app (op ⦋0⦌) y)) e).trans (h₂ G a _).symm)
    · exact ih l hl (fun j hj hj' => absurd (Fin.lt_def.1 hj) (by omega)) y k a ha w

/-- A multi-index is a product of two when in each direction one of them vanishes and the other is
the same. -/
theorem bijective_of_vanishing {x l κ : MultiSimplex N} (α : x ⟶ l) (β : x ⟶ κ)
    (h : ∀ j, IsIso (α j) ∧ κ j = ⦋0⦌ ∨ IsIso (β j) ∧ l j = ⦋0⦌) (c : (MultiSimplex N)ᵒᵖ) :
    Function.Bijective fun g : op x ⟶ c => (α.op ≫ g, β.op ≫ g) := by
  have hs : ∀ {a b : SimplexCategory}, b = ⦋0⦌ → ∀ f g : a ⟶ b, f = g := by
    rintro a _ rfl f g
    exact Subsingleton.elim f g
  refine ⟨fun g g' e => Quiver.Hom.unop_inj (funext fun j => ?_), fun ⟨p, q⟩ => ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨_, -⟩ | ⟨_, -⟩ := h j
    · exact (cancel_mono (α j)).1 (congrFun (congrArg Quiver.Hom.unop e₁) j)
    · exact (cancel_mono (β j)).1 (congrFun (congrArg Quiver.Hom.unop e₂) j)
  · have key : ∀ j, ∃ g : c.unop j ⟶ x j, g ≫ α j = p.unop j ∧ g ≫ β j = q.unop j := fun j => by
      obtain ⟨_, hj⟩ | ⟨_, hj⟩ := h j
      · exact ⟨p.unop j ≫ inv (α j), by simp, hs hj _ _⟩
      · exact ⟨q.unop j ≫ inv (β j), hs hj _ _, by simp⟩
    choose g hg hg' using key
    exact ⟨Quiver.Hom.op g, Prod.ext (Quiver.Hom.unop_inj (funext hg))
      (Quiver.Hom.unop_inj (funext hg'))⟩

/-- The diagram corepresented by an index that vanishes before a direction only depends on the
indices from that direction on. -/
theorem isIso_corep_map {κ : MultiSimplex N} (hκ : ∀ j < i, κ j = ⦋0⦌) {l l' : MultiSimplex N}
    (g : l ⟶ l') (hg : ∀ j, i ≤ j → IsIso (g j)) :
    IsIso ((mapSpace.corep (op κ) : MultiSimplicialSpace.{0} N).map g.op) := by
  have hs : ∀ {a b : SimplexCategory}, b = ⦋0⦌ → ∀ f g : a ⟶ b, f = g := by
    rintro a _ rfl f g
    exact Subsingleton.elim f g
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun p q e => Quiver.Hom.unop_inj (funext fun j => ?_),
    fun p => ⟨Quiver.Hom.op fun j => if h : i ≤ j then
      haveI := hg j h
      inv (g j) ≫ p.unop j else SimplexCategory.const _ _ 0, ?_⟩⟩
  · by_cases h : i ≤ j
    · have := hg j h
      exact (cancel_epi (g j)).1 (congrFun (congrArg Quiver.Hom.unop e) j)
    · exact hs (hκ j (not_le.1 h)) _ _
  · refine Quiver.Hom.unop_inj (funext fun j => ?_)
    change g j ≫ dite _ _ _ = p.unop j
    by_cases h : i ≤ j
    · have := hg j h
      rw [dif_pos h, IsIso.hom_inv_id_assoc]
    · exact hs (hκ j (not_le.1 h)) _ _

/-- Let `A` be degenerate above a vanishing index in the direction `i`, and let its `i`-cells have
adjoints in every power of `Z` to which `A` maps.  Then all edges of the exponential in that
direction are invertible, at indices which vanish in the directions before. -/
theorem isInvertibleEdge_expAlong (hi : 0 < (i : ℕ)) (hZ : IsInjectivelyFibrant Z)
    (hS : ∀ j l, (Z.direction j l).IsSegalSpace)
    (h₀ : ∀ (l : MultiSimplex N) (j : Fin N), j < i → l j = ⦋0⦌ →
      IsWeakEquivalence (toUnit (Z.obj (op l))))
    (hC : ∀ l, (Z.direction i l).IsCompleteSegalSpace)
    (hC' : ∀ (W : MultiSimplicialSpace.{0} N) l,
      (MultiSimplicialSpace.direction (diagramExp W Z) i l).IsCompleteSegalSpace)
    (hA : ∀ l : MultiSimplex N, l i = ⦋0⦌ →
      Function.Surjective (SSet.mapπ₀ (A.map (toZeroAbove i l).op)))
    (hu : ∀ (W : MultiSimplicialSpace.{0} N) (u : A ⟶ diagramExp W Z)
      (c : (A.obj (op (MultiSimplex.cell i N))) _⦋0⦌),
      HasAdjointCells (NUpleSimplicialSpace.cells i (diagramExp W Z))
        (cellPoint ((u.app _).app (op ⦋0⦌) c)))
    (k : MultiSimplex N) (hk : ∀ j < i, k j = ⦋0⦌)
    (f : ((expAlong (directionFunctor i k).op A Z) _⦋1⦌) _⦋0⦌) :
    (expAlong (directionFunctor i k).op A Z).IsInvertibleEdge f := by
  have hs : ∀ {a b : SimplexCategory}, b = ⦋0⦌ → ∀ f g : a ⟶ b, f = g := by
    rintro a _ rfl f g
    exact Subsingleton.elim f g
  let κ := (directionFunctor i k).obj ⦋1⦌
  obtain ⟨y, hy⟩ := ((isIso_iff_bijective
    ((powerMaps Z A (op κ)).hom.app (op ⦋0⦌))).1 inferInstance).2 f
  obtain ⟨u, rfl⟩ := ofHom_surjective y
  refine isInvertibleEdge_of_vanishing hZ (fun W => hC' W k) hA f fun l hl x => ?_
  let k' : MultiSimplex N := fun j => if j < i then l j else k j
  let b : k' ⟶ k := fun j => if h : j < i then SimplexCategory.const _ _ 0 else eqToHom (if_neg h)
  let β : directionFunctor i k' ⟶ directionFunctor i k := directionHom i b
  let α : directionFunctor i k' ⟶ (Functor.const _).obj l :=
    { app := fun a j => if h : j < i then eqToHom ((directionFunctor_obj_of_ne h.ne a).trans
          (if_pos h)) else SimplexCategory.const _ _ 0
      naturality := fun a b g => funext fun j => by
        change (directionFunctor i k').map g j ≫ dite _ _ _ = dite _ _ _ ≫ 𝟙 (l j)
        by_cases h : j < i
        · rw [dif_pos h, dif_pos h, directionFunctor_map_of_ne h.ne]
          simp only [eqToHom_trans, Category.comp_id]
        · exact hs (hl j (not_lt.1 h)) _ _ }
  let a : (Functor.const SimplexCategoryᵒᵖ).obj (op l) ⟶ (directionFunctor i k').op :=
    { app := fun x => (α.app x.unop).op
      naturality := fun _ _ g => congrArg Quiver.Hom.op (α.naturality g.unop).symm }
  let Φ := jointEvalAlong Z a (NatTrans.op β)
  have : ∀ x, IsIso (Φ.app x) := fun x =>
    isIso_jointEval Z _ _ (bijective_of_vanishing (α.app x.unop) (β.app x.unop) fun j => by
      by_cases h : j < i
      · refine Or.inl ⟨?_, (directionFunctor_obj_of_ne h.ne _).trans (hk j h)⟩
        change IsIso (dite _ _ _)
        rw [dif_pos h]
        infer_instance
      · refine Or.inr ⟨?_, hl j (not_lt.1 h)⟩
        change IsIso ((directionHom i b).app x.unop j)
        by_cases hj : j = i
        · subst hj
          rw [directionHom_app_self]
          infer_instance
        · have : IsIso (b j) := by
            change IsIso (dite _ _ _)
            rw [dif_neg h]
            infer_instance
          rw [directionHom_app_of_ne _ _ hj]
          infer_instance)
  have hΦ : IsIso Φ := NatIso.isIso_of_isIso_app Φ
  let y₀ := (x.app (op l)).app (op ⦋0⦌) (𝟙 (op l))
  have e₁ := powerLevel_hom_app Z A u x
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (powerLevel_comp_jointEval Z
    (a.app (op ⦋1⦌)) ((NatTrans.op β).app (op ⦋1⦌))) (op ⦋0⦌)) ((u.app (op l)).app (op ⦋0⦌) y₀)
  have hκ : ∀ j < i, κ j = ⦋0⦌ := fun j h => (directionFunctor_obj_of_ne h.ne _).trans (hk j h)
  have H := isInvertibleEdge_expEval hi hZ hS h₀ hC (W := mapSpace.corep (op κ))
    (isIso_corep_map hκ) u (hu _ u) l hl y₀ k' (α.app ⦋1⦌) (fun j h => ⟨_, dif_pos h⟩)
    (β.app ⦋1⦌).op
  have e : (Φ.app (op ⦋1⦌)).app (op ⦋0⦌) (((expAlongMap (directionFunctor i k).op x Z).app
      (op ⦋1⦌)).app (op ⦋0⦌) f) = (expEval Z (mapSpace.corep (op κ)) _ (β.app ⦋1⦌).op).app (op ⦋0⦌)
        (((diagramExp (mapSpace.corep (op κ)) Z).map (α.app ⦋1⦌).op).app (op ⦋0⦌)
          ((u.app (op l)).app (op ⦋0⦌) y₀)) := by
    rw [← hy]
    exact (congrArg ((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)) e₁.symm).trans e₂
  have := isInvertibleEdge_map (inv Φ)
    ((congrArg (Z.direction i k').IsInvertibleEdge e).mpr H)
  rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app, IsIso.hom_inv_id] at this

end FurtherTheorems.TangleHypothesis
