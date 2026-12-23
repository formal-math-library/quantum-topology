import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.CobordismSingularities.Proofs.Looping.Restriction
import Canon.Lemmas.HigherCat.GammaSmashLeftUnit
import Canon.Lemmas.HigherCat.GammaSmashPair

/-!
# The delooped generator as a collapse of an arrow

The diagram corepresented by `(⟨1⟩, K)`, restricted along `deloopIndex`, is the diagram
corepresented by `(⟨1⟩, (1, K))` with the part of the cells that have base label or constant
head collapsed to the diagram corepresented by `(⟨0⟩, (0, K))`.

## Main definitions

* `CobordismSingularities.Looping.restrictElement`: a map out of a corepresentable into a
  restricted corepresentable, by its element.
* `CobordismSingularities.Looping.collapsedPart K`: the collapsed part.

## Main results

* `CobordismSingularities.Looping.isPushout_generator`: the pushout.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow
open InfinityCat (FinPtd)

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ}

/-- The map out of the diagram of `i` into the restriction of the diagram of `j` along
`deloopIndex` given by an arrow `j ⟶ deloopIndex i`. -/
def restrictElement {i : Local.Index (d + 1)} {j : Local.Index d}
    (f : j ⟶ (deloopIndex d).obj i) : Local.corep i ⟶ deloopIndex d ⋙ Local.corep j where
  app x :=
    { app := fun _ ↦ ↾fun φ : i ⟶ x ↦ (f ≫ (deloopIndex d).map φ : j ⟶ (deloopIndex d).obj x)
      naturality := fun _ _ _ ↦ rfl }
  naturality x y a := by
    ext l φ
    show f ≫ (deloopIndex d).map ((show i ⟶ x from φ) ≫ a) =
      (f ≫ (deloopIndex d).map (show i ⟶ x from φ)) ≫ (deloopIndex d).map a
    rw [Functor.map_comp, Category.assoc]

variable (K : Fin d → SimplexCategory)

/-- The index of the arrows over `K`. -/
abbrev arrowAt : Local.Index (d + 1) := Local.Index.mk 1 ((consFunctor d).obj (⦋1⦌, K))

/-- The index of the objects over `K`. -/
abbrev objectAt : Local.Index (d + 1) := Local.Index.mk 1 ((consFunctor d).obj (⦋0⦌, K))

/-- The index of the unit over `K`. -/
abbrev unitAt : Local.Index (d + 1) := Local.Index.mk 0 ((consFunctor d).obj (⦋0⦌, K))

/-- The arrow corepresenting the cell of the generator. -/
def cellArrow : Local.Index.mk 1 K ⟶ (deloopIndex d).obj (arrowAt K) :=
  Prod.mkHom (SegalGamma.oneSmashRightIso.inv.app (1 : ℕ)) (𝟙 _)

/-- The arrow corepresenting the base of the generator. -/
def baseArrow : Local.Index.mk 1 K ⟶ (deloopIndex d).obj (unitAt K) :=
  Prod.mkHom (InducedCategory.homMk { toFun := fun _ ↦ 0, map_point := rfl }) (𝟙 _)

/-- The cell of the generator. -/
def cellMap : Local.corep (arrowAt K) ⟶ deloopIndex d ⋙ Local.corep (Local.Index.mk 1 K) :=
  restrictElement (cellArrow K)

/-- The base of the generator. -/
def baseMap : Local.corep (unitAt K) ⟶ deloopIndex d ⋙ Local.corep (Local.Index.mk 1 K) :=
  restrictElement (baseArrow K)

/-- The degeneracy of the base over the arrows. -/
def toUnitAt : unitAt K ⟶ arrowAt K :=
  Prod.mkHom (SegalGamma.unitHom (1 : ℕ))
    ((consFunctor d).map (Prod.mkHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 K))).op

variable {K}
variable {x : Local.Index (d + 1)}

/-- The label of a cell of the diagram of the arrows. -/
def label (φ : arrowAt K ⟶ x) : Fin ((show ℕ from x.1) + 1) := φ.1.hom.toFun (1 : Fin 2)

/-- The gap of the head of a cell of the diagram of the arrows. -/
def gap (φ : arrowAt K ⟶ x) : Fin ((x.2.unop 0).len + 1) :=
  cutIndex (φ.2.unop 0).toOrderHom (1 : Fin 2)

/-- Morphisms out of `⟨1⟩` are determined by their value at `1`. -/
theorem hom_one_ext {m : SegalGamma} {f g : @Quiver.Hom SegalGamma _ (1 : ℕ) m}
    (h : f.hom.toFun (1 : Fin 2) = g.hom.toFun (1 : Fin 2)) : f = g := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext a
  refine Fin.cases ?_ (fun b ↦ ?_) a
  · exact f.hom.map_point.trans g.hom.map_point.symm
  · rw [Subsingleton.elim (α := Fin 1) b 0]
    exact h

/-- The value of the cell map at a cell is given by the pair of its gap and its label. -/
theorem cellMap_fst_apply (φ : arrowAt K ⟶ x) :
    (cellArrow K ≫ (deloopIndex d).map φ).1.hom.toFun (1 : Fin 2) =
      ((FinPtd.ofGamma.{0}.map (SegalGamma.ofSimplex.map (φ.2.unop 0).op)
          (0 : Fin 1)).bind fun a ↦
        (FinPtd.ofGamma.{0}.map φ.1 (0 : Fin 1)).map fun b ↦
          finProdFinEquiv (a, b)).elim 0 Fin.succ := by
  let f := SegalGamma.ofSimplex.map (φ.2.unop 0).op
  have e : (deloopIndex d).map φ =
      Prod.mkHom (SegalGamma.smash.map (X := (((1 : ℕ) : SegalGamma), ((1 : ℕ) : SegalGamma)))
        (Y := (SegalGamma.ofSimplex.obj (op (x.2.unop 0)), x.1)) (f, φ.1))
        ((deloopIndex d).map φ).2 := by
    refine Prod.ext ?_ rfl
    show SegalGamma.smash.map (_ : _ × _) ≫ SegalGamma.smash.map (_ : _ × _) =
      SegalGamma.smash.map _
    rw [← Functor.map_comp]
    exact congrArg _ (Prod.ext (Category.id_comp _) (Category.comp_id _))
  rw [e]
  show (SegalGamma.smash.map (X := (((1 : ℕ) : SegalGamma), ((1 : ℕ) : SegalGamma)))
    (Y := (SegalGamma.ofSimplex.obj (op (x.2.unop 0)), x.1)) (f, φ.1)).hom.toFun
      ((SegalGamma.oneSmashRightIso.inv.app (1 : ℕ)).hom.toFun (1 : Fin 2)) = _
  have hinv : (SegalGamma.oneSmashRightIso.inv.app (1 : ℕ)).hom.toFun (1 : Fin 2) =
      (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))).succ := by
    have h := congrArg (fun t : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) ↦
      (t.hom.toFun (1 : Fin 2)).val) (SegalGamma.oneSmashRightIso.inv_hom_id_app (1 : ℕ))
    exact Fin.ext ((SegalGamma.oneSmashRightIso_hom_app_hom_toFun_val 1 _).symm.trans h)
  rw [hinv]
  exact SegalGamma.smash_map_hom_toFun_succ f φ.1 (0 : Fin 1) (0 : Fin 1)

/-- A cell whose gap or label is the base goes to the base. -/
theorem cellMap_fst_eq_zero (φ : arrowAt K ⟶ x) (h : gap φ = 0 ∨ label φ = 0) :
    (cellArrow K ≫ (deloopIndex d).map φ).1.hom.toFun (1 : Fin 2) = 0 := by
  rw [cellMap_fst_apply]
  rcases h with h | h
  · exact (congrArg (fun o ↦ (Option.bind o _).elim 0 Fin.succ)
      (FinPtd.ofGamma_map_apply_of_eq_zero (a := 1) (SegalGamma.ofSimplex.map (φ.2.unop 0).op)
        (0 : Fin 1) h)).trans rfl
  · rw [FinPtd.ofGamma_map_apply_of_eq_zero φ.1 0 h]
    cases FinPtd.ofGamma.{0}.map (SegalGamma.ofSimplex.map (φ.2.unop 0).op) (0 : Fin 1) <;> rfl

/-- A cell whose gap and label are not the base goes to their pair. -/
theorem cellMap_fst_eq_succ (φ : arrowAt K ⟶ x) (hg : gap φ ≠ 0) (hl : label φ ≠ 0) :
    (cellArrow K ≫ (deloopIndex d).map φ).1.hom.toFun (1 : Fin 2) =
      (finProdFinEquiv ((gap φ).pred hg, (label φ).pred hl)).succ := by
  refine (cellMap_fst_apply φ).trans
    ((congrArg (fun o ↦ (Option.bind o _).elim 0 Fin.succ)
      (FinPtd.ofGamma_map_apply_of_eq_succ (a := 1) (SegalGamma.ofSimplex.map (φ.2.unop 0).op)
        (0 : Fin 1) ((gap φ).pred hg) (Fin.succ_pred _ hg).symm)).trans ?_)
  exact congrArg
    (fun o ↦ (Option.map (fun b ↦ finProdFinEquiv ((gap φ).pred hg, b)) o).elim 0 Fin.succ)
    (FinPtd.ofGamma_map_apply_of_eq_succ φ.1 0 ((label φ).pred hl) (Fin.succ_pred _ hl).symm)

/-- A monotone map to `⦋1⦌` with a gap is determined by it. -/
theorem toOrderHom_eq_of_gap {a : SimplexCategory} {h h' : a ⟶ ⦋1⦌}
    (he : cutIndex h.toOrderHom (1 : Fin 2) = cutIndex h'.toOrderHom (1 : Fin 2))
    (hne : cutIndex h.toOrderHom (1 : Fin 2) ≠ 0) : h = h' := by
  have key : ∀ g : a ⟶ ⦋1⦌, cutIndex g.toOrderHom (1 : Fin 2) ≠ 0 →
      ∀ i, g.toOrderHom i < (1 : Fin 2) ↔ i < cutIndex g.toOrderHom (1 : Fin 2) := by
    intro g hg i
    rw [lt_iff_val_lt_card]
    have hc : (Finset.univ.filter fun i ↦ g.toOrderHom i < (1 : Fin 2)).card < a.len + 1 := by
      refine lt_of_le_of_ne ((Finset.card_filter_le _ _).trans
        (le_of_eq (Finset.card_fin _))) fun hc ↦ hg ?_
      simp [cutIndex, hc]
    rw [Fin.lt_def]
    show _ ↔ _ < (Fin.ofNat (a.len + 1) _).val
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hc]
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  have h₁ := key h hne i
  have h₂ := key h' (he ▸ hne) i
  rw [← he] at h₂
  have : ∀ u v : Fin 2, (u < 1 ↔ v < 1) → u = v := by decide
  exact this _ _ (h₁.trans h₂.symm)

variable (K) in
/-- The cells of the arrows with base gap or base label. -/
def collapsedPart : Local.Sub (Local.corep (arrowAt K)) :=
  Local.Sub.ofMem (fun {x _} φ ↦ gap (K := K) (x := x) φ = 0 ∨ label (K := K) (x := x) φ = 0)
    (fun _ _ h ↦ h) fun {x y} a _ φ h ↦ by
      rcases h with h | h
      · refine Or.inl ?_
        change cutIndex ((a.2.unop 0 ≫ (show arrowAt K ⟶ x from φ).2.unop 0)).toOrderHom
          (1 : Fin 2) = 0
        refine (cutIndex_comp _ _ _).trans ?_
        exact (congrArg (cutIndex _) h).trans (cutIndex_zero _)
      · exact Or.inr ((congrArg a.1.hom.toFun h).trans a.1.hom.map_point)

variable (K) in
/-- The square of the generator commutes. -/
theorem generator_w : (collapsedPart K).ι ≫ cellMap K =
    ((collapsedPart K).ι ≫ Local.corepMap (toUnitAt K)) ≫ baseMap K := by
  ext x l ⟨φ, hφ⟩
  refine Prod.ext (hom_one_ext ?_) ?_
  · refine (cellMap_fst_eq_zero φ hφ).trans ?_
    exact (((deloopIndex d).map (toUnitAt K ≫ φ)).1.hom.map_point).symm
  · show 𝟙 _ ≫ ((deloopIndex d).map φ).2 = 𝟙 _ ≫ ((deloopIndex d).map (toUnitAt K ≫ φ)).2
    rfl

variable (K) in
/-- **The generator is the collapse of the arrows.** -/
theorem isPushout_generator :
    IsPushout (collapsedPart K).ι ((collapsedPart K).ι ≫ Local.corepMap (toUnitAt K))
      (cellMap K) (baseMap K) := by
  refine Local.Sub.isPushout_of_app (generator_w K) fun x l ↦ IsPushout.flip ?_
  have : Mono (((baseMap K).app x).app l) := (mono_iff_injective _).2 fun a b e ↦ by
    refine Prod.ext (SegalGamma.hom_zero_ext _ _) ?_
    have e₂ := congrArg Prod.snd e
    refine Quiver.Hom.unop_inj (funext fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j)
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · exact congrArg (fun t ↦ t.unop j)
        ((Category.id_comp _).symm.trans (e₂.trans (Category.id_comp _)))
  refine Limits.Types.isPushout_of_isPullback_of_mono' ?_ ?_ fun φ φ' hφ hφ' e ↦ ?_
  · refine (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, fun a b e ↦ Subtype.ext e.2,
      fun b φ e ↦ ⟨⟨φ, ?_⟩, ?_, rfl⟩⟩
    · exact congrArg (fun t ↦ (t.app x).app l) (generator_w K).symm
    · by_contra hn
      change ¬(gap φ = 0 ∨ label φ = 0) at hn
      rw [not_or] at hn
      have h₁ := congrArg (fun t : Local.Index.mk 1 K ⟶ (deloopIndex d).obj x ↦
        t.1.hom.toFun (1 : Fin 2)) e
      have h₂ : (baseArrow K ≫ (deloopIndex d).map b).1.hom.toFun (1 : Fin 2) = 0 :=
        ((deloopIndex d).map b).1.hom.map_point
      have h₃ := (h₂.symm.trans h₁).trans (cellMap_fst_eq_succ φ hn.1 hn.2)
      exact (Fin.succ_ne_zero _) h₃.symm
    · refine Prod.ext (SegalGamma.hom_zero_ext _ _) ?_
      have e₂ := congrArg Prod.snd e
      refine Quiver.Hom.unop_inj (funext fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j)
      · exact SimplexCategory.isTerminalZero.hom_ext _ _
      · exact (Category.comp_id _).trans (congrArg (fun t ↦ t.unop j)
          ((Category.id_comp _).symm.trans (e₂.symm.trans (Category.id_comp _))))
  · refine Set.eq_univ_of_forall fun t ↦ ?_
    change Local.Index.mk 1 K ⟶ (deloopIndex d).obj x at t
    by_cases h0 : t.1.hom.toFun (1 : Fin 2) = 0
    · refine Or.inl ⟨Prod.mkHom (SegalGamma.unitHom x.1) (show x.2.unop ⟶ _ from
        fun j ↦ Fin.cases (SimplexCategory.const _ ⦋0⦌ 0) (fun j ↦ t.2.unop j) j).op, ?_⟩
      refine Prod.ext (hom_one_ext ?_) ?_
      · exact (((deloopIndex d).map _).1.hom.map_point).trans h0.symm
      · exact (Category.id_comp _).trans rfl
    · let p : Fin (x.2.unop 0).len × Fin (show ℕ from x.1) :=
        finProdFinEquiv.symm ((t.1.hom.toFun (1 : Fin 2)).pred h0)
      let g : @Quiver.Hom SegalGamma _ (1 : ℕ) x.1 := InducedCategory.homMk
        { toFun := fun a ↦ Fin.cases 0 (fun _ ↦ p.2.succ) a, map_point := rfl }
      let hd : x.2.unop 0 ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
        { toFun := fun i ↦ if i ≤ p.1.castSucc then 0 else 1
          monotone' := fun a b hab ↦ by
            show (if a ≤ p.1.castSucc then (0 : Fin 2) else 1) ≤
              (if b ≤ p.1.castSucc then (0 : Fin 2) else 1)
            split_ifs with ha hb <;> simp_all
            exact absurd (hab.trans (by assumption)) (not_le.2 ha) }
      let φ : arrowAt K ⟶ x := Prod.mkHom g (show x.2.unop ⟶ _ from
        fun j ↦ Fin.cases hd (fun j ↦ t.2.unop j) j).op
      refine Or.inr ⟨φ, Prod.ext (hom_one_ext ?_) ((Category.id_comp _).trans rfl)⟩
      have hg : gap φ = p.1.succ := by
        have hc : (Finset.univ.filter fun i ↦ hd.toOrderHom i < (1 : Fin 2)) =
            Finset.Iic p.1.castSucc := by
          ext i
          rw [Finset.mem_filter, Finset.mem_Iic]
          refine ⟨fun h ↦ not_not.1 fun hi ↦ ?_, fun hi ↦ ⟨Finset.mem_univ _, ?_⟩⟩
          · exact (lt_irrefl (1 : Fin 2)) ((if_neg hi).symm.trans_lt h.2)
          · exact (if_pos hi).trans_lt Fin.zero_lt_one
        refine Fin.ext ?_
        show (Fin.ofNat ((x.2.unop 0).len + 1)
          (Finset.univ.filter fun i ↦ hd.toOrderHom i < (1 : Fin 2)).card).val = _
        rw [hc, Fin.card_Iic]
        simp [Nat.mod_eq_of_lt]
      have hl : label φ = p.2.succ := rfl
      refine (cellMap_fst_eq_succ φ (hg.symm ▸ Fin.succ_ne_zero _)
        (hl.symm ▸ Fin.succ_ne_zero _)).trans ?_
      simp only [hg, hl, Fin.pred_succ, Prod.mk.eta, p]
      exact (congrArg Fin.succ (Equiv.apply_symm_apply _ _)).trans (Fin.succ_pred _ h0)
  · have hφ₁ : ¬(gap φ = 0 ∨ label φ = 0) := fun h ↦ hφ ⟨⟨φ, h⟩, rfl⟩
    have hφ₂ : ¬(gap φ' = 0 ∨ label φ' = 0) := fun h ↦ hφ' ⟨⟨φ', h⟩, rfl⟩
    rw [not_or] at hφ₁ hφ₂
    have e₁ := ((cellMap_fst_eq_succ φ hφ₁.1 hφ₁.2).symm.trans
      (congrArg (fun t : Local.Index.mk 1 K ⟶ (deloopIndex d).obj x ↦
        t.1.hom.toFun (1 : Fin 2)) e)).trans (cellMap_fst_eq_succ φ' hφ₂.1 hφ₂.2)
    obtain ⟨ea, eb⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.succ_injective _ e₁))
    refine Prod.ext (hom_one_ext
      ((Fin.succ_pred _ hφ₁.2).symm.trans ((congrArg Fin.succ eb).trans (Fin.succ_pred _ hφ₂.2))))
        ?_
    refine Quiver.Hom.unop_inj (funext fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j)
    · exact toOrderHom_eq_of_gap ((Fin.succ_pred _ hφ₁.1).symm.trans
        ((congrArg Fin.succ ea).trans (Fin.succ_pred _ hφ₂.1))) hφ₁.1
    · exact (Category.comp_id (φ.2.unop j.succ)).symm.trans ((congrArg (fun t : Local.Index.mk 1 K ⟶
        (deloopIndex d).obj x ↦ t.2.unop j) e).trans (Category.comp_id (φ'.2.unop j.succ)))

end CobordismSingularities.Looping
