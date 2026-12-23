import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Interval
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ThinRow
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldReverse
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CellTuples

/-!
# Composite algebras with some directions reversed

Reversing the vertices in a set of directions is an involution of multi-simplices which fixes
every object; it renumbers the cells and carries the bar index of a map to that of the reversed
map. So reading a section over the maps into `k` at the reversed maps, with the cells renumbered,
preserves algebras and composite algebras.

## Main definitions and results

* `Canon.MultiSimplex.reverse`
* `Canon.SymmetricMonoidalQuasicategory.revSection`
* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_revSection`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ}

variable (σ : Fin n → Bool) {k l : MultiSimplex n}

/-- A map with the vertices of the chosen directions reversed. -/
def revHom (g : k ⟶ l) : k ⟶ l :=
  fun i ↦ if σ i then SimplexCategory.rev.map (g i) else g i

theorem revHom_id (k : MultiSimplex n) : revHom σ (𝟙 k) = 𝟙 k := funext fun i ↦ by
  show (if σ i then SimplexCategory.rev.map (𝟙 (k i)) else 𝟙 (k i)) = 𝟙 (k i)
  split_ifs
  · exact SimplexCategory.rev.map_id (k i)
  · rfl

theorem revHom_comp {j : MultiSimplex n} (g : k ⟶ l) (h : l ⟶ j) :
    revHom σ (g ≫ h) = revHom σ g ≫ revHom σ h := funext fun i ↦ by
  show (if σ i then SimplexCategory.rev.map (g i ≫ h i) else g i ≫ h i) =
    (if σ i then SimplexCategory.rev.map (g i) else g i) ≫
      if σ i then SimplexCategory.rev.map (h i) else h i
  split_ifs
  · exact SimplexCategory.rev.map_comp _ _
  · rfl

/-- Multi-simplices with the vertices of the chosen directions reversed. -/
def reverse : MultiSimplex n ⥤ MultiSimplex n where
  obj k := k
  map g := revHom σ g
  map_id := revHom_id σ
  map_comp := revHom_comp σ

theorem revHom_pos (g : k ⟶ l) {i : Fin n} (h : σ i = true) :
    revHom σ g i = SimplexCategory.rev.map (g i) :=
  if_pos h

theorem revHom_neg (g : k ⟶ l) {i : Fin n} (h : ¬σ i = true) :
    revHom σ g i = g i :=
  if_neg h

theorem revHom_revHom (g : k ⟶ l) : revHom σ (revHom σ g) = g :=
  funext fun i ↦ by
    by_cases h : σ i = true
    · rw [revHom_pos σ _ h, revHom_pos σ _ h]
      exact SimplexCategory.rev_map_rev_map (g i)
    · rw [revHom_neg σ _ h, revHom_neg σ _ h]

theorem revHom_endsMap (k : MultiSimplex n) :
    revHom σ (endsMap k) = endsMap k :=
  hom_ext_values fun i x ↦ by
    by_cases h : σ i = true
    · rw [revHom_pos σ _ h]
      refine (rev_map_val (endsMap k i) x).trans ?_
      match x with
      | 0 =>
        show (k i).len - (Fin.last (k i).len : ℕ) = 0
        simp
      | 1 =>
        show (k i).len - ((0 : Fin ((k i).len + 1)) : ℕ) = (Fin.last (k i).len : ℕ)
        simp
    · rw [revHom_neg σ _ h]

theorem isInert_revHom {g : k ⟶ l} (hg : IsInert g) : IsInert (revHom σ g) :=
  fun i ↦ by
  by_cases h : σ i = true
  · rw [revHom_pos σ _ h]
    exact isInert_revAll_map hg i
  · rw [revHom_neg σ _ h]
    exact hg i

theorem isActive_revHom {g : k ⟶ l} (hg : IsActive g) : IsActive (revHom σ g) :=
  fun i ↦ by
  by_cases h : σ i = true
  · rw [revHom_pos σ _ h]
    constructor <;> apply Fin.ext <;> refine (rev_map_val (g i) _).trans ?_
    · show (l i).len - ((g i).toOrderHom (0 : Fin ((k i).len + 1)).rev : ℕ) = 0
      rw [Fin.rev_zero, (hg i).2, Fin.val_last, Nat.sub_self]
    · show (l i).len - ((g i).toOrderHom (Fin.last (k i).len).rev : ℕ) = (Fin.last (l i).len : ℕ)
      rw [Fin.rev_last, (hg i).1, Fin.val_last]
      rfl
  · rw [revHom_neg σ _ h]
    exact hg i

theorem isCellular_revHom {g : k ⟶ l} (hg : IsCellular g) :
    IsCellular (revHom σ g) := fun i j ↦ by
  by_cases h : σ i = true
  · rw [revHom_pos σ _ h]
    have h₀ := hg i j.rev
    have h₁ := ((g i).toOrderHom j.rev.succ).isLt
    refine (rev_map_val (g i) _).trans_le ?_
    refine le_trans ?_ (Nat.add_le_add_right (rev_map_val (g i) _).ge 1)
    rw [Fin.rev_succ, Fin.rev_castSucc]
    omega
  · rw [revHom_neg σ _ h]
    exact hg i j

/-- The maps into `k`, with the chosen directions reversed. -/
def revOver (k : MultiSimplex n) : Over k ⥤ Over k :=
  Over.post (X := k) (reverse σ)

theorem overHom_heq {X X' Y Y' : Over k} {f : X ⟶ Y} {f' : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
    (h : f.left ≍ f'.left) : f ≍ f' := by
  subst hX hY
  exact heq_of_eq (Over.OverMorphism.ext (eq_of_heq h))

theorem map_comp_revOver {k' : MultiSimplex n} (g : k' ⟶ k) :
    Over.map g ⋙ revOver σ k = revOver σ k' ⋙ Over.map (revHom σ g) :=
  CategoryTheory.Functor.hext (fun x ↦ congrArg Over.mk (revHom_comp σ x.hom g))
    fun x y _ ↦ overHom_heq (congrArg Over.mk (revHom_comp σ x.hom g))
      (congrArg Over.mk (revHom_comp σ y.hom g)) HEq.rfl

theorem revOver_comp_revOver (k : MultiSimplex n) : revOver σ k ⋙ revOver σ k = 𝟭 (Over k) :=
  CategoryTheory.Functor.hext (fun x ↦ congrArg Over.mk (revHom_revHom σ x.hom))
    fun x y f ↦ overHom_heq (congrArg Over.mk (revHom_revHom σ x.hom))
      (congrArg Over.mk (revHom_revHom σ y.hom)) (heq_of_eq (revHom_revHom σ f.left))

/-- The bar index of a map and that of the reversed map correspond. -/
def barReverse (φ : one n ⟶ k) : BarIndex φ ⥤ BarIndex (revHom σ φ) where
  obj ψ := ⟨⟨(revOver σ k).obj ψ.obj.obj⟩, isCellular_revHom σ ψ.property.1, by
    show endsMap ψ.obj.obj.left ≫ revHom σ ψ.obj.obj.hom = _
    exact (congrArg (· ≫ revHom σ ψ.obj.obj.hom) (revHom_endsMap σ _).symm).trans
      ((revHom_comp σ _ _).symm.trans (congrArg (revHom σ) ψ.property.2))⟩
  map f := ObjectProperty.homMk ⟨(revOver σ k).map f.hom.1, isActive_revHom σ f.hom.2⟩
  map_id ψ := InducedCategory.hom_ext (InducedWideCategory.Hom.ext ((revOver σ k).map_id _))
  map_comp f g :=
    InducedCategory.hom_ext (InducedWideCategory.Hom.ext ((revOver σ k).map_comp _ _))

instance (φ : one n ⟶ k) : (barReverse σ φ).IsEquivalence :=
  { faithful := ⟨fun {X Y} f f' h ↦ InducedCategory.hom_ext (InducedWideCategory.Hom.ext
      (Over.OverMorphism.ext ((revHom_revHom σ f.hom.1.left).symm.trans
        ((congrArg (fun a : (barReverse σ φ).obj X ⟶ (barReverse σ φ).obj Y ↦
          revHom σ a.hom.1.left) h).trans (revHom_revHom σ f'.hom.1.left)))))⟩
    full := ⟨fun {X Y} f ↦
      ⟨ObjectProperty.homMk ⟨Over.homMk (revHom σ f.hom.1.left) (by
      have h := congrArg (revHom σ) (Over.w f.hom.1)
      exact ((congrArg (revHom σ f.hom.1.left ≫ ·)
        (revHom_revHom σ Y.obj.obj.hom).symm).trans
        ((revHom_comp σ _ _).symm.trans h)).trans (revHom_revHom σ X.obj.obj.hom)),
        isActive_revHom σ f.hom.2⟩,
      InducedCategory.hom_ext (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
        (revHom_revHom σ f.hom.1.left)))⟩⟩
    essSurj := ⟨fun ψ ↦ by
      refine ⟨⟨⟨Over.mk (revHom σ ψ.obj.obj.hom)⟩,
          isCellular_revHom σ ψ.property.1, ?_⟩,
        ⟨eqToIso (ObjectProperty.FullSubcategory.ext ?_)⟩⟩
      · show endsMap ψ.obj.obj.left ≫ revHom σ ψ.obj.obj.hom = φ
        exact (congrArg (· ≫ revHom σ ψ.obj.obj.hom) (revHom_endsMap σ _).symm).trans
          ((revHom_comp σ _ _).symm.trans
            ((congrArg (revHom σ) ψ.property.2).trans (revHom_revHom σ φ)))
      · exact congrArg (fun f ↦ (⟨Over.mk f⟩ : ActiveOver k)) (revHom_revHom σ _)⟩ }

end MultiSimplex

namespace SegalGamma

variable {n : ℕ} (σ : Fin n → Bool)

/-- The renumbering of the cells of a multi-simplex by reversal. -/
noncomputable def revCell (v : MultiSimplex n) : Fin (∏ i, (v i).len) ≃ Fin (∏ i, (v i).len) :=
  finPiFinEquiv.symm.trans
    ((Equiv.piCongrRight fun i ↦ if σ i then Fin.revPerm else Equiv.refl _).trans finPiFinEquiv)

theorem symm_revCell (v : MultiSimplex n) (β : Fin (∏ i, (v i).len)) (i : Fin n) :
    finPiFinEquiv.symm (revCell σ v β) i =
      if σ i then (finPiFinEquiv.symm β i).rev else finPiFinEquiv.symm β i := by
  simp only [revCell, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.piCongrRight_apply,
    Pi.map_apply]
  split_ifs <;> simp [*]

theorem revCell_revCell (v : MultiSimplex n) (β : Fin (∏ i, (v i).len)) :
    revCell σ v (revCell σ v β) = β := by
  refine finPiFinEquiv.symm.injective (funext fun i ↦ ?_)
  rw [symm_revCell, symm_revCell]
  split_ifs <;> simp

theorem covers_reverse_iff {a b : MultiSimplex n} (θ : a ⟶ b) (β : Fin (∏ i, (b i).len))
    (γ : Fin (∏ i, (a i).len)) (i : Fin n) :
    Covers (MultiSimplex.revHom σ θ i) (finPiFinEquiv.symm γ i)
        (finPiFinEquiv.symm β i) ↔
      Covers (θ i) (finPiFinEquiv.symm (revCell σ a γ) i)
        (finPiFinEquiv.symm (revCell σ b β) i) := by
  rw [symm_revCell, symm_revCell]
  by_cases h : σ i = true
  · rw [MultiSimplex.revHom_pos σ _ h, if_pos h, if_pos h]
    exact covers_rev_iff _ _ _
  · rw [MultiSimplex.revHom_neg σ _ h, if_neg h, if_neg h]

theorem revCell_natural {a b : MultiSimplex n} (θ : a ⟶ b) (β : Fin (∏ i, (b i).len)) :
    ((ofSimplicesHom (MultiSimplex.revHom σ θ)).toFun β).map (revCell σ a) =
      (ofSimplicesHom θ).toFun (revCell σ b β) := by
  refine Option.ext fun γ ↦ ?_
  refine Option.map_eq_some_iff.trans (Iff.trans ?_ (ofSimplicesHom_eq_some_iff _ _ _).symm)
  constructor
  · rintro ⟨γ', h, rfl⟩ i
    exact (covers_reverse_iff σ θ β γ' i).1 ((ofSimplicesHom_eq_some_iff _ _ _).1 h i)
  · intro h
    refine ⟨revCell σ a γ, (ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ ?_,
      revCell_revCell σ a γ⟩
    refine (covers_reverse_iff σ θ β _ i).2 ?_
    rw [revCell_revCell]
    exact h i

/-- Reversal renumbers the cells, naturally. -/
noncomputable def revCells :
    (MultiSimplex.reverse σ).op ⋙ ofSimplices n ⟶ ofSimplices n where
  app v := ⟨fun β ↦ some (revCell σ v.unop β)⟩
  naturality a b f := Hom.ext (funext fun β ↦ by
    show ((ofSimplicesHom (MultiSimplex.revHom σ f.unop)).toFun β).bind
        (fun γ ↦ some (revCell σ b.unop γ)) =
      (some (revCell σ a.unop β)).bind (ofSimplicesHom f.unop).toFun
    refine Eq.trans ?_ (revCell_natural σ f.unop β)
    cases (ofSimplicesHom (MultiSimplex.revHom σ f.unop)).toFun β <;> rfl)

end SegalGamma

namespace SymmetricMonoidalQuasicategory

open MultiSimplex

variable (S : SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (σ : Fin n → Bool) (p : SegalGamma)

/-- The values at reversed multi-simplices, renumbered. -/
noncomputable def revPush :
    (reverse σ).op ⋙ (S.gridDiagram n).obj p ⟶ (S.gridDiagram n).obj p where
  app a := S.diagram.map (SegalGamma.smash.map (X := (p, _)) (Y := (p, _))
    (𝟙 p, (SegalGamma.revCells σ).app a))
  naturality a b f := by
    show S.diagram.map _ ≫ S.diagram.map _ = S.diagram.map _ ≫ S.diagram.map _
    rw [← S.diagram.map_comp, ← S.diagram.map_comp]
    refine congrArg S.diagram.map ?_
    rw [← SegalGamma.smash.map_comp, ← SegalGamma.smash.map_comp]
    refine congrArg SegalGamma.smash.map (Prod.ext ?_ ((SegalGamma.revCells σ).naturality f))
    simp

/-- The renumbering of the unit cell is trivial. -/
theorem revPush_app_one : (S.revPush σ p).app (op (one n)) = 𝟙 _ := by
  have h : (SegalGamma.revCells σ).app (op (one n)) = 𝟙 _ :=
    SegalGamma.Hom.ext (funext fun (β : Fin (∏ i, (one n i).len)) ↦ congrArg some
      (@Subsingleton.elim _ (Fin.subsingleton_iff_le_one.2 ((one_mul _).symm.trans (card_one n)).le)
        (SegalGamma.revCell σ (one n) β) β))
  refine Eq.trans ?_ (S.diagram.map_id _)
  refine congrArg S.diagram.map ?_
  rw [h]
  exact SegalGamma.smash.map_id (p, _)

/-- Renumbering twice is the identity. -/
theorem revPush_revPush (a : (MultiSimplex n)ᵒᵖ) :
    (S.revPush σ p).app ((reverse σ).op.obj a) ≫ (S.revPush σ p).app a = 𝟙 _ := by
  have h : (SegalGamma.revCells σ).app ((reverse σ).op.obj a) ≫ (SegalGamma.revCells σ).app a =
      𝟙 _ :=
    SegalGamma.Hom.ext (funext fun β ↦ congrArg some (SegalGamma.revCell_revCell σ _ β))
  refine (S.diagram.map_comp _ _).symm.trans ?_
  refine Eq.trans (congrArg S.diagram.map ?_) (S.diagram.map_id _)
  refine (SegalGamma.smash.map_comp _ _).symm.trans ?_
  show SegalGamma.smash.map (X := (p, _)) (Y := (p, _))
    (𝟙 p ≫ 𝟙 p, (SegalGamma.revCells σ).app ((reverse σ).op.obj a) ≫
      (SegalGamma.revCells σ).app a) = _
  rw [h, Category.comp_id]
  exact SegalGamma.smash.map_id (p, _)

variable {p} {k k' : MultiSimplex n}

/-- The renumbering commutes with maps of finite pointed sets. -/
theorem map_revPush {p' : SegalGamma} (f : p ⟶ p') (a : (MultiSimplex n)ᵒᵖ) :
    ((S.gridDiagram n).map f).app ((reverse σ).op.obj a) ≫ (S.revPush σ p').app a =
      (S.revPush σ p).app a ≫ ((S.gridDiagram n).map f).app a := by
  refine (S.diagram.map_comp _ _).symm.trans (Eq.trans ?_ (S.diagram.map_comp _ _))
  refine congrArg S.diagram.map ?_
  refine (SegalGamma.smash.map_comp _ _).symm.trans (Eq.trans ?_ (SegalGamma.smash.map_comp _ _))
  refine congrArg SegalGamma.smash.map (Prod.ext ?_ ?_)
  · show f ≫ 𝟙 p' = 𝟙 p ≫ f
    simp
  · show (SegalGamma.ofSimplices n).map (𝟙 ((reverse σ).op.obj a)) ≫
      (SegalGamma.revCells σ).app a =
        (SegalGamma.revCells σ).app a ≫ (SegalGamma.ofSimplices n).map (𝟙 a)
    rw [(SegalGamma.ofSimplices n).map_id, (SegalGamma.ofSimplices n).map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- A section over the maps into `k`, read at the reversed maps. -/
noncomputable def revSection
    (s : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj p)) :
    NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj p) :=
  (NerveSection.toComp (q := nerveMap (Over.forget k).op) (G₀ := (reverse σ).op)
    (s.pullback (nerveMap (revOver σ k).op))).push (S.revPush σ p)

/-- Reversal preserves algebras. -/
theorem preservesCocartesian_revSection
    {s : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj p)}
    (hs : s.PreservesCocartesian (inert n)) :
    (S.revSection σ s).PreservesCocartesian (inert n) := fun e _ he ↦
  SSet.isEquivalenceEdge_mk'_app
    (hs (e ⋙ (revOver σ k).op) (isStronglyCocartesian_forget_op _ _)
      (isInert_revHom σ he)) _

/-- The bar construction of a reversed section is the reversed bar construction. -/
theorem barMap_revSection
    (s : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj p)) (φ : one n ⟶ k) :
    barMap (S.revSection σ s) φ =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (barReverse σ φ).op) ▷ Δ[1] ≫
        barMap s (revHom σ φ) := by
  have hcyl : barCylinder φ ⋙ (wideSubcategoryInclusion (activeOver k)).op ⋙ (revOver σ k).op =
      (𝟭 (Fin 2)).prod (barReverse σ φ).op ⋙ barCylinder (revHom σ φ) ⋙
        (wideSubcategoryInclusion (activeOver k)).op := by
    refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
    · obtain ⟨i, x⟩ := x
      match i with
      | 0 => rfl
      | 1 => rfl
    · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
      match i, j with
      | 0, 0 => exact heq_of_eq (Quiver.Hom.unop_inj (Over.OverMorphism.ext (by
          show revHom σ (_ ≫ _) = _
          refine (revHom_comp σ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_) <;>
            first | rfl | (exact revHom_endsMap σ _) | (exact revHom_id σ _))))
      | 0, 1 => exact heq_of_eq (Quiver.Hom.unop_inj (Over.OverMorphism.ext (by
          show revHom σ (_ ≫ _) = _
          refine (revHom_comp σ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_) <;>
            first | rfl | (exact revHom_endsMap σ _) | (exact revHom_id σ _))))
      | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
      | 1, 1 => exact heq_of_eq (Quiver.Hom.unop_inj (Over.OverMorphism.ext (by
          show revHom σ (_ ≫ _) = _
          refine (revHom_comp σ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_) <;>
            first | rfl | (exact revHom_endsMap σ _) | (exact revHom_id σ _))))
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let z : (nerve (Fin 2 × (BarIndex φ)ᵒᵖ)).obj m := Functor.prod'
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor x.1.down
  let w : ComposableArrows (Over k)ᵒᵖ m.unop.len :=
    z ⋙ barCylinder φ ⋙ (wideSubcategoryInclusion (activeOver k)).op
  let G := (S.gridDiagram n).obj p
  have hnat := (S.revPush σ p).naturality ((endsMap (w.right).unop.left).op)
  rw [S.revPush_app_one] at hnat
  replace hnat := (Category.comp_id _).symm.trans hnat
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hnat m) _).symm.trans ?_
  refine (congrArg (fun e ↦ (G.map (Quiver.Hom.op e)).app m
    (s.app (m := m) (w ⋙ (revOver σ k).op)))
      (revHom_endsMap σ (w.right).unop.left)).trans ?_
  have key : ∀ (c c' : ComposableArrows (Over k)ᵒᵖ m.unop.len) (_ : c = c'),
      (G.map (endsMap c.right.unop.left).op).app m (s.app c) =
        (G.map (endsMap c'.right.unop.left).op).app m (s.app c') := by
    rintro c _ rfl
    rfl
  exact key _ _ (congrArg (z ⋙ ·) hcyl)

/-- **Reversal preserves composite algebras.** -/
theorem isCompositeAlgebra_revSection
    {s : NerveSection (nerveMap (Over.forget k).op) ((S.gridDiagram n).obj p)}
    (hs : IsCompositeAlgebra s) : IsCompositeAlgebra (S.revSection σ s) := fun φ ↦ by
  have : SSet.Quasicategory (((S.gridDiagram n).obj p).obj (op (one n))) := S.isQuasicategory _
  obtain ⟨x, H, hH, hx⟩ := hs (revHom σ φ)
  have h := (show SSet.IsColimitCylinder (barMap s (revHom σ φ)) x from
    ⟨_, H, hH, hx⟩).precomp
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (barReverse σ φ).op))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _) H H'
  rw [← barMap_revSection] at h
  exact ⟨x, h.exists_homotopy⟩

end SymmetricMonoidalQuasicategory

end Canon
