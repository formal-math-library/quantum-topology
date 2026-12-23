import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.HigherCategory.SegalSpace.Stabilisation
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.OuterDiagram

/-!
# The grids of joined multi-simplices

The tuples of edges of a multi-simplex in `k + l` directions are the pairs of tuples of its first
`k` and its last `l` directions, compatibly with all maps; so the smash product with its set of
tuples is a double one, in either order of the two blocks.

## Main definitions

* `Canon.SegalGamma.gridSplitIso`, `Canon.SegalGamma.gridSplitSwapIso`
-/

open CategoryTheory Opposite Simplicial

namespace Canon.SegalGamma

open MultiSimplex

variable {k l : ℕ}

/-- The pairs of tuples of edges of two blocks of directions are those of the joined one. -/
def joinTupleEquiv (a : MultiSimplex k) (b : MultiSimplex l) :
    Fin (∏ i, (a i).len) × Fin (∏ i, (b i).len) ≃
      Fin (∏ i, ((joinIndex k l).obj (a, b) i).len) :=
  ((Equiv.prodCongr finPiFinEquiv.symm finPiFinEquiv.symm).trans (cellEquiv a b)).trans
    finPiFinEquiv

theorem val_joinTupleEquiv_left (a : MultiSimplex k) (b : MultiSimplex l)
    (c : Fin (∏ i, (a i).len) × Fin (∏ i, (b i).len)) (i : Fin k) :
    (finPiFinEquiv.symm (joinTupleEquiv a b c) (Fin.castAdd l i) : ℕ) =
      (finPiFinEquiv.symm c.1 i : ℕ) := by
  simp [joinTupleEquiv, cellEquiv_left]

theorem val_joinTupleEquiv_right (a : MultiSimplex k) (b : MultiSimplex l)
    (c : Fin (∏ i, (a i).len) × Fin (∏ i, (b i).len)) (i : Fin l) :
    (finPiFinEquiv.symm (joinTupleEquiv a b c) (Fin.natAdd k i) : ℕ) =
      (finPiFinEquiv.symm c.2 i : ℕ) := by
  simp [joinTupleEquiv, cellEquiv_right]

/-- A map of joined multi-simplices sends a pair of tuples to a pair exactly when both maps send
the entries to each other. -/
theorem ofSimplicesHom_join_eq_some_iff {a a' : MultiSimplex k} {b b' : MultiSimplex l}
    (θ : a' ⟶ a) (ψ : b' ⟶ b) (c : Fin (∏ i, (a i).len) × Fin (∏ i, (b i).len))
    (d : Fin (∏ i, (a' i).len) × Fin (∏ i, (b' i).len)) :
    (ofSimplicesHom ((joinIndex k l).map
      (CategoryTheory.Prod.mkHom θ ψ : (a', b') ⟶ (a, b)))).toFun (joinTupleEquiv a b c) =
        some (joinTupleEquiv a' b' d) ↔
      (ofSimplicesHom θ).toFun c.1 = some d.1 ∧ (ofSimplicesHom ψ).toFun c.2 = some d.2 := by
  rw [ofSimplicesHom_eq_some_iff, ofSimplicesHom_eq_some_iff, ofSimplicesHom_eq_some_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun h i ↦ ?_⟩
  · exact (covers_map_congr (joinIndex_eval_castAdd i)
      (CategoryTheory.Prod.mkHom θ ψ : (a', b') ⟶ (a, b)) (val_joinTupleEquiv_left a' b' d i)
      (val_joinTupleEquiv_left a b c i)).1 (h (Fin.castAdd l i))
  · exact (covers_map_congr (joinIndex_eval_natAdd i)
      (CategoryTheory.Prod.mkHom θ ψ : (a', b') ⟶ (a, b)) (val_joinTupleEquiv_right a' b' d i)
      (val_joinTupleEquiv_right a b c i)).1 (h (Fin.natAdd k i))
  · induction i using Fin.addCases with
    | left i =>
      exact (covers_map_congr (joinIndex_eval_castAdd i)
        (CategoryTheory.Prod.mkHom θ ψ : (a', b') ⟶ (a, b)) (val_joinTupleEquiv_left a' b' d i)
        (val_joinTupleEquiv_left a b c i)).2 (h.1 i)
    | right i =>
      exact (covers_map_congr (joinIndex_eval_natAdd i)
        (CategoryTheory.Prod.mkHom θ ψ : (a', b') ⟶ (a, b)) (val_joinTupleEquiv_right a' b' d i)
        (val_joinTupleEquiv_right a b c i)).2 (h.2 i)

variable (k l)

/-- The smash product with the tuples of edges of a joined multi-simplex. -/
noncomputable abbrev joinedGrids :
    SegalGamma × ((MultiSimplex k)ᵒᵖ × (MultiSimplex l)ᵒᵖ) ⥤ SegalGamma :=
  (𝟭 SegalGamma).prod ((prodOpEquiv (MultiSimplex k)).inverse ⋙ (joinIndex k l).op ⋙
    ofSimplices (k + l)) ⋙ smash

/-- The double smash product, the first block first. -/
noncomputable abbrev doubleGrids :
    SegalGamma × ((MultiSimplex k)ᵒᵖ × (MultiSimplex l)ᵒᵖ) ⥤ SegalGamma :=
  prod.inverseAssociator _ _ _ ⋙
    (((𝟭 SegalGamma).prod (ofSimplices k) ⋙ smash).prod (ofSimplices l)) ⋙ smash

/-- The double smash product, the last block first. -/
noncomputable abbrev doubleGridsSwap :
    SegalGamma × ((MultiSimplex k)ᵒᵖ × (MultiSimplex l)ᵒᵖ) ⥤ SegalGamma :=
  (𝟭 SegalGamma).prod (CategoryTheory.Prod.swap (MultiSimplex k)ᵒᵖ (MultiSimplex l)ᵒᵖ) ⋙ doubleGrids l k

/-- The tuples of a joined multi-simplex with a further point, as nested pairs. -/
def gridSplitEquiv (j : ℕ) (a : MultiSimplex k) (b : MultiSimplex l) :
    Fin (j * ∏ i, ((joinIndex k l).obj (a, b) i).len) ≃
      Fin ((j * ∏ i, (a i).len) * ∏ i, (b i).len) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) (joinTupleEquiv a b).symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)))

/-- The tuples of a joined multi-simplex with a further point, as nested pairs with the last
block inside. -/
def gridSplitSwapEquiv (j : ℕ) (a : MultiSimplex k) (b : MultiSimplex l) :
    Fin (j * ∏ i, ((joinIndex k l).obj (a, b) i).len) ≃
      Fin ((j * ∏ i, (b i).len) * ∏ i, (a i).len) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _)
    ((joinTupleEquiv a b).symm.trans (Equiv.prodComm _ _))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)))

/-- Maps of pointed sets agreeing through bijections form a commutative square. -/
theorem comp_isoOfEquiv {x y x' y' : ℕ} (e : Fin x ≃ Fin x') (e' : Fin y ≃ Fin y')
    (f : mk x ⟶ mk y) (g : mk x' ⟶ mk y')
    (h : ∀ i j, f.toFun i = some j ↔ g.toFun (e i) = some (e' j)) :
    f ≫ (isoOfEquiv e').hom = (isoOfEquiv e).hom ≫ g := by
  refine Hom.ext (funext fun i ↦ Option.ext fun j ↦ ?_)
  obtain ⟨j, rfl⟩ := e'.surjective j
  refine Iff.trans ?_ (h i j)
  show (f.toFun i).bind (fun k ↦ some (e' k)) = some (e' j) ↔ _
  cases f.toFun i <;> simp

theorem gridSplitEquiv_apply (j : ℕ) (a : MultiSimplex k) (b : MultiSimplex l) (i : Fin j)
    (c : Fin (∏ i, (a i).len) × Fin (∏ i, (b i).len)) :
    gridSplitEquiv k l j a b (finProdFinEquiv (i, joinTupleEquiv a b c)) =
      finProdFinEquiv (finProdFinEquiv (i, c.1), c.2) := by
  simp [gridSplitEquiv]

theorem gridSplitSwapEquiv_apply (j : ℕ) (a : MultiSimplex k) (b : MultiSimplex l) (i : Fin j)
    (c : Fin (∏ i, (a i).len) × Fin (∏ i, (b i).len)) :
    gridSplitSwapEquiv k l j a b (finProdFinEquiv (i, joinTupleEquiv a b c)) =
      finProdFinEquiv (finProdFinEquiv (i, c.2), c.1) := by
  simp [gridSplitSwapEquiv]

variable {k l}

/-- A smash product of maps sends a pair to a pair exactly when both maps send the entries to each
other. -/
theorem smashMap_pair_iff {p q : SegalGamma × SegalGamma} (f : p ⟶ q) (i : Fin p.1.card)
    (j : Fin p.2.card) (i' : Fin q.1.card) (j' : Fin q.2.card) :
    (smash.map f).toFun (finProdFinEquiv (i, j)) = some (finProdFinEquiv (i', j')) ↔
      f.1.toFun i = some i' ∧ f.2.toFun j = some j' := by
  refine (smashMap_eq_some_iff f _ _).trans ?_
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable {X Y : SegalGamma} {a a' : MultiSimplex k} {b b' : MultiSimplex l}
  (f : X ⟶ Y) (θ : a' ⟶ a) (ψ : b' ⟶ b) (i : Fin X.card) (i' : Fin Y.card)
  (c : Fin (∏ i, (a i).len) × Fin (∏ i, (b i).len))
  (d : Fin (∏ i, (a' i).len) × Fin (∏ i, (b' i).len))

theorem joinedGrids_map_iff :
    (smash.map (CategoryTheory.Prod.mkHom f (ofSimplicesHom ((joinIndex k l).map
      (CategoryTheory.Prod.mkHom θ ψ : (a', b') ⟶ (a, b)))) :
      (X, mk _) ⟶ (Y, mk _))).toFun (finProdFinEquiv (i, joinTupleEquiv a b c)) =
        some (finProdFinEquiv (i', joinTupleEquiv a' b' d)) ↔
      f.toFun i = some i' ∧ (ofSimplicesHom θ).toFun c.1 = some d.1 ∧
        (ofSimplicesHom ψ).toFun c.2 = some d.2 :=
  (smashMap_pair_iff (p := (X, mk _)) (q := (Y, mk _)) _ _ _ _ _).trans
    (and_congr Iff.rfl (ofSimplicesHom_join_eq_some_iff θ ψ c d))

theorem doubleGrids_map_iff :
    (smash.map (CategoryTheory.Prod.mkHom (smash.map (CategoryTheory.Prod.mkHom f
      (ofSimplicesHom θ) : (X, mk _) ⟶ (Y, mk _))) (ofSimplicesHom ψ) :
      (smash.obj (X, mk _), mk _) ⟶ (smash.obj (Y, mk _), mk _))).toFun
        (finProdFinEquiv (finProdFinEquiv (i, c.1), c.2)) =
          some (finProdFinEquiv (finProdFinEquiv (i', d.1), d.2)) ↔
      (f.toFun i = some i' ∧ (ofSimplicesHom θ).toFun c.1 = some d.1) ∧
        (ofSimplicesHom ψ).toFun c.2 = some d.2 :=
  (smashMap_pair_iff (p := (smash.obj (X, mk _), mk _)) (q := (smash.obj (Y, mk _), mk _))
    _ _ _ _ _).trans
    (and_congr (smashMap_pair_iff (p := (X, mk _)) (q := (Y, mk _)) _ _ _ _ _) Iff.rfl)

theorem doubleGridsSwap_map_iff :
    (smash.map (CategoryTheory.Prod.mkHom (smash.map (CategoryTheory.Prod.mkHom f
      (ofSimplicesHom ψ) : (X, mk _) ⟶ (Y, mk _))) (ofSimplicesHom θ) :
      (smash.obj (X, mk _), mk _) ⟶ (smash.obj (Y, mk _), mk _))).toFun
        (finProdFinEquiv (finProdFinEquiv (i, c.2), c.1)) =
          some (finProdFinEquiv (finProdFinEquiv (i', d.2), d.1)) ↔
      (f.toFun i = some i' ∧ (ofSimplicesHom ψ).toFun c.2 = some d.2) ∧
        (ofSimplicesHom θ).toFun c.1 = some d.1 :=
  (smashMap_pair_iff (p := (smash.obj (X, mk _), mk _)) (q := (smash.obj (Y, mk _), mk _))
    _ _ _ _ _).trans
    (and_congr (smashMap_pair_iff (p := (X, mk _)) (q := (Y, mk _)) _ _ _ _ _) Iff.rfl)

/-- The bijection of nested pairs commutes with the maps of smash products. -/
theorem gridSplit_square {x y : ℕ} (f : mk x ⟶ mk y) :
    smash.map (CategoryTheory.Prod.mkHom f (ofSimplicesHom ((joinIndex k l).map
        (CategoryTheory.Prod.mkHom θ ψ : (a', b') ⟶ (a, b)))) : (mk x, mk _) ⟶ (mk y, mk _)) ≫
        (isoOfEquiv (gridSplitEquiv k l y a' b')).hom =
      (isoOfEquiv (gridSplitEquiv k l x a b)).hom ≫
        smash.map (CategoryTheory.Prod.mkHom (smash.map (CategoryTheory.Prod.mkHom f
          (ofSimplicesHom θ) : (mk x, mk _) ⟶ (mk y, mk _))) (ofSimplicesHom ψ) :
          (smash.obj (mk x, mk _), mk _) ⟶ (smash.obj (mk y, mk _), mk _)) :=
  comp_isoOfEquiv (x := x * ∏ i, ((joinIndex k l).obj (a, b) i).len)
    (y := y * ∏ i, ((joinIndex k l).obj (a', b') i).len) _ _ _ _ fun i j ↦ by
      obtain ⟨⟨i₀, i₁⟩, rfl⟩ := (finProdFinEquiv (m := x)).surjective i
      obtain ⟨⟨j₀, j₁⟩, rfl⟩ := (finProdFinEquiv (m := y)).surjective j
      obtain ⟨c, rfl⟩ := (joinTupleEquiv a b).surjective i₁
      obtain ⟨d, rfl⟩ := (joinTupleEquiv a' b').surjective j₁
      rw [gridSplitEquiv_apply, gridSplitEquiv_apply]
      exact (joinedGrids_map_iff f θ ψ i₀ j₀ c d).trans
        (and_assoc.symm.trans (doubleGrids_map_iff f θ ψ i₀ j₀ c d).symm)

/-- The bijection of swapped nested pairs commutes with the maps of smash products. -/
theorem gridSplitSwap_square {x y : ℕ} (f : mk x ⟶ mk y) :
    smash.map (CategoryTheory.Prod.mkHom f (ofSimplicesHom ((joinIndex k l).map
        (CategoryTheory.Prod.mkHom θ ψ : (a', b') ⟶ (a, b)))) : (mk x, mk _) ⟶ (mk y, mk _)) ≫
        (isoOfEquiv (gridSplitSwapEquiv k l y a' b')).hom =
      (isoOfEquiv (gridSplitSwapEquiv k l x a b)).hom ≫
        smash.map (CategoryTheory.Prod.mkHom (smash.map (CategoryTheory.Prod.mkHom f
          (ofSimplicesHom ψ) : (mk x, mk _) ⟶ (mk y, mk _))) (ofSimplicesHom θ) :
          (smash.obj (mk x, mk _), mk _) ⟶ (smash.obj (mk y, mk _), mk _)) :=
  comp_isoOfEquiv (x := x * ∏ i, ((joinIndex k l).obj (a, b) i).len)
    (y := y * ∏ i, ((joinIndex k l).obj (a', b') i).len) _ _ _ _ fun i j ↦ by
      obtain ⟨⟨i₀, i₁⟩, rfl⟩ := (finProdFinEquiv (m := x)).surjective i
      obtain ⟨⟨j₀, j₁⟩, rfl⟩ := (finProdFinEquiv (m := y)).surjective j
      obtain ⟨c, rfl⟩ := (joinTupleEquiv a b).surjective i₁
      obtain ⟨d, rfl⟩ := (joinTupleEquiv a' b').surjective j₁
      rw [gridSplitSwapEquiv_apply, gridSplitSwapEquiv_apply]
      exact (joinedGrids_map_iff f θ ψ i₀ j₀ c d).trans
        ((and_congr Iff.rfl and_comm).trans (and_assoc.symm.trans
          (doubleGridsSwap_map_iff f θ ψ i₀ j₀ c d).symm))

variable (k l)

/-- **Grids of joined multi-simplices are double smash products**, the first block first. -/
noncomputable def gridSplitIso : joinedGrids k l ≅ doubleGrids k l :=
  NatIso.ofComponents
    (fun x ↦ isoOfEquiv (gridSplitEquiv k l x.1.card x.2.1.unop x.2.2.unop))
    fun f ↦ gridSplit_square f.2.1.unop f.2.2.unop f.1

/-- **Grids of joined multi-simplices are double smash products**, the last block first. -/
noncomputable def gridSplitSwapIso : joinedGrids k l ≅ doubleGridsSwap k l :=
  NatIso.ofComponents
    (fun x ↦ isoOfEquiv (gridSplitSwapEquiv k l x.1.card x.2.1.unop x.2.2.unop))
    fun f ↦ gridSplitSwap_square f.2.1.unop f.2.2.unop f.1

end Canon.SegalGamma
