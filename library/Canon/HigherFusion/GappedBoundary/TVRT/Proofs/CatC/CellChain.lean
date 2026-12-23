/-
Simplices of a 1-uple simplicial space as chains in its homotopy category.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveHoCat
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.PathArrows
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringCats

/-!
# Simplices as chains in the homotopy category

A simplex of a 1-uple simplicial space is a grid of edges and paths of objects. In the homotopy
category it is a chain of isomorphisms of chains, and this is natural.

## Main definitions

* `FurtherProofs.CatC.cellChain`: the chain of a simplex.

## Main results

* `FurtherProofs.CatC.cellChain_cell`: the chains of the cells of a simplex.
* `FurtherProofs.CatC.cellChain_levelsMap`: the chain of the image of a simplex.
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
  FusionFieldTheory.RotationSphere BraidedDualizability.BrTensModel.Universe

universe u

noncomputable section

namespace FurtherProofs.CatC

section Chains

variable {C : Type u} [Category.{u} C] {a b : ℕ}

/-- Isomorphisms of chains agree when their components do. -/
private theorem core_hom_heq {x y x' y' : Core (ComposableArrows C a)} (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (h : ∀ i : Fin (a + 1), f.iso.hom.app i ≍ g.iso.hom.app i) :
    f ≍ g := by
  subst hx hy
  exact heq_of_eq (Core.hom_ext (NatTrans.ext (funext fun i => eq_of_heq (h i))))

/-- Chains of isomorphisms of chains agree when their objects and morphisms do. -/
theorem chain_ext {F G : ComposableArrows (Core (ComposableArrows C a)) b}
    (ho : ∀ (j : Fin (b + 1)) (i : Fin (a + 1)), (F.obj j).of.obj i = (G.obj j).of.obj i)
    (hh : ∀ (j : Fin (b + 1)) {i i' : Fin (a + 1)} (p : i ≤ i'),
      (F.obj j).of.map (homOfLE p) ≍ (G.obj j).of.map (homOfLE p))
    (hv : ∀ {j j' : Fin (b + 1)} (p : j ≤ j') (i : Fin (a + 1)),
      (F.map (homOfLE p)).iso.hom.app i ≍ (G.map (homOfLE p)).iso.hom.app i) : F = G := by
  have h (j : Fin (b + 1)) : F.obj j = G.obj j :=
    congrArg Core.mk (Functor.hext (ho j) fun _ _ f => hh j (leOfHom f))
  exact Functor.hext h fun j j' f => core_hom_heq (h j) (h j') (hv (leOfHom f))

/-- Isomorphisms of objects agree, as chains of length one, when their ends and morphisms do. -/
theorem path_ext {F G : ComposableArrows (Core (ComposableArrows C 0)) 1}
    (h₀ : (F.obj (0 : Fin 2)).of.obj (0 : Fin 1) = (G.obj (0 : Fin 2)).of.obj (0 : Fin 1))
    (h₁ : (F.obj (1 : Fin 2)).of.obj (0 : Fin 1) = (G.obj (1 : Fin 2)).of.obj (0 : Fin 1))
    (h : F.hom.iso.hom.app (0 : Fin 1) ≍ G.hom.iso.hom.app (0 : Fin 1)) : F = G := by
  have e₀ : F.obj (0 : Fin 2) = G.obj (0 : Fin 2) := congrArg Core.mk (ComposableArrows.ext₀ h₀)
  have e₁ : F.obj (1 : Fin 2) = G.obj (1 : Fin 2) := congrArg Core.mk (ComposableArrows.ext₀ h₁)
  refine ComposableArrows.ext₁ e₀ e₁ ((conj_eqToHom_iff_heq _ _ e₀ e₁).2
    (core_hom_heq e₀ e₁ fun i => ?_))
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact h

end Chains

section Cell

variable (Z : SimplicialObject SSet.{u}) {a b p q r s : SimplexCategory}

/-- A cell of a simplex of a simplicial space. -/
def cell (σ : (Z.obj (op a)).obj (op b)) (f : p ⟶ a) (g : q ⟶ b) : (Z.obj (op p)).obj (op q) :=
  (Z.map f.op).app (op q) ((Z.obj (op a)).map g.op σ)

theorem map_cell (σ : (Z.obj (op a)).obj (op b)) (f : p ⟶ a) (g : q ⟶ b) (f' : r ⟶ p) :
    (Z.map f'.op).app (op q) (cell Z σ f g) = cell Z σ (f' ≫ f) g := by
  rw [cell, cell, op_comp, Z.map_comp]
  rfl

theorem cell_map (σ : (Z.obj (op a)).obj (op b)) (f : p ⟶ a) (g : q ⟶ b) (g' : s ⟶ q) :
    (Z.obj (op p)).map g'.op (cell Z σ f g) = cell Z σ f (g' ≫ g) := by
  refine (ConcreteCategory.congr_hom ((Z.map f.op).naturality g'.op) _).symm.trans ?_
  rw [cell, op_comp, Functor.map_comp]
  rfl

theorem cell_cell (σ : (Z.obj (op a)).obj (op b)) (f : p ⟶ a) (g : q ⟶ b) (f' : r ⟶ p)
    (g' : s ⟶ q) : cell Z (cell Z σ f g) f' g' = cell Z σ (f' ≫ f) (g' ≫ g) :=
  (congrArg _ (cell_map Z σ f g g')).trans (map_cell Z σ f _ f')

end Cell

/-- The ends of the path of an edge. -/
theorem intervalVertex_comp_symm {S : SSet.{u}} (g : S _⦋1⦌) (k : Fin 2) {w : S _⦋0⦌}
    (h : S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op g = w) :
    intervalVertex k ≫ SSet.yonedaEquiv.symm g = SSet.const w := by
  subst h
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  fin_cases k <;> rfl

variable (X : NUpleSimplicialSpace.{u} 1)

private theorem map_map_of_comp {K K' : (Fin 1 → SimplexCategory)ᵒᵖ} {f : K ⟶ K'} {g : K' ⟶ K}
    (h : f ≫ g = 𝟙 K) {l : SimplexCategoryᵒᵖ} (z : (X.obj K).obj l) :
    (X.map g).app l ((X.map f).app l z) = z :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp f g) l) z).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg X.map h).trans (X.map_id K)) l) z)

/-- The object of a vertex. -/
def objOf (z : (X.zeroSlice _⦋0⦌) _⦋0⦌) : X.Obj :=
  (X.map (Quiver.Hom.op fun j => Fin.cases (motive := fun j =>
    zeroIndex 1 j ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) j) (𝟙 ⦋0⦌) (fun j => j.elim0) j)).app
      (op ⦋0⦌) z

theorem objZero_objOf (z : (X.zeroSlice _⦋0⦌) _⦋0⦌) : X.objZero (objOf X z) = z :=
  map_map_of_comp X (Quiver.Hom.unop_inj (funext fun j => Fin.cases (motive := fun j =>
    ∀ f g : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) j ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) j,
      f = g) (fun _ _ => SimplexCategory.isTerminalZero.hom_ext _ _) (fun j => j.elim0) j _ _)) z

theorem objOf_objZero (x : X.Obj) : objOf X (X.objZero x) = x :=
  map_map_of_comp X (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)) x

variable {X} {a b : SimplexCategory} (σ : (X.zeroSlice.obj (op a)).obj (op b))

/-- The object at a vertex of a simplex. -/
def cellObj (j : Fin (b.len + 1)) (i : Fin (a.len + 1)) : X.Obj :=
  objOf X (cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a i) (SimplexCategory.const ⦋0⦌ b j))

/-- The ends of an edge of a simplex. -/
theorem cellEdge_ends (j : Fin (b.len + 1)) {i i' : Fin (a.len + 1)} (p : i ≤ i') :
    edgeSource X.zeroSlice (cell X.zeroSlice σ (SimplexCategory.mkOfLe i i' p)
        (SimplexCategory.const ⦋0⦌ b j)) = X.objZero (cellObj σ j i) ∧
      edgeTarget X.zeroSlice (cell X.zeroSlice σ (SimplexCategory.mkOfLe i i' p)
        (SimplexCategory.const ⦋0⦌ b j)) = X.objZero (cellObj σ j i') :=
  ⟨(map_cell _ _ _ _ _).trans (objZero_objOf X _).symm,
    (map_cell _ _ _ _ _).trans (objZero_objOf X _).symm⟩

/-- The class of an edge of a simplex. -/
def cellEdge (j : Fin (b.len + 1)) {i i' : Fin (a.len + 1)} (p : i ≤ i') :
    hoCat.mk (cellObj σ j i) ⟶ hoCat.mk (cellObj σ j i') :=
  hoCat.homOfEdge _ (cellEdge_ends σ j p).1 (cellEdge_ends σ j p).2

theorem cellEdge_refl (j : Fin (b.len + 1)) (i : Fin (a.len + 1)) :
    cellEdge σ j (le_refl i) = 𝟙 _ := by
  refine (hoCat.homOfEdge_congr X (f' := (X.zeroSlice.σ 0).app (op ⦋0⦌) (cell X.zeroSlice σ
    (SimplexCategory.const ⦋0⦌ a i) (SimplexCategory.const ⦋0⦌ b j))) ?_ _ _ ?_ ?_).trans
      (hoCat.homOfEdge_σ X _ _ _ _)
  · refine Eq.trans ?_ (map_cell _ _ _ _ _).symm
    exact congrArg (fun f => cell X.zeroSlice σ f _) (SimplexCategory.mkOfLe_refl i)
  · exact (mapSpace.edgeSource_σ _ _).trans (objZero_objOf X _).symm
  · exact (mapSpace.edgeTarget_σ _ _).trans (objZero_objOf X _).symm

theorem cellEdge_trans (j : Fin (b.len + 1)) {i i' i'' : Fin (a.len + 1)} (p : i ≤ i')
    (q : i' ≤ i'') : cellEdge σ j (p.trans q) = cellEdge σ j p ≫ cellEdge σ j q := by
  have hv (k : Fin 3) := map_cell X.zeroSlice σ (SimplexCategory.mkOfLeComp i i' i'' p q)
    (SimplexCategory.const ⦋0⦌ b j) (SimplexCategory.const ⦋0⦌ ⦋2⦌ k)
  have hf (k : Fin 3) {l l' : Fin (a.len + 1)} (h : l ≤ l')
      (e : SimplexCategory.δ k ≫ SimplexCategory.mkOfLeComp i i' i'' p q =
        SimplexCategory.mkOfLe l l' h) (hs ht hs' ht') :
      hoCat.homOfEdge (X := X) (x := cellObj σ j l) (y := cellObj σ j l')
        ((X.zeroSlice.δ k).app (op ⦋0⦌) (cell X.zeroSlice σ
          (SimplexCategory.mkOfLeComp i i' i'' p q) (SimplexCategory.const ⦋0⦌ b j))) hs ht =
      hoCat.homOfEdge (cell X.zeroSlice σ (SimplexCategory.mkOfLe l l' h)
        (SimplexCategory.const ⦋0⦌ b j)) hs' ht' :=
    hoCat.homOfEdge_congr X ((map_cell _ _ _ _ _).trans
      (congrArg (fun f => cell X.zeroSlice σ f _) e)) _ _ _ _
  have key := hoCat.homOfEdge_comp_of_triangle X (x := cellObj σ j i) (y := cellObj σ j i')
    (z := cellObj σ j i'') (cell X.zeroSlice σ (SimplexCategory.mkOfLeComp i i' i'' p q)
      (SimplexCategory.const ⦋0⦌ b j)) ((hv 0).trans (objZero_objOf X _).symm)
        ((hv 1).trans (objZero_objOf X _).symm) ((hv 2).trans (objZero_objOf X _).symm)
  rw [hf 2 p (SimplexCategory.Hom.ext_one_left _ _), hf 0 q (SimplexCategory.Hom.ext_one_left _ _),
    hf 1 (p.trans q) (SimplexCategory.Hom.ext_one_left _ _)] at key
  exact key.symm

/-- The ends of a path of a simplex. -/
theorem cellPath_ends (i : Fin (a.len + 1)) {j j' : Fin (b.len + 1)} (p : j ≤ j') :
    intervalVertex 0 ≫ SSet.yonedaEquiv.symm (cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a i)
        (SimplexCategory.mkOfLe j j' p)) = SSet.const (X.objZero (cellObj σ j i)) ∧
      intervalVertex 1 ≫ SSet.yonedaEquiv.symm (cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a i)
        (SimplexCategory.mkOfLe j j' p)) = SSet.const (X.objZero (cellObj σ j' i)) :=
  ⟨intervalVertex_comp_symm _ 0 ((cell_map _ _ _ _ _).trans (objZero_objOf X _).symm),
    intervalVertex_comp_symm _ 1 ((cell_map _ _ _ _ _).trans (objZero_objOf X _).symm)⟩

/-- The isomorphism of a path of a simplex. -/
def cellPath (i : Fin (a.len + 1)) {j j' : Fin (b.len + 1)} (p : j ≤ j') :
    hoCat.mk (cellObj σ j i) ≅ hoCat.mk (cellObj σ j' i) :=
  @asIso _ _ _ _ (hoCat.homOfPath (x := cellObj σ j i) (y := cellObj σ j' i) _
    (cellPath_ends σ i p).1 (cellPath_ends σ i p).2) (isIso_homOfPath _ _ _)

theorem cellPath_refl (i : Fin (a.len + 1)) (j : Fin (b.len + 1)) :
    (cellPath σ i (le_refl j)).hom = 𝟙 _ := by
  have h : SSet.yonedaEquiv.symm (cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a i)
      (SimplexCategory.mkOfLe j j le_rfl)) = SSet.const (X.objZero (cellObj σ j i)) := by
    have e : SSet.yonedaEquiv.symm (cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a i)
        (SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ b j)) =
        SSet.const (X.objZero (cellObj σ j i)) := by
      rw [← cell_map, cellObj, objZero_objOf]
      refine (SSet.stdSimplex.σ_comp_yonedaEquiv_symm _ 0).symm.trans ?_
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact (congrArg (fun f => SSet.yonedaEquiv.symm (cell X.zeroSlice σ _ f))
      (SimplexCategory.mkOfLe_refl j)).trans e
  have key : ∀ {q : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (_ : q = SSet.const (X.objZero (cellObj σ j i)))
      (h₀ h₁), hoCat.homOfPath (x := cellObj σ j i) (y := cellObj σ j i) q h₀ h₁ = 𝟙 _ := by
    rintro _ rfl h₀ h₁
    exact homOfPath_const_eq h₀ h₁
  exact key h (cellPath_ends σ i _).1 (cellPath_ends σ i _).2

theorem cellPath_trans (i : Fin (a.len + 1)) {j j' j'' : Fin (b.len + 1)} (p : j ≤ j')
    (q : j' ≤ j'') :
    (cellPath σ i (p.trans q)).hom = (cellPath σ i p).hom ≫ (cellPath σ i q).hom := by
  have hf (k : Fin 3) {l l' : Fin (b.len + 1)} (h : l ≤ l')
      (e : SimplexCategory.δ k ≫ SimplexCategory.mkOfLeComp j j' j'' p q =
        SimplexCategory.mkOfLe l l' h) :
      SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm (cell X.zeroSlice σ
          (SimplexCategory.const ⦋0⦌ a i) (SimplexCategory.mkOfLeComp j j' j'' p q)) =
        SSet.yonedaEquiv.symm (cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a i)
          (SimplexCategory.mkOfLe l l' h)) :=
    (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm
      ((cell_map _ _ _ _ _).trans (congrArg (cell X.zeroSlice σ _) e)))
  exact (homOfPath_triangle _ (hf 2 p (SimplexCategory.Hom.ext_one_left _ _))
    (hf 0 q (SimplexCategory.Hom.ext_one_left _ _))
    (hf 1 (p.trans q) (SimplexCategory.Hom.ext_one_left _ _)) (cellPath_ends σ i p).1
    (cellPath_ends σ i p).2 (cellPath_ends σ i q).1 (cellPath_ends σ i q).2
    (cellPath_ends σ i _).1 (cellPath_ends σ i _).2).symm

theorem cellEdge_comp_cellPath {i i' : Fin (a.len + 1)} (p : i ≤ i') {j j' : Fin (b.len + 1)}
    (q : j ≤ j') :
    cellEdge σ j p ≫ (cellPath σ i' q).hom = (cellPath σ i q).hom ≫ cellEdge σ j' p := by
  have he (k : Fin 2) (l : Fin (b.len + 1))
      (h : SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ SimplexCategory.mkOfLe j j' q =
        SimplexCategory.const ⦋0⦌ b l) :
      intervalVertex k ≫ SSet.yonedaEquiv.symm (cell X.zeroSlice σ
        (SimplexCategory.mkOfLe i i' p) (SimplexCategory.mkOfLe j j' q)) =
      SSet.const (cell X.zeroSlice σ (SimplexCategory.mkOfLe i i' p)
        (SimplexCategory.const ⦋0⦌ b l)) :=
    intervalVertex_comp_symm _ k ((cell_map _ _ _ _ _).trans (congrArg (cell X.zeroSlice σ _) h))
  have hp (k : Fin 2) (l : Fin (a.len + 1))
      (h : SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ SimplexCategory.mkOfLe i i' p =
        SimplexCategory.const ⦋0⦌ a l) :
      SSet.yonedaEquiv.symm (cell X.zeroSlice σ (SimplexCategory.mkOfLe i i' p)
        (SimplexCategory.mkOfLe j j' q)) ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op =
      SSet.yonedaEquiv.symm (cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a l)
        (SimplexCategory.mkOfLe j j' q)) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm
      ((map_cell _ _ _ _ _).trans (congrArg (fun f => cell X.zeroSlice σ f _) h)))
  exact (homOfPath_comp_homOfEdge _ (he 0 j rfl) (he 1 j' rfl) (hp 0 i rfl) (hp 1 i' rfl)
    _ _ _ _ (cellPath_ends σ i q).1 (cellPath_ends σ i q).2 (cellPath_ends σ i' q).1
    (cellPath_ends σ i' q).2).symm

/-- A simplex as a chain of isomorphisms of chains in the homotopy category. -/
def cellChain : ComposableArrows (Core (ComposableArrows (hoCat X) a.len)) b.len where
  obj j := ⟨{ obj := fun i => hoCat.mk (cellObj σ j i)
              map := fun f => cellEdge σ j (leOfHom f)
              map_id := cellEdge_refl σ j
              map_comp := fun f g => cellEdge_trans σ j (leOfHom f) (leOfHom g) }⟩
  map g := ⟨NatIso.ofComponents (fun i => cellPath σ i (leOfHom g)) fun f =>
    cellEdge_comp_cellPath σ (leOfHom f) (leOfHom g)⟩
  map_id j := Core.hom_ext (NatTrans.ext (funext fun i => cellPath_refl σ i j))
  map_comp f g := Core.hom_ext (NatTrans.ext (funext fun i =>
    cellPath_trans σ i (leOfHom f) (leOfHom g)))

/-- Equal edges with equal ends have the same class. -/
theorem homOfEdge_heq {x y x' y' : X.Obj} (hx : x = x') (hy : y = y')
    {e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h : e = e') (hs ht hs' ht') :
    hoCat.homOfEdge (x := x) (y := y) e hs ht ≍ hoCat.homOfEdge (x := x') (y := y') e' hs' ht' := by
  subst hx hy h
  rfl

/-- Equal paths with equal ends have the same morphism. -/
theorem homOfPath_heq {x y x' y' : X.Obj} (hx : x = x') (hy : y = y')
    {p p' : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (h : p = p') (h₀ h₁ h₀' h₁') :
    hoCat.homOfPath (x := x) (y := y) p h₀ h₁ ≍ hoCat.homOfPath (x := x') (y := y') p' h₀' h₁' := by
  subst hx hy h
  rfl

theorem cellPath_heq {a' b' : SimplexCategory} {τ : (X.zeroSlice.obj (op a')).obj (op b')}
    {i : Fin (a.len + 1)} {i' : Fin (a'.len + 1)} {j₀ j₁ : Fin (b.len + 1)}
    {j₀' j₁' : Fin (b'.len + 1)}
    (p : j₀ ≤ j₁) (p' : j₀' ≤ j₁') (h₀ : cellObj σ j₀ i = cellObj τ j₀' i')
    (h₁ : cellObj σ j₁ i = cellObj τ j₁' i')
    (h : cell X.zeroSlice σ (SimplexCategory.const ⦋0⦌ a i) (SimplexCategory.mkOfLe j₀ j₁ p) =
      cell X.zeroSlice τ (SimplexCategory.const ⦋0⦌ a' i') (SimplexCategory.mkOfLe j₀' j₁' p')) :
    (cellPath σ i p).hom ≍ (cellPath τ i' p').hom :=
  homOfPath_heq h₀ h₁ (congrArg SSet.yonedaEquiv.symm h) (cellPath_ends σ i p).1
    (cellPath_ends σ i p).2 (cellPath_ends τ i' p').1 (cellPath_ends τ i' p').2

theorem cellChain_cell {a' b' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) :
    cellChain (cell X.zeroSlice σ f g) =
      (nerve (Core (ComposableArrows (hoCat X) a'.len))).map g.op
        (cellChain σ ⋙ (restrictChains (Cat.of (hoCat X)) f).core) := by
  have ho (j i) : cellObj (cell X.zeroSlice σ f g) j i =
      cellObj σ (g.toOrderHom j) (f.toOrderHom i) :=
    congrArg (objOf X) (cell_cell _ _ _ _ _ _)
  have hh (j) {i i' : Fin (a'.len + 1)} (p : i ≤ i') : cellEdge (cell X.zeroSlice σ f g) j p ≍
      cellEdge σ (g.toOrderHom j) (f.toOrderHom.monotone p) :=
    homOfEdge_heq (ho j i) (ho j i') ((cell_cell _ _ _ _ _ _).trans
      (congrArg (fun t => cell X.zeroSlice σ t _) (SimplexCategory.Hom.ext_one_left _ _))) _ _ _ _
  have hv {j j' : Fin (b'.len + 1)} (p : j ≤ j') (i) :
      (cellPath (cell X.zeroSlice σ f g) i p).hom ≍
        (cellPath σ (f.toOrderHom i) (g.toOrderHom.monotone p)).hom :=
    cellPath_heq _ _ _ (ho j i) (ho j' i) ((cell_cell _ _ _ _ _ _).trans
      (congrArg (cell X.zeroSlice σ _) (SimplexCategory.Hom.ext_one_left _ _)))
  exact chain_ext (fun j i => congrArg hoCat.mk (ho j i)) hh hv

section Map

variable {Y : NUpleSimplicialSpace.{u} 1} (φ : X ⟶ Y)

/-- The map of levels of a map of 1-uple simplicial spaces. -/
def levelsMap : X.zeroSlice ⟶ Y.zeroSlice :=
  Functor.whiskerRight (curryMap φ) ((evaluation _ SSet.{u}).obj (op (zeroIndex 0)))

theorem objZero_objMap (x : X.Obj) :
    ((levelsMap φ).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) = Y.objZero (objMap φ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (φ.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) x

theorem cell_levelsMap {p q : SimplexCategory} (f : p ⟶ a) (g : q ⟶ b) :
    cell Y.zeroSlice (((levelsMap φ).app (op a)).app (op b) σ) f g =
      ((levelsMap φ).app (op p)).app (op q) (cell X.zeroSlice σ f g) := by
  have h₁ := ConcreteCategory.congr_hom (((levelsMap φ).app (op a)).naturality g.op) σ
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app ((levelsMap φ).naturality f.op) (op q))
    ((X.zeroSlice.obj (op a)).map g.op σ)
  exact (congrArg ((Y.zeroSlice.map f.op).app (op q)) h₁.symm).trans h₂.symm

theorem cellObj_levelsMap (j : Fin (b.len + 1)) (i : Fin (a.len + 1)) :
    cellObj (((levelsMap φ).app (op a)).app (op b) σ) j i = objMap φ (cellObj σ j i) := by
  refine (congrArg (objOf Y) (cell_levelsMap σ φ _ _)).trans ?_
  rw [← objOf_objZero Y (objMap φ _), ← objZero_objMap, cellObj, objZero_objOf]

/-- The functor of a map sends the class of an edge to the class of its image. -/
theorem exists_map_homOfEdge_eq {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource _ e = X.objZero x) (ht : edgeTarget _ e = X.objZero y) :
    ∃ hs' ht', (hoCat.map φ).map (hoCat.homOfEdge e hs ht) = hoCat.homOfEdge (x := objMap φ x)
      (y := objMap φ y) (((levelsMap φ).app (op ⦋1⦌)).app (op ⦋0⦌) e) hs' ht' :=
  ⟨(edgeSource_map (levelsMap φ) e).trans ((congrArg _ hs).trans (objZero_objMap φ x)),
    (edgeTarget_map (levelsMap φ) e).trans ((congrArg _ ht).trans (objZero_objMap φ y)),
    map_homOfEdge φ e hs ht _ _⟩

theorem cellChain_levelsMap :
    cellChain (((levelsMap φ).app (op a)).app (op b) σ) =
      cellChain σ ⋙ (chainsFunctor ((hoCatFunctor 0).map φ) (𝟙 a)).core := by
  have ho := cellObj_levelsMap σ φ
  have hh (j) {i i' : Fin (a.len + 1)} (p : i ≤ i') :
      cellEdge (((levelsMap φ).app (op a)).app (op b) σ) j p ≍
        (hoCat.map φ).map (cellEdge σ j p) := by
    obtain ⟨hs, ht, h⟩ := exists_map_homOfEdge_eq φ _ (cellEdge_ends σ j p).1
      (cellEdge_ends σ j p).2
    exact (homOfEdge_heq (ho j i) (ho j i') (cell_levelsMap σ φ _ _) _ _ _ _).trans
      (heq_of_eq h.symm)
  have hv {j j' : Fin (b.len + 1)} (p : j ≤ j') (i) :
      (cellPath (((levelsMap φ).app (op a)).app (op b) σ) i p).hom ≍
        (hoCat.map φ).map (cellPath σ i p).hom := by
    obtain ⟨h₀, h₁, h⟩ := exists_map_homOfPath_eq φ _ (cellPath_ends σ i p).1
      (cellPath_ends σ i p).2
    refine HEq.trans ?_ (heq_of_eq h.symm)
    exact homOfPath_heq (ho j i) (ho j' i) ((congrArg SSet.yonedaEquiv.symm
      (cell_levelsMap σ φ _ _)).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
        (cellPath_ends _ i p).1 (cellPath_ends _ i p).2 h₀ h₁
  exact chain_ext (fun j i => congrArg hoCat.mk (ho j i)) hh hv

end Map

end FurtherProofs.CatC
