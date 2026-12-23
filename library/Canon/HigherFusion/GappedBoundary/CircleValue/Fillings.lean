/-
Cells of a symmetric monoidal higher category that begin at the unit and go on with a given chain.
-/
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Fillings

Let `R` be a symmetric monoidal higher category and let `s` be a chain of `a` composable 2-morphisms
between endomorphisms of the unit: for a field theory the value of `a` surfaces, stacked upon each
other, between closed curves. A filling of `s` is a chain with one step more, which begins at the
identity of the unit and goes on with `s`. For `a = 0` it is a 2-morphism from the identity of the
unit to the value of a closed curve, a *state* on the curve. For `a = 1` it is a state on the lower
curve of a surface, the surface, and the composite of both, a state on the upper curve.

All faces of a filling are fixed strictly. This is meant for diagrams `R` with a single cell over
`⟨0⟩` in every level, in which the unit has no room to move.

## Main definitions

* `AdditionalLemmas.grids R`: the cells of `R` by their numbers of steps in the first two directions.
* `AdditionalLemmas.Fillings s`: the fillings of a chain `s`.
* `AdditionalLemmas.Fill f z`: the fillings of the value of a chain `z` under a strict functor `f`.
* `AdditionalLemmas.Fill.map`, `AdditionalLemmas.Fill.face`, `AdditionalLemmas.Fill.fold`: the maps of fillings
  that forget vertices of the chain and change labels.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas

/-- The part of a diagram of simplicial sets that lies in subcomplexes which its maps preserve. -/
def subdiagram {J : Type*} [Category J] (F : J ⥤ SSet.{u}) (A : ∀ j, (F.obj j).Subcomplex)
    (hA : ∀ {j j'} (φ : j ⟶ j'), A j ≤ (A j').preimage (F.map φ)) : J ⥤ SSet.{u} where
  obj j := A j
  map {j j'} φ := SSet.Subcomplex.lift ((A j).ι ≫ F.map φ) (by
    rintro l _ ⟨x, rfl⟩
    exact hA φ l x.2)
  map_id j := by
    ext l x
    exact Subtype.ext (by simp)
  map_comp φ ψ := by
    ext l x
    exact Subtype.ext (congrArg (fun t => t.app l x.1) (F.map_comp φ ψ))

variable {n : ℕ}

/-- The degenerate images of an object `x` in all levels. -/
def constCells {X : NUpleSimplicialSpace.{u} n} (x : X.Obj) (k) : (X.obj k).Subcomplex :=
  .ofSimplex ((X.map (toZero k.unop).op).app _ x)

/-- Structure maps send degenerate images of an object to such images. -/
theorem constCells_le {X : NUpleSimplicialSpace.{u} n} (x : X.Obj) {k k'} (φ : k ⟶ k') :
    constCells x k ≤ (constCells x k').preimage (X.map φ) := by
  refine (SSet.Subcomplex.ofSimplex_le_iff _ _).2 (Set.mem_preimage.2 ?_)
  have h : (toZero k.unop).op ≫ φ = (toZero k'.unop).op :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  have h' : (X.map φ).app _ ((X.map (toZero k.unop).op).app _ x) =
      (X.map (toZero k'.unop).op).app _ x := by
    rw [← h, X.map_comp]
    rfl
  exact h' ▸ SSet.Subcomplex.mem_ofSimplex_obj _

variable (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2))

/-- The cells of a symmetric monoidal higher category over a finite set, by their numbers of steps
in the first two directions. The other directions remain. -/
def grids : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} n where
  obj j := ((R.obj j.1).curry.obj j.2.1).curry.obj j.2.2
  map {i j} φ := (curryMap ((curryMap (R.map φ.1)).app i.2.1 ≫ (R.obj j.1).curry.map φ.2.1)).app
    i.2.2 ≫ ((R.obj j.1).curry.obj j.2.1).curry.map φ.2.2
  map_id j := by simp [curryMap_id]
  map_comp {i j k} φ ψ := by
    let p := (curryMap (R.map φ.1)).app i.2.1 ≫ (R.obj j.1).curry.map φ.2.1
    let q := (curryMap (R.map ψ.1)).app j.2.1 ≫ (R.obj k.1).curry.map ψ.2.1
    have h : (curryMap (R.map (φ ≫ ψ).1)).app i.2.1 ≫ (R.obj k.1).curry.map (φ ≫ ψ).2.1 =
        p ≫ q := by simp [p, q, curryMap_comp]
    change (curryMap (_ ≫ _)).app _ ≫ _ = ((curryMap p).app _ ≫ _) ≫ (curryMap q).app _ ≫ _
    rw [h, curryMap_comp]
    simp

/-- The cells of the unit: those that come from `⟨0⟩`. -/
def unitCells (j) (k : (Fin n → SimplexCategory)ᵒᵖ) : (((grids R).obj j).obj k).Subcomplex :=
  .range (((grids R).map (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2)).app k)

/-- Structure maps send cells of the unit to cells of the unit. -/
theorem unitCells_le (j) {k k' : (Fin n → SimplexCategory)ᵒᵖ} (φ : k ⟶ k') :
    unitCells R j k ≤ (unitCells R j k').preimage (((grids R).obj j).map φ) := by
  rintro l _ ⟨x, rfl⟩
  exact ⟨_, congrArg (fun t => t.app l x)
    (((grids R).map (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2)).naturality φ)⟩

variable {R}

/-- The structure map of the grids given by a change of labels `γ` and maps of simplices in the
first two directions. -/
abbrev gridsMap {m m' : SegalGamma} {a a' b b' : SimplexCategory} (γ : m ⟶ m') (α : a' ⟶ a)
    (β : b' ⟶ b) : (grids R).obj (m, op a, op b) ⟶ (grids R).obj (m', op a', op b') :=
  (grids R).map (γ ×ₘ α.op ×ₘ β.op)

variable {m : SegalGamma} {a : ℕ}

/-- A cell `T` with one step in the first and `a + 1` steps in the second direction is a filling of
the chain `s`: its last `a` steps are `s`, and its lowest row and its two sides are cells of the
unit. -/
def IsFilling (s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) {k l}
    (T : (((grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).obj k).obj l) : Prop :=
  ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin (a + 2)))).app k).app l T ∈
      (constCells s k).obj l ∧
    ((gridsMap (𝟙 m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)).app k).app l T ∈
      (unitCells R _ k).obj l ∧
    ∀ i : Fin 2, ((gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋a + 1⦌)).app k).app l T ∈
      (unitCells R _ k).obj l

/-- The degenerate images of fillings are fillings. -/
theorem IsFilling.map {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} {k l l'}
    {T : (((grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).obj k).obj l} (hT : IsFilling s T) (θ : l ⟶ l') :
    IsFilling s ((((grids R).obj _).obj k).map θ T) := by
  have key {j} (p : (grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌) ⟶ (grids R).obj j)
      {A : (((grids R).obj j).obj k).Subcomplex} (h : (p.app k).app _ T ∈ A.obj _) :
      (p.app k).app _ ((((grids R).obj _).obj k).map θ T) ∈ A.obj _ := by
    rw [NatTrans.naturality_apply]
    exact A.map θ h
  exact ⟨key _ hT.1, key _ hT.2.1, fun i => key _ (hT.2.2 i)⟩

/-- Structure maps in the remaining directions send fillings to fillings. -/
theorem IsFilling.map_app {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} {k k' l}
    {T : (((grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).obj k).obj l} (hT : IsFilling s T) (φ : k ⟶ k') :
    IsFilling s ((((grids R).obj _).map φ).app l T) := by
  have key {j} (p : (grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌) ⟶ (grids R).obj j)
      {A : ∀ k, (((grids R).obj j).obj k).Subcomplex}
      (hA : A k ≤ (A k').preimage (((grids R).obj j).map φ))
      (h : (p.app k).app l T ∈ (A k).obj l) :
      (p.app k').app l ((((grids R).obj _).map φ).app l T) ∈ (A k').obj l := by
    have := congrArg (fun t => t.app l T) (p.naturality φ)
    exact this ▸ hA l h
  exact ⟨key _ (constCells_le s φ) hT.1, key _ (unitCells_le R _ φ) hT.2.1,
    fun i => key _ (unitCells_le R _ φ) (hT.2.2 i)⟩

/-- The fillings of a chain `s`, with the remaining directions. -/
def Fillings (s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) : NUpleSimplicialSpace.{u} n :=
  subdiagram _ (fun _ => { obj := fun _ => {T | IsFilling s T}, map := fun θ _ hT => hT.map θ })
    fun φ _ _ hT => hT.map_app φ

/-- Structure maps of the grids send cells of the unit to cells of the unit. -/
theorem unitCells_le_preimage {i j} (ψ : i ⟶ j) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    unitCells R i k ≤ (unitCells R j k).preimage (((grids R).map ψ).app k) := by
  rintro l _ ⟨x, rfl⟩
  have h : (SegalGamma.unitHom i.1 ×ₘ 𝟙 i.2) ≫ ψ =
      (𝟙 _ ×ₘ ψ.2) ≫ (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2) :=
    Prod.ext (SegalGamma.hom_zero_ext _ _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  refine ⟨(((grids R).map (𝟙 _ ×ₘ ψ.2)).app k).app l x, ?_⟩
  have h' := congrArg (fun t => (((grids R).map t).app k).app l x) h
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact h'.symm

/-- A map sends the degenerate images of an object to those of its image. -/
theorem constCells_le_preimage {X Y : NUpleSimplicialSpace.{u} n} (p : X ⟶ Y) (x : X.Obj) (k) :
    constCells x k ≤ (constCells (objMap p x) k).preimage (p.app k) := by
  refine (SSet.Subcomplex.ofSimplex_le_iff _ _).2 (Set.mem_preimage.2 ?_)
  have h := congrArg (fun t => t.app (op ⦋0⦌) x) (p.naturality (toZero k.unop).op)
  exact (show (p.app k).app _ ((X.map (toZero k.unop).op).app _ x) = _ from h) ▸
    SSet.Subcomplex.mem_ofSimplex_obj _

/-- Changes of labels and structure maps in the second direction that keep the first vertex send
fillings to fillings. -/
theorem IsFilling.gridsMap {m' : SegalGamma} {b : ℕ}
    {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} {k l}
    {T : (((grids R).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).obj k).obj l} (hT : IsFilling s T) (γ : m ⟶ m')
    {β : ⦋b + 1⦌ ⟶ ⦋a + 1⦌} {β' : ⦋b⦌ ⟶ ⦋a⦌}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋b + 1⦌ 0 ≫ β = SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)
    (h : SimplexCategory.δ (0 : Fin (b + 2)) ≫ β = β' ≫ SimplexCategory.δ (0 : Fin (a + 2))) :
    IsFilling (objMap (AdditionalLemmas.gridsMap γ (𝟙 _) β') s)
      (((AdditionalLemmas.gridsMap γ (𝟙 _) β).app k).app l T) := by
  have key {i j} {q : (m', op ⦋1⦌, op ⦋b + 1⦌) ⟶ j} {p : (m, op ⦋1⦌, op ⦋a + 1⦌) ⟶ i} {ψ : i ⟶ j}
      {A : (((grids R).obj i).obj k).Subcomplex} {B : (((grids R).obj j).obj k).Subcomplex}
      (hAB : A ≤ B.preimage (((grids R).map ψ).app k))
      (h : (γ ×ₘ 𝟙 (op ⦋1⦌) ×ₘ β.op) ≫ q = p ≫ ψ)
      (hT : (((grids R).map p).app k).app l T ∈ A.obj l) :
      (((grids R).map q).app k).app l (((AdditionalLemmas.gridsMap γ (𝟙 _) β).app k).app l T) ∈
        B.obj l := by
    have h' := congrArg (fun t => (((grids R).map t).app k).app l T) h
    rw [Functor.map_comp, Functor.map_comp] at h'
    exact (show _ = _ from h') ▸ hAB l hT
  refine ⟨key (constCells_le_preimage (AdditionalLemmas.gridsMap γ (𝟙 _) β') s k) ?_ hT.1,
    key (unitCells_le_preimage (γ ×ₘ 𝟙 _ ×ₘ 𝟙 _) k) ?_ hT.2.1,
    fun i => key (unitCells_le_preimage (γ ×ₘ 𝟙 _ ×ₘ β.op) k) ?_ (hT.2.2 i)⟩
  · exact Prod.ext (by simp) (Prod.ext rfl (congrArg Quiver.Hom.op h))
  · exact Prod.ext (by simp)
      (Prod.ext rfl ((congrArg Quiver.Hom.op h₀).trans (Category.comp_id _).symm))
  · exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

/-- The map of fillings that changes the labels along `γ` and keeps the vertices in the second
direction that `β` names, the first one among them. The chain `s` goes to the chain `s'` of the
vertices that `β'` names. -/
def Fillings.map {m' : SegalGamma} {b : ℕ} {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    {s' : ((grids R).obj (m', op ⦋1⦌, op ⦋b⦌)).Obj} (γ : m ⟶ m') {β : ⦋b + 1⦌ ⟶ ⦋a + 1⦌}
    {β' : ⦋b⦌ ⟶ ⦋a⦌}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋b + 1⦌ 0 ≫ β = SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)
    (h : SimplexCategory.δ (0 : Fin (b + 2)) ≫ β = β' ≫ SimplexCategory.δ (0 : Fin (a + 2)))
    (hs : objMap (gridsMap γ (𝟙 _) β') s = s') : Fillings s ⟶ Fillings s' where
  app k := SSet.Subcomplex.lift (SSet.Subcomplex.ι _ ≫ (gridsMap γ (𝟙 _) β).app k) (by
    rintro l _ ⟨T, rfl⟩
    subst hs
    exact T.2.gridsMap γ h₀ h)
  naturality k k' φ := by
    ext l T
    exact Subtype.ext (congrArg (fun t => t.app l T.1) ((gridsMap γ (𝟙 _) β).naturality φ))

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

/-- The maps that a strict symmetric monoidal functor induces on cells commute with changes of
labels and structure maps. -/
theorem gridsHom_naturality (f : A ⟶ R) {i j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (φ : i ⟶ j) :
    (grids A).map φ ≫ (curryMap ((curryMap (f.app j.1)).app j.2.1)).app j.2.2 =
      (curryMap ((curryMap (f.app i.1)).app i.2.1)).app i.2.2 ≫ (grids R).map φ := by
  let p := (curryMap (A.map φ.1)).app i.2.1 ≫ (A.obj j.1).curry.map φ.2.1
  let q := (curryMap (R.map φ.1)).app i.2.1 ≫ (R.obj j.1).curry.map φ.2.1
  have h : p ≫ (curryMap (f.app j.1)).app j.2.1 = (curryMap (f.app i.1)).app i.2.1 ≫ q := by
    have h' := congrArg (fun t => (curryMap t).app i.2.1) (f.naturality φ.1)
    simp only [curryMap_comp, NatTrans.comp_app] at h'
    simp [p, q, reassoc_of% h']
  have h' := congrArg (fun t => (curryMap t).app i.2.2) h
  simp only [curryMap_comp, NatTrans.comp_app] at h'
  exact (Category.assoc _ _ _).trans ((congrArg ((curryMap p).app i.2.2 ≫ ·)
    (curryMap_naturality ((curryMap (f.app j.1)).app j.2.1) φ.2.2)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _))))

/-- The map of grids that a strict symmetric monoidal functor induces. -/
def gridsHom (f : A ⟶ R) : grids A ⟶ grids R where
  app j := (curryMap ((curryMap (f.app j.1)).app j.2.1)).app j.2.2
  naturality _ _ φ := gridsHom_naturality f φ

/-- The fillings of the value of a chain `z` under a strict functor `f`. -/
abbrev Fill (f : A ⟶ R) (z : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj) :
    NUpleSimplicialSpace.{u} n :=
  Fillings (objMap ((gridsHom f).app _) z)

/-- The map of fillings of values that changes the labels along `γ` and keeps the vertices that `β`
names, the first one among them. -/
def Fill.map (f : A ⟶ R) {m' : SegalGamma} {b : ℕ} {z : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    {z' : ((grids A).obj (m', op ⦋1⦌, op ⦋b⦌)).Obj} (γ : m ⟶ m') {β : ⦋b + 1⦌ ⟶ ⦋a + 1⦌}
    {β' : ⦋b⦌ ⟶ ⦋a⦌}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋b + 1⦌ 0 ≫ β = SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)
    (h : SimplexCategory.δ (0 : Fin (b + 2)) ≫ β = β' ≫ SimplexCategory.δ (0 : Fin (a + 2)))
    (hz : objMap (gridsMap γ (𝟙 _) β') z = z') : Fill f z ⟶ Fill f z' :=
  Fillings.map γ h₀ h (hz ▸ (congrArg (fun t => objMap t z)
    ((gridsHom f).naturality (γ ×ₘ (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op ×ₘ β'.op))).symm)

/-- The map of fillings that forgets the vertex `i` of the chain: for `i = 0` the first surface is
counted with the state, for the last `i` the last surface is left out. -/
abbrev Fill.face (f : A ⟶ R) {z : ((grids A).obj (m, op ⦋1⦌, op ⦋a + 1⦌)).Obj}
    {z' : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (i : Fin (a + 2))
    (hz : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ i)) z = z') : Fill f z ⟶ Fill f z' :=
  Fill.map f (𝟙 m) (β := SimplexCategory.δ i.succ)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.succ_succAbove_zero i)))
    (SimplexCategory.δ_comp_δ (Fin.zero_le i)) hz

/-- The map of fillings that changes the labels along `γ`. -/
abbrev Fill.fold (f : A ⟶ R) {m' : SegalGamma} {z : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    {z' : ((grids A).obj (m', op ⦋1⦌, op ⦋a⦌)).Obj} (γ : m ⟶ m')
    (hz : objMap (gridsMap γ (𝟙 _) (𝟙 _)) z = z') : Fill f z ⟶ Fill f z' :=
  Fill.map f γ (β := 𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) hz

end AdditionalLemmas

end
