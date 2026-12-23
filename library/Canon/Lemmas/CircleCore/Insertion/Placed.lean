/-
The space of things that can be put into a cell at a place.
-/
import Canon.Lemmas.CircleCore.Insertion.Steps
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Things put into a cell

The cells that look like a given cell `p` off a place `π` form a simplicial space. What is put into
`p` at the place determines them, up to a contractible choice.

## Main definitions and results

* `AdditionalLemmas.CircleCore.placed π p`: the cells that look like `p` off the place `π`, with the maps
  `placed.lift` to them and their faces `placed.map`.
* `AdditionalLemmas.CircleCore.placed.rlp_map`: the thing at the place determines the cell.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m a b m' a' b' : ℕ}
  {X Y : NUpleSimplicialSpace.{u} n}

/-- The faces that do not see a place. -/
def freeFaces (π : Fin m × Fin a × Fin b) (k : {f : Σ d, gridObj m a b ⟶ d // ¬ Sees π f.2}) :
    gridObj m a b ⟶ k.1.1 :=
  k.1.2

/-- The cells that look like `p` off the place `π`. -/
def placed (π : Fin m × Fin a × Fin b) (p : ((grids R).obj (gridObj m a b)).Obj) :
    NUpleSimplicialSpace.{u} n :=
  pullback (toFaces (grids R) (freeFaces π))
    (constHom p ((Functor.const _).obj Δ[0]) ≫ toFaces (grids R) (freeFaces π))

namespace placed

variable {π : Fin m × Fin a × Fin b} {p : ((grids R).obj (gridObj m a b)).Obj}

variable (π p) in
/-- The cells. -/
def ι : placed π p ⟶ (grids R).obj (gridObj m a b) :=
  pullback.fst _ _

theorem looksLike_ι : LooksLike π p (ι π p) := fun d t ht => by
  let k : {f : Σ d, gridObj m a b ⟶ d // ¬ Sees π f.2} := ⟨⟨d, t⟩, ht⟩
  have h (v : placed π p ⟶ (Functor.const _).obj Δ[0]) :
      (v ≫ constHom p _ ≫ toFaces (grids R) (freeFaces π)) ≫ faces.proj _ _ k =
        constHom (objMap ((grids R).map t) p) _ := by
    rw [Category.assoc, Category.assoc, toFaces_proj, constHom_comp, comp_constHom]
    rfl
  exact (congrArg (· ≫ faces.proj (grids R) (freeFaces π) k) pullback.condition).trans (h _)

instance : Mono (ι π p) where
  right_cancellation _ _ h := pullback.hom_ext h
    (NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- Cells that look like `p` off the place. -/
def lift (y : X ⟶ (grids R).obj (gridObj m a b)) (h : LooksLike π p y) : X ⟶ placed π p :=
  pullback.lift y (toPoint X) (faces.hom_ext fun k => by
    rw [Category.assoc, Category.assoc, Category.assoc, toFaces_proj, constHom_comp, comp_constHom]
    exact h k.1.2 k.2)

@[reassoc (attr := simp)]
theorem lift_ι (y : X ⟶ (grids R).obj (gridObj m a b)) (h : LooksLike π p y) :
    lift y h ≫ ι π p = y :=
  pullback.lift_fst _ _ _

variable {π' : Fin m' × Fin a' × Fin b'} {p' : ((grids R).obj (gridObj m' a' b')).Obj}
  {s : gridObj m a b ⟶ gridObj m' a' b'}

/-- Faces that show the place. -/
def map (hs : Shows s π π') (h : AgreeOff π' (objMap ((grids R).map s) p) p') :
    placed π p ⟶ placed π' p' :=
  lift (ι π p ≫ (grids R).map s) ((LooksLike.map looksLike_ι hs).of_agreeOff h)

@[reassoc (attr := simp)]
theorem map_ι (hs : Shows s π π') (h : AgreeOff π' (objMap ((grids R).map s) p) p') :
    map hs h ≫ ι π' p' = ι π p ≫ (grids R).map s :=
  lift_ι _ _

/-- **A thing can be put into a cell at a place**, in an essentially unique way. -/
theorem rlp_map [Epi s] (hs : Shows s π π') (h : AgreeOff π' (objMap ((grids R).map s) p) p')
    (H : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
      (toFaces (grids R) (withFree s fun t => ¬ Sees π t))) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (map hs h) := fun A B i hi => by
  refine ⟨fun {q y} sq => ?_⟩
  have : Mono i := hi
  obtain ⟨w, h₁, h₂, h₃⟩ := exists_withFree s (fun t => ¬ Sees π t) Sees.not_comp H i
    (q := q ≫ ι π p) (p := constHom p B) (y := y ≫ ι π' p') (fun t ht => by
      rw [constHom_comp, Category.assoc, looksLike_ι t fun H => ht (hs.sees_comp_iff.2 H),
        comp_constHom, ← h t fun H => ht (hs.sees_comp_iff.2 H), Functor.map_comp]
      rfl)
    (by rw [← Category.assoc, ← sq.w, Category.assoc, map_ι, Category.assoc]) fun t ht => by
      rw [constHom_comp, comp_constHom, Category.assoc, looksLike_ι t ht, comp_constHom]
  have hw : LooksLike π p w := fun _ t ht => (h₃ t ht).trans (constHom_comp _ _)
  exact ⟨⟨⟨lift w hw, by rw [← cancel_mono (ι π p), Category.assoc, lift_ι, h₁],
    by rw [← cancel_mono (ι π' p'), Category.assoc, map_ι, lift_ι_assoc, h₂]⟩⟩⟩

end placed

section Determines

variable {m'' a'' b'' : ℕ} {π : Fin m × Fin a × Fin b} {π' : Fin m' × Fin a' × Fin b'}
  {π'' : Fin m'' × Fin a'' × Fin b''} {s : gridObj m a b ⟶ gridObj m' a' b'}
  {s' : gridObj m' a' b' ⟶ gridObj m'' a'' b''}

variable (R) in
/-- The face `s` shows the place `π` as its place `π'`, and what is put in there determines the
cell. -/
def Determines (s : gridObj m a b ⟶ gridObj m' a' b') (π : Fin m × Fin a × Fin b)
    (π' : Fin m' × Fin a' × Fin b') : Prop :=
  ∃ hs : Shows s π π', ∀ (p : ((grids R).obj (gridObj m a b)).Obj) (p')
    (h : AgreeOff π' (objMap ((grids R).map s) p) p'),
      (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (placed.map hs h)

theorem Determines.comp (h : Determines R s π π') (h' : Determines R s' π' π'') :
    Determines R (s ≫ s') π π'' := by
  obtain ⟨hs, h⟩ := h
  obtain ⟨hs', h'⟩ := h'
  refine ⟨hs.comp hs', fun p p' hp => ?_⟩
  have e : objMap ((grids R).map (s ≫ s')) p =
      objMap ((grids R).map s') (objMap ((grids R).map s) p) :=
    congrArg (objMap · p) ((grids R).map_comp s s')
  have : placed.map (hs.comp hs') hp = placed.map hs (.refl _ _) ≫ placed.map hs' (e ▸ hp) := by
    rw [← cancel_mono (placed.ι _ _), Category.assoc, placed.map_ι, placed.map_ι,
      placed.map_ι_assoc, Functor.map_comp]
  rw [this]
  exact MorphismProperty.comp_mem _ _ _ (h _ _ _) (h' _ _ _)

end Determines

section Single

instance {C D : Type*} [Category* C] [Category* D] {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d')
    [Epi f] [Epi g] : Epi (f ×ₘ g) where
  left_cancellation _ _ h := Prod.ext ((cancel_epi f).1 (congrArg (fun t => t.1) h))
    ((cancel_epi g).1 (congrArg (fun t => t.2) h))

instance {b j l : ℕ} (h : j + l ≤ b) : Epi (SimplexCategory.subinterval j l h).op :=
  have : Mono (SimplexCategory.subinterval j l h) := SimplexCategory.mono_iff_injective.2
    fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  inferInstance

instance (i : Fin m) : Epi (SegalGamma.segalMorphism m i) where
  left_cancellation f g h := SegalGamma.hom_ext fun y => by
    obtain ⟨x, rfl⟩ := surjective_segalMorphism i y
    exact congrArg (fun t => t.hom.toFun x) h

theorem carries_below (i : Fin b) :
    Carries (SimplexCategory.subinterval 0 (i.val + 1) (by omega)).op i (Fin.last i) :=
  ⟨Fin.le_def.2 le_rfl, Fin.lt_def.2 (Nat.lt_succ_self _)⟩

theorem carries_last (i : ℕ) :
    Carries (SimplexCategory.subinterval i 1 le_rfl).op (Fin.last i) (0 : Fin 1) :=
  ⟨Fin.le_def.2 (Nat.zero_add i).le, Fin.lt_def.2 (Nat.lt_add_of_pos_left Nat.one_pos)⟩

theorem below_comp_last (i : Fin b) : (SimplexCategory.subinterval 0 (i.val + 1) (by omega)).op ≫
    (SimplexCategory.subinterval i.val 1 le_rfl).op = (SimplexCategory.mkOfSucc i).op :=
  Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
    (Fin.forall_fin_two.2 ⟨Fin.ext (Nat.zero_add _), Fin.ext (Nat.add_comm 1 i.val)⟩))))

variable (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) {π : Fin m × Fin a × Fin b}

include hR

/-- A row determines a cell. -/
theorem determines_row (hS : ∀ m, IsNUpleSegal (R.obj m)) : Determines R
    (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.mkOfSucc π.2.2).op : gridObj m a b ⟶ gridObj m a 1) π
      (π.1, π.2.1, 0) := by
  have h₁ : Determines R
      (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.subinterval 0 (π.2.2.val + 1) (by omega)).op :
        gridObj m a b ⟶ gridObj m a (π.2.2 + 1)) π (π.1, π.2.1, Fin.last _) :=
    ⟨⟨rfl, carries_id _, carries_below _⟩, fun p p' h =>
      placed.rlp_map _ h (rlp_withFree_rows hR hS (splits_below _))⟩
  have h₂ : Determines R (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.subinterval π.2.2.val 1 le_rfl).op :
      gridObj m a (π.2.2 + 1) ⟶ gridObj m a 1) (π.1, π.2.1, Fin.last _) (π.1, π.2.1, 0) :=
    ⟨⟨rfl, carries_id _, carries_last _⟩, fun p p' h =>
      placed.rlp_map _ h (rlp_withFree_rows hR hS (splits_last _))⟩
  exact (congrArg (Determines R · π (π.1, π.2.1, 0)) (Prod.ext (Category.comp_id _)
    (Prod.ext (Category.comp_id _) (below_comp_last _)))).mp (h₁.comp h₂)

/-- A column determines a cell. -/
theorem determines_column (hS : ∀ m, IsNUpleSegal (R.obj m)) : Determines R
    (𝟙 _ ×ₘ (SimplexCategory.mkOfSucc π.2.1).op ×ₘ 𝟙 _ : gridObj m a b ⟶ gridObj m 1 b) π
      (π.1, 0, π.2.2) := by
  have h₁ : Determines R
      (𝟙 _ ×ₘ (SimplexCategory.subinterval 0 (π.2.1.val + 1) (by omega)).op ×ₘ 𝟙 _ :
        gridObj m a b ⟶ gridObj m (π.2.1 + 1) b) π (π.1, Fin.last _, π.2.2) :=
    ⟨⟨rfl, carries_below _, carries_id _⟩, fun p p' h =>
      placed.rlp_map _ h (rlp_withFree_columns hR hS (splits_below _))⟩
  have h₂ : Determines R (𝟙 _ ×ₘ (SimplexCategory.subinterval π.2.1.val 1 le_rfl).op ×ₘ 𝟙 _ :
      gridObj m (π.2.1 + 1) b ⟶ gridObj m 1 b) (π.1, Fin.last _, π.2.2) (π.1, 0, π.2.2) :=
    ⟨⟨rfl, carries_last _, carries_id _⟩, fun p p' h =>
      placed.rlp_map _ h (rlp_withFree_columns hR hS (splits_last _))⟩
  exact (congrArg (Determines R · π (π.1, 0, π.2.2)) (Prod.ext (Category.comp_id _)
    (Prod.ext (below_comp_last _) (Category.comp_id _)))).mp (h₁.comp h₂)

/-- A member determines a cell. -/
theorem determines_member (hR' : IsSymmetricMonoidal R)
    (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) : Determines R
    (SegalGamma.segalMorphism m π.1 ×ₘ 𝟙 _ : gridObj m a b ⟶ gridObj 1 a b) π (0, π.2) :=
  ⟨⟨if_pos rfl, carries_id _, carries_id _⟩, fun _ _ h =>
    placed.rlp_map _ h (rlp_withFree_member hR hR' h₀)⟩

end Single

section Whole

/-- The cell at a place. -/
def cellAt (π : Fin m × Fin a × Fin b) : gridObj m a b ⟶ gridObj 1 1 1 :=
  SegalGamma.segalMorphism m π.1 ×ₘ (SimplexCategory.mkOfSucc π.2.1).op ×ₘ
    (SimplexCategory.mkOfSucc π.2.2).op

variable (m a b) in
/-- All of a cell, as a cell with one label, one column and one row. -/
def wholeCell : gridObj m a b ⟶ gridObj 1 1 1 :=
  SegalGamma.ofFun (fun _ => 1) ×ₘ (SimplexCategory.diag a).op ×ₘ (SimplexCategory.diag b).op

theorem shows_wholeCell (π : Fin m × Fin a × Fin b) : Shows (wholeCell m a b) π 0 :=
  ⟨rfl, ⟨Fin.zero_le _, Fin.castSucc_lt_last _⟩, ⟨Fin.zero_le _, Fin.castSucc_lt_last _⟩⟩

/-- Faces that show a place at one of their places. -/
theorem shows_of_comp_cellAt {s : gridObj m a b ⟶ gridObj m' a' b'} {π : Fin m × Fin a × Fin b}
    {π' : Fin m' × Fin a' × Fin b'} (h : Shows (s ≫ cellAt π') π 0) : Shows s π π' := by
  refine ⟨by_contra fun h' => ?_, h.2⟩
  have : (0 : Fin 2) = 1 := (if_neg fun e => h' (Fin.ext e)).symm.trans h.1
  exact absurd this (by decide)

/-- **What is put into a place determines the cell.** -/
theorem determines_cellAt (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (hS : ∀ m, IsNUpleSegal (R.obj m))
    (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (π : Fin m × Fin a × Fin b) :
    Determines R (cellAt π) π 0 := by
  refine (congrArg (Determines R · π 0) ?_).mp (((determines_member hR hR' h₀).comp
    (determines_column hR hS)).comp (determines_row hR hS))
  exact Prod.ext ((Category.comp_id _).trans (Category.comp_id _)) (Prod.ext
    ((Category.comp_id _).trans (Category.id_comp _))
      ((congrArg (· ≫ _) (Category.comp_id _)).trans (Category.id_comp _)))

end Whole

end AdditionalLemmas.CircleCore

end
