import Canon.HigherFusion.Condensation.Proofs.Fibration.Slice
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceExtension

/-!
# Cones over diagrams

The cone over a multi-simplicial space adds one vertex at the end of the first index. A simplex of
it is a cut of the first index into vertices of the diagram and copies of the new one, together
with a simplex of the diagram which is degenerate on the second part. Maps out of the cone are
maps into the slices.

## Main definitions

* `HigherFusion.Condensation.cone X`, with `coneBase` and `coneMap`.
* `HigherFusion.Condensation.coneDesc`: the map out of a cone given by a map to a slice.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ}

/-- A cut of the first index with a vertex before it. -/
abbrev HasFront {b : MultiSimplex (n + 1)} (θ : b 0 ⟶ ⦋1⦌) : Prop :=
  θ.toOrderHom 0 = 0

/-- The last vertex before a cut. -/
def lastFront {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) (h : θ.toOrderHom 0 = 0) : Fin (a.len + 1) :=
  (Finset.univ.filter fun i : Fin (a.len + 1) => θ.toOrderHom i = 0).max' ⟨0, by simp [h]⟩

/-- The last vertex before a cut lies before it. -/
theorem toOrderHom_lastFront {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) (h : θ.toOrderHom 0 = 0) :
    θ.toOrderHom (lastFront θ h) = 0 := by
  have := Finset.max'_mem (Finset.univ.filter fun i : Fin (a.len + 1) => θ.toOrderHom i = 0)
    ⟨0, by simp [h]⟩
  exact (Finset.mem_filter.1 this).2

/-- Every vertex before a cut is at most the last one. -/
theorem le_lastFront {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) (h : θ.toOrderHom 0 = 0)
    {i : Fin (a.len + 1)} (hi : θ.toOrderHom i = 0) : i ≤ lastFront θ h :=
  Finset.le_max' (Finset.univ.filter fun i : Fin (a.len + 1) => θ.toOrderHom i = 0) i
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

/-- Moving the vertices after a cut to the last one before it. -/
def clampTop {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) (h : θ.toOrderHom 0 = 0) : a ⟶ a :=
  SimplexCategory.Hom.mk ⟨fun i => if θ.toOrderHom i = 0 then i else lastFront θ h, by
    intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact hij
    · exact le_lastFront θ h hi
    · exact absurd (le_antisymm ((θ.toOrderHom.monotone hij).trans_eq hj) (Fin.zero_le _)) hi
    · exact le_rfl⟩

/-- The clamp fixes the vertices before the cut. -/
theorem clampTop_of_zero {a : SimplexCategory} {θ : a ⟶ ⦋1⦌} {h : θ.toOrderHom 0 = 0}
    {i : Fin (a.len + 1)} (hi : θ.toOrderHom i = 0) : (clampTop θ h).toOrderHom i = i :=
  if_pos hi

/-- The clamp lands before the cut. -/
theorem toOrderHom_clampTop {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) (h : θ.toOrderHom 0 = 0)
    (i : Fin (a.len + 1)) : θ.toOrderHom ((clampTop θ h).toOrderHom i) = 0 := by
  by_cases hi : θ.toOrderHom i = 0
  · exact (congrArg θ.toOrderHom (if_pos hi)).trans hi
  · exact (congrArg θ.toOrderHom (if_neg hi)).trans (toOrderHom_lastFront θ h)

/-- Moving, at a multi-index, the vertices of the first index after a cut to the last one
before it. -/
def clampFirst {b : MultiSimplex (n + 1)} (θ : b 0 ⟶ ⦋1⦌) (h : HasFront θ) : b ⟶ b :=
  indexHom (clampTop θ h) fun j => 𝟙 (b j.succ)

/-- The cut as a map to the shifted index. -/
def cutFirst {b : MultiSimplex (n + 1)} (θ : b 0 ⟶ ⦋1⦌) : b ⟶ shiftFirst.obj b :=
  frontFirst b ≫ pushFirst θ

/-- The cut in the first direction keeps the vertices before it and sends the others to the top. -/
theorem cutFirst_zero_apply {b : MultiSimplex (n + 1)} (θ : b 0 ⟶ ⦋1⦌) (i : Fin ((b 0).len + 1)) :
    (cutFirst θ 0).toOrderHom i =
      if θ.toOrderHom i = 0 then i.castSucc else Fin.last ((b 0).len + 1) :=
  shiftTopPush_castSucc θ i

/-- A cut has a front when its pullback along an operator has one. -/
theorem hasFront_of_comp {b b' : MultiSimplex (n + 1)} (f : b' ⟶ b) (θ : b 0 ⟶ ⦋1⦌)
    (h : HasFront (f 0 ≫ θ)) : HasFront θ :=
  le_antisymm ((θ.toOrderHom.monotone (Fin.zero_le ((f 0).toOrderHom 0))).trans_eq h)
    (Fin.zero_le _)

/-- The clamps commute with the operators. -/
theorem clampFirst_comp {b b' : MultiSimplex (n + 1)} (f : b' ⟶ b) (θ : b 0 ⟶ ⦋1⦌)
    (h : HasFront (f 0 ≫ θ)) (h' : HasFront θ) :
    (clampFirst (f 0 ≫ θ) h ≫ f) ≫ clampFirst θ h' = clampFirst (f 0 ≫ θ) h ≫ f := by
  funext j
  induction j using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      clampTop_of_zero (toOrderHom_clampTop (f 0 ≫ θ) h i)))
  | succ j =>
    change (𝟙 (b' j.succ) ≫ f j.succ) ≫ 𝟙 (b j.succ) = 𝟙 (b' j.succ) ≫ f j.succ
    simp

/-- A clamp is idempotent. -/
theorem clampFirst_idem {b : MultiSimplex (n + 1)} (θ : b 0 ⟶ ⦋1⦌) (h : HasFront θ) :
    clampFirst θ h ≫ clampFirst θ h = clampFirst θ h := by
  funext j
  induction j using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      clampTop_of_zero (toOrderHom_clampTop θ h i)))
  | succ j => exact Category.comp_id (𝟙 (b j.succ))

/-- The clamp of the cut after every vertex is the identity. -/
theorem clampFirst_const {b : MultiSimplex (n + 1)}
    (h : HasFront (SimplexCategory.const (b 0) ⦋1⦌ 0)) :
    clampFirst (SimplexCategory.const (b 0) ⦋1⦌ 0) h = 𝟙 b := by
  funext j
  induction j using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      clampTop_of_zero rfl))
  | succ j => rfl

/-- The cut absorbs the shifted clamp. -/
theorem cutFirst_shift_clampFirst {b : MultiSimplex (n + 1)} (θ : b 0 ⟶ ⦋1⦌) (h : HasFront θ) :
    cutFirst θ ≫ shiftFirst.map (clampFirst θ h) = cutFirst θ := by
  funext j
  induction j using Fin.cases with
  | zero =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    change (shiftTop.map (clampTop θ h)).toOrderHom ((cutFirst θ 0).toOrderHom i) =
      (cutFirst θ 0).toOrderHom i
    refine (congrArg _ (cutFirst_zero_apply θ i)).trans (Eq.trans ?_ (cutFirst_zero_apply θ i).symm)
    by_cases hi : θ.toOrderHom i = 0
    · exact ((congrArg _ (if_pos hi)).trans (shiftTop_map_castSucc _ i)).trans
        ((congrArg Fin.castSucc (clampTop_of_zero hi)).trans (if_pos hi).symm)
    · exact ((congrArg _ (if_neg hi)).trans (shiftTop_map_last _)).trans (if_neg hi).symm
  | succ j => exact Category.comp_id ((cutFirst θ) j.succ)

/-- The cuts are natural in the operators. -/
theorem cutFirst_naturality {b b' : MultiSimplex (n + 1)} (f : b' ⟶ b) (θ : b 0 ⟶ ⦋1⦌) :
    f ≫ cutFirst θ = cutFirst (f 0 ≫ θ) ≫ shiftFirst.map f := by
  rw [cutFirst, cutFirst, ← Category.assoc, frontFirst_naturality, Category.assoc,
    shiftFirst_map_comp_push, Category.assoc]

variable (X : MultiSimplicialSpace.{u} (n + 1))

/-- The simplices of a cone: a cut with a simplex degenerate after it. -/
@[ext]
structure ConeSimplex (b : (MultiSimplex (n + 1))ᵒᵖ) (m : SimplexCategoryᵒᵖ) : Type u where
  /-- The cut. -/
  cut : b.unop 0 ⟶ ⦋1⦌
  /-- The part in the diagram. -/
  front : HasFront cut → (X.obj b).obj m
  /-- It is degenerate after the cut. -/
  degenerate : ∀ h, act X (clampFirst cut h) (front h) = front h

variable {X}

/-- Equal simplices of the cone have equal fronts. -/
theorem ConeSimplex.front_congr {b : (MultiSimplex (n + 1))ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    {s t : ConeSimplex X b m} (e : s = t) (h : HasFront s.cut) :
    s.front h = t.front (e ▸ h) := by
  subst e
  rfl

/-- Cones simplices with the same cut and the same parts are equal. -/
theorem ConeSimplex.ext' {b : (MultiSimplex (n + 1))ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    {s t : ConeSimplex X b m} (hc : s.cut = t.cut)
    (hf : ∀ h, s.front h = t.front (hc ▸ h)) : s = t := by
  obtain ⟨c, f, _⟩ := s
  obtain ⟨c', f', _⟩ := t
  obtain rfl : c = c' := hc
  obtain rfl : f = f' := funext hf
  rfl

variable (X)

/-- The cone over a diagram. -/
def cone : MultiSimplicialSpace.{u} (n + 1) where
  obj b :=
    { obj := ConeSimplex X b
      map := fun ψ => ↾fun s => ⟨s.cut, fun h => (X.obj b).map ψ (s.front h), fun h => by
        rw [act_simplexMap, s.degenerate h]⟩
      map_id := fun m => ConcreteCategory.hom_ext _ _ fun s => by
        refine ConeSimplex.ext' ?_ fun h => ?_
        · rfl
        · exact ConcreteCategory.congr_hom ((X.obj b).map_id m) _
      map_comp := fun ψ ψ' => ConcreteCategory.hom_ext _ _ fun s => by
        refine ConeSimplex.ext' ?_ fun h => ?_
        · rfl
        · exact ConcreteCategory.congr_hom ((X.obj b).map_comp ψ ψ') _ }
  map {b b'} f :=
    { app := fun m => ↾fun s => ⟨f.unop 0 ≫ s.cut,
        fun h => act X (clampFirst (f.unop 0 ≫ s.cut) h ≫ f.unop)
          (s.front (hasFront_of_comp f.unop s.cut h)),
        fun h => (act_comp X _ _ _).trans (congrArg (fun t => act X t _)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.unop) (clampFirst_idem _ h))))⟩
      naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun s => by
        refine ConeSimplex.ext' ?_ fun h => ?_
        · rfl
        · exact act_simplexMap X _ ψ _ }
  map_id b := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      ConeSimplex.ext' (Category.id_comp _) fun h => ?_
    change act X (clampFirst (𝟙 (b.unop 0) ≫ s.cut) h ≫ 𝟙 b.unop) _ = s.front _
    have key : ∀ (c : b.unop 0 ⟶ ⦋1⦌) (e : c = s.cut) (h₁ : HasFront c) (h₂ : HasFront s.cut),
        act X (clampFirst c h₁ ≫ 𝟙 b.unop) (s.front h₂) = s.front h₂ := by
      rintro c rfl h₁ h₂
      rw [Category.comp_id]
      exact s.degenerate h₂
    exact key _ (Category.id_comp _) h _
  map_comp {b b' b''} f g := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      ConeSimplex.ext' (Category.assoc _ _ _) fun h => ?_
    have key : ∀ (c : b''.unop 0 ⟶ ⦋1⦌) (e : c = g.unop 0 ≫ f.unop 0 ≫ s.cut) (h₁ : HasFront c)
        (h₂ : HasFront (g.unop 0 ≫ f.unop 0 ≫ s.cut)) (h₃ : HasFront (f.unop 0 ≫ s.cut))
        (h₄ : HasFront s.cut),
        act X (clampFirst c h₁ ≫ g.unop ≫ f.unop) (s.front h₄) =
          act X (clampFirst _ h₂ ≫ g.unop)
            (act X (clampFirst _ h₃ ≫ f.unop) (s.front h₄)) := by
      rintro c rfl h₁ h₂ h₃ h₄
      rw [act_comp]
      refine congrArg (fun t => act X t _) ?_
      rw [← Category.assoc (clampFirst _ h₂ ≫ g.unop), clampFirst_comp g.unop _ h₂ h₃,
        Category.assoc]
    exact key _ (Category.assoc _ _ _) h _ _ _

/-- The diagram inside its cone. -/
def coneBase : X ⟶ cone X where
  app b :=
    { app := fun m => ↾fun x => ⟨SimplexCategory.const _ _ 0, fun _ => x, fun h =>
        (congrArg (fun t => act X t x) (clampFirst_const h)).trans (act_id X x)⟩
      naturality := fun _ _ _ => rfl }
  naturality b b' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => by
    refine ConeSimplex.ext' (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
      fun h => ?_
    change (X.map f).app m x =
      act X (clampFirst (f.unop 0 ≫ SimplexCategory.const _ _ 0) _ ≫ f.unop) x
    have key : ∀ (c : b'.unop 0 ⟶ ⦋1⦌) (_ : c = SimplexCategory.const _ _ 0) (h₁ : HasFront c),
        act X f.unop x = act X (clampFirst c h₁ ≫ f.unop) x := by
      rintro c rfl h₁
      rw [clampFirst_const, Category.id_comp]
    exact key _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))) _

variable {X}

/-- The map of cones induced by a map of diagrams. -/
def coneMap {X' : MultiSimplicialSpace.{u} (n + 1)} (i : X ⟶ X') : cone X ⟶ cone X' where
  app b :=
    { app := fun m => ↾fun s => ⟨s.cut, fun h => (i.app b).app m (s.front h), fun h => by
        refine Eq.trans ?_ (congrArg ((i.app b).app m) (s.degenerate h))
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (i.naturality (clampFirst s.cut h).op) m) (s.front h)).symm⟩
      naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun s => by
        refine ConeSimplex.ext' ?_ fun h => ?_
        · rfl
        · exact NatTrans.naturality_apply (i.app b) ψ _ }
  naturality b b' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => by
    refine ConeSimplex.ext' ?_ fun h => ?_
    · rfl
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality
        (clampFirst (f.unop 0 ≫ s.cut) h ≫ f.unop).op) m) _

/-- The inclusions of the bases are natural in the presheaf. -/
theorem coneBase_naturality {X' : MultiSimplicialSpace.{u} (n + 1)} (i : X ⟶ X') :
    coneBase X ≫ coneMap i = i ≫ coneBase X' :=
  rfl

variable {B : MultiSimplicialSpace.{u} (n + 1)} {y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}

/-- The cut lands on the new vertex when it has no front. -/
theorem landsOnTop_cutFirst {b : MultiSimplex (n + 1)} {θ : b 0 ⟶ ⦋1⦌} (h : ¬ HasFront θ) :
    LandsOnTop (cutFirst θ) := fun i => by
  refine (cutFirst_zero_apply θ i).trans (if_neg fun hi => h ?_)
  exact le_antisymm ((θ.toOrderHom.monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)

/-- The map out of the cone given by a map to a slice. -/
def coneDesc (u : X ⟶ slice B y) : cone X ⟶ B where
  app b :=
    { app := fun m => ↾fun s => if h : HasFront s.cut then
        act B (cutFirst s.cut) ((u.app b).app m (s.front h)).1 else degenerateAt B y b m
      naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun s => by
        change (if h : HasFront s.cut then
            act B (cutFirst s.cut) ((u.app b).app m' ((X.obj b).map ψ (s.front h))).1
          else degenerateAt B y b m') = (B.obj b).map ψ (if h : HasFront s.cut then
            act B (cutFirst s.cut) ((u.app b).app m (s.front h)).1 else degenerateAt B y b m)
        split_ifs with h
        · rw [← act_simplexMap]
          exact congrArg (act B (cutFirst s.cut))
            (congrArg Subtype.val (NatTrans.naturality_apply (u.app b) ψ (s.front h)))
        · exact (degenerateAt_simplexMap B y b ψ).symm }
  naturality b b' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => by
    change (if h : HasFront (f.unop 0 ≫ s.cut) then
        act B (cutFirst (f.unop 0 ≫ s.cut)) ((u.app b').app m
          (act X (clampFirst (f.unop 0 ≫ s.cut) h ≫ f.unop)
            (s.front (hasFront_of_comp f.unop s.cut h)))).1
      else degenerateAt B y b' m) = (B.map f).app m (if h : HasFront s.cut then
        act B (cutFirst s.cut) ((u.app b).app m (s.front h)).1 else degenerateAt B y b m)
    by_cases h : HasFront (f.unop 0 ≫ s.cut)
    · rw [dif_pos h, dif_pos (hasFront_of_comp f.unop s.cut h)]
      refine (congrArg (fun t : ((slice B y).obj b').obj m => act B _ t.1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (u.naturality (clampFirst (f.unop 0 ≫ s.cut) h ≫ f.unop).op) m) _)).trans ?_
      refine (act_comp B _ _ _).trans (Eq.trans ?_ (act_comp B (cutFirst s.cut) f.unop _).symm)
      refine congrArg (fun t => act B t _) ?_
      exact (congrArg (cutFirst (f.unop 0 ≫ s.cut) ≫ ·) (shiftFirst.map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ shiftFirst.map f.unop) (cutFirst_shift_clampFirst _ h)).trans
            (cutFirst_naturality f.unop s.cut).symm))
    · rw [dif_neg h]
      by_cases h' : HasFront s.cut
      · rw [dif_pos h']
        refine Eq.trans ?_ (act_comp B (cutFirst s.cut) f.unop _).symm
        rw [cutFirst_naturality f.unop s.cut]
        refine (((u.app b).app m (s.front h')).2 _ _ ?_).symm
        exact (landsOnTop_cutFirst h).comp_map f.unop
      · rw [dif_neg h', degenerateAt_map]

/-- The map out of a cone restricts on the base to the projection of the slice. -/
theorem coneBase_coneDesc (u : X ⟶ slice B y) :
    coneBase X ≫ coneDesc u = u ≫ sliceProj B y := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun x => ?_)
  have hc : HasFront (SimplexCategory.const (b.unop 0) ⦋1⦌ 0) := rfl
  change (if h : HasFront (SimplexCategory.const (b.unop 0) ⦋1⦌ 0) then
      act B (cutFirst (SimplexCategory.const (b.unop 0) ⦋1⦌ 0)) ((u.app b).app m x).1
    else degenerateAt B y b m) = act B (frontFirst b.unop) ((u.app b).app m x).1
  rw [dif_pos hc]
  refine congrArg (fun t => act B t ((u.app b).app m x).1) (funext fun j => ?_)
  induction j using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      (cutFirst_zero_apply (SimplexCategory.const (b.unop 0) ⦋1⦌ 0) i).trans (if_pos rfl)))
  | succ j => exact Category.comp_id (frontFirst b.unop j.succ)

end HigherFusion.Condensation
