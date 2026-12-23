import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceExtension
import Canon.Lemmas.HigherFusion.Condensation.EnrichedNerve

/-!
# The simplex of a chain of maps of slices

A chain of maps over `B` between slices at objects `y₀, …, yₐ` gives a simplex of `B` with these
vertices: start at `y₀` and apply each map to the simplex already built, extended by repeating
its last vertex. Since the maps are natural and lie over `B`, the construction is natural in the
operators of the first index.

## Main definitions

* `HigherFusion.Condensation.chainSimplex`

## Main results

* `HigherFusion.Condensation.chainSimplex_restrict`: naturality in the first index.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {ι : Type u}
  (y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)

/-- The slices at a family of objects, over the base. -/
abbrev slices (i : ι) : Over B :=
  Over.mk (sliceProj B (y i))

variable {y} {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}

/-- The index with first entry `⦋a⦌` and later entries `k`. -/
abbrev consIndex (a : ℕ) (k : (MultiSimplex n)ᵒᵖ) : MultiSimplex (n + 1) :=
  (consFunctor n).obj (⦋a⦌, k.unop)

/-- A map of first indices, the later ones being fixed. -/
def consMap {a a' : ℕ} (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (k : (MultiSimplex n)ᵒᵖ) :
    consIndex a' k ⟶ consIndex a k :=
  indexHom θ fun j => 𝟙 (k.unop j)

/-- The new last vertex as a first index one higher. -/
def consShift (a : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    consIndex (a + 1) k ⟶ shiftFirst.obj (consIndex a k) :=
  indexHom (𝟙 (⦋a + 1⦌ : SimplexCategory)) fun j => 𝟙 (k.unop j)

/-- The inclusion of the first vertices. -/
def inclFront {q a : ℕ} (hq : q ≤ a) : (⦋q⦌ : SimplexCategory) ⟶ ⦋a⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.castLE (Nat.succ_le_succ hq), fun _ _ h => h⟩

/-- The first vertices and the last one. -/
def frontAndLast {q a : ℕ} (hq : q ≤ a) (k : (MultiSimplex n)ᵒᵖ) :
    shiftFirst.obj (consIndex q k) ⟶ consIndex a k :=
  Fin.cases (extendTop (inclFront hq).toOrderHom) fun j => 𝟙 (k.unop j)

/-- The point of the shape over an index with later entries `k`. -/
def shapePoint (a : ℕ) (k : (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex a k))).obj l :=
  ((⟨(show consIndex a k ⟶ (zeroFirst n).obj k.unop from
      indexHom (SimplexCategory.const _ _ 0) fun j => 𝟙 (k.unop j)).op⟩, mapSpace.idSimplex l) :
    ULift.{u} (op ((zeroFirst n).obj k.unop) ⟶ op (consIndex a k)) ×
      (SSet.stdSimplex.{u}.obj l.unop).obj l)

/-- The operators in the first direction keep the point of a shape. -/
theorem map_shapePoint {a a' : ℕ} (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (k : (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    (((levelShape.{u} n).obj (k.unop, l.unop)).map (consMap θ k).op).app l (shapePoint a k l) =
      shapePoint a' k l := by
  refine Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j => ?_))) rfl
  induction j using Fin.cases with
  | zero => exact Subsingleton.elim (α := (⦋a'⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
  | succ j => exact Category.id_comp (𝟙 (k.unop j))

/-- The map underlying a morphism of slices at an index and a degree. -/
abbrev underlyingMap {i j : LevelCat (FamilyOver (slices y)) k l} (f : i ⟶ j) :
    slice B (y i) ⊗ (levelShape n).obj (k.unop, l.unop) ⟶ slice B (y j) :=
  f.1

/-- The value of a morphism of slices at the point of the shape. -/
def applyHom {i j : LevelCat (FamilyOver (slices y)) k l} (f : i ⟶ j) {a : ℕ}
    (x : ((slice B (y i)).obj (op (consIndex a k))).obj l) :
    ((slice B (y j)).obj (op (consIndex a k))).obj l :=
  ((underlyingMap f).app _).app l
    ((x, shapePoint a k l) : ((slice B (y i)).obj (op (consIndex a k))).obj l ×
      (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex a k))).obj l)

/-- A composite of morphisms of slices acts by the composite. -/
theorem applyHom_comp {i j j' : LevelCat (FamilyOver (slices y)) k l} (f : i ⟶ j) (g : j ⟶ j')
    {a : ℕ} (x : ((slice B (y i)).obj (op (consIndex a k))).obj l) :
    applyHom (f ≫ g) x = applyHom g (applyHom f x) :=
  rfl

/-- The action of a morphism of slices keeps the projection to the base. -/
theorem sliceProj_applyHom {i j : LevelCat (FamilyOver (slices y)) k l} (f : i ⟶ j) {a : ℕ}
    (x : ((slice B (y i)).obj (op (consIndex a k))).obj l) :
    ((sliceProj B (y j)).app _).app l (applyHom f x) = ((sliceProj B (y i)).app _).app l x :=
  congrArg (fun t => (t.app (op (consIndex a k))).app l
    ((x, shapePoint a k l) : ((slice B (y i)).obj (op (consIndex a k))).obj l ×
      (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex a k))).obj l)) f.2

/-- The action of a morphism of slices commutes with the operators in the first direction. -/
theorem applyHom_map {i j : LevelCat (FamilyOver (slices y)) k l} (f : i ⟶ j) {a a' : ℕ}
    (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (x : ((slice B (y i)).obj (op (consIndex a k))).obj l) :
    applyHom f (((slice B (y i)).map (consMap θ k).op).app l x) =
      ((slice B (y j)).map (consMap θ k).op).app l (applyHom f x) := by
  have h := NatTrans.congr_app ((underlyingMap f).naturality (consMap θ k).op) l
  refine Eq.trans ?_ (ConcreteCategory.congr_hom h ((x, shapePoint a k l) :
    ((slice B (y i)).obj (op (consIndex a k))).obj l ×
      (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex a k))).obj l))
  exact congrArg (((underlyingMap f).app _).app l) (Prod.ext rfl (map_shapePoint θ k l).symm)

/-- The shift of a simplex of a slice has the base object on top. -/
theorem topAt_consShift {j : ι} {a : ℕ}
    (x : ((slice B (y j)).obj (op (consIndex a k))).obj l) :
    TopAt B (y j) (act B (consShift a k) x.1) := fun c g hg => by
  rw [act_comp]
  exact x.2 c _ fun i => hg i

variable (B) in
/-- The simplex of a chain of maps of slices, with its last vertex. -/
def chainSimplex (k : (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ) : ∀ (a : ℕ)
    (s : ComposableArrows (LevelCat (FamilyOver (slices y)) k l) a),
    {u : (B.obj (op (consIndex a k))).obj l // TopAt B (y (s.obj (Fin.last a))) u}
  | 0, s => ⟨degenerateAt B (y (s.obj (Fin.last 0))) _ l, topAt_degenerateAt B _ _ l⟩
  | a + 1, s =>
    let s' := s.whiskerLeft (inclFront (Nat.le_succ a)).toOrderHom.monotone.functor
    ⟨act B (consShift a k) (applyHom
        (s.map (homOfLE (Fin.le_last ((inclFront (Nat.le_succ a)).toOrderHom (Fin.last a)))))
        (extend (chainSimplex k l a s').1 (chainSimplex k l a s').2)).1,
      topAt_consShift _⟩

/-- The simplex of a restricted chain. -/
abbrev restrictedSimplex {a a' : ℕ}
    (s : ComposableArrows (LevelCat (FamilyOver (slices y)) k l) a)
    (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) :
    {u : (B.obj (op (consIndex a' k))).obj l //
      TopAt B (y (s.obj (θ.toOrderHom (Fin.last a')))) u} :=
  chainSimplex B k l a' (s.whiskerLeft θ.toOrderHom.monotone.functor)

/-- A shifted front face followed by the collapse of the top is the front with the last vertex. -/
theorem shiftFirst_consMap_collapseTop {q a : ℕ} (hq : q ≤ a) :
    shiftFirst.map (consMap (inclFront hq) k) ≫ collapseTop (consIndex a k) =
      frontAndLast hq k := by
  funext j
  induction j using Fin.cases with
  | zero =>
    refine hom_ext_top ?_ fun i => ?_
    · exact ((congrArg _ (shiftTop_map_last (inclFront hq))).trans (extendTop_last _)).trans
        (extendTop_last (inclFront hq).toOrderHom).symm
    · exact ((congrArg _ (shiftTop_map_castSucc (inclFront hq) i)).trans
        (extendTop_castSucc _ _)).trans (extendTop_castSucc (inclFront hq).toOrderHom i).symm
  | succ j => exact Category.id_comp (𝟙 (k.unop j))

/-- A shifted front face factors through the front with the last vertex and the shift. -/
theorem shiftFirst_consMap_consShift {q a : ℕ} (hq : q ≤ a) :
    shiftFirst.map (consMap (inclFront hq) k) =
      frontAndLast (hq.trans (Nat.le_succ a)) k ≫ consShift a k := by
  funext j
  induction j using Fin.cases with
  | zero =>
    refine hom_ext_top ?_ fun i => ?_
    · exact (shiftTop_map_last (inclFront hq)).trans
        (extendTop_last (inclFront (hq.trans (Nat.le_succ a))).toOrderHom).symm
    · exact (shiftTop_map_castSucc (inclFront hq) i).trans
        (extendTop_castSucc (inclFront (hq.trans (Nat.le_succ a))).toOrderHom i).symm
  | succ j => exact (Category.id_comp (𝟙 (k.unop j))).symm

/-- The composite of the maps from a vertex to the last one takes the simplex up to that vertex to
the whole one, with the vertices between left out. -/
theorem applyHom_extend_chainSimplex : ∀ (a : ℕ)
    (s : ComposableArrows (LevelCat (FamilyOver (slices y)) k l) a) (q : ℕ) (hq : q ≤ a),
    (applyHom (s.map (homOfLE (Fin.le_last ((inclFront hq).toOrderHom (Fin.last q)))))
      (extend (restrictedSimplex s (inclFront hq)).1 (restrictedSimplex s (inclFront hq)).2)).1 =
      act B (frontAndLast hq k) (chainSimplex B k l a s).1 := by
  intro a
  induction a with
  | zero =>
    intro s q hq
    obtain rfl : q = 0 := Nat.le_zero.1 hq
    exact congrArg (fun t : s.obj (Fin.last 0) ⟶ s.obj (Fin.last 0) =>
      (applyHom t (extend (chainSimplex B k l 0 s).1 (chainSimplex B k l 0 s).2)).1)
      (s.map_id (Fin.last 0))
  | succ a ih =>
    intro s q hq
    rcases hq.eq_or_lt with h | h
    · subst h
      exact congrArg (fun t : s.obj (Fin.last (a + 1)) ⟶ s.obj (Fin.last (a + 1)) =>
        (applyHom t (extend (chainSimplex B k l (a + 1) s).1 (chainSimplex B k l (a + 1) s).2)).1)
        (s.map_id (Fin.last (a + 1)))
    · have hq' : q ≤ a := Nat.lt_succ_iff.1 h
      let s' := s.whiskerLeft (inclFront (Nat.le_succ a)).toOrderHom.monotone.functor
      let v := (inclFront (Nat.le_succ a)).toOrderHom (Fin.last a)
      let w := (inclFront hq).toOrderHom (Fin.last q)
      have hwv : w ≤ v := Fin.le_def.2 hq'
      let f : s.obj w ⟶ s.obj v := s.map (homOfLE hwv)
      let g := s.map (homOfLE (Fin.le_last v))
      have e : s.map (homOfLE (Fin.le_last w)) = f ≫ g :=
        (congrArg s.map (Subsingleton.elim (homOfLE (Fin.le_last w))
          (homOfLE hwv ≫ homOfLE (Fin.le_last v)))).trans (s.map_comp (homOfLE hwv) _)
      refine (congrArg (fun t => (applyHom t (extend (restrictedSimplex s (inclFront hq)).1
        (restrictedSimplex s (inclFront hq)).2)).1) e).trans ?_
      refine (congrArg Subtype.val (applyHom_comp f g _)).trans ?_
      have hx : applyHom f (extend (restrictedSimplex s (inclFront hq)).1
          (restrictedSimplex s (inclFront hq)).2) =
          ((slice B _).map (consMap (inclFront hq') k).op).app l
            (extend (chainSimplex B k l a s').1 (chainSimplex B k l a s').2) := by
        refine Subtype.ext ((ih s' q hq').trans ?_)
        refine Eq.trans ?_ (act_comp B _ _ _).symm
        exact congrArg (fun t => act B t (chainSimplex B k l a s').1)
          (shiftFirst_consMap_collapseTop hq').symm
      refine (congrArg (fun t => (applyHom g t).1) hx).trans ?_
      refine (congrArg Subtype.val (applyHom_map g (inclFront hq')
        (extend (chainSimplex B k l a s').1 (chainSimplex B k l a s').2))).trans ?_
      refine (congrArg (fun t => act B t _) (shiftFirst_consMap_consShift hq')).trans ?_
      exact (act_comp B (consShift a k) (frontAndLast hq k) _).symm

/-- The simplex of the first part of a chain is the front face. -/
theorem chainSimplex_inclFront {q a : ℕ} (hq : q ≤ a)
    (s : ComposableArrows (LevelCat (FamilyOver (slices y)) k l) a) :
    (restrictedSimplex s (inclFront hq)).1 =
      act B (consMap (inclFront hq) k) (chainSimplex B k l a s).1 := by
  refine Eq.trans ?_ ((congrArg (act B (frontFirst (consIndex q k)))
    (applyHom_extend_chainSimplex a s q hq)).trans ((act_comp B _ _ _).trans
      (congrArg (fun t => act B t (chainSimplex B k l a s).1) ?_)))
  · exact ((sliceProj_applyHom _ _).trans
      (sliceProj_extend _ (restrictedSimplex s (inclFront hq)).2)).symm
  · funext j
    induction j using Fin.cases with
    | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
        extendTop_castSucc (inclFront hq).toOrderHom i))
    | succ j => exact Category.id_comp (𝟙 (k.unop j))

/-- **The simplex of a chain is natural in the first index.** -/
theorem chainSimplex_restrict : ∀ (a' : ℕ) {a : ℕ}
    (s : ComposableArrows (LevelCat (FamilyOver (slices y)) k l) a)
    (θ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌),
    (restrictedSimplex s θ).1 = act B (consMap θ k) (chainSimplex B k l a s).1 := by
  intro a'
  induction a' with
  | zero =>
    intro a s θ
    let q := θ.toOrderHom (Fin.last 0)
    have hq : (q : ℕ) ≤ a := Nat.lt_succ_iff.1 q.isLt
    let c : (⦋0⦌ : SimplexCategory) ⟶ ⦋(q : ℕ)⦌ := SimplexCategory.const _ _ (Fin.last _)
    refine Eq.trans ((restrictedSimplex s (inclFront hq)).2.act_of_isOnTop (consMap c k)
      fun _ => rfl).symm ?_
    rw [chainSimplex_inclFront hq s, act_comp]
    refine congrArg (fun t => act B t (chainSimplex B k l a s).1) (funext fun j => ?_)
    induction j using Fin.cases with
    | zero =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      obtain rfl : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      rfl
    | succ j => exact Category.id_comp (𝟙 (k.unop j))
  | succ a' ih =>
    intro a s θ
    let front := inclFront (Nat.le_succ a')
    let q := θ.toOrderHom (front.toOrderHom (Fin.last a'))
    let p := θ.toOrderHom (Fin.last (a' + 1))
    have hqp : (q : ℕ) ≤ p := θ.toOrderHom.monotone (Fin.le_last _)
    have hp : (p : ℕ) ≤ a := Nat.lt_succ_iff.1 p.isLt
    have hq : (q : ℕ) ≤ a := hqp.trans hp
    let θ' : (⦋a'⦌ : SimplexCategory) ⟶ ⦋(q : ℕ)⦌ := SimplexCategory.Hom.mk
      ⟨fun i => ⟨θ.toOrderHom (front.toOrderHom i), Nat.lt_succ_of_le
        (θ.toOrderHom.monotone (front.toOrderHom.monotone (Fin.le_last i)))⟩,
        fun i j h => θ.toOrderHom.monotone (front.toOrderHom.monotone h)⟩
    have ht : PreservesTop (consMap θ' k) := Fin.ext rfl
    let f := s.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last (front.toOrderHom (Fin.last a')))))
    let σq := restrictedSimplex s (inclFront hq)
    have hx : extend (restrictedSimplex s (front ≫ θ)).1 (restrictedSimplex s (front ≫ θ)).2 =
        ((slice B (y (s.obj q))).map (consMap θ' k).op).app l (extend σq.1 σq.2) :=
      (extend_congr (ih (s.whiskerLeft (inclFront hq).toOrderHom.monotone.functor) θ') _).trans
        (extend_act σq.1 σq.2 ht)
    change act B (consShift a' k) (applyHom f (extend (restrictedSimplex s (front ≫ θ)).1
      (restrictedSimplex s (front ≫ θ)).2)).1 = _
    refine (congrArg (fun t => act B (consShift a' k) (applyHom f t).1) hx).trans ?_
    refine (congrArg (fun t => act B (consShift a' k) t)
      (congrArg Subtype.val (applyHom_map f θ' (extend σq.1 σq.2)))).trans ?_
    let sp := s.whiskerLeft (inclFront hp).toOrderHom.monotone.functor
    have key : (applyHom f (extend σq.1 σq.2)).1 =
        act B (frontAndLast hqp k) (chainSimplex B k l p sp).1 :=
      applyHom_extend_chainSimplex p sp q hqp
    change act B (consShift a' k) (act B (shiftFirst.map (consMap θ' k))
      (applyHom f (extend σq.1 σq.2)).1) = _
    rw [key, chainSimplex_inclFront hp s, act_comp, act_comp, act_comp]
    refine congrArg (fun t => act B t (chainSimplex B k l a s).1) (funext fun j => ?_)
    induction j using Fin.cases with
    | zero =>
      refine hom_ext_top ?_ fun i => ?_
      · exact Fin.ext (congrArg Fin.val ((congrArg (extendTop (inclFront hqp).toOrderHom).toOrderHom
          (shiftTop_map_last θ')).trans (extendTop_last _)) :)
      · exact Fin.ext (congrArg Fin.val ((congrArg (extendTop (inclFront hqp).toOrderHom).toOrderHom
          (shiftTop_map_castSucc θ' i)).trans (extendTop_castSucc _ _)) :)
    | succ j =>
      change 𝟙 (k.unop j) ≫ 𝟙 (k.unop j) ≫ 𝟙 (k.unop j) ≫ 𝟙 (k.unop j) = 𝟙 (k.unop j)
      simp

end HigherFusion.Condensation
