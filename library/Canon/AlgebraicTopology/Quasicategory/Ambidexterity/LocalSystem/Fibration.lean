import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem

/-!
# The ∞-category of local systems

For an ∞-category `C`, the ∞-category `SSet.LocalSystemCat C` of local systems with values in `C`
on the spaces of the universe below that of `C`, and its projection `SSet.LocalSystemCat.proj C` to
the ∞-category `SSet.kanComplexNerve` of these spaces: the slice over `C` of the homotopy coherent
nerve of simplicial sets, pulled back to spaces.
-/

universe v w u

open CategoryTheory Simplicial SimplicialCategory Opposite EnrichedCategory MonoidalCategory

namespace SSet

/-- The monotone map `[m + 1] ⟶ [n + 1]` that extends `θ : [m] ⟶ [n]` by the last element. -/
def succLast {m n : SimplexCategory} (θ : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last _) fun i => (θ.toOrderHom i).castSucc
      monotone' := fun i j hij => by
        induction j using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j))
          | cast i =>
            simp only [Fin.lastCases_castSucc]
            exact Fin.castSucc_le_castSucc_iff.2
              (θ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 hij)) }

/-- `succLast θ` sends the last element to the last element. -/
theorem succLast_last {m n : SimplexCategory} (θ : m ⟶ n) :
    (succLast θ).toOrderHom (Fin.last (m.len + 1)) = Fin.last (n.len + 1) :=
  Fin.lastCases_last (n := m.len + 1) (motive := fun _ => Fin (n.len + 2))

/-- Away from the last element, `succLast θ` is `θ`. -/
theorem succLast_castSucc {m n : SimplexCategory} (θ : m ⟶ n) (i : Fin (m.len + 1)) :
    (succLast θ).toOrderHom i.castSucc = (θ.toOrderHom i).castSucc :=
  Fin.lastCases_castSucc (n := m.len + 1) (motive := fun _ => Fin (n.len + 2)) i

/-- Omitting the last element commutes with `succLast`. -/
theorem δ_last_comp_succLast {m n : SimplexCategory} (θ : m ⟶ n) :
    SimplexCategory.δ (Fin.last (m.len + 1)) ≫ succLast θ =
      θ ≫ SimplexCategory.δ (Fin.last (n.len + 1)) := by
  ext i : 3
  change (succLast θ).toOrderHom ((Fin.last _).succAbove i) =
    (Fin.last _).succAbove (θ.toOrderHom i)
  rw [Fin.succAbove_last, Fin.succAbove_last, succLast_castSucc]

namespace LocalSystemCat

/-- The Kan complexes of the universe `u` and, as `none`, the ∞-category `C`, as simplicial sets of
the universe of `C`. -/
def value (C : QCat.{u + 1}) :
    Option (ObjectProperty.FullSubcategory fun X : SSet.{u} => KanComplex X) → SSet.{u + 1}
  | some X => uliftFunctor.{u + 1}.obj X.obj
  | none => C.obj

/-- The Kan complexes of the universe `u` and the ∞-category `C`, as objects of one category of
simplicial sets. -/
def Spaces (C : QCat.{u + 1}) : Type (u + 1) :=
  InducedCategory SSet.{u + 1} (value C)

/-- The maps between two objects are the maps of simplicial sets. -/
instance (C : QCat.{u + 1}) : Category (Spaces C) :=
  inferInstanceAs (Category (InducedCategory SSet.{u + 1} (value C)))

/-- The mapping objects are the internal homs of simplicial sets. -/
noncomputable instance (C : QCat.{u + 1}) : SimplicialCategory (Spaces C) where
  Hom X Y := sHom (value C X) (value C Y)
  id X := eId SSet (value C X)
  comp X Y Z := eComp SSet (value C X) (value C Y) (value C Z)
  id_comp X Y := e_id_comp SSet (value C X) (value C Y)
  comp_id X Y := e_comp_id SSet (value C X) (value C Y)
  assoc X Y Z W := e_assoc SSet (value C X) (value C Y) (value C Z) (value C W)
  homEquiv := InducedCategory.homEquiv.trans (eHomEquiv SSet)
  homEquiv_id X := eHomEquiv_id SSet (value C X)
  homEquiv_comp f g := eHomEquiv_comp SSet f.hom g.hom

/-- A simplex of the internal hom of two simplicial sets, in the next universe. -/
def raise {X Y : SSet.{u}} {d : SimplexCategoryᵒᵖ} (f : (sHom X Y).obj d) :
    (sHom (uliftFunctor.{u + 1}.obj X) (uliftFunctor.{u + 1}.obj Y)).obj d where
  app n φ := ↾fun x => ⟨f.app n φ x.down⟩
  naturality ψ φ := by
    ext x
    exact congrArg ULift.up (ConcreteCategory.congr_hom (f.naturality ψ φ) x.down)

/-- The paths in a copy of `[n]` in one universe, as paths in the copy in another. -/
def path {n : ℕ} (i j : Fin n) :
    (SimplicialThickening.mk (ULift.up.{w} i) ⟶ SimplicialThickening.mk (ULift.up.{w} j)) ⥤
      (SimplicialThickening.mk (ULift.up.{v} i) ⟶ SimplicialThickening.mk (ULift.up.{v} j)) where
  obj p :=
    { I := {x | ULift.up x.down ∈ p.I}
      left := p.left
      right := p.right
      left_le := fun k hk => p.left_le ⟨k.down⟩ hk
      le_right := fun k hk => p.le_right ⟨k.down⟩ hk }
  map f := ⟨⟨⟨fun _ hx => f.1.1.1 hx⟩⟩⟩

/-- Functors to a category of paths are equal if they have the same values. -/
theorem path_ext {J : Type v} [LinearOrder J] {i j : SimplicialThickening J} {K : Type w}
    [Category K] {F G : K ⥤ (i ⟶ j)} (h : ∀ k, (F.obj k).I = (G.obj k).I) : F = G :=
  CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext (h k)) fun _ _ _ =>
    InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- The inclusion of the ∞-category of spaces in the coherent nerve of `Spaces C`. -/
noncomputable def inclusion (C : QCat.{u + 1}) :
    kanComplexNerve.{u} ⟶ SimplicialNerve (Spaces C) where
  app n := ↾fun s =>
    { obj := fun i => some (EnrichedFunctor.obj s ⟨⟨i.as.down⟩⟩)
      map := fun i j =>
        { app := fun d => ↾fun c => raise
            ((EnrichedFunctor.map s ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩).app d (c ⋙ path _ _))
          naturality := fun d d' θ => by
            ext c
            exact congrArg raise (NatTrans.naturality_apply
              (EnrichedFunctor.map s ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩) θ (c ⋙ path _ _)) }
      map_id := fun i => by
        ext d ⟨⟩
        refine (congrArg (fun c => raise
          ((EnrichedFunctor.map s ⟨⟨i.as.down⟩⟩ ⟨⟨i.as.down⟩⟩).app d c))
            (path_ext fun k => ?_ : _ = (eId SSet _).app d PUnit.unit)).trans ?_
        · exact Set.ext fun _ => ULift.up_inj.trans ULift.up_inj.symm
        · exact congrArg (fun f : 𝟙_ SSet ⟶ _ => raise (f.app d PUnit.unit))
            (EnrichedFunctor.map_id s ⟨⟨i.as.down⟩⟩)
      map_comp := fun i j k => by
        ext d ⟨c, c'⟩
        exact congrArg (fun f => raise (f.app d (c ⋙ path _ _, c' ⋙ path _ _)))
          (EnrichedFunctor.map_comp s ⟨⟨i.as.down⟩⟩ ⟨⟨j.as.down⟩⟩ ⟨⟨k.as.down⟩⟩) }
  naturality n m θ := by
    ext s
    refine EnrichedFunctor.ext SSet (fun _ => rfl) fun i j => ?_
    refine (Category.comp_id _).trans ?_
    ext d c
    refine congrArg (fun c => raise ((EnrichedFunctor.map s _ _).app d c)) (path_ext fun k => ?_)
    exact Set.ext fun x =>
      ⟨fun ⟨y, hy, h⟩ => ⟨⟨y.down⟩, hy, ULift.ext _ _ (congrArg (fun z => z.down) h)⟩,
        fun ⟨y, hy, h⟩ => ⟨⟨y.down⟩, hy, ULift.ext _ _ (congrArg (fun z => z.down) h)⟩⟩

/-- The simplices of `LocSys(C)`, in the model of `SSet.LocalSystemCat`: a simplex of spaces, and a
simplex of one dimension more of the coherent nerve of `Spaces C` with this last face and the last
vertex `C`.

See more: hopkins-lurie-ambidexterity p.103 -/
@[ext]
structure Simplex (C : QCat.{u + 1}) (n : SimplexCategoryᵒᵖ) where
  /-- The simplex of spaces. -/
  base : kanComplexNerve.{u}.obj n
  /-- The coherent diagram that extends it to `C`. -/
  cone : (SimplicialNerve (Spaces C)) _⦋n.unop.len + 1⦌
  δ_last_cone : (SimplicialNerve (Spaces C)).δ (Fin.last _) cone = (inclusion C).app n base
  obj_last : EnrichedFunctor.obj cone ⟨⟨Fin.last _⟩⟩ = none

end LocalSystemCat

/-- `LocSys(C)`, the ∞-category of local systems with values in an ∞-category `C`: the total
space of the Cartesian fibration over spaces classified by `X ↦ Fun(X, C)`, in the following
model. An `n`-simplex is an `(n + 1)`-simplex of the homotopy coherent nerve of the simplicial
category of simplicial sets, whose mapping objects are the internal homs, with Kan complexes at
the vertices `0, …, n` and `C` at the last vertex. So a vertex is a Kan complex `X` with a map
`L : X ⟶ C`, and an edge from `(X, L)` to `(Y, M)` is a map `f : X ⟶ Y` with an edge from `L` to
`f ≫ M` in `Fun(X, C)`. The projection is `LocalSystemCat.proj`.
See more: standard textbooks
See more: hopkins-lurie-ambidexterity p.103
Convention: the spaces are the Kan complexes of the universe below that of `C`, so that `C` can have colimits indexed by all of them; an ∞-category of their universe is to be lifted first.
Catalogue: ht-con-locsys-c. -/
noncomputable def LocalSystemCat (C : QCat.{u + 1}) : SSet.{u + 1} where
  obj n := LocalSystemCat.Simplex C n
  map {n m} θ := ↾fun x =>
    { base := kanComplexNerve.{u}.map θ x.base
      cone := (SimplicialNerve _).map (succLast θ.unop).op x.cone
      δ_last_cone := by
        rw [NatTrans.naturality_apply, ← x.δ_last_cone]
        change (SimplicialNerve _).map _ ((SimplicialNerve _).map _ x.cone) =
          (SimplicialNerve _).map _ ((SimplicialNerve _).map _ x.cone)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        exact congrArg (fun φ => (SimplicialNerve _).map φ x.cone)
          (congrArg Quiver.Hom.op (δ_last_comp_succLast θ.unop))
      obj_last := by
        change EnrichedFunctor.obj x.cone ⟨⟨(succLast θ.unop).toOrderHom (Fin.last _)⟩⟩ = none
        rw [succLast_last]
        exact x.obj_last }
  map_id n := by
    ext x
    · exact Functor.map_id_apply kanComplexNerve.{u} n x.base
    · change (SimplicialNerve _).map (succLast (𝟙 n.unop)).op x.cone = x.cone
      rw [show succLast (𝟙 n.unop) = 𝟙 _ by
        ext i : 3
        induction i using Fin.lastCases with
        | last => exact (succLast_last (𝟙 n.unop))
        | cast i => exact (succLast_castSucc (𝟙 n.unop) i)]
      simp
  map_comp {n m k} θ φ := by
    ext x
    · exact Functor.map_comp_apply kanComplexNerve.{u} θ φ x.base
    · change (SimplicialNerve _).map (succLast (φ.unop ≫ θ.unop)).op x.cone =
        (SimplicialNerve _).map (succLast φ.unop).op
          ((SimplicialNerve _).map (succLast θ.unop).op x.cone)
      rw [← Functor.map_comp_apply, ← op_comp,
        show succLast (φ.unop ≫ θ.unop) = succLast φ.unop ≫ succLast θ.unop by
          ext i : 3
          induction i using Fin.lastCases with
          | last =>
            refine (succLast_last (φ.unop ≫ θ.unop)).trans ?_
            change _ = (succLast θ.unop).toOrderHom ((succLast φ.unop).toOrderHom (Fin.last _))
            rw [succLast_last, succLast_last]
          | cast i =>
            refine (succLast_castSucc (φ.unop ≫ θ.unop) i).trans ?_
            change _ = (succLast θ.unop).toOrderHom ((succLast φ.unop).toOrderHom i.castSucc)
            rw [succLast_castSucc, succLast_castSucc]
            rfl]

/-- The projection `q : LocSys(C) ⟶ S` to the ∞-category of spaces: it forgets the last vertex
`C` of a simplex, so it sends `(X, L)` to `X`. It is a Cartesian fibration in which pulling back
along `f` is precomposition with `f`.
See more: hopkins-lurie-ambidexterity p.103
See more: hopkins-lurie-ambidexterity p.103 -/
noncomputable def LocalSystemCat.proj (C : QCat.{u + 1}) :
    LocalSystemCat C ⟶ kanComplexNerve.{u} where
  app _ := ↾LocalSystemCat.Simplex.base

end SSet
