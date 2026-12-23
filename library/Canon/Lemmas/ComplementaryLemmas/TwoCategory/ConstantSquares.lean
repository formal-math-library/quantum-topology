import Canon.Lemmas.ComplementaryLemmas.TwoCategory.SquareValues

/-!
# Squares without vertical 1-morphisms

For a simplicial set `X`, the bisimplicial space `(m, n) ↦ X_n` maps to the squares of `X`, read as
a simplicial object without 2-morphisms, and is universal: every map from it to the squares of `T`
comes from a map `X ⟶ T`, which is unique up to homotopy.

## Main results

* `ComplementaryLemmas.TwoCategory.constantSquares_comp_extend`,
  `ComplementaryLemmas.TwoCategory.extend_constantSquares_comp`: the universal property.
* `ComplementaryLemmas.TwoCategory.Homotopic.extend`: homotopic maps correspond to homotopic maps.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.TwoCategory

/-- A simplicial set, read as a simplicial object in simplicial sets without 2-morphisms. -/
abbrev discrete (X : SSet.{u}) : SimplicialObject SSet.{u} := X ⋙ Functor.const SimplexCategoryᵒᵖ

/-- A map out of a discrete simplicial set lands in the core. -/
def liftCore {A : Type u} {Y : SSet.{u}} (f : (Functor.const SimplexCategoryᵒᵖ).obj A ⟶ Y) :
    (Functor.const SimplexCategoryᵒᵖ).obj A ⟶ Y.isoCore :=
  SSet.Subcomplex.lift f (by
    rintro U _ ⟨x, rfl⟩ e
    refine ⟨trivial, ?_⟩
    have h : Y.map e.op (f.app U x) = Y.σ 0 (f.app (op ⦋0⦌) x) :=
      (NatTrans.naturality_apply f e.op x).symm.trans
        (NatTrans.naturality_apply f (SimplexCategory.σ (0 : Fin 1)).op x)
    rw [h]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩)

variable (X : SSet.{u}) {T : SimplicialObject SSet.{u}}

/-- The action of the simplices of `[m] ⊛ [n]` on those of `X` that ignores the rows. -/
noncomputable def rowAction (m n : SimplexCategory) (p : SimplexCategoryᵒᵖ) :
    (discrete X).obj (op n) ⟶ (ihom ((gray.obj (m, n)).obj p)).obj ((discrete X).obj p) :=
  MonoidalClosed.curry { app q := TypeCat.ofHom fun s => X.map s.1.down.col.op s.2 }

theorem rowAction_condition (m n : SimplexCategory) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') :
    rowAction X m n p ≫ eHomWhiskerLeft SSet.{u} _ ((discrete X).map θ) =
      rowAction X m n p' ≫ eHomWhiskerRight SSet.{u} ((gray.obj (m, n)).map θ) _ := by
  rw [eHomWhiskerLeft_eq_ihom_map, ← pre_app_eq_eHomWhiskerRight]
  apply MonoidalClosed.uncurry_injective
  ext q ⟨s, k⟩
  exact (ConcreteCategory.congr_hom (X.map_comp s.down.col.op θ) k).symm

/-- The square in `X` that a simplex of `X` gives: it ignores the rows. -/
noncomputable def rowSquare (m n : SimplexCategory) :
    (discrete X).obj (op n) ⟶ (squares.obj (discrete X)).obj (op m, op n) :=
  liftCore (Limits.end_.lift (fun p => rowAction X m n p) fun _ _ θ => rowAction_condition X m n θ)

theorem rowSquare_squareValue {m n p : SimplexCategory} (s : GraySimplex m n p ⦋0⦌) :
    rowSquare X m n ≫ squareValue (discrete X) s = (discrete X).map s.col.op := by
  have h : Limits.end_.lift (fun p => rowAction X m n p)
      (fun _ _ θ => rowAction_condition X m n θ) ≫
        Enriched.FunctorCategory.enrichedHomπ SSet.{u} (gray.obj (m, n)) (discrete X) (op p) =
      rowAction X m n (op p) := Limits.end_.lift_π _ _ _
  refine (congrArg (fun φ => φ ≫ SSet.evalAt (K := (gray.obj (m, n)).obj (op p)) _ ⟨s⟩) h).trans ?_
  ext q k
  rfl

/-- The map from the bisimplicial space `(m, n) ↦ X_n` to the squares of `X`. -/
noncomputable def constantSquares :
    CategoryTheory.Prod.snd SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ ⋙ discrete X ⟶
      squares.obj (discrete X) where
  app d := rowSquare X d.1.unop d.2.unop
  naturality d d' f := by
    refine squares_hom_ext_discrete X fun p s => ?_
    have h := map_squareValue (discrete X) f.1.unop f.2.unop s
    have h₁ := rowSquare_squareValue X (s.map f.1.unop f.2.unop)
    have h₂ := rowSquare_squareValue X s
    exact ((congrArg ((discrete X).map f.2 ≫ ·) h₂).trans
      ((discrete X).map_comp f.2 s.col.op).symm).trans
        (h₁.symm.trans (congrArg (rowSquare X d.1.unop d.2.unop ≫ ·) h.symm))

variable {X}

/-- The map `X ⟶ T` of a map from `(m, n) ↦ X_n` to the squares of `T`, in a form that also applies
to homotopies. -/
noncomputable def extend (G : SSet.{u} ⥤ SSet.{u})
    (v : CategoryTheory.Prod.snd SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ ⋙ discrete X ⟶
      squares.obj T ⋙ G) :
    discrete X ⟶ T ⋙ G where
  app n := v.app (op ⦋0⦌, n) ≫ G.map (squareValue T (GraySimplex.chain ⦋0⦌ n.unop))
  naturality n n' θ := by
    have h := v.naturality (X := (op ⦋0⦌, n)) (Y := (op ⦋0⦌, n')) (𝟙 _, θ)
    have h₁ := map_squareValue T (𝟙 ⦋0⦌) θ.unop (GraySimplex.chain ⦋0⦌ n'.unop)
    have h₂ := squareValue_map T (GraySimplex.chain ⦋0⦌ n.unop) θ.unop
    have h₃ : (GraySimplex.chain ⦋0⦌ n'.unop).map (𝟙 ⦋0⦌) θ.unop =
        (GraySimplex.chain ⦋0⦌ n.unop).restrict θ.unop :=
      GraySimplex.ext_zero ((Category.id_comp _).trans (Category.comp_id _).symm)
    rw [h₃, ← h₂] at h₁
    have h₄ := congrArg G.map h₁
    rw [G.map_comp, G.map_comp] at h₄
    exact ((congrArg (· ≫ G.map (squareValue T (GraySimplex.chain ⦋0⦌ n'.unop))) h).trans
      (congrArg (v.app (op ⦋0⦌, n) ≫ ·) h₄))

theorem rowSquare_map_squareValue (φ : discrete X ⟶ T) (n : SimplexCategory) :
    rowSquare X ⦋0⦌ n ≫ (squares.map φ).app (op ⦋0⦌, op n) ≫
      squareValue T (GraySimplex.chain ⦋0⦌ n) = φ.app (op n) := by
  rw [squares_map_squareValue, ← Category.assoc, rowSquare_squareValue]
  exact (congrArg (· ≫ φ.app (op n)) ((discrete X).map_id (op n))).trans (Category.id_comp _)

/-- A map from `(m, n) ↦ X_n` to squares is determined by its part without vertical 1-morphisms. -/
theorem hom_ext_constant {E : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    {v w : CategoryTheory.Prod.snd SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ ⋙ discrete X ⟶ E}
    (h : ∀ n, v.app (op ⦋0⦌, n) = w.app (op ⦋0⦌, n)) : v = w := by
  refine NatTrans.ext (funext fun d => ?_)
  obtain ⟨m, n⟩ := d
  have hf (v : CategoryTheory.Prod.snd SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ ⋙ discrete X ⟶ E) :
      v.app (m, n) = v.app (op ⦋0⦌, n) ≫
        E.map (X := (op ⦋0⦌, n)) (Y := (m, n)) ((SimplexCategory.const m.unop ⦋0⦌ 0).op, 𝟙 n) :=
    (congrArg (· ≫ v.app (m, n)) ((discrete X).map_id n)).symm.trans
      (v.naturality (X := (op ⦋0⦌, n)) (Y := (m, n))
        ((SimplexCategory.const m.unop ⦋0⦌ 0).op, 𝟙 n))
  rw [hf v, hf w, h]

/-- Every map from `(m, n) ↦ X_n` to the squares of `T` comes from a map `X ⟶ T`. -/
theorem constantSquares_comp_extend
    (v : CategoryTheory.Prod.snd SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ ⋙ discrete X ⟶
      squares.obj T) : constantSquares X ≫ squares.map (extend (𝟭 _) v) = v :=
  hom_ext_constant fun n =>
    squares_hom_ext_zero T (rowSquare_map_squareValue (extend (𝟭 _) v) n.unop)

/-- That map is unique. -/
theorem extend_constantSquares_comp (φ : discrete X ⟶ T) :
    extend (𝟭 _) (constantSquares X ≫ squares.map φ) = φ :=
  NatTrans.ext (funext fun n => rowSquare_map_squareValue φ n.unop)

/-- Homotopic maps to the squares of `T` come from homotopic maps to `T`. -/
theorem Homotopic.extend
    {v w : CategoryTheory.Prod.snd SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ ⋙ discrete X ⟶
      squares.obj T} (h : Homotopic v w) :
    Homotopic (J := SimplexCategoryᵒᵖ) (TwoCategory.extend (𝟭 _) v)
      (TwoCategory.extend (𝟭 _) w) := by
  induction h with
  | rel v w h =>
    obtain ⟨H, hH⟩ := h
    refine .rel _ _ ⟨TwoCategory.extend (ihom SSet.coherentIso.{u}) H, fun n => ⟨?_, ?_⟩⟩
    · exact congrArg (· ≫ squareValue T (GraySimplex.chain ⦋0⦌ n.unop)) (hH (op ⦋0⦌, n)).1
    · exact congrArg (· ≫ squareValue T (GraySimplex.chain ⦋0⦌ n.unop)) (hH (op ⦋0⦌, n)).2
  | refl v => exact .refl _
  | symm v w _ h => exact .symm _ _ h
  | trans v w z _ _ h h' => exact .trans _ _ _ h h'

end ComplementaryLemmas.TwoCategory
