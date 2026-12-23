import Canon.HigherCat.Morita.Witnesses.Delooping
import Canon.Lemmas.HigherCat.AlgGammaElements
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.HigherCat.BarGamma
import Canon.Lemmas.InfinityCat.SlicePowerElements

/-!
# The powers of an iterated delooping

An additive commutative monoid `A`, with the addition as each of `n + m` compatible tensor
products, has as its `J`-th power the monoid of the labellings of the cells of `J` by elements
of `A`, with the addition as each of the first `n` tensor products.  So its `Δᵐ`-object of
composite algebras sends `J` to the `n`-fold delooping of that monoid, and a morphism of `Δᵐ` to
the substitution along it, which adds the labels of the cells that a cell covers.

## Main definitions and results

* `HigherCat.barAppendEquiv`: labellings of the grid `(I, J)` as labellings of the grid `I` by
  labellings of the grid `J`.
* `HigherCat.barPowers n m A`: the deloopings of the monoids of labellings, as a functor of `J`.
* `HigherCat.isAlgDelta_barPowers`: it is the `Δᵐ`-object of composite algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace HigherCat

open InfinityCat NUpleSimplicialSpace

variable {n m : ℕ}

/-! ### The grid of a concatenation -/

namespace GridVertex

/-- The coordinate of a concatenation among the first `n` is the coordinate of the first
object. -/
theorem appendFactor_castAdd (i : Fin n) :
    DeltaN.appendFactor.{u} n m (Fin.castAdd m i) =
      CategoryTheory.Prod.fst (DeltaN.{u} n) (DeltaN.{u} m) ⋙ DeltaN.coord i := by
  unfold DeltaN.appendFactor
  rw [Fin.addCases_left]

/-- The coordinate of a concatenation among the last `m` is the coordinate of the second
object. -/
theorem appendFactor_natAdd (i : Fin m) :
    DeltaN.appendFactor.{u} n m (Fin.natAdd n i) =
      CategoryTheory.Prod.snd (DeltaN.{u} n) (DeltaN.{u} m) ⋙ DeltaN.coord i := by
  unfold DeltaN.appendFactor
  rw [Fin.addCases_right]

/-- Equal functors to the simplex category act alike on the numbers of vertices. -/
theorem val_map_eq_of_eq {D : Type*} [Category D] {H F : D ⥤ SimplexCategory} (e : H = F)
    {x y : D} (f : x ⟶ y) (v : Fin ((H.obj x).len + 1)) (v' : Fin ((F.obj x).len + 1))
    (hv : (v : ℕ) = v') :
    ((H.map f).toOrderHom v : ℕ) = ((F.map f).toOrderHom v' : ℕ) := by
  subst e
  rw [Fin.ext hv]

variable (I : DeltaN.{u} n) (J : DeltaN.{u} m)

/-- The shape of the concatenation of two objects. -/
abbrev appendShape : Fin (n + m) → SimplexCategory :=
  ((DeltaN.append.{u} n m).obj (I, J)).shape

/-- The first entries of the shape of a concatenation. -/
theorem len_appendShape_castAdd (i : Fin n) :
    (appendShape I J (Fin.castAdd m i)).len = (I.shape i).len := by
  change ((DeltaN.appendFactor.{u} n m (Fin.castAdd m i)).obj (I, J)).len = _
  rw [appendFactor_castAdd]
  rfl

/-- The last entries of the shape of a concatenation. -/
theorem len_appendShape_natAdd (i : Fin m) :
    (appendShape I J (Fin.natAdd n i)).len = (J.shape i).len := by
  change ((DeltaN.appendFactor.{u} n m (Fin.natAdd n i)).obj (I, J)).len = _
  rw [appendFactor_natAdd]
  rfl

variable {I J}

/-- The vertex of the grid of a concatenation given by vertices of the two grids. -/
def join (p : GridVertex I.shape) (x : GridVertex J.shape) : GridVertex (appendShape I J) :=
  fun j => ⟨Fin.addCases (motive := fun _ => ℕ) (fun i => (p i : ℕ)) (fun i => (x i : ℕ)) j, by
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      exact (p i).2.trans_eq (congrArg (· + 1) (len_appendShape_castAdd I J i).symm)
    | right i =>
      rw [Fin.addCases_right]
      exact (x i).2.trans_eq (congrArg (· + 1) (len_appendShape_natAdd I J i).symm)⟩

/-- The first coordinates of a joined vertex. -/
theorem val_join_castAdd (p : GridVertex I.shape) (x : GridVertex J.shape) (i : Fin n) :
    (join p x (Fin.castAdd m i) : ℕ) = p i := by
  unfold join
  simp only [Fin.addCases_left]

/-- The last coordinates of a joined vertex. -/
theorem val_join_natAdd (p : GridVertex I.shape) (x : GridVertex J.shape) (i : Fin m) :
    (join p x (Fin.natAdd n i) : ℕ) = x i := by
  unfold join
  simp only [Fin.addCases_right]

/-- The first coordinates of a vertex of the grid of a concatenation. -/
def left (P : GridVertex (appendShape I J)) : GridVertex I.shape :=
  fun i => ⟨P (Fin.castAdd m i), (P (Fin.castAdd m i)).2.trans_eq
    (congrArg (· + 1) (len_appendShape_castAdd I J i))⟩

/-- The last coordinates of a vertex of the grid of a concatenation. -/
def right (P : GridVertex (appendShape I J)) : GridVertex J.shape :=
  fun i => ⟨P (Fin.natAdd n i), (P (Fin.natAdd n i)).2.trans_eq
    (congrArg (· + 1) (len_appendShape_natAdd I J i))⟩

theorem left_join (p : GridVertex I.shape) (x : GridVertex J.shape) : left (join p x) = p :=
  funext fun i => Fin.ext (val_join_castAdd p x i)

theorem right_join (p : GridVertex I.shape) (x : GridVertex J.shape) : right (join p x) = x :=
  funext fun i => Fin.ext (val_join_natAdd p x i)

theorem join_left_right (P : GridVertex (appendShape I J)) : join (left P) (right P) = P := by
  refine funext fun j => Fin.ext ?_
  induction j using Fin.addCases with
  | left i => exact val_join_castAdd _ _ i
  | right i => exact val_join_natAdd _ _ i

/-- Substitution along a concatenation of morphisms is substitution in each part. -/
theorem map_join {I' : DeltaN.{u} n} {J' : DeltaN.{u} m} (f : I ⟶ I') (g : J ⟶ J')
    (p : GridVertex I.shape) (x : GridVertex J.shape) :
    GridVertex.map ((DeltaN.append.{u} n m).map (Prod.mkHom f g)) (join p x) =
      join (GridVertex.map f p) (GridVertex.map g x) := by
  refine funext fun j => Fin.ext ?_
  induction j using Fin.addCases with
  | left i =>
    rw [val_join_castAdd]
    exact val_map_eq_of_eq (appendFactor_castAdd i) (Prod.mkHom f g) _ (p i)
      (val_join_castAdd p x i)
  | right i =>
    rw [val_join_natAdd]
    exact val_map_eq_of_eq (appendFactor_natAdd i) (Prod.mkHom f g) _ (x i)
      (val_join_natAdd p x i)

/-- Changing one of the first coordinates of a joined vertex. -/
theorem update_join_castAdd (p : GridVertex I.shape) (x : GridVertex J.shape) (i : Fin n)
    (y : Fin ((I.shape i).len + 1)) :
    Function.update (join p x) (Fin.castAdd m i)
        (Fin.cast (congrArg (· + 1) (len_appendShape_castAdd I J i).symm) y) =
      join (Function.update p i y) x := by
  refine funext fun j => Fin.ext ?_
  induction j using Fin.addCases with
  | left i' =>
    rw [val_join_castAdd]
    by_cases h : i' = i
    · subst h
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne (fun e => h (Fin.castAdd_injective n m e)),
        Function.update_of_ne h, val_join_castAdd]
  | right i' =>
    rw [val_join_natAdd, Function.update_of_ne ?_, val_join_natAdd]
    intro e
    exact absurd (congrArg Fin.val e) (by simp; omega)

/-- Changing one of the last coordinates of a joined vertex. -/
theorem update_join_natAdd (p : GridVertex I.shape) (x : GridVertex J.shape) (i : Fin m)
    (y : Fin ((J.shape i).len + 1)) :
    Function.update (join p x) (Fin.natAdd n i)
        (Fin.cast (congrArg (· + 1) (len_appendShape_natAdd I J i).symm) y) =
      join p (Function.update x i y) := by
  refine funext fun j => Fin.ext ?_
  induction j using Fin.addCases with
  | left i' =>
    rw [val_join_castAdd, Function.update_of_ne ?_, val_join_castAdd]
    intro e
    exact absurd (congrArg Fin.val e) (by simp; omega)
  | right i' =>
    rw [val_join_natAdd]
    by_cases h : i' = i
    · subst h
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne (fun e => h (Fin.natAdd_injective m n e)),
        Function.update_of_ne h, val_join_natAdd]

end GridVertex

/-! ### Labellings of the grid of a concatenation -/

section Append

variable (A : Type u) [AddCommMonoid A] (I : DeltaN.{u} n) (J : DeltaN.{u} m)

open GridVertex

/-- A labelling of the grid of `(I, J)`, read on the grid of `J` between two vertices of the
grid of `I`, is a labelling of the grid of `J`. -/
theorem isBoxFunction_join_right (F : (barSet (n + m) A).obj (op (appendShape I J)))
    (p q : GridVertex I.shape) :
    IsBoxFunction A fun x y : GridVertex J.shape => F.1 (join p x) (join q y) := by
  refine ⟨fun x y ⟨i, hi⟩ => F.2.1 _ _ ⟨Fin.natAdd n i, Fin.le_def.2 ?_⟩,
    fun i x y z hx hy => ?_⟩
  · rw [val_join_natAdd, val_join_natAdd]
    exact hi
  · beta_reduce
    rw [← update_join_natAdd p x i z, ← update_join_natAdd q y i z]
    exact F.2.2 _ _ _ _ (Fin.le_def.2 (by rw [val_join_natAdd]; exact hx))
      (Fin.le_def.2 (by rw [val_join_natAdd]; exact hy))

/-- A labelling of the grid of `(I, J)` gives a labelling of the grid of `I` by labellings of
the grid of `J`. -/
theorem isBoxFunction_join_left (F : (barSet (n + m) A).obj (op (appendShape I J))) :
    IsBoxFunction (boxSubmonoid A J.shape) fun p q : GridVertex I.shape =>
      ⟨_, isBoxFunction_join_right A I J F p q⟩ := by
  refine ⟨fun p q ⟨i, hi⟩ => Subtype.ext (funext₂ fun x y =>
    F.2.1 _ _ ⟨Fin.castAdd m i, Fin.le_def.2 ?_⟩),
    fun i p q z hp hq => Subtype.ext (funext₂ fun x y => ?_)⟩
  · rw [val_join_castAdd, val_join_castAdd]
    exact hi
  · show F.1 (join p x) (join q y) =
      F.1 (join p x) (join (Function.update q i z) y) +
        F.1 (join (Function.update p i z) x) (join q y)
    rw [← update_join_castAdd p x i z, ← update_join_castAdd q y i z]
    exact F.2.2 _ _ _ _ (Fin.le_def.2 (by rw [val_join_castAdd]; exact hp))
      (Fin.le_def.2 (by rw [val_join_castAdd]; exact hq))

/-- A labelling of the grid of `I` by labellings of the grid of `J` is a labelling of the grid
of `(I, J)`. -/
theorem isBoxFunction_left_right (H : (barSet n (boxSubmonoid A J.shape)).obj (op I.shape)) :
    IsBoxFunction A fun P Q : GridVertex (appendShape I J) =>
      (H.1 (left P) (left Q)).1 (right P) (right Q) := by
  refine ⟨fun P Q ⟨j, hj⟩ => ?_, fun j P Q z hP hQ => ?_⟩
  · induction j using Fin.addCases with
    | left i =>
      exact (congrArg (fun b : boxSubmonoid A J.shape => b.1 (right P) (right Q))
        (H.2.1 (left P) (left Q) ⟨i, hj⟩)).trans rfl
    | right i => exact (H.1 (left P) (left Q)).2.1 _ _ ⟨i, hj⟩
  · beta_reduce
    induction j using Fin.addCases with
    | left i =>
      let z' : Fin ((I.shape i).len + 1) :=
        Fin.cast (congrArg (· + 1) (len_appendShape_castAdd I J i)) z
      have e : ∀ R : GridVertex (appendShape I J), Function.update R (Fin.castAdd m i) z =
          join (Function.update (left R) i z') (right R) := fun R =>
        (congrArg (fun R' => Function.update R' (Fin.castAdd m i) z) (join_left_right R).symm).trans
          (update_join_castAdd (left R) (right R) i z')
      rw [e P, e Q]
      exact (congrArg (fun b : boxSubmonoid A J.shape => b.1 (right P) (right Q))
        (H.2.2 i (left P) (left Q) z' hP hQ)).trans (congrArg₂ (· + ·)
          (congrArg₂ (fun a b => (H.1 (left P) a).1 (right P) b)
            (left_join _ _) (right_join _ _)).symm
          (congrArg₂ (fun a b => (H.1 a (left Q)).1 b (right Q))
            (left_join _ _) (right_join _ _)).symm)
    | right i =>
      let z' : Fin ((J.shape i).len + 1) :=
        Fin.cast (congrArg (· + 1) (len_appendShape_natAdd I J i)) z
      have e : ∀ R : GridVertex (appendShape I J), Function.update R (Fin.natAdd n i) z =
          join (left R) (Function.update (right R) i z') := fun R =>
        (congrArg (fun R' => Function.update R' (Fin.natAdd n i) z) (join_left_right R).symm).trans
          (update_join_natAdd (left R) (right R) i z')
      rw [e P, e Q]
      exact ((H.1 (left P) (left Q)).2.2 i _ _ z' hP hQ).trans (congrArg₂ (· + ·)
          (congrArg₂ (fun a b => (H.1 (left P) a).1 (right P) b)
            (left_join _ _) (right_join _ _)).symm
          (congrArg₂ (fun a b => (H.1 a (left Q)).1 b (right Q))
            (left_join _ _) (right_join _ _)).symm)

/-- Labellings of the grid of `(I, J)` are labellings of the grid of `I` by labellings of the
grid of `J`. -/
def barAppendEquiv :
    (barSet (n + m) A).obj (op (appendShape I J)) ≃
      (barSet n (boxSubmonoid A J.shape)).obj (op I.shape) where
  toFun F := ⟨_, isBoxFunction_join_left A I J F⟩
  invFun H := ⟨_, isBoxFunction_left_right A I J H⟩
  left_inv F := Subtype.ext (funext₂ fun P Q =>
    congrArg₂ F.1 (join_left_right P) (join_left_right Q))
  right_inv H := Subtype.ext (funext₂ fun p q => Subtype.ext (funext₂ fun x y => by
    exact (congrArg₂ (fun a b => (H.1 a b).1 (right (join p x)) (right (join q y)))
      (left_join p x) (left_join q y)).trans
        (congrArg₂ (H.1 p q).1 (right_join p x) (right_join q y))))

end Append

/-! ### The powers of the bar construction -/

section Powers

variable (n m) (A : Type u) [AddCommMonoid A]

/-- Labellings of the grids `(I, J)` by elements of `A` form, in `I`, the bar construction of
the monoid of labellings of the grid `J`. -/
def barPowerIso (J : Fin m → SimplexCategory) :
    sliceElementsFunctor (barDelta (n + m) A) J ≅ barDelta n (boxSubmonoid A J) :=
  NatIso.ofComponents (fun I => (barAppendEquiv A I.unop (DeltaN.of.{u} J)).toIso) fun f => by
    ext F
    refine Subtype.ext (funext₂ fun p q => Subtype.ext (funext₂ fun x y => ?_))
    exact congrArg₂ F.1 (GridVertex.map_join f.unop (𝟙 (DeltaN.of.{u} J)) p x)
      (GridVertex.map_join f.unop (𝟙 (DeltaN.of.{u} J)) q y)

/-- The `n`-fold deloopings, constant in the last direction, of the monoids of labellings of the
grids of shape `J` by elements of `A`; a morphism of `Δᵐ` substitutes. -/
def barPowers : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  (barMon m).obj (AddCommMonCat.of A) ⋙ barMon n ⋙
    (Functor.whiskeringRight _ _ _).obj (forget AddCommMonCat.{u} ⋙ discrete) ⋙ extensionFunctor n

/-- The value at `J` is the `n`-fold delooping of the labellings of the grid of shape `J`. -/
theorem barPowers_obj (J : Fin m → SimplexCategory) :
    (barPowers n m A).obj (op J) = (extensionFunctor n).obj (bar n (boxSubmonoid A J)) :=
  rfl

variable {n m}

/-- The map of the monoids of labellings induced by a morphism of `Δᵐ`, on the bar
constructions. -/
def barDeltaComap {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    barDelta n (boxSubmonoid A J') ⟶ barDelta n (boxSubmonoid A J) where
  app I := TypeCat.ofHom fun H =>
    boxSubmonoid.map (boxSubmonoid.comap (A := A) g) I.unop.shape ⟨H.1, H.2⟩
  naturality _ _ _ := rfl

/-- The map of a morphism of `Δᵐ` is given level by level by substitution. -/
theorem barPowers_map {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    (barPowers n m A).map g.op =
      Functor.whiskerRight (elementsLevelsMap (barDeltaComap A g)) discrete :=
  rfl

/-- The identifications of the labellings are natural in `J`. -/
theorem barPowerIso_inv_naturality {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    barDeltaComap A g ≫ (barPowerIso n m A J).inv =
      (barPowerIso n m A J').inv ≫ sliceElementsMap (barDelta (n + m) A) g := by
  refine NatTrans.ext (funext fun I => (cancel_mono ((barPowerIso n m A J).hom.app I)).1 ?_)
  simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  ext F
  refine Subtype.ext (funext₂ fun p q => Subtype.ext (funext₂ fun x y => ?_))
  refine Eq.symm ((congrArg₂ ((barAppendEquiv A I.unop (DeltaN.of.{u} J')).symm F).1
    (GridVertex.map_join (𝟙 I.unop) ((DeltaN.lift.{u} m).map g) p x)
    (GridVertex.map_join (𝟙 I.unop) ((DeltaN.lift.{u} m).map g) q y)).trans ?_)
  exact congrArg (fun H : (barSet n (boxSubmonoid A J')).obj (op I.unop.shape) =>
      (H.1 p q).1 (GridVertex.map ((DeltaN.lift.{u} m).map g) x)
        (GridVertex.map ((DeltaN.lift.{u} m).map g) y))
    ((barAppendEquiv A I.unop (DeltaN.of.{u} J')).apply_symm_apply F)

variable (n)

/-- The delooping of the labellings of the grid `J`, as a category of elements over the base,
is the `J`-th power. -/
noncomputable def barToPower (J : Fin m → SimplexCategory) :
    nerve (barDelta n (boxSubmonoid A J)).Elements ≅
      (slicePower n (elementsDeltaProj (barDelta (n + m) A)) J : SSet.{u}) :=
  nerveFunctor.mapIso (Functor.elementsFunctor.mapIso (barPowerIso n m A J).symm) ≪≫
    slicePowerElementsIso (barDelta (n + m) A) J

/-- The identification with the power, as a composite. -/
theorem barToPower_hom (J : Fin m → SimplexCategory) :
    (barToPower n A J).hom = nerveMap (NatTrans.mapElements (barPowerIso n m A J).inv) ≫
      toSlicePower (barDelta (n + m) A) J :=
  rfl

/-- The identification with the power lies over the base. -/
theorem barToPower_proj (J : Fin m → SimplexCategory) :
    (barToPower n A J).hom ≫ slicePower.proj n (elementsDeltaProj (barDelta (n + m) A)) J =
      elementsDeltaProj (barDelta n (boxSubmonoid A J)) := by
  rw [barToPower_hom, Category.assoc, toSlicePower_proj]
  rfl

/-- The identifications with the powers are natural in `J`. -/
theorem barToPower_naturality {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    nerveMap (NatTrans.mapElements (barDeltaComap A g)) ≫ (barToPower n A J).hom =
      (barToPower n A J').hom ≫ slicePowerMap (elementsDeltaProj (barDelta (n + m) A)) g := by
  rw [barToPower_hom, barToPower_hom, Category.assoc, toSlicePower_slicePowerMap,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ toSlicePower (barDelta (n + m) A) J) ?_
  exact congrArg (fun α => nerveMap (NatTrans.mapElements α))
    (barPowerIso_inv_naturality A g)

/-- The embeddings in all maps are natural in `J`. -/
theorem elementsEmbedding_barToPower_naturality {J J' : Fin m → SimplexCategory} (g : J ⟶ J') :
    Functor.whiskerRight (elementsLevelsMap (barDeltaComap A g)) discrete ≫
        elementsEmbedding (barDelta n (boxSubmonoid A J)) ≫ (algAmbient n).map
          ((barToPower n A J).hom ≫
            (slicePower n (elementsDeltaProj (barDelta (n + m) A)) J).ι) =
      (elementsEmbedding (barDelta n (boxSubmonoid A J')) ≫ (algAmbient n).map
          ((barToPower n A J').hom ≫
            (slicePower n (elementsDeltaProj (barDelta (n + m) A)) J').ι)) ≫
        (algAmbient n).map ((MonoidalClosed.pre (NDelta.overMap.{u} g)).app
          (nerve (barDelta (n + m) A).Elements) ▷ NDelta.{u} n) := by
  rw [← Category.assoc, ← elementsEmbedding_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, barToPower_naturality,
    Category.assoc, slicePowerMap_ι, Category.assoc]

variable (m)

/-- The embedding of the deloopings in the `Δᵐ`-object of all maps into the powers. -/
noncomputable def barPowersEmbedding :
    barPowers n m A ⟶ deltaAmbient (nerve (barDelta (n + m) A).Elements) n m where
  app J := elementsEmbedding (barDelta n (boxSubmonoid A J.unop)) ≫ (algAmbient n).map
    ((barToPower n A J.unop).hom ≫
      (slicePower n (elementsDeltaProj (barDelta (n + m) A)) J.unop).ι)
  naturality _ _ g := elementsEmbedding_barToPower_naturality n A g.unop

/-- The deloopings of the monoids of labellings form the `Δᵐ`-object of composite algebras of
`A` with `n + m` tensor products. -/
theorem isAlgDelta_barPowers :
    IsAlgDelta n m (elementsDeltaProj (barDelta (n + m) A)) (barPowers n m A) := by
  refine ⟨barPowersEmbedding n m A, fun J K => ?_⟩
  let p' := elementsDeltaProj (barDelta (n + m) A)
  have h3 : IsAlgEmbedding (slicePower.proj n p' J)
      (elementsEmbedding (barDelta n (boxSubmonoid A J)) ≫
        (algAmbient n).map (barToPower n A J).hom) :=
    (isAlgEmbedding_elementsEmbedding _ (isDeltaMonoidal_barDelta n _)
      fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr
      ).comp_iso_over (barToPower n A J) (barToPower_proj n A J)
  obtain ⟨hm, hr⟩ := h3 K
  have hmono := mono_algAmbient_map_app (slicePower n p' J).ι (op K)
  have h1 : ((barPowersEmbedding n m A).app (op J)).app (op K) =
      (elementsEmbedding (barDelta n (boxSubmonoid A J)) ≫
        (algAmbient n).map (barToPower n A J).hom).app (op K) ≫
      ((algAmbient n).map (slicePower n p' J).ι).app (op K) := by
    change (elementsEmbedding _ ≫ (algAmbient n).map ((barToPower n A J).hom ≫
      (slicePower n p' J).ι)).app (op K) = _
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  rw [h1]
  exact ⟨@mono_comp _ _ _ _ _ _ hm _ hmono, (Subcomplex.range_comp _ _).trans
    (congrArg (fun S => Subcomplex.image S
      (((algAmbient n).map (slicePower n p' J).ι).app (op K))) hr)⟩

end Powers

end HigherCat
