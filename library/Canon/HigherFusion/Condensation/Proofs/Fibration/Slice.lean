import Canon.HigherFusion.Condensation.Proofs.Fibration.Deformation

/-!
# Slices and their deformation onto the point

The slice of a multi-simplicial space `B` over an object `y` consists of the simplices with one
vertex more in the first index, whose new last vertex is `y`.  The point at `y` is a right
deformation retract of the slice, moving each simplex towards its last vertex.

## Main definitions

* `HigherFusion.Condensation.slice B y`, with `sliceProj B y` and `slicePoint B y`.

## Main results

* `HigherFusion.Condensation.cylinderEnd_one_sliceDeformation`: the deformation ends at the point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon

/-- The extension of a map of finite ordinals by sending a new last vertex to the last one. -/
def extendTop {a M : ℕ} (f : Fin (a + 1) →o Fin (M + 1)) :
    (⦋a + 1⦌ : SimplexCategory) ⟶ ⦋M⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => Fin.lastCases (Fin.last M) f i, fun i j hij => by
    induction j using Fin.lastCases with
    | last => simpa using Fin.le_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (by simp [Fin.le_def]; omega)
      | cast i => simpa using f.monotone (Fin.castSucc_le_castSucc_iff.1 hij)⟩

/-- The extension sends the new top to the top. -/
@[simp]
theorem extendTop_last {a M : ℕ} (f : Fin (a + 1) →o Fin (M + 1)) :
    (extendTop f).toOrderHom (Fin.last (a + 1)) = Fin.last M :=
  (SimplexCategory.Hom.mk_toOrderHom_apply _ _).trans
    (Fin.lastCases_last (motive := fun _ => Fin (M + 1)))

/-- The extension agrees with the map below the top. -/
@[simp]
theorem extendTop_castSucc {a M : ℕ} (f : Fin (a + 1) →o Fin (M + 1)) (i : Fin (a + 1)) :
    (extendTop f).toOrderHom i.castSucc = f i :=
  (SimplexCategory.Hom.mk_toOrderHom_apply _ _).trans
    (Fin.lastCases_castSucc (motive := fun _ => Fin (M + 1)) i)

/-- Maps out of an ordinal with a new last vertex agree when they agree on the old vertices and
on the new one. -/
theorem hom_ext_top {a : ℕ} {c : SimplexCategory} {f g : (⦋a + 1⦌ : SimplexCategory) ⟶ c}
    (hl : f.toOrderHom (Fin.last (a + 1)) = g.toOrderHom (Fin.last (a + 1)))
    (hc : ∀ i : Fin (a + 1), f.toOrderHom i.castSucc = g.toOrderHom i.castSucc) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    induction i using Fin.lastCases with
    | last => exact hl
    | cast i => exact hc i))

/-- Adding a last vertex to a finite ordinal. -/
def shiftTop : SimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.len + 1⦌
  map f :=
    extendTop ⟨fun i => (f.toOrderHom i).castSucc, fun _ _ h => f.toOrderHom.monotone h⟩
  map_id _ := hom_ext_top (extendTop_last _) fun i => extendTop_castSucc _ i
  map_comp f g := hom_ext_top
    (((congrArg (extendTop ⟨fun i => (g.toOrderHom i).castSucc,
        fun _ _ h => g.toOrderHom.monotone h⟩).toOrderHom (extendTop_last _)).trans
      (extendTop_last _)).trans (extendTop_last _).symm).symm
    fun i => (((congrArg (extendTop ⟨fun i => (g.toOrderHom i).castSucc,
        fun _ _ h => g.toOrderHom.monotone h⟩).toOrderHom (extendTop_castSucc _ i)).trans
      (extendTop_castSucc _ _)).trans (extendTop_castSucc ⟨fun i => ((f ≫ g).toOrderHom i).castSucc,
        fun _ _ h => (f ≫ g).toOrderHom.monotone h⟩ i).symm).symm

/-- A shifted operator keeps the top. -/
theorem shiftTop_map_last {a b : SimplexCategory} (f : a ⟶ b) :
    (shiftTop.map f).toOrderHom (Fin.last (a.len + 1)) = Fin.last (b.len + 1) :=
  extendTop_last _

/-- A shifted operator is the operator below the top. -/
theorem shiftTop_map_castSucc {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1)) :
    (shiftTop.map f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc :=
  extendTop_castSucc _ i

/-- The inclusion of the old vertices. -/
def shiftTopFront : 𝟭 SimplexCategory ⟶ shiftTop where
  app a := SimplexCategory.Hom.mk ⟨fun i => i.castSucc, fun _ _ h => h⟩
  naturality _ _ f := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
    (extendTop_castSucc ⟨fun i => (f.toOrderHom i).castSucc,
      fun _ _ h => f.toOrderHom.monotone h⟩ i).symm))

/-- Moving the old vertices where `θ` takes the value `1` to the new last vertex. -/
def shiftTopPush {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) : shiftTop.obj a ⟶ shiftTop.obj a :=
  extendTop ⟨fun i => if θ.toOrderHom i = 0 then i.castSucc else Fin.last (a.len + 1),
    fun i j hij => by
      dsimp only
      split_ifs with hi hj hj
      · exact hij
      · exact Fin.le_last _
      · exact absurd (le_antisymm ((θ.toOrderHom.monotone hij).trans_eq hj) (Fin.zero_le _)) hi
      · exact le_rfl⟩

/-- The push keeps the top. -/
theorem shiftTopPush_last {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) :
    (shiftTopPush θ).toOrderHom (Fin.last (a.len + 1)) = Fin.last (a.len + 1) :=
  extendTop_last _

/-- The push keeps the vertices before the cut and sends the others to the top. -/
theorem shiftTopPush_castSucc {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) (i : Fin (a.len + 1)) :
    (shiftTopPush θ).toOrderHom i.castSucc =
      if θ.toOrderHom i = 0 then i.castSucc else Fin.last (a.len + 1) :=
  extendTop_castSucc _ i

/-- The push of the cut after every vertex is the identity. -/
theorem shiftTopPush_eq_id {a : SimplexCategory} {θ : a ⟶ ⦋1⦌}
    (h : ∀ i, θ.toOrderHom i = 0) : shiftTopPush θ = 𝟙 _ :=
  hom_ext_top (shiftTopPush_last θ) fun i => (shiftTopPush_castSucc θ i).trans (if_pos (h i))

/-- The push of the cut before every vertex is constant at the top. -/
theorem shiftTopPush_eq_last {a : SimplexCategory} {θ : a ⟶ ⦋1⦌}
    (h : ∀ i, θ.toOrderHom i = 1) (i : Fin (a.len + 2)) :
    (shiftTopPush θ).toOrderHom i = Fin.last (a.len + 1) := by
  induction i using Fin.lastCases with
  | last => exact shiftTopPush_last θ
  | cast i => exact (shiftTopPush_castSucc θ i).trans (if_neg (by rw [h i]; decide))

/-- The pushes are natural in the operators. -/
theorem shiftTop_map_comp_push {a b : SimplexCategory} (f : a ⟶ b) (θ : b ⟶ ⦋1⦌) :
    shiftTop.map f ≫ shiftTopPush θ = shiftTopPush (f ≫ θ) ≫ shiftTop.map f := by
  refine hom_ext_top ?_ fun i => ?_
  · change (shiftTopPush θ).toOrderHom ((shiftTop.map f).toOrderHom (Fin.last (a.len + 1))) =
      (shiftTop.map f).toOrderHom ((shiftTopPush (f ≫ θ)).toOrderHom (Fin.last (a.len + 1)))
    exact ((congrArg _ (shiftTop_map_last f)).trans (shiftTopPush_last θ)).trans
      ((congrArg _ (shiftTopPush_last _)).trans (shiftTop_map_last f)).symm
  · change (shiftTopPush θ).toOrderHom ((shiftTop.map f).toOrderHom i.castSucc) =
      (shiftTop.map f).toOrderHom ((shiftTopPush (f ≫ θ)).toOrderHom i.castSucc)
    refine ((congrArg _ (shiftTop_map_castSucc f i)).trans (shiftTopPush_castSucc θ _)).trans
      (Eq.trans ?_ (congrArg _ (shiftTopPush_castSucc _ i)).symm)
    by_cases h : θ.toOrderHom (f.toOrderHom i) = 0
    · refine (if_pos h).trans (Eq.trans ?_ (congrArg _ (if_pos h)).symm)
      exact (shiftTop_map_castSucc f i).symm
    · refine (if_neg h).trans (Eq.trans ?_ (congrArg _ (if_neg h)).symm)
      exact (shiftTop_map_last f).symm

variable {n : ℕ}

/-- Adding a last vertex in the first index. -/
def shiftFirst : MultiSimplex (n + 1) ⥤ MultiSimplex (n + 1) :=
  Functor.pi' (Fin.cases (motive := fun _ => MultiSimplex (n + 1) ⥤ SimplexCategory)
    (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0 ⋙ shiftTop)
    fun j => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.succ)

/-- The inclusion of the old vertices in the first index. -/
def frontFirst (k : MultiSimplex (n + 1)) : k ⟶ shiftFirst.obj k :=
  Fin.cases (shiftTopFront.app (k 0)) fun j => 𝟙 (k j.succ)

/-- The fronts are natural in the operators. -/
theorem frontFirst_naturality {k k' : MultiSimplex (n + 1)} (f : k ⟶ k') :
    f ≫ frontFirst k' = frontFirst k ≫ shiftFirst.map f := by
  funext j
  induction j using Fin.cases with
  | zero => exact shiftTopFront.naturality (f 0)
  | succ j => exact (Category.comp_id (f j.succ)).trans (Category.id_comp (f j.succ)).symm

/-- Pushing vertices of the first index to the new last one. -/
def pushFirst {k : MultiSimplex (n + 1)} (θ : k 0 ⟶ ⦋1⦌) :
    shiftFirst.obj k ⟶ shiftFirst.obj k :=
  Fin.cases (shiftTopPush θ) fun j => 𝟙 (k j.succ)

/-- The pushes in the first direction are natural in the operators. -/
theorem shiftFirst_map_comp_push {k k' : MultiSimplex (n + 1)} (f : k ⟶ k') (θ : k' 0 ⟶ ⦋1⦌) :
    shiftFirst.map f ≫ pushFirst θ = pushFirst (f 0 ≫ θ) ≫ shiftFirst.map f := by
  funext j
  induction j using Fin.cases with
  | zero => exact shiftTop_map_comp_push (f 0) θ
  | succ j => exact (Category.comp_id (f j.succ)).trans (Category.id_comp (f j.succ)).symm

/-- A map whose values in the first index are all the new last vertex. -/
def LandsOnTop {k c : MultiSimplex (n + 1)} (g : c ⟶ shiftFirst.obj k) : Prop :=
  ∀ i, (g 0).toOrderHom i = Fin.last ((k 0).len + 1)

/-- A shifted operator keeps an operator landing on top. -/
theorem LandsOnTop.comp_map {k k' c : MultiSimplex (n + 1)} {g : c ⟶ shiftFirst.obj k}
    (hg : LandsOnTop g) (f : k ⟶ k') : LandsOnTop (g ≫ shiftFirst.map f) := fun i => by
  change (shiftTop.map (f 0)).toOrderHom ((g 0).toOrderHom i) = _
  exact (congrArg _ (hg i)).trans (extendTop_last _)

/-- A push keeps an operator landing on top. -/
theorem LandsOnTop.comp_push {k c : MultiSimplex (n + 1)} {g : c ⟶ shiftFirst.obj k}
    (hg : LandsOnTop g) (θ : k 0 ⟶ ⦋1⦌) : LandsOnTop (g ≫ pushFirst θ) := fun i => by
  change (shiftTopPush θ).toOrderHom ((g 0).toOrderHom i) = _
  exact (congrArg _ (hg i)).trans (extendTop_last _)

variable (B : MultiSimplicialSpace.{u} (n + 1)) (y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌)

/-- The degenerate simplex at an object, at every index. -/
def degenerateAt (c : (MultiSimplex (n + 1))ᵒᵖ) (m : SimplexCategoryᵒᵖ) : (B.obj c).obj m :=
  (B.obj c).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
    ((B.map (show c.unop ⟶ (fun _ => ⦋0⦌) from fun _ => SimplexCategory.const _ _ 0).op).app _ y)

/-- The operators send degenerate simplices to degenerate simplices. -/
theorem degenerateAt_map {c c' : (MultiSimplex (n + 1))ᵒᵖ} (f : c ⟶ c') (m : SimplexCategoryᵒᵖ) :
    (B.map f).app m (degenerateAt B y c m) = degenerateAt B y c' m := by
  refine (NatTrans.naturality_apply (B.map f) _ _).trans (congrArg _ ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp _ f).symm (op ⦋0⦌)) y).trans ?_
  exact congrArg (fun g => (B.map g).app (op ⦋0⦌) y)
    (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))

/-- The simplicial operators send degenerate simplices to degenerate simplices. -/
theorem degenerateAt_simplexMap (c : (MultiSimplex (n + 1))ᵒᵖ) {m m' : SimplexCategoryᵒᵖ}
    (f : m ⟶ m') : (B.obj c).map f (degenerateAt B y c m) = degenerateAt B y c m' := by
  refine (ConcreteCategory.congr_hom ((B.obj c).map_comp _ f) _).symm.trans ?_
  exact congrArg (fun g => (B.obj c).map g _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The simplices of the slice over `y` at an index. -/
def sliceLevel (k : (MultiSimplex (n + 1))ᵒᵖ) : (B.obj (shiftFirst.op.obj k)).Subcomplex where
  obj m := {σ | ∀ (c : MultiSimplex (n + 1)) (g : c ⟶ shiftFirst.obj k.unop), LandsOnTop g →
    (B.map g.op).app m σ = degenerateAt B y (op c) m}
  map {m m'} f σ hσ c g hg := by
    refine (NatTrans.naturality_apply (B.map g.op) f σ).trans ?_
    rw [hσ c g hg]
    exact degenerateAt_simplexMap B y (op c) f

/-- The slice of `B` over the object `y`. -/
def slice : MultiSimplicialSpace.{u} (n + 1) where
  obj k := (sliceLevel B y k : SSet.{u})
  map {k k'} f :=
    { app := fun m => ↾fun σ => ⟨(B.map (shiftFirst.op.map f)).app m σ.1, fun c g hg => by
        refine Eq.trans ?_ (σ.2 c (g ≫ shiftFirst.map f.unop) (hg.comp_map f.unop))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (B.map_comp (shiftFirst.op.map f) g.op) m) σ.1).symm⟩
      naturality := fun m m' θ => by
        refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
        exact NatTrans.naturality_apply (B.map (shiftFirst.op.map f)) θ σ.1 }
  map_id k := by
    ext m σ
    exact Subtype.ext ((congrArg (fun g => (B.map g).app m σ.1) (shiftFirst.op.map_id k)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id _) m) σ.1))
  map_comp f g := by
    ext m σ
    exact Subtype.ext ((congrArg (fun h => (B.map h).app m σ.1) (shiftFirst.op.map_comp f g)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp _ _) m) σ.1))

/-- The projection of the slice, forgetting the last vertex. -/
def sliceProj : slice B y ⟶ B where
  app k := (sliceLevel B y k).ι ≫ B.map (frontFirst k.unop).op
  naturality k k' f := by
    ext m σ
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (B.map_comp (shiftFirst.op.map f) (frontFirst k'.unop).op) m) σ.1).symm.trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (B.map_comp (frontFirst k.unop).op f) m) σ.1)
    exact congrArg (fun g => (B.map g).app m σ.1)
      (Quiver.Hom.unop_inj (frontFirst_naturality f.unop).symm)

/-- The point at the object `y`. -/
abbrev basePoint : MultiSimplicialSpace.{u} (n + 1) :=
  mapSpace.uliftCorep.{u} (op fun _ : Fin (n + 1) => ⦋0⦌)

/-- The degenerate simplices at `y`, in the slice. -/
def slicePoint : basePoint ⟶ slice B y where
  app k :=
    { app := fun m => ↾fun _ =>
        ⟨degenerateAt B y _ m, fun c g _ => degenerateAt_map B y g.op m⟩
      naturality := fun m m' θ => by
        ext x
        exact Subtype.ext (degenerateAt_simplexMap B y _ θ).symm }
  naturality k k' f := by
    ext m x
    exact Subtype.ext (degenerateAt_map B y _ m).symm

/-- Maps into the point are unique. -/
theorem basePoint_hom_ext {Z : MultiSimplicialSpace.{u} (n + 1)} (f g : Z ⟶ basePoint) :
    f = g := by
  ext k m x
  exact ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))

/-- The projection of the slice to the point. -/
def sliceRetraction : slice B y ⟶ basePoint where
  app k :=
    { app := fun m => ↾fun _ => ⟨(Quiver.Hom.op (fun _ => SimplexCategory.const _ _ 0) :
        op (fun _ => ⦋0⦌) ⟶ op k.unop)⟩
      naturality := fun _ _ _ => rfl }
  naturality {k k'} _ := by
    ext m x
    exact ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))

/-- Moving a simplex of the slice towards its last vertex. -/
def sliceDeformation : cylinder (slice B y) ⟶ slice B y where
  app k :=
    { app := fun m => ↾fun x =>
        ⟨(B.map (pushFirst (SSet.stdSimplex.objEquiv x.1.2)).op).app m x.2.1,
        fun c g hg => (ConcreteCategory.congr_hom (NatTrans.congr_app
          (B.map_comp _ g.op) m) x.2.1).symm.trans (x.2.2 c _ (hg.comp_push _))⟩
      naturality := fun m m' θ => by
        refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
        exact NatTrans.naturality_apply
          (B.map (pushFirst (SSet.stdSimplex.objEquiv x.1.2)).op) θ x.2.1 }
  naturality {k k'} f := by
    ext m x
    refine Subtype.ext ?_
    change (B.map (pushFirst (f.unop 0 ≫ SSet.stdSimplex.objEquiv x.1.2)).op).app m
      ((B.map (shiftFirst.op.map f)).app m x.2.1) =
      (B.map (shiftFirst.op.map f)).app m
        ((B.map (pushFirst (SSet.stdSimplex.objEquiv x.1.2)).op).app m x.2.1)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp _ _) m) x.2.1).symm.trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp _ _) m) x.2.1)
    exact congrArg (fun g => (B.map g).app m x.2.1)
      (Quiver.Hom.unop_inj (shiftFirst_map_comp_push f.unop _).symm)

/-- The deformation of a slice starts at the identity. -/
theorem cylinderEnd_zero_sliceDeformation :
    cylinderEnd (slice B y) 0 ≫ sliceDeformation B y = 𝟙 _ := by
  ext k m σ
  refine Subtype.ext ?_
  refine Eq.trans (congrArg (fun g => (B.map g).app m σ.1) ?_)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id _) m) σ.1)
  refine Quiver.Hom.unop_inj (funext fun j => ?_)
  induction j using Fin.cases with
  | zero => exact shiftTopPush_eq_id fun _ => rfl
  | succ j => rfl

/-- The deformation of a slice ends at the retraction to its point. -/
theorem cylinderEnd_one_sliceDeformation :
    cylinderEnd (slice B y) 1 ≫ sliceDeformation B y = sliceRetraction B y ≫ slicePoint B y := by
  ext k m σ
  exact Subtype.ext (σ.2 _ _ fun i => shiftTopPush_eq_last (fun _ => rfl) i)

/-- The deformation of a slice fixes its point. -/
theorem cylinderMap_sliceDeformation :
    cylinderMap (slicePoint B y) ≫ sliceDeformation B y =
      cylinderProj _ ≫ slicePoint B y := by
  ext k m x
  exact Subtype.ext (degenerateAt_map B y _ m)

end HigherFusion.Condensation
