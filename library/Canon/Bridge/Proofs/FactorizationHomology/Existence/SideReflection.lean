/-
Identifications of data on planes reflected to the planes without marks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.UnmarkedPlanes
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.ReflectedReadings
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanesInput
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Sides

/-!
# Identifications on the planes without marks

Let data on families of planes in a square-zero extension keep to the sides of the marks.  An
identification of one of their values with a morphism of powers of the extension that the first
projection carries to a morphism of powers of `A` gives an identification of the value of the data
on planes without marks with the latter, compatibly with composites, paths and units.

* `SquareZero.Lifts`: morphisms of powers carried to one another by the first projection.
* `sidePseudo`: the data on planes without marks.
* `reflect`, `reflect_composite`, `reflect_map`: the identifications and their laws.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} {l m n : ℕ}

namespace SquareZero

variable (A M) in
/-- The first projection, on powers. -/
abbrev fstPow (n : ℕ) : (planesPower (pr A M) n).total ⥤ (planesPower A n).total :=
  Hom.functor ((sides A M).projHom fun _ : Fin n => false)

variable (A M) in
/-- The inclusion of the first summand, on powers. -/
abbrev inlPow (n : ℕ) : (planesPower A n).total ⥤ (planesPower (pr A M) n).total :=
  Hom.functor ((sides A M).inclHom fun _ : Fin n => false)

/-- The first projection carries one morphism of powers to the other. -/
structure Lifts (R : planesPower (pr A M) m ⟶ planesPower (pr A M) n)
    (R' : planesPower A m ⟶ planesPower A n) : Prop where
  index_eq : Hom.index R = Hom.index R'
  functor_eq : Hom.functor R ⋙ fstPow A M n = fstPow A M m ⋙ Hom.functor R'

namespace Lifts

variable {R : planesPower (pr A M) l ⟶ planesPower (pr A M) m}
  {R' : planesPower A l ⟶ planesPower A m}
  {S : planesPower (pr A M) m ⟶ planesPower (pr A M) n} {S' : planesPower A m ⟶ planesPower A n}

theorem comp (h : Lifts R R') (h' : Lifts S S') : Lifts (R ≫ S) (R' ≫ S') where
  index_eq := funext fun i => by
    rw [Hom.index_comp, Hom.index_comp, h.index_eq, h'.index_eq]
  functor_eq := (congrArg (Hom.functor R ⋙ ·) h'.functor_eq).trans
    (congrArg (· ⋙ Hom.functor S') h.functor_eq)

variable (A M) in
theorem id (n : ℕ) : Lifts (𝟙 (planesPower (pr A M) n)) (𝟙 (planesPower A n)) :=
  ⟨rfl, rfl⟩

theorem reflect_eq (h : Lifts R R') :
    inlPow A M l ⋙ Hom.functor R ⋙ fstPow A M m = Hom.functor R' :=
  congrArg (inlPow A M l ⋙ ·) h.functor_eq

/-- A morphism of powers is carried to one morphism only. -/
theorem unique {R₁ : planesPower A l ⟶ planesPower A m} (h : Lifts R R') (h₁ : Lifts R R₁) :
    R' = R₁ :=
  Subtype.ext (Prod.ext (funext fun o => match o with
    | none => R'.2.1.trans R₁.2.1.symm
    | some i => congrFun (h.index_eq.symm.trans h₁.index_eq) i)
      (h.reflect_eq.symm.trans h₁.reflect_eq))

end Lifts

end SquareZero

open SquareZero

variable {V : PlanesPseudo (SquareZero.pr A M)}
  (hS : (SquareZero.sides A M).IsStable markedForget V)

/-- The data on families of planes without marks. -/
abbrev sidePseudo : PlanesPseudo A :=
  (Parts.toPieces hS).sidePlanes

/-- An identification at a morphism of families of unmarked planes, reflected. -/
def reflectAt (f : coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin m => false) ⟶
      coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin n => false))
    {R : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {R' : planesPower A m ⟶ planesPower A n} (L : Lifts R R')
    (a : (V.val m n).obj ⟨markedForget.map _ _ f⟩ ⟶ R) :
    ((Parts.toPieces hS).val (fun _ => false) fun _ => false).obj ⟨f⟩ ⟶ R' :=
  Parts.readingCell hS f
    (L.index_eq.symm.trans ((index_eq_of_cell a).symm.trans
      ((V.index_val _).trans (markedForget.index_map f)))) a.1 (eqToIso L.reflect_eq)

theorem cellApp_reflectAt (f : coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin m => false) ⟶
      coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin n => false))
    {R : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {R' : planesPower A m ⟶ planesPower A n} (L : Lifts R R')
    (a : (V.val m n).obj ⟨markedForget.map _ _ f⟩ ⟶ R) (x : (planesPower A m).total) :
    cellApp (reflectAt hS f L a) x =
      (fstPow A M n).map (cellApp a ((inlPow A M m).obj x)) ≫
        eqToHom (Functor.congr_obj L.reflect_eq x) :=
  (Parts.cellApp_readingCell hS f _ _ _ x).trans
    (congrArg (_ ≫ ·) (eqToHom_app L.reflect_eq x))

theorem reflectAt_comp
    {f : coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin l => false) ⟶
      coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin m => false)}
    {g : coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin m => false) ⟶
      coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin n => false)}
    {h : coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin l => false) ⟶
      coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin n => false)} (e : f ≫ g = h)
    {R : planesPower (pr A M) l ⟶ planesPower (pr A M) m}
    {R' : planesPower A l ⟶ planesPower A m}
    {S : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {S' : planesPower A m ⟶ planesPower A n} (L : Lifts R R') (L' : Lifts S S')
    (a : (V.val l m).obj ⟨markedForget.map _ _ f⟩ ⟶ R)
    (b : (V.val m n).obj ⟨markedForget.map _ _ g⟩ ⟶ S) :
    (Parts.toPieces hS).comp f g h e ≫ hcomp (reflectAt hS f L a) (reflectAt hS g L' b) =
      reflectAt hS h (L.comp L') (V.comp (markedForget.map _ _ f) (markedForget.map _ _ g)
        (markedForget.map _ _ h)
        ((markedForget.map_comp f g).symm.trans (congrArg (markedForget.map _ _) e)) ≫
          hcomp a b) := by
  refine cell_ext fun x => ?_
  refine (Parts.cellApp_readingCell_comp hS f g h e _ _ a.1 b.1 _ _ x).trans ?_
  refine Eq.trans ?_ (cellApp_reflectAt hS h (L.comp L') _ x).symm
  refine congrArg₂ (· ≫ ·) (congrArg _ ?_) ?_
  · exact ((cellApp_comp _ _ _).trans (congrArg (_ ≫ ·) (cellApp_hcomp' a b _))).symm
  · refine (congrArg₂ (· ≫ ·) (Functor.congr_hom L'.functor_eq _)
      (eqToHom_app L'.reflect_eq _)).trans ?_
    change (eqToHom _ ≫ (Hom.functor S').map ((fstPow A M m).map _) ≫ eqToHom _) ≫ _ = _
    have hu : (fstPow A M m).map (((sides A M).adjunction fun _ : Fin m => false).unit.app
        ((Hom.functor R).obj ((inlPow A M l).obj x)) ≫
          (inlPow A M m).map ((eqToIso L.reflect_eq).hom.app x)) =
        (eqToIso L.reflect_eq).hom.app x :=
      funext fun j => Category.id_comp _
    rw [hu, eqToIso.hom, eqToHom_app]
    have key : ∀ {D E : Type _} [Category D] [Category E] (F : D ⥤ E) {u v : D} (q : u = v)
        {o₀ o₁ o₂ : E} (p : o₀ = F.obj u) (r : F.obj v = o₁) (s : o₁ = o₂) (t : o₀ = o₂),
        (eqToHom p ≫ F.map (eqToHom q) ≫ eqToHom r) ≫ eqToHom s = eqToHom t := by
      intro D E _ _ F u v q o₀ o₁ o₂ p r s t
      subst q p r s
      simp
    exact key (Hom.functor S') _ _ _ _ _

theorem reflectAt_map {f f' : coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin m => false) ⟶
      coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin n => false)}
    (q : Path.Homotopic.Quotient f f') {R : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {R' : planesPower A m ⟶ planesPower A n} (L : Lifts R R')
    (a : (V.val m n).obj ⟨markedForget.map _ _ f'⟩ ⟶ R) :
    ((Parts.toPieces hS).val _ _).map (X := ⟨f⟩) (Y := ⟨f'⟩) q ≫ reflectAt hS f' L a =
      reflectAt hS f L ((V.val m n).map (X := ⟨markedForget.map _ _ f⟩)
        (Y := ⟨markedForget.map _ _ f'⟩) (q.map (markedForget.map _ _)) ≫ a) := by
  refine cell_ext fun x => ?_
  refine (cellApp_comp _ _ x).trans ((congrArg₂ (· ≫ ·) (Parts.cellApp_map_read q x)
    (cellApp_reflectAt hS f' L a x)).trans ?_)
  refine Eq.trans ?_ ((congrArg (fun t => (fstPow A M n).map t ≫ eqToHom _)
    (cellApp_comp _ a _)).symm.trans (cellApp_reflectAt hS f L _ x).symm)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((fstPow A M n).map_comp _ _).symm)

theorem reflectAt_id (n : ℕ) :
    (Parts.toPieces hS).unit (fun _ : Fin n => false) =
      reflectAt hS (𝟙 _) (Lifts.id A M n)
        (eqToHom (congrArg (fun u => (V.val n n).obj ⟨u⟩) (markedForget.map_id _)) ≫ V.unit n) :=
  cell_ext fun x => (Parts.cellApp_unitCell _ x).trans
    (cellApp_reflectAt hS (𝟙 _) (Lifts.id A M n) _ x).symm

/-! ### Morphisms of families of planes -/

/-- An identification, reflected to the planes without marks. -/
def reflect {f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {R : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {R' : planesPower A m ⟶ planesPower A n} (L : Lifts R R') (a : (V.val m n).obj ⟨f⟩ ⟶ R) :
    ((sidePseudo hS).val m n).obj ⟨f⟩ ⟶ R' :=
  reflectAt hS (unmarkPieces m n f) L
    (eqToHom (congrArg (fun t => (V.val m n).obj ⟨t⟩) (markedForget_unmarkPieces f)) ≫ a)

theorem comp_hcomp_congr {f f' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m}
    {g g' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {h h' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n} (ef : f' = f) (eg : g' = g)
    (eh : h' = h) (e : f' ≫ g' = h') (e' : f ≫ g = h)
    {R : planesPower (pr A M) l ⟶ planesPower (pr A M) m}
    {S : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    (a : (V.val l m).obj ⟨f⟩ ⟶ R) (b : (V.val m n).obj ⟨g⟩ ⟶ S) :
    V.comp f' g' h' e ≫ hcomp (eqToHom (congrArg (fun t => (V.val l m).obj ⟨t⟩) ef) ≫ a)
        (eqToHom (congrArg (fun t => (V.val m n).obj ⟨t⟩) eg) ≫ b) =
      eqToHom (congrArg (fun t => (V.val l n).obj ⟨t⟩) eh) ≫ V.comp f g h e' ≫ hcomp a b := by
  subst ef eg eh
  simp

/-- A composite of reflections is the reflection of the composite. -/
theorem reflect_composite {f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m}
    {g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {R : planesPower (pr A M) l ⟶ planesPower (pr A M) m}
    {R' : planesPower A l ⟶ planesPower A m}
    {S : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {S' : planesPower A m ⟶ planesPower A n} (L : Lifts R R') (L' : Lifts S S')
    (a : (V.val l m).obj ⟨f⟩ ⟶ R) (b : (V.val m n).obj ⟨g⟩ ⟶ S) :
    (sidePseudo hS).composite (reflect hS L a) (reflect hS L' b) =
      reflect hS (L.comp L') (V.composite a b) :=
  (reflectAt_comp hS (unmarkPieces_comp f g) L L' _ _).trans (congrArg (reflectAt hS _ (L.comp L'))
    (comp_hcomp_congr (markedForget_unmarkPieces f) (markedForget_unmarkPieces g)
      (markedForget_unmarkPieces (f ≫ g)) _ rfl a b))

/-- The value at a class of paths, reflected. -/
theorem reflect_map {f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    (γ : Path f f') {R : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {R' : planesPower A m ⟶ planesPower A n} (L : Lifts R R') (a : (V.val m n).obj ⟨f'⟩ ⟶ R) :
    ((sidePseudo hS).val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ) ≫
        reflect hS L a =
      reflect hS L ((V.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ) ≫ a) := by
  refine (reflectAt_map hS ((Path.Homotopic.Quotient.mk γ).map (unmarkPieces m n)) L _).trans
    (congrArg (reflectAt hS _ L) ?_)
  have key : ∀ {g g' t t' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n} (e : t = g)
      (e' : t' = g') (p : Path.Homotopic.Quotient g g') (a : (V.val m n).obj ⟨g'⟩ ⟶ R),
      (V.val m n).map (X := ⟨t⟩) (Y := ⟨t'⟩) (p.cast e e') ≫
          eqToHom (congrArg (fun t => (V.val m n).obj ⟨t⟩) e') ≫ a =
        eqToHom (congrArg (fun t => (V.val m n).obj ⟨t⟩) e) ≫
          (V.val m n).map (X := ⟨g⟩) (Y := ⟨g'⟩) p ≫ a := by
    intro g g' t t' e e' p a
    subst e e'
    simp
  refine Eq.trans (congrArg (fun p => (V.val m n).map p ≫ _) ?_)
    (key (markedForget_unmarkPieces f) (markedForget_unmarkPieces f') _ a)
  exact Path.Homotopic.Quotient.eq.2
    (homotopic_of_forall_eq fun t => markedForget_unmarkPieces (γ t))

/-- The comparisons at identities, reflected. -/
theorem reflect_unit (n : ℕ) :
    (sidePseudo hS).unit n = reflect hS (Lifts.id A M n) (V.unit n) := by
  have key : ∀ {u : coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin n => false) ⟶
      coveringClass.{w + 1}.pieces markedPiece (fun _ : Fin n => false)} (e : u = 𝟙 _)
      (e' : markedForget.map _ _ u = 𝟙 _),
      eqToHom (congrArg (fun u => ((Parts.toPieces hS).val _ _).obj ⟨u⟩) e) ≫
          (Parts.toPieces hS).unit (fun _ : Fin n => false) =
        reflectAt hS u (Lifts.id A M n)
          (eqToHom (congrArg (fun u => (V.val n n).obj ⟨u⟩) e') ≫ V.unit n) := by
    intro u e e'
    subst e
    exact (Category.id_comp _).trans (reflectAt_id hS n)
  exact key (unmarkPieces_id n) (markedForget_unmarkPieces (𝟙 _))

/-- An identification followed by an isomorphism that the first projection carries to another. -/
theorem reflect_postcomp {f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {R S : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {R' S' : planesPower A m ⟶ planesPower A n} (L : Lifts R R') (L' : Lifts S S')
    (a : (V.val m n).obj ⟨f⟩ ⟶ R) (C : R ⟶ S) (C' : R' ⟶ S')
    (h : ∀ x j, HEq ((fstPow A M n).map (cellApp C ((inlPow A M m).obj x)) j) (cellApp C' x j)) :
    reflect hS L a ≫ C' = reflect hS L' (a ≫ C) := by
  refine cell_ext fun x => ?_
  refine ((cellApp_comp _ _ x).trans
    (congrArg (· ≫ _) (cellApp_reflectAt hS _ L _ x))).trans ?_
  refine Eq.trans ?_ (cellApp_reflectAt hS _ L' _ x).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) ((congrArg (fstPow A M n).map
    ((congrArg (fun t => cellApp t _) (Category.assoc _ a C).symm).trans
      (cellApp_comp _ C _))).trans ((fstPow A M n).map_comp _ _))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  have key : ∀ {a a' b b' : (planesPower A n).total} (ha : a = a') (hb : b = b') (u : a ⟶ b)
      (u' : a' ⟶ b'), (∀ j, HEq (u j) (u' j)) → eqToHom ha ≫ u' = u ≫ eqToHom hb := by
    intro a a' b b' ha hb u u' hu
    subst ha hb
    simp [funext fun j => eq_of_heq (hu j)]
  exact key _ _ _ _ (h x)

/-- The same identifications are reflected to the same ones. -/
theorem sameCell_reflect {f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {R₁ R₂ : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {R₁' R₂' : planesPower A m ⟶ planesPower A n} (L : Lifts R₁ R₁') (L' : Lifts R₂ R₂')
    {a : (V.val m n).obj ⟨f⟩ ⟶ R₁} {a' : (V.val m n).obj ⟨f'⟩ ⟶ R₂} (h : V.SameCell a a') :
    (sidePseudo hS).SameCell (reflect hS L a) (reflect hS L' a') := by
  obtain ⟨rfl, rfl, ha⟩ := h
  obtain rfl := L.unique L'
  refine ⟨rfl, rfl, ?_⟩
  obtain rfl : a = a' := by simpa using ha
  simp

end FactorizationHomology.Bridge

end
