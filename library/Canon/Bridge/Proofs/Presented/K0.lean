/-
Maps from a presented graded 2-category given by paths to a bicategory, on classes of 1-morphisms.
-/
import Canon.Lemmas.Bicategory.Decategorification
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.K0Category

/-!
# Maps of path presentations into bicategories and their decategorifications

`Canon.TwoPresentation` builds a graded linear 2-category as a family of categories of shifted
paths, with juxtaposition as composition of 1-arrows. A family of additive functors from these
categories to the categories of 1-morphisms of a locally preadditive bicategory `B` that carries
juxtaposition to composition of `B` induces maps from the split Grothendieck groups of the
presentation to the morphism groups of the split Grothendieck category of `B`. These maps send
identities to identities and products to composites.

## Main definitions

* `Canon.TwoPresentation.PathMap`: the data.
* `Canon.TwoPresentation.PathMap.k0Map`: the map of classes.

## Main statements

* `Canon.TwoPresentation.PathMap.k0Map_of_unique`: the class of a summand of one path.
* `Canon.TwoPresentation.PathMap.k0Map_one`, `Canon.TwoPresentation.PathMap.k0Map_mul`,
  `Canon.TwoPresentation.PathMap.k0Map_T_smul`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Bicategory

namespace Canon

universe w w' v' u'

namespace TwoPresentation

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

/-- Additive functors from the categories of shifted paths of `S` to the categories of 1-morphisms
of `B` that carry the empty path to the identity and juxtaposition to composition, the right-hand
path being the first factor of the composite in `B`. -/
structure PathMap (S : TwoPresentation.{w} k L X Γ) (B : Type u') [Bicategory.{w', v'} B]
    [∀ a b : B, Preadditive (a ⟶ b)] where
  /-- The image of an object. -/
  obj : X → B
  /-- The images of the 1-arrows and of the 2-arrows between two objects. -/
  functor : ∀ lam mu : X, S.ShiftedPath lam mu ⥤ (obj lam ⟶ obj mu)
  additive : ∀ lam mu : X, (functor lam mu).Additive
  obj_identity : ∀ lam : X,
    (functor lam lam).obj (ShiftedPath.identity S lam) = 𝟙 (obj lam)
  obj_hcomp : ∀ {lam mu nu : X} (F : S.ShiftedPath mu nu) (G : S.ShiftedPath lam mu),
    (functor lam nu).obj (F.hcomp G) = (functor lam mu).obj G ≫ (functor mu nu).obj F
  map_hcomp : ∀ {lam mu nu : X} {F F' : S.ShiftedPath mu nu} {G G' : S.ShiftedPath lam mu}
    (f : F ⟶ F') (g : G ⟶ G'),
    (functor lam nu).map (ShiftedPath.hcompHom f g) =
      eqToHom (obj_hcomp F G) ≫ hcomp₂B ((functor lam mu).map g) ((functor mu nu).map f) ≫
        eqToHom (obj_hcomp F' G').symm

namespace PathMap

variable {S : TwoPresentation.{w} k L X Γ} {B : Type u'} [Bicategory.{w', v'} B]
  [∀ a b : B, Preadditive (a ⟶ b)] (P : PathMap S B) {lam mu nu : X}

instance functor_additive : (P.functor lam mu).Additive := P.additive lam mu

/-- The map of matrices of 2-arrows, entry by entry. -/
def matMap {M N : Mat_ (S.ShiftedPath lam mu)} (f : M ⟶ N) :
    (⟨M.ι, fun i => (P.functor lam mu).obj (M.X i)⟩ : Mat_ (P.obj lam ⟶ P.obj mu)) ⟶
      ⟨N.ι, fun i => (P.functor lam mu).obj (N.X i)⟩ :=
  fun i j => (P.functor lam mu).map (f i j)

/-- The map of matrices preserves products. -/
lemma matMap_comp {M N N' : Mat_ (S.ShiftedPath lam mu)} (f : M ⟶ N) (g : N ⟶ N') :
    P.matMap (f ≫ g) = P.matMap f ≫ P.matMap g := by
  ext i j
  refine ((P.functor lam mu).map_sum _ _).trans ?_
  exact Finset.sum_congr rfl fun l _ => (P.functor lam mu).map_comp _ _

/-- The map of the completed categories of 1-arrows. -/
def completion (lam mu : X) : Completion S lam mu ⥤ Karoubi (Mat_ (P.obj lam ⟶ P.obj mu)) where
  obj A :=
    { X := ⟨A.X.ι, fun i => (P.functor lam mu).obj (A.X.X i)⟩
      p := P.matMap A.p
      idem := by rw [← matMap_comp, A.idem] }
  map f :=
    { f := P.matMap f.f
      comm := by
        show P.matMap _ ≫ P.matMap _ ≫ P.matMap _ = P.matMap _
        rw [← matMap_comp, ← matMap_comp, f.comm] }
  map_id _ := rfl
  map_comp f g := Karoubi.hom_ext _ _ (P.matMap_comp f.f g.f)

instance completion_additive : (P.completion lam mu).Additive where
  map_add {_ _ f g} := by
    refine Karoubi.hom_ext _ _ ?_
    ext i j
    exact (P.functor lam mu).map_add (f := f.f i j) (g := g.f i j)

omit [(a b : B) → Preadditive (a ⟶ b)] in
/-- Cancelling a transport against the opposite one. -/
private lemma conj_comp_eqToHom {C : Type*} [Category C] {A A' D D' : C} (a : A = D)
    (h : D ⟶ D') (b : D' = A') (c : A' = D') :
    (eqToHom a ≫ h ≫ eqToHom b) ≫ eqToHom c = eqToHom a ≫ h := by
  subst a b
  simp

variable [LocallyPreadditive B]

/-- The map of classes of 1-arrows. -/
def k0Map (lam mu : X) : K0 S lam mu →+
    ((SplitGrothendieck.mk (P.obj lam) : SplitGrothendieck B) ⟶
      SplitGrothendieck.mk (P.obj mu)) :=
  SplitK0.lift (fun A => KTheory.SplitK0.of ((P.completion lam mu).obj A))
    (fun _ _ e => KTheory.SplitK0.of_iso ((P.completion lam mu).mapIso e))
    fun _ _ b hb => by
      have := Limits.preservesBinaryBiproducts_of_preservesBiproducts (P.completion lam mu)
      exact KTheory.SplitK0.of_eq_add_of_isBilimit ((P.completion lam mu).mapBinaryBicone b)
        (Limits.isBinaryBilimitOfPreserves _ hb)

/-- The map of classes on the class of a 1-arrow. -/
lemma k0Map_of (A : Completion S lam mu) :
    P.k0Map lam mu (K0.of A) = KTheory.SplitK0.of ((P.completion lam mu).obj A) :=
  SplitK0.lift_of _ _ _ A

/-- A summand cut out of a single path goes to the class of the image idempotent. -/
lemma k0Map_of_unique (A : Completion S lam mu) [Unique A.X.ι]
    (he : (P.functor lam mu).map (A.p default default) ≫
      (P.functor lam mu).map (A.p default default) =
        (P.functor lam mu).map (A.p default default)) :
    P.k0Map lam mu (K0.of A) =
      SplitGrothendieck.classOfIdem ((P.functor lam mu).obj (A.X.X default))
        ((P.functor lam mu).map (A.p default default)) he := by
  rw [k0Map_of]
  exact KTheory.SplitK0.of_iso (Mat_.karoubiReindexIso (Equiv.equivPUnit A.X.ι)
    (fun i => eqToIso (by rw [Unique.eq_default i]))
    fun i j => by
      obtain rfl := Unique.eq_default i
      obtain rfl := Unique.eq_default j
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The class of a path with a shift goes to the class of its image. -/
lemma k0Map_completionOf (M : S.ShiftedPath lam mu) :
    P.k0Map lam mu (K0.of (Completion.of M)) =
      SplitGrothendieck.classOf ((P.functor lam mu).obj M) := by
  let : Unique (Completion.of M).X.ι := inferInstanceAs (Unique PUnit)
  have h : (P.functor lam mu).map ((Completion.of M).p default default) = 𝟙 _ := by
    refine (congrArg _ ?_).trans ((P.functor lam mu).map_id M)
    exact Mat_.id_apply_self ((Mat_.embedding _).obj M) PUnit.unit
  refine (P.k0Map_of_unique (Completion.of M) ?_).trans
    (SplitGrothendieck.classOfIdem_congr _ h _ _)
  erw [h, Category.id_comp]

/-- The map of classes sends identities to identities. -/
lemma k0Map_one (lam : X) : P.k0Map lam lam (K0.one S lam) = 𝟙 _ := by
  rw [K0.one, k0Map_completionOf, ← SplitGrothendieck.classOf_id]
  exact SplitGrothendieck.classOf_eq_of_iso (eqToIso (P.obj_identity lam))

/-- The map of classes sends a product to the composite, the right-hand factor first. -/
lemma k0Map_mul (x : K0 S mu nu) (y : K0 S lam mu) :
    P.k0Map lam nu (K0.mul S lam mu nu x y) = P.k0Map lam mu y ≫ P.k0Map mu nu x := by
  refine DFunLike.congr_fun (f := (P.k0Map lam nu).comp ((K0.mul S lam mu nu).flip y))
    (g := (Preadditive.leftComp _ (P.k0Map lam mu y)).comp (P.k0Map mu nu))
    (SplitK0.hom_ext fun F => ?_) x
  refine DFunLike.congr_fun (f := (P.k0Map lam nu).comp (K0.mul S lam mu nu (K0.of F)))
    (g := (Preadditive.rightComp _ (P.k0Map mu nu (K0.of F))).comp (P.k0Map lam mu))
    (SplitK0.hom_ext fun G => ?_) y
  show P.k0Map lam nu (K0.mul S lam mu nu (K0.of F) (K0.of G)) =
    P.k0Map lam mu (K0.of G) ≫ P.k0Map mu nu (K0.of F)
  rw [K0.mul_of_of, k0Map_of, k0Map_of, k0Map_of, SplitGrothendieck.of_comp_of]
  exact KTheory.SplitK0.of_iso (Mat_.karoubiReindexIso (Equiv.prodComm F.X.ι G.X.ι)
    (fun p => eqToIso (P.obj_hcomp (F.X.X p.1) (G.X.X p.2)))
    fun p q => by
      show (P.functor lam nu).map (ShiftedPath.hcompHom (F.p p.1 q.1) (G.p p.2 q.2)) ≫ _ =
        _ ≫ hcomp₂B ((P.functor lam mu).map (G.p p.2 q.2))
          ((P.functor mu nu).map (F.p p.1 q.1))
      rw [P.map_hcomp]
      exact conj_comp_eqToHom _ _ _ (P.obj_hcomp _ _))

section Graded

variable {S : TwoPresentation.{w} k L X ℤ} (P : PathMap S B)

/-- Multiplication by `q` goes to composition with the image of the shifted identity. -/
lemma k0Map_T_smul (x : K0 S lam mu) :
    P.k0Map lam mu ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x) =
      P.k0Map lam mu x ≫ SplitGrothendieck.classOf
        ((P.functor mu mu).obj ⟨[], by simp, 1⟩) := by
  have hq : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • K0.one S mu =
      K0.of (Completion.of ⟨[], by simp, 1⟩) := by
    rw [K0.one, K0.T_one_smul_of]
    refine SplitK0.of_eq_of_iso (Mat_.karoubiDiagonalIso (fun _ => eqToIso ?_) fun i j => ?_)
    · exact ShiftedPath.ext' rfl (zero_add _)
    · cases i; cases j
      show (ShiftedPath.shiftFunctor 1).map _ ≫ _ = _
      refine (congrArg (fun t => t ≫ _) ((congrArg _ (Mat_.id_apply_self
        ((Mat_.embedding _).obj (ShiftedPath.identity S mu)) PUnit.unit)).trans
          ((ShiftedPath.shiftFunctor 1).map_id _))).trans ?_
      refine (Category.id_comp _).trans (.trans ?_ (congrArg (fun t => _ ≫ t)
        (Mat_.id_apply_self ((Mat_.embedding _).obj _) PUnit.unit).symm))
      exact (Category.comp_id _).symm
  have hx : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • x =
      K0.mul S lam mu mu ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • K0.one S mu) x := by
    rw [← K0.mulLinear_apply, (K0.mulLinear S lam mu mu).map_smul, LinearMap.smul_apply,
      K0.mulLinear_apply, K0.one_mul]
  rw [hx, hq, k0Map_mul, k0Map_completionOf]

end Graded

end PathMap

end TwoPresentation

end Canon
