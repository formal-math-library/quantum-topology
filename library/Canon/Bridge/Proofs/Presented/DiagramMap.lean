/-
Maps from diagrams of slices to diagrams of layers, as maps of 2-categories.
-/
import Canon.Bicategory.Presented.Graded
import Canon.Bicategory.Shifted
import Canon.Bridge.Proofs.Presented.K0
import Canon.Lemmas.Bicategory.ShiftedEqToHom
import Canon.Lemmas.Bicategory.GradedDecategorification

/-!
# Maps of diagrams and the maps of 2-categories they induce

A family of algebra maps from the combinations of slices of a `Canon.TwoPresentation`, one for
every base object, to the combinations of layers of a `PresentedBicategory`, that carries
diagrams to diagrams, relations to the ideal and added strands to whiskering gives a path map
into the presented bicategory. When it also respects degrees it gives a path map into the
bicategory of shifted 1-morphisms.

## Main definitions

* `Canon.TwoPresentation.DiagramMap`: the data.
* `Canon.TwoPresentation.DiagramMap.toPathMap`, `Canon.TwoPresentation.DiagramMap.toShiftedPathMap`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace Canon

universe w u₁ u₂ u₃

namespace TwoPresentation

/-- Images of the combinations of slices among the combinations of layers, for every base
object. -/
structure DiagramMap {k L' X' Γ : Type*} [CommRing k] [AddCommGroup X'] [AddCommGroup Γ]
    (S : TwoPresentation.{w} k L' X' Γ) {X : Type u₁} {L : Type u₂} {G : Type u₃}
    (act : L → X → X) (reg : G → X) (dom cod : G → List L)
    (R : X → List L → List L → Set (PresentedBicategory.PreCell k L G)) where
  /-- The image of an object. -/
  obj : X' → X
  /-- The image of a letter. -/
  letter : L' → L
  act_obj : ∀ l x, act (letter l) (obj x) = obj (x + S.quiver.weight l)
  /-- The image of a combination of slices over a base object. -/
  hom : X' → S.quiver.DiagramAlgebra k →ₐ[k] PresentedBicategory.PreCell k L G
  mem_cells : ∀ (lam : X') (x y : List L') (a : S.quiver.DiagramAlgebra k),
    a ∈ S.quiver.diagrams k x y →
      hom lam a ∈ PresentedBicategory.cells k act reg dom cod (obj lam) (x.map letter) (y.map letter)
  mem_ideal : ∀ (lam : X') (x y : List L') (a : S.quiver.DiagramAlgebra k),
    a ∈ S.relations lam x y →
      hom lam a ∈
        PresentedBicategory.ideal k act reg dom cod R (obj lam) (x.map letter) (y.map letter)
  hom_whisker : ∀ (lam : X') (u v : List L') (a : S.quiver.DiagramAlgebra k),
    hom lam (S.quiver.whisker k u v a) =
      PresentedBicategory.whisk k (u.map letter) (v.map letter)
        (hom (lam + S.quiver.pathWeight v) a)

namespace DiagramMap

open PresentedBicategory

variable {k L' X' Γ : Type*} [CommRing k] [AddCommGroup X'] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L' X' Γ} {X : Type u₁} {L : Type u₂} {G : Type u₃}
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PresentedBicategory.PreCell k L G)}
  (F : DiagramMap S act reg dom cod R) {lam mu nu : X'}

/-- The image of a word leads to the image of the object it leads to. -/
lemma wordAct_map (lam : X') (x : List L') :
    wordAct act (x.map F.letter) (F.obj lam) = F.obj (lam + S.quiver.pathWeight x) := by
  induction x with
  | nil => simp [wordAct]
  | cons l x ih =>
    show act (F.letter l) (wordAct act (x.map F.letter) (F.obj lam)) = _
    rw [ih, F.act_obj, GradedTwoQuiver.pathWeight_cons, add_assoc,
      add_comm (S.quiver.pathWeight x)]

/-- The 1-morphism of a path. -/
def word (M : S.ShiftedPath lam mu) :
    (PresentedBicategory.mk (F.obj lam) : PresentedBicategory k act reg dom cod R) ⟶
      PresentedBicategory.mk (F.obj mu) :=
  homMk (M.path.map F.letter) ((F.wordAct_map lam M.path).trans (congrArg F.obj M.weight_eq))

/-- The image of a combination of diagrams of a given degree as a 2-morphism. -/
def cellHom (M N : S.ShiftedPath lam mu) :
    S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift) →ₗ[k]
      (F.word M ⟶ F.word N) where
  toFun a := cell _ _ (F.hom lam a.1)
    (F.mem_cells lam _ _ a.1 (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ a.2))
  map_add' a b := (cell_congr (map_add (F.hom lam) a.1 b.1)).trans (cell_add _ _)
  map_smul' c a := (cell_congr (map_smul (F.hom lam) c a.1)).trans (cell_smul c _)

/-- The image of a 2-arrow. -/
def twoCell (M N : S.ShiftedPath lam mu) : (M ⟶ N) →ₗ[k] (F.word M ⟶ F.word N) :=
  Submodule.liftQ _ (F.cellHom M N) fun a ha =>
    LinearMap.mem_ker.2 (cell_eq_zero_iff.2 (F.mem_ideal lam _ _ a.1 ha))

/-- The image of the identity 2-arrow. -/
lemma twoCell_id (M : S.ShiftedPath lam mu) : F.twoCell M M (𝟙 M) = 𝟙 (F.word M) :=
  (cell_congr (map_one (F.hom lam))).trans (id_eq_cell _).symm

/-- The image of a vertical composite. -/
lemma twoCell_comp {M N N' : S.ShiftedPath lam mu} (f : M ⟶ N) (g : N ⟶ N') :
    F.twoCell M N' (f ≫ g) = F.twoCell M N f ≫ F.twoCell N N' g := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    induction g using Submodule.Quotient.induction_on with
    | H b => exact (cell_congr (map_mul (F.hom lam) a.1 b.1)).trans (cell_comp_cell _ _).symm

/-- The word of a juxtaposition. -/
lemma word_hcomp (A : S.ShiftedPath mu nu) (B : S.ShiftedPath lam mu) :
    F.word (A.hcomp B) = F.word B ≫ F.word A :=
  Subtype.ext List.map_append

/-- The word of the empty path. -/
lemma word_identity (lam : X') : F.word (ShiftedPath.identity S lam) = 𝟙 _ :=
  Subtype.ext rfl

/-- The image of a juxtaposition of 2-arrows. -/
lemma twoCell_hcomp {A A' : S.ShiftedPath mu nu} {B B' : S.ShiftedPath lam mu} (f : A ⟶ A')
    (g : B ⟶ B') :
    F.twoCell _ _ (ShiftedPath.hcompHom f g) =
      eqToHom (F.word_hcomp A B) ≫ hcomp₂B (F.twoCell B B' g) (F.twoCell A A' f) ≫
        eqToHom (F.word_hcomp A' B').symm := by
  rw [hcomp₂B, ← whisker_exchange]
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    induction g using Submodule.Quotient.induction_on with
    | H b =>
      rw [eqToHom_eq_cell, eqToHom_eq_cell]
      refine cell_congr ?_
      show F.hom lam (S.quiver.whisker k [] B.path a.1 * S.quiver.whisker k A'.path [] b.1) =
        1 * ((whisk k [] (B.path.map F.letter) (F.hom mu a.1) *
          whisk k (A'.path.map F.letter) [] (F.hom lam b.1)) * 1)
      simp [map_mul, F.hom_whisker, B.weight_eq]

/-- The path map of a map of diagrams. -/
def toPathMap : PathMap S (PresentedBicategory k act reg dom cod R) where
  obj lam := PresentedBicategory.mk (F.obj lam)
  functor _ _ :=
    { obj := F.word
      map := fun {M N} f => F.twoCell M N f
      map_id := F.twoCell_id
      map_comp := F.twoCell_comp }
  additive _ _ := { map_add := fun {_ _ _ _} => map_add _ _ _ }
  obj_identity := F.word_identity
  obj_hcomp := F.word_hcomp
  map_hcomp := F.twoCell_hcomp

/-- A summand cut out of one path by a combination of diagrams goes to the class of the image
idempotent. -/
lemma toPathMap_k0Map_summand (M : S.ShiftedPath lam mu) (a : S.quiver.DiagramAlgebra k)
    (h : a ∈ S.quiver.homogeneousDiagrams k lam M.path M.path (M.shift - M.shift))
    (hp : (Mat_.embedding _).map (ShiftedPath.homMk a h) ≫
      (Mat_.embedding _).map (ShiftedPath.homMk a h) =
        (Mat_.embedding _).map (ShiftedPath.homMk a h))
    (he : cell (F.word M) (F.word M) (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h)) ≫
      cell (F.word M) (F.word M) (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h)) =
      cell (F.word M) (F.word M) (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h))) :
    F.toPathMap.k0Map lam mu (K0.of ⟨(Mat_.embedding _).obj M,
        (Mat_.embedding _).map (ShiftedPath.homMk a h), hp⟩) =
      SplitGrothendieck.classOfIdem (F.word M) (cell (F.word M) (F.word M) (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h))) he := by
  rw [PathMap.k0Map_of]
  rfl

section Graded

variable {S : TwoPresentation.{w} k L' X' ℤ} (F : DiagramMap S act reg dom cod R)
  (gdeg : G → ℤ)
  (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)

/-- A map of diagrams respects degrees when it carries the diagrams of a degree to combinations
of layers of that degree. -/
def RespectsDegree : Prop :=
  ∀ (lam : X') (x y : List L') (n : ℤ) (a : S.quiver.DiagramAlgebra k),
    a ∈ S.quiver.homogeneousDiagrams k lam x y n →
      F.hom lam a ∈ PreCell.homogeneousPart k gdeg n

variable {F gdeg}

/-- The image of a 2-arrow has the degree given by the shifts. -/
lemma twoCell_mem_deg (hF : F.RespectsDegree gdeg) {M N : S.ShiftedPath lam mu} (f : M ⟶ N) :
    F.twoCell M N f ∈
      (grading gdeg hR).deg (F.word M) (F.word N) (M.shift - N.shift) := by
  induction f using Submodule.Quotient.induction_on with
  | H a => exact mk_mem_grading_deg gdeg hR _ (hF lam _ _ _ a.1 a.2)

/-- The path map into shifted 1-morphisms of a map of diagrams that respects degrees. -/
def toShiftedPathMap (hF : F.RespectsDegree gdeg) :
    letI := grading gdeg hR
    PathMap S (Shifted (PresentedBicategory k act reg dom cod R)) :=
  letI := grading gdeg hR
  { obj := fun lam => ⟨PresentedBicategory.mk (F.obj lam)⟩
    functor := fun lam mu =>
      { obj := fun M => Shifted.Hom.mk (F.word M) M.shift
        map := fun {M N} f => ⟨F.twoCell M N f, twoCell_mem_deg hR hF f⟩
        map_id := fun M => Subtype.ext (F.twoCell_id M)
        map_comp := fun f g => Subtype.ext (F.twoCell_comp f g) }
    additive := fun _ _ => { map_add := fun {_ _ _ _} => Subtype.ext (map_add _ _ _) }
    obj_identity := fun lam => Shifted.Hom.ext (F.word_identity lam) rfl
    obj_hcomp := fun A B => Shifted.Hom.ext (F.word_hcomp A B) (add_comm _ _)
    map_hcomp := fun f g => Subtype.ext (by
      refine (F.twoCell_hcomp f g).trans ?_
      refine Eq.symm ?_
      refine congrArg₂ (· ≫ ·) (Shifted.val_eqToHom _) ?_
      exact congrArg (_ ≫ ·) (Shifted.val_eqToHom _)) }

/-- A shifted summand cut out of one path by a combination of diagrams goes to the class of the
shifted image idempotent. -/
lemma toShiftedPathMap_k0Map_summand (hF : F.RespectsDegree gdeg) (M : S.ShiftedPath lam mu)
    (a : S.quiver.DiagramAlgebra k)
    (h : a ∈ S.quiver.homogeneousDiagrams k lam M.path M.path (M.shift - M.shift))
    (hp : (Mat_.embedding _).map (ShiftedPath.homMk a h) ≫
      (Mat_.embedding _).map (ShiftedPath.homMk a h) =
        (Mat_.embedding _).map (ShiftedPath.homMk a h))
    (he : cell (F.word M) (F.word M) (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h)) ≫
      cell (F.word M) (F.word M) (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h)) =
      cell (F.word M) (F.word M) (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h)))
    (hdeg : letI := grading gdeg hR
      cell (F.word M) (F.word M) (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h)) ∈
          Grading.deg (F.word M) (F.word M) 0) :
    letI := grading gdeg hR
    (F.toShiftedPathMap hR hF).k0Map lam mu (K0.of ⟨(Mat_.embedding _).obj M,
        (Mat_.embedding _).map (ShiftedPath.homMk a h), hp⟩) =
      SplitGrothendieck.classOfShiftedIdem (F.word M) M.shift (cell (F.word M) (F.word M)
        (F.hom lam a)
        (F.mem_cells lam _ _ a (GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _ h))) he hdeg := by
  let := grading gdeg hR
  rw [PathMap.k0Map_of]
  rfl

/-- On classes the path map into shifted 1-morphisms is linear over the Laurent polynomials. -/
lemma toShiftedPathMap_k0Map_smul (hF : F.RespectsDegree gdeg) (c : LaurentPolynomial ℤ)
    (x : K0 S lam mu) :
    letI := grading gdeg hR
    (F.toShiftedPathMap hR hF).k0Map lam mu (c • x) =
      c • (F.toShiftedPathMap hR hF).k0Map lam mu x := by
  let := grading gdeg hR
  refine K0.map_smul_of_map_T_one _ (fun y => ?_) c x
  rw [PathMap.k0Map_T_smul]
  show _ = (SplitGrothendieck.laurentToCenter _ (LaurentPolynomial.T 1)).app _ ≫ _
  rw [SplitGrothendieck.laurentToCenter_T]
  refine Eq.trans ?_ (SplitGrothendieck.classOf_idShift_central 1 _).symm
  rfl

end Graded

end DiagramMap

end TwoPresentation

end Canon
