import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Shear
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# The action of the loop group on the affine Grassmannian

For every algebra `R` the group `G(R((t)))` acts on the `R`-points of the sheaf `LG/L⁺G`,
compatibly with base change; on the class of a loop it is left multiplication.  Every point of
`LG/L⁺G` is fppf locally the class of a loop, and two loops with the same class differ fppf locally
by an arc.

## Main results

* `AlgebraicGeometry.exists_cover_loopQuotientPoint`: local lifts to the loop group.
* `AlgebraicGeometry.loopSMul`, `loopSMul_point`, `loopSMul_map`, `loopSMul_mul`, `loopSMul_one`.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The map `G(R((t))) → G(T((t)))` of a map of algebras, as a homomorphism of loop groups. -/
def loopBaseChange {R T : CommAlgCat.{u} k} (φ : R ⟶ T) : LoopGroup k H R →* LoopGroup k H T :=
  ((loopGroupPresheaf k H).map φ).hom

theorem loopQuotientPoint_baseChange {R T : CommAlgCat.{u} k} (φ : R ⟶ T)
    (g : LoopGroup k H R) :
    (loopQuotient k H).map φ (loopQuotientPoint k H R g) =
      loopQuotientPoint k H T (loopBaseChange φ g) :=
  loopQuotientPoint_map φ g

/-- Every point of `LG/L⁺G` is fppf locally the class of a loop. -/
theorem exists_cover_loopQuotientPoint {R : CommAlgCat.{u} k} (y : (loopQuotient k H).obj R) :
    ∃ S : Sieve (op R), S ∈ affineFppfTopology (CommRingCat.of k) (op R) ∧
      ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op →
        ∃ g : LoopGroup k H T, (loopQuotient k H).map φ y = loopQuotientPoint k H T g := by
  refine ⟨_, Presheaf.imageSieve_mem (affineFppfTopology (CommRingCat.of k))
    (toSheafify (affineFppfTopology (CommRingCat.of k))
      (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})) (U := op (op R)) y,
    fun T φ hφ => ?_⟩
  obtain ⟨⟨c⟩, hc⟩ := hφ
  induction c using QuotientGroup.induction_on with
  | H g => exact ⟨g, hc.symm⟩

/-- Loops with the same class differ fppf locally by an arc. -/
theorem exists_cover_of_loopQuotientPoint_eq {R : CommAlgCat.{u} k} {g g' : LoopGroup k H R}
    (h : loopQuotientPoint k H R g = loopQuotientPoint k H R g') :
    ∃ S : Sieve (op R), S ∈ affineFppfTopology (CommRingCat.of k) (op R) ∧
      ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → ∃ a : ArcGroup k H T,
        ((loopGroupPresheaf k H).map φ g' : LoopGroup k H T) =
          HMul.hMul (α := LoopGroup k H T) ((loopGroupPresheaf k H).map φ g)
            (ArcGroup.toLoopGroup k H T a) := by
  refine ⟨_, Presheaf.equalizerSieve_mem (affineFppfTopology (CommRingCat.of k))
    (toSheafify (affineFppfTopology (CommRingCat.of k))
      (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})) _ _ h, fun T φ hφ => ?_⟩
  have h' : AffineGrassmannian.ofLoop k H T ((loopGroupPresheaf k H).map φ g) =
      AffineGrassmannian.ofLoop k H T ((loopGroupPresheaf k H).map φ g') :=
    congrArg ULift.down hφ
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h'
  exact ⟨a, (mul_inv_cancel_left (G := LoopGroup k H T) _ _).symm.trans (congrArg _ ha.symm)⟩

/-- Two points of `LG/L⁺G` that agree on an fppf covering are equal. -/
theorem loopQuotient_ext_of_cover {R : CommAlgCat.{u} k} {y y' : (loopQuotient k H).obj R}
    {S : Sieve (op R)} (hS : S ∈ affineFppfTopology (CommRingCat.of k) (op R))
    (h : ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op →
      (loopQuotient k H).map φ y = (loopQuotient k H).map φ y') : y = y' :=
  (((isSheaf_iff_isSheaf_of_type _ _).1 (loopQuotientSheaf k H).property).isSeparated _ hS).ext
    fun Z f hf => h Z.unop f.unop hf

variable (k H)

/-- Loops, as a presheaf of types on the fppf site. -/
private abbrev loopPresheaf : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) :=
  unopUnop _ ⋙ (loopGroupPresheaf k H ⋙ forget GrpCat.{u}) ⋙ uliftFunctor.{u + 1}

/-- Cosets, as a presheaf of types on the fppf site. -/
private abbrev cosetPresheaf : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ ⥤ Type (u + 1) :=
  unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1}

/-- Multiplication of a loop and a coset, on presheaves. -/
private def actionPresheaf :
    FunctorToTypes.prod.{u + 1} (loopPresheaf k H) (cosetPresheaf k H) ⟶ cosetPresheaf k H where
  app U := TypeCat.ofHom fun p => ULift.up
    (HSMul.hSMul (α := LoopGroup k H U.unop.unop) (β := AffineGrassmannian k H U.unop.unop)
      p.1.down p.2.down : AffineGrassmannian k H U.unop.unop)
  naturality U V f := by
    ext p
    exact congrArg ULift.up (loopCosetFunctor_map_smul k H f.unop.unop p.1.down p.2.down).symm

/-- The pairs of a sheafified loop and a point of `LG/L⁺G` are the sections of the sheafified
presheaf of pairs. -/
private theorem bijective_actionPair (U : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    Function.Bijective fun p : ((presheafToSheaf (affineFppfTopology (CommRingCat.of k))
        (Type (u + 1))).obj
          (FunctorToTypes.prod.{u + 1} (loopPresheaf k H) (cosetPresheaf k H))).obj.obj U =>
      (((presheafToSheaf _ _).map (FunctorToTypes.prod.fst.{u + 1} (F := loopPresheaf k H)
          (G := cosetPresheaf k H))).hom.app U p,
        ((presheafToSheaf _ _).map (FunctorToTypes.prod.snd.{u + 1} (F := loopPresheaf k H)
          (G := cosetPresheaf k H))).hom.app U p) :=
  bijective_sheafifyMap_pair (J := affineFppfTopology (CommRingCat.of k))
    (FunctorToTypes.prod.fst.{u + 1} (F := loopPresheaf k H) (G := cosetPresheaf k H))
    (FunctorToTypes.prod.snd.{u + 1} (F := loopPresheaf k H) (G := cosetPresheaf k H))
    (fun _ => ⟨fun _ _ h => h, fun p => ⟨p, rfl⟩⟩) U

/-- The pair of a loop and a point of `LG/L⁺G` as a section of the sheafified presheaf of pairs. -/
private def actionPair (R : CommAlgCat.{u} k) (g : LoopGroup k H R)
    (y : (loopQuotient k H).obj R) :=
  (Equiv.ofBijective _ (bijective_actionPair k H (op (op R)))).symm
    ((toSheafify (affineFppfTopology (CommRingCat.of k)) (loopPresheaf k H)).app (op (op R))
      (ULift.up g), y)

variable {k H}

/-- The action of `G(R((t)))` on the `R`-points of `LG/L⁺G`. -/
def loopSMul {R : CommAlgCat.{u} k} (g : LoopGroup k H R) (y : (loopQuotient k H).obj R) :
    (loopQuotient k H).obj R :=
  ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).map
    (actionPresheaf k H)).hom.app (op (op R)) (actionPair k H R g y)

private theorem actionPair_spec {R : CommAlgCat.{u} k} (g : LoopGroup k H R)
    (y : (loopQuotient k H).obj R) :
    ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).map
        (FunctorToTypes.prod.fst.{u + 1} (F := loopPresheaf k H) (G := cosetPresheaf k H))).hom.app
        (op (op R)) (actionPair k H R g y) =
      (toSheafify (affineFppfTopology (CommRingCat.of k)) (loopPresheaf k H)).app (op (op R))
        (ULift.up g) ∧
    ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).map
        (FunctorToTypes.prod.snd.{u + 1} (F := loopPresheaf k H) (G := cosetPresheaf k H))).hom.app
        (op (op R)) (actionPair k H R g y) = y :=
  Prod.ext_iff.1 (Equiv.ofBijective_apply_symm_apply _ (bijective_actionPair k H (op (op R))) _)

/-- On the class of a loop the action is left multiplication. -/
theorem loopSMul_point {R : CommAlgCat.{u} k} (g x : LoopGroup k H R) :
    loopSMul g (loopQuotientPoint k H R x) = loopQuotientPoint k H R (g * x) := by
  have hp : actionPair k H R g (loopQuotientPoint k H R x) =
      (toSheafify (affineFppfTopology (CommRingCat.of k))
        (FunctorToTypes.prod.{u + 1} (loopPresheaf k H) (cosetPresheaf k H))).app (op (op R))
        (ULift.up g, ULift.up (AffineGrassmannian.ofLoop k H R x)) := by
    refine (bijective_actionPair k H (op (op R))).1 (Prod.ext ?_ ?_)
    · refine (actionPair_spec g _).1.trans ?_
      exact congrArg (fun f => f.app (op (op R))
        (ULift.up g, ULift.up (AffineGrassmannian.ofLoop k H R x)))
        (toSheafify_naturality (affineFppfTopology (CommRingCat.of k))
          (FunctorToTypes.prod.fst.{u + 1} (F := loopPresheaf k H) (G := cosetPresheaf k H)))
    · refine (actionPair_spec g _).2.trans ?_
      exact congrArg (fun f => f.app (op (op R))
        (ULift.up g, ULift.up (AffineGrassmannian.ofLoop k H R x)))
        (toSheafify_naturality (affineFppfTopology (CommRingCat.of k))
          (FunctorToTypes.prod.snd.{u + 1} (F := loopPresheaf k H) (G := cosetPresheaf k H)))
  rw [loopSMul, hp]
  exact (congrArg (fun f => f.app (op (op R))
    (ULift.up g, ULift.up (AffineGrassmannian.ofLoop k H R x)))
    (toSheafify_naturality (affineFppfTopology (CommRingCat.of k)) (actionPresheaf k H))).symm

/-- The action commutes with base change. -/
theorem loopSMul_map {R T : CommAlgCat.{u} k} (φ : R ⟶ T) (g : LoopGroup k H R)
    (y : (loopQuotient k H).obj R) :
    (loopQuotient k H).map φ (loopSMul g y) =
      loopSMul ((loopGroupPresheaf k H).map φ g) ((loopQuotient k H).map φ y) := by
  have hp : ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).obj
      (FunctorToTypes.prod.{u + 1} (loopPresheaf k H) (cosetPresheaf k H))).obj.map φ.op.op
        (actionPair k H R g y) =
      actionPair k H T ((loopGroupPresheaf k H).map φ g) ((loopQuotient k H).map φ y) := by
    refine (bijective_actionPair k H (op (op T))).1 (Prod.ext ?_ ?_)
    · refine (NatTrans.naturality_apply
        ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).map
          (FunctorToTypes.prod.fst.{u + 1} (F := loopPresheaf k H) (G := cosetPresheaf k H))).hom
        φ.op.op _).trans ?_
      rw [(actionPair_spec g y).1]
      exact (NatTrans.naturality_apply (toSheafify (affineFppfTopology (CommRingCat.of k))
        (loopPresheaf k H)) φ.op.op _).symm.trans (actionPair_spec _ _).1.symm
    · refine (NatTrans.naturality_apply
        ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).map
          (FunctorToTypes.prod.snd.{u + 1} (F := loopPresheaf k H) (G := cosetPresheaf k H))).hom
        φ.op.op _).trans ?_
      rw [(actionPair_spec g y).2]
      exact (actionPair_spec _ _).2.symm
  refine (NatTrans.naturality_apply
    ((presheafToSheaf (affineFppfTopology (CommRingCat.of k)) (Type (u + 1))).map
      (actionPresheaf k H)).hom φ.op.op (actionPair k H R g y)).symm.trans ?_
  exact congrArg _ hp

/-- The action commutes with base change, stated with `loopBaseChange`. -/
theorem loopSMul_baseChange {R T : CommAlgCat.{u} k} (φ : R ⟶ T) (g : LoopGroup k H R)
    (y : (loopQuotient k H).obj R) :
    (loopQuotient k H).map φ (loopSMul g y) =
      loopSMul (loopBaseChange φ g) ((loopQuotient k H).map φ y) :=
  loopSMul_map φ g y

/-- The action is associative. -/
theorem loopSMul_mul {R : CommAlgCat.{u} k} (g g' : LoopGroup k H R)
    (y : (loopQuotient k H).obj R) :
    loopSMul g (loopSMul g' y) = loopSMul (g * g') y := by
  obtain ⟨S, hS, h⟩ := exists_cover_loopQuotientPoint y
  refine loopQuotient_ext_of_cover hS fun T φ hφ => ?_
  obtain ⟨x, hx⟩ := h T φ hφ
  rw [loopSMul_map, loopSMul_map, loopSMul_map, hx]
  let a : LoopGroup k H T := (loopGroupPresheaf k H).map φ g
  let b : LoopGroup k H T := (loopGroupPresheaf k H).map φ g'
  have hab : ((loopGroupPresheaf k H).map φ (g * g') : LoopGroup k H T) = a * b :=
    map_mul ((loopGroupPresheaf k H).map φ).hom g g'
  calc loopSMul a (loopSMul b (loopQuotientPoint k H T x))
      = loopSMul a (loopQuotientPoint k H T (b * x)) := congrArg _ (loopSMul_point b x)
    _ = loopQuotientPoint k H T (a * (b * x)) := loopSMul_point a (b * x)
    _ = loopQuotientPoint k H T (a * b * x) := congrArg _ (mul_assoc a b x).symm
    _ = loopSMul (a * b) (loopQuotientPoint k H T x) := (loopSMul_point (a * b) x).symm
    _ = _ := congrArg (fun c : LoopGroup k H T => loopSMul c _) hab.symm

/-- The unit loop acts trivially. -/
theorem loopSMul_one {R : CommAlgCat.{u} k} (y : (loopQuotient k H).obj R) :
    loopSMul (1 : LoopGroup k H R) y = y := by
  obtain ⟨S, hS, h⟩ := exists_cover_loopQuotientPoint y
  refine loopQuotient_ext_of_cover hS fun T φ hφ => ?_
  obtain ⟨x, hx⟩ := h T φ hφ
  rw [loopSMul_map, hx, show (loopGroupPresheaf k H).map φ (1 : LoopGroup k H R) = 1 from
    map_one ((loopGroupPresheaf k H).map φ).hom]
  exact (loopSMul_point _ _).trans (congrArg _ (one_mul x))

end AlgebraicGeometry
