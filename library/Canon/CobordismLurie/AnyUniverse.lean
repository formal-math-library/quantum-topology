import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.SingularCompHom
import Canon.Lemmas.CobordismGeneral.Semilinear
import Canon.Topology.ClassifyingReduction

/-!
# Bordisms and actions lifted to the universe of the target

The bordisms, the orthogonal group and the bundle of frames of a small space are small, while the
target of a field theory may lie in any universe `w`. This file lifts the former to that universe
and gives the maps of the cobordism hypothesis there: evaluation at the framed point, restriction
along the frames, and the passage to homotopy fixed points of a structure group.

## Main definitions

* `CobordismLurie.liftSSet X`: a small simplicial set in the universe `w`.
* `CobordismLurie.liftGamma A`: a small `Γ`-object in the universe `w`.
* `CobordismLurie.liftedEvalPoint n C`: evaluation of lifted framed theories at the point.
* `CobordismLurie.liftedFramedAction`, `CobordismLurie.liftedCompHom`: the actions of `O(n)` and
  of a structure group on lifted framed theories.
* `CobordismLurie.liftedFrame`: the pairing of lifted framed bordisms with frames.
* `CobordismLurie.liftedEvalFrames n E C`: restriction of lifted `(X, E)`-theories along frames.
* `CobordismLurie.liftedTheoriesToFixedPoints`: restriction followed by pullback along a principal
  bundle with weakly contractible total space, the equivariant maps out of which are the homotopy
  fixed points.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord

namespace CobordismLurie

/-- The simplicial set in the universe `w` with the same simplices, faces and degeneracies as a
small simplicial set `X`.

See more: standard textbooks
Convention: small objects enter a larger universe through Mathlib's lifting functor. -/
def liftSSet (X : SSet.{0}) : SSet.{w} :=
  SSet.uliftFunctor.{w, 0}.obj X

/-- The map of lifted simplicial sets given by a map of small ones. -/
def liftSSet.map {X Y : SSet.{0}} (f : X ⟶ Y) : liftSSet.{w} X ⟶ liftSSet.{w} Y :=
  SSet.uliftFunctor.{w, 0}.map f

/-- The map of lifted simplicial sets given by a pairing of small ones. -/
def liftSSet.pairing {X S Y : SSet.{0}} (j : X ⊗ S ⟶ Y) :
    liftSSet.{w} X ⊗ liftSSet.{w} S ⟶ liftSSet.{w} Y where
  app c := ↾fun p => ULift.up (j.app c (ULift.down p.1, ULift.down p.2))
  naturality c d θ := by
    ext p
    exact congrArg ULift.up
      (congrArg (fun f => f (ULift.down p.1, ULift.down p.2)) (j.naturality θ))

/-- The simplicial group in the universe `w` of a small simplicial group, with the same product,
unit and inverse on simplices. -/
instance liftSSet.grpObj (G : SSet.{0}) [GrpObj G] : GrpObj (liftSSet.{w} G) where
  one :=
    { app := fun c => ↾fun _ => ULift.up (oneApp G c)
      naturality := fun c d θ => by
        ext p
        exact congrArg ULift.up (map_oneApp G θ).symm }
  mul := liftSSet.pairing (MonObj.mul (X := G))
  one_mul := by
    ext c p
    exact congrArg ULift.up (oneApp_mulApp G (ULift.down p.2))
  mul_one := by
    ext c p
    exact congrArg ULift.up (mulApp_oneApp G (ULift.down p.1))
  mul_assoc := by
    ext c p
    exact congrArg ULift.up
      (mulApp_assoc G (ULift.down p.1.1) (ULift.down p.1.2) (ULift.down p.2))
  inv := liftSSet.map (GrpObj.inv (X := G))
  left_inv := by
    ext c p
    exact congrArg ULift.up (invApp_mulApp G (ULift.down p))
  right_inv := by
    ext c p
    exact congrArg ULift.up (mulApp_invApp G (ULift.down p))

/-- An action of a small simplicial group on a small simplicial set, in the universe `w`. -/
instance liftSSet.modObj (G X : SSet.{0}) [GrpObj G] [ModObj G X] :
    ModObj (liftSSet.{w} G) (liftSSet.{w} X) where
  smul := liftSSet.pairing (ModObj.smul (M := G) (X := X))
  one_smul := by
    ext c p
    exact congrArg ULift.up (oneApp_smulApp G X (ULift.down p.2))
  mul_smul := by
    ext c p
    exact congrArg ULift.up
      (mulApp_smulApp G X (ULift.down p.1.1) (ULift.down p.1.2) (ULift.down p.2))

/-- The lift of an equivariant map is equivariant. -/
theorem liftSSet.isModHom_map {G X Y : SSet.{0}} [GrpObj G] [ModObj G X] [ModObj G Y] (f : X ⟶ Y)
    [IsModHom G f] : IsModHom (liftSSet.{w} G) (liftSSet.map.{w} f) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun c g x => congrArg ULift.up
    ((isModHom_iff_smulApp G X Y f).1 inferInstance c (ULift.down g) (ULift.down x))

/-- The lift of a homomorphism of small simplicial groups commutes with the products. -/
theorem liftSSet.mul_map {G H : SSet.{0}} [GrpObj G] [GrpObj H] (φ : G ⟶ H) [IsMonHom φ] :
    MonObj.mul (X := liftSSet.{w} G) ≫ liftSSet.map.{w} φ =
      (liftSSet.map.{w} φ ⊗ₘ liftSSet.map.{w} φ) ≫ MonObj.mul (X := liftSSet.{w} H) := by
  ext c p
  exact congrArg ULift.up
    (congrArg (fun f => f.app c (ULift.down p.1, ULift.down p.2)) (IsMonHom.mul_hom φ))

/-- The lift of a homomorphism of small simplicial groups is a homomorphism. -/
instance liftSSet.isMonHom_map {G H : SSet.{0}} [GrpObj G] [GrpObj H] (φ : G ⟶ H) [IsMonHom φ] :
    IsMonHom (liftSSet.map.{w} φ) where
  one_hom := by
    ext c p
    exact congrArg ULift.up (congrArg (fun f => f.app c PUnit.unit) (IsMonHom.one_hom φ))
  mul_hom := liftSSet.mul_map φ

/-- A small `Γ`-object in `n`-uple simplicial spaces as one in the universe `w`: every space
keeps its simplices and every structure map acts on them as before.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: the bordisms are small and the target may lie in any universe (Remark 2.4.2 tells small from large); the bordisms are lifted by Mathlib's lifting functor, level by level. -/
def liftGamma {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0}

section Action

variable {n : ℕ} (G : SSet.{0}) [GrpObj G] (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
  [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]

/-- An action on the levels of a small `Γ`-object gives one on the lifted levels. -/
instance liftGamma.modObj (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ModObj (liftSSet.{w} G) (((liftGamma.{w} A).obj m).obj k) :=
  liftSSet.modObj G ((A.obj m).obj k)

/-- The simplicial structure maps of a lifted `Γ`-object are equivariant if those of the small
one are. -/
instance liftGamma.isModHom_map
    [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
      IsModHom G ((A.obj m).map g)]
    (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k') :
    IsModHom (liftSSet.{w} G) (((liftGamma.{w} A).obj m).map g) :=
  liftSSet.isModHom_map ((A.obj m).map g)

/-- The maps of a lifted `Γ`-object induced by pointed maps are equivariant if those of the
small one are. -/
instance liftGamma.isModHom_app
    [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsModHom G ((A.map f).app k)]
    (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsModHom (liftSSet.{w} G) (((liftGamma.{w} A).map f).app k) :=
  liftSSet.isModHom_map ((A.map f).app k)

end Action

/-- Evaluation at the framed point of the theories on the lifted framed bordisms, with values in
a `Γ`-object `C` of any universe: the map of spaces of objects that sends `Z` to its value at
the lift of the point with its standard framing.

See more: lurie-classification-tft-cobordism-hypothesis p.43
Convention: the map on spaces of objects, the levels (0, …, 0), for the uncompleted bordisms; for a target that is not complete these spaces need not be the underlying ∞-groupoids. -/
noncomputable def liftedEvalPoint (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core ⟶ (C.obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj C (ULift.up (PBordFrGamma.point n))

/-- The action of the orthogonal group `O(n)` on the space of theories on the lifted framed
bordisms: the lift of a simplex `g` of the group sends a theory `Z` to `M ↦ Z (g⁻¹ • M)`, the
group changing the framings of `M`.

See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the group acts on the left through its lifted singular simplicial group; theories are functors out of the uncompleted lifted bordisms, in place of a completion, and form level zero of the functor space. -/
noncomputable abbrev liftedFramedAction (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ModObj
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
      (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core :=
  symmMonoidalFun.modObj
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrGamma n n)) C (op (zeroIndex n))

/-- The orthogonal group acts on the space of lifted framed theories. -/
noncomputable instance liftedFramedAction.instCore (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ModObj
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
      (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core :=
  liftedFramedAction n C

section Frames

variable (n : ℕ) {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The pairing of the lifted framed bordisms with the lifted frames of `E` into the lifted
`(X, E)`-bordisms: a simplex of framed bordisms and a simplex of frames go to the same bordisms,
over each parameter mapped to the base point of the frame, with the framing followed by the
isometry of the frame.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: Remark 2.4.19 states this for the point; the pairing with every framed bordism and every parameter is the library's extension, needed to restrict functors and agreeing with the Remark at the point; families are over extended simplices. -/
noncomputable def liftedFrame (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K ⊗
        liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace) ⟶
      ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).obj K :=
  liftSSet.pairing (PBordFrGamma.frame (n := n) (d := n) E m K)

/-- The lifted pairing with the frames commutes with the simplicial structure maps. -/
theorem liftedFrame_map (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K') :
    ((liftGamma.{w} (PBordFrGamma n n)).obj m).map g ▷ _ ≫ liftedFrame n E m K' =
      liftedFrame n E m K ≫
        ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).map g := by
  ext c p
  exact congrArg ULift.up (congrArg (fun f => f.app c (ULift.down p.1, ULift.down p.2))
    (PBordFrGamma.frame_map (E := E) m g))

/-- The lifted pairing with the frames commutes with the maps induced by pointed maps. -/
theorem liftedFrame_app (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((liftGamma.{w} (PBordFrGamma n n)).map f).app K ▷ _ ≫ liftedFrame n E m' K =
      liftedFrame n E m K ≫
        ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).map f).app K := by
  ext c p
  exact congrArg ULift.up (congrArg (fun f' => f'.app c (ULift.down p.1, ULift.down p.2))
    (PBordFrGamma.frame_app (E := E) f K))

/-- The lifted pairing does not change when the orthogonal group acts on both arguments. -/
theorem liftedFrame_smulApp (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))).obj c)
    (x : (((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K).obj c)
    (s : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj c) :
    (liftedFrame n E m K).app c (smulApp _ _ g x, smulApp _ _ g s) =
      (liftedFrame n E m K).app c (x, s) :=
  congrArg ULift.up
    (PBordFrGamma.frame_smulApp m K c (ULift.down g) (ULift.down x) (ULift.down s))

/-- Restriction of the theories on the lifted `(X, E)`-bordisms along the orthonormal frames of
`E`, with values in a `Γ`-object `C` of any universe. A simplex `T` goes to the equivariant
family that sends a simplex `β` of lifted frames to `M ↦ T (M, β)`, where the framed bordism `M`
gets the base points of `β` as its map to `X` and its framing followed by the isometries of `β`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the map of Remark 2.4.19 alone, bordisms uncompleted, in place of a completion; C∼ with its action is the space of framed theories, O(n)'s lifted simplicial group acting through the framings; frames enter by lifted singular complexes on extended simplices. -/
noncomputable def liftedEvalFrames (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⟶
      (equivariantHom
          (liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
          (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace))
          (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core).toSSet :=
  equivariantHom.curry
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (symmMonoidalFun.pair (liftedFrame n E) (liftedFrame_map n E) (liftedFrame_app n E) C)
    fun c T g β => symmMonoidalFun.pair_smulApp
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
      (liftedFrame n E) (liftedFrame_map n E) (liftedFrame_app n E) (liftedFrame_smulApp n E)
      C c T g β

variable {n}

/-- The action of a topological group `G` on the space of lifted framed theories through a
continuous homomorphism `χ : G → O(n)` and the action of `O(n)` on the framings.

See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: G acts by its lifted singular simplicial group, a simplex g as the simplex χ ∘ g of orthogonal matrices does; C∼ is replaced by the space of framed theories. -/
noncomputable abbrev liftedCompHom (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core :=
  Mod.scalarRestriction
    (liftSSet.map.{w} (extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ)))) _

/-- The lifted map to the frames of a classifying pair of `χ` is equivariant along the lift of
`χ`. -/
theorem liftSSet.frameMap_smulApp {G : Type} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ} {P : Type}
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    CobordismGeneral.IsSemilinear
      (liftSSet.map.{w} (extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ))))
      (liftSSet.map.{w} (extSing.map ⟨φ, hφ.2.2.1⟩)) :=
  fun _ g p => congrArg ULift.up (ContinuousMap.ext fun s => hφ.2.2.2.2
    ((ULift.down g : C(_, G)) s) ((ULift.down p : C(_, P)) s))

/-- The map `Z ↦ Z (pt₊)` from the theories on the lifted `(X, E)`-bordisms to the homotopy fixed
points `Map_G(EG, F)` of `G` on the space `F` of lifted framed theories, for a classifying pair of
`χ : G → O(n)` (`Bundle.IsClassifyingReduction`): a principal bundle `pr : P → X` whose weakly
contractible total space is `EG`, so that `X` is `BG`, and a map `φ` to the frames of `E`. A
theory `Z` goes to the equivariant family that sends a simplex `p` of `P` to the framed theory
`M ↦ Z (M, φ ∘ p)`: restriction along the frames, then pullback along `φ`. So at the point the
family takes at `p` the value of `Z` at the point with the structure of the frame `φ p`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: freed-cobordism-hypothesis p.28
See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: the map F ↦ F(pt₊) of Remark 2.4.19 and (6.12) alone, so C is any Γ-object; EG is P, weakly contractible, not asked CW, by its lifted singular complex; C∼ with its action is the space of framed theories, by (6.9), G acting via χ; objects of functors on lifted uncompleted bordisms. -/
noncomputable def liftedTheoriesToFixedPoints (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {P : Type} [TopologicalSpace P]
    [MulAction G P] [ContinuousSMul G P]
    {pr : P → X} {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedCompHom C χ
    (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⟶
      (equivariantHom (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core).toSSet :=
  letI := liftedCompHom C χ
  liftedEvalFrames n E C ≫
    CobordismGeneral.restrictAlong
      (φ := liftSSet.map.{w} (extSing.map (χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ))))
      (liftSSet.map.{w} (extSing.map ⟨φ, hφ.2.2.1⟩))
      (liftSSet.frameMap_smulApp E hφ)
      (fun _ _ _ => rfl)

end Frames

end CobordismLurie
