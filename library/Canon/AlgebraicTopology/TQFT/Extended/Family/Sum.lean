import Canon.AlgebraicTopology.TQFT.Extended.Family
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

universe u

namespace SSet.Family

/-- The hom-categories of the homotopy 2-category `QCat` (functors and the homotopy
classes of natural transformations between them).

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
local instance homCategoryQCatSum (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C : QCat.{u}}

/-- The local system `χ` of an object `(X, χ)` of `Fam_n(C)` as an object of the
∞-category `C^X = Fun(Sing X, C)` of local systems, i.e. a functor `* ⟶ C^X` from the point.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
noncomputable def localSystemObj (A : Family C) :
    QCat.discretePoint.{u} ⟶ localSystems (TopCat.toSSet.obj A.space) C :=
  ObjectProperty.homMk (curry (CartesianMonoidalCategory.fst _ _ ≫ A.localSystem))

/-- The *finite path integral* `Sum_n(X, χ) = colim_{x ∈ X} χ(x)` of an object `(X, χ)` of
`Fam_n(C)`, as an object `* ⟶ C` of `C`: the local system `χ`, an object of `C^X`, sent by
`C_*(X; -)`, the left adjoint of the constant local system functor `δ`. The colimit is given as
the data `H` (the printed assumption that it exists); `H` also carries the right adjoint
`C^*(X; -)` of `δ` (the limit), unused here, and the printed coincidence of colimit and limit is
not assumed; the value depends on `H` only up to isomorphism. `X` is any space here, not only a
finite groupoid. The example (3.12) prints the limit instead, which is identified with the
colimit, by the norm map, when `X` is ambidextrous for `C`.
See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
noncomputable def sumObj (A : Family C) (H : LocalSystemHomology (TopCat.toSSet.obj A.space) C) :
    QCat.discretePoint.{u} ⟶ C :=
  A.localSystemObj ≫ H.homology

/-- The leg `χ(x) ⟶ Sum_n(X, χ)` of the colimit at a point `x` of `X`: the colimit leg of
`C_*(X; -)` at the object `χ`.
See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
noncomputable def sumLeg (A : Family C) (H : LocalSystemHomology (TopCat.toSSet.obj A.space) C)
    (x : (TopCat.toSSet.obj A.space) _⦋0⦌) :
    A.localSystemObj ≫ localSystemEval _ C x ⟶ A.sumObj H :=
  Bicategory.whiskerLeft A.localSystemObj (H.leg x)

/-- The universal property of the colimit `Sum_n(X, χ) = colim_{x ∈ X} χ(x)`: maps
`Sum_n(X, χ) ⟶ c` are the maps `χ ⟶ δ c` of local systems to the constant one at `c`.
See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
noncomputable def sumDesc (A : Family C) (H : LocalSystemHomology (TopCat.toSSet.obj A.space) C)
    (c : QCat.discretePoint.{u} ⟶ C) :
    (A.localSystemObj ⟶ c ≫ constLocalSystem _ C) ≃ (A.sumObj H ⟶ c) :=
  (Bicategory.Adjunction.homEquiv₂ H.homologyAdj).symm

end SSet.Family

noncomputable section

namespace SSet

local instance homCategoryQCatSumHom (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The 2-cell of the homotopy 2-category given by a homotopy `T` from `f` to `g`. -/
def QCat.twoCellOfHomotopy {A B : QCat.{u}} {f g : A ⟶ B} (T : A.obj ⊗ Δ[1] ⟶ B.obj)
    (h₀ : ι₀ ≫ T = f.hom) (h₁ : ι₁ ≫ T = g.hom) : f ⟶ g :=
  have key (i : Fin 2) (k : A.obj ⟶ B.obj)
      (h : lift (𝟙 A.obj) (const (stdSimplex.obj₀Equiv.symm i)) ≫ T = k) :
      (stdSimplex.{u}.map (SimplexCategory.δ (1 - i)) : Δ[0] ⟶ Δ[1]) ≫ curry T =
        curry (fst A.obj Δ[0] ≫ k) := by
    rw [← curry_natural_left, ← h, ← Category.assoc]
    refine congrArg (fun φ => curry (φ ≫ T)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const]
      rw [← comp_const (snd A.obj Δ[0])]
      congr 1
      apply yonedaEquiv.injective
      rw [yonedaEquiv_map, yonedaEquiv_const]
      exact stdSimplex.ext _ _ fun j => by fin_cases i <;> fin_cases j <;> rfl
  CatEnrichedOrdinary.Hom.mk (Truncated.HomotopyCategory.homMk
    { edge := yonedaEquiv (curry T)
      src_eq := congrArg yonedaEquiv (key 0 _ h₀)
      tgt_eq := congrArg yonedaEquiv (key 1 _ h₁) })

namespace Family

variable {C : QCat.{u}} {A B : Family C}

/-- The left leg of the span underlying a 1-morphism, on singular simplicial sets. -/
def Hom.fstMap (φ : A.Hom B) : TopCat.toSSet.obj φ.apex ⟶ TopCat.toSSet.obj A.space :=
  TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.fst.comp φ.toProd))

/-- The right leg of the span underlying a 1-morphism, on singular simplicial sets. -/
def Hom.sndMap (φ : A.Hom B) : TopCat.toSSet.obj φ.apex ⟶ TopCat.toSSet.obj B.space :=
  TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.snd.comp φ.toProd))

/-- A pulled back local system is the composite `p ≫ χ`, read as an object. -/
theorem localSystemObj_pullback_hom {X : SSet.{u}} (p : X ⟶ TopCat.toSSet.obj A.space) :
    (A.localSystemObj ≫ localSystemPullback p C).hom =
      curry (fst X QCat.discretePoint.obj ≫ p ≫ A.localSystem) := by
  change curry (fst _ _ ≫ A.localSystem) ≫ (pre p).app C.obj = _
  rw [curry_pre_app]
  congr 1

/-- The label of a 1-morphism, as a 2-cell between the pulled back local systems. -/
def Hom.transformationCell (φ : A.Hom B) :
    A.localSystemObj ≫ localSystemPullback φ.fstMap C ⟶
      B.localSystemObj ≫ localSystemPullback φ.sndMap C :=
  QCat.twoCellOfHomotopy (B := localSystems (TopCat.toSSet.obj φ.apex) C)
    (curry (TopCat.toSSet.obj φ.apex ◁ snd _ _ ≫ φ.transformation))
    (by
      rw [localSystemObj_pullback_hom, Hom.fstMap]
      refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
      rw [← φ.transformation_zero, ← Category.assoc, ← Category.assoc]
      refine congrArg (fun k => k ≫ φ.transformation) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp [ι₀]
      · simp [ι₀])
    (by
      rw [localSystemObj_pullback_hom, Hom.sndMap]
      refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
      rw [← φ.transformation_one, ← Category.assoc, ← Category.assoc]
      refine congrArg (fun k => k ≫ φ.transformation) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp [ι₁]
      · simp [ι₁])

/-- Constant local systems pull back to constant local systems. -/
theorem constLocalSystem_pullback {X Y : SSet.{u}} (f : X ⟶ Y) (C : QCat.{u}) :
    constLocalSystem Y C ≫ localSystemPullback f C = constLocalSystem X C := by
  apply ObjectProperty.hom_ext
  change curry (snd Y C.obj) ≫ (pre f).app C.obj = curry (snd X C.obj)
  rw [curry_pre_app, whiskerRight_snd]

open Bicategory in
/-- Pull-push: the colimit over `A` read as a limit by `norm`, restriction along the left leg,
the label, and integration over the apex by `μ` onto the colimit over `B`. -/
def Hom.sum (φ : A.Hom B) (HA : LocalSystemHomology (TopCat.toSSet.obj A.space) C)
    (HB : LocalSystemHomology (TopCat.toSSet.obj B.space) C)
    (HZ : LocalSystemHomology (TopCat.toSSet.obj φ.apex) C)
    (norm : HA.homology ⟶ HA.cohomology) (μ : HZ.cohomology ⟶ HZ.homology) :
    A.sumObj HA ⟶ B.sumObj HB :=
  HZ.integral μ
    (eqToHom ((congrArg (fun k => (A.localSystemObj ≫ HA.homology) ≫ k)
          (constLocalSystem_pullback φ.fstMap C).symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (A.localSystemObj ≫ ·) (Category.assoc _ _ _).symm))) ≫
      A.localSystemObj ◁ ((norm ▷ constLocalSystem _ C ≫ HA.cohomologyAdj.counit) ▷
        localSystemPullback φ.fstMap C ≫ (Bicategory.leftUnitor _).hom) ≫
      φ.transformationCell ≫
      B.localSystemObj ◁ ((Bicategory.leftUnitor _).inv ≫
        HB.homologyAdj.unit ▷ localSystemPullback φ.sndMap C) ≫
      eqToHom (((congrArg (B.localSystemObj ≫ ·) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _).symm).trans
        (congrArg (fun k => (B.localSystemObj ≫ HB.homology) ≫ k)
          (constLocalSystem_pullback φ.sndMap C))))

end Family


/-- Pullback of local systems is functorial. -/
theorem localSystemPullback_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (C : QCat.{u}) :
    localSystemPullback g C ≫ localSystemPullback f C = localSystemPullback (f ≫ g) C := by
  apply ObjectProperty.hom_ext
  change (pre g).app C.obj ≫ (pre f).app C.obj = (pre (f ≫ g)).app C.obj
  rw [pre_map]
  rfl

namespace Family

variable {C : QCat.{u}}

/-- Pullback of the local system of `A` along `p : T → A.space`. -/
def pullbackObj (A : Family C) {T : TopCat.{u}} (p : C(T, A.space)) :
    QCat.discretePoint.{u} ⟶ localSystems (TopCat.toSSet.obj T) C :=
  A.localSystemObj ≫ localSystemPullback (TopCat.toSSet.map (TopCat.ofHom p)) C

/-- Pulling back twice is pulling back along the composite. -/
theorem pullbackObj_comp (A : Family C) {S T : TopCat.{u}} (f : C(S, T)) (p : C(T, A.space)) :
    A.pullbackObj p ≫ localSystemPullback (TopCat.toSSet.map (TopCat.ofHom f)) C =
      A.pullbackObj (p.comp f) := by
  refine (Category.assoc _ _ _).trans (congrArg (A.localSystemObj ≫ ·)
    ((localSystemPullback_comp _ _ _).trans ?_))
  rw [← Functor.map_comp]
  rfl

open Bicategory in
/-- A 2-cell of pulled back local systems, pulled back once more along `f : S → T`. -/
def pullbackCell {A B : Family C} {S T : TopCat.{u}} {p : C(T, A.space)} {q : C(T, B.space)}
    (γ : A.pullbackObj p ⟶ B.pullbackObj q) (f : C(S, T)) :
    A.pullbackObj (p.comp f) ⟶ B.pullbackObj (q.comp f) :=
  eqToHom (A.pullbackObj_comp f p).symm ≫
    γ ▷ localSystemPullback (TopCat.toSSet.map (TopCat.ofHom f)) C ≫
    eqToHom (B.pullbackObj_comp f q)

/-- The transport of the local system of `A` along a homotopy of maps into `A.space`. -/
def homotopyCell (A : Family C) {T : TopCat.{u}} {p q : C(T, A.space)} (K : p.Homotopy q) :
    A.pullbackObj p ⟶ A.pullbackObj q :=
  let k : T ⊗ TopCat.I.{u} ⟶ A.space := TopCat.ofHom ⟨fun t => K (t.2.down, t.1), by fun_prop⟩
  QCat.twoCellOfHomotopy (B := localSystems (TopCat.toSSet.obj T) C)
    (curry (TopCat.toSSet.obj T ◁ snd _ _ ≫ TopCat.toSSet.obj T ◁ stdSimplex.toSSetObjI ≫
      Functor.LaxMonoidal.μ TopCat.toSSet T TopCat.I ≫ TopCat.toSSet.map k ≫ A.localSystem))
    (by
      have hk : TopCat.ofHom p = TopCat.ι₀ ≫ k := by ext t; exact (K.apply_zero t).symm
      rw [pullbackObj, localSystemObj_pullback_hom, hk, Functor.map_comp,
        ← stdSimplex.ι₀_whiskerLeft_toSSetObjI_μ]
      refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
      simp only [← Category.assoc]
      congr 4)
    (by
      have hk : TopCat.ofHom q = TopCat.ι₁ ≫ k := by ext t; exact (K.apply_one t).symm
      rw [pullbackObj, localSystemObj_pullback_hom, hk, Functor.map_comp,
        ← stdSimplex.ι₁_whiskerLeft_toSSetObjI_μ]
      refine (curry_natural_left _ _).symm.trans (congrArg curry ?_)
      simp only [← Category.assoc]
      congr 4)

end Family

end SSet

namespace SSet.Family

open Bicategory

local instance homCategoryQCatCell (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C : QCat.{u}}

/-- A 1-morphism of families with its label taken up to homotopy: a correspondence with a 2-cell
between the pulled back local systems. -/
structure Cell (A B : Family C) where
  toCorrespondence : TopCat.Correspondence A.space B.space
  cell : A.pullbackObj (ContinuousMap.fst.comp toCorrespondence.toProd) ⟶
    B.pullbackObj (ContinuousMap.snd.comp toCorrespondence.toProd)

variable {A B D A' B' : Family C}

/-- A 1-morphism with its label taken up to homotopy. -/
def Hom.toCell (φ : A.Hom B) : Cell A B := ⟨⟨φ.apex, φ.toProd⟩, φ.transformationCell⟩

/-- The identity cell. -/
def Cell.id (A : Family C) : Cell A A := ⟨TopCat.Correspondence.id A.space, 𝟙 _⟩

/-- The composite over the homotopy fibre product: the two labels, joined by transport along
the path between the middle points. -/
def Cell.comp (φ : Cell A B) (ψ : Cell B D) : Cell A D where
  toCorrespondence := φ.toCorrespondence.comp ψ.toCorrespondence
  cell :=
    let π₁ : C((φ.toCorrespondence.comp ψ.toCorrespondence).apex, φ.toCorrespondence.apex) :=
      ⟨fun t => t.1.1, continuous_fst.comp continuous_subtype_val⟩
    let π₂ : C((φ.toCorrespondence.comp ψ.toCorrespondence).apex, ψ.toCorrespondence.apex) :=
      ⟨fun t => t.1.2.2, (continuous_snd.comp continuous_snd).comp continuous_subtype_val⟩
    let K : ((ContinuousMap.snd.comp φ.toCorrespondence.toProd).comp π₁).Homotopy
        ((ContinuousMap.fst.comp ψ.toCorrespondence.toProd).comp π₂) :=
      { toFun := fun x => x.2.1.2.1 x.1
        continuous_toFun :=
          (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).eval
            continuous_fst
        map_zero_left := fun t => t.2.1
        map_one_left := fun t => t.2.2 }
    pullbackCell φ.cell π₁ ≫ B.homotopyCell K ≫ pullbackCell ψ.cell π₂

/-- The two cells agree along a homotopy equivalence of their apexes over the two ends. -/
def Cell.Equivalent (φ ψ : Cell A B) : Prop :=
  ∃ (e : ContinuousMap.HomotopyEquiv φ.toCorrespondence.apex ψ.toCorrespondence.apex)
    (K : (ψ.toCorrespondence.toProd.comp e.toFun).Homotopy φ.toCorrespondence.toProd),
    pullbackCell ψ.cell e.toFun ≫
        B.homotopyCell ((ContinuousMap.Homotopy.refl ContinuousMap.snd).comp K) =
      A.homotopyCell ((ContinuousMap.Homotopy.refl ContinuousMap.fst).comp K) ≫ φ.cell

/-- An equivalence of families: a homotopy equivalence of spaces and an isomorphism of the local
systems over it. -/
structure Equiv (A B : Family C) where
  toHomotopyEquiv : ContinuousMap.HomotopyEquiv A.space B.space
  cell : A.pullbackObj (ContinuousMap.id _) ≅ B.pullbackObj toHomotopyEquiv.toFun

/-- A cell moved along equivalences of its two ends. -/
def Cell.map (φ : Cell A B) (eA : Equiv A A') (eB : Equiv B B') : Cell A' B' where
  toCorrespondence := φ.toCorrespondence.map eA.toHomotopyEquiv.toFun eB.toHomotopyEquiv.toFun
  cell :=
    pullbackCell eA.cell.inv (ContinuousMap.fst.comp φ.toCorrespondence.toProd) ≫ φ.cell ≫
      pullbackCell eB.cell.hom (ContinuousMap.snd.comp φ.toCorrespondence.toProd)

end SSet.Family

namespace SSet

local instance homCategoryQCatTarget (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- A functor `X → C` as an object of `Fun(X, C)`. -/
def vertexObj {X : SSet.{u}} {C : QCat.{u}} (f : X ⟶ C.obj) :
    QCat.discretePoint.{u} ⟶ localSystems X C :=
  ObjectProperty.homMk (curry (CartesianMonoidalCategory.fst _ _ ≫ f))

open MonoidalCategory in
/-- A product and a unit on `C`, associative, unital and commutative up to natural isomorphism. -/
structure TensorTarget (C : QCat.{u}) where
  tensor : C.obj ⊗ C.obj ⟶ C.obj
  one : C.obj _⦋0⦌
  tensor_assoc : Nonempty (vertexObj ((α_ C.obj C.obj C.obj).hom ≫ C.obj ◁ tensor ≫ tensor) ≅
    vertexObj (tensor ▷ C.obj ≫ tensor))
  tensor_unit : Nonempty (vertexObj (lift (const one) (𝟙 C.obj) ≫ tensor) ≅ vertexObj (𝟙 C.obj))
  tensor_comm : Nonempty (vertexObj ((β_ C.obj C.obj).hom ≫ tensor) ≅ vertexObj tensor)

end SSet
