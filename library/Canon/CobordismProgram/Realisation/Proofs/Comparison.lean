import Canon.CobordismProgram.Realisation.Proofs.Fibrant
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ConstantExtension

/-!
# Coherent transformations into diagrams constant in the multi-indices

For diagrams `F` on `E × (Δⁿ)ᵒᵖ` and `H` on `E`, with Kan values, the coherent transformations
from the diagonal of `F` to `H` are weakly equivalent to those from `F` to the pullback of `H`,
by one map natural in `F` and in `H`.

The powers `k ↦ H ^ (Δ[k₁] × ⋯ × Δ[kₙ])` map to the cobar construction of the pullback: the prism
of a string under `(e, k)` evaluates at the first vertices of the string, which form a simplex of
the product of simplices.  Both are injectively fibrant and receive the pullback by weak
equivalences.

## Main results

* `CobordismProgram.comparison n F H`, with `comparison_precomp`, `comparison_postcomp`.
* `CobordismProgram.isWeakEquivalence_comparison`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open Canon (InjectiveReplacement.obj InjectiveReplacement.prism mapSpace)

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace CobordismProgram

variable {n : ℕ} {E : Type} [SmallCategory E]

/-- The projection forgetting the multi-index. -/
abbrev forgetIndex (n : ℕ) (E : Type) [SmallCategory E] :
    E × (Fin n → SimplexCategory)ᵒᵖ ⥤ E :=
  CategoryTheory.Prod.fst E (Fin n → SimplexCategory)ᵒᵖ

/-! ### First vertices of a string -/

section First

variable {x : E × (Fin n → SimplexCategory)ᵒᵖ} {m : ℕ}
  (σ : ComposableArrows (E × (Fin n → SimplexCategory)ᵒᵖ) m) (a : x ⟶ σ.left)

/-- The image in the simplex `x.2 i` of the first vertex of the `j`-th index of a string. -/
def firstPoint (i : Fin n) (j : Fin (m + 1)) : Fin ((x.2.unop i).len + 1) :=
  ((a ≫ σ.map (homOfLE (Fin.zero_le j))).2.unop i).toOrderHom 0

/-- The first vertices increase along a string. -/
theorem firstPoint_monotone (i : Fin n) : Monotone (firstPoint σ a i) := fun j j' h ↦ by
  have e : a ≫ σ.map (homOfLE (Fin.zero_le j')) =
      (a ≫ σ.map (homOfLE (Fin.zero_le j))) ≫ σ.map (homOfLE h) :=
    (congrArg (a ≫ ·) (σ.map_comp (homOfLE (Fin.zero_le j)) (homOfLE h))).trans
      (Category.assoc _ _ _).symm
  unfold firstPoint
  rw [e]
  exact ((a ≫ σ.map (homOfLE (Fin.zero_le j))).2.unop i).toOrderHom.monotone (Fin.zero_le _)

/-- The first vertices of a string, as a map into the product of simplices. -/
def firstVertices : (Δ[m] : SSet.{0}) ⟶ (shape (diagonalIndex n)).obj x.2.unop where
  app q := ↾fun t ↦ (shapeEquiv (diagonalIndex n)).symm fun i ↦
    (SSet.stdSimplex.objEquiv t : q.unop ⟶ ⦋m⦌) ≫
      SimplexCategory.mkHom ⟨firstPoint σ a i, firstPoint_monotone σ a i⟩
  naturality q q' f := by
    ext t
    refine Equiv.ulift.injective (funext fun i ↦ ?_)
    exact Category.assoc f.unop (SSet.stdSimplex.objEquiv t) _

/-- The first vertices of a restricted string are those of the string. -/
theorem map_firstVertices {m' : ℕ} (θ : (⦋m'⦌ : SimplexCategory) ⟶ ⦋m⦌) :
    SSet.stdSimplex.map θ ≫ firstVertices σ a =
      firstVertices (Canon.InjectiveReplacement.restrict σ θ)
        (a ≫ Canon.InjectiveReplacement.firstMap σ θ) := by
  ext q t
  refine Equiv.ulift.injective (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun p ↦ ?_)))
  change firstPoint σ a i (θ.toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom p)) =
    firstPoint (Canon.InjectiveReplacement.restrict σ θ)
      (a ≫ Canon.InjectiveReplacement.firstMap σ θ) i
      ((SSet.stdSimplex.objEquiv t).toOrderHom p)
  set j := (SSet.stdSimplex.objEquiv t).toOrderHom p
  unfold firstPoint
  refine congrArg (fun b : x ⟶ σ.obj (θ.toOrderHom j) ↦ (b.2.unop i).toOrderHom 0) ?_
  exact (congrArg (a ≫ ·) (σ.map_comp (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
    (homOfLE (θ.toOrderHom.monotone (Fin.zero_le j))))).trans (Category.assoc _ _ _).symm

/-- The first vertices seen from an earlier index. -/
theorem firstVertices_map {x' : E × (Fin n → SimplexCategory)ᵒᵖ} (b : x' ⟶ x) :
    firstVertices σ a ≫ (shape (diagonalIndex n)).map b.2.unop = firstVertices σ (b ≫ a) := by
  ext q t
  refine Equiv.ulift.injective (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun p ↦ ?_)))
  change (b.2.unop i).toOrderHom (firstPoint σ a i ((SSet.stdSimplex.objEquiv t).toOrderHom p)) =
    firstPoint σ (b ≫ a) i ((SSet.stdSimplex.objEquiv t).toOrderHom p)
  unfold firstPoint
  rw [Category.assoc]
  rfl

end First

/-! ### Powers and the cobar construction -/

variable {H H' : E ⥤ SSet.{0}}

/-- A product of a power with a simplex maps to the product of the power with a product of
simplices and the simplex, by the first vertices. -/
noncomputable def pairFirst {x : E × (Fin n → SimplexCategory)ᵒᵖ} {m : ℕ}
    (σ : ComposableArrows (E × (Fin n → SimplexCategory)ᵒᵖ) m) (a : x ⟶ σ.left) (C : SSet.{0}) :
    C ⊗ (Δ[m] : SSet.{0}) ⟶ ((shape (diagonalIndex n)).obj x.2.unop ⊗ C) ⊗ Δ[m] :=
  lift (lift (snd _ _ ≫ firstVertices σ a) (fst _ _)) (snd _ _)

/-- Taking first vertices is natural in the parameters. -/
theorem whiskerRight_pairFirst {x : E × (Fin n → SimplexCategory)ᵒᵖ} {m : ℕ}
    (σ : ComposableArrows (E × (Fin n → SimplexCategory)ᵒᵖ) m) (a : x ⟶ σ.left) {C C' : SSet.{0}}
    (c : C ⟶ C') :
    c ▷ (Δ[m] : SSet.{0}) ≫ pairFirst σ a C' =
      pairFirst σ a C ≫ ((shape (diagonalIndex n)).obj x.2.unop ◁ c) ▷ Δ[m] :=
  rfl

/-- Taking first vertices is natural in the index. -/
theorem pairFirst_whiskerRight {x x' : E × (Fin n → SimplexCategory)ᵒᵖ} {m : ℕ}
    (σ : ComposableArrows (E × (Fin n → SimplexCategory)ᵒᵖ) m) (a : x ⟶ σ.left) (b : x' ⟶ x)
    (C : SSet.{0}) :
    pairFirst σ a C ≫ ((shape (diagonalIndex n)).map b.2.unop ▷ C) ▷ Δ[m] =
      pairFirst σ (b ≫ a) C := by
  rw [pairFirst, pairFirst, ← firstVertices_map σ a b]
  rfl

variable (H) in
/-- The evaluation of the power of the cobar construction of `H` at an index. -/
noncomputable def evalPower (x : E × (Fin n → SimplexCategory)ᵒᵖ) :
    (shape (diagonalIndex n)).obj x.2.unop ⊗
      (singOver (diagonalIndex n) (InjectiveReplacement.obj H)).obj x ⟶
        (InjectiveReplacement.obj H).obj x.1 :=
  uncurry (𝟙 ((ihom ((shape (diagonalIndex n)).obj x.2.unop)).obj
    ((InjectiveReplacement.obj H).obj x.1)))

variable (n H) in
/-- The prisms of the map from powers to the cobar construction of the pullback. -/
noncomputable def powerFamily (x : E × (Fin n → SimplexCategory)ᵒᵖ) :
    Canon.InjectiveReplacement.Family (forgetIndex n E ⋙ H) x
      ((singOver (diagonalIndex n) (InjectiveReplacement.obj H)).obj x) :=
  ⟨fun _ σ a ↦ pairFirst σ a _ ≫
      InjectiveReplacement.prism (evalPower H x) (σ ⋙ forgetIndex n E) a.1,
    fun m N σ a θ ↦ by
    refine Eq.trans ?_ (((congrArg (pairFirst (Canon.InjectiveReplacement.restrict σ θ)
      (a ≫ Canon.InjectiveReplacement.firstMap σ θ) _ ≫ ·)
      (Canon.InjectiveReplacement.prism_restrict (evalPower H x) (σ ⋙ forgetIndex n E) a.1 θ)).trans
        (Category.assoc _ _ _).symm))
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ InjectiveReplacement.prism (evalPower H x) (σ ⋙ forgetIndex n E) a.1) ?_
    rw [pairFirst, pairFirst, ← map_firstVertices σ a θ]
    rfl⟩

variable (H) in
/-- The evaluation of powers is natural in the index. -/
theorem whiskerLeft_evalPower {x x' : E × (Fin n → SimplexCategory)ᵒᵖ} (b : x ⟶ x') :
    (shape (diagonalIndex n)).obj x'.2.unop ◁
        (singOver (diagonalIndex n) (InjectiveReplacement.obj H)).map b ≫ evalPower H x' =
      (shape (diagonalIndex n)).map b.2.unop ▷
          (singOver (diagonalIndex n) (InjectiveReplacement.obj H)).obj x ≫ evalPower H x ≫
        (InjectiveReplacement.obj H).map b.1 := by
  let P := (MonoidalClosed.pre ((shape (diagonalIndex n)).map b.2.unop)).app
    ((InjectiveReplacement.obj H).obj x.1)
  let R :=
    (ihom ((shape (diagonalIndex n)).obj x'.2.unop)).map ((InjectiveReplacement.obj H).map b.1)
  have hS : (singOver (diagonalIndex n) (InjectiveReplacement.obj H)).map b = P ≫ R := rfl
  refine ((uncurry_natural_left _ _).symm.trans (congrArg uncurry
    ((Category.comp_id _).trans
      (hS.trans ((congrArg (· ≫ R) (Category.id_comp P)).symm))))).trans ?_
  refine (uncurry_natural_right (𝟙 _ ≫ P) ((InjectiveReplacement.obj H).map b.1)).trans ?_
  exact (congrArg (· ≫ (InjectiveReplacement.obj H).map b.1)
    (uncurry_pre_app _ (𝟙 _) ((shape (diagonalIndex n)).map b.2.unop))).trans (Category.assoc _ _ _)

variable (n H) in
/-- The map from powers of the cobar construction to the cobar construction of the pullback. -/
noncomputable def powerToCobar :
    singOver (diagonalIndex n) (InjectiveReplacement.obj H) ⟶
      InjectiveReplacement.obj (forgetIndex n E ⋙ H) where
  app x := Canon.InjectiveReplacement.Family.homEquiv (powerFamily n H x)
  naturality x x' b := by
    refine Canon.InjectiveReplacement.hom_ext fun m σ a ↦ ?_
    refine ((Canon.InjectiveReplacement.prism_comp
      ((singOver (diagonalIndex n) (InjectiveReplacement.obj H)).map b)
      (Canon.InjectiveReplacement.Family.homEquiv (powerFamily n H x')) σ a).trans
      (congrArg ((singOver (diagonalIndex n) (InjectiveReplacement.obj H)).map b ▷ Δ[m] ≫ ·)
        (Canon.InjectiveReplacement.prism_homEquiv (powerFamily n H x') σ a))).trans ?_
    refine Eq.trans ?_ ((Canon.InjectiveReplacement.prism_comp_map
      (Canon.InjectiveReplacement.Family.homEquiv (powerFamily n H x)) b σ a).trans
      (Canon.InjectiveReplacement.prism_homEquiv (powerFamily n H x) σ (b ≫ a))).symm
    refine ((Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ InjectiveReplacement.prism (evalPower H x') (σ ⋙ forgetIndex n E) a.1)
      (whiskerRight_pairFirst σ a
        ((singOver (diagonalIndex n) (InjectiveReplacement.obj H)).map b))).trans
          (Category.assoc _ _ _))).trans ?_
    refine (congrArg (pairFirst σ a _ ≫ ·)
      ((Canon.InjectiveReplacement.prism_comp
        _ (evalPower H x') (σ ⋙ forgetIndex n E) a.1).symm.trans
      ((congrArg (fun φ ↦ InjectiveReplacement.prism φ (σ ⋙ forgetIndex n E) a.1)
        (whiskerLeft_evalPower H b)).trans
      ((Canon.InjectiveReplacement.prism_comp _ _ _ _).trans
        (congrArg ((shape (diagonalIndex n)).map b.2.unop ▷ _ ▷ Δ[m] ≫ ·)
          (Canon.InjectiveReplacement.prism_comp_map (evalPower H x) b.1
            (σ ⋙ forgetIndex n E) a.1)))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ InjectiveReplacement.prism (evalPower H x) (σ ⋙ forgetIndex n E) (b.1 ≫ a.1))
      (pairFirst_whiskerRight σ a b _))

/-- A map into powers given on a product with a product of simplices. -/
theorem prism_comp_powerToCobar {x : E × (Fin n → SimplexCategory)ᵒᵖ} {C : SSet.{0}}
    (c : C ⟶ (singOver (diagonalIndex n) (InjectiveReplacement.obj H)).obj x) {m : ℕ}
    (σ : ComposableArrows (E × (Fin n → SimplexCategory)ᵒᵖ) m) (a : x ⟶ σ.left) :
    InjectiveReplacement.prism (c ≫ (powerToCobar n H).app x) σ a =
      pairFirst σ a C ≫ InjectiveReplacement.prism
        (uncurry c : (shape (diagonalIndex n)).obj x.2.unop ⊗ C ⟶
          (InjectiveReplacement.obj H).obj x.1) (σ ⋙ forgetIndex n E) a.1 := by
  refine (Canon.InjectiveReplacement.prism_comp c _ σ a).trans ?_
  refine (congrArg (c ▷ Δ[m] ≫ ·) (Canon.InjectiveReplacement.prism_homEquiv
    (powerFamily n H x) σ a)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ InjectiveReplacement.prism
    (evalPower H x) (σ ⋙ forgetIndex n E) a.1) (whiskerRight_pairFirst σ a c))).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (pairFirst σ a C ≫ ·)
    (Canon.InjectiveReplacement.prism_comp ((shape (diagonalIndex n)).obj x.2.unop ◁ c)
      (evalPower H x) (σ ⋙ forgetIndex n E) a.1).symm)).trans ?_
  have e : (shape (diagonalIndex n)).obj x.2.unop ◁ c ≫ evalPower H x =
      (uncurry c :
        (shape (diagonalIndex n)).obj x.2.unop ⊗ C ⟶ (InjectiveReplacement.obj H).obj x.1) :=
    (uncurry_natural_left c _).symm.trans (congrArg uncurry (Category.comp_id c))
  exact congrArg (fun φ : (shape (diagonalIndex n)).obj x.2.unop ⊗ C ⟶
    (InjectiveReplacement.obj H).obj x.1 ↦
      pairFirst σ a C ≫ InjectiveReplacement.prism φ (σ ⋙ forgetIndex n E) a.1) e

variable (n) in
/-- The constant maps from a diagram into its powers. -/
noncomputable def constPower (H : E ⥤ SSet.{0}) :
    forgetIndex n E ⋙ H ⟶ singOver (diagonalIndex n) H where
  app x := Canon.constantFamilyMaps ((shape (diagonalIndex n)).obj x.2.unop) (H.obj x.1)
  naturality x x' b := by
    let c := Canon.constantFamilyMaps ((shape (diagonalIndex n)).obj x.2.unop) (H.obj x.1)
    let P := (MonoidalClosed.pre ((shape (diagonalIndex n)).map b.2.unop)).app (H.obj x.1)
    refine uncurry_injective ((uncurry_natural_left _ _).trans ?_)
    refine Eq.trans ?_ ((congrArg uncurry (Category.assoc c P
      ((ihom ((shape (diagonalIndex n)).obj x'.2.unop)).map (H.map b.1)))).symm.trans
        rfl)
    refine Eq.trans ?_ (uncurry_natural_right (c ≫ P) (H.map b.1)).symm
    refine Eq.trans ?_ (congrArg (· ≫ H.map b.1)
      (uncurry_pre_app (H.obj x.1) c ((shape (diagonalIndex n)).map b.2.unop))).symm
    refine (congrArg (_ ≫ ·) (uncurry_curry _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun t ↦ (_ ≫ t) ≫ H.map b.1) (uncurry_curry _)).symm
    ext q ⟨t, y⟩
    rfl

/-- The product of simplices contracts onto its zero vertex. -/
theorem isWeakEquivalence_shape_toUnit (k : Fin n → SimplexCategory) :
    HigherCat.IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from ((shape (diagonalIndex n)).obj k)) := by
  let x₀ : (Δ[0] : SSet.{0}) ⟶ (shape (diagonalIndex n)).obj k :=
    SSet.const ((shapeEquiv (diagonalIndex n)).symm fun i ↦ (⦋0⦌ : SimplexCategory).const (k i) 0)
  let h : (shape (diagonalIndex n)).obj k ⊗ Δ[1] ⟶ (shape (diagonalIndex n)).obj k :=
    { app := fun q ↦ ↾fun se ↦ (shapeEquiv (diagonalIndex n)).symm fun i ↦
        SimplexCategory.mkHom
          ⟨fun p ↦ if (SSet.stdSimplex.objEquiv se.2).toOrderHom p = 0 then 0
            else (shapeEquiv (diagonalIndex n) se.1 i).toOrderHom p, fun p p' hp ↦ by
            have h₁ := (SSet.stdSimplex.objEquiv se.2).toOrderHom.monotone hp
            have h₂ := (shapeEquiv (diagonalIndex n) se.1 i).toOrderHom.monotone hp
            dsimp only
            split_ifs with a b b
            exacts [le_rfl, Fin.zero_le _, absurd (le_antisymm (b ▸ h₁) (Fin.zero_le _)) a, h₂]⟩
      naturality := fun q q' f ↦ by
        ext ⟨s, e⟩
        rfl }
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ x₀ (Eq.symm ?_)
    (congrArg HigherCat.HomotopyClass.mk (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine (HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds h ?_ ?_)).symm
  · ext q s
    rfl
  · ext q s
    refine Equiv.ulift.injective (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun p ↦ ?_)))
    exact if_neg (t := (0 : Fin ((k i).len + 1))) (show ¬((1 : Fin 2) = 0) by decide)

/-- The constant maps into powers are weak equivalences, between Kan complexes. -/
theorem isWeakEquivalence_constPower (hH : ∀ e, SSet.KanComplex (H.obj e)) :
    Canon.IsLevelwiseWeakEquivalence (constPower n H) := fun x ↦ by
  have := hH x.1
  let p : ((shape (diagonalIndex n)).obj x.2.unop) _⦋0⦌ :=
    (shapeEquiv (diagonalIndex n)).symm fun i ↦ (⦋0⦌ : SimplexCategory).const (x.2.unop i) 0
  let P : (Δ[0] : SSet.{0}) ⟶ (shape (diagonalIndex n)).obj x.2.unop := SSet.const p
  have hp : HigherCat.IsWeakEquivalence P := by
    refine (isWeakEquivalence_shape_toUnit x.2.unop).of_comp_right ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (P ≫ _) (𝟙 _)]
    exact HigherCat.isWeakEquivalence_id _
  have hpt : HigherCat.IsWeakEquivalence
      (Canon.evalVertex (SSet.stdSimplex.obj₀Equiv.symm 0) (H.obj x.1) :
        (ihom (Δ[0] : SSet.{0})).obj (H.obj x.1) ⟶ H.obj x.1) := by
    have : IsIso (Canon.constantFamilyMaps (Δ[0] : SSet.{0}) (H.obj x.1)) :=
      inferInstance
    refine (HigherCat.isWeakEquivalence_of_isIso
      (Canon.constantFamilyMaps (Δ[0] : SSet.{0}) (H.obj x.1))).of_comp_left ?_
    rw [Canon.constantFamilyMaps_evalVertex]
    exact HigherCat.isWeakEquivalence_id _
  have he : HigherCat.IsWeakEquivalence (Canon.evalVertex p (H.obj x.1)) := by
    have := (hp.pre_app (H.obj x.1)).comp hpt
    rw [Canon.pre_evalVertex] at this
    exact this
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 (he.of_comp_right ?_)
  change HigherCat.IsWeakEquivalence
    (Canon.constantFamilyMaps _ (H.obj x.1) ≫ Canon.evalVertex p (H.obj x.1))
  rw [Canon.constantFamilyMaps_evalVertex]
  exact HigherCat.isWeakEquivalence_id _

/-- The constant maps followed by the map to the cobar construction are the constant families. -/
theorem unit_constPower_powerToCobar :
    Functor.whiskerLeft (forgetIndex n E) (Canon.InjectiveReplacement.unit H) ≫
        constPower n (InjectiveReplacement.obj H) ≫ powerToCobar n H =
      Canon.InjectiveReplacement.unit (forgetIndex n E ⋙ H) := by
  refine NatTrans.ext (funext fun x ↦ Canon.InjectiveReplacement.hom_ext fun m σ a ↦ ?_)
  let U : H.obj x.1 ⟶ (InjectiveReplacement.obj H).obj x.1 :=
    (Canon.InjectiveReplacement.unit H).app x.1
  let C := Canon.constantFamilyMaps ((shape (diagonalIndex n)).obj x.2.unop)
    ((InjectiveReplacement.obj H).obj x.1)
  let R := (shape (diagonalIndex n)).obj x.2.unop
  have e : uncurry (U ≫ C) = snd R (H.obj x.1) ≫ U :=
    ((uncurry_natural_left U C).trans (congrArg (R ◁ U ≫ ·) (uncurry_curry _))).trans
      (CartesianMonoidalCategory.whiskerLeft_snd _ _)
  refine Eq.trans (congrArg (fun c ↦ InjectiveReplacement.prism c σ a)
    (Category.assoc U C ((powerToCobar n H).app x)).symm) ?_
  refine (prism_comp_powerToCobar (H := H) (U ≫ C) σ a).trans ?_
  refine (congrArg (fun φ : R ⊗ H.obj x.1 ⟶ (InjectiveReplacement.obj H).obj x.1 ↦
    pairFirst σ a _ ≫ InjectiveReplacement.prism φ (σ ⋙ forgetIndex n E) a.1) e).trans ?_
  refine (congrArg (pairFirst σ a _ ≫ ·) (Canon.InjectiveReplacement.prism_comp (snd R _) U
    (σ ⋙ forgetIndex n E) a.1)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  ext l ⟨y, t⟩
  rfl

/-- The map from powers to the cobar construction is a levelwise weak equivalence. -/
theorem isWeakEquivalence_powerToCobar (hH : ∀ e, SSet.KanComplex (H.obj e)) :
    Canon.IsLevelwiseWeakEquivalence (powerToCobar n H) := fun x ↦ by
  have hR := fun e ↦ (Canon.InjectiveReplacement.isInjectivelyFibrant hH).kanComplex_obj e
  have e : (Canon.InjectiveReplacement.unit H).app x.1 ≫
      (constPower n (InjectiveReplacement.obj H)).app x ≫ (powerToCobar n H).app x =
      (Canon.InjectiveReplacement.unit (forgetIndex n E ⋙ H)).app x :=
    NatTrans.congr_app (unit_constPower_powerToCobar (n := n) (H := H)) x
  have h₁ : Canon.IsWeakEquivalence ((Canon.InjectiveReplacement.unit H).app x.1 ≫
      (constPower n (InjectiveReplacement.obj H)).app x ≫ (powerToCobar n H).app x) := by
    rw [e]
    exact Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ x
  exact (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_constPower hR x)).1
    ((Canon.IsWeakEquivalence.comp_iff_right
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit H x.1)).1 h₁)

/-- The map on powers induced by a map of diagrams. -/
noncomputable def singOverMap (p : H ⟶ H') :
    singOver (diagonalIndex n) H ⟶ singOver (diagonalIndex n) H' :=
  Functor.whiskerLeft (CategoryTheory.Prod.swap _ _)
    (Functor.uncurry.map (Functor.whiskerLeft (shape (diagonalIndex n)).op
      (Functor.whiskerLeft MonoidalClosed.internalHom
        ((Functor.whiskeringLeft _ _ _).map p))))

/-- The map to the cobar construction is natural in the diagram. -/
theorem powerToCobar_natural (β : H ⟶ H') :
    singOverMap (Canon.InjectiveReplacement.map β) ≫ powerToCobar n H' =
      powerToCobar n H ≫
        Canon.InjectiveReplacement.map (Functor.whiskerLeft (forgetIndex n E) β) := by
  refine NatTrans.ext (funext fun x ↦ Canon.InjectiveReplacement.hom_ext fun m σ a ↦ ?_)
  let R := (shape (diagonalIndex n)).obj x.2.unop
  let P := (Canon.InjectiveReplacement.map β).app x.1
  have e : uncurry ((ihom R).map P) = evalPower H x ≫ P :=
    (congrArg uncurry (Category.id_comp ((ihom R).map P)).symm).trans (uncurry_natural_right _ _)
  have hS : (singOverMap (n := n) (Canon.InjectiveReplacement.map β)).app x = (ihom R).map P := rfl
  refine Eq.trans (congrArg (fun c ↦ InjectiveReplacement.prism (c ≫ (powerToCobar n H').app x) σ a)
    hS) ?_
  refine (prism_comp_powerToCobar (H := H') ((ihom R).map P) σ a).trans ?_
  refine (congrArg (fun φ : R ⊗ (ihom R).obj ((InjectiveReplacement.obj H).obj x.1) ⟶
    (InjectiveReplacement.obj H').obj x.1 ↦
      pairFirst σ a _ ≫ InjectiveReplacement.prism φ (σ ⋙ forgetIndex n E) a.1) e).trans ?_
  refine Eq.trans ?_ (congrArg (fun c ↦ c ≫ β.app σ.right.1)
    (Canon.InjectiveReplacement.prism_homEquiv (powerFamily n H x) σ a)).symm
  ext l ⟨y, t⟩
  rfl

/-- The adjunction is natural in the target. -/
theorem diagonalOverEquiv_singOverMap {F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (u : F ⟶ singOver (diagonalIndex n) H) (p : H ⟶ H') :
    diagonalOverEquiv F H' (u ≫ singOverMap p) = diagonalOverEquiv F H u ≫ p :=
  NatTrans.ext (funext fun e ↦ diagonalEquiv_comp_map (sliceToSing u e) (p.app e))

/-! ### The comparison -/

variable (n) in
/-- **Coherent transformations out of a realisation**, compared with those into a diagram constant
in the multi-indices. -/
noncomputable def comparison (F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (H : E ⥤ SSet.{0}) :
    HigherCat.coherentNat ((diagonalAlongOver (diagonalIndex n) E).obj F) H ⟶
      HigherCat.coherentNat F (forgetIndex n E ⋙ H) :=
  (HigherCat.Bridge.coherentNatIso _ H).hom ≫
    (mapSpaceSingOverIso F (InjectiveReplacement.obj H)).inv ≫
      mapSpace.postcomp F (powerToCobar n H) ≫
        (HigherCat.Bridge.coherentNatIso F _).inv

/-- The comparison is a weak equivalence when the values of the target are Kan complexes. -/
theorem isWeakEquivalence_comparison (F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (hH : ∀ e, SSet.KanComplex (H.obj e)) :
    HigherCat.IsWeakEquivalence (comparison n F H) := by
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant hH
  have hD := Canon.InjectiveReplacement.isInjectivelyFibrant (Y := forgetIndex n E ⋙ H)
    fun x ↦ hH x.1
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((HigherCat.isWeakEquivalence_of_isIso _).comp
      (((HigherCat.Bridge.isWeakEquivalence_iff _).1
        (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
          (isWeakEquivalence_powerToCobar hH) (isInjectivelyFibrant_singOver n hR) hD F)).comp
        (HigherCat.isWeakEquivalence_of_isIso _)))

/-- The comparison is natural in the source. -/
theorem comparison_precomp {F F' : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (α : F' ⟶ F)
    (H : E ⥤ SSet.{0}) :
    HigherCat.coherentNat.precomp ((diagonalAlongOver (diagonalIndex n) E).map α) H ≫
        comparison n F' H =
      comparison n F H ≫ HigherCat.coherentNat.precomp α (forgetIndex n E ⋙ H) := by
  have h₁ := HigherCat.Bridge.precomp_coherentNatIso
    ((diagonalAlongOver (diagonalIndex n) E).map α) H
  have h₂ : mapSpace.precomp ((diagonalAlongOver (diagonalIndex n) E).map α)
        (InjectiveReplacement.obj H) ≫
      (mapSpaceSingOverIso F' (InjectiveReplacement.obj H)).inv =
      (mapSpaceSingOverIso F (InjectiveReplacement.obj H)).inv ≫
        mapSpace.precomp α (singOver (diagonalIndex n) (InjectiveReplacement.obj H)) := by
    rw [Iso.comp_inv_eq, Category.assoc, precomp_mapSpaceSingOverIso, Iso.inv_hom_id_assoc]
  have h₃ : mapSpace.precomp α (singOver (diagonalIndex n) (InjectiveReplacement.obj H)) ≫
      mapSpace.postcomp F' (powerToCobar n H) =
      mapSpace.postcomp F (powerToCobar n H) ≫
        mapSpace.precomp α (InjectiveReplacement.obj (forgetIndex n E ⋙ H)) :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      Category.assoc (Functor.whiskerRight α (tensorRight (SSet.stdSimplex.obj l.unop))) φ
        (powerToCobar n H)
  have h₄ : mapSpace.precomp α (InjectiveReplacement.obj (forgetIndex n E ⋙ H)) ≫
      (HigherCat.Bridge.coherentNatIso F' _).inv =
      (HigherCat.Bridge.coherentNatIso F _).inv ≫
        HigherCat.coherentNat.precomp α (forgetIndex n E ⋙ H) := by
    rw [Iso.comp_inv_eq, Category.assoc, HigherCat.Bridge.precomp_coherentNatIso,
      Iso.inv_hom_id_assoc]
  simp only [comparison, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

/-- The comparison is natural in the target. -/
theorem comparison_postcomp (F : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (β : H ⟶ H') :
    HigherCat.coherentNat.postcomp ((diagonalAlongOver (diagonalIndex n) E).obj F) β ≫
        comparison n F H' =
      comparison n F H ≫
        HigherCat.coherentNat.postcomp F (Functor.whiskerLeft (forgetIndex n E) β) := by
  have h₁ := HigherCat.Bridge.postcomp_coherentNatIso
    ((diagonalAlongOver (diagonalIndex n) E).obj F) β
  have h₂ : mapSpace.postcomp ((diagonalAlongOver (diagonalIndex n) E).obj F)
        (Canon.InjectiveReplacement.map β) ≫
      (mapSpaceSingOverIso F (InjectiveReplacement.obj H')).inv =
      (mapSpaceSingOverIso F (InjectiveReplacement.obj H)).inv ≫
        mapSpace.postcomp F (singOverMap (Canon.InjectiveReplacement.map β)) := by
    rw [Iso.comp_inv_eq, Category.assoc, eq_comm, Iso.inv_comp_eq]
    exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      diagonalOverEquiv_singOverMap φ _
  have h₃ : mapSpace.postcomp F (singOverMap (Canon.InjectiveReplacement.map β)) ≫
      mapSpace.postcomp F (powerToCobar n H') =
      mapSpace.postcomp F (powerToCobar n H) ≫ mapSpace.postcomp F
        (Canon.InjectiveReplacement.map (Functor.whiskerLeft (forgetIndex n E) β)) := by
    rw [← Canon.mapSpace.postcomp_comp, ← Canon.mapSpace.postcomp_comp, powerToCobar_natural]
  have h₄ : mapSpace.postcomp F
        (Canon.InjectiveReplacement.map (Functor.whiskerLeft (forgetIndex n E) β)) ≫
      (HigherCat.Bridge.coherentNatIso F _).inv =
      (HigherCat.Bridge.coherentNatIso F _).inv ≫
        HigherCat.coherentNat.postcomp F (Functor.whiskerLeft (forgetIndex n E) β) := by
    rw [Iso.comp_inv_eq, Category.assoc, HigherCat.Bridge.postcomp_coherentNatIso,
      Iso.inv_hom_id_assoc]
  simp only [comparison, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

end CobordismProgram
