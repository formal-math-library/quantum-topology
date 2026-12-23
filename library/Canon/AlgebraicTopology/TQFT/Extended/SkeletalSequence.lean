import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialCategory.FreeAdjunction
import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.AlgebraicTopology.TQFT.CobordismHypothesis.Delooping


universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SimplexCategory Topology unitInterval

namespace ContinuousMap

def IsConnective (k : ℕ) {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Prop :=
  match k with
  | 0 => ∀ y, ∃ x, Joined (f x) y
  | k + 1 => (∀ y, ∃ x, Joined (f x) y) ∧ ∀ x x' : X, IsConnective k
      (⟨fun γ => γ.map f.continuous, Path.continuous_uncurry_iff.mp
        (f.continuous.comp continuous_eval)⟩ : C(Path x x', Path (f x) (f x')))

end ContinuousMap

namespace CategoryTheory.NFoldSimplicialObject

variable {m : ℕ}

def homObjectMap {X Y : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}} (f : X ⟶ Y)
    (x y : X.obj fun _ => op ⦋0⦌) :
    homObject X x y ⟶ homObject Y ((f.app _).hom.hom x) ((f.app _).hom.hom y) :=
  Functor.whiskerRight (show homTop X x y ⟶
      homTop Y ((f.app _).hom.hom x) ((f.app _).hom.hom y) from
    { app := fun k =>
      have hv : Continuous (Subtype.val : homSpace X x y k → _) := continuous_subtype_val
      TopCat.ofHom (show C(homSpace X x y k,
          homSpace Y ((f.app _).hom.hom x) ((f.app _).hom.hom y) k) from
        { toFun := fun p =>
            ⟨((f.app ((insertCoordinate 0).obj (op ⦋0⦌, k))).hom.hom.comp p.1.1,
            (f.app ((insertCoordinate 0).obj (op ⦋1⦌, k))).hom.hom p.1.2.1,
            (f.app ((insertCoordinate 0).obj (op ⦋0⦌, k))).hom.hom.comp p.1.2.2),
            (congrArg _ p.2.1).trans (congrArg (fun g => g.hom.hom x)
              (f.naturality (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, k))))),
            (congrArg _ p.2.2.1).trans (congrArg (fun g => g.hom.hom p.1.2.1)
              (f.naturality ((insertCoordinate 0).map
                ((((δ (n := 0) 1).op, 𝟙 k) : (op ⦋1⦌, k) ⟶ (op ⦋0⦌, k)))))),
            (congrArg _ p.2.2.2.1).trans (congrArg (fun g => g.hom.hom p.1.2.1)
              (f.naturality ((insertCoordinate 0).map
                ((((δ (n := 0) 0).op, 𝟙 k) : (op ⦋1⦌, k) ⟶ (op ⦋0⦌, k)))))),
            (congrArg _ p.2.2.2.2).trans (congrArg (fun g => g.hom.hom y)
              (f.naturality (fromZero ((insertCoordinate 0).obj (op ⦋0⦌, k)))))⟩
          continuous_toFun := Continuous.subtype_mk
            (((ContinuousMap.continuous_postcomp _).comp
              (continuous_fst.comp hv)).prodMk
              (((f.app _).hom.hom.continuous.comp
                (continuous_fst.comp (continuous_snd.comp hv))).prodMk
                ((ContinuousMap.continuous_postcomp _).comp
                  (continuous_snd.comp (continuous_snd.comp hv))))) _ })
      naturality := fun k k' φ => TopCat.ext fun p => Subtype.ext (Prod.ext
        (ContinuousMap.ext fun t => congrArg (fun g => g.hom.hom (p.1.1 t)) (f.naturality
          ((insertCoordinate 0).map
            ((𝟙 (op ⦋0⦌), φ) : (op ⦋0⦌, k) ⟶ (op ⦋0⦌, k')))))
        (Prod.ext (congrArg (fun g => g.hom.hom p.1.2.1) (f.naturality
          ((insertCoordinate 0).map
            ((𝟙 (op ⦋1⦌), φ) : (op ⦋1⦌, k) ⟶ (op ⦋1⦌, k')))))
        (ContinuousMap.ext fun t => congrArg (fun g => g.hom.hom (p.1.2.2 t)) (f.naturality
          ((insertCoordinate 0).map
            ((𝟙 (op ⦋0⦌), φ) : (op ⦋0⦌, k) ⟶ (op ⦋0⦌, k'))))))) })
    TopCat.toDeltaGenerated

abbrev firstDirection (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}) :
    SimplicialObject TopCat.{u} :=
  Functor.pi' (fun j => if j = 0 then 𝟭 _ else (Functor.const _).obj (op ⦋0⦌)) ⋙ X ⋙
    DeltaGenerated.deltaGeneratedToTop

def IsEssentiallySurjective {X Y : NFoldSimplicialObject (m + 1) DeltaGenerated.{u}}
    (f : X ⟶ Y) : Prop :=
  ∀ y : (firstDirection Y) _⦋0⦌, ∃ (x : (firstDirection X) _⦋0⦌)
    (p : (firstDirection Y).MappingSpace ((f.app _).hom.hom x) y),
      (firstDirection Y).IsInvertible p.1.2.1

def IsConnective {n : ℕ} (k : ℕ) {X Y : NFoldSimplicialObject n DeltaGenerated.{u}}
    (f : X ⟶ Y) : Prop :=
  match n, k, X, Y, f with
  | 0, k, _, _, f => ContinuousMap.IsConnective k (f.app fun i => i.elim0).hom.hom
  | _ + 1, 0, _, _, f => IsEssentiallySurjective f
  | _ + 1, k + 1, X, _, f => IsEssentiallySurjective f ∧
      ∀ x x' : X.obj fun _ => op ⦋0⦌, IsConnective k (homObjectMap f x x')

def iteratedIdLoop (k : ℕ) (X : NFoldSimplicialObject (m + k) DeltaGenerated.{u})
    (x : X.obj fun _ => op ⦋0⦌) : (iteratedLooping k X x).obj fun _ => op ⦋0⦌ :=
  match k, X, x with
  | 0, _, x => x
  | k + 1, X, x => iteratedIdLoop k (homObject X x x) (idLoop X x)

def OfDelooping.iteratedLoopingAt (m : ℕ) {j : ℕ}
    (B : NFoldSimplicialObject (j + 1 + m) DeltaGenerated.{u}) (b : B.obj fun _ => op ⦋0⦌)
    (K : (iteratedLooping m B b).obj fun _ => op ⦋0⦌) :
    NFoldSimplicialObject j DeltaGenerated.{u} :=
  homObject (iteratedLooping m B b) (iteratedIdLoop m B b) K

def arityCast {a b : ℕ} (h : a = b) {X : NFoldSimplicialObject a DeltaGenerated.{u}}
    (x : X.obj fun _ => op ⦋0⦌) : Σ Y : NFoldSimplicialObject b DeltaGenerated.{u},
      Y.obj fun _ => op ⦋0⦌ := by
  subst h; exact ⟨X, x⟩

end CategoryTheory.NFoldSimplicialObject

namespace ComplementaryLemmas

/-- The map of deloopings `BC → BD` of a symmetric monoidal functor `C → D`, given as a map of
Γ-objects: at the level `(l, k)` it is the map `C⟨l⟩_k → D⟨l⟩_k`. -/
def mapDelooping {n : ℕ} {C D : SpecialSegalGammaObject.{u} n} (F : C.toGamma ⟶ D.toGamma) :
    C.delooping ⟶ D.delooping :=
  Functor.whiskerLeft _ (Functor.uncurry.map (Functor.whiskerLeft _ F))

end ComplementaryLemmas

namespace CategoryTheory

open NFoldSimplicialObject

structure PointedDeloopingSequence (n : ℕ) where
  deloop : Fin (n + 1) → NFoldSimplicialObject (n + 2) DeltaGenerated.{u}
  base : (deloop 0).obj fun _ => op ⦋0⦌
  map : ∀ i : Fin n, deloop i.castSucc ⟶ deloop i.succ

namespace PointedDeloopingSequence

variable {n : ℕ} (S : PointedDeloopingSequence.{u} n)

def baseAt (i : Fin (n + 1)) : (S.deloop i).obj fun _ => op ⦋0⦌ :=
  Fin.induction (motive := fun i => (S.deloop i).obj fun _ => op ⦋0⦌) S.base
    (fun i b => ((S.map i).app _).hom.hom b) i

def loop (S : PointedDeloopingSequence.{u} (n + 1)) : PointedDeloopingSequence.{u} n where
  deloop i := homObject (S.deloop i.succ) (S.baseAt i.succ) (S.baseAt i.succ)
  base := idLoop _ _
  map i := homObjectMap (S.map i.succ) _ _

/-- A symmetric monoidal structure on the loops `B_i = Ω_∗ X_i` of a sequence `X_0 → ⋯ → X_n` of
pointed deloopings that extends the composition of loops: symmetric monoidal (∞,n+1)-categories
`C_0, …, C_n` and symmetric monoidal functors between them, whose deloopings have the same loops as
`X_0 → ⋯ → X_n`.

The deloopings `BC_i` of the `C_i` (the monoidal product as composition, one object up to
equivalence) are compared with the `X_i` as (n+2)-fold simplicial spaces, not only through the
underlying spaces of loops: a pointed sequence `R_0 → ⋯ → R_n` maps to both, by levelwise weak
equivalences to `BC_0 → ⋯ → BC_n`, and to `X_0 → ⋯ → X_n` by maps that identify the loops at the
base points. The sequence `R` is there because a map up to homotopy from `BC_i` to `X_i` need not
come from a map of simplicial spaces.

See more: Lurie, On the classification of topological field theories, Definition 3.3.11, conditions
(1) and (2), without the connectivity. The source does not say how the product of a symmetric
monoidal (∞,k)-category is given; here it is a special Γ-object, and every `B_i` is taken as an
(∞,n+1)-category. -/
structure SymmetricStructure (S : PointedDeloopingSequence.{u} n) where
  /-- The symmetric monoidal (∞,n+1)-categories `C_i`. -/
  category : Fin (n + 1) → SpecialSegalGammaObject.{u} (n + 1)
  /-- The symmetric monoidal functors `C_i → C_{i+1}`. -/
  functor : ∀ i : Fin n, (category i.castSucc).toGamma ⟶ (category i.succ).toGamma
  /-- The pointed sequence `R_0 → ⋯ → R_n` between the deloopings and `X_0 → ⋯ → X_n`. -/
  resolution : PointedDeloopingSequence.{u} n
  /-- The maps `R_i → BC_i`. -/
  toDelooping : ∀ i, resolution.deloop i ⟶ (category i).delooping
  /-- The maps `R_i → BC_i` are levelwise weak equivalences. -/
  toDelooping_mem : ∀ i, levelwiseWeakEquivalences (n + 2) (toDelooping i)
  /-- The maps `R_i → BC_i` commute with the maps of the sequences. -/
  toDelooping_comm : ∀ i : Fin n, resolution.map i ≫ toDelooping i.succ =
    toDelooping i.castSucc ≫ ComplementaryLemmas.mapDelooping (functor i)
  /-- The maps `R_i → X_i`. -/
  toDeloop : ∀ i, resolution.deloop i ⟶ S.deloop i
  /-- The map `R_0 → X_0` keeps the base point. -/
  toDeloop_base : ((toDeloop 0).app _).hom.hom resolution.base = S.base
  /-- The maps `R_i → X_i` commute with the maps of the sequences. -/
  toDeloop_comm : ∀ i : Fin n, resolution.map i ≫ toDeloop i.succ = toDeloop i.castSucc ≫ S.map i
  /-- The maps `R_i → X_i` are levelwise weak equivalences on the loops at the base points. -/
  toDeloop_mem : ∀ i, levelwiseWeakEquivalences (n + 1)
    (homObjectMap (toDeloop i) (resolution.baseAt i) (resolution.baseAt i))

end PointedDeloopingSequence

structure SkeletalSequenceData (n : ℕ) extends PointedDeloopingSequence.{u} n where
  symmetric : toPointedDeloopingSequence.SymmetricStructure

namespace SkeletalSequenceData

variable {n : ℕ} (S : SkeletalSequenceData.{u} n)

abbrev baseAt (i : Fin (n + 1)) : (S.deloop i).obj fun _ => op ⦋0⦌ :=
  S.toPointedDeloopingSequence.baseAt i

def loop (S : SkeletalSequenceData.{u} (n + 1))
    (L : S.toPointedDeloopingSequence.loop.SymmetricStructure) : SkeletalSequenceData.{u} n where
  toPointedDeloopingSequence := S.toPointedDeloopingSequence.loop
  symmetric := L

end SkeletalSequenceData

end CategoryTheory

namespace SSet

variable {B : SSet.{u}}

def tensorEdge (μ : B ⊗ B ⟶ B) {x₀ x₁ y₀ y₁ : B _⦋0⦌} (e : Edge x₀ x₁)
    (e' : Edge y₀ y₁) : Edge (μ.app _ (x₀, y₀)) (μ.app _ (x₁, y₁)) :=
  (Edge.mk (X := B ⊗ B) (x₀ := (x₀, y₀)) (x₁ := (x₁, y₁)) (e.edge, e'.edge)
    (Prod.ext e.src_eq e'.src_eq) (Prod.ext e.tgt_eq e'.tgt_eq)).map μ

abbrev vertexHoObj (x : B _⦋0⦌) : ((truncation 2).obj B).HomotopyCategory :=
  Truncated.HomotopyCategory.mk (V := (truncation 2).obj B) x

abbrev edgeHoHom {x₀ x₁ : B _⦋0⦌} (e : Edge x₀ x₁) :=
  Truncated.HomotopyCategory.homMk (V := (truncation 2).obj B) e.toTruncated

structure DualizabilityData (B : SSet.{u}) (μ : B ⊗ B ⟶ B) extends DualityData B μ where
  [monoidal : MonoidalCategory ((truncation 2).obj B).HomotopyCategory]
  tensorObj_mk (X Y : B _⦋0⦌) :
    vertexHoObj X ⊗ vertexHoObj Y = vertexHoObj (μ.app _ (X, Y))
  tensorHom_edgeHoHom {x₀ x₁ y₀ y₁ : B _⦋0⦌} (e : Edge x₀ x₁) (e' : Edge y₀ y₁) :
    edgeHoHom e ⊗ₘ edgeHoHom e' = eqToHom (tensorObj_mk x₀ y₀) ≫
      edgeHoHom (tensorEdge μ e e') ≫ eqToHom (tensorObj_mk x₁ y₁).symm
  tensorUnit_eq : 𝟙_ _ = vertexHoObj unit
  exactPairing (X : B _⦋0⦌) : ExactPairing (vertexHoObj X) (vertexHoObj (dual X))
  coevaluation_eq (X : B _⦋0⦌) : letI := exactPairing X
    η_ _ _ = eqToHom tensorUnit_eq ≫ edgeHoHom (Edge.mk (coev X) (coev_src X) (coev_tgt X)) ≫
      eqToHom (tensorObj_mk X (dual X)).symm
  evaluation_eq (X : B _⦋0⦌) : letI := exactPairing X
    ε_ _ _ = eqToHom (tensorObj_mk (dual X) X) ≫
      edgeHoHom (Edge.mk (ev X) (ev_src X) (ev_tgt X)) ≫ eqToHom tensorUnit_eq.symm

end SSet

namespace CategoryTheory

open NFoldSimplicialObject

def NFoldSimplicialObject.IsTruncated (m : ℕ) {n : ℕ}
    (X : NFoldSimplicialObject n DeltaGenerated.{u}) : Prop :=
  match n, X with
  | 0, X => ∀ (j : ℕ) (x : X.obj fun i => i.elim0), m < j →
      Subsingleton (π_ j (X.obj fun i => i.elim0) x)
  | _ + 1, X => ∀ x y : X.obj fun _ => op ⦋0⦌, IsTruncated (m - 1) (homObject X x y)

end CategoryTheory
