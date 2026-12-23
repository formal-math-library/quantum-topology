/-
The maps of fusions and tensor products of defects as functions of elements.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.FusionLaws
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# The maps of fusions and tensor products as functions of elements

The maps of a fusion of defects, and the identification of a tensor product of defects, are normal
homomorphisms. Here what their definitions ask is said of their functions of elements, which name
no rings of operators.

## Main results

* `ConformalNet.homFun_eq_of_ranges`: normal homomorphisms are known on two families that generate.
* `ConformalNet.BicolouredNet.TensorProduct.map_first`,
  `ConformalNet.BicolouredNet.TensorProduct.map_second`: naturality on the two factors.
* `ConformalNet.BicolouredNet.Fusion.left_map_white`: white intervals act through the first defect.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

attribute [local instance 2000] homFunCoe normalFunCoe

/-- Normal homomorphisms that agree on two families of generators are equal. -/
theorem homFun_eq_of_ranges {M : VonNeumannAlgCat.{0}} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N : VonNeumannAlgebra K} {X Y : Type}
    {a : X → M.Elements} {b : Y → M.Elements} (h : M.alg.IsGeneratedBy
      (Set.range (fun x => (a x).1) ∪ Set.range fun y => (b y).1))
    (f g : NormalStarAlgHom M.alg N) (ha : ∀ x, f (a x) = g (a x)) (hb : ∀ y, f (b y) = g (b y))
    (z : M.Elements) : f z = g z :=
  Subtype.ext (DFunLike.congr_fun (IsNormalMap.eq_of_eqOn_generators (h.2 (subset_generated _))
    f.rep g.rep f.isNormal g.isNormal fun _ hs => hs.elim
      (fun ⟨x, hx⟩ => ⟨a x, hx, congrArg Subtype.val (ha x)⟩)
      fun ⟨y, hy⟩ => ⟨b y, hy, congrArg Subtype.val (hb y)⟩) z)

namespace BicolouredNet

variable {A B C : Net}

namespace TensorProduct

variable {A' B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D : BicolouredNet A B} {E : BicolouredNet A' B'} {F : BicolouredNet P Q}

/-- The identification is a bijection of elements. -/
theorem iso_bijective (tp : TensorProduct τ σ D E F) (I : BiInterval) :
    Function.Bijective fun z => tp.iso I z :=
  tp.bijective I

/-- Naturality on the first factor. -/
theorem map_first (tp : TensorProduct τ σ D E F) {I J : BiInterval} (f : BiInterval.Emb I J)
    {z : (F.alg I).Elements} {x : (D.alg I).Elements} (h : tp.iso I z = leftFactor _ x) :
    tp.iso J (F.map f z) = leftFactor _ (D.map f x) :=
  tp.map_left f z x h

/-- A white interval, on the first factor. -/
theorem white_first (tp : TensorProduct τ σ D E F) {K : Interval} {I : BiInterval}
    (g : BiInterval.WhiteEmb K I) {z : (P.alg K).Elements} {x : (A.alg K).Elements}
    (h : τ.iso K z = leftFactor _ x) : tp.iso I (F.white g z) = leftFactor _ (D.white g x) :=
  tp.white_left g z x h

/-- Naturality on the second factor. -/
theorem map_second (tp : TensorProduct τ σ D E F) {I J : BiInterval} (f : BiInterval.Emb I J)
    {z : (F.alg I).Elements} {y : (E.alg I).Elements} (h : tp.iso I z = rightFactor _ y) :
    tp.iso J (F.map f z) = rightFactor _ (E.map f y) :=
  tp.map_right f z y h

end TensorProduct

namespace Fusion

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- White intervals act through the first defect. -/
theorem left_map_white (φ : Fusion D E F) {J : Interval} {I : BiInterval}
    (g : BiInterval.WhiteEmb J I) (g' : BiInterval.WhiteEmb J I.leftPart)
    (h : ∀ x, (g'.toFun x : ℝ) = g.toFun x) (x : (A.alg J).Elements) :
    φ.left I (D.white g' x) = F.white g x :=
  φ.left_white g g' h x

end Fusion

end BicolouredNet

end ConformalNet
