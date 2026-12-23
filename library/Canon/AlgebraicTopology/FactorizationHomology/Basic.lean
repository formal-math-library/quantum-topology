import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Discs, oriented manifolds, and algebras on discs

We orient a smooth manifold by attaching to every point a sign, which compares the orientation
with the preferred chart at that point. An embedding is orientation-preserving if its Jacobian
sign accounts for the change between the sign at a point and the sign at its image. Oriented
finitary `n`-manifolds and these embeddings make up the category `OrientedMfld n`; it has spaces
of embeddings, and disjoint union is a symmetric monoidal structure on it. Inside it,
`IsDiscUnion.FullSubcategory` is the full subcategory on finite disjoint unions of `ℝⁿ`.

* Oriented manifolds: `SmoothMfld.Orientation`, `OrientedMfld`, `OrientedMfld.euclidean`.
* Spaces of embeddings: `SmoothMfld.smoothCompactOpen`, `OrientedMfld.embeddingSpace`.
* Discs: `OrientedMfld.IsDiscUnion`, `Disc.euclidean`.
* Isotopy-invariant algebras on discs in an ordinary symmetric monoidal category, together with
  their modules: `IsotopyDiscAlgebra`, `DiscModule`.

The file `Basic.FramedEnAlgebra` treats the case of a symmetric monoidal ∞-category as target:
framed `E_n`-algebras and factorization homology.
-/

open CategoryTheory MonoidalCategory Limits
open Manifold Topology
open scoped ContDiff

noncomputable section

universe v u

namespace SmoothMfld

variable {n : ℕ}

/-- The Jacobian sign of `h` at `p`. Using the preferred charts at `p` and `h p` to identify both
tangent spaces with `ℝⁿ`, it is the sign of the determinant of the derivative, so it vanishes
exactly when that derivative fails to be invertible. -/
def jacobianSign {M N : SmoothMfld n} (h : M.carrier → N.carrier) (p : M.carrier) :
    SignType :=
  SignType.sign
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) h p : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).det

/-- The identity map has Jacobian sign `1` everywhere. -/
theorem jacobianSign_id (M : SmoothMfld n) (p : M.carrier) :
    jacobianSign (M := M) (N := M) id p = 1 := by
  have hone : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 :=
    LinearMap.det_id
  unfold jacobianSign
  erw [mfderiv_id]
  exact (congrArg _ hone).trans sign_one

/-- Chain rule for Jacobian signs: they multiply under composition. -/
theorem jacobianSign_comp {M N P : SmoothMfld n}
    {f : M.carrier → N.carrier} {g : N.carrier → P.carrier} {p : M.carrier}
    (dg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g (f p))
    (df : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p) :
    jacobianSign (N := P) (g ∘ f) p =
      jacobianSign g (f p) * jacobianSign f p := by
  unfold jacobianSign
  erw [mfderiv_comp p dg df]
  refine Eq.trans ?_ (sign_mul _ _)
  refine congrArg _ ?_
  exact LinearMap.det_comp _ _

/-- The inclusion of the left summand has Jacobian sign `1`. -/
theorem jacobianSign_inl (A B : SmoothMfld n) (a : A.carrier) :
    jacobianSign (M := A) (N := A.sum B) Sum.inl a = 1 := by
  have hone : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 :=
    LinearMap.det_id
  unfold jacobianSign
  erw [mfderiv_sumInl (p := Sum.inl a)]
  exact (congrArg _ hone).trans sign_one

/-- The inclusion of the right summand has Jacobian sign `1`. -/
theorem jacobianSign_inr (A B : SmoothMfld n) (b : B.carrier) :
    jacobianSign (M := B) (N := A.sum B) Sum.inr b = 1 := by
  have hone : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).det = 1 :=
    LinearMap.det_id
  unfold jacobianSign
  erw [mfderiv_sumInr]
  exact (congrArg _ hone).trans sign_one

/-- Morphisms of smooth manifolds are differentiable at every point. -/
theorem mdifferentiableAt_hom {M N : SmoothMfld n} (e : M ⟶ N) (p : M.carrier) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e p := by
  have hsmooth := e.2.2.contMDiff
  exact hsmooth.mdifferentiableAt (by simp)

/-- An orientation of a smooth `n`-manifold `M`: at each point a sign, `1` or `-1`, saying
whether the preferred chart there is positive. It is coherent: pulled back along any open
embedding `φ` of `ℝⁿ` into `M`, that is, multiplied by the Jacobian sign of `φ`, it is locally
constant.

See more: cooke-excision-skein-categories p.22 -/
structure Orientation
    (M : SmoothMfld n) where
  sign (p : M.carrier) : SignType
  sign_ne_zero : ∀ p : M.carrier, sign p ≠ 0
  isLocallyConstant : ∀ ψ : euclidean n ⟶ M,
    IsLocallyConstant fun v : EuclideanSpace ℝ (Fin n) =>
      sign (ψ v) * jacobianSign (M := euclidean n) ψ v

/-- The left summand of a disjoint union, viewed as an open piece of it. The inverse map has to be
defined on the right summand too, and sends all of it to the chosen point `a₀`. -/
def inlPartialDiffeomorph (A B : SmoothMfld n) (a₀ : A.carrier) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) A.carrier (A.sum B).carrier ∞ where
  toFun := Sum.inl
  invFun := Sum.elim id (Function.const _ a₀)
  source := Set.univ
  target := Set.range Sum.inl
  map_source' := fun a _ => Set.mem_range_self a
  map_target' _ _ := Set.mem_univ _
  left_inv' := fun _ _ => rfl
  right_inv' := by
    rintro _ ⟨a, rfl⟩
    rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inl
  contMDiffOn_toFun := (ContMDiff.inl (n := ∞)).contMDiffOn
  contMDiffOn_invFun := (contMDiff_id.sumElim contMDiff_const).contMDiffOn

/-- The right summand of a disjoint union, viewed as an open piece of it. The inverse map has to be
defined on the left summand too, and sends all of it to the chosen point `b₀`. -/
def inrPartialDiffeomorph (A B : SmoothMfld n) (b₀ : B.carrier) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) B.carrier (A.sum B).carrier ∞ where
  toFun := Sum.inr
  invFun := Sum.elim (Function.const _ b₀) id
  source := Set.univ
  target := Set.range Sum.inr
  map_source' := fun b _ => Set.mem_range_self b
  map_target' _ _ := Set.mem_univ _
  left_inv' := fun _ _ => rfl
  right_inv' := by
    rintro _ ⟨b, rfl⟩
    rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inr
  contMDiffOn_toFun := (ContMDiff.inr (n := ∞)).contMDiffOn
  contMDiffOn_invFun := (contMDiff_const.sumElim contMDiff_id).contMDiffOn

/-- If the image of an embedding of `ℝⁿ` lies in the source of a partial diffeomorphism `G`, then
following it by `G` gives an embedding again. -/
theorem exists_hom_eq_comp {Y X : SmoothMfld n} (e : euclidean n ⟶ X)
    (G : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X.carrier Y.carrier ∞)
    (hG : ∀ v, e v ∈ G.source) :
    ∃ k : euclidean n ⟶ Y, ∀ v, k v = G (e v) := by
  have hinj : Function.Injective (G ∘ e) := by
    intro v w hvw
    refine e.2.1.injective ?_
    exact (G.left_inv' (hG v)).symm.trans ((congrArg G.invFun hvw).trans (G.left_inv' (hG w)))
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (G ∘ e) := fun v =>
    (e.2.2 v).comp (hg := G.isLocalDiffeomorphAt _ _ _ (hG v))
  exact ⟨homMk _ (.of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj
    hloc.isOpenMap) hloc, fun _ => rfl⟩

/-- Since `ℝⁿ` is connected, an embedding of it into a disjoint union meets only one summand. -/
theorem forall_mem_range_inl_or_inr {A B : SmoothMfld n} (e : euclidean n ⟶ A.sum B) :
    (∀ v, e v ∈ Set.range (Sum.inl : A.carrier → A.carrier ⊕ B.carrier)) ∨
      ∀ v, e v ∈ Set.range (Sum.inr : B.carrier → A.carrier ⊕ B.carrier) := by
  have hcont := e.2.1.continuous
  have hclopen : IsClopen (e ⁻¹' Set.range (Sum.inl : A.carrier → A.carrier ⊕ B.carrier)) :=
    ⟨isClosed_range_inl.preimage hcont, isOpen_range_inl.preimage hcont⟩
  rcases isClopen_iff.1 hclopen with hnone | hall
  · refine Or.inr fun v => ?_
    rcases hv : e v with a | b
    · exact absurd ((Set.ext_iff.1 hnone v).1 ⟨a, hv.symm⟩) (Set.notMem_empty v)
    · exact ⟨b, rfl⟩
  · refine Or.inl fun v => ?_
    have hv := Set.eq_univ_iff_forall.1 hall v
    exact hv

/-- Orientations `oA` and `oB` of two manifolds give one of their disjoint union, equal to `oA` on
the left summand and to `oB` on the right one. -/
def Orientation.sum {M B : SmoothMfld n} (oA : Orientation M) (oB : Orientation B) :
    Orientation (M.sum B) where
  sign := Sum.elim oA.sign oB.sign
  sign_ne_zero := by
    rintro (a | b)
    · exact oA.sign_ne_zero a
    · exact oB.sign_ne_zero b
  isLocallyConstant e := by
    -- Coherence along `e` follows from coherence on a summand `K` through which `e` factors.
    have transfer {K : SmoothMfld n} (oK : Orientation K) (j : K.carrier → (M.sum B).carrier)
        (hj : ∀ p, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n)) j p)
        (hJ : ∀ p, jacobianSign (M := K) j p = 1)
        (hs : ∀ p, Sum.elim oA.sign oB.sign (j p) = oK.sign p)
        (k : euclidean n ⟶ K) (hk : ∀ v, j (k v) = e v) :
        IsLocallyConstant fun v : EuclideanSpace ℝ (Fin n) =>
          Sum.elim oA.sign oB.sign (e v) * jacobianSign (M := euclidean n) e v := by
      have hfactor : j ∘ k = (e : _ → _) := funext hk
      have hconst := oK.isLocallyConstant k
      convert hconst using 1
      funext v
      have hjac : jacobianSign (M := euclidean n) (N := M.sum B) e v =
          jacobianSign (M := euclidean n) k v := by
        rw [← hfactor]
        refine (jacobianSign_comp (hj _) (mdifferentiableAt_hom k v)).trans ?_
        rw [hJ, one_mul]
      rw [← hk v, hs, hjac]
    rcases forall_mem_range_inl_or_inr e with hl | hr
    · obtain ⟨a, -⟩ := hl 0
      obtain ⟨k, hk⟩ := exists_hom_eq_comp e (inlPartialDiffeomorph M B a).symm hl
      refine transfer oA Sum.inl (fun _ => (ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp))
        (jacobianSign_inl M B) (fun _ => rfl) k fun v => ?_
      rw [hk v]
      exact (inlPartialDiffeomorph M B a).right_inv' (hl v)
    · obtain ⟨b, -⟩ := hr 0
      obtain ⟨k, hk⟩ := exists_hom_eq_comp e (inrPartialDiffeomorph M B b).symm hr
      refine transfer oB Sum.inr (fun _ => (ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp))
        (jacobianSign_inr M B) (fun _ => rfl) k fun v => ?_
      rw [hk v]
      exact (inrPartialDiffeomorph M B b).right_inv' (hr v)

/-- The empty manifold carries a unique orientation, given here. -/
def Orientation.empty (d : ℕ) : Orientation (empty d) where
  sign := Empty.elim
  sign_ne_zero p := p.elim
  isLocallyConstant e := (e (0 : EuclideanSpace ℝ (Fin d))).elim

/-- The weak `C^∞` (smooth compact-open) topology on the maps `M → N`. A subbasic open set is
given by a smooth map `f`, charts `e` and `e'`, a compact `K` inside `e` mapped by `f` inside
`e'`, an order `r` and `ε > 0`: it holds the maps sending `K` inside `e'` whose derivatives up to
order `r` in these charts are `ε`-close on `K` to those of `f`. It is defined on all maps, the
derivatives of a map that is not smooth being those of `iteratedFDeriv`; spaces of embeddings
get the induced topology.

See more: cooke-excision-skein-categories p.22 -/
abbrev smoothCompactOpen (X Y : SmoothMfld n) :
    TopologicalSpace (X.carrier → Y.carrier) :=
  .generateFrom {W | ∃ (h : X.carrier → Y.carrier)
    (a : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin n)))
    (b : OpenPartialHomeomorph Y.carrier (EuclideanSpace ℝ (Fin n)))
    (K : Set X.carrier) (r : ℕ) (ε : ℝ),
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ h ∧
      a ∈ atlas (EuclideanSpace ℝ (Fin n)) X.carrier ∧
      b ∈ atlas (EuclideanSpace ℝ (Fin n)) Y.carrier ∧
      IsCompact K ∧ K ⊆ a.source ∧ Set.MapsTo h K b.source ∧
      0 < ε ∧ W = {k | Set.MapsTo k K b.source ∧ ∀ p ∈ K, ∀ i ≤ r,
        ‖iteratedFDeriv ℝ i (b ∘ k ∘ a.symm) (a p) -
          iteratedFDeriv ℝ i (b ∘ h ∘ a.symm) (a p)‖ < ε}}

end SmoothMfld

/-- An oriented manifold: a finitary smooth `d`-manifold together with an orientation of it. -/
structure OrientedMfld (d : ℕ) extends SmoothMfld d where
  orientation : toSmoothMfld.Orientation

namespace OrientedMfld

variable {n : ℕ}

open SmoothMfld

/-- The composite of two orientation-preserving maps preserves orientations. -/
theorem sign_comp {M N P : SmoothMfld n}
    {o : Orientation M} {o' : Orientation N} {o'' : Orientation P}
    {f : M.carrier → N.carrier}
    {g : N.carrier → P.carrier}
    (dg : ∀ q,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g q)
    (df : ∀ p,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f p)
    (sg : ∀ q, o''.sign (g q) = o'.sign q * jacobianSign g q)
    (sf : ∀ p, o'.sign (f p) = o.sign p * jacobianSign f p)
    (p : M.carrier) :
    o''.sign (g (f p)) =
      o.sign p * jacobianSign (M := M) (N := P) (g ∘ f) p := by
  rw [jacobianSign_comp (dg _) (df p), sg, sf, mul_comm (jacobianSign g (f p)), mul_assoc]

/-- Oriented manifolds form a category, with the open embeddings that preserve orientations as
morphisms. -/
instance instCategory :
    Category (OrientedMfld n) where
  Hom X Y := {e : X.toSmoothMfld ⟶ Y.toSmoothMfld //
    ∀ p, Y.orientation.sign (e p) =
      X.orientation.sign p * jacobianSign (M := X.toSmoothMfld) e p}
  id X := ⟨𝟙 _, fun p => (mul_one _).symm.trans (congrArg _ (jacobianSign_id _ p).symm)⟩
  comp e k := ⟨e.1 ≫ k.1, fun p =>
    sign_comp (f := ⇑e.1) (g := ⇑k.1)
      (mdifferentiableAt_hom k.1) (mdifferentiableAt_hom e.1) k.2 e.2 p⟩

/-- The forgetful functor from oriented manifolds to smooth manifolds. -/
def toSmooth (d : ℕ) : OrientedMfld d ⥤ SmoothMfld d where
  obj := OrientedMfld.toSmoothMfld
  map e := e.1

instance : (toSmooth n).Faithful := ⟨fun hek => Subtype.ext hek⟩

/-- An isomorphism of the underlying manifolds lifts to oriented manifolds as soon as its forward
map preserves the orientations. -/
def isoMk {X Y : OrientedMfld n} (φ : X.toSmoothMfld ≅ Y.toSmoothMfld)
    (hφ : ∀ p, Y.orientation.sign (φ.hom p) = X.orientation.sign p *
      jacobianSign (M := X.toSmoothMfld) φ.hom p) : X ≅ Y where
  hom := ⟨φ.hom, hφ⟩
  inv := ⟨φ.inv, fun y => by
    have hback : ⇑φ.hom ∘ ⇑φ.inv = id := funext fun z => DFunLike.congr_fun φ.inv_hom_id z
    -- the sign at `y`, read off at its preimage
    have hy : Y.orientation.sign y = X.orientation.sign (φ.inv y) *
        jacobianSign (M := X.toSmoothMfld) φ.hom (φ.inv y) :=
      (congrArg Y.orientation.sign (congrFun hback y)).symm.trans (hφ (φ.inv y))
    -- the Jacobian signs of the two directions are inverse to each other
    have hprod : jacobianSign (M := X.toSmoothMfld) φ.hom (φ.inv y) *
        jacobianSign (M := Y.toSmoothMfld) φ.inv y = 1 := by
      rw [← jacobianSign_comp (mdifferentiableAt_hom φ.hom _) (mdifferentiableAt_hom φ.inv y),
        hback]
      exact jacobianSign_id _ y
    rw [hy, mul_assoc, hprod, mul_one]⟩
  hom_inv_id := Subtype.ext φ.hom_inv_id
  inv_hom_id := Subtype.ext φ.inv_hom_id

/-- To preserve orientations on a disjoint union, it is enough for a smooth map to do so on each
of the two summands. -/
theorem sign_sum {A B Z : SmoothMfld n} {oA : Orientation A} {oB : Orientation B}
    (oZ : Orientation Z) {k : (A.sum B).carrier → Z.carrier}
    (hk : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ k)
    (onA : ∀ a, oZ.sign (k (Sum.inl a)) = oA.sign a *
      jacobianSign (M := A) (N := Z) (k ∘ Sum.inl) a)
    (onB : ∀ b, oZ.sign (k (Sum.inr b)) = oB.sign b *
      jacobianSign (M := B) (N := Z) (k ∘ Sum.inr) b)
    (q : (A.sum B).carrier) :
    oZ.sign (k q) = (oA.sum oB).sign q * jacobianSign k q := by
  have dk := fun z => hk.mdifferentiableAt (x := z) (by simp)
  rcases q with a | b
  · refine (onA a).trans ?_
    rw [jacobianSign_comp (dk _) ((ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)),
      jacobianSign_inl, mul_one]
    rfl
  · refine (onB b).trans ?_
    rw [jacobianSign_comp (dk _) ((ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)),
      jacobianSign_inr, mul_one]
    rfl

/-- Orientations are preserved by the inclusion of the first summand. -/
theorem sign_inl {A B : SmoothMfld n} (oA : Orientation A) (oB : Orientation B)
    (a : A.carrier) :
    (oA.sum oB).sign (Sum.inl a) = oA.sign a *
      jacobianSign (M := A) (N := A.sum B) Sum.inl a := by
  change oA.sign a = _
  rw [jacobianSign_inl, mul_one]

/-- Orientations are preserved by the inclusion of the second summand. -/
theorem sign_inr {A B : SmoothMfld n} (oA : Orientation A) (oB : Orientation B)
    (b : B.carrier) :
    (oA.sum oB).sign (Sum.inr b) = oB.sign b *
      jacobianSign (M := B) (N := A.sum B) Sum.inr b := by
  change oB.sign b = _
  rw [jacobianSign_inr, mul_one]

/-- The tensor product of oriented manifolds is their disjoint union; the unitors and the
associator are those of smooth manifolds. -/
instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (OrientedMfld n) :=
  have dinl : ∀ {K L : SmoothMfld n} (a : K.carrier), MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Sum.inl : K.carrier →
        (K.sum L).carrier) a := fun _ =>
    (ContMDiff.inl (n := ∞)).mdifferentiableAt <| by simp
  have dinr : ∀ {K L : SmoothMfld n} (b : L.carrier), MDifferentiableAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Sum.inr : L.carrier →
        (K.sum L).carrier) b := fun _ =>
    (ContMDiff.inr (n := ∞)).mdifferentiableAt <| by simp
  { tensorObj := fun K L => ⟨K.toSmoothMfld ⊗ L.toSmoothMfld, K.orientation.sum L.orientation⟩
    whiskerLeft := fun K _ L' k =>
      ⟨K.toSmoothMfld ◁ k.1,
        sign_sum (K.orientation.sum L'.orientation) (K.toSmoothMfld ◁ k.1).2.2.contMDiff
          (sign_inl _ _)
          (sign_comp dinr (mdifferentiableAt_hom k.1) (sign_inr _ _) k.2)⟩
    whiskerRight := fun {_ K'} e L =>
      ⟨e.1 ▷ L.toSmoothMfld,
        sign_sum (K'.orientation.sum L.orientation) (e.1 ▷ L.toSmoothMfld).2.2.contMDiff
          (sign_comp dinl (mdifferentiableAt_hom e.1) (sign_inl _ _) e.2)
          (sign_inr _ _)⟩
    tensorHom := fun {_ K' _ L'} e k =>
      ⟨e.1 ⊗ₘ k.1,
        sign_sum (K'.orientation.sum L'.orientation) (e.1 ⊗ₘ k.1).2.2.contMDiff
          (sign_comp dinl (mdifferentiableAt_hom e.1) (sign_inl _ _) e.2)
          (sign_comp dinr (mdifferentiableAt_hom k.1) (sign_inr _ _) k.2)⟩
    tensorUnit := OrientedMfld.mk (SmoothMfld.empty n) (Orientation.empty n)
    associator := fun J K L =>
      isoMk (α_ J.toSmoothMfld K.toSmoothMfld L.toSmoothMfld)
        (sign_sum (J.orientation.sum (K.orientation.sum L.orientation))
          (α_ J.toSmoothMfld K.toSmoothMfld L.toSmoothMfld).hom.2.2.contMDiff
          (sign_sum (J.orientation.sum (K.orientation.sum L.orientation))
            ((α_ J.toSmoothMfld K.toSmoothMfld L.toSmoothMfld).hom.2.2.contMDiff.comp
              ContMDiff.inl)
            (sign_inl _ _) (sign_comp dinr dinl (sign_inr _ _) (sign_inl _ _)))
          (sign_comp dinr dinr (sign_inr _ _) (sign_inr _ _)))
    leftUnitor := fun K =>
      isoMk (λ_ K.toSmoothMfld)
        (sign_sum K.orientation (λ_ K.toSmoothMfld).hom.2.2.contMDiff
          (fun z => z.elim)
          fun p => (mul_one _).symm.trans (congrArg _ (jacobianSign_id _ p).symm))
    rightUnitor := fun K =>
      isoMk (ρ_ K.toSmoothMfld)
        (sign_sum K.orientation (ρ_ K.toSmoothMfld).hom.2.2.contMDiff
          (fun p => (mul_one _).symm.trans (congrArg _ (jacobianSign_id _ p).symm))
          fun z => z.elim) }

/-- Forgetting orientations identifies the tensor product with that of smooth manifolds, so the
monoidal axioms can be pulled back from there. -/
def inducingFunctorData (d : ℕ) : Monoidal.InducingFunctorData (toSmooth d) where
  εIso := Iso.refl _
  μIso K L := Iso.refl _
  tensorHom_eq e k := SmoothMfld.hom_ext (by rintro (a | b) <;> rfl)
  whiskerRight_eq e L := SmoothMfld.hom_ext (by rintro (a | b) <;> rfl)
  whiskerLeft_eq K _ _ k := SmoothMfld.hom_ext (by rintro (a | b) <;> rfl)
  rightUnitor_eq K := SmoothMfld.hom_ext (by
    rintro (a | b)
    · exact rfl
    · exact b.elim)
  leftUnitor_eq K := SmoothMfld.hom_ext (by
    rintro (a | b)
    · exact a.elim
    · exact rfl)
  associator_eq J K L := SmoothMfld.hom_ext (by rintro ((a | b) | c) <;> rfl)

instance instMonoidalCategory :
    MonoidalCategory (OrientedMfld n) :=
  Monoidal.induced (toSmooth n) (inducingFunctorData n)

instance : (toSmooth n).Monoidal := Monoidal.fromInducedMonoidal _ (inducingFunctorData n)

instance instSymmetricCategory :
    SymmetricCategory (OrientedMfld n) where
  braiding K L :=
    isoMk (β_ K.toSmoothMfld L.toSmoothMfld)
      (sign_sum _ (β_ K.toSmoothMfld L.toSmoothMfld).hom.2.2.contMDiff
        (sign_inr _ _) (sign_inl _ _))
  braiding_naturality_left k J :=
    Subtype.ext (BraidedCategory.braiding_naturality_left k.1 J.toSmoothMfld)
  braiding_naturality_right J _ _ k :=
    Subtype.ext (BraidedCategory.braiding_naturality_right J.toSmoothMfld k.1)
  symmetry K L := Subtype.ext (SymmetricCategory.symmetry K.toSmoothMfld L.toSmoothMfld)
  hexagon_reverse J K L :=
    Subtype.ext (BraidedCategory.hexagon_reverse J.toSmoothMfld K.toSmoothMfld L.toSmoothMfld)
  hexagon_forward J K L :=
    Subtype.ext (BraidedCategory.hexagon_forward J.toSmoothMfld K.toSmoothMfld L.toSmoothMfld)

/-- Orientation-preserving embeddings carry the topology induced from the smooth compact-open
topology on all maps. -/
instance instTopologicalSpaceHom (X Y : OrientedMfld n) :
    TopologicalSpace (X ⟶ Y) :=
  .induced (fun e => ⇑e.1) (SmoothMfld.smoothCompactOpen X.toSmoothMfld Y.toSmoothMfld)

/-- The space `Emb^or(M, N)`: the orientation-preserving smooth open embeddings of `M` in `N`,
with the smooth compact-open topology.

See more: cooke-excision-skein-categories p.22 -/
abbrev embeddingSpace (X Y : OrientedMfld n) : TopCat :=
  TopCat.of (X ⟶ Y)

/-- For an embedding of `ℝⁿ` in itself, the determinant of the derivative is continuous and never
zero, so its sign is locally constant. -/
theorem isLocallyConstant_jacobianSign
    (e : SmoothMfld.euclidean n ⟶ SmoothMfld.euclidean n) :
    IsLocallyConstant fun v : EuclideanSpace ℝ (Fin n) => jacobianSign
      (M := SmoothMfld.euclidean n) e v := by
  have htop : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hdet : Continuous fun w => (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e w : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)).det := by
    simp only [mfderiv_eq_fderiv]
    have he := (contMDiff_iff_contDiff.1 e.2.2.contMDiff).continuous_fderiv htop
    exact ContinuousLinearMap.continuous_det.comp he
  rw [IsLocallyConstant.iff_continuous, continuous_iff_continuousAt]
  intro v
  refine (continuousAt_sign_of_ne_zero ?_).comp hdet.continuousAt
  have hne := (LinearEquiv.isUnit_det'
    (e.2.2.mfderivToContinuousLinearEquiv htop v).toLinearEquiv).ne_zero
  have hsame := congrArg
    (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L.det)
    (e.2.2.mfderivToContinuousLinearEquiv_coe htop v)
  exact hsame.symm.trans_ne hne

/-- The oriented manifold `ℝᵈ`, whose sign in the identity chart is `1` everywhere. -/
def euclidean (d : ℕ) : OrientedMfld d where
  toSmoothMfld := SmoothMfld.euclidean d
  orientation :=
    { sign := fun _ => 1
      sign_ne_zero _ := one_ne_zero
      isLocallyConstant := fun e => by
        simp only [one_mul]
        exact isLocallyConstant_jacobianSign e }

/-- The property of being a finite disjoint union of discs, the empty union included: the manifold
is covered by the pairwise disjoint images of finitely many orientation-preserving embeddings of
`ℝⁿ`. -/
def IsDiscUnion : ObjectProperty (OrientedMfld n) := fun X =>
  ∃ (k : ℕ) (ι : Fin k → (euclidean n ⟶ X)),
    Pairwise (fun a b => Disjoint (Set.range (ι a).1) (Set.range (ι b).1)) ∧
      ⋃ a, Set.range (ι a).1 = Set.univ

end OrientedMfld

open OrientedMfld

namespace Disc

variable {n : ℕ}

instance (V W : (IsDiscUnion (n := n)).FullSubcategory) :
    TopologicalSpace (V ⟶ W) :=
  TopologicalSpace.induced InducedCategory.Hom.hom inferInstance

/-- `ℝᵈ` as an object of the category of discs, covered by its identity embedding. -/
def euclidean (d : ℕ) : (IsDiscUnion (n := d)).FullSubcategory where
  obj := OrientedMfld.euclidean d
  property := ⟨1, fun _ => 𝟙 _, fun a b hab => (hab (Subsingleton.elim a b)).elim,
    Set.iUnion_eq_univ_iff.2 fun p => ⟨0, p, rfl⟩⟩

end Disc

section IsotopyDiscAlgebra

variable {n : ℕ} {E : Type u} [Category.{v} E] (G : E ⥤ SmoothMfld n)

/-- The condition that `a : P ⟶ R` and `b : Q ⟶ R` exhibit `R` as the disjoint union of `P` and
`Q`: after applying `G`, their images are disjoint and together fill `R`. A disc algebra has a
product for each such pair. -/
def IsotopyDiscAlgebra.IsDisjointCover {P Q R : E} (a : P ⟶ R) (b : Q ⟶ R) : Prop :=
  Disjoint (Set.range (G.map a)) (Set.range (G.map b)) ∧
    Set.range (G.map a) ∪ Set.range (G.map b) = Set.univ

variable [∀ P Q : E, TopologicalSpace (P ⟶ Q)] (T : Type*) [Category T] [MonoidalCategory T]
  [SymmetricCategory T]

/-- A disc algebra with values in the symmetric monoidal category `T`. It consists of a functor
`F` from the discs `E` that does not distinguish isotopic embeddings, an isomorphism `𝟙 ≅ F P`
whenever `P` is empty, and an isomorphism `F P ⊗ F Q ≅ F R` whenever `P` and `Q` disjointly cover
`R`; these products are natural, commutative, associative and unital.

This is not the notion of a framed `E_n`-algebra, which is `OrientedMfld.IsFramedEnAlgebra`: the
target is an ordinary category, so all that is left of the higher coherence is that isotopic
embeddings have equal values, and the discs are any category over the smooth manifolds with a
topology on its sets of morphisms. On the oriented discs `OrientedMfld.IsDiscUnion` it is the
version of that notion for ordinary categories. -/
structure IsotopyDiscAlgebra where
  toFunctor : E ⥤ T
  isotopy {P Q : E} {e e' : P ⟶ Q} : Joined e e' → toFunctor.map e = toFunctor.map e'
  unit (P : E) : IsEmpty (G.obj P).carrier → (𝟙_ T ⟶ toFunctor.obj P)
  isIso_unit (P : E) (hP : IsEmpty (G.obj P).carrier) : IsIso (unit P hP)
  mul {X Q R : E} (a : X ⟶ R) (b : Q ⟶ R) :
    IsotopyDiscAlgebra.IsDisjointCover G a b →
      (toFunctor.obj X ⊗ toFunctor.obj Q ⟶ toFunctor.obj R)
  isIso_mul {P Q R : E} (a : P ⟶ R) (b : Q ⟶ R)
    (hab : IsotopyDiscAlgebra.IsDisjointCover G a b) : IsIso (mul a b hab)
  mul_natural {P Q R P' Q' R' : E} (a : P ⟶ R) (b : Q ⟶ R) (a' : P' ⟶ R') (b' : Q' ⟶ R')
    (hab : IsotopyDiscAlgebra.IsDisjointCover G a b)
    (hab' : IsotopyDiscAlgebra.IsDisjointCover G a' b')
    (p : P ⟶ P') (q : Q ⟶ Q') (r : R ⟶ R') :
    a ≫ r = p ≫ a' → b ≫ r = q ≫ b' →
      (toFunctor.map p ⊗ₘ toFunctor.map q) ≫ mul a' b' hab' = mul a b hab ≫ toFunctor.map r
  mul_comm {P Q R : E} (a : P ⟶ R) (b : Q ⟶ R)
    (hab : IsotopyDiscAlgebra.IsDisjointCover G a b)
    (hba : IsotopyDiscAlgebra.IsDisjointCover G b a) :
    (β_ _ _).hom ≫ mul b a hba = mul a b hab
  mul_assoc {P Q R S S' Z : E} (a : P ⟶ S) (b : Q ⟶ S) (s : S ⟶ Z) (r : R ⟶ Z) (b' : Q ⟶ S')
    (c : R ⟶ S') (p : P ⟶ Z) (s' : S' ⟶ Z)
    (hab : IsotopyDiscAlgebra.IsDisjointCover G a b)
    (hsr : IsotopyDiscAlgebra.IsDisjointCover G s r)
    (hbc : IsotopyDiscAlgebra.IsDisjointCover G b' c)
    (hps : IsotopyDiscAlgebra.IsDisjointCover G p s') :
    a ≫ s = p → b ≫ s = b' ≫ s' → c ≫ s' = r →
      (mul a b hab ▷ toFunctor.obj R) ≫ mul s r hsr =
        (α_ _ _ _).hom ≫ (toFunctor.obj P ◁ mul b' c hbc) ≫ mul p s' hps
  unit_mul {P R : E} (a : P ⟶ R) (hP : IsEmpty (G.obj P).carrier)
    (ha : IsotopyDiscAlgebra.IsDisjointCover G a (𝟙 R)) :
    (unit P hP ▷ toFunctor.obj R) ≫ mul a (𝟙 R) ha = (λ_ _).hom

end IsotopyDiscAlgebra

namespace AdditionalLemmas.DiscAlgebra

open OrientedMfld IsotopyDiscAlgebra

variable {n : ℕ}

instance : (toSmooth n).Braided where
  braided _ _ := SmoothMfld.hom_ext (by rintro (x | x) <;> rfl)

/-- The inclusion of the first summand in a disjoint union. -/
def unionInl (M N : OrientedMfld n) : M ⟶ M ⊗ N :=
  ⟨SmoothMfld.homMk Sum.inl IsOpenEmbedding.inl fun x =>
    ⟨SmoothMfld.inlPartialDiffeomorph M.toSmoothMfld N.toSmoothMfld x, Set.mem_univ x,
      fun _ _ => rfl⟩, sign_inl _ _⟩

/-- The inclusion of the second summand in a disjoint union. -/
def unionInr (M N : OrientedMfld n) : N ⟶ M ⊗ N :=
  ⟨SmoothMfld.homMk Sum.inr IsOpenEmbedding.inr fun x =>
    ⟨SmoothMfld.inrPartialDiffeomorph M.toSmoothMfld N.toSmoothMfld x, Set.mem_univ x,
      fun _ _ => rfl⟩, sign_inr _ _⟩

/-- The disjoint union of two disjoint unions of discs is one. -/
theorem isMonoidal_isDiscUnion : (IsDiscUnion (n := n)).IsMonoidal where
  prop_unit := ⟨0, fun i => i.elim0, fun i => i.elim0, Set.eq_univ_of_forall fun x => x.elim⟩
  prop_tensor := by
    rintro M N ⟨k, ι, hd, hc⟩ ⟨l, κ, hd', hc'⟩
    refine ⟨k + l, Fin.addCases (fun i => ι i ≫ unionInl M N) fun i => κ i ≫ unionInr M N,
      fun a b => ?_, Set.eq_univ_of_forall ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> intro hij <;>
        simp only [Fin.addCases_left, Fin.addCases_right] <;>
        rw [Set.disjoint_left] <;> rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      · exact Set.disjoint_left.1 (hd fun h => hij (congrArg _ h)) ⟨x, rfl⟩
          ⟨y, Sum.inl_injective hy⟩
      · exact Sum.inr_ne_inl hy
      · exact Sum.inl_ne_inr hy
      · exact Set.disjoint_left.1 (hd' fun h => hij (congrArg _ h)) ⟨x, rfl⟩
          ⟨y, Sum.inr_injective hy⟩
    · rintro (x | x)
      · obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hc ▸ Set.mem_univ x)
        exact Set.mem_iUnion.2 ⟨Fin.castAdd l i, y, by simp only [Fin.addCases_left]; rfl⟩
      · obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hc' ▸ Set.mem_univ x)
        exact Set.mem_iUnion.2 ⟨Fin.natAdd k i, y, by simp only [Fin.addCases_right]; rfl⟩

instance : (IsDiscUnion (n := n)).IsMonoidal :=
  isMonoidal_isDiscUnion

section Discs

variable {X Y Z : (IsDiscUnion (n := n)).FullSubcategory}

/-- The inclusion of the first summand in a disjoint union of discs. -/
abbrev discInl (X Y : (IsDiscUnion (n := n)).FullSubcategory) : X ⟶ X ⊗ Y :=
  ObjectProperty.homMk (unionInl X.obj Y.obj)

/-- The inclusion of the second summand in a disjoint union of discs. -/
abbrev discInr (X Y : (IsDiscUnion (n := n)).FullSubcategory) : Y ⟶ X ⊗ Y :=
  ObjectProperty.homMk (unionInr X.obj Y.obj)

theorem isDisjointCover_discInl_comp (e : X ⊗ Y ≅ Z) :
    IsDisjointCover (IsDiscUnion.ι ⋙ toSmooth n) (discInl X Y ≫ e.hom) (discInr X Y ≫ e.hom) := by
  refine ⟨Set.disjoint_left.2 ?_, Set.eq_univ_of_forall fun z => ?_⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl (e.hom.hom.1.2.1.injective hy)
  · have hz : e.hom.hom.1 (e.inv.hom.1 z) = z := congr($(e.inv_hom_id).hom.1 z)
    rcases h : e.inv.hom.1 z with x | y <;> rw [h] at hz
    exacts [Or.inl ⟨x, hz⟩, Or.inr ⟨y, hz⟩]

/-- The two summands cover a disjoint union. -/
theorem isDisjointCover_discInl (X Y : (IsDiscUnion (n := n)).FullSubcategory) :
    IsDisjointCover (IsDiscUnion.ι ⋙ toSmooth n) (discInl X Y) (discInr X Y) :=
  isDisjointCover_discInl_comp (Iso.refl _)

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (F : IsotopyDiscAlgebra (IsDiscUnion.ι ⋙ toSmooth n) C)

theorem mul_discInl_comp_map (i : X ⟶ Z) (j : Y ⟶ Z)
    (hij : IsDisjointCover (IsDiscUnion.ι ⋙ toSmooth n) i j) (e : X ⊗ Y ⟶ Z)
    (hi : discInl X Y ≫ e = i) (hj : discInr X Y ≫ e = j) :
    F.mul (discInl X Y) (discInr X Y) (isDisjointCover_discInl X Y) ≫ F.toFunctor.map e =
      F.mul i j hij := by
  have h := F.mul_natural _ _ i j (isDisjointCover_discInl X Y) hij (𝟙 X) (𝟙 Y) e
    (by simpa using hi) (by simpa using hj)
  simpa using h.symm

/-- An algebra on all disjoint unions of discs is a monoidal functor. -/
instance : F.toFunctor.Monoidal :=
  have he : IsEmpty ((IsDiscUnion.ι ⋙ toSmooth n).obj (𝟙_ _)).carrier :=
    inferInstanceAs (IsEmpty Empty)
  Functor.CoreMonoidal.toMonoidal
    { εIso := have := F.isIso_unit (𝟙_ _) he
        asIso (F.unit (𝟙_ _) he)
      μIso X Y := have := F.isIso_mul _ _ (isDisjointCover_discInl X Y)
        asIso (F.mul _ _ (isDisjointCover_discInl X Y))
      μIso_hom_natural_left {X Y} f Z := by
        simpa using F.mul_natural _ _ _ _ (isDisjointCover_discInl X Z)
          (isDisjointCover_discInl Y Z) f (𝟙 Z) (f ▷ Z) rfl rfl
      μIso_hom_natural_right {X Y} Z f := by
        simpa using F.mul_natural _ _ _ _ (isDisjointCover_discInl Z X)
          (isDisjointCover_discInl Z Y) (𝟙 Z) f (Z ◁ f) rfl rfl
      associativity X Y Z := by
        have hα := isDisjointCover_discInl_comp (α_ X Y Z)
        have h := F.mul_assoc _ _ _ _ _ _ _ _ (isDisjointCover_discInl X Y) hα
          (isDisjointCover_discInl Y Z) (isDisjointCover_discInl X (Y ⊗ Z)) rfl rfl rfl
        rwa [← mul_discInl_comp_map F _ _ hα _ rfl rfl] at h
      left_unitality X := by
        rw [← F.unit_mul (discInl (𝟙_ _) X ≫ (λ_ X).hom) he (isDisjointCover_discInl_comp (λ_ X))]
        exact congrArg _ (mul_discInl_comp_map F _ (𝟙 X) _ (λ_ X).hom rfl rfl).symm
      right_unitality X := by
        have hρ := isDisjointCover_discInl_comp (ρ_ X)
        have hρ' : IsDisjointCover (IsDiscUnion.ι ⋙ toSmooth n)
            (discInr X (𝟙_ _) ≫ (ρ_ X).hom) (𝟙 X) := ⟨hρ.1.symm, (Set.union_comm _ _).trans hρ.2⟩
        rw [← braiding_leftUnitor, ← F.unit_mul _ he hρ',
          ← BraidedCategory.braiding_naturality_right_assoc, F.mul_comm (𝟙 X) _ hρ hρ']
        exact congrArg _ (mul_discInl_comp_map F (𝟙 X) _ _ (ρ_ X).hom rfl rfl).symm }

end Discs

/-- The products of a disc algebra `F` along all disjoint unions `X ⊗ Y` in `D`, which make it a
symmetric monoidal functor. The summands need not be embedded by morphisms of `D`: where morphisms
must reach every marked point, one summand is not if the other has marked points. When both are, the
product is that of `F`. `U` is meant to be faithful, as for discs without further structure.
Otherwise `μ_map` makes morphisms of `D` with the same underlying embedding act in the same way. -/
class UnionProducts {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    {U : D ⥤ SmoothMfld n} [U.Braided] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] {C : Type*}
    [Category C] [MonoidalCategory C] [SymmetricCategory C] (F : IsotopyDiscAlgebra U C)
    extends F.toFunctor.Braided where
  μ_map {X Y Z : D} (i : X ⟶ Z) (j : Y ⟶ Z) (hij : IsDisjointCover U i j) (e : X ⊗ Y ⟶ Z) :
    (∀ x, (Functor.LaxMonoidal.μ U X Y ≫ U.map e) (Sum.inl x) = U.map i x) →
      (∀ y, (Functor.LaxMonoidal.μ U X Y ≫ U.map e) (Sum.inr y) = U.map j y) →
        Functor.LaxMonoidal.μ F.toFunctor X Y ≫ F.toFunctor.map e = F.mul i j hij

/-- An algebra on all disjoint unions of discs has the products that it is given. -/
instance {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (F : IsotopyDiscAlgebra (IsDiscUnion.ι ⋙ toSmooth n) C) : UnionProducts F where
  braided X Y := (mul_discInl_comp_map F (discInr Y X) (discInl Y X)
    (isDisjointCover_discInl_comp (β_ X Y)) (β_ X Y).hom rfl rfl).trans (F.mul_comm _ _ _ _).symm
  μ_map i j hij e hi hj := mul_discInl_comp_map F i j hij e
    (InducedCategory.hom_ext (Subtype.ext (SmoothMfld.hom_ext hi)))
    (InducedCategory.hom_ext (Subtype.ext (SmoothMfld.hom_ext hj)))

end AdditionalLemmas.DiscAlgebra

section DiscModule

variable {n : ℕ} {D : Type u} [Category.{v} D] (U : D ⥤ SmoothMfld n)
  [∀ X Y : D, TopologicalSpace (X ⟶ Y)] (C : Type*) [Category C] [MonoidalCategory C]
  [SymmetricCategory C] {Dm : Type*} [Category Dm] [MonoidalCategory Dm] [SymmetricCategory Dm]
  [∀ X Y : Dm, TopologicalSpace (X ⟶ Y)]

/-- A module over a disc algebra `A`: a symmetric monoidal functor on a larger category `Dm` of
discs, with their disjoint union as `⊗`, that takes equal values on isotopic embeddings. Along `j`
it restricts to `A` with its products and units. On its value at the distinguished object `marked`
`A` acts, by the embeddings of `j.obj X ⊗ marked` in `marked`. -/
structure DiscModule (Um : Dm ⥤ SmoothMfld n) [Um.Braided] (j : D ⥤ Dm) (marked : Dm)
    (A : IsotopyDiscAlgebra U C) where
  toDiscAlgebra : IsotopyDiscAlgebra Um C
  [products : AdditionalLemmas.DiscAlgebra.UnionProducts toDiscAlgebra]
  forgetIso : j ⋙ Um ≅ U
  restrict : j ⋙ toDiscAlgebra.toFunctor ≅ A.toFunctor
  restrict_mul {X Y Z : D} (i : X ⟶ Z) (k : Y ⟶ Z) (hik : IsotopyDiscAlgebra.IsDisjointCover U i k)
    (hik' : IsotopyDiscAlgebra.IsDisjointCover Um (j.map i) (j.map k)) :
    (restrict.hom.app X ⊗ₘ restrict.hom.app Y) ≫ A.mul i k hik =
      toDiscAlgebra.mul (j.map i) (j.map k) hik' ≫ restrict.hom.app Z
  restrict_unit (X : D) (hX : IsEmpty (U.obj X).carrier)
    (hX' : IsEmpty (Um.obj (j.obj X)).carrier) :
    toDiscAlgebra.unit (j.obj X) hX' ≫ restrict.hom.app X = A.unit X hX

instance {Um : Dm ⥤ SmoothMfld n} [Um.Braided] {j : D ⥤ Dm} {marked : Dm}
    {A : IsotopyDiscAlgebra U C} (M : DiscModule U C Um j marked A) :
    AdditionalLemmas.DiscAlgebra.UnionProducts M.toDiscAlgebra :=
  M.products

variable {U C} in
/-- The value of a module at the marked disc, regarded as its underlying object of `C`. -/
def DiscModule.obj {Um : Dm ⥤ SmoothMfld n} [Um.Braided] {j : D ⥤ Dm} {marked : Dm}
    {A : IsotopyDiscAlgebra U C} (M : DiscModule U C Um j marked A) : C :=
  M.toDiscAlgebra.toFunctor.obj marked

end DiscModule
