/-
The open subsets of a finitary manifold as a diagram in the ∞-category of manifolds.
-/
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.FactorizationHomology.Basic
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CoveringColimit
import Mathlib.Order.WithBot

/-!
# The finitary open subsets of a manifold as a diagram of manifolds

The finitary open subsets of a finitary manifold `M`, ordered by inclusion and followed by `M`
itself, form a diagram of manifolds and inclusions, hence a diagram in the underlying ∞-category
of manifolds.  Descent along the disks in a family of open subsets is read along this diagram.

## Main definitions

* `HomologyTheories.OpensOver M`: the finitary open subsets of `M` followed by `M`.
* `HomologyTheories.opensMap M`: the diagram in the underlying ∞-category of manifolds.
* `HomologyTheories.IsDiskOpen V`: the open subset `V` is a finite disjoint union of copies of
  the Euclidean space.
* `HomologyTheories.HasDiskDescent G M`: the values of `G` at `M` and at its finitary open
  subsets are colimits over the disks in the members of suitable families of open subsets.

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

universe u

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open FactorizationHomology InfinityCat

noncomputable section

namespace HomologyTheories

variable {n : ℕ} (M : Mfld.{u} n)

/-- The open subsets of `M` which are finitary manifolds. -/
abbrev FinitaryOpens : Type u :=
  {U : Opens M // IsFinitaryManifold n U}

/-- The finitary open subsets of `M` followed by one further greatest element, standing for
`M`. -/
abbrev OpensOver : Type (u + 1) :=
  WithTop (ULift.{u + 1} (FinitaryOpens M))

variable {M}

/-- The element of `OpensOver M` of a finitary open subset. -/
abbrev FinitaryOpens.toOver (U : FinitaryOpens M) : OpensOver M :=
  ((ULift.up U : ULift.{u + 1} (FinitaryOpens M)) : OpensOver M)

/-- The open subset that an element of `OpensOver M` is: all of `M` for the greatest one. -/
def opensCarrier : OpensOver M → Opens M
  | some U => U.down.1
  | none => ⊤

/-- A greater element of `OpensOver M` has the greater open subset. -/
theorem opensCarrier_mono : ∀ {a b : OpensOver M}, a ≤ b → opensCarrier a ≤ opensCarrier b
  | some U, some V, h =>
    show U.down.1 ≤ V.down.1 from
      (WithTop.coe_le_coe (α := ULift.{u + 1} (FinitaryOpens M))).1 h
  | some _, none, _ => le_top
  | none, none, _ => le_rfl
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

/-- A finitary open subset inside the open subset of an element lies below that element. -/
theorem toOver_le {V : FinitaryOpens M} :
    ∀ {a : OpensOver M}, V.1 ≤ opensCarrier a → V.toOver ≤ a
  | some _, h => WithTop.coe_le_coe.2 h
  | none, _ => le_top

/-- The finitary manifold that an element of `OpensOver M` is. -/
def opensMfld : OpensOver M → Mfld.{u} n
  | some U => ⟨TopCat.of U.down.1, U.down.2⟩
  | none => M

/-- The inclusion between the manifolds of two comparable elements. -/
def opensHom : {a b : OpensOver M} → a ≤ b → (opensMfld a ⟶ opensMfld b)
  | some U, some V, h =>
    let hUV : U.down.1 ≤ V.down.1 :=
      (WithTop.coe_le_coe (α := ULift.{u + 1} (FinitaryOpens M))).1 h
    ⟨⟨Set.inclusion hUV, continuous_inclusion hUV⟩, Topology.IsEmbedding.inclusion hUV⟩
  | some _, none, _ =>
    ⟨⟨Subtype.val, continuous_subtype_val⟩, Topology.IsEmbedding.subtypeVal⟩
  | none, none, _ => 𝟙 M
  | none, some _, h => absurd h (WithTop.not_top_le_coe _)

/-- The inclusion of an element in itself is the identity. -/
theorem opensHom_refl : ∀ a : OpensOver M, opensHom (le_refl a) = 𝟙 (opensMfld a)
  | some _ => rfl
  | none => rfl

/-- The inclusions between comparable elements compose. -/
theorem opensHom_comp : ∀ {a b c : OpensOver M} (h : a ≤ b) (h' : b ≤ c),
    opensHom h ≫ opensHom h' = opensHom (h.trans h')
  | some _, some _, some _, _, _ => rfl
  | some _, some _, none, _, _ => rfl
  | some _, none, none, _, _ => rfl
  | none, none, none, _, _ => rfl
  | none, some _, _, h, _ => absurd h (WithTop.not_top_le_coe _)
  | _, none, some _, _, h' => absurd h' (WithTop.not_top_le_coe _)

variable (M)

open Simplicial

/-- The diagram of the finitary open subsets of `M` and their inclusions, followed by `M`. -/
def opensFunctor : OpensOver M ⥤ Mfld.{u} n where
  obj := opensMfld
  map f := opensHom (leOfHom f)
  map_id a := opensHom_refl a
  map_comp f g := (opensHom_comp (leOfHom f) (leOfHom g)).symm

/-- A chain of open subsets of `M`, as a chain of manifolds. -/
def opensChains : nerve (OpensOver M) ⟶ nerve (Mfld.{u} n) where
  app _ := ↾fun c ↦ c ⋙ opensFunctor M
  naturality _ _ _ := rfl

/-- The diagram of the finitary open subsets of `M`, followed by `M`, in the underlying
∞-category of manifolds. -/
def opensMap : nerve (OpensOver M) ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (opensChains M ≫ MfldOp.ofNerve n) (range_le_fibre _ _ _ (by
    rw [Category.assoc, MfldOp.ofNerve_comp_proj, SSet.comp_const]))

/-- In `MfldOp n` the diagram is the chain of manifolds of a chain of open subsets. -/
theorem opensMap_ι :
    opensMap M ≫ (underlying (MfldOp.proj.{u} n)).ι = opensChains M ≫ MfldOp.ofNerve n :=
  SSet.Subcomplex.lift_ι _ _

/-- The diagram sends an element to the object that its manifold is. -/
theorem opensMap_app (a : OpensOver M) :
    (opensMap M).app (op ⦋0⦌) (SSet.elementVertex a) =
      IsFactorizationHomology.mfldVertex n (opensMfld a) :=
  Subtype.ext (congrArg ((MfldOp.ofNerve n).app _) (ComposableArrows.ext₀ rfl))

variable {M}

/-- The open subset `V` is homeomorphic to a finite disjoint union of copies of `ℝ^n`. -/
def IsDiskOpen (V : Opens M) : Prop :=
  ∃ m : ℕ, Nonempty (V ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))

/-- The elements standing for the disks which lie in a member of the family `𝒰`. -/
def diskOpensIn (𝒰 : Set (Opens M)) : Set (OpensOver M) :=
  {b | ∃ V : FinitaryOpens M, b = V.toOver ∧ IsDiskOpen V.1 ∧ ∃ U ∈ 𝒰, V.1 ≤ U}

/-- A disk in a member of a family of subsets of `a` lies below `a`. -/
theorem diskOpensIn_le {a : OpensOver M} {𝒰 : Set (Opens M)}
    (hle : ∀ U ∈ 𝒰, U ≤ opensCarrier a) : ∀ b ∈ diskOpensIn 𝒰, b ≤ a := by
  rintro b ⟨V, rfl, -, U, hU, hVU⟩
  exact toOver_le (hVU.trans (hle U hU))

variable {Y : SSet.{u + 1}}

/-- The values of a map on manifolds along the finitary open subsets of `M` followed by `M`. -/
abbrev opensValues (G : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) ⟶ Y) (M : Mfld.{u} n) :
    nerve (OpensOver M) ⟶ Y :=
  opensMap M ≫ G

/-- The values of `G` have descent along disks at `M`: at the manifold, and at each of its
finitary open subsets, the value is the colimit of those at the disks lying in the members of
any family of open subsets that has a member around each finite set of points. -/
def HasDiskDescent (G : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) ⟶ Y)
    (M : Mfld.{u} n) : Prop :=
  ∀ (a : OpensOver M) (𝒰 : Set (Opens M)) (hle : ∀ U ∈ 𝒰, U ≤ opensCarrier a),
    (∀ S : Set M, S.Finite → S ⊆ (opensCarrier a : Set M) → ∃ U ∈ 𝒰, S ⊆ (U : Set M)) →
    SSet.IsColimitCylinder
      (SSet.coneChain (SSet.partIncl (diskOpensIn 𝒰)) a
        (fun b ↦ diskOpensIn_le hle b.1 b.2) ≫ opensValues G M)
      ((opensValues G M).app _ (SSet.elementVertex a))

end HomologyTheories

end
