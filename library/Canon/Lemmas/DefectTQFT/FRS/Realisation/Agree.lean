/-
Networks that agree over a set, and networks with equal vectors.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic

/-!
# Agreement of networks and equality of their vectors

A network matters only through its figure in the connecting region.  Two networks have equal
vectors when the fillings that carry them do, and one is carried exactly when the other is.

## Main definitions

* `DefectTQFT.FRS.Network.AgreeOn h N N' S`: the figures agree over `S`.
* `DefectTQFT.FRS.HaveEqualVectors map unit D N N'`: equal vectors.
-/

open CategoryTheory MonoidalCategory Set DGGPR
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace Network

/-- The figures of two networks in the region `t² < h` agree over the set `S`. -/
def AgreeOn (h : X.carrier → ℝ) (N N' : Network X) (S : Set X.carrier) : Prop :=
  {z ∈ N.strandFigure h | z.1.1 ∈ S} = {z ∈ N'.strandFigure h | z.1.1 ∈ S} ∧
    {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ S} = {w ∈ N'.couponFigure | ∃ q, (w.1 q).1 ∈ S}

variable {h : X.carrier → ℝ} {N N' N'' : Network X} {S T : Set X.carrier}

theorem AgreeOn.symm (e : AgreeOn h N N' S) : AgreeOn h N' N S :=
  ⟨e.1.symm, e.2.symm⟩

theorem AgreeOn.trans (e : AgreeOn h N N' S) (e' : AgreeOn h N' N'' S) : AgreeOn h N N'' S :=
  ⟨e.1.trans e'.1, e.2.trans e'.2⟩

theorem AgreeOn.mono (e : AgreeOn h N N' S) (hTS : T ⊆ S) : AgreeOn h N N' T := by
  refine ⟨Set.ext fun z => ?_, Set.ext fun w => ?_⟩
  · have := Set.ext_iff.1 e.1 z
    simp only [mem_ofPred_eq] at this ⊢
    exact ⟨fun hz => ⟨(this.1 ⟨hz.1, hTS hz.2⟩).1, hz.2⟩,
      fun hz => ⟨(this.2 ⟨hz.1, hTS hz.2⟩).1, hz.2⟩⟩
  · have := Set.ext_iff.1 e.2 w
    simp only [mem_ofPred_eq] at this ⊢
    exact ⟨fun ⟨hw, q, hq⟩ => ⟨(this.1 ⟨hw, q, hTS hq⟩).1, q, hq⟩,
      fun ⟨hw, q, hq⟩ => ⟨(this.2 ⟨hw, q, hTS hq⟩).1, q, hq⟩⟩

end Network

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

variable {obj : DecoratedSurface C → ModuleCat.{v} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)

/-- Two networks have equal vectors: one is carried when the other is, and all fillings carrying
them have one vector. -/
structure HaveEqualVectors (D : Double X) (N N' : Network X) : Prop where
  carried_iff : (∃ M, IsCarried D N M) ↔ ∃ M, IsCarried D N' M
  vector_eq : ∀ M M', IsCarried D N M → IsCarried D N' M' →
    fillingVector map unit M = fillingVector map unit M'

variable {map unit} {D : Double X} {N N' N'' : Network X}

theorem HaveEqualVectors.symm (e : HaveEqualVectors map unit D N N') :
    HaveEqualVectors map unit D N' N :=
  ⟨e.carried_iff.symm, fun M M' h h' => (e.vector_eq M' M h' h).symm⟩

theorem HaveEqualVectors.trans (e : HaveEqualVectors map unit D N N')
    (e' : HaveEqualVectors map unit D N' N'') : HaveEqualVectors map unit D N N'' := by
  refine ⟨e.carried_iff.trans e'.carried_iff, fun M M'' h h'' => ?_⟩
  obtain ⟨M', h'⟩ := e.carried_iff.1 ⟨M, h⟩
  exact (e.vector_eq M M' h h').trans (e'.vector_eq M' M'' h' h'')

end DefectTQFT.FRS

end
