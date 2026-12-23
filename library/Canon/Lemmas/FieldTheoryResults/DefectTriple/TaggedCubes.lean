/-
Unions of plain and marked cubes with some cubes tagged as split.
-/
import Canon.Lemmas.ChainFactorization.CubeUnions
import Canon.Lemmas.FactorizationHomology.CubeDeformation.Hom

/-!
# Unions of pieces with tags

A piece may carry a tag, saying that it is split: only split pieces of its own kind are embedded
in it.  Unions of split pieces are thus pairs of a plain union and a marked union, embedded
separately, and the untagged pieces are disks with a marked subspace.  Forgetting the tags is
left adjoint to the inclusion of the untagged unions.  This is the collage along which algebras
of the two kinds extend to disks with a marked subspace.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.TaggedCubes d n`: the topological category.
* `FieldTheoryResults.DefectTriple.TaggedCubes.forget`, `untagged`, `untaggedHomEquiv`: the adjunction.
* `FieldTheoryResults.DefectTriple.TaggedCubes.exists_isDisjointUnion`: disjoint unions, which are split
  when all the parts are.
-/

open CategoryTheory Topology InfinityCat FactorizationHomology ChainFactorization
open FactorizationHomology.CubeDeformation

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A union of plain and marked cubes, some of them tagged as split. -/
structure TaggedCubes (d n : ℕ) : Type 1 where
  /-- The union without its tags. -/
  toMarked : MarkedCubes d n
  /-- Which cubes are split. -/
  split : Fin toMarked.card → Bool

namespace TaggedCubes

variable {d n : ℕ}

/-- A marked embedding respects the tags: a cube in a split cube is split and of the same
kind. -/
def RespectsTags (a b : TaggedCubes d n) (f : a.toMarked ⟶ b.toMarked) : Prop :=
  ∀ c, b.split (target f.1 c) = true →
    a.split c = true ∧ a.toMarked.marked c = b.toMarked.marked (target f.1 c)

/-- The cube of a composite is that of the cube. -/
theorem target_comp_marked {a b c : MarkedCubes d n} (f : a ⟶ b) (g : b ⟶ c) (i : Fin a.card) :
    target (f ≫ g).1 i = target g.1 (target f.1 i) :=
  fst_map_eq_target g.1 (target f.1 i) (f.1.map (i, origin)).2

/-- The identity respects the tags. -/
theorem respectsTags_id (a : TaggedCubes d n) : RespectsTags a a (𝟙 a.toMarked) :=
  fun _ h => ⟨h, rfl⟩

/-- A composite of embeddings that respect the tags respects them. -/
theorem RespectsTags.comp {a b c : TaggedCubes d n} {f : a.toMarked ⟶ b.toMarked}
    {g : b.toMarked ⟶ c.toMarked} (hf : RespectsTags a b f) (hg : RespectsTags b c g) :
    RespectsTags a c (f ≫ g) := fun i hi => by
  rw [target_comp_marked] at hi ⊢
  obtain ⟨h₁, h₂⟩ := hg _ hi
  obtain ⟨h₃, h₄⟩ := hf i h₁
  exact ⟨h₃, h₄.trans h₂⟩

instance instCategory : Category.{0} (TaggedCubes d n) where
  Hom a b := {f : a.toMarked ⟶ b.toMarked // RespectsTags a b f}
  id a := ⟨𝟙 _, respectsTags_id a⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

instance instTopologicalSpaceHom (a b : TaggedCubes d n) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace {f : a.toMarked ⟶ b.toMarked // RespectsTags a b f})

/-- Composition is continuous. -/
theorem continuous_comp (a b c : TaggedCubes d n) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  Continuous.subtype_mk ((MarkedCubes.continuous_comp _ _ _).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _

variable (d n) in
/-- The functor that forgets the tags. -/
def forget : TaggedCubes d n ⥤ MarkedCubes d n where
  obj a := a.toMarked
  map f := f.1

/-- Forgetting the tags is continuous. -/
theorem continuous_forget_map (a b : TaggedCubes d n) :
    Continuous fun f : a ⟶ b => (forget d n).map f :=
  continuous_subtype_val

variable (d n) in
/-- The points of the cubes. -/
def points : TaggedCubes d n ⥤ Type :=
  forget d n ⋙ MarkedCubes.points d n

/-- Forgetting the tags keeps embeddings disjoint. -/
theorem keepsDisjoint_forget :
    KeepsDisjoint (points d n) (MarkedCubes.points d n) (forget d n) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

variable (d n) in
/-- Unions without a tag. -/
def untagged : MarkedCubes d n ⥤ TaggedCubes d n where
  obj a := ⟨a, fun _ => false⟩
  map f := ⟨f, fun _ h => absurd h Bool.false_ne_true⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Unions without a tag are included continuously. -/
theorem continuous_untagged_map (a b : MarkedCubes d n) :
    Continuous fun f : a ⟶ b => (untagged d n).map f :=
  continuous_id.subtype_mk _

/-- Unions without a tag are included keeping disjointness. -/
theorem keepsDisjoint_untagged :
    KeepsDisjoint (MarkedCubes.points d n) (points d n) (untagged d n) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- Forgetting the tags is left adjoint to the inclusion of the untagged unions, on spaces of
maps. -/
def untaggedHomEquiv (a : TaggedCubes d n) (b : MarkedCubes d n) :
    (a ⟶ (untagged d n).obj b) ≃ₜ ((forget d n).obj a ⟶ b) where
  toFun f := f.1
  invFun f := ⟨f, fun _ h => absurd h Bool.false_ne_true⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- All cubes are split. -/
abbrev IsSplit (a : TaggedCubes d n) : Prop :=
  ∀ c, a.split c = true

section Union

variable {ι : Type} {M : ι → TaggedCubes d n} {S : TaggedCubes d n}
  (e : (Σ i, Fin (M i).toMarked.card) ≃ Fin S.toMarked.card)
  (hS : ∀ i c, S.toMarked.marked (e ⟨i, c⟩) = (M i).toMarked.marked c)
  (hs : ∀ i c, S.split (e ⟨i, c⟩) = (M i).split c)

/-- One of finitely many tagged unions inside the union of all. -/
def inclOf (i : ι) : M i ⟶ S :=
  ⟨MarkedCubes.inclOf (M := fun i => (M i).toMarked) e hS i,
    fun c (h : S.split (e ⟨i, c⟩) = true) => ⟨(hs i c).symm.trans h, (hS i c).symm⟩⟩

/-- Renumbering cubes with their marks and tags exhibits a union as the disjoint union. -/
theorem isDisjointUnion_inclOf [Finite ι] :
    IsDisjointUnion (points d n) M S (inclOf e hS hs) := by
  have hu := MarkedCubes.isDisjointUnion_inclOf (M := fun i => (M i).toMarked) e hS
  refine ⟨hu.1, hu.2.1, hu.2.2.1, fun Z => ?_, fun Z f hf hd => ?_⟩
  · refine IsEmbedding.of_comp (g := fun (f : ∀ i, M i ⟶ Z) i => (f i).1) ?_ ?_ ?_
    · exact continuous_pi fun i => (continuous_comp _ _ _).comp
        (continuous_const.prodMk continuous_id)
    · exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    · exact (hu.2.2.2.1 Z.toMarked).comp IsEmbedding.subtypeVal
  · obtain ⟨g, hg⟩ := hu.2.2.2.2 Z.toMarked (fun i => (f i).1) hf hd
    refine ⟨⟨g, fun c hc => ?_⟩, fun i => Subtype.ext (hg i)⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective c
    have ht : target g.1 (e ⟨i, a⟩) = target (f i).1.1 a := by
      rw [← hg i, target_comp_marked]
      rfl
    rw [ht] at hc ⊢
    obtain ⟨h₁, h₂⟩ := (f i).2 a hc
    exact ⟨(hs i a).trans h₁, (hS i a).trans h₂⟩

end Union

/-- Finitely many tagged unions have a disjoint union whose image without tags is one too and
which is split when they all are. -/
theorem exists_isDisjointUnion (ι : Type) [Finite ι] (M : ι → TaggedCubes d n) :
    ∃ (S : TaggedCubes d n) (inc : ∀ i, M i ⟶ S), IsDisjointUnion (points d n) M S inc ∧
      IsDisjointUnion (MarkedCubes.points d n) (fun i => (forget d n).obj (M i))
        ((forget d n).obj S) (fun i => (forget d n).map (inc i)) ∧
      ((∀ i, IsSplit (M i)) → IsSplit S) := by
  let e := Finite.equivFin (Σ i, Fin (M i).toMarked.card)
  let S : TaggedCubes d n :=
    ⟨⟨Nat.card (Σ i, Fin (M i).toMarked.card),
      fun c => (M (e.symm c).1).toMarked.marked (e.symm c).2⟩,
      fun c => (M (e.symm c).1).split (e.symm c).2⟩
  have hS : ∀ i c, S.toMarked.marked (e ⟨i, c⟩) = (M i).toMarked.marked c :=
    fun i c => congrArg (fun p => (M p.1).toMarked.marked p.2) (e.symm_apply_apply ⟨i, c⟩)
  have hs : ∀ i c, S.split (e ⟨i, c⟩) = (M i).split c :=
    fun i c => congrArg (fun p => (M p.1).split p.2) (e.symm_apply_apply ⟨i, c⟩)
  exact ⟨S, inclOf (S := S) e hS hs, isDisjointUnion_inclOf (S := S) e hS hs,
    MarkedCubes.isDisjointUnion_inclOf (M := fun i => (M i).toMarked) (S := S.toMarked) e hS,
    fun h c => h _ _⟩

end TaggedCubes

end FieldTheoryResults.DefectTriple

end
