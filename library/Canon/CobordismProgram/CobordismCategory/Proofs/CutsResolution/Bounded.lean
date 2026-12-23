import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.SimplexSquash
import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Nerve
import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.Stabilisation

/-!
# Long manifolds with cuts in one euclidean space

A structured family needs only boundedly many coordinates near each parameter.  The long manifolds
with cuts that lie in one euclidean space over all parameters form a simplicial subspace, and
pulling back along the squash of extended simplices, whose image lies in a compact set, deforms
each level into it and keeps it there.  So the inclusion is a weak homotopy equivalence.

## Main definitions

* `CobordismProgram.LongManifold.boundedCuts F E d`: the subspace of those in one euclidean space.

## Main results

* `CobordismProgram.LongManifold.isWeakEquivalence_diag_boundedInclusion`
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat MonoidalCategory
  CartesianMonoidalCategory Set

open scoped ContDiff

noncomputable section

namespace CobordismProgram.LongManifold

open CutsResolution (squash squashMap map_squash contDiff_squashMap sum_squashMap)
open Smoothing (IsBoundedFamily)

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d p l m : ℕ}

/-- Being bounded passes to pullbacks along smooth maps of extended simplices. -/
theorem isBoundedFamily_reparam {G : Set (GraphInf F E 1 l)} (h : IsBoundedFamily F E d G)
    {P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ} (hPs : ContDiff ℝ ∞ P)
    (hP : ∀ x, ∑ j, P x j = ∑ i, x i) :
    IsBoundedFamily F E d (reparamGraph P hP ⁻¹' G) := by
  obtain ⟨r, M, f, hM, hf, rfl⟩ := h
  obtain ⟨M', g, hM', hg, hgG⟩ := IsStructuredFamily.exists_reparam hPs hP hM hf
  exact ⟨r, M', g, hM', hg, hgG⟩

/-- Being bounded passes to pullbacks along maps of vertex sets. -/
theorem isBoundedFamily_spatial {A : LongCuts F E d p l} (h : IsBoundedFamily F E d A.graph)
    (f : Fin (m + 1) → Fin (l + 1)) : IsBoundedFamily F E d (A.spatial f).graph :=
  isBoundedFamily_reparam h (ExtSimplex.pushforward f).contDiff (ExtSimplex.sum_pushforward f)

/-- A structured long family pulled back along a map of parameters with relatively compact image
is bounded. -/
theorem isBoundedFamily_of_isCompact {G : Set (GraphInf F E 1 l)}
    (h : IsStructuredFamily F E d univ G) {P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ}
    (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) {K : Set (ExtSimplex l)}
    (hK : IsCompact K) (hPK : ∀ s, ExtSimplex.reparam P hP s ∈ K) :
    IsBoundedFamily F E d (reparamGraph P hP ⁻¹' G) := by
  obtain ⟨U, -, hKU, r, M, f, hM, hf, hG⟩ := h.exists_of_isCompact isOpen_univ hK
  obtain ⟨M', g, hM', hg, hgG⟩ := IsStructuredFamily.exists_reparam hPs hP hM hf
  refine ⟨r, M', g, ?_, hg, hgG.trans ?_⟩
  · have he : (fun q : (Fin 1 → ℝ) × ExtSimplex m => (q.1, ExtSimplex.reparam P hP q.2)) ⁻¹'
        (univ ∩ Prod.snd ⁻¹' U) = univ :=
      eq_univ_of_forall fun q => ⟨trivial, hKU (hPK q.2)⟩
    exact he ▸ hM'
  · rw [hG]
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hKU (hPK z.1.1.2.2)⟩⟩

namespace LongCuts

/-- The long manifolds with cuts pulled back along a smooth map of extended simplices. -/
def reparam {P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ} (hPs : ContDiff ℝ ∞ P)
    (hP : ∀ x, ∑ j, P x j = ∑ i, x i) (A : LongCuts F E d p l) : LongCuts F E d p m where
  cuts j s := A.cuts j (ExtSimplex.reparam P hP s)
  isSmooth_cuts j := by
    obtain ⟨G, hG, hGa⟩ := A.isSmooth_cuts j
    exact ⟨G ∘ P, hG.comp hPs, fun s => hGa (ExtSimplex.reparam P hP s)⟩
  monotone_cuts _ := A.monotone_cuts _
  eq_or_ne i j := (A.eq_or_ne i j).imp (fun h _ => h _) fun h _ => h _
  graph := reparamGraph P hP ⁻¹' A.graph
  isFamily := A.isFamily.reparam hPs hP
  regular j s z hz hzp := by
    obtain ⟨w, hw, hwz, hne⟩ := A.regular j (ExtSimplex.reparam P hP s)
      (reparamGraph P hP z) hz
      (congrArg (fun q : (Fin 1 → ℝ) × ExtSimplex m => (q.1, ExtSimplex.reparam P hP q.2)) hzp :)
    refine ⟨((z.1.1, w.1.2), w.2), ?_, rfl, hne⟩
    have he : reparamGraph P hP (((z.1.1, w.1.2), w.2) : GraphInf F E 1 m) = w :=
      Prod.ext (Prod.ext hwz.symm rfl) rfl
    rw [mem_preimage, he]
    exact hw

/-- The long manifolds with cuts pulled back along the squash with the values `τ` at the
vertices. -/
def squashed (τ : Fin (l + 1) → ℝ) (A : LongCuts F E d p l) : LongCuts F E d p l :=
  A.reparam (contDiff_squashMap τ) (sum_squashMap τ)

/-- The squash commutes with the simplicial maps. -/
theorem squashed_spatial {f : Fin (m + 1) → Fin (l + 1)} (hf : Monotone f)
    (τ : Fin (l + 1) → ℝ) (A : LongCuts F E d p l) :
    (A.squashed τ).spatial f = (A.spatial f).squashed (τ ∘ f) := by
  refine LongCuts.ext (funext fun j => funext fun s =>
    congrArg (A.cuts j) (map_squash hf τ s).symm) ?_
  ext z
  have hz : reparamGraph (squashMap τ) (sum_squashMap τ) (GraphInf.map f z) =
      GraphInf.map f (reparamGraph (squashMap (τ ∘ f)) (sum_squashMap (τ ∘ f)) z) :=
    Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (map_squash hf τ z.1.1.2.2).symm)) rfl) rfl
  exact Iff.of_eq (congrArg (· ∈ A.graph) hz)

/-- The squash with no values changes nothing. -/
theorem squashed_zero (A : LongCuts F E d p l) : A.squashed (fun _ => 0) = A := by
  have h : ∀ s : ExtSimplex l, squash (fun _ => 0) s = s := fun s =>
    ExtSimplex.ext (CutsResolution.squashMap_zero s.1)
  refine LongCuts.ext (funext fun j => funext fun s => congrArg (A.cuts j) (h s)) ?_
  ext z
  exact Iff.of_eq (congrArg (· ∈ A.graph)
    (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (h z.1.1.2.2))) rfl) rfl))

/-- The full squash lies in one euclidean space. -/
theorem isBoundedFamily_squashed_one (A : LongCuts F E d p l) :
    IsBoundedFamily F E d (A.squashed fun _ => 1).graph := by
  obtain ⟨K, hK, hKs⟩ := CutsResolution.exists_isCompact_range_squash_one l
  exact isBoundedFamily_of_isCompact A.isFamily (contDiff_squashMap _) (sum_squashMap _) hK hKs

end LongCuts

variable (F E) (d)

/-- The space of long manifolds with `p + 1` cuts in one euclidean space. -/
def boundedCutsLevel (p : ℕ) : SSet.{0} where
  obj L := {A : LongCuts F E d p L.unop.len // IsBoundedFamily F E d A.graph}
  map f := TypeCat.ofHom fun A => ⟨A.1.spatial f.unop.toOrderHom, isBoundedFamily_spatial A.2 _⟩
  map_id L := by
    ext A : 3
    exact Subtype.ext (LongCuts.spatial_id A.1)
  map_comp f g := by
    ext A : 3
    exact Subtype.ext (LongCuts.spatial_comp (⇑g.unop.toOrderHom) (⇑f.unop.toOrderHom) A.1)

/-- The simplicial space of long manifolds with cuts in one euclidean space. -/
def boundedCuts : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj P := boundedCutsLevel F E d P.unop.len
  map g :=
    { app := fun _ => TypeCat.ofHom fun A => ⟨A.1.reindex g.unop.toOrderHom, A.2⟩
      naturality := fun _ _ _ => rfl }

/-- The inclusion of the long manifolds with cuts in one euclidean space. -/
def boundedInclusion : boundedCuts F E d ⟶ longCuts F E d where
  app _ :=
    { app := fun _ => TypeCat.ofHom Subtype.val
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Squashing a level completely. -/
def squashLevel (p : ℕ) : longCutsLevel F E d p ⟶ boundedCutsLevel F E d p where
  app _ := TypeCat.ofHom fun A => ⟨A.squashed fun _ => 1, A.isBoundedFamily_squashed_one⟩
  naturality _ _ f := by
    ext A : 3
    exact Subtype.ext
      (LongCuts.squashed_spatial f.unop.toOrderHom.monotone (fun _ => 1) A).symm

/-- The squashing homotopy on a level. -/
def squashHomotopy (p : ℕ) :
    SSet.Homotopy (𝟙 (longCutsLevel F E d p))
      (squashLevel F E d p ≫ (boundedInclusion F E d).app (op ⦋p⦌)) where
  h :=
    { app := fun L => TypeCat.ofHom fun x : LongCuts F E d p L.unop.len × _ =>
        x.1.squashed fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)
      naturality := fun L L' f => by
        ext x : 3
        exact (LongCuts.squashed_spatial f.unop.toOrderHom.monotone
          (fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)) x.1).symm }
  h₀ := by
    ext L A
    refine (congrArg (LongCuts.squashed · A) ?_).trans A.squashed_zero
    exact funext fun _ => Nat.cast_zero
  h₁ := by
    ext L A
    exact congrArg (LongCuts.squashed · A) (funext fun _ => Nat.cast_one)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The squashing homotopy on a level, inside the long manifolds in one euclidean space. -/
def boundedSquashHomotopy (p : ℕ) :
    SSet.Homotopy (𝟙 (boundedCutsLevel F E d p))
      ((boundedInclusion F E d).app (op ⦋p⦌) ≫ squashLevel F E d p) where
  h :=
    { app := fun L => TypeCat.ofHom
        fun x : {A : LongCuts F E d p L.unop.len // IsBoundedFamily F E d A.graph} × _ =>
        ⟨x.1.1.squashed fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ),
          isBoundedFamily_reparam x.1.2 (contDiff_squashMap _) (sum_squashMap _)⟩
      naturality := fun L L' f => by
        ext x : 3
        exact Subtype.ext (LongCuts.squashed_spatial f.unop.toOrderHom.monotone
          (fun j => (((SSet.stdSimplex.objEquiv x.2).toOrderHom j : ℕ) : ℝ)) x.1.1).symm }
  h₀ := by
    ext L A
    refine Subtype.ext ((congrArg (LongCuts.squashed · A.1) ?_).trans A.1.squashed_zero)
    exact funext fun _ => Nat.cast_zero
  h₁ := by
    ext L A
    exact Subtype.ext (congrArg (LongCuts.squashed · A.1) (funext fun _ => Nat.cast_one))
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The inclusion of the long manifolds with cuts in one euclidean space is a weak homotopy
equivalence in each degree. -/
theorem isWeakEquivalence_boundedInclusion (P : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence ((boundedInclusion F E d).app P) :=
  isWeakEquivalence_of_homotopyInverse _ (squashLevel F E d P.unop.len)
    (HomotopyClass.mk_eq_of_homotopy (boundedSquashHomotopy F E d P.unop.len)).symm
    (HomotopyClass.mk_eq_of_homotopy (squashHomotopy F E d P.unop.len)).symm

/-- On the diagonals the inclusion is a weak homotopy equivalence. -/
theorem isWeakEquivalence_diag_boundedInclusion :
    HigherCat.IsWeakEquivalence (Bisimplicial.diag.map (boundedInclusion F E d)) :=
  Bisimplicial.isWeakEquivalence_diag_map _ (isWeakEquivalence_boundedInclusion F E d)

end CobordismProgram.LongManifold
