import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# The site with one point

Presheaves on a site with one object, whose space has a point, are sets. A set is quasicompact
exactly when it is finite, all sets are quasiseparated, and all subsets are open.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData

universe w'

noncomputable section

namespace ComplementaryLemmas.PointSite

/-- The object of the site with one point. -/
abbrev point : Discrete PUnit.{1} := ⟨⟨⟩⟩

variable {P : PerfdData.{0, 0, w'} (Discrete PUnit.{1})} [Nonempty (P.space.obj point)]
  {F : (Discrete PUnit.{1})ᵒᵖ ⥤ Type}

/-- A cover of a point contains the identity. -/
theorem id_mem_of_mem_vTopology {R : Sieve point} (hR : R ∈ P.vTopology point) : R (𝟙 _) := by
  have key {T : Discrete PUnit.{1}} {S : Sieve T} (h : P.vPrecoverage.Saturate T S) : S (𝟙 T) := by
    induction h with
    | of X R hR =>
      obtain ⟨Z, g, hg⟩ : ∃ (Z : Discrete PUnit.{1}) (g : Z ⟶ X), R g := by
        rcases hR with ⟨-, h⟩ | ⟨Z, g, rfl, -⟩
        · obtain ⟨Z, g, hg, -⟩ := h (Classical.arbitrary (P.space.obj point))
          exact ⟨Z, g, hg⟩
        · exact ⟨Z, g, Presieve.singleton_self g⟩
      exact ⟨Z, ⟨⟨Subsingleton.elim _ _⟩⟩, g, hg, Subsingleton.elim _ _⟩
    | top => trivial
    | pullback X S _ Y f ih => simpa using S.downward_closed ih f
    | transitive X S R _ _ ih ih' => simpa using ih' ih
  exact key hR

/-- Every subpresheaf is open. -/
theorem isOpenSubfunctor (G : Subfunctor F) : P.IsOpenSubfunctor G := fun T s => by
  refine ⟨{_t | s ∈ G.obj (op T)}, isOpen_const, fun T' g => ?_⟩
  obtain rfl : T' = T := Subsingleton.elim _ _
  obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
  rw [op_id, Functor.map_id_apply]
  exact ⟨fun h _ _ => h, fun h => h ⟨Classical.arbitrary (P.space.obj point), rfl⟩⟩

/-- A presheaf is quasicompact exactly when it is finite. -/
theorem isQuasiCompact_iff : P.IsQuasiCompact F ↔ Finite (F.obj (op point)) := by
  have hcov {ι : Type} {s : ι → F.obj (op point)} :
      P.JointlyCovers F (fun _ => point) s ↔ Function.Surjective s := by
    refine ⟨fun h x => ?_, fun h T x => ?_⟩
    · obtain ⟨Z, a, b, ⟨i, f, hf⟩, -⟩ := id_mem_of_mem_vTopology (h point x)
      obtain rfl : Z = point := Subsingleton.elim _ _
      obtain rfl : b = 𝟙 _ := Subsingleton.elim _ _
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      exact ⟨i, by simpa using hf⟩
    · obtain ⟨i, rfl⟩ := h x
      exact GrothendieckTopology.covering_of_eq_top _
        (Sieve.id_mem_iff_eq_top.1 (Sieve.le_generate _ _ _ ⟨i, 𝟙 _, rfl⟩))
  refine ⟨fun h => ?_, fun h ι X s hs => ?_⟩
  · obtain ⟨t, ht⟩ := h _ (fun _ => point) id (hcov.2 Function.surjective_id)
    have : Finite t := t.finite_toSet
    exact Finite.of_surjective _ (hcov.1 ht)
  · obtain rfl : X = fun _ => point := Subsingleton.elim _ _
    have hs' := hcov.1 hs
    have := Fintype.ofFinite (F.obj (op point))
    classical
    refine ⟨Finset.univ.image (Function.surjInv hs'), hcov.2 fun x => ?_⟩
    exact ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, Function.surjInv_eq hs' x⟩

/-- Every presheaf is quasiseparated. -/
theorem isQuasiSeparated : P.IsQuasiSeparated F := fun G H a b hG hH => by
  have := isQuasiCompact_iff.1 hG
  have := isQuasiCompact_iff.1 hH
  exact isQuasiCompact_iff.2 (Finite.of_equiv _ (pullbackObjIso a b (op point) ≪≫
    Types.pullbackIsoPullback _ _).toEquiv.symm)

/-- The points of a presheaf that lie in a set. -/
def subpresheaf (A : Set (F.obj (op point))) : Subfunctor F where
  obj _ := A
  map {T T'} f x hx := by
    obtain rfl : T' = T := Subsingleton.elim _ _
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [CategoryTheory.Functor.map_id]

/-- Sheafification changes no subpresheaf. -/
theorem sheafify_obj (G : Subfunctor F) :
    (G.sheafify P.vTopology).obj (op point) = G.obj (op point) := by
  refine subset_antisymm (fun x hx => ?_) (Subfunctor.le_sheafify _ _ _)
  have h : F.map (𝟙 point).op x ∈ G.obj (op point) := id_mem_of_mem_vTopology hx
  rwa [op_id, Functor.map_id_apply] at h

end ComplementaryLemmas.PointSite
