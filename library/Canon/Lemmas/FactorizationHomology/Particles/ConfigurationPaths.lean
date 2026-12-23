/-
Finite sets of moving points of the plane.
-/
import Canon.Lemmas.FactorizationHomology.Particles.Configurations
import Mathlib.Analysis.Complex.Basic

/-!
# Moving points of the plane

A simplex of finite sets of points in a part of the plane is a finite set of complex functions on
the simplex without common values.

* `FactorizationHomology.AnnulusReversal.tracks`: the functions of a simplex.
* `FactorizationHomology.AnnulusReversal.points`: the points of a vertex.
* `FactorizationHomology.AnnulusReversal.exists_tracks_eq`: every such set is a simplex.
-/

open CategoryTheory Simplicial Opposite Topology Set

noncomputable section

namespace FactorizationHomology.AnnulusReversal

variable {X : TopCat.{0}} {R : X → X → Prop} {z : C(X, ℂ)}

/-- The paths of complex numbers in a configuration of singular simplices. -/
def tracks (z : C(X, ℂ)) {d : SimplexCategoryᵒᵖ} (S : (TopCat.configurations X R).obj d) :
    Set C(stdSimplex ℝ (Fin (d.unop.len + 1)), ℂ) :=
  (fun σ => z.comp (TopCat.toSSetObjEquiv X d σ)) '' S.1

/-- The restriction to a face. -/
def face {n : ℕ} (k : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map _⟩

/-- The points on a face. -/
theorem tracks_δ {n : ℕ} (S : (TopCat.configurations X R) _⦋n + 1⦌) (k : Fin (n + 2)) :
    tracks z ((TopCat.configurations X R).δ k S) = (fun f => f.comp (face k)) '' tracks z S := by
  refine (image_image _ _ _).trans (Eq.trans ?_ (image_image _ _ _).symm)
  refine image_congr fun σ _ => ContinuousMap.ext fun p => congrArg z ?_
  exact TopCat.toSSetObjEquiv_δ_apply σ k p

/-- There are finitely many points. -/
theorem finite_tracks {d : SimplexCategoryᵒᵖ} (S : (TopCat.configurations X R).obj d) :
    (tracks z S).Finite := S.2.1.image _

/-- The points lie in the space. -/
theorem mem_range_of_mem_tracks {d : SimplexCategoryᵒᵖ} {S : (TopCat.configurations X R).obj d} {f}
    (hf : f ∈ tracks z S) (p) : f p ∈ range z := by
  obtain ⟨σ, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

/-- The complex numbers in a configuration of points. -/
def points (z : C(X, ℂ)) (v : (TopCat.configurations X R) _⦋0⦌) : Set ℂ :=
  (fun f => f (stdSimplex.vertex 0)) '' tracks z v

/-- A configuration of points consists of constant functions. -/
theorem tracks_eq_image_points (v : (TopCat.configurations X R) _⦋0⦌) :
    tracks z v = ContinuousMap.const _ '' points z v := by
  refine Eq.trans ?_ (image_image _ _ _).symm
  refine (image_id _).symm.trans (image_congr fun f _ => ContinuousMap.ext fun p => ?_)
  exact congrArg f (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)

/-- There are finitely many points. -/
theorem finite_points (v : (TopCat.configurations X R) _⦋0⦌) : (points z v).Finite :=
  (finite_tracks v).image _

/-- The complex numbers lie in the space. -/
theorem points_subset_range (v : (TopCat.configurations X R) _⦋0⦌) : points z v ⊆ range z :=
  image_subset_iff.2 fun _ hf => mem_range_of_mem_tracks hf _

/-- The number of points. -/
theorem ncard_points (v : (TopCat.configurations X R) _⦋0⦌) :
    (points z v).ncard = (tracks z v).ncard := by
  rw [tracks_eq_image_points, ncard_image_of_injective]
  exact fun a b h => DFunLike.congr_fun h (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 1))

/-- The points at the ends of an edge. -/
theorem points_δ (S : (TopCat.configurations X R) _⦋1⦌) (k : Fin 2) :
    points z ((TopCat.configurations X R).δ k S) =
      (fun f => f (stdSimplex.vertex (k.succAbove 0))) '' tracks z S := by
  rw [points, tracks_δ, image_image]
  refine image_congr fun f _ => congrArg f ?_
  exact stdSimplex.map_vertex _ _

variable (hz : IsEmbedding z) (hR : ∀ x y, R x y ↔ x ≠ y)
include hz

/-- A configuration is determined by its functions. -/
theorem eq_of_tracks_eq {d : SimplexCategoryᵒᵖ} {S T : (TopCat.configurations X R).obj d}
    (h : tracks z S = tracks z T) : S = T :=
  Subtype.ext <| Function.Injective.image_injective (fun _ _ h =>
    (TopCat.toSSetObjEquiv X d).injective ((ContinuousMap.cancel_left hz.injective).1 h)) h

/-- A configuration of points is determined by its points. -/
theorem eq_of_points_eq {v w : (TopCat.configurations X R) _⦋0⦌} (h : points z v = points z w) :
    v = w :=
  eq_of_tracks_eq hz (by rw [tracks_eq_image_points, tracks_eq_image_points, h])

/-- When a single point returns. -/
theorem δ_eq_iff {S : (TopCat.configurations X R) _⦋1⦌} {f} (hS : tracks z S = {f}) :
    (TopCat.configurations X R).δ 0 S = (TopCat.configurations X R).δ 1 S ↔
      f (stdSimplex.vertex 0) = f (stdSimplex.vertex 1) := by
  have h : points z ((TopCat.configurations X R).δ 0 S) =
      points z ((TopCat.configurations X R).δ 1 S) ↔
      f (stdSimplex.vertex 0) = f (stdSimplex.vertex 1) := by
    rw [points_δ, points_δ, hS, image_singleton, image_singleton, singleton_eq_singleton_iff,
      eq_comm]
    rfl
  exact ⟨fun e => h.1 (congrArg _ e), fun e => eq_of_points_eq hz (h.2 e)⟩

include hR

/-- Different points do not meet. -/
theorem ne_of_mem_tracks {d : SimplexCategoryᵒᵖ} {S : (TopCat.configurations X R).obj d} {f g}
    (hf : f ∈ tracks z S) (hg : g ∈ tracks z S) (hfg : f ≠ g) (p) : f p ≠ g p := by
  obtain ⟨σ, hσ, rfl⟩ := hf
  obtain ⟨τ, hτ, rfl⟩ := hg
  exact hz.injective.ne ((hR _ _).1 (S.2.2 hσ hτ (fun h => hfg (h ▸ rfl)) p))

/-- Different points are different on every face. -/
theorem injOn_comp_face {n : ℕ} (S : (TopCat.configurations X R) _⦋n + 1⦌) (k : Fin (n + 2)) :
    InjOn (fun f => f.comp (face k)) (tracks z S) := fun f hf g hg h => by
  by_contra hfg
  exact ne_of_mem_tracks hz hR hf hg hfg _ (DFunLike.congr_fun h (stdSimplex.vertex 0))

/-- The faces have the same number of points. -/
theorem ncard_tracks_δ {n : ℕ} (S : (TopCat.configurations X R) _⦋n + 1⦌) (k : Fin (n + 2)) :
    (tracks z ((TopCat.configurations X R).δ k S)).ncard = (tracks z S).ncard := by
  rw [tracks_δ, (injOn_comp_face hz hR S k).ncard_image]

/-- The number of points on an edge. -/
theorem ncard_tracks_eq (S : (TopCat.configurations X R) _⦋1⦌) :
    (tracks z S).ncard = (points z ((TopCat.configurations X R).δ 0 S)).ncard := by
  rw [ncard_points, ncard_tracks_δ hz hR]

/-- Finitely many functions without common values are a configuration. -/
theorem exists_tracks_eq {n : ℕ} {A : Set C(stdSimplex ℝ (Fin (n + 1)), ℂ)} (hA : A.Finite)
    (hz' : ∀ f ∈ A, ∀ p, f p ∈ range z) (hne : A.Pairwise fun f g => ∀ p, f p ≠ g p) :
    ∃ S : (TopCat.configurations X R) _⦋n⦌, tracks z S = A := by
  have hi : Function.Injective fun σ => z.comp (TopCat.toSSetObjEquiv X (op ⦋n⦌) σ) := fun _ _ h =>
    (TopCat.toSSetObjEquiv X _).injective ((ContinuousMap.cancel_left hz.injective).1 h)
  refine ⟨⟨_, hA.preimage hi.injOn, fun σ hσ τ hτ h p => ?_⟩, image_preimage_eq_of_subset ?_⟩
  · exact (hR _ _).2 fun e => hne hσ hτ (hi.ne h) p (congrArg z e)
  · intro f hf
    let g : C(stdSimplex ℝ (Fin (n + 1)), X) :=
      ⟨fun p => hz.toHomeomorph.symm ⟨f p, hz' f hf p⟩, by fun_prop⟩
    refine ⟨(TopCat.toSSetObjEquiv X _).symm g, ContinuousMap.ext fun p => ?_⟩
    refine (congrArg (fun h : C(_, X) => z (h p)) (Equiv.apply_symm_apply _ g)).trans ?_
    exact congrArg Subtype.val (hz.toHomeomorph.apply_symm_apply ⟨f p, hz' f hf p⟩)

/-- Finitely many points of the space are a configuration. -/
theorem exists_points_eq {A : Set ℂ} (hA : A.Finite) (hz' : A ⊆ range z) :
    ∃ v : (TopCat.configurations X R) _⦋0⦌, points z v = A := by
  obtain ⟨v, hv⟩ := exists_tracks_eq hz hR (hA.image (ContinuousMap.const (stdSimplex ℝ (Fin 1))))
    (by rintro _ ⟨a, ha, rfl⟩ p; exact hz' ha)
    (by rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h p e; exact h (congrArg _ e))
  refine ⟨v, ?_⟩
  rw [points, hv, image_image]
  exact image_id _

end FactorizationHomology.AnnulusReversal
