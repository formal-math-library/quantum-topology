/-
The space of the double of the sphere with two bulk insertions is at most a line.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.MarkedSphere
import Canon.Lemmas.DefectTQFT.FRS.RoundSpherePair
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The space of the double of the two-point sphere

The double of the round sphere with two bulk insertions is two round spheres with two marks each,
of colours `l` and `r`.  For simple colours with `l true ≅ (l false)ᘁ` and
`r true ≅ (r false)ᘁ` its space in a theory of Reshetikhin–Turaev type is at most a line.

## Main results

* `DefectTQFT.FRS.finrank_obj_doubleSurface_le_one`.
-/

open CategoryTheory MonoidalCategory DGGPR AlgebraicTopology
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [TensorCat.IsFusion k C]
  [Fintype (TensorCat.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- The round sphere with two marks of dual simple colours has at most a line. -/
theorem finrank_obj_polarSphere_le_one (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d) {c : Bool → C}
    [Simple (c true)] (e : c true ≅ ((c false)ᘁ : C)) :
    Module.finrank k (Z.obj (polarSphere false c)) ≤ 1 := by
  have : ConnectedSpace (polarSphere false c).surface.carrier :=
    Manifold.connectedSpace_sphere 2
  have hb : Spanning.betti (polarSphere false c) = 0 := by
    have : Subsingleton (singularCohomologyB ℝ (polarSphere false c).surface.carrier ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
    exact Module.finrank_zero_of_subsingleton
  have hl : RT.HasMarksList (polarSphere false c) [(c true, false), (c false, false)] := by
    refine ⟨[poleMark false c true, poleMark false c false], ?_, fun p => ?_, rfl⟩
    · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩
      exact Bool.noConfusion (polePt_injective (congrArg MarkedPoint.pt (List.mem_singleton.1 h)))
    · refine ⟨fun h => ?_, fun ⟨b, hb⟩ => ?_⟩
      · rcases List.mem_cons.1 h with rfl | h
        exacts [⟨true, rfl⟩, ⟨false, (List.mem_singleton.1 h).symm⟩]
      · subst hb
        cases b
        exacts [List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), List.mem_cons_self ..]
  exact (RT.finrank_obj_sphere_le hθ hd Z _ hb _ hl (List.cons_ne_nil _ _)).trans
    (RT.finrank_invariants_pair_eq_one e).le

/-- **The space of the double of the two-point sphere is at most a line.** -/
theorem finrank_obj_doubleSurface_le_one (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d) {l r : Bool → C}
    [Simple (l true)] [Simple (r true)] (e : l true ≅ ((l false)ᘁ : C))
    (e' : r true ≅ ((r false)ᘁ : C)) :
    Module.finrank k (Z.obj (doubleSurface l r)) ≤ 1 :=
  (RT.finrank_obj_sum Z _ _).trans_le ((Nat.mul_le_mul
    (finrank_obj_polarSphere_le_one hθ hd Z e) (finrank_obj_polarSphere_le_one hθ hd Z e')).trans
    (one_mul 1).le)

end DefectTQFT.FRS

end
