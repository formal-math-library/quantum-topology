/-
The relations of the planar algebra BMW under a homomorphism of the rings of coefficients.
-/
import Canon.Lemmas.BMWPlanar.Relations
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The relations of BMW under a change of coefficients

Let `f : K →+* K'` be a homomorphism of commutative rings and `a`, `x` units of `K`.  The
relations of the planar algebra BMW at the images of `a` and `x` are the relations at `a` and
`x` with `f` applied to the coefficients.  This is what allows a statement about the planar
algebra over a ring of generic parameters to be carried to the complex parameters.
-/

namespace PlanarAlgebraB

namespace BMW

variable {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K') (a x : Kˣ)

/-- The value of a closed string at the images of the parameters under a ring homomorphism. -/
theorem delta_map :
    BMWAlgebraB.delta (Units.map (f : K →* K') a) (Units.map (f : K →* K') x) =
      f (BMWAlgebraB.delta a x) := by
  simp [BMWAlgebraB.delta]

/-- The list of relations at the images of the parameters under a ring homomorphism is the list
of relations with the homomorphism applied to the coefficients. -/
theorem relationList_map :
    relationList (Units.map (f : K →* K') a) (Units.map (f : K →* K') x) =
      (relationList a x).map fun p => (p.1, p.2.map fun cw => (f cw.1, cw.2)) := by
  simp [relationList]

/-- The linear combination of a list of weighted words commutes with a change of coefficients. -/
theorem combination_map (j : ℕ) (l : List (K × List (Slice Label))) :
    combination j (l.map fun cw => (f cw.1, cw.2)) =
      MonoidAlgebra.mapRingHom (TangleB Label false j j) f (combination j l) := by
  unfold combination
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro cw _
  by_cases h : Valid false j cw.2 j
  · simp [h]
  · simp [h]

/-- Every relation at the images of the parameters under a ring homomorphism is the image of a
relation, coefficient by coefficient. -/
theorem exists_mem_relationsWithLoop_eq_mapRingHom {j : ℕ}
    {r : MonoidAlgebra K' (TangleB Label false j j)}
    (hr : (⟨j, r⟩ : Σ j : ℕ, MonoidAlgebra K' (TangleB Label false j j)) ∈
      relationsWithLoop (Units.map (f : K →* K') a) (Units.map (f : K →* K') x)) :
    ∃ r' : MonoidAlgebra K (TangleB Label false j j),
      (⟨j, r'⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)) ∈ relationsWithLoop a x ∧
        r = MonoidAlgebra.mapRingHom _ f r' := by
  rcases hr with hr | ⟨p, hp, hr⟩
  · obtain ⟨rfl, hr⟩ := Sigma.mk.inj hr
    have hr := eq_of_heq hr
    refine ⟨_, Or.inl rfl, ?_⟩
    rw [hr, delta_map, map_sub]
    simp
  · rw [relationList_map] at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    obtain ⟨rfl, hr⟩ := Sigma.mk.inj hr
    have hr := eq_of_heq hr
    refine ⟨combination p'.1 p'.2, Or.inr ⟨p', hp', rfl⟩, ?_⟩
    rw [hr, combination_map]

/-- A map of the basis commutes with a change of coefficients. -/
theorem mapDomain_mapRingHom {G H : Type*} [Monoid G] [Monoid H] (g : G → H)
    (r : MonoidAlgebra K G) :
    MonoidAlgebra.mapDomain g (MonoidAlgebra.mapRingHom G f r) =
      MonoidAlgebra.mapRingHom H f (MonoidAlgebra.mapDomain g r) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, MonoidAlgebra.mapDomain_add, hp, hq]
  | single X c =>
    simp only [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomain_single]

end BMW

end PlanarAlgebraB
