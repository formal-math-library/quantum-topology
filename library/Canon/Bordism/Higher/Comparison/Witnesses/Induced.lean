import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels

/-!
# Functors induced by morphisms of symmetric monoidal Segal spaces

A functor induced by such a morphism extends, on objects, the map that it is said to extend.

## Main results

* `HigherBord.IsInducedBySymmetricMonoidalMap.nonempty_iso_obj`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherBord

variable {P A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} {i : P ⟶ A} {c : P ⟶ T}
  {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}

/-- The morphism extends the map: the functor sends the image of every object of `P` to the image
of that object in `T`, up to isomorphism. -/
theorem IsInducedBySymmetricMonoidalMap.nonempty_iso_obj
    (h : IsInducedBySymmetricMonoidalMap i c G) (hT : IsSymmetricMonoidal T)
    (x : (P.obj (1 : ℕ)).Obj) :
    Nonempty (G.obj (hoCat.mk (objMap (i.app (1 : ℕ)) x)) ≅
      hoCat.mk (objMap (c.app (1 : ℕ)) x)) := by
  obtain ⟨T', w, Z, β, hT', hw, h₀, h₁, ⟨γ⟩⟩ := h
  have := FurtherTheory.isEquivalence_hoCat_map_app hT hT' w hw
  let S := (T'.obj (1 : ℕ)).obj (op (zeroIndex (0 + 1)))
  have : SSet.KanComplex S := (hT'.1 (1 : ℕ)).1.kanComplex_obj 0 _
  -- the two ends of a path lie in one component
  obtain ⟨q, hq⟩ := (isWeakEquivalence_pathSpace_const S).bijective_mapπ₀.2
    (SSet.π₀.mk (objMap (β.app (1 : ℕ)) x))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective q
  have hz : ∀ j : Fin 2, SSet.π₀.mk (X := S) (objMap ((β ≫ pathGamma.ev T' j).app (1 : ℕ)) x) =
      SSet.π₀.mk z := fun j =>
    (congrArg (SSet.mapπ₀ (pathSpace.ev S j)) hq).symm.trans
      (congrArg (fun f : S ⟶ S => SSet.mapπ₀ f (SSet.π₀.mk z)) (pathSpace.const_ev S j))
  have e := (hz 0).trans (hz 1).symm
  rw [h₀, h₁] at e
  obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq S e
  obtain ⟨δ⟩ := hoCat.nonempty_iso_of_edge (X := T'.obj (1 : ℕ)) p
  exact ⟨(hoCat.map (w.app (1 : ℕ))).preimageIso
    (γ.app (hoCat.mk (objMap (i.app (1 : ℕ)) x)) ≪≫ δ)⟩

end HigherBord
