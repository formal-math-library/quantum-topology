/-
Tests for disjoint unions of morphisms of extended surfaces.
-/
import Canon.Bordism.ParametrizedSurface.Sanity
import Canon.Lemmas.Bordism.ParametrizedSum
import Canon.FurtherNotions.SurfaceUnion.Morphism

/-!
# Tests for disjoint unions of morphisms of extended surfaces

* The disjoint union of two morphisms is represented by the two homeomorphisms side by side, with
  the sum of the two integers; the half twist of the first of two annuli exchanges the circles of
  that one alone.
* The disjoint union is an operation on the category of extended surfaces: it respects identities
  and composites, with their correction by the triple index.
* Up to natural morphisms with the integer zero it is commutative and associative, and a surface
  without points is a unit.
* A surface is a disjoint union of two others exactly when it is homeomorphic to the one formed here
  with all its data.
-/

namespace FurtherNotions.SurfaceUnionSanity

open AlgebraicTopology BordismB ParametrizedSurface ParametrizedSurfaceSanity
open FurtherTheory.ParametrizedMorphism (eq_of_rep id_rep)

variable {S S' S'' T T' T'' : ParametrizedSurface}

/-- The disjoint union of two morphisms is represented by the two homeomorphisms side by side. -/
theorem isRepresentedBy_morphismSum {f : Morphism S S'} {g : Morphism T T'}
    {h : S.surface.carrier ≃ₜ S'.surface.carrier} {k : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hf : f.IsRepresentedBy h) (hg : g.IsRepresentedBy k) :
    (morphismSum f g).IsRepresentedBy (h.sumCongr k) :=
  ParametrizedSum.sum_rep hf hg

/-- The integers of the two morphisms are added. -/
theorem weight_morphismSum (f : Morphism S S') (g : Morphism T T') :
    (morphismSum f g).weight = f.weight + g.weight :=
  rfl

/-- The disjoint union of two identities is the identity. -/
theorem morphismSum_id (S T : ParametrizedSurface) :
    morphismSum (Morphism.id S) (Morphism.id T) = Morphism.id (surfaceSum S T) :=
  ParametrizedSum.id_sum_id S T

/-- The disjoint union of two composites is the composite of the disjoint unions. -/
theorem morphismSum_comp (f' : Morphism S' S'') (f : Morphism S S') (g' : Morphism T' T'')
    (g : Morphism T T') :
    morphismSum (f'.comp f) (g'.comp g) = (morphismSum f' g').comp (morphismSum f g) :=
  ParametrizedSum.comp_sum_comp f' f g' g

/-- Integers on the two surfaces give their sum on the disjoint union. -/
theorem morphismSum_integers (S T : ParametrizedSurface) (n m : ℤ) :
    morphismSum { Morphism.id S with weight := n } { Morphism.id T with weight := m } =
      { Morphism.id (surfaceSum S T) with weight := n + m } :=
  eq_of_rep (_root_.Equiv.ext fun i => by cases i <;> rfl)
    (isRepresentedBy_morphismSum (id_rep S) (id_rep T))
    (ParametrizedSum.rep_congr (id_rep _) fun x => by cases x <;> rfl) rfl

/-- The half twist of the first of two annuli exchanges its two circles and keeps those of the
second. -/
theorem perm_morphismSum_braid (j : Fin 2) :
    (morphismSum braid (Morphism.id (holes 2))).perm (.inl (0 : Fin 2)) = .inl (1 : Fin 2) ∧
      (morphismSum braid (Morphism.id (holes 2))).perm (.inr j) = .inr j :=
  ⟨rfl, rfl⟩

/-- The exchange of two surfaces side by side, with the integer zero, is natural. -/
theorem exists_exchange :
    ∃ c : ∀ S T : ParametrizedSurface, Morphism (surfaceSum S T) (surfaceSum T S),
      (∀ S T, (c S T).IsRepresentedBy (S := surfaceSum S T) (T := surfaceSum T S)
        (Homeomorph.sumComm _ _) ∧ (c S T).weight = 0) ∧
      ∀ {S S' T T'} (f : Morphism S S') (g : Morphism T T'),
        (c S' T').comp (morphismSum f g) = (morphismSum g f).comp (c S T) :=
  ⟨ParametrizedSum.exchange, fun _ _ => ⟨ParametrizedSum.rep_congr
    (ParametrizedSum.ofDiffeo_rep ..) fun _ => rfl, rfl⟩, ParametrizedSum.exchange_comp_sum⟩

/-- The change of brackets of three surfaces side by side, with the integer zero, is natural. -/
theorem exists_reassociate :
    ∃ a : ∀ S T U : ParametrizedSurface,
        Morphism (surfaceSum (surfaceSum S T) U) (surfaceSum S (surfaceSum T U)),
      (∀ S T U, (a S T U).IsRepresentedBy (S := surfaceSum (surfaceSum S T) U)
        (T := surfaceSum S (surfaceSum T U)) (Homeomorph.sumAssoc _ _ _) ∧
          (a S T U).weight = 0) ∧
      ∀ {S S' T T' U U'} (f : Morphism S S') (g : Morphism T T') (k : Morphism U U'),
        (a S' T' U').comp (morphismSum (morphismSum f g) k) =
          (morphismSum f (morphismSum g k)).comp (a S T U) :=
  ⟨ParametrizedSum.reassociate, fun _ _ _ => ⟨ParametrizedSum.rep_congr
    (ParametrizedSum.ofDiffeo_rep ..) fun _ => rfl, rfl⟩, ParametrizedSum.reassociate_comp_sum⟩

/-- A surface without points beside another one can be dropped, with the integer zero; this is
natural. -/
theorem exists_drop (E : ParametrizedSurface) [IsEmpty E.surface.carrier] :
    ∃ u : ∀ S : ParametrizedSurface, Morphism (surfaceSum E S) S,
      (∀ S, (u S).IsRepresentedBy (S := surfaceSum E S)
        (Homeomorph.emptySum S.surface.carrier E.surface.carrier) ∧ (u S).weight = 0) ∧
      ∀ {S S'} (f : Morphism S S'),
        (u S').comp (morphismSum (Morphism.id E) f) = f.comp (u S) :=
  ⟨fun S => ParametrizedSum.dropLeft E S, fun S => ⟨ParametrizedSum.rep_congr
    (ParametrizedSum.dropLeft_rep E S) fun _ => rfl, rfl⟩, ParametrizedSum.dropLeft_comp_sum E⟩

/-- A surface is a disjoint union of `S` and `T` exactly when a homeomorphism of capped surfaces
onto `surfaceSum S T` respects orientations, circles and Lagrangian subspaces. -/
theorem nonempty_union_iff {U : ParametrizedSurface} :
    Nonempty (Union S T U) ↔ ∃ (σ : U.index ≃ (surfaceSum S T).index)
      (h : U.surface.carrier ≃ₜ (surfaceSum S T).surface.carrier), IsDiscHomeo σ h ∧
        U.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
          (h : C(U.surface.carrier, (surfaceSum S T).surface.carrier))) =
            (surfaceSum S T).lagrangian :=
  ParametrizedSum.nonempty_union_iff

end FurtherNotions.SurfaceUnionSanity
