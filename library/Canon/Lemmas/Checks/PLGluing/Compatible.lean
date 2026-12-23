/-
Compatible gluings are those along which a homeomorphism descends.
-/
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses
import Canon.Lemmas.StatementNotions.PLTopology.Decompositions
import Canon.StatementNotions.PLHomeoGluing

/-!
# Homeomorphisms that descend along gluings

* `PLBlob.Gluing.isCompatible_boundary_iff_existsUnique`: a homeomorphism of two manifolds descends
  to the glued manifolds if and only if the gluings are compatible with it on the boundary.
-/

open Function

namespace PLBlob.Gluing

variable {k : ℕ} {X X' Y Y' : Manifold (k + 1)}

/-- The relation `PLBlob.Gluing.IsCompatible` says exactly that homeomorphisms descend: a
homeomorphism `f` from `X` to `Y` induces a homeomorphism `f'` of the glued manifolds that is `φ'`
on the boundary if and only if the gluings are compatible with `f` on the boundary and `φ'`.  There
is at most one such `f'`. -/
theorem isCompatible_boundary_iff_existsUnique (g : Gluing X X') (g' : Gluing Y Y') (f : X.Homeo Y)
    (φ' : X'.boundary.Homeo Y'.boundary) :
    g.IsCompatible g' f.boundary φ' ↔
      ∃! f' : X'.Homeo Y', f' ∘ g.proj = g'.proj ∘ f ∧ f'.boundary = φ' := by
  constructor
  · intro h
    have hb : Bijective f := EquivLike.bijective f
    have hi (x : X.boundary) : f (X.incl x) = Y.incl (f.boundary x) := rfl
    have hfam := h.isPLFamily_descend (n := 0) (fun _ => hb) (fun _ => hi) f.isPL.isPLFamily
    obtain ⟨f', hf'⟩ := PLTopology.exists_homeo_of_bijective
      (hfam.isPL (stdSimplex.vertex 0)) (h.bijective_descend hb hi)
    refine ⟨f', ⟨funext fun x => ?_, PLHomeo.ext fun z => Y'.incl_injective ?_⟩, fun e he => ?_⟩
    · rw [comp_apply, hf', h.descend_proj hb hi, comp_apply]
    · rw [Manifold.incl_boundary, hf', h.descend_incl hb hi]
    · refine PLHomeo.ext (g.proj_surjective.forall.2 fun x => ?_)
      rw [hf', h.descend_proj hb hi]
      exact congrFun he.1 x
  · rintro ⟨f', ⟨hf, rfl⟩, -⟩
    have hp (x : X.boundary) : g'.proj (Y.incl (f.boundary x)) = f' (g.proj (X.incl x)) :=
      (congrFun hf (X.incl x)).symm
    refine ⟨fun x y => ?_, fun x z hxz => ?_⟩
    · rw [hp, hp, (EquivLike.injective f').eq_iff]
    · rw [hp, hxz, Manifold.incl_boundary]

end PLBlob.Gluing
