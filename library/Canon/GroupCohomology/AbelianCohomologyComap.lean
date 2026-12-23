import Canon.GroupCohomology.AbelianCohomology
import Canon.Lemmas.AbelianCocycle.Basic

/-!
# Functoriality of the third abelian cohomology group

A homomorphism `f : H →* G` of abelian groups pulls an abelian 3-cocycle `(ω, c)` on `G` back to
`(ω ∘ f, c ∘ f)` on `H`.  The pullback of a coboundary is a coboundary, so it induces a
homomorphism of the third abelian cohomology groups.  For automorphisms of `G` this is the action
of `Aut G` on `H³_ab(G, A)`.

## Main definitions

* `groupCohomology.mulAbelianCocycles₃.comap`: the pullback of abelian 3-cocycles.
* `groupCohomology.mulAbelianCohomology₃.comap`: the induced homomorphism of `H³_ab`.
-/

namespace groupCohomology

variable {H G A : Type*} [CommGroup H] [CommGroup G] [CommGroup A]

/-- The pullback `(ω, c) ↦ (ω ∘ f, c ∘ f)` of abelian 3-cocycles along a homomorphism `f`. -/
def mulAbelianCocycles₃.comap (f : H →* G) :
    mulAbelianCocycles₃ G A →* mulAbelianCocycles₃ H A where
  toFun ζ := ⟨(fun a b c => ζ.1.1 (f a) (f b) (f c), fun a b => ζ.1.2 (f a) (f b)),
    (ζ.2 : IsAbelianMulCocycle₃ ζ.1.1 ζ.1.2).comp f⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The pullback of an abelian coboundary is the coboundary of the pulled back cochain. -/
theorem mulAbelianCoboundaries₃_le_comap (f : H →* G) :
    mulAbelianCoboundaries₃ G A ≤
      (mulAbelianCoboundaries₃ H A).comap (mulAbelianCocycles₃.comap f) := by
  rintro _ ⟨κ, rfl⟩
  refine ⟨fun a b => κ (f a) (f b), Subtype.ext (Prod.ext (funext fun a => funext fun b =>
    funext fun c => ?_) rfl)⟩
  change κ (f b) (f c) / κ (f (a * b)) (f c) * κ (f a) (f (b * c)) / κ (f a) (f b) = _
  rw [map_mul, map_mul]
  rfl

/-- The homomorphism `f^* : H³_ab(G, A) →* H³_ab(H, A)` induced by a homomorphism `f : H →* G`
of abelian groups: it takes the class of `(ω, c)` to the class of `(ω ∘ f, c ∘ f)`.

For automorphisms `f` of `G` these maps form the action of `Aut G` on `H³_ab(G, A)`; as `f^*` is
contravariant, it is an action on the right.

See more: egno-tensor-categories p.221
See more: egno-tensor-categories p.222 -/
def mulAbelianCohomology₃.comap (f : H →* G) :
    mulAbelianCohomology₃ G A →* mulAbelianCohomology₃ H A :=
  QuotientGroup.map _ _ (mulAbelianCocycles₃.comap f) (mulAbelianCoboundaries₃_le_comap f)

end groupCohomology
