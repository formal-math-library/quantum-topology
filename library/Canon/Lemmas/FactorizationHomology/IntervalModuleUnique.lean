/-
The value on a marked surface is determined, as a module category, up to equivalence.
-/
import Canon.Lemmas.FactorizationHomology.AttachmentUnique

/-!
# Uniqueness of the module category of a marked surface

* `FactorizationHomology.IsIntervalModuleOf.exists_equivalence`: two right module categories that
  are the value of factorization homology on a surface through one embedding of the plane are
  equivalent, compatibly with the actions.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat PrTensor
open CategoryTheory.MonoidalCategory.MonoidalRightAction (curriedAction)

noncomputable section

namespace FactorizationHomology

variable {k : Type w} [CommRing k]

/-- **The module category of a marked surface is unique up to equivalence.**  If `M` over `A` and
`M'` over `A'` are both the value on `S` through `c`, for naturally equivalent maps `𝔽` and `𝔽'`,
there are equivalences `Φ : M ≌ M'` and `Ψ : A ≌ A'` and a natural isomorphism
`Φ (m ⊙ a) ≅ Φ m ⊙ Ψ a`. -/
theorem IsIntervalModuleOf.exists_equivalence {𝔽 𝔽' : (Mfld2Op.{w+1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w+1} false} {c : Surface.plane.{w+1} false ⟶ S}
    {A M A' M' : CategoryTheory.Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier M.carrier]
    [MonoidalCategory A'.carrier] [BraidedCategory A'.carrier] {θ' : 𝟭 A'.carrier ≅ 𝟭 A'.carrier}
    [MonoidalRightAction A'.carrier M'.carrier]
    (h : IsIntervalModuleOf 𝔽 c A θ M) (h' : IsIntervalModuleOf 𝔽' c A' θ' M')
    (e : AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽') :
    ∃ (Φ : M.carrier ≌ M'.carrier) (Ψ : A.carrier ≌ A'.carrier),
      Nonempty (Functor.uncurry.obj (curriedAction A.carrier M.carrier).flip ⋙ Φ.functor ≅
        Φ.functor.prod Ψ.functor ⋙
          Functor.uncurry.obj (curriedAction A'.carrier M'.carrier).flip) :=
  h.2.1.exists_equivalence h'.2.1 e

end FactorizationHomology

end
