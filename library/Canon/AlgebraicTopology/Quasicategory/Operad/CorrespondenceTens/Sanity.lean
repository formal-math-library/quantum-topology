import Canon.AlgebraicTopology.Quasicategory.Operad.CorrespondenceTens

namespace SimplexCategory

open CategoryTheory Simplicial

/-- `TensObj.toTens` is injective: two objects of `Tens⊗_[k]` with the same object of `Tens⊗` agree.
Catalogue: qt-con-the-map-v-tens-n-tens-m-associated-to-a-convex-image-map. -/
theorem TensObj.toTens_injective {k : ℕ} : Function.Injective (TensObj.toTens (k := k)) :=
  fun _ _ h => (TensObj.equivFiber k).injective (Subtype.ext h)

/-- Every object `x` of `Tens⊗` with `x.k = k` comes from an object of `TensObj k`.
Catalogue: qt-con-the-map-v-tens-n-tens-m-associated-to-a-convex-image-map. -/
theorem TensObj.exists_toTens {k : ℕ} (x : Tens) (h : x.k = k) :
    ∃ X : TensObj k, X.toTens = x :=
  ⟨(TensObj.equivFiber k).symm ⟨x, h⟩,
    congrArg Subtype.val ((TensObj.equivFiber k).apply_symm_apply ⟨x, h⟩)⟩

/-- For a convex-image `α : [k] → [k']`, `v_α(X) → X` is a map of `Tens⊗` whose `Δ` part is `α`
and whose `Assoc⊗` part is the identity of `⟨n⟩`: the fibres are singletons and the chain
condition reads `c₋(v_α X)(i) = α c₋(i)`, `c₊(v_α X)(i) = α c₊(i)`. This pins `v_α` to applying
`α` to both `c₋` and `c₊`.
Catalogue: qt-con-the-map-v-tens-n-tens-m-associated-to-a-convex-image-map. -/
theorem TensObj.map_isTensHom {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) (hα : HasConvexImage α)
    (X : TensObj k) :
    ∃ f : (X.map α hα).toTens ⟶ X.toTens,
      Tens.Hom.lam f = α ∧ Tens.Hom.toAss f = 𝟙 (show Assoc from X.n) :=
  ⟨⟨𝟙 (show Assoc from X.n), α, fun j => by
    change Tens.chain (α.toOrderHom (X.cMinus j))
      [(α.toOrderHom (X.cMinus j), α.toOrderHom (X.cPlus j))] = some (α.toOrderHom (X.cPlus j))
    simp only [Tens.chain, List.foldlM_cons, List.foldlM_nil, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]⟩, rfl, rfl⟩

end SimplexCategory
