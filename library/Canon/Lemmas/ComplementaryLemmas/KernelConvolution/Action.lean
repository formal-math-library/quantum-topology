import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Universal

/-!
# Kernels acting on sheaves

Let `X ⟶ S` be a morphism.  A sheaf `K` on `X ×_S X` acts on the sheaves on `X ×_S Q`: the sheaf
`K · G` is the direct image of `K(x, y) ⊗ G(y, q)` under the projection that forgets `y`.  Here this
is said by a universal property, in terms of points with values in arbitrary objects `T`.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal AlgebraicGeometry Limits

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {X S : C} (f : X ⟶ S)

/-- Let `W` be the product of `X` with an object `Q` over `S`.  The point `w` of `W` arises from the
point `w'` when its first coordinate is moved along `u`: if `u = (x, y)` and `w' = (y, q)`, then
`w = (x, q)`. -/
structure IsComposite {W Q : C} (a : W ⟶ X) (b : W ⟶ Q) {T : C} (u : T ⟶ pullback f f)
    (w' w : T ⟶ W) : Prop where
  /-- The new first coordinate. -/
  fst : u ≫ pullback.fst f f = w ≫ a
  /-- The old first coordinate. -/
  snd : u ≫ pullback.snd f f = w' ≫ a
  /-- The other coordinate stays. -/
  rest : w' ≫ b = w ≫ b

variable {f} {W Q : C} {a : W ⟶ X} {b : W ⟶ Q}

namespace IsComposite

/-- The condition is stable under a change of `T`. -/
lemma pull {T' T : C} (φ : T' ⟶ T) {u : T ⟶ pullback f f} {w' w : T ⟶ W}
    (h : IsComposite f a b u w' w) : IsComposite f a b (φ ≫ u) (φ ≫ w') (φ ≫ w) :=
  ⟨by simp [h.fst], by simp [h.snd], by simp [h.rest]⟩

/-- Moving the first coordinate twice. -/
lemma trans {T : C} {u₁ u₂ u : T ⟶ pullback f f} {w₀ w₁ w₂ : T ⟶ W}
    (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u₁ u₂ u)
    (h₁ : IsComposite f a b u₁ w₁ w₀) (h₂ : IsComposite f a b u₂ w₂ w₁) :
    IsComposite f a b u w₂ w₀ :=
  ⟨h.fst.symm.trans h₁.fst, h.rest.symm.trans h₂.snd, h₂.rest.trans h₁.rest⟩

end IsComposite

variable (F : SheafFormalism.{v, u, v₁, u₁} C)

variable (f a b) in
/-- An action of the sheaves on `X ×_S X` on the sheaves on `W = X ×_S Q` that is given by kernels:
`(K · G)(x, q)` is the direct image of `K(x, y) ⊗ G(y, q)` under the projection that forgets `y`,
also after a base change and after a tensor product with another sheaf. -/
structure Action where
  /-- The product `K · G`. -/
  act : F.D (pullback f f) ⥤ F.D W ⥤ F.D W
  /-- The map from `(K · G)(x, q)` to `K(x, y) ⊗ G(y, q)`. -/
  ev {T : C} {u : T ⟶ pullback f f} {w' w : T ⟶ W} (h : IsComposite f a b u w' w)
    (K : F.D (pullback f f)) (G : F.D W) :
    (F.pull w).obj ((act.obj K).obj G) ⟶ (F.pull u).obj K ⊗ (F.pull w').obj G
  ev_natural {T : C} {u : T ⟶ pullback f f} {w' w : T ⟶ W} (h : IsComposite f a b u w' w)
    {K K' : F.D (pullback f f)} {G G' : F.D W} (k : K ⟶ K') (g : G ⟶ G') :
    (F.pull w).map ((act.map k).app G ≫ (act.obj K').map g) ≫ ev h K' G' =
      ev h K G ≫ ((F.pull u).map k ⊗ₘ (F.pull w').map g)
  ev_pull {T' T : C} (φ : T' ⟶ T) {u : T ⟶ pullback f f} {w' w : T ⟶ W}
    (h : IsComposite f a b u w' w) (K : F.D (pullback f f)) (G : F.D W) :
    ev (h.pull φ) K G ≫ ((pullIso F rfl K).hom ⊗ₘ (pullIso F rfl G).hom) =
      (pullIso F rfl _).hom ≫ (F.pull φ).map (ev h K G) ≫ δ (F.pull φ) _ _
  isUniversal {T : C} {u : T ⟶ pullback f f} {w' w : T ⟶ W} (h : IsComposite f a b u w' w)
    (sq : IsPullback w (u ≫ pullback.snd f f) (a ≫ f) f) (K : F.D (pullback f f)) (G : F.D W) :
    IsUniversal F w (ev h K G)
  isStable {T' T : C} {φ : T' ⟶ T} {u : T' ⟶ pullback f f} {w' : T' ⟶ W} {w : T ⟶ W}
    (h : IsComposite f a b u w' (φ ≫ w))
    (sq : IsPullback φ (u ≫ pullback.snd f f) (w ≫ a ≫ f) f) (M : F.D T)
    (K : F.D (pullback f f)) (G : F.D W) :
    IsUniversal F φ (δ (F.pull φ) M ((F.pull w).obj ((act.obj K).obj G)) ≫
      (𝟙 ((F.pull φ).obj M) ⊗ₘ ((pullIso F rfl _).inv ≫ ev h K G)))

end ComplementaryLemmas.KernelConvolution
