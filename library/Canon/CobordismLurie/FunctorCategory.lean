import Canon.CobordismLurie.UncollapsedFun
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# The comparison maps of the universal property of the functor category

For `Γ`-objects `A`, `C` in n-uple simplicial spaces and an n-uple simplicial space `E`, a
coherent transformation `A × E → C` can be restricted along each map `Δ(k) → E` out of a
representable. The results form a coherent map from `E` to the variant of `Fun⊗(A, C)` that uses
the representables `Δ(k)` where `Fun⊗(A, C)` uses the walking cells `Θ(k)`. The quotient maps
`Δ(k) → Θ(k)` map the latter to the variant. The two maps together are the natural zigzag from
the transformations `A × E → C` to the maps `E → Fun⊗(A, C)`.

## Main definitions

* `CobordismLurie.cellQuotient n`: the quotient maps `Δ(k) → Θ(k)`.
* `CobordismLurie.restrictAlongSimplices A C E`: the first leg of the zigzag.
* `CobordismLurie.toUncollapsedMaps A C E`: the second leg of the zigzag, pointing backwards.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace CobordismLurie

variable {n : ℕ}

/-- The quotient map from a representable onto the walking cell of the same multi-index, natural
in the multi-index. -/
def cellQuotient (n : ℕ) : representableFunctor.{u} n ⟶ NUpleSimplicialSpace.cell.{u} n :=
  Functor.whiskerRight
    ({ app := fun _ =>
        { app := fun _ => ↾fun f => Quot.mk _ f
          naturality := fun _ _ _ => rfl }
       naturality := fun _ _ _ => rfl } : yoneda ⟶ NUpleSimplicialSpace.cellSet n)
    ((Functor.whiskeringRight _ _ _).obj
      (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u)))

/-- The evaluation of a representable on the points of an n-uple simplicial space `E`: at a
multi-index `l` it sends a morphism `f` from `l` to `k` and a simplex `e` of `E_k` to the simplex
`E(f) e` of `E_l`. -/
def representablePairing (E : NUpleSimplicialSpace.{u} n) (k l : (Fin n → SimplexCategory)ᵒᵖ) :
    ((representableFunctor.{u} n).obj k.unop).obj l ⊗ E.obj k ⟶ E.obj l where
  app q := ↾fun (p : ULift.{u} (l.unop ⟶ k.unop) × (E.obj k).obj q) =>
    (E.map p.1.down.op).app q p.2
  naturality q q' g := by
    ext ⟨f, e⟩
    exact NatTrans.naturality_apply (E.map (ULift.down (α := l.unop ⟶ k.unop) f).op) g e

/-- The evaluation pairing is natural in the multi-index at which the representable is read. -/
theorem representablePairing_natural (E : NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) {l l' : (Fin n → SimplexCategory)ᵒᵖ} (h : l ⟶ l') :
    ((representableFunctor.{u} n).obj k.unop).map h ▷ E.obj k ≫ representablePairing E k l' =
      representablePairing E k l ≫ E.map h := by
  ext q ⟨f, e⟩
  change (E.map (h.unop ≫ (ULift.down (α := l.unop ⟶ k.unop) f)).op).app q e = _
  rw [op_comp, Functor.map_comp]
  rfl

/-- The pairing of `A × Δ(k)` with the level `k` of `E` into `A × E`. -/
def restrictPairing (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
        (representableFunctor.{u} n).obj k.unop)).obj d ⊗ E.obj k ⟶
      (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E)).obj d :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ representablePairing E k d.2)

/-- The pairing of `A × Δ(k)` with `E_k` is natural. -/
theorem restrictPairing_natural (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d') :
    (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
        (representableFunctor.{u} n).obj k.unop)).map f ▷ E.obj k ≫ restrictPairing A E k d' =
      restrictPairing A E k d ≫
        (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E)).map f := by
  ext q ⟨⟨a, g⟩, e⟩
  exact Prod.ext rfl (congrArg (fun ψ => ψ.app q (g, e)) (representablePairing_natural E k f.2))

/-- Restriction along the maps `Δ(k) → E`, at one level: a coherent transformation out of `A × E`
and a simplex of `E_k` give a simplex of the level `k` of `uncollapsedFun A C`. -/
def restrictLevel (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) :
    E ⊗ (Functor.const _).obj (coherentNat (Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma _ ⋙ E)) (Functor.uncurry.obj C)) ⟶
      uncollapsedFun A C where
  app k := lift (snd _ _) (fst _ _) ≫ coherentNat.pair (restrictPairing A E k)
    (restrictPairing_natural A E k) (Functor.uncurry.obj C)
  naturality k k' h := by
    ext q ⟨e, φ⟩
    refine Subtype.ext ?_
    funext m σ
    ext r ⟨⟨a, f⟩, t, s⟩
    refine congrArg (fun y => (φ.1 m σ).app r ((a, y), t, s)) ?_
    change (E.map (ULift.down (α := σ.left.2.unop ⟶ k'.unop) f).op).app r
        ((SSet.yonedaEquiv.symm ((E.map h).app q e)).app r s) =
      (E.map ((ULift.down (α := σ.left.2.unop ⟶ k'.unop) f) ≫ h.unop).op).app r
        ((SSet.yonedaEquiv.symm e).app r s)
    rw [op_comp, Functor.map_comp,
      show SSet.yonedaEquiv.symm ((E.map h).app q e) = SSet.yonedaEquiv.symm e ≫ E.map h from
        SSet.yonedaEquiv.symm_apply_eq.2 (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])]
    rfl

/-- The pairing that reads a simplex of a constant second factor as a parameter. -/
theorem constPairing_natural (E : NUpleSimplicialSpace.{u} n) (N : SSet.{u})
    (k k' : (Fin n → SimplexCategory)ᵒᵖ) (h : k ⟶ k') :
    E.map h ▷ N ≫ 𝟙 _ = 𝟙 (E.obj k ⊗ N) ≫ (E ⊗ (Functor.const _).obj N).map h := by
  ext q ⟨e, φ⟩ <;> rfl

/-- The first leg of the zigzag, pointing forwards: it sends a homotopy coherent transformation
`φ : A × E → C` of `Γ`-objects, with `E` constant in `Γ`, to the homotopy coherent map from `E`
that takes a point `e` of the level `k` to the restriction of `φ` along `A × Δ(k) → A × E`, where
`Δ(k) → E` classifies `e`. A simplex of `E_k` restricts in the same way, with the simplex as
parameter, and the resulting map out of `E` is strictly natural in the multi-index.

See more: standard textbooks
Convention: restriction is along Δ(k) → E, since a point of E_k need not factor strictly through the quotient Θ(k); the target is the variant of the functor category with representables, joined to it by `toUncollapsedMaps`. -/
def restrictAlongSimplices (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) :
    coherentNat (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E))
        (Functor.uncurry.obj C) ⟶
      coherentNat E (uncollapsedFun A C) :=
  coherentNat.restrict (F := E) (fun _ => 𝟙 _) (constPairing_natural E _)
    (coherentNat.ofNatTrans (restrictLevel A C E))

/-- The map from the functor category to its variant with representables: restriction along the
quotient maps `Δ(k) → Θ(k)`. -/
def toUncollapsedFun (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun A C ⟶ uncollapsedFun A C where
  app k := coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
    (CategoryTheory.Prod.snd SegalGamma _) ((cellQuotient.{u} n).app k.unop))
    (Functor.uncurry.obj C)
  naturality k k' h := by
    refine (coherentNat.precomp_comp _ _ _).symm.trans
      (Eq.trans ?_ (coherentNat.precomp_comp _ _ _))
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, (cellQuotient n).naturality]

/-- The second leg of the zigzag, pointing backwards: it sends a homotopy coherent map
`E → Fun⊗(A, C)` to its composite with the map `Fun⊗(A, C) → uncollapsedFun A C`, which at the
level `k` restricts a transformation `A × Θ(k) → C` along the quotient map `Δ(k) → Θ(k)`. Like
`restrictAlongSimplices` it ends in the maps into the variant with representables.

See more: standard textbooks
Convention: the walking cell is the quotient of the representable of the same multi-index, as in the definition of the functor category. -/
def toUncollapsedMaps (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) :
    coherentNat E (symmMonoidalFun A C) ⟶ coherentNat E (uncollapsedFun A C) :=
  coherentNat.postcomp E (toUncollapsedFun A C)

end CobordismLurie
