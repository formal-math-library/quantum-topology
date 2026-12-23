import Canon.CobordismLurie.UncollapsedFun
import Canon.HigherCat.Cell
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.Discrete
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the mapping spaces out of the representables

* The representables are the library's `HigherCat.representable`; the one of `(0, 1)` has three
  cells of multi-index `(0, 1)`, two of them degenerate, where the walking cell has one.
* The variant has the values of maps out of representables: out of the free `Γ`-object on one
  object its level `k` is, up to weak equivalence, the level `k` of the target, for every `k`.
* The level `0` is the space of transformations from the source, and out of the free `Γ`-object
  on a simplex of multi-index `a` it is the level `a` of the target.
* A morphism of multi-indices acts on evaluations by composition, and a degeneracy after a `0`
  need not be a weak equivalence.
* Out of the empty `Γ`-object every level has a point, whatever the target.
-/

namespace CobordismLurie

namespace UncollapsedFunSanity

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

universe u

variable {n : ℕ}

/-- The representables are those of the library. -/
theorem representableFunctor_obj (a : Fin n → SimplexCategory) :
    (representableFunctor.{u} n).obj a = representable a :=
  rfl

/-- The representable of `(0, 1)` has three cells of multi-index `(0, 1)`. -/
theorem card_representableFunctor :
    Nat.card ((((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]).obj (op ![⦋0⦌, ⦋1⦌])) _⦋0⦌) = 3 := by
  show Nat.card (ULift.{0} ((![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) ⟶ ![⦋0⦌, ⦋1⦌])) = 3
  refine (Nat.card_congr ((Equiv.ulift.trans (piFinTwoEquiv fun i : Fin 2 =>
      (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i ⟶ (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i)).trans
    (Equiv.prodCongr SimplexCategory.homEquivOrderHom SimplexCategory.homEquivOrderHom))).trans ?_
  show Nat.card ((Fin 1 →o Fin 1) × (Fin 2 →o Fin 2)) = 3
  rw [Nat.card_congr (Equiv.prodCongr
    (⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩ :
      (Fin 1 →o Fin 1) ≃ {f : Fin 1 → Fin 1 // Monotone f})
    (⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩ :
      (Fin 2 →o Fin 2) ≃ {f : Fin 2 → Fin 2 // Monotone f})), Nat.card_eq_fintype_card]
  decide

/-- Out of the empty `Γ`-object every level of the variant has a point. -/
theorem nonempty_uncollapsedFun_empty (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Nonempty ((uncollapsedFun ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (discrete.obj PEmpty))) C).obj k _⦋0⦌) :=
  ⟨coherentNat.ofNatTrans
    { app := fun d => { app := fun q => ↾fun x => PEmpty.elim x.1
                        naturality := fun _ _ _ => by ext ⟨x, _⟩; exact PEmpty.elim x }
      naturality := fun _ _ _ => by ext _ ⟨x, _⟩; exact PEmpty.elim x }⟩

/-- The pairs of a map `⟨1⟩ ⟶ ⟨m⟩` and a morphism of multi-indices from `l` to `k`. -/
def freePairs (k : Fin n → SimplexCategory) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type where
  obj d := (@Quiver.Hom SegalGamma _ (1 : ℕ) d.1) × ULift.{0, 0} (d.2.unop ⟶ k)
  map f := ↾fun p => (p.1 ≫ f.1, ULift.up (f.2.unop ≫ p.2.down))
  map_id d := by
    ext p : 3
    exact Prod.ext (Category.comp_id _) (ULift.ext _ _ (Category.id_comp _))
  map_comp f g := by
    ext p : 3
    exact Prod.ext (Category.assoc _ _ _).symm (ULift.ext _ _ (Category.assoc _ _ _))

/-- The pair of the identities is universal. -/
def freePairsUniversalElement (k : Fin n → SimplexCategory) :
    UniversalElement (freePairs k) (((1 : ℕ), op k) : SegalGamma × _) where
  elt := (𝟙 _, ULift.up (𝟙 k))
  arrow p := (p.1, p.2.down.op)
  map_arrow := by
    rintro d ⟨γ, ⟨f⟩⟩
    exact Prod.ext (Category.id_comp _) (congrArg ULift.up (Category.comp_id f))
  arrow_map f := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (Category.comp_id _))

/-- The product of the free `Γ`-object on one object with a representable is the diagram
of pairs. -/
def freeSourceIso (k : Fin n → SimplexCategory) :
    freePairs k ⋙ discrete ≅ Functor.uncurry.obj (MonoidalFunSanity.freeGamma n) ⊗
      (CategoryTheory.Prod.snd SegalGamma _ ⋙ (representableFunctor.{0} n).obj k) where
  hom :=
    { app := fun d => { app := fun c => ↾fun x => x, naturality := fun _ _ _ => rfl }
      naturality := by
        rintro ⟨m, l⟩ ⟨m', l'⟩ ⟨γ, θ⟩
        rfl }
  inv :=
    { app := fun d => { app := fun c => ↾fun x => x, naturality := fun _ _ _ => rfl }
      naturality := by
        rintro ⟨m, l⟩ ⟨m', l'⟩ ⟨γ, θ⟩
        rfl }

/-- Out of the free `Γ`-object on one object the level `k` of the variant with representables is
the level `k` of the target, for every multi-index `k` and every target: evaluation at the
generator paired with the identity of `k` is a weak homotopy equivalence. The functor category
has this value only where the walking cell is a representable. -/
theorem isWeakEquivalence_evalAt_uncollapsedFun_freeGamma
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (X := (uncollapsedFun (MonoidalFunSanity.freeGamma n) B).obj k)
      (Y := (B.obj (1 : ℕ)).obj k)
      (coherentNat.evalAt (F := Functor.uncurry.obj (MonoidalFunSanity.freeGamma n) ⊗
          (CategoryTheory.Prod.snd SegalGamma _ ⋙ (representableFunctor.{0} n).obj k.unop))
        (((1 : ℕ), k) : SegalGamma × _)
        (MonoidalFunSanity.freeGamma.generator n, ULift.up (𝟙 k.unop))) := by
  have : IsIso (coherentNat.precomp (freeSourceIso k.unop).hom (Functor.uncurry.obj B)) :=
    MonoidalFunSanity.isIso_precomp _ _
  have h := (isWeakEquivalence_of_isIso
      (coherentNat.precomp (freeSourceIso k.unop).hom (Functor.uncurry.obj B))).comp
    ((freePairsUniversalElement k.unop).isWeakEquivalence_evalAt (Functor.uncurry.obj B))
  rw [coherentNat.precomp_evalAt] at h
  exact h

/-- The representable of the multi-index `0` is a point. -/
theorem bijective_representableFunctor_zeroIndex (l : (Fin n → SimplexCategory)ᵒᵖ)
    (q : SimplexCategoryᵒᵖ) :
    Nonempty ((((representableFunctor.{u} n).obj (zeroIndex n)).obj l).obj q) ∧
      Subsingleton ((((representableFunctor.{u} n).obj (zeroIndex n)).obj l).obj q) :=
  ⟨⟨ULift.up fun _ => SimplexCategory.const _ _ 0⟩,
    ⟨fun _ _ => ULift.ext _ _ (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)⟩⟩

/-- The level `0` of the variant is the space of coherent transformations from `A` to `C`, by
forgetting the point `Δ(0)`. -/
theorem isIso_precomp_fst_zeroIndex (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsIso (coherentNat.precomp (CartesianMonoidalCategory.fst (Functor.uncurry.obj A)
        (CategoryTheory.Prod.snd SegalGamma _ ⋙ (representableFunctor.{u} n).obj (zeroIndex n)))
      (Functor.uncurry.obj C) : _ ⟶ (uncollapsedFun A C).obj (op (zeroIndex n))) := by
  have : IsIso (CartesianMonoidalCategory.fst (Functor.uncurry.obj A)
      (CategoryTheory.Prod.snd SegalGamma _ ⋙
        (representableFunctor.{u} n).obj (zeroIndex n))) := by
    have : ∀ d q, IsIso (((CartesianMonoidalCategory.fst (Functor.uncurry.obj A)
        (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (representableFunctor.{u} n).obj (zeroIndex n))).app d).app q) := fun d q => by
      obtain ⟨⟨y⟩, h⟩ := bijective_representableFunctor_zeroIndex.{u} (n := n) d.2 q
      rw [isIso_iff_bijective]
      exact ⟨fun x x' e => Prod.ext e (h.elim _ _), fun a => ⟨(a, y), rfl⟩⟩
    have : ∀ d, IsIso ((CartesianMonoidalCategory.fst (Functor.uncurry.obj A)
        (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (representableFunctor.{u} n).obj (zeroIndex n))).app d) := fun d =>
      NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  exact MonoidalFunSanity.isIso_precomp _ _

/-- The free `Γ`-object on one simplex of multi-index `a`, which is not constant in the
simplicial directions. -/
abbrev freeGammaOn (a : Fin n → SimplexCategory) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  Functor.curry.obj (freePairs a ⋙ discrete)

/-- A diagram of pairs is recovered from its curried form. -/
def freeGammaOnIso (a : Fin n → SimplexCategory) :
    freePairs a ⋙ discrete ≅ Functor.uncurry.obj (freeGammaOn a) :=
  (Functor.currying.counitIso.app (freePairs a ⋙ discrete)).symm

/-- Out of the free `Γ`-object on one simplex of multi-index `a` the level `0` of the variant is
the level `a` of the target, not its level `0`: the levels of the source in the simplicial
directions are read. -/
theorem isWeakEquivalence_evalAt_uncollapsedFun_freeGammaOn
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (a : Fin n → SimplexCategory) :
    IsWeakEquivalence (X := (uncollapsedFun (freeGammaOn a) B).obj (op (zeroIndex n)))
      (Y := (B.obj (1 : ℕ)).obj (op a))
      (coherentNat.evalAt (F := Functor.uncurry.obj (freeGammaOn a) ⊗
          (CategoryTheory.Prod.snd SegalGamma _ ⋙
            (representableFunctor.{0} n).obj (zeroIndex n)))
        (((1 : ℕ), op a) : SegalGamma × _)
        ((((freeGammaOnIso a).hom.app (((1 : ℕ), op a) : SegalGamma × _)).app (op ⦋0⦌)
          (freePairsUniversalElement a).elt),
          ULift.up fun _ => SimplexCategory.const _ _ 0)) := by
  let p := coherentNat.precomp (CartesianMonoidalCategory.fst
    (Functor.uncurry.obj (freeGammaOn a))
    (CategoryTheory.Prod.snd SegalGamma _ ⋙ (representableFunctor.{0} n).obj (zeroIndex n)))
    (Functor.uncurry.obj B)
  have hp : IsIso p := isIso_precomp_fst_zeroIndex (freeGammaOn a) B
  have : IsIso (coherentNat.precomp (freeGammaOnIso a).hom (Functor.uncurry.obj B)) :=
    MonoidalFunSanity.isIso_precomp _ _
  have h := ((isWeakEquivalence_of_isIso (inv p)).comp
    (isWeakEquivalence_of_isIso
      (coherentNat.precomp (freeGammaOnIso a).hom (Functor.uncurry.obj B)))).comp
    ((freePairsUniversalElement a).isWeakEquivalence_evalAt (Functor.uncurry.obj B))
  rw [Category.assoc, coherentNat.precomp_evalAt] at h
  let x := ((((freeGammaOnIso a).hom.app (((1 : ℕ), op a) : SegalGamma × _)).app (op ⦋0⦌)
    (freePairsUniversalElement a).elt),
      (ULift.up (fun _ => SimplexCategory.const _ _ 0) : ULift.{0, 0} (a ⟶ zeroIndex n)))
  have e := (IsIso.eq_inv_comp p).2 (coherentNat.precomp_evalAt (CartesianMonoidalCategory.fst
    (Functor.uncurry.obj (freeGammaOn a))
    (CategoryTheory.Prod.snd SegalGamma _ ⋙ (representableFunctor.{0} n).obj (zeroIndex n)))
    (G := Functor.uncurry.obj B) (((1 : ℕ), op a) : SegalGamma × _) x)
  exact e ▸ h

/-- Out of the free `Γ`-object on one object every level of the variant is weakly equivalent to
that level of the target. -/
theorem exists_isWeakEquivalence_uncollapsedFun_freeGamma
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∃ f : (uncollapsedFun (MonoidalFunSanity.freeGamma n) B).obj k ⟶ (B.obj (1 : ℕ)).obj k,
      IsWeakEquivalence f :=
  ⟨_, isWeakEquivalence_evalAt_uncollapsedFun_freeGamma B k⟩

/-- Out of the `Γ`-object corepresented by a simplex of multi-index `a` at `⟨1⟩` the level `0` of
the variant is weakly equivalent to the level `a` of the target, for every target. -/
theorem exists_isWeakEquivalence_uncollapsedFun_corepresented
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (a : Fin n → SimplexCategory) :
    ∃ f : (uncollapsedFun (Functor.curry.obj
          (coyoneda.obj (op (((1 : ℕ), op a) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)) ⋙
            discrete)) B).obj (op (zeroIndex n)) ⟶ (B.obj (1 : ℕ)).obj (op a),
      IsWeakEquivalence f := by
  let c : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op a)
  let A := Functor.curry.obj (coyoneda.obj (op c) ⋙ discrete)
  let u : UniversalElement (coyoneda.obj (op c)) c :=
    { elt := 𝟙 c
      arrow := fun q => q
      map_arrow := fun q => Category.id_comp q
      arrow_map := fun q => Category.id_comp q }
  have := isIso_precomp_fst_zeroIndex A B
  have : IsIso (coherentNat.precomp
      (Functor.currying.counitIso.app (coyoneda.obj (op c) ⋙ discrete)).inv
      (Functor.uncurry.obj B)) :=
    MonoidalFunSanity.isIso_precomp _ _
  exact ⟨_, ((isWeakEquivalence_of_isIso (inv (coherentNat.precomp (CartesianMonoidalCategory.fst
      (Functor.uncurry.obj A) (CategoryTheory.Prod.snd SegalGamma _ ⋙
        (representableFunctor.{0} n).obj (zeroIndex n))) (Functor.uncurry.obj B)))).comp
    (isWeakEquivalence_of_isIso (coherentNat.precomp
      (Functor.currying.counitIso.app (coyoneda.obj (op c) ⋙ discrete)).inv
      (Functor.uncurry.obj B)))).comp (u.isWeakEquivalence_evalAt (Functor.uncurry.obj B))⟩

/-- The variant need not be constant in the directions after a `0`: out of the free `Γ`-object on
one object into the constant `Γ`-object at the representable of `(0, 1)` the degeneracy from the
level `(0, 0)` to the level `(0, 1)` is no weak equivalence, two components against three. -/
theorem not_isWeakEquivalence_map_toZero_uncollapsedFun :
    ¬ IsWeakEquivalence ((uncollapsedFun (MonoidalFunSanity.freeGamma 2)
      ((Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]))).map
        (toZero (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory)).op) := fun h => by
  let b : Fin 2 → SimplexCategory := ![⦋0⦌, ⦋1⦌]
  let B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
    (Functor.const SegalGamma).obj ((representableFunctor.{0} 2).obj b)
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_uncollapsedFun_freeGamma B (op (zeroIndex 2))
  obtain ⟨g, hg⟩ := exists_isWeakEquivalence_uncollapsedFun_freeGamma B (op b)
  have e := Nat.card_congr
    ((π₀DiscreteEquiv (ULift.{0, 0} (zeroIndex 2 ⟶ b))).symm.trans
      ((Equiv.ofBijective _ hf.bijective_mapπ₀).symm.trans
        ((Equiv.ofBijective _ h.bijective_mapπ₀).trans
          ((Equiv.ofBijective _ hg.bijective_mapπ₀).trans
            (π₀DiscreteEquiv (ULift.{0, 0} (b ⟶ b)))))))
  have h3 : Nat.card (ULift.{0, 0} (b ⟶ b)) = 3 := card_representableFunctor
  have h2 : Nat.card (ULift.{0, 0} (zeroIndex 2 ⟶ b)) = 2 := by
    refine (Nat.card_congr ((Equiv.ulift.trans (piFinTwoEquiv fun i : Fin 2 =>
        (⦋0⦌ : SimplexCategory) ⟶ (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) i)).trans
      (Equiv.prodCongr SimplexCategory.homEquivOrderHom SimplexCategory.homEquivOrderHom))).trans ?_
    show Nat.card ((Fin 1 →o Fin 1) × (Fin 1 →o Fin 2)) = 2
    rw [Nat.card_congr (Equiv.prodCongr
      (⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩ :
        (Fin 1 →o Fin 1) ≃ {f : Fin 1 → Fin 1 // Monotone f})
      (⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩ :
        (Fin 1 →o Fin 2) ≃ {f : Fin 1 → Fin 2 // Monotone f})), Nat.card_eq_fintype_card]
    decide
  rw [h2, h3] at e
  omega

/-- A morphism of multi-indices acts by composition on the representables: evaluating after it at
a cell `f` is evaluating at `f` composed with it. -/
theorem map_evalAt (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {k k' : (Fin n → SimplexCategory)ᵒᵖ} (h : k ⟶ k')
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌) (f : d.2.unop ⟶ k'.unop) :
    (uncollapsedFun A C).map h ≫
        coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (representableFunctor.{u} n).obj k'.unop)) d ⟨a, ULift.up f⟩ =
      coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (representableFunctor.{u} n).obj k.unop)) d ⟨a, ULift.up (f ≫ h.unop)⟩ :=
  coherentNat.precomp_evalAt _ d _

end UncollapsedFunSanity

end CobordismLurie
