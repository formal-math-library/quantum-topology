import Canon.AlgebraicTopology.Quasicategory.Monoidal.AlgebraObject

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

namespace CategoryTheory.DeltaPlus

/-- The inclusion `Δ ⥤ Δ+`, `[n] ↦ [n]`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
def incl : SimplexCategory ⥤ DeltaPlus where
  obj a := bare a.len
  map f := f.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `[n] → [n]+`, `i ↦ i`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
def unitIncl (n : ℕ) : bare n ⟶ plusPt n :=
  ⟨⟨fun i => (i : WithTop (Fin (n + 1))), fun _ _ h => WithTop.coe_le_coe.2 h⟩,
    fun _ => WithTop.coe_ne_top⟩

/-- `[0]+ → [n]+`, `0 ↦ i`, `+ ↦ +`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
def pointAt (n : ℕ) (i : Fin (n + 1)) : plusPt 0 ⟶ plusPt n :=
  ⟨⟨fun x => x.map fun _ => i, fun x y h => by
    induction y using WithTop.recTopCoe
    · exact le_top
    · induction x using WithTop.recTopCoe
      · exact absurd h (by simp)
      · exact le_rfl⟩, fun _ => WithTop.map_eq_top_iff⟩

/-- The Segal map `[0]+ → [n]+`, `0 ↦ n`, `+ ↦ +`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
def segalEdge (n : ℕ) : plusPt 0 ⟶ plusPt n := pointAt n (Fin.last n)

/-- The action map `[0]+ → [1]+`, `0 ↦ 0`, `+ ↦ +`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.3.
Catalogue: ht-con-action-functor. -/
def actionEdge : plusPt 0 ⟶ plusPt 1 := pointAt 1 0

/-- `WithTop (Fin (n + 1)) ≃o Fin (n + 2)`, `+ ↦ n + 1`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.6.
Catalogue: ht-def-category-of-modules-over-an-algebra. -/
def withTopFinIso (n : ℕ) : WithTop (Fin (n + 1)) ≃o Fin (n + 1 + 1) where
  toFun x := WithTop.recTopCoe (Fin.last _) Fin.castSucc x
  invFun := Fin.lastCases ⊤ fun i => (i : WithTop (Fin (n + 1)))
  left_inv x := by
    induction x using WithTop.recTopCoe <;>
      simp only [WithTop.recTopCoe_top, WithTop.recTopCoe_coe, Fin.lastCases_last,
        Fin.lastCases_castSucc]
  right_inv i := by
    induction i using Fin.lastCases <;>
      simp only [WithTop.recTopCoe_top, WithTop.recTopCoe_coe, Fin.lastCases_last,
        Fin.lastCases_castSucc]
  map_rel_iff' {a b} := by
    induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;>
      simp only [Equiv.coe_fn_mk, WithTop.recTopCoe_top, WithTop.recTopCoe_coe, Std.le_refl,
        not_le.2 (Fin.castSucc_lt_last _), top_le_iff, WithTop.coe_ne_top, Fin.le_last, le_top,
        Fin.castSucc_le_castSucc_iff, WithTop.coe_le_coe]

/-- The length of `φ(a)`, `φ([n]) = [n]`, `φ([n]+) = [n + 1]`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.6.
Catalogue: ht-def-category-of-modules-over-an-algebra. -/
def len (a : DeltaPlus) : ℕ :=
  match a with
  | bare n => n
  | plusPt n => n + 1

/-- `φ` on morphisms, through `withTopFinIso`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.6.
Catalogue: ht-def-category-of-modules-over-an-algebra. -/
def toSimplexMap {a b : DeltaPlus} (f : Hom a b) : Fin (len a + 1) →o Fin (len b + 1) :=
  match a, b, f with
  | bare _, bare _, f => f
  | bare _, plusPt m, f => (withTopFinIso m).toOrderEmbedding.toOrderHom.comp f.1
  | plusPt n, plusPt m, f => ((withTopFinIso m).toOrderEmbedding.toOrderHom.comp f.1).comp
      (withTopFinIso n).symm.toOrderEmbedding.toOrderHom
  | plusPt _, bare _, f => PEmpty.elim f

/-- GR's functor `φ : Δ+ ⥤ Δ`, `[n] ↦ [n]`, `[n]+ ↦ [n + 1]` (`+` the last vertex).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.6.
Catalogue: ht-def-category-of-modules-over-an-algebra. -/
def toSimplex : DeltaPlus ⥤ SimplexCategory where
  obj a := ⦋len a⦌
  map f := SimplexCategory.Hom.mk (toSimplexMap f)
  map_id a := by
    cases a
    · rfl
    · ext i; exact congrArg Fin.val ((withTopFinIso _).apply_symm_apply i)
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c
    all_goals first | (exact PEmpty.elim f) | (exact PEmpty.elim g) | rfl | skip
    all_goals
      ext i
      exact congrArg (fun x => ((withTopFinIso _ (g.1 x) : Fin _) : ℕ))
        ((withTopFinIso _).symm_apply_apply _).symm

end CategoryTheory.DeltaPlus

noncomputable section

namespace SSet

variable {A X X₁ X₂ Y₁ Y₂ : SSet.{u}}

/-- `N(Δ+ᵒᵖ)` in `SSet.{u}`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
abbrev deltaPlusOpNerve : SSet.{u} := uliftFunctor.obj (nerve DeltaPlusᵒᵖ)

/-- The vertex `a` of `N(Δ+ᵒᵖ)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
abbrev deltaPlusVertex (a : DeltaPlus) : deltaPlusOpNerve.{u} _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (op a))

/-- The edge `fᵒᵖ : b → a` of `N(Δ+ᵒᵖ)` of `f : a ⟶ b` in `Δ+`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
abbrev deltaPlusEdge {a b : DeltaPlus} (f : a ⟶ b) : deltaPlusOpNerve.{u} _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f.op)

/-- `N(Δᵒᵖ) ↪ N(Δ+ᵒᵖ)`, the nerve of `DeltaPlus.incl`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
def deltaPlusIncl : deltaOpNerve.{u} ⟶ deltaPlusOpNerve.{u} :=
  uliftFunctor.map (nerveMap DeltaPlus.incl.op)

/-- The inclusion of the fibre `X_v ⟶ X`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
abbrev fiberι (p : X ⟶ deltaPlusOpNerve.{u}) (v : DeltaPlus) :
    fiber p (deltaPlusVertex v) ⟶ X :=
  pullback.fst p (const (X := Δ[0]) (deltaPlusVertex v))

/-- `p` is a *module* for `A⊗ = q`, with `r : A ⟶ X`: `r` exhibits `q` as the pullback of `p`
along `N(Δᵒᵖ) ↪ N(Δ+ᵒᵖ)`, `p` is a coCartesian fibration, and for every `n ≥ 0` and all
coCartesian transports `F, G` along `[n] → [n]+` and `[0]+ → [n]+` (`0 ↦ n`), the Segal map
`(F, G) : X_{[n]+} ⟶ X_{[n]} × X_{[0]+}` is a categorical equivalence.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
def IsModuleCategory (q : A ⟶ deltaOpNerve.{u}) (p : X ⟶ deltaPlusOpNerve.{u}) (r : A ⟶ X) :
    Prop :=
  IsPullback r q p deltaPlusIncl ∧ IsCocartesianFibration p ∧
    ∀ (n : ℕ) (F : fiber p (deltaPlusVertex (.plusPt n)) ⟶ fiber p (deltaPlusVertex (.bare n)))
      (G : fiber p (deltaPlusVertex (.plusPt n)) ⟶ fiber p (deltaPlusVertex (.plusPt 0))),
      (∃ H, IsCocartesianTransportOver p (deltaPlusEdge (DeltaPlus.unitIncl n))
        (fiberι p (.plusPt n)) (F ≫ fiberι p (.bare n)) H) →
      (∃ H, IsCocartesianTransportOver p (deltaPlusEdge (DeltaPlus.segalEdge n))
        (fiberι p (.plusPt n)) (G ≫ fiberι p (.plusPt 0)) H) →
      IsCategoricalEquivalence (lift F G)

/-- A module `A^{+,⊗}` for `A⊗ = q`: the fibration `p`, the copy `r` of `A⊗`, and the laws.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.2.
Catalogue: ht-def-module-category. -/
structure ModuleCategory (q : A ⟶ deltaOpNerve.{u}) where
  /-- The total space `X`. -/
  total : SSet.{u}
  /-- `p : X ⟶ N(Δ+ᵒᵖ)`. -/
  p : total ⟶ deltaPlusOpNerve.{u}
  /-- `r : A ⟶ X`. -/
  restrict : A ⟶ total
  /-- The module laws: pullback of `q`, coCartesian fibration, Segal condition. -/
  isModuleCategory : IsModuleCategory q p restrict

variable {q : A ⟶ deltaOpNerve.{u}}

/-- The *action functor* `A × M ⟶ M`, `(a, m) ↦ a ⊗ m`, `M = X_{[0]+}`, `A = X_{[1]}`:
`pair(a, m) ∈ X_{[1]+}` has coCartesian transports to `a`, to `m` (over `[0]+ → [1]+`,
`0 ↦ 1`) and to `a ⊗ m` (over `[0]+ → [1]+`, `0 ↦ 0`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.3.
Catalogue: ht-con-action-functor. -/
structure ModuleAction (M : ModuleCategory q) where
  /-- `(a, m) ↦ (a, m) ∈ X_{[1]+}`. -/
  pair : fiber M.p (deltaPlusVertex (.bare 1)) ⊗ fiber M.p (deltaPlusVertex (.plusPt 0)) ⟶ M.total
  /-- `(a, m) ↦ a ⊗ m`. -/
  act : fiber M.p (deltaPlusVertex (.bare 1)) ⊗ fiber M.p (deltaPlusVertex (.plusPt 0)) ⟶
    fiber M.p (deltaPlusVertex (.plusPt 0))
  /-- `pair(a, m)` has a coCartesian transport to `a` over `[1] → [1]+`. -/
  transport_fst : ∃ H, IsCocartesianTransportOver M.p (deltaPlusEdge (DeltaPlus.unitIncl 1)) pair
    (fst _ _ ≫ fiberι M.p (.bare 1)) H
  /-- `pair(a, m)` has a coCartesian transport to `m` over `[0]+ → [1]+`, `0 ↦ 1`. -/
  transport_snd : ∃ H, IsCocartesianTransportOver M.p (deltaPlusEdge (DeltaPlus.segalEdge 1))
    pair (snd _ _ ≫ fiberι M.p (.plusPt 0)) H
  /-- `pair(a, m)` has a coCartesian transport to `a ⊗ m` over `[0]+ → [1]+`, `0 ↦ 0`. -/
  transport_act : ∃ H, IsCocartesianTransportOver M.p (deltaPlusEdge DeltaPlus.actionEdge) pair
    (act ≫ fiberι M.p (.plusPt 0)) H

/-- A morphism of `A-mod = 1-Cat^{Mon+} ×_{1-Cat^Mon} {A⊗}`: a functor over `N(Δ+ᵒᵖ)` preserving
coCartesian edges (a natural transformation) and restricting to `𝟙` on `A⊗`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.4.
Catalogue: ht-def-category-of-module-categories. -/
def ModuleCategory.IsHom (M N : ModuleCategory q) (F : M.total ⟶ N.total) : Prop :=
  F ≫ N.p = M.p ∧ M.restrict ≫ F = N.restrict ∧
    ∀ e, IsCocartesianEdge M.p e → IsCocartesianEdge N.p (F.app _ e)

/-- `A-mod`, the category of left `A`-module categories (strict morphisms).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.4.
Catalogue: ht-def-category-of-module-categories. -/
instance : Category (ModuleCategory q) where
  Hom M N := {F : M.total ⟶ N.total // M.IsHom N F}
  id _ := ⟨𝟙 _, Category.id_comp _, Category.comp_id _, fun _ h => h⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [Category.assoc, g.2.1, f.2.1],
    by rw [← Category.assoc, f.2.2.1, g.2.2.1], fun e h => g.2.2.2 _ (f.2.2.2 e h)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- `p` is a *right* `A`-module: a module for `A^rev-mult = q ≫ N(revᵒᵖ)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.5.
Catalogue: ht-def-category-of-right-module-categories. -/
def IsRightModuleCategory (q : A ⟶ deltaOpNerve.{u}) (p : X ⟶ deltaPlusOpNerve.{u}) (r : A ⟶ X) :
    Prop :=
  IsModuleCategory (monoidalRev q) p r

/-- `A-mod^r := A^rev-mult-mod`, with the category structure of `A^rev-mult-mod`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.4.5.
Catalogue: ht-def-category-of-right-module-categories. -/
abbrev RightModuleCategory (q : A ⟶ deltaOpNerve.{u}) : Type (u + 1) :=
  ModuleCategory (monoidalRev q)

/-- The edges along which the Segal conditions are formed: the maps (3.1) of `Δ`,
`[n] → [n]+` and `[0]+ → [n]+`, `0 ↦ n`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.1.
Catalogue: ht-def-right-lax-functor-of-a-modules. -/
def IsDeltaPlusSegalEdge (e : deltaPlusOpNerve.{u} _⦋1⦌) : Prop :=
  (∃ (n : ℕ) (i : Fin n), e = deltaPlusEdge (DeltaPlus.incl.map (SimplexCategory.mkOfSucc i))) ∨
    ∃ n : ℕ, e = deltaPlusEdge (DeltaPlus.unitIncl n) ∨ e = deltaPlusEdge (DeltaPlus.segalEdge n)

/-- A *right-lax functor* `(F^Alg, F^mod)` of modules: over `N(Δ+ᵒᵖ)`, preserving coCartesian edges
over the Segal edges (not over the action maps).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.1.
Catalogue: ht-def-right-lax-functor-of-a-modules. -/
def IsRightLaxModuleFunctor (p₁ : X₁ ⟶ deltaPlusOpNerve.{u}) (p₂ : X₂ ⟶ deltaPlusOpNerve.{u})
    (F : X₁ ⟶ X₂) : Prop :=
  F ≫ p₂ = p₁ ∧ PreservesCocartesianEdgesOver IsDeltaPlusSegalEdge p₁ p₂ F

/-- A right-lax functor `M → N` of `A`-modules: right-lax, with `F^Alg = 𝟙_A`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.1.
Catalogue: ht-def-right-lax-functor-of-a-modules. -/
def ModuleCategory.IsRightLaxHom (M N : ModuleCategory q) (F : M.total ⟶ N.total) : Prop :=
  IsRightLaxModuleFunctor M.p N.p F ∧ M.restrict ≫ F = N.restrict

/-- A *left-lax functor* of modules between Cartesian presentations `pᵢ` over `N(Δ+ᵒᵖ)ᵒᵖ`: its
opposite is right-lax between the opposite modules.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.2, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.2.
Catalogue: ht-def-left-lax-functor-of-a-modules. -/
def IsLeftLaxModuleFunctor (p₁ : Y₁ ⟶ deltaPlusOpNerve.{u}.op) (p₂ : Y₂ ⟶ deltaPlusOpNerve.{u}.op)
    (F : Y₁ ⟶ Y₂) : Prop :=
  IsRightLaxModuleFunctor (opFunctor.map p₁ ≫ opFunctorCompOpFunctorIso.hom.app _)
    (opFunctor.map p₂ ≫ opFunctorCompOpFunctorIso.hom.app _) (opFunctor.map F)

/-- `AssocAlg+mod(A, M)`: right-lax sections `∗^{+,⊗} = N(Δ+ᵒᵖ) ⟶ X`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.4.
Catalogue: ht-def-module-over-an-algebra-object. -/
def moduleSections (p : X ⟶ deltaPlusOpNerve.{u}) :
    (relativeFunctorSpace (𝟙 deltaPlusOpNerve.{u}) p).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => IsRightLaxModuleFunctor (𝟙 _) p (relativeFunctorSpace.toHom v)

/-- The fibre over `s ≫ r` of restriction `AssocAlg+mod(A, M) ⟶ Fun(N(Δᵒᵖ), X)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.4.
Catalogue: ht-def-module-over-an-algebra-object. -/
abbrev sectionModules (p : X ⟶ deltaPlusOpNerve.{u}) (r : A ⟶ X) (s : deltaOpNerve.{u} ⟶ A) :
    SSet.{u} :=
  fiber ((moduleSections p).ι ≫ pullback.fst _ _ ≫ (pre deltaPlusIncl).app X)
    (yonedaEquiv (curry (fst deltaOpNerve.{u} Δ[0] ≫ s ≫ r)))

/-- `A-mod(M)`, the `A`-modules in the module `(p, r)`, for `A ∈ AssocAlg(A)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.4.
Catalogue: ht-def-module-over-an-algebra-object. -/
abbrev algebraModules (p : X ⟶ deltaPlusOpNerve.{u}) (r : A ⟶ X)
    (a : (assocAlg q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  sectionModules p r (relativeFunctorSpace.toHom a.1)

/-- `N(φᵒᵖ) : N(Δ+ᵒᵖ) ⟶ N(Δᵒᵖ)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.6.
Catalogue: ht-def-category-of-modules-over-an-algebra. -/
def deltaPlusToDeltaOp : deltaPlusOpNerve.{u} ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap DeltaPlus.toSimplex.op)

/-- `A` acting on itself: `A⊗ ∘ φᵒᵖ`, the pullback of `q` along `N(φᵒᵖ)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.6.
Catalogue: ht-def-category-of-modules-over-an-algebra. -/
def selfAction (q : A ⟶ deltaOpNerve.{u}) : pullback q deltaPlusToDeltaOp ⟶ deltaPlusOpNerve.{u} :=
  pullback.snd q deltaPlusToDeltaOp

/-- `A⊗` inside its self-action, over `N(Δᵒᵖ) ↪ N(Δ+ᵒᵖ)` (`φ ∘ incl = 𝟭`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.6.
Catalogue: ht-def-category-of-modules-over-an-algebra. -/
def selfActionRestrict (q : A ⟶ deltaOpNerve.{u}) : A ⟶ pullback q deltaPlusToDeltaOp :=
  pullback.lift (𝟙 A) (q ≫ deltaPlusIncl) (by
    rw [Category.id_comp, Category.assoc,
      show deltaPlusIncl.{u} ≫ deltaPlusToDeltaOp = 𝟙 _ from rfl, Category.comp_id])

/-- `A-mod := A-mod(A)`, for `A ∈ AssocAlg(A)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.6.
Catalogue: ht-def-category-of-modules-over-an-algebra. -/
abbrev algebraSelfModules (a : (assocAlg q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  algebraModules (selfAction q) (selfActionRestrict q) a

/-- `A-mod^r := A^rev-mult-mod(A^rev-mult)`: modules for `N(revᵒᵖ) ≫ A` in `A^rev-mult`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.5.8.
Catalogue: ht-con-a-mod-r-right-a-modules-in-a-and-their-module-category-struc. -/
abbrev rightAlgebraSelfModules (a : (assocAlg q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  sectionModules (selfAction (monoidalRev q)) (selfActionRestrict (monoidalRev q))
    (deltaOpRev ≫ relativeFunctorSpace.toHom a.1)

end SSet
