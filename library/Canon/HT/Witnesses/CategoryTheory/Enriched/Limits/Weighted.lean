import Canon.CategoryTheory.Enriched.Limits.Weighted
import Canon.CategoryTheory.Enriched.Limits.Weighted.Sanity
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Module.NatInt
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Data.Nat.Cast.Basic

open CategoryTheory CategoryTheory.Enriched MonoidalCategory Opposite

namespace HT.Witnesses.CategoryTheory.Enriched.Limits.Weighted

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Evaluate an element of the internal hom of `Type`. -/
abbrev ev {X Y : Type} (f : (ihom X).obj Y) (x : X) : Y :=
  TypeCat.homEquiv (X := X) (Y := Y) f x

lemma ihom_ext {X Y : Type} {f g : (ihom X).obj Y} (h : ∀ x, ev f x = ev g x) : f = g :=
  TypeCat.homEquiv.injective (funext h)

/-- An element of the internal hom of `Type` from a function. -/
abbrev lam {X Y : Type} (f : X → Y) : (ihom X).obj Y := TypeCat.homEquiv.symm f

section Limit

variable {D : Type} [EnrichedCategory Type D] (W F : EnrichedFunctor Type D Type)

/-- The weighted limit in `Type`: families `xd : Wd → Fd`, `V`-natural in `d`. -/
def LimPt : Type :=
  { x : ∀ d, W.obj d → F.obj d // ∀ (d d' : D) (f : EnrichedCategory.Hom (V := Type) d d')
      (w : W.obj d), x d' (ev (W.map d d' f) w) = ev (F.map d d' f) (x d w) }

/-- The weighted limit cone in `Type`, with legs the evaluations. -/
def limCone : WeightedCone W F where
  pt := LimPt W F
  π d := ↾fun w ↦ lam fun x ↦ x.1 d w
  naturality d d' := by
    ext ⟨w, f⟩
    exact ihom_ext fun x ↦ x.2 d d' f w

theorem isLimit_limCone : (limCone W F).IsLimit := by
  intro A m μ hμ
  have hμ' : ∀ d d' f a w x, ev (μ d' (a, ev (W.map d d' f) w)) x =
      ev (F.map d d' f) (ev (μ d (a, w)) x) := fun d d' f a w x ↦
    congrArg (fun φ ↦ ev (φ ((a, w), f)) x) (hμ d d')
  refine ⟨↾fun a ↦ lam fun x ↦ (⟨fun d w ↦ ev (μ d (a, w)) x,
    fun d d' f w ↦ hμ' d d' f a w x⟩ : LimPt W F), fun d ↦ ?_, fun g hg ↦ ?_⟩
  · ext ⟨a, w⟩
    exact ihom_ext fun x ↦ rfl
  · ext a
    refine ihom_ext fun x ↦ Subtype.ext (funext fun d ↦ funext fun w ↦ ?_)
    exact congrArg (fun φ ↦ ev (φ (a, w)) x) (hg d)

end Limit

/-- `Type` is `Type`-complete: every weighted limit over a small `Type`-category exists. -/
instance hasWeightedLimits_type : HasWeightedLimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨limCone W F, isLimit_limCone W F⟩⟩⟩

section Colimit

variable {D : Type} [EnrichedCategory Type D] (W : EnrichedFunctor Type Dᵒᵖ Type)
  (F : EnrichedFunctor Type D Type)

/-- The relation `(f^* w', x) ~ (w', f_* x)` generating the weighted colimit in `Type`. -/
inductive ColimRel : (Σ d : D, W.obj (op d) × F.obj d) → (Σ d : D, W.obj (op d) × F.obj d) →
    Prop
  | mk (d d' : D) (f : EnrichedCategory.Hom (V := Type) d d') (w : W.obj (op d'))
      (x : F.obj d) :
      ColimRel ⟨d, ev (W.map (op d') (op d) f) w, x⟩ ⟨d', w, ev (F.map d d' f) x⟩

/-- The weighted colimit in `Type`: `Σ d, W d × F d` modulo the `D`-action. -/
def ColimPt : Type := Quot (ColimRel W F)

/-- The weighted colimit cocone in `Type`, with legs the quotient map. -/
def colimCocone : WeightedCocone W F where
  pt := ColimPt W F
  ι d := ↾fun w ↦ lam fun x ↦ Quot.mk _ ⟨d, w, x⟩
  naturality d d' := by
    ext ⟨f, w⟩
    exact ihom_ext fun x ↦ Quot.sound (ColimRel.mk d d' f w x)

theorem isColimit_colimCocone : (colimCocone W F).IsColimit := by
  intro A m ν hν
  have hν' : ∀ d d' f w a x, ev (ν d (ev (W.map (op d') (op d) f) w, a)) x =
      ev (ν d' (w, a)) (ev (F.map d d' f) x) := fun d d' f w a x ↦
    congrArg (fun φ ↦ ev (φ (f, (w, a))) x) (hν d d')
  refine ⟨↾fun a ↦ lam (Quot.lift (fun p ↦ ev (ν p.1 (p.2.1, a)) p.2.2) ?_),
    fun d ↦ ?_, fun g hg ↦ ?_⟩
  · rintro _ _ ⟨d, d', f, w, x⟩
    exact hν' d d' f w a x
  · ext ⟨w, a⟩
    exact ihom_ext fun x ↦ rfl
  · ext a
    refine ihom_ext (Quot.ind fun ⟨d, w, x⟩ ↦ ?_)
    exact congrArg (fun φ ↦ ev (φ (w, a)) x) (hg d)

end Colimit

/-- `Type` is `Type`-cocomplete: every weighted colimit over a small `Type`-category exists. -/
instance hasWeightedColimits_type : HasWeightedColimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨colimCocone W F, isColimit_colimCocone W F⟩⟩⟩

section Kan

variable {C E : Type} [EnrichedCategory Type C] [EnrichedCategory Type E]
  (K : EnrichedFunctor Type C E) (F : EnrichedFunctor Type C Type) (e : E)

/-- The relation `(φ ∘ Kf, x) ~ (φ, Ff x)` generating `E(K-, e) ⊗_C F` in `Type`. -/
inductive LanRel : (Σ c : C, EnrichedCategory.Hom (V := Type) (K.obj c) e × F.obj c) →
    (Σ c : C, EnrichedCategory.Hom (V := Type) (K.obj c) e × F.obj c) → Prop
  | mk (c c' : C) (f : EnrichedCategory.Hom (V := Type) c c')
      (φ : EnrichedCategory.Hom (V := Type) (K.obj c') e) (x : F.obj c) :
      LanRel ⟨c, eComp Type (K.obj c) (K.obj c') e (K.map c c' f, φ), x⟩
        ⟨c', φ, ev (F.map c c' f) x⟩

/-- The value `Lan_K F (e) = E(K-, e) ⊗_C F` in `Type`, as a cocone. -/
def lanCoconeType : LanCocone K F e where
  pt := Quot (LanRel K F e)
  ι c := ↾fun φ ↦ lam fun x ↦ Quot.mk _ ⟨c, φ, x⟩
  naturality c c' := by
    ext ⟨f, φ⟩
    exact ihom_ext fun x ↦ Quot.sound (LanRel.mk c c' f φ x)

theorem isColimit_lanCoconeType : (lanCoconeType K F e).IsColimit := by
  intro A m ν hν
  have hν' : ∀ c c' f φ a x,
      ev (ν c (eComp Type (K.obj c) (K.obj c') e (K.map c c' f, φ), a)) x =
        ev (ν c' (φ, a)) (ev (F.map c c' f) x) := fun c c' f φ a x ↦
    congrArg (fun ψ ↦ ev (ψ (f, (φ, a))) x) (hν c c')
  refine ⟨↾fun a ↦ lam (Quot.lift (fun p ↦ ev (ν p.1 (p.2.1, a)) p.2.2) ?_),
    fun c ↦ ?_, fun g hg ↦ ?_⟩
  · rintro _ _ ⟨c, c', f, φ, x⟩
    exact hν' c c' f φ a x
  · ext ⟨φ, a⟩
    exact ihom_ext fun x ↦ rfl
  · ext a
    refine ihom_ext (Quot.ind fun ⟨c, φ, x⟩ ↦ ?_)
    exact congrArg (fun ψ ↦ ev (ψ (φ, a)) x) (hg c)

/-- Every enriched left Kan extension into `Type` along a `Type`-functor exists. -/
theorem hasEnrichedLeftKanExtension_type : HasEnrichedLeftKanExtension K F :=
  ⟨fun e ↦ ⟨lanCoconeType K F e, isColimit_lanCoconeType K F e⟩⟩

end Kan

section Deloop

/-- The delooping `BG` of a monoid `G`: the one-object `Type`-category with hom-set `G`. -/
def Deloop (G : Type) [Monoid G] : Type := Unit

/-- The object of `BG`. -/
def Deloop.star (G : Type) [Monoid G] : Deloop G := ()

/-- `BG` as a `Type`-category: composite of `g` then `h` is `h * g`. -/
instance (G : Type) [Monoid G] : EnrichedCategory Type (Deloop G) where
  Hom _ _ := G
  id _ := ↾fun _ ↦ (1 : G)
  comp _ _ _ := ↾fun p ↦ p.2 * p.1
  id_comp _ _ := by ext g; exact mul_one g
  comp_id _ _ := by ext g; exact one_mul g
  assoc _ _ _ _ := by ext ⟨f, g, h⟩; exact (mul_assoc h g f).symm

/-- A `G`-set `X` as a `Type`-functor `BG ⇒ Type`. -/
def actionFunctor (G X : Type) [Monoid G] [MulAction G X] :
    EnrichedFunctor Type (Deloop G) Type where
  obj _ := X
  map _ _ := ↾fun g ↦ lam fun x ↦ (g : G) • x
  map_id _ := by ext u; exact ihom_ext fun x ↦ one_smul G x
  map_comp _ _ _ := by ext ⟨f, g⟩; exact ihom_ext fun x ↦ mul_smul (g : G) (f : G) x

/-- A monoid map `φ : H →* G` as a `Type`-functor `BH ⇒ BG`. -/
def deloopMap {H G : Type} [Monoid H] [Monoid G] (φ : H →* G) :
    EnrichedFunctor Type (Deloop H) (Deloop G) where
  obj _ := ()
  map _ _ := ↾fun h ↦ (φ (h : H) : G)
  map_id _ := by ext u; exact φ.map_one
  map_comp _ _ _ := by ext ⟨f, g⟩; exact φ.map_mul (g : H) (f : H)

/-- The weight constant at the point, on any `Type`-category (the conical weight). -/
def pointWeight (E : Type) [EnrichedCategory Type E] : EnrichedFunctor Type E Type where
  obj _ := PUnit
  map _ _ := ↾fun _ ↦ lam id
  map_id _ := by ext u; exact ihom_ext fun x ↦ rfl
  map_comp _ _ _ := by ext ⟨f, g⟩; exact ihom_ext fun x ↦ rfl

end Deloop

/-- The swap group `S₂ = Perm Bool` acting diagonally on `Bool × Bool`, as `BS₂ ⇒ Type`. -/
abbrev swapSquare : EnrichedFunctor Type (Deloop (Equiv.Perm Bool)) Type :=
  actionFunctor (Equiv.Perm Bool) (Bool × Bool)

/-- Fixed points as a weighted limit (Riehl, §7.1): the cone over the `S₂`-set `Bool × Bool`
weighted by the point, with vertex the families fixed by the action (the diagonal). -/
def fixedPointsCone : WeightedCone (pointWeight (Deloop (Equiv.Perm Bool))) swapSquare :=
  limCone _ _

/-- The fixed points of `S₂` on `Bool × Bool` form the point-weighted limit. -/
theorem isLimit_fixedPointsCone : fixedPointsCone.IsLimit := isLimit_limCone _ _

/-- The point-weighted limit (fixed points) of the `S₂`-set `Bool × Bool` exists. -/
theorem hasWeightedLimit_fixedPoints :
    HasWeightedLimit (pointWeight (Deloop (Equiv.Perm Bool))) swapSquare :=
  ⟨⟨fixedPointsCone, isLimit_fixedPointsCone⟩⟩

/-- Orbits as a weighted colimit (Riehl, §7.1): the cocone under the `S₂`-set `Bool × Bool`
weighted by the point, with vertex the orbit set (diagonal and off-diagonal). -/
def orbitsCocone :
    WeightedCocone (pointWeight (Deloop (Equiv.Perm Bool))ᵒᵖ) swapSquare :=
  colimCocone _ _

/-- The orbits of `S₂` on `Bool × Bool` form the point-weighted colimit. -/
theorem isColimit_orbitsCocone : orbitsCocone.IsColimit := isColimit_colimCocone _ _

/-- The point-weighted colimit (orbits) of the `S₂`-set `Bool × Bool` exists. -/
theorem hasWeightedColimit_orbits :
    HasWeightedColimit (pointWeight (Deloop (Equiv.Perm Bool))ᵒᵖ) swapSquare :=
  ⟨⟨orbitsCocone, isColimit_orbitsCocone⟩⟩

/-- `Type` (sets) is `Type`-bicomplete: cotensor `X^V`, tensor `X × V`, complete, cocomplete. -/
theorem bicomplete_type : Bicomplete Type Type := Sanity.bicomplete_self Type

/-- The inclusion `(ℕ, ·) → (ℤ, ·)` of multiplicative monoids, as `Bℕ ⇒ Bℤ`. -/
abbrev natToInt : EnrichedFunctor Type (Deloop ℕ) (Deloop ℤ) :=
  deloopMap (Nat.castRingHom ℤ : ℕ →* ℤ)

/-- `ℤ` with `(ℕ, ·)` acting by scaling, as `Bℕ ⇒ Type`. -/
abbrev intScaling : EnrichedFunctor Type (Deloop ℕ) Type := actionFunctor ℕ ℤ

/-- The enriched left Kan extension (induction) of the `(ℕ, ·)`-set `ℤ` along `Bℕ → Bℤ` at the
object of `Bℤ`: the cocone with vertex `Bℤ(K-, ⋆) ⊗_{Bℕ} ℤ = ℤ ×_ℕ ℤ`. -/
def inductionCocone : LanCocone natToInt intScaling (Deloop.star ℤ) :=
  lanCoconeType _ _ _

/-- `ℤ ×_ℕ ℤ` is the weighted colimit `Bℤ(K-, ⋆) ⊗_{Bℕ} ℤ`. -/
theorem isColimit_inductionCocone : inductionCocone.IsColimit := isColimit_lanCoconeType _ _ _

/-- The enriched left Kan extension of the `(ℕ, ·)`-set `ℤ` along `Bℕ → Bℤ` exists. -/
theorem hasEnrichedLeftKanExtension_induction : HasEnrichedLeftKanExtension natToInt intScaling :=
  hasEnrichedLeftKanExtension_type _ _

end HT.Witnesses.CategoryTheory.Enriched.Limits.Weighted

