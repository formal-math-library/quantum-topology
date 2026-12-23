import Canon.AlgebraicTopology.Quasicategory.Cosmos.Representation.Comma
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

universe w v u

namespace RepresentationCommaSanity

open CategoryTheory Bicategory

section Plumbing

/-- The homotopy 2-category of discrete ∞-categories (sets). -/
abbrev Dis := LocallyDiscrete (Type)

/-- The 1-cell of `Dis` given by a function. -/
def fc {X Y : Type} (f : X → Y) : (⟨X⟩ : Dis) ⟶ ⟨Y⟩ := Discrete.mk (TypeCat.ofHom f)

theorem ext_as {a b : Dis} {u v : a ⟶ b} (h : ∀ x, u.as x = v.as x) : u = v :=
  Discrete.ext (TypeCat.Hom.ext (by ext x; exact h x))

/-- In `Dis` a square is a comma square as soon as its apex is the pullback of sets. -/
theorem isWeakCommaSquare_dis {d x y z : Dis} {p : d ⟶ x} {q : d ⟶ y} {f : x ⟶ z} {g : y ⟶ z}
    (φ : p ≫ f ⟶ q ≫ g)
    (hl : ∀ (e : Dis) (s : e ⟶ x) (s' : e ⟶ y), s ≫ f = s' ≫ g →
      ∃ w : e ⟶ d, w ≫ p = s ∧ w ≫ q = s')
    (hu : ∀ (e : Dis) (w w' : e ⟶ d), w ≫ p = w' ≫ p → w ≫ q = w' ≫ q → w = w') :
    IsWeakCommaSquare φ :=
  { lift := fun e s s' ψ => by
      obtain ⟨w, h₁, h₂⟩ := hl e s s' (LocallyDiscrete.eq_of_hom ψ)
      exact ⟨w, eqToIso h₁, eqToIso h₂, Subsingleton.elim _ _⟩
    lift₂ := fun e w w' τ τ' _ =>
      ⟨eqToHom (hu e w w' (LocallyDiscrete.eq_of_hom τ) (LocallyDiscrete.eq_of_hom τ')),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    conservative := fun _ _ _ θ _ _ =>
      ⟨⟨eqToHom (LocallyDiscrete.eq_of_hom θ).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩ }

/-- In `Dis` the identity square of `𝟙 X` and `𝟙 X` is a comma square. -/
theorem isWeakCommaSquare_dis_id {x : Dis}
    (φ : 𝟙 x ≫ 𝟙 x ⟶ 𝟙 x ≫ 𝟙 x) : IsWeakCommaSquare φ :=
  isWeakCommaSquare_dis φ
    (fun _ s _ h => ⟨s, Strict.comp_id s, h.trans (Strict.comp_id _)⟩)
    (fun _ w w' h _ => (Strict.comp_id w).symm.trans (h.trans (Strict.comp_id w')))

/-- In `Dis` every 1-cell is an isofibration (every invertible 2-cell is an identity). -/
theorem isIsofibration_dis {x y : Dis} (g : x ⟶ y) : IsIsofibration g := by
  intro z w s α
  exact ⟨w, Iso.refl w, LocallyDiscrete.eq_of_hom α.hom, Subsingleton.elim _ _⟩

/-- The one-point set is 2-terminal in `Dis`. -/
theorem isTwoTerminal_unit : IsTwoTerminal (⟨PUnit⟩ : Dis) := fun _ =>
  ⟨⟨fc fun _ => PUnit.unit⟩, fun _ _ =>
    ⟨{ default := eqToHom (ext_as fun _ => rfl), uniq := fun _ => Subsingleton.elim _ _ }⟩⟩

/-- In `Cat`, over `Fin 2` (one arrow `0 ⟶ 1` and none back), no square of `𝟙` and `𝟙` with an
invertible 2-cell is a comma square: it would make the arrow `0 ⟶ 1` invertible. -/
theorem not_isWeakCommaSquare_fin_two {d : Cat.{0, 0}} {p q : d ⟶ Cat.of (Fin 2)}
    (φ : p ≫ 𝟙 _ ⟶ q ≫ 𝟙 _) [IsIso φ] : ¬ IsWeakCommaSquare φ := by
  intro h
  let s : Cat.of (Fin 2) ⟶ Cat.of (Fin 2) := ((Functor.const (Fin 2)).obj 0).toCatHom
  let s' : Cat.of (Fin 2) ⟶ Cat.of (Fin 2) := ((Functor.const (Fin 2)).obj 1).toCatHom
  let ψ : s ≫ 𝟙 _ ⟶ s' ≫ 𝟙 _ := Cat.Hom₂.ofNatTrans
    { app := fun _ => (homOfLE (show (0 : Fin 2) ≤ 1 by decide) : (0 : Fin 2) ⟶ 1) }
  obtain ⟨w, i, i', hw⟩ := h.lift _ s s' ψ
  have : IsIso ψ := by rw [← hw]; infer_instance
  have k : (1 : Fin 2) ⟶ (0 : Fin 2) := (inv ψ).toNatTrans.app (0 : Fin 2)
  exact absurd (leOfHom k) (by decide)

end Plumbing

section Cat

/-- Probe: there is a category `A` (namely `Fin 2` in `Cat`) whose identity data carry no tied
triple: the triple `id ⊣ id ⊣ id` on `A^𝟚 = A` exists there, but `A` with the identity 2-cell
is not the arrow object of `A`.
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
theorem exists_isEmpty_compositionFiberedAdjointsOfArrow_id :
    ∃ a : Cat.{0, 0}, IsEmpty (CompositionFiberedAdjointsOfArrow (𝟙 a) (𝟙 a) (𝟙 (𝟙 a)) (𝟙 a)
      (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)) :=
  ⟨Cat.of (Fin 2), ⟨fun D => not_isWeakCommaSquare_fin_two _ D.isArrowObject⟩⟩

/-- Probe: there are an adjunction (`𝟙 ⊣ 𝟙` on `Fin 2` in `Cat`) and a cone `φ` over it for which
the identity is no transposing functor from the cone to its own transpose: the cone `(A, 𝟙, 𝟙, φ)`
is not the comma `Hom_A(A, 𝟙)`, although the identity commutes with the legs and represents the
transpose. Catalogue: ht-def-adjoint-transposition. -/
theorem exists_not_isCommaTransposingFunctor_id :
    ∃ (a : Cat.{0, 0}) (φ : 𝟙 a ⟶ 𝟙 a ≫ 𝟙 a),
      ¬ (Adjunction.id a).IsCommaTransposingFunctor φ ((Adjunction.id a).homEquiv₂.symm φ)
        (𝟙 a) :=
  ⟨Cat.of (Fin 2), (ρ_ _).inv, fun h => not_isWeakCommaSquare_fin_two _ h.1⟩

end Cat

section Dis

/-- The set `Bool`, a discrete ∞-category. -/
abbrev A : Dis := ⟨Bool⟩

/-- Example 3.6.13 at the discrete ∞-category `Bool`: `A^𝟚 = A^𝟚 ×_A A^𝟚 = A`, `κ` the identity,
`A × A = Bool × Bool` with its projections, endpoint evaluations the diagonal, and the triple
`id ⊣ id ⊣ id`; each object with the weak 2-universal property asked.
Degenerate: in `Dis` all 2-cells are identities, so `isArrowObject` and `isComposablePairs` hold
with `A^𝟚 = A` and the triple is `id ⊣ id ⊣ id`; no model in `Cat` is built.
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
def compositionFiberedAdjointsOfArrowBool :
    CompositionFiberedAdjointsOfArrow (𝟙 A) (𝟙 A) (𝟙 (𝟙 A)) (𝟙 A) (𝟙 A)
      (fc (Prod.fst : Bool × Bool → Bool)) (fc Prod.snd) (fc fun x => (x, x))
      (fc fun x => (x, x)) :=
  { composable := rfl
    e_fst := ext_as fun _ => rfl
    e_snd := ext_as fun _ => rfl
    e₂_fst := ext_as fun _ => rfl
    e₂_snd := ext_as fun _ => rfl
    ident := 𝟙 A
    ident_dom := Strict.id_comp _
    ident_cod := Strict.id_comp _
    ident_cell := Subsingleton.elim _ _
    left := ⟨𝟙 A, Strict.id_comp _⟩
    left_fst := Strict.id_comp _
    left_snd := rfl
    comp := ⟨𝟙 A, Strict.id_comp _⟩
    comp_dom := rfl
    comp_cod := rfl
    comp_cell := Subsingleton.elim _ _
    right := ⟨𝟙 A, Strict.id_comp _⟩
    right_fst := rfl
    right_snd := Strict.id_comp _
    adjLeft := ⟨Bicategory.Adjunction.id _, isIsofibration_dis _, isIsofibration_dis _⟩
    adjRight := ⟨Bicategory.Adjunction.id _, isIsofibration_dis _, isIsofibration_dis _⟩
    isArrowObject := isWeakCommaSquare_dis_id _
    isComposablePairs := isWeakCommaSquare_dis _
      (fun _ s _ h => ⟨s, Strict.comp_id s, ext_as fun x => congrArg (fun w => w.as x) h⟩)
      (fun _ w w' h _ => (Strict.comp_id w).symm.trans (h.trans (Strict.comp_id w')))
    isProduct := ⟨⟨PUnit⟩, fc fun _ => PUnit.unit, eqToHom (ext_as fun _ => rfl),
      isTwoTerminal_unit, isWeakCommaSquare_dis _
        (fun _ s s' _ => ⟨Discrete.mk (TypeCat.ofHom fun x => (s.as x, s'.as x)),
          ext_as fun _ => rfl, ext_as fun _ => rfl⟩)
        (fun _ _ _ h₁ h₂ => ext_as fun x => Prod.ext (congrArg (fun v => v.as x) h₁)
          (congrArg (fun v => v.as x) h₂))⟩ }

/-- The tied triple exists at the discrete ∞-category `Bool`.
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
theorem nonempty_compositionFiberedAdjointsOfArrow_bool :
    Nonempty (CompositionFiberedAdjointsOfArrow (𝟙 A) (𝟙 A) (𝟙 (𝟙 A)) (𝟙 A) (𝟙 A)
      (fc (Prod.fst : Bool × Bool → Bool)) (fc Prod.snd) (fc fun x => (x, x))
      (fc fun x => (x, x))) :=
  ⟨compositionFiberedAdjointsOfArrowBool⟩

/-- Over a discrete ∞-category `X`, for `𝟙 ⊣ 𝟙`, the comma cones `Hom_X(X, 𝟙)` and
`Hom_X(𝟙, X)` are `X` itself and the identity is the transposing functor.
Catalogue: ht-def-adjoint-transposition. -/
theorem isCommaTransposingFunctor_dis (X : Type) :
    (Adjunction.id (⟨X⟩ : Dis)).IsCommaTransposingFunctor (ρ_ (𝟙 (⟨X⟩ : Dis))).inv
      ((Adjunction.id _).homEquiv₂.symm (ρ_ (𝟙 (⟨X⟩ : Dis))).inv) (𝟙 _) :=
  ⟨isWeakCommaSquare_dis_id _, isWeakCommaSquare_dis_id _,
    ⟨Strict.id_comp _, Strict.id_comp _, Subsingleton.elim _ _⟩⟩

/-- Near miss (the product): over the discrete ∞-category `Bool`, with `c = Bool × Bool × Bool`
and the projections to its first two factors, all data but the product are as in
`compositionFiberedAdjointsOfArrowBool`, yet there is no tied triple: `c` is not `A × A`, the
points `(x, y, false)` and `(x, y, true)` lie over the same pair.
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
theorem isEmpty_compositionFiberedAdjointsOfArrow_triple :
    IsEmpty (CompositionFiberedAdjointsOfArrow (𝟙 (⟨Bool⟩ : LocallyDiscrete Type)) (𝟙 _) (𝟙 _)
      (𝟙 _) (𝟙 _)
      (Discrete.mk (TypeCat.ofHom fun p : Bool × Bool × Bool => p.1) :
        (⟨Bool × Bool × Bool⟩ : LocallyDiscrete Type) ⟶ ⟨Bool⟩)
      (Discrete.mk (TypeCat.ofHom fun p : Bool × Bool × Bool => p.2.1))
      (Discrete.mk (TypeCat.ofHom fun x : Bool => (x, x, false)))
      (Discrete.mk (TypeCat.ofHom fun x : Bool => (x, x, false)))) :=
  ⟨fun D => by
    obtain ⟨_, _, _, -, hW⟩ := D.isProduct
    obtain ⟨θ, -, -⟩ := hW.lift₂ ⟨PUnit⟩
      (Discrete.mk (TypeCat.ofHom fun _ => (true, true, false)))
      (Discrete.mk (TypeCat.ofHom fun _ => (true, true, true)))
      (eqToHom (ext_as fun _ => rfl)) (eqToHom (ext_as fun _ => rfl)) (Subsingleton.elim _ _)
    have h : ((true, true, false) : Bool × Bool × Bool) = (true, true, true) :=
      congrArg (fun w : (⟨PUnit⟩ : Dis) ⟶ ⟨Bool × Bool × Bool⟩ => w.as PUnit.unit)
        (LocallyDiscrete.eq_of_hom θ)
    exact absurd (congrArg (fun p => p.2.2) h) (by decide)⟩

/-- Near miss (the right comma cone): over the discrete ∞-category `Bool`, for `𝟙 ⊣ 𝟙`, the
first projection `Bool × Bool → Bool` commutes with the legs and represents the transpose from the
cone `(Bool × Bool, fst, fst)` to the comma `Hom(𝟙, Bool) = Bool`, yet it is no transposing
functor: that cone is not the comma `Hom(Bool, 𝟙)`, two points lie over each point.
Catalogue: ht-def-adjoint-transposition. -/
theorem not_isCommaTransposingFunctor_fst :
    ∀ q : (⟨Bool × Bool⟩ : LocallyDiscrete Type) ⟶ ⟨Bool⟩, q.as = TypeCat.ofHom Prod.fst →
      ¬ (Adjunction.id (⟨Bool⟩ : LocallyDiscrete Type)).IsCommaTransposingFunctor (ρ_ q).inv
        (ρ_ (𝟙 (⟨Bool⟩ : LocallyDiscrete Type))).hom q := fun q hq h => by
  rcases q with ⟨q⟩
  change q = _ at hq
  subst hq
  obtain ⟨θ, -, -⟩ := h.1.lift₂ ⟨PUnit⟩
    (Discrete.mk (TypeCat.ofHom fun _ => (true, false)))
    (Discrete.mk (TypeCat.ofHom fun _ => (true, true)))
    (eqToHom (ext_as fun _ => rfl)) (eqToHom (ext_as fun _ => rfl)) (Subsingleton.elim _ _)
  have h' : ((true, false) : Bool × Bool) = (true, true) :=
    congrArg (fun w : (⟨PUnit⟩ : Dis) ⟶ ⟨Bool × Bool⟩ => w.as PUnit.unit)
      (LocallyDiscrete.eq_of_hom θ)
  exact absurd (congrArg Prod.snd h') (by decide)

/-- Near miss (the left comma cone): over the discrete ∞-category `Bool`, for `𝟙 ⊣ 𝟙`, the
diagonal `Bool → Bool × Bool` commutes with the legs and represents the transpose from the comma
`Hom(Bool, 𝟙) = Bool` to the cone `(Bool × Bool, fst, fst)`, yet it is no transposing functor:
that cone is not the comma `Hom(𝟙, Bool)`.
Catalogue: ht-def-adjoint-transposition. -/
theorem not_isCommaTransposingFunctor_diag :
    ∀ (r : (⟨Bool × Bool⟩ : LocallyDiscrete Type) ⟶ ⟨Bool⟩)
      (t : (⟨Bool⟩ : LocallyDiscrete Type) ⟶ ⟨Bool × Bool⟩), r.as = TypeCat.ofHom Prod.fst →
      t.as = TypeCat.ofHom (fun x => (x, x)) →
      ¬ (Adjunction.id (⟨Bool⟩ : LocallyDiscrete Type)).IsCommaTransposingFunctor
        (ρ_ (𝟙 (⟨Bool⟩ : LocallyDiscrete Type))).inv (ρ_ r).hom t := fun r t hr ht h => by
  rcases r with ⟨r⟩
  rcases t with ⟨t⟩
  change r = _ at hr
  change t = _ at ht
  subst hr ht
  obtain ⟨θ, -, -⟩ := h.2.1.lift₂ ⟨PUnit⟩
    (Discrete.mk (TypeCat.ofHom fun _ => (true, false)))
    (Discrete.mk (TypeCat.ofHom fun _ => (true, true)))
    (eqToHom (ext_as fun _ => rfl)) (eqToHom (ext_as fun _ => rfl)) (Subsingleton.elim _ _)
  have h' : ((true, false) : Bool × Bool) = (true, true) :=
    congrArg (fun w : (⟨PUnit⟩ : Dis) ⟶ ⟨Bool × Bool⟩ => w.as PUnit.unit)
      (LocallyDiscrete.eq_of_hom θ)
  exact absurd (congrArg Prod.snd h') (by decide)

end Dis

end RepresentationCommaSanity

