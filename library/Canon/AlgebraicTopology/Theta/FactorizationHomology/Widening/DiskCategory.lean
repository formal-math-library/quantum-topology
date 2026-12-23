import Canon.AlgebraicTopology.Theta.FactorizationHomology
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

namespace DiskCategoryWidening

open CategoryTheory Limits Opposite

/-- The square `Bool × Bool ⇉ Bool → Bool` exhibiting `Bool × Bool` as the pullback of
`const true` along itself.

Catalogue: qt-def-disk-category. -/
def prodSquare : Square (Type) where
  f₁₂ := TypeCat.ofHom (Prod.fst : Bool × Bool → Bool)
  f₁₃ := TypeCat.ofHom (Prod.snd : Bool × Bool → Bool)
  f₂₄ := TypeCat.ofHom fun _ : Bool => true
  f₃₄ := TypeCat.ofHom fun _ : Bool => true
  fac := rfl

/-- `prodSquare` is a pullback square in `Type`.

Catalogue: qt-def-disk-category. -/
theorem prodSquare_isPullback : prodSquare.IsPullback :=
  (Types.isPullback_iff _ _ _ _).2 ⟨prodSquare.fac, fun _ _ h => Prod.ext h.1 h.2,
    fun x₂ x₃ _ => ⟨(x₂, x₃), rfl, rfl⟩⟩

/-- The square `Empty ⇉ Unit → Unit`, which commutes and is no pullback.

Catalogue: qt-def-disk-category. -/
def emptySquare : Square (Type) where
  f₁₂ := TypeCat.ofHom (Empty.elim : Empty → Unit)
  f₁₃ := TypeCat.ofHom (Empty.elim : Empty → Unit)
  f₂₄ := TypeCat.ofHom fun _ : Unit => ()
  f₃₄ := TypeCat.ofHom fun _ : Unit => ()
  fac := rfl

/-- The compact disk category at `M = Type`, `J` all squares and `j = const Bool : Θ_nᵒᵖ → Type`
holds the fibre product `Bool × Bool`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.29, p. 15.
Catalogue: qt-def-disk-category. -/
theorem prod_mem_compactDiskCategory (n : ℕ) :
    ∃ D : Theta.CompactDiskCategory n (fun _ => True) ((Functor.const (Theta n)ᵒᵖ).obj Bool),
      D.obj = (Bool × Bool) := by
  have hB : ((Functor.const (Theta n)ᵒᵖ).obj Bool).essImage Bool :=
    ⟨op (Theta.cell n 0 n.zero_le), ⟨Iso.refl _⟩⟩
  exact ⟨⟨_, .cover prodSquare trivial prodSquare_isPullback (.of hB) (.of hB) (.of hB)⟩, rfl⟩

/-- The disk category at `M = Type`, `J` all squares and `j = const Bool : Θ_{n,∅}ᵒᵖ → Type`
holds the fibre product `Bool × Bool`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.29, p. 15.
Catalogue: qt-def-disk-category. -/
theorem prod_mem_diskCategory (n : ℕ) :
    ∃ D : Theta.DiskCategory n (fun _ => True) ((Functor.const (Theta.ZeroPointed n)ᵒᵖ).obj Bool),
      D.obj = (Bool × Bool) := by
  have hB : ((Functor.const (Theta.ZeroPointed n)ᵒᵖ).obj Bool).essImage Bool :=
    ⟨op .zero, ⟨Iso.refl _⟩⟩
  exact ⟨⟨_, .cover prodSquare trivial prodSquare_isPullback (.of hB) (.of hB) (.of hB)⟩, rfl⟩

/-- The source's assumption that `j` is fully faithful fails at the same instance:
`j = const Bool` on
`Θ_nᵒᵖ` is not full (the negation `not : Bool → Bool` is no `j.map`), so not fully faithful,
while the functor of Theorem 2.27 is.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.27, p. 14.
Catalogue: qt-def-disk-category. -/
theorem const_not_full_compact (n : ℕ) :
    ¬ ((Functor.const (Theta n)ᵒᵖ).obj Bool).Full ∧
      IsEmpty ((Functor.const (Theta n)ᵒᵖ).obj Bool).FullyFaithful := by
  have h : ¬ ((Functor.const (Theta n)ᵒᵖ).obj Bool).Full := fun hF => by
    obtain ⟨f, hf⟩ := ((Functor.const (Theta n)ᵒᵖ).obj Bool).map_surjective
      (X := op (Theta.cell n 0 n.zero_le)) (Y := op (Theta.cell n 0 n.zero_le))
      (TypeCat.ofHom not)
    have h1 := congrArg (fun g : Bool ⟶ Bool => ConcreteCategory.hom g true) hf
    exact Bool.noConfusion h1
  exact ⟨h, ⟨fun e => h e.full⟩⟩

/-- The same for `j = const Bool` on `Θ_{n,∅}ᵒᵖ`: not full, so not fully faithful.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.27, p. 14.
Catalogue: qt-def-disk-category. -/
theorem const_not_full (n : ℕ) :
    ¬ ((Functor.const (Theta.ZeroPointed n)ᵒᵖ).obj Bool).Full ∧
      IsEmpty ((Functor.const (Theta.ZeroPointed n)ᵒᵖ).obj Bool).FullyFaithful := by
  have h : ¬ ((Functor.const (Theta.ZeroPointed n)ᵒᵖ).obj Bool).Full := fun hF => by
    obtain ⟨f, hf⟩ := ((Functor.const (Theta.ZeroPointed n)ᵒᵖ).obj Bool).map_surjective
      (X := op .zero) (Y := op .zero) (TypeCat.ofHom not)
    have h1 := congrArg (fun g : Bool ⟶ Bool => ConcreteCategory.hom g true) hf
    exact Bool.noConfusion h1
  exact ⟨h, ⟨fun e => h e.full⟩⟩

/-- The class `J` of all squares of `Type` holds `emptySquare`, which is no pullback, while the
closed covers of Definition 2.28 are limit diagrams.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.28, p. 14.
Catalogue: qt-def-disk-category. -/
theorem emptySquare_not_isPullback :
    (fun _ : Square (Type) => True) emptySquare ∧ ¬ emptySquare.IsPullback := by
  refine ⟨trivial, fun h => ?_⟩
  obtain ⟨x, _⟩ := ((Types.isPullback_iff _ _ _ _).1 h).2.2 () () rfl
  exact x.elim

end DiskCategoryWidening
