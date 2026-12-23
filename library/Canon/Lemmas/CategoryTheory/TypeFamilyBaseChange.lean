import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Sums of families of types along the fibres of a map

For a map `f` of types the sums over its fibres are left adjoint to pullback of families of types
along `f`.  For a commutative square the mate of the identification of the pullbacks is an
isomorphism exactly when the square is cartesian.

## Main definitions and results

* `CategoryTheory.TypeFamily.sum`, `CategoryTheory.TypeFamily.sumAdjunction`: the left adjoint.
* `CategoryTheory.TypeFamily.isIso_mate_iff`: base change.
-/

universe u

namespace CategoryTheory.TypeFamily

variable {X Y X' Y' : Type u}

/-- Pullback of families of types along a map. -/
abbrev pullback (f : X → Y) : (Y → Type u) ⥤ (X → Type u) :=
  Pi.comap (fun _ => Type u) f

/-- The sums of a family of types over the fibres of a map. -/
def sum (f : X → Y) : (X → Type u) ⥤ (Y → Type u) where
  obj M y := Σ x : {x // f x = y}, M x
  map φ _ := ↾fun p => ⟨p.1, φ p.1 p.2⟩

/-- The sums over the fibres of a map are left adjoint to pullback along it. -/
def sumAdjunction (f : X → Y) : sum f ⊣ pullback f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ N =>
        { toFun := fun φ x => ↾fun m => φ (f x) ⟨⟨x, rfl⟩, m⟩
          invFun := fun ψ _ => ↾fun p => cast (congrArg N p.1.2) (ψ p.1 p.2)
          left_inv := fun φ => by
            ext y ⟨⟨x, rfl⟩, m⟩
            rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := by
        intro M M' N φ ψ
        ext y ⟨⟨x, rfl⟩, m⟩
        rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- Morphisms of families commute with the identifications of members of equal index. -/
theorem apply_cast {N N' : Y → Type u} (φ : N ⟶ N') {y y' : Y} (e : y = y') (n : N y) :
    φ y' (cast (congrArg N e) n) = cast (congrArg N' e) (φ y n) := by
  subst e
  rfl

variable {f : X → Y} {g : Y' → Y} {f' : X' → Y'} {g' : X' → X}

/-- The two pullbacks of a family around a commutative square agree. -/
def squareHom (h : ∀ x, f (g' x) = g (f' x)) :
    pullback f ⋙ pullback g' ⟶ pullback g ⋙ pullback f' where
  app N x := ↾cast (congrArg N (h x))
  naturality _ _ φ := by
    ext x n
    exact (apply_cast φ (h x) n).symm

/-- The mate of a commutative square moves the points of a fibre along the square. -/
theorem mate_apply (h : ∀ x, f (g' x) = g (f' x)) (M : X → Type u) (y : Y')
    (p : Σ x : {x // f' x = y}, M (g' x)) :
    (((mateEquiv (sumAdjunction f) (sumAdjunction f')).symm
      (TwoSquare.mk _ _ _ _ (squareHom h))).natTrans.app M) y p =
        (⟨⟨g' p.1, (h p.1).trans (congrArg g p.1.2)⟩, p.2⟩ : Σ x : {x // f x = g y}, M x) := by
  obtain ⟨⟨x, rfl⟩, m⟩ := p
  have key : ∀ {y : Y} (e : f (g' x) = y),
      cast (congrArg (fun y => Σ x' : {x' // f x' = y}, M x') e) ⟨⟨g' x, rfl⟩, m⟩ =
        (⟨⟨g' x, e⟩, m⟩ : Σ x' : {x' // f x' = y}, M x') := by
    rintro _ rfl
    rfl
  have mate : (pullback g').map ((sumAdjunction f).unit.app M) ≫ (squareHom h).app _ =
      (sumAdjunction f').unit.app _ ≫ (pullback f').map
        (((mateEquiv (sumAdjunction f) (sumAdjunction f')).symm
          (TwoSquare.mk _ _ _ _ (squareHom h))).natTrans.app M) :=
    unit_mateEquiv_symm (sumAdjunction f) (sumAdjunction f')
      (TwoSquare.mk _ _ _ _ (squareHom h)) M
  generalize ((mateEquiv (sumAdjunction f) (sumAdjunction f')).symm
    (TwoSquare.mk _ _ _ _ (squareHom h))).natTrans.app M = δ at mate ⊢
  exact (ConcreteCategory.congr_hom (congrFun mate x) m).symm.trans (key (h x))

/-- The mate of a commutative square is an isomorphism at a family exactly when it gives bijections
of the fibres. -/
theorem isIso_mate_app_iff (h : ∀ x, f (g' x) = g (f' x)) (M : X → Type u) :
    IsIso (((mateEquiv (sumAdjunction f) (sumAdjunction f')).symm
      (TwoSquare.mk _ _ _ _ (squareHom h))).natTrans.app M) ↔
        ∀ y, Function.Bijective fun p : Σ x : {x // f' x = y}, M (g' x) =>
          (⟨⟨g' p.1, (h p.1).trans (congrArg g p.1.2)⟩, p.2⟩ : Σ x : {x // f x = g y}, M x) := by
  refine (isIso_pi_iff _).trans (forall_congr' fun y => (isIso_iff_bijective _).trans ?_)
  exact iff_of_eq (congrArg Function.Bijective (funext (mate_apply h M y)))

/-- **Base change for families of types**: the mate of a commutative square is an isomorphism at
all families exactly when the square is cartesian. -/
theorem isIso_mate_iff (h : ∀ x, f (g' x) = g (f' x)) :
    (∀ M, IsIso (((mateEquiv (sumAdjunction f) (sumAdjunction f')).symm
      (TwoSquare.mk _ _ _ _ (squareHom h))).natTrans.app M)) ↔
        IsPullback (↾g') (↾f') (↾f) (↾g) := by
  rw [Limits.Types.isPullback_iff]
  simp only [isIso_mate_app_iff]
  constructor
  · intro H
    refine ⟨by ext x; exact h x, fun x₁ x₂ hx => ?_, fun x y hx => ?_⟩
    · have := (H (fun _ => PUnit) (f' x₂)).1 (a₁ := ⟨⟨x₁, hx.2⟩, ⟨⟩⟩) (a₂ := ⟨⟨x₂, rfl⟩, ⟨⟩⟩)
        (Sigma.ext (Subtype.ext hx.1) HEq.rfl)
      exact congrArg (fun p => p.1.1) this
    · obtain ⟨p, hp⟩ := (H (fun _ => PUnit) y).2 ⟨⟨x, hx⟩, ⟨⟩⟩
      exact ⟨p.1, congrArg (fun p => p.1.1) hp, p.1.2⟩
  · rintro ⟨-, inj, surj⟩ M y
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hx⟩, m⟩ ⟨⟨x', hx'⟩, m'⟩ hpq
      obtain rfl := inj x x' ⟨congrArg (fun p => p.1.1) hpq, hx.trans hx'.symm⟩
      obtain rfl := eq_of_heq (Sigma.mk.inj hpq).2
      rfl
    · rintro ⟨⟨x, hx⟩, m⟩
      obtain ⟨x', rfl, hy⟩ := surj x y hx
      exact ⟨⟨⟨x', hy⟩, m⟩, rfl⟩

end CategoryTheory.TypeFamily
