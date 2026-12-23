import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareTools

/-!
# The algebra of snakes

In the vertical category of one length of a calculus of squares, with its strict tensor product,
let `S : X ⊗ Y → 1` and `T : 1 → Y ⊗ X`. If both snakes are invertible then `T` followed by the
inverse of the first snake beside `Y` has both snakes equal to identities. An arrow with the
ends of `T` is then determined by its first snake, and the transpose of an invertible arrow is
invertible.

## Main definitions and results

* `HigherCat.PointedMorita.SquareData.Pairing`, with `snake` and `snake'`
* `HigherCat.PointedMorita.SquareData.Pairing.snake'_comp_snake'`
* `HigherCat.PointedMorita.SquareData.Pairing.exists_isDual`
* `HigherCat.PointedMorita.SquareData.Pairing.IsDual.eq_comp_snake`
* `HigherCat.PointedMorita.SquareData.Pairing.IsDual.isIso_snake_comp`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.SquareData

variable {C : SquareData.{u}} {m n : ℕ}

/-- An identity beside a composite. -/
theorem tenM_one_comp (x : C.Ob n) (f g : C.Mor n) (h : C.tgt f = C.src g) :
    C.tenM (C.one x) (C.comp f g h) = C.comp (C.tenM (C.one x) f) (C.tenM (C.one x) g)
      (by rw [C.tgt_tenM, C.src_tenM, h, C.tgt_one, C.src_one]) := by
  have hx : C.tgt (C.one x) = C.src (C.one x) := by rw [C.tgt_one, C.src_one]
  rw [← C.tenM_comp _ _ _ _ hx h, C.one_comp']

/-- A composite beside an identity. -/
theorem comp_tenM_one (x : C.Ob n) (f g : C.Mor n) (h : C.tgt f = C.src g) :
    C.tenM (C.comp f g h) (C.one x) = C.comp (C.tenM f (C.one x)) (C.tenM g (C.one x))
      (by rw [C.tgt_tenM, C.src_tenM, h, C.tgt_one, C.src_one]) := by
  have hx : C.tgt (C.one x) = C.src (C.one x) := by rw [C.tgt_one, C.src_one]
  rw [← C.tenM_comp _ _ _ _ h hx, C.one_comp']

/-- A tensor product as a composite, the first factor first. -/
theorem tenM_eq_first (f g : C.Mor n) :
    C.tenM f g = C.comp (C.tenM f (C.one (C.src g))) (C.tenM (C.one (C.tgt f)) g)
      (by rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one]) := by
  rw [← C.tenM_comp _ _ _ _ (C.src_one _).symm (C.tgt_one _), C.comp_one', C.one_comp']

/-- A tensor product as a composite, the second factor first. -/
theorem tenM_eq_second (f g : C.Mor n) :
    C.tenM f g = C.comp (C.tenM (C.one (C.src f)) g) (C.tenM f (C.one (C.tgt g)))
      (by rw [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one]) := by
  rw [← C.tenM_comp _ _ _ _ (C.tgt_one _) (C.src_one _).symm, C.one_comp', C.comp_one']

/-- Arrows `X ⊗ Y → 1` and `1 → Y ⊗ X`. -/
structure Pairing (C : SquareData.{u}) (n : ℕ) : Type u where
  /-- The first chain. -/
  X : C.Ob n
  /-- The second chain. -/
  Y : C.Ob n
  /-- The arrow to the unit. -/
  S : C.Mor n
  /-- The arrow from the unit. -/
  T : C.Mor n
  src_S : C.src S = C.ten X Y
  tgt_S : C.tgt S = C.unit n
  src_T : C.src T = C.unit n
  tgt_T : C.tgt T = C.ten Y X

namespace Pairing

variable (D : Pairing C n)

/-- The snake on the first chain. -/
def snake : C.Mor n :=
  C.comp (C.tenM (C.one D.X) D.T) (C.tenM D.S (C.one D.X))
    (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, D.src_S, C.ten_assoc])

/-- The snake on the second chain. -/
def snake' : C.Mor n :=
  C.comp (C.tenM D.T (C.one D.Y)) (C.tenM (C.one D.Y) D.S)
    (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, D.src_S, C.ten_assoc])

theorem src_snake : C.src D.snake = D.X := by
  rw [snake, C.src_comp, C.src_tenM, C.src_one, D.src_T, C.ten_unit]

theorem tgt_snake : C.tgt D.snake = D.X := by
  rw [snake, C.tgt_comp, C.tgt_tenM, C.tgt_one, D.tgt_S, C.unit_ten]

theorem src_snake' : C.src D.snake' = D.Y := by
  rw [snake', C.src_comp, C.src_tenM, C.src_one, D.src_T, C.unit_ten]

theorem tgt_snake' : C.tgt D.snake' = D.Y := by
  rw [snake', C.tgt_comp, C.tgt_tenM, C.tgt_one, D.tgt_S, C.ten_unit]

/-- The pairing with another arrow out of the unit. -/
def withT (T : C.Mor n) (hs : C.src T = C.unit n) (ht : C.tgt T = C.ten D.Y D.X) :
    Pairing C n :=
  { D with T := T, src_T := hs, tgt_T := ht }

/-- The arrow out of the unit, followed by an endomorphism beside the second chain. -/
def slideT (U : C.Mor n) (hs : C.src U = D.X) (ht : C.tgt U = D.X) : Pairing C n :=
  D.withT (C.comp D.T (C.tenM (C.one D.Y) U)
      (by rw [D.tgt_T, C.src_tenM, C.src_one, hs]))
    (by rw [C.src_comp, D.src_T]) (by rw [C.tgt_comp, C.tgt_tenM, C.tgt_one, ht])

/-- Sliding an endomorphism puts it after the first snake. -/
theorem snake_slideT (U : C.Mor n) (hs : C.src U = D.X) (ht : C.tgt U = D.X) :
    (D.slideT U hs ht).snake = C.comp D.snake U (by rw [D.tgt_snake, hs]) := by
  unfold snake slideT withT
  simp only
  rw [C.comp_congr (C.tenM_one_comp _ _ _ _) rfl, C.assoc _ _ _ _
      (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ht, D.src_S, C.ten_assoc]),
    C.assoc _ _ _ _ (by simp only [C.tgt_tenM, C.tgt_one, D.tgt_S, C.unit_ten, hs])]
  refine C.comp_congr rfl ?_ _
  have key : C.comp (C.tenM (C.one (C.ten D.X D.Y)) U) (C.tenM D.S (C.one D.X))
      (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ht, D.src_S]) =
      C.comp (C.tenM D.S (C.one D.X)) U
        (by simp only [C.tgt_tenM, C.tgt_one, D.tgt_S, C.unit_ten, hs]) := by
    refine ((C.comp_congr (by rw [D.src_S]) (by rw [ht]) _).trans
      (C.tenM_eq_second D.S U).symm).trans ((C.tenM_eq_first D.S U).trans ?_)
    exact C.comp_congr (by rw [hs]) (by rw [D.tgt_S, C.unit_tenM]) _
  refine Eq.trans ?_ key
  exact C.comp_congr (by rw [← C.tenM_assoc, C.tenM_one]) rfl _

/-- The second snake of one arrow out of the unit followed by that of another is the second
snake of the other with the first snake of the one slid along. -/
theorem snake'_comp_snake' (T' : C.Mor n) (hs : C.src T' = C.unit n)
    (ht : C.tgt T' = C.ten D.Y D.X) :
    C.comp (D.withT T' hs ht).snake' D.snake'
        ((D.withT T' hs ht).tgt_snake'.trans D.src_snake'.symm) =
      (D.slideT (D.withT T' hs ht).snake (D.withT T' hs ht).src_snake
        (D.withT T' hs ht).tgt_snake).snake' := by
  unfold snake' slideT snake withT
  simp only
  have hS : ∀ h, C.comp (C.tenM (C.one (C.ten D.X D.Y)) D.S) D.S h =
      C.comp (C.tenM D.S (C.one (C.ten D.X D.Y))) D.S
        (by simp only [C.tgt_tenM, C.tgt_one, D.tgt_S, C.unit_ten, D.src_S]) := fun h => by
    refine ((C.comp_congr (by rw [D.src_S]) (by rw [D.tgt_S, C.tenM_unit]) _).trans
      (C.tenM_eq_second D.S D.S).symm).trans ((C.tenM_eq_first D.S D.S).trans ?_)
    exact C.comp_congr (by rw [D.src_S]) (by rw [D.tgt_S, C.unit_tenM]) _
  -- both sides are `(T ⊗ T' ⊗ Y) ; (Y ⊗ (S ⊗ S))`
  rw [C.assoc _ _ _ _ (by
    simp only [C.src_comp, C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, D.tgt_S, D.src_T,
      C.ten_unit, C.unit_ten])]
  have e₁ : ∀ h, C.comp (C.tenM (C.one D.Y) D.S) (C.tenM D.T (C.one D.Y)) h =
      C.comp (C.tenM D.T (C.one (C.ten D.Y (C.ten D.X D.Y))))
        (C.tenM (C.one (C.ten D.Y D.X)) (C.tenM (C.one D.Y) D.S))
        (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, D.src_S]) :=
    fun h => by
    refine ((C.comp_congr (by rw [D.src_T, C.unit_tenM])
      (by rw [C.tgt_tenM, C.tgt_one, D.tgt_S, C.ten_unit]) _).trans
        (C.tenM_eq_second D.T (C.tenM (C.one D.Y) D.S)).symm).trans
      ((C.tenM_eq_first D.T _).trans ?_)
    exact C.comp_congr (by rw [C.src_tenM, C.src_one, D.src_S]) (by rw [D.tgt_T]) _
  rw [C.comp_congr rfl ((C.assoc (C.tenM (C.one D.Y) D.S) (C.tenM D.T (C.one D.Y)) _ (by
      simp only [C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, D.tgt_S, D.src_T, C.ten_unit,
        C.unit_ten]) (by
      simp only [C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, D.tgt_T, D.src_S,
        C.ten_assoc])).symm.trans (C.comp_congr (e₁ _) rfl _))]
  have k₀ : C.tgt (C.tenM T' (C.one D.Y)) =
      C.src (C.tenM D.T (C.one (C.ten D.Y (C.ten D.X D.Y)))) := by
    simp only [C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, ht, D.src_T, C.unit_ten, C.ten_assoc]
  rw [C.comp_congr rfl (C.assoc _ _ _ _ (by
      simp only [C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, D.tgt_S, D.src_S, C.ten_assoc,
        C.ten_unit])) _,
    ← C.assoc _ _ _ k₀ (by
      simp only [C.src_comp, C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, D.tgt_T, D.src_S,
        C.ten_assoc])]
  have e₂ : C.comp (C.tenM T' (C.one D.Y)) (C.tenM D.T (C.one (C.ten D.Y (C.ten D.X D.Y)))) k₀ =
      C.comp (C.tenM D.T (C.one D.Y))
        (C.tenM (C.one D.Y) (C.tenM (C.tenM (C.one D.X) T') (C.one D.Y)))
        (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_T, hs, C.ten_unit,
          C.ten_assoc]) := by
    refine ((C.comp_congr (by rw [D.src_T, C.unit_tenM])
      (by rw [C.tgt_tenM, C.tgt_one, ht, C.ten_assoc]) _).trans
        (C.tenM_eq_second D.T (C.tenM T' (C.one D.Y))).symm).trans
      ((C.tenM_eq_first D.T _).trans ?_)
    refine C.comp_congr (by rw [C.src_tenM, C.src_one, hs, C.unit_ten]) ?_ _
    rw [D.tgt_T, ← C.tenM_one, C.tenM_assoc, C.tenM_assoc]
  rw [C.comp_congr e₂ rfl, C.assoc _ _ _ _ (by
      simp only [C.src_comp, C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, ht, D.src_S,
        C.ten_assoc])]
  -- the right hand side
  rw [C.comp_congr (C.comp_tenM_one _ _ _ _) rfl, C.assoc _ _ _ _ (by
      simp only [C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_comp, C.tgt_one, D.tgt_S, D.src_S,
        C.unit_ten, C.ten_assoc])]
  refine C.comp_congr rfl ?_ _
  have e₃ : ∀ h, C.comp (C.tenM (C.one (C.ten D.Y D.X)) (C.tenM (C.one D.Y) D.S))
      (C.tenM (C.one D.Y) D.S) h =
      C.comp (C.tenM (C.one D.Y) (C.tenM (C.tenM D.S (C.one D.X)) (C.one D.Y)))
        (C.tenM (C.one D.Y) D.S)
        (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, D.tgt_S, D.src_S,
          C.unit_ten]) := fun h => by
    have l : C.tenM (C.one (C.ten D.Y D.X)) (C.tenM (C.one D.Y) D.S) =
        C.tenM (C.one D.Y) (C.tenM (C.one (C.ten D.X D.Y)) D.S) := by
      simp only [← C.tenM_one, C.tenM_assoc]
    have r : C.tenM (C.tenM D.S (C.one D.X)) (C.one D.Y) =
        C.tenM D.S (C.one (C.ten D.X D.Y)) := by
      rw [C.tenM_assoc, C.tenM_one]
    rw [C.comp_congr l rfl, ← C.tenM_one_comp _ _ _ (by
      simp only [C.tgt_tenM, C.tgt_one, D.tgt_S, C.ten_unit, D.src_S]), hS, C.tenM_one_comp]
    exact C.comp_congr (congrArg _ r.symm) rfl _
  have z : C.tenM (C.tenM (C.one D.Y) (C.comp (C.tenM (C.one D.X) T') (C.tenM D.S (C.one D.X))
      (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ht, D.src_S, C.ten_assoc])))
        (C.one D.Y) =
      C.comp (C.tenM (C.one D.Y) (C.tenM (C.tenM (C.one D.X) T') (C.one D.Y)))
        (C.tenM (C.one D.Y) (C.tenM (C.tenM D.S (C.one D.X)) (C.one D.Y)))
        (by simp only [C.tgt_tenM, C.src_tenM, C.tgt_one, C.src_one, ht, D.src_S,
          C.ten_assoc]) := by
    rw [C.tenM_assoc, C.comp_tenM_one, C.tenM_one_comp]
  rw [C.comp_congr z rfl, C.assoc _ _ _ _ (by
      simp only [C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, D.tgt_S, D.src_S,
        C.unit_ten])]
  exact C.comp_congr rfl (e₃ _) _

/-- Both snakes are identities. -/
structure IsDual : Prop where
  snake_eq : D.snake = C.one D.X
  snake'_eq : D.snake' = C.one D.Y

/-- Invertible snakes become identities after sliding. -/
theorem exists_isDual (h : C.IsIso D.snake) (h' : C.IsIso D.snake') :
    ∃ (U : C.Mor n) (hs : C.src U = D.X) (ht : C.tgt U = D.X),
      C.IsIso U ∧ C.comp D.snake U (D.tgt_snake.trans hs.symm) = C.one D.X ∧
        (D.slideT U hs ht).IsDual := by
  obtain ⟨U, hU, -, hiso, e, -⟩ := h.exists_inv
  have hs : C.src U = D.X := hU.symm.trans D.tgt_snake
  have ht : C.tgt U = D.X := by
    have := congrArg C.tgt e
    rw [C.tgt_comp, C.tgt_one, D.src_snake] at this
    exact this
  rw [D.src_snake] at e
  have h₁ : (D.slideT U hs ht).snake = C.one D.X := (D.snake_slideT U hs ht).trans e
  refine ⟨U, hs, ht, hiso, e, h₁, ?_⟩
  let T' := (D.slideT U hs ht).T
  have key := D.snake'_comp_snake' T' (D.slideT U hs ht).src_T (D.slideT U hs ht).tgt_T
  have hslide : (D.slideT (C.one D.X) (C.src_one _) (C.tgt_one _)) = D := by
    unfold slideT withT
    congr
    exact (C.comp_congr rfl (C.tenM_one _ _) _).trans (C.comp_one' _)
  have k₂ : C.comp (D.slideT U hs ht).snake' D.snake'
      ((D.slideT U hs ht).tgt_snake'.trans D.src_snake'.symm) = D.snake' := by
    refine key.trans ?_
    conv_rhs => rw [← hslide]
    congr 1
    congr 1
  have hi := SquareData.IsIso.of_comp_right h' (k₂.symm ▸ h')
  obtain ⟨V, hV, -, -, eV, -⟩ := h'.exists_inv
  calc (D.slideT U hs ht).snake'
      = C.comp (D.slideT U hs ht).snake' (C.comp D.snake' V hV)
          ((D.slideT U hs ht).tgt_snake'.trans (by rw [C.src_comp, D.src_snake']; rfl)) := by
        rw [C.comp_congr rfl eV, C.comp_one']
    _ = C.comp (C.comp (D.slideT U hs ht).snake' D.snake'
          ((D.slideT U hs ht).tgt_snake'.trans D.src_snake'.symm)) V
          ((C.tgt_comp _ _ _).trans hV) := (C.assoc _ _ _ _ hV).symm
    _ = C.comp D.snake' V hV := C.comp_congr k₂ rfl _
    _ = C.one D.Y := by rw [eV, D.src_snake']

variable {D}

/-- For a dual pair an arrow with the ends of `T` is `T` followed by its first snake. -/
theorem IsDual.eq_comp_snake (hD : D.IsDual) (T' : C.Mor n) (hs : C.src T' = C.unit n)
    (ht : C.tgt T' = C.ten D.Y D.X) :
    T' = C.comp D.T (C.tenM (C.one D.Y) (D.withT T' hs ht).snake)
      (by rw [D.tgt_T, C.src_tenM, C.src_one, (D.withT T' hs ht).src_snake]; rfl) := by
  have k : T' = C.comp T' (C.tenM D.snake' (C.one D.X))
      (by rw [ht, C.src_tenM, D.src_snake', C.src_one]) := by
    rw [C.comp_congr rfl (by rw [hD.snake'_eq, C.tenM_one]), C.comp_one']
  refine k.trans ?_
  unfold snake' snake withT
  simp only
  have e : ∀ h, C.comp T' (C.tenM (C.tenM D.T (C.one D.Y)) (C.one D.X)) h =
      C.comp D.T (C.tenM (C.one D.Y) (C.tenM (C.one D.X) T'))
        (by simp only [C.src_tenM, C.src_one, hs, C.ten_unit, D.tgt_T]) := fun h => by
    refine ((C.comp_congr (by rw [D.src_T, C.unit_tenM])
      (by rw [ht, C.tenM_assoc, C.tenM_one]) _).trans (C.tenM_eq_second D.T T').symm).trans
      ((C.tenM_eq_first D.T T').trans ?_)
    exact C.comp_congr (by rw [hs, C.tenM_unit])
      (by rw [D.tgt_T, ← C.tenM_one, C.tenM_assoc]) _
  rw [C.comp_congr rfl (C.comp_tenM_one _ _ _ _), ← C.assoc _ _ _ (by
      simp only [C.src_tenM, C.src_one, D.src_T, C.unit_ten, ht]) (by
      simp only [C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, D.tgt_T, D.src_S, C.ten_assoc]),
    C.comp_congr (e _) rfl,
    C.comp_congr rfl (C.tenM_one_comp _ _ _ _), ← C.assoc _ _ _ (by
      simp only [C.src_tenM, C.src_one, hs, C.ten_unit, D.tgt_T]) (by
      simp only [C.src_tenM, C.src_one, C.tgt_tenM, C.tgt_one, ht, D.src_S, C.ten_assoc])]
  exact C.comp_congr rfl (C.tenM_assoc _ _ _) _

/-- The transpose, to the first chain, of an endomorphism of the second. -/
def transpose (D : Pairing C n) (r : C.Mor n) (hs : C.src r = D.Y) (ht : C.tgt r = D.Y) :
    C.Mor n :=
  (D.withT (C.comp D.T (C.tenM r (C.one D.X)) (by rw [D.tgt_T, C.src_tenM, hs, C.src_one]))
    (by rw [C.src_comp, D.src_T]) (by rw [C.tgt_comp, C.tgt_tenM, ht, C.tgt_one])).snake

theorem src_transpose (r : C.Mor n) (hs : C.src r = D.Y) (ht : C.tgt r = D.Y) :
    C.src (D.transpose r hs ht) = D.X :=
  src_snake _

theorem tgt_transpose (r : C.Mor n) (hs : C.src r = D.Y) (ht : C.tgt r = D.Y) :
    C.tgt (D.transpose r hs ht) = D.X :=
  tgt_snake _

/-- In a dual pair an arrow beside the second chain can be replaced by its transpose beside the
first. -/
theorem IsDual.comp_tenM_left (hD : D.IsDual) (r : C.Mor n) (hs : C.src r = D.Y)
    (ht : C.tgt r = D.Y) :
    C.comp D.T (C.tenM r (C.one D.X)) (by rw [D.tgt_T, C.src_tenM, hs, C.src_one]) =
      C.comp D.T (C.tenM (C.one D.Y) (D.transpose r hs ht))
        (by rw [D.tgt_T, C.src_tenM, C.src_one, src_transpose r hs ht]) :=
  hD.eq_comp_snake _ (by rw [C.src_comp, D.src_T]) (by rw [C.tgt_comp, C.tgt_tenM, ht, C.tgt_one])

/-- The transpose of a composite is the composite of the transposes in the other order. -/
theorem IsDual.transpose_comp (hD : D.IsDual) (r r' : C.Mor n) (hs : C.src r = D.Y)
    (ht : C.tgt r = D.Y) (hs' : C.src r' = D.Y) (ht' : C.tgt r' = D.Y) :
    D.transpose (C.comp r r' (ht.trans hs'.symm)) ((C.src_comp _ _ _).trans hs)
        ((C.tgt_comp _ _ _).trans ht') =
      C.comp (D.transpose r' hs' ht') (D.transpose r hs ht)
        ((tgt_transpose r' hs' ht').trans (src_transpose r hs ht).symm) := by
  refine Eq.trans ?_ ((D.withT (C.comp D.T (C.tenM r' (C.one D.X))
      (by rw [D.tgt_T, C.src_tenM, hs', C.src_one]))
    (by rw [C.src_comp, D.src_T]) (by rw [C.tgt_comp, C.tgt_tenM, ht', C.tgt_one])).snake_slideT
    (D.transpose r hs ht) (src_transpose r hs ht) (tgt_transpose r hs ht))
  have e : ∀ h h', C.comp D.T (C.tenM (C.comp r r' (ht.trans hs'.symm)) (C.one D.X)) h =
      C.comp (C.comp D.T (C.tenM r' (C.one D.X)) (by rw [D.tgt_T, C.src_tenM, hs', C.src_one]))
        (C.tenM (C.one D.Y) (D.transpose r hs ht)) h' := fun h h' => by
    rw [C.comp_congr rfl (C.comp_tenM_one _ _ _ _), ← C.assoc _ _ _
        (by rw [D.tgt_T, C.src_tenM, hs, C.src_one])
        (by rw [C.tgt_tenM, C.src_tenM, ht, hs', C.tgt_one, C.src_one]),
      C.comp_congr (hD.comp_tenM_left r hs ht) rfl,
      C.assoc _ _ _ (by rw [D.tgt_T, C.src_tenM, C.src_one, src_transpose r hs ht])
        (by rw [C.tgt_tenM, C.src_tenM, hs', C.tgt_one, C.src_one, tgt_transpose r hs ht]),
      C.assoc _ _ _ (by rw [D.tgt_T, C.src_tenM, hs', C.src_one])
        (by rw [C.tgt_tenM, C.src_tenM, C.src_one, C.tgt_one, ht', src_transpose r hs ht])]
    refine C.comp_congr rfl ?_ _
    refine Eq.trans (Eq.trans (C.comp_congr ?_ ?_ _)
        (C.tenM_eq_second r' (D.transpose r hs ht)).symm)
      ((C.tenM_eq_first r' _).trans (C.comp_congr ?_ ?_ _))
    · rw [hs']
    · rw [tgt_transpose r hs ht]
    · rw [src_transpose r hs ht]
    · rw [ht']
  unfold transpose slideT withT
  congr 2
  exact e _ _

/-- The transpose of an invertible arrow is invertible. -/
theorem IsDual.isIso_transpose (hD : D.IsDual) {r : C.Mor n} (hs : C.src r = D.Y)
    (ht : C.tgt r = D.Y) (hr : C.IsIso r) : C.IsIso (D.transpose r hs ht) := by
  obtain ⟨v, h, h', e, e'⟩ := hr
  have vs : C.src v = D.Y := h.symm.trans ht
  have vt : C.tgt v = D.Y := h'.trans hs
  have h₁ : ∀ (a : C.Mor n) (as : C.src a = D.Y) (at' : C.tgt a = D.Y), a = C.one D.Y →
      D.transpose a as at' = C.one D.X := by
    rintro a as at' rfl
    refine Eq.trans ?_ hD.snake_eq
    unfold transpose withT
    congr 2
    exact (C.comp_congr rfl (C.tenM_one _ _) _).trans (C.comp_one' _)
  refine ⟨D.transpose v vs vt, (tgt_transpose r hs ht).trans (src_transpose v vs vt).symm,
    (tgt_transpose v vs vt).trans (src_transpose r hs ht).symm, ?_, ?_⟩
  · rw [← hD.transpose_comp v r vs vt hs ht, src_transpose r hs ht]
    exact h₁ _ _ _ (e'.trans (by rw [ht]))
  · rw [← hD.transpose_comp r v hs ht vs vt, tgt_transpose r hs ht]
    exact h₁ _ _ _ (e.trans (by rw [hs]))

/-- In a dual pair the first snake of the arrow out of the unit between invertible arrows is
invertible. -/
theorem IsDual.isIso_snake_comp (hD : D.IsDual) {w r v : C.Mor n} (hw : C.IsIso w)
    (hwt : C.tgt w = C.src D.T) (hr : C.IsIso r) (rs : C.src r = D.Y)
    (rt : C.tgt r = D.Y) (hv : C.IsIso v) (vs : C.src v = D.X) (vt : C.tgt v = D.X)
    (T' : C.Mor n) (hs : C.src T' = C.unit n) (ht : C.tgt T' = C.ten D.Y D.X)
    (e : T' = C.comp w (C.comp D.T (C.tenM r v) (by rw [D.tgt_T, C.src_tenM, rs, vs]))
      (by rw [C.src_comp, hwt])) :
    C.IsIso (D.withT T' hs ht).snake := by
  have ku : C.tgt (D.transpose r rs rt) = C.src v := by rw [tgt_transpose, vs]
  have hu : C.IsIso (C.comp (D.transpose r rs rt) v ku) :=
    (hD.isIso_transpose rs rt hr).comp hv ku
  have us : C.src (C.comp (D.transpose r rs rt) v ku) = D.X := by
    rw [C.src_comp, src_transpose]
  have ut : C.tgt (C.comp (D.transpose r rs rt) v ku) = D.X := by rw [C.tgt_comp, vt]
  have hW : C.IsIso ((D.slideT _ us ut).snake) := by
    rw [D.snake_slideT _ us ut]
    exact (hD.snake_eq ▸ C.isIso_one _ : C.IsIso D.snake).comp hu _
  have eT : T' =
      C.comp w (D.slideT _ us ut).T (by rw [(D.slideT _ us ut).src_T, hwt, D.src_T]) := by
    rw [e]
    refine C.comp_congr rfl ?_ _
    unfold slideT withT
    rw [C.comp_congr rfl (C.tenM_eq_first r v), ← C.assoc _ _ _ (by
        rw [D.tgt_T, C.src_tenM, rs, vs, C.src_one]) (by
        rw [C.tgt_tenM, C.src_tenM, C.src_one, C.tgt_one, vs]),
      C.comp_congr (C.comp_congr rfl (by rw [vs]) _) rfl,
      C.comp_congr (hD.comp_tenM_left r rs rt) rfl,
      C.assoc _ _ _ (by rw [D.tgt_T, C.src_tenM, C.src_one, src_transpose]) (by
        rw [C.tgt_tenM, C.src_tenM, C.src_one, C.tgt_one, tgt_transpose, rt, vs]),
      C.comp_congr rfl (C.comp_congr rfl (show C.tenM (C.one (C.tgt r)) v =
        C.tenM (C.one D.Y) v by rw [rt]) _),
      C.comp_congr rfl (C.tenM_one_comp _ _ _ _).symm]
  have hsn : (D.withT T' hs ht).snake =
      C.comp (C.tenM (C.one D.X) w) ((D.slideT _ us ut).snake)
        (by rw [C.tgt_tenM, C.tgt_one, src_snake, hwt, D.src_T, C.ten_unit]; rfl) := by
    unfold snake withT
    simp only
    rw [C.comp_congr ((congrArg (C.tenM _) eT).trans (C.tenM_one_comp _ _ _ _)) rfl]
    exact C.assoc _ _ _ _ _
  rw [hsn]
  exact ((C.isIso_one _).tenM hw).comp hW _

end Pairing

end HigherCat.PointedMorita.SquareData
