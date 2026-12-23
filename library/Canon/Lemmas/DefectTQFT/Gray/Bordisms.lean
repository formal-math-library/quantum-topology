import Canon.DefectTQFT.Gray.Operations
import Canon.Lemmas.DefectTQFT.Gray.TensorValue

/-!
# The bordisms behind linear Gray operations

Linear Gray operations that come from a field theory are the values of the theory on bordisms
between spheres: a sphere for every pair of parallel 2-morphisms, the product ball for the
identity, balls with two holes for the three compositions and the crossing for the tensorator.
`DefectTQFT.GrayBordisms` is such a family in any monoidal category, `IsCoherent` lists the
equations of bordisms between them, and a functor to modules turns the family into operations.

## Main definitions

* `DefectTQFT.GrayBordisms`, its `operations` and the equations
  `DefectTQFT.GrayBordisms.IsCoherent`.
-/

universe wk w uc v u u₀

open CategoryTheory MonoidalCategory

namespace DefectTQFT

set_option linter.checkUnivs false in
/-- Cells of dimension below three, a sphere for each parallel pair of 2-morphisms and the
bordisms of the identities, the three compositions and the tensorator. -/
structure GrayBordisms (C : Type uc) [Category.{w} C] [MonoidalCategory C] where
  /-- The objects. -/
  Obj : Type u₀
  /-- The 1-morphisms. -/
  Hom₁ : Obj → Obj → Type u
  /-- The 2-morphisms. -/
  Hom₂ : ∀ {a b : Obj}, Hom₁ a b → Hom₁ a b → Type v
  /-- The identity 1-morphism. -/
  id₁ : ∀ a, Hom₁ a a
  /-- The composite of 1-morphisms. -/
  comp₁ : ∀ {a b c : Obj}, Hom₁ a b → Hom₁ b c → Hom₁ a c
  /-- The identity 2-morphism. -/
  id₂ : ∀ {a b : Obj} (f : Hom₁ a b), Hom₂ f f
  /-- The horizontal composite of 2-morphisms. -/
  comp₂ : ∀ {a b : Obj} {f g h : Hom₁ a b}, Hom₂ f g → Hom₂ g h → Hom₂ f h
  /-- The Gray product of 2-morphisms. -/
  box₂ : ∀ {a b c : Obj} {f f' : Hom₁ a b} {g g' : Hom₁ b c},
    Hom₂ f f' → Hom₂ g g' → Hom₂ (comp₁ f g) (comp₁ f' g')
  /-- The sphere of two parallel 2-morphisms. -/
  sphere : ∀ {a b : Obj} {f g : Hom₁ a b}, Hom₂ f g → Hom₂ f g → C
  /-- The product ball. -/
  idBall : ∀ {a b : Obj} {f g : Hom₁ a b} (X : Hom₂ f g), 𝟙_ C ⟶ sphere X X
  /-- The ball with two holes of vertical composition. -/
  vcomp : ∀ {a b : Obj} {f g : Hom₁ a b} {X Y W : Hom₂ f g},
    sphere X Y ⊗ sphere Y W ⟶ sphere X W
  /-- The ball with two holes of horizontal composition. -/
  hcomp : ∀ {a b : Obj} {f g h : Hom₁ a b} {X X' : Hom₂ f g} {Y Y' : Hom₂ g h},
    sphere X X' ⊗ sphere Y Y' ⟶ sphere (comp₂ X Y) (comp₂ X' Y')
  /-- The ball with two holes of the Gray product. -/
  box : ∀ {a b c : Obj} {f f' : Hom₁ a b} {g g' : Hom₁ b c} {X X' : Hom₂ f f'}
    {Y Y' : Hom₂ g g'}, sphere X X' ⊗ sphere Y Y' ⟶ sphere (box₂ X Y) (box₂ X' Y')
  /-- The crossing cube. -/
  crossing : ∀ {a b c : Obj} {f f' : Hom₁ a b} {g g' : Hom₁ b c} (X : Hom₂ f f')
    (Y : Hom₂ g g'), 𝟙_ C ⟶ sphere (comp₂ (box₂ X (id₂ g)) (box₂ (id₂ f') Y))
      (comp₂ (box₂ (id₂ f) Y) (box₂ X (id₂ g')))

namespace GrayBordisms

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] (B : GrayBordisms.{w, uc, v, u, u₀} C)

section Derived

variable {a b c : B.Obj}

/-- A product strip on the right. -/
def rightStrip {f f' : B.Hom₁ a b} {X X' : B.Hom₂ f f'} (g : B.Hom₁ b c) :
    B.sphere X X' ⟶ B.sphere (B.box₂ X (B.id₂ g)) (B.box₂ X' (B.id₂ g)) :=
  (ρ_ _).inv ≫ (_ ◁ B.idBall (B.id₂ g)) ≫ B.box

/-- A product strip on the left. -/
def leftStrip (f : B.Hom₁ a b) {g g' : B.Hom₁ b c} {Y Y' : B.Hom₂ g g'} :
    B.sphere Y Y' ⟶ B.sphere (B.box₂ (B.id₂ f) Y) (B.box₂ (B.id₂ f) Y') :=
  (λ_ _).inv ≫ (B.idBall (B.id₂ f) ▷ _) ≫ B.box

/-- A closed ball placed on top. -/
def after {f g : B.Hom₁ a b} {X Y W : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere Y W) :
    B.sphere X Y ⟶ B.sphere X W :=
  (ρ_ _).inv ≫ (_ ◁ u) ≫ B.vcomp

/-- A closed ball placed below. -/
def before {f g : B.Hom₁ a b} {X Y W : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere X Y) :
    B.sphere Y W ⟶ B.sphere X W :=
  (λ_ _).inv ≫ (u ▷ _) ≫ B.vcomp

end Derived

section Operations

open TensorValue

variable {k : Type wk} [Field k] (Z : C ⥤ ModuleCat.{wk} k) [Z.Monoidal]

/-- The operations that a theory gives to a family of bordisms. -/
noncomputable def operations : GrayOperations.{wk, v, u, u₀} k False where
  Obj := B.Obj
  Hom₁ := B.Hom₁
  Hom₂ := B.Hom₂
  Hom₃ X Y := Z.obj (B.sphere X Y)
  addCommGroup X Y := inferInstanceAs (AddCommGroup (Z.obj (B.sphere X Y)))
  module X Y := inferInstanceAs (Module k (Z.obj (B.sphere X Y)))
  id₁ := B.id₁
  comp₁ := B.comp₁
  id₂ := B.id₂
  comp₂ := B.comp₂
  box₂ := B.box₂
  id₃ X := vec Z (B.idBall X)
  comp₃ := bilin Z B.vcomp
  hcomp₃ := bilin Z B.hcomp
  box₃ := bilin Z B.box
  tensorator X Y := vec Z (B.crossing X Y)

end Operations

variable [BraidedCategory C]

/-- Equations between composites of the bordisms which make their values the operations of a
linear Gray category. Composites whose spheres agree after reassociating cells are compared
through the identifications `eqToHom`. -/
structure IsCoherent : Prop where
  id_comp₁ : ∀ {a b : B.Obj} (f : B.Hom₁ a b), B.comp₁ (B.id₁ a) f = f
  comp₁_id : ∀ {a b : B.Obj} (f : B.Hom₁ a b), B.comp₁ f (B.id₁ b) = f
  comp₁_assoc : ∀ {a b c d : B.Obj} (f : B.Hom₁ a b) (g : B.Hom₁ b c) (h : B.Hom₁ c d),
    B.comp₁ (B.comp₁ f g) h = B.comp₁ f (B.comp₁ g h)
  id_comp₂ : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} (X : B.Hom₂ f g), B.comp₂ (B.id₂ f) X = X
  comp₂_id : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} (X : B.Hom₂ f g), B.comp₂ X (B.id₂ g) = X
  comp₂_assoc : ∀ {a b : B.Obj} {f g h i : B.Hom₁ a b} (X : B.Hom₂ f g) (Y : B.Hom₂ g h)
    (W : B.Hom₂ h i), B.comp₂ (B.comp₂ X Y) W = B.comp₂ X (B.comp₂ Y W)
  box₂_eq : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} {g g' : B.Hom₁ b c} (X : B.Hom₂ f f')
    (Y : B.Hom₂ g g'), B.box₂ X Y = B.comp₂ (B.box₂ X (B.id₂ g)) (B.box₂ (B.id₂ f') Y)
  box₂_id : ∀ {a b c : B.Obj} (f : B.Hom₁ a b) (g : B.Hom₁ b c),
    B.box₂ (B.id₂ f) (B.id₂ g) = B.id₂ (B.comp₁ f g)
  box₂_comp_id : ∀ {a b c : B.Obj} {f f' f'' : B.Hom₁ a b} (X : B.Hom₂ f f')
    (X' : B.Hom₂ f' f'') (g : B.Hom₁ b c), B.box₂ (B.comp₂ X X') (B.id₂ g) =
      B.comp₂ (B.box₂ X (B.id₂ g)) (B.box₂ X' (B.id₂ g))
  box₂_id_comp : ∀ {a b c : B.Obj} (f : B.Hom₁ a b) {g g' g'' : B.Hom₁ b c} (Y : B.Hom₂ g g')
    (Y' : B.Hom₂ g' g''), B.box₂ (B.id₂ f) (B.comp₂ Y Y') =
      B.comp₂ (B.box₂ (B.id₂ f) Y) (B.box₂ (B.id₂ f) Y')
  box₂_assoc : ∀ {a b c d : B.Obj} {f f' : B.Hom₁ a b} {g g' : B.Hom₁ b c}
    {h h' : B.Hom₁ c d} (X : B.Hom₂ f f') (Y : B.Hom₂ g g') (W : B.Hom₂ h h'),
    HEq (B.box₂ (B.box₂ X Y) W) (B.box₂ X (B.box₂ Y W))
  id_box₂ : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} (X : B.Hom₂ f g),
    HEq (B.box₂ (B.id₂ (B.id₁ a)) X) X
  box₂_id₁ : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} (X : B.Hom₂ f g),
    HEq (B.box₂ X (B.id₂ (B.id₁ b))) X
  id_vcomp : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} {X Y : B.Hom₂ f g},
    (B.idBall X ▷ B.sphere X Y) ≫ B.vcomp = (λ_ _).hom
  vcomp_id : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} {X Y : B.Hom₂ f g},
    (B.sphere X Y ◁ B.idBall Y) ≫ B.vcomp = (ρ_ _).hom
  vcomp_assoc : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} {X Y W V : B.Hom₂ f g},
    (B.vcomp (X := X) (Y := Y) (W := W) ▷ B.sphere W V) ≫ B.vcomp =
      (α_ _ _ _).hom ≫ (_ ◁ B.vcomp) ≫ B.vcomp
  hcomp_assoc : ∀ {a b : B.Obj} {f g h i : B.Hom₁ a b} {X X' : B.Hom₂ f g}
    {Y Y' : B.Hom₂ g h} {W W' : B.Hom₂ h i}
    (e : B.sphere (B.comp₂ (B.comp₂ X Y) W) (B.comp₂ (B.comp₂ X' Y') W') =
      B.sphere (B.comp₂ X (B.comp₂ Y W)) (B.comp₂ X' (B.comp₂ Y' W'))),
    (B.hcomp ▷ _) ≫ B.hcomp ≫ eqToHom e = (α_ _ _ _).hom ≫ (_ ◁ B.hcomp) ≫ B.hcomp
  id_hcomp : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} {X Y : B.Hom₂ f g}
    (e : B.sphere (B.comp₂ (B.id₂ f) X) (B.comp₂ (B.id₂ f) Y) = B.sphere X Y),
    (B.idBall (B.id₂ f) ▷ _) ≫ B.hcomp ≫ eqToHom e = (λ_ _).hom
  hcomp_id : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} {X Y : B.Hom₂ f g}
    (e : B.sphere (B.comp₂ X (B.id₂ g)) (B.comp₂ Y (B.id₂ g)) = B.sphere X Y),
    (_ ◁ B.idBall (B.id₂ g)) ≫ B.hcomp ≫ eqToHom e = (ρ_ _).hom
  hcomp_idBall : ∀ {a b : B.Obj} {f g h : B.Hom₁ a b} (X : B.Hom₂ f g) (Y : B.Hom₂ g h),
    (λ_ _).inv ≫ (B.idBall X ⊗ₘ B.idBall Y) ≫ B.hcomp = B.idBall (B.comp₂ X Y)
  interchange : ∀ {a b : B.Obj} {f g h : B.Hom₁ a b} {X X' X'' : B.Hom₂ f g}
    {Y Y' Y'' : B.Hom₂ g h},
    (B.vcomp (X := X) (Y := X') (W := X'') ⊗ₘ B.vcomp (X := Y) (Y := Y') (W := Y'')) ≫
        B.hcomp =
      tensorμ _ _ _ _ ≫ (B.hcomp ⊗ₘ B.hcomp) ≫ B.vcomp
  box_eq : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} {g g' : B.Hom₁ b c} {X X' : B.Hom₂ f f'}
    {Y Y' : B.Hom₂ g g'}
    (e : B.sphere (B.box₂ X Y) (B.box₂ X' Y') =
      B.sphere (B.comp₂ (B.box₂ X (B.id₂ g)) (B.box₂ (B.id₂ f') Y))
        (B.comp₂ (B.box₂ X' (B.id₂ g)) (B.box₂ (B.id₂ f') Y'))),
    B.box ≫ eqToHom e = (B.rightStrip g ⊗ₘ B.leftStrip f') ≫ B.hcomp
  box_idBall : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} {g g' : B.Hom₁ b c} (X : B.Hom₂ f f')
    (Y : B.Hom₂ g g'),
    (λ_ _).inv ≫ (B.idBall X ⊗ₘ B.idBall Y) ≫ B.box = B.idBall (B.box₂ X Y)
  box_vcomp : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} {g g' : B.Hom₁ b c}
    {X X' X'' : B.Hom₂ f f'} {Y Y' Y'' : B.Hom₂ g g'},
    (B.vcomp (X := X) (Y := X') (W := X'') ⊗ₘ B.vcomp (X := Y) (Y := Y') (W := Y'')) ≫ B.box =
      tensorμ _ _ _ _ ≫ (B.box ⊗ₘ B.box) ≫ B.vcomp
  hcomp_rightStrip : ∀ {a b c : B.Obj} {f f' f'' : B.Hom₁ a b} {X X' : B.Hom₂ f f'}
    {V V' : B.Hom₂ f' f''} (g : B.Hom₁ b c)
    (e : B.sphere (B.box₂ (B.comp₂ X V) (B.id₂ g)) (B.box₂ (B.comp₂ X' V') (B.id₂ g)) =
      B.sphere (B.comp₂ (B.box₂ X (B.id₂ g)) (B.box₂ V (B.id₂ g)))
        (B.comp₂ (B.box₂ X' (B.id₂ g)) (B.box₂ V' (B.id₂ g)))),
    B.hcomp ≫ B.rightStrip g ≫ eqToHom e = (B.rightStrip g ⊗ₘ B.rightStrip g) ≫ B.hcomp
  hcomp_leftStrip : ∀ {a b c : B.Obj} (f : B.Hom₁ a b) {g g' g'' : B.Hom₁ b c}
    {Y Y' : B.Hom₂ g g'} {V V' : B.Hom₂ g' g''}
    (e : B.sphere (B.box₂ (B.id₂ f) (B.comp₂ Y V)) (B.box₂ (B.id₂ f) (B.comp₂ Y' V')) =
      B.sphere (B.comp₂ (B.box₂ (B.id₂ f) Y) (B.box₂ (B.id₂ f) V))
        (B.comp₂ (B.box₂ (B.id₂ f) Y') (B.box₂ (B.id₂ f) V'))),
    B.hcomp ≫ B.leftStrip f ≫ eqToHom e = (B.leftStrip f ⊗ₘ B.leftStrip f) ≫ B.hcomp
  box_assoc : ∀ {a b c d : B.Obj} {f f' : B.Hom₁ a b} {g g' : B.Hom₁ b c}
    {h h' : B.Hom₁ c d} {X X' : B.Hom₂ f f'} {Y Y' : B.Hom₂ g g'} {W W' : B.Hom₂ h h'}
    (e : B.sphere (B.box₂ (B.box₂ X Y) W) (B.box₂ (B.box₂ X' Y') W') =
      B.sphere (B.box₂ X (B.box₂ Y W)) (B.box₂ X' (B.box₂ Y' W'))),
    (B.box ▷ _) ≫ B.box ≫ eqToHom e = (α_ _ _ _).hom ≫ (_ ◁ B.box) ≫ B.box
  leftStrip_id₁ : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} {X Y : B.Hom₂ f g}
    (e : B.sphere (B.box₂ (B.id₂ (B.id₁ a)) X) (B.box₂ (B.id₂ (B.id₁ a)) Y) = B.sphere X Y),
    B.leftStrip (B.id₁ a) ≫ eqToHom e = 𝟙 _
  rightStrip_id₁ : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} {X Y : B.Hom₂ f g}
    (e : B.sphere (B.box₂ X (B.id₂ (B.id₁ b))) (B.box₂ Y (B.id₂ (B.id₁ b))) = B.sphere X Y),
    B.rightStrip (B.id₁ b) ≫ eqToHom e = 𝟙 _
  crossing_invertible : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} {g g' : B.Hom₁ b c}
    (X : B.Hom₂ f f') (Y : B.Hom₂ g g'), ∃ t,
      (λ_ _).inv ≫ (B.crossing X Y ⊗ₘ t) ≫ B.vcomp = B.idBall _ ∧
      (λ_ _).inv ≫ (t ⊗ₘ B.crossing X Y) ≫ B.vcomp = B.idBall _
  crossing_natural : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} {g g' : B.Hom₁ b c}
    (X X' : B.Hom₂ f f') (Y Y' : B.Hom₂ g g'),
    (B.rightStrip g ⊗ₘ B.leftStrip f') ≫ B.hcomp ≫ B.after (B.crossing X' Y') =
      (β_ (B.sphere X X') (B.sphere Y Y')).hom ≫ (B.leftStrip f ⊗ₘ B.rightStrip g') ≫
        B.hcomp ≫ B.before (B.crossing X Y)
  crossing_id_left : ∀ {a b c : B.Obj} (f : B.Hom₁ a b) {g g' : B.Hom₁ b c} (Y : B.Hom₂ g g')
    (e : B.sphere (B.comp₂ (B.box₂ (B.id₂ f) (B.id₂ g)) (B.box₂ (B.id₂ f) Y))
        (B.comp₂ (B.box₂ (B.id₂ f) Y) (B.box₂ (B.id₂ f) (B.id₂ g'))) =
      B.sphere (B.box₂ (B.id₂ f) Y) (B.box₂ (B.id₂ f) Y)),
    B.crossing (B.id₂ f) Y ≫ eqToHom e = B.idBall (B.box₂ (B.id₂ f) Y)
  crossing_id_right : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} (X : B.Hom₂ f f') (g : B.Hom₁ b c)
    (e : B.sphere (B.comp₂ (B.box₂ X (B.id₂ g)) (B.box₂ (B.id₂ f') (B.id₂ g)))
        (B.comp₂ (B.box₂ (B.id₂ f) (B.id₂ g)) (B.box₂ X (B.id₂ g))) =
      B.sphere (B.box₂ X (B.id₂ g)) (B.box₂ X (B.id₂ g))),
    B.crossing X (B.id₂ g) ≫ eqToHom e = B.idBall (B.box₂ X (B.id₂ g))
  crossing_comp_left : ∀ {a b c : B.Obj} {f f' f'' : B.Hom₁ a b} {g g' : B.Hom₁ b c}
    (X : B.Hom₂ f f') (X' : B.Hom₂ f' f'') (Y : B.Hom₂ g g')
    (e : B.sphere (B.comp₂ (B.box₂ (B.comp₂ X X') (B.id₂ g)) (B.box₂ (B.id₂ f'') Y))
        (B.comp₂ (B.box₂ (B.id₂ f) Y) (B.box₂ (B.comp₂ X X') (B.id₂ g'))) =
      B.sphere
        (B.comp₂ (B.box₂ X (B.id₂ g))
          (B.comp₂ (B.box₂ X' (B.id₂ g)) (B.box₂ (B.id₂ f'') Y)))
        (B.comp₂ (B.comp₂ (B.box₂ (B.id₂ f) Y) (B.box₂ X (B.id₂ g'))) (B.box₂ X' (B.id₂ g')))),
    B.crossing (B.comp₂ X X') Y ≫ eqToHom e =
      (λ_ _).inv ≫
        (((λ_ _).inv ≫ (B.idBall (B.box₂ X (B.id₂ g)) ⊗ₘ B.crossing X' Y) ≫ B.hcomp) ⊗ₘ
          ((λ_ _).inv ≫ (B.crossing X Y ⊗ₘ B.idBall (B.box₂ X' (B.id₂ g'))) ≫ B.hcomp ≫
            eqToHom (congrArg (fun W => B.sphere W _) (comp₂_assoc _ _ _)))) ≫ B.vcomp
  crossing_comp_right : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} {g g' g'' : B.Hom₁ b c}
    (X : B.Hom₂ f f') (Y : B.Hom₂ g g') (Y' : B.Hom₂ g' g'')
    (e : B.sphere (B.comp₂ (B.box₂ X (B.id₂ g)) (B.box₂ (B.id₂ f') (B.comp₂ Y Y')))
        (B.comp₂ (B.box₂ (B.id₂ f) (B.comp₂ Y Y')) (B.box₂ X (B.id₂ g''))) =
      B.sphere
        (B.comp₂ (B.comp₂ (B.box₂ X (B.id₂ g)) (B.box₂ (B.id₂ f') Y)) (B.box₂ (B.id₂ f') Y'))
        (B.comp₂ (B.box₂ (B.id₂ f) Y)
          (B.comp₂ (B.box₂ (B.id₂ f) Y') (B.box₂ X (B.id₂ g''))))),
    B.crossing X (B.comp₂ Y Y') ≫ eqToHom e =
      (λ_ _).inv ≫
        (((λ_ _).inv ≫ (B.crossing X Y ⊗ₘ B.idBall (B.box₂ (B.id₂ f') Y')) ≫ B.hcomp) ⊗ₘ
          ((λ_ _).inv ≫ (B.idBall (B.box₂ (B.id₂ f) Y) ⊗ₘ B.crossing X Y') ≫ B.hcomp ≫
            eqToHom (congrArg (fun W => B.sphere W _) (comp₂_assoc _ _ _).symm))) ≫ B.vcomp
  crossing_box_left : ∀ {a b c d : B.Obj} {f f' : B.Hom₁ a b} (X : B.Hom₂ f f')
    (g : B.Hom₁ b c) {h h' : B.Hom₁ c d} (W : B.Hom₂ h h')
    (e : B.sphere (B.comp₂ (B.box₂ (B.box₂ X (B.id₂ g)) (B.id₂ h))
          (B.box₂ (B.id₂ (B.comp₁ f' g)) W))
        (B.comp₂ (B.box₂ (B.id₂ (B.comp₁ f g)) W) (B.box₂ (B.box₂ X (B.id₂ g)) (B.id₂ h'))) =
      B.sphere (B.comp₂ (B.box₂ X (B.id₂ (B.comp₁ g h))) (B.box₂ (B.id₂ f') (B.box₂ (B.id₂ g) W)))
        (B.comp₂ (B.box₂ (B.id₂ f) (B.box₂ (B.id₂ g) W)) (B.box₂ X (B.id₂ (B.comp₁ g h'))))),
    B.crossing (B.box₂ X (B.id₂ g)) W ≫ eqToHom e = B.crossing X (B.box₂ (B.id₂ g) W)
  crossing_box_middle : ∀ {a b c d : B.Obj} (f : B.Hom₁ a b) {g g' : B.Hom₁ b c}
    (Y : B.Hom₂ g g') {h h' : B.Hom₁ c d} (W : B.Hom₂ h h')
    (e : B.sphere (B.comp₂ (B.box₂ (B.box₂ (B.id₂ f) Y) (B.id₂ h))
          (B.box₂ (B.id₂ (B.comp₁ f g')) W))
        (B.comp₂ (B.box₂ (B.id₂ (B.comp₁ f g)) W) (B.box₂ (B.box₂ (B.id₂ f) Y) (B.id₂ h'))) =
      B.sphere
        (B.box₂ (B.id₂ f) (B.comp₂ (B.box₂ Y (B.id₂ h)) (B.box₂ (B.id₂ g') W)))
        (B.box₂ (B.id₂ f) (B.comp₂ (B.box₂ (B.id₂ g) W) (B.box₂ Y (B.id₂ h'))))),
    B.crossing (B.box₂ (B.id₂ f) Y) W ≫ eqToHom e = B.crossing Y W ≫ B.leftStrip f
  crossing_box_right : ∀ {a b c d : B.Obj} {f f' : B.Hom₁ a b} (X : B.Hom₂ f f')
    {g g' : B.Hom₁ b c} (Y : B.Hom₂ g g') (h : B.Hom₁ c d)
    (e : B.sphere (B.box₂ (B.comp₂ (B.box₂ X (B.id₂ g)) (B.box₂ (B.id₂ f') Y)) (B.id₂ h))
        (B.box₂ (B.comp₂ (B.box₂ (B.id₂ f) Y) (B.box₂ X (B.id₂ g'))) (B.id₂ h)) =
      B.sphere
        (B.comp₂ (B.box₂ X (B.id₂ (B.comp₁ g h))) (B.box₂ (B.id₂ f') (B.box₂ Y (B.id₂ h))))
        (B.comp₂ (B.box₂ (B.id₂ f) (B.box₂ Y (B.id₂ h))) (B.box₂ X (B.id₂ (B.comp₁ g' h))))),
    B.crossing X Y ≫ B.rightStrip h ≫ eqToHom e = B.crossing X (B.box₂ Y (B.id₂ h))

end GrayBordisms

end DefectTQFT
