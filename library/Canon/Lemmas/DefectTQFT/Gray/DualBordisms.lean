import Canon.Lemmas.DefectTQFT.Gray.Bordisms
import Canon.DefectTQFT.Gray.DualOperations

/-!
# The bordisms behind the duals of linear Gray operations

Beside the bordisms of `DefectTQFT.GrayBordisms`, duals need the U-bends of a 2-morphism and the
triangulator of a 1-morphism.  `DefectTQFT.DualGrayBordisms` is such a family, with its value
`dualOperations` under a functor to modules, and the equations between its bordisms are
`IsDualCoherent` for the U-bends and folds, `HasTriangulatorEquations` for the triangulators.

## Main definitions

* `DefectTQFT.DualGrayBordisms`, its `dualOperations`.
* `DefectTQFT.DualGrayBordisms.IsDualCoherent`,
  `DefectTQFT.DualGrayBordisms.HasTriangulatorEquations`: the equations.
-/

universe wk w uc v u u₀

open CategoryTheory MonoidalCategory

namespace DefectTQFT

namespace GrayBordisms

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] (B : GrayBordisms.{w, uc, v, u, u₀} C)
  {a b : B.Obj} {f g h : B.Hom₁ a b}

/-- The identity cell between two equal 1-morphisms. -/
def idCell (e : f = g) : B.Hom₂ f g := e ▸ B.id₂ f

/-- Two closed balls stacked. -/
def vcompBalls {X Y W : B.Hom₂ f g} (u : 𝟙_ C ⟶ B.sphere X Y) (v : 𝟙_ C ⟶ B.sphere Y W) :
    𝟙_ C ⟶ B.sphere X W :=
  (λ_ _).inv ≫ (u ⊗ₘ v) ≫ B.vcomp

/-- Two closed balls side by side. -/
def hcompBalls {X X' : B.Hom₂ f g} {Y Y' : B.Hom₂ g h} (u : 𝟙_ C ⟶ B.sphere X X')
    (v : 𝟙_ C ⟶ B.sphere Y Y') : 𝟙_ C ⟶ B.sphere (B.comp₂ X Y) (B.comp₂ X' Y') :=
  (λ_ _).inv ≫ (u ⊗ₘ v) ≫ B.hcomp

/-- A closed ball between a product strip on the left and one on the right. -/
def insideBalls {i : B.Hom₁ a b} (P : B.Hom₂ f g) {X X' : B.Hom₂ g h}
    (u : 𝟙_ C ⟶ B.sphere X X') (Q : B.Hom₂ h i) :
    𝟙_ C ⟶ B.sphere (B.comp₂ P (B.comp₂ X Q)) (B.comp₂ P (B.comp₂ X' Q)) :=
  B.hcompBalls (B.idBall P) (B.hcompBalls u (B.idBall Q))

/-- A closed ball with its source and target rewritten. -/
def castBall {X Y X' Y' : B.Hom₂ f g} (hX : X = X') (hY : Y = Y')
    (u : 𝟙_ C ⟶ B.sphere X Y) : 𝟙_ C ⟶ B.sphere X' Y' :=
  u ≫ eqToHom (congrArg₂ B.sphere hX hY)

/-- A product strip beside a sphere, on the source side. -/
def hcompStripLeft (P : B.Hom₂ f g) {X X' : B.Hom₂ g h} :
    B.sphere X X' ⟶ B.sphere (B.comp₂ P X) (B.comp₂ P X') :=
  (λ_ _).inv ≫ (B.idBall P ▷ _) ≫ B.hcomp

/-- A product strip beside a sphere, on the target side. -/
def hcompStripRight {X X' : B.Hom₂ f g} (Q : B.Hom₂ g h) :
    B.sphere X X' ⟶ B.sphere (B.comp₂ X Q) (B.comp₂ X' Q) :=
  (ρ_ _).inv ≫ (_ ◁ B.idBall Q) ≫ B.hcomp

end GrayBordisms

set_option linter.checkUnivs false in
/-- Bordisms for linear Gray operations with duals: the reversal, the dagger, the two U-bends of
a 2-morphism, and the folds, Zs and triangulator of a 1-morphism. -/
structure DualGrayBordisms (C : Type uc) [Category.{w} C] [MonoidalCategory C] extends
    GrayBordisms.{w, uc, v, u, u₀} C where
  /-- The reversal of a 1-morphism. -/
  sharp : ∀ {a b : Obj}, Hom₁ a b → Hom₁ b a
  /-- The dagger of a 2-morphism. -/
  dagger : ∀ {a b : Obj} {f g : Hom₁ a b}, Hom₂ f g → Hom₂ g f
  /-- The U-bend closing a 2-morphism followed by its dagger. -/
  evBall : ∀ {a b : Obj} {f g : Hom₁ a b} (X : Hom₂ f g),
    𝟙_ C ⟶ sphere (comp₂ X (dagger X)) (id₂ f)
  /-- The U-bend opening the dagger followed by the 2-morphism. -/
  coevBall : ∀ {a b : Obj} {f g : Hom₁ a b} (X : Hom₂ f g),
    𝟙_ C ⟶ sphere (id₂ g) (comp₂ (dagger X) X)
  /-- The fold of a 1-morphism. -/
  fold : ∀ {a b : Obj} (f : Hom₁ a b), Hom₂ (id₁ b) (comp₁ (sharp f) f)
  /-- The Z-shaped 2-morphism of a 1-morphism. -/
  zorro : ∀ {a b : Obj} (f : Hom₁ a b), Hom₂ (comp₁ f (id₁ b)) (comp₁ (id₁ a) f)
  /-- The straight 2-morphism of a 1-morphism. -/
  straight : ∀ {a b : Obj} (f : Hom₁ a b), Hom₂ (comp₁ f (id₁ b)) (comp₁ (id₁ a) f)
  /-- The Z is made of the fold and the opposite fold. -/
  zorro_folds : ∀ {a b : Obj} (f : Hom₁ a b), ∃ (h₁ : sharp (sharp f) = f)
    (h₂ : comp₁ f (comp₁ (sharp f) f) = comp₁ (comp₁ f (sharp f)) f),
    zorro f = comp₂ (cast (congrArg (Hom₂ _) h₂) (box₂ (id₂ f) (fold f)))
      (box₂ (cast (congrArg (fun g => Hom₂ (comp₁ g (sharp f)) (id₁ a)) h₁)
        (dagger (fold (sharp f)))) (id₂ f))
  /-- The straight 2-morphism is an identity. -/
  straight_id : ∀ {a b : Obj} (f : Hom₁ a b), ∃ (h₁ : f = comp₁ f (id₁ b))
    (h₂ : f = comp₁ (id₁ a) f), straight f = cast (congrArg₂ Hom₂ h₁ h₂) (id₂ f)
  /-- The ball of the triangulator. -/
  triangulatorBall : ∀ {a b : Obj} (f : Hom₁ a b), 𝟙_ C ⟶ sphere (zorro f) (straight f)

namespace DualGrayBordisms

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C]
  (B : DualGrayBordisms.{w, uc, v, u, u₀} C)

section Operations

open TensorValue

variable {k : Type wk} [Field k] (Z : C ⥤ ModuleCat.{wk} k) [Z.Monoidal]

/-- The operations with duals that a theory gives to a family of bordisms. -/
noncomputable def dualOperations : GrayDualOperations.{wk, v, u, u₀} k False where
  toGrayOperations := B.toGrayBordisms.operations Z
  sharp := B.sharp
  dagger := B.dagger
  ev X := vec Z (B.evBall X)
  coev X := vec Z (B.coevBall X)
  fold := B.fold
  zorro := B.zorro
  straight := B.straight
  zorro_eq f := B.zorro_folds f
  straight_eq f := B.straight_id f
  triangulator f := vec Z (B.triangulatorBall f)

end Operations

variable {a b : B.Obj}

/-- The opposite fold of a 1-morphism. -/
def evCell (hs : ∀ {a b : B.Obj} (f : B.Hom₁ a b), B.sharp (B.sharp f) = f) (f : B.Hom₁ a b) :
    B.Hom₂ (B.comp₁ f (B.sharp f)) (B.id₁ a) :=
  B.comp₂ (B.idCell (congrArg (B.comp₁ · (B.sharp f)) (hs f).symm)) (B.dagger (B.fold (B.sharp f)))

variable [BraidedCategory C]

/-- Equations between the U-bends, daggers and folds. -/
structure IsDualCoherent : Prop where
  dagger_id : ∀ {a b : B.Obj} (f : B.Hom₁ a b), B.dagger (B.id₂ f) = B.id₂ f
  dagger_comp : ∀ {a b : B.Obj} {f g h : B.Hom₁ a b} (X : B.Hom₂ f g) (Y : B.Hom₂ g h),
    B.dagger (B.comp₂ X Y) = B.comp₂ (B.dagger Y) (B.dagger X)
  dagger_dagger : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} (X : B.Hom₂ f g),
    B.dagger (B.dagger X) = X
  dagger_box₂_id : ∀ {a b c : B.Obj} {f f' : B.Hom₁ a b} (X : B.Hom₂ f f') (g : B.Hom₁ b c),
    B.dagger (B.box₂ X (B.id₂ g)) = B.box₂ (B.dagger X) (B.id₂ g)
  dagger_id_box₂ : ∀ {a b c : B.Obj} (f : B.Hom₁ a b) {g g' : B.Hom₁ b c} (Y : B.Hom₂ g g'),
    B.dagger (B.box₂ (B.id₂ f) Y) = B.box₂ (B.id₂ f) (B.dagger Y)
  zigzag_dagger : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} (X : B.Hom₂ f g)
    (e : B.comp₂ (B.dagger X) (B.comp₂ X (B.dagger X)) =
      B.comp₂ (B.comp₂ (B.dagger X) X) (B.dagger X))
    (e₀ : B.comp₂ (B.id₂ g) (B.dagger X) = B.dagger X)
    (e₁ : B.comp₂ (B.dagger X) (B.id₂ f) = B.dagger X),
    B.castBall e₀ e₁ (B.vcompBalls (B.hcompBalls (B.coevBall X) (B.idBall (B.dagger X)))
      (B.castBall e rfl (B.hcompBalls (B.idBall (B.dagger X)) (B.evBall X)))) =
        B.idBall (B.dagger X)
  zigzag : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} (X : B.Hom₂ f g)
    (e : B.comp₂ (B.comp₂ X (B.dagger X)) X = B.comp₂ X (B.comp₂ (B.dagger X) X))
    (e₀ : B.comp₂ X (B.id₂ g) = X) (e₁ : B.comp₂ (B.id₂ f) X = X),
    B.castBall e₀ e₁ (B.vcompBalls (B.hcompBalls (B.idBall X) (B.coevBall X))
      (B.castBall e rfl (B.hcompBalls (B.evBall X) (B.idBall X)))) = B.idBall X
  coev_id : ∀ {a b : B.Obj} (f : B.Hom₁ a b)
    (e : B.sphere (B.id₂ f) (B.comp₂ (B.dagger (B.id₂ f)) (B.id₂ f)) =
      B.sphere (B.id₂ f) (B.id₂ f)),
    B.coevBall (B.id₂ f) ≫ eqToHom e = B.idBall (B.id₂ f)
  coev_comp : ∀ {a b : B.Obj} {f g h : B.Hom₁ a b} (X : B.Hom₂ f g) (Y : B.Hom₂ g h)
    (e : B.comp₂ (B.dagger Y) (B.comp₂ (B.id₂ g) Y) = B.comp₂ (B.dagger Y) Y)
    (e' : B.sphere (B.id₂ h) (B.comp₂ (B.dagger (B.comp₂ X Y)) (B.comp₂ X Y)) =
      B.sphere (B.id₂ h) (B.comp₂ (B.dagger Y) (B.comp₂ (B.comp₂ (B.dagger X) X) Y))),
    B.coevBall (B.comp₂ X Y) ≫ eqToHom e' =
      B.vcompBalls (B.coevBall Y)
        (B.castBall e rfl (B.insideBalls (B.dagger Y) (B.coevBall X) Y))
  slide : ∀ {a b : B.Obj} {f g : B.Hom₁ a b} (X Y : B.Hom₂ f g),
    ∃ ρ : B.sphere X Y ⟶ B.sphere (B.dagger Y) (B.dagger X),
      B.hcompStripLeft (B.dagger X) ≫ B.before (B.coevBall X) =
          ρ ≫ B.hcompStripRight Y ≫ B.before (B.coevBall Y) ∧
      ρ ≫ B.hcompStripLeft (B.dagger (B.dagger Y)) ≫ B.before (B.coevBall (B.dagger Y)) =
        eqToHom (congrArg₂ B.sphere (dagger_dagger X).symm (dagger_dagger Y).symm) ≫
          B.hcompStripRight (B.dagger X) ≫ B.before (B.coevBall (B.dagger X))
  sharp_sharp : ∀ {a b : B.Obj} (f : B.Hom₁ a b), B.sharp (B.sharp f) = f
  sharp_id : ∀ a : B.Obj, B.sharp (B.id₁ a) = B.id₁ a
  fold_id : ∀ a : B.Obj, HEq (B.fold (B.id₁ a)) (B.id₂ (B.id₁ a))
  sharp_comp : ∀ {a b c : B.Obj} (f : B.Hom₁ a b) (g : B.Hom₁ b c),
    B.sharp (B.comp₁ f g) = B.comp₁ (B.sharp g) (B.sharp f)
  fold_comp : ∀ {a b c : B.Obj} (f : B.Hom₁ a b) (g : B.Hom₁ b c)
    (e : B.comp₁ (B.sharp g) g = B.comp₁ (B.sharp g) (B.comp₁ (B.id₁ b) g)),
    HEq (B.fold (B.comp₁ f g))
      (B.comp₂ (B.fold g) (B.comp₂ (B.idCell e)
        (B.box₂ (B.id₂ (B.sharp g)) (B.box₂ (B.fold f) (B.id₂ g)))))

section Cells

variable (hB : B.toGrayBordisms.IsCoherent) (hs : ∀ {a b : B.Obj} (f : B.Hom₁ a b),
  B.sharp (B.sharp f) = f)

/-- The composite of a fold and the opposite fold, in the shape of a Z. -/
def zorroCell (f : B.Hom₁ a b) : B.Hom₂ (B.comp₁ f (B.id₁ b)) (B.comp₁ (B.id₁ a) f) :=
  B.comp₂ (B.box₂ (B.id₂ f) (B.fold f))
    (B.comp₂ (B.idCell (hB.comp₁_assoc f (B.sharp f) f).symm)
      (B.box₂ (B.evCell hs f) (B.id₂ f)))

/-- The identity of a 1-morphism with its two unit laws. -/
def straightCell (f : B.Hom₁ a b) : B.Hom₂ (B.comp₁ f (B.id₁ b)) (B.comp₁ (B.id₁ a) f) :=
  B.idCell ((hB.comp₁_id f).trans (hB.id_comp₁ f).symm)

end Cells

/-- Equations between the balls of the triangulators: the Z and straight 2-morphisms are the
composites of folds and identities, each ball has an inverse, and the coherence equations hold. -/
structure HasTriangulatorEquations (hB : B.toGrayBordisms.IsCoherent) (h : B.IsDualCoherent) :
    Prop where
  zorro_eq : ∀ {a b : B.Obj} (f : B.Hom₁ a b), B.zorro f = B.zorroCell hB h.sharp_sharp f
  straight_eq : ∀ {a b : B.Obj} (f : B.Hom₁ a b), B.straight f = B.straightCell hB f
  triangulator_invertible : ∀ {a b : B.Obj} (f : B.Hom₁ a b), ∃ t,
    B.vcompBalls (B.triangulatorBall f) t = B.idBall _ ∧
      B.vcompBalls t (B.triangulatorBall f) = B.idBall _
  triangulator_id : ∀ (a : B.Obj)
    (e : B.sphere (B.zorro (B.id₁ a)) (B.straight (B.id₁ a)) =
      B.sphere (B.id₂ (B.comp₁ (B.id₁ a) (B.id₁ a))) (B.id₂ (B.comp₁ (B.id₁ a) (B.id₁ a)))),
    B.triangulatorBall (B.id₁ a) ≫ eqToHom e = B.idBall _
  triangulator_comp : ∀ {a b c : B.Obj} (f : B.Hom₁ a b) (g : B.Hom₁ b c)
    (pA : B.comp₁ (B.comp₁ f g) (B.id₁ c) = B.comp₁ f (B.comp₁ g (B.id₁ c)))
    (p₁ : B.comp₁ f (B.comp₁ g (B.comp₁ (B.sharp g) g)) =
      B.comp₁ (B.comp₁ f (B.comp₁ g (B.sharp g))) (B.comp₁ (B.id₁ b) g))
    (p₂ : B.comp₁ (B.comp₁ f (B.id₁ b)) (B.comp₁ (B.comp₁ (B.sharp f) f) g) =
      B.comp₁ (B.comp₁ f (B.sharp f)) (B.comp₁ f g))
    (p₃ : B.comp₁ f (B.comp₁ (B.id₁ b) g) = B.comp₁ (B.comp₁ f (B.id₁ b)) g)
    (p₄ : B.comp₁ (B.comp₁ (B.id₁ a) f) g = B.comp₁ (B.id₁ a) (B.comp₁ f g)) E A M N P Q
    Zf Sf Zg Sg,
    E = B.evCell h.sharp_sharp g → A = B.idCell pA → M = B.idCell p₃ → N = B.idCell p₄ →
    P = B.comp₂ A (B.comp₂ (B.box₂ (B.id₂ f) (B.box₂ (B.id₂ g) (B.fold g))) (B.idCell p₁)) →
    Q = B.comp₂ (B.idCell p₂) (B.box₂ (B.evCell h.sharp_sharp f) (B.id₂ (B.comp₁ f g))) →
    ∀ (zf : B.zorro f = Zf) (sf : B.straight f = Sf) (zg : B.zorro g = Zg)
      (sg : B.straight g = Sg) (t : 𝟙_ C ⟶ B.sphere
        (B.comp₂ (B.box₂ (B.id₂ (B.comp₁ f (B.comp₁ g (B.sharp g)))) (B.box₂ (B.fold f) (B.id₂ g)))
          (B.box₂ (B.box₂ (B.id₂ f) E) (B.id₂ (B.comp₁ (B.comp₁ (B.sharp f) f) g))))
        (B.comp₂ (B.box₂ (B.box₂ (B.id₂ f) E) (B.id₂ (B.comp₁ (B.id₁ b) g)))
          (B.box₂ (B.id₂ (B.comp₁ f (B.id₁ b))) (B.box₂ (B.fold f) (B.id₂ g))))),
    B.vcompBalls t (B.crossing (B.box₂ (B.id₂ f) E) (B.box₂ (B.fold f) (B.id₂ g))) =
      B.idBall _ →
    ∀ e₀ e₁ e₂ e₃, B.castBall e₀ e₃
      (B.vcompBalls (B.insideBalls P t Q)
        (B.castBall e₁ rfl (B.vcompBalls
          (B.insideBalls A (B.castBall zg sg (B.triangulatorBall g) ≫ B.leftStrip f)
            (B.comp₂ M (B.comp₂ (B.box₂ Zf (B.id₂ g)) N)))
          (B.castBall e₂ rfl (B.hcompBalls (B.idBall A)
            (B.hcompBalls (B.idBall (B.box₂ (B.id₂ f) Sg))
              (B.hcompBalls (B.idBall M)
                (B.hcompBalls (B.castBall zf sf (B.triangulatorBall f) ≫ B.rightStrip g)
                  (B.idBall N))))))))) = B.triangulatorBall (B.comp₁ f g)
  untwist : ∀ {a b : B.Obj} (f : B.Hom₁ a b)
    (q₁ : B.comp₁ (B.sharp f) f = B.comp₁ (B.sharp f) (B.comp₁ f (B.id₁ b)))
    (q₂ : B.comp₁ (B.sharp f) (B.comp₁ (B.id₁ a) f) = B.comp₁ (B.sharp f) f)
    (q₃ : B.id₁ b = B.comp₁ (B.id₁ b) (B.id₁ b))
    (q₄ : B.comp₁ (B.comp₁ (B.sharp f) f) (B.comp₁ (B.sharp f) f) =
      B.comp₁ (B.sharp f) (B.comp₁ (B.comp₁ f (B.sharp f)) f))
    (q₅ : B.comp₁ (B.sharp f) f = B.comp₁ (B.comp₁ (B.id₁ b) (B.sharp f)) f)
    (q₆ : B.comp₁ (B.comp₁ (B.sharp f) (B.id₁ a)) f = B.comp₁ (B.sharp f) f)
    P₁ R₁ P₂ Q₂ P₃ R₃ Zf Sf Zs Ss,
    P₁ = B.idCell q₁ → R₁ = B.idCell q₂ → P₂ = B.idCell q₃ →
    Q₂ = B.comp₂ (B.idCell q₄) (B.comp₂
      (B.box₂ (B.id₂ (B.sharp f)) (B.box₂ (B.evCell h.sharp_sharp f) (B.id₂ f))) R₁) →
    P₃ = B.idCell q₅ → R₃ = B.idCell q₆ →
    ∀ (zf : B.zorro f = Zf) (sf : B.straight f = Sf) (zs : B.zorro (B.sharp f) = Zs)
      (ss : B.straight (B.sharp f) = Ss) (tf : 𝟙_ C ⟶ B.sphere Sf Zf),
    B.vcompBalls tf (B.castBall zf sf (B.triangulatorBall f)) = B.idBall _ →
    ∀ tg : 𝟙_ C ⟶ B.sphere Ss Zs,
    B.vcompBalls tg (B.castBall zs ss (B.triangulatorBall (B.sharp f))) = B.idBall _ →
    ∀ r : 𝟙_ C ⟶ B.sphere (B.dagger Zs) (B.dagger Ss),
    tg ≫ B.hcompStripLeft (B.dagger Ss) ≫ B.before (B.coevBall Ss) =
      r ≫ B.hcompStripRight Zs ≫ B.before (B.coevBall Zs) →
    ∀ e₀ e₁ e₂ e₃,
      B.castBall e₀ e₃
        (B.vcompBalls
          (B.hcompBalls (B.idBall (B.fold f))
            (B.insideBalls P₁ (tf ≫ B.leftStrip (B.sharp f)) R₁))
          (B.castBall e₁ rfl (B.vcompBalls
            (B.insideBalls P₂ (B.crossing (B.fold f) (B.fold f)) Q₂)
            (B.castBall e₂ rfl (B.hcompBalls (B.idBall (B.fold f))
              (B.insideBalls P₃ (r ≫ B.rightStrip f) R₃)))))) =
        B.idBall (B.fold f)

end DualGrayBordisms

end DefectTQFT
