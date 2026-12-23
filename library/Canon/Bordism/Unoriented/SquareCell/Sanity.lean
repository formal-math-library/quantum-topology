/-
Tests of the 2-morphisms given by diffeomorphisms.
-/
import Canon.Bordism.Unoriented.SquareCell
import Canon.Bordism.Unoriented.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Oriented.ForgetSquareCell
import Canon.Lemmas.Bordism.Unoriented.CompanionEquations
import Canon.Lemmas.Bordism.Unoriented.Companions
import Canon.Lemmas.Bordism.Unoriented.MonoidalCompanions
import Canon.Lemmas.Bordism.Unoriented.CylinderTwist
import Canon.Lemmas.Bordism.Unoriented.SquareCalculus
import Canon.Lemmas.Bordism.Unoriented.TensorCompanions
import Canon.Bordism.Unoriented.Forget

/-!
# Tests of the 2-morphisms given by diffeomorphisms

The comparisons of the bordisms of diffeomorphisms with composites and disjoint unions are the
classes of the evident isomorphisms, with the unit and associativity laws.  The 2-morphism of a
diffeomorphism of bordisms is that of every isomorphism with the same values, that of the
identity is the composite of the unitors, and that of the exchange of two spheres differs from
it.  Squares paste, and a commuting square of diffeomorphisms gives the composite of the
comparisons of its two paths.  The 2-morphism of an orientation-preserving diffeomorphism of
oriented bordisms lies over that of the same diffeomorphism.
-/

namespace Unoriented.CobBicat.SquareCellSanity

open CategoryTheory Bicategory
open Unoriented.BordismB Unoriented.BordismB.TwoBordism
open scoped ContDiff

variable {m : ℕ} {X X' Y Y' Z W : CobBicat m}

/-! ### Composites and disjoint unions -/

/-- The comparison with a composite is the class of every squeeze of the second cylinder into
the first, read through the second diffeomorphism. -/
theorem companionComp_eq (φ : Tight X Y) (ψ : Tight Y Z)
    (p : CollarDiffeo (glue (companion φ) (BordismB.cylinder Y)) (companion φ))
    (hp : IsSqueezeOut (companion φ) p) :
    (companionComp φ ψ).hom = Class.ofDiffeo (p.relabelOut ψ) :=
  (congrArg Iso.hom (companionComp_eq_squeeze φ ψ)).trans <|
  (Class.relabelOut_ofDiffeo _ ψ).symm.trans <| (congrArg (fun η => Class.relabelOut η ψ)
    ((isSqueezeOut_squeezeOut (companion φ)).ofDiffeo_eq hp)).trans
      (Class.relabelOut_ofDiffeo p ψ)

/-- It does not depend on a choice: every isomorphism of the two stacked cylinders with one
cylinder which carries segments to segments gives it. -/
theorem companionComp_eq_of_segments (φ : Tight X Y) (ψ : Tight Y Z)
    (p : CollarDiffeo (glue (companion φ) (companion ψ)) (companion (φ.trans ψ)))
    (hp : IsCompanionComp φ ψ p) : (companionComp φ ψ).hom = Class.ofDiffeo p :=
  hp.ofDiffeo_eq
    (Classical.choose_spec (⟨_, isCompanionComp_squeezeOut φ ψ⟩ : ∃ p, IsCompanionComp φ ψ p))

/-- The squeeze is such an isomorphism. -/
theorem isCompanionComp_of_squeeze (φ : Tight X Y) (ψ : Tight Y Z) :
    IsCompanionComp φ ψ ((squeezeOut (companion φ)).relabelOut ψ) :=
  isCompanionComp_squeezeOut φ ψ

/-- With an identity on the right it is the unitor. -/
theorem companionComp_refl_right (φ : Tight X Y) :
    (companionComp φ (Tight.refl Y)).hom = (ρ_ (companion φ)).hom :=
  CobBicat.companionComp_refl_right φ

/-- With an identity on the left it is the unitor. -/
theorem companionComp_refl_left (φ : Tight X Y) :
    (companionComp (Tight.refl X) φ).hom = (λ_ (companion φ)).hom :=
  CobBicat.companionComp_refl_left φ

/-- It is associative. -/
theorem companionComp_assoc (φ : Tight X Y) (ψ : Tight Y Z) (χ : Tight Z W) :
    (companionComp φ ψ).hom ▷ companion χ ≫ (companionComp (φ.trans ψ) χ).hom =
      (α_ _ _ _).hom ≫ companion φ ◁ (companionComp ψ χ).hom ≫
        (companionComp φ (ψ.trans χ)).hom :=
  CobBicat.companionComp_assoc φ ψ χ

/-- The comparison with a disjoint union is the class of every isomorphism which keeps the
coordinate of the segment and the summand of each point. -/
theorem companionSum_eq (φ : Tight X X') (ψ : Tight Y Y')
    (p : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ)))
    (h₁ : ∀ c, p (Sum.inl c) = (cylinderDiffeomorph (ClosedManifold.sum X Y)).symm
      ((cylinderDiffeomorph X c).1, Sum.inl (cylinderDiffeomorph X c).2))
    (h₂ : ∀ c, p (Sum.inr c) = (cylinderDiffeomorph (ClosedManifold.sum X Y)).symm
      ((cylinderDiffeomorph Y c).1, Sum.inr (cylinderDiffeomorph Y c).2)) :
    (companionSum φ ψ).hom = Class.ofDiffeo p := by
  have e : p = companionSumDiffeo φ ψ := by
    refine CollarDiffeo.ext fun x => ?_
    rcases x with c | c
    · exact h₁ c
    · exact h₂ c
  rw [e]
  exact companionSum_hom φ ψ

/-- It does not depend on a choice: every isomorphism which carries segments to segments, by
whatever reparametrisation of them, gives it. -/
theorem companionSum_eq_of_segments (φ : Tight X X') (ψ : Tight Y Y')
    (p : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ)))
    (hp : IsCompanionSum φ ψ p) : (companionSum φ ψ).hom = Class.ofDiffeo p :=
  hp.ofDiffeo_eq (Classical.choose_spec
    (⟨_, isCompanionSum_companionSumDiffeo φ ψ⟩ : ∃ p, IsCompanionSum φ ψ p))

/-- Failure: over the circle and the empty manifold some isomorphism of the cylinders turns the
segments, and its class is not that of the comparison. -/
theorem exists_not_isCompanionSum :
    ∃ (X Y : CobBicat 1) (p : CollarDiffeo (homSum (companion (Tight.refl X))
        (companion (Tight.refl Y))) (companion ((Tight.refl X).sum (Tight.refl Y)))),
      ¬ IsCompanionSum (Tight.refl X) (Tight.refl Y) p ∧
        Class.ofDiffeo p ≠ (companionSum (Tight.refl X) (Tight.refl Y)).hom := by
  let C : CobBicat 1 := circleManifold
  let E : CobBicat 1 := ClosedManifold.empty 1
  obtain ⟨τ, hτ⟩ := exists_collarDiffeo_circle_ne_id.2
  let s := companionSumDiffeo (Tight.refl C) (Tight.refl E)
  let t : CollarDiffeo (BordismB.ofDiffeo ((Tight.refl C).sum (Tight.refl E)))
      (BordismB.cylinder (ClosedManifold.sum C E)) :=
    { toDiffeomorph := Diffeomorph.refl _ _ _
      inCollar := ⟨1, one_pos, fun _ _ => rfl⟩
      outCollar := ⟨1, one_pos, fun q _ => by
        rcases q with ⟨_, x | x⟩ <;> rfl⟩ }
  have hne := ofDiffeo_trans_ne s (ofDiffeo_conj_ne t hτ)
  refine ⟨C, E, s.trans (t.trans (τ.trans t.symm)), fun h => hne ?_, ?_⟩
  · exact (isCompanionSum_companionSumDiffeo _ _).ofDiffeo_eq h
  · rw [companionSum_hom]
    exact hne

/-- For identities it is the comparison of the disjoint union with identities. -/
theorem companionSum_refl (X Y : CobBicat m) :
    (companionSum (Tight.refl X) (Tight.refl Y)).hom =
      Class.ofDiffeo (companionSumDiffeo (Tight.refl X) (Tight.refl Y)) ∧
    ∀ x, companionSumDiffeo (Tight.refl X) (Tight.refl Y) x = cylinderSumIso X Y x :=
  ⟨companionSum_hom _ _, fun _ => rfl⟩

/-- The comparisons with composites and with disjoint unions commute: a disjoint union of two
composites compares alike whether it is composed or united first. -/
theorem companionSum_comp {X'' Y'' : CobBicat m} (φ : Tight X X') (φ' : Tight X' X'')
    (ψ : Tight Y Y') (ψ' : Tight Y' Y'') :
    (tensorMapComp (companion φ) (companion φ') (companion ψ) (companion ψ')).hom ≫
        (companionSum φ ψ).hom ▷ homSum (companion φ') (companion ψ') ≫
        companion (φ.sum ψ) ◁ (companionSum φ' ψ').hom ≫
        (companionComp (φ.sum ψ) (φ'.sum ψ')).hom =
      Class.sum (companionComp φ φ').hom (companionComp ψ ψ').hom ≫
        (companionSum (φ.trans φ') (ψ.trans ψ')).hom ≫
        eqToHom (congrArg companion (Tight.sum_trans φ φ' ψ ψ')) :=
  CobBicat.companionSum_comp φ φ' ψ ψ'

/-- The comparison with a disjoint union commutes with the exchange of the summands. -/
theorem companionSum_sumComm (φ : Tight X X') (ψ : Tight Y Y') :
    (companionSum φ ψ).hom ▷ companion (ClosedManifold.sumComm X' Y') ≫
        (companionComp (φ.sum ψ) (ClosedManifold.sumComm X' Y')).hom ≫
          eqToHom (congrArg companion (sum_trans_sumComm φ ψ)) =
      (squareCell (φ := ClosedManifold.sumComm X Y) (ψ := ClosedManifold.sumComm X' Y')
          (f := homSum (companion φ) (companion ψ)) (g := homSum (companion ψ) (companion φ))
          (sumCommBordism (BordismB.ofDiffeo φ) (BordismB.ofDiffeo ψ))
          (isOver_sumCommBordism _ _)).hom ≫
        companion (ClosedManifold.sumComm X Y) ◁ (companionSum ψ φ).hom ≫
          (companionComp (ClosedManifold.sumComm X Y) (ψ.sum φ)).hom :=
  CobBicat.companionSum_sumComm φ ψ

/-- The comparison with disjoint unions commutes with their associativity: each of the two
bracketings of three comparisons is the class of one isomorphism, and the two isomorphisms differ by
the associativity of the manifolds on every segment. -/
theorem companionSum_assoc {Z' : CobBicat m} (φ : Tight X X') (ψ : Tight Y Y') (χ : Tight Z Z') :
    ∃ p q,
      Class.vcomp (Class.sum (companionSum φ ψ).hom (Class.id (companion χ)))
          (companionSum (φ.sum ψ) χ).hom = Class.ofDiffeo p ∧
      Class.vcomp (Class.sum (Class.id (companion φ)) (companionSum ψ χ).hom)
          (companionSum φ (ψ.sum χ)).hom = Class.ofDiffeo q ∧
      ∀ x, cylinderCongrDiffeomorph (ClosedManifold.sumAssoc X Y Z) (p x) =
        q (Equiv.sumAssoc _ _ _ x) :=
  ⟨leftMarkingDiffeo φ ψ χ, rightMarkingDiffeo φ ψ χ,
    (congrArg (Class.vcomp _) (companionSum_hom (φ.sum ψ) χ)).trans
      (sum_comp_ofDiffeo (companionSumDiffeo φ ψ) (CollarDiffeo.refl _) (companionSum_hom φ ψ)
        (Class.ofDiffeo_refl _).symm _),
    (congrArg (Class.vcomp _) (companionSum_hom φ (ψ.sum χ))).trans
      (sum_comp_ofDiffeo (CollarDiffeo.refl _) (companionSumDiffeo ψ χ)
        (Class.ofDiffeo_refl _).symm (companionSum_hom ψ χ) _),
    fun x => by rcases x with (x | x) | x <;> rfl⟩

/-- **The first equation of Definition 3.15**: the square over `(id, φ)` pasted to that over
`(φ, id)` is the square of the identity 1-morphisms over `(φ, φ)`. -/
theorem companion_equation_vertical (φ : Tight X Y)
    (h₁ : BordismB.IsOver (Tight.refl X) φ (S := companion (Tight.refl X)) (T := companion φ)
      (cylinderCongrDiffeomorph (Tight.refl X)))
    (h₂ : BordismB.IsOver φ (Tight.refl Y) (S := companion φ) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ))
    (h : BordismB.IsOver ((Tight.refl X).trans φ) (φ.trans (Tight.refl Y))
      (S := companion (Tight.refl X)) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ)) :
    companion (Tight.refl X) ◁ (companionComp φ (Tight.refl Y)).hom ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h).hom =
      (α_ _ _ _).inv ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion φ)
          (cylinderCongrDiffeomorph (Tight.refl X)) h₁).hom ▷ companion (Tight.refl Y) ≫
        (α_ _ _ _).hom ≫
        companion (Tight.refl X) ◁ (squareCell (f := companion φ) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h₂).hom ≫
        (α_ _ _ _).inv ≫
          (companionComp (Tight.refl X) φ).hom ▷ companion (Tight.refl Y) :=
  CobBicat.companion_equation_vertical φ h₁ h₂ h

/-- **The second equation of Definition 3.15**: side by side the two squares are the composite
of the unitors, the identity square of the companion. -/
theorem companion_equation_horizontal (φ : Tight X Y)
    (h₁ : BordismB.IsOver (Tight.refl X) φ (S := companion (Tight.refl X)) (T := companion φ)
      (cylinderCongrDiffeomorph (Tight.refl X)))
    (h₂ : BordismB.IsOver φ (Tight.refl Y) (S := companion φ) (T := companion (Tight.refl Y))
      (cylinderCongrDiffeomorph φ)) :
    (α_ _ _ _).hom ≫
        companion (Tight.refl X) ◁ (squareCell (f := companion φ) (g := companion (Tight.refl Y))
          (cylinderCongrDiffeomorph φ) h₂).hom ≫
        (α_ _ _ _).inv ≫
        (squareCell (f := companion (Tight.refl X)) (g := companion φ)
          (cylinderCongrDiffeomorph (Tight.refl X)) h₁).hom ▷ companion (Tight.refl Y) ≫
        (α_ _ _ _).hom =
      (ρ_ (𝟙 X ≫ companion φ)).hom ≫ (λ_ (companion φ)).hom ≫
        (ρ_ (companion φ)).inv ≫ (λ_ (companion φ ≫ 𝟙 Y)).inv :=
  CobBicat.companion_equation_horizontal φ h₁ h₂

/-- For identities it is the unit constraint of the disjoint union, followed by the identification
of the cylinder read through the identity with the cylinder. -/
theorem companionSum_unit (X Y : CobBicat m)
    (q : CollarDiffeo (M := ClosedManifold.sum X Y) (N := ClosedManifold.sum X Y)
      (companion ((Tight.refl X).sum (Tight.refl Y)))
      (BordismB.cylinder (ClosedManifold.sum X Y)))
    (hq : ∀ x, q x = x) :
    Class.vcomp (companionSum (Tight.refl X) (Tight.refl Y)).hom (Class.ofDiffeo q) =
      (tensorMapId X Y).hom :=
  (congrArg (Class.vcomp · (Class.ofDiffeo q)) (companionSum_hom _ _)).trans <|
  (Class.vcomp_ofDiffeo (companionSumDiffeo (Tight.refl X) (Tight.refl Y)) q).trans
    (Eq.trans (b := Class.ofDiffeo (cylinderSumIso X Y))
      (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => (hq _).trans rfl))
      (tensorMapId_hom X Y).symm)

/-! ### Diffeomorphisms of bordisms -/

/-- The 2-morphism is that of every isomorphism of the relabelled bordisms with the values of
the diffeomorphism. -/
theorem squareCell_eq {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : CoreDiffeo f g) (h : BordismB.IsOver φ ψ e)
    (p : CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ))
    (hp : ∀ x, p x = e x) :
    (squareCell e h).hom =
      (outUnit ψ f).hom ≫ (mapCyl (X := X) (Y := Y') p).hom ≫ (inUnit φ g).inv :=
  congrArg Iso.hom (cell_squareDiffeo (isCellMap_of_isOver h) p hp)

/-- **The squares of Definition 3.18.**  A 2-bordism `S` whose sides are twisted by `φ` and `ψ` goes
from `f`, its outgoing end read through `ψ`, to `g`, its incoming end read through `φ`.  Between the
two squeezes, the classes of these `S` are the 2-morphisms from `f` followed by the bordism of `ψ` to
the bordism of `φ` followed by `g`, each once, and the mapping cylinder of `e` gives the 2-morphism
of `e`. -/
theorem exists_equiv_squares (φ : Tight X X') (ψ : Tight Y Y') (f : X ⟶ Y) (g : X' ⟶ Y') :
    ∃ E : Class (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ) ≃
        (f ≫ companion ψ ⟶ companion φ ≫ g),
      (∀ S, E S = (outUnit ψ f).hom ≫ S ≫ (inUnit φ g).inv) ∧
      ∀ (e : CoreDiffeo f g) (h : BordismB.IsOver φ ψ e)
        (p : CollarDiffeo (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ)), (∀ x, p x = e x) →
          E (Class.mk (mappingCylinder p.toDiffeomorph p.inCollar p.outCollar)) =
            (squareCell e h).hom :=
  ⟨Iso.homCongr (outUnit ψ f).symm (inUnit φ g).symm, fun _ => rfl,
    fun e h p hp => (squareCell_eq e h p hp).symm⟩

/-- In this way the vertical composite of two squares, their gluing along `g`, is their pasting. -/
theorem squares_trans {φ : Tight X X'} {ψ : Tight Y Y'} {φ' : Tight X' Z} {ψ' : Tight Y' W}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {k : Z ⟶ W}
    (S : Class (BordismB.relabelOut f ψ) (BordismB.relabelIn g φ))
    (S' : Class (BordismB.relabelOut g ψ') (BordismB.relabelIn k φ')) :
    f ◁ (companionComp ψ ψ').hom ≫ (outUnit (ψ.trans ψ') f).hom ≫
        Class.vcomp (S.relabelOut ψ') (S'.relabelIn φ) ≫ (inUnit (φ.trans φ') k).inv =
      (α_ _ _ _).inv ≫ ((outUnit ψ f).hom ≫ S ≫ (inUnit φ g).inv) ▷ companion ψ' ≫
        (α_ _ _ _).hom ≫ companion φ ◁ ((outUnit ψ' g).hom ≫ S' ≫ (inUnit φ' k).inv) ≫
          (α_ _ _ _).inv ≫ (companionComp φ φ').hom ▷ k :=
  paste_trans (outUnit_companionComp ψ ψ' f) rfl (outUnit_natural (X := X) ψ' S)
    (inUnit_outUnit φ ψ' g) (inUnit_natural (Y := W) φ S') (companionComp_inUnit φ φ' k)

open scoped Manifold in
/-- The 2-morphism of the identity of a bordism is the composite of the two unitors. -/
theorem squareCell_refl (f : X ⟶ Y)
    (h : BordismB.IsOver (Tight.refl X) (Tight.refl Y)
      (Diffeomorph.refl (𝓡∂ (m + 1)) (BordismB.carrier f) ∞)) :
    squareCell (Diffeomorph.refl (𝓡∂ (m + 1)) (BordismB.carrier f) ∞) h =
      ρ_ f ≪≫ (λ_ f).symm :=
  (cell_squareDiffeo (isCellMap_of_isOver h) (CollarDiffeo.refl f) fun _ => rfl).trans
    (cell_refl f)

open scoped Manifold in
/-- Failure: the exchange of two copies of a closed manifold with a point does not give the
2-morphism of the identity. -/
theorem squareCell_exchange_ne (S : BordismB X Y) [IsEmpty (ClosedManifold.carrier X)]
    [IsEmpty (ClosedManifold.carrier Y)] [Nonempty S.carrier]
    (h : BordismB.IsOver (Tight.refl (X.sum X)) (Tight.refl (Y.sum Y))
      (S := S.sum S) (T := S.sum S) (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier))
    (h' : BordismB.IsOver (Tight.refl (X.sum X)) (Tight.refl (Y.sum Y))
      (S := S.sum S) (T := S.sum S) (Diffeomorph.refl (𝓡∂ (m + 1)) (S.sum S).carrier ∞)) :
    squareCell (f := homSum S S) (g := homSum S S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) h ≠
      squareCell (f := homSum S S) (g := homSum S S)
        (Diffeomorph.refl (𝓡∂ (m + 1)) (S.sum S).carrier ∞) h' := by
  intro he
  let p : CollarDiffeo (S.sum S) (S.sum S) :=
    ⟨Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier,
      ⟨1, one_pos, fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x⟩,
      ⟨1, one_pos, fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x⟩⟩
  have hk := congrArg Iso.hom he
  rw [squareCell_eq _ h p fun _ => rfl, squareCell_eq _ h' (CollarDiffeo.refl (S.sum S))
    fun _ => rfl] at hk
  have hc := (Iso.cancel_iso_inv_right _ _ _).1 ((Iso.cancel_iso_hom_left _ _ _).1 hk)
  exact not_equiv_cylinder_swapCylinder S
    (Class.mk_eq_mk_iff.1 (hc.trans (Class.ofDiffeo_refl (S.sum S))).symm)

/-- The hypotheses of the failure hold, for a sphere of every dimension. -/
theorem exists_squareCell_exchange_ne (m : ℕ) :
    ∃ (X Y : CobBicat m) (f : X ⟶ Y) (e e' : CoreDiffeo f f)
      (h : BordismB.IsOver (Tight.refl X) (Tight.refl Y) e)
      (h' : BordismB.IsOver (Tight.refl X) (Tight.refl Y) e'),
      squareCell e h ≠ squareCell e' h' := by
  have : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty m).carrier)
  have : Nonempty (_root_.BordismB.sphere m).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier m
  exact ⟨_, _, _, _, _, _, _, squareCell_exchange_ne (_root_.BordismB.sphere m).forget
    ⟨1, one_pos, fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x,
      fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x⟩
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Between bordisms with the same ends the 2-morphism is, up to the unitors, the class of the
mapping cylinder of the diffeomorphism. -/
theorem squareCell_sameEnds {f g : X ⟶ Y} (p : CollarDiffeo f g)
    (h : BordismB.IsOver (Tight.refl X) (Tight.refl Y) (S := f) (T := g) p.toDiffeomorph) :
    (squareCell p.toDiffeomorph h).hom =
      (ρ_ f).hom ≫ (mapCyl p).hom ≫ (λ_ g).inv := by
  refine (squareCell_eq p.toDiffeomorph h p fun _ => rfl).trans ?_
  have h1 : outUnit (Tight.refl Y) f = ρ_ f := Iso.ext (relOut_refl (ρ_ f).hom)
  have h2 : inUnit (Tight.refl X) g = λ_ g := by
    refine Iso.ext ?_
    have hJ : companionCylinder (Tight.refl X) = Iso.refl (𝟙 X) :=
      (mapCyl_congr fun _ => rfl).trans (mapCyl_refl _)
    change (companionCylinder (Tight.refl X)).hom ▷ g ≫ (relIn (Tight.refl X)).map (λ_ g).hom = _
    rw [hJ, relIn_refl]
    exact (congrArg (· ≫ (λ_ g).hom) (id_whiskerRight _ _)).trans (Category.id_comp _)
  rw [h1, h2]
  rfl

/-- **Pasting**: squares over `φ, ψ` and over `φ', ψ'` paste, through the composites of the
bordisms of the diffeomorphisms, to the square of the composite diffeomorphism. -/
theorem squareCell_trans {φ : Tight X X'} {ψ : Tight Y Y'} {φ' : Tight X' Z} {ψ' : Tight Y' W}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {k : Z ⟶ W} (e : CoreDiffeo f g) (e' : CoreDiffeo g k)
    (h : BordismB.IsOver φ ψ e) (h' : BordismB.IsOver φ' ψ' e')
    (h'' : BordismB.IsOver (φ.trans φ') (ψ.trans ψ') (e.trans e')) :
    f ◁ (companionComp ψ ψ').hom ≫ (squareCell (f := f) (g := k) (e.trans e') h'').hom =
      (α_ _ _ _).inv ≫ (squareCell e h).hom ▷ companion ψ' ≫ (α_ _ _ _).hom ≫
        companion φ ◁ (squareCell e' h').hom ≫ (α_ _ _ _).inv ≫
          (companionComp φ φ').hom ▷ k :=
  (congrArg (fun t => f ◁ (companionComp ψ ψ').hom ≫ t) (congrArg Iso.hom
    (cell_squareDiffeo (isCellMap_of_isOver h'')
      (((squareDiffeo (isCellMap_of_isOver h)).relabelOut ψ').trans
        ((squareDiffeo (isCellMap_of_isOver h')).relabelIn φ)) fun x =>
      (squareDiffeo_apply (isCellMap_of_isOver h') _).trans
        (congrArg e' (squareDiffeo_apply (isCellMap_of_isOver h) x))))).trans
    (cell_trans _ _)

/-- Value at diffeomorphisms other than identities: a commuting square `χ ; ψ = φ ; χ'` gives a
diffeomorphism of the two cylinders, `(u, x) ↦ (u, φ x)`, whose 2-morphism is the composite of the
comparisons of `χ ; ψ` and of `φ ; χ'`. -/
theorem squareCell_companion {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight X Y} {χ' : Tight X' Y'}
    (hc : χ.trans ψ = φ.trans χ') :
    ∃ h : BordismB.IsOver φ ψ (S := companion χ) (T := companion χ') (cylinderCongrDiffeomorph φ),
      (squareCell (f := companion χ) (g := companion χ') (cylinderCongrDiffeomorph φ) h).hom =
        (companionComp χ ψ).hom ≫ eqToHom (congrArg companion hc) ≫ (companionComp φ χ').inv := by
  obtain ⟨e, he, h⟩ := isCellMap_collarDiffeo (f := companion χ) (g := companion χ') (φ := φ)
    (ψ := ψ) (companionSquare hc) fun _ => rfl
  have h₀ : BordismB.IsOver φ ψ (S := companion χ) (T := companion χ')
      (cylinderCongrDiffeomorph φ) :=
    (show e = cylinderCongrDiffeomorph φ from Diffeomorph.ext he) ▸ h
  exact ⟨h₀, (congrArg Iso.hom (cell_squareDiffeo (isCellMap_of_isOver h₀) (companionSquare hc)
    fun _ => rfl)).trans (cell_companion hc)⟩

/-! ### Oriented bordisms -/

open Oriented.CobBicat in
/-- The 2-morphism of an orientation-preserving diffeomorphism `e` of oriented bordisms, over
orientation-preserving diffeomorphisms of their ends (`Oriented.CobBicat.squareCell`), goes to the
2-morphism of `e` when the orientations are forgotten. -/
theorem forget_squareCell {X X' Y Y' : Oriented.CobBicat m} {φ : Oriented.CobBicat.Tight X X'}
    {ψ : Oriented.CobBicat.Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : Oriented.CobBicat.CoreDiffeo f g) (h : _root_.BordismB.IsOver φ.1 ψ.1 e) :
    (forget m).map₂ (Oriented.CobBicat.squareCell e h).hom =
      (squareCell (φ := forgetTight φ) (ψ := forgetTight ψ) (f := forgetHom f)
        (g := forgetHom g) e h.2).hom :=
  forgetHom₂_squareCell e h

end Unoriented.CobBicat.SquareCellSanity
