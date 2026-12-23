/-
Tests of the 2-morphisms given by oriented diffeomorphisms.
-/
import Canon.Bordism.SquareCell
import Canon.Bordism.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Oriented.Companions
import Canon.Lemmas.Bordism.Oriented.CylinderTwist
import Canon.Lemmas.Bordism.Oriented.SumCores
import Canon.Lemmas.Bordism.Oriented.TensorCompanions
import Canon.Lemmas.Bordism.Oriented.TightSum
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Tests of the 2-morphisms given by diffeomorphisms

The comparisons of the bordisms of diffeomorphisms with composites and disjoint unions are the
classes of the isomorphisms which respect segments, the evident ones among them, with unit and
associativity laws, and a turn around the circle changes them.  The 2-morphism of a
diffeomorphism of bordisms is that of every isomorphism with the same values; that of the
identity is the composite of the unitors, and neither that of the exchange of two spheres nor that
of a twist of the cylinder over the circle, which fixes both ends, agrees with it.
Squares paste, and a commuting square of diffeomorphisms gives the composite of the comparisons of
its two paths.
-/

namespace Oriented.CobBicat.SquareCellSanity

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism
open scoped ContDiff

variable {m : ℕ} {X X' Y Y' Z W : CobBicat m}

/-! ### Composites and disjoint unions -/

/-- The comparison with a composite is the class of every isomorphism which pushes the second
cylinder into the outgoing collar of the first and fixes the rest, read through the second
diffeomorphism. -/
theorem companionComp_eq (φ : Tight X Y) (ψ : Tight Y Z)
    (p : CollarDiffeo (glue (companion φ) (BordismB.cylinder Y.as)) (companion φ))
    (σ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
    (β : Set.Icc (0 : ℝ) 1 → EuclideanHalfSpace 1) (T : ℝ)
    (h₁ : ∀ c, p (glueR (companion φ) (cylinder Y.as) c) = BordismB.outCollar (companion φ)
      (β (cylinderDiffeomorph Y.as c).1, (cylinderDiffeomorph Y.as c).2))
    (h₂ : ∀ t y, p (glueL (companion φ) (cylinder Y.as)
        (BordismB.outCollar (companion φ) (t, y))) = BordismB.outCollar (companion φ) (σ t, y))
    (h₃ : ∀ w, w ∉ BordismB.outCollar (companion φ) '' {q | q.1.1 0 < T} →
      p (glueL (companion φ) (cylinder Y.as) w) = w) :
    (companionComp φ ψ).hom = Class.ofDiffeo (p.relabelOut ψ) := by
  obtain ⟨σ', β', h₁', h₂', h₃'⟩ :=
    exists_rightUnitDiffeo_form (M := X.as) (N := Y.as) (companion φ) one_pos
  rw [companionComp_hom]
  exact (Class.relabelOut_ofDiffeo _ ψ).symm.trans ((congrArg (fun η => Class.relabelOut η ψ)
    (Class.ofDiffeo_eq_of_squeezeOut
      (isGluing_glueL_glueR (companion φ) (BordismB.cylinder Y.as)).range_union
      (cylinderDiffeomorph Y.as).surjective _ _ h₁ h₂ h₃ h₁' h₂' h₃')).trans
      (Class.relabelOut_ofDiffeo p ψ))

/-- With an identity on either side it is the unitor. -/
theorem companionComp_refl (φ : Tight X Y) :
    (companionComp φ (Tight.refl Y)).hom = (ρ_ (companion φ)).hom ∧
      (companionComp (Tight.refl X) φ).hom = (λ_ (companion φ)).hom :=
  ⟨CobBicat.companionComp_refl_right φ, CobBicat.companionComp_refl_left φ⟩

/-- It is associative. -/
theorem companionComp_assoc (φ : Tight X Y) (ψ : Tight Y Z) (χ : Tight Z W) :
    (companionComp φ ψ).hom ▷ companion χ ≫ (companionComp (φ.trans ψ) χ).hom =
      (α_ _ _ _).hom ≫ companion φ ◁ (companionComp ψ χ).hom ≫
        (companionComp φ (ψ.trans χ)).hom :=
  CobBicat.companionComp_assoc φ ψ χ

/-- No choice is left: every isomorphism of the stacked cylinders with one cylinder which respects
the segments gives the comparison. -/
theorem companionComp_eq_of_segments (φ : Tight X Y) (ψ : Tight Y Z)
    (p : CollarDiffeo (glue (companion φ) (companion ψ)) (companion (φ.trans ψ)))
    (hp : IsCompanionComp φ ψ p) : (companionComp φ ψ).hom = Class.ofDiffeo p :=
  congrArg Iso.hom hp.companionComp_eq

/-- The squeeze of the second cylinder into the first respects the segments. -/
theorem isCompanionComp_of_squeeze (φ : Tight X Y) (ψ : Tight Y Z) :
    IsCompanionComp φ ψ ((rightUnitDiffeo (companion φ) 1 one_pos).relabelOut ψ) :=
  isCompanionComp_squeeze φ ψ

/-- The comparison with a disjoint union is the class of every isomorphism which keeps the
coordinate of the segment and the summand of each point. -/
theorem companionSum_eq (φ : Tight X X') (ψ : Tight Y Y')
    (p : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ)))
    (h₁ : ∀ c, p (Sum.inl c) = (cylinderDiffeomorph (ClosedOrientedManifold.sum X Y)).symm
      ((cylinderDiffeomorph X.as c).1, Sum.inl (cylinderDiffeomorph X.as c).2))
    (h₂ : ∀ c, p (Sum.inr c) = (cylinderDiffeomorph (ClosedOrientedManifold.sum X Y)).symm
      ((cylinderDiffeomorph Y.as c).1, Sum.inr (cylinderDiffeomorph Y.as c).2)) :
    (companionSum φ ψ).hom = Class.ofDiffeo p := by
  have e : p = companionSumDiffeo φ ψ := by
    refine CollarDiffeo.ext fun x => ?_
    rcases x with c | c
    · exact h₁ c
    · exact h₂ c
  rw [e]
  exact companionSum_hom φ ψ

/-- No choice is left: every isomorphism which respects the segments, however it reparametrises
them, gives the comparison. -/
theorem companionSum_eq_of_segments (φ : Tight X X') (ψ : Tight Y Y')
    (p : CollarDiffeo (homSum (companion φ) (companion ψ)) (companion (φ.sum ψ)))
    (hp : IsCompanionSum φ ψ p) : (companionSum φ ψ).hom = Class.ofDiffeo p :=
  congrArg Iso.hom hp.companionSum_eq

/-- Failure: over the circle and the empty manifold some isomorphism of the cylinders turns the
segments, and its class is not that of the comparison. -/
theorem exists_not_isCompanionSum :
    ∃ (X Y : CobBicat 1) (p : CollarDiffeo (homSum (companion (Tight.refl X))
        (companion (Tight.refl Y))) (companion ((Tight.refl X).sum (Tight.refl Y)))),
      ¬ IsCompanionSum (Tight.refl X) (Tight.refl Y) p ∧
        Class.ofDiffeo p ≠ (companionSum (Tight.refl X) (Tight.refl Y)).hom := by
  let C : CobBicat 1 := circle
  let E : CobBicat 1 := ClosedOrientedManifold.empty 1
  obtain ⟨τ, hτ⟩ := exists_collarDiffeo_circle_ne_id.2
  let s := companionSumDiffeo (Tight.refl C) (Tight.refl E)
  let t : CollarDiffeo (companion ((Tight.refl C).sum (Tight.refl E)))
      (BordismB.cylinder (ClosedOrientedManifold.sum C E)) :=
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun q _ => by
        rcases q with ⟨_, x | x⟩ <;> rfl⟩⟩
  have hne := ofDiffeo_trans_ne s (ofDiffeo_conj_ne t hτ)
  refine ⟨C, E, s.trans (t.trans (τ.trans t.symm)), fun h => hne ?_, ?_⟩
  · exact (isCompanionSum_companionSumDiffeo _ _).ofDiffeo_eq h
  · rw [companionSum_hom]
    exact hne

/-- For identities it is the comparison of the disjoint union of two identities with the
identity, by which `Oriented.CobBicat.tensor` is a homomorphism. -/
theorem companionSum_unit (X Y : CobBicat m)
    (q : CollarDiffeo (M := ClosedOrientedManifold.sum X Y) (N := ClosedOrientedManifold.sum X Y)
      (companion ((Tight.refl X).sum (Tight.refl Y)))
      (BordismB.cylinder (ClosedOrientedManifold.sum X Y)))
    (hq : ∀ x, q x = x) :
    Class.vcomp (companionSum (Tight.refl X) (Tight.refl Y)).hom (Class.ofDiffeo q) =
      (tensorMapId X Y).hom :=
  (congrArg (Class.vcomp · _) (companionSum_hom (Tight.refl X) (Tight.refl Y))).trans <|
  (Class.vcomp_ofDiffeo (companionSumDiffeo (Tight.refl X) (Tight.refl Y)) q).trans
    (Eq.trans (b := Class.ofDiffeo (cylinderSumIso X Y))
      (congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => (CollarDiffeo.trans_apply _ q x).trans
        ((hq _).trans rfl)))
      (tensorMapId_hom X Y).symm)

/-- It is compatible with the comparisons with composites. -/
theorem companionSum_companionComp {X'' Y'' : CobBicat m} (φ : Tight X X') (φ' : Tight X' X'')
    (ψ : Tight Y Y') (ψ' : Tight Y' Y'') :
    (tensorMapComp (companion φ) (companion φ') (companion ψ) (companion ψ')).hom ≫
        (companionSum φ ψ).hom ▷ homSum (companion φ') (companion ψ') ≫
        companion (φ.sum ψ) ◁ (companionSum φ' ψ').hom ≫
        (companionComp (φ.sum ψ) (φ'.sum ψ')).hom =
      Class.sum (companionComp φ φ').hom (companionComp ψ ψ').hom ≫
        (companionSum (φ.trans φ') (ψ.trans ψ')).hom ≫
        eqToHom (congrArg companion (Tight.sum_trans φ φ' ψ ψ')) :=
  CobBicat.companionSum_comp φ φ' ψ ψ'

/-! ### Diffeomorphisms of bordisms -/

/-- The 2-morphism is that of every isomorphism of the relabelled bordisms with the values of
the diffeomorphism. -/
theorem squareCell_eq {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : CoreDiffeo f g) (h : BordismB.IsOver φ.1 ψ.1 e)
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ))
    (hp : ∀ x, p x = e x) :
    (squareCell e h).hom =
      (outUnit ψ f).hom ≫ (mapCyl (X := X) (Y := Y') p).hom ≫ (inUnit φ g).inv :=
  congrArg Iso.hom (cell_squareDiffeo (isCellMap_of_isOver h) p hp)

/-- The 2-morphism of a diffeomorphism over diffeomorphisms of the ends is that of every
isomorphism of the relabelled bordisms with the same values. -/
theorem squareCell_eq_cell {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : CoreDiffeo f g) (h : BordismB.IsOver φ.1 ψ.1 e)
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)) (hp : ∀ x, p x = e x) :
    squareCell e h = cell φ ψ p :=
  cell_squareDiffeo (isCellMap_of_isOver h) p hp

/-- For the identity of a bordism it is the composite of the two unitors. -/
theorem cell_refl (f : X ⟶ Y) :
    cell (Tight.refl X) (Tight.refl Y) (f := f) (g := f) (CollarDiffeo.refl f) =
      ρ_ f ≪≫ (λ_ f).symm :=
  CobBicat.cell_refl f

open scoped Manifold in
/-- The 2-morphism of the identity of a bordism is the composite of the two unitors. -/
theorem squareCell_refl (f : X ⟶ Y)
    (h : BordismB.IsOver (Tight.refl X).1 (Tight.refl Y).1
      (Diffeomorph.refl (𝓡∂ (m + 1)) (BordismB.carrier f) ∞)) :
    squareCell (φ := Tight.refl X) (ψ := Tight.refl Y)
        (Diffeomorph.refl (𝓡∂ (m + 1)) (BordismB.carrier f) ∞) h = ρ_ f ≪≫ (λ_ f).symm :=
  (cell_squareDiffeo (φ := Tight.refl X) (ψ := Tight.refl Y) (isCellMap_of_isOver h)
    (CollarDiffeo.refl f) fun _ => rfl).trans (cell_refl f)

open scoped Manifold in
/-- Failure: the exchange of two copies of a closed manifold with a point does not give the
2-morphism of the identity. -/
theorem squareCell_exchange_ne {M N : ClosedOrientedManifold m} (S : BordismB M N)
    [IsEmpty M.carrier] [IsEmpty N.carrier] [Nonempty S.carrier]
    (h : BordismB.IsOver (Tight.refl (m := m) (M.sum M)).1 (Tight.refl (m := m) (N.sum N)).1
      (S := S.sum S) (T := S.sum S) (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier))
    (h' : BordismB.IsOver (Tight.refl (m := m) (M.sum M)).1 (Tight.refl (m := m) (N.sum N)).1
      (S := S.sum S) (T := S.sum S) (Diffeomorph.refl (𝓡∂ (m + 1)) (S.sum S).carrier ∞)) :
    squareCell (m := m) (X := CobBicat.of (M.sum M)) (Y := CobBicat.of (N.sum N))
        (X' := CobBicat.of (M.sum M)) (Y' := CobBicat.of (N.sum N))
        (φ := Tight.refl _) (ψ := Tight.refl _) (f := S.sum S) (g := S.sum S)
        (Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier) h ≠
      squareCell (m := m) (X := CobBicat.of (M.sum M)) (Y := CobBicat.of (N.sum N))
        (X' := CobBicat.of (M.sum M)) (Y' := CobBicat.of (N.sum N))
        (φ := Tight.refl _) (ψ := Tight.refl _) (f := S.sum S) (g := S.sum S)
        (Diffeomorph.refl (𝓡∂ (m + 1)) (S.sum S).carrier ∞) h' := by
  intro he
  let p : CollarDiffeo (S.sum S) (S.sum S) :=
    ⟨Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier,
      Manifold.Orientation.preserves_sumSwap _ _,
      ⟨1, one_pos, fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x⟩,
      ⟨1, one_pos, fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x⟩⟩
  have hk := congrArg Iso.hom he
  rw [squareCell_eq (X := CobBicat.of (M.sum M)) (Y := CobBicat.of (N.sum N)) (X' := CobBicat.of (M.sum M))
    (Y' := CobBicat.of (N.sum N)) _ h p fun _ => rfl,
    squareCell_eq (X := CobBicat.of (M.sum M)) (Y := CobBicat.of (N.sum N)) (X' := CobBicat.of (M.sum M))
    (Y' := CobBicat.of (N.sum N)) _ h' (CollarDiffeo.refl (S.sum S)) fun _ => rfl] at hk
  have hc := (Iso.cancel_iso_inv_right _ _ _).1 ((Iso.cancel_iso_hom_left _ _ _).1 hk)
  exact not_equiv_cylinder_swapCylinder S
    (Class.mk_eq_mk_iff.1 (hc.trans (Class.ofDiffeo_refl (S.sum S))).symm)

/-- The hypotheses of the failure hold, for a sphere of every dimension. -/
theorem exists_squareCell_exchange_ne (m : ℕ) :
    ∃ (X Y : CobBicat m) (f : X ⟶ Y) (e e' : CoreDiffeo f f)
      (h : BordismB.IsOver (Tight.refl X).1 (Tight.refl Y).1 e)
      (h' : BordismB.IsOver (Tight.refl X).1 (Tight.refl Y).1 e'),
      squareCell e h ≠ squareCell e' h' := by
  have : IsEmpty (ClosedOrientedManifold.empty m).carrier := inferInstanceAs (IsEmpty Empty)
  exact ⟨_, _, _, _, _, _, _, squareCell_exchange_ne (sphere m)
    ⟨Manifold.Orientation.preserves_sumSwap _ _, 1, one_pos,
      fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x,
      fun q _ => by rcases q.2 with x | x <;> exact isEmptyElim x⟩
    ⟨Manifold.Orientation.Preserves.id _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Two isomorphisms of relabelled bordisms give the same 2-morphism exactly when their mapping
cylinders have the same class: the squeezes of the two ends lose nothing. -/
theorem cell_eq_cell_iff (φ : Tight X X') (ψ : Tight Y Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (p q : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)) :
    cell φ ψ p = cell φ ψ q ↔ Class.ofDiffeo p = Class.ofDiffeo q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hk := congrArg Iso.hom h
    simp only [cell, Iso.trans_hom] at hk
    exact (Iso.cancel_iso_hom_right _ _ _).1 ((Iso.cancel_iso_hom_left _ _ _).1 hk)
  · simp only [cell]
    rw [show mapCyl (X := X) (Y := Y') p = mapCyl q from Iso.ext h]

/-- A twist of the cylinder over the circle fixes both boundary circles and the one component,
yet gives another 2-morphism than the identity of that cylinder. -/
theorem exists_cell_twist_ne :
    ∃ p q : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle),
      cell (X := CobBicat.of circle) (Y := CobBicat.of circle) (X' := CobBicat.of circle)
          (Y' := CobBicat.of circle) (Tight.refl _) (Tight.refl _)
          (f := BordismB.cylinder circle) (g := BordismB.cylinder circle) p ≠
        cell (X := CobBicat.of circle) (Y := CobBicat.of circle) (X' := CobBicat.of circle)
          (Y' := CobBicat.of circle) (Tight.refl _) (Tight.refl _)
          (f := BordismB.cylinder circle) (g := BordismB.cylinder circle) q := by
  obtain ⟨τ, hτ⟩ := exists_collarDiffeo_circle_ne_id.1
  exact ⟨τ, CollarDiffeo.refl _, fun h => hτ
    (((cell_eq_cell_iff _ _ _ _).1 h).trans (Class.ofDiffeo_refl _))⟩

/-- The twist is a diffeomorphism over the identities of both ends, and its 2-morphism differs
from that of the identity although both map every component to itself. -/
theorem exists_squareCell_twist_ne :
    ∃ (e e' : CoreDiffeo (X := CobBicat.of circle) (Y := CobBicat.of circle)
          (X' := CobBicat.of circle) (Y' := CobBicat.of circle)
          (BordismB.cylinder circle) (BordismB.cylinder circle))
      (h : BordismB.IsOver (Tight.refl (CobBicat.of circle)).1
        (Tight.refl (CobBicat.of circle)).1 e)
      (h' : BordismB.IsOver (Tight.refl (CobBicat.of circle)).1
        (Tight.refl (CobBicat.of circle)).1 e'),
      squareCell e h ≠ squareCell e' h' := by
  obtain ⟨p, q, hne⟩ := exists_cell_twist_ne
  obtain ⟨e, he, h⟩ := isCellMap_collarDiffeo (φ := Tight.refl (CobBicat.of circle))
    (ψ := Tight.refl (CobBicat.of circle)) (f := BordismB.cylinder circle)
    (g := BordismB.cylinder circle) p fun _ => rfl
  obtain ⟨e', he', h'⟩ := isCellMap_collarDiffeo (φ := Tight.refl (CobBicat.of circle))
    (ψ := Tight.refl (CobBicat.of circle)) (f := BordismB.cylinder circle)
    (g := BordismB.cylinder circle) q fun _ => rfl
  refine ⟨e, e', h, h', fun hs => hne ?_⟩
  rw [← squareCell_eq_cell e h p fun x => (he x).symm,
    ← squareCell_eq_cell e' h' q fun x => (he' x).symm, hs]

/-- Between bordisms with the same ends the 2-morphism is, up to the unitors, the class of the
mapping cylinder of the diffeomorphism. -/
theorem squareCell_sameEnds {f g : X ⟶ Y} (p : CollarDiffeo (M := X.as) (N := Y.as) f g)
    (h : BordismB.IsOver (Tight.refl X).1 (Tight.refl Y).1 (S := f) (T := g) p.toDiffeomorph) :
    (squareCell (φ := Tight.refl X) (ψ := Tight.refl Y) p.toDiffeomorph h).hom =
      (ρ_ f).hom ≫ (mapCyl p).hom ≫ (λ_ g).inv := by
  refine (squareCell_eq p.toDiffeomorph h p fun _ => rfl).trans ?_
  have h1 : outUnit (Tight.refl Y) f = ρ_ f :=
    Iso.ext ((outUnit_hom _ _).trans (relOut_refl (ρ_ f).hom))
  have h2 : inUnit (Tight.refl X) g = λ_ g := by
    refine Iso.ext ?_
    have hJ : companionCylinder (Tight.refl X) = Iso.refl (𝟙 X) :=
      (mapCyl_congr fun _ => rfl).trans (mapCyl_refl _)
    rw [inUnit_hom]
    change (companionCylinder (Tight.refl X)).hom ▷ g ≫ (relIn (Tight.refl X)).map (λ_ g).hom = _
    rw [hJ, relIn_refl]
    exact (congrArg (· ≫ (λ_ g).hom) (id_whiskerRight _ _)).trans (Category.id_comp _)
  exact congrArg₂ (fun a b => a ≫ (mapCyl p).hom ≫ b) (congrArg Iso.hom h1) (congrArg Iso.inv h2)

/-- **Pasting**: squares over `φ, ψ` and over `φ', ψ'` paste, through the composites of the
bordisms of the diffeomorphisms, to the square of the composite diffeomorphism. -/
theorem squareCell_trans {φ : Tight X X'} {ψ : Tight Y Y'} {φ' : Tight X' Z} {ψ' : Tight Y' W}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {k : Z ⟶ W} (e : CoreDiffeo f g) (e' : CoreDiffeo g k)
    (h : BordismB.IsOver φ.1 ψ.1 e) (h' : BordismB.IsOver φ'.1 ψ'.1 e')
    (h'' : BordismB.IsOver (φ.trans φ').1 (ψ.trans ψ').1 (e.trans e')) :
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

open scoped Manifold in
/-- Value at diffeomorphisms other than identities: a commuting square `χ ; ψ = φ ; χ'` gives a
diffeomorphism of the two cylinders, `(u, x) ↦ (u, φ x)`, whose 2-morphism is the composite of the
comparisons of `χ ; ψ` and of `φ ; χ'`. -/
theorem squareCell_companion {φ : Tight X X'} {ψ : Tight Y Y'} {χ : Tight X Y} {χ' : Tight X' Y'}
    (hc : χ.trans ψ = φ.trans χ') :
    ∃ h : BordismB.IsOver φ.1 ψ.1 (S := companion χ) (T := companion χ')
        (cylinderCongrDiffeomorph φ.1),
      (squareCell (f := companion χ) (g := companion χ') (cylinderCongrDiffeomorph φ.1) h).hom =
        (companionComp χ ψ).hom ≫ eqToHom (congrArg companion hc) ≫ (companionComp φ χ').inv := by
  obtain ⟨e, he, h⟩ := isCellMap_collarDiffeo (f := companion χ) (g := companion χ') (φ := φ)
    (ψ := ψ) (companionSquare hc) fun _ => rfl
  have h₀ : BordismB.IsOver φ.1 ψ.1 (S := companion χ) (T := companion χ')
      (cylinderCongrDiffeomorph φ.1) :=
    (show e = cylinderCongrDiffeomorph φ.1 from Diffeomorph.ext he) ▸ h
  exact ⟨h₀, (congrArg Iso.hom (cell_squareDiffeo (isCellMap_of_isOver h₀) (companionSquare hc)
    fun _ => rfl)).trans (cell_companion hc)⟩

/-- **The equations of Definition 3.15.**  Let `β` be the square from the identity of `X` to
`companion φ` over `𝟙` and `φ`, and `α` that from `companion φ` to the identity of `Y` over `φ`
and `𝟙`, both given by the cylinders.  Pasted one after the other they give the square of `φ`
between the identities, `λ ≫ ρ⁻¹`; pasted side by side they give the canonical isomorphism of the
two composites of `companion φ` with identities. -/
theorem companion_equations (φ : Tight X Y) :
    ∃ (hβ : BordismB.IsOver (Tight.refl X).1 φ.1 (S := companion (Tight.refl X))
        (T := companion φ) (cylinderCongrDiffeomorph (Tight.refl X).1))
      (hα : BordismB.IsOver φ.1 (Tight.refl Y).1 (S := companion φ)
        (T := companion (Tight.refl Y)) (cylinderCongrDiffeomorph φ.1)),
      ((α_ _ _ _).inv ≫
          (squareCell (f := companion (Tight.refl X)) (g := companion φ)
            (cylinderCongrDiffeomorph (Tight.refl X).1) hβ).hom ▷ companion (Tight.refl Y) ≫
          (α_ _ _ _).hom ≫ companion (Tight.refl X) ◁
            (squareCell (f := companion φ) (g := companion (Tight.refl Y))
              (cylinderCongrDiffeomorph φ.1) hα).hom ≫
          (α_ _ _ _).inv ≫ (companionComp (Tight.refl X) φ).hom ▷ companion (Tight.refl Y) =
        (𝟙 X ◁ (companionComp φ (Tight.refl Y)).hom ≫ (λ_ (companion φ)).hom ≫
          (ρ_ (companion φ)).inv :)) ∧
      ((α_ _ _ _).hom ≫ companion (Tight.refl X) ◁
          (squareCell (f := companion φ) (g := companion (Tight.refl Y))
            (cylinderCongrDiffeomorph φ.1) hα).hom ≫
          (α_ _ _ _).inv ≫
          (squareCell (f := companion (Tight.refl X)) (g := companion φ)
            (cylinderCongrDiffeomorph (Tight.refl X).1) hβ).hom ▷ companion (Tight.refl Y) ≫
          (α_ _ _ _).hom =
        ((ρ_ (𝟙 X ≫ companion φ)).hom ≫ (λ_ (companion φ)).hom ≫ (ρ_ (companion φ)).inv ≫
          (λ_ (companion φ ≫ 𝟙 Y)).inv :)) := by
  obtain ⟨hβ, eβ⟩ := squareCell_companion (φ := Tight.refl X) (ψ := φ) (χ := Tight.refl X)
    (χ' := φ) rfl
  obtain ⟨hα, eα⟩ := squareCell_companion (φ := φ) (ψ := Tight.refl Y) (χ := φ)
    (χ' := Tight.refl Y) rfl
  rw [eqToHom_refl, Category.id_comp, Iso.hom_inv_id] at eβ eα
  refine ⟨hβ, hα, ?_, ?_⟩
  · rw [eβ, eα, companionComp_refl_left φ, companionComp_refl_right φ]
    show _ ≫ 𝟙 (𝟙 X ≫ companion φ) ▷ 𝟙 Y ≫ _ ≫ 𝟙 X ◁ 𝟙 (companion φ ≫ 𝟙 Y) ≫ _ ≫
      (λ_ (companion φ)).hom ▷ 𝟙 Y = _
    bicategory
  · rw [eβ, eα]
    show _ ≫ 𝟙 X ◁ 𝟙 (companion φ ≫ 𝟙 Y) ≫ _ ≫ 𝟙 (𝟙 X ≫ companion φ) ▷ 𝟙 Y ≫ _ = _
    bicategory

/-- Squares glued along a common side give the composite of their 2-morphisms, whiskered on the
two sides. -/
theorem squareCell_glue {φ : Tight X X'} {ψ : Tight Y Y'}
    {χ : Tight Z W} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ W} (e : CoreDiffeo f f')
    (e' : CoreDiffeo g g') (e'' : CoreDiffeo (f ≫ g) (f' ≫ g'))
    (h : BordismB.IsOver φ.1 ψ.1 e) (h' : BordismB.IsOver ψ.1 χ.1 e')
    (h'' : BordismB.IsOver φ.1 χ.1 e'') (hl : ∀ w, e'' (glueL f g w) = glueL f' g' (e w))
    (hr : ∀ w, e'' (glueR f g w) = glueR f' g' (e' w)) :
    (squareCell e'' h'').hom =
      (α_ _ _ _).hom ≫ f ◁ (squareCell e' h').hom ≫ (α_ _ _ _).inv ≫
        (squareCell e h).hom ▷ g' ≫ (α_ _ _ _).hom :=
  (congrArg Iso.hom (cell_squareDiffeo (isCellMap_of_isOver h'')
    (glueSquare (squareDiffeo (isCellMap_of_isOver h)) (squareDiffeo (isCellMap_of_isOver h')))
    fun x => by
      rcases glue_cases f g x with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ((glueSquare_glueL _ _ w).trans (congrArg _ (squareDiffeo_apply _ w))).trans
          (hl w).symm
      · exact ((glueSquare_glueR _ _ w).trans (congrArg _ (squareDiffeo_apply _ w))).trans
          (hr w).symm)).trans (cell_glue _ _)

/-- The comparison with a disjoint union is compatible with the symmetry: it carries the square
of the exchange of two cylinders to the composite of the comparisons of
`φ.sum ψ` followed by the exchange and of the exchange followed by `ψ.sum φ`. -/
theorem companionSum_sumComm (φ : Tight X X') (ψ : Tight Y Y') :
    ∃ (hc : (φ.sum ψ).trans (Tight.sumComm X' Y') = (Tight.sumComm X Y).trans (ψ.sum φ))
      (hs : BordismB.IsOver (Tight.sumComm X Y).1 (Tight.sumComm X' Y').1
        (S := homSum (companion φ) (companion ψ)) (T := homSum (companion ψ) (companion φ))
        (sumCommBordism (companion φ) (companion ψ))),
      Bicategory.whiskerRight (B := CobBicat m) (a := CobBicat.sum X Y) (companionSum φ ψ).hom
          (companion (Tight.sumComm X' Y')) ≫
          (companionComp (X := CobBicat.sum X Y) (Y := CobBicat.sum X' Y')
            (Z := CobBicat.sum Y' X') (φ.sum ψ) (Tight.sumComm X' Y')).hom ≫
          eqToHom (congrArg (companion (X := CobBicat.sum X Y) (Y := CobBicat.sum Y' X')) hc) ≫
          (companionComp (X := CobBicat.sum X Y) (Y := CobBicat.sum Y X)
            (Z := CobBicat.sum Y' X') (Tight.sumComm X Y) (ψ.sum φ)).inv =
        (squareCell (X := CobBicat.sum X Y) (X' := CobBicat.sum Y X) (Y := CobBicat.sum X' Y')
            (Y' := CobBicat.sum Y' X') (φ := Tight.sumComm X Y) (ψ := Tight.sumComm X' Y')
            (f := homSum (companion φ) (companion ψ)) (g := homSum (companion ψ) (companion φ))
            (sumCommBordism (companion φ) (companion ψ)) hs).hom ≫
          companion (Tight.sumComm X Y) ◁ (companionSum ψ φ).hom := by
  have hc : (φ.sum ψ).trans (Tight.sumComm X' Y') = (Tight.sumComm X Y).trans (ψ.sum φ) :=
    ClosedOrientedManifold.OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl
  -- a square between bordisms of diffeomorphisms, for objects which are not yet disjoint unions
  have key : ∀ {A A' B B' : CobBicat m} {φ : Tight A A'} {ψ : Tight B B'} {χ : Tight A B}
      {χ' : Tight A' B'} {f : A ⟶ B} {g : A' ⟶ B'} (hc : χ.trans ψ = φ.trans χ')
      (a : CollarDiffeo f (companion χ)) (b : CollarDiffeo g (companion χ'))
      (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)),
      (∀ x, cylinderCongrDiffeomorph φ.1 (a x) = b (p x)) →
      (mapCyl a).hom ▷ companion ψ ≫ (companionComp χ ψ).hom ≫
          eqToHom (congrArg companion hc) ≫ (companionComp φ χ').inv =
        (cell φ ψ p).hom ≫ companion φ ◁ (mapCyl b).hom := by
    intro A A' B B' φ ψ χ χ' f g hc a b p hx
    rw [← cell_companion hc]
    refine cell_natural φ ψ (f₂ := companion χ) (g₂ := companion χ') p (companionSquare hc) _ _ ?_
    refine ((congrArg (fun t => t ≫ _) (relOut_mapCyl ψ a)).trans (mapCyl_trans_hom _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg (fun t => _ ≫ t) (relIn_mapCyl φ b)).trans
      (mapCyl_trans_hom _ _)).symm
    exact congrArg Iso.hom (mapCyl_congr hx)
  simp only [companionSum_eq_mapCyl]
  refine ⟨hc, isOver_sumCommBordism _ _, key (A := CobBicat.sum X Y) (A' := CobBicat.sum Y X)
    (B := CobBicat.sum X' Y') (B' := CobBicat.sum Y' X') hc (companionSumDiffeo φ ψ)
    (companionSumDiffeo ψ φ) _ fun x => ?_⟩
  refine Eq.trans ?_ (congrArg (companionSumDiffeo ψ φ) (squareDiffeo_apply _ x)).symm
  rcases x with c | c <;> rfl

end Oriented.CobBicat.SquareCellSanity
