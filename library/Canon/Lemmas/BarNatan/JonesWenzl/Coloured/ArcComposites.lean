/-
Composites of the operations of arc diagrams with one and with two holes.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StraightStrands
import Canon.Lemmas.BarNatan.PlanarRadial

/-!
# Composites of diagrams with one and with two holes

A composite of operations of arc diagrams is the operation of the composite diagram.  Here this
is stated for the shapes used with partial closures of tangles: one hole into one hole, two holes
into one, and one hole into each of two.  The composite diagram is recognised from one pair of
points on a common curve for each of its arcs.

## Main results

* `BarNatan.ArcDiagram.joinEnd_pair_of_rel`: arcs of a composite diagram, one at a time.
* `BarNatan.oneHoleCompIso`, `BarNatan.twoOneCompIso`, `BarNatan.twoOneSwapIso`,
  `BarNatan.oneTwoCompIso`: the natural isomorphisms.
* `BarNatan.stackBifunctorIso`: stacking as the operation of a diagram with two holes.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

section Join

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} {ks' : ι' → ℕ}
  {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- Renaming the holes is injective on marked points. -/
theorem joinEnd_injective (e : (Σ i, κ i) ≃ ι')
    (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c) :
    Function.Injective (joinEnd (k := k) e h) := by
  rintro (q | ⟨i, p⟩) (q' | ⟨i', p'⟩) he <;> simp only [joinEnd, Sum.map_inl, Sum.map_inr] at he
  · exact congrArg Sum.inl (Sum.inl_injective he)
  · exact absurd he Sum.inl_ne_inr
  · exact absurd he Sum.inr_ne_inl
  · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (Sum.inr_injective he)
    obtain rfl := e.injective h₁
    exact congrArg Sum.inr (congrArg (Sigma.mk i) (Fin.cast_injective _ (eq_of_heq h₂)))

/-- A diagram has the arcs of a substitution when for each point one arc at it joins two points
on one curve of the substitution. -/
theorem joinEnd_pair_of_rel {e : (Σ i, κ i) ≃ ι'}
    {h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c} {T : ArcDiagram ι' ks' k}
    (hrel : ∀ x, ∃ y z, (x = y ∨ x = z) ∧ SubstRel D E (substIncl y) (substIncl z) ∧
      T.pair (joinEnd e h y) = joinEnd e h z) :
    ∀ x, T.pair (joinEnd e h x) = joinEnd e h ((D.subst E).pair x) := by
  intro x
  obtain ⟨y, z, hx, hr, hT⟩ := hrel x
  have hne : y ≠ z := by
    rintro rfl
    exact T.pair_ne (joinEnd e h y) hT
  rcases hx with rfl | rfl
  · rw [hT, subst_pair_eq_of_rel hne hr]
  · rw [← hT, T.pair_pair, subst_pair_eq_of_rel hne.symm hr.symm]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- Renaming the holes reaches every marked point. -/
theorem joinEnd_surjective (e : (Σ i, κ i) ≃ ι')
    (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c) :
    Function.Surjective (joinEnd (k := k) e h) := by
  intro w
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  refine ⟨reindexEndSymm e w, ?_⟩
  have hj : ∀ y : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k,
      joinEnd e h y = reindexEnd e y := fun _ => rfl
  rw [hj, reindexEnd_reindexEndSymm]

variable (D E) in
/-- Two marked points of a composite diagram come from points on one curve. -/
def JoinRel (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c)
    (w w' : ArcEnd ι' ks' k) : Prop :=
  ∀ y z, joinEnd e h y = w → joinEnd e h z = w' → SubstRel D E (substIncl y) (substIncl z)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The images of two points on one curve are so related. -/
theorem JoinRel.of {e : (Σ i, κ i) ≃ ι'} {h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c}
    (y z : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k)
    (hr : SubstRel D E (substIncl y) (substIncl z)) :
    JoinRel D E e h (joinEnd e h y) (joinEnd e h z) := fun y' z' hy hz => by
  rwa [joinEnd_injective e h hy, joinEnd_injective e h hz]

/-- A diagram has the arcs of a substitution when it has enough arcs between related points. -/
theorem joinEnd_pair_of_joinRel {e : (Σ i, κ i) ≃ ι'}
    {h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c} {T : ArcDiagram ι' ks' k}
    (hrel : ∀ w, ∃ w₁ w₂, (w = w₁ ∨ w = w₂) ∧ JoinRel D E e h w₁ w₂ ∧ T.pair w₁ = w₂) :
    ∀ x, T.pair (joinEnd e h x) = joinEnd e h ((D.subst E).pair x) :=
  joinEnd_pair_of_rel fun x => by
    obtain ⟨w₁, w₂, hx, hr, hT⟩ := hrel (joinEnd e h x)
    obtain ⟨y, rfl⟩ := joinEnd_surjective e h w₁
    obtain ⟨z, rfl⟩ := joinEnd_surjective e h w₂
    exact ⟨y, z, hx.imp (fun q => joinEnd_injective e h q) (fun q => joinEnd_injective e h q),
      hr y z rfl rfl, hT⟩

variable [Fintype ι'] [DecidableEq ι']

/-- A diagram with the arcs and circles of a drawable composite can be drawn. -/
theorem IsDrawable.of_joinEnd (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ∀ c, ls (e.symm c).1 (e.symm c).2 = ks' c)
    (T : ArcDiagram ι' ks' k)
    (hp : ∀ x, T.pair (joinEnd e h x) = joinEnd e h ((D.subst E).pair x))
    (hl : T.loops = (D.subst E).loops) : T.IsDrawable := by
  obtain rfl : (fun c => ls (e.symm c).1 (e.symm c).2) = ks' := funext h
  obtain rfl : (D.subst E).reindex e = T := eq_of_pair_eq (fun x => by
    have hx := hp (reindexEndSymm e x)
    have hj : ∀ y : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k,
        joinEnd e h y = reindexEnd e y := fun _ => rfl
    rw [hj, reindexEnd_reindexEndSymm, hj] at hx
    exact hx.symm) hl.symm
  exact (hD.subst hE).reindex e

end Join

end ArcDiagram

variable {R : Type} [CommRing R] {u v w m m' k : ℕ}

/-! ### Two holes as a functor of a pair -/

variable (R u v) in
/-- Two shifted smoothings as the contents of two holes. -/
noncomputable def pairFamily :
    ShiftedDotted R u × ShiftedDotted R v ⥤ ∀ c, ShiftedDotted R (![u, v] c) :=
  Functor.pi' fun c => match c with
    | ⟨0, _⟩ => CategoryTheory.Prod.fst _ _
    | ⟨1, _⟩ => CategoryTheory.Prod.snd _ _

/-- Placing shifted smoothings into the two holes of a diagram. -/
noncomputable def twoHoleOp (T : ArcDiagram (Fin 2) ![u, v] k) (hT : T.IsDrawable) :
    ShiftedDotted R u × ShiftedDotted R v ⥤ ShiftedDotted R k :=
  pairFamily R u v ⋙ T.shiftedDotOp hT

variable (R) in
/-- Stacking as a functor of the pair of the two factors. -/
noncomputable def stackBifunctor (a b c : ℕ) :
    ShiftedDotted R (b + c) × ShiftedDotted R (a + b) ⥤ ShiftedDotted R (a + c) where
  obj X := stackObj X.1 X.2
  map f := stackMap f.1 f.2
  map_id X := stackMap_id X.1 X.2
  map_comp f g := (stackMap_comp f.1 g.1 f.2 g.2).symm

variable (R) in
/-- Stacking is the operation of the stacking diagram. -/
noncomputable def stackBifunctorIso (a b c : ℕ) :
    twoHoleOp (R := R) (stackArcs a b c) (isDrawable_stackArcs a b c) ≅ stackBifunctor R a b c :=
  NatIso.ofComponents
    (fun X => (stackOp a b c R).mapIso (Pi.isoMk fun i => match i with
      | ⟨0, _⟩ => Iso.refl X.1
      | ⟨1, _⟩ => Iso.refl X.2))
    fun {X Y} f => by
      refine ((stackOp a b c R).map_comp _ _).symm.trans (Eq.trans (congrArg _
        (stackSlots_hom_ext ?_ ?_)) ((stackOp a b c R).map_comp _ _))
      · exact (Category.comp_id f.1).trans (Category.id_comp f.1).symm
      · exact (Category.comp_id f.2).trans (Category.id_comp f.2).symm

/-! ### The shapes of composites -/

/-- The one hole of a diagram with one hole in the one hole of another. -/
def oneSlot : (Σ _ : Fin 1, Fin 1) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨0, 0⟩
  left_inv := by decide
  right_inv := by decide

/-- The holes of a diagram with two holes in the one hole of another. -/
def innerSlot : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 where
  toFun x := x.2
  invFun c := ⟨0, c⟩
  left_inv := by decide
  right_inv := by decide

/-- The same holes in the other order. -/
def innerSlotSwap : (Σ _ : Fin 1, Fin 2) ≃ Fin 2 where
  toFun x := x.2.rev
  invFun c := ⟨0, c.rev⟩
  left_inv := by decide
  right_inv := by decide

/-- The holes of two diagrams with one hole in the holes of a diagram with two. -/
def outerSlot : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 where
  toFun x := x.1
  invFun c := ⟨c, 0⟩
  left_inv := by decide
  right_inv := by decide

/-- The swapped holes have the swapped sizes. -/
theorem innerSlotSwap_sizes (u v : ℕ) : ∀ c, ![u, v] (innerSlotSwap.symm c).2 = ![v, u] c
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The marked points of one hole in one hole, in the composite. -/
abbrev oneJoin (x : ArcEnd (Σ _ : Fin 1, Fin 1) (fun _ => u) k) :
    ArcEnd (Fin 1) (fun _ => u) k :=
  ArcDiagram.joinEnd (ls := fun _ (_ : Fin 1) => u) oneSlot (fun _ => rfl) x

/-- The marked points of two holes in one, in the composite. -/
abbrev innerJoin (x : ArcEnd (Σ _ : Fin 1, Fin 2) (fun x => ![u, v] x.2) k) :
    ArcEnd (Fin 2) ![u, v] k :=
  ArcDiagram.joinEnd (ls := fun (_ : Fin 1) j => ![u, v] j) innerSlot (fun _ => rfl) x

/-- The marked points of two holes in one, in the composite with the holes exchanged. -/
abbrev innerSwapJoin (x : ArcEnd (Σ _ : Fin 1, Fin 2) (fun x => ![u, v] x.2) k) :
    ArcEnd (Fin 2) ![v, u] k :=
  ArcDiagram.joinEnd (ls := fun (_ : Fin 1) j => ![u, v] j) innerSlotSwap
    (innerSlotSwap_sizes u v) x

/-- The marked points of one hole in each of two, in the composite. -/
abbrev outerJoin (x : ArcEnd (Σ _ : Fin 2, Fin 1) (fun x => ![u, v] x.1) k) :
    ArcEnd (Fin 2) ![u, v] k :=
  ArcDiagram.joinEnd (ls := fun i (_ : Fin 1) => ![u, v] i) outerSlot (fun _ => rfl) x

section Related

open ArcDiagram

/-- Points on one curve of two holes in one give related points. -/
theorem innerJoinRel {D : ArcDiagram (Fin 1) (fun _ => m) k}
    {E : Fin 1 → ArcDiagram (Fin 2) ![u, v] m}
    (y z : ArcEnd (Σ _ : Fin 1, Fin 2) (fun x => ![u, v] x.2) k)
    (hr : SubstRel D E (substIncl y) (substIncl z)) :
    JoinRel D E innerSlot (fun _ => rfl) (innerJoin y) (innerJoin z) :=
  JoinRel.of (ls := fun (_ : Fin 1) j => ![u, v] j) y z hr

/-- Points on one curve of two holes in one, the holes exchanged, give related points. -/
theorem innerSwapJoinRel {D : ArcDiagram (Fin 1) (fun _ => m) k}
    {E : Fin 1 → ArcDiagram (Fin 2) ![u, v] m}
    (y z : ArcEnd (Σ _ : Fin 1, Fin 2) (fun x => ![u, v] x.2) k)
    (hr : SubstRel D E (substIncl y) (substIncl z)) :
    JoinRel D E innerSlotSwap (innerSlotSwap_sizes u v) (innerSwapJoin y) (innerSwapJoin z) :=
  JoinRel.of (ls := fun (_ : Fin 1) j => ![u, v] j) y z hr

/-- Points on one curve of one hole in each of two give related points. -/
theorem outerJoinRel {D : ArcDiagram (Fin 2) ![m, m'] k}
    {E : ∀ i : Fin 2, ArcDiagram (Fin 1) (fun _ => ![u, v] i) (![m, m'] i)}
    (y z : ArcEnd (Σ _ : Fin 2, Fin 1) (fun x => ![u, v] x.1) k)
    (hr : SubstRel D E (substIncl y) (substIncl z)) :
    JoinRel D E outerSlot (fun _ => rfl) (outerJoin y) (outerJoin z) :=
  JoinRel.of (ls := fun i (_ : Fin 1) => ![u, v] i) y z hr

end Related

/-- The two diagrams placed into the two holes of a diagram. -/
def pairParts (P : ArcDiagram (Fin 1) (fun _ => u) m) (Q : ArcDiagram (Fin 1) (fun _ => v) m') :
    ∀ i : Fin 2, ArcDiagram (Fin 1) (fun _ => ![u, v] i) (![m, m'] i)
  | ⟨0, _⟩ => P
  | ⟨1, _⟩ => Q

/-- The two diagrams can be drawn. -/
theorem isDrawable_pairParts {P : ArcDiagram (Fin 1) (fun _ => u) m}
    {Q : ArcDiagram (Fin 1) (fun _ => v) m'} (hP : P.IsDrawable) (hQ : Q.IsDrawable) :
    ∀ i, (pairParts P Q i).IsDrawable
  | ⟨0, _⟩ => hP
  | ⟨1, _⟩ => hQ

section One

variable {P : ArcDiagram (Fin 1) (fun _ => u) m} {D : ArcDiagram (Fin 1) (fun _ => m) k}
  {T : ArcDiagram (Fin 1) (fun _ => u) k}

/-- **One hole in one hole.** -/
noncomputable def oneHoleCompIso (hP : P.IsDrawable) (hD : D.IsDrawable) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (oneJoin x) = oneJoin ((D.subst fun _ => P).pair x))
    (hl : T.loops = (D.subst fun _ => P).loops) :
    oneHoleOp (R := R) P hP ⋙ oneHoleOp D hD ≅ oneHoleOp T hT :=
  NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Functor.isoWhiskerLeft
      (Functor.pi' fun _ : Σ _ : Fin 1, Fin 1 => 𝟭 (ShiftedDotted R u))
      (ArcDiagram.shiftedDotOpComposeIso R (ls := fun _ (_ : Fin 1) => u) D hD (fun _ => P)
        (fun _ => hP) oneSlot (fun _ => rfl) T hT hp hl) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end One

section TwoOne

variable {E : ArcDiagram (Fin 2) ![u, v] m} {D : ArcDiagram (Fin 1) (fun _ => m) k}

/-- The contents of two holes in one hole. -/
noncomputable def innerFamily :
    ShiftedDotted R u × ShiftedDotted R v ⥤
      ∀ x : Σ _ : Fin 1, Fin 2, ShiftedDotted R (![u, v] x.2) :=
  Functor.pi' fun x => pairFamily R u v ⋙ Pi.eval _ x.2

/-- **Two holes in one hole.** -/
noncomputable def twoOneCompIso {T : ArcDiagram (Fin 2) ![u, v] k} (hE : E.IsDrawable)
    (hD : D.IsDrawable) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (innerJoin x) = innerJoin ((D.subst fun _ => E).pair x))
    (hl : T.loops = (D.subst fun _ => E).loops) :
    twoHoleOp (R := R) E hE ⋙ oneHoleOp D hD ≅ twoHoleOp T hT :=
  NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Functor.isoWhiskerLeft innerFamily
      (ArcDiagram.shiftedDotOpComposeIso R (ls := fun (_ : Fin 1) j => ![u, v] j) D hD (fun _ => E)
        (fun _ => hE) innerSlot (fun _ => rfl) T hT hp hl) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Two holes in one hole**, the holes exchanged. -/
noncomputable def twoOneSwapIso {T : ArcDiagram (Fin 2) ![v, u] k} (hE : E.IsDrawable)
    (hD : D.IsDrawable) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (innerSwapJoin x) = innerSwapJoin ((D.subst fun _ => E).pair x))
    (hl : T.loops = (D.subst fun _ => E).loops) :
    twoHoleOp (R := R) E hE ⋙ oneHoleOp D hD ≅
      CategoryTheory.Prod.swap _ _ ⋙ twoHoleOp T hT :=
  NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Functor.isoWhiskerLeft innerFamily
      (ArcDiagram.shiftedDotOpComposeIso R (ls := fun (_ : Fin 1) j => ![u, v] j) D hD (fun _ => E)
        (fun _ => hE) innerSlotSwap (innerSlotSwap_sizes u v) T hT hp hl) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents
      (fun X => Pi.isoMk fun c => match c with
        | ⟨0, _⟩ => Iso.refl X.2
        | ⟨1, _⟩ => Iso.refl X.1)
      (fun f => funext fun c => match c with
        | ⟨0, _⟩ => (Category.comp_id f.2).trans (Category.id_comp f.2).symm
        | ⟨1, _⟩ => (Category.comp_id f.1).trans (Category.id_comp f.1).symm) :
      innerFamily ⋙ Functor.pi' (fun c =>
          Pi.eval (fun x : Σ _ : Fin 1, Fin 2 => ShiftedDotted R (![u, v] x.2))
              (innerSlotSwap.symm c) ⋙
            ShiftedDotted.castShift R (innerSlotSwap_sizes u v c)) ≅
        CategoryTheory.Prod.swap _ _ ⋙ pairFamily R v u) _ ≪≫
    Functor.associator _ _ _

end TwoOne

section OneTwo

variable {P : ArcDiagram (Fin 1) (fun _ => u) m} {Q : ArcDiagram (Fin 1) (fun _ => v) m'}
  {D : ArcDiagram (Fin 2) ![m, m'] k} {T : ArcDiagram (Fin 2) ![u, v] k}

/-- **One hole in each of two holes.** -/
noncomputable def oneTwoCompIso (hP : P.IsDrawable) (hQ : Q.IsDrawable) (hD : D.IsDrawable)
    (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (outerJoin x) = outerJoin ((D.subst (pairParts P Q)).pair x))
    (hl : T.loops = (D.subst (pairParts P Q)).loops) :
    (oneHoleOp (R := R) P hP).prod (oneHoleOp (R := R) Q hQ) ⋙ twoHoleOp D hD ≅ twoHoleOp T hT :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents
      (fun _ => Pi.isoMk fun i => match i with
        | ⟨0, _⟩ => Iso.refl _
        | ⟨1, _⟩ => Iso.refl _)
      (fun f => funext fun i => match i with
        | ⟨0, _⟩ => (Category.comp_id ((oneHoleOp (R := R) P hP).map f.1)).trans
            (Category.id_comp ((oneHoleOp (R := R) P hP).map f.1)).symm
        | ⟨1, _⟩ => (Category.comp_id ((oneHoleOp (R := R) Q hQ).map f.2)).trans
            (Category.id_comp ((oneHoleOp (R := R) Q hQ).map f.2)).symm) :
      (oneHoleOp (R := R) P hP).prod (oneHoleOp (R := R) Q hQ) ⋙ pairFamily R m m' ≅
        Functor.pi' fun i => Functor.pi' (fun _ : Fin 1 => pairFamily R u v ⋙ Pi.eval _ i) ⋙
          (pairParts P Q i).shiftedDotOp (isDrawable_pairParts hP hQ i)) _ ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Functor.isoWhiskerLeft
      (Functor.pi' fun x : Σ _ : Fin 2, Fin 1 => pairFamily R u v ⋙ Pi.eval _ x.1)
      (ArcDiagram.shiftedDotOpComposeIso R (ls := fun i (_ : Fin 1) => ![u, v] i) D hD
        (pairParts P Q) (isDrawable_pairParts hP hQ) outerSlot (fun _ => rfl) T hT hp hl) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end OneTwo

variable (R) in
/-- The operation of the radial diagram is the identity. -/
noncomputable def oneHoleRadialIso (k : ℕ) (h : (ArcDiagram.radial k).IsDrawable) :
    oneHoleOp (R := R) (ArcDiagram.radial k) h ≅ 𝟭 (ShiftedDotted R k) :=
  Functor.isoWhiskerLeft _ (ArcDiagram.shiftedDotOpRadialIso R h) ≪≫
    NatIso.ofComponents (fun X => Iso.refl X)
      (fun f => (Category.comp_id f).trans (Category.id_comp f).symm)

end BarNatan
