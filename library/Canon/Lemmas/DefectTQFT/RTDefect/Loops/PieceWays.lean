/-
The strands along the pieces of wall of a sphere as ways on its equator.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Joins
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.Strands
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.BentTurns
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.EquatorStrands

/-!
# Strands along pieces of wall as ways

The cylinder over a decorated sphere adds a strand along every piece of wall to a state.  On the
equator, with the lower row bent up, this strand starts at one puncture, goes along a way behind the
row and ends at another puncture.  The way is the one by which symmetries of the sphere are defined.

## Main definitions and results

* `DefectTQFT.RTDefect.pieceTurn`: whether the strand along a piece of wall is turned.
* `DefectTQFT.RTDefect.equatorEquiv_alongWall_goAlong`: the strand along a piece of wall.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions.RTDefect
open Published3.closedBraidLongitude (exponent)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

open _root_.DefectTQFT.RTDefect.MappingCylinder

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  [LeftRigidCategory (regionProduct E d.regions).carrier]
  {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- Whether the way to a wall goes around its puncture: the wall is in front of a lower one. -/
def lowerTurn (back : ∀ b, Fin (d.marks b).length → ℕ) (q : Puncture d.marks) (m : ℕ) : ℕ :=
  if m < back q.1 q.2 ∨ q.1 then 0 else 1

omit [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- The way to a wall, if the walls are counted once. -/
theorem way_natCast (q : Puncture d.marks) {m : ℕ} (hm : m < (d.around q.1 q.2).length) :
    way d.around back q m = frontWay (m < back q.1 q.2) (size d.marks) (place q) *
      FreeGroup.of (place q) ^ (lowerTurn back q m : ℤ) := by
  have h₁ : (m : ℤ) % (d.around q.1 q.2).length = m := Int.emod_eq_of_lt (by omega) (by omega)
  have h₂ : (m : ℤ) / (d.around q.1 q.2).length = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [way, h₁, h₂]
  by_cases hb : m < back q.1 q.2
  · simp [hb, frontWay, lowerTurn]
  · obtain ⟨_ | _, i⟩ := q
    · simp [hb, frontWay, lowerTurn, List.take_add_one]
    · simp [hb, frontWay, lowerTurn]

theorem exponent_of {n : ℕ} (j p : Fin n) :
    (exponent j (FreeGroup.of p)).toAdd = if p = j then 1 else 0 := by
  rw [exponent, FreeGroup.lift_apply_of, Pi.mulSingle_apply]
  split_ifs <;> simp_all

theorem exponent_frontWay (behind : Bool) {n : ℕ} (j : Fin n) : ∀ (p : ℕ) (_ : p ≤ n),
    (exponent j (frontWay behind n p)).toAdd = if behind = false ∧ j.val < p then 1 else 0
  | 0, _ => by cases behind <;> simp [frontWay]
  | p + 1, hp => by
    have h := exponent_frontWay behind j p (by omega)
    cases behind
    · have e : frontWay false n (p + 1) = frontWay false n p * FreeGroup.of ⟨p, hp⟩ := by
        have : (List.finRange n)[p]? = some ⟨p, hp⟩ :=
          List.getElem?_eq_some_iff.2 ⟨by simpa using hp, by simp⟩
        simp [frontWay, List.take_add_one, this]
      rw [e, map_mul, toAdd_mul, h, exponent_of]
      simp only [Fin.ext_iff, true_and]
      split_ifs <;> omega
    · simp [frontWay]

omit [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- How often the way to a wall goes around a puncture. -/
theorem exponent_way (j : Fin (size d.marks)) (q : Puncture d.marks) {m : ℕ}
    (hm : m < (d.around q.1 q.2).length) : (exponent j (way d.around back q m)).toAdd =
      (if ¬ m < back q.1 q.2 ∧ j < place q then 1 else 0) +
        if place q = j then (lowerTurn back q m : ℤ) else 0 := by
  rw [way_natCast q hm, map_mul, toAdd_mul, exponent_frontWay _ _ _ (by omega), map_zpow,
    toAdd_zpow, exponent_of]
  simp

/-- In front of a lower puncture a wall acts as if its strand first went around the object. -/
theorem endAct_eq_turnAround (hθ : IsRibbon (regionProduct E d.regions).twist)
    (q : Puncture d.marks) (m : ℕ) (s : ℤˣ) {A : (regionProduct E d.regions).carrier}
    (a : A ⊗ (d.strand q.1 q.2).obj ⟶ (d.strand q.1 q.2).obj) :
    endAct d (m < back q.1 q.2) s q a = turnAround (regionProduct E d.regions).twist
      (lowerTurn back q m) A _ ≫ endAct d true s q a := by
  have h₀ {B : Type (v + 1)} [Category.{v} B] [MonoidalCategory B] (θ : 𝟭 B ≅ 𝟭 B) {A X : B}
      (a : A ⊗ X ⟶ X) : turnAround θ 0 A X ≫ a = a := by simp [turnAround]
  have h₁ {B : Type (v + 1)} [Category.{v} B] [MonoidalCategory B] (θ : 𝟭 B ≅ 𝟭 B) {A X : B}
      (a : A ⊗ X ⟶ X) : turnAround θ 1 A X ≫ a = conjAct (turnIso θ X) a := by
    rw [turnAround, Category.assoc, ← comp_fullTurns, fullTurns_neg, fullTurns_one]
    rfl
  by_cases hb : m < back q.1 q.2
  · simp [hb, lowerTurn, h₀]
  · obtain ⟨_ | _, i⟩ := q
    · have h := conjAct_dualAct_turn (s := s) (Y := HasLeftDual.leftDual (d.strand false i).obj)
        hθ a
      simp only [hb, lowerTurn, Bool.false_eq_true, or_self, if_false, Nat.cast_one, decide_false,
        h₁]
      exact ((conjAct_turnIso _ _ _).trans (congrArg (conjAct _) h)).symm
    · simp only [hb, lowerTurn]
      simp [h₀]
      rfl

theorem eqToHom_joinEnds {B : Type*} [Category* B] [MonoidalCategory B] {A V V' : B} (e : V = V')
    {t : 𝟙_ B ⟶ A ⊗ A} {τ : A ⟶ A} (ht : t ≫ A ◁ τ = t ≫ τ ▷ A) {p q : A ⊗ V ⟶ V}
    {p' : 𝟙_ B ⊗ V' ⟶ A ⊗ V'} {q' : A ⊗ V' ⟶ V'}
    (hp : t ▷ V ≫ (α_ A A V).hom ≫ A ◁ (p ≫ eqToHom e) = 𝟙_ B ◁ eqToHom e ≫ p')
    (hq : q ≫ eqToHom e = A ◁ eqToHom e ≫ q') :
    eqToHom e.symm ≫ joinEnds t (τ ▷ V ≫ p) q ≫ eqToHom e = (λ_ V').inv ≫ p' ≫ τ ▷ V' ≫ q' := by
  subst e
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, whiskerLeft_id] at hp hq ⊢
  rw [MappingCylinder.joinEnds_restrict_left, ht, joinEnds, ← hp, ← hq, comp_whiskerRight]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_left_assoc]

/-- Ways and turns of a strand one after the other. -/
theorem comp_goAlong_turns {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    {θ : 𝟭 B ≅ 𝟭 B} {A X Y : B} {l : List B} {N : ℕ} (x y x' y' : FreeGroup (Fin N)) (a b c : ℤ)
    (f : X ⟶ A ⊗ Anyon.chargeTensor l) (g : A ⊗ Anyon.chargeTensor l ⟶ Y) :
    (f ≫ (goAlong A l x).hom ≫ (fullTurns θ a A).hom ▷ _ ≫ (goAlong A l y).inv) ≫
      (fullTurns θ b A).hom ▷ _ ≫ (goAlong A l y').hom ≫ (goAlong A l x').hom ≫
        (fullTurns θ c A).hom ▷ _ ≫ g =
      f ≫ (fullTurns θ (a + b + c) A).hom ▷ _ ≫ (goAlong A l (x * y⁻¹ * (y' * x'))).hom ≫ g := by
  have h (a : ℤ) (z : FreeGroup (Fin N)) := whiskerRight_goAlong (fullTurns θ a A).hom l z
  have hinv (z : FreeGroup (Fin N)) : (goAlong A l z).inv = (goAlong A l z⁻¹).hom := by
    rw [goAlong_inv]
    rfl
  rw [hinv, goAlong_mul, goAlong_mul, goAlong_mul, fullTurns_add, fullTurns_add]
  simp only [Iso.trans_hom, comp_whiskerRight, Category.assoc]
  simp only [← reassoc_of% h (a := _)]

/-- Whether the strand along a piece of wall is turned apart from its way: if it runs to the
left. -/
def pieceTurn (q q' : Puncture d.marks) (m n : ℕ) : ℤ :=
  if if place q = place q' then if q.1 then m < n else n < m else place q' < place q then 1 else 0

variable {q q' : Puncture d.marks} {m n : ℕ} {w : WallAmong P d.regions} {s s' : ℤˣ}
  {a : (w.mon E).X ⊗ (d.strand q.1 q.2).obj ⟶ (d.strand q.1 q.2).obj}
  {a' : (w.mon E).X ⊗ (d.strand q'.1 q'.2).obj ⟶ (d.strand q'.1 q'.2).obj}
  {γ γ' : ∀ X : (regionProduct E d.regions).carrier, (w.mon E).X ⊗ X ⟶ X}

/-- The strand along a piece of wall on the equator. -/
theorem equatorEquiv_alongWall_goAlong (hθ : IsRibbon (regionProduct E d.regions).twist)
    (hq : q = q' → m ≠ n) (hs : s = if q.1 then -1 else 1)
    (hs' : s' = if q'.1 then 1 else -1) (ha : (d.strand q.1 q.2).actions[m]? = some ⟨w, s, a⟩)
    (ha' : (d.strand q'.1 q'.2).actions[n]? = some ⟨w, s', a'⟩)
    (hm : m < (d.around q.1 q.2).length) (hn : n < (d.around q'.1 q'.2).length)
    (hb : m < back q.1 q.2 ↔ n < back q'.1 q'.2)
    (hγ : γ (endObj StrandLabel.obj (ends d (place q))) = endAct d true s q a)
    (hγ' : γ' (endObj StrandLabel.obj (ends d (place q'))) = endAct d true s' q' a')
    (t : 𝟙_ _ ⟶ (w.mon E).X ⊗ (w.mon E).X)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    equatorEquiv d (alongWall (X := fun b i => (d.strand b i).obj)
      (regionProduct E d.regions).twist t (back q.1 q.2) m n q.1 q'.1 q.2 q'.2 a a' f) =
      equatorEquiv d f ≫ alongWay (regionProduct E d.regions).twist t γ γ'
        (List.ofFn fun i => endObj StrandLabel.obj (ends d i)) (place q) (place q')
        ((way d.around back q m)⁻¹ * way d.around back q' n)
        ((exponent (place q) ((way d.around back q m)⁻¹ * way d.around back q' n)).toAdd +
          (exponent (place q') ((way d.around back q m)⁻¹ * way d.around back q' n)).toAdd +
            pieceTurn q q' m n) := by
  let V i := endObj StrandLabel.obj (ends d i)
  let T := (regionProduct E d.regions).twist
  let p : ℤ := if if place q = place q' then if q.1 then m < n else n < m else
    place q < place q' ↔ decide (m < back q.1 q.2) = false then 1 else 0
  have hp : rowTurn T (m < back q.1 q.2) (place q) (place q')
      (if q.1 then m else n) (if q.1 then n else m) (w.mon E).X =
        (fullTurns T p (w.mon E).X).hom := by
    have h (c : Prop) [Decidable c] : (if c then T.hom.app (w.mon E).X else 𝟙 _) =
        (fullTurns T (if c then 1 else 0) (w.mon E).X).hom := by
      split_ifs <;> simp
    refine Eq.trans ?_ (h _)
    refine if_congr ?_ rfl rfl
    by_cases h : q.1 = true <;> simp [h, Fin.ext_iff]
  have hE := cup_passAlong_eq_visit (m < back q.1 q.2) t
    (fun X => turnAround T (lowerTurn back q m) _ X ≫ γ X) V (place q)
  rw [hγ, ← endAct_eq_turnAround hθ, funext (emit_turnAround t γ _), visit_comp,
    visit_turnAround hθ.1] at hE
  have hA := passAlong_eq_visit (m < back q.1 q.2)
    (fun X => turnAround T (lowerTurn back q' n) _ X ≫ γ' X) V (place q')
  have h (c : ℤ) : (absorb fun X => turnAround T c _ X ≫ γ' X) =
    fun X => turnAround T c _ X ≫ absorb γ' X := funext fun X => Category.assoc _ _ _
  rw [hγ', ← endAct_eq_turnAround hθ, h, visit_comp, visit_turnAround hθ.1] at hA
  have hb' : decide (n < back q'.1 q'.2) = decide (m < back q.1 q.2) := decide_eq_decide.2 hb.symm
  rw [hb'] at hA
  have e := eqToHom_joinEnds (orderedTensor_eq_chargeObj _) ((comp_fullTurns_slide hθ p t).symm)
    hE hA
  have hN : (exponent (place q) ((way d.around back q m)⁻¹ * way d.around back q' n)).toAdd +
      (exponent (place q') ((way d.around back q m)⁻¹ * way d.around back q' n)).toAdd +
        pieceTurn q q' m n = -(lowerTurn back q m : ℤ) + p + lowerTurn back q' n := by
    have h₁ (h : place q = place q') : q.1 = q'.1 :=
      congrArg Prod.fst ((ends_place q).symm.trans (h ▸ ends_place q'))
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, exponent_way _ _ hm, exponent_way _ _ hn,
      pieceTurn, p]
    by_cases h : place q = place q'
    · have h₂ : lowerTurn back q m = lowerTurn back q' n := by simp [lowerTurn, h₁ h, hb]
      simp [h, h₂]
    · have h₂ := Fin.val_ne_of_ne h
      by_cases hm' : m < back q.1 q.2
      · simp only [h, Ne.symm h, hm', hb.1 hm', Fin.lt_def, if_false]
        simp
        split_ifs <;> omega
      · simp only [h, Ne.symm h, hm', mt hb.2 hm', Fin.lt_def, if_false]
        simp
        split_ifs <;> omega
  refine (equatorEquiv_alongWall hq hs hs' ha ha' (back q.1 q.2) t f).trans (congrArg _ ?_)
  rw [hp, passAlong_restrict, hN, way_natCast q hm, way_natCast q' hn, hb', mul_inv_rev, ← zpow_neg]
  refine e.trans (congrArg _ ?_)
  refine Eq.trans ?_ (comp_goAlong_turns _ _ _ _ _ _ _ _ _)
  simp only [Category.assoc]
  rfl

end DefectTQFT.RTDefect
