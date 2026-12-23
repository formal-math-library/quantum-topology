/-
Turns of strands at their ends.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RibbonLabels
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.Ribbonisation
import Canon.Lemmas.DefectTQFT.RTDefect.TurnGroup
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Marks
import Canon.Lemmas.TensorCat.TwistIntegral

/-!
# Turns of strands at their ends

A turn of a strand by some walls, forwards or back, carries the action of every wall to that of the
wall so much further on.  The same holds for the ends of the strands in the lower row, which are
bent up.  Beyond the last wall the strand goes around its end once more.

## Main results

* `DefectTQFT.RTDefect.StrandLabel.IsTurn.comp_action_int`: turns and actions of walls.
* `DefectTQFT.RTDefect.StrandLabel.IsTurn.bentAct_comp_bentTurn`: the same for bent strands.
* `DefectTQFT.RTDefect.StrandLabel.IsTurn.bentAct_comp_bentTurn_mul`: the same for turns beyond the
  last wall.
* `DefectTQFT.RTDefect.bentAct_false_eq`: actions in front of a bent strand and behind it.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions.RTDefect FurtherTheory.RTDefect
open DefectTQFT.RTDefect.MappingCylinder

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Bend

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  [LeftRigidCategory B] {ι : Type*} (V : ι → B) {θ : 𝟭 B ≅ 𝟭 B} {s : ℤˣ} {A : B}

/-- If an automorphism of an object carries an action to another one, then it does so for the bent
strand as well. -/
theorem bentAct_comp_bentTurn (behind : Bool) :
    ∀ (e : Bool × ι) {a b : A ⊗ V e.2 ⟶ V e.2} {ρ : V e.2 ≅ V e.2}, a ≫ ρ.hom = A ◁ ρ.hom ≫ b →
      bentAct V θ behind s e a ≫ bentTurn V e ρ = A ◁ bentTurn V e ρ ≫ bentAct V θ behind s e b
  | (true, _), _, _, _, h => h
  | (false, x), a, b, ρ, h => by
    let f : (ᘁ(V x) : B) ≅ (ᘁ(V x) : B) := ⟨ᘁρ.inv, ᘁρ.hom, by rw [← comp_leftAdjointMate]; simp,
      by rw [← comp_leftAdjointMate]; simp⟩
    have hb : b = conjAct ρ a := by
      rw [conjAct, h, ← MonoidalCategory.whiskerLeft_comp_assoc]
      simp
    have key : bentAct V θ behind s (false, x) b =
        conjAct f (bentAct V θ behind s (false, x) a) := by
      have h' := fun a => dualAct_conjAct (θ := θ) (s := s) (Z := A) (e := ρ) (f := f)
        (coevaluation_comp_leftAdjointMate ρ.inv) a
      cases behind
      · exact hb ▸ h' a
      · refine (congrArg (dualAct θ s) ?_).trans (h' (conjAct (turnIso θ (V x)) a))
        rw [if_pos rfl, hb, conjAct_turnIso]
    refine (Eq.trans (congrArg (A ◁ f.hom ≫ ·) key) ?_).symm
    exact whiskerLeft_hom_inv_assoc A f _

/-- In front of a bent strand and behind it the actions differ by turns. -/
theorem bentAct_false_eq [RightRigidCategory B] (hθ : IsRibbon θ) (x : ι) (a : A ⊗ V x ⟶ V x) :
    bentAct V θ false s (false, x) a = θ.hom.app (A ⊗ ᘁ(V x)) ≫ A ◁ θ.inv.app (ᘁ(V x)) ≫
      bentAct V θ true s (false, x) a :=
  (conjAct_dualAct_turn hθ a).symm.trans ((Category.assoc _ _ _).symm.trans
    (θ.hom.naturality (A ◁ θ.inv.app (ᘁ(V x)) ≫ bentAct V θ true s (false, x) a)))

omit [BraidedCategory B] in
/-- Turns after each other. -/
theorem bentTurn_trans : ∀ (e : Bool × ι) (f g : V e.2 ≅ V e.2),
    bentTurn V e (f ≪≫ g) = bentTurn V e f ≫ bentTurn V e g
  | (true, _), _, _ => rfl
  | (false, _), _, _ => comp_leftAdjointMate

/-- The dual of a full turn is a full turn. -/
theorem leftAdjointMate_fullTurns [RightRigidCategory B] (hθ : IsRibbon θ) (c : ℤ) (X : B) :
    (ᘁ(fullTurns θ c X).hom) = (fullTurns θ c (ᘁX : B)).hom := by
  let _ : RigidCategory B := ⟨⟩
  have h (c : ℤ) : (ᘁ(fullTurns θ (c + 1) X).hom) = (fullTurns θ (c + 1) (ᘁX : B)).hom ↔
      (ᘁ(fullTurns θ c X).hom) = (fullTurns θ c (ᘁX : B)).hom := by
    rw [fullTurns_add, add_comm c 1, fullTurns_add, Iso.trans_hom, Iso.trans_hom,
      comp_leftAdjointMate, fullTurns_one, fullTurns_one, Iso.app_hom, Iso.app_hom,
      hθ.leftAdjointMate_app]
    exact cancel_epi (θ.hom.app (ᘁX : B))
  induction c with
  | zero => simp
  | succ n ih => exact (h _).2 ih
  | pred n ih => exact (h _).1 (by rwa [sub_add_cancel])

/-- Full turns of a strand are full turns of its end, back if the strand is bent. -/
theorem bentTurn_fullTurns [RightRigidCategory B] (hθ : IsRibbon θ) (c : ℤ) : ∀ e : Bool × ι,
    bentTurn V e (fullTurns θ c (V e.2)) = (fullTurns θ (if e.1 then c else -c) (endObj V e)).hom
  | (true, _) => rfl
  | (false, x) => by
    have h := leftAdjointMate_fullTurns hθ (-c) (V x)
    rw [fullTurns_neg θ c (V x)] at h
    exact h

omit [BraidedCategory B] [LeftRigidCategory B] in
private theorem comp_eq_of_fullTurns {Y : B} {f g : A ⊗ Y ⟶ Y} {t : Y ⟶ Y} (m : ℤ)
    (h : f ≫ t ≫ (fullTurns θ (-m) Y).hom = A ◁ (t ≫ (fullTurns θ (-m) Y).hom) ≫ g) :
    f ≫ t = A ◁ t ≫ (A ◁ (fullTurns θ (-m) Y).hom ≫ (fullTurns θ m (A ⊗ Y)).hom) ≫ g := by
  rw [fullTurns_neg, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq] at h
  rw [h, Category.assoc, comp_fullTurns, fullTurns_neg]
  simp

end Bend

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- A turn by `r` walls carries the action of each wall to that of the wall `r` further on. -/
theorem StrandLabel.IsTurn.comp_action_int {I : Finset ι} {X : StrandLabel P E I} {r : ℤ}
    {ρ : X.obj ≅ X.obj} (h : X.IsTurn r ρ) {i j : ℕ} (hij : (j : ℤ) = i + r) {w : WallAmong P I}
    {s : ℤˣ} {a b : (w.mon E).X ⊗ X.obj ⟶ X.obj} (ha : X.actions[i]? = some ⟨w, s, a⟩)
    (hb : X.actions[j]? = some ⟨w, s, b⟩) : a ≫ ρ.hom = (w.mon E).X ◁ ρ.hom ≫ b := by
  obtain ⟨n, rfl | rfl⟩ := r.eq_nat_or_neg
  · obtain rfl : j = i + n := by exact_mod_cast hij
    exact h.comp_action ha hb
  · obtain rfl : i = j + n := by omega
    have h' : X.IsTurn (n : ℤ) ρ.symm := neg_neg (n : ℤ) ▸ h.symm
    have e : b ≫ ρ.inv = (w.mon E).X ◁ ρ.inv ≫ a := h'.comp_action hb ha
    rw [← Iso.eq_comp_inv, Category.assoc, e, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp

/-- The same for the ends of strands, of which those in the lower row are bent up. -/
theorem StrandLabel.IsTurn.bentAct_comp_bentTurn {I : Finset ι}
    [LeftRigidCategory (regionProduct E I).carrier] {X : StrandLabel P E I} {r : ℤ}
    {ρ : X.obj ≅ X.obj} (h : X.IsTurn r ρ) {i j : ℕ} (hij : (j : ℤ) = i + r) {w : WallAmong P I}
    {s : ℤˣ} {a b : (w.mon E).X ⊗ X.obj ⟶ X.obj} (ha : X.actions[i]? = some ⟨w, s, a⟩)
    (hb : X.actions[j]? = some ⟨w, s, b⟩) (behind up : Bool) (s' : ℤˣ) :
    bentAct StrandLabel.obj (regionProduct E I).twist behind s' (up, X) a ≫
        bentTurn StrandLabel.obj (up, X) ρ =
      (w.mon E).X ◁ bentTurn StrandLabel.obj (up, X) ρ ≫
        bentAct StrandLabel.obj (regionProduct E I).twist behind s' (up, X) b :=
  DefectTQFT.RTDefect.bentAct_comp_bentTurn StrandLabel.obj behind (up, X)
    (h.comp_action_int hij ha hb)

/-- The turn keeps the list of walls. -/
theorem StrandLabel.IsTurn.exists_action {I : Finset ι} {X : StrandLabel P E I} {r : ℤ}
    {ρ : X.obj ≅ X.obj} (h : X.IsTurn r ρ) {i j : ℕ} {c : ℤ} (hi : i < X.walls.length)
    (hij : (i : ℤ) + r = j + c * X.walls.length) {w : WallAmong P I} {s : ℤˣ}
    {b : (w.mon E).X ⊗ X.obj ⟶ X.obj} (hb : X.actions[j]? = some ⟨w, s, b⟩) :
    ∃ a, X.actions[i]? = some ⟨w, s, a⟩ := by
  have hj : X.walls[j]? = some (w.1, s) := by
    rw [walls_eq_map, List.getElem?_map, hb, Option.map_some]
  have hj' : j < X.walls.length := (List.getElem?_eq_some_iff.1 hj).1
  have hw := h.getElem?_walls (by omega) i
  rw [hij, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Int.toNat_natCast, hj,
    walls_eq_map, List.getElem?_map, eq_comm, Option.map_eq_some_iff] at hw
  obtain ⟨⟨w', s', a⟩, ha, e⟩ := hw
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  obtain rfl : w' = w := Subtype.ext e₁
  obtain rfl : s' = s := e₂
  exact ⟨a, ha⟩

/-- **A turn past all walls**: full turns of the strand are full turns of its end and of the walls
around it. -/
theorem StrandLabel.IsTurn.bentAct_comp_bentTurn_mul {I : Finset ι}
    [LeftRigidCategory (regionProduct E I).carrier] (hθ : IsRibbon (regionProduct E I).twist)
    {X : StrandLabel P E I} {r : ℤ} {ρ : X.obj ≅ X.obj} (h : X.IsTurn r ρ) {i j : ℕ} {c : ℤ}
    (hij : (i : ℤ) + r = j + c * X.walls.length) {w : WallAmong P I} {s : ℤˣ}
    {a b : (w.mon E).X ⊗ X.obj ⟶ X.obj} (ha : X.actions[i]? = some ⟨w, s, a⟩)
    (hb : X.actions[j]? = some ⟨w, s, b⟩) (behind up : Bool) (s' : ℤˣ) :
    bentAct StrandLabel.obj (regionProduct E I).twist behind s' (up, X) a ≫
        bentTurn StrandLabel.obj (up, X) ρ =
      (w.mon E).X ◁ bentTurn StrandLabel.obj (up, X) ρ ≫
        ((w.mon E).X ◁ (fullTurns (regionProduct E I).twist (-if up then c else -c) _).hom ≫
          (fullTurns (regionProduct E I).twist (if up then c else -c) _).hom) ≫
            bentAct StrandLabel.obj (regionProduct E I).twist behind s' (up, X) b := by
  have h₁ := (h.add (isTurn_mul_length X (-c))).bentAct_comp_bentTurn (i := i) (j := j)
    (by rw [← add_assoc, hij]; ring) ha hb behind up s'
  have h₂ := bentTurn_fullTurns StrandLabel.obj hθ (-c) (up, X)
  rw [bentTurn_trans, h₂] at h₁
  cases up
  · exact comp_eq_of_fullTurns (-c) h₁
  · exact comp_eq_of_fullTurns c h₁

end DefectTQFT.RTDefect

end
