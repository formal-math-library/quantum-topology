import Canon.Bridge.Proofs.KLR.Parameters
import Canon.Bridge.Proofs.KacMoody.GradedRepresentation
import Canon.Bridge.Proofs.KacMoody.InverseDegrees
import Canon.Bridge.Proofs.Stendhal.GeneralAction
import Canon.Bridge.Proofs.Stendhal.GeneralGrading
import Canon.Bridge.Proofs.Stendhal.GeneralWeights

/-!
# The action on graded weight modules over `T^lam` for an arbitrary set of colours

For weights in an arbitrary group, `E i` keeps degrees and `F i` from the weight `x` moves them by
`d i * (⟨h i, x⟩ - 1)`. Then the functors keep the finite dimensional graded modules with a weight
and every generator of Rouquier's 2-category has its degree; the relations of the 2-category of
Khovanov and Lauda act by zero.

## Main definitions

* `Canon.Stendhal.Components.IsHighestWeight`: the compatibility of the weights.
* `Canon.Stendhal.Components.weightPiece`: the pieces of the image under a signed colour.
* `Canon.Stendhal.Components.gradedLift`: the lift of the action to graded modules.

## Main statements

* `Canon.Stendhal.Components.isRepresentationOn_action`: the relations of `A` hold.
* `Canon.Stendhal.Components.kills_gradedLift`, `Canon.Stendhal.Components.isNaturalOn_gradedLift`:
  the hypotheses of the representation of `U`.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open SignedIndex
open TwoKacMoody (Action)
open TwoKacMoody.Tower (IsGradedModule)
open TwoKacMoody.Tower.Grading (IsHomogeneous coindShift)
open KacMoody (act Letter Gen InvGen invReg invDeg)
open KacMoody.RouquierBridge (toSigned toSigned_one toSigned_neg_one)

universe u v w z

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {h : I → X →+ ℤ} {Λ : X}

/-- The coroots pair with the roots by the Cartan matrix and with the highest weight by the sums
of the labels. -/
structure IsHighestWeight (C : QuantumGroup.CartanDatum I) (lam : Fin ℓ → I → ℕ) (α : I → X)
    (h : I → X →+ ℤ) (Λ : X) : Prop where
  coroot_root : ∀ i j, h i (α j) = C.cartan i j
  coroot_highest : ∀ i, h i Λ = ∑ m, (lam m i : ℤ)

/-- The root datum of the roots and coroots. -/
abbrev rootDatum (hw : IsHighestWeight C lam α h Λ) : RootDatum C.toOther X where
  root := α
  coroot i := (h i).toIntLinearMap
  coroot_root := hw.coroot_root

variable {M N : ModuleCat.{max u v} (Components P lam)} {x : X}

/-- The action satisfies the relations of the 2-Kac–Moody algebra on the modules with a weight. -/
theorem isRepresentationOn_action (hw : IsHighestWeight C lam α h Λ) :
    KacMoody.ActionBridge.IsRepresentation (action P lam) α h P.Q (InWeight P lam α Λ) where
  map_weight l {M x} hM := by
    obtain ⟨s, i⟩ := l
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [toSigned_one, KacMoody.act_one]
      exact inWeight_G (R := rootDatum hw) (.pos i) hM
    · rw [toSigned_neg_one, KacMoody.act_neg_one, sub_eq_add_neg]
      exact inWeight_G (R := rootDatum hw) (.neg i) hM
  zigzag_pos i _ _ hM := action_zigzag_pos (R := rootDatum hw) hM i
  zigzag_neg i _ _ hM := action_zigzag_neg (R := rootDatum hw) hM i
  nilHecke_left i _ _ hM := action_nilHecke_left (R := rootDatum hw) hM i
  nilHecke_right i _ _ hM := action_nilHecke_right (R := rootDatum hw) hM i
  dotSlide_left _ _ hij _ _ hM := action_dotSlide_left (R := rootDatum hw) hM hij
  dotSlide_right _ _ hij _ _ hM := action_dotSlide_right (R := rootDatum hw) hM hij
  cross_square i j _ _ hM := action_cross_square (R := rootDatum hw) hM i j
  braid i j l hil _ _ hM := action_braid (R := rootDatum hw) hM i j l hil
  braid_difference _ _ hij _ _ hM :=
    action_braid_difference (R := rootDatum hw) hM hij
  isIso_sigma _ _ hij _ _ hM := action_isIso_sigma (R := rootDatum hw) hM hij
  exists_inverse i _ _ hM :=
    action_exists_inverse (R := rootDatum hw) hM i (hw.coroot_highest i)

/-- A colour in the set of itself. -/
abbrev self (i : I) : ↥({i} : Finset I) := ⟨i, Finset.mem_singleton_self i⟩

/-- The grading of the tower of a set of colours. -/
abbrev setGrading (S : Finset I) :=
  colourGrading P lam (Function.Embedding.subtype (· ∈ S))

/-- The pieces of the image of a graded module of weight `x` under a signed colour. -/
def weightPiece (h : I → X →+ ℤ) :
    ∀ (s : SignedIndex I) (_ : X), (ℤ → Submodule k M) →
      ℤ → Submodule k (((action P lam).G s).obj M : ModuleCat.{max u v} (Components P lam))
  | .pos i, _, Pc => (setGrading {i}).stepPiece (pos (self i)) 0 Pc
  | .neg i, x, Pc => (setGrading {i}).stepPiece (neg (self i)) (fun _ => h i x, 0) Pc

/-- The pieces of `F i` in any family agree. -/
theorem stepPiece_neg_eq {S : Finset I} (u : ↥S) (Pc : ℤ → Submodule k M)
    {x' : (↥S → ℤ) × (↥S → ℤ)} (hx : x'.1 u = h u.1 x) :
    (setGrading (P := P) (lam := lam) S).stepPiece (neg u) x' Pc =
      weightPiece h (.neg u.1) x Pc := by
  funext p
  have hs : coindShift (coordDatum C.toOther (Function.Embedding.subtype (· ∈ S))) u x' =
      coindShift (coordDatum C.toOther (Function.Embedding.subtype (· ∈ ({u.1} : Finset I))))
        (self u.1) (fun _ => h u.1 x, 0) := by
    show (C.toOther.d u.1 : ℤ) * (x'.1 u - 1) = (C.toOther.d u.1 : ℤ) * (h u.1 x - 1)
    rw [hx]
  show Submodule.comap _ (TwoKacMoody.Tower.Grading.homPiece _ Pc (p - _)) = _
  rw [hs]
  rfl

/-- The values of the coroots at the coordinates of a block. -/
theorem coordWeight_fst (hw : IsHighestWeight C lam α h Λ) {J : Type z} (f : J ↪ I)
    (y : I →₀ ℤ) (u : J) :
    (coordWeight C.toOther lam f y).1 u = h (f u) (generalWeight α Λ y) := by
  simp only [coordWeight, generalWeight, map_add, hw.coroot_highest, Finsupp.sum, map_sum,
    map_zsmul, hw.coroot_root, smul_eq_mul, QuantumGroup.CartanDatum.toOther_a]

/-- A graded weight module in a block is one for the tower of any set of colours. -/
theorem isGradedModule_setTower {S : Finset I} {Pc : ℤ → Submodule k M}
    (hM : IsWeightGraded P lam α Λ x M Pc) {y : I →₀ ℤ}
    (hy : ∀ m : M, blockIdem P lam y • m = m) :
    (setTower P lam S).IsGradedModule (setGrading S)
      (coordWeight C.toOther lam (Function.Embedding.subtype (· ∈ S)) y) M Pc :=
  ⟨⟨y, rfl, hy⟩, hM.finite, hM.iSup_eq_top, hM.indep, hM.smul_mem⟩

/-- Any map out of a zero module is homogeneous. -/
theorem isHomogeneous_of_subsingleton [Subsingleton M] {Pc : ℤ → Submodule k M}
    {Pc' : ℤ → Submodule k N} (d : ℤ) (g : M ⟶ N) : IsHomogeneous Pc Pc' d g := fun p m _ => by
  rw [Subsingleton.elim m 0, map_zero]
  exact zero_mem _

/-- Moved pieces give moved pieces. -/
theorem weightPiece_sub (h : I → X →+ ℤ) (s : SignedIndex I) (x : X) (Pc : ℤ → Submodule k M)
    (t : ℤ) : weightPiece h s x (fun p => Pc (p - t)) = fun p => weightPiece h s x Pc (p - t) := by
  cases s with
  | pos i => rfl
  | neg i =>
    funext p
    ext φ
    refine ((setGrading {i}).mem_stepPiece_neg).trans
      (Iff.trans ?_ ((setGrading {i}).mem_stepPiece_neg).symm)
    refine forall₂_congr fun a b => imp_congr_right fun _ => ?_
    simp only [show ∀ c : ℤ, p - c + a - t = p - t - c + a from fun c => by ring]

/-- The functors keep homogeneous maps. -/
theorem isHomogeneous_map_weightPiece {Pc : ℤ → Submodule k M} {Pc' : ℤ → Submodule k N} {d : ℤ}
    {g : M ⟶ N} (hg : IsHomogeneous Pc Pc' d g) :
    ∀ (s : SignedIndex I) (x : X), IsHomogeneous (weightPiece h s x Pc) (weightPiece h s x Pc') d
      (((action P lam).G s).map g)
  | .pos i, _ => hg.map (setGrading {i}) (x := 0) (pos (self i))
  | .neg i, x => hg.map (setGrading {i}) (x := (fun _ => h i x, 0)) (neg (self i))

/-- Homogeneity at an equal degree. -/
theorem isHomogeneous_congr {Pc : ℤ → Submodule k M} {Pc' : ℤ → Submodule k N} {d d' : ℤ}
    {g : M ⟶ N} (hg : IsHomogeneous Pc Pc' d g) (e : d = d') : IsHomogeneous Pc Pc' d' g :=
  e ▸ hg

variable (hw : IsHighestWeight C lam α h Λ) {Pc : ℤ → Submodule k M}
  (hM : IsWeightGraded P lam α Λ x M Pc)
include hw hM

/-- The functors keep graded weight modules. -/
theorem isWeightGraded_weightPiece (l : Letter I) :
    IsWeightGraded P lam α Λ (act α l x) (((action P lam).G (toSigned l)).obj M)
      (weightPiece h (toSigned l) x Pc) := by
  have hW := (isRepresentationOn_action (P := P) hw).map_weight l hM.inWeight
  rcases hM.inWeight with h0 | ⟨y, rfl, hy⟩
  · have hs := subsingleton_G (P := P) (lam := lam) (M := M) (toSigned l)
    have : Finite (((action P lam).G (toSigned l)).obj M :
        ModuleCat.{max u v} (Components P lam)) := Finite.of_subsingleton
    exact
      { inWeight := hW
        finite := Module.Finite.of_finite
        iSup_eq_top := Subsingleton.elim _ _
        indep := fun _ => disjoint_iff.2 (Subsingleton.elim _ _)
        smul_mem := fun _ _ => by rw [Subsingleton.elim (_ • _) 0]; exact zero_mem _ }
  obtain ⟨s, i⟩ := l
  have hT := isGradedModule_setTower (S := {i}) hM hy
  have hrep := isRepresentation_colourTower (P := P) (lam := lam)
    (f := Function.Embedding.subtype (· ∈ ({i} : Finset I)))
  have key := fun t => (setGrading {i}).isGradedModule_step hT
    (fun t => hrep.map_weight t hT.hasWeight) t
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [toSigned_one] at hW ⊢
    exact ⟨hW, (key (pos (self i))).finite, (key (pos (self i))).iSup_eq_top,
      (key (pos (self i))).indep, (key (pos (self i))).smul_mem⟩
  · rw [toSigned_neg_one] at hW ⊢
    rw [← stepPiece_neg_eq (S := {i}) (self i) Pc (coordWeight_fst hw
        (Function.Embedding.subtype (· ∈ ({i} : Finset I))) y (self i))]
    exact ⟨hW, (key (neg (self i))).finite, (key (neg (self i))).iSup_eq_top,
      (key (neg (self i))).indep, (key (neg (self i))).smul_mem⟩

omit hw in
/-- The dot raises degrees by `2 d i`. -/
theorem isHomogeneous_dot_action (i : I) :
    IsHomogeneous (weightPiece h (.pos i) x Pc) (weightPiece h (.pos i) x Pc)
      (2 * (C.d i : ℤ)) (((action P lam).dot i).app M) := by
  rcases hM.inWeight with h0 | ⟨y, -, hy⟩
  · have := subsingleton_G (P := P) (lam := lam) (M := M) (pos i)
    exact isHomogeneous_of_subsingleton _ _
  intro p m hm
  rw [add_comm]
  refine hM.smul_mem ?_ hm
  rw [show 2 * (C.d i : ℤ) = C.toOther.dot i i by
    simp [CartanDatum.dot, C.toOther.a_self, mul_comm]]
  exact dot_mem_degree i

omit hw in
/-- The crossing lowers degrees by `i · j`. -/
theorem isHomogeneous_cross_action (i j : I) :
    IsHomogeneous (weightPiece h (.pos i) (x + α j) (weightPiece h (.pos j) x Pc))
      (weightPiece h (.pos j) (x + α i) (weightPiece h (.pos i) x Pc))
      (-((C.d i : ℤ) * C.cartan i j)) ((action P lam).crossApp i j M) := by
  rcases hM.inWeight with h0 | ⟨y, -, hy⟩
  · have := subsingleton_G (P := P) (lam := lam) (M := M) (pos j)
    have := subsingleton_G (P := P) (lam := lam)
      (M := ((action P lam).G (pos j)).obj M) (pos i)
    exact isHomogeneous_of_subsingleton _ _
  intro p m hm
  rw [add_comm p]
  refine hM.smul_mem ?_ hm
  rw [show (C.d i : ℤ) * C.cartan i j = C.toOther.dot i j by simp [CartanDatum.dot]]
  exact cross_mem_degree i j

/-- The unit raises degrees by `d i * (1 + ⟨h i, x⟩)`. -/
theorem isHomogeneous_unit_action (i : I) :
    IsHomogeneous Pc (weightPiece h (.neg i) (x + α i) (weightPiece h (.pos i) x Pc))
      ((C.d i : ℤ) * (1 + h i x)) ((action P lam).unitApp i M) := by
  intro p m hm
  refine (setGrading {i}).mem_stepPiece_neg.2 fun a b hb => ?_
  show (shift P lam i 1 * b) • m ∈ Pc (p + (C.d i : ℤ) * (1 + h i x) -
    (C.d i : ℤ) * (h i (x + α i) - 1) + a)
  rw [map_add, hw.coroot_root, C.cartan_diag,
    show p + (C.d i : ℤ) * (1 + h i x) - (C.d i : ℤ) * (h i x + 2 - 1) + a = 0 + a + p by ring]
  exact hM.smul_mem (mul_mem_degree (shift_mem_degree i one_mem_degree) hb) hm

omit hw hM in
/-- The counit raises degrees by `d i * (1 - ⟨h i, x⟩)`. -/
theorem isHomogeneous_counit_action (i : I) :
    IsHomogeneous (weightPiece h (.pos i) (x - α i) (weightPiece h (.neg i) x Pc)) Pc
      ((C.d i : ℤ) * (1 - h i x)) ((action P lam).counitApp i M) := by
  intro p φ hφ
  let T := setTower P lam {i}
  let f₀ : T.resSubgroup (self i) ((T.coind (self i)).obj M) := φ
  have key := ((setGrading {i}).mem_stepPiece_neg (x := (fun _ => h i x, 0)) (f := f₀.1)).1 hφ 0
    (shift P lam i 1) (shift_mem_degree i one_mem_degree)
  show f₀.1.1 (shift P lam i 1) ∈ Pc (p + (C.d i : ℤ) * (1 - h i x))
  rw [show p + (C.d i : ℤ) * (1 - h i x) = p - (C.d i : ℤ) * (h i x - 1) + 0 by ring]
  exact key

/-- Restriction keeps graded weight modules. -/
theorem isWeightGraded_pos (i : I) :
    IsWeightGraded P lam α Λ (x + α i) (((action P lam).G (.pos i)).obj M)
      (weightPiece h (.pos i) x Pc) := by
  have := isWeightGraded_weightPiece hw hM ((1, i) : Letter I)
  rwa [toSigned_one, KacMoody.act_one] at this

/-- Coinduction keeps graded weight modules. -/
theorem isWeightGraded_neg (i : I) :
    IsWeightGraded P lam α Λ (x - α i) (((action P lam).G (.neg i)).obj M)
      (weightPiece h (.neg i) x Pc) := by
  have := isWeightGraded_weightPiece hw hM ((-1, i) : Letter I)
  rwa [toSigned_neg_one, KacMoody.act_neg_one] at this

omit hw in
/-- A power of the dot raises degrees by its multiple of `2 d i`. -/
theorem isHomogeneous_dotPow_action (i : I) (m : ℕ) :
    IsHomogeneous (weightPiece h (.pos i) x Pc) (weightPiece h (.pos i) x Pc)
      (m * (2 * (C.d i : ℤ))) (((action P lam).dotPow i m).app M) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact TwoKacMoody.Tower.Grading.isHomogeneous_id
  | succ m ih =>
    rw [Action.dotPow_succ_app]
    exact ih.comp (isHomogeneous_dot_action hM i) (by push_cast; ring)

/-- The dotted counit has its degree. -/
theorem isHomogeneous_dottedCounit_action (i : I) (m : ℕ) :
    IsHomogeneous (weightPiece h (.pos i) (x - α i) (weightPiece h (.neg i) x Pc)) Pc
      ((C.d i : ℤ) * (2 * m + 1 - h i x)) ((action P lam).dottedCounit i m M) :=
  (isHomogeneous_dotPow_action (h := h) (isWeightGraded_neg hw hM i) i m).comp
    (isHomogeneous_counit_action (P := P) (lam := lam) (α := α) (h := h) (M := M) (x := x)
        (Pc := Pc) i) (by ring)

/-- The dotted unit has its degree. -/
theorem isHomogeneous_dottedUnit_action (i : I) (m : ℕ) :
    IsHomogeneous Pc (weightPiece h (.neg i) (x + α i) (weightPiece h (.pos i) x Pc))
      ((C.d i : ℤ) * (2 * m + 1 + h i x)) ((action P lam).dottedUnit i m M) :=
  (isHomogeneous_unit_action hw hM i).comp
    (isHomogeneous_map_weightPiece (isHomogeneous_dotPow_action (h := h) hM i m) (.neg i) _)
    (by ring)

/-- The comparison keeps degrees. -/
theorem isHomogeneous_sigma_action (i j : I) :
    IsHomogeneous (weightPiece h (.pos i) (x - α j) (weightPiece h (.neg j) x Pc))
      (weightPiece h (.neg j) (x + α i) (weightPiece h (.pos i) x Pc))
      0 ((action P lam).sigma i j M) := by
  have h₀ := isWeightGraded_pos hw (isWeightGraded_neg hw hM j) i
  have h₁ := isHomogeneous_unit_action hw h₀ j
  have h₂ := isHomogeneous_map_weightPiece (h := h)
    (isHomogeneous_cross_action (h := h) (isWeightGraded_neg hw hM j) j i) (.neg j)
    (x - α j + α i + α j)
  have h₃ := isHomogeneous_map_weightPiece (h := h) (isHomogeneous_map_weightPiece (h := h)
    (isHomogeneous_counit_action (P := P) (lam := lam) (α := α) (h := h) (M := M) (x := x)
        (Pc := Pc) j) (.pos i) (x - α j + α j)) (.neg j) (x - α j + α i + α j)
  have key := h₁.comp (h₂.comp h₃ rfl) (e := 0) (by
    simp only [map_add, map_sub, hw.coroot_root, C.cartan_diag]
    ring)
  rw [show x - α j + α i + α j = x + α i by abel, sub_add_cancel] at key
  exact key

/-- The inverse of `σ` of two colours keeps degrees. -/
theorem isHomogeneous_sigmaInv_action {i j : I} (hij : i ≠ j) :
    IsHomogeneous (weightPiece h (.neg j) (x + α i) (weightPiece h (.pos i) x Pc))
      (weightPiece h (.pos i) (x - α j) (weightPiece h (.neg j) x Pc))
      0 ((action P lam).sigmaInv i j M) := by
  have := (isRepresentationOn_action (P := P) hw).isIso_sigma i j hij hM.inWeight
  exact (action P lam).isHomogeneous_sigmaInv
    (isWeightGraded_pos hw (isWeightGraded_neg hw hM j) i).iSup_eq_top
    (isWeightGraded_neg hw (isWeightGraded_pos hw hM i) j).indep
    (isHomogeneous_sigma_action hw hM i j)

/-- The entries that invert a comparison have the opposite degrees. -/
theorem isHomogeneous_entries_action (i : I) (e : (action P lam).Entries i M)
    (he : Action.IsInverse (h i x) e) :
    IsHomogeneous (weightPiece h (.neg i) (x + α i) (weightPiece h (.pos i) x Pc))
      (weightPiece h (.pos i) (x - α i) (weightPiece h (.neg i) x Pc)) 0 e.crossInv ∧
    (∀ m : ℕ, IsHomogeneous Pc
      (weightPiece h (.pos i) (x - α i) (weightPiece h (.neg i) x Pc))
      ((C.d i : ℤ) * (h i x - 1 - 2 * m)) (e.cupInv m)) ∧
    ∀ m : ℕ, IsHomogeneous (weightPiece h (.neg i) (x + α i) (weightPiece h (.pos i) x Pc))
      Pc (-((C.d i : ℤ) * (1 + h i x + 2 * m))) (e.capInv m) := by
  obtain ⟨g₁, g₂, g₃⟩ := (action P lam).isHomogeneous_of_isInverse he hM.iSup_eq_top hM.indep
    (isWeightGraded_pos hw (isWeightGraded_neg hw hM i) i).iSup_eq_top
    (isWeightGraded_neg hw (isWeightGraded_pos hw hM i) i).indep
    (isHomogeneous_sigma_action hw hM i i) (isHomogeneous_dottedCounit_action hw hM i)
    (isHomogeneous_dottedUnit_action hw hM i)
  exact ⟨g₁, g₂, fun m => isHomogeneous_congr (g₃ m) (by ring)⟩

omit hM in
/-- The action lifts to the finite dimensional graded modules with a weight. -/
def gradedLift : (KacMoody.ActionBridge.model (action P lam) h).GradedLift (act α)
    (Gen.reg (invReg h)) (Gen.deg C h (invDeg C h)) where
  IsGraded x M Pc := IsWeightGraded P lam α Λ x M Pc
  piece l x {_} Pc := weightPiece h (toSigned l) x Pc
  isGraded_sub {x M Pc} hM t :=
    { inWeight := hM.inWeight
      finite := hM.finite
      iSup_eq_top := (Equiv.iSup_comp (g := Pc) (Equiv.subRight t)).trans hM.iSup_eq_top
      indep := hM.indep.comp (Equiv.subRight t).injective
      smul_mem := fun {a p b m} hb hm => by
        show b • m ∈ Pc (a + p - t)
        rw [show a + p - t = a + (p - t) by ring]
        exact hM.smul_mem hb hm }
  piece_sub l x {M} Pc t := weightPiece_sub h (toSigned l) x Pc t
  isGraded_piece l _ _ _ hM := isWeightGraded_weightPiece hw hM l
  isHomogeneous_map l x _ _ _ _ _ _ hg := isHomogeneous_map_weightPiece (h := h) hg (toSigned l) x
  isHomogeneous_app g {M Pc} hM := by
    rcases g with ⟨i, x⟩ | ⟨i, j, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ | e
    · change IsWeightGraded P lam α Λ x M Pc at hM
      exact isHomogeneous_dot_action (h := h) hM i
    · change IsWeightGraded P lam α Λ x M Pc at hM
      have := isHomogeneous_cross_action (h := h) hM i j
      rw [← KacMoody.act_one (α := α), ← KacMoody.act_one (α := α)] at this
      exact this
    · change IsWeightGraded P lam α Λ x M Pc at hM
      have := isHomogeneous_unit_action hw hM i
      rw [← KacMoody.act_one (α := α)] at this
      exact this
    · change IsWeightGraded P lam α Λ x M Pc at hM
      have := isHomogeneous_counit_action (P := P) (lam := lam) (α := α) (h := h)
          (M := M) (x := x) (Pc := Pc) i
      rw [← KacMoody.act_neg_one (α := α)] at this
      exact this
    rcases e with ⟨i, j, x⟩ | ⟨⟨i, x⟩, n⟩ | ⟨⟨i, x⟩, n⟩
    · change IsWeightGraded P lam α Λ x M Pc at hM
      by_cases hij : i = j
      · subst hij
        have := (isHomogeneous_entries_action hw hM i _ (Action.entries_spec
          ((isRepresentationOn_action hw).exists_inverse i hM.inWeight))).1
        rw [← KacMoody.ActionBridge.app_psi_self (A := action P lam) (h := h) i x M,
          ← KacMoody.act_one (α := α), ← KacMoody.act_neg_one (α := α)] at this
        exact this
      · have := isHomogeneous_sigmaInv_action hw hM hij
        rw [← KacMoody.ActionBridge.app_psi_of_ne (A := action P lam) (h := h) hij x M,
          ← KacMoody.act_one (α := α), ← KacMoody.act_neg_one (α := α)] at this
        exact this
    · change IsWeightGraded P lam α Λ x M Pc at hM
      have := (isHomogeneous_entries_action hw hM i _ (Action.entries_spec
        ((isRepresentationOn_action hw).exists_inverse i hM.inWeight))).2.1 n
      rw [← KacMoody.act_neg_one (α := α)] at this
      exact this
    · change IsWeightGraded P lam α Λ x M Pc at hM
      have := (isHomogeneous_entries_action hw hM i _ (Action.entries_spec
        ((isRepresentationOn_action hw).exists_inverse i hM.inWeight))).2.2 n
      rw [← KacMoody.act_one (α := α)] at this
      exact this

omit hM in
/-- The graded modules of the lift are the graded modules of the weights. -/
theorem gradedLift_isGraded_iff (x : X) (M : ModuleCat.{max u v} (Components P lam))
    (Pc : ℤ → Submodule k M) :
    (gradedLift (P := P) hw).IsGraded x M Pc ↔ IsWeightGraded P lam α Λ x M Pc :=
  Iff.rfl

omit hM in
/-- The morphisms of the generators are natural on the graded modules. -/
theorem isNaturalOn_gradedLift : KacMoody.ActionBridge.IsNaturalOn (gradedLift (P := P) hw) :=
  ⟨InWeight P lam α Λ, (isRepresentationOn_action hw).isWeighted, fun M => M.isGraded.inWeight⟩

omit hM in
/-- The relations of the 2-category of Khovanov and Lauda act by zero. -/
theorem kills_gradedLift (hQ₀ : ∀ i, P.Q i i = 0)
    (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (P.Q i j) = P.Q j i)
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (P.Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (P.Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1) (c : X → I → kˣ) (hc : ∀ μ i j, c (μ + α j) i = t i j * c μ i) :
    KacMoody.ActionBridge.Kills (gradedLift (P := P) hw) P.Q c := fun M _ _ _ hσ =>
  (isRepresentationOn_action hw).eval_subst_eq_zero C hw.coroot_root hQ₀ hQs hQ t ht ht₁ c hc
    M.isGraded.inWeight hσ

end Canon.Stendhal.Components

end
