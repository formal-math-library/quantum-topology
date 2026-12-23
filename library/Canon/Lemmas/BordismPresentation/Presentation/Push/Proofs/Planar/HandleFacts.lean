/-
The relations of all intervals of the ends of the handles of a component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RowLinked

/-!
# The relations along the pairs of a component

The pairs are put in one by one, so the relations at the newest pair and with the one before it
are those of a pair and of two neighbours, carried by putting in the others, and those of the
older pairs are kept.

## Main definitions

* `Push.runInterval`, `Push.runLoop`: intervals and loops with all pairs put in.

## Main results

* `Push.isHandleRow_run`: the relations along all pairs.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

/-- A pair in front of two 1-cells carries what is in front of the last as in front of one. -/
theorem Move.pull_andAfter_assoc {B : Type*} [Bicategory B] {Y W X Z : B} {f : W ⟶ X} {g : Y ⟶ X}
    {P Q : X ⟶ X} (μ : Move f (g ≫ P)) {R : X ⟶ Z} (y : Aut (f ≫ Q)) :
    (μ.andAfter (Q ≫ R)).pull (carryHom (α_ f Q R) (afterHom (f ≫ Q) R y)) =
      carryHom (whiskerLeftIso g (α_ P Q R)) (carryHom (α_ g (P ≫ Q) R)
        (afterHom (g ≫ P ≫ Q) R ((μ.andAfter Q).pull y))) := by
  refine Iso.ext ?_
  simp only [Move.pull_hom, carryHom_hom, afterHom_hom, Move.andAfter, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  generalize (y.hom : f ≫ Q ⟶ f ≫ Q) = w
  bicategory

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (q : ℕ)

/-- The intervals of ends and letters with all pairs put in. -/
abbrev runInterval (g : ℕ) (L : List PUnit.{u + 1}) (s t : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L ≫ pairsRun D (loops q g)) :=
  (pairsMove D q g L).pull (newestInterval D (newestEnds q g L) s t)

/-- The loop of a handle with all pairs put in. -/
abbrev runLoop (b : Aut (torus D)) (g : ℕ) (L : List PUnit.{u + 1}) (j : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L ≫ pairsRun D (loops q g)) :=
  beforeHom _ _ (loopsAt D q g (g - 1 - j) (torusLoopHom D q b))

variable {D q}

/-- What is behind all pairs is in front of their run. -/
theorem pull_pairsMove_rowBehind : ∀ (g : ℕ) (L : List PUnit.{u + 1})
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) L)),
    (pairsMove D q g L).pull (rowBehind D g L x) = afterHom _ (pairsRun D (loops q g)) x
  | 0, L, x => by
    show (Move.mk (𝟙 _) (λ_ (row D.mul D.unit (0 : Fin (q + 1)) L) ≪≫ (ρ_ _).symm) :
      Move (row D.mul D.unit (0 : Fin (q + 1)) L) (_ ≫ 𝟙 _)).pull x = afterHom _ (𝟙 _) x
    exact Iso.ext (by simp)
  | g + 1, L, x => by
    refine (Move.pull_comp _ _ _).trans ((congrArg _ (pull_pairsMove_rowBehind g
      (PUnit.unit :: PUnit.unit :: L) _)).trans ?_)
    refine (Move.pull_andAfter_afterHom _ _).trans ?_
    exact (congrArg (fun z => carryHom _ (afterHom _ _ z)) (pull_pairFront_behind L x)).trans
      (carryHom_assoc_first _ _ _ _)

/-- The older intervals are carried by putting in the newest pair. -/
theorem pull_runInterval_succ (g : ℕ) (L : List PUnit.{u + 1}) (s t : ℕ) :
    ((pairFront D q L).andAfter (pairsRun D (loops q g))).pull
        (runInterval D q g (PUnit.unit :: PUnit.unit :: L) s t) =
      runInterval D q (g + 1) L s t :=
  (Move.pull_comp _ _ _).symm

/-- The older loops are carried by putting in the newest pair. -/
theorem pull_runLoop_succ (b : Aut (torus D)) {g j : ℕ} (hj : j < g) (L : List PUnit.{u + 1}) :
    ((pairFront D q L).andAfter (pairsRun D (loops q g))).pull
        (runLoop D q b g (PUnit.unit :: PUnit.unit :: L) j) = runLoop D q b (g + 1) L j := by
  refine (Move.pull_andAfter_beforeHom _ _).trans ?_
  show _ = beforeHom _ _ (loopsAt D q (g + 1) (g + 1 - 1 - j) (torusLoopHom D q b))
  rw [show g + 1 - 1 - j = g - 1 - j + 1 by omega]
  rfl

/-- The intervals at the newest pair, in front of the run of the others. -/
theorem carryHom_frontInterval (g : ℕ) (L : List PUnit.{u + 1}) (s t : ℕ) :
    carryHom (α_ _ _ _) (afterHom _ (pairsRun D (loops q g)) (frontInterval D q L s t)) =
      runInterval D q (g + 1) L (2 * g + s) (2 * g + t) := by
  rw [← pull_runInterval_succ, runInterval, ← rowBehind_intervalTwist,
    pull_pairsMove_rowBehind, Move.pull_andAfter_afterHom]

/-- The intervals at the two newest pairs, in front of the run of the others. -/
theorem carryHom_twoInterval (g : ℕ) (L : List PUnit.{u + 1}) (s t : ℕ) :
    carryHom (whiskerLeftIso _ (α_ _ _ _)) (carryHom (α_ _ _ _)
        (afterHom _ (pairsRun D (loops q g)) (twoInterval D q L s t))) =
      runInterval D q (g + 2) L (2 * g + s) (2 * g + t) := by
  rw [← pull_runInterval_succ]
  refine Eq.trans ?_ (congrArg _ (pull_runInterval_succ g (PUnit.unit :: PUnit.unit :: L) _ _))
  refine Eq.trans ?_ (congrArg _ (congrArg _ (congrArg
    (pairsMove D q g (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L)).pull
      (rowBehind_intervalTwist g (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) s t))))
  refine Eq.trans ?_ (congrArg _ (congrArg _ (pull_pairsMove_rowBehind g _ _).symm))
  refine Eq.trans ?_ (congrArg _ (Move.pull_andAfter_afterHom _ _).symm)
  exact (Move.pull_andAfter_assoc _ _).symm

variable {b : Aut (torus D)}

/-- **The relations along all pairs.** -/
theorem isHandleRow_run (hl : HasPlanarColourLaws D (q + 1))
    (hhead : ∀ L : List PUnit.{u + 1},
      IsHandle (frontInterval D q L) (loopBehind D q b L) 0 (2 + L.length))
    (htwo : ∀ L : List PUnit.{u + 1},
      IsLinked (twoInterval D q L) (loopTwo D q b L) 0 (4 + L.length)) :
    ∀ (g : ℕ) (L : List PUnit.{u + 1}),
      IsHandleRow (runInterval D q g L) (runLoop D q b g L) g (2 * g + L.length)
  | g, L => by
    refine ⟨fun s t s' t' h => ?_, fun {j} hj => ?_, fun {j} hj => ?_⟩
    · exact ((hl.self 0).commute_intervalTwist (i := D.unit) (newestEnds q g L) s t s' t' h).map
        (pairsMove D q g L).pull
    · obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
      rcases (show j < g ∨ j = g by omega) with hj' | rfl
      · have h := ((isHandleRow_run hl hhead htwo g
          (PUnit.unit :: PUnit.unit :: L)).handle hj').map
          ((pairFront D q L).andAfter (pairsRun D (loops q g))).pull
          (I' := runInterval D q (g + 1) L) (i := 0) (k := j) (by simp; omega)
          (fun s t _ => by rw [pull_runInterval_succ]; simp only [Nat.mul_zero, Nat.zero_add]; rfl)
          (by omega)
        rw [pull_runLoop_succ b hj' L] at h
        rw [show 2 * (g + 1) + L.length =
          2 * 0 + (2 * g + (PUnit.unit :: PUnit.unit :: L).length) by simp; omega]
        exact h
      · have h := (hhead L).map
          ((carryHom (α_ _ _ _)).comp (afterHom _ (pairsRun D (loops q j))))
          (I' := runInterval D q (j + 1) L) (i := j) (k := j) (by omega)
          (fun s t _ => carryHom_frontInterval j L s t) (by omega)
        rw [show 2 * (j + 1) + L.length = 2 * j + (2 + L.length) by omega, runLoop,
          show j + 1 - 1 - j = 0 by omega]
        erw [← carryHom_assoc_middle _ _ _ (torusLoopHom D q b)]
        exact h
    · obtain ⟨g, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      rcases (show j + 1 < g + 1 ∨ j = g by omega) with hj' | rfl
      · have h := ((isHandleRow_run hl hhead htwo (g + 1)
          (PUnit.unit :: PUnit.unit :: L)).linked hj').map
          ((pairFront D q L).andAfter (pairsRun D (loops q (g + 1)))).pull
          (I' := runInterval D q (g + 2) L) (i := 0) (k := j) (by simp; omega)
          (fun s t _ => by rw [pull_runInterval_succ]; simp only [Nat.mul_zero, Nat.zero_add]; rfl)
          (by omega)
        rw [pull_runLoop_succ b hj' L] at h
        rw [show 2 * (g + 2) + L.length =
          2 * 0 + (2 * (g + 1) + (PUnit.unit :: PUnit.unit :: L).length) by simp; omega]
        exact h
      · have h := (htwo L).map
          ((carryHom (whiskerLeftIso _ (α_ _ _ _))).comp ((carryHom (α_ _ _ _)).comp
            (afterHom _ (pairsRun D (loops q j)))))
          (I' := runInterval D q (j + 2) L) (i := j) (k := j) (by omega)
          (fun s t _ => carryHom_twoInterval j L s t) (by omega)
        rw [show 2 * (j + 2) + L.length = 2 * j + (4 + L.length) by omega, runLoop,
          show j + 2 - 1 - (j + 1) = 0 by omega]
        refine Eq.mp (congrArg (fun z => IsLinked (runInterval D q (j + 2) L) z j
          (2 * j + (4 + L.length))) ?_) h
        refine (congrArg (carryHom _) (carryHom_assoc_middle _ _ _ _)).trans ?_
        refine (carryHom_whiskerLeft_beforeHom _ _ _).trans ?_
        exact congrArg _ (carryHom_assoc_first _ _ _ _)
  termination_by g => g

end BordismPresentation.Push
