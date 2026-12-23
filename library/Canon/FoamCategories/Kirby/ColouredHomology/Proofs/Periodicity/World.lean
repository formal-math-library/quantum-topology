/-
One marked copy of a component in the cables of a class.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Levels
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Saddle
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SwapLabels

/-!
# The cables with one marked copy

Fix a component `i` and a direction.  In the cables of a class with a copy of the component of
this direction mark the first one, `P`.  The kept relators are those of dotted and bare annuli and
of the permutations that fix `P`.  Modulo them the dot `X` on `P` and the bare annulus followed by
the exchange of `P` with its like new strand, `e`, satisfy `X e + e X = 1` by the saddle relation.

## Main definitions and results

* `Lasagna.keptRelators`, `Lasagna.turnRelators`: the relators, without and with those of `e`.
* `Lasagna.turnEnd`, `Lasagna.dottedTurnEnd`, `Lasagna.dotEnd`: `e`, `X e` and `X`.
* `Lasagna.keptMk_dottedTurn_add_turn`: `X e + e X = 1`.
* `Lasagna.turnMk_permMap`: modulo `e` no permutation is seen.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

variable {F : Type} [Field F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The number of copies of the `i`-th component of one direction, `true` for that of the
component. -/
def sideCount (s : Bool) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : ℕ :=
  bif s then k.1 i else k.2 i

namespace Strand

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- The first copy of one direction. -/
def marked (s : Bool) (h : 1 ≤ sideCount s k i) : Strand k :=
  ⟨i, match s, h with
    | true, h => Sum.inl ⟨0, h⟩
    | false, h => Sum.inr ⟨0, h⟩⟩

theorem code_marked (s : Bool) (h : 1 ≤ sideCount s k i) : (marked s h).code = (i, s, 0) := by
  cases s <;> rfl

theorem direction_marked (s : Bool) (h : 1 ≤ sideCount s k i) :
    (marked s h).direction = (born k i s).direction := by
  cases s <;> rfl

end Strand

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {s : Bool}

/-- A further pair keeps a copy marked. -/
theorem one_le_sideCount_addPair (j : Fin m) (h : 1 ≤ sideCount s k i) :
    1 ≤ sideCount s (addPair k j) i := by
  cases s
  exacts [h.trans (Strand.le_addPair k j i).2, h.trans (Strand.le_addPair k j i).1]

variable (k i s) in
/-- A pair along the component marks a copy. -/
theorem one_le_sideCount_addPair_self : 1 ≤ sideCount s (addPair k i) i := by
  cases s <;> simp [sideCount, addPair]

/-- The marked copy stays the same. -/
theorem Strand.old_marked (j : Fin m) (h : 1 ≤ sideCount s k i) :
    Strand.old j (Strand.marked s h) = Strand.marked s (one_le_sideCount_addPair j h) :=
  Strand.code_injective (by rw [Strand.code_old, Strand.code_marked, Strand.code_marked])

/-- The exchange of the marked copy with the like new one exists. -/
theorem exists_turnPerm (h : 1 ≤ sideCount s k i) : ∃ τ : CablePerm (addPair k i), τ * τ = 1 ∧
    τ.onStrands = Equiv.swap (Strand.old i (Strand.marked s h)) (Strand.born k i s) :=
  exists_onStrands_eq_swap (Strand.fst_born s).symm (Strand.isLeft_eq (by
    rw [Strand.direction_old, Strand.direction_marked]))

/-- The exchange of the marked copy with the like new one. -/
def turnPerm (h : 1 ≤ sideCount s k i) : CablePerm (addPair k i) :=
  (exists_turnPerm h).choose

theorem turnPerm_spec (h : 1 ≤ sideCount s k i) : turnPerm h * turnPerm h = 1 ∧
    (turnPerm h).onStrands = Equiv.swap (Strand.old i (Strand.marked s h)) (Strand.born k i s) :=
  (exists_turnPerm h).choose_spec

variable {A : Theory.{0} F 2} {T : Knot.Tube L} {α : Fin m → ℤ}
  (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (i : Fin m) (s : Bool)
  (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1))

/-- **The kept relators**: dotted annuli are identities, bare ones zero and the permutations
that fix the marked copy are identities. -/
def keptRelators : Submodule F (CableSum A T α) :=
  Submodule.span F
    ({y | ∃ (k : Multiplicity α) (_ : 1 ≤ sideCount s k.1 i) (j : Fin m) (v : CableSpaces A T k.1),
        y = lev (k.raise j) (A.bornMap T k.1 j x v) - lev k v} ∪
      ({y | ∃ (k : Multiplicity α) (_ : 1 ≤ sideCount s k.1 i) (j : Fin m)
          (v : CableSpaces A T k.1), y = lev (k.raise j) (A.bareMap T k.1 j v)} ∪
        {y | ∃ (k : Multiplicity α) (h : 1 ≤ sideCount s k.1 i) (σ : CablePerm k.1)
          (v : CableSpaces A T k.1), σ.onStrands (Strand.marked s h) = Strand.marked s h ∧
          y = lev k (A.permMap (hfac k.1) σ v) - lev k v}))

open scoped Classical in
/-- The bare annulus followed by the exchange of the marked copy with the like new strand. -/
def turnEnd : Module.End F (CableSum A T α) :=
  toLevels fun k => if h : 1 ≤ sideCount s k.1 i then
    lev (k.raise i) ∘ₗ A.permMap (hfac _) (turnPerm h) ∘ₗ A.bareMap T k.1 i else 0

open scoped Classical in
/-- The dotted annulus followed by that exchange. -/
def dottedTurnEnd : Module.End F (CableSum A T α) :=
  toLevels fun k => if h : 1 ≤ sideCount s k.1 i then
    lev (k.raise i) ∘ₗ A.permMap (hfac _) (turnPerm h) ∘ₗ A.bornMap T k.1 i x else 0

open scoped Classical in
/-- The dot on the marked copy. -/
def dotEnd : Module.End F (CableSum A T α) :=
  toLevels fun k => if h : 1 ≤ sideCount s k.1 i then
    lev k ∘ₗ A.strandDot T (Strand.marked s h) x else 0

/-- The kept relators and the images of the bare annulus with the exchange. -/
def turnRelators : Submodule F (CableSum A T α) :=
  keptRelators hfac i s x ⊔ LinearMap.range (turnEnd hfac i s)

/-- The class modulo the kept relators. -/
abbrev keptMk : CableSum A T α →ₗ[F] CableSum A T α ⧸ keptRelators (α := α) hfac i s x :=
  Submodule.mkQ _

/-- The class modulo the relators with those of the exchange. -/
abbrev turnMk : CableSum A T α →ₗ[F] CableSum A T α ⧸ turnRelators (α := α) hfac i s x :=
  Submodule.mkQ _

variable {i s} {k : Multiplicity α} (h : 1 ≤ sideCount s k.1 i) (v : CableSpaces A T k.1)

theorem turnEnd_lev : turnEnd hfac i s (lev k v) =
    lev (k.raise i) (A.permMap (hfac _) (turnPerm h) (A.bareMap T k.1 i v)) := by
  rw [turnEnd, toLevels_lev, dif_pos h]
  rfl

theorem dottedTurnEnd_lev : dottedTurnEnd hfac i s x (lev k v) =
    lev (k.raise i) (A.permMap (hfac _) (turnPerm h) (A.bornMap T k.1 i x v)) := by
  rw [dottedTurnEnd, toLevels_lev, dif_pos h]
  rfl

theorem dotEnd_lev :
    dotEnd i s x (lev (A := A) (T := T) k v) = lev k (A.strandDot T (Strand.marked s h) x v) := by
  rw [dotEnd, toLevels_lev, dif_pos h]
  rfl

omit h in
theorem lev_eq_zero_of_not (h : ¬1 ≤ sideCount s k.1 i) :
    turnEnd hfac i s (lev k v) = 0 ∧ dottedTurnEnd hfac i s x (lev k v) = 0 ∧
      dotEnd i s x (lev (A := A) (T := T) k v) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [turnEnd, toLevels_lev, dif_neg h, LinearMap.zero_apply]
  · rw [dottedTurnEnd, toLevels_lev, dif_neg h, LinearMap.zero_apply]
  · rw [dotEnd, toLevels_lev, dif_neg h, LinearMap.zero_apply]

include h in
theorem keptMk_born (j : Fin m) :
    keptMk hfac i s x (lev (k.raise j) (A.bornMap T k.1 j x v)) = keptMk hfac i s x (lev k v) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl ⟨k, h, j, v, rfl⟩))

include h in
theorem keptMk_bare (j : Fin m) :
    keptMk hfac i s x (lev (k.raise j) (A.bareMap T k.1 j v)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr (Or.inl ⟨k, h, j, v, rfl⟩)))

theorem keptMk_perm (σ : CablePerm k.1)
    (hσ : σ.onStrands (Strand.marked s h) = Strand.marked s h) :
    keptMk hfac i s x (lev k (A.permMap (hfac k.1) σ v)) = keptMk hfac i s x (lev k v) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inr (Or.inr ⟨k, h, σ, v, hσ, rfl⟩)))

/-- A map kills the kept relators when it respects their generators. -/
theorem keptRelators_le_ker {M : Type} [AddCommGroup M] [Module F M]
    (g : CableSum A T α →ₗ[F] M)
    (hborn : ∀ (k : Multiplicity α) (_ : 1 ≤ sideCount s k.1 i) j v,
      g (lev (k.raise j) (A.bornMap T k.1 j x v)) = g (lev k v))
    (hbare : ∀ (k : Multiplicity α) (_ : 1 ≤ sideCount s k.1 i) j v,
      g (lev (k.raise j) (A.bareMap T k.1 j v)) = 0)
    (hperm : ∀ (k : Multiplicity α) (h : 1 ≤ sideCount s k.1 i) (σ : CablePerm k.1),
      σ.onStrands (Strand.marked s h) = Strand.marked s h → ∀ v,
      g (lev k (A.permMap (hfac k.1) σ v)) = g (lev k v)) :
    keptRelators hfac i s x ≤ LinearMap.ker g := by
  refine Submodule.span_le.2 ?_
  rintro y (⟨k, h, j, v, rfl⟩ | ⟨k, h, j, v, rfl⟩ | ⟨k, h, σ, v, hσ, rfl⟩) <;>
    rw [SetLike.mem_coe, LinearMap.mem_ker]
  · rw [map_sub, hborn k h, sub_self]
  · exact hbare k h j v
  · rw [map_sub, hperm k h σ hσ, sub_self]

/-- The exchange beside a further pair along another component. -/
theorem sigma_turnPerm_congr {j : Fin m} (hij : i ≠ j)
    {w : CableSpaces A T (addPair (addPair k.1 j) i)}
    {w' : CableSpaces A T (addPair (addPair k.1 i) j)}
    (hw : (⟨_, w⟩ : Σ q, CableSpaces A T q) = ⟨_, w'⟩) :
    (⟨_, A.permMap (hfac _) (turnPerm (one_le_sideCount_addPair j h)) w⟩ :
        Σ q, CableSpaces A T q) =
      ⟨_, A.permMap (hfac _) ((turnPerm h).withPair j) w'⟩ := by
  refine sigma_permMap_swap_congr hfac (turnPerm_spec _).2
    (CablePerm.withPair_swap (turnPerm_spec h).2 j) ?_ ?_ hw
  · rw [Strand.code_old, Strand.code_old, Strand.code_old, Strand.code_marked, Strand.code_marked]
  · rw [Strand.code_old, Strand.code_born, Strand.code_born]
    cases s <;> simp [addPair, hij]

/-- **An exchange after two annuli** along the component: the first one takes it over. -/
theorem exists_turn_bareMap_bareMap :
    ∃ g : CablePerm (addPair (addPair k.1 i) i),
      g.onStrands (Strand.marked s (one_le_sideCount_addPair i (one_le_sideCount_addPair i h))) =
        Strand.marked s (one_le_sideCount_addPair i (one_le_sideCount_addPair i h)) ∧
      g.onStrands (Strand.newPos (addPair k.1 i) i) = Strand.old i (Strand.newPos k.1 i) ∧
      ∀ w, A.permMap (hfac _) (turnPerm (one_le_sideCount_addPair i h))
          (A.bareMap T (addPair k.1 i) i (A.bareMap T k.1 i w)) =
        A.permMap (hfac _) g (A.bareMap T (addPair k.1 i) i
          (A.permMap (hfac _) (turnPerm h) (A.bareMap T k.1 i w))) := by
  obtain ⟨g, hg, hgo, habs⟩ := Theory.exists_permMap_bareMap_bareMap hfac k.1 i
  have hgP : g.onStrands (Strand.old i (Strand.old i (Strand.marked s h))) =
      Strand.old i (Strand.old i (Strand.marked s h)) := hgo _
  refine ⟨g, ?_, (hg true).2, fun w => ?_⟩
  · rwa [Strand.old_marked, Strand.old_marked] at hgP
  · have e : g * (turnPerm h).withPair i = turnPerm (one_le_sideCount_addPair i h) * g := by
      refine CablePerm.mul_swap (CablePerm.withPair_swap (turnPerm_spec h).2 i) ?_
      rw [(turnPerm_spec _).2, hgP, (hg s).1]
      simp only [Strand.old_marked]
    conv_lhs => rw [← habs, ← Theory.permMap_mul_apply hfac, ← e,
      Theory.permMap_mul_apply hfac]
    exact congrArg _ (Theory.permMap_bareMap hfac _ i _)

include h in
theorem keptMk_turn_bare (j : Fin m) :
    keptMk hfac i s x (turnEnd hfac i s (lev (k.raise j) (A.bareMap T k.1 j v))) = 0 := by
  rw [turnEnd_lev hfac (k := k.raise j) (one_le_sideCount_addPair j h)]
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨g, hg, -, e⟩ := exists_turn_bareMap_bareMap hfac h
    rw [show A.permMap (hfac _) (turnPerm (one_le_sideCount_addPair i h))
        (A.bareMap T (addPair k.1 i) i (A.bareMap T k.1 i v)) = _ from e v]
    rw [keptMk_perm hfac x (k := (k.raise i).raise i)
      (one_le_sideCount_addPair i (one_le_sideCount_addPair i h)) _ g hg]
    exact keptMk_bare hfac x (k := k.raise i) (one_le_sideCount_addPair i h) _ i
  · have e := (sigma_turnPerm_congr hfac h hij (A.bareMap_bareMap_of_ne T k.1 hij v)).trans
      (congrArg (fun z => (⟨_, z⟩ : Σ q, CableSpaces A T q))
        (Theory.permMap_bareMap hfac (turnPerm h) j (A.bareMap T k.1 i v)))
    rw [lev_congr (k := (k.raise j).raise i) (l := (k.raise i).raise j) e]
    exact keptMk_bare hfac x (k := k.raise i) (one_le_sideCount_addPair i h) _ j

include h in
theorem keptMk_turn_born (j : Fin m) :
    keptMk hfac i s x (turnEnd hfac i s (lev (k.raise j) (A.bornMap T k.1 j x v))) =
      keptMk hfac i s x (turnEnd hfac i s (lev k v)) := by
  rw [turnEnd_lev hfac (k := k.raise j) (one_le_sideCount_addPair j h), turnEnd_lev hfac h]
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨g, hg, hg', e⟩ := exists_turn_bareMap_bareMap hfac h
    have hfix : (turnPerm (one_le_sideCount_addPair i h)).onStrands
        (Strand.old i (Strand.newPos k.1 i)) = Strand.old i (Strand.newPos k.1 i) := by
      rw [(turnPerm_spec _).2]
      refine Equiv.swap_apply_of_ne_of_ne (fun h' => ?_) (Strand.old_ne_born _ _)
      rw [← Strand.old_marked i h] at h'
      exact Strand.old_ne_born _ _ (Strand.old_injective h').symm
    have hstep : A.bareMap T (addPair k.1 i) i (A.bornMap T k.1 i x v) =
        A.strandDot T (Strand.old i (Strand.newPos k.1 i)) x
          (A.bareMap T (addPair k.1 i) i (A.bareMap T k.1 i v)) :=
      LinearMap.congr_fun (A.bareMap_comp_strandDot i (Strand.newPos k.1 i) Even.zero x) _
    have key : A.permMap (hfac _) (turnPerm (one_le_sideCount_addPair i h))
        (A.bareMap T (addPair k.1 i) i (A.bornMap T k.1 i x v)) =
        A.permMap (hfac _) g (A.bornMap T (addPair k.1 i) i x
          (A.permMap (hfac _) (turnPerm h) (A.bareMap T k.1 i v))) := by
      rw [hstep, Theory.permMap_strandDot hfac _ _ Even.zero, hfix, e, ← hg',
        ← Theory.permMap_strandDot hfac _ _ Even.zero]
      rfl
    rw [show lev ((k.raise i).raise i) (A.permMap (hfac _)
        (turnPerm (one_le_sideCount_addPair i h))
        (A.bareMap T (addPair k.1 i) i (A.bornMap T k.1 i x v))) = _ from congrArg _ key]
    rw [keptMk_perm hfac x (k := (k.raise i).raise i)
      (one_le_sideCount_addPair i (one_le_sideCount_addPair i h)) _ g hg]
    exact keptMk_born hfac x (k := k.raise i) (one_le_sideCount_addPair i h) _ i
  · have e := (sigma_turnPerm_congr hfac h hij
      (sigma_bornMap_bareMap_comm hij.symm Even.zero x v).symm).trans
      (congrArg (fun z => (⟨_, z⟩ : Σ q, CableSpaces A T q))
        (Theory.permMap_bornMap hfac (turnPerm h) j Even.zero x (A.bareMap T k.1 i v)))
    rw [lev_congr (k := (k.raise j).raise i) (l := (k.raise i).raise j) e]
    exact keptMk_born hfac x (k := k.raise i) (one_le_sideCount_addPair i h) _ j

theorem keptMk_turn_perm (σ : CablePerm k.1)
    (hσ : σ.onStrands (Strand.marked s h) = Strand.marked s h) :
    keptMk hfac i s x (turnEnd hfac i s (lev k (A.permMap (hfac k.1) σ v))) =
      keptMk hfac i s x (turnEnd hfac i s (lev k v)) := by
  have hold : (σ.withPair i).onStrands (Strand.old i (Strand.marked s h)) =
      Strand.old i (Strand.marked s h) := by rw [(σ.withPair_spec i).1, hσ]
  have e : σ.withPair i * turnPerm h = turnPerm h * σ.withPair i := by
    refine CablePerm.mul_swap (turnPerm_spec h).2 ?_
    rw [hold, CablePerm.withPair_onStrands_born, (turnPerm_spec h).2]
  rw [turnEnd_lev hfac h, turnEnd_lev hfac h, ← Theory.permMap_bareMap hfac,
    ← Theory.permMap_mul_apply hfac, ← e, Theory.permMap_mul_apply hfac]
  refine keptMk_perm hfac x (k := k.raise i) (one_le_sideCount_addPair i h) _ _ ?_
  rw [Strand.old_marked] at hold
  exact hold

omit h v in
variable (i s) in
/-- **`e` preserves the kept relators.** -/
theorem keptRelators_le_comap_turnEnd :
    keptRelators (α := α) hfac i s x ≤ LinearMap.ker (keptMk hfac i s x ∘ₗ turnEnd hfac i s) :=
  keptRelators_le_ker hfac x _ (fun _ h j v => keptMk_turn_born hfac x h v j)
    (fun _ h j v => keptMk_turn_bare hfac x h v j)
    fun _ h σ hσ v => keptMk_turn_perm hfac x h v σ hσ

omit h v in
variable (i s) in
/-- **`X` preserves the kept relators.** -/
theorem keptRelators_le_comap_dotEnd :
    keptRelators (α := α) hfac i s x ≤ LinearMap.ker (keptMk hfac i s x ∘ₗ dotEnd i s x) := by
  refine keptRelators_le_ker hfac x _ (fun k h j v => ?_) (fun k h j v => ?_) fun k h σ hσ v => ?_
  · simp only [LinearMap.comp_apply]
    rw [dotEnd_lev x (k := k.raise j) (one_le_sideCount_addPair j h), dotEnd_lev x h]
    rw [show A.strandDot T (Strand.marked s (one_le_sideCount_addPair j h)) x
        (A.bornMap T k.1 j x v) = A.bornMap T k.1 j x (A.strandDot T (Strand.marked s h) x v) by
      rw [← Strand.old_marked]; exact Theory.bornMap_strandDot j _ Even.zero x v]
    exact keptMk_born hfac x h _ j
  · simp only [LinearMap.comp_apply]
    rw [dotEnd_lev x (k := k.raise j) (one_le_sideCount_addPair j h)]
    rw [show A.strandDot T (Strand.marked s (one_le_sideCount_addPair j h)) x
        (A.bareMap T k.1 j v) = A.bareMap T k.1 j (A.strandDot T (Strand.marked s h) x v) by
      rw [← Strand.old_marked]
      exact (LinearMap.congr_fun (A.bareMap_comp_strandDot j _ Even.zero x) v).symm]
    exact keptMk_bare hfac x h _ j
  · simp only [LinearMap.comp_apply]
    rw [dotEnd_lev x h, dotEnd_lev x h]
    rw [show A.strandDot T (Strand.marked s h) x (A.permMap (hfac k.1) σ v) =
        A.permMap (hfac k.1) σ (A.strandDot T (Strand.marked s h) x v) by
      rw [Theory.permMap_strandDot hfac _ _ Even.zero, hσ]]
    exact keptMk_perm hfac x h _ σ hσ

omit h v in
variable (i s) in
/-- `e` is well defined modulo the kept relators. -/
theorem keptMk_turnEnd_congr {y z : CableSum A T α}
    (hyz : keptMk hfac i s x y = keptMk hfac i s x z) :
    keptMk hfac i s x (turnEnd hfac i s y) = keptMk hfac i s x (turnEnd hfac i s z) := by
  have h0 := keptRelators_le_comap_turnEnd hfac i s x ((Submodule.Quotient.eq _).1 hyz)
  rwa [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub, sub_eq_zero] at h0

omit h v in
variable (i s) in
/-- `X` is well defined modulo the kept relators. -/
theorem keptMk_dotEnd_congr {y z : CableSum A T α}
    (hyz : keptMk hfac i s x y = keptMk hfac i s x z) :
    keptMk hfac i s x (dotEnd i s x y) = keptMk hfac i s x (dotEnd i s x z) := by
  have h0 := keptRelators_le_comap_dotEnd hfac i s x ((Submodule.Quotient.eq _).1 hyz)
  rwa [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_sub, sub_eq_zero] at h0

omit h v in
variable (i s) in
/-- **`e e = 0`.** -/
theorem keptMk_turnEnd_turnEnd (y : CableSum A T α) :
    keptMk hfac i s x (turnEnd hfac i s (turnEnd hfac i s y)) = 0 := by
  induction y using cableSum_induction with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hlev k v =>
    by_cases h : 1 ≤ sideCount s k.1 i
    swap
    · simp [(lev_eq_zero_of_not hfac x v h).1]
    set h₁ := one_le_sideCount_addPair i h
    set h₂ := one_le_sideCount_addPair i h₁
    rw [turnEnd_lev hfac h, turnEnd_lev hfac (k := k.raise i) h₁]
    obtain ⟨τ, hτ⟩ : ∃ τ : CablePerm (addPair (addPair k.1 i) i), τ.onStrands =
        Equiv.swap (Strand.born (addPair k.1 i) i s) (Strand.old i (Strand.born k.1 i s)) :=
      let ⟨τ, _, hτ⟩ := exists_onStrands_eq_swap (by simp) (Strand.isLeft_eq (by
        rw [Strand.direction_old, Strand.direction_born, Strand.direction_born]))
      ⟨τ, hτ⟩
    have hold : Strand.old i (Strand.old i (Strand.marked s h)) = Strand.marked s h₂ := by
      rw [Strand.old_marked, Strand.old_marked]
    have hne : ∀ c, Strand.old i (Strand.marked s h) ≠ Strand.born k.1 i c :=
      fun c => Strand.old_ne_born _ c
    have hτP : τ.onStrands (Strand.marked s h₂) = Strand.marked s h₂ := by
      rw [hτ, ← hold]
      exact Equiv.swap_apply_of_ne_of_ne (Strand.old_ne_born _ _)
        fun e => hne s (Strand.old_injective e)
    -- the two exchanges are the new one and then an exchange of the new strands
    have e : turnPerm h₁ * (turnPerm h).withPair i = τ * turnPerm h₁ := by
      refine CablePerm.mul_swap (CablePerm.withPair_swap (turnPerm_spec h).2 i) ?_
      rw [(turnPerm_spec h₁).2, hold, Strand.old_marked, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne
        (fun e => hne s (Strand.old_injective (hold.trans e.symm))) (Strand.old_ne_born _ _), hτ]
    rw [show A.permMap (hfac _) (turnPerm h₁) (A.bareMap T (addPair k.1 i) i
        (A.permMap (hfac _) (turnPerm h) (A.bareMap T k.1 i v))) =
        A.permMap (hfac _) τ (A.permMap (hfac _) (turnPerm h₁)
          (A.bareMap T (addPair k.1 i) i (A.bareMap T k.1 i v))) by
      rw [← Theory.permMap_bareMap hfac, ← Theory.permMap_mul_apply hfac, e,
        Theory.permMap_mul_apply hfac]]
    rw [keptMk_perm hfac x (k := (k.raise i).raise i) h₂ _ τ hτP]
    have := keptMk_turn_bare hfac x h v i
    rwa [turnEnd_lev hfac (k := k.raise i) h₁] at this

omit h v in
variable (i s) in
/-- **`X e` is the dotted annulus with the exchange.** -/
theorem dottedTurnEnd_eq (y : CableSum A T α) :
    dottedTurnEnd hfac i s x y = dotEnd i s x (turnEnd hfac i s y) := by
  induction y using cableSum_induction with
  | h0 => simp
  | hadd a b ha hb => simp [map_add, ha, hb]
  | hlev k v =>
    by_cases h : 1 ≤ sideCount s k.1 i
    swap
    · simp [(lev_eq_zero_of_not hfac x v h).1, (lev_eq_zero_of_not hfac x v h).2.1]
    rw [turnEnd_lev hfac h, dottedTurnEnd_lev hfac x h,
      dotEnd_lev x (k := k.raise i) (one_le_sideCount_addPair i h),
      Theory.bornMap_eq i s Even.zero x, LinearMap.comp_apply,
      Theory.permMap_strandDot hfac _ _ Even.zero, (turnPerm_spec h).2, Equiv.swap_apply_right]
    congr 2
    rw [Strand.old_marked]

variable (hsad : HasSaddleRelation A T x)

include hsad h in
/-- **`X e + e X = 1`.** -/
theorem keptMk_dottedTurn_add_turn :
    keptMk hfac i s x (dottedTurnEnd hfac i s x (lev k v)) +
      keptMk hfac i s x (turnEnd hfac i s (dotEnd i s x (lev k v))) =
        keptMk hfac i s x (lev k v) := by
  obtain ⟨b, E, hb, hE, -⟩ := A.exists_braid_strandDot (T := T) (turnPerm h)
  have hsad' := LinearMap.congr_fun (hsad k.1 (Strand.marked s h) s b E
    (Strand.direction_marked s h) hE (by rw [hb]; exact (turnPerm_spec h).2)) v
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at hsad'
  have hR : A.permMap (hfac _) (turnPerm h)
      (A.strandDot T (Strand.born k.1 i s) x (A.bareMap T k.1 i v) +
        A.strandDot T (Strand.old i (Strand.marked s h)) x (A.bareMap T k.1 i v)) =
      A.strandDot T (Strand.born k.1 i s) x (A.bareMap T k.1 i v) +
        A.strandDot T (Strand.old i (Strand.marked s h)) x (A.bareMap T k.1 i v) := by
    rw [← hb, ← Theory.totalMap_eq_permMap hfac hE]
    exact hsad'
  have hX : A.bareMap T k.1 i (A.strandDot T (Strand.marked s h) x v) =
      A.strandDot T (Strand.old i (Strand.marked s h)) x (A.bareMap T k.1 i v) :=
    LinearMap.congr_fun (A.bareMap_comp_strandDot i _ Even.zero x) v
  rw [dotEnd_lev x h, turnEnd_lev hfac h, dottedTurnEnd_lev hfac x h, ← map_add, ← map_add,
    hX, Theory.bornMap_eq i s Even.zero x, LinearMap.comp_apply, ← map_add]
  refine (congrArg (fun z => keptMk hfac i s x (lev (k.raise i) z)) hR).trans ?_
  simp only [map_add]
  rw [← hX, keptMk_bare hfac x h _ i, add_zero]
  have hborn := keptMk_born hfac x h v i
  rw [Theory.bornMap_eq i s Even.zero x, LinearMap.comp_apply] at hborn
  exact hborn

include hsad h in
/-- Modulo `e` a class is its image under `X e`. -/
theorem turnMk_dottedTurn :
    turnMk hfac i s x (dottedTurnEnd hfac i s x (lev k v)) = turnMk hfac i s x (lev k v) := by
  refine (Submodule.Quotient.eq _).2 ?_
  have e := keptMk_dottedTurn_add_turn hfac x h v hsad
  rw [← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e
  have h2 : turnEnd hfac i s (dotEnd i s x (lev k v)) ∈ turnRelators hfac i s x :=
    Submodule.mem_sup_right (LinearMap.mem_range_self _ _)
  have h3 := sub_mem (Submodule.mem_sup_left (T := LinearMap.range (turnEnd hfac i s)) e) h2
  rwa [show dottedTurnEnd hfac i s x (lev k v) + turnEnd hfac i s (dotEnd i s x (lev k v)) -
      lev k v - turnEnd hfac i s (dotEnd i s x (lev k v)) =
      dottedTurnEnd hfac i s x (lev k v) - lev k v by abel] at h3

include hsad h in
/-- **Modulo `e` no permutation is seen.** -/
theorem turnMk_permMap (σ : CablePerm k.1) :
    turnMk hfac i s x (lev k (A.permMap (hfac k.1) σ v)) = turnMk hfac i s x (lev k v) := by
  rw [← turnMk_dottedTurn hfac x h _ hsad, ← turnMk_dottedTurn hfac x h v hsad,
    dottedTurnEnd_lev hfac x h, dottedTurnEnd_lev hfac x h]
  set τ := turnPerm h
  have hfix : (τ * σ.withPair i * τ).onStrands (Strand.old i (Strand.marked s h)) =
      Strand.old i (Strand.marked s h) := by
    rw [CablePerm.onStrands_mul, CablePerm.onStrands_mul, (turnPerm_spec h).2,
      Equiv.swap_apply_left, CablePerm.withPair_onStrands_born, Equiv.swap_apply_right]
  have e : A.permMap (hfac _) τ (A.bornMap T k.1 i x (A.permMap (hfac k.1) σ v)) =
      A.permMap (hfac _) (τ * σ.withPair i * τ)
        (A.permMap (hfac _) τ (A.bornMap T k.1 i x v)) := by
    rw [← Theory.permMap_bornMap hfac _ _ Even.zero, ← Theory.permMap_mul_apply hfac,
      ← Theory.permMap_mul_apply hfac, mul_assoc (τ * σ.withPair i), (turnPerm_spec h).1, mul_one]
  rw [show lev (k.raise i) (A.permMap (hfac _) τ (A.bornMap T k.1 i x
    (A.permMap (hfac k.1) σ v))) = _ from congrArg _ e]
  refine (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left (Submodule.subset_span
    (Or.inr (Or.inr ⟨k.raise i, one_le_sideCount_addPair i h, _, _, ?_, rfl⟩))))
  rw [Strand.old_marked] at hfix
  exact hfix

end Lasagna

end
