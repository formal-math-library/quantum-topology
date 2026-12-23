/-
The cabled homology from the cables with one marked copy.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.World

/-!
# The cabled homology through the marked copy

The map `Ω` takes a class by a dotted annulus along the component to a cable with a marked copy
and then applies `X e`.  It sends the relators of the cabled homology to kept relators, does not
change the class in the cabled homology and fixes the images of the dot on the marked copy.  So
the cabled homology is the image of this dot modulo the kept relators.

## Main definitions and results

* `Lasagna.markEnd`: the map `Ω`.
* `Lasagna.keptRelators_le_span`: kept relators are relators of the cabled homology.
* `Lasagna.span_le_comap_markEnd`: `Ω` takes relators to kept relators.
* `Lasagna.mkQ_markEnd`, `Lasagna.keptMk_markEnd_dotEnd`: it keeps classes and fixes dotted ones.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

attribute [local instance] optionOrder

variable {F : Type} [Field F] [CharZero F] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{0} F 2} {T : Knot.Tube L} {α : Fin m → ℤ}
  (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (i : Fin m) (s : Bool)
  (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1))

/-- The class in the cabled homology. -/
abbrev cabledMk : CableSum A T α →ₗ[F] CableSum A T α ⧸ Submodule.span F (cabledRelators A T α) :=
  Submodule.mkQ _

/-- The dotted annulus along the component. -/
def raiseEnd : Module.End F (CableSum A T α) :=
  toLevels fun k => lev (k.raise i) ∘ₗ A.bornMap T k.1 i x

/-- The map `Ω`: a dotted annulus, then `X e`. -/
def markEnd : Module.End F (CableSum A T α) :=
  dottedTurnEnd hfac i s x ∘ₗ raiseEnd i x

omit [CharZero F] in
theorem raiseEnd_lev (k : Multiplicity α) (v : CableSpaces A T k.1) :
    raiseEnd i x (lev (A := A) (T := T) k v) = lev (k.raise i) (A.bornMap T k.1 i x v) := by
  rw [raiseEnd, toLevels_lev]
  rfl

omit [CharZero F] in
/-- A permutation does not change the class in the cabled homology. -/
theorem cabledMk_permMap (k : Multiplicity α) (σ : CablePerm k.1) (v : CableSpaces A T k.1) :
    cabledMk (lev k (A.permMap (hfac k.1) σ v)) = cabledMk (lev (A := A) (T := T) k v) := by
  obtain ⟨b, E, hb, hE, -⟩ := A.exists_braid_strandDot (T := T) σ
  rw [← hb, ← Theory.totalMap_eq_permMap hfac hE]
  induction v using DirectSum.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | of d u =>
    rw [Theory.totalMap_of, lev_of, lev_of]
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    exact Submodule.subset_span (Or.inl ⟨k, b, E, d, u, hE, rfl⟩)

omit [CharZero F] in
variable {x} in
/-- A dotted annulus does not change the class in the cabled homology. -/
theorem cabledMk_bornMap (hx : A.IsDot x) (k : Multiplicity α) (j : Fin m)
    (v : CableSpaces A T k.1) :
    cabledMk (lev (k.raise j) (A.bornMap T k.1 j x v)) = cabledMk (lev (A := A) (T := T) k v) := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k.1 j
  rw [Theory.bornMap, ← A.dotMap_eq_strandDot_born_comp_bareMap hE true Even.zero]
  induction v using DirectSum.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | of d u =>
    rw [Theory.dotMap_of, lev_of, lev_of]
    refine ((Submodule.Quotient.eq _).2 ?_).symm
    exact Submodule.subset_span (Or.inr (Or.inl ⟨k, j, E, x, d, u, hx, hE, rfl⟩))

omit [CharZero F] in
/-- A bare annulus gives zero in the cabled homology. -/
theorem cabledMk_bareMap (k : Multiplicity α) (j : Fin m) (v : CableSpaces A T k.1) :
    cabledMk (lev (k.raise j) (A.bareMap T k.1 j v)) = 0 := by
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k.1 j
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hq := Theory.degree_disc hUc
  have hp : Even (U.surface.degree 2 fun e : Empty => e.elim).1 := by rw [hq]; exact Even.zero
  have hlow : ∀ (q : ℤ × ℤ) (u : A.space roundUnknot q), q = (0, -1) →
      cabledMk (lev (k.raise j) (A.dotMap E u v)) = 0 := by
    rintro q u rfl
    induction v using DirectSum.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc, add_zero]
    | of d w =>
      rw [Theory.dotMap_of, lev_of]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr (Or.inr
        ⟨k, j, E, -1, u, d, w, by norm_num, hE, rfl⟩)))
  have h := hlow _ (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) hq
  rwa [A.dotMap_eq_strandDot_born_comp_bareMap hE true hp,
    A.strandDot_disc _ hUc hUf hUn, LinearMap.id_comp] at h

omit [CharZero F] in
variable {x} in
/-- **Kept relators are relators of the cabled homology.** -/
theorem keptRelators_le_span (hx : A.IsDot x) :
    keptRelators hfac i s x ≤ Submodule.span F (cabledRelators A T α) := by
  have h := keptRelators_le_ker hfac x (i := i) (s := s) (cabledMk (A := A) (T := T) (α := α))
    (fun k _ j v => cabledMk_bornMap hx k j v) (fun k _ j v => cabledMk_bareMap k j v)
    fun k _ σ _ v => cabledMk_permMap hfac k σ v
  rwa [Submodule.ker_mkQ] at h

omit [CharZero F] in
variable {x} in
/-- **`Ω` keeps classes of the cabled homology.** -/
theorem mkQ_markEnd (hx : A.IsDot x) (y : CableSum A T α) :
    cabledMk (markEnd hfac i s x y) = cabledMk y := by
  induction y using cableSum_induction with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hlev k v =>
    rw [markEnd, LinearMap.comp_apply, raiseEnd_lev,
      dottedTurnEnd_lev hfac x (one_le_sideCount_addPair_self k.1 i s), cabledMk_permMap,
      cabledMk_bornMap hx (k.raise i), cabledMk_bornMap hx]

omit [CharZero F] in
/-- `Ω` ends in the image of the dot. -/
theorem markEnd_mem_range (y : CableSum A T α) :
    markEnd hfac i s x y ∈ LinearMap.range (dotEnd (A := A) (T := T) (α := α) i s x) := by
  rw [markEnd, LinearMap.comp_apply, dottedTurnEnd_eq]
  exact LinearMap.mem_range_self _ _

variable (hA : A.IsKhRTwo) (hsad : HasSaddleRelation A T x)

omit [CharZero F] in
/-- `X e` takes the relators of `e` to kept relators. -/
theorem turnRelators_le_comap_dottedTurnEnd :
    turnRelators (α := α) hfac i s x ≤
      LinearMap.ker (keptMk hfac i s x ∘ₗ dottedTurnEnd hfac i s x) := by
  refine sup_le (fun y hy => ?_) ?_
  · have h0 := keptMk_turnEnd_congr hfac i s x (y := y) (z := 0)
      (by rw [map_zero]; exact (Submodule.Quotient.mk_eq_zero _).2 hy)
    have h1 := keptMk_dotEnd_congr hfac i s x h0
    rw [LinearMap.mem_ker, LinearMap.comp_apply, dottedTurnEnd_eq, h1]
    simp
  · rintro _ ⟨y, rfl⟩
    have h1 := keptMk_dotEnd_congr hfac i s x
      ((keptMk_turnEnd_turnEnd hfac i s x y).trans (map_zero _).symm)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, dottedTurnEnd_eq, h1]
    simp

include hA hsad in
variable {x} in
/-- The dotted annulus along the component takes relators to those of `e`. -/
theorem span_le_comap_raiseEnd (hx : A.IsDot x) :
    Submodule.span F (cabledRelators A T α) ≤
      LinearMap.ker (turnMk hfac i s x ∘ₗ raiseEnd i x) := by
  have hker : keptRelators (α := α) hfac i s x ≤ turnRelators hfac i s x := le_sup_left
  have hmark : ∀ k : Multiplicity α, 1 ≤ sideCount s (k.raise i).1 i := fun k =>
    one_le_sideCount_addPair_self k.1 i s
  refine Submodule.span_le.2 ?_
  rintro _ (⟨k, b, E, d, v, hE, rfl⟩ | ⟨k, j, E, y, d, v, hy, hE, rfl⟩ |
    ⟨k, j, E, n, y, d, v, hn, hE, rfl⟩) <;>
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
  · rw [← lev_of, ← lev_of, ← Theory.totalMap_of, Theory.totalMap_eq_permMap hfac hE, map_sub,
      map_sub, sub_eq_zero, raiseEnd_lev, raiseEnd_lev, ← Theory.permMap_bornMap hfac _ _ Even.zero]
    exact (turnMk_permMap hfac x (k := k.raise i) (hmark k) _ hsad _).symm
  · obtain rfl := Theory.isDot_unique hA.hasUnlinkValues hx hy
    suffices h : turnMk hfac i s x (raiseEnd i x
        (lev k (DirectSum.of (fun d => A.space (cable T k.1) d) d v) - lev (k.raise j)
          (A.dotMap E x (DirectSum.of (fun d => A.space (cable T k.1) d) d v)))) = 0 by
      rw [Theory.dotMap_of, lev_of, lev_of] at h
      exact h
    rw [A.dotMap_eq_strandDot_born_comp_bareMap hE true Even.zero]
    change turnMk hfac i s x (raiseEnd i x (lev k _ -
      lev (k.raise j) (A.bornMap T k.1 j x _))) = 0
    rw [map_sub, map_sub, sub_eq_zero, raiseEnd_lev, raiseEnd_lev]
    refine ((Submodule.Quotient.eq _).2 (hker ?_)).symm
    rw [← Submodule.Quotient.eq]
    rcases eq_or_ne i j with rfl | hij
    · exact keptMk_born hfac x (k := k.raise i) (hmark k) _ i
    · rw [lev_congr (k := (k.raise j).raise i) (l := (k.raise i).raise j)
        (sigma_bornMap_comm hij Even.zero x _)]
      exact keptMk_born hfac x (k := k.raise i) (hmark k) _ j
  · obtain ⟨c, hc⟩ := Theory.exists_dotMap_eq_smul_bareMap hA.hasUnlinkValues hE
      (show n < 1 by norm_num at hn; exact hn) y
    suffices h : turnMk hfac i s x (raiseEnd i x (lev (k.raise j)
          (A.dotMap E y (DirectSum.of (fun d => A.space (cable T k.1) d) d v)))) = 0 by
      rw [Theory.dotMap_of, lev_of] at h
      exact h
    rw [hc, LinearMap.smul_apply]
    change turnMk hfac i s x (raiseEnd i x (lev (k.raise j) (c • A.bareMap T k.1 j _))) = 0
    rw [map_smul, map_smul, map_smul, raiseEnd_lev]
    refine smul_eq_zero_of_right _ ?_
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨g, hg, -, habs⟩ := Theory.exists_permMap_bareMap_bareMap hfac k.1 i
      set u := DirectSum.of (fun d => A.space (cable T k.1) d) d v
      have e : A.bornMap T (addPair k.1 i) i x (A.bareMap T k.1 i u) =
          A.permMap (hfac _) g (A.bareMap T (addPair k.1 i) i (A.bornMap T k.1 i x u)) := by
        rw [show A.bareMap T (addPair k.1 i) i (A.bornMap T k.1 i x u) =
            A.strandDot T (Strand.old i (Strand.newPos k.1 i)) x
              (A.bareMap T (addPair k.1 i) i (A.bareMap T k.1 i u)) from LinearMap.congr_fun
          (A.bareMap_comp_strandDot (T := T) i (Strand.newPos k.1 i) Even.zero x)
          (A.bareMap T k.1 i u)]
        rw [Theory.permMap_strandDot hfac _ _ Even.zero, habs]
        exact (congrArg (fun a => A.strandDot T a x
          (A.bareMap T (addPair k.1 i) i (A.bareMap T k.1 i u))) (hg true).1).symm
      rw [e, turnMk_permMap hfac x (k := (k.raise i).raise i) (hmark (k.raise i)) _ hsad]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hker ((Submodule.Quotient.mk_eq_zero _).1
        (keptMk_bare hfac x (k := k.raise i) (hmark k) _ i)))
    · rw [lev_congr (k := (k.raise j).raise i) (l := (k.raise i).raise j)
        (sigma_bornMap_bareMap_comm hij Even.zero x _)]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hker ((Submodule.Quotient.mk_eq_zero _).1
        (keptMk_bare hfac x (k := k.raise i) (hmark k) _ j)))

include hA hsad in
variable {x} in
/-- **`Ω` takes relators to kept relators.** -/
theorem span_le_comap_markEnd (hx : A.IsDot x) :
    Submodule.span F (cabledRelators A T α) ≤
      LinearMap.ker (keptMk hfac i s x ∘ₗ markEnd hfac i s x) := fun _ hy =>
  turnRelators_le_comap_dottedTurnEnd hfac i s x
    ((Submodule.Quotient.mk_eq_zero _).1 (span_le_comap_raiseEnd hfac i s hA hsad hx hy))

omit [CharZero F] in
include hsad in
/-- **`Ω` fixes the images of the dot** modulo the kept relators, in `KhR₂`. -/
theorem keptMk_markEnd_dotEnd (hsq : ∀ k (a : Strand k), A.strandDot T a x ∘ₗ A.strandDot T a x = 0)
    (y : CableSum A T α) :
    keptMk hfac i s x (markEnd hfac i s x (dotEnd i s x y)) =
      keptMk hfac i s x (dotEnd i s x y) := by
  induction y using cableSum_induction with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hlev k v =>
    by_cases h : 1 ≤ sideCount s k.1 i
    swap
    · simp [dotEnd, h]
    rw [dotEnd_lev x h]
    set w := A.strandDot T (Strand.marked s h) x v
    have hXw : dotEnd i s x (lev (A := A) (T := T) k w) = 0 := by
      rw [dotEnd_lev x h]
      exact (congrArg (lev k) (LinearMap.congr_fun (hsq _ _) v)).trans (map_zero _)
    have e := keptMk_dottedTurn_add_turn hfac x h w hsad
    rw [hXw, map_zero, map_zero, add_zero] at e
    rw [markEnd, LinearMap.comp_apply, raiseEnd_lev, dottedTurnEnd_eq]
    refine Eq.trans ?_ e
    rw [dottedTurnEnd_eq]
    exact keptMk_dotEnd_congr hfac i s x
      (keptMk_turn_born hfac x h w i)

end Lasagna

end
