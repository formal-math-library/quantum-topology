import Canon.GroupTheory.Coxeter.Parabolic
import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.Coxeter.Deligne.Arrangement

/-!
# The subsystem on a set of generators

For a set `T` of indices the Coxeter group of `M.restrict T` embeds into that of `M`, its action
on `V*` is the action of `M` seen in the coordinates of `T`, and its lengths are those of `M`.

* `CoxeterMatrix.dualTitsRepresentation_restrictHom`: the action in the coordinates of `T`.
* `CoxeterMatrix.dualTitsRepresentation_restrictHom_eq_self`: forms vanishing on `T` are fixed.
* `CoxeterMatrix.restrictHom_injective`, `CoxeterMatrix.range_restrictHom`: the embedding.
* `CoxeterMatrix.length_restrictHom`: lengths are preserved.
* `CoxeterMatrix.restrictBraidHom`: the map of Artin groups.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B)

/-- The Cartan matrix of a subsystem is the submatrix. -/
theorem geometricCartanMatrix_restrict (r s : T) :
    (M.restrict T).geometricCartanMatrix r s = M.geometricCartanMatrix r s := rfl

/-- The embedding sends a simple reflection to the one of the same index. -/
theorem restrictHom_simple (s : T) :
    M.toCoxeterSystem.restrictHom T ((M.restrict T).simple s) = M.simple s := by
  rw [← toCoxeterSystem_simple, ← toCoxeterSystem_simple]
  exact CoxeterSystem.lift_apply_simple _ _ s

/-- The map of Artin groups induced by a set of indices. -/
def restrictBraidHom : (M.restrict T).BraidGroup →* M.BraidGroup :=
  BraidGroup.lift (M := M.restrict T) (fun s => M.braidGenerator s) fun i i' => by
    have h : ∀ a b : T, ((CoxeterSystem.braidWord (M.restrict T) a b).map fun s : T =>
        M.braidGenerator s) = (CoxeterSystem.braidWord M a.1 b.1).map M.braidGenerator := by
      intro a b
      have hm : (M.restrict T) a b = M a.1 b.1 := rfl
      simp only [CoxeterSystem.braidWord, hm]
      generalize M a.1 b.1 = m
      induction m generalizing a b with
      | zero => simp [CoxeterSystem.alternatingWord]
      | succ m ih =>
        simp [CoxeterSystem.alternatingWord, List.concat_eq_append, ih b a rfl]
    rw [h, h]
    exact M.braidGenerator_braidWord i i'

/-- The map of Artin groups sends a generator to the one of the same index. -/
theorem restrictBraidHom_braidGenerator (s : T) :
    M.restrictBraidHom T ((M.restrict T).braidGenerator s) = M.braidGenerator s :=
  BraidGroup.lift_braidGenerator _ _ s

/-- The maps of Artin groups and of Coxeter groups commute with the projections. -/
theorem toCoxeterGroup_restrictBraidHom (g : (M.restrict T).BraidGroup) :
    BraidGroup.toCoxeterGroup M (M.restrictBraidHom T g) =
      M.toCoxeterSystem.restrictHom T (BraidGroup.toCoxeterGroup (M.restrict T) g) := by
  refine DFunLike.congr_fun (f := (BraidGroup.toCoxeterGroup M).comp (M.restrictBraidHom T))
    (g := (M.toCoxeterSystem.restrictHom T).comp (BraidGroup.toCoxeterGroup (M.restrict T)))
    (BraidGroup.hom_ext fun s => ?_) g
  simp [restrictBraidHom_braidGenerator, restrictHom_simple]

/-- The image of the embedding is the parabolic subgroup. -/
theorem range_restrictHom :
    (M.toCoxeterSystem.restrictHom T).range = M.toCoxeterSystem.parabolicSubgroup T := by
  rw [MonoidHom.range_eq_map, ← (M.restrict T).toCoxeterSystem.subgroup_closure_range_simple,
    MonoidHom.map_closure, CoxeterSystem.parabolicSubgroup, ← Set.range_comp]
  congr 1
  ext w
  simp [Function.comp_def, toCoxeterSystem_simple, restrictHom_simple]

variable [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
/-- In the coordinates of `T` the group of the subsystem acts as it does on its own `V*`. -/
theorem dualTitsRepresentation_restrictHom (w : (M.restrict T).Group) (f : B → ℝ) (s : T) :
    M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom T w) f s =
      (M.restrict T).dualTitsRepresentation w (fun r => f r) s := by
  induction w using (M.restrict T).toCoxeterSystem.simple_induction_left generalizing s with
  | one => simp
  | mul_simple_left g i ih =>
    simp only [toCoxeterSystem_simple, map_mul, restrictHom_simple, Module.End.mul_apply,
      dualTitsRepresentation_simple_apply', ih, geometricCartanMatrix_restrict]

omit [Fintype B] [DecidableEq B] in
/-- A form vanishing on `T` is fixed by the group of the subsystem. -/
theorem dualTitsRepresentation_restrictHom_eq_self (w : (M.restrict T).Group) {f : B → ℝ}
    (hf : ∀ s ∈ T, f s = 0) :
    M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom T w) f = f := by
  induction w using (M.restrict T).toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left g i ih =>
    funext r
    simp [toCoxeterSystem_simple, restrictHom_simple, ih, dualTitsRepresentation_simple_apply',
      hf i i.2]

/-- A descent in the subsystem is a descent in the whole. -/
theorem isLeftDescent_restrictHom_iff (w : (M.restrict T).Group) (s : T) :
    M.toCoxeterSystem.IsLeftDescent (M.toCoxeterSystem.restrictHom T w) s ↔
      (M.restrict T).toCoxeterSystem.IsLeftDescent w s := by
  classical
  let := Fintype.ofFinite T
  rw [← not_iff_not,
    ← M.lexPos_pairAct_iff (q := ((fun _ => 1), fun _ => 0)) (fun _ => Or.inl one_pos),
    ← (M.restrict T).lexPos_pairAct_iff (q := ((fun _ => 1), fun _ => 0))
      (fun _ => Or.inl one_pos)]
  simp only [pairAct, dualTitsRepresentation_restrictHom]

/-- The group of a subsystem embeds. -/
theorem restrictHom_injective : Function.Injective (M.toCoxeterSystem.restrictHom T) := by
  classical
  let := Fintype.ofFinite T
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  by_contra h
  obtain ⟨s, hs⟩ := (M.restrict T).toCoxeterSystem.exists_leftDescent_of_ne_one h
  rw [← M.isLeftDescent_restrictHom_iff, hw] at hs
  exact M.toCoxeterSystem.not_isLeftDescent_one _ hs

/-- The embedding preserves lengths. -/
theorem length_restrictHom (w : (M.restrict T).Group) :
    M.toCoxeterSystem.length (M.toCoxeterSystem.restrictHom T w) =
      (M.restrict T).toCoxeterSystem.length w := by
  induction hn : (M.restrict T).toCoxeterSystem.length w using Nat.strong_induction_on
    generalizing w with
  | _ n ih =>
    by_cases hw : w = 1
    · subst hw
      simp [← hn]
    obtain ⟨s, hs⟩ := (M.restrict T).toCoxeterSystem.exists_leftDescent_of_ne_one hw
    have h1 := (M.restrict T).toCoxeterSystem.isLeftDescent_iff.1 hs
    have h2 := M.toCoxeterSystem.isLeftDescent_iff.1 ((M.isLeftDescent_restrictHom_iff T w s).2 hs)
    have h3 := ih _ (by omega) ((M.restrict T).toCoxeterSystem.simple s * w) rfl
    rw [map_mul, toCoxeterSystem_simple, restrictHom_simple] at h3
    rw [toCoxeterSystem_simple] at h1 h2
    omega

/-- A parabolic subgroup is finite exactly when the group of the subsystem is. -/
theorem finite_parabolicSubgroup_iff :
    Finite (M.toCoxeterSystem.parabolicSubgroup T) ↔ Finite (M.restrict T).Group := by
  rw [← range_restrictHom]
  exact (MonoidHom.ofInjective (M.restrictHom_injective T)).toEquiv.finite_iff.symm

end CoxeterMatrix
