import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Coordinates

/-!
# Coordinates for a concatenation of colour sequences

Every coordinate function for a concatenation of two colour sequences is a sum of products of
coordinate functions of the two sequences, the second factor being moved by the subexpression of the
first sequence.
-/

noncomputable section

open Module CoxeterMatrix CoxeterMatrix.Realization

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- The product of a homogeneous polynomial with coordinates for `r` that are moved by the
subexpressions of another sequence `y`. -/
theorem IsCoordinate.twisted {r : List B} {n : ℤ}
    {c : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hc : IsCoordinate P cs r n c) (y : List B) {i : ℤ} {p : SymmetricAlgebra k (Dual k h)}
    (hp : p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    IsCoordinate P cs (y ++ r) (i + n) fun e => algebraMap _ _ p *
      P.fractionAction cs (subexpression cs y (e.take y.length)) (c (e.drop y.length)) := by
  induction y generalizing i p with
  | nil =>
    refine (hc.polynomial_mul hp).congr fun e _ => ?_
    simp [subexpression, fractionAction_one]
  | cons s y ih =>
    obtain ⟨q, hq, hq'⟩ := exists_root_mul_eq P cs s hp
    have h1 := ih hq
    rw [show i - 2 + n = i + n - 2 by ring] at h1
    refine ⟨_, _, ih hp, h1, fun e he => ⟨?_, ?_⟩⟩
    · simp [subexpression]
    · have h3 := congrArg (algebraMap _ (FractionRing (SymmetricAlgebra k (Dual k h)))) hq'
      rw [map_mul, map_sub] at h3
      simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, subexpression,
        cond_true, fractionAction_mul, RingHom.comp_apply]
      conv_lhs =>
        rw [← fractionAction_simple_simple (P := P) (cs := cs) s (algebraMap _ _ p), ← map_mul,
          fractionAction_algebraMap]
      congr 1
      rw [fractionRoot]
      linear_combination (P.fractionAction cs (subexpression cs y (e.take y.length))
        (c (e.drop y.length))) * h3

variable (P cs) in
/-- The function on subexpressions of a sequence with first colour `s` given by the functions `f`
and `u` for the remaining sequence. -/
def gluedFunction (s : B) (f u : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))) :
    List Bool → FractionRing (SymmetricAlgebra k (Dual k h))
  | [] => 0
  | false :: e => f e
  | true :: e => P.fractionAction cs (cs.simple s) (f e - P.fractionRoot s * u e)

/-- Every coordinate function for a concatenation is a sum of products of coordinate functions. -/
theorem IsCoordinate.append_induction {x r : List B} {n : ℤ}
    {motive : (List Bool → FractionRing (SymmetricAlgebra k (Dual k h))) → Prop}
    (congr : ∀ v w : List Bool → FractionRing (SymmetricAlgebra k (Dual k h)),
      (∀ e : List Bool, e.length = (x ++ r).length → v e = w e) → motive v → motive w)
    (add : ∀ v w : List Bool → FractionRing (SymmetricAlgebra k (Dual k h)),
      motive v → motive w → motive fun e => v e + w e)
    (mul : ∀ (i : ℤ) (b c : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))),
      IsCoordinate P cs x i b → IsCoordinate P cs r (n - i) c →
        motive fun e => b (e.take x.length) *
          P.fractionAction cs (subexpression cs x (e.take x.length)) (c (e.drop x.length)))
    {v : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))}
    (hv : IsCoordinate P cs (x ++ r) n v) : motive v := by
  induction x generalizing n motive v with
  | nil =>
    refine congr _ _ (fun e _ => ?_) (mul 0 (fun _ => 1) v
      ⟨1, SetLike.one_mem_graded _, (map_one _).symm⟩ (by rwa [sub_zero]))
    simp [subexpression, fractionAction_one]
  | cons s x ih =>
    obtain ⟨f, u, hf, hu, hv⟩ := hv
    have h1 : motive (gluedFunction P cs s f fun _ => 0) := by
      refine ih (motive := fun f => motive (gluedFunction P cs s f fun _ => 0)) ?_ ?_ ?_ hf
      · intro v w hvw
        refine congr _ _ fun e he => ?_
        obtain ⟨b, e, rfl⟩ := List.exists_cons_of_length_eq_add_one he
        have he' : e.length = (x ++ r).length := by simpa using he
        cases b <;> simp [gluedFunction, hvw e he']
      · intro v w hv hw
        refine congr _ _ (fun e _ => ?_) (add _ _ hv hw)
        rcases e with _ | ⟨_ | _, e⟩ <;> simp [gluedFunction]
      · intro i b c hb hc
        refine congr _ _ (fun e he => ?_) (mul i (gluedFunction P cs s b fun _ => 0) c
          ⟨b, _, hb, isCoordinate_zero _ _, fun e _ => ⟨rfl, rfl⟩⟩ hc)
        obtain ⟨b, e, rfl⟩ := List.exists_cons_of_length_eq_add_one he
        cases b <;> simp [gluedFunction, subexpression, fractionAction_mul]
    have h2 : motive (gluedFunction P cs s (fun _ => 0) u) := by
      refine ih (motive := fun u => motive (gluedFunction P cs s (fun _ => 0) u)) ?_ ?_ ?_ hu
      · intro v w hvw
        refine congr _ _ fun e he => ?_
        obtain ⟨b, e, rfl⟩ := List.exists_cons_of_length_eq_add_one he
        have he' : e.length = (x ++ r).length := by simpa using he
        cases b <;> simp [gluedFunction, hvw e he']
      · intro v w hv hw
        refine congr _ _ (fun e _ => ?_) (add _ _ hv hw)
        rcases e with _ | ⟨_ | _, e⟩ <;> simp [gluedFunction]
        ring
      · intro i b c hb hc
        refine congr _ _ (fun e he => ?_) (mul (i + 2) (gluedFunction P cs s (fun _ => 0) b) c
          ⟨_, b, isCoordinate_zero _ _, by rwa [add_sub_cancel_right], fun e _ => ⟨rfl, rfl⟩⟩
          (by rwa [show n - (i + 2) = n - 2 - i by ring]))
        obtain ⟨b, e, rfl⟩ := List.exists_cons_of_length_eq_add_one he
        cases b <;> simp [gluedFunction, subexpression, fractionAction_mul]
        ring
    refine congr _ _ (fun e he => ?_) (add _ _ h1 h2)
    obtain ⟨b, e, rfl⟩ := List.exists_cons_of_length_eq_add_one he
    have he' : e.length = (x ++ r).length := by simpa using he
    cases b <;> simp [gluedFunction, (hv e he').1, (hv e he').2]
    ring

end ComplementaryLemmas.DiagrammaticUnit
