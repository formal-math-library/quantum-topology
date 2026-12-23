import Canon.Lemmas.DerivedGeometry.DGModule.Shift

/-!
# The cone of a map of semifree modules

The cone of `f : M → N` has the generators of `N` and those of `M` shifted by one, with the
differential `d (x[1]) = f x - (d x)[1]`.  It is semifree: the generators below a given one
form a well-founded relation.  Maps out of the cone are maps out of `N` with a null homotopy of
the composite with `f`.

## Main definitions

* `DerivedGeometry.SemifreeModule.cone f`, with `coneIncl` and the lift `coneLift`;
* `DerivedGeometry.SemifreeModule.IsNullHomotopy`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}
  (f : M.toDGModule ⟶ N.toDGModule)

/-- The value of a map on a generator, as a combination of generators. -/
noncomputable abbrev genValue (i : M.basis) : N.basis →₀ A.carrier := f.toLinearMap (M.gen i).val

/-- A map of semifree modules, as a linear map of combinations of generators. -/
noncomputable abbrev combMap : (M.basis →₀ A.carrier) →ₗ[A.carrier] (N.basis →₀ A.carrier) :=
  f.toLinearMap

/-- The shifted copy of an element of `M` among combinations of generators of the cone. -/
noncomputable def coneShift : (M.basis →₀ A.carrier) →+ (N.basis ⊕ M.basis →₀ A.carrier) :=
  (Finsupp.mapDomain.addMonoidHom Sum.inr).comp
    (Finsupp.mapRange.addMonoidHom (Twist.twist A))

theorem coneShift_single (i : M.basis) (a : A.carrier) :
    coneShift (N := N) (Finsupp.single i a) = Finsupp.single (.inr i) (Twist.twist A a) := by
  simp [coneShift]

theorem coneShift_smul (a : A.carrier) (x : M.basis →₀ A.carrier) :
    coneShift (N := N) (a • x) = Twist.twist A a • coneShift (N := N) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | single i b =>
    rw [Finsupp.smul_single, smul_eq_mul, coneShift_single, coneShift_single,
      Finsupp.smul_single, smul_eq_mul, Twist.twist_mul]

/-- The differential of a generator of the cone. -/
noncomputable def coneDifferential :
    N.basis ⊕ M.basis → (N.basis ⊕ M.basis →₀ A.carrier) :=
  Sum.elim (fun j => Finsupp.mapDomain Sum.inl (N.differential j))
    fun i => Finsupp.mapDomain Sum.inl (genValue f i) - coneShift (M.differential i)

theorem coneDifferential_inr_inr (i i' : M.basis) :
    coneDifferential f (.inr i) (.inr i') = -Twist.twist A (M.differential i i') := by
  rw [coneDifferential, Sum.elim_inr, Finsupp.sub_apply,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_sub, coneShift]
  simp [Finsupp.mapDomain_apply Sum.inr_injective]

theorem coneDifferential_inr_inl (i : M.basis) (j : N.basis) :
    coneDifferential f (.inr i) (.inl j) = genValue f i j := by
  rw [coneDifferential, Sum.elim_inr, Finsupp.sub_apply,
    Finsupp.mapDomain_apply Sum.inl_injective, coneShift]
  simp [Finsupp.mapDomain_of_notMem_range]

theorem coneDifferential_inl_inr (j : N.basis) (i : M.basis) :
    coneDifferential f (.inl j) (.inr i) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

theorem coneDifferential_inl_inl (j j' : N.basis) :
    coneDifferential f (.inl j) (.inl j') = N.differential j j' :=
  Finsupp.mapDomain_apply Sum.inl_injective _ _

theorem extendD_coneShift (x : M.basis →₀ A.carrier) :
    extendD A (coneDifferential f) (coneShift x) =
      Finsupp.mapDomain Sum.inl (combMap f x) - coneShift (extendD A M.differential x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, Finsupp.mapDomain_add]
    abel
  | single i a =>
    have e : combMap f (Finsupp.single i a) = a • genValue f i := by
      rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
      rfl
    rw [coneShift_single, extendD_single, extendD_single, map_add, coneShift_single,
      coneShift_smul, e, Finsupp.mapDomain_smul, Twist.d_twist, Finsupp.single_neg,
      show Twist.twist A (Twist.twist A a) = a by
        rw [Twist.twist_eq_twistPow, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self],
      coneDifferential, Sum.elim_inr, smul_sub]
    abel

/-- The relation of occurring in a differential in the cone is well founded. -/
theorem coneDifferential_wf : WellFounded fun q p => coneDifferential f p q ≠ 0 := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun p : N.basis ⊕ M.basis =>
    (Sum.elim (fun j => ((0 : ℕ), N.rank j)) (fun i => (1, M.rank i)) p)) ?_
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  rintro q p h
  rcases p with j | i <;> rcases q with j' | i'
  · rw [coneDifferential_inl_inl] at h
    exact Prod.Lex.right _ (N.rank_lt j j' h)
  · exact absurd (coneDifferential_inl_inr f j i') h
  · exact Prod.Lex.left _ _ Nat.one_pos
  · rw [coneDifferential_inr_inr] at h
    exact Prod.Lex.right _ (M.rank_lt i i' fun e => h (by rw [e, map_zero, neg_zero]))

/-- The cone of a map of semifree modules. -/
noncomputable def cone : SemifreeModule A :=
  ofWellFounded (N.basis ⊕ M.basis) (Sum.elim N.degree fun i => M.degree i + 1)
    (coneDifferential f)
    (by
      rintro (j | i) (j' | i')
      · rw [coneDifferential_inl_inl]
        exact N.differential_mem j j'
      · rw [coneDifferential_inl_inr]
        exact zero_mem _
      · rw [coneDifferential_inr_inl]
        simpa using f.map_mem (M.gen_mem i) j'
      · rw [coneDifferential_inr_inr]
        convert neg_mem (Twist.twist_mem (M.differential_mem i i')) using 2
        simp only [Sum.elim_inr]
        ring)
    (coneDifferential_wf f)
    (by
      have hc := extendD_mapDomain (A := A) (Sum.inl : N.basis → N.basis ⊕ M.basis) N.differential
        (coneDifferential f) fun _ => rfl
      rintro (j | i)
      · rw [coneDifferential, Sum.elim_inl]
        exact (hc _).trans (by rw [N.differential_sq, Finsupp.mapDomain_zero])
      · have h : extendD A N.differential (genValue f i) =
            combMap f (M.differential i) :=
          ((f.map_d _).symm.trans (congrArg f.toLinearMap (M.d_gen i)) :)
        conv_lhs => rw [show coneDifferential f (.inr i) = Finsupp.mapDomain Sum.inl (genValue f i) -
          coneShift (M.differential i) from rfl]
        rw [map_sub, hc, extendD_coneShift, M.differential_sq, map_zero, sub_zero, h, sub_self])

/-- The inclusion of the target in the cone. -/
noncomputable def coneIncl : N.toDGModule ⟶ (cone f).toDGModule :=
  mapBasis (M := N) (M' := cone f) Sum.inl (fun _ => rfl) (fun _ => rfl)

variable {P : DGModule A} (g : N.toDGModule ⟶ P) (h : M.basis → P.carrier)

/-- A null homotopy of `f ≫ g`, given on the generators of `M`: it has degree one and
`d h + h d = g f`, where `h` extends with the sign of the involution. -/
def IsNullHomotopy : Prop :=
  (∀ i, h i ∈ P.deg (M.degree i + 1)) ∧ ∀ i,
    P.d (h i) + Finsupp.linearCombination A.carrier h
        ((M.differential i).mapRange (Twist.twist A) (map_zero _)) =
      g.toLinearMap (f.toLinearMap (M.gen i).val)

theorem extend_coneShift (v : N.basis → P.carrier) (x : M.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (Sum.elim v h) (coneShift x) =
      Finsupp.linearCombination A.carrier h (x.mapRange (Twist.twist A) (map_zero _)) :=
  (Finsupp.linearCombination_mapDomain A.carrier (v' := Sum.elim v h) Sum.inr _)

/-- The map out of a cone given by a map out of the target and a null homotopy. -/
noncomputable def coneLift (hh : IsNullHomotopy f g h) : (cone f).toDGModule ⟶ P :=
  (cone f).lift (Sum.elim (fun j => g.toLinearMap (N.gen j).val) h)
    (by
      rintro (j | i)
      exacts [g.map_mem (N.gen_mem j), hh.1 i])
    (by
      rintro (j | i)
      · exact (N.d_apply_gen g j).trans (Finsupp.linearCombination_mapDomain A.carrier
          (v' := Sum.elim (fun j => g.toLinearMap (N.gen j).val) h) Sum.inl
          (N.differential j)).symm
      · show P.d (h i) = Finsupp.linearCombination A.carrier
          (Sum.elim (fun j => g.toLinearMap (N.gen j).val) h)
          (Finsupp.mapDomain Sum.inl (genValue f i) - coneShift (M.differential i))
        rw [map_sub, extend_coneShift, Finsupp.linearCombination_mapDomain, eq_sub_iff_add_eq]
        exact (hh.2 i).trans (N.apply_eq_extend g _))

theorem coneIncl_coneLift (hh : IsNullHomotopy f g h) :
    coneIncl f ≫ coneLift f g h hh = g := by
  refine N.hom_ext fun j => ?_
  rw [DGModule.comp_apply]
  exact (congrArg (coneLift f g h hh).toLinearMap
    (mapBasis_gen (M := N) (M' := cone f) _ _ _ j)).trans
      ((cone f).lift_gen _ _ _ (Sum.inl j : N.basis ⊕ M.basis))

end DerivedGeometry.SemifreeModule
