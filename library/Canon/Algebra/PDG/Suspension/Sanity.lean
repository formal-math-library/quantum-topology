/-
Tests for the suspension of p-DG modules.
-/
import Canon.Algebra.PDG.Suspension
import Canon.Algebra.PDG.Cone.Sanity
import Canon.Lemmas.PDG.Derived.ConeHomotopy
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Derived.SuspensionSquare
import Canon.Lemmas.PDG.FieldTwo
import Canon.Lemmas.PDG.Morita.GroundAlg

/-!
# Tests for the suspension

For `p = 3` the suspended point is a string of two in degrees `-4` and `-2`; for `p = 2` the
suspension lowers degrees by `δ`, naturally, and it acts so in the derived category.  For every
`p` two suspensions are the shift by `-pδ`, so the suspension is an equivalence with inverse
`M ↦ M[1]{pδ}`, and the point and its suspensions are not zero.
-/

noncomputable section

open CategoryTheory

namespace PDG

namespace SuspensionSanity

universe u

open FieldTwo

/-- Value. For `p = 3` and `δ = 2` the two components of the suspension of a point lie in degrees
`-4` and `-2`, and the differential carries the first to the second and that to zero. -/
theorem suspension_point_three :
    ((PUnit.unit, ![(1 : ZMod 3), 0]) ∈ (Mod.suspension ConeSanity.pointThree).grading (-4)) ∧
      ((PUnit.unit, ![(0 : ZMod 3), 1]) ∈ (Mod.suspension ConeSanity.pointThree).grading (-2)) ∧
        (Mod.suspension ConeSanity.pointThree).d (PUnit.unit, ![(1 : ZMod 3), 0]) =
            (PUnit.unit, ![(0 : ZMod 3), 1]) ∧
          (Mod.suspension ConeSanity.pointThree).d (PUnit.unit, ![(0 : ZMod 3), 1]) =
            (PUnit.unit, ![(0 : ZMod 3), 0]) := by
  refine ⟨Submodule.mem_prod.2 ⟨?_,
      Submodule.mem_pi.2 fun i _ => ConeSanity.mem_zeroDegree.2 fun h => ?_⟩,
    Submodule.mem_prod.2 ⟨?_,
      Submodule.mem_pi.2 fun i _ => ConeSanity.mem_zeroDegree.2 fun h => ?_⟩,
    Prod.ext (Subsingleton.elim (α := PUnit) _ _) (funext fun i => ?_),
    Prod.ext (Subsingleton.elim (α := PUnit) _ _) (funext fun i => ?_)⟩
  · exact Submodule.zero_mem _
  · fin_cases i
    · exact absurd (by norm_num) h
    · rfl
  · exact Submodule.zero_mem _
  · fin_cases i
    · rfl
    · exact absurd (by norm_num) h
  all_goals
    refine (Mod.cone_d_snd _ _ i).trans ?_
    fin_cases i <;> rfl

/-- Value. For `p = 2` the suspension of a point is the point with its degree lowered by `δ`. -/
theorem suspension_point_two : Nonempty (Mod.suspension point ≅ point.shift (-1)) := by
  refine ⟨{
    hom := ⟨(LinearMap.proj (0 : Fin (2 - 1))).comp
      (LinearMap.snd base.carrier (Mod.zero base).carrier (Fin (2 - 1) → ZMod 2)),
      fun e x hx => ?_, fun x => ?_⟩
    inv := ⟨(LinearMap.inr base.carrier (Mod.zero base).carrier (Fin (2 - 1) → ZMod 2)).comp
      (LinearMap.pi fun _ => LinearMap.id),
      fun e x hx => Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun l _ => ?_⟩,
      fun x => ?_⟩
    hom_inv_id := Mod.hom_ext fun x =>
      Prod.ext (Subsingleton.elim (α := (Mod.zero base).carrier) _ _)
        (funext fun l => congrArg x.2 (Fin.ext (by omega)))
    inv_hom_id := Mod.hom_ext fun x => rfl }⟩
  · have := Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 (0 : Fin (2 - 1)) trivial
    change x.2 0 ∈ degreeZero (e - -1)
    simpa using this
  · change (0 : ZMod 2) + _ = (0 : ZMod 2)
    rfl
  · obtain rfl : l = 0 := Fin.ext (by omega)
    change (x : ZMod 2) ∈ degreeZero (e - -1) at hx
    change (x : ZMod 2) ∈ degreeZero (e + ((2 : ℤ) - 1 - 0) * 1)
    simpa using hx
  · refine Prod.ext (Subsingleton.elim (α := (Mod.zero base).carrier) _ _) (funext fun l => ?_)
    obtain rfl : l = 0 := Fin.ext (by omega)
    rfl

/-- Give-back. For `p = 2` the suspension of any module is the module with its degrees lowered by
`δ`, compatibly with morphisms. -/
theorem suspension_two {k : Type u} [CommRing k] [CharP k 2] {δ : ℤ} {A : Alg k 2 δ}
    {M N : Mod A} (f : M ⟶ N) :
    ∃ (a : Mod.suspension M ≅ M.shift (-δ)) (b : Mod.suspension N ≅ N.shift (-δ)),
      Mod.suspensionMap f ≫ b.hom = a.hom ≫ (Mod.shiftFunctor A (-δ)).map f := by
  have e : ∀ M : Mod A, ∃ a : Mod.suspension M ≅ M.shift (-δ),
      ∀ x, a.hom.toLinearMap x = x.2 0 := fun M => by
    refine ⟨{
      hom := ⟨(LinearMap.proj (0 : Fin (2 - 1))).comp
        (LinearMap.snd A.carrier (Mod.zero A).carrier (Fin (2 - 1) → M.carrier)),
        fun e x hx => ?_, fun x => ?_⟩
      inv := ⟨(LinearMap.inr A.carrier (Mod.zero A).carrier (Fin (2 - 1) → M.carrier)).comp
        (LinearMap.pi fun _ => LinearMap.id),
        fun e x hx => Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun l _ => ?_⟩,
        fun x => ?_⟩
      hom_inv_id := Mod.hom_ext fun x =>
        Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _)
          (funext fun l => congrArg x.2 (Fin.ext (by omega)))
      inv_hom_id := Mod.hom_ext fun x => rfl }, fun x => rfl⟩
    · have := Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 (0 : Fin (2 - 1)) trivial
      change x.2 0 ∈ M.grading (e - -δ)
      simpa using this
    · change M.d (x.2 0) +
        (if _ : ((0 : Fin (2 - 1)) : ℕ) = 0 then 0 else x.2 ⟨0 - 1, by omega⟩) = M.d (x.2 0)
      simp
    · change x ∈ M.grading (e - -δ) at hx
      have hl : ((l : ℕ) : ℤ) = 0 := by omega
      change x ∈ M.grading (e + (((2 : ℕ) : ℤ) - 1 - ((l : ℕ) : ℤ)) * δ)
      simpa [hl] using hx
    · refine Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) (funext fun l => ?_)
      change M.d x = M.d x + if _ : (l : ℕ) = 0 then 0 else (show M.carrier from x)
      simp [show (l : ℕ) = 0 by omega]
  obtain ⟨a, ha⟩ := e M
  obtain ⟨b, hb⟩ := e N
  exact ⟨a, b, Mod.hom_ext fun x => (hb _).trans (congrArg f.toLinearMap (ha x)).symm⟩

/-- Property. The suspension of the derived category extends that of modules, on morphisms too. -/
theorem suspension_map {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
    {A : Alg k p δ} {M N : Mod A} (f : M ⟶ N) :
    (DerivedCategory.suspension A).map ((derivedQ A).map ((toHomotopy A).map f)) =
      (derivedQ A).map ((toHomotopy A).map (Mod.suspensionMap f)) :=
  rfl

/-- Value. In the derived category, too, the suspended point is the point in degree `-1`. -/
theorem suspension_obj_point_two :
    Nonempty ((DerivedCategory.suspension base).obj (toDerived point) ≅
      toDerived (point.shift (-1))) :=
  ⟨(derivedQ base).mapIso ((toHomotopy base).mapIso suspension_point_two.some)⟩

section Square

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

/-- Value. Twice the suspension is the shift by `-pδ`, naturally. -/
theorem suspension_square :
    Nonempty (DerivedCategory.suspension A ⋙ DerivedCategory.suspension A ≅
      derivedShift A (-((p : ℤ) * δ))) ∧
    ∀ M : Mod A, Nonempty ((DerivedCategory.suspension A).obj
      ((DerivedCategory.suspension A).obj (toDerived M)) ≅
        toDerived (M.shift (-((p : ℤ) * δ)))) :=
  ⟨⟨suspensionSquareIso A⟩, fun M =>
    ⟨(suspensionSquareIso A).app (toDerived M) ≪≫ derivedShiftIso M _⟩⟩

/-- Property. The suspension is an equivalence, and `M ↦ M[1]{pδ}` gives its inverse. -/
theorem suspension_inverse :
    (DerivedCategory.suspension A).IsEquivalence ∧
    ∀ M : Mod A, Nonempty ((DerivedCategory.suspension A).obj
      (toDerived (Mod.suspension (M.shift ((p : ℤ) * δ)))) ≅ toDerived M) := by
  refine ⟨DerivedCategory.isEquivalence_suspension A, fun M => ?_⟩
  obtain ⟨e⟩ := suspension_square.2 (M.shift ((p : ℤ) * δ))
  exact ⟨e ≪≫ (derivedQ A).mapIso ((toHomotopy A).mapIso
    (Mod.shiftShiftIso M _ _ 0 (by ring) ≪≫ Mod.shiftZeroIso M))⟩

end Square

/-- Non-example. For every prime `p` the point, its suspension and its double suspension are not
zero in the derived category of the field. -/
theorem point_ne_zero (p : ℕ) [Fact p.Prime] :
    ¬ Limits.IsZero (toDerived (Mod.regular (Ground.alg (ZMod p) p 2))) ∧
      ¬ Limits.IsZero ((DerivedCategory.suspension _).obj
        (toDerived (Mod.regular (Ground.alg (ZMod p) p 2)))) ∧
      ¬ Limits.IsZero ((DerivedCategory.suspension _).obj ((DerivedCategory.suspension _).obj
        (toDerived (Mod.regular (Ground.alg (ZMod p) p 2))))) := by
  let B := Ground.alg (ZMod p) p 2
  let P := Mod.regular B
  have hE := Ground.isEquivalence_derivedQ (Ground.bijective_algebraMap (ZMod p) p 2)
  have hP : ¬ Limits.IsZero (toDerived P) := fun h => by
    have h0 : (toHomotopy B).map (𝟙 P) = (toHomotopy B).map 0 :=
      (derivedQ B).map_injective (h.eq_of_src _ _)
    obtain ⟨g, -, he⟩ := (functor_map_eq_iff _ _).1 h0
    have h1 : (1 : ZMod p) = 0 := by
      have hd : P.d = 0 := rfl
      refine Eq.trans ((sub_zero (1 : ZMod p)).symm.trans (he (1 : ZMod p)))
        (Finset.sum_eq_zero fun i hi => ?_)
      have hp := (Fact.out : p.Prime).two_le
      have hi := Finset.mem_range.1 hi
      rw [hd]
      rcases i with _ | i
      · rw [zero_pow (by omega : p - 1 - 0 ≠ 0)]
        exact map_zero g
      · rw [zero_pow (Nat.succ_ne_zero i)]
        rfl
    exact one_ne_zero h1
  have hS := DerivedCategory.isEquivalence_suspension B
  have hne : ∀ X, ¬ Limits.IsZero X → ¬ Limits.IsZero ((DerivedCategory.suspension B).obj X) :=
    fun X hX h => hX ⟨fun Y => ⟨⟨⟨(DerivedCategory.suspension B).preimage (h.to_ _)⟩,
        fun f => (DerivedCategory.suspension B).map_injective (h.eq_of_src _ _)⟩⟩,
      fun Y => ⟨⟨⟨(DerivedCategory.suspension B).preimage (h.from_ _)⟩,
        fun f => (DerivedCategory.suspension B).map_injective (h.eq_of_tgt _ _)⟩⟩⟩
  exact ⟨hP, hne _ hP, hne _ (hne _ hP)⟩

end SuspensionSanity

end PDG

end
