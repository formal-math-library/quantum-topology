import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Cantor
import Canon.Lemmas.HomotopyGroup.Sphere
import Mathlib.Topology.Instances.ZMod

/-!
# The 3-sphere as a module and in an algebra

In the model of separate continuity every based space is a left and a right module over a discrete
monoid without zero divisors, each element but `0` acting as the identity, and it is the ideal of
square zero in an S-algebra whose only other point is `1`. For the 3-sphere all three have a
non-trivial third homotopy group.

## Main definitions

* `ComplementaryLemmas.SeparateSmash.sphereLeft`, `ComplementaryLemmas.SeparateSmash.sphereRight`: the 3-sphere
  as a module.
* `ComplementaryLemmas.SeparateSmash.squareZero`: the square-zero extension of a based space.
* `ComplementaryLemmas.SeparateSmash.toZModTwo`: the map from it to `{0, 1}`, bijective on path components
  if the space is path connected.
-/

open CategoryTheory CoordinateFree DeltaGeneratedQuillen Module

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

open BasedSetModel (univR0 V0)

/-- The 3-sphere. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The base point of the 3-sphere. -/
abbrev pole : S3 := SphereCollapse.northPole 3

/-- The 3-sphere is path connected. -/
theorem pathConnectedSpace_S3 : PathConnectedSpace S3 :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (Module.lt_rank_of_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0 zero_le_one)

section Modules

variable (A : Type) [MonoidWithZero A] [NoZeroDivisors A] [Nontrivial A] [TopologicalSpace A]
  [DiscreteTopology A]

open Classical in
/-- The 3-sphere as a left module: each element but `0` acts as the identity. -/
def sphereLeft : (alg A).Mod :=
  lmod (X := S3) (x₀ := pole) (fun a x => if a = 0 then pole else x)
    (fun a => by split_ifs; exacts [continuous_const, continuous_id]) (fun _ => if_pos rfl)
    (fun _ => if_neg one_ne_zero) (fun _ => ite_self _) fun a b x => by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

open Classical in
/-- The 3-sphere as a right module: each element but `0` acts as the identity. -/
def sphereRight : (alg A).RightMod :=
  rmod (X := S3) (x₀ := pole) (fun x a => if a = 0 then pole else x)
    (fun a => by split_ifs; exacts [continuous_const, continuous_id]) (fun _ => if_pos rfl)
    (fun _ => if_neg one_ne_zero) (fun _ => ite_self _) fun x a b => by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-- The third homotopy group of the 3-sphere, as a spectrum over `ℝ⁰`, is not trivial. -/
theorem not_subsingleton_homotopyGroup_S3 (h : 0 ≤ (3 : ℤ) + finrank ℝ V0.1) :
    ¬ Subsingleton (Spectrum.homotopyGroup (spc S3 pole).A 3 V0 h) := by
  have e : (3 + finrank ℝ V0.1 : ℤ).toNat = 3 := by
    rw [show finrank ℝ V0.1 = 0 from finrank_bot ℝ _]
    rfl
  show ¬ Subsingleton (HomotopyGroup (Fin (3 + finrank ℝ V0.1 : ℤ).toNat) S3 pole)
  rw [e]
  exact EuclideanSpace.not_subsingleton_homotopyGroup_sphere three_pos

/-- The third homotopy group of the left module `S³` is not trivial. -/
theorem not_subsingleton_homotopyGroup_sphereLeft (h : 0 ≤ (3 : ℤ) + finrank ℝ V0.1) :
    ¬ Subsingleton (Spectrum.homotopyGroup (sphereLeft A).obj.carrier.A 3 V0 h) :=
  not_subsingleton_homotopyGroup_S3 h

/-- The third homotopy group of the right module `S³` is not trivial. -/
theorem not_subsingleton_homotopyGroup_sphereRight (h : 0 ≤ (3 : ℤ) + finrank ℝ V0.1) :
    ¬ Subsingleton (Spectrum.homotopyGroup (sphereRight A).carrier.A 3 V0 h) :=
  not_subsingleton_homotopyGroup_S3 h

end Modules

/-- A map of based spaces that is bijective on path components is bijective on zeroth homotopy
groups. -/
theorem bijective_homotopyGroupMap_zero {M N : Space} {f : M ⟶ N}
    (hf : Function.Bijective (pi0Map ⟨fn f, continuous_fn f⟩)) (V : univR0)
    (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) :
    Function.Bijective (Spectrum.homotopyGroupMap f.f 0 V h) := by
  obtain rfl : V = V0 := Subsingleton.elim _ _
  have e : (0 + finrank ℝ V0.1 : ℤ).toNat = 0 := by
    rw [show finrank ℝ V0.1 = 0 from finrank_bot ℝ _]
    rfl
  show Function.Bijective (piMap (f.f.hom.map V0) (f.f.hom.map_base V0)
    (0 + finrank ℝ V0.1 : ℤ).toNat)
  rw [e]
  refine (Function.Bijective.of_comp_iff' (Equiv.bijective
    (HomotopyGroup.pi0EquivZerothHomotopy (x := pt N))) _).1 ?_
  convert hf.comp (HomotopyGroup.pi0EquivZerothHomotopy (x := pt M)).bijective
  funext a
  induction a using Quotient.inductionOn'
  rfl

section SquareZero

variable (X : Type) [TopologicalSpace X] (x₀ : X)

/-- The based space `X ⊔ {1}`. -/
abbrev addOneObj : Space := spc (X ⊕ Unit) (.inl x₀)

/-- The product on `X ⊔ {1}` with unit `1` in which the product of two points of `X` is the base
point. -/
def addOneMul : X ⊕ Unit → X ⊕ Unit → X ⊕ Unit
  | .inl _, .inl _ => .inl x₀
  | .inl x, .inr _ => .inl x
  | .inr _, b => b

/-- The square-zero extension of a based space: the S-algebra `X ⊔ {1}` in which the product of two
points of `X` is the base point. -/
def squareZero : separateSmash.SAlgebra where
  carrier := ⟨addOneObj X x₀, isSModule _⟩
  unit := homMk (M := sphere) (N := addOneObj X x₀) (fun b : Bool => cond b (.inr ()) (.inl x₀))
    continuous_of_discreteTopology rfl
  mul := smDescHom (M := addOneObj X x₀) (N := addOneObj X x₀) (P := addOneObj X x₀)
    (addOneMul X x₀) (fun b => by rcases b with _ | _ <;> rfl)
    (fun a => by rcases a with _ | _ <;> rfl)
    (fun b => by
      rcases b with _ | _
      · exact continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
      · exact continuous_sum_dom.2 ⟨continuous_inl, continuous_const⟩)
    fun a => by
      rcases a with _ | _
      · exact continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
      · exact continuous_id
  mul_assoc := hom_ext_sm (SmPt.ind fun a b c => by
    rcases a with _ | _ <;> rcases b with _ | _ <;> rcases c with _ | _ <;> rfl)
  unit_mul := hom_ext_sm (M := sphere) (N := addOneObj X x₀) fun s a => by
    cases s <;> rcases a with _ | _ <;> rfl
  mul_unit := hom_ext_sm (M := addOneObj X x₀) (N := sphere) fun a s => by
    cases s <;> rcases a with _ | _ <;> rfl

/-- The map from the square-zero extension to `{0, 1}` that sends `X` to `0`. -/
def toZModTwo : (squareZero X x₀).carrier.obj ⟶ (alg (ZMod 2)).carrier.obj :=
  homMk (M := addOneObj X x₀) (N := monObj (ZMod 2)) (Sum.elim (fun _ => 0) fun _ => 1)
    (continuous_const.sumElim continuous_const) rfl

/-- The map `X ⊔ {1} → {0, 1}` respects the units. -/
theorem unit_toZModTwo : (squareZero X x₀).unit ≫ toZModTwo X x₀ = (alg (ZMod 2)).unit :=
  hom_ext (M := sphere) fun s => by cases s <;> rfl

/-- The map `X ⊔ {1} → {0, 1}` respects the products. -/
theorem mul_toZModTwo : (squareZero X x₀).mul ≫ toZModTwo X x₀ =
    (separateSmash.smash.map (toZModTwo X x₀)).app _ ≫
      (separateSmash.smash.obj (alg (ZMod 2)).carrier.obj).map (toZModTwo X x₀) ≫
        (alg (ZMod 2)).mul :=
  hom_ext_sm (M := addOneObj X x₀) (N := addOneObj X x₀) fun a b => by
    rcases a with _ | _ <;> rcases b with _ | _ <;> rfl

/-- The map `X ⊔ {1} → {0, 1}` is bijective on path components if `X` is path connected. -/
theorem bijective_homotopyGroupMap_toZModTwo [PathConnectedSpace X] (V : univR0)
    (h : 0 ≤ (0 : ℤ) + finrank ℝ V.1) :
    Function.Bijective (Spectrum.homotopyGroupMap (toZModTwo X x₀).f 0 V h) := by
  refine bijective_homotopyGroupMap_zero ⟨fun a b hab => ?_, fun c => ?_⟩ V h
  · have : TotallyDisconnectedSpace (car (alg (ZMod 2)).carrier.obj) :=
      inferInstanceAs (TotallyDisconnectedSpace (ZMod 2))
    induction a using ZerothHomotopy.rec with | mk a
    induction b using ZerothHomotopy.rec with | mk b
    obtain ⟨γ⟩ : Joined (fn (toZModTwo X x₀) a) (fn (toZModTwo X x₀) b) := Quotient.exact hab
    have hγ := γ.source.symm.trans
      ((eq_of_totallyDisconnectedSpace γ.toContinuousMap 0 1).trans γ.target)
    refine Quotient.sound ?_
    rcases a with a | ⟨⟩ <;> rcases b with b | ⟨⟩
    · exact (PathConnectedSpace.joined a b).map continuous_inl
    · exact absurd hγ (zero_ne_one (α := ZMod 2))
    · exact absurd hγ (one_ne_zero (α := ZMod 2))
    · exact .refl _
  · induction c using ZerothHomotopy.rec with | mk c
    obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    · exact ⟨ZerothHomotopy.mk (.inl x₀), rfl⟩
    · exact ⟨ZerothHomotopy.mk (.inr ()), rfl⟩

end SquareZero

/-- The third homotopy group of the square-zero extension of the 3-sphere is not trivial: it has
the one of the 3-sphere as a retract. -/
theorem not_subsingleton_homotopyGroup_squareZero (h : 0 ≤ (3 : ℤ) + finrank ℝ V0.1) :
    ¬ Subsingleton (Spectrum.homotopyGroup (squareZero S3 pole).carrier.obj.A 3 V0 h) := by
  let i : spc S3 pole ⟶ addOneObj S3 pole := homMk .inl continuous_inl rfl
  let r : addOneObj S3 pole ⟶ spc S3 pole :=
    homMk (Sum.elim id fun _ => pole) (continuous_id.sumElim continuous_const) rfl
  have hi : Function.LeftInverse (Spectrum.homotopyGroupMap r.f 3 V0 h)
      (Spectrum.homotopyGroupMap i.f 3 V0 h) := fun a => by
    induction a using Quotient.inductionOn'
    rfl
  intro hs
  have : Subsingleton (Spectrum.homotopyGroup (addOneObj S3 pole).A 3 V0 h) := hs
  exact not_subsingleton_homotopyGroup_S3 h hi.injective.subsingleton

end ComplementaryLemmas.SeparateSmash
