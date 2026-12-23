/-
2-vector spaces graded by a monoid.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion

/-!
# 2-vector spaces graded by a monoid

Graded convolution makes the `G`-graded 2-vector spaces a monoidal 2-category for every monoid `G`,
not only for groups.  An object with a left or a right dual has invertible degrees.  So for a finite
monoid this 2-category, which is always linear and finite semisimple and has a simple unit, is a
fusion 2-category exactly when the monoid is a group.

## Main results

* `Checks.MonoidGraded.isFusionTwoCategory_iff`: fusion means that all degrees are invertible.
* `Checks.MonoidGraded.not_isFusionTwoCategory_zmod_two`: a 2-category that only lacks duals.
-/

open CategoryTheory Bicategory HigherFusion HigherFusion.GradedTwoVect

noncomputable section

namespace Checks.MonoidGraded

universe u v

variable (k : Type u) [Field k] (G : Type v) [Monoid G]

/-- The monoidal 2-category of `G`-graded 2-vector spaces for a monoid `G`, without a twist. -/
def convolution : MonoidalBicategory (GradedTwoVect k G) where
  toTensorAssociator := tensorAssociator k G
  pentagonator := pentagonator 1
  associahedron := pentagonator_associahedron 1 fun _ _ _ _ _ => rfl
  tensorUnit := tensorUnit k G
  twoUnitors := twoUnitors k G
  unitPrism₂ := twoUnitors_unitPrism₂ 1 fun _ _ => rfl
  unitPrism₃ := twoUnitors_unitPrism₃ 1 fun _ _ => rfl

/-- Graded convolution is linear in each variable on 2-morphisms. -/
theorem isLinear_convolution : (convolution k G).IsLinear k where
  toLocallyLinear := inferInstance
  map₂_add_smul_right η θ θ' c := by
    ext p q
    change η.mat p.1 q.1 * (θ + c • θ').mat p.2 q.2 =
      η.mat p.1 q.1 * θ.mat p.2 q.2 + c * (η.mat p.1 q.1 * θ'.mat p.2 q.2)
    simp only [add_mat, smul_mat]
    ring
  map₂_add_smul_left η η' θ c := by
    ext p q
    change (η + c • η').mat p.1 q.1 * θ.mat p.2 q.2 =
      η.mat p.1 q.1 * θ.mat p.2 q.2 + c * (η'.mat p.1 q.1 * θ.mat p.2 q.2)
    simp only [add_mat, smul_mat]
    ring

variable {k G}

omit [Monoid G] in
/-- A functor isomorphic to the identity has a basis vector from each summand to itself. -/
theorem exists_basis_of_iso_id {X : GradedTwoVect k G} {f : X ⟶ X} (e : f ≅ 𝟙 X) (x : X.ι) :
    ∃ b : f.basis, f.src b = x ∧ f.tgt b = x := by
  have h : (e.inv ≫ e.hom).mat (x : (𝟙 X : X ⟶ X).basis) x = 1 := by
    rw [e.inv_hom_id, id_mat, if_pos rfl]
  rw [comp_mat] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h ▸ one_ne_zero)
  have h' := e.inv.ends (left_ne_zero_of_mul hb)
  exact ⟨b, h'.1.symm, h'.2.symm⟩

/-- In a dual pair the degrees of the left object are invertible. -/
theorem isUnit_deg_left (P : (convolution k G).DualPair) (x : P.left.ι) :
    IsUnit (P.left.deg x) := by
  obtain ⟨⟨⟨a, ⟨⟨⟨b, i⟩, ⟨⟨c, ⟨⟨⟨d, i'⟩, u⟩, hd⟩⟩, hc⟩⟩, hb⟩⟩, ha⟩, hx, -⟩ :=
    exists_basis_of_iso_id P.cuspLeft x
  change (a : P.left.ι) = x at hx
  change ((a : P.left.ι), ()) = ((b : P.left.ι), ()) at ha
  change ((b : P.left.ι), P.coev.tgt i) = (c : P.left.ι × P.right.ι × P.left.ι) at hb
  subst hb
  have hs : ((b : P.left.ι), (P.coev.tgt i).1) = P.ev.src d := congrArg Prod.fst hc
  obtain rfl : (b : P.left.ι) = x := (congrArg Prod.fst ha).symm.trans hx
  have h₁ : P.left.deg b * P.right.deg (P.coev.tgt i).1 = 1 :=
    (congrArg ((convolution k G).tensorObj P.left P.right).deg hs).trans (P.ev.deg_tgt d).symm
  have h₂ : P.right.deg (P.coev.tgt i).1 * P.left.deg (P.coev.tgt i).2 = 1 := P.coev.deg_tgt i
  exact ⟨⟨_, _, h₁, by rwa [left_inv_eq_right_inv h₁ h₂]⟩, rfl⟩

/-- In a dual pair the degrees of the right object are invertible. -/
theorem isUnit_deg_right (P : (convolution k G).DualPair) (y : P.right.ι) :
    IsUnit (P.right.deg y) := by
  obtain ⟨⟨⟨a, ⟨⟨⟨i, b⟩, ⟨⟨c, ⟨⟨⟨i', d⟩, u⟩, hd⟩⟩, hc⟩⟩, hb⟩⟩, ha⟩, hy, -⟩ :=
    exists_basis_of_iso_id P.cuspRight y
  change (a : P.right.ι) = y at hy
  change ((), (a : P.right.ι)) = ((), (b : P.right.ι)) at ha
  change (P.coev.tgt i, (b : P.right.ι)) = (c : (P.right.ι × P.left.ι) × P.right.ι) at hb
  subst hb
  have hs : ((P.coev.tgt i).2, (b : P.right.ι)) = P.ev.src d := congrArg Prod.snd hc
  obtain rfl : (b : P.right.ι) = y := (congrArg Prod.snd ha).symm.trans hy
  have h₁ : P.left.deg (P.coev.tgt i).2 * P.right.deg b = 1 :=
    (congrArg ((convolution k G).tensorObj P.left P.right).deg hs).trans (P.ev.deg_tgt d).symm
  have h₂ : P.right.deg (P.coev.tgt i).1 * P.left.deg (P.coev.tgt i).2 = 1 := P.coev.deg_tgt i
  exact ⟨⟨_, _, by rwa [← left_inv_eq_right_inv h₂ h₁], h₁⟩, rfl⟩

variable [IsAlgClosed k]

/-- **For a finite monoid the graded 2-vector spaces are a fusion 2-category exactly when the monoid
is a group.** -/
theorem isFusionTwoCategory_iff [Finite G] :
    IsFusionTwoCategory k (convolution k G) ↔ ∀ g : G, IsUnit g := by
  refine ⟨fun h g => ?_, fun h => ?_⟩
  · obtain ⟨P, hP⟩ := h.exists_rightDual ⟨Unit, fun _ => g⟩
    have h' := isUnit_deg_left P
    rw [hP] at h'
    exact h' ()
  · let _ : Group G := groupOfIsUnit h
    exact isFusionTwoCategory 1
      ⟨fun g => by simp [groupCohomology.mulCoboundaryOf], fun _ _ => rfl⟩

variable (k) in
/-- **Only the duals are missing.**  Graded by the two-element monoid `{0, 1}`, the 2-vector spaces
are linear, finite semisimple and have a simple unit, but they are no fusion 2-category. -/
theorem not_isFusionTwoCategory_zmod_two :
    (convolution k (ZMod 2)).IsLinear k ∧
      IsFiniteSemisimpleTwoCategory (GradedTwoVect k (ZMod 2)) k ∧
      Simple (𝟙 (convolution k (ZMod 2)).tensorUnit.unit) ∧
      ¬ IsFusionTwoCategory k (convolution k (ZMod 2)) :=
  ⟨isLinear_convolution k _, isFiniteSemisimpleTwoCategory k _,
    @simple_id_of_unique k _ _ (unitObj k (ZMod 2)) (inferInstanceAs (Unique Unit)),
    fun h => not_isUnit_zero (isFusionTwoCategory_iff.1 h 0)⟩

end Checks.MonoidGraded

end
