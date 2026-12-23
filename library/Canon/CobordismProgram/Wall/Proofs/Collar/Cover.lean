import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.CobordismProgram.Wall.Proofs.Collar.Germ

/-!
# Members of families over closed covers, and collars

Families whose members agree on the overlaps of a finite closed cover of the parameters glue.  A
family which over each closed set of such a cover has the members of a family with a standard
collar has one.  So two deformations which keep collars concatenate to one which keeps them.

## Main results

* `CobordismProgram.Collar.exists_family_of_members`: gluing members.
* `CobordismProgram.Collar.hasCollar_of_members`: collars over closed covers.
* `CobordismProgram.Collar.exists_concatenation_collar`: concatenation keeps collars.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismLow (Opens.value)
open CobordismLow.DimensionOne (pullField sameFieldMember_pullField)
open CobordismLow.Generic (atParam)
open CobordismLow.Tower (Deformation firstHalf secondHalf continuous_firstHalf
  continuous_secondHalf joinedMember)
open scoped Topology Simplicial unitInterval

noncomputable section

namespace CobordismProgram.Collar

section Members

variable {n m : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}
  {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex a.len)}

/-- Families with equal members at two parameters have there the same member. -/
theorem sameFieldMember_of_atParam_eq {x : StructuredFamily (fieldStructure D) m k a}
    {y : StructuredFamily (fieldStructure D) m k b} {s : TopologicalSimplex a.len}
    {t : TopologicalSimplex b.len} (h : atParam x s = atParam y t) : x.SameFieldMember s y t :=
  (sameFieldMember_pullField (ContinuousMap.const
      (TopologicalSimplex (⦋0⦌ : SimplexCategory).len) s)
    x (stdSimplex.vertex 0)).symm.trans (by
      change (atParam x s).SameFieldMember (stdSimplex.vertex 0) y t
      rw [h]
      exact sameFieldMember_pullField (a := ⦋0⦌) (ContinuousMap.const _ t) y (stdSimplex.vertex 0))

/-- Families with the same members are equal. -/
theorem eq_of_atParam_eq {x y : StructuredFamily (fieldStructure D) m k a}
    (h : ∀ s, atParam x s = atParam y s) : x = y :=
  StructuredFamily.eq_of_sameFieldMember fun s ↦ sameFieldMember_of_atParam_eq (h s)

/-- Members given over a finite closed cover by families are those of a family. -/
theorem exists_family_of_members (hC : ∀ j, IsClosed (C j)) (hcov : ∀ t, ∃ j, t ∈ C j)
    (F : TopologicalSimplex a.len → StructuredFamily (fieldStructure D) m k ⦋0⦌)
    (X : ι → StructuredFamily (fieldStructure D) m k a)
    (hX : ∀ j t, t ∈ C j → atParam (X j) t = F t) :
    ∃ θ : StructuredFamily (fieldStructure D) m k a, ∀ t, atParam θ t = F t := by
  let incl : ∀ j, C(C j, TopologicalSimplex a.len) := fun j ↦
    ⟨Subtype.val, continuous_subtype_val⟩
  have hag : ∀ j j' t (h : t ∈ C j) (h' : t ∈ C j'), (X j).SameFieldMember t (X j') t :=
    fun j j' t h h' ↦ sameFieldMember_of_atParam_eq ((hX j t h).trans (hX j' t h').symm)
  obtain ⟨w, hw⟩ := BordismFamily.exists_glue hC hcov incl (fun j ↦ (X j).family)
    fun j j' t h h' ↦ (hag j j' t h h').1
  obtain ⟨φ, hφ⟩ := StructuredFamily.exists_glue (b := a) hC hcov incl X w hw
    fun j j' t h h' e ↦ (hag j j' t h h').2 e
  refine ⟨⟨w, φ⟩, fun t ↦ ?_⟩
  obtain ⟨j, hj⟩ := hcov t
  refine (StructuredFamily.eq_of_sameFieldMember fun v ↦ ?_).trans (hX j t hj)
  exact (sameFieldMember_pullField _ _ v).trans
    (StructuredFamily.SameFieldMember.trans
      ⟨hw j ⟨t, hj⟩, fun e he he' ↦ hφ j ⟨t, hj⟩ e he he'⟩
      (sameFieldMember_pullField (ContinuousMap.const _ t) (X j) v).symm)

end Members

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a b : SimplexCategory} {L : Type} [TopologicalSpace L]

/-- A family with, over each set of a finite closed cover, the members of a family with a collar
has a collar. -/
theorem hasCollar_of_members {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex a.len)}
    (hC : ∀ j, IsClosed (C j)) (hcov : ∀ t, ∃ j, t ∈ C j)
    (θ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
    (h : ∀ j, (C j).Nonempty → ∃ X : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a,
      HasCollar X ∧ ∀ t ∈ C j, atParam θ t = atParam X t) : HasCollar θ := by
  have hat : ∀ p : θ.family.total,
      ∃ (X : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
        (hp : p.1 ∈ X.family.total),
      HasCollar X ∧ Opens.value θ p = Opens.value X ⟨p.1, hp⟩ := fun p ↦ by
    obtain ⟨j, hj⟩ := hcov p.1.2
    obtain ⟨X, hX, heq⟩ := h j ⟨_, hj⟩
    have hs := sameFieldMember_of_atParam_eq (heq _ hj)
    exact ⟨X, (hs.1.mem_total_iff p.1.1).1 p.2, hX, hs.2 p.1.1 p.2 _⟩
  refine ⟨fun p hp i ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨X, hx, hX, hv⟩ := hat p
    rw [hv]
    exact hX.frame_tangent ⟨p.1, hx⟩ hp i
  · obtain ⟨X, hx, hX, hv⟩ := hat p
    rw [hv]
    exact hX.frame_normal ⟨p.1, hx⟩ hp
  · have hall : ∀ j, ∀ᶠ z : Point (n + 1) a.len in 𝓝 p.1, z.2 ∈ C j →
        (z ∈ θ.family.total ↔ (collarShear n z.1, z.2) ∈ θ.family.total) := fun j ↦ by
      by_cases hj : p.1.2 ∈ C j
      · obtain ⟨X, hX, heq⟩ := h j ⟨_, hj⟩
        have hs := fun t ht ↦ sameFieldMember_of_atParam_eq (heq t ht)
        filter_upwards [hX.product ⟨p.1, ((hs _ hj).1.mem_total_iff p.1.1).1 p.2⟩ hp] with z hz hzC
        exact ((hs _ hzC).1.mem_total_iff z.1).trans
          (hz.trans ((hs _ hzC).1.mem_total_iff (collarShear n z.1)).symm)
      · filter_upwards [((hC j).isOpen_compl.preimage continuous_snd).mem_nhds hj] with z hz hzC
        exact absurd hzC hz
    filter_upwards [eventually_all.2 hall] with z hz
    obtain ⟨j, hj⟩ := hcov z.2
    exact hz j hj

variable {x y z : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

/-- **Concatenation keeps collars.** Two deformations concatenate to one which has the properties
kept by both, and has collars along the maps into the parameters along which both have. -/
theorem exists_concatenation_collar (G : Deformation x y) (H : Deformation y z) :
    ∃ K : Deformation x z, (∀ Q S, G.KeepsOver Q S → H.KeepsOver Q S → K.KeepsOver Q S) ∧
      ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)),
        (∀ r, HasCollar (G.family a u r)) → (∀ r, HasCollar (H.family a u r)) →
          ∀ r, HasCollar (K.family a u r) := by
  let C : ∀ {a : SimplexCategory}, C(TopologicalSimplex a.len, I) → Bool →
      Set (TopologicalSimplex a.len) := fun r j ↦
    if j then {t | (r t : ℝ) ≤ 1 / 2} else {t | 1 / 2 ≤ (r t : ℝ)}
  let X : ∀ (a : SimplexCategory) (_ : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
      (_ : C(TopologicalSimplex a.len, I)), Bool → _ := fun a u r j ↦
    if j then G.family a u ((⟨firstHalf, continuous_firstHalf⟩ : C(I, I)).comp r)
    else H.family a u ((⟨secondHalf, continuous_secondHalf⟩ : C(I, I)).comp r)
  have hclosed : ∀ {a : SimplexCategory} (r : C(TopologicalSimplex a.len, I)) j,
      IsClosed (C r j) := fun r j ↦ by
    cases j
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
  have hcov : ∀ {a : SimplexCategory} (r : C(TopologicalSimplex a.len, I)) t,
      ∃ j, t ∈ C r j := fun r t ↦ by
    rcases le_total (r t : ℝ) (1 / 2) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hX : ∀ a u r j t, t ∈ C r j →
      atParam (X a u r j) t = joinedMember G H (u t) (r t) := fun a u r j t ht ↦ by
    cases j
    · replace ht : 1 / 2 ≤ (r t : ℝ) := ht
      refine (H.atParam_family u _ t).trans ?_
      show H.member (u t) (secondHalf (r t)) = _
      unfold joinedMember
      split_ifs with h
      · rw [show firstHalf (r t) = 1 from Subtype.ext (min_eq_left (by linarith)),
          show secondHalf (r t) = 0 from Subtype.ext (max_eq_left (by linarith)),
          H.member_zero, G.member_one]
      · rfl
    · refine (G.atParam_family u _ t).trans ?_
      show G.member (u t) (firstHalf (r t)) = _
      rw [joinedMember, if_pos (show (r t : ℝ) ≤ 1 / 2 from ht)]
  choose fam hfam using fun a u r ↦
    exists_family_of_members (hclosed r) (hcov r) _ (X a u r) (hX a u r)
  have hmember : ∀ s r, fam ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ r) =
      joinedMember G H s r := fun s r ↦ by
    refine eq_of_atParam_eq fun t ↦ (hfam _ _ _ t).trans ?_
    refine (StructuredFamily.eq_of_sameFieldMember fun v ↦ ?_).symm
    obtain rfl : t = v := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) t v
    exact sameFieldMember_pullField _ _ _
  have hat : ∀ {a c : SimplexCategory}
      (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len))
      (w : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a) t,
      atParam (pullField v w) t = atParam w (v t) := fun v w t ↦
    CobordismLow.DimensionOne.pullField_pullField _ v w
  refine ⟨⟨fam, fun {a c} u r v ↦ eq_of_atParam_eq fun t ↦ ?_,
    fun {a} u r hr ↦ eq_of_atParam_eq fun t ↦ ?_,
    fun {a} u r hr ↦ eq_of_atParam_eq fun t ↦ ?_⟩, fun Q S hG hH s hs r ↦ ?_,
    fun {a} u hG hH r ↦ ?_⟩
  · exact (hat v _ t).trans ((hfam a u r (v t)).trans (hfam c (u.comp v) (r.comp v) t).symm)
  · rw [hfam, hat, joinedMember, hr t, if_pos (by norm_num),
      show firstHalf 0 = 0 from Subtype.ext (by simp [firstHalf]), G.member_zero]
  · rw [hfam, hat, joinedMember, hr t, if_neg (by norm_num),
      show secondHalf 1 = 1 from Subtype.ext (by norm_num [secondHalf]), H.member_one]
  · change Q (fam _ _ _)
    rw [hmember, joinedMember]
    split_ifs
    exacts [hG s hs _, hH s hs _]
  · refine hasCollar_of_members (hclosed r) (hcov r) _ fun j _ ↦
      ⟨X a u r j, ?_, fun t ht ↦ (hfam a u r t).trans (hX a u r j t ht).symm⟩
    cases j
    · exact hH _
    · exact hG _

end CobordismProgram.Collar
