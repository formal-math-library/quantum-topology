import Canon.CobordismLow.Structured.Proofs.Generic.Thinning
import Canon.CobordismLow.Structured.Proofs.Stage.Deformations

/-!
# Deformations of families of bordisms with fields, and their concatenation

A deformation of a family over a simplex into another one gives, for maps of a simplex into the
parameters and into the interval, families which are natural in pullbacks and start and finish at
the pullbacks of the two families.  Deformations concatenate, as families glue along a closed
cover of the parameters.  When the members over the boundary keep a property which decides
membership in a subdiagram and the last members all have it, the family deforms into the
subdiagram relative to the boundary.

## Main definitions

* `CobordismLow.Tower.Deformation`: the deformations.
* `CobordismLow.Tower.Deformation.KeepsOver`: a property kept over a set of parameters.

## Main results

* `CobordismLow.Tower.exists_valueDeformation`: a homotopy of values gives a deformation.
* `CobordismLow.Tower.exists_concatenation`: concatenation.
* `CobordismLow.Tower.Deformation.deforms`: deformations into a subdiagram.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.DimensionOne (pullField pullFamily pullPoint continuous_pullPoint
  pullField_pullField pullField_map fibre_total_pullFamily sameFieldMember_pullField)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Tower

variable {n m : ℕ} {k : Fin n → ℕ} {a b c : SimplexCategory} {D : FieldType n}

/-- A deformation of a family over a simplex into another one. -/
structure Deformation (x y : StructuredFamily (fieldStructure D) m k b) where
  /-- The families along maps into the parameters and the interval. -/
  family : ∀ a : SimplexCategory, C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
    C(TopologicalSimplex a.len, I) → StructuredFamily (fieldStructure D) m k a
  natural : ∀ {a c : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (r : C(TopologicalSimplex a.len, I))
    (v : C(TopologicalSimplex c.len, TopologicalSimplex a.len)),
      pullField v (family a u r) = family c (u.comp v) (r.comp v)
  start : ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (r : C(TopologicalSimplex a.len, I)), (∀ t, r t = 0) → family a u r = pullField u x
  finish : ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (r : C(TopologicalSimplex a.len, I)), (∀ t, r t = 1) → family a u r = pullField u y

variable {x y z : StructuredFamily (fieldStructure D) m k b}

/-- The family at a time and a parameter. -/
abbrev Deformation.member (G : Deformation x y) (s : TopologicalSimplex b.len) (r : I) :
    StructuredFamily (fieldStructure D) m k ⦋0⦌ :=
  G.family ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ r)

/-- The members of a deformation are its families at single times and parameters. -/
theorem Deformation.atParam_family (G : Deformation x y)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (r : C(TopologicalSimplex a.len, I))
    (t : TopologicalSimplex a.len) : atParam (G.family a u r) t = G.member (u t) (r t) :=
  G.natural u r _

/-- The members at time zero. -/
theorem Deformation.member_zero (G : Deformation x y) (s : TopologicalSimplex b.len) :
    G.member s 0 = atParam x s :=
  G.start _ _ fun _ ↦ rfl

/-- The members at time one. -/
theorem Deformation.member_one (G : Deformation x y) (s : TopologicalSimplex b.len) :
    G.member s 1 = atParam y s :=
  G.finish _ _ fun _ ↦ rfl

/-- The members of a family along a deformation are those at single times and parameters. -/
theorem Deformation.sameFieldMember_member (G : Deformation x y)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (r : C(TopologicalSimplex a.len, I))
    (t : TopologicalSimplex a.len) :
    (G.family a u r).SameFieldMember t (G.member (u t) (r t)) (stdSimplex.vertex 0) := by
  rw [← G.atParam_family u r t]
  exact (sameFieldMember_pullField (a := ⦋0⦌)
    (ContinuousMap.const (TopologicalSimplex 0) t) _ (stdSimplex.vertex 0)).symm

/-- A deformation keeps a property over a set of parameters. -/
def Deformation.KeepsOver (G : Deformation x y)
    (Q : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
    (S : Set (TopologicalSimplex b.len)) : Prop :=
  ∀ s ∈ S, ∀ r, Q (G.member s r)

/-- A homotopy of admissible values on a family, starting at its field, deforms it, with the same
members, into the family with the last values. -/
theorem exists_valueDeformation (w : C(x.family.total × I, D.Value))
    (hw : ∀ p r, D.IsAdmissible (verticalTangent x.family.total p.1) (w (p, r)))
    (hw₀ : ∀ p, w (p, 0) = (x.str : TangentField D x.family.total).value p) :
    ∃ (y : StructuredFamily (fieldStructure D) m k b) (G : Deformation x y)
        (hy : y.family = x.family),
      (∀ p (hp : p ∈ y.family.total),
        (y.str : TangentField D y.family.total).value ⟨p, hp⟩ = w (⟨p, hy ▸ hp⟩, 1)) ∧
      ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
        (r : C(TopologicalSimplex a.len, I)), ∃ h : (G.family a u r).family = pullFamily u x.family,
          ∀ p (hp : p ∈ (G.family a u r).family.total),
            ((G.family a u r).str : TangentField D _).value ⟨p, hp⟩ =
              w (pullPoint u x.family ⟨p, h ▸ hp⟩, r p.2) := by
  let F : ∀ a : SimplexCategory, C(TopologicalSimplex a.len, TopologicalSimplex b.len) →
      C(TopologicalSimplex a.len, I) → StructuredFamily (fieldStructure D) m k a := fun a u r ↦
    ⟨pullFamily u x.family, ({
      value := fun p ↦ w (pullPoint u x.family p, r p.1.2)
      continuous_value := w.continuous.comp ((continuous_pullPoint u x.family).prodMk
        (r.continuous.comp (continuous_snd.comp continuous_subtype_val)))
      isAdmissible := fun p ↦ by
        rw [show verticalTangent (pullFamily u x.family).total p.1 =
            verticalTangent x.family.total (p.1.1, u p.1.2) by
          simp only [verticalTangent, fibre_total_pullFamily]]
        exact hw (pullPoint u x.family p) (r p.1.2) } : TangentField D _)⟩
  let y : StructuredFamily (fieldStructure D) m k b :=
    ⟨x.family, ({
      value := fun p ↦ w (p, 1)
      continuous_value := w.continuous.comp (continuous_id.prodMk continuous_const)
      isAdmissible := fun p ↦ hw p 1 } : TangentField D _)⟩
  refine ⟨y, ⟨F, fun _ _ _ ↦ rfl, fun u r hr ↦ ?_, fun u r hr ↦ ?_⟩, rfl, fun _ _ ↦ rfl,
    fun u r ↦ ⟨rfl, fun _ _ ↦ rfl⟩⟩
  · refine StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦ ?_
    change w (pullPoint u x.family ⟨p, hp⟩, r p.2) = _
    rw [hr]
    exact hw₀ _
  · refine StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦ ?_
    change w (pullPoint u x.family ⟨p, hp⟩, r p.2) = w (pullPoint u x.family ⟨p, hp⟩, 1)
    rw [hr]

/-- Twice a time, up to one. -/
def firstHalf (r : I) : I :=
  ⟨min 1 (2 * r), le_min zero_le_one (mul_nonneg two_pos.le r.2.1), min_le_left _ _⟩

/-- Twice a time less one, from zero on. -/
def secondHalf (r : I) : I :=
  ⟨max 0 (2 * r - 1), le_max_left _ _, max_le zero_le_one (by linarith [r.2.2])⟩

/-- The first half is continuous. -/
theorem continuous_firstHalf : Continuous firstHalf := by
  unfold firstHalf
  fun_prop

/-- The second half is continuous. -/
theorem continuous_secondHalf : Continuous secondHalf := by
  unfold secondHalf
  fun_prop

/-- The member of a concatenation. -/
def joinedMember (G : Deformation x y) (H : Deformation y z) (s : TopologicalSimplex b.len)
    (r : I) : StructuredFamily (fieldStructure D) m k ⦋0⦌ :=
  if (r : ℝ) ≤ 1 / 2 then G.member s (firstHalf r) else H.member s (secondHalf r)

/-- **Concatenation.** Deformations into a family and from it give a deformation which has the
properties kept by both. -/
theorem exists_concatenation (G : Deformation x y) (H : Deformation y z) :
    ∃ K : Deformation x z, ∀ Q S, G.KeepsOver Q S → H.KeepsOver Q S → K.KeepsOver Q S := by
  have hglue : ∀ (a : SimplexCategory) (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
      (r : C(TopologicalSimplex a.len, I)), ∃ θ : StructuredFamily (fieldStructure D) m k a,
      ∀ t, θ.SameFieldMember t (joinedMember G H (u t) (r t)) (stdSimplex.vertex 0) := by
    intro a u r
    let C : Bool → Set (TopologicalSimplex a.len) := fun j ↦
      if j then {t | (r t : ℝ) ≤ 1 / 2} else {t | 1 / 2 ≤ (r t : ℝ)}
    let X : Bool → StructuredFamily (fieldStructure D) m k a := fun j ↦
      if j then G.family a u ((⟨firstHalf, continuous_firstHalf⟩ : C(I, I)).comp r)
      else H.family a u ((⟨secondHalf, continuous_secondHalf⟩ : C(I, I)).comp r)
    have hX : ∀ j t, t ∈ C j →
        (X j).SameFieldMember t (joinedMember G H (u t) (r t)) (stdSimplex.vertex 0) := by
      intro j t ht
      cases j
      · change (H.family a u _).SameFieldMember _ _ _
        refine (H.sameFieldMember_member u _ t).trans ?_
        replace ht : 1 / 2 ≤ (r t : ℝ) := ht
        unfold joinedMember
        split_ifs with h
        · have e₁ : firstHalf (r t) = 1 :=
            Subtype.ext (min_eq_left (show (1 : ℝ) ≤ 2 * r t by linarith))
          have e₂ : secondHalf (r t) = 0 :=
            Subtype.ext (max_eq_left (show 2 * (r t : ℝ) - 1 ≤ 0 by linarith))
          change (H.member (u t) (secondHalf (r t))).SameFieldMember _ _ _
          rw [e₁, e₂, H.member_zero, G.member_one]
          exact ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩
        · exact ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩
      · change (G.family a u _).SameFieldMember _ _ _
        refine (G.sameFieldMember_member u _ t).trans ?_
        unfold joinedMember
        rw [if_pos (show (r t : ℝ) ≤ 1 / 2 from ht)]
        exact ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩
    have hC : ∀ j, IsClosed (C j) := by
      intro j
      cases j
      · exact isClosed_le continuous_const (by fun_prop)
      · exact isClosed_le (by fun_prop) continuous_const
    have hcov : ∀ t, ∃ j, t ∈ C j := fun t ↦ by
      rcases le_total (r t : ℝ) (1 / 2) with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    let incl : ∀ j, C(C j, TopologicalSimplex a.len) := fun j ↦
      ⟨Subtype.val, continuous_subtype_val⟩
    have hag : ∀ j j' t (h : t ∈ C j) (h' : t ∈ C j'), (X j).SameFieldMember t (X j') t :=
      fun j j' t h h' ↦ (hX j t h).trans (hX j' t h').symm
    obtain ⟨θ, hθ⟩ := BordismFamily.exists_glue hC hcov incl (fun j ↦ (X j).family)
      fun j j' t h h' ↦ (hag j j' t h h').1
    obtain ⟨φ, hφ⟩ := StructuredFamily.exists_glue (b := a) hC hcov incl X θ hθ
      fun j j' t h h' e ↦ (hag j j' t h h').2 e
    refine ⟨⟨θ, φ⟩, fun t ↦ ?_⟩
    obtain ⟨j, hj⟩ := hcov t
    have hmem : StructuredFamily.SameFieldMember
        (⟨θ, φ⟩ : StructuredFamily (fieldStructure D) m k a) t (X j) t :=
      ⟨hθ j ⟨t, hj⟩, fun e he he' ↦ hφ j ⟨t, hj⟩ e he he'⟩
    exact hmem.trans (hX j t hj)
  choose fam hfam using hglue
  have hpoint : ∀ (s : TopologicalSimplex b.len) (r : I),
      fam ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ r) = joinedMember G H s r :=
    fun s r ↦ StructuredFamily.eq_of_sameFieldMember fun t ↦ by
      obtain rfl : t = stdSimplex.vertex 0 :=
        Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) t _
      exact hfam _ _ _ _
  refine ⟨⟨fam, fun {a c} u r v ↦ ?_, fun {a} u r hr ↦ ?_, fun {a} u r hr ↦ ?_⟩,
    fun Q S hG hH s hs r ↦ ?_⟩
  · exact StructuredFamily.eq_of_sameFieldMember fun t ↦
      ((sameFieldMember_pullField v _ t).trans (hfam a u r (v t))).trans
        (hfam c (u.comp v) (r.comp v) t).symm
  · refine StructuredFamily.eq_of_sameFieldMember fun t ↦ (hfam a u r t).trans ?_
    have e : joinedMember G H (u t) (r t) = atParam x (u t) := by
      rw [joinedMember, hr t, if_pos (by norm_num),
        show firstHalf 0 = 0 from Subtype.ext (by simp [firstHalf]), G.member_zero]
    rw [e]
    exact (sameFieldMember_pullField _ x _).trans (sameFieldMember_pullField u x t).symm
  · refine StructuredFamily.eq_of_sameFieldMember fun t ↦ (hfam a u r t).trans ?_
    have e : joinedMember G H (u t) (r t) = atParam z (u t) := by
      rw [joinedMember, hr t, if_neg (by norm_num),
        show secondHalf 1 = 1 from Subtype.ext (by norm_num [secondHalf]), H.member_one]
    rw [e]
    exact (sameFieldMember_pullField _ z _).trans (sameFieldMember_pullField u z t).symm
  · change Q (fam _ _ _)
    rw [hpoint, joinedMember]
    split_ifs
    exacts [hG s hs _, hH s hs _]

/-- A deformation whose members over the boundary keep a property deciding membership in a
subdiagram, and whose last members all have it, deforms the family into the subdiagram relative
to the boundary. -/
theorem Deformation.deforms {A : Local.Sub (fieldBord D)} {d : Local.Index n}
    {Q : ((fieldBord D).obj d) _⦋0⦌ → Prop}
    (hA : ∀ {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), A.Mem x ↔
      ∀ s : TopologicalSimplex l, Q ((Stage.fieldPullbacks D).pull
        (ContinuousMap.const (TopologicalSimplex 0) s) x))
    {l : ℕ} {x y : ((fieldBord D).obj d) _⦋l⦌}
    (G : Deformation (b := ⦋l⦌) (x : StructuredFamily (fieldStructure D) _ _ _) y)
    (hG : G.KeepsOver Q {s | ∃ i, s i = 0})
    (hy : ∀ s, Q (atParam (b := ⦋l⦌) (y : StructuredFamily (fieldStructure D) _ _ _) s)) :
    (Stage.fieldPullbacks D).Deforms A x := by
  refine ⟨fun {a} w ↦ G.family ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w),
    fun {a a'} α w ↦ (pullField_map α _).symm.trans
      (G.natural _ _ (TopologicalSimplex.map α)),
    fun u ↦ G.start _ _ fun _ ↦ rfl, fun {a} w hw ↦ (hA _).2 fun t ↦ ?_⟩
  change Q (atParam (G.family ⦋a⦌ _ _) t)
  rw [G.atParam_family]
  rcases hw t with h | h
  · rw [show ContinuousMap.fst.comp w t = 1 from h, G.member_one]
    exact hy _
  · exact hG _ h _

end CobordismLow.Tower
