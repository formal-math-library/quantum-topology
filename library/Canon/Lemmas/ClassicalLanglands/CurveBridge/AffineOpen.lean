import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Finiteness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Affine open subsets of a curve

Let `X` be a smooth projective connected curve over an algebraically closed field. The open set
where a non-constant rational function is regular is affine: by strong approximation every point
has an affine basic open neighbourhood and finitely many of them have no common zero. Hence
finitely many closed points of an open subset have an affine neighbourhood inside it.

## Main results

* `CurveField.exists_strong_approximation_ord`: strong approximation to a given order.
* `ClassicalLanglands.CurveBridge.isAffineOpen_of_regular_iff`: the regular locus is affine.
* `ClassicalLanglands.CurveBridge.exists_isAffineOpen_le`: finitely many points have an affine
  neighbourhood inside every open containing them.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Polynomial AlgebraicSet

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- Strong approximation to a given order at finitely many places where `t` is finite, by an
element regular at the other places where `t` is finite. -/
theorem exists_strong_approximation_ord {t : K} (ht : Transcendental k t)
    (s : Finset (Place k K)) (hs : ∀ x ∈ s, t ∈ x.ring) (a : Place k K → K) (N : ℕ) :
    ∃ f : K, (∀ x ∈ s, f - a x = 0 ∨ (N : ℤ) ≤ ord x (f - a x)) ∧
      ∀ x : Place k K, t ∈ x.ring → x ∉ s → f ∈ x.ring := by
  obtain ⟨p, hp, -, hps⟩ := exists_aeval_mul_mem ht s hs (1 : K) N
  set m : K := aeval t p with hm
  have hm0 : m ≠ 0 := fun h => ht ⟨p, hp, h⟩
  obtain ⟨g, hg, hg'⟩ := exists_strong_approximation ht s hs fun x => a x / m
  refine ⟨m * g, fun x hx => or_iff_not_imp_left.2 fun hne => ?_,
    fun x hx hxs => mul_mem (aeval_mem_ring x hx p) (hg' x hx hxs)⟩
  have e : m * g - a x = m * (g - a x / m) := by field_simp
  have hne' : g - a x / m ≠ 0 := fun h => hne (by rw [e, h, mul_zero])
  have hmx := (hps x hx).2 one_ne_zero
  rw [mul_one] at hmx
  rw [e, ord_mul x hm0 hne']
  have := (mem_ring_iff x hne').1 (hg x hx)
  omega

end CurveField

namespace ClassicalLanglands.CurveBridge

open CurveField

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X]

omit f in
/-- A rational function regular at every point of an open set is a section over it. -/
theorem exists_germToFunctionField_eq {U : X.Opens} [Nonempty U] (z : X.functionField)
    (hz : ∀ x ∈ U, z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ s : Γ(X, U), X.germToFunctionField U s = z := by
  have hrep (x : U) : ∃ (V : X.Opens) (_ : x.1 ∈ V) (s : Γ(X, V)) (_ : Nonempty V),
      X.germToFunctionField V s = z := by
    obtain ⟨a, ha⟩ := hz x.1 x.2
    obtain ⟨V, hV, s, rfl⟩ := X.presheaf.exists_germ_eq a
    refine ⟨V, hV, s, ⟨⟨x.1, hV⟩⟩, ?_⟩
    rw [← ha]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply (X.presheaf) hV
      (genericPoint_specializes x.1) s).symm
  choose V hV s hne hs using hrep
  have hgen (W : X.Opens) [h : Nonempty W] : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.2).2 (by simpa using h.elim fun w => ⟨w.1, w.2⟩)
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V s := fun i j => by
    have : Nonempty ↑(V i ⊓ V j) := ⟨⟨_, @hgen (V i) (hne i), @hgen (V j) (hne j)⟩⟩
    refine X.germToFunctionField_injective (V i ⊓ V j) ?_
    have := hne i
    have := hne j
    exact ((X.presheaf.germ_res_apply _ _ _ _).trans (hs i)).trans
      ((X.presheaf.germ_res_apply _ _ _ _).trans (hs j)).symm
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing V s hcompat
  have hUV : U ≤ iSup V := fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hV ⟨x, hx⟩⟩
  refine ⟨X.presheaf.map (homOfLE hUV).op t, ?_⟩
  obtain ⟨x⟩ := ‹Nonempty U›
  have := hne x
  refine (X.presheaf.germ_res_apply (homOfLE hUV) _ _ t).trans ?_
  rw [← hs x, ← ht x]
  exact (X.presheaf.germ_res_apply _ _ (@hgen (V x) (hne x)) t).symm

variable [IsAlgClosed k] [IsSmoothProjectiveCurve f]

include f

/-- A section is invertible at a closed point exactly when its rational function is non-zero of
order zero there. -/
theorem mem_basicOpen_iff_ord {U : X.Opens} [Nonempty U] (s : Γ(X, U)) (x : closedPoints X)
    (hx : x.1 ∈ U) :
    letI := functionFieldAlgebra f
    x.1 ∈ X.basicOpen s ↔
      X.germToFunctionField U s ≠ 0 ∧ ord (toPlace f x) (X.germToFunctionField U s) = 0 := by
  let _ := functionFieldAlgebra f
  have hz : algebraMap _ X.functionField (X.presheaf.germ U x.1 hx s) =
      X.germToFunctionField U s :=
    TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx (genericPoint_specializes x.1) s
  have hmem : X.germToFunctionField U s ∈ (toPlace f x).ring :=
    (mem_toPlace_ring_iff f x _).2 ⟨_, hz⟩
  rw [Scheme.mem_basicOpen X s x.1 hx]
  refine ⟨fun h => ?_, fun ⟨h0, hord⟩ => ?_⟩
  · have h0 : X.germToFunctionField U s ≠ 0 := hz ▸ (h.map _).ne_zero
    refine ⟨h0, le_antisymm ?_ ((mem_ring_iff _ h0).1 hmem)⟩
    have hinv : (X.germToFunctionField U s)⁻¹ ∈ (toPlace f x).ring := by
      obtain ⟨u, hu⟩ := h
      exact (mem_toPlace_ring_iff f x _).2 ⟨↑u⁻¹, by rw [map_units_inv, hu, hz]⟩
    have := (mem_ring_iff _ (inv_ne_zero h0)).1 hinv
    rw [ord_inv] at this
    omega
  · obtain ⟨b, hb⟩ := (mem_toPlace_ring_iff f x _).1
      (mem_ring_of_ord_nonneg (toPlace f x) (f := (X.germToFunctionField U s)⁻¹)
        (by rw [ord_inv, hord, neg_zero]))
    have := isDiscreteValuationRing_stalk f x.2
    refine IsUnit.of_mul_eq_one b (IsFractionRing.injective _ X.functionField ?_)
    rw [map_mul, hz, hb, map_one, mul_inv_cancel₀ h0]

/-- The regular locus of a rational function is open. -/
theorem exists_opens_regular_iff (t : X.functionField) :
    letI := functionFieldAlgebra f
    ∃ U : X.Opens, Nonempty U ∧
      ∀ x : closedPoints X, x.1 ∈ U ↔ t ∈ (toPlace f x).ring := by
  let _ := functionFieldAlgebra f
  refine ⟨⟨{x | t ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range},
    isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩, ⟨⟨genericPoint X, ?_⟩⟩,
    fun x => (mem_toPlace_ring_iff f x t).symm⟩
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨V, hV, s, rfl⟩ := X.presheaf.exists_germ_eq a
    refine ⟨V, fun y hy => ⟨X.presheaf.germ V y hy s, ?_⟩, V.2, hV⟩
    rw [← ha]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hy (genericPoint_specializes y) s).trans
      (TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hV (genericPoint_specializes x) s).symm
  · refine ⟨t, ?_⟩
    exact congrArg (fun e => (e : X.presheaf.stalk _ ⟶ _) t)
      (X.presheaf.stalkSpecializes_refl (genericPoint X))

/-- Inside the regular locus of `t`: a section that is one at the given points and vanishes at
the other given points. -/
theorem exists_separating_section {U : X.Opens} [Nonempty U] {t : X.functionField}
    (ht : letI := functionFieldAlgebra f; Transcendental k t)
    (hU : letI := functionFieldAlgebra f
      ∀ x : closedPoints X, x.1 ∈ U ↔ t ∈ (toPlace f x).ring)
    (S F : Set (closedPoints X)) (hSfin : S.Finite) (hFfin : F.Finite)
    (hS : ∀ x ∈ S, x.1 ∈ U) (hF : ∀ x ∈ F, x.1 ∈ U) (hdisj : Disjoint S F) :
    ∃ g : Γ(X, U), g ≠ 0 ∧ (∀ x ∈ S, x.1 ∈ X.basicOpen g) ∧ ∀ x ∈ F, x.1 ∉ X.basicOpen g := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  let s : Finset (Place k X.functionField) := (hSfin.union hFfin).toFinset.image (toPlace f)
  have hs : ∀ P ∈ s, t ∈ P.ring := by
    simp only [s, Finset.mem_image, Set.Finite.mem_toFinset]
    rintro P ⟨x, hx, rfl⟩
    exact (hU x).1 (hx.elim (hS x) (hF x))
  let a : Place k X.functionField → X.functionField := fun P =>
    if ∃ x ∈ S, toPlace f x = P then 1 else 0
  obtain ⟨z₀, hz₀, hz₀'⟩ := exists_strong_approximation_ord ht s hs a 1
  obtain ⟨p, hp, -, hps⟩ := exists_aeval_mul_mem ht s hs (1 : X.functionField) 1
  -- a non-zero replacement if the approximation is zero
  obtain ⟨z, hz0, hzs, hzU⟩ : ∃ z : X.functionField, z ≠ 0 ∧
      (∀ P ∈ s, z - a P = 0 ∨ (1 : ℤ) ≤ ord P (z - a P)) ∧
      ∀ P : Place k X.functionField, t ∈ P.ring → P ∉ s → z ∈ P.ring := by
    by_cases h : z₀ = 0
    · subst h
      refine ⟨aeval t p, fun h => ht ⟨p, hp, h⟩, fun P hP => Or.inr ?_,
        fun P hP _ => aeval_mem_ring P hP p⟩
      have ha : a P = 0 := by
        rcases hz₀ P hP with h | h
        · simpa using h
        · by_contra hne
          have hone : a P = 1 := by
            simp only [a] at hne ⊢
            split <;> simp_all
          rw [hone, zero_sub, CurveField.ord_neg, ord_one] at h
          omega
      simpa [ha] using (hps P hP).2 one_ne_zero
    · exact ⟨z₀, h, hz₀, hz₀'⟩
  have hreg : ∀ x : closedPoints X, x.1 ∈ U → z ∈ (toPlace f x).ring := fun x hx => by
    by_cases hxs : toPlace f x ∈ s
    · have hax : a (toPlace f x) ∈ (toPlace f x).ring := by
        simp only [a]; split
        · exact one_mem _
        · exact zero_mem _
      rw [show z = (z - a (toPlace f x)) + a (toPlace f x) by ring]
      rcases hzs _ hxs with h | h
      · rw [h, zero_add]; exact hax
      · exact add_mem (mem_ring_of_ord_nonneg _ (by omega)) hax
    · exact hzU _ ((hU x).1 hx) hxs
  obtain ⟨g, hg⟩ := exists_germToFunctionField_eq (U := U) z fun x hx => by
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact ⟨z, congrArg (fun e => (e : X.presheaf.stalk _ ⟶ _) z)
        (X.presheaf.stalkSpecializes_refl (genericPoint X))⟩
    · exact (mem_toPlace_ring_iff f ⟨x, hcl⟩ z).1 (hreg ⟨x, hcl⟩ hx)
  refine ⟨g, fun h => hz0 (by rw [← hg, h, map_zero]), fun x hx => ?_, fun x hx => ?_⟩
  · refine (mem_basicOpen_iff_ord f g x (hS x hx)).2 ⟨hg ▸ hz0, ?_⟩
    have ha : a (toPlace f x) = 1 := if_pos ⟨x, hx, rfl⟩
    have hP : toPlace f x ∈ s := Finset.mem_image_of_mem _ (by simp [hx])
    rw [hg]
    rcases eq_or_ne (z - 1) 0 with h | h
    · rw [sub_eq_zero.1 h, ord_one]
    have hle := (hzs _ hP).resolve_left (by rwa [ha])
    rw [ha] at hle
    have := (ord_add_eq_of_lt (toPlace f x) one_ne_zero h (by rw [ord_one]; omega)).2
    rwa [add_sub_cancel, ord_one] at this
  · rw [mem_basicOpen_iff_ord f g x (hF x hx), hg, not_and]
    intro _ hord
    have ha : a (toPlace f x) = 0 := if_neg fun ⟨y, hy, hyx⟩ =>
      Set.disjoint_left.1 hdisj hy (toPlace_injective f hyx ▸ hx)
    have hP : toPlace f x ∈ s := Finset.mem_image_of_mem _ (by simp [hx])
    have := (hzs _ hP).resolve_left (by rwa [ha, sub_zero])
    rw [ha, sub_zero, hord] at this
    omega

/-- The closed points of `U` outside a non-empty open subset are finite. -/
theorem finite_closedPoints_diff (U V : X.Opens) [hV : Nonempty V] :
    {x : closedPoints X | x.1 ∈ U ∧ x.1 ∉ V}.Finite := by
  have hne : (V : Set X).Nonempty := hV.elim fun w => ⟨w.1, w.2⟩
  exact ((finite_compl_of_nonempty f V hne).preimage Subtype.val_injective.injOn).subset
    fun x hx => ⟨trivial, hx.2⟩

/-- The open set where a non-constant rational function is regular is affine. -/
theorem isAffineOpen_of_regular_iff {U : X.Opens} [Nonempty U] {t : X.functionField}
    (ht : letI := functionFieldAlgebra f; Transcendental k t)
    (hU : letI := functionFieldAlgebra f
      ∀ x : closedPoints X, x.1 ∈ U ↔ t ∈ (toPlace f x).ring) :
    IsAffineOpen U := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  let G : Set Γ(X, U) := {g | IsAffineOpen (X.basicOpen g)}
  refine isAffineOpen_of_isAffineOpen_basicOpen U G ?_ fun g hg => hg
  -- an element of `G` that is non-zero, and one non-zero at a given closed point
  have hG (S : Set (closedPoints X)) (hSfin : S.Finite) (V : X.Opens) (hV : IsAffineOpen V)
      (hVU : V ≤ U) (hne : Nonempty V) (hS : ∀ x ∈ S, x.1 ∈ V) :
      ∃ g ∈ G, g ≠ 0 ∧ ∀ x ∈ S, x.1 ∈ X.basicOpen g := by
    obtain ⟨g, hg0, hgS, hgF⟩ := exists_separating_section f ht hU S _ hSfin
      (finite_closedPoints_diff f U V) (fun x hx => hVU (hS x hx)) (fun x hx => hx.1)
      (Set.disjoint_left.2 fun x hx hx' => hx'.2 (hS x hx))
    refine ⟨g, ?_, hg0, hgS⟩
    have hsub : X.basicOpen g ≤ V := fun x hx => by
      rcases eq_genericPoint_or_isClosed f x with rfl | hcl
      · exact ((genericPoint_spec X).mem_open_set_iff V.2).2
          (by simpa using hne.elim fun w => ⟨w.1, w.2⟩)
      · by_contra hxV
        exact hgF ⟨x, hcl⟩ ⟨X.basicOpen_le g hx, hxV⟩ hx
    have := hV.basicOpen (X.presheaf.map (homOfLE hVU).op g)
    rwa [Scheme.basicOpen_res, inf_eq_right.2 hsub] at this
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hη, hV₀U⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (((genericPoint_spec X).mem_open_set_iff U.2).2
      (by simpa using ‹Nonempty U›.elim fun w => ⟨w.1, w.2⟩)) U.2
  obtain ⟨g₀, hg₀, hg₀ne, -⟩ := hG ∅ Set.finite_empty V₀ hV₀ hV₀U ⟨⟨_, hη⟩⟩ (by simp)
  set z₀ : X.functionField := X.germToFunctionField U g₀ with hz₀
  have hz₀ne : z₀ ≠ 0 := fun h =>
    hg₀ne (X.germToFunctionField_injective U (h.trans (map_zero _).symm))
  let Z : Set (closedPoints X) := {x | x.1 ∈ U ∧ ord (toPlace f x) z₀ ≠ 0}
  have hZfin : Z.Finite := ((finite_setOf_ord_ne_zero z₀).preimage
    (toPlace_injective f).injOn).subset fun x hx => hx.2
  have hlocal (x : Z) : ∃ g ∈ G, g ≠ 0 ∧ x.1.1 ∈ X.basicOpen g := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      x.2.1 U.2
    obtain ⟨g, hg, hg0, hgx⟩ := hG {x.1} (Set.finite_singleton _) V hV hVU ⟨⟨_, hxV⟩⟩
      (by simpa using hxV)
    exact ⟨g, hg, hg0, hgx _ rfl⟩
  choose g hgG hgne hgx using hlocal
  -- a combination of the local elements that is one at every zero of the first one
  have := hZfin.fintype
  let sZ : Finset (Place k X.functionField) := hZfin.toFinset.image (toPlace f)
  have hsZ : ∀ P ∈ sZ, t ∈ P.ring := by
    simp only [sZ, Finset.mem_image, Set.Finite.mem_toFinset]
    rintro P ⟨x, hx, rfl⟩
    exact (hU x).1 hx.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ P ∈ sZ, ord P z₀ ≤ N :=
    ⟨(sZ.sup fun P => (ord P z₀).toNat), fun P hP => by
      have := Finset.le_sup (f := fun P => (ord P z₀).toNat) hP
      omega⟩
  let z : Z → X.functionField := fun i => X.germToFunctionField U (g i)
  have hzmem (i : Z) (x : closedPoints X) (hx : x.1 ∈ U) : z i ∈ (toPlace f x).ring :=
    (mem_toPlace_ring_iff f x _).2 ⟨X.presheaf.germ U x.1 hx (g i),
      TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx (genericPoint_specializes x.1) _⟩
  have hinv (i : Z) : (z i)⁻¹ ∈ (toPlace f i.1).ring := by
    obtain ⟨-, hord⟩ := (mem_basicOpen_iff_ord f (g i) i.1 i.2.1).1 (hgx i)
    exact mem_ring_of_ord_nonneg _ (by rw [ord_inv, hord, neg_zero])
  have hcoef (i : Z) : ∃ c : X.functionField,
      (∀ P ∈ sZ, c - (if P = toPlace f i.1 then (z i)⁻¹ else 0) = 0 ∨
        (N : ℤ) ≤ ord P (c - (if P = toPlace f i.1 then (z i)⁻¹ else 0))) ∧
      ∀ P : Place k X.functionField, t ∈ P.ring → P ∉ sZ → c ∈ P.ring :=
    exists_strong_approximation_ord ht sZ hsZ _ N
  choose c hc hc' using hcoef
  have hcreg (i : Z) (x : closedPoints X) (hx : x.1 ∈ U) : c i ∈ (toPlace f x).ring := by
    by_cases hxs : toPlace f x ∈ sZ
    · have hax : (if toPlace f x = toPlace f i.1 then (z i)⁻¹ else 0) ∈ (toPlace f x).ring := by
        split
        · rename_i h; rw [h]; exact hinv i
        · exact zero_mem _
      rw [show c i = (c i - if toPlace f x = toPlace f i.1 then (z i)⁻¹ else 0) +
        (if toPlace f x = toPlace f i.1 then (z i)⁻¹ else 0) by ring]
      rcases hc i _ hxs with h | h
      · rw [h, zero_add]; exact hax
      · exact add_mem (mem_ring_of_ord_nonneg _ (by omega)) hax
    · exact hc' i _ ((hU x).1 hx) hxs
  let w : X.functionField := (1 - ∑ i, c i * z i) / z₀
  have hwreg (x : closedPoints X) (hx : x.1 ∈ U) : w ∈ (toPlace f x).ring := by
    set P := toPlace f x
    have hnum : 1 - ∑ i, c i * z i ∈ P.ring :=
      sub_mem (one_mem _) (sum_mem fun i _ => mul_mem (hcreg i x hx) (hzmem i x hx))
    by_cases hxZ : x ∈ Z
    · have hP : P ∈ sZ := Finset.mem_image_of_mem _ (hZfin.mem_toFinset.2 hxZ)
      have e : 1 - ∑ i, c i * z i =
          -∑ i, (c i - if P = toPlace f i.1 then (z i)⁻¹ else 0) * z i := by
        simp only [sub_mul, Finset.sum_sub_distrib, neg_sub]
        congr 1
        rw [Finset.sum_eq_single ⟨x, hxZ⟩ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)]
        · rw [if_pos rfl, inv_mul_cancel₀]
          exact fun h => hgne ⟨x, hxZ⟩
            (X.germToFunctionField_injective U (h.trans (map_zero _).symm))
        · rw [if_neg fun h => hi (Subtype.ext (toPlace_injective f h.symm)), zero_mul]
      have key : ∀ b : X.functionField, (b = 0 ∨ (N : ℤ) ≤ ord P b) → b / z₀ ∈ P.ring := by
        intro b hb
        rw [div_eq_mul_inv]
        rcases eq_or_ne b 0 with rfl | hb0
        · simp
        refine mem_ring_of_ord_nonneg P ?_
        rw [ord_mul P hb0 (inv_ne_zero hz₀ne), ord_inv]
        have := hb.resolve_left hb0
        have := hN P hP
        omega
      simp only [w]
      rw [e, neg_div, Finset.sum_div]
      simp only [mul_div_right_comm]
      exact neg_mem (sum_mem fun i _ => mul_mem (key _ (hc i P hP)) (hzmem i x hx))
    · have hord : ord P z₀ = 0 := by simpa [Z, hx] using hxZ
      rw [show w = (1 - ∑ i, c i * z i) * z₀⁻¹ from div_eq_mul_inv _ _]
      exact mul_mem hnum (mem_ring_of_ord_nonneg P (by rw [ord_inv, hord, neg_zero]))
  have hsec (v : X.functionField) (hv : ∀ x : closedPoints X, x.1 ∈ U → v ∈ (toPlace f x).ring) :
      ∃ s : Γ(X, U), X.germToFunctionField U s = v := by
    refine exists_germToFunctionField_eq v fun x hx => ?_
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact ⟨v, congrArg (fun e => (e : X.presheaf.stalk _ ⟶ _) v)
        (X.presheaf.stalkSpecializes_refl (genericPoint X))⟩
    · exact (mem_toPlace_ring_iff f ⟨x, hcl⟩ v).1 (hv ⟨x, hcl⟩ hx)
  choose cs hcs using fun i => hsec (c i) (hcreg i)
  obtain ⟨ws, hws⟩ := hsec w hwreg
  refine (Ideal.eq_top_iff_one _).2 ?_
  have hone : (1 : Γ(X, U)) = ws * g₀ + ∑ i, cs i * g i := by
    apply X.germToFunctionField_injective U
    simp only [map_one, map_add, map_mul, map_sum, hws, hcs, w, ← hz₀,
      div_mul_cancel₀ _ hz₀ne, z, sub_add_cancel]
  rw [hone]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span hg₀))
    (sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hgG i)))

/-- Finitely many closed points of an open set have an affine neighbourhood inside it. -/
theorem exists_isAffineOpen_le (W : X.Opens) [Nonempty W] (S : Set X) (hSfin : S.Finite)
    (hScl : ∀ x ∈ S, IsClosed ({x} : Set X)) (hS : S ⊆ W) :
    ∃ V : X.Opens, IsAffineOpen V ∧ V ≤ W ∧ S ⊆ V ∧ Nonempty V := by
  classical
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨u, hu⟩ := exists_transcendental (k := k) (K := X.functionField)
  let S' : Set (closedPoints X) := Subtype.val ⁻¹' S
  have hS'fin : S'.Finite := hSfin.preimage Subtype.val_injective.injOn
  have hval (x : closedPoints X) : ∃ a : k, u ∈ (toPlace f x).ring →
      u = algebraMap k X.functionField a ∨
        0 < ord (toPlace f x) (u - algebraMap k X.functionField a) := by
    by_cases hx : u ∈ (toPlace f x).ring
    · obtain ⟨a, ha⟩ := exists_sub_algebraMap_ord_pos (toPlace f x) hx
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose a ha using hval
  obtain ⟨c, hc⟩ := (hS'fin.image a).exists_notMem
  have hune (b : k) : u - algebraMap k X.functionField b ≠ 0 := fun h =>
    hu (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap b)
  let t : X.functionField := (u - algebraMap k X.functionField c)⁻¹
  have ht : Transcendental k t := fun h => hu <| by
    have := h.inv
    rw [inv_inv] at this
    simpa using this.add (isAlgebraic_algebraMap c)
  have hreg : ∀ x ∈ S', t ∈ (toPlace f x).ring := fun x hx => by
    set P := toPlace f x
    refine mem_ring_of_ord_nonneg P ?_
    rw [ord_inv, neg_nonneg]
    by_contra hlt
    push Not at hlt
    have hcP : algebraMap k X.functionField c ∈ P.ring := P.algebraMap_mem c
    have huP : u ∈ P.ring := by
      rw [show u = (u - algebraMap k X.functionField c) + algebraMap k X.functionField c by ring]
      exact add_mem (mem_ring_of_ord_nonneg P hlt.le) hcP
    have hpos := (ha x huP).resolve_left fun h => hu (h ▸ isAlgebraic_algebraMap _)
    have hne : algebraMap k X.functionField (c - a x) ≠ 0 :=
      (_root_.map_ne_zero _).2 (sub_ne_zero.2 fun h => hc ⟨x, hx, h.symm⟩)
    have := (ord_add_eq_of_lt P hne (hune c) (by rwa [ord_algebraMap])).2
    change 0 < ord P _ at hpos
    rw [ord_algebraMap] at this
    rw [show algebraMap k X.functionField (c - a x) + (u - algebraMap k X.functionField c) =
      u - algebraMap k X.functionField (a x) by rw [map_sub]; ring] at this
    omega
  obtain ⟨U, hUne, hU⟩ := exists_opens_regular_iff f t
  have hUaff := isAffineOpen_of_regular_iff f ht hU
  obtain ⟨g, hg0, hgS, hgF⟩ := exists_separating_section f ht hU S' _ hS'fin
    (finite_closedPoints_diff f U W) (fun x hx => (hU x).2 (hreg x hx)) (fun x hx => hx.1)
    (Set.disjoint_left.2 fun x hx hx' => hx'.2 (hS hx))
  refine ⟨X.basicOpen g, hUaff.basicOpen g, fun x hx => ?_,
    fun x hx => hgS ⟨x, hScl x hx⟩ hx, ⟨⟨genericPoint X, ?_⟩⟩⟩
  · rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact ((genericPoint_spec X).mem_open_set_iff W.2).2
        (by simpa using ‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩)
    · by_contra hxW
      exact hgF ⟨x, hcl⟩ ⟨X.basicOpen_le g hx, hxW⟩ hx
  · refine (Scheme.mem_basicOpen X g _ (((genericPoint_spec X).mem_open_set_iff U.2).2
      (by simpa using hUne.elim fun w => ⟨w.1, w.2⟩))).2 (isUnit_iff_ne_zero.2 ?_)
    exact fun h => hg0 (X.germToFunctionField_injective U (h.trans (map_zero _).symm))

end ClassicalLanglands.CurveBridge
