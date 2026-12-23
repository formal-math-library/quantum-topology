import Canon.Lemmas.Cluster.Scattering.Generic

/-!
# The joints of a finite scattering diagram

The singular locus of a scattering diagram with finitely many walls is a finite union of rational
polyhedral cones of codimension two, its joints.  In particular the relative boundary of a wall is
the union of facets of the wall.  In the plane the walls that are not incoming are the rays spanned
by their directions.

## Main statements

* `Checks.ScatteringJoints.exists_joints`: the singular locus is the union of the joints.
* `Checks.ScatteringJoints.support_eq_ray_of_not_isIncoming`: outgoing walls of the plane.
-/

namespace Checks.ScatteringJoints

open Cluster Matrix

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The inequalities of a wall can be chosen so that each of them is needed, and strict ones hold
at some point of the wall. -/
theorem exists_irredundant (W : Wall B k) : ∃ S : Finset (ι → ℤ),
    (∀ x, x ∈ W.support ↔ intPairing (wallNormal W.normal) x = 0 ∧
      ∀ a ∈ S, 0 ≤ intPairing a x) ∧
    (∃ p, intPairing (wallNormal W.normal) p = 0 ∧ ∀ a ∈ S, 0 < intPairing a p) ∧
    ∀ a ∈ S, ∃ y, intPairing (wallNormal W.normal) y = 0 ∧ intPairing a y < 0 ∧
      ∀ b ∈ S, b ≠ a → 0 ≤ intPairing b y := by
  classical
  have hex : ∃ S : Finset (ι → ℤ), ∀ x, x ∈ W.support ↔
      intPairing (wallNormal W.normal) x = 0 ∧ ∀ a ∈ S, 0 ≤ intPairing a x := by
    obtain ⟨S, hS⟩ := W.support_polyhedral
    refine ⟨S, fun x => ?_⟩
    rw [hS]
    simp [wallHyperplane]
  obtain ⟨S, hS, hmin⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card hex
  have hneed : ∀ a ∈ S, ∃ y, intPairing (wallNormal W.normal) y = 0 ∧ intPairing a y < 0 ∧
      ∀ b ∈ S, b ≠ a → 0 ≤ intPairing b y := by
    intro a ha
    by_contra hno
    push Not at hno
    have hcard := hmin (j := S.erase a) (fun x => (hS x).trans ⟨fun h => ⟨h.1, fun b hb =>
      h.2 b (Finset.mem_of_mem_erase hb)⟩, fun h => ⟨h.1, fun b hb => ?_⟩⟩)
      (Finset.card_le_card (Finset.erase_subset a S))
    · exact absurd (Finset.card_erase_lt_of_mem ha) (not_lt.2 hcard)
    by_cases hba : b = a
    · subst hba
      by_contra hlt
      obtain ⟨c, hc, hcb, hcx⟩ := hno x h.1 (not_le.1 hlt)
      exact absurd (h.2 c (Finset.mem_erase.2 ⟨hcb, hc⟩)) (not_le.2 hcx)
    · exact h.2 b (Finset.mem_erase.2 ⟨hba, hb⟩)
  refine ⟨S, hS, ?_, hneed⟩
  have hpos : ∀ a ∈ S, ∃ q ∈ W.support, 0 < intPairing a q := by
    intro a ha
    by_contra hno
    push Not at hno
    obtain ⟨y, hy, hay, -⟩ := hneed a ha
    have hy' : y ∈ Submodule.span ℝ W.support := W.span_support' ▸ hy
    have hle : Submodule.span ℝ W.support ≤
        LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ a : ι → ℝ)) :=
      Submodule.span_le.2 fun q hq => le_antisymm (hno q hq) (((hS q).1 hq).2 a ha)
    exact absurd (hle hy' : intPairing a y = 0) hay.ne
  choose! q hq hqpos using hpos
  refine ⟨∑ a ∈ S, q a, ?_, fun a ha => ?_⟩
  · have h : ∀ T ⊆ S, intPairing (wallNormal W.normal) (∑ a ∈ T, q a) = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [intPairing]
      | insert b T hb ih =>
        intro hT
        rw [Finset.sum_insert hb, intPairing_add_right,
          ih fun x hx => hT (Finset.mem_insert_of_mem hx),
          W.intPairing_eq_zero (hq b (hT (Finset.mem_insert_self b T))), add_zero]
    exact h S subset_rfl
  · have h : ∀ T ⊆ S, 0 ≤ intPairing a (∑ b ∈ T, q b) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [intPairing]
      | insert b T hb ih =>
        intro hT
        rw [Finset.sum_insert hb, intPairing_add_right]
        exact add_nonneg (((hS _).1 (hq b (hT (Finset.mem_insert_self b T)))).2 a ha)
          (ih fun x hx => hT (Finset.mem_insert_of_mem hx))
    rw [← Finset.add_sum_erase S q ha, intPairing_add_right]
    exact add_pos_of_pos_of_nonneg (hqpos a ha) (h _ (Finset.erase_subset a S))

/-- The rational polyhedral cones: the intersections of finitely many closed half-spaces with
integer covectors. -/
def IsRationalCone (j : Set (ι → ℝ)) : Prop :=
  ∃ S : Finset (ι → ℤ), j = ⋂ a ∈ S, intPairing a ⁻¹' Set.Ici 0

/-- The intersection of two rational polyhedral cones is one. -/
theorem IsRationalCone.inter {j j' : Set (ι → ℝ)} (h : IsRationalCone j)
    (h' : IsRationalCone j') : IsRationalCone (j ∩ j') := by
  classical
  obtain ⟨S, rfl⟩ := h
  obtain ⟨S', rfl⟩ := h'
  refine ⟨S ∪ S', ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
  exact ⟨fun h a ha => ha.elim (h.1 a) (h.2 a), fun h => ⟨fun a ha => h a (Or.inl ha),
    fun a ha => h a (Or.inr ha)⟩⟩

/-- The hyperplane of an integer covector is a rational polyhedral cone. -/
theorem isRationalCone_hyperplane (a : ι → ℤ) :
    IsRationalCone {x : ι → ℝ | intPairing a x = 0} := by
  classical
  refine ⟨{a, -a}, ?_⟩
  ext x
  have h : intPairing (-a) x = -intPairing a x := by
    have := intPairing_zsmul_left (-1) a x
    simpa using this
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_preimage, Set.mem_Ici, forall_eq_or_imp, forall_eq, h]
  exact ⟨fun h => by rw [h]; simp, fun h => le_antisymm (neg_nonneg.1 h.2) h.1⟩

/-- The support of a wall is a rational polyhedral cone. -/
theorem isRationalCone_support (W : Wall B k) : IsRationalCone W.support := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [hS]
  exact (isRationalCone_hyperplane _).inter ⟨S, rfl⟩

/-- The relative boundary of a wall is a finite union of rational polyhedral cones of codimension
two. -/
theorem exists_facets (W : Wall B k) : ∃ J : Set (Set (ι → ℝ)), J.Finite ∧
    intrinsicFrontier ℝ W.support = ⋃₀ J ∧
    ∀ j ∈ J, IsRationalCone j ∧ Module.finrank ℝ (Submodule.span ℝ j) + 2 = Fintype.card ι := by
  classical
  obtain ⟨S, hS, ⟨p, hp, hpS⟩, hneed⟩ := exists_irredundant W
  set n := wallNormal W.normal with hn
  refine ⟨(fun a => W.support ∩ {x | intPairing a x = 0}) '' S, S.finite_toSet.image _, ?_, ?_⟩
  · have hsupp : W.support = {x : ι → ℝ | (Int.cast ∘ n : ι → ℝ) ⬝ᵥ x = 0 ∧
        ∀ a ∈ S.image (fun a => (Int.cast ∘ a : ι → ℝ)), 0 ≤ a ⬝ᵥ x} := by
      ext x
      rw [hS]
      simp [intPairing]
    rw [hsupp, intrinsicFrontier_polyhedralCone _ _ hp
      (by simpa [intPairing] using hpS), ← hsupp]
    ext x
    simp [intPairing, hS]
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨(isRationalCone_support W).inter (isRationalCone_hyperplane a), ?_⟩
    obtain ⟨y, hy, hay, hby⟩ := hneed a ha
    set K := LinearMap.ker (dotProductBilin ℝ ℝ (Int.cast ∘ n : ι → ℝ)) with hK
    set f := dotProductBilin ℝ ℝ (Int.cast ∘ a : ι → ℝ) with hf
    set z : ι → ℝ := intPairing a p • y + (-intPairing a y) • p with hz
    have hzn : intPairing n z = 0 := by
      rw [hz, intPairing_add_right, intPairing_smul_right, intPairing_smul_right, hy, hp]
      ring
    have hza : intPairing a z = 0 := by
      rw [hz, intPairing_add_right, intPairing_smul_right, intPairing_smul_right]
      ring
    have hzb : ∀ b ∈ S.erase a, 0 < intPairing b z := by
      intro b hb
      rw [Finset.mem_erase] at hb
      rw [hz, intPairing_add_right, intPairing_smul_right, intPairing_smul_right]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hpS a ha).le (hby b hb.2 hb.1))
        (mul_pos (neg_pos.2 hay) (hpS b hb.2))
    have hspan : Submodule.span ℝ (W.support ∩ {x | intPairing a x = 0}) =
        K ⊓ LinearMap.ker f := by
      refine le_antisymm (Submodule.span_le.2 fun x hx => ⟨((hS x).1 hx.1).1, hx.2⟩) ?_
      intro v hv
      have hzW : z ∈ W.support := by
        refine (hS z).2 ⟨hzn, fun b hb => ?_⟩
        by_cases hba : b = a
        · exact hba ▸ hza.ge
        · exact (hzb b (Finset.mem_erase.2 ⟨hba, hb⟩)).le
      refine mem_span_of_nhds (U := ⋂ b ∈ S.erase a, {x | 0 < intPairing b x}) (y := z) ?_
        (show z ∈ _ ∩ _ from ⟨hzW, hza⟩) fun ε hε => ?_
      · rw [Filter.biInter_finset_mem]
        exact fun b hb => (isOpen_lt continuous_const (continuous_intPairing b)).mem_nhds (hzb b hb)
      · have hn0 : intPairing n (z + ε • v) = 0 := by
          rw [intPairing_add_right, intPairing_smul_right, hzn, show intPairing n v = 0 from hv.1]
          ring
        have ha0 : intPairing a (z + ε • v) = 0 := by
          rw [intPairing_add_right, intPairing_smul_right, hza, show intPairing a v = 0 from hv.2]
          ring
        refine ⟨(hS _).2 ⟨hn0, fun b hb => ?_⟩, ha0⟩
        by_cases hba : b = a
        · exact hba ▸ ha0.ge
        · exact le_of_lt (a := (0 : ℝ)) (Set.mem_iInter₂.1 hε b (Finset.mem_erase.2 ⟨hba, hb⟩))
    have hrange : LinearMap.range (f ∘ₗ K.subtype) = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.surjective fun h =>
        hay.ne (LinearMap.congr_fun h (⟨y, hy⟩ : K)))
    have h1 := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ K.subtype)
    rw [hrange, finrank_top, Module.finrank_self, LinearMap.ker_comp] at h1
    have h2 : Module.finrank ℝ K + 1 = Fintype.card ι :=
      finrank_ker_dotProduct W.cast_wallNormal_ne_zero
    have h3 := Submodule.finrank_map_subtype_eq K ((LinearMap.ker f).comap K.subtype)
    rw [Submodule.map_comap_subtype] at h3
    rw [hspan]
    omega

/-- **The singular locus is the union of the joints.**  For a scattering diagram with finitely many
walls it is the union of finitely many rational polyhedral cones of codimension two. -/
theorem exists_joints (𝔇 : ScatteringDiagram B k) (h : 𝔇.walls.Finite) :
    ∃ J : Set (Set (ι → ℝ)), J.Finite ∧ 𝔇.singularLocus = ⋃₀ J ∧
      ∀ j ∈ J, IsRationalCone j ∧
        Module.finrank ℝ (Submodule.span ℝ j) + 2 = Fintype.card ι := by
  choose J hfin hJ hcone using exists_facets (B := B) (k := k)
  refine ⟨(⋃ W ∈ 𝔇.walls, J W) ∪
    {j | (∃ W₁ ∈ 𝔇.walls, ∃ W₂ ∈ 𝔇.walls, W₁.support ∩ W₂.support = j) ∧
      Module.finrank ℝ (Submodule.span ℝ j) + 2 = Fintype.card ι},
    (h.biUnion fun W _ => hfin W).union ?_, ?_, ?_⟩
  · refine Set.Finite.subset (h.image2 (fun W₁ W₂ => W₁.support ∩ W₂.support) h) ?_
    rintro j ⟨⟨W₁, h₁, W₂, h₂, rfl⟩, -⟩
    exact ⟨W₁, h₁, W₂, h₂, rfl⟩
  · rw [Set.sUnion_union, ScatteringDiagram.singularLocus]
    congr 1
    · simp only [Set.sUnion_iUnion, hJ]
    · ext x
      simp only [Set.mem_iUnion, Set.mem_sUnion]
      constructor
      · rintro ⟨W₁, h₁, W₂, h₂, hx, hd⟩
        exact ⟨_, ⟨⟨W₁, h₁, W₂, h₂, rfl⟩, hd⟩, hx⟩
      · rintro ⟨_, ⟨⟨W₁, h₁, W₂, h₂, rfl⟩, hd⟩, hx⟩
        exact ⟨W₁, h₁, W₂, h₂, hx, hd⟩
  · rintro j (hj | ⟨⟨W₁, -, W₂, -, rfl⟩, hd⟩)
    · simp only [Set.mem_iUnion] at hj
      obtain ⟨W, -, hj⟩ := hj
      exact hcone W j hj
    · exact ⟨(isRationalCone_support W₁).inter (isRationalCone_support W₂), hd⟩

/-- **Outgoing walls of the plane.**  In rank two a wall that is not incoming is the ray of the
non-negative multiples of its direction `-p*(n₀)`, so that it points outward. -/
theorem support_eq_ray_of_not_isIncoming (hι : Fintype.card ι = 2) (W : Wall B k)
    (hW : ¬ W.IsIncoming) : W.support =
      {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • -(Int.cast ∘ wallExponent B W.normal : ι → ℝ)} := by
  set q : ι → ℝ := Int.cast ∘ wallExponent B W.normal with hq
  set K := LinearMap.ker
    (dotProductBilin ℝ ℝ (Int.cast ∘ wallNormal W.normal : ι → ℝ)) with hK
  obtain ⟨S, hS⟩ := W.support_polyhedral
  have hmem : ∀ x, x ∈ W.support ↔ intPairing (wallNormal W.normal) x = 0 ∧
      ∀ a ∈ S, 0 ≤ intPairing a x := fun x => by
    rw [hS]
    simp [wallHyperplane]
  have hqK : intPairing (wallNormal W.normal) q = 0 := by
    have h := intPairing_intCast (wallNormal W.normal) (wallExponent B W.normal)
    rwa [dotProduct_comm, wallExponent_dotProduct_wallNormal W.skew, Int.cast_zero] at h
  have hq0 : q ≠ 0 := fun h => W.normal_ne_zero' <| by
    have h0 : B.mulVec (Nat.cast ∘ W.normal) = B.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      exact funext fun i => by simpa [hq, wallExponent] using congrFun h i
    exact Finsupp.ext fun j => by simpa using congrFun (W.injective h0) j
  have hspanq : ∀ x, intPairing (wallNormal W.normal) x = 0 → ∃ t : ℝ, t • q = x := by
    intro x hx
    have h1 : Module.finrank ℝ K + 1 = Fintype.card ι :=
      finrank_ker_dotProduct W.cast_wallNormal_ne_zero
    have hK1 : Module.finrank ℝ K = 1 := by omega
    obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hK1
      (x := (⟨q, hqK⟩ : K)) (fun h => hq0 (congrArg Subtype.val h)) ⟨x, hx⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  have hneg : ∃ a ∈ S, intPairing a q < 0 := by
    by_contra hno
    push Not at hno
    exact hW ((hmem q).2 ⟨hqK, hno⟩)
  obtain ⟨a, ha, haq⟩ := hneg
  have hle : ∀ t : ℝ, t • q ∈ W.support → t ≤ 0 := fun t ht => by
    have h := ((hmem _).1 ht).2 a ha
    rw [intPairing_smul_right] at h
    by_contra hpos
    exact absurd h (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 hpos) haq))
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s • q ∈ W.support ∧ s < 0 := by
    by_contra hno
    push Not at hno
    have h0 : W.support ⊆ {0} := fun x hx => by
      obtain ⟨t, rfl⟩ := hspanq x ((hmem x).1 hx).1
      rw [le_antisymm (hle t hx) (hno t hx), zero_smul]
      rfl
    have h1 : Submodule.span ℝ W.support = ⊥ := Submodule.span_eq_bot.2 fun x hx => h0 hx
    have h2 := W.support_dim
    rw [h1, finrank_bot] at h2
    omega
  ext x
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := hspanq x ((hmem x).1 hx).1
    exact ⟨-t, neg_nonneg.2 (hle t hx), by rw [smul_neg, neg_smul, neg_neg]⟩
  · rintro ⟨t, ht, rfl⟩
    rw [smul_neg, ← neg_smul]
    refine (hmem _).2 ⟨by rw [intPairing_smul_right, hqK, mul_zero], fun b hb => ?_⟩
    have h := ((hmem _).1 hs).2 b hb
    rw [intPairing_smul_right] at h ⊢
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 ht) (nonpos_of_mul_nonneg_right h hs0)

end Checks.ScatteringJoints
