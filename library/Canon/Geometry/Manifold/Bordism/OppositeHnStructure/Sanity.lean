/-
Tests for the opposite of an `Hₙ`-structure.
-/
import Canon.Geometry.Manifold.Bordism.OppositeHnStructure
import Canon.Geometry.Manifold.Bordism.HnStructure.Sanity
import Canon.Lemmas.Bordism.BlockInclusion
import Canon.Lemmas.Bordism.FlatStructure
import Canon.Lemmas.SymmetryType.ExtendedKernel

/-!
# Tests for the opposite of an `Hₙ`-structure

* Stages: a stage embeds `G` onto the preimage of `O(n)` under `ρ₃`, with `ρ` the restriction of
  `ρ₃`; the group `SO(n + 3)` is a stage of `SO(n)` three dimensions up, and `O(n + 3)` one of
  `O(n)`, but not one of `SO(2)`; a stabilization of a symmetry type gives a stage at every
  level, whose group `Ĝ` is the extended symmetry group of the stabilization.
* The group `Ĝ`: its elements are the triples `(g, ε, A)` with `ρ₃(g) = diag(A, ε·I₃)`, determined
  by `g`; the group `G` is the kernel of the sign; the determinant of `ρ₃(g)` is `ε det A`; the
  image of `ρ` contains `SO(n)`.  For `SO(n)` the sign is the determinant of `A`, so in dimension
  `0` the sign `-1` does not occur; for `O(n)` the group `Ĝ` is `{±1} × O(n)`.
* The bundle `P′`: it is the complement of `P` in `P ×_G Ĝ`, it lies over the base of `P`, the
  group acts through `Ĝ`, and right multiplication by an element `γ` of sign `-1` maps `P` onto
  it, turning the action of `G` into its composite with the conjugation by `γ`.
* The opposite structure: the frames of `θ′` over the class of `([p, y], C)` are the frames of `θ`
  over the class of `(p, A * C)`, for `y` over `diag(A, -I₃)`; for a stage inside `SO(n + 3)` the
  matrices `A` have determinant `-1`; the opposite of the opposite has the frames of the first
  structure.
* Flat space: for `SO(n)` the frames of the opposite of a flat structure are the frames of the
  flat structure with the other orientation; in the plane, the standard frame is a frame of the
  oriented plane and not of its opposite; for `O(n)` every frame is a frame of the opposite.
-/

namespace OppositeHnStructureSanity

open Bundle MulOpposite Topology Matrix SymmetryType FlatFrame Manifold

universe u v w

/-! ### Stages -/

/-- The special orthogonal group is a topological group. -/
local instance instIsTopologicalGroupSpecial (m : ℕ) :
    IsTopologicalGroup (specialOrthogonalGroup (Fin m) ℝ) :=
  isTopologicalGroup_specialOrthogonalGroup m

/-- A stage in the words of the source: the homomorphism `i` embeds `G` onto the preimage of
`O(n)` under `ρ₃`, on `G` the homomorphism `ρ₃` is `ρ` followed by the inclusion of `O(n)` in
`O(n + 3)`, and the image of `ρ₃` contains `SO(n + 3)`. -/
theorem isThreeStage_iff {n : ℕ} {G : Type v} [Group G] [TopologicalSpace G] {G₃ : Type w}
    [Group G₃] [TopologicalSpace G₃] {ρ : G →ₜ* orthogonalGroup (Fin n) ℝ}
    {ρ₃ : G₃ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ} {i : G →ₜ* G₃} :
    IsThreeStage ρ ρ₃ i ↔
      IsEmbedding i ∧ (∀ h, ρ₃ (i h) = blockInclusion n (ρ h)) ∧
        Set.range i = ρ₃ ⁻¹' Set.range (blockInclusion n) ∧
          Set.range (specialOrthogonalInclusion (n + 3)) ⊆ Set.range ρ₃ := by
  constructor
  · intro hs
    refine ⟨⟨hs.isInducing, fun a b hab ↦ ?_⟩, hs.hom_apply, ?_, ?_⟩
    · have h1 : signBlock n (1, ρ b) = signBlock n (1, ρ a) := by
        rw [← hs.hom_apply, ← hs.hom_apply, hab]
      exact (hs.existsUnique_eq (i a) (ρ a) (hs.hom_apply a)).unique ⟨rfl, rfl⟩
        ⟨hab.symm, (Prod.ext_iff.1 (signBlock_injective n h1)).2⟩
    · ext g
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨ρ h, (hs.hom_apply h).symm⟩
      · rintro ⟨A, hA⟩
        obtain ⟨h, ⟨hh, -⟩, -⟩ := hs.existsUnique_eq g A hA.symm
        exact ⟨h, hh⟩
    · rintro _ ⟨B, rfl⟩
      obtain ⟨g, hg⟩ := hs.specialOrthogonal_le B.1 B.2
      exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨hemb, hρ, hrange, hSO⟩
    refine ⟨hemb.isInducing, hρ, fun g A hg ↦ ?_, fun A hA ↦ ?_⟩
    · obtain ⟨h, rfl⟩ : g ∈ Set.range i := by
        rw [hrange]
        exact ⟨A, hg.symm⟩
      have h1 : ρ h = A := (Prod.ext_iff.1 (signBlock_injective n ((hρ h).symm.trans hg))).2
      exact ⟨h, ⟨rfl, h1⟩, fun h' hh' ↦ hemb.injective hh'.1⟩
    · obtain ⟨g, hg⟩ := hSO ⟨⟨A, hA⟩, rfl⟩
      exact ⟨g, congrArg Subtype.val hg⟩

/-- The stage of `SO(n)` three dimensions up: the group `SO(n + 3)` with its inclusion in
`O(n + 3)`, and `SO(n)` embedded by `A ↦ diag(A, I₃)`. -/
theorem isThreeStage_special (n : ℕ) :
    IsThreeStage (specialOrthogonalInclusion n) (specialOrthogonalInclusion (n + 3))
      (specialBlockInclusion n) :=
  ⟨isInducing_specialBlockInclusion n, specialOrthogonalInclusion_specialBlockInclusion n,
    existsUnique_specialBlockInclusion_eq n, fun A hA ↦ ⟨⟨A, hA⟩, rfl⟩⟩

/-- The stage of `O(n)` three dimensions up: the group `O(n + 3)` with the identity
homomorphism, and `O(n)` embedded by `A ↦ diag(A, I₃)`. -/
theorem isThreeStage_full (n : ℕ) :
    IsThreeStage (ContinuousMonoidHom.id (orthogonalGroup (Fin n) ℝ))
      (ContinuousMonoidHom.id (orthogonalGroup (Fin (n + 3)) ℝ)) (blockInclusion n) :=
  ⟨isInducing_blockInclusion n, fun _ ↦ rfl,
    fun _ A hg ↦ ⟨A, ⟨hg.symm, rfl⟩, fun _ hh ↦ hh.2⟩,
    fun A hA ↦ ⟨⟨A, (mem_specialOrthogonalGroup_iff.1 hA).1⟩, rfl⟩⟩

/-- The group `O(5)` with the identity homomorphism is not a stage of `SO(2)`: the preimage of
`O(2)` is all of `O(2)`, which contains a reflection and is larger than `SO(2)`. -/
theorem not_isThreeStage_special_id
    (i : specialOrthogonalGroup (Fin 2) ℝ →ₜ* orthogonalGroup (Fin (2 + 3)) ℝ) :
    ¬ IsThreeStage (specialOrthogonalInclusion 2)
      (ContinuousMonoidHom.id (orthogonalGroup (Fin (2 + 3)) ℝ)) i := by
  intro hs
  obtain ⟨h, ⟨-, hh⟩, -⟩ := hs.existsUnique_eq (signBlock 2 (1, axisReflection)) axisReflection rfl
  have h1 : (axisReflection : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← hh, coe_specialOrthogonalInclusion]
    exact (mem_specialOrthogonalGroup_iff.1 h.2).2
  rw [det_axisReflection] at h1
  norm_num at h1

/-- A stabilization of a symmetry type gives a stage three dimensions up at every level: the
group `H_{m+3}` with `ρ_{m+3}` is a stage of `ρ_m`. -/
theorem exists_isThreeStage_of_stabilization {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H]
    {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ) :
    ∃ i : T.group k →ₜ* T.group (k + 3),
      IsThreeStage (⟨T.ρ k, T.continuous_ρ k⟩ : T.group k →ₜ* orthogonalGroup (Fin (n + k)) ℝ)
        (⟨T.ρ (k + 3), T.continuous_ρ (k + 3)⟩ :
          T.group (k + 3) →ₜ* orthogonalGroup (Fin (n + k + 3)) ℝ) i := by
  obtain ⟨j, hinj, hcont, hj, hsurj⟩ := T.exists_extendedGroup_hom k
  have hi_inj : Function.Injective ((T.extendedFst k).comp j) :=
    (T.extendedFst_injective k).comp hinj
  have hi_cont : Continuous ((T.extendedFst k).comp j) :=
    (T.continuous_extendedFst k).comp hcont
  refine ⟨⟨(T.extendedFst k).comp j, hi_cont⟩, (hi_cont.isClosedEmbedding hi_inj).isInducing,
    fun h ↦ (T.ρ_extendedFst k (j h)).trans (congrArg _ (hj h)), fun g A hg ↦ ?_,
    T.specialOrthogonal_le (k + 3)⟩
  obtain ⟨h, hh⟩ := hsurj ⟨(g, 1, A), (T.mem_extendedGroup_iff k).2 hg⟩ rfl
  refine ⟨h, ⟨congrArg (T.extendedFst k) hh, ?_⟩, fun h' hh' ↦ hi_inj (hh'.1.trans
    (congrArg (T.extendedFst k) hh).symm)⟩
  have h1 := hj h
  rw [hh] at h1
  exact (congrArg Prod.snd h1).symm

/-- The group `Ĝ` of the stage of a stabilization is the extended symmetry group `Ĥ_m` of the
stabilization. -/
theorem extendedStageGroup_stabilization {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H]
    {S : SymmetryType n H} (T : S.Stabilization) (k : ℕ) :
    extendedStageGroup (⟨T.ρ (k + 3), T.continuous_ρ (k + 3)⟩ :
      T.group (k + 3) →ₜ* orthogonalGroup (Fin (n + k + 3)) ℝ) = T.extendedGroup k :=
  rfl

section Groups

variable {n : ℕ} {G : Type v} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* orthogonalGroup (Fin n) ℝ} {G₃ : Type w} [Group G₃] [TopologicalSpace G₃]
  (ρ₃ : G₃ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ) {i : G →ₜ* G₃}

/-- A triple `(g, ε, A)` lies in the group `Ĝ` exactly when `ρ₃(g)` is the block matrix
`diag(A, ε·I₃)`. -/
theorem mem_extendedGroup_iff (g : G₃) (ε : ℤˣ) (A : orthogonalGroup (Fin n) ℝ) :
    (g, ε, A) ∈ extendedStageGroup ρ₃ ↔
      (ρ₃ g : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) =
        blockDiagThree (A : Matrix (Fin n) (Fin n) ℝ) ((ε : ℤ) : ℝ) :=
  Subtype.ext_iff

/-- The first projection identifies `Ĝ` with a subgroup of `G₃`: an element of `Ĝ` is determined
by its component in `G₃`. -/
theorem extendedGroup_fst_injective :
    Function.Injective fun y : extendedStageGroup ρ₃ ↦ y.1.1 := by
  rintro ⟨⟨g, p⟩, hy⟩ ⟨⟨g', p'⟩, hy'⟩ (rfl : g = g')
  have h : signBlock n p = signBlock n p' := (show ρ₃ g = signBlock n p from hy).symm.trans hy'
  obtain rfl := signBlock_injective n h
  rfl

/-- The sign of `Ĝ` is a homomorphism to `{±1}`. -/
theorem sign_mul (y y' : extendedStageGroup ρ₃) : (y * y').1.2.1 = y.1.2.1 * y'.1.2.1 := rfl

/-- The determinant of the matrix of an element of `Ĝ` in `O(n + 3)` is the sign times the
determinant of its component in `O(n)`. -/
theorem det_hom_fst (y : extendedStageGroup ρ₃) :
    (ρ₃ y.1.1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).det =
      ((y.1.2.1 : ℤ) : ℝ) * (y.1.2.2 : Matrix (Fin n) (Fin n) ℝ).det := by
  rw [show ρ₃ y.1.1 = signBlock n y.1.2 from y.2]
  exact det_signBlock n _ _

/-- When `ρ₃` has its image in `SO(n + 3)`, the component in `O(n)` of an element of sign `-1`
of `Ĝ` has determinant `-1`. -/
theorem det_snd_eq_neg_one (hSO : ∀ g, (ρ₃ g : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).det = 1)
    (y : extendedStageGroup ρ₃) (hy : y.1.2.1 = -1) :
    (y.1.2.2 : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := det_hom_fst ρ₃ y
  rw [hSO, hy] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
  linarith

variable {ρ₃} (hs : IsThreeStage ρ ρ₃ i)

/-- The image of `G` in `Ĝ` is the kernel of the sign: the sequence `1 → G → Ĝ → {±1}` is
exact. -/
theorem mem_range_extendedIncl_iff (y : extendedStageGroup ρ₃) :
    y ∈ Set.range hs.extendedIncl ↔ y.1.2.1 = 1 :=
  ⟨by rintro ⟨h, rfl⟩; rfl, hs.exists_extendedIncl_eq y⟩

/-- The homomorphism of `Ĝ` to `{±1} × O(n)` restricts on `G` to `h ↦ (1, ρ(h))`. -/
theorem extendedIncl_snd (h : G) : (hs.extendedIncl h).1.2 = (1, ρ h) := rfl

include hs in
/-- The condition on a symmetry type is a consequence of the stage: the image of `ρ` contains
the special orthogonal group `SO(n)`. -/
theorem exists_hom_eq_of_det_eq_one (A : orthogonalGroup (Fin n) ℝ)
    (hA : (A : Matrix (Fin n) (Fin n) ℝ).det = 1) : ∃ h, ρ h = A := by
  obtain ⟨g, hg⟩ := hs.specialOrthogonal_le (signBlock n (1, A))
    (mem_specialOrthogonalGroup_iff.2 ⟨(signBlock n (1, A)).2, by
      rw [det_signBlock, hA, Units.val_one, Int.cast_one, one_mul]⟩)
  obtain ⟨h, ⟨-, hh⟩, -⟩ := hs.existsUnique_eq g A (Subtype.ext hg)
  exact ⟨h, hh⟩

end Groups

/-- The sign `-1` does not occur in dimension `0` for the stage of `SO(0)`: the matrix `-I₃` has
determinant `-1`.  So the dimension has to be positive. -/
theorem not_exists_sign_eq_neg_one_specialStage_zero :
    ¬ ∃ γ : extendedStageGroup (n := 0) (specialOrthogonalInclusion (0 + 3)), γ.1.2.1 = -1 := by
  rintro ⟨γ, hγ⟩
  have h := det_hom_fst (n := 0) (specialOrthogonalInclusion (0 + 3)) γ
  rw [hγ] at h
  have h1 : (specialOrthogonalInclusion (0 + 3) γ.1.1 :
      Matrix (Fin (0 + 3)) (Fin (0 + 3)) ℝ).det = 1 :=
    (mem_specialOrthogonalGroup_iff.1 γ.1.1.2).2
  rw [h1, det_fin_zero] at h
  norm_num at h

/-- For the stage of `O(n)` the homomorphism of `Ĝ` to `{±1} × O(n)` is bijective. -/
theorem bijective_snd_fullStage (n : ℕ) :
    Function.Bijective fun y : extendedStageGroup
      (ContinuousMonoidHom.id (orthogonalGroup (Fin (n + 3)) ℝ)) ↦ y.1.2 := by
  refine ⟨fun y y' h ↦ extendedGroup_fst_injective _ ?_, fun p ↦
    ⟨⟨(signBlock n p, p), rfl⟩, rfl⟩⟩
  exact (show y.1.1 = signBlock n y.1.2 from y.2).trans
    ((congrArg (signBlock n) h).trans (show y'.1.1 = signBlock n y'.1.2 from y'.2).symm)

/-! ### The bundle of the opposite structure -/

section Bundles

variable {n : ℕ} {G : Type v} [Group G] [TopologicalSpace G]
  {ρ : G →ₜ* orthogonalGroup (Fin n) ℝ} {G₃ : Type w} [Group G₃] [TopologicalSpace G₃]
  [IsTopologicalGroup G₃] {ρ₃ : G₃ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ} {i : G →ₜ* G₃}
  (hs : IsThreeStage ρ ρ₃ i) (hn : 0 < n) {B : Type*} [TopologicalSpace B]
  (P : PrincipalBundle.{u} G B)

/-- The total space of `P′` is the complement of `P` in `P ×_G Ĝ`: its image is the complement
of the set of the classes of the pairs `(p, 1)`. -/
theorem range_val_oppositeBundle :
    Set.range (fun z : (hs.oppositeBundle hn P).E ↦ (z.1 : P.extendGroup hs.extendedIncl)) =
      (Set.range fun p : P.E ↦ PrincipalBundle.extendGroup.mk hs.extendedIncl (p, 1))ᶜ := by
  ext w
  induction w using Quot.ind with
  | mk a =>
    obtain ⟨p, x⟩ := a
    constructor
    · rintro ⟨z, hz⟩ ⟨q, hq⟩
      have h2 := z.2
      simp only at hz hq
      rw [hz, ← hq] at h2
      exact absurd (congrArg Units.val (show (1 : ℤˣ) = -1 from h2)) (by decide)
    · intro hw
      rcases Int.units_eq_one_or x.1.2.1 with h1 | h1
      · obtain ⟨h, hh⟩ := hs.exists_extendedIncl_eq x h1
        refine absurd ⟨op h • p, Quot.sound ⟨h, ?_⟩⟩ hw
        simp only [← hh, op_inv, smul_smul, inv_mul_cancel, one_smul, mul_one]
      · exact ⟨⟨Quot.mk _ (p, x), h1⟩, rfl⟩

/-- The class of `(p, y)` with `y` of sign `-1` is a point of `P′` over the point below `p`. -/
theorem oppositeBundle_proj_mk (p : P.E) (y : extendedStageGroup ρ₃) (hy : y.1.2.1 = -1) :
    (hs.oppositeBundle hn P).proj ⟨PrincipalBundle.extendGroup.mk hs.extendedIncl (p, y), hy⟩ =
      P.proj p := rfl

/-- The group `G` acts on `P′` through `Ĝ`: the action of `h` on a point of `P′` is the action of
`j(h)` on it as a point of `P ×_G Ĝ`. -/
theorem oppositeBundle_smul_val (z : (hs.oppositeBundle hn P).E) (h : G) :
    ((op h • z : (hs.oppositeBundle hn P).E).1 : P.extendGroup hs.extendedIncl) =
      op (hs.extendedIncl h) • (z.1 : P.extendGroup hs.extendedIncl) := rfl

/-- Over the empty base the bundle `P′` has no points. -/
theorem isEmpty_oppositeBundle [IsEmpty B] : IsEmpty (hs.oppositeBundle hn P).E :=
  ⟨fun z ↦ isEmptyElim ((hs.oppositeBundle hn P).proj z)⟩

/-- The isomorphism from `P′ ×_G O(n)` to `P ×_G O(n)` sends the class of `([p, y], C)`, for `y`
over `diag(A, -I₃)`, to the class of `(p, A * C)`. -/
theorem oppositeFrameHomeomorph_mk (p : P.E) (y : extendedStageGroup ρ₃) (hy : y.1.2.1 = -1)
    (C : orthogonalGroup (Fin n) ℝ) :
    hs.oppositeFrameHomeomorph hn P (PrincipalBundle.extendGroup.mk (P := hs.oppositeBundle hn P) ρ
      (⟨PrincipalBundle.extendGroup.mk hs.extendedIncl (p, y), hy⟩, C)) =
      PrincipalBundle.extendGroup.mk ρ (p, y.1.2.2 * C) := rfl

omit [IsTopologicalGroup G₃] in
/-- In `P ×_G Ĝ` the class of `(p · h, y)` is the class of `(p, j(h) * y)`. -/
theorem mk_smul_eq (p : P.E) (h : G) (y : extendedStageGroup ρ₃) :
    PrincipalBundle.extendGroup.mk hs.extendedIncl (op h • p, y) =
      PrincipalBundle.extendGroup.mk hs.extendedIncl (p, hs.extendedIncl h * y) :=
  (Quot.sound ⟨h⁻¹, Prod.ext (by rw [inv_inv])
    (by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])⟩).symm

/-- Right multiplication by an element `γ` of sign `-1` of `Ĝ` maps `P` onto `P′`: every point
of `P′` is the class of `(p, γ)` for some point `p` of `P`. -/
theorem exists_val_eq_mk (γ : extendedStageGroup ρ₃) (hγ : γ.1.2.1 = -1)
    (z : (hs.oppositeBundle hn P).E) :
    ∃ p : P.E, (z.1 : P.extendGroup hs.extendedIncl) =
      PrincipalBundle.extendGroup.mk hs.extendedIncl (p, γ) := by
  obtain ⟨w, hw⟩ := z
  induction w using Quot.ind with
  | mk a =>
    obtain ⟨q, y⟩ := a
    obtain ⟨h, hh⟩ := hs.exists_extendedIncl_eq (y * γ⁻¹) (by
      show y.1.2.1 * γ.1.2.1⁻¹ = 1
      rw [show y.1.2.1 = -1 from hw, hγ]; rfl)
    refine ⟨op h • q, ?_⟩
    rw [mk_smul_eq, hh, inv_mul_cancel_right]
    rfl

omit [IsTopologicalGroup G₃] in
/-- Under `p ↦ [p, γ]` the action of `h` on `P` corresponds to the action on `P′` of the element
`k` of `G` with `j(k) = γ⁻¹ * j(h) * γ`: the bundle `P′` is the bundle `P` with the action of `G`
composed with the automorphism of `G` that conjugation by `γ` induces. -/
theorem mk_smul_eq_smul_mk (γ : extendedStageGroup ρ₃) (p : P.E) (h k : G)
    (hk : hs.extendedIncl k = γ⁻¹ * hs.extendedIncl h * γ) :
    PrincipalBundle.extendGroup.mk hs.extendedIncl (op h • p, γ) =
      op (hs.extendedIncl k) • PrincipalBundle.extendGroup.mk hs.extendedIncl (p, γ) := by
  rw [mk_smul_eq]
  show _ = PrincipalBundle.extendGroup.mk hs.extendedIncl (p, γ * hs.extendedIncl k)
  rw [hk, ← mul_assoc, mul_inv_cancel_left]

end Bundles

/-! ### The opposite structure -/

section Structures

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I 1 X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {G : Type v} [Group G] [TopologicalSpace G] {ρ : G →ₜ* orthogonalGroup (Fin n) ℝ}
  {G₃ : Type w} [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
  {ρ₃ : G₃ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ} {i : G →ₜ* G₃}
  (hs : IsThreeStage ρ ρ₃ i) (hn : 0 < n) (str : HnStructure.{u} I X ρ)

/-- The bundle of the opposite structure is the bundle `P′` of the points of sign `-1`. -/
theorem opposite_bundle :
    (HnStructure.opposite hs hn str).bundle = hs.oppositeBundle hn str.bundle := rfl

/-- The isomorphism of the opposite structure is the restriction to the sign `-1` of the
extension of `θ`: the frame of `θ′` over the class of `([p, y], C)` is the frame of `θ` over the
class of `(p, A * C)`, where `y` lies over `diag(A, -I₃)`. -/
theorem opposite_θ_symm_mk (p : str.bundle.E) (y : extendedStageGroup ρ₃) (hy : y.1.2.1 = -1)
    (C : orthogonalGroup (Fin n) ℝ) :
    (HnStructure.opposite hs hn str).θ.symm
      (PrincipalBundle.extendGroup.mk (P := (HnStructure.opposite hs hn str).bundle) ρ
        (⟨PrincipalBundle.extendGroup.mk hs.extendedIncl (p, y), hy⟩, C)) =
      str.θ.symm (PrincipalBundle.extendGroup.mk ρ (p, y.1.2.2 * C)) := rfl

/-- The frame which `θ` sends to the class of `(p, A * C)` is sent by `θ′` to the class of
`([p, y], C)`, for `y` in `Ĝ` over `diag(A, -I₃)`. -/
theorem opposite_θ_eq_mk {b : OrthonormalFrameBundle I X} (p : str.bundle.E)
    (y : extendedStageGroup ρ₃) (hy : y.1.2.1 = -1) (C : orthogonalGroup (Fin n) ℝ)
    (hb : str.θ b = PrincipalBundle.extendGroup.mk ρ (p, y.1.2.2 * C)) :
    (HnStructure.opposite hs hn str).θ b =
      PrincipalBundle.extendGroup.mk (P := (HnStructure.opposite hs hn str).bundle) ρ
        (⟨PrincipalBundle.extendGroup.mk hs.extendedIncl (p, y), hy⟩, C) := by
  rw [← Homeomorph.eq_symm_apply, opposite_θ_symm_mk, ← hb, Homeomorph.symm_apply_apply]

/-- When `ρ₃` has its image in `SO(n + 3)` the opposite structure reverses the orientation: the
frame of `θ′` over the class of `(z, C)` is the frame of `θ` over a class `(p, A * C)` with `A` of
determinant `-1`. -/
theorem opposite_reverses_orientation
    (hSO : ∀ g, (ρ₃ g : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ).det = 1)
    (z : (HnStructure.opposite hs hn str).bundle.E) (C : orthogonalGroup (Fin n) ℝ) :
    ∃ (p : str.bundle.E) (A : orthogonalGroup (Fin n) ℝ),
      (A : Matrix (Fin n) (Fin n) ℝ).det = -1 ∧
        (HnStructure.opposite hs hn str).θ.symm (PrincipalBundle.extendGroup.mk ρ (z, C)) =
          str.θ.symm (PrincipalBundle.extendGroup.mk ρ (p, A * C)) := by
  obtain ⟨w, hw⟩ := z
  induction w using Quot.ind with
  | mk a =>
    obtain ⟨p, y⟩ := a
    exact ⟨p, y.1.2.2, det_snd_eq_neg_one ρ₃ hSO y hw, rfl⟩

/-- Taking the opposite twice gives the first structure back: over the point `[[p, γ], γ⁻¹]` of
the bundle of the opposite of the opposite, with `γ` of sign `-1`, the frames are the frames of
the first structure over `p`. -/
theorem opposite_opposite_θ_symm_mk (p : str.bundle.E) (γ : extendedStageGroup ρ₃)
    (hγ : γ.1.2.1 = -1) (C : orthogonalGroup (Fin n) ℝ) :
    (HnStructure.opposite hs hn (HnStructure.opposite hs hn str)).θ.symm
      (PrincipalBundle.extendGroup.mk
        (P := (HnStructure.opposite hs hn (HnStructure.opposite hs hn str)).bundle) ρ
        (⟨PrincipalBundle.extendGroup.mk (P := (HnStructure.opposite hs hn str).bundle)
          hs.extendedIncl (⟨PrincipalBundle.extendGroup.mk hs.extendedIncl (p, γ), hγ⟩, γ⁻¹),
            (show (γ⁻¹ : extendedStageGroup ρ₃).1.2.1 = -1 from
              (congrArg (·⁻¹) hγ).trans rfl)⟩, C)) =
      str.θ.symm (PrincipalBundle.extendGroup.mk ρ (p, C)) := by
  refine (opposite_θ_symm_mk hs hn (HnStructure.opposite hs hn str)
    ⟨PrincipalBundle.extendGroup.mk hs.extendedIncl (p, γ), hγ⟩ γ⁻¹ _ C).trans ?_
  refine (opposite_θ_symm_mk hs hn str p γ hγ _).trans ?_
  congr 3
  show γ.1.2.2 * (γ.1.2.2⁻¹ * C) = C
  rw [mul_inv_cancel_left]

end Structures

/-! ### Flat space with an orientation -/

section Flat

attribute [local instance] FlatFrame.isContinuousRiemannianBundle

variable {n : ℕ}

/-- The flat structures used here are the flat structures of the tests of the structures
themselves. -/
theorem flatStructure_eq_flatOf {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (ρ : G →ₜ* orthogonalGroup (Fin n) ℝ) (S : orthogonalGroup (Fin n) ℝ) :
    flatStructure ρ S = HnStructureSanity.flatOf ρ S :=
  rfl

/-- The frames of the opposite of a flat structure for the special orthogonal group: a frame `b`
comes from the bundle `P′` exactly when `S * M(b)` has determinant `-1`, where `M(b)` is the
matrix of the frame, whereas it comes from the bundle of the flat structure itself exactly when
this determinant is `1`. -/
theorem flatStructure_opposite_θ_mem_range_iff (hn : 0 < n) (S : orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (HnStructure.opposite (isThreeStage_special n) hn
        (flatStructure (specialOrthogonalInclusion n) S)).θ b ∈
        Set.range (fun z ↦ PrincipalBundle.extendGroup.mk
          (P := (HnStructure.opposite (isThreeStage_special n) hn
            (flatStructure (specialOrthogonalInclusion n) S)).bundle)
          (specialOrthogonalInclusion n) (z, 1)) ↔
      ((S * toMatrix b.frame : orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  constructor
  · rintro ⟨⟨w, hw⟩, hz⟩
    induction w using Quot.ind with
    | mk a =>
      obtain ⟨p, y⟩ := a
      have h1 := congrArg (HnStructure.opposite (isThreeStage_special n) hn
        (flatStructure (specialOrthogonalInclusion n) S)).θ.symm hz
      rw [Homeomorph.symm_apply_apply] at h1
      have h2 : (flatStructure (specialOrthogonalInclusion n) S).θ b =
          PrincipalBundle.extendGroup.mk (specialOrthogonalInclusion n) (p, y.1.2.2 * 1) := by
        rw [← h1]
        exact ((flatStructure (specialOrthogonalInclusion n) S).θ.apply_symm_apply _)
      have h3 := congrArg
        (PrincipalBundle.trivialExtendGroupHomeomorph (specialOrthogonalInclusion n)) h2
      rw [trivialExtendGroupHomeomorph_flatStructure_θ] at h3
      have h4 : S * toMatrix b.frame =
          specialOrthogonalInclusion n p.2 * (y.1.2.2 * 1) :=
        (congrArg Prod.snd h3).trans (congrArg Prod.snd
          (PrincipalBundle.trivialExtendGroupHomeomorph_mk (specialOrthogonalInclusion n)
            p.1 p.2 (y.1.2.2 * 1)))
      rw [h4, mul_one, Submonoid.coe_mul, det_mul, coe_specialOrthogonalInclusion,
        (mem_specialOrthogonalGroup_iff.1 p.2.2).2, one_mul]
      exact det_snd_eq_neg_one (specialOrthogonalInclusion (n + 3))
        (fun g ↦ (mem_specialOrthogonalGroup_iff.1 g.2).2) y hw
  · intro hdet
    have hmem : (signBlock n (-1, S * toMatrix b.frame) :
        Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) ∈ specialOrthogonalGroup (Fin (n + 3)) ℝ :=
      mem_specialOrthogonalGroup_iff.2 ⟨(signBlock n _).2, by
        rw [det_signBlock, hdet]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        norm_num⟩
    let y : extendedStageGroup (specialOrthogonalInclusion (n + 3)) :=
      ⟨(⟨_, hmem⟩, -1, S * toMatrix b.frame), rfl⟩
    exact ⟨⟨PrincipalBundle.extendGroup.mk (isThreeStage_special n).extendedIncl
        ((b.proj, 1), y), rfl⟩,
      (opposite_θ_eq_mk (isThreeStage_special n) hn
        (flatStructure (specialOrthogonalInclusion n) S)
        (b.proj, 1) y rfl 1 (by rw [flatStructure_θ_apply, mul_one]; rfl)).symm⟩

/-- The opposite of an orientation is the other orientation, on flat space: the frames of the
opposite of the flat structure with matrix `S` are the frames of the flat structure with matrix
`R * S`, for every orthogonal matrix `R` of determinant `-1`. -/
theorem flatStructure_opposite_θ_mem_range_iff_flatStructure (hn : 0 < n)
    (S R : orthogonalGroup (Fin n) ℝ) (hR : (R : Matrix (Fin n) (Fin n) ℝ).det = -1)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (HnStructure.opposite (isThreeStage_special n) hn
        (flatStructure (specialOrthogonalInclusion n) S)).θ b ∈
        Set.range (fun z ↦ PrincipalBundle.extendGroup.mk
          (P := (HnStructure.opposite (isThreeStage_special n) hn
            (flatStructure (specialOrthogonalInclusion n) S)).bundle)
          (specialOrthogonalInclusion n) (z, 1)) ↔
      (flatStructure (specialOrthogonalInclusion n) (R * S)).θ b ∈
        Set.range (fun p ↦ PrincipalBundle.extendGroup.mk
          (P := PrincipalBundle.trivial (EuclideanSpace ℝ (Fin n))
            (specialOrthogonalGroup (Fin n) ℝ))
          (specialOrthogonalInclusion n) (p, 1)) := by
  rw [flatStructure_opposite_θ_mem_range_iff, flatStructure_θ_mem_range_iff, mul_assoc]
  have h : ((R * (S * toMatrix b.frame) : orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det = -((S * toMatrix b.frame :
        orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det := by
    change ((R : Matrix (Fin n) (Fin n) ℝ) * ((S * toMatrix b.frame :
      orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)).det = _
    rw [det_mul, hR, neg_one_mul]
  rw [h]
  constructor <;> intro h' <;> linarith

/-- The opposite of the oriented plane is the plane with the other orientation: a frame comes
from the bundle of the opposite structure exactly when its matrix has determinant `-1`. -/
theorem orientedPlane_opposite_θ_mem_range_iff
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :
    (HnStructure.opposite (isThreeStage_special 2) two_pos
        (flatStructure (specialOrthogonalInclusion 2) 1)).θ b ∈
        Set.range (fun z ↦ PrincipalBundle.extendGroup.mk
          (P := (HnStructure.opposite (isThreeStage_special 2) two_pos
            (flatStructure (specialOrthogonalInclusion 2) 1)).bundle)
          (specialOrthogonalInclusion 2) (z, 1)) ↔
      (toMatrix b.frame : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  rw [flatStructure_opposite_θ_mem_range_iff, one_mul]

/-- The standard frame of the oriented plane at a point `x`, whose matrix is the identity, is a
frame of the oriented plane and not of its opposite. -/
theorem standardFrame_notMem_opposite (x : EuclideanSpace ℝ (Fin 2)) :
    (HnStructure.opposite (isThreeStage_special 2) two_pos
        (flatStructure (specialOrthogonalInclusion 2) 1)).θ ⟨x, ofMatrix x 1⟩ ∉
      Set.range (fun z ↦ PrincipalBundle.extendGroup.mk
        (P := (HnStructure.opposite (isThreeStage_special 2) two_pos
          (flatStructure (specialOrthogonalInclusion 2) 1)).bundle)
        (specialOrthogonalInclusion 2) (z, 1)) := by
  rw [orientedPlane_opposite_θ_mem_range_iff, toMatrix_ofMatrix, OneMemClass.coe_one, det_one]
  norm_num

/-- For the full orthogonal group a structure singles out no frames, and neither does its
opposite: every frame of flat space comes from the bundle `P′` of the opposite of a flat
structure for `O(n)`. -/
theorem fullStage_opposite_θ_mem_range (hn : 0 < n) (S : orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalFrameBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (HnStructure.opposite (isThreeStage_full n) hn
        (flatStructure (ContinuousMonoidHom.id (orthogonalGroup (Fin n) ℝ)) S)).θ b ∈
      Set.range (fun z ↦ PrincipalBundle.extendGroup.mk
        (P := (HnStructure.opposite (isThreeStage_full n) hn
          (flatStructure (ContinuousMonoidHom.id (orthogonalGroup (Fin n) ℝ)) S)).bundle)
        (ContinuousMonoidHom.id (orthogonalGroup (Fin n) ℝ)) (z, 1)) := by
  let y : extendedStageGroup (ContinuousMonoidHom.id (orthogonalGroup (Fin (n + 3)) ℝ)) :=
    ⟨(signBlock n (-1, S * toMatrix b.frame), -1, S * toMatrix b.frame), rfl⟩
  refine ⟨⟨PrincipalBundle.extendGroup.mk (isThreeStage_full n).extendedIncl
    ((b.proj, 1), y), rfl⟩, ?_⟩
  symm
  rw [← Homeomorph.eq_symm_apply]
  show _ = (flatStructure (ContinuousMonoidHom.id (orthogonalGroup (Fin n) ℝ)) S).θ.symm
    (PrincipalBundle.extendGroup.mk _ ((b.proj, 1), (S * toMatrix b.frame) * 1))
  rw [Homeomorph.eq_symm_apply, flatStructure_θ_apply, mul_one]
  rfl

end Flat

end OppositeHnStructureSanity
