import Canon.CobordismGeneral.Slices.Proofs.Rotation
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# The bundle of stable frames over the sphere of directions

The last row makes the orthogonal matrices of size `n + 1` a principal `O(n)`-bundle over the
directions.  Multiplying on the right by turns gives sections away from one direction.

## Main definitions

* `CobordismGeneral.Slices.StableFrames.moveBy A M`: a frame multiplied on the right.
* `CobordismGeneral.Slices.StableFrames.restBlock A B`: the matrix that takes `B` to `A` when
  they have the same direction.

## Main results

* `CobordismGeneral.Slices.isPrincipalBundle_direction`: the bundle.
* `CobordismGeneral.Slices.exists_section_direction`, `exists_section_ne`: sections away from one
  direction.
-/

open Matrix Topology

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ}

namespace StableFrames

/-- A frame multiplied on the right by an orthogonal matrix. -/
def moveBy (A : StableFrames n) (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) : StableFrames n :=
  (show Matrix.orthogonalGroup (Fin (n + 1)) ℝ from A) * M

/-- The matrix of a moved frame. -/
theorem matrix_moveBy (A : StableFrames n) (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    (A.moveBy M).matrix = A.matrix * M.1 :=
  rfl

/-- Moving by the identity. -/
theorem moveBy_one (A : StableFrames n) : A.moveBy 1 = A :=
  ext (mul_one _)

/-- Moving commutes with the group. -/
theorem moveBy_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (A : StableFrames n)
    (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) : (g • A).moveBy M = g • A.moveBy M :=
  ext (by simp only [matrix_moveBy, matrix_smul, Matrix.mul_assoc])

/-- Moving is continuous in both arguments. -/
theorem continuous_moveBy {α : Type*} [TopologicalSpace α] {f : α → StableFrames n}
    {g : α → Matrix.orthogonalGroup (Fin (n + 1)) ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (f x).moveBy (g x) :=
  Continuous.mul (M := Matrix.orthogonalGroup (Fin (n + 1)) ℝ) hf hg

/-- The direction of a moved frame. -/
theorem direction_moveBy (A : StableFrames n) (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    (direction (A.moveBy M)).1 = (direction A).1 ᵥ* M.1 :=
  rfl

/-- Every unit vector is the direction of a frame. -/
theorem direction_surjective : Function.Surjective (direction (n := n)) := fun b ↦ by
  obtain ⟨M, hM⟩ := exists_vecMul_eq (direction (default : StableFrames n)) b
  exact ⟨(default : StableFrames n).moveBy M, Subtype.ext hM⟩

/-- Rows above the last are orthogonal to the last. -/
theorem castSucc_dotProduct_direction (A : StableFrames n) (i : Fin n) :
    A.matrix i.castSucc ⬝ᵥ (direction A).1 = 0 := by
  change (A.matrix * A.matrixᵀ) i.castSucc (Fin.last n) = 0
  rw [A.matrix_mul_transpose, Matrix.one_apply_ne (Fin.castSucc_ne_last i)]

/-- For frames of one direction the matrix between them is bordered. -/
theorem borderOne_submatrix {A B : StableFrames n} (h : direction A = direction B) :
    borderOne ((A.matrix * B.matrixᵀ).submatrix Fin.castSucc Fin.castSucc) =
      A.matrix * B.matrixᵀ := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    have e : A.matrix (Fin.last n) = B.matrix (Fin.last n) := congrArg Subtype.val h
    induction j using Fin.lastCases with
    | last =>
      rw [borderOne_last_last]
      change 1 = A.matrix (Fin.last n) ⬝ᵥ B.matrix (Fin.last n)
      rw [← e]
      exact (direction A).2.symm
    | cast j =>
      rw [borderOne_last_castSucc]
      change 0 = A.matrix (Fin.last n) ⬝ᵥ B.matrix j.castSucc
      rw [e, dotProduct_comm]
      exact (castSucc_dotProduct_direction B j).symm
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [borderOne_castSucc_last]
      change 0 = A.matrix i.castSucc ⬝ᵥ B.matrix (Fin.last n)
      rw [← show (direction A).1 = B.matrix (Fin.last n) from congrArg Subtype.val h]
      exact (castSucc_dotProduct_direction A i).symm
    | cast j => rw [borderOne_castSucc_castSucc]; rfl

/-- The orthogonal matrix of the first `n` coordinates that takes `B` to `A`, for frames of one
direction. -/
def restBlock (A B : StableFrames n) (h : direction A = direction B) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨(A.matrix * B.matrixᵀ).submatrix Fin.castSucc Fin.castSucc, by
    have e : borderOne ((A.matrix * B.matrixᵀ).submatrix Fin.castSucc Fin.castSucc) *
        (borderOne ((A.matrix * B.matrixᵀ).submatrix Fin.castSucc Fin.castSucc))ᵀ = 1 := by
      rw [borderOne_submatrix h, transpose_mul, transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc B.matrixᵀ, B.transpose_mul_matrix, Matrix.one_mul,
        A.matrix_mul_transpose]
    rw [← borderOne_transpose, ← borderOne_mul] at e
    refine (mem_orthogonalGroup_iff _ _).2 ?_
    ext i j
    have := congrFun (congrFun e i.castSucc) j.castSucc
    rw [borderOne_castSucc_castSucc] at this
    refine this.trans ?_
    simp [Matrix.one_apply]⟩

/-- The block takes the second frame to the first. -/
theorem restBlock_smul (A B : StableFrames n) (h : direction A = direction B) :
    restBlock A B h • B = A := by
  refine ext ?_
  rw [matrix_smul]
  change borderOne ((A.matrix * B.matrixᵀ).submatrix Fin.castSucc Fin.castSucc) * B.matrix = _
  rw [borderOne_submatrix h, Matrix.mul_assoc, B.transpose_mul_matrix, Matrix.mul_one]

/-- The group acts freely. -/
theorem smul_left_injective (B : StableFrames n) :
    Function.Injective fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦ g • B := fun g g' e ↦ by
  have h := congrArg (fun A : StableFrames n ↦ A.matrix * B.matrixᵀ) e
  simp only [matrix_smul, Matrix.mul_assoc, B.matrix_mul_transpose, Matrix.mul_one] at h
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  simpa using congrFun (congrFun h i.castSucc) j.castSucc

/-- The block depends continuously on the frames. -/
theorem continuous_restBlock {α : Type*} [TopologicalSpace α] {f g : α → StableFrames n}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, direction (f x) = direction (g x)) :
    Continuous fun x ↦ restBlock (f x) (g x) (h x) :=
  (((continuous_matrix.comp hf).matrix_mul
    (continuous_matrix.comp hg).matrix_transpose).matrix_submatrix _ _).subtype_mk _

end StableFrames

open StableFrames

/-- **Sections away from one direction.** -/
theorem exists_section_direction (x₀ : Directions n) :
    ∃ s : {b : Directions n | x₀.1 + b.1 ≠ 0} → StableFrames n,
      Continuous s ∧ ∀ b, direction (s b) = b.1 := by
  obtain ⟨A, hA⟩ := direction_surjective x₀
  refine ⟨fun b ↦ A.moveBy (turn x₀ b.1), continuous_moveBy continuous_const
    (continuous_turn continuous_const continuous_subtype_val fun b ↦ b.2),
    fun b ↦ Subtype.ext ?_⟩
  rw [direction_moveBy, hA, vecMul_turn b.2]

/-- **The stable frames are a principal bundle over the directions.** -/
theorem isPrincipalBundle_direction :
    IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) (direction (n := n)) := by
  refine IsPrincipalBundle.of_leftChart fun x₀ ↦ ?_
  obtain ⟨s, hs, hsd⟩ := exists_section_direction x₀
  let U : Set (Directions n) := {b | x₀.1 + b.1 ≠ 0}
  have hU : IsOpen U :=
    (isClosed_eq (continuous_const.add continuous_subtype_val) continuous_const).isOpen_compl
  classical
  let σ : Directions n → StableFrames n := fun b ↦ if h : b ∈ U then s ⟨b, h⟩ else default
  have hσd : ∀ b ∈ U, direction (σ b) = b := fun b hb ↦ by simpa [σ, dif_pos hb] using hsd ⟨b, hb⟩
  have hσc : ContinuousOn σ U := continuousOn_iff_continuous_domRestrict.2 (hs.congr fun b ↦ by
    simp [σ, show b.1 ∈ U from b.2])
  let φ : StableFrames n → Matrix.orthogonalGroup (Fin n) ℝ := fun A ↦
    if h : direction A = direction (σ (direction A)) then restBlock A (σ (direction A)) h else 1
  have hφ : ∀ A, direction A ∈ U → φ A • σ (direction A) = A := fun A hA ↦ by
    simp only [φ, dif_pos (hσd _ hA).symm, restBlock_smul]
  have hdir : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) b, b ∈ U → direction (g • σ b) = b :=
    fun g b hb ↦ (direction_smul g _).trans (hσd b hb)
  have hsmul : ∀ A, direction A ∈ U → ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
      φ (g • A) = g * φ A := fun A hA g ↦ smul_left_injective (σ (direction A)) (by
    have e := hφ (g • A) (by rwa [direction_smul])
    rw [direction_smul] at e
    change φ (g • A) • σ (direction A) = (g * φ A) • σ (direction A)
    rw [e, mul_smul, hφ A hA])
  let e : Bundle.Trivialization (Matrix.orthogonalGroup (Fin n) ℝ) (direction (n := n)) :=
    { toFun := fun A ↦ (direction A, φ A)
      invFun := fun z ↦ z.2 • σ z.1
      source := direction ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun A hA ↦ ⟨hA, trivial⟩
      map_target' := fun z hz ↦ by
        change direction (z.2 • σ z.1) ∈ U
        rw [hdir _ _ hz.1]
        exact hz.1
      left_inv' := hφ
      right_inv' := fun z hz ↦ by
        refine Prod.ext (hdir _ _ hz.1) (smul_left_injective (σ z.1) ?_)
        have e := hφ (z.2 • σ z.1) (by rw [hdir _ _ hz.1]; exact hz.1)
        rwa [hdir _ _ hz.1] at e
      open_source := hU.preimage direction.continuous
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        refine direction.continuous.continuousOn.prodMk
          (continuousOn_iff_continuous_domRestrict.2 ?_)
        have h : Continuous fun A : direction ⁻¹' U ↦ σ (direction A.1) :=
          hσc.comp_continuous (direction.continuous.comp continuous_subtype_val) fun A ↦ A.2
        exact (continuous_restBlock continuous_subtype_val h fun A ↦ (hσd _ A.2).symm).congr
          fun A ↦ (dif_pos (hσd _ A.2).symm).symm
      continuousOn_invFun := continuousOn_snd.smul
        (hσc.comp continuousOn_fst fun z hz ↦ hz.1)
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun A _ ↦ rfl }
  refine ⟨e, fun h ↦ ?_, fun A hA g ↦ ⟨?_, Prod.ext (direction_smul g A) (hsmul A hA g)⟩⟩
  · exact two_ne_zero (α := ℝ) (by
      simpa [add_dotProduct, x₀.2, one_add_one_eq_two] using congrArg (· ⬝ᵥ x₀.1) h)
  · change direction (g • A) ∈ U
    rw [direction_smul]
    exact hA

/-- There are frames depending continuously on the direction, away from any one direction. -/
theorem exists_section_ne (b₀ : Directions n) :
    ∃ s : {b : Directions n | b ≠ b₀} → StableFrames n,
      Continuous s ∧ ∀ b, StableFrames.direction (s b) = b.1 := by
  let x₀ : Directions n :=
    ⟨-b₀.1, by rw [neg_dotProduct, dotProduct_neg, neg_neg, b₀.2]⟩
  obtain ⟨s, hs, hsd⟩ := exists_section_direction x₀
  have h : ∀ b : {b : Directions n | b ≠ b₀}, x₀.1 + b.1.1 ≠ 0 := fun b e ↦
    b.2 (Subtype.ext (neg_add_eq_zero.1 e).symm)
  exact ⟨fun b ↦ s ⟨b.1, h b⟩, hs.comp (continuous_subtype_val.subtype_mk _), fun b ↦ hsd _⟩

end CobordismGeneral.Slices
