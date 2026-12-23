/-
The parts of the edge of the piece of a sutured manifold.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Bridge.Proofs.Sutured.PieceBridge.Model
import Canon.Lemmas.Sutured.CollarLift
import Canon.Other.Proofs.Lemmas.Manifold.EulerCharacteristic

/-!
# The parts of the edge of the piece of a sutured manifold

The sutures of the piece are the images of the sutures.  Moving each edge of the annuli to the
suture along the collars carries `R₊` and `R₋` onto the two parts of the edge of the piece, so
these are homeomorphic and have the same Euler characteristics.

## Main definitions

* `Sutured.toSuture a`: the motion of the line that takes `a = ±1` to zero.
* `Sutured.SuturedManifold.IsSideOfPiece γ P e R a`: `R` is `R₊` for `a = 1`, `R₋` for `a = -1`.

## Main results

* `Sutured.SuturedManifold.IsPieceModel.exists_partHomeomorph`
* `Sutured.SuturedManifold.IsPieceModel.sutures_eq`
-/

open scoped Manifold ContDiff
open Set Filter Function

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- The motion of the line that takes `a = ±1` to zero and rests far out. -/
def toSuture (a t : ℝ) : ℝ := a * (unshiftPos 1 (a * t + 1) - 1)

/-- The motion inverse to `toSuture a`. -/
def fromSuture (a t : ℝ) : ℝ := a * (shiftPos 1 (a * t + 1) - 1)

theorem continuous_toSuture (a : ℝ) : Continuous (toSuture a) := by
  have h : Continuous fun s : ℝ => unshiftPos 1 s :=
    continuousOn_unshiftPos.comp_continuous (continuous_const.prodMk continuous_id) fun s =>
      ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  exact continuous_const.mul ((h.comp ((continuous_const.mul continuous_id).add
    continuous_const)).sub continuous_const)

theorem seven_le_abs_mul_add_one {a t : ℝ} (ha : |a| = 1) (h : 8 ≤ |t|) : 7 ≤ |a * t + 1| := by
  have h' : 8 ≤ |a * t| := by rwa [abs_mul, ha, one_mul]
  rcases le_abs.1 h' with h' | h'
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))

theorem toSuture_of_le {a t : ℝ} (ha : |a| = 1) (h : 8 ≤ |t|) : toSuture a t = t := by
  rw [toSuture, unshiftPos_of_le zero_le_one (by norm_num) (seven_le_abs_mul_add_one ha h),
    add_sub_cancel_right, ← mul_assoc, show a * a = 1 by nlinarith [sq_abs a], one_mul]

theorem toSuture_fromSuture {a : ℝ} (ha : |a| = 1) (t : ℝ) : toSuture a (fromSuture a t) = t := by
  have h : a * a = 1 := by nlinarith [sq_abs a]
  rw [toSuture, fromSuture, ← mul_assoc, h, one_mul, sub_add_cancel,
    unshiftPos_shiftPos zero_le_one (by norm_num), add_sub_cancel_right, ← mul_assoc, h, one_mul]

theorem fromSuture_toSuture {a : ℝ} (ha : |a| = 1) (t : ℝ) : fromSuture a (toSuture a t) = t := by
  have h : a * a = 1 := by nlinarith [sq_abs a]
  rw [fromSuture, toSuture, ← mul_assoc, h, one_mul, sub_add_cancel,
    shiftPos_unshiftPos zero_le_one (by norm_num), add_sub_cancel_right, ← mul_assoc, h, one_mul]

theorem fromSuture_zero {a : ℝ} : fromSuture a 0 = a := by
  rw [fromSuture, mul_zero, zero_add, shiftPos_one]
  norm_num

theorem one_le_mul_fromSuture_iff {a : ℝ} (ha : |a| = 1) (t : ℝ) :
    1 ≤ a * fromSuture a t ↔ 0 ≤ a * t := by
  rw [fromSuture, ← mul_assoc, show a * a = 1 by nlinarith [sq_abs a], one_mul]
  constructor <;> intro h
  · have := (one_add_le_shiftPos_iff zero_le_one (by norm_num)).1
      (show (1 : ℝ) + 1 ≤ shiftPos 1 (a * t + 1) by linarith)
    linarith
  · have := (one_add_le_shiftPos_iff (a := (1 : ℝ)) zero_le_one (by norm_num)).2
      (show (1 : ℝ) ≤ a * t + 1 by linarith)
    linarith

namespace Profile

/-- The saturated coordinate has the sign of the coordinate. -/
theorem sign_saturate (t : ℝ) :
    (saturate t = 0 ↔ t = 0) ∧ (0 ≤ saturate t ↔ 0 ≤ t) ∧ (saturate t ≤ 0 ↔ t ≤ 0) := by
  rcases le_or_gt |t| (3 / 2) with h | h
  · rw [saturate_of_abs_le h]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  rcases lt_abs.1 h with h | h
  · have := three_halves_le_saturate h.le
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · have := saturate_le_neg_three_halves (t := t) (by linarith)
    exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

end Profile

namespace SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Canon.Sutured.Piece N} {e : M → N}

/-- The set `R` is the one of `R₊` and `R₋` that lies on the side of the sign of `a`. -/
structure IsSideOfPiece (γ : SuturedManifold o) (P : Canon.Sutured.Piece N) (e : M → N) (R : Set M)
    (a : ℝ) : Prop where
  /-- The side is `1` or `-1`. -/
  abs_eq : |a| = 1
  /-- The set is closed. -/
  isClosed : IsClosed R
  /-- It lies in the boundary. -/
  subset_boundary : R ⊆ (𝓡∂ 3).boundary M
  /-- It lies in `R(γ)`. -/
  subset_surfaceR : R ⊆ γ.surfaceR
  /-- In the collars it is the side `1 ≤ a t`. -/
  mem_collar : ∀ i p, γ.collar i p ∈ R ↔ 1 ≤ a * p.2
  /-- Off the collars it is where the sign is that of `a`. -/
  mem_off : ∀ x ∈ (𝓡∂ 3).boundary M, (∀ i, x ∉ range (γ.collar i)) →
    (x ∈ R ↔ 0 ≤ a * P.sign (e x))

namespace IsPieceModel

variable (hm : γ.IsPieceModel P e) (hT : γ.tori = ∅)
include hm

/-- The sign at a boundary point off the collars. -/
theorem sign_off (hT : γ.tori = ∅) {x : M} (hx : x ∈ (𝓡∂ 3).boundary M)
    (h : ∀ i, x ∉ range (γ.collar i)) :
    (x ∈ γ.rPlus ∧ x ∉ γ.rMinus ∧ 1 ≤ P.sign (e x)) ∨
      (x ∈ γ.rMinus ∧ x ∉ γ.rPlus ∧ P.sign (e x) ≤ -1) := by
  rw [γ.boundary_eq, hT, union_empty] at hx
  rcases hx with (hx | hx) | hx
  · exact Or.inl ⟨hx, disjoint_left.1 γ.disjoint_rPlus_rMinus hx, hm.one_le_sign x hx⟩
  · exact Or.inr ⟨hx, disjoint_right.1 γ.disjoint_rPlus_rMinus hx, hm.sign_le_neg_one x hx⟩
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
    exact absurd (mem_range_self p) (h i)

include hT in
/-- `R₊` is the positive side. -/
theorem isSideOfPiece_rPlus : γ.IsSideOfPiece P e γ.rPlus 1 where
  abs_eq := abs_one
  isClosed := γ.isClosed_rPlus
  subset_boundary x hx := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx)))
  subset_surfaceR := subset_union_left
  mem_collar i p := by rw [one_mul, γ.mem_rPlus_iff]
  mem_off x hx h := by
    rcases hm.sign_off hT hx h with ⟨h1, -, h3⟩ | ⟨-, h2, h3⟩
    · exact iff_of_true h1 (by linarith)
    · exact iff_of_false h2 (by linarith)

include hT in
/-- `R₋` is the negative side. -/
theorem isSideOfPiece_rMinus : γ.IsSideOfPiece P e γ.rMinus (-1) where
  abs_eq := by norm_num
  isClosed := γ.isClosed_rMinus
  subset_boundary x hx := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx)))
  subset_surfaceR := subset_union_right
  mem_collar i p := by
    rw [γ.mem_rMinus_iff, neg_one_mul, le_neg]
  mem_off x hx h := by
    rcases hm.sign_off hT hx h with ⟨-, h2, h3⟩ | ⟨h1, -, h3⟩
    · exact iff_of_false h2 (by linarith)
    · exact iff_of_true h1 (by linarith)

include hT in
/-- The sutures of the piece are the images of the sutures. -/
theorem sutures_eq : P.sutures = ⋃ i, range (e ∘ γ.suture i) := by
  ext n
  refine ⟨fun ⟨h0, hs⟩ => ?_, fun hn => ?_⟩
  · obtain ⟨x, hx, rfl⟩ : n ∈ e '' (𝓡∂ 3).boundary M := hm.image_boundary.symm.subset h0
    by_cases hc : ∃ i, x ∈ range (γ.collar i)
    · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hc
      rw [hm.sign_collar, (Profile.sign_saturate _).1] at hs
      obtain rfl : t = 0 := hs
      exact mem_iUnion.2 ⟨i, z, rfl⟩
    · push Not at hc
      rcases hm.sign_off hT hx hc with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> linarith
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hn
    refine
      ⟨hm.image_boundary.subset (mem_image_of_mem e (γ.collar_subset i (mem_range_self _))), ?_⟩
    show P.sign (e (γ.collar i (z, 0))) = 0
    rw [hm.sign_collar]
    exact (Profile.sign_saturate _).1.2 rfl

omit hT in
/-- Each side is homeomorphic to the part of the edge on that side, its rim going to the
sutures. -/
theorem exists_partHomeomorph [T2Space N] {R : Set M} {a : ℝ} (hs : γ.IsSideOfPiece P e R a) :
    ∃ φ : R ≃ₜ ↥{n : N | P.height n = 0 ∧ 0 ≤ a * P.sign n},
      ∀ (i : Fin γ.numAnnuli) (z : Circle) (h : γ.collar i (z, a) ∈ R),
        (φ ⟨_, h⟩ : N) = e (γ.suture i z) := by
  have ha := hs.abs_eq
  have haa : a * a = 1 := by nlinarith [sq_abs a]
  let inB : R → (𝓡∂ 3).boundary M := fun x => ⟨x, hs.subset_boundary x.2⟩
  have hinB : Continuous inB := continuous_subtype_val.subtype_mk _
  have hrng : ∀ {y : (𝓡∂ 3).boundary M}, (∀ i, y ∉ range (γ.collarToBoundary i)) →
      ∀ i, (y : M) ∉ range (γ.collar i) := fun {y} hy i ⟨p, hp⟩ => hy i ⟨p, Subtype.ext hp⟩
  have hiff : ∀ y : (𝓡∂ 3).boundary M,
      (γ.collarLift (fromSuture a) y : M) ∈ R ↔ 0 ≤ a * P.sign (e y) := by
    intro y
    by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
      rw [collarLift_apply]
      show γ.collar i (z, fromSuture a t) ∈ R ↔ 0 ≤ a * P.sign (e (γ.collar i (z, t)))
      rw [hs.mem_collar, hm.sign_collar, one_le_mul_fromSuture_iff ha]
      rcases (abs_eq zero_le_one).1 ha with rfl | rfl
      · rw [one_mul, one_mul, (Profile.sign_saturate t).2.1]
      · rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, (Profile.sign_saturate t).2.2]
    · push Not at hy
      rw [γ.collarLift_of_notMem _ hy]
      exact hs.mem_off y y.2 (hrng hy)
  have hfix : ∀ y : (𝓡∂ 3).boundary M,
      γ.collarLift (fromSuture a) (γ.collarLift (toSuture a) y) = y := fun y => by
    rw [collarLift_collarLift]
    exact γ.collarLift_eq_self fun _ _ t _ => fromSuture_toSuture ha t
  have hfix' : ∀ y : (𝓡∂ 3).boundary M,
      γ.collarLift (toSuture a) (γ.collarLift (fromSuture a) y) = y := fun y => by
    rw [collarLift_collarLift]
    exact γ.collarLift_eq_self fun _ _ t _ => toSuture_fromSuture ha t
  have hmem : ∀ x : R, e (γ.collarLift (toSuture a) (inB x)) ∈
      {n : N | P.height n = 0 ∧ 0 ≤ a * P.sign n} := fun x => by
    refine ⟨hm.image_boundary.subset (mem_image_of_mem e (Subtype.prop _)), (hiff _).1 ?_⟩
    rw [hfix]
    exact x.2
  let F : R → ↥{n : N | P.height n = 0 ∧ 0 ≤ a * P.sign n} := fun x => ⟨_, hmem x⟩
  have hFc : Continuous F := ((hm.contMDiff.continuous.comp continuous_subtype_val).comp
    ((γ.continuous_collarLift (Y := Unit) (G := fun _ => toSuture a)
      ((continuous_toSuture a).comp continuous_snd) (K := 8) fun _ t ht =>
        toSuture_of_le ha ht).comp (continuous_const (y := ()) |>.prodMk hinB))).subtype_mk _
  have hF : Bijective F := by
    refine ⟨fun x x' h => ?_, fun n => ?_⟩
    · have h' : γ.collarLift (toSuture a) (inB x) = γ.collarLift (toSuture a) (inB x') :=
        Subtype.ext (hm.isEmbedding.injective (congrArg Subtype.val h))
      have h'' := congrArg (γ.collarLift (fromSuture a)) h'
      rw [hfix, hfix] at h''
      exact Subtype.ext (congrArg (fun y : (𝓡∂ 3).boundary M => (y : M)) h'')
    · obtain ⟨x, hx, hxn⟩ : (n : N) ∈ e '' (𝓡∂ 3).boundary M :=
        hm.image_boundary.symm.subset n.2.1
      refine ⟨⟨γ.collarLift (fromSuture a) ⟨x, hx⟩, (hiff _).2 (hxn ▸ n.2.2)⟩, Subtype.ext ?_⟩
      show e (γ.collarLift (toSuture a) (γ.collarLift (fromSuture a) ⟨x, hx⟩)) = n
      rw [hfix', hxn]
  have : CompactSpace R := isCompact_iff_compactSpace.1 hs.isClosed.isCompact
  refine ⟨(show Continuous (Equiv.ofBijective F hF) from hFc).homeoOfEquivCompactToT2,
    fun i z h => ?_⟩
  show e (γ.collarLift (toSuture a) (γ.collarToBoundary i (z, a))) = e (γ.suture i z)
  rw [collarLift_apply, show toSuture a a = 0 from
    (congrArg (toSuture a) fromSuture_zero).symm.trans (toSuture_fromSuture ha 0)]
  rfl

include hT in
/-- The two parts of the edge have the Euler characteristics of `R₊` and `R₋`. -/
theorem eulerCharacteristic_parts [T2Space N] :
    Canon.eulerCharacteristic P.rPlus = AlgebraicTopology.eulerCharacteristic γ.rPlus ∧
      Canon.eulerCharacteristic P.rMinus = AlgebraicTopology.eulerCharacteristic γ.rMinus := by
  obtain ⟨φ, -⟩ := hm.exists_partHomeomorph (hm.isSideOfPiece_rPlus hT)
  obtain ⟨ψ, -⟩ := hm.exists_partHomeomorph (hm.isSideOfPiece_rMinus hT)
  rw [AlgebraicTopology.eulerCharacteristic_eq_other,
    AlgebraicTopology.eulerCharacteristic_eq_other]
  constructor
  · exact (Canon.eulerCharacteristic_eq_of_homotopyEquiv
      (φ.trans (Homeomorph.setCongr (by simp [Canon.Sutured.Piece.rPlus]))).toHomotopyEquiv).symm
  · exact (Canon.eulerCharacteristic_eq_of_homotopyEquiv
      (ψ.trans (Homeomorph.setCongr (by simp [Canon.Sutured.Piece.rMinus]))).toHomotopyEquiv).symm

end IsPieceModel

end SuturedManifold

end Sutured
