/-
Tests of boundary excitations of the Walker–Wang model on the half space.
-/
import Canon.HigherFusion.WalkerWang.Excitation
import Canon.Lemmas.FurtherTheory.WalkerWang.PlaquetteCommute
import Canon.Lemmas.FusionTheory.SemionBraiding
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.ToricCommute
import Canon.Lemmas.HigherFusion.WalkerWang.SemionAdjacent
import Canon.Lemmas.HigherFusion.WalkerWang.SemionStates
import Canon.Lemmas.HigherFusion.WalkerWang.SpoiledState
import Canon.Lemmas.HigherFusion.WalkerWang.TermBounds
import Canon.Lemmas.HigherFusion.WalkerWang.TermCommute
import Canon.Lemmas.HigherFusion.WalkerWang.ToricGroundState
import Canon.Lemmas.HigherFusion.WalkerWang.ToricString
import Canon.Lemmas.HigherFusion.WalkerWang.TrivialTerms

/-!
# Boundary excitations: tests

* A unitary at one node of the boundary plane makes an excitation in a box round it, a pair of
  them a string state of width one, which over a ground state is deconfined. Over itself a ground
  state is the excitation of trivial charge, deconfined at any region, in the bulk too; with no
  region every excitation is a ground state.
* A change far away is imitated by no operator near a region, and is no deconfined type there.
* The toric code has a ground state with excitations and deconfined strings; in the trivial
  theory every state is one.
* In the toric code the straight string of charges makes a deconfined particle at either end,
  which no operator near it takes back to the vacuum.
* The trivial theory has nothing to split, a maximally mixed state can be split, and the states of
  semion configurations cannot.
* A ground state is fixed by every term, and for every theory and lattice the terms commute.
* For semions the term of a square of the boundary plane has the entries of `(1 - B_p)/2`, the
  phase through two legs included, and commutes with those of its upright neighbours on the vacuum.
* The vacuum configuration of the semions breaks no vertex but a square of the boundary plane
  with value one half; the configuration with every edge a semion is an elementary pair over
  itself in any two distant boxes and costs infinite energy, whatever a local operator makes of it.
-/

namespace HigherFusion.WalkerWang.ExcitationTest

open Quantum.Lattice
open scoped ComplexOrder

/-! ### Regions -/

/-- The lattice point of a site is the point at which it is based. -/
theorem basePoint_eq_sitePoint (s : Site) : basePoint s = sitePoint s := by
  rcases s with (e | e) | x <;> rfl

/-- A set lies in each of its neighbourhoods. -/
theorem subset_nbhd (R : Set Point) (r : ℕ) : R ⊆ nbhd R r := fun p hp =>
  ⟨p, hp, by simp, by simp, by simp⟩

/-- Neighbourhoods grow with the radius. -/
theorem nbhd_mono {R : Set Point} {r r' : ℕ} (h : r ≤ r') : nbhd R r ⊆ nbhd R r' := by
  rintro q ⟨p, hp, h₁, h₂, h₃⟩
  have : (r : ℤ) ≤ r' := by exact_mod_cast h
  exact ⟨p, hp, h₁.trans this, h₂.trans this, h₃.trans this⟩

/-- The sites of a node are based next to its vertex. -/
theorem basePoint_nodeSites (S : HalfSpaceLattice) (x : Node) {s : Site} (hs : s ∈ nodeSites S x)
    {R : Set Point} (hR : x.1 ∈ R) : basePoint s ∈ nbhd R 1 := by
  rw [basePoint_eq_sitePoint]
  exact ⟨x.1, hR, by simpa using sitePoint_nodeSites S x hs⟩

/-- Neighbourhoods are taken in each coordinate. -/
theorem mem_nbhd_origin :
    ((1, -2, 2) : Point) ∈ nbhd {((0, 0, 0) : Point)} 2 ∧
      ((3, 0, 0) : Point) ∉ nbhd {((0, 0, 0) : Point)} 2 ∧
      ((0, 0, 3) : Point) ∉ nbhd {((0, 0, 0) : Point)} 2 := by
  refine ⟨⟨(0, 0, 0), rfl, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
    rintro ⟨p, rfl, h₁, h₂, h₃⟩ <;> simp at h₁ h₃

/-- The box of side four round the origin of the boundary plane. -/
noncomputable def originBox : Finset Point := Finset.Icc (-2, -2, 0) (2, 2, 4)

/-- The box of side four round the point a hundred and fifty steps away along the first axis. -/
noncomputable def distantBox : Finset Point := Finset.Icc (148, -2, 0) (152, 2, 4)

/-- The points of the first axis from the origin up to that point. -/
def axisPath : List Point := (List.range 151).map fun i : ℕ => ((i : ℤ), 0, 0)

/-- They are a path in the plane from one box to the other. -/
theorem isPath_axisPath :
    (IsPath axisPath ∧ ∀ p ∈ axisPath, p.2.2 = 0) ∧ (∃ p ∈ axisPath.head?, p ∈ originBox) ∧
      (∃ p ∈ axisPath.getLast?, p ∈ distantBox) ∧
      ((0, 0, 0) : Point) ∈ axisPath ∧ ((150, 0, 0) : Point) ∈ axisPath := by
  refine ⟨⟨⟨by simp [axisPath], ?_⟩, by simp [axisPath]⟩, ⟨(0, 0, 0), ?_, by decide⟩,
    ⟨(150, 0, 0), ?_, by decide⟩, ?_, ?_⟩
  · rw [axisPath, List.isChain_map]
    refine (List.isChain_range_succ _ 150).2 fun i _ => ?_
    simp
  · simp [axisPath, List.head?_range]
  · simp [axisPath, List.getLast?_range]
  · exact List.mem_map.2 ⟨0, by simp, rfl⟩
  · exact List.mem_map.2 ⟨150, by simp, rfl⟩

/-- The box round a point further along the axis is a translate of the one at the origin. -/
theorem exists_translate_originBox (L : ℕ) : ∃ v : ℤ × ℤ,
    Finset.Icc (((148 + L : ℕ) : ℤ), (-2 : ℤ), (0 : ℕ)) (((152 + L : ℕ) : ℤ), 2, 4) =
      originBox.image (translate v) := by
  refine ⟨((150 + L : ℕ), 0), Finset.ext fun q => ?_⟩
  simp only [originBox, translate, Finset.mem_image, Finset.mem_Icc, Prod.le_def, Prod.ext_iff]
  exact ⟨fun h => ⟨(q.1 - ((150 + L : ℕ) : ℤ), q.2.1, q.2.2), by dsimp only; omega,
    by dsimp only; omega⟩, fun ⟨p, hp, h⟩ => by omega⟩

/-- Boxes on the plane are regions near the boundary. -/
theorem isSurfaceBox_boxes : IsSurfaceBox 4 originBox ∧ IsSurfaceBox 4 distantBox :=
  ⟨⟨(-2, -2), (2, 2), 4, le_rfl, by norm_num, by norm_num, rfl⟩,
    ⟨(148, -2), (152, 2), 4, le_rfl, by norm_num, by norm_num, rfl⟩⟩

/-- The two boxes are separated regions at every scale up to seventy. -/
theorem separated_boxes {ℓ : ℕ} (hℓ : ℓ ≤ 70) :
    ∀ R ∈ ({originBox, distantBox} : Finset (Finset Point)),
      ∀ R' ∈ ({originBox, distantBox} : Finset (Finset Point)),
        R ≠ R' → Disjoint (nbhd R (2 * ℓ)) (R' : Set Point) := by
  intro R hR R' hR' hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR hR'
  refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
  rcases hR with rfl | rfl <;> rcases hR' with rfl | rfl <;>
    first
    | exact absurd rfl hne
    | (simp only [originBox, distantBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le]
          at hp hq h₁
       omega)

/-- The boxes hold the points within two of their middles on the plane. -/
theorem nbhd_two_subset_boxes : nbhd {((0, 0, 0) : Point)} 2 ⊆ originBox ∧
    nbhd {((150, 0, 0) : Point)} 2 ⊆ distantBox := by
  constructor <;>
  · rintro q ⟨_, rfl, h₁, h₂, h₃⟩
    simp only [abs_le] at h₁ h₂ h₃
    simp only [originBox, distantBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def]
    omega

/-- A region near the boundary contains a cube of side `L` that stands on the plane. -/
theorem exists_cube_of_isSurfaceBox {L : ℕ} {R : Finset Point} (h : IsSurfaceBox L R) :
    ∃ a : ℤ × ℤ, Finset.Icc (a.1, a.2, 0) (a.1 + L, a.2 + L, L) ⊆ R := by
  obtain ⟨a, b, k, hk, h₁, h₂, rfl⟩ := h
  exact ⟨a, Finset.Icc_subset_Icc le_rfl ⟨h₁, h₂, hk⟩⟩

/-- A region near the boundary meets the boundary plane. -/
theorem exists_mem_plane_of_isSurfaceBox {L : ℕ} {R : Finset Point} (h : IsSurfaceBox L R) :
    ∃ p ∈ R, p.2.2 = 0 := by
  obtain ⟨a, ha⟩ := exists_cube_of_isSurfaceBox h
  exact ⟨(a.1, a.2, 0), ha (Finset.mem_Icc.2 ⟨le_rfl, by simp⟩), rfl⟩

/-- A box that floats above the plane is not near the boundary. -/
theorem not_isSurfaceBox_lifted (L : ℕ) :
    ¬ IsSurfaceBox L (Finset.Icc ((0, 0, 1) : Point) (4, 4, 6)) := fun h => by
  obtain ⟨p, hp, h0⟩ := exists_mem_plane_of_isSurfaceBox h
  have h1 : (1 : ℕ) ≤ p.2.2 := (Finset.mem_Icc.1 hp).1.2.2
  omega

/-- A single point is no box of positive side. -/
theorem not_isSurfaceBox_singleton {L : ℕ} (hL : 1 ≤ L) (p : Point) :
    ¬ IsSurfaceBox L {p} := fun h => by
  obtain ⟨a, ha⟩ := exists_cube_of_isSurfaceBox h
  have h₁ := Finset.mem_singleton.1 (ha (Finset.mem_Icc.2 ⟨le_rfl, by simp⟩) :
    (a.1, a.2, 0) ∈ ({p} : Finset Point))
  have h₂ := Finset.mem_singleton.1 (ha (Finset.mem_Icc.2 ⟨by simp, le_rfl⟩) :
    (a.1 + L, a.2 + L, L) ∈ ({p} : Finset Point))
  exact absurd (congrArg (fun q => q.2.2) (h₂.trans h₁.symm)) (by dsimp only; omega)

/-- A box of a larger side is one of a smaller side. -/
theorem isSurfaceBox_anti {L L' : ℕ} {R : Finset Point} (h : IsSurfaceBox L R) (hL : L' ≤ L) :
    IsSurfaceBox L' R := by
  obtain ⟨a, b, k, hk, h₁, h₂, rfl⟩ := h
  exact ⟨a, b, k, hL.trans hk, by omega, by omega, rfl⟩

/-- A ball meets a region exactly when its centre is within its radius of the region. -/
theorem disjoint_ball_iff (x : Point) (r : ℕ) (R : Finset Point) :
    Disjoint (nbhd {x} r) (R : Set Point) ↔ x ∉ nbhd R r := by
  refine ⟨fun h ⟨q, hq, h₁, h₂, h₃⟩ => ?_, fun h => Set.disjoint_left.2 ?_⟩
  · exact Set.disjoint_left.1 h ⟨x, rfl, abs_sub_comm x.1 q.1 ▸ h₁, abs_sub_comm x.2.1 q.2.1 ▸ h₂,
      abs_sub_comm (x.2.2 : ℤ) q.2.2 ▸ h₃⟩ hq
  · rintro q ⟨p, rfl, h₁, h₂, h₃⟩ hq
    rw [abs_sub_comm] at h₁ h₂ h₃
    exact h ⟨q, hq, h₁, h₂, h₃⟩

/-- The steps of a path bound how far its ends are from one another. -/
theorem abs_sub_lt_length_of_isPath {γ : List Point} (h : IsPath γ) {p q : Point}
    (hp : p ∈ γ.head?) (hq : q ∈ γ.getLast?) :
    |q.1 - p.1| < γ.length ∧ |q.2.1 - p.2.1| < γ.length ∧
      |(q.2.2 : ℤ) - p.2.2| < γ.length := by
  obtain ⟨-, hc⟩ := h
  induction γ generalizing p with
  | nil => simp at hp
  | cons a t ih =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
    subst hp
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hq
      subst hq
      simp
    | cons b t =>
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons] at hq
      obtain ⟨h₁, h₂, h₃⟩ := ih (p := b) (by simp) hq hc.2
      have hs := hc.1
      have k₁ := abs_le.1 (show |a.1 - b.1| ≤ 1 by
        linarith [abs_nonneg (a.2.1 - b.2.1), abs_nonneg ((a.2.2 : ℤ) - b.2.2)])
      have k₂ := abs_le.1 (show |a.2.1 - b.2.1| ≤ 1 by
        linarith [abs_nonneg (a.1 - b.1), abs_nonneg ((a.2.2 : ℤ) - b.2.2)])
      have k₃ := abs_le.1 (show |(a.2.2 : ℤ) - b.2.2| ≤ 1 by
        linarith [abs_nonneg (a.1 - b.1), abs_nonneg (a.2.1 - b.2.1)])
      simp only [List.length_cons, abs_lt] at h₁ h₂ h₃ ⊢
      omega

/-- A jump is no step of a path. -/
theorem not_isPath_jump : ¬ IsPath [((0, 0, 0) : Point), (0, 0, 2)] := fun h => by
  exact absurd (List.isChain_cons_cons.1 h.2).1 (by decide)

section general

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding) {A : Type*} [CStarAlgebra A]
  (ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A)
  (hι : IsQuasiLocalAlgebra (localDim T) ι) {ℓ : ℕ}

/-- The unit is supported anywhere. -/
theorem isSupportedIn_one (K : Set Point) : IsSupportedIn T ι K (1 : A) :=
  ⟨∅, by simp, 1, map_one _⟩

/-- An operator of the sites of a node is supported next to its vertex. -/
theorem isSupportedIn_node (x : Node) {R : Set Point} (hR : x.1 ∈ R)
    (a : VolumeOp (localDim T) (nodeSites S x)) : IsSupportedIn T ι (nbhd R 1) (ι _ a) :=
  ⟨_, fun _ hs => basePoint_nodeSites S x hs hR, a, rfl⟩

/-- An operator at a node commutes with every term based well away from it: further than one
from a region that holds the points within two of the node. -/
theorem commute_node_operator (x : Node) (a : VolumeOp (localDim T) (nodeSites S x))
    {R : Set Point} (hR : nbhd {x.1} 2 ⊆ R) (k : Node ⊕ Plaquette)
    (hk : termPoint k ∉ nbhd R 1) : Commute (ι _ a) (hamiltonianTerms S T B hι k) := by
  have key : ∀ (Y : Finset Site) (t : VolumeOp (localDim T) Y),
      (∀ s ∈ Y, |(sitePoint s).1 - (termPoint k).1| ≤ 2 ∧
        |(sitePoint s).2.1 - (termPoint k).2.1| ≤ 2 ∧
        |((sitePoint s).2.2 : ℤ) - (termPoint k).2.2| ≤ 2) → Commute (ι _ a) (ι Y t) :=
    fun Y t hY => hι.commute_apply (Finset.disjoint_left.2 fun s hs hs' => hk (by
      obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S x hs
      obtain ⟨k₁, k₂, k₃⟩ := hY s hs'
      generalize termPoint k = P at *
      simp only [abs_le] at h₁ h₂ h₃ k₁ k₂ k₃
      refine ⟨(max (x.1.1 - 2) (min (x.1.1 + 2) P.1), max (x.1.2.1 - 2) (min (x.1.2.1 + 2) P.2.1),
        max (x.1.2.2 - 2) (min (x.1.2.2 + 2) P.2.2)), hR ⟨x.1, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        (dsimp only; rw [abs_le]; omega))) a t
  rcases k with y | P
  · refine key _ _ fun s hs => ?_
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S y hs
    simp only [termPoint, Sum.elim_inl, abs_le] at h₁ h₂ h₃ ⊢
    omega
  · exact key _ _ fun s hs => sitePoint_plaquetteSites S P hs

/-! ### The states made by operators -/

/-- A unitary makes a state of a state, with the values at the conjugated operators. -/
theorem transform_unitary {ψ : A →ₗ[ℂ] ℂ} (hψ : CStarAlgebra.IsState ψ) {u : A}
    (hu : u ∈ unitary A) :
    (∀ x, transform ψ u x = ψ (star u * x * u)) ∧ CStarAlgebra.IsState (transform ψ u) := by
  have h : ∀ x, transform ψ u x = ψ (star u * x * u) := fun x => by
    simp [transform, hu.1, hψ.apply_one, mul_assoc]
  refine ⟨h, fun a => ?_, by rw [h, mul_one, hu.1, hψ.apply_one]⟩
  rw [h, show star u * (star a * a) * u = star (a * u) * (a * u) by
    simp only [star_mul, mul_assoc]]
  exact hψ.apply_star_mul_self_nonneg _

/-- The unit does nothing. -/
theorem transform_one {ψ : A →ₗ[ℂ] ℂ} (hψ : CStarAlgebra.IsState ψ) : transform ψ 1 = ψ :=
  LinearMap.ext fun x => by simp [(transform_unitary hψ (one_mem _)).1 x]

/-- First `a` and then `b` is the product `a * b`. -/
theorem transform_transform {ψ : A →ₗ[ℂ] ℂ} {a b : A} (ha : ψ (star a * a) ≠ 0) :
    transform (transform ψ a) b = transform ψ (b * a) := by
  refine LinearMap.ext fun x => ?_
  simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, smul_eq_mul, star_mul, mul_assoc]
  field_simp

/-- An operator that does not annihilate a state makes a state of it. -/
theorem isState_transform {ψ : A →ₗ[ℂ] ℂ} (hψ : CStarAlgebra.IsState ψ) {a : A}
    (ha : ψ (star a * a) ≠ 0) : CStarAlgebra.IsState (transform ψ a) := by
  have h : ∀ x, transform ψ a x = (ψ (star a * a))⁻¹ * ψ (star a * x * a) := fun x => by
    simp [transform, mul_assoc]
  refine ⟨fun x => ?_, by rw [h, mul_one, inv_mul_cancel₀ ha]⟩
  rw [h, show star a * (star x * x) * a = star (x * a) * (x * a) by
    simp only [star_mul, mul_assoc]]
  exact mul_nonneg (inv_nonneg.2 (hψ.apply_star_mul_self_nonneg a))
    (hψ.apply_star_mul_self_nonneg _)

open scoped InnerProductSpace in
/-- On the state of a vector `Ω` it gives the state of the normalised vector `aΩ`. -/
theorem transform_vectorState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) {ψ : A →ₗ[ℂ] ℂ}
    (hψ : ∀ x, ψ x = ⟪Ω, π x Ω⟫_ℂ) (a x : A) :
    transform ψ a x = ⟪(‖π a Ω‖⁻¹ : ℂ) • π a Ω, π x ((‖π a Ω‖⁻¹ : ℂ) • π a Ω)⟫_ℂ := by
  have h : ∀ y, ψ (star a * y * a) = ⟪π a Ω, π y (π a Ω)⟫_ℂ := fun y => by
    rw [hψ, map_mul, map_mul, map_star, mul_apply_eq_comp,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have h1 : ψ (star a * a) = (‖π a Ω‖ : ℂ) ^ 2 := by
    rw [← mul_one (star a), h, map_one, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K]
    rfl
  rw [map_smul, inner_smul_left, inner_smul_right]
  simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, smul_eq_mul, map_inv₀, Complex.conj_ofReal]
  rw [← mul_assoc (star a), h, h1, sq, mul_inv, mul_assoc]

/-! ### Ground states -/

/-- The vertex terms, and the plaquette terms of the boundary plane, are among the terms. -/
theorem mem_range_hamiltonianTerms (x : Node) (a b : ℤ) :
    ι _ (vertexTerm S T x) ∈ Set.range (hamiltonianTerms S T B hι) ∧
      ι _ (plaquetteTerm S T B ((a, b, 0), 2)) ∈ Set.range (hamiltonianTerms S T B hι) :=
  ⟨⟨Sum.inl x, rfl⟩, ⟨Sum.inr _, rfl⟩⟩

/-- In a ground state every term has value one, and the energy is zero. -/
theorem apply_term_of_isFrustrationFree {ω : A →ₗ[ℂ] ℂ} (h : IsFrustrationFree S T B hι ω) :
    (∀ t ∈ Set.range (hamiltonianTerms S T B hι), ω t = 1) ∧ energy S T B hι ω = 0 := by
  refine ⟨fun t ⟨k, hk⟩ => hk ▸ h.2 k, ?_⟩
  simp [energy, h.2, h.1.apply_one]

/-- A state with value one on the terms is fixed by them, as the vector with `P_v = P_p = 1` is:
a term drops out on either side of any observable. -/
theorem apply_term_mul_of_isFrustrationFree {ω : A →ₗ[ℂ] ℂ} (h : IsFrustrationFree S T B hι ω)
    (k : TermIndex) (x : A) :
    ω (hamiltonianTerms S T B hι k * x) = ω x ∧ ω (x * hamiltonianTerms S T B hι k) = ω x := by
  refine h.1.apply_compress ?_ (h.2 k) x
  rcases k with y | P
  · exact (isStarProjection_vertexTerm S T y).map (ι _)
  · exact (isStarProjection_plaquetteTerm S T B P).map (ι _)

/-- A ground state is normalised. -/
theorem apply_one_of_isFrustrationFree {ω : A →ₗ[ℂ] ℂ} (h : IsFrustrationFree S T B hι ω) :
    ω 1 = 1 :=
  h.1.apply_one

/-- A vertex term of a larger volume is the diagonal of admissibility there. -/
theorem opMatrix_includeOp_vertexTerm {x : Node} {Λ : Finset Site} (hx : nodeSites S x ⊆ Λ) :
    ∃ d, opMatrix (includeOp hx (vertexTerm S T x)) = Matrix.diagonal d := by
  classical
  refine ⟨fun u => opMatrix (includeOp hx (vertexTerm S T x)) u u, ?_⟩
  ext u v
  by_cases huv : u = v
  · rw [huv, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ huv, opMatrix_includeOp, vertexTerm, opMatrix,
      StarAlgEquiv.symm_apply_apply]
    refine ite_eq_right_iff.2 fun hoff => Matrix.diagonal_apply_ne _ fun h => huv ?_
    refine funext fun y => ?_
    by_cases hy : (y : Site) ∈ nodeSites S x
    · exact congrFun h ⟨y, hy⟩
    · exact hoff y hy

/-- All terms of the Hamiltonian are orthogonal projections, for every theory and lattice. -/
theorem isStarProjection_hamiltonianTerms (k : TermIndex) :
    IsStarProjection (hamiltonianTerms S T B hι k) := by
  rcases k with x | P
  · exact (isStarProjection_vertexTerm S T x).map (ι _)
  · exact (isStarProjection_plaquetteTerm S T B P).map (ι _)

/-- Each vertex term is a projection and commutes with all the terms of the Hamiltonian, vertex
and plaquette terms alike. -/
theorem isStarProjection_and_commute_vertex (x : Node) :
    IsStarProjection (hamiltonianTerms S T B hι (Sum.inl x)) ∧
      ∀ k, Commute (hamiltonianTerms S T B hι (Sum.inl x)) (hamiltonianTerms S T B hι k) := by
  classical
  refine ⟨(isStarProjection_vertexTerm S T x).map (ι _), ?_⟩
  rintro (y | P) <;> simp only [hamiltonianTerms, Sum.elim_inl, Sum.elim_inr]
  · have hx : nodeSites S x ⊆ nodeSites S x ∪ nodeSites S y := Finset.subset_union_left
    have hy : nodeSites S y ⊆ nodeSites S x ∪ nodeSites S y := Finset.subset_union_right
    rw [← hι.apply_includeOp hx (vertexTerm S T x), ← hι.apply_includeOp hy (vertexTerm S T y)]
    refine Commute.map (opMatrix_injective ?_) (ι _)
    obtain ⟨d, hd⟩ := opMatrix_includeOp_vertexTerm S T hx
    obtain ⟨d', hd'⟩ := opMatrix_includeOp_vertexTerm S T hy
    have hmul : ∀ t u : VolumeOp (localDim T) (nodeSites S x ∪ nodeSites S y),
        opMatrix (t * u) = opMatrix t * opMatrix u := fun t u => map_mul _ t u
    rw [hmul, hmul, hd, hd', Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  · have hx : nodeSites S x ⊆ nodeSites S x ∪ plaquetteSites S P := Finset.subset_union_left
    have hP : plaquetteSites S P ⊆ nodeSites S x ∪ plaquetteSites S P := Finset.subset_union_right
    rw [← hι.apply_includeOp hx (vertexTerm S T x),
      ← hι.apply_includeOp hP (plaquetteTerm S T B P)]
    exact (commute_vertexTerm_plaquetteTerm hx hP).map (ι _)

/-- All terms of the Hamiltonian commute, for every lattice, theory and braiding. -/
theorem commute_hamiltonianTerms (k k' : TermIndex) :
    Commute (hamiltonianTerms S T B hι k) (hamiltonianTerms S T B hι k') := by
  rcases k with x | P
  · exact (isStarProjection_and_commute_vertex S T B ι hι x).2 k'
  rcases k' with y | Q
  · exact ((isStarProjection_and_commute_vertex S T B ι hι y).2 (Sum.inr P)).symm
  have hP : plaquetteSites S P ⊆ plaquetteSites S P ∪ plaquetteSites S Q := Finset.subset_union_left
  have hQ : plaquetteSites S Q ⊆ plaquetteSites S P ∪ plaquetteSites S Q :=
    Finset.subset_union_right
  simp only [hamiltonianTerms, Sum.elim_inr]
  rw [← hι.apply_includeOp hP, ← hι.apply_includeOp hQ]
  exact (FurtherTheory.WalkerWang.commute_plaquetteTerm hP hQ).map (ι _)

/-- If outside the finite sets `N` and `Q` every term has value one, the energy is the sum over
these sets of the shortfalls, vertices and plaquettes alike. -/
theorem energy_eq_sum {ψ : A →ₗ[ℂ] ℂ} (h1 : ψ 1 = 1) {N : Finset Node} {Q : Finset Plaquette}
    (hN : ∀ x ∉ N, ψ (ι _ (vertexTerm S T x)) = 1)
    (hQ : ∀ P ∉ Q, ψ (ι _ (plaquetteTerm S T B P)) = 1) :
    energy S T B hι ψ = (∑ x ∈ N, ENNReal.ofReal (1 - (ψ (ι _ (vertexTerm S T x))).re)) +
      ∑ P ∈ Q, ENNReal.ofReal (1 - (ψ (ι _ (plaquetteTerm S T B P))).re) := by
  rw [energy, tsum_eq_sum (s := N.disjSum Q) fun k hk => ?_, Finset.sum_disjSum]
  · simp [hamiltonianTerms, h1]
  · rcases k with x | P
    · simp [hamiltonianTerms, h1, hN x (by simpa using hk)]
    · simp [hamiltonianTerms, h1, hQ P (by simpa using hk)]

/-- Where every constraint holds or fails outright, the energy is the number of those that fail. -/
theorem energy_eq_card {ψ : A →ₗ[ℂ] ℂ} (h1 : ψ 1 = 1) {N : Finset Node} {Q : Finset Plaquette}
    (hN : ∀ x ∉ N, ψ (ι _ (vertexTerm S T x)) = 1)
    (hQ : ∀ P ∉ Q, ψ (ι _ (plaquetteTerm S T B P)) = 1)
    (hN0 : ∀ x ∈ N, ψ (ι _ (vertexTerm S T x)) = 0)
    (hQ0 : ∀ P ∈ Q, ψ (ι _ (plaquetteTerm S T B P)) = 0) :
    energy S T B hι ψ = N.card + Q.card := by
  rw [energy_eq_sum S T B ι hι h1 hN hQ]
  simp +contextual [hN0, hQ0]

/-- A ground state is an excitation of trivial charge over itself, in any separated regions. -/
theorem isExcitation_self {ω : A →ₗ[ℂ] ℂ} (hω : IsFrustrationFree S T B hι ω) (hℓ : 2 ≤ ℓ)
    {Rs : Finset (Finset Point)}
    (h : ∀ R ∈ Rs, ∀ R' ∈ Rs, R ≠ R' → Disjoint (nbhd R (2 * ℓ)) (R' : Set Point)) :
    IsExcitation S T B hι ℓ ω ω Rs :=
  ⟨hω, hω.1, hℓ, h, fun _ _ _ _ => rfl⟩

/-- Constraints are violated only at the regions: at any point further than the scale from all of
them every term has value one, as its support lies in the ball round that point. -/
theorem apply_term_of_isExcitation {ω ψ : A →ₗ[ℂ] ℂ} {Rs : Finset (Finset Point)}
    (h : IsExcitation S T B hι ℓ ω ψ Rs) {k : Node ⊕ Plaquette}
    (hk : ∀ R ∈ Rs, termPoint k ∉ nbhd R ℓ) : ψ (hamiltonianTerms S T B hι k) = 1 := by
  refine (h.agrees (termPoint k) (fun R hR => (disjoint_ball_iff _ _ R).2 (hk R hR)) _ ?_).trans
    (h.vacuum.2 k)
  have hℓ := h.range_le
  have hsite : ∀ s : Site, |(sitePoint s).1 - (termPoint k).1| ≤ 2 ∧
      |(sitePoint s).2.1 - (termPoint k).2.1| ≤ 2 ∧
      |((sitePoint s).2.2 : ℤ) - (termPoint k).2.2| ≤ 2 →
        basePoint s ∈ nbhd {termPoint k} ℓ := fun s ⟨h₁, h₂, h₃⟩ => by
    rw [basePoint_eq_sitePoint]
    exact ⟨_, rfl, h₁.trans (by exact_mod_cast hℓ), h₂.trans (by exact_mod_cast hℓ),
      h₃.trans (by exact_mod_cast hℓ)⟩
  rcases k with x | P
  · refine ⟨_, fun s hs => hsite s ?_, vertexTerm S T x, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S x hs
    simp only [termPoint, Sum.elim_inl, abs_le] at h₁ h₂ h₃ ⊢
    omega
  · exact ⟨_, fun s hs => hsite s (sitePoint_plaquetteSites S P hs),
      plaquetteTerm S T B P, rfl⟩

/-- With no region an excitation is a ground state. -/
theorem isFrustrationFree_of_isExcitation_empty {ω ψ : A →ₗ[ℂ] ℂ}
    (h : IsExcitation S T B hι ℓ ω ψ ∅) : IsFrustrationFree S T B hι ψ :=
  ⟨h.isState, fun _ => apply_term_of_isExcitation S T B ι hι h (by simp)⟩

/-- The scale is no smaller than the range of a term. -/
theorem not_isExcitation_scale_one {ω ψ : A →ₗ[ℂ] ℂ} {Rs : Finset (Finset Point)} :
    ¬ IsExcitation S T B hι 1 ω ψ Rs := fun h => absurd h.range_le (by norm_num)

/-- Regions no further apart than twice the scale are one region. -/
theorem not_isExcitation_close {ω ψ : A →ₗ[ℂ] ℂ} {R R' : Finset Point} (hne : R ≠ R')
    (h : ¬ Disjoint (nbhd R (2 * ℓ)) (R' : Set Point)) :
    ¬ IsExcitation S T B hι ℓ ω ψ {R, R'} := fun he =>
  h (he.separated R (by simp) R' (by simp) hne)

/-- An excitation in a region is one in every larger region. -/
theorem isExcitation_mono {ω ψ : A →ₗ[ℂ] ℂ} {R R' : Finset Point} (hR : R ⊆ R')
    (h : IsExcitation S T B hι ℓ ω ψ {R}) : IsExcitation S T B hι ℓ ω ψ {R'} := by
  refine ⟨h.vacuum, h.isState, h.range_le, by simp, fun x hd => h.agrees x fun R₁ hR₁ => ?_⟩
  rw [Finset.mem_singleton.1 hR₁]
  exact (hd R' (Finset.mem_singleton_self _)).mono_right (Finset.coe_subset.2 hR)

/-- An excitation is normalised. -/
theorem apply_one_of_isExcitation {ω ψ : A →ₗ[ℂ] ℂ} {Rs : Finset (Finset Point)}
    (h : IsExcitation S T B hι ℓ ω ψ Rs) : ψ 1 = 1 :=
  h.isState.apply_one

/-- An excitation is positive. -/
theorem apply_star_mul_self_nonneg_of_isExcitation {ω ψ : A →ₗ[ℂ] ℂ}
    {Rs : Finset (Finset Point)} (h : IsExcitation S T B hι ℓ ω ψ Rs) (a : A) :
    0 ≤ ψ (star a * a) :=
  h.isState.apply_star_mul_self_nonneg a

/-- Excitations are excitations of a ground state, which has no energy. -/
theorem energy_eq_zero_of_isExcitation {ω ψ : A →ₗ[ℂ] ℂ} {Rs : Finset (Finset Point)}
    (h : IsExcitation S T B hι ℓ ω ψ Rs) : energy S T B hι ω = 0 :=
  (apply_term_of_isFrustrationFree S T B ι hι h.vacuum).2

/-- The energy of an excitation sits at its regions: it is bounded by their number of points,
however far apart they are. -/
theorem exists_energy_le_of_card (ℓ n : ℕ) :
    ∃ E : NNReal, ∀ (ω ψ : A →ₗ[ℂ] ℂ) (Rs : Finset (Finset Point)),
      IsExcitation S T B hι ℓ ω ψ Rs → ∑ R ∈ Rs, R.card ≤ n → energy S T B hι ψ ≤ E := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_norm_plaquetteTerm_le S T B
  refine ⟨(7 * ((2 * ℓ + 1) ^ 3 * n) : ℕ) * (2 + C).toNNReal, fun ω ψ Rs h hn => ?_⟩
  let around : Point → Finset Point := fun q =>
    Finset.Icc (q.1 - ℓ, q.2.1 - ℓ, q.2.2 - ℓ) (q.1 + ℓ, q.2.1 + ℓ, q.2.2 + ℓ)
  have haround : ∀ q, (around q).card ≤ (2 * ℓ + 1) ^ 3 := fun q => by
    simp only [around, Finset.card_Icc_prod, Int.card_Icc, Nat.card_Icc,
      show q.1 + ℓ + 1 - (q.1 - ℓ) = ((2 * ℓ + 1 : ℕ) : ℤ) by push_cast; ring,
      show q.2.1 + ℓ + 1 - (q.2.1 - ℓ) = ((2 * ℓ + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast, pow_succ, pow_zero, one_mul, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (show q.2.2 + ℓ + 1 - (q.2.2 - ℓ) ≤ 2 * ℓ + 1 by omega)
  let P : Finset Point := Rs.biUnion fun R => R.biUnion around
  have hP : P.card ≤ (2 * ℓ + 1) ^ 3 * n := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun R _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ fun q _ => haround q)).trans ?_)
    simp only [smul_eq_mul, ← Finset.sum_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hn
  let K : Finset (Node ⊕ Plaquette) :=
    (P.sigma fun _ => Finset.univ).disjSum (P ×ˢ Finset.univ)
  have hK : K.card ≤ 7 * ((2 * ℓ + 1) ^ 3 * n) := by
    have h₁ : (P.sigma fun p => (Finset.univ : Finset (Fin (nodeCount p)))).card ≤ P.card * 4 := by
      rw [Finset.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ 4 fun p _ => ?_).trans (le_of_eq (smul_eq_mul ..))
      rw [Finset.card_univ, Fintype.card_fin]
      unfold nodeCount
      split_ifs <;> omega
    simp only [K, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    generalize (2 * ℓ + 1) ^ 3 * n = N at hP ⊢
    omega
  have hoff : ∀ k ∉ K, ψ (hamiltonianTerms S T B hι k) = 1 := fun k hk =>
    apply_term_of_isExcitation S T B ι hι h fun R hR => by
      rintro ⟨q, hq, h₁, h₂, h₃⟩
      have hP' : termPoint k ∈ P := by
        refine Finset.mem_biUnion.2 ⟨R, hR, Finset.mem_biUnion.2 ⟨q, hq, ?_⟩⟩
        simp only [abs_le] at h₁ h₂ h₃
        simp only [around, Finset.mem_Icc, Prod.le_def]
        omega
      rcases k with x | Q
      · exact hk (Finset.mem_disjSum.2
          (Or.inl ⟨x, Finset.mem_sigma.2 ⟨hP', Finset.mem_univ _⟩, rfl⟩))
      · exact hk (Finset.mem_disjSum.2
          (Or.inr ⟨Q, Finset.mem_product.2 ⟨hP', Finset.mem_univ _⟩, rfl⟩))
  rw [energy, tsum_eq_sum (s := K) fun k hk => by
    rw [map_sub, h.isState.apply_one, hoff k hk]; simp]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (2 + C)) fun k _ =>
    ENNReal.ofReal_le_ofReal ?_).trans ?_
  · have h₁ : ∀ (X : Finset Site) (t : VolumeOp (localDim T) X),
        (ψ (1 - ι X t)).re ≤ 1 + ‖t‖ := fun X t => by
      have h₂ := (Complex.abs_re_le_norm _).trans ((h.isState.norm_apply_le (ι X t)).trans
        (le_of_eq (hι.norm_apply X t)))
      rw [map_sub, h.isState.apply_one, Complex.sub_re, Complex.one_re]
      linarith [(abs_le.1 h₂).1]
    rcases k with x | Q
    · exact (h₁ _ _).trans (by linarith [(isStarProjection_vertexTerm S T x).norm_le])
    · exact (h₁ _ _).trans (by linarith [hC Q])
  · rw [nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
    exact mul_le_mul_left (by exact_mod_cast hK) _

/-- At a point are based the terms of its nodes, three on the boundary plane and four above it,
and of three squares. -/
theorem card_terms_at (p : Point) :
    Nat.card {k : TermIndex // termPoint k = p} = nodeCount p + 3 := by
  let e : {k : TermIndex // termPoint k = p} ≃ Fin (nodeCount p) ⊕ Fin 3 :=
    { toFun := fun
        | ⟨Sum.inl x, h⟩ => Sum.inl ((show x.1 = p from h) ▸ x.2)
        | ⟨Sum.inr P, _⟩ => Sum.inr P.2
      invFun := Sum.elim (fun i => ⟨Sum.inl ⟨p, i⟩, rfl⟩) fun i => ⟨Sum.inr (p, i), rfl⟩
      left_inv := by rintro ⟨⟨q, i⟩ | ⟨q, i⟩, rfl⟩ <;> rfl
      right_inv := by rintro (i | i) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_fin, Nat.card_fin]

/-- A term of value zero violates every region in which it is based. -/
theorem isViolatedIn_of_apply_eq_zero {ψ : A →ₗ[ℂ] ℂ} {k : TermIndex} {R : Finset Point}
    (hk : termPoint k ∈ R) (h : ψ (hamiltonianTerms S T B hι k) = 0) :
    IsViolatedIn S T B hι R ψ :=
  ⟨k, hk, by rw [h]; norm_num⟩

/-- Nothing is violated in the empty region. -/
theorem not_isViolatedIn_empty (ψ : A →ₗ[ℂ] ℂ) : ¬ IsViolatedIn S T B hι ∅ ψ :=
  fun ⟨_, hk, _⟩ => Finset.notMem_empty _ hk

/-- A ground state violates nothing, and an excitation nothing further than the scale from its
regions. -/
theorem not_isViolatedIn_of_isExcitation {ω ψ : A →ₗ[ℂ] ℂ} {Rs : Finset (Finset Point)}
    (h : IsExcitation S T B hι ℓ ω ψ Rs) {R : Finset Point}
    (hR : ∀ R' ∈ Rs, Disjoint (nbhd R' ℓ) (R : Set Point)) :
    ¬ IsViolatedIn S T B hι R ψ ∧ ¬ IsViolatedIn S T B hι R ω := by
  refine ⟨fun ⟨k, hk, hlt⟩ => ?_, fun ⟨k, _, hlt⟩ => ?_⟩
  · rw [apply_term_of_isExcitation S T B ι hι h fun R' hR' hmem =>
      Set.disjoint_left.1 (hR R' hR') hmem (Finset.mem_coe.2 hk)] at hlt
    norm_num at hlt
  · rw [h.vacuum.2 k] at hlt
    norm_num at hlt

/-! ### Elementary pairs -/

/-- A small step at an unsplittable end can be undone, so the two states are of one type both
ways. -/
theorem carriesTo_and_back_of_isUnsplittable {R R' : Finset Point} {ψ : A →ₗ[ℂ] ℂ}
    (h : IsUnsplittable T hι R R' ψ) {r : ℕ} {a : A} (ha : IsSupportedIn T ι (nbhd R r) a)
    (hd : Disjoint (nbhd R (8 * r + 64)) (R' : Set Point)) (hne : ψ (star a * a) ≠ 0) :
    CarriesTo T hι R {R'} ψ (transform ψ a) ∧ CarriesTo T hι R {R'} (transform ψ a) ψ :=
  ⟨⟨r, a, ha, fun R₁ hR₁ => by
      rw [Finset.mem_singleton.1 hR₁]
      exact hd.mono_left (nbhd_mono (by omega)),
    hne, fun _ _ _ _ => rfl⟩, h r a ha hd hne⟩

/-- The two regions of an elementary pair may be exchanged. -/
theorem isElementaryPair_symm {L : ℕ} {R R' : Finset Point} {ω ψ : A →ₗ[ℂ] ℂ}
    (h : IsElementaryPair S T B hι ℓ L R R' ω ψ) : IsElementaryPair S T B hι ℓ L R' R ω ψ := by
  refine ⟨h.box', h.box, Set.disjoint_left.2 ?_, Finset.pair_comm R R' ▸ h.isExcitation,
    h.unsplittable', h.unsplittable⟩
  rintro q ⟨p, hp, h₁, h₂, h₃⟩ hq
  rw [abs_sub_comm] at h₁ h₂ h₃
  exact Set.disjoint_left.1 h.apart ⟨q, hq, h₁, h₂, h₃⟩ hp

/-- One region is no pair, and neither is a region off the plane part of one. -/
theorem not_isElementaryPair (L : ℕ) (ω ψ : A →ₗ[ℂ] ℂ) :
    ¬ IsElementaryPair S T B hι ℓ L originBox originBox ω ψ ∧
      ∀ R, ¬ IsElementaryPair S T B hι ℓ L R (Finset.Icc (0, 0, 1) (4, 4, 6)) ω ψ := by
  refine ⟨fun h => ?_, fun R h => not_isSurfaceBox_lifted L h.box'⟩
  obtain ⟨p, hp, -⟩ := exists_mem_plane_of_isSurfaceBox h.box
  exact Set.disjoint_left.1 h.apart (subset_nbhd _ _ (Finset.mem_coe.2 hp)) hp

/-! ### String operators and deconfinement -/

/-- A string runs from one of its regions to the other: it meets both. -/
theorem exists_mem_path_of_isStringState {w : ℕ} {γ : List Point} {R R' : Finset Point}
    {ω ψ : A →ₗ[ℂ] ℂ} {W : A} (h : IsStringState S T B hι ℓ w γ R R' ω ψ W) :
    (∃ p ∈ γ, p ∈ R) ∧ ∃ q ∈ γ, q ∈ R' := by
  obtain ⟨-, ⟨p, hp, hpR⟩, ⟨q, hq, hqR⟩, -⟩ := h.path
  exact ⟨⟨p, List.mem_of_mem_head? hp, hpR⟩, ⟨q, List.mem_of_getLast? hq, hqR⟩⟩

/-- A string is at least as long as the distance of its regions. -/
theorem lt_length_of_isStringState {w L : ℕ} {γ : List Point} {R R' : Finset Point}
    {ω ψ : A →ₗ[ℂ] ℂ} {W : A} (h : IsStringState S T B hι ℓ w γ R R' ω ψ W)
    (hd : Disjoint (nbhd R L) (R' : Set Point)) : L < γ.length := by
  obtain ⟨hγ, ⟨p, hp, hpR⟩, ⟨q, hq, hqR⟩, -⟩ := h.path
  obtain ⟨h₁, h₂, h₃⟩ := abs_sub_lt_length_of_isPath hγ hp hq
  by_contra hL
  exact Set.disjoint_left.1 hd ⟨p, hpR, by omega, by omega, by omega⟩ hqR

/-- The unit is a string operator along any path between separated regions: it makes the ground
state, with the trivial type at both ends. -/
theorem isStringState_one {ω : A →ₗ[ℂ] ℂ} (hω : IsFrustrationFree S T B hι ω) (hℓ : 2 ≤ ℓ)
    (w : ℕ) {γ : List Point} (hγ : IsPath γ) {R R' : Finset Point}
    (hhead : ∃ p ∈ γ.head?, p ∈ R) (hlast : ∃ p ∈ γ.getLast?, p ∈ R')
    (hsep : ∀ R₁ ∈ ({R, R'} : Finset (Finset Point)), ∀ R₂ ∈ ({R, R'} : Finset (Finset Point)),
      R₁ ≠ R₂ → Disjoint (nbhd R₁ (2 * ℓ)) (R₂ : Set Point)) :
    IsStringState S T B hι ℓ w γ R R' ω ω 1 :=
  ⟨⟨hγ, hhead, hlast, isSupportedIn_one T ι _⟩, fun _ _ _ => Commute.one_left _,
    by simp [hω.1.apply_one], (transform_one hω.1).symm, isExcitation_self S T B ι hι hω hℓ hsep⟩

/-- Over a ground state a string costs nothing along its length: away from the ends of the
string every constraint holds. -/
theorem apply_term_of_isStringState {w : ℕ} {γ : List Point} {R R' : Finset Point}
    {ω ψ : A →ₗ[ℂ] ℂ} {W : A} (hω : IsFrustrationFree S T B hι ω)
    (h : IsStringState S T B hι ℓ w γ R R' ω ψ W)
    {k : Node ⊕ Plaquette} (hk : termPoint k ∉ nbhd R w) (hk' : termPoint k ∉ nbhd R' w)
    (hP : IsStarProjection (hamiltonianTerms S T B hι k)) :
    ψ (hamiltonianTerms S T B hι k) = 1 := by
  rw [h.eq_transform]
  simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, smul_eq_mul]
  rw [← (h.commutes k hk hk').eq, ← mul_assoc, (hω.1.apply_compress hP (hω.2 k) _).2,
    inv_mul_cancel₀ h.ne_zero]

/-- The operator of a string commutes with the operators based away from its tube, and it
determines the state. -/
theorem commute_and_unique_of_isStringState {w : ℕ} {γ γ₂ : List Point}
    {R R' : Finset Point} {ω ψ ψ₂ : A →ₗ[ℂ] ℂ} {W : A}
    (h : IsStringState S T B hι ℓ w γ R R' ω ψ W)
    (h₂ : IsStringState S T B hι ℓ w γ₂ R R' ω ψ₂ W) :
    ψ = ψ₂ ∧ ∀ (X : Finset Site) (b : VolumeOp (localDim T) X),
      (∀ s ∈ X, basePoint s ∉ nbhd {p | p ∈ γ} w) → Commute W (ι X b) := by
  obtain ⟨-, -, -, Y, hY, a, rfl⟩ := h.path
  exact ⟨h.eq_transform.trans h₂.eq_transform.symm, fun X b hX =>
    hι.commute_apply (Finset.disjoint_left.2 fun s hs hs' => hX s hs' (hY s hs)) a b⟩

/-! ### Carrying states -/

/-- A state is carried to itself where the other regions are not too close. -/
theorem carriesTo_refl {R : Finset Point} {avoid : Finset (Finset Point)} {ψ : A →ₗ[ℂ] ℂ}
    (hψ : CStarAlgebra.IsState ψ)
    (h : ∀ R' ∈ avoid, Disjoint (nbhd R 8) (R' : Set Point)) : CarriesTo T hι R avoid ψ ψ :=
  ⟨0, 1, isSupportedIn_one T ι _, by simpa using h, by simp [hψ.apply_one],
    fun _ _ x _ => by rw [transform_one hψ]⟩

/-- Nothing is carried at a region that has to be avoided itself. -/
theorem not_carriesTo_of_mem {R : Finset Point} {avoid : Finset (Finset Point)} (hR : R.Nonempty)
    (h : R ∈ avoid) (ψ ψ' : A →ₗ[ℂ] ℂ) : ¬ CarriesTo T hι R avoid ψ ψ' := by
  rintro ⟨r, a, -, hd, -⟩
  obtain ⟨p, hp⟩ := hR
  exact Set.disjoint_left.1 (hd R h) (subset_nbhd _ _ (Finset.mem_coe.2 hp)) hp

/-- A step by an operator near `R` carries: the first way for two excitations to be of one type. -/
theorem carriesTo_of_near {R : Finset Point} {avoid : Finset (Finset Point)} {ψ : A →ₗ[ℂ] ℂ}
    {r : ℕ} {a : A} (ha : IsSupportedIn T ι (nbhd R r) a)
    (hd : ∀ R' ∈ avoid, Disjoint (nbhd R (4 * r + 8)) (R' : Set Point))
    (hne : ψ (star a * a) ≠ 0) : CarriesTo T hι R avoid ψ (transform ψ a) :=
  ⟨r, a, ha, hd, hne, fun _ _ _ _ => rfl⟩

/-- A step by a unitary away from `R`, at the other regions, carries too: the second way. -/
theorem carriesTo_of_away {R : Finset Point} {avoid : Finset (Finset Point)} {ψ : A →ₗ[ℂ] ℂ}
    (hψ : CStarAlgebra.IsState ψ) (hd : ∀ R' ∈ avoid, Disjoint (nbhd R 8) (R' : Set Point))
    {X : Finset Site} {u : VolumeOp (localDim T) X}
    (hu : u ∈ unitary (VolumeOp (localDim T) X))
    (hX : ∀ s ∈ X, ∃ R' ∈ avoid, ∃ p ∈ R', |(basePoint s).1 - p.1| ≤ 4 ∧
      |(basePoint s).2.1 - p.2.1| ≤ 4 ∧ |((basePoint s).2.2 : ℤ) - p.2.2| ≤ 4) :
    CarriesTo T hι R avoid ψ (transform ψ (ι X u)) := by
  have hU := apply_mem_unitary (ι := ι) T hu
  refine ⟨0, 1, isSupportedIn_one T ι _, by simpa using hd, by simp [hψ.apply_one],
    fun r' hr' x ⟨Y, hY, b, hb⟩ => ?_⟩
  have hdis : Disjoint Y X := Finset.disjoint_left.2 fun s hs hs' => by
    obtain ⟨R', hR', p, hp, k₁, k₂, k₃⟩ := hX s hs'
    obtain ⟨q, hq, h₁, h₂, h₃⟩ := hY s hs
    refine Set.disjoint_left.1 (hr' R' hR') ⟨q, hq, ?_, ?_, ?_⟩ (Finset.mem_coe.2 hp) <;>
      · simp only [abs_le] at h₁ h₂ h₃ k₁ k₂ k₃ ⊢
        omega
  rw [transform_one hψ, (transform_unitary hψ hU).1, ← hb, mul_assoc,
    (hι.commute_apply hdis b u).eq, ← mul_assoc, hU.1, one_mul]

section spoiled

variable [∀ a b c, Subsingleton (T.V a b c)] [Nontrivial (Σ a b c, T.V a b c)]

include hι

/-- Over a ground state a unitary at a node of the plane makes an excitation in any region
containing the neighbours of the node and carries the state there and back; the state it makes
costs energy, is no ground state, and is no excitation in a region away from the node. -/
theorem exists_excitation {ω : A →ₗ[ℂ] ℂ} (hω : IsFrustrationFree S T B hι ω) {R : Finset Point}
    (hR : nbhd {((0, 0, 0) : Point)} 1 ⊆ R) :
    ∃ ψ : A →ₗ[ℂ] ℂ, (∀ ℓ ≥ 2, IsExcitation S T B hι ℓ ω ψ {R}) ∧ ψ ≠ ω ∧ IsViolatedIn S T B hι R ψ ∧
      1 ≤ energy S T B hι ψ ∧ ¬ IsFrustrationFree S T B hι ψ ∧
      (∀ ℓ < 40, ¬ IsExcitation S T B hι ℓ ω ψ {{((40, 0, 0) : Point)}}) ∧
      CarriesTo T hι R ∅ ω ψ ∧ CarriesTo T hι R ∅ ψ ω := by
  set x := firstNode (0, 0, 0)
  obtain ⟨u, hu, hu0⟩ := exists_unitary_mul_vertexTerm_eq_zero S T (0, 0, 0)
  have h1 : ω (ι _ (vertexTerm S T x)) = 1 := hω.2 (Sum.inl x)
  have hU : ι _ u ∈ unitary A := apply_mem_unitary T hu
  obtain ⟨hval, hψ⟩ := transform_unitary hω.1 hU
  have hxR : x.1 ∈ R := hR (subset_nbhd _ _ rfl)
  have hψx : transform ω (ι _ u) (ι _ (vertexTerm S T x)) = 0 := by
    rw [hval, ← map_star, ← map_mul, ← map_mul,
      ← (hω.1.apply_compress ((isStarProjection_vertexTerm S T x).map (ι _)) h1 _).1, ← map_mul,
      hu0, map_zero, map_zero]
  refine ⟨transform ω (ι _ u), fun ℓ hℓ => ⟨hω, hψ, hℓ, by simp, ?_⟩, ?_,
    isViolatedIn_of_apply_eq_zero S T B ι hι (k := Sum.inl x) hxR hψx, ?_, ?_, fun ℓ hℓ h => ?_,
    ?_, ?_⟩
  · rintro c hd _ ⟨X, hX, b, rfl⟩
    have hdis : Disjoint X (nodeSites S x) := Finset.disjoint_left.2 fun s hs hs' =>
      Set.disjoint_left.1 (hd R (Finset.mem_singleton_self _)) (hX s hs)
        (hR (basePoint_nodeSites S x hs' rfl))
    rw [hval, mul_assoc, (hι.commute_apply hdis b u).eq, ← mul_assoc, hU.1, one_mul]
  · intro h
    rw [h, h1] at hψx
    exact one_ne_zero hψx
  · refine le_of_eq_of_le ?_ (ENNReal.le_tsum (Sum.inl x))
    simp [hamiltonianTerms, hψx, hψ.apply_one]
  · intro h
    exact one_ne_zero ((h.2 (Sum.inl x)).symm.trans hψx)
  · have := apply_term_of_isExcitation S T B ι hι h (k := Sum.inl x) (fun R' hR' => ?_)
    · exact zero_ne_one (hψx.symm.trans this)
    · rw [Finset.mem_singleton.1 hR', Finset.coe_singleton]
      rintro ⟨p, rfl, h₁, -⟩
      simp [x, termPoint, firstNode] at h₁
      omega
  · exact ⟨1, ι _ u, isSupportedIn_node S T ι x (Finset.mem_coe.2 hxR) u, by simp,
      by rw [hU.1, hω.1.apply_one]; exact one_ne_zero, fun _ _ _ _ => rfl⟩
  · refine ⟨1, star (ι _ u), ?_, by simp, ?_, fun _ _ y _ => ?_⟩
    · rw [← map_star]
      exact isSupportedIn_node S T ι x (Finset.mem_coe.2 hxR) _
    · rw [star_star, hU.2, hψ.apply_one]
      exact one_ne_zero
    · rw [transform_transform (by rw [hU.1, hω.1.apply_one]; exact one_ne_zero), hU.1,
        transform_one hω.1]

omit [∀ a b c, Subsingleton (T.V a b c)] [Nontrivial (Σ a b c, T.V a b c)] in
/-- A change of the vertex twenty steps away is made by no operator near the origin. -/
theorem not_carriesTo_distant
    {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsState ω)
    {u : VolumeOp (localDim T) (nodeSites S (firstNode (20, 0, 0)))}
    (hu : u ∈ unitary (VolumeOp (localDim T) (nodeSites S (firstNode (20, 0, 0)))))
    (h1 : ω (ι _ (vertexTerm S T (firstNode (20, 0, 0)))) = 1)
    (h0 : ω (ι _ (star u * vertexTerm S T (firstNode (20, 0, 0)) * u)) = 0) :
    ¬ CarriesTo T hι {((0, 0, 0) : Point)} {{((40, 0, 0) : Point)}} ω (transform ω (ι _ u)) := by
  revert u h1 h0
  set x := firstNode (20, 0, 0)
  intro u hu h1 h0
  have hU : ι _ u ∈ unitary A := apply_mem_unitary T hu
  obtain ⟨hval, hψ⟩ := transform_unitary hω hU
  rintro ⟨r, a, ⟨X, hX, b, rfl⟩, hd, hne, hag⟩
  have hr : r < 8 := by
    by_contra hr
    refine Set.disjoint_left.1 (hd _ (Finset.mem_singleton_self _)) ?_
      (Finset.mem_coe.2 (Finset.mem_singleton_self ((40, 0, 0) : Point)))
    exact ⟨(0, 0, 0), by simp, by dsimp only; rw [abs_le]; omega, by dsimp only; rw [abs_le]; omega,
      by dsimp only; rw [abs_le]; omega⟩
  have hdis : Disjoint X (nodeSites S x) := Finset.disjoint_left.2 fun s hs hs' => by
    obtain ⟨p, hp, h₁, -⟩ := hX s hs
    obtain ⟨p', rfl, h₁', -⟩ := basePoint_nodeSites S x hs' (R := {x.1}) rfl
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp
    subst hp
    simp only [x, firstNode, abs_le] at h₁ h₁'
    omega
  have key := hag 25 (fun R' hR' => ?_) (ι _ (vertexTerm S T x))
    ⟨_, fun s hs => ?_, _, rfl⟩
  · rw [hval, ← map_star, ← map_mul, ← map_mul, h0] at key
    have hc := hι.commute_apply hdis.symm (vertexTerm S T x) b
    have hone := (hω.apply_compress ((isStarProjection_vertexTerm S T x).map (ι _)) h1
      (star (ι X b) * ι X b)).1
    have : transform ω (ι X b) (ι _ (vertexTerm S T x)) = 1 := by
      simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, smul_eq_mul]
      rw [← mul_assoc, ← map_star,
        ← (hι.commute_apply hdis.symm (vertexTerm S T x) (star b)).eq, mul_assoc, map_star, hone,
        inv_mul_cancel₀ hne]
    exact zero_ne_one (key.trans this)
  · rw [Finset.mem_singleton.1 hR', Finset.coe_singleton, Finset.coe_singleton,
      Set.disjoint_singleton_right]
    rintro ⟨p, rfl, h₁, -⟩
    simp at h₁
  · obtain ⟨p, rfl, h₁, h₂, h₃⟩ := basePoint_nodeSites S x hs (R := {x.1}) rfl
    refine ⟨(0, 0, 0), by simp, ?_, ?_, ?_⟩ <;>
      simp only [x, firstNode, abs_le] at h₁ h₂ h₃ ⊢ <;> omega

omit [∀ a b c, Subsingleton (T.V a b c)] [Nontrivial (Σ a b c, T.V a b c)] in
/-- A type is found where the particle is: a state that breaks the vertex twenty steps from the
origin is at the origin of no deconfined type, at a scale below seventeen. -/
theorem not_isDeconfined_distant {ω ψ : A →ₗ[ℂ] ℂ} (hψ : CStarAlgebra.IsState ψ) (hℓ : ℓ ≤ 16)
    (h0 : ψ (ι _ (vertexTerm S T (firstNode (20, 0, 0)))) = 0) :
    ¬ IsDeconfined S T B hι ℓ {((0, 0, 0) : Point)} {((40, 0, 0) : Point)} ω ψ := by
  revert h0
  set x := firstNode (20, 0, 0)
  rintro h0 ⟨w, e, h⟩
  obtain ⟨R'', γ, W, hfar, -, hW, -, r, a, ⟨X, hX, b, rfl⟩, hd, hne, hag⟩ := h 60
  have hr : r < 8 := by
    by_contra hr
    refine Set.disjoint_left.1 (hd _ (Finset.mem_insert_self _ _)) ?_
      (Finset.mem_coe.2 (Finset.mem_singleton_self ((40, 0, 0) : Point)))
    exact ⟨(0, 0, 0), by simp, by dsimp only; rw [abs_le]; omega, by dsimp only; rw [abs_le]; omega,
      by dsimp only; rw [abs_le]; omega⟩
  have hdis : Disjoint X (nodeSites S x) := Finset.disjoint_left.2 fun s hs hs' => by
    obtain ⟨p, hp, h₁, -⟩ := hX s hs
    obtain ⟨p', rfl, h₁', -⟩ := basePoint_nodeSites S x hs' (R := {x.1}) rfl
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hp
    subst hp
    simp only [x, firstNode, abs_le] at h₁ h₁'
    omega
  have hout : ∀ q ∈ R'', 60 < max |q.1| (max |q.2.1| (q.2.2 : ℤ)) := fun q hq => by
    by_contra hle
    simp only [not_lt, max_le_iff] at hle
    refine Set.disjoint_left.1 hfar ⟨(0, 0, 0), by simp, ?_, ?_, ?_⟩ (Finset.mem_coe.2 hq) <;>
      simpa using by first | exact hle.1 | exact hle.2.1 | exact_mod_cast hle.2.2
  have hone : transform ω W (ι _ (vertexTerm S T x)) = 1 := by
    refine apply_term_of_isExcitation S T B ι hι hW.isExcitation (k := Sum.inl x) fun R₁ hR₁ => ?_
    rintro ⟨q, hq, h₁, h₂, h₃⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR₁
    simp only [termPoint, Sum.elim_inl, x, firstNode, abs_le] at h₁ h₂ h₃
    rcases hR₁ with rfl | rfl
    · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hq
      subst hq
      omega
    · have := hout q hq
      simp only [lt_max_iff, lt_abs] at this
      omega
  have key := hag 25 (fun R₁ hR₁ => ?_) (ι _ (vertexTerm S T x)) ⟨_, fun s hs => ?_, _, rfl⟩
  · have hP := (isStarProjection_vertexTerm S T x).map (ι _)
    have hc : Commute (ι X b) (1 - ι _ (vertexTerm S T x)) :=
      (Commute.one_right _).sub_right (hι.commute_apply hdis b _)
    have hQ : transform ψ (ι X b) (1 - ι _ (vertexTerm S T x)) = 1 := by
      simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, smul_eq_mul]
      rw [← hc.eq, ← mul_assoc,
        (hψ.apply_compress hP.one_sub (by rw [map_sub, hψ.apply_one, h0, sub_zero]) _).2,
        inv_mul_cancel₀ hne]
    rw [hone] at key
    rw [map_sub, (isState_transform hψ hne).apply_one, ← key, sub_self] at hQ
    exact zero_ne_one hQ
  · rcases Finset.mem_insert.1 hR₁ with rfl | hR₁
    · rw [Finset.coe_singleton, Finset.coe_singleton, Set.disjoint_singleton_right]
      rintro ⟨p, rfl, h₁, -⟩
      simp at h₁
    · rw [Finset.mem_singleton.1 hR₁]
      exact hfar.mono_left (nbhd_mono (by norm_num))
  · obtain ⟨p, rfl, h₁, h₂, h₃⟩ := basePoint_nodeSites S x hs (R := {x.1}) rfl
    refine ⟨(0, 0, 0), by simp, ?_, ?_, ?_⟩ <;>
      simp only [x, firstNode, abs_le] at h₁ h₂ h₃ ⊢ <;> omega

include S in
/-- Such a state exists, so not every state is of a deconfined type. -/
theorem exists_not_isDeconfined (hℓ : ℓ ≤ 16) :
    ∃ ψ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ψ ∧
      ∀ ω, ¬ IsDeconfined S T B hι ℓ {((0, 0, 0) : Point)} {((40, 0, 0) : Point)} ω ψ := by
  obtain ⟨ω, hω, u, hu, -, -, h1, -, h0, -⟩ :=
    exists_spoiled_states S T hι (p := (20, 0, 0)) (q := (0, 0, 0)) (by norm_num)
  obtain ⟨hval, hψ⟩ := transform_unitary hω (apply_mem_unitary (ι := ι) T hu)
  exact ⟨_, hψ, fun ω' => not_isDeconfined_distant S T B ι hι hψ hℓ
    (by rw [hval, ← map_star, ← map_mul, ← map_mul, h0])⟩

include S in
/-- Such a change exists, so carrying is not trivial. -/
theorem exists_not_carriesTo :
    ∃ ω ψ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧ CStarAlgebra.IsState ψ ∧
      ¬ CarriesTo T hι {((0, 0, 0) : Point)} {{((40, 0, 0) : Point)}} ω ψ := by
  obtain ⟨ω, hω, u, hu, -, -, h1, -, h0, -⟩ :=
    exists_spoiled_states S T hι (p := (20, 0, 0)) (q := (0, 0, 0)) (by norm_num)
  exact ⟨ω, _, hω, (transform_unitary hω (apply_mem_unitary T hu)).2,
    not_carriesTo_distant S T ι hι hω hu h1 h0⟩

omit [∀ a b c, Subsingleton (T.V a b c)] [Nontrivial (Σ a b c, T.V a b c)] in
/-- A state that a vertex term splits, so that no operator of a volume round the node undoes it,
is not unsplittable, and so is no elementary pair. -/
theorem not_isUnsplittable_of_split {ψ : A →ₗ[ℂ] ℂ} {Λ : Finset Site}
    (hΛ : ∀ s, s ∈ Λ ↔ sitePoint s ∈ Finset.Icc ((-42, -42, 0) : Point) (42, 42, 44))
    (hψa : ψ (ι _ (vertexTerm S T (firstNode (0, 0, 0)))) ≠ 0)
    (hsplit : ∀ Y ⊆ Λ, ∀ b : VolumeOp (localDim T) Y, ∃ z : VolumeOp (localDim T) Λ,
      ψ (ι Λ z) ≠ 0 ∧ ι Λ z * (ι Y b * ι _ (vertexTerm S T (firstNode (0, 0, 0)))) = 0) :
    ¬ IsUnsplittable T hι originBox distantBox ψ ∧
      ∀ ℓ L ω, ¬ IsElementaryPair S T B hι ℓ L originBox distantBox ω ψ := by
  suffices h : ¬ IsUnsplittable T hι originBox distantBox ψ from
    ⟨h, fun ℓ L ω hp => h hp.unsplittable⟩
  intro h
  set x := firstNode (0, 0, 0) with hx
  have hfar : ∀ n, n < 146 → Disjoint (nbhd (originBox : Set Point) n)
      (distantBox : Set Point) := fun n hn => by
    refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
    simp only [originBox, distantBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le] at hp hq h₁
    omega
  have hnear : ∀ r ≤ 40, ∀ s : Site, basePoint s ∈ nbhd (originBox : Set Point) r → s ∈ Λ := by
    intro r hr s hs
    rw [basePoint_eq_sitePoint] at hs
    obtain ⟨p, hp, h₁, h₂, h₃⟩ := hs
    simp only [originBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le] at hp h₁ h₂ h₃
    simp only [hΛ, Finset.mem_Icc, Prod.le_def]
    omega
  have hb : ∀ s ∈ nodeSites S x, basePoint s ∈ nbhd (originBox : Set Point) 1 := fun s hs =>
    basePoint_nodeSites S x hs (Finset.mem_coe.2 (by decide))
  have hP := (isStarProjection_vertexTerm S T x).map (ι _)
  have hne : ψ (star (ι _ (vertexTerm S T x)) * ι _ (vertexTerm S T x)) ≠ 0 := by
    rwa [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  obtain ⟨r, b, ⟨Y, hY, b₀, rfl⟩, hd, -, hag⟩ :=
    h 1 _ ⟨_, hb, _, rfl⟩ (hfar _ (by norm_num)) hne
  have hr : r ≤ 35 := by
    by_contra hr
    refine Set.disjoint_left.1 (hd _ (Finset.mem_singleton_self _)) ?_
      (Finset.mem_coe.2 (show ((148, 0, 0) : Point) ∈ distantBox by decide))
    exact ⟨(2, 0, 0), Finset.mem_coe.2 (by decide), by dsimp only; rw [abs_le]; omega,
      by dsimp only; rw [abs_le]; omega, by dsimp only; rw [abs_le]; omega⟩
  obtain ⟨z, hz, hz0⟩ := hsplit Y (fun s hs => hnear r (by omega) s (hY s hs)) b₀
  refine hz ((hag 40 (fun R' hR' => by rw [Finset.mem_singleton.1 hR']; exact hfar _ (by norm_num))
    (ι Λ z) ⟨Λ, fun s hs => ?_, z, rfl⟩).trans ?_)
  · rw [hΛ, Finset.mem_Icc] at hs
    rw [basePoint_eq_sitePoint]
    simp only [Prod.le_def] at hs
    refine ⟨(max (-2) (min 2 (sitePoint s).1), max (-2) (min 2 (sitePoint s).2.1),
      min 4 (sitePoint s).2.2), ?_, ?_, ?_, ?_⟩
    · simp only [originBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def]
      omega
    all_goals (dsimp only; rw [abs_le]; omega)
  · rw [transform_transform hne]
    simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    rw [show ι Λ z * (ι Y b₀ * ι _ (vertexTerm S T x)) = 0 from hz0, mul_zero, map_zero, smul_zero]

include S in
/-- A maximally mixed state is such a state. -/
theorem exists_not_isUnsplittable :
    ∃ ψ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ψ ∧ ¬ IsUnsplittable T hι originBox distantBox ψ ∧
      ∀ ℓ L ω, ¬ IsElementaryPair S T B hι ℓ L originBox distantBox ω ψ := by
  obtain ⟨Λ, hΛ⟩ := exists_sitesOver (Finset.Icc ((-42, -42, 0) : Point) (42, 42, 44))
  have hsub : nodeSites S (firstNode (0, 0, 0)) ⊆ Λ := fun s hs => by
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S _ hs
    simp only [firstNode, abs_le] at h₁ h₂ h₃
    simp only [hΛ, Finset.mem_Icc, Prod.le_def]
    omega
  obtain ⟨ψ, hψ, hψa, hsplit⟩ := exists_split_state S T hι (0, 0, 0) hsub
  exact ⟨ψ, hψ, not_isUnsplittable_of_split S T B ι hι hΛ hψa hsplit⟩

end spoiled

/-! ### The trivial theory -/

/-- In the trivial theory every local operator is a scalar, so every state is unsplittable. -/
theorem isUnsplittable_trivial {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.trivial) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim FusionTheory.trivial) ι)
    {ψ : A →ₗ[ℂ] ℂ} (hψ : CStarAlgebra.IsState ψ) (R R' : Finset Point) :
    IsUnsplittable FusionTheory.trivial hι R R' ψ := by
  rintro r a ⟨X, -, a₀, rfl⟩ hd hne
  obtain ⟨c, rfl⟩ := exists_smul_one_trivial a₀
  have hR : transform ψ (ι X (c • 1)) = ψ := by
    refine LinearMap.ext fun x => ?_
    simp only [map_smul, map_one, star_smul, star_one, smul_mul_smul_comm, smul_eq_mul,
      hψ.apply_one, mul_one] at hne
    simp only [transform, map_smul, map_one, star_smul, star_one, one_mul,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, smul_eq_mul,
      hψ.apply_one]
    rw [mul_comm] at hne
    field_simp
    rw [mul_div_cancel_left₀ _ hne]
  rw [hR]
  exact carriesTo_refl _ ι hι hψ fun R₁ hR₁ => by
    rw [Finset.mem_singleton.1 hR₁]
    exact hd.mono_left (nbhd_mono (by omega))

/-- A state with infinitely many vertices at value zero has infinite energy. -/
theorem energy_eq_top_of_infinite {ω : A →ₗ[ℂ] ℂ} {a : A}
    (ha : ω (star a * a) ≠ 0)
    (h : {x : Node | ω (star a * (ι _ (vertexTerm S T x) * a)) = 0}.Infinite) :
    energy S T B hι (transform ω a) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun b => ?_
  obtain ⟨F, hF, hcard⟩ := h.exists_subset_card_eq ⌈b⌉₊
  refine le_trans ?_ (ENNReal.sum_le_tsum (F.map ⟨Sum.inl, Sum.inl_injective⟩))
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, hamiltonianTerms, Sum.elim_inl]
  have h1 : transform ω a 1 = 1 := by
    simp [transform, inv_mul_cancel₀ ha]
  have hz : ∀ x ∈ F, transform ω a (1 - ι _ (vertexTerm S T x)) = 1 := fun x hx => by
    rw [map_sub, h1]
    simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_eq_mul]
    rw [show ω (star a * (ι _ (vertexTerm S T x) * a)) = 0 from hF hx, mul_zero, sub_zero]
  rw [Finset.sum_congr rfl fun x hx => by rw [hz x hx]]
  simpa [hcard] using (ENNReal.coe_le_coe.2 (Nat.le_ceil b : b ≤ ⌈b⌉₊))

/-- A deconfined type is made by strings of finite energy with partners arbitrarily far. -/
theorem exists_finite_energy_of_isDeconfined {R R' : Finset Point} {ω ψ : A →ₗ[ℂ] ℂ}
    (h : IsDeconfined S T B hι ℓ R R' ω ψ) (L : ℕ) :
    ∃ (R'' : Finset Point) (w : ℕ) (γ : List Point) (W : A),
      IsStringState S T B hι ℓ w γ R R'' ω (transform ω W) W ∧
      Disjoint (nbhd R L) (R'' : Set Point) ∧ energy S T B hι (transform ω W) ≠ ⊤ := by
  obtain ⟨w, e, h⟩ := h
  obtain ⟨R'', γ, W, hd, -, hW, hle, -⟩ := h L
  exact ⟨R'', w, γ, W, hW, hd, ne_top_of_le_ne_top ENNReal.coe_ne_top hle⟩

/-- The trivial type is deconfined at any region, in the bulk as well as at the boundary. -/
theorem isDeconfined_vacuum {ω : A →ₗ[ℂ] ℂ} (hω : IsFrustrationFree S T B hι ω) (hℓ : 2 ≤ ℓ)
    {R R' : Finset Point} (hR : R.Nonempty) (hR' : Disjoint (nbhd R 8) (R' : Set Point)) :
    IsDeconfined S T B hι ℓ R R' ω ω := by
  classical
  obtain ⟨p, hp⟩ := hR
  obtain ⟨D, hD⟩ := (R.image fun q => (q.1 - p.1).natAbs).bddAbove
  refine ⟨0, 0, fun L => ?_⟩
  let N : ℕ := 2 * D + L + 2 * ℓ + 9
  let shift : Point → Point := fun q => (q.1 + N, q.2)
  have hshift : Function.Injective shift := fun a b h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (add_right_cancel h₁) h₂
  have hfar : ∀ q ∈ R, ∀ q' ∈ R, L + 2 * ℓ + 8 < |q'.1 + (N : ℤ) - q.1| := fun q hq q' hq' => by
    have h₁ : (q.1 - p.1).natAbs ≤ D := hD (Finset.mem_image_of_mem _ hq)
    have h₂ : (q'.1 - p.1).natAbs ≤ D := hD (Finset.mem_image_of_mem _ hq')
    rw [lt_abs]
    omega
  have hdis : ∀ r : ℕ, r ≤ L + 2 * ℓ + 8 →
      Disjoint (nbhd R r) (R.image shift : Set Point) := fun r hr => by
    refine Set.disjoint_left.2 fun x ⟨q, hq, h₁, _⟩ hx => ?_
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    have := hfar q hq q' hq'
    simp only [shift] at h₁
    omega
  have hdis' : Disjoint (nbhd (R.image shift : Set Point) (2 * ℓ)) (R : Set Point) := by
    refine Set.disjoint_left.2 fun q ⟨x, hx, h₁, _⟩ hq => ?_
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    have := hfar q hq q' hq'
    simp only [shift, abs_sub_comm q.1] at h₁
    omega
  have hsep : ∀ R₁ ∈ ({R, R.image shift} : Finset (Finset Point)),
      ∀ R₂ ∈ ({R, R.image shift} : Finset (Finset Point)),
        R₁ ≠ R₂ → Disjoint (nbhd R₁ (2 * ℓ)) (R₂ : Set Point) := by
    intro R₁ h₁ R₂ h₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    exacts [absurd rfl hne, hdis _ (by omega), hdis', absurd rfl hne]
  refine ⟨R.image shift, (List.range (N + 1)).map fun i : ℕ => (p.1 + i, p.2), 1, ?_⟩
  simp only [transform_one hω.1]
  refine ⟨hdis L (by omega), ⟨(N, 0), Finset.image_congr fun q _ => by simp [shift, translate]⟩,
    isStringState_one S T B ι hι hω hℓ 0 ⟨by simp, ?_⟩ ⟨p, by simp [List.head?_range], hp⟩
      ⟨shift p, by simp [shift, List.getLast?_range], Finset.mem_image_of_mem _ hp⟩ hsep,
    by simp [(apply_term_of_isFrustrationFree S T B ι hι hω).2],
    carriesTo_refl T ι hι hω.1 fun R₁ hR₁ => ?_⟩
  · rw [List.isChain_map]
    refine (List.isChain_range_succ _ N).2 fun i _ => ?_
    simp
  · rcases Finset.mem_insert.1 hR₁ with rfl | hR₁
    · exact hR'
    · rw [Finset.mem_singleton.1 hR₁]
      exact hdis 8 (by omega)

/-- Nothing is deconfined with itself as partner: the type is read away from the partner. -/
theorem not_isDeconfined_self {R : Finset Point} (hR : R.Nonempty) (ω ψ : A →ₗ[ℂ] ℂ) :
    ¬ IsDeconfined S T B hι ℓ R R ω ψ := by
  rintro ⟨w, e, h⟩
  obtain ⟨R'', γ, W, -, -, -, -, hc⟩ := h 0
  exact not_carriesTo_of_mem T ι hι hR (Finset.mem_insert_self _ _) ψ _ hc

/-! ### Strings over a ground state -/

section overGroundState

variable [∀ a b c, Subsingleton (T.V a b c)] [Nontrivial (Σ a b c, T.V a b c)]

include hι

omit [∀ a b c, Subsingleton (T.V a b c)] [Nontrivial (Σ a b c, T.V a b c)] in
/-- Spoiling one node in each of two regions makes an excitation of a ground state. -/
theorem isExcitation_spoiled_pair {ω : A →ₗ[ℂ] ℂ} (hω : IsFrustrationFree S T B hι ω)
    (hℓ : 2 ≤ ℓ) {p q : Point} (hpq : 2 < |p.1 - q.1|) {R R' : Finset Point}
    (hsep : ∀ R₁ ∈ ({R, R'} : Finset (Finset Point)), ∀ R₂ ∈ ({R, R'} : Finset (Finset Point)),
      R₁ ≠ R₂ → Disjoint (nbhd R₁ (2 * ℓ)) (R₂ : Set Point))
    (hp : nbhd {p} 1 ⊆ R) (hq : nbhd {q} 1 ⊆ R')
    {u : VolumeOp (localDim T) (nodeSites S (firstNode p))}
    (hu : u ∈ unitary (VolumeOp (localDim T) (nodeSites S (firstNode p))))
    {v : VolumeOp (localDim T) (nodeSites S (firstNode q))}
    (hv : v ∈ unitary (VolumeOp (localDim T) (nodeSites S (firstNode q)))) :
    IsExcitation S T B hι ℓ ω (transform ω (ι _ u * ι _ v)) {R, R'} := by
  have hd := disjoint_nodeSites S (firstNode p) (firstNode q) (by simpa [firstNode] using hpq)
  have hU : ι _ u ∈ unitary A := apply_mem_unitary T hu
  have hV : ι _ v ∈ unitary A := apply_mem_unitary T hv
  obtain ⟨hval, hψ⟩ := transform_unitary hω.1 (mul_mem hU hV)
  refine ⟨hω, hψ, hℓ, hsep, ?_⟩
  rintro a hab _ ⟨X, hX, c, rfl⟩
  have hXp : Disjoint X (nodeSites S (firstNode p)) := Finset.disjoint_left.2 fun s hs hs' =>
    Set.disjoint_left.1 (hab R (by simp)) (hX s hs) (hp (basePoint_nodeSites S _ hs' rfl))
  have hXq : Disjoint X (nodeSites S (firstNode q)) := Finset.disjoint_left.2 fun s hs hs' =>
    Set.disjoint_left.1 (hab R' (by simp)) (hX s hs) (hq (basePoint_nodeSites S _ hs' rfl))
  rw [hval, mul_assoc, ((hι.commute_apply hXp c u).mul_right (hι.commute_apply hXq c v)).eq,
    ← mul_assoc, (mul_mem hU hV).1, one_mul]

/-- Over a ground state the pair made by two unitaries at the ends of an axis is an excitation,
a string state of width one and deconfined: the unitary at the far end can be put at any
distance, and only boundedly many terms notice the two. -/
theorem exists_isDeconfined {ω : A →ₗ[ℂ] ℂ} (hω : IsFrustrationFree S T B hι ω) (hℓ : 2 ≤ ℓ)
    (hℓ' : ℓ ≤ 70) :
    ∃ (ψ : A →ₗ[ℂ] ℂ) (W : A), IsExcitation S T B hι ℓ ω ψ {originBox, distantBox} ∧
      IsStringState S T B hι ℓ 1 axisPath originBox distantBox ω ψ W ∧
      IsDeconfined S T B hι ℓ originBox distantBox ω ψ ∧ 2 ≤ energy S T B hι ψ := by
  classical
  choose u hu hu0 using exists_unitary_mul_vertexTerm_eq_zero S T
  have h0 : ∀ p, ω (ι _ (star (u p) * vertexTerm S T (firstNode p) * u p)) = 0 := fun p => by
    rw [← (hω.1.apply_compress ((isStarProjection_vertexTerm S T _).map (ι _))
      (hω.2 (Sum.inl (firstNode p))) _).1, ← map_mul, hu0, map_zero, map_zero]
  let o : Point := (0, 0, 0)
  let U : Point → A := fun p => ι _ (u p)
  have hU : ∀ p, U p ∈ unitary A := fun p => apply_mem_unitary T (hu p)
  let far : ℕ → Point := fun L => ((150 + L : ℕ), 0, 0)
  let box : ℕ → Finset Point := fun L =>
    Finset.Icc ((148 + L : ℕ), -2, 0) ((152 + L : ℕ), 2, 4)
  have hbox : ∀ L, nbhd {far L} 1 ⊆ box L := by
    rintro L q ⟨_, rfl, h₁, h₂, h₃⟩
    simp only [far, abs_le] at h₁ h₂ h₃
    simp only [box, Finset.coe_Icc, Set.mem_Icc, Prod.le_def]
    omega
  have ho : nbhd {o} 1 ⊆ originBox := by
    rintro q ⟨_, rfl, h₁, h₂, h₃⟩
    simp only [o, abs_le] at h₁ h₂ h₃
    simp only [originBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def]
    omega
  have hsep : ∀ L, 2 < |o.1 - (far L).1| := fun L => by
    simp only [o, far, lt_abs]
    omega
  have hboxes : ∀ L, ∀ R₁ ∈ ({originBox, box L} : Finset (Finset Point)),
      ∀ R₂ ∈ ({originBox, box L} : Finset (Finset Point)),
        R₁ ≠ R₂ → Disjoint (nbhd R₁ (2 * ℓ)) (R₂ : Set Point) := by
    intro L R₁ h₁ R₂ h₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    refine Set.disjoint_left.2 fun q ⟨p, hp, k₁, _⟩ hq => ?_
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (simp only [originBox, box, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le] at hp hq k₁
         omega)
  have hex : ∀ L, IsExcitation S T B hι ℓ ω (transform ω (U o * U (far L))) {originBox, box L} :=
    fun L => isExcitation_spoiled_pair S T B ι hι hω hℓ (hsep L) (hboxes L) ho (hbox L) (hu _)
      (hu _)
  -- strings of width one
  have hstring : ∀ L, IsStringState S T B hι ℓ 1
      ((List.range (151 + L)).map fun i : ℕ => ((i : ℤ), 0, 0)) originBox (box L) ω
      (transform ω (U o * U (far L))) (U o * U (far L)) := by
    intro L
    refine ⟨⟨⟨by simp, ?_⟩, ⟨(0, 0, 0), ?_, by decide⟩, ⟨far L, ?_, hbox L (subset_nbhd _ _ rfl)⟩,
      nodeSites S (firstNode o) ∪ nodeSites S (firstNode (far L)), fun s hs => ?_,
      includeOp Finset.subset_union_left (u o) * includeOp Finset.subset_union_right (u (far L)),
      ?_⟩, fun k hk hk' => (commute_node_operator S T B ι hι _ (u o) ?_ k hk).mul_left
        (commute_node_operator S T B ι hι _ (u (far L)) ?_ k hk'),
      by rw [(mul_mem (hU o) (hU _)).1, hω.1.apply_one]; exact one_ne_zero, rfl, hex L⟩
    · rw [List.isChain_map, show 151 + L = (150 + L) + 1 by omega]
      refine (List.isChain_range_succ _ _).2 fun i _ => ?_
      simp
    · simp [List.head?_range]
    · simp [far, List.getLast?_range]
    · rcases Finset.mem_union.1 hs with hs | hs
      · exact basePoint_nodeSites S _ hs (List.mem_map.2 ⟨0, by simp, rfl⟩)
      · exact basePoint_nodeSites S _ hs (List.mem_map.2 ⟨150 + L, by simp, rfl⟩)
    · rw [map_mul, hι.apply_includeOp, hι.apply_includeOp]
    · exact nbhd_two_subset_boxes.1
    · rintro q ⟨_, rfl, h₁, h₂, h₃⟩
      simp only [far, firstNode, abs_le] at h₁ h₂ h₃
      simp only [box, Finset.coe_Icc, Set.mem_Icc, Prod.le_def]
      omega
  -- boundedly many terms notice the two unitaries
  obtain ⟨C, hC0, hC⟩ := exists_norm_plaquetteTerm_le S T B
  have henergy : ∀ L, energy S T B hι (transform ω (U o * U (far L))) ≤
      ENNReal.ofReal (1000 * 2 + 2058 * (1 + C)) := by
    intro L
    obtain ⟨hval, hψ⟩ := transform_unitary hω.1 (mul_mem (hU o) (hU (far L)))
    obtain ⟨N₁, Q₁, hN₁, hQ₁, hN₁', hQ₁'⟩ := exists_nearby_terms S (firstNode o)
    obtain ⟨N₂, Q₂, hN₂, hQ₂, hN₂', hQ₂'⟩ := exists_nearby_terms S (firstNode (far L))
    have hone : ∀ (X : Finset Site) (t : VolumeOp (localDim T) X), ω (ι X t) = 1 →
        Disjoint (nodeSites S (firstNode o)) X → Disjoint (nodeSites S (firstNode (far L))) X →
        transform ω (U o * U (far L)) (ι X t) = 1 := fun X t ht h₁ h₂ => by
      rw [hval, mul_assoc, ((hι.commute_apply h₁.symm t (u o)).mul_right
        (hι.commute_apply h₂.symm t (u (far L)))).eq, ← mul_assoc, (mul_mem (hU o) (hU _)).1,
        one_mul, ht]
    rw [energy_eq_sum S T B ι hι hψ.apply_one (N := N₁ ∪ N₂) (Q := Q₁ ∪ Q₂)
      (fun x hx => hone _ _ (hω.2 (Sum.inl x))
        (hN₁' x fun h => hx (Finset.mem_union_left _ h))
        (hN₂' x fun h => hx (Finset.mem_union_right _ h)))
      (fun P hP => hone _ _ (hω.2 (Sum.inr P))
        (hQ₁' P fun h => hP (Finset.mem_union_left _ h))
        (hQ₂' P fun h => hP (Finset.mem_union_right _ h)))]
    have hle : ∀ (X : Finset Site) (t : VolumeOp (localDim T) X) (c : ℝ), ‖t‖ ≤ c →
        ENNReal.ofReal (1 - (transform ω (U o * U (far L)) (ι X t)).re) ≤
          ENNReal.ofReal (1 + c) := fun X t c hc => ENNReal.ofReal_le_ofReal <| by
      have h₁ := (Complex.abs_re_le_norm _).trans ((hψ.norm_apply_le (ι X t)).trans
        (le_of_eq (hι.norm_apply X t)))
      have := (abs_le.1 h₁).1
      linarith
    refine (add_le_add (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (1 + 1)) fun x _ => hle _ _ 1
        (isStarProjection_vertexTerm S T x).norm_le)
      (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (1 + C)) fun P _ => hle _ _ C (hC P))).trans ?_
    have h₁ : ((N₁ ∪ N₂).card : ℝ) ≤ 1000 := by
      exact_mod_cast (Finset.card_union_le _ _).trans (by omega)
    have h₂ : ((Q₁ ∪ Q₂).card : ℝ) ≤ 2058 := by
      exact_mod_cast (Finset.card_union_le _ _).trans (by omega)
    rw [nsmul_eq_mul, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul h₁ (by norm_num) (by norm_num)
      (by norm_num)) (mul_le_mul_of_nonneg_right h₂ (by positivity)))
  have hdist : box 0 = distantBox := by simp [box, distantBox]
  have hlow : 2 ≤ energy S T B hι (transform ω (U o * U (far 0))) := by
    obtain ⟨hval, hψ⟩ := transform_unitary hω.1 (mul_mem (hU o) (hU (far 0)))
    have hd := disjoint_nodeSites S (firstNode o) (firstNode (far 0))
      (by simpa [firstNode] using hsep 0)
    refine le_of_eq_of_le ?_ (ENNReal.sum_le_tsum {Sum.inl (firstNode o),
      Sum.inl (firstNode (far 0))})
    rw [Finset.sum_pair (by simp [o, far, firstNode]), map_sub, map_sub, hψ.apply_one]
    simp only [hamiltonianTerms, Sum.elim_inl]
    rw [hval, hval, star_mul_mul_mul_of_commute (hU _) (by
        rw [← map_star, ← map_mul, ← map_mul]
        exact (hι.commute_apply hd.symm _ _)),
      (hι.commute_apply hd (u o) (u (far 0))).eq,
      star_mul_mul_mul_of_commute (hU _) (by
        rw [← map_star, ← map_mul, ← map_mul]
        exact (hι.commute_apply hd _ _)),
      ← map_star, ← map_mul, ← map_mul, h0, ← map_star, ← map_mul, ← map_mul, h0]
    simp [one_add_one_eq_two]
  refine ⟨transform ω (U o * U (far 0)), _, hdist ▸ hex 0, hdist ▸ hstring 0,
    ⟨1, (1000 * 2 + 2058 * (1 + C)).toNNReal, fun L => ⟨box L, _, U o * U (far L), ?_, ?_,
      hstring L, henergy L, 0, 1, isSupportedIn_one T ι _, ?_, ?_,
      fun r hr y ⟨X, hX, b, hy⟩ => ?_⟩⟩, hlow⟩
  · refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
    simp only [originBox, box, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le] at hp hq h₁
    omega
  · exact exists_translate_originBox L
  · intro R' hR'
    refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR'
    rcases hR' with rfl | rfl <;>
      simp only [originBox, distantBox, box, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le]
        at hp hq h₁ <;>
      omega
  · simp [(transform_unitary hω.1 (mul_mem (hU o) (hU (far 0)))).2.apply_one]
  · have hψ := transform_unitary hω.1 (mul_mem (hU o) (hU (far 0)))
    have hψ' := transform_unitary hω.1 (mul_mem (hU o) (hU (far L)))
    rw [transform_one hψ.2, hψ'.1, hψ.1, ← hy]
    -- near the origin box both states only feel the unitary there
    have key : ∀ K, box K ∈ ({distantBox, box L} : Finset (Finset Point)) →
        ω (star (U o * U (far K)) * ι X b * (U o * U (far K))) =
          ω (star (U o) * ι X b * U o) := fun K hK => by
      have hdis : Disjoint (nodeSites S (firstNode (far K))) X :=
        Finset.disjoint_left.2 fun s hs hs' => by
          refine Set.disjoint_left.1 (hr _ hK) ?_
            (Finset.mem_coe.2 (hbox K (subset_nbhd _ _ rfl)))
          obtain ⟨p, hp, h₁, h₂, h₃⟩ := hX s hs'
          obtain ⟨_, rfl, k₁, k₂, k₃⟩ := basePoint_nodeSites S _ hs (R := {far K}) rfl
          simp only [abs_le] at h₁ h₂ h₃ k₁ k₂ k₃
          exact ⟨p, hp, abs_le.2 (by omega), abs_le.2 (by omega), abs_le.2 (by omega)⟩
      refine congrArg ω (star_mul_mul_mul_of_commute (hU _) ?_)
      have h₁ : Commute (U (far K)) (U o) :=
        hι.commute_apply (disjoint_nodeSites S _ _ (by
          simpa [firstNode, abs_sub_comm] using hsep K)) _ _
      have h₂ : Commute (U (far K)) (star (U o)) := by
        rw [show star (U o) = ι _ (star (u o)) from (map_star _ _).symm]
        exact hι.commute_apply (disjoint_nodeSites S _ _ (by
          simpa [firstNode, abs_sub_comm] using hsep K)) _ _
      exact (h₂.mul_right (hι.commute_apply hdis (u (far K)) b)).mul_right h₁
    rw [key L (by simp), key 0 (by simp [hdist])]

end overGroundState

end general

/-! ### Models with ground states -/

/-- The toric code on the half space has a ground state. A unitary at a node makes of it an
excitation that costs energy, and a pair of them a deconfined string state. -/
theorem exists_toric_excitations {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site,
      VolumeOp (localDim (LatticeConjectures.SignModel.signTheory false)) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim (LatticeConjectures.SignModel.signTheory false)) ι) :
    ∃ ω ψ ψ' : A →ₗ[ℂ] ℂ, ∃ W : A,
      IsFrustrationFree exampleLattice _ (LatticeConjectures.SignModel.signBraiding false) hι ω ∧
      IsExcitation exampleLattice _ (LatticeConjectures.SignModel.signBraiding false) hι 2 ω ψ
        {originBox} ∧
      ¬ IsViolatedIn exampleLattice _ (LatticeConjectures.SignModel.signBraiding false) hι
        originBox ω ∧
      1 ≤ energy exampleLattice _ (LatticeConjectures.SignModel.signBraiding false) hι ψ ∧
      IsStringState exampleLattice _ (LatticeConjectures.SignModel.signBraiding false) hι 2 1
        axisPath originBox distantBox ω ψ' W ∧
      IsDeconfined exampleLattice _ (LatticeConjectures.SignModel.signBraiding false) hι 2
        originBox distantBox ω ψ' := by
  have : ∀ a b c, Subsingleton ((LatticeConjectures.SignModel.signTheory false).V a b c) :=
    fun a b c => inferInstanceAs (Subsingleton (PLift (a * b = c)))
  have : Nontrivial (Σ a b c, (LatticeConjectures.SignModel.signTheory false).V a b c) :=
    ⟨⟨1, 1, 1, (LatticeConjectures.SignModel.signTheory false).unitL 1⟩,
      ⟨-1, 1, -1, (LatticeConjectures.SignModel.signTheory false).unitL (-1)⟩, fun h =>
        absurd (congrArg Sigma.fst h) (show (1 : ℤˣ) ≠ -1 by decide)⟩
  obtain ⟨ω, hω, hA, hP⟩ := exists_toric_groundState hι
  have hff : IsFrustrationFree exampleLattice _
      (LatticeConjectures.SignModel.signBraiding false) hι ω :=
    ⟨hω, fun k => by rcases k with x | P; exacts [hA x, hP P]⟩
  obtain ⟨ψ, hψ, -, -, he, -⟩ := exists_excitation _ _ _ _ hι hff (R := originBox)
    ((nbhd_mono one_le_two).trans nbhd_two_subset_boxes.1)
  obtain ⟨ψ', W, -, hs, hd, -⟩ :=
    exists_isDeconfined _ _ _ _ hι hff (ℓ := 2) le_rfl (by norm_num)
  exact ⟨ω, ψ, ψ', W, hff, hψ 2 le_rfl,
    (not_isViolatedIn_of_isExcitation _ _ _ _ hι
      (isExcitation_self _ _ _ _ hι hff (ℓ := 2) le_rfl (Rs := ∅) (by simp)) (by simp)).2, he, hs, hd⟩

/-- The plaquette terms of the toric code are the averages over flipping the labels round their
squares, on configurations closed at every node. -/
theorem exists_hamiltonianTerms_toric {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site,
      VolumeOp (localDim (LatticeConjectures.SignModel.signTheory false)) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim (LatticeConjectures.SignModel.signTheory false)) ι)
    (P : Plaquette) {Λ : Finset Site} (hΛ : plaquetteSites exampleLattice P ⊆ Λ) :
    ∃ t : VolumeOp (localDim (LatticeConjectures.SignModel.signTheory false)) Λ,
      hamiltonianTerms exampleLattice _ (LatticeConjectures.SignModel.signBraiding false) hι
          (Sum.inr P) = ι Λ t ∧
        ∀ lab : Edge → ℤˣ, (∀ x, IsClosedAt lab x) → ∀ a, opMatrix t a (toricConfig lab Λ) =
          2⁻¹ * ∑ s : ℤˣ, if a = toricConfig (lab * loopFlip P s) Λ then 1 else 0 :=
  ⟨_, (hι.apply_includeOp hΛ _).symm,
    fun lab hlab a => includeOp_plaquetteTerm_toric_apply Λ P hΛ lab hlab a⟩

/-- The terms of the toric code are commuting projections, those of two squares included. -/
theorem commute_hamiltonianTerms_toric {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site,
      VolumeOp (localDim (LatticeConjectures.SignModel.signTheory false)) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim (LatticeConjectures.SignModel.signTheory false)) ι)
    (k k' : TermIndex) :
    Commute
      (hamiltonianTerms exampleLattice _ (LatticeConjectures.SignModel.signBraiding false) hι k)
      (hamiltonianTerms exampleLattice _
        (LatticeConjectures.SignModel.signBraiding false) hι k') := by
  rcases k with x | P
  · exact (isStarProjection_and_commute_vertex _ _ _ ι hι x).2 k'
  rcases k' with y | Q
  · exact ((isStarProjection_and_commute_vertex _ _ _ ι hι y).2 (Sum.inr P)).symm
  have hP : plaquetteSites exampleLattice P ⊆
      plaquetteSites exampleLattice P ∪ plaquetteSites exampleLattice Q := Finset.subset_union_left
  have hQ : plaquetteSites exampleLattice Q ⊆
      plaquetteSites exampleLattice P ∪ plaquetteSites exampleLattice Q := Finset.subset_union_right
  simp only [hamiltonianTerms, Sum.elim_inr]
  rw [← hι.apply_includeOp hP, ← hι.apply_includeOp hQ]
  exact (commute_plaquetteTerm_toric hP hQ).map (ι _)

/-! ### A string of charges in the toric code -/

section toricString

open LatticeConjectures.SignModel

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim (signTheory false)) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι)

/-- The box round the far end of the string that is `L` longer than the axis. -/
noncomputable def farBox (L : ℕ) : Finset Point :=
  Finset.Icc ((148 + L : ℕ), -2, 0) ((152 + L : ℕ), 2, 4)

/-- The points of that string. -/
def farPath (L : ℕ) : List Point := (List.range (151 + L)).map fun i : ℕ => ((i : ℤ), 0, 0)

/-- The string operator on a volume: the product of the label flips along the string. -/
noncomputable def stringFlip (L : ℕ) (U : Finset Site) :
    VolumeOp (localDim (signTheory false)) U :=
  flipOp (pathFlip (150 + L)) U

include hι in
/-- Read in a larger volume a string operator is the same. -/
theorem apply_stringFlip_eq {L : ℕ} {U U' : Finset Site} (h : U ⊆ U')
    (hU : ∀ i : ℕ, i ≤ 150 + L → ∀ s, sitePoint s = ((i : ℤ), 0, 0) → s ∈ U) :
    ι U (stringFlip L U) = ι U' (stringFlip L U') := by
  rw [stringFlip, stringFlip, ← hι.apply_includeOp h, includeOp_flipOp h fun y hy =>
    isTrivialAt_pathFlip fun i hi hp => hy (hU i hi _ hp)]

/-- The string operator is a self-adjoint unitary. -/
theorem stringFlip_mem_unitary {L : ℕ} {Λ : Finset Site} :
    ι Λ (stringFlip L Λ) ∈ unitary A ∧ star (ι Λ (stringFlip L Λ)) = ι Λ (stringFlip L Λ) := by
  obtain ⟨h₁, h₂⟩ := flipOp_involution (Λ := Λ) (pathFlip (150 + L))
  refine ⟨apply_mem_unitary _ ⟨?_, ?_⟩, by rw [← map_star, stringFlip, h₂]⟩ <;>
    rw [stringFlip, h₂, h₁]

variable {ℓ L : ℕ} {Λ : Finset Site}
  (hΛ : ∀ s, s ∈ Λ ↔ sitePoint s ∈ (farPath L).toFinset)

include hΛ

/-- The sites of the string. -/
theorem mem_of_sitePoint_eq {i : ℕ} (hi : i ≤ 150 + L) {s : Site}
    (h : sitePoint s = ((i : ℤ), 0, 0)) : s ∈ Λ :=
  (hΛ s).2 (List.mem_toFinset.2 (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), h.symm⟩))

include hι

/-- Away from the two ends no ball tells the string state from the ground state: the string is
pushed off the ball by loops. -/
theorem apply_stringFlip_conj {ω : A →ₗ[ℂ] ℂ}
    (hω : IsFrustrationFree exampleLattice _ (signBraiding false) hι ω) {x : Point}
    (hx : Disjoint (nbhd {x} ℓ) (originBox : Set Point))
    (hx' : Disjoint (nbhd {x} ℓ) (farBox L : Set Point)) {a : A}
    (ha : IsSupportedIn (signTheory false) ι (nbhd {x} ℓ) a) :
    ω (ι Λ (stringFlip L Λ) * a * ι Λ (stringFlip L Λ)) = ω a := by
  classical
  obtain ⟨X, hX, b, rfl⟩ := ha
  have hin := fun (i : ℕ) hi (s : Site) hs => mem_of_sitePoint_eq hΛ (i := i) hi (s := s) hs
  by_cases hhit : ∃ y ∈ X, ∃ i : ℕ, i ≤ 150 + L ∧ sitePoint y = ((i : ℤ), 0, 0)
  · obtain ⟨y, hy, i, hi, hyi⟩ := hhit
    obtain ⟨p, hp, h₁, h₂, h₃⟩ := hX y hy
    obtain rfl : p = x := hp
    rw [basePoint_eq_sitePoint, hyi] at h₁ h₂ h₃
    simp only [abs_le] at h₁ h₂ h₃
    have hleft : 2 < p.1 - ℓ := by
      by_contra hc
      refine Set.disjoint_left.1 hx
        (show ((min (i : ℤ) 2, 0, 0) : Point) ∈ nbhd {p} ℓ from ⟨p, rfl, ?_, ?_, ?_⟩) ?_
      any_goals (simp only [abs_le]; omega)
      simp only [originBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def]
      omega
    have hright : p.1 + ℓ < (148 + L : ℕ) := by
      by_contra hc
      refine Set.disjoint_left.1 hx'
        (show ((max (i : ℤ) (148 + L : ℕ), 0, 0) : Point) ∈ nbhd {p} ℓ from ⟨p, rfl, ?_, ?_, ?_⟩) ?_
      any_goals (simp only [abs_le]; omega)
      simp only [farBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def]
      omega
    obtain ⟨F, hF⟩ := exists_deformed_path (150 + L) (A := p.1 - ℓ - 1) (B := p.1 + ℓ + 1)
      (h := p.2.1 + ℓ + 1) (by omega) (by omega)
    set U := Λ ∪ X ∪ F.biUnion (plaquetteSites exampleLattice) with hU
    have hΛU : Λ ⊆ U := fun s hs => Finset.mem_union_left _ (Finset.mem_union_left _ hs)
    have hXU : X ⊆ U := fun s hs => Finset.mem_union_left _ (Finset.mem_union_right _ hs)
    set l : Edge → ℤˣ := ∏ P ∈ F, loopFlip P (-1) with hl
    rw [apply_stringFlip_eq hι hΛU hin, ← hι.apply_includeOp hXU b, stringFlip]
    rw [← apply_flipOp_conj hι hω.1 (fun P => hω.2 (Sum.inr P)) F fun P hP s hs =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨P, hP, hs⟩)]
    have hc : Commute (flipOp (pathFlip (150 + L) * l) U) (includeOp hXU b) :=
      commute_flipOp_includeOp hXU (fun z hz => by
        obtain ⟨p', hp', k₁, k₂, k₃⟩ := hX z hz
        obtain rfl : p' = p := hp'
        rw [basePoint_eq_sitePoint] at k₁ k₂
        simp only [abs_le] at k₁ k₂
        exact hF z (by omega) (by omega) (by omega)) b
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
      show flipOp l U * (flipOp (pathFlip (150 + L)) U * includeOp hXU b *
          flipOp (pathFlip (150 + L)) U) * flipOp l U =
        flipOp l U * flipOp (pathFlip (150 + L)) U * includeOp hXU b *
          (flipOp (pathFlip (150 + L)) U * flipOp l U) by simp only [mul_assoc],
      flipOp_mul, flipOp_mul, mul_comm l, hc.eq, mul_assoc, (flipOp_involution _).1, mul_one]
  · push Not at hhit
    have hc : Commute (ι Λ (stringFlip L Λ)) (ι X b) := by
      rw [apply_stringFlip_eq hι (Finset.subset_union_left (s₂ := X)) hin,
        ← hι.apply_includeOp (Finset.subset_union_right (s₁ := Λ)) b]
      exact (commute_flipOp_includeOp _ (fun z hz => isTrivialAt_pathFlip (hhit z hz)) b).map (ι _)
    obtain ⟨hW, hWs⟩ := stringFlip_mem_unitary (ι := ι) (Λ := Λ) (L := L)
    have h : star (ι Λ (stringFlip L Λ)) * ι Λ (stringFlip L Λ) = 1 := hW.1
    rw [hWs] at h
    rw [hc.eq, mul_assoc, h, mul_one]

/-- The string commutes with every term based outside the boxes round its ends. -/
theorem commute_stringFlip_term (k : TermIndex) (hk : termPoint k ∉ originBox)
    (hk' : termPoint k ∉ farBox L) :
    Commute (ι Λ (stringFlip L Λ))
      (hamiltonianTerms exampleLattice _ (signBraiding false) hι k) := by
  classical
  have hin := fun (i : ℕ) hi (s : Site) hs => mem_of_sitePoint_eq hΛ (i := i) hi (s := s) hs
  rcases k with x | P
  · simp only [hamiltonianTerms, Sum.elim_inl]
    rw [apply_stringFlip_eq hι (Finset.subset_union_left (s₂ := nodeSites exampleLattice x)) hin,
      ← hι.apply_includeOp (Finset.subset_union_right (s₁ := Λ))
        (vertexTerm exampleLattice (signTheory false) x)]
    refine (commute_flipOp_vertexTerm _ ((isClosedAt_pathFlip (by omega) x).2 ⟨?_, ?_⟩)).map (ι _)
    · rintro ⟨h, -⟩
      exact hk (by simp [termPoint, h, originBox, Prod.le_def])
    · rintro ⟨h, -⟩
      exact hk' (by simp [termPoint, h, farBox, Prod.le_def])
  · simp only [hamiltonianTerms, Sum.elim_inr]
    rw [apply_stringFlip_eq hι
        (Finset.subset_union_left (s₂ := plaquetteSites exampleLattice P)) hin,
      ← hι.apply_includeOp (Finset.subset_union_right (s₁ := Λ))
        (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)]
    refine (commute_flipOp_plaquetteTerm _ fun i => ?_).map (ι _)
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_plaquetteSites exampleLattice P
      (nodeSites_visit_subset P i (Finset.mem_insert_self _ _))
    simp only [sitePoint, abs_le] at h₁ h₂ h₃
    refine (isClosedAt_pathFlip (by omega) _).2 ⟨?_, ?_⟩
    · rintro ⟨h, -⟩
      rw [h] at h₁ h₂ h₃
      simp only at h₁ h₂ h₃
      refine hk ?_
      simp only [termPoint, Sum.elim_inr, originBox, Finset.mem_Icc, Prod.le_def]
      omega
    · rintro ⟨h, -⟩
      rw [h] at h₁ h₂ h₃
      simp only at h₁ h₂ h₃
      refine hk' ?_
      simp only [termPoint, Sum.elim_inr, farBox, Finset.mem_Icc, Prod.le_def]
      omega

/-- Over a ground state it makes a string state that violates a vertex at each end. -/
theorem isStringState_stringFlip {ω : A →ₗ[ℂ] ℂ}
    (hω : IsFrustrationFree exampleLattice _ (signBraiding false) hι ω) (hℓ : 2 ≤ ℓ)
    (hℓ' : ℓ ≤ 70) :
    IsStringState exampleLattice _ (signBraiding false) hι ℓ 0 (farPath L) originBox (farBox L) ω
        (transform ω (ι Λ (stringFlip L Λ))) (ι Λ (stringFlip L Λ)) ∧
      IsViolatedIn exampleLattice _ (signBraiding false) hι originBox
        (transform ω (ι Λ (stringFlip L Λ))) ∧
      IsViolatedIn exampleLattice _ (signBraiding false) hι (farBox L)
        (transform ω (ι Λ (stringFlip L Λ))) ∧
      transform ω (ι Λ (stringFlip L Λ))
        (ι _ (vertexTerm exampleLattice _ ⟨(0, 0, 0), ⟨1, Nat.one_lt_succ_succ 1⟩⟩)) = 0 := by
  classical
  have hin := fun (i : ℕ) hi (s : Site) hs => mem_of_sitePoint_eq hΛ (i := i) hi (s := s) hs
  obtain ⟨hW, hWs⟩ := stringFlip_mem_unitary (ι := ι) (Λ := Λ) (L := L)
  obtain ⟨hval, hψ⟩ := transform_unitary hω.1 hW
  have hzero : ∀ x : Node, ¬ IsClosedAt (pathFlip (150 + L)) x →
      transform ω (ι Λ (stringFlip L Λ)) (ι _ (vertexTerm exampleLattice _ x)) = 0 := by
    intro x hx
    have hA : Finset.biUnion {x} (nodeSites exampleLattice) = nodeSites exampleLattice x := by simp
    rw [hval, hWs, apply_stringFlip_eq hι
        (Finset.subset_union_left (s₂ := nodeSites exampleLattice x)) hin,
      ← (hω.1.apply_compress ((isStarProjection_vertexTerm _ _ x).map (ι _))
        (hω.2 (Sum.inl x)) _).2,
      ← hι.apply_includeOp (Finset.subset_union_right (s₁ := Λ))
        (vertexTerm exampleLattice (signTheory false) x),
      ← map_mul, ← map_mul, ← map_mul, stringFlip, flipOp_vertexTerm_flipOp _ hx, map_zero,
      map_zero]
  refine ⟨⟨⟨⟨by simp [farPath], ?_⟩, ⟨(0, 0, 0), ?_, ?_⟩, ⟨((150 + L : ℕ), 0, 0), ?_, ?_⟩,
      Λ, fun s hs => ?_, _, rfl⟩, fun k hk hk' => ?_, ?_, rfl, hω, hψ, hℓ, ?_, ?_⟩,
    isViolatedIn_of_apply_eq_zero _ _ _ ι hι (k := Sum.inl ⟨(0, 0, 0), ⟨1, Nat.one_lt_succ_succ 1⟩⟩)
      (by simp [termPoint, originBox, Prod.le_def])
      (hzero _ fun h => ((isClosedAt_pathFlip (by omega) _).1 h).1 ⟨rfl, rfl⟩),
    isViolatedIn_of_apply_eq_zero _ _ _ ι hι
      (k := Sum.inl ⟨(((150 + L : ℕ) : ℤ), 0, 0), ⟨0, Nat.succ_pos 2⟩⟩)
      (by simp [termPoint, farBox, Prod.le_def])
      (hzero _ fun h => ((isClosedAt_pathFlip (by omega) _).1 h).2 ⟨rfl, rfl⟩),
    hzero _ fun h => ((isClosedAt_pathFlip (by omega) _).1 h).1 ⟨rfl, rfl⟩⟩
  · rw [farPath, List.isChain_map, show 151 + L = (150 + L) + 1 by omega]
    refine (List.isChain_range_succ _ _).2 fun i _ => ?_
    simp
  · simp [farPath, List.head?_range]
  · simp [originBox, Prod.le_def]
  · simp [farPath, List.getLast?_range]
  · simp [farBox, Prod.le_def]
  · rw [basePoint_eq_sitePoint]
    exact subset_nbhd _ _ (List.mem_toFinset.1 ((hΛ s).1 hs))
  · exact commute_stringFlip_term hι hΛ k (fun h => hk (subset_nbhd _ _ h))
      fun h => hk' (subset_nbhd _ _ h)
  · rw [hW.1, hω.1.apply_one]
    exact one_ne_zero
  · intro R hR R' hR' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR hR'
    refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
    rcases hR with rfl | rfl <;> rcases hR' with rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (simp only [originBox, farBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le]
            at hp hq h₁
         omega)
  · intro x hd a ha
    rw [hval, hWs]
    exact apply_stringFlip_conj hι hΛ hω (hd originBox (by simp)) (hd (farBox L) (by simp)) ha

omit hΛ

/-- **A string of charges of the toric code**: it runs along the axis, commutes with the
Hamiltonian but at its ends, violates a vertex at each, and what it makes at the origin is a
deconfined type other than the vacuum, which no operator near the origin makes. -/
theorem exists_toric_string (hℓ : 2 ≤ ℓ) (hℓ' : ℓ ≤ 70) :
    ∃ (ω ψ : A →ₗ[ℂ] ℂ) (W : A),
      IsFrustrationFree exampleLattice _ (signBraiding false) hι ω ∧
      IsStringState exampleLattice _ (signBraiding false) hι ℓ 0 axisPath originBox distantBox
        ω ψ W ∧
      IsViolatedIn exampleLattice _ (signBraiding false) hι originBox ψ ∧
      IsViolatedIn exampleLattice _ (signBraiding false) hι distantBox ψ ∧
      IsDeconfined exampleLattice _ (signBraiding false) hι ℓ originBox distantBox ω ψ ∧
      ψ (ι _ (vertexTerm exampleLattice _ ⟨(0, 0, 0), ⟨1, Nat.one_lt_succ_succ 1⟩⟩)) = 0 ∧
      ¬ CarriesTo (signTheory false) hι originBox {distantBox} ω ψ := by
  classical
  obtain ⟨ω, hω0, hA, hP⟩ := exists_toric_groundState hι
  have hω : IsFrustrationFree exampleLattice _ (signBraiding false) hι ω :=
    ⟨hω0, fun k => by rcases k with x | P; exacts [hA x, hP P]⟩
  choose sites hsites using fun L : ℕ => exists_sitesOver (farPath L).toFinset
  have hin := fun (L i : ℕ) hi (s : Site) hs =>
    mem_of_sitePoint_eq (hsites L) (i := i) hi (s := s) hs
  let W : ℕ → A := fun L => ι (sites L) (stringFlip L (sites L))
  have hbox : farBox 0 = distantBox := by simp [farBox, distantBox]
  have hval : ∀ L x, transform ω (W L) x = ω (W L * x * W L) := fun L x => by
    obtain ⟨hW, hWs⟩ := stringFlip_mem_unitary (ι := ι) (Λ := sites L) (L := L)
    rw [(transform_unitary hω0 hW).1, hWs]
  have hψ : ∀ L, CStarAlgebra.IsState (transform ω (W L)) := fun L =>
    (transform_unitary hω0 (stringFlip_mem_unitary (ι := ι) (Λ := sites L) (L := L)).1).2
  have hstr := fun L => isStringState_stringFlip hι (hsites L) hω hℓ hℓ'
  obtain ⟨E, hE⟩ := exists_energy_le_of_card exampleLattice (signTheory false) (signBraiding false)
    ι hι ℓ (2 * originBox.card)
  have hpath : farPath 0 = axisPath := rfl
  refine ⟨ω, transform ω (W 0), W 0, hω, hpath ▸ hbox ▸ (hstr 0).1, (hstr 0).2.1,
    hbox ▸ (hstr 0).2.2.1, ⟨0, E, fun L => ⟨farBox L, farPath L, W L, ?_, ?_, (hstr L).1, ?_, ?_⟩⟩,
    (hstr 0).2.2.2, ?_⟩
  · refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
    simp only [originBox, farBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le] at hp hq h₁
    omega
  · exact exists_translate_originBox L
  · refine hE ω _ _ (hstr L).1.isExcitation ?_
    have hne : originBox ≠ farBox L := fun h => by
      have hm : ((0, 0, 0) : Point) ∈ farBox L := h ▸ (by decide)
      simp only [farBox, Finset.mem_Icc, Prod.le_def] at hm
      omega
    rw [Finset.sum_pair hne, two_mul]
    refine Nat.add_le_add_left (le_of_eq ?_) _
    simp only [farBox, originBox, Finset.card_Icc_prod, Int.card_Icc, Nat.card_Icc,
      show ((152 + L : ℕ) : ℤ) + 1 - ((148 + L : ℕ) : ℤ) = 2 + 1 - -2 by omega]
  · -- near the origin the strings to both partners look alike
    refine ⟨0, 1, isSupportedIn_one _ ι _, fun R hR => ?_, by simp [(hψ 0).apply_one],
      fun r hr y ⟨X, hX, b, hy⟩ => ?_⟩
    · refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl <;>
        simp only [originBox, distantBox, farBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le]
          at hp hq h₁ <;>
        omega
    rw [transform_one (hψ 0), hval, hval, ← hy]
    set d := pathFlip (150 + 0) * pathFlip (150 + L) with hd
    set U := sites 0 ∪ sites L ∪ X with hU
    have h0 : sites 0 ⊆ U := fun s hs => Finset.mem_union_left _ (Finset.mem_union_left _ hs)
    have hL : sites L ⊆ U := fun s hs => Finset.mem_union_left _ (Finset.mem_union_right _ hs)
    simp only [W]
    rw [apply_stringFlip_eq hι h0 (hin 0), apply_stringFlip_eq hι hL (hin L),
      ← hι.apply_includeOp (Finset.subset_union_right : X ⊆ U) b, stringFlip, stringFlip,
      show pathFlip (150 + L) = pathFlip (150 + 0) * d from funext fun e => by
        simp [hd, ← mul_assoc, Int.units_mul_self]]
    have hc : Commute (flipOp d U) (includeOp (Finset.subset_union_right : X ⊆ U) b) := by
      refine commute_flipOp_includeOp _ (fun z hz => ?_) b
      have hz1 : (sitePoint z).1 < 150 := by
        by_contra hge
        obtain ⟨p, hp, h₁, h₂, h₃⟩ := hX z hz
        rw [basePoint_eq_sitePoint] at h₁ h₂ h₃
        simp only [originBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le] at hp h₁ h₂ h₃
        refine Set.disjoint_left.1 (hr distantBox (by simp))
          (show ((148, 0, 0) : Point) ∈ nbhd (originBox : Set Point) (r + 4) from
            ⟨p, Finset.mem_coe.2 (by simp only [originBox, Finset.mem_Icc, Prod.le_def]; omega),
              ?_, ?_, ?_⟩) (Finset.mem_coe.2 (by decide))
        all_goals (simp only [abs_le]; push_cast; omega)
      have he : ∀ (a : ℤ) (b : ℤ) (c : ℕ), a < 150 →
          (∀ i, d (Sum.inl ((a, b, c), i)) = 1) ∧ ∀ k, d (Sum.inr ⟨(a, b, c), k⟩) = 1 := by
        intro a b c ha
        refine ⟨fun i => ?_, fun k => ?_⟩ <;>
        · simp only [hd, Pi.mul_apply, pathFlip]
          split_ifs <;> simp <;> omega
      rcases z with (⟨⟨a, b, c⟩, i⟩ | ⟨⟨a, b, c⟩, k⟩) | ⟨⟨a, b, c⟩, k⟩
      · exact (he a b c hz1).1 i
      · exact (he a b c hz1).2 k
      · change a < 150 at hz1
        rintro (⟨i, _ | _⟩ | t) -
        · exact (he _ _ _ (by simp only; split_ifs <;> omega)).1 i
        · exact (he a b c hz1).1 i
        · exact (he a b c hz1).2 _
    change ω (ι U _ * ι U _ * ι U _) = ω (ι U _ * ι U _ * ι U _)
    simp only [← map_mul]
    rw [← flipOp_mul (pathFlip (150 + 0)) d]
    have e : flipOp (pathFlip (150 + 0)) U * flipOp d U =
        flipOp d U * flipOp (pathFlip (150 + 0)) U := by
      rw [flipOp_mul, flipOp_mul, mul_comm]
    have e' : ∀ t, flipOp (pathFlip (150 + 0)) U * flipOp d U * t *
        (flipOp (pathFlip (150 + 0)) U * flipOp d U) =
        flipOp (pathFlip (150 + 0)) U * (flipOp d U * t * flipOp d U) *
          flipOp (pathFlip (150 + 0)) U := fun t => by
      nth_rewrite 2 [e]
      simp only [mul_assoc]
    rw [e', hc.eq, mul_assoc (includeOp _ b) (flipOp d U), (flipOp_involution d).1, mul_one]
  -- no operator near the origin makes the charge from the vacuum
  rintro ⟨r, a, ⟨X, hX, b, rfl⟩, hd, hne, hag⟩
  have hr : r ≤ 34 := by
    by_contra hr
    refine Set.disjoint_left.1 (hd _ (Finset.mem_singleton_self _)) ?_
      (Finset.mem_coe.2 (show ((148, 0, 0) : Point) ∈ distantBox by decide))
    exact ⟨(2, 0, 0), Finset.mem_coe.2 (by decide), by dsimp only; rw [abs_le]; omega,
      by dsimp only; rw [abs_le]; omega, by dsimp only; rw [abs_le]; omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset Point, Q = Finset.Icc (-40, -40, 0) (40, 40, 40) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset Node, C = Q.sigma fun _ => Finset.univ := ⟨_, rfl⟩
  obtain ⟨U₀, hU₀⟩ : ∃ U₀, U₀ = C.biUnion (nodeSites exampleLattice) := ⟨_, rfl⟩
  have hsub : ∀ x ∈ C, nodeSites exampleLattice x ⊆ U₀ := fun x hx s hs =>
    hU₀ ▸ Finset.mem_biUnion.2 ⟨x, hx, hs⟩
  have hD : ∀ y, ω (ι U₀ (chargeOp C U₀) * y) = ω y :=
    apply_chargeOp_mul hι hω0 hA C hsub
  have hxX : X ⊆ U₀ ∪ X := Finset.subset_union_right
  have hinner : ∀ z ∈ X, sitePoint z ∈ Q ∧ ∀ d, HalfSpaceLattice.step (sitePoint z) d ∈ Q := by
    intro z hz
    obtain ⟨p, hp, h₁, h₂, h₃⟩ := hX z hz
    rw [basePoint_eq_sitePoint] at h₁ h₂ h₃
    simp only [originBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le] at hp h₁ h₂ h₃
    refine ⟨?_, fun i => ?_⟩ <;>
      simp only [hQ, HalfSpaceLattice.step, Finset.mem_Icc, Prod.le_def] <;>
      (try fin_cases i <;> simp) <;> omega
  have hcomm : Commute (ι U₀ (chargeOp C U₀)) (star (ι X b)) := by
    rw [← map_star, ← hι.apply_includeOp (Finset.subset_union_left : U₀ ⊆ U₀ ∪ X),
      includeOp_chargeOp _ hsub, ← hι.apply_includeOp hxX (star b)]
    exact hC ▸ (commute_chargeOp_includeOp hxX hinner (star b)).map (ι _)
  have key := hag 41 (fun R hR => ?_) (ι U₀ (chargeOp C U₀)) ⟨U₀, fun s hs => ?_, _, rfl⟩
  · have hzero : transform ω (ι X b) (ι U₀ (chargeOp C U₀)) = 1 := by
      simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, smul_eq_mul]
      rw [← mul_assoc, ← hcomm.eq, mul_assoc, hD, inv_mul_cancel₀ hne]
    have hχ : charge C (pathFlip (150 + 0)) = -1 := by
      let x₀ : Node := ⟨(0, 0, 0), ⟨1, Nat.one_lt_succ_succ 1⟩⟩
      rw [charge, Finset.prod_eq_single x₀ (fun x hx hne' => ?_)
        (fun h => absurd (by simp [hC, hQ, x₀, Prod.le_def]) h)]
      · exact (Int.units_eq_one_or _).resolve_left fun h =>
          ((isClosedAt_pathFlip (by omega) x₀).1 h).1 ⟨rfl, rfl⟩
      · refine (isClosedAt_pathFlip (by omega) x).2 ⟨?_, ?_⟩
        · rintro ⟨h, h'⟩
          obtain ⟨p, q⟩ := x
          subst h
          exact hne' (Sigma.ext rfl (heq_of_eq (Fin.ext h')))
        · rintro ⟨h, -⟩
          simp only [hC, hQ, Finset.mem_sigma, Finset.mem_univ, and_true, h, Finset.mem_Icc,
            Prod.le_def] at hx
          omega
    rw [hval, hzero] at key
    have h0 : sites 0 ⊆ U₀ ∪ sites 0 := Finset.subset_union_right
    simp only [W] at key
    rw [apply_stringFlip_eq hι h0 (hin 0),
      ← hι.apply_includeOp (Finset.subset_union_left : U₀ ⊆ U₀ ∪ sites 0),
      includeOp_chargeOp _ hsub, ← map_mul, ← map_mul, stringFlip,
      flipOp_chargeOp_flipOp (fun x hx => (hsub x hx).trans Finset.subset_union_left), hχ,
      map_smul, map_smul, ← includeOp_chargeOp (Finset.subset_union_left : U₀ ⊆ U₀ ∪ sites 0) hsub,
      hι.apply_includeOp, ← mul_one (ι U₀ (chargeOp C U₀)), hD, hω0.apply_one] at key
    norm_num at key
  · rw [Finset.mem_singleton.1 hR]
    refine Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => ?_
    simp only [originBox, distantBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le] at hp hq h₁
    omega
  · obtain ⟨x, hx, hs'⟩ := Finset.mem_biUnion.1 (hU₀ ▸ hs)
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites exampleLattice x hs'
    simp only [hC, hQ, Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_Icc, Prod.le_def,
      abs_le] at hx h₁ h₂ h₃
    rw [basePoint_eq_sitePoint]
    refine ⟨(max (-2) (min 2 (sitePoint s).1), max (-2) (min 2 (sitePoint s).2.1),
      min 4 (sitePoint s).2.2), ?_, ?_, ?_, ?_⟩
    · simp only [originBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def]
      omega
    all_goals (dsimp only; rw [abs_le]; omega)

/-- Local steps alone do not separate the types: over a toric ground state there is an excitation
at the two boxes, the charge or nothing with equal weight, from which one operator at a node of the
first box leads to the vacuum and another to the charge, though no operator near that box leads
from the vacuum to the charge. An equivalence generated by such steps would identify the charge
with the vacuum: simple types have to be asked to lead back. -/
theorem exists_composite_excitation :
    ∃ (ω ψ χ : A →ₗ[ℂ] ℂ) (a b : A),
      IsExcitation exampleLattice _ (signBraiding false) hι 2 ω χ {originBox, distantBox} ∧
      IsExcitation exampleLattice _ (signBraiding false) hι 2 ω ψ {originBox, distantBox} ∧
      IsSupportedIn (signTheory false) ι (nbhd originBox 1) a ∧
      IsSupportedIn (signTheory false) ι (nbhd originBox 1) b ∧
      transform χ a = ω ∧ transform χ b = ψ ∧
      ¬ CarriesTo (signTheory false) hι originBox {distantBox} ω ψ := by
  classical
  obtain ⟨ω, ψ, W, hω, hs, -, -, -, hzero, hn⟩ :=
    exists_toric_string hι le_rfl (by norm_num : 2 ≤ 70)
  obtain ⟨x, hxR, hx⟩ : ∃ x : Node, x.1 ∈ originBox ∧
      ψ (ι _ (vertexTerm exampleLattice (signTheory false) x)) = 0 :=
    ⟨_, by simp [originBox, Prod.le_def], hzero⟩
  set p := ι _ (vertexTerm exampleLattice (signTheory false) x) with hp
  have hproj : IsStarProjection p := (isStarProjection_vertexTerm _ _ x).map (ι _)
  have hψ := hs.isExcitation.isState
  have hω1 : ω p = 1 := hω.2 (Sum.inl x)
  have hq := hproj.one_sub
  have hψq : ψ (1 - p) = 1 := by rw [map_sub, hψ.apply_one, hx, sub_zero]
  have hωq : ω (1 - p) = 0 := by rw [map_sub, hω.1.apply_one, hω1, sub_self]
  have hsum : p + (1 - p) = 1 := add_sub_cancel p 1
  have hψp0 : ∀ y, ψ (p * y) = 0 := fun y => by
    have h := (hψ.apply_compress hq hψq y).1
    rwa [sub_mul, one_mul, map_sub, sub_eq_self] at h
  have hωq0 : ∀ y, ω ((1 - p) * y) = 0 := fun y => by
    rw [sub_mul, one_mul, map_sub, (hω.1.apply_compress hproj hω1 y).1, sub_self]
  let χ : A →ₗ[ℂ] ℂ := (2⁻¹ : ℂ) • (ω + ψ)
  have hsupp : ∀ t : VolumeOp (localDim (signTheory false)) (nodeSites exampleLattice x),
      IsSupportedIn (signTheory false) ι (nbhd originBox 1) (ι _ t) := fun t =>
    ⟨_, fun s hs' => by
      obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites exampleLattice x hs'
      rw [basePoint_eq_sitePoint]
      exact ⟨x.1, Finset.mem_coe.2 hxR, h₁.trans (by norm_num), h₂.trans (by norm_num),
        h₃.trans (by norm_num)⟩, t, rfl⟩
  refine ⟨ω, ψ, χ, p, 1 - p, ⟨hω, ⟨fun y => ?_, ?_⟩, le_rfl, hs.isExcitation.separated, ?_⟩,
    hs.isExcitation, hsupp _, ?_, ?_, ?_, hn⟩
  · simp only [χ, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    exact mul_nonneg (by rw [Complex.nonneg_iff]; norm_num)
      (add_nonneg (hω.1.apply_star_mul_self_nonneg y) (hψ.apply_star_mul_self_nonneg y))
  · simp only [χ, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hω.1.apply_one,
      hψ.apply_one]
    norm_num
  · intro z hz y hy
    simp only [χ, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      hs.isExcitation.agrees z hz y hy]
    ring
  · rw [show (1 : A) - p = ι _ (1 - vertexTerm exampleLattice (signTheory false) x) by
      rw [map_sub, map_one]]
    exact hsupp _
  · refine LinearMap.ext fun y => ?_
    simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_eq_mul, χ, LinearMap.add_apply, hproj.isSelfAdjoint.star_eq,
      hψp0, add_zero, hproj.isIdempotentElem.eq, hω1, hx]
    rw [(hω.1.apply_compress hproj hω1 _).1, (hω.1.apply_compress hproj hω1 _).2]
    norm_num
    ring
  · refine LinearMap.ext fun y => ?_
    simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_eq_mul, χ, LinearMap.add_apply, hq.isSelfAdjoint.star_eq,
      hωq0, zero_add, hq.isIdempotentElem.eq, hψq, hωq]
    rw [(hψ.apply_compress hq hψq _).1, (hψ.apply_compress hq hψq _).2]
    norm_num
    ring

end toricString

/-- The trivial theory has a ground state, and every state of it is one. -/
theorem isFrustrationFree_trivial (S : HalfSpaceLattice) {B : FusionTheory.trivial.Braiding}
    (hB : ∀ a b c i j, B.R a b c i j = 1) {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.trivial) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim FusionTheory.trivial) ι) :
    (∃ ω : A →ₗ[ℂ] ℂ, IsFrustrationFree S FusionTheory.trivial B hι ω) ∧
      ∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω →
        IsFrustrationFree S FusionTheory.trivial B hι ω := by
  have h : ∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω →
      IsFrustrationFree S FusionTheory.trivial B hι ω := fun ω hω =>
    ⟨hω, fun k => by
      rcases k with x | P <;>
        simp [hamiltonianTerms, vertexTerm_trivial, plaquetteTerm_trivial S B hB, hω.apply_one]⟩
  obtain ⟨ω, hω, -⟩ := exists_trivial_state S hι B hB
  exact ⟨⟨ω, h ω hω⟩, h⟩

/-- In the trivial theory the ground state is an elementary pair in two boxes far apart, of the
one simple type, the vacuum. -/
theorem exists_isElementaryPair_trivial (S : HalfSpaceLattice) {B : FusionTheory.trivial.Braiding}
    (hB : ∀ a b c i j, B.R a b c i j = 1) {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.trivial) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim FusionTheory.trivial) ι) :
    ∃ ω : A →ₗ[ℂ] ℂ,
      IsElementaryPair S FusionTheory.trivial B hι 2 4 originBox distantBox ω ω := by
  obtain ⟨⟨ω, hω⟩, -⟩ := isFrustrationFree_trivial S hB hι
  exact ⟨ω, isSurfaceBox_boxes.1, isSurfaceBox_boxes.2,
    Set.disjoint_left.2 fun q ⟨p, hp, h₁, _⟩ hq => by
      simp only [originBox, distantBox, Finset.coe_Icc, Set.mem_Icc, Prod.le_def, abs_le]
        at hp hq h₁
      omega,
    isExcitation_self S _ B ι hι hω le_rfl (separated_boxes (by norm_num)),
    isUnsplittable_trivial hι hω.1 _ _, isUnsplittable_trivial hι hω.1 _ _⟩

/-! ### Semion states of single configurations -/

section configurations

open LatticeConjectures.SignModel

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim (signTheory true)) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (localDim (signTheory true)) ι)

include hι

/-- The vacuum configuration breaks no vertex, but it is no ground state: the square of the
boundary plane at the origin has value one half. -/
theorem exists_not_isFrustrationFree :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      (∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory true) x)) = 1) ∧
      ¬ IsFrustrationFree exampleLattice (signTheory true) (signBraiding true) hι ω := by
  obtain ⟨⟨ω, hω, hA, hB⟩, -⟩ := exists_semion_states hι
  refine ⟨ω, hω, hA, fun h => ?_⟩
  have h1 := (h.2 (Sum.inr ((0, 0, 0), 2))).symm.trans hB
  norm_num at h1

/-- The plaquettes count in the energy: the vacuum configuration costs at least one half. -/
theorem exists_half_le_energy :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      (∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory true) x)) = 1) ∧
      ENNReal.ofReal (1 / 2) ≤
        energy exampleLattice (signTheory true) (signBraiding true) hι ω := by
  obtain ⟨⟨ω, hω, hA, hB⟩, -⟩ := exists_semion_states hι
  refine ⟨ω, hω, hA, le_of_eq_of_le ?_ (ENNReal.le_tsum (Sum.inr ((0, 0, 0), 2)))⟩
  rw [map_sub, hω.apply_one]
  simp only [hamiltonianTerms, Sum.elim_inr]
  rw [hB]
  norm_num

/-- The state of the configuration with every edge a semion breaks every vertex. It cannot be
split, and its energy is infinite, whatever a local operator makes of it. -/
theorem exists_unsplittable_infinite_energy :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      (∀ R R' : Finset Point, IsUnsplittable (signTheory true) hι R R' ω) ∧
      ∀ (X : Finset Site) (a : VolumeOp (localDim (signTheory true)) X),
        ω (star (ι X a) * ι X a) ≠ 0 →
        energy exampleLattice (signTheory true) (signBraiding true) hι (transform ω (ι X a)) =
          ⊤ := by
  obtain ⟨-, ω, hω, hdiag, hA⟩ := exists_semion_states hι
  refine ⟨ω, hω, ?_, fun X a hne =>
    energy_eq_top_of_infinite _ _ _ ι hι hne (infinite_broken hι hω hA a)⟩
  rintro R R' r _ ⟨X, hX, a, rfl⟩ hd hne
  obtain ⟨b, z, hz, hb⟩ := exists_restoring hω hdiag a hne
  have hz1 : ω (star (ι X b * ι X a) * (ι X b * ι X a)) = z := by
    simpa [hω.apply_one] using hb 1
  refine ⟨r, ι X b, ⟨X, hX, b, rfl⟩, fun R₁ hR₁ => ?_, ?_, fun _ _ y _ => ?_⟩
  · rw [Finset.mem_singleton.1 hR₁]
    exact hd.mono_left (nbhd_mono (by omega))
  · simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_eq_mul]
    refine mul_ne_zero (inv_ne_zero hne) ?_
    rw [show star (ι X a) * (star (ι X b) * ι X b * ι X a) =
      star (ι X b * ι X a) * (ι X b * ι X a) by simp only [star_mul, mul_assoc], hz1]
    exact hz
  · rw [transform_transform hne]
    simp only [transform, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_eq_mul]
    rw [hz1, ← mul_assoc (star _), hb, inv_mul_cancel_left₀ hz]

/-- Semions: the term of the square of the boundary plane at the origin has the entry one half
from the vacuum to itself and to the loop, and carries a string through two legs from the first
half of the square to the second with the phase `i`, back with `-i`. These are the entries of
`(1 - B_p)/2`; the other crossing would conjugate them. -/
theorem hamiltonianTerms_semion
    (t : VolumeOp (localDim (signTheory true)) (plaquetteSites exampleLattice ((0, 0, 0), 2)))
    (ht : hamiltonianTerms exampleLattice (signTheory true) (signBraiding true) hι
      (Sum.inr ((0, 0, 0), 2)) = ι _ t) :
    let E := fun (cyc cyc' leg : Fin 8 → ℤˣ) =>
      t (EuclideanSpace.single (semionConfig (aroundSquare cyc leg)
          (plaquetteSites exampleLattice ((0, 0, 0), 2))) 1)
        (semionConfig (aroundSquare cyc' leg) (plaquetteSites exampleLattice ((0, 0, 0), 2)))
    E (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1 / 2 ∧
      E (fun _ => 1) (fun _ => -1) (fun _ => 1) = 1 / 2 ∧
      E firstHalf (fun i => -firstHalf i) throughLegs = Complex.I / 2 ∧
      E (fun i => -firstHalf i) firstHalf throughLegs = -Complex.I / 2 := by
  intro E
  obtain rfl := hι.injective _ ht
  obtain ⟨h₁, h₂, h₃, h₄⟩ := surface_plaquetteOp
  beta_reduce at h₁ h₂ h₃ h₄
  simp only [E]
  rw [plaquetteTerm_semion_entry _ _ _ (by decide +kernel) (by decide +kernel), h₁,
    plaquetteTerm_semion_entry _ _ _ (by decide +kernel) (by decide +kernel), h₂,
    plaquetteTerm_semion_entry _ _ _ (by decide +kernel) (by decide +kernel), h₃,
    plaquetteTerm_semion_entry _ _ _ (by decide +kernel) (by decide +kernel), h₄]
  simp [map_ofNat, Complex.conj_I]

/-- Semions: the terms of the square of the boundary plane and of either square standing on it
agree in either order on the configuration without strings, in every volume that holds both. -/
theorem commute_hamiltonianTerms_semion_adjacent {Q : Plaquette}
    (hQ : Q = ((0, 0, 0), 1) ∨ Q = ((0, 0, 0), 0)) {Λ : Finset Site}
    (hP : plaquetteSites exampleLattice ((0, 0, 0), 2) ⊆ Λ)
    (hQ' : plaquetteSites exampleLattice Q ⊆ Λ) :
    ∃ p q : VolumeOp (localDim (signTheory true)) Λ,
      hamiltonianTerms exampleLattice (signTheory true) (signBraiding true) hι
          (Sum.inr ((0, 0, 0), 2)) = ι Λ p ∧
        hamiltonianTerms exampleLattice (signTheory true) (signBraiding true) hι
            (Sum.inr Q) = ι Λ q ∧
          ∀ a, (opMatrix p * opMatrix q) a (semionConfig 1 Λ) =
            (opMatrix q * opMatrix p) a (semionConfig 1 Λ) :=
  ⟨_, _, (hι.apply_includeOp hP _).symm, (hι.apply_includeOp hQ' _).symm,
    semion_adjacent_commute Λ hQ hP hQ'⟩

/-- Every term vanishes on the configuration with every edge a semion, so the
unit is not a term. -/
theorem one_notMem_range_hamiltonianTerms :
    (1 : A) ∉
      Set.range (hamiltonianTerms exampleLattice (signTheory true) (signBraiding true) hι) := by
  classical
  obtain ⟨-, ω, hω, hdiag, hA⟩ := exists_semion_states hι
  rintro ⟨x | P, hk⟩
  · have h := hA x
    rw [show ι _ (vertexTerm exampleLattice (signTheory true) x) = (1 : A) from hk,
      hω.apply_one] at h
    exact one_ne_zero h
  · have h := hdiag (plaquetteSites exampleLattice P)
      (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) P)
    rw [show ι _ (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) P) = (1 : A)
      from hk, hω.apply_one, opMatrix, plaquetteTerm, StarAlgEquiv.symm_apply_apply,
      Matrix.of_apply, if_neg] at h
    · exact one_ne_zero h
    · intro hall
      let i : Fin (loopLength exampleLattice P) := 0
      have hsub : nodeSites exampleLattice (visit exampleLattice P i).node ⊆
          plaquetteSites exampleLattice P := fun s hs =>
        Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hs⟩
      exact absurd ((isAdmissibleAt_semionConfig (fun _ => -1) _ hsub).1 (hall i).1) (by decide)

end configurations

end HigherFusion.WalkerWang.ExcitationTest
