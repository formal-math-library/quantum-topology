/-
The decorated dual of the boundary of a simplex.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Collar
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Cone
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Decorated

/-!
# The decorated dual of the boundary of a simplex

The boundary of a simplex in `ℝ^(n+1)` with vertices `p v` has a dual on the unit sphere: the
stratum of a face consists of the directions `x` in which its vertices are the furthest, that is,
for which the numbers `⟪p v, x⟫` with `v` in the face are the largest. The cone over this dual is
the fan of `n + 2` functions on `ℝ^(n+1)`.

## Main definitions

* `OrientedStratified.Stratification.decorate`: labels for the strata of each dimension.
* `OrientedStratified.dualSphere`: the decorated dual of the boundary of a simplex.
* `OrientedStratified.SphereClass.IsDual`: the class of this dual, for an oriented simplex.

## Main result

* `OrientedStratified.isOrientedIsoAt_cone_fan`
-/

open Set Filter Topology SignedModel MaximalAtlas Module
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

universe u v w

namespace OrientedStratified

section Decorate

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {L : Fin (n + 1) → Type v} {X Y : Type w}
  [TopologicalSpace X] [TopologicalSpace Y]

theorem Stratification.dimAt_lt (S : Stratification C n X) (x : X) : S.dimAt x < n + 1 :=
  not_le.1 fun h => (S.mem_stratum_dimAt x).2 n h (S.skeleton_top.ge trivial)

/-- A stratified manifold with the label `a i` on its strata of dimension `i`. -/
def Stratification.decorate (S : Stratification C n X) (a : ∀ i, L i) : Decorated C L X where
  toStratification := S
  label x := ⟨⟨S.dimAt x, S.dimAt_lt x⟩, a _⟩
  mem_stratum := S.mem_stratum_dimAt
  isLocallyConstant j := IsLocallyConstant.of_constant _ fun x y => by
    have h : ∀ x : S.stratum j, S.dimAt x = j := fun x =>
      S.stratum_unique (S.mem_stratum_dimAt x) x.2
    have h' : (⟨S.dimAt x, S.dimAt_lt x⟩ : Fin (n + 1)) = ⟨S.dimAt y, S.dimAt_lt y⟩ :=
      Fin.ext ((h x).trans (h y).symm)
    rw [h']

end Decorate

variable {n : ℕ} {L : Fin (n + 1) → Type v}

/-- The decorated dual of the boundary of the simplex with the vertices `p` on the unit sphere. The
dual of a face consists of the directions in which its vertices are the furthest; the sign `s` says
how it is oriented, as in `Stratification.ofLargest`. -/
def dualSphere (s : ℤˣ) (a : ∀ i, L i) {p : Fin (n + 2) → Euc (n + 1)}
    (hp : AffineIndependent ℝ p) : Decorated fullSpace L (UnitSphere n) :=
  (Stratification.ofLargest s _ _ (isTransverseAt_inner_sphere hp)).decorate a

/-- The class `c` of decorated spheres is that of the dual of the boundary of a simplex, whose
strata of dimension `i` have the label `a i`. The simplex is oriented such that the point dual to
it, the vertex of the cone over the sphere, has the sign `ε`. -/
def SphereClass.IsDual {n : ℕ} {L : Fin (n + 1) → Type v} {N : Set (Decorated fullSpace L (Euc n))}
    (c : SphereClass N) (s : ℤˣ) (a : ∀ i, L i) (ε : ℤˣ) : Prop :=
  ∃ (p : Fin (n + 2) → Euc (n + 1)) (hp : AffineIndependent ℝ p)
    (h : dualSphere s a hp ∈ modelledSpheres N), Quot.mk _ ⟨_, h⟩ = c ∧
      0 < sign (ε * s ^ (n + 1)) *
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (PL.simplexFrame p)

variable {s : ℤˣ}

theorem sheet_symm_mem_charts (n : ℕ) (σ : ℤˣ) :
    (sheet n σ).symm ∈ (ofOrientation (signedEuclidean n σ)).charts :=
  subset_generate _ _ fun x _ => ⟨(Diffeomorph.refl (𝓡 n) (Euc n) ∞).isLocalDiffeomorph x,
    Manifold.Orientation.preservesAt_id _ x⟩

/-- The top strata carry the orientation of the manifold. -/
theorem isTopOriented_ofLargest {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M} {V : Type v}
    [Fintype V] [LinearOrder V] {l : M → V → ℝ} (h : ∀ x, IsTransverseAt a l x) :
    (Stratification.ofLargest s a l h).IsTopOriented :=
  Stratification.isTopOriented_of_forall fun x hx => by
    have hl x := (h x).card_largest_le
    obtain ⟨c, ⟨hc, hca⟩, hxc⟩ := (isSlice s h n).exists_mem_source x hx
    let d := MaximalAtlas.sliceChart hca.1 (hca.isSliceChart hl) ⟨x, hx⟩
    have hd : d ∈ (MaximalAtlas.slice (isSlice s h n)).charts :=
      MaximalAtlas.subset_generate _ _ ⟨c, ⟨hc, hca⟩, fun _ hy => hy, fun _ _ => rfl⟩
    refine ⟨d, hd, hxc, c, subset_topological _ hc, hxc, .of_forall fun y => ?_⟩
    refine Prod.ext rfl (Subtype.ext (funext fun i => ?_))
    exact ((resize_apply_of_le (n := n) _ (by omega)).trans
      (congrArg ((c y).2 : Fin n → ℝ) (Fin.ext (by simp)))).symm

/-- The sign of the origin in a fan. -/
theorem pointSign_fanStrata {σ : ℤˣ} {y : Euc n}
    (hy : y ∈ (fanStrata s (le_refl n) σ).stratum 0) :
    (fanStrata s (le_refl n) σ).pointSign y = σ := by
  have h := isTransverseAt_fan (s := s) (le_refl n) (signedEuclidean n σ)
  have hl x := (h x).card_largest_le
  have hca : IsAdapted s (fan s n n) 0 (sheet n σ).symm := by
    refine ⟨Nat.zero_le _, Fin.ofNat (n + 1), fun _ => 1, fun i hi j hj hij => ?_, fun y _ =>
      ⟨continuousAt_const, one_pos, fun v _ => ⟨v, by omega, by simp⟩, fun i _ => ?_⟩⟩
    · rw [mem_Iic, Nat.sub_zero] at hi hj
      rw [Fin.lt_def]
      simp [Nat.mod_eq_of_lt, Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hj, hij]
    · have h1 : Fin.ofNat (n + 1) (i + 1) = i.succ := Fin.ext (by simp)
      rw [h1, show Fin.ofNat (n + 1) 0 = 0 from rfl, one_mul]
      simp only [fan, Fin.cons_succ, dif_pos i.2, Fin.cons_zero, sub_zero]
      rw [← mul_assoc, sign_mul_self, one_mul]
      rfl
  have hd : MaximalAtlas.sliceChart hca.1 (hca.isSliceChart hl) ⟨y, hy⟩ ∈
      (MaximalAtlas.slice (isSlice s h 0)).charts :=
    subset_generate _ _ ⟨_, ⟨sheet_symm_mem_charts n σ, hca⟩, fun _ hy => hy, fun _ _ => rfl⟩
  exact Stratification.pointSign_eq_of_mem (x := ⟨y, hy⟩) hd trivial

/-- The product of a fan with the line. -/
theorem isOrientedIsoAt_fan_prodLine {k : ℕ} (hk : k ≤ n) (σ : ℤˣ) (q : Euc n × (univ : Set ℝ)) :
    (fanStrata s hk σ).prodLine.IsOrientedIsoAt (fanStrata s (hk.trans n.le_succ) σ)
      (fun r => Manifold.Orientation.snocEuclidean n (r.1, r.2)) q := by
  refine isOrientedIsoAt_prodLine _ _ (Manifold.Orientation.isLocalDiffeomorph_snocEuclidean n _)
    (preservesAt_signedEuclidean_snoc σ _) ?_
  have hl (r : Euc n × ℝ) :
      fan s (n + 1) k (Manifold.Orientation.snocEuclidean n r) = fan s n k r.1 := by
    ext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hi : (i : ℕ) < n := i.2.trans_le hk
      simp only [fan, Fin.cons_succ, dif_pos hi, dif_pos (hi.trans n.lt_succ_self)]
      exact congrArg (sign s * ·) (Fin.snoc_castSucc (α := fun _ => ℝ) (n := n) _ _ ⟨i, hi⟩)
  exact ⟨id, strictMono_id.strictMonoOn _, by rw [hl, Finset.image_id], 1, .of_forall fun r =>
    ⟨continuousAt_const, one_pos, fun v _ w _ => by simp [hl]⟩⟩

/-- The cone over the dual of the boundary of a simplex is a fan. -/
theorem isOrientedIsoAt_cone_fan {p : Fin (n + 2) → Euc (n + 1)} (hp : AffineIndependent ℝ p)
    {ε : ℤˣ} (hε : 0 < sign (ε * s ^ (n + 1)) *
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (PL.simplexFrame p)) :
    ∃ B : Euc (n + 1) ≃L[ℝ] Euc (n + 1), ∀ y,
      ((Stratification.ofLargest s _ _ (isTransverseAt_inner_sphere hp)).cone ε).IsOrientedIsoAt
        (fanStrata s le_rfl ε) B y := by
  have hT : 0 < sign ε * (signedDiff s p).det := by rwa [det_signedDiff, ← mul_assoc, ← sign_mul]
  have hf (y : Euc (n + 1)) (i : Fin (n + 2)) :
      fan s (n + 1) (n + 1) (signedDiff s p y) i = ⟪p i, y⟫_ℝ - ⟪p 0, y⟫_ℝ := by
    induction i using Fin.cases with
    | zero => simp [fan]
    | succ i =>
      rw [fan, Fin.cons_succ, dif_pos i.2]
      exact (congrArg (sign s * ·) (signedDiff_apply y i)).trans (by
        rw [← mul_assoc, sign_mul_self, one_mul])
  have hl (y : Euc (n + 1)) :
      largest (fan s (n + 1) (n + 1) (signedDiff s p y)) = largest fun v => ⟪p v, y⟫_ℝ := by
    ext v
    simp only [mem_largest, hf, sub_le_sub_iff_right]
  obtain ⟨c, hc, hcs, hcT⟩ := exists_chart_eq hT
  refine ⟨(signedDiff s p).toContinuousLinearEquivOfDetNeZero (right_ne_zero_of_mul hT.ne'),
    fun y => ?_⟩
  refine (isOrientedIsoAt_cone_ofLargest (isTransverseAt_inner_sphere hp)
    (isTransverseAt_inner hp) hT y).comp ?_
  exact isOrientedIsoAt_ofLargest _ _ ⟨c, hc, _, sheet_symm_mem_charts (n + 1) ε, hcs ▸ trivial,
    fun _ _ => trivial, fun y _ => (hcT y).symm⟩ (e := id) (strictMono_id.strictMonoOn _)
    ((hl y).trans Finset.image_id.symm) (μ := 1) (.of_forall fun y => ⟨continuousAt_const, one_pos,
      fun v _ w _ => by
        rw [Pi.one_apply, one_mul]
        exact (congrArg₂ (· - ·) (hf y v) (hf y w)).trans (sub_sub_sub_cancel_right _ _ _)⟩)

end OrientedStratified

end
