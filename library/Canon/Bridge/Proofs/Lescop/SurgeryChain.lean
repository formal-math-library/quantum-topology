/-
Rational homology spheres are joined to the sphere by surgeries on knots.
-/
import Canon.Aarhus.Proofs.SurgerySide
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryCoreTube
import Canon.Lemmas.Manifold3.SurgerySplitHomology
import Canon.Lemmas.Manifold3.TrivialSurgery
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Chains of surgeries on knots between rational homology spheres

A rational homology sphere is the surgery along a tube of a link of the sphere with coefficients
`0 / 1` and invertible linking matrix `E`.  For coefficients `p i / q i` the matrix
`diagonal p + diagonal q * E` presents the first homology of the surgery, so the surgery is a
rational homology sphere if its determinant does not vanish.  The determinant is affine in each
row, so there are integers `m i` for which the coefficients can be changed one at a time from
`1 / 0` to `m i` and from there to `0 / 1` without making it vanish, and each change is a surgery
on a knot of a rational homology sphere.

## Main results

* `Manifold3.isOrientedDehnSurgery_of_componentTube`: a surgery along one component is a surgery
  along the link which is trivial on the other components.
* `Manifold3.IsOrientedDehnSurgery.isRationalHomologySphere_of_det_ne_zero`: the determinant.
* `Lescop.rationalHomologySphere_induction`: induction along surgeries on knots.
-/

noncomputable section

open scoped Manifold ContDiff
open Set unitInterval FundamentalGroup Metric

namespace Manifold3

section Component

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
  {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}

/-- A surgery along the solid torus of one component is a surgery along the whole tube, with
coefficients `1 / 0` at the other components: there the solid tori are glued back as they were. -/
theorem isOrientedDehnSurgery_of_componentTube (hT : T.PreservesOrientation oY) (k : Fin n)
    (hp : ∀ i, i ≠ k → p i = 1) (hq : ∀ i, i ≠ k → q i = 0)
    (hs : IsOrientedDehnSurgery oY (T.componentTube k) (fun _ => p k) (fun _ => q k) oM) :
    IsOrientedDehnSurgery oY T p q oM := by
  classical
  obtain ⟨hM, -, e, h, r, s, he, hes, ⟨oU, hUa, hUb⟩, hhs, hho, hcov, hdet, hglue⟩ := hs
  have hV : ∀ i, i ≠ k → ∀ x, T i x ∈ (L.component k).complement := fun i hi x => by
    rw [Knot.Link.mem_complement]
    intro j t ht
    exact hi (T.injective (ht.symm.trans (T.core k t).symm)).1
  have hU : ∀ y : L.complement, (y : Y) ∈ (L.component k).complement := fun y => by
    rw [Knot.Link.mem_complement]
    exact fun j t => (L.mem_complement _).1 y.2 k t
  obtain ⟨J, hJ⟩ : ∃ J : Y → M, ∀ y : (L.component k).complement, J y = e y :=
    ⟨fun x => if hx : x ∈ (L.component k).complement then e ⟨x, hx⟩ else h 0 (0, 0),
      fun y => dif_pos y.2⟩
  have hJs : ∀ y : (L.component k).complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ J y := fun y =>
    Manifold.contMDiffAt_of_eq_on_opens hes hJ y
  have hJo : ∀ y : (L.component k).complement, oY.PreservesAt oM J y := fun y =>
    Manifold.Orientation.preservesAt_of_eq_on_opens hUa hUb (hes.of_le (by simp)) hJ y
  have hincl : Topology.IsOpenEmbedding
      (fun y : L.complement => (⟨y, hU y⟩ : (L.component k).complement)) :=
    (Topology.IsOpenEmbedding.of_comp_iff _
      (L.component k).complement.2.isOpenEmbedding_subtypeVal).1
      L.complement.2.isOpenEmbedding_subtypeVal
  refine ⟨hM, hT, fun y => J y, fun i => if i = k then h 0 else J ∘ T i,
    fun i => if i = k then r 0 else 0, fun i => if i = k then s 0 else 1, ?_, ?_,
    ⟨oY.restrictOpens L.complement, oY.restrictOpens_preserves _, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun y : L.complement => J y) =
        e ∘ fun y : L.complement => (⟨y, hU y⟩ : (L.component k).complement) from
      funext fun y => hJ ⟨y, hU y⟩]
    exact he.comp hincl
  · intro y
    exact (hJs ⟨y, hU y⟩).comp y (contMDiff_subtype_val y)
  · intro y
    exact Manifold.Orientation.PreservesAt.comp (f := Subtype.val) (g := J) (x := y)
      (hJo ⟨y, hU y⟩) (oY.restrictOpens_preserves L.complement y)
      ((hJs ⟨y, hU y⟩).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · intro i
    by_cases hi : i = k
    · simp only [hi, if_true]
      exact hhs 0
    · simp only [if_neg hi]
      exact fun x => (hJs ⟨_, hV i hi x⟩).comp x (T.contMDiff_self i x)
  · intro i
    by_cases hi : i = k
    · simp only [hi, if_true]
      exact hho 0
    · simp only [if_neg hi]
      exact fun x => Manifold.Orientation.PreservesAt.comp (f := T i) (g := J) (x := x)
        (hJo ⟨_, hV i hi x⟩) (hT i x) ((hJs ⟨_, hV i hi x⟩).mdifferentiableAt (by simp))
        ((T.contMDiff_self i x).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun z => ?_
    rcases (hcov ▸ mem_univ z : z ∈ range e ∪ ⋃ i, range (h i)) with ⟨y, rfl⟩ | hz
    · by_cases hy : (y : Y) ∈ L.complement
      · exact Or.inl ⟨⟨y, hy⟩, hJ y⟩
      · rw [Knot.Link.mem_complement] at hy
        push Not at hy
        obtain ⟨i, t, ht⟩ := hy
        have hi : i ≠ k := fun hik => by
          subst hik
          exact (Knot.Link.mem_complement _ _).1 y.2 0 t ht
        refine Or.inr (mem_iUnion.2 ⟨i, (t, 0), ?_⟩)
        simp only [if_neg hi, Function.comp_apply]
        rw [T.core, ht, hJ]
    · obtain ⟨i, x, hx⟩ := mem_iUnion.1 hz
      refine Or.inr (mem_iUnion.2 ⟨k, x, ?_⟩)
      simp only [if_true]
      rwa [← Subsingleton.elim i 0]
  · intro i
    by_cases hi : i = k
    · simp only [hi, if_true]
      exact hdet 0
    · simp [hi, hp i hi, hq i hi]
  · intro i y t u θ hy
    by_cases hi : i = k
    · subst hi
      simp only [if_true] at hy ⊢
      exact (hJ ⟨y, hU y⟩).trans (hglue 0 ⟨y, hU y⟩ t u θ hy)
    · simp only [if_neg hi, Function.comp_apply] at hy ⊢
      rw [hy, hp i hi, hq i hi]
      simp

end Component

section Homology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M}

/-- If the determinant of the relations `p i μ i + q i ∑ c, l i c • μ c` of a surgery on a link
of the sphere does not vanish, `l` being the linking matrix of the framing by the parallels,
then the surgery is a rational homology sphere. -/
theorem IsOrientedDehnSurgery.isRationalHomologySphere_of_det_ne_zero
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) {f : Fin n → ℤ}
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = f i)
    (h0 : (Matrix.diagonal p + Matrix.diagonal q * L.linkingMatrix f).det ≠ 0) :
    IsRationalHomologySphere (𝓡 3) M := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hpcM := hs.pathConnectedSpace
  have hTo := hs.2.1
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have : CompactSpace M := SurgeryData.compactSpace he.isEmbedding hhs hbh hcov hdet hglue
  have hX : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  obtain ⟨y₀⟩ : Nonempty L.complement := inferInstance
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  let φ : FundamentalGroup L.complement y₀ →* Abelianization (FundamentalGroup M (e y₀)) :=
    Abelianization.of.comp (FundamentalGroup.map ⟨e, he.continuous⟩ y₀)
  let g : Fin n → ℤ → ℤ → FundamentalGroup L.complement y₀ := fun i a c =>
    fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i a c)))
  choose χ hχ1 hχ2 hχ3 _ hχ5 using fun b => T.exists_monoidHom_torusLoop_sphere P b
  let m : Fin n → Abelianization (FundamentalGroup M (e y₀)) := fun i => φ (g i 1 0)
  -- every class is a product of meridians
  have hφ : ∀ c, φ c = ∏ b, m b ^ (χ b c).toAdd := by
    intro c
    have h1 : (φ * ∏ b, (zpowersHom _ (m b)⁻¹).comp (χ b)) c = 1 := by
      refine T.eq_one_of_forall_torusLoop _ P (fun i => ?_) c
      rw [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, Finset.prod_eq_single i]
      · show φ (g i 1 0) * (zpowersHom _ (m i)⁻¹) (χ i _) = 1
        rw [hχ1 i]
        show m i * (m i)⁻¹ ^ (1 : ℤ) = 1
        rw [zpow_one, mul_inv_cancel]
      · intro b _ hbi
        rw [MonoidHom.comp_apply, hχ2 b i (Ne.symm hbi)]
        exact map_one _
      · exact fun hi => absurd (Finset.mem_univ i) hi
    rw [MonoidHom.mul_apply, MonoidHom.finsetProd_apply] at h1
    have h2 := eq_inv_of_mul_eq_one_left h1
    rw [h2, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    show ((m b)⁻¹ ^ (χ b c).toAdd)⁻¹ = _
    rw [inv_zpow, inv_inv]
  have hfr : ∀ i, T.HasFraming i (f i) := fun i => hf i ▸
    T.abelianization_parallel_eq_meridian_zpow_sphereLinkingNumber i
      ((Knot.Tube.preservesOrientation_sphere_iff T).1 hTo i (0, 0)) (T.parallelLoop i)
      (T.meridianLoop i) (fun _ => rfl) fun _ => rfl
  have hχl : ∀ i b, (χ b (g i 0 1)).toAdd = L.linkingMatrix f i b := by
    intro i b
    rw [(L.linkingMatrix_isSymm f).apply b i]
    by_cases hbi : b = i
    · subst hbi
      rw [hχ3 b _ (hfr b)]
      simp [Knot.Link.linkingMatrix]
    · rw [hχ5 b hTo i hbi]
      simp [Knot.Link.linkingMatrix, hbi]
  set A := Matrix.diagonal p + Matrix.diagonal q * L.linkingMatrix f with hA
  -- the slopes die
  have hrel : ∀ i, ∏ b, m b ^ A i b = 1 := by
    intro i
    obtain ⟨γ, hγ⟩ := exists_circleMap (T.torusLoop i (p i) (q i))
    have hk := SurgeryData.killsLoop_map_of_forall_apply_eq he.continuous
      (fun i => (hhs i).continuous) i 0 1 γ (fun z => by
        obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
        have h1 := hglue i (γ (Circle.exp (2 * Real.pi * t))) 0 0 (2 * Real.pi * t) (by
          rw [hγ, T.coe_torusLoop]
          congr 2
          · ring
          · push_cast
            ring_nf)
        rw [h1, Circle.coe_exp]
        congr 2
        push_cast
        ring_nf) y₀
    have h2 : φ (g i (p i) (q i)) = 1 := by
      show Abelianization.of (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y₀
        (g i (p i) (q i))) = 1
      rw [hk _ ((representsLoop_mulEquivOfPath_iff (P i)).2 (representsLoop_fromPath _ γ hγ)),
        map_one]
    have h3 : g i (p i) (q i) = g i 1 0 ^ p i * g i 0 1 ^ q i := by
      show fundamentalGroupMulEquivOfPath (P i) _ = _
      rw [T.fromPath_torusLoop i (p i) (q i), map_mul, map_zpow, map_zpow]
    rw [h3, map_mul, map_zpow, map_zpow, hφ (g i 0 1)] at h2
    simp only [hχl, ← Finset.prod_zpow] at h2
    rw [← h2]
    simp only [hA, Matrix.add_apply, Matrix.diagonal_mul, zpow_add, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_eq_single i (fun b _ hbi => by
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hbi), zpow_zero]) (by simp),
        Matrix.diagonal_apply_eq]
    · exact Finset.prod_congr rfl fun b _ => by rw [← zpow_mul, mul_comm]
  -- so the meridians have finite order
  have htor : ∀ b, IsOfFinOrder (m b) := by
    intro b
    refine isOfFinOrder_iff_zpow_eq_one.2 ⟨A.det, h0, ?_⟩
    have h1 : ∀ c, ∑ i, A.adjugate b i * A i c = if b = c then A.det else 0 := fun c => by
      rw [← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
      simp
    have hz : ∀ (x : Abelianization (FundamentalGroup M (e y₀))) (F : Fin n → ℤ),
        x ^ ∑ i, F i = ∏ i, x ^ F i := fun x F =>
      map_sum (zmultiplesHom (Additive _) (Additive.ofMul x)) F Finset.univ
    calc m b ^ A.det = ∏ c, m c ^ ∑ i, A.adjugate b i * A i c := by
          simp only [h1]
          rw [Finset.prod_eq_single b (fun c _ hc => by rw [if_neg (Ne.symm hc), zpow_zero])
            (by simp), if_pos rfl]
      _ = ∏ c, ∏ i, (m c ^ A i c) ^ A.adjugate b i := by
          refine Finset.prod_congr rfl fun c _ => ?_
          rw [hz (m c)]
          exact Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, mul_comm]
      _ = 1 := by
          rw [Finset.prod_comm]
          exact Finset.prod_eq_one fun i _ => by rw [Finset.prod_zpow, hrel i, one_zpow]
  have hsurj := SurgeryData.map_surjective_of_pathConnectedSpace he.isEmbedding hhs hbh hcov hdet
    hglue y₀
  have : ∀ b, Finite (Subgroup.zpowers (m b)) := fun b => (htor b).finite_zpowers.to_subtype
  have : Finite (Abelianization (FundamentalGroup M (e y₀))) := by
    refine Finite.of_surjective (fun x : ∀ b, Subgroup.zpowers (m b) =>
      ∏ b, (x b : Abelianization (FundamentalGroup M (e y₀)))) fun a => ?_
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨c, rfl⟩ := hsurj a'
    exact ⟨fun b => ⟨m b ^ (χ b c).toAdd, _, rfl⟩, (hφ c).symm⟩
  have : Finite (Additive (Abelianization (FundamentalGroup M (e y₀)))) :=
    Finite.of_equiv _ Additive.ofMul
  exact ⟨finrank_euclideanSpace_fin, hM, inferInstance, inferInstance, inferInstance,
    Finite.of_equiv _ (_root_.Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (e y₀)).toEquiv⟩

end Homology

end Manifold3

namespace Lescop

open Manifold3

/-- The determinant of the relations of a surgery is affine in the coefficients of each
component. -/
theorem det_update_coefficients {n : ℕ} (E : Matrix (Fin n) (Fin n) ℤ) (p q : Fin n → ℤ)
    (k : Fin n) (a b : ℤ) :
    (Matrix.diagonal (Function.update p k a) +
        Matrix.diagonal (Function.update q k b) * E).det =
      a * (Matrix.diagonal (Function.update p k 1) +
          Matrix.diagonal (Function.update q k 0) * E).det +
        b * (Matrix.diagonal (Function.update p k 0) +
          Matrix.diagonal (Function.update q k 1) * E).det := by
  classical
  have h : ∀ a b : ℤ, Matrix.diagonal (Function.update p k a) +
      Matrix.diagonal (Function.update q k b) * E =
      (Matrix.diagonal p + Matrix.diagonal q * E).updateRow k
        (a • Pi.single k (1 : ℤ) + b • E k) := by
    intro a b
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_mul]
    by_cases hi : i = k
    · subst hi
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Matrix.diagonal_apply_ne _ (Ne.symm hj), hj]
    · simp [hi, Matrix.diagonal_apply]
  rw [h, h, h, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  simp

/-- Integers that make two affine functions nonzero at once. -/
theorem exists_mul_add_ne_zero {a b c d : ℤ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ∃ z : ℤ, z * a + b ≠ 0 ∧ z * c + d ≠ 0 := by
  by_contra! hh
  have hb : b = 0 := by
    by_contra hb
    exact hd (by simpa using hh 0 (by simpa using hb))
  subst hb
  have h1 := hh 1 (by simpa using ha)
  have h2 := hh (-1) (by simpa using ha)
  omega

/-- Changing one coefficient of a surgery on a link of the sphere is a surgery on a knot. -/
theorem exists_knotSurgery_step {P : BordismB.ClosedOrientedManifold 3 → Prop}
    (diffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
      M.orientation.Diffeomorphic N.orientation → P M → P N)
    (step : ∀ M N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
      ∀ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (b : ℤ × ℤ),
        IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2) N.orientation →
          P M → P N)
    {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {f : Fin n → ℤ}
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = f i) {p q p' q' : Fin n → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) (hpq' : ∀ i, IsCoprime (p' i) (q' i))
    (k : Fin n) (hp : ∀ i, i ≠ k → p' i = p i) (hq : ∀ i, i ≠ k → q' i = q i)
    (h0 : (Matrix.diagonal p + Matrix.diagonal q * L.linkingMatrix f).det ≠ 0)
    (h0' : (Matrix.diagonal p' + Matrix.diagonal q' * L.linkingMatrix f).det ≠ 0)
    (hP : ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q N.orientation → P N)
    (N : BordismB.ClosedOrientedManifold 3)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p' q' N.orientation) : P N := by
  obtain ⟨M, hM⟩ := exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 } T hT hpq
  obtain ⟨K, T', r, s, -, hdet, hT'o, -, hiff⟩ :=
    IsOrientedDehnSurgery.exists_coreTube hM
  let a : Fin n → ℤ := fun i => s i * p' i - r i * q' i
  let b : Fin n → ℤ := fun i => p i * q' i - q i * p' i
  have ha : (fun i => p i * a i + r i * b i) = p' :=
    funext fun i => by linear_combination p' i * hdet i
  have hb : (fun i => q i * a i + s i * b i) = q' :=
    funext fun i => by linear_combination q' i * hdet i
  have hab : IsCoprime (a k) (b k) := by
    obtain ⟨x, y, hxy⟩ := hpq' k
    exact ⟨x * p k + y * q k, x * r k + y * s k,
      by rw [← hxy, ← congrFun ha k, ← congrFun hb k]; ring⟩
  obtain ⟨N', hN'⟩ := exists_closed_isOrientedDehnSurgery M (T'.componentTube k)
    (fun _ => hT'o k) (p := fun _ => a k) (q := fun _ => b k) fun _ => hab
  have hN'' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p' q' N'.orientation := by
    have h1 := (hiff a b N'.orientation).1 (isOrientedDehnSurgery_of_componentTube hT'o k
      (fun i hi => by simp only [a, hp i hi, hq i hi]; linear_combination hdet i)
      (fun i hi => by simp only [b, hp i hi, hq i hi]; ring) hN')
    rwa [ha, hb] at h1
  obtain ⟨φ, hφ⟩ := hN''.exists_diffeomorph hN
  exact diffeo N' N ⟨φ, hφ⟩ (step M N' (hM.isRationalHomologySphere_of_det_ne_zero hf h0)
    (hN''.isRationalHomologySphere_of_det_ne_zero hf h0') _ _ (a k, b k) hN' (hP M hM))

/-- **Induction along surgeries on knots.**  A property of closed oriented 3-manifolds that
holds for the 3-sphere, is invariant under orientation-preserving diffeomorphism and passes from
a rational homology sphere to every rational homology sphere obtained from it by a surgery on a
knot holds for every rational homology sphere. -/
theorem rationalHomologySphere_induction {P : BordismB.ClosedOrientedManifold 3 → Prop}
    (sphere : ∀ o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      P { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o })
    (diffeo : ∀ M N : BordismB.ClosedOrientedManifold 3,
      M.orientation.Diffeomorphic N.orientation → P M → P N)
    (step : ∀ M N : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → IsRationalHomologySphere (𝓡 3) N.carrier →
      ∀ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (b : ℤ × ℤ),
        IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2) N.orientation →
          P M → P N)
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier) : P M := by
  classical
  obtain ⟨n, L, hL, hE⟩ := Aarhus.exists_isSurgery_det_ne_zero hM
  obtain ⟨T, hT, hlk⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq
    L.toSphere.toLink L.toSphere.framing
  set E := L.toSphere.toLink.linkingMatrix L.toSphere.framing with hEdef
  let Q : (Fin n → ℤ) → (Fin n → ℤ) → Prop := fun p q =>
    ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q N.orientation → P N
  let D : (Fin n → ℤ) → (Fin n → ℤ) → ℤ := fun p q =>
    (Matrix.diagonal p + Matrix.diagonal q * E).det
  -- the coefficients change at the components of `s`
  have key : ∀ s : Finset (Fin n), ∃ m : Fin n → ℤ,
      D (s.piecewise m 1) (s.piecewise 1 0) ≠ 0 ∧ D (s.piecewise m 0) 1 ≠ 0 ∧
      Q (s.piecewise m 1) (s.piecewise 1 0) ∧ (Q (s.piecewise m 0) 1 → Q 0 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_, ?_, ?_, by simp⟩
      · simp [D]
      · show (Matrix.diagonal _ + Matrix.diagonal _ * E).det ≠ 0
        rw [Finset.piecewise_empty, Pi.one_def, Pi.zero_def, Matrix.diagonal_one, one_mul,
          Matrix.diagonal_zero, zero_add]
        exact hE
      · intro N hN
        simp only [Finset.piecewise_empty] at hN
        obtain ⟨φ, hφ⟩ :=
          (isSurgeryMap_id_one_zero _ T hT).isOrientedDehnSurgery.exists_diffeomorph hN
        exact diffeo _ N ⟨φ, hφ⟩ (sphere (Manifold.sphereOrientation 3))
    | @insert k s hk ih =>
      obtain ⟨m, h1, h2, h3, h4⟩ := ih
      have u1 : Function.update (s.piecewise m 1) k 1 = s.piecewise m 1 :=
        Function.update_eq_self_iff.2 (by simp [hk])
      have u2 : Function.update (s.piecewise (1 : Fin n → ℤ) 0) k 0 = s.piecewise 1 0 :=
        Function.update_eq_self_iff.2 (by simp [hk])
      have u3 : Function.update (s.piecewise m 0) k 0 = s.piecewise m 0 :=
        Function.update_eq_self_iff.2 (by simp [hk])
      have u4 : Function.update (1 : Fin n → ℤ) k 1 = 1 :=
        Function.update_eq_self_iff.2 rfl
      obtain ⟨z, hz1, hz2⟩ := exists_mul_add_ne_zero
        (b := D (Function.update (s.piecewise m 1) k 0)
          (Function.update (s.piecewise 1 0) k 1))
        (c := D (Function.update (s.piecewise m 0) k 1) (Function.update 1 k 0)) h1 h2
      have v : ∀ x : Fin n → ℤ, (insert k s).piecewise (Function.update m k z) x =
          Function.update (s.piecewise m x) k z := fun x => by
        ext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [Finset.piecewise, hi]
      have w : (insert k s).piecewise (1 : Fin n → ℤ) 0 =
          Function.update (s.piecewise 1 0) k 1 := by
        rw [Finset.piecewise_insert]; simp
      have hA : D ((insert k s).piecewise (Function.update m k z) 1)
          ((insert k s).piecewise 1 0) ≠ 0 := by
        simp only [D, v, w]
        rw [det_update_coefficients, u1, u2, one_mul]
        exact hz1
      have hB : D ((insert k s).piecewise (Function.update m k z) 0) 1 ≠ 0 := by
        simp only [D, v]
        conv => arg 1; rw [← u4]
        rw [det_update_coefficients, u3, u4, one_mul]
        exact hz2
      have hne : ∀ (x : Fin n → ℤ) i, i ≠ k →
          (insert k s).piecewise (Function.update m k z) x i = s.piecewise m x i := fun x i hi => by
        rw [v]; simp [hi]
      have hwne : ∀ i, i ≠ k →
          (insert k s).piecewise (1 : Fin n → ℤ) 0 i = s.piecewise (1 : Fin n → ℤ) 0 i :=
        fun i hi => by rw [w]; simp [hi]
      have cA : ∀ (t : Finset (Fin n)) (m : Fin n → ℤ) i,
          IsCoprime (t.piecewise m 1 i) (t.piecewise (1 : Fin n → ℤ) 0 i) := fun t m i => by
        by_cases hi : i ∈ t
        · simp [hi, isCoprime_one_right]
        · simp [hi, isCoprime_one_left]
      have cB : ∀ (g : Fin n → ℤ) i, IsCoprime (g i) ((1 : Fin n → ℤ) i) := fun g i => by
        simp [isCoprime_one_right]
      refine ⟨Function.update m k z, hA, hB, ?_, fun hQ => h4 ?_⟩
      · exact exists_knotSurgery_step diffeo step hT hlk (cA _ _) (cA _ _) k (hne 1) hwne
          h1 hA h3
      · exact exists_knotSurgery_step diffeo step hT hlk (cB _) (cB _) k
          (fun i hi => (hne 0 i hi).symm) (fun i _ => rfl) hB h2 hQ
  obtain ⟨m, -, -, h3, h4⟩ := key Finset.univ
  simp only [Finset.piecewise_univ] at h3 h4
  -- the surgery along the parallels is the given manifold
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 } T hT (p := 0) (q := 1)
    fun _ => isCoprime_one_right
  obtain ⟨h, g, g1, g2, g3⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hN
  have hS : Kirby.IsSurgery L.toSphere N.carrier N.orientation :=
    ⟨inferInstance, T, hlk, h, g, g1, g2, g3⟩
  have := hS.connectedSpace
  have := hM.2.2.2.2.1
  obtain ⟨φ, hφ⟩ := Canon.AreOrientedHomeomorphic.exists_diffeomorph
    (M := { carrier := M.carrier, orientation := M.orientation.toOther })
    (N := { carrier := N.carrier, orientation := N.orientation.toOther })
    (hS.areOrientedHomeomorphic hL)
  exact diffeo N M ⟨φ, (Manifold.Orientation.preserves_toOther_iff _ _ φ).1 hφ⟩ (h4 h3 N hN)

end Lescop
