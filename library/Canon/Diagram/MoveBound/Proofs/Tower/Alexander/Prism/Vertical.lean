/-
A vertical prism is a standard sphere.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Prism.MaxShift
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.SimplexMove
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Straighten
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.Mesh

/-!
# Vertical prisms

Space is taken as heights times the plane.  A homeomorphism of the plane that moves only a bounded
set is suspended: between two heights it is used as it is, and outside it is shrunk to nothing by
dilations.  So the prism over a simple polygon goes to the prism over a triangle, which two moves
across tetrahedra take to a tetrahedron.

## Main definitions

* `LowDimensionalTopology.Tower.levelEquiv`, `LowDimensionalTopology.Tower.prismSurface`.

## Main results

* `LowDimensionalTopology.Tower.exists_suspension`.
* `LowDimensionalTopology.Tower.exists_verticalPrism_tetrahedron`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Space as heights times the plane. -/
def levelEquiv : (ℝ × ℂ) ≃L[ℝ] Space3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => atLevel q.1 q.2
      invFun := fun x => (x 2, ⟨x 0, x 1⟩)
      map_add' := fun p q => by ext i; fin_cases i <;> simp [atLevel]
      map_smul' := fun r q => by ext i; fin_cases i <;> simp [atLevel]
      left_inv := fun q => by simp [atLevel]
      right_inv := fun x => by ext i; fin_cases i <;> simp [atLevel] }

/-- The pairs go to the points at their levels. -/
@[simp]
theorem levelEquiv_apply (q : ℝ × ℂ) : levelEquiv q = atLevel q.1 q.2 := rfl

/-- The surface of the prism over a curve between two heights. -/
def prismSurface (a c : ℝ) (J : Set ℂ) : Set (ℝ × ℂ) :=
  Icc a c ×ˢ J ∪ {a, c} ×ˢ Jordan.cell J

/-- The points moved by two homeomorphisms one after the other are bounded if those of each are. -/
theorem isBounded_ne_trans {X : Type*} [Bornology X] [TopologicalSpace X] {f g : X ≃ₜ X}
    (hf : Bornology.IsBounded {x | f x ≠ x}) (hg : Bornology.IsBounded {x | g x ≠ x}) :
    Bornology.IsBounded {x | f.trans g x ≠ x} := by
  refine (hf.union hg).subset fun x hx => ?_
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
  exact hx (by rw [Homeomorph.trans_apply, hno.1, hno.2])

/-- A homeomorphism of pairs of heights and points onto a tetrahedron makes a standard sphere. -/
theorem isStandardSphere_levelEquiv {K : ℕ} {S : Set (ℝ × ℂ)} {H : ℝ × ℂ ≃ₜ ℝ × ℂ}
    {b : AffineBasis (Fin 4) ℝ (ℝ × ℂ)} (hK : HasPieces K H)
    (hb : Bornology.IsBounded {q | H q ≠ q}) (hS : H '' S = frontier (convexHull ℝ (range b))) :
    IsStandardSphere K (levelEquiv '' S) := by
  let e := levelEquiv
  let e' : (ℝ × ℂ) ≃ₜ Space3 := e.toHomeomorph
  have hp : HasPiecesOn (1 * (K * 1)) (e ∘ H ∘ e.symm) univ :=
    HasPieces.comp (hasPieces_one e.toLinearEquiv.toLinearMap.toAffineMap)
      (HasPieces.comp hK (hasPieces_one e.symm.toLinearEquiv.toLinearMap.toAffineMap))
  rw [one_mul, mul_one] at hp
  let b' : AffineBasis (Fin 4) ℝ Space3 :=
    ⟨e.toLinearEquiv.toAffineEquiv ∘ b,
      e.toLinearEquiv.toAffineEquiv.affineIndependent_iff.2 b.ind,
      by rw [range_comp]; exact e.toLinearEquiv.toAffineEquiv.span_eq_top_iff.1 b.tot⟩
  refine ⟨(e'.symm.trans H).trans e', b', hp, ?_, ?_⟩
  · refine ((e : (ℝ × ℂ) →L[ℝ] Space3).lipschitz.isBounded_image hb).subset fun x hx => ?_
    refine ⟨e.symm x, fun h => hx ?_, e.apply_symm_apply x⟩
    show e (H (e.symm x)) = x
    rw [h, e.apply_symm_apply]
  · have hhull : e '' convexHull ℝ (range b) = convexHull ℝ (range b') := by
      rw [show range b' = e '' range b from range_comp e b]
      exact (e.toLinearEquiv.toLinearMap).image_convexHull _
    rw [← hhull]
    show _ = frontier (e' '' convexHull ℝ (range b))
    rw [← e'.image_frontier, ← hS, image_image, image_image]
    exact image_congr fun q _ => congrArg e (congrArg H (e.symm_apply_apply q))

/-- **A homeomorphism of the plane moving a bounded set suspends** to one of space that is used as
it is between two heights and moves only a bounded set. -/
theorem exists_suspension {K : ℕ} (h : ℂ ≃ₜ ℂ) (hK : HasPiecesOn K h univ)
    (hb : Bornology.IsBounded {z | h z ≠ z}) (a c : ℝ) :
    ∃ H : ℝ × ℂ ≃ₜ ℝ × ℂ, HasPieces ((K + 1) * 4) H ∧ Bornology.IsBounded {q | H q ≠ q} ∧
      ∀ t ∈ Icc a c, ∀ z, H (t, z) = (t, h z) := by
  classical
  set l : ℝ → ℝ := fun t => max 0 (min 1 (min (t - a + 1) (c + 1 - t))) with hl
  have hl0 : ∀ t, 0 ≤ l t := fun t => le_max_left _ _
  have hl1 : ∀ t, l t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hlc : Continuous l := by rw [hl]; fun_prop
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  set susp : (ℂ ≃ₜ ℂ) → ℝ × ℂ → ℝ × ℂ := fun g q =>
    (q.1, q.2 + l q.1 • (g ((l q.1)⁻¹ • q.2) - (l q.1)⁻¹ • q.2)) with hsusp
  have hval : ∀ (g : ℂ ≃ₜ ℂ) q, l q.1 ≠ 0 →
      susp g q = (q.1, l q.1 • g ((l q.1)⁻¹ • q.2)) := fun g q hq => by
    simp only [susp, smul_sub, smul_smul, mul_inv_cancel₀ hq, one_smul, add_sub_cancel]
  have hzero : ∀ (g : ℂ ≃ₜ ℂ) q, l q.1 = 0 → susp g q = q := fun g q hq => by simp [susp, hq]
  have hinv : ∀ (g : ℂ ≃ₜ ℂ) q, susp g.symm (susp g q) = q := fun g q => by
    by_cases hq : l q.1 = 0
    · rw [hzero g q hq, hzero g.symm q hq]
    · rw [hval g q hq, hval g.symm (q.1, l q.1 • g ((l q.1)⁻¹ • q.2)) hq]
      simp only [smul_smul, inv_mul_cancel₀ hq, one_smul, Homeomorph.symm_apply_apply,
        mul_inv_cancel₀ hq]
  have hcont : ∀ g : ℂ ≃ₜ ℂ, (∃ C, ∀ z, ‖g z - z‖ ≤ C) → Continuous (susp g) := fun g hg => by
    obtain ⟨C, hC⟩ := hg
    have hl' : Continuous fun q : ℝ × ℂ => l q.1 := hlc.comp continuous_fst
    refine continuous_fst.prodMk (continuous_snd.add (continuous_iff_continuousAt.2 fun q => ?_))
    by_cases hq : l q.1 = 0
    · unfold ContinuousAt
      simp only [hq, zero_smul]
      refine squeeze_zero_norm (fun p => ?_) (a := fun p : ℝ × ℂ => l p.1 * C) ?_
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hl0 _)]
        exact mul_le_mul_of_nonneg_left (hC _) (hl0 _)
      · simpa [hq] using (hl'.mul continuous_const).tendsto q (f := fun p => l p.1 * C)
    · have h₁ : ContinuousAt (fun p : ℝ × ℂ => (l p.1)⁻¹ • p.2) q :=
        (hl'.continuousAt.inv₀ hq).smul continuous_snd.continuousAt
      exact hl'.continuousAt.smul ((g.continuous.continuousAt.comp h₁).sub h₁)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (h.continuous.sub continuous_id).continuousOn
  have hbd : ∀ z, ‖h z - z‖ ≤ max C 0 := fun z => by
    by_cases hz : h z = z
    · simp [hz]
    · exact (hC z (mem_closedBall_zero_iff.2 (hR z hz))).trans (le_max_left _ _)
  let H : ℝ × ℂ ≃ₜ ℝ × ℂ :=
    { toFun := susp h
      invFun := susp h.symm
      left_inv := hinv h
      right_inv := fun q => by simpa using hinv h.symm q
      continuous_toFun := hcont h ⟨_, hbd⟩
      continuous_invFun := hcont h.symm ⟨_, fun z =>
        (by rw [h.apply_symm_apply, norm_sub_rev] : ‖h.symm z - z‖ =
          ‖h (h.symm z) - h.symm z‖).trans_le
          (hbd (h.symm z))⟩ }
  refine ⟨H, ?_, ?_, fun t ht z => ?_⟩
  · obtain ⟨A, hA⟩ := hK
    let L : Option (Fin K) → (ℝ × ℂ) × ℝ →ᵃ[ℝ] ℝ × ℂ := fun o => o.elim
      (LinearMap.fst ℝ (ℝ × ℂ) ℝ).toAffineMap fun i =>
      ((LinearMap.fst ℝ ℝ ℂ ∘ₗ LinearMap.fst ℝ (ℝ × ℂ) ℝ).prod
        ((A i).linear ∘ₗ LinearMap.snd ℝ ℝ ℂ ∘ₗ LinearMap.fst ℝ (ℝ × ℂ) ℝ +
          (LinearMap.snd ℝ (ℝ × ℂ) ℝ).smulRight (A i 0))).toAffineMap
    have hlp : HasPiecesOn 4 (fun q : ℝ × ℂ => l q.1) univ := by
      refine (hasPiecesOn_max (K := 1) (hasPiecesOn_const (0 : ℝ)) (hasPiecesOn_min (K := 1)
        (hasPiecesOn_const (1 : ℝ)) (hasPiecesOn_min ?_ ?_))).mono (le_refl (1 + (1 + (1 + 1))))
      · exact (hasPiecesOn_affine (AffineMap.const ℝ (ℝ × ℂ) (1 - a) +
          (LinearMap.fst ℝ ℝ ℂ).toAffineMap) univ).congr fun q _ => by simp; ring
      · exact (hasPiecesOn_affine (AffineMap.const ℝ (ℝ × ℂ) (c + 1) -
          (LinearMap.fst ℝ ℝ ℂ).toAffineMap) univ).congr fun q _ => by simp
    refine (hasPiecesOn_of_cover (fun o q => L o (q, l q.1)) (fun _ => univ) (fun o =>
      (hasPiecesOn_affine₂ hasPieces_one_id hlp (L o)).mono (le_of_eq (one_mul 4)))
      fun q _ => ?_).mono (by simp)
    by_cases hq : l q.1 = 0
    · exact ⟨none, mem_univ _, (hzero h q hq).trans rfl⟩
    obtain ⟨i, hi⟩ := hA ((l q.1)⁻¹ • q.2) (mem_univ _)
    refine ⟨some i, mem_univ _, (hval h q hq).trans ?_⟩
    rw [hi, congrFun (A i).decomp]
    simp [L, smul_add, smul_smul, mul_inv_cancel₀ hq, -Complex.real_smul]
  · refine isBounded_iff_forall_norm_le.2 ⟨max (|a| + |c| + 1) |R|, fun q hq => ?_⟩
    have hq0 : l q.1 ≠ 0 := fun e => hq (hzero h q e)
    have hpos : 0 < l q.1 := (hl0 _).lt_of_ne' hq0
    have hmv : h ((l q.1)⁻¹ • q.2) ≠ (l q.1)⁻¹ • q.2 := fun e => hq (by
      show susp h q = q
      simp only [susp, e, sub_self, smul_zero, add_zero])
    have h₂ : ‖q.2‖ ≤ |R| := by
      have := hR _ hmv
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_le_iff₀ hpos] at this
      exact this.trans ((mul_le_mul_of_nonneg_left (le_abs_self R) hpos.le).trans
        (mul_le_of_le_one_left (abs_nonneg R) (hl1 _)))
    have h₁ : |q.1| ≤ |a| + |c| + 1 := by
      have h' : 0 < min 1 (min (q.1 - a + 1) (c + 1 - q.1)) := by
        simpa [hl, lt_max_iff] using hpos
      simp only [lt_min_iff] at h'
      rw [abs_le]
      constructor <;> linarith [neg_abs_le a, le_abs_self c, abs_nonneg a, abs_nonneg c, h'.2.1,
        h'.2.2]
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le_max h₁ h₂
  · have : l t = 1 := by
      simp only [hl]
      rw [min_eq_left (le_min (by linarith [ht.1]) (by linarith [ht.2])), max_eq_right zero_le_one]
    show susp h (t, z) = _
    simp [susp, this]

/-- An affine basis from points and affine functions that are their coordinates. -/
theorem exists_affineBasis_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E + 1 = n) (p : Fin n → E)
    (f : Fin n → E →ᵃ[ℝ] ℝ) (h : ∀ i j, f i (p j) = if i = j then 1 else 0) :
    ∃ b : AffineBasis (Fin n) ℝ E, ⇑b = p ∧ ∀ i, b.coord i = f i := by
  have hind : AffineIndependent ℝ p := by
    refine (affineIndependent_iff_of_fintype ℝ p).2 fun w hw h0 i => ?_
    rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h0
    have hc := congrArg (f i).linear h0
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hc
    have e : ∀ j, (f i).linear (p j) = f i (p j) - f i 0 := fun j => by
      simpa using (f i).linearMap_vsub (p j) 0
    simp only [e, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, sub_zero, h,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hc
    exact hc
  have htot : affineSpan ℝ (range p) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hn])
  let b : AffineBasis (Fin n) ℝ E := ⟨p, hind, htot⟩
  refine ⟨b, rfl, fun i => AffineMap.ext_on htot ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [h i j]
  exact b.coord_apply i j

/-- A tetrahedron is where its coordinates are not negative, and one vanishes on its surface. -/
theorem frontier_convexHull_range {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (b : AffineBasis ι ℝ E) :
    frontier (convexHull ℝ (range b)) = {x | (∀ i, 0 ≤ b.coord i x) ∧ ∃ i, b.coord i x = 0} := by
  rw [((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_eq, b.interior_convexHull,
    b.convexHull_eq_nonneg_coord]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_forall, not_lt, and_congr_right_iff]
  exact fun h => ⟨fun ⟨i, hi⟩ => ⟨i, le_antisymm hi (h i)⟩, fun ⟨i, hi⟩ => ⟨i, hi.le⟩⟩

/-- A combination of three of the points lies in their hull. -/
theorem mem_convexHull_of_three {E : Type*} [AddCommGroup E] [Module ℝ E] {t : Finset E}
    {q p₁ p₂ p₃ : E} {w₁ w₂ w₃ : ℝ} (m₁ : p₁ ∈ t) (m₂ : p₂ ∈ t) (m₃ : p₃ ∈ t) (h₁ : 0 ≤ w₁)
    (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (hw : w₁ + w₂ + w₃ = 1)
    (hq : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = q) : q ∈ convexHull ℝ (t : Set E) := by
  have := (convex_convexHull ℝ (t : Set E)).sum_mem (t := (Finset.univ : Finset (Fin 3)))
    (w := ![w₁, w₂, w₃]) (z := ![p₁, p₂, p₃]) (fun i _ => by fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three] using hw)
    fun i _ => by fin_cases i <;> exact subset_convexHull ℝ _ (by assumption)
  simpa [Fin.sum_univ_three, hq] using this

/-- The surface of the prism over a triangle by the height between nought and one and the
coordinates in the triangle. -/
theorem mem_prismSurface_triangle (B : AffineBasis (Fin 3) ℝ ℂ) {a c : ℝ} (hac : a < c)
    (q : ℝ × ℂ) :
    q ∈ prismSurface a c {z | coneLevel B z = 1} ↔
      (0 ≤ B.coord 0 q.2 ∧ 0 ≤ B.coord 1 q.2 ∧ 0 ≤ B.coord 2 q.2) ∧
        0 ≤ (q.1 - a) / (c - a) ∧ (q.1 - a) / (c - a) ≤ 1 ∧
          ((q.1 - a) / (c - a) = 0 ∨ (q.1 - a) / (c - a) = 1 ∨ B.coord 0 q.2 = 0 ∨
            B.coord 1 q.2 = 0 ∨ B.coord 2 q.2 = 0) := by
  have hpos : 0 < c - a := sub_pos.2 hac
  have hrim : {z | coneLevel B z = 1} = frontier (convexHull ℝ (range B)) := by
    ext z
    rw [frontier_convexHull_range]
    exact Plane.coneLevel_eq_one_iff' B
  have hcell : Jordan.cell {z | coneLevel B z = 1} = convexHull ℝ (range B) := by
    rw [hrim]
    refine Jordan.cell_frontier_of_convex (convex_convexHull ℝ _)
      ((finite_range B).isCompact_convexHull ℝ) ?_
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact B.tot
  have h₁ : 0 ≤ (q.1 - a) / (c - a) ↔ a ≤ q.1 := by rw [le_div_iff₀ hpos, zero_mul, sub_nonneg]
  have h₂ : (q.1 - a) / (c - a) ≤ 1 ↔ q.1 ≤ c := by rw [div_le_one hpos]; simp
  have h₃ : (q.1 - a) / (c - a) = 0 ↔ q.1 = a := by simp [hpos.ne', sub_eq_zero]
  have h₄ : (q.1 - a) / (c - a) = 1 ↔ q.1 = c := by rw [div_eq_one_iff_eq hpos.ne']; simp
  rw [prismSurface, hcell, B.convexHull_eq_nonneg_coord]
  simp only [h₁, h₂, h₃, h₄, mem_union, mem_prod, mem_Icc, mem_insert_iff,
    mem_singleton_iff, mem_ofPred_eq, Plane.coneLevel_eq_one_iff',
    Fin.forall_fin_succ, Fin.exists_fin_succ, IsEmpty.forall_iff, IsEmpty.exists_iff,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_true, or_false]
  constructor
  · rintro (⟨⟨e₁, e₂⟩, h, e⟩ | ⟨e | e, h⟩)
    exacts [⟨h, e₁, e₂, .inr (.inr e)⟩, ⟨h, e.ge, e ▸ hac.le, .inl e⟩,
      ⟨h, e ▸ hac.le, e.le, .inr (.inl e)⟩]
  · rintro ⟨h, e₁, e₂, e | e | e⟩
    exacts [.inr ⟨.inl e, h⟩, .inr ⟨.inr e, h⟩, .inl ⟨⟨e₁, e₂⟩, h, e⟩]

/-- **A triangular prism goes to a tetrahedron** by two moves across tetrahedra. -/
theorem exists_triangularPrism_tetrahedron (B : AffineBasis (Fin 3) ℝ ℂ) {a c : ℝ} (hac : a < c) :
    ∃ (H : ℝ × ℂ ≃ₜ ℝ × ℂ) (b : AffineBasis (Fin 4) ℝ (ℝ × ℂ)), HasPieces 49 H ∧
      Bornology.IsBounded {q | H q ≠ q} ∧
      H '' prismSurface a c {z | coneLevel B z = 1} = frontier (convexHull ℝ (range b)) := by
  classical
  have hfin : Module.finrank ℝ (ℝ × ℂ) + 1 = 4 := by simp [Complex.finrank_real_complex]
  -- the height between nought and one, and the coordinates in the triangle
  let τ : ℝ × ℂ →ᵃ[ℝ] ℝ := (c - a)⁻¹ • ((LinearMap.fst ℝ ℝ ℂ).toAffineMap -
    AffineMap.const ℝ (ℝ × ℂ) a)
  let u : Fin 3 → ℝ × ℂ →ᵃ[ℝ] ℝ := fun i => (B.coord i).comp (LinearMap.snd ℝ ℝ ℂ).toAffineMap
  have hsum : ∀ q, u 0 q + u 1 q + u 2 q = 1 := fun q => Plane.coord_sum B q.2
  let A : Fin 3 → ℝ × ℂ := fun i => (a, B i)
  let C : Fin 3 → ℝ × ℂ := fun i => (c, B i)
  have hne : c - a ≠ 0 := (sub_pos.2 hac).ne'
  have hvA : ∀ i, τ (A i) = 0 ∧ ∀ j, u j (A i) = if j = i then 1 else 0 := fun i =>
    ⟨by simp [τ, A], fun j => by simp [u, A, B.coord_apply]⟩
  have hvC : ∀ i, τ (C i) = 1 ∧ ∀ j, u j (C i) = if j = i then 1 else 0 := fun i =>
    ⟨by simp [τ, C, hne], fun j => by simp [u, C, B.coord_apply]⟩
  have hdec : ∀ q : ℝ × ℂ, q.1 = (1 - τ q) * a + τ q * c ∧
      q.2 = u 0 q • B 0 + u 1 q • B 1 + u 2 q • B 2 := fun q => by
    refine ⟨by simp [τ]; field_simp; ring, ?_⟩
    conv_lhs => rw [← B.linear_combination_coord_eq_self q.2, Fin.sum_univ_three]
    rfl
  -- the three tetrahedra
  obtain ⟨b₀, -, hb₀⟩ := exists_affineBasis_coord hfin ![A 0, A 1, A 2, C 0]
    ![u 0 - τ, u 1, u 2, τ] fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hvA, hvC]
  obtain ⟨b₁, -, hb₁⟩ := exists_affineBasis_coord hfin ![A 1, A 2, C 0, C 1]
    ![u 0 + u 1 - τ, u 2, u 0, τ - u 0] fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hvA, hvC]
  obtain ⟨b₂, -, hb₂⟩ := exists_affineBasis_coord hfin ![A 2, C 0, C 1, C 2]
    ![AffineMap.const ℝ (ℝ × ℂ) 1 - τ, u 0, u 1, τ - u 0 - u 1] fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hvA, hvC]
  have hc₀ : ∀ q, ((∀ i, 0 ≤ b₀.coord i q) ↔ τ q ≤ u 0 q ∧ 0 ≤ u 1 q ∧ 0 ≤ u 2 q ∧ 0 ≤ τ q) ∧
      ((∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), b₀.coord i q = 0) ↔
        u 1 q = 0 ∨ u 2 q = 0 ∨ τ q = 0) ∧
      ((∃ i ∈ ({0} : Finset (Fin 4)), b₀.coord i q = 0) ↔ u 0 q = τ q) := fun q =>
    ⟨⟨fun h => ⟨sub_nonneg.1 (by simpa [hb₀] using h 0), by simpa [hb₀] using h 1,
      by simpa [hb₀] using h 2, by simpa [hb₀] using h 3⟩,
      fun ⟨g₀, g₁, g₂, g₃⟩ i => by fin_cases i <;> simp [hb₀] <;> linarith⟩,
      by simp [hb₀], by simp [hb₀, sub_eq_zero]⟩
  have hc₁ : ∀ q, ((∀ i, 0 ≤ b₁.coord i q) ↔
        τ q ≤ u 0 q + u 1 q ∧ 0 ≤ u 2 q ∧ 0 ≤ u 0 q ∧ u 0 q ≤ τ q) ∧
      ((∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), b₁.coord i q = 0) ↔
        u 2 q = 0 ∨ u 0 q = 0 ∨ τ q = u 0 q) ∧
      ((∃ i ∈ ({0} : Finset (Fin 4)), b₁.coord i q = 0) ↔ u 0 q + u 1 q = τ q) := fun q =>
    ⟨⟨fun h => ⟨sub_nonneg.1 (by simpa [hb₁] using h 0), by simpa [hb₁] using h 1,
      by simpa [hb₁] using h 2, sub_nonneg.1 (by simpa [hb₁] using h 3)⟩,
      fun ⟨g₀, g₁, g₂, g₃⟩ i => by fin_cases i <;> simp [hb₁] <;> linarith⟩,
      by simp [hb₁, sub_eq_zero], by simp [hb₁, sub_eq_zero]⟩
  -- the faces that stay
  have hhull : ∀ (t : Finset (ℝ × ℂ)) (g : ℝ × ℂ →ᵃ[ℝ] ℝ), (∀ p ∈ t, 0 ≤ g p) →
      ∀ x ∈ convexHull ℝ (t : Set (ℝ × ℂ)), 0 ≤ g x := fun t g hg x hx =>
    convexHull_min (fun p hp => hg p hp) ((convex_Ici 0).affine_preimage g) hx
  have hzero : ∀ (t : Finset (ℝ × ℂ)) (g : ℝ × ℂ →ᵃ[ℝ] ℝ), (∀ p ∈ t, g p = 0) →
      ∀ x ∈ convexHull ℝ (t : Set (ℝ × ℂ)), g x = 0 := fun t g hg x hx =>
    le_antisymm (neg_nonneg.1 (hhull t (-g) (fun p hp => by simp [hg p hp]) x hx))
      (hhull t g (fun p hp => (hg p hp).ge) x hx)
  let T : Finset (ℝ × ℂ) := {C 0, C 1, C 2}
  let F₀ : Finset (ℝ × ℂ) := {A 1, A 2, C 1, C 2}
  let F₁ : Finset (ℝ × ℂ) := {A 2, C 0, C 2}
  let F₂ : Finset (ℝ × ℂ) := {A 1, C 0, C 1}
  let G₀ : Finset (ℝ × ℂ) := {A 2, C 1, C 2}
  have hT : ∀ x ∈ convexHull ℝ (T : Set (ℝ × ℂ)), τ x = 1 := fun x hx => by
    have := hzero T (τ - AffineMap.const ℝ (ℝ × ℂ) 1) (by simp [T, hvC]) x hx
    simpa [sub_eq_zero] using this
  have hF₀ : ∀ x ∈ convexHull ℝ (F₀ : Set (ℝ × ℂ)), u 0 x = 0 := fun x hx =>
    hzero F₀ (u 0) (by simp [F₀, hvA, hvC]) x hx
  have hF₁ : ∀ x ∈ convexHull ℝ (F₁ : Set (ℝ × ℂ)), u 1 x = 0 ∧ u 0 x ≤ τ x := fun x hx =>
    ⟨hzero F₁ (u 1) (by simp [F₁, hvA, hvC]) x hx,
      sub_nonneg.1 (hhull F₁ (τ - u 0) (by simp [F₁, hvA, hvC]) x hx)⟩
  have hF₂ : ∀ x ∈ convexHull ℝ (F₂ : Set (ℝ × ℂ)), u 2 x = 0 ∧ u 0 x ≤ τ x := fun x hx =>
    ⟨hzero F₂ (u 2) (by simp [F₂, hvA, hvC]) x hx,
      sub_nonneg.1 (hhull F₂ (τ - u 0) (by simp [F₂, hvA, hvC]) x hx)⟩
  have hG₀ : ∀ x ∈ convexHull ℝ (G₀ : Set (ℝ × ℂ)), u 0 x = 0 ∧ u 1 x ≤ τ x := fun x hx =>
    ⟨hzero G₀ (u 0) (by simp [G₀, hvA, hvC]) x hx,
      sub_nonneg.1 (hhull G₀ (τ - u 1) (by simp [G₀, hvA, hvC]) x hx)⟩
  obtain ⟨h₁, hp₁, hbd₁, hfix₁, himg₁⟩ := exists_simplexMove b₀ (Q := {1, 2, 3}) (P := {0})
    (by simp) (by simp) (by decide) {T, F₀, F₁, F₂} fun t ht x hx hpos => by
      obtain ⟨p₀, p₁, p₂, p₃⟩ := (hc₀ x).1.1 hpos
      rw [(hc₀ x).2.1, (hc₀ x).2.2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      have := hsum x
      rcases ht with rfl | rfl | rfl | rfl
      · have := hT x hx
        exact ⟨.inl (by linarith), by linarith⟩
      · have := hF₀ x hx
        exact ⟨.inr (.inr (by linarith)), by linarith⟩
      · obtain ⟨e₁, e₂⟩ := hF₁ x hx
        exact ⟨.inl e₁, by linarith⟩
      · obtain ⟨e₁, e₂⟩ := hF₂ x hx
        exact ⟨.inr (.inl e₁), by linarith⟩
  obtain ⟨h₂, hp₂, hbd₂, hfix₂, himg₂⟩ := exists_simplexMove b₁ (Q := {1, 2, 3}) (P := {0})
    (by simp) (by simp) (by decide) {T, G₀, F₁} fun t ht x hx hpos => by
      obtain ⟨p₀, p₁, p₂, p₃⟩ := (hc₁ x).1.1 hpos
      rw [(hc₁ x).2.1, (hc₁ x).2.2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      have := hsum x
      rcases ht with rfl | rfl | rfl
      · have := hT x hx
        exact ⟨.inl (by linarith), by linarith⟩
      · obtain ⟨e₁, e₂⟩ := hG₀ x hx
        exact ⟨.inr (.inl e₁), by linarith⟩
      · obtain ⟨e₁, e₂⟩ := hF₁ x hx
        exact ⟨.inr (.inr (by linarith)), by linarith⟩
  -- the surfaces at the three stages
  set R₁ : Set (ℝ × ℂ) := {q | (0 ≤ u 0 q ∧ 0 ≤ u 1 q ∧ 0 ≤ u 2 q) ∧ u 0 q ≤ τ q ∧ τ q ≤ 1 ∧
    (τ q = 1 ∨ u 0 q = 0 ∨ u 1 q = 0 ∨ u 2 q = 0)} with hR₁
  set R₂ : Set (ℝ × ℂ) := {q | (0 ≤ u 0 q ∧ 0 ≤ u 1 q ∧ 0 ≤ u 2 q) ∧ u 0 q + u 1 q ≤ τ q ∧
    τ q ≤ 1 ∧ (τ q = 1 ∨ u 0 q = 0 ∨ u 1 q = 0)} with hR₂
  have hTop : ∀ q, 0 ≤ u 0 q ∧ 0 ≤ u 1 q ∧ 0 ≤ u 2 q → τ q = 1 →
      q ∈ convexHull ℝ (T : Set (ℝ × ℂ)) := fun q ⟨g₀, g₁, g₂⟩ e => by
    refine mem_convexHull_of_three (p₁ := C 0) (p₂ := C 1) (p₃ := C 2) (by simp [T]) (by simp [T])
      (by simp [T]) g₀ g₁ g₂ (hsum q) (Prod.ext ?_ ?_)
    · rw [(hdec q).1, e]
      simp [C]
      linear_combination c * hsum q
    · rw [(hdec q).2]
      rfl
  have hSide₁ : ∀ q, 0 ≤ u 0 q → τ q ≤ 1 → u 0 q ≤ τ q → u 1 q = 0 →
      q ∈ convexHull ℝ (F₁ : Set (ℝ × ℂ)) := fun q g₀ g₃ g₄ e => by
    refine mem_convexHull_of_three (p₁ := A 2) (p₂ := C 0) (p₃ := C 2) (w₁ := 1 - τ q)
      (w₂ := u 0 q) (w₃ := τ q - u 0 q) (by simp [F₁]) (by simp [F₁]) (by simp [F₁])
      (by linarith) g₀ (by linarith) (by ring) (Prod.ext ?_ ?_)
    · rw [(hdec q).1]
      simp [A, C]
      ring
    · rw [(hdec q).2, e, show u 2 q = 1 - τ q + (τ q - u 0 q) by linarith [hsum q]]
      simp only [A, C, Prod.snd_add, Prod.smul_snd]
      module
  have hSide₀ : ∀ q, 0 ≤ u 1 q → τ q ≤ 1 → u 1 q ≤ τ q → u 0 q = 0 →
      q ∈ convexHull ℝ (G₀ : Set (ℝ × ℂ)) := fun q g₁ g₃ g₄ e => by
    refine mem_convexHull_of_three (p₁ := A 2) (p₂ := C 1) (p₃ := C 2) (w₁ := 1 - τ q)
      (w₂ := u 1 q) (w₃ := τ q - u 1 q) (by simp [G₀]) (by simp [G₀]) (by simp [G₀])
      (by linarith) g₁ (by linarith) (by ring) (Prod.ext ?_ ?_)
    · rw [(hdec q).1]
      simp [A, C]
      ring
    · rw [(hdec q).2, e, show u 2 q = 1 - τ q + (τ q - u 1 q) by linarith [hsum q]]
      simp only [A, C, Prod.snd_add, Prod.smul_snd]
      module
  have hR₁fix : ∀ q ∈ R₁, h₁ q = q := by
    rintro q ⟨⟨g₀, g₁, g₂⟩, g₃, g₄, e | e | e | e⟩
    · exact hfix₁ T (by simp) (hTop q ⟨g₀, g₁, g₂⟩ e)
    · refine hfix₁ F₀ (by simp) ?_
      rcases le_total (u 1 q) (τ q) with hle | hle
      · exact convexHull_mono (by simp [G₀, F₀, Set.subset_def]) (hSide₀ q g₁ g₄ hle e)
      · refine mem_convexHull_of_three (p₁ := A 1) (p₂ := A 2) (p₃ := C 1) (w₁ := u 1 q - τ q)
          (w₂ := u 2 q) (w₃ := τ q) (by simp [F₀]) (by simp [F₀]) (by simp [F₀]) (by linarith) g₂
          (by linarith) (by linarith [hsum q]) (Prod.ext ?_ ?_)
        · rw [(hdec q).1]
          simp [A, C]
          linear_combination a * hsum q - a * e
        · rw [(hdec q).2, e]
          simp only [A, C, Prod.snd_add, Prod.smul_snd]
          module
    · exact hfix₁ F₁ (by simp) (hSide₁ q g₀ g₄ g₃ e)
    · refine hfix₁ F₂ (by simp) (mem_convexHull_of_three (p₁ := A 1) (p₂ := C 0) (p₃ := C 1)
        (w₁ := 1 - τ q) (w₂ := u 0 q) (w₃ := τ q - u 0 q) (by simp [F₂]) (by simp [F₂])
        (by simp [F₂]) (by linarith) g₀ (by linarith) (by ring) (Prod.ext ?_ ?_))
      · rw [(hdec q).1]
        simp [A, C]
        ring
      · rw [(hdec q).2, e, show u 1 q = 1 - τ q + (τ q - u 0 q) by linarith [hsum q]]
        simp only [A, C, Prod.snd_add, Prod.smul_snd]
        module
  have hR₂fix : ∀ q ∈ R₂, h₂ q = q := by
    rintro q ⟨⟨g₀, g₁, g₂⟩, g₃, g₄, e | e | e⟩
    · exact hfix₂ T (by simp) (hTop q ⟨g₀, g₁, g₂⟩ e)
    · exact hfix₂ G₀ (by simp) (hSide₀ q g₁ g₄ (by linarith) e)
    · exact hfix₂ F₁ (by simp) (hSide₁ q g₀ g₄ (by linarith) e)
  have hpq : ∀ q : ℝ × ℂ, q ∈ prismSurface a c {z | coneLevel B z = 1} ↔
      (0 ≤ u 0 q ∧ 0 ≤ u 1 q ∧ 0 ≤ u 2 q) ∧ 0 ≤ τ q ∧ τ q ≤ 1 ∧
        (τ q = 0 ∨ τ q = 1 ∨ u 0 q = 0 ∨ u 1 q = 0 ∨ u 2 q = 0) := fun q => by
    rw [show τ q = (q.1 - a) / (c - a) by simp [τ, div_eq_inv_mul]]
    exact mem_prismSurface_triangle B hac q
  have hrim : prismSurface a c {z | coneLevel B z = 1} =
      {q | (∀ i, 0 ≤ b₀.coord i q) ∧ ∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), b₀.coord i q = 0} ∪ R₁ :=
    by
    ext q
    have := hsum q
    simp only [hpq, mem_union, mem_ofPred_eq, (hc₀ q).1, (hc₀ q).2.1, hR₁]
    constructor
    · rintro ⟨⟨g₀, g₁, g₂⟩, g₃, g₄, e⟩
      rcases le_total (τ q) (u 0 q) with hle | hle
      · refine .inl ⟨⟨hle, g₁, g₂, g₃⟩, ?_⟩
        rcases e with e | e | e | e | e
        exacts [.inr (.inr e), .inl (by linarith), .inr (.inr (by linarith)), .inl e, .inr (.inl e)]
      · refine .inr ⟨⟨g₀, g₁, g₂⟩, hle, g₄, ?_⟩
        rcases e with e | e | e | e | e
        exacts [.inr (.inl (by linarith)), .inl e, .inr (.inl e), .inr (.inr (.inl e)),
          .inr (.inr (.inr e))]
    · rintro (⟨⟨g₀, g₁, g₂, g₃⟩, e⟩ | ⟨⟨g₀, g₁, g₂⟩, g₃, g₄, e⟩)
      · refine ⟨⟨by linarith, g₁, g₂⟩, g₃, by linarith, ?_⟩
        rcases e with e | e | e
        exacts [.inr (.inr (.inr (.inl e))), .inr (.inr (.inr (.inr e))), .inl e]
      · exact ⟨⟨g₀, g₁, g₂⟩, by linarith, g₄, .inr e⟩
  have hmid : {q | (∀ i, 0 ≤ b₀.coord i q) ∧ ∃ i ∈ ({0} : Finset (Fin 4)), b₀.coord i q = 0} ∪ R₁ =
      {q | (∀ i, 0 ≤ b₁.coord i q) ∧ ∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), b₁.coord i q = 0} ∪ R₂ :=
    by
    ext q
    have := hsum q
    simp only [mem_union, mem_ofPred_eq, (hc₀ q).1, (hc₀ q).2.2, (hc₁ q).1, (hc₁ q).2.1, hR₁, hR₂]
    constructor
    · rintro (⟨⟨g₀, g₁, g₂, g₃⟩, e⟩ | ⟨⟨g₀, g₁, g₂⟩, g₃, g₄, e⟩)
      · exact .inl ⟨⟨by linarith, g₂, by linarith, e.le⟩, .inr (.inr e.symm)⟩
      rcases le_total (τ q) (u 0 q + u 1 q) with hle | hle
      · refine .inl ⟨⟨hle, g₂, g₀, g₃⟩, ?_⟩
        rcases e with e | e | e | e
        exacts [.inl (by linarith), .inr (.inl e), .inr (.inr (by linarith)), .inl e]
      · refine .inr ⟨⟨g₀, g₁, g₂⟩, hle, g₄, ?_⟩
        rcases e with e | e | e | e
        exacts [.inl e, .inr (.inl e), .inr (.inr e), .inl (by linarith)]
    · rintro (⟨⟨g₀, g₁, g₂, g₃⟩, e⟩ | ⟨⟨g₀, g₁, g₂⟩, g₃, g₄, e⟩)
      · rcases e with e | e | e
        · exact .inr ⟨⟨g₂, by linarith, g₁⟩, g₃, by linarith, .inr (.inr (.inr e))⟩
        · exact .inr ⟨⟨g₂, by linarith, g₁⟩, g₃, by linarith, .inr (.inl e)⟩
        · exact .inl ⟨⟨e.le, by linarith, g₁, by linarith⟩, e.symm⟩
      · refine .inr ⟨⟨g₀, g₁, g₂⟩, by linarith, g₄, ?_⟩
        rcases e with e | e | e
        exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e))]
  have hlast : {q | (∀ i, 0 ≤ b₁.coord i q) ∧ ∃ i ∈ ({0} : Finset (Fin 4)), b₁.coord i q = 0} ∪ R₂ =
      frontier (convexHull ℝ (range b₂)) := by
    rw [frontier_convexHull_range]
    ext q
    have := hsum q
    have hc₂ : (∀ i, 0 ≤ b₂.coord i q) ↔
        τ q ≤ 1 ∧ 0 ≤ u 0 q ∧ 0 ≤ u 1 q ∧ u 0 q + u 1 q ≤ τ q :=
      ⟨fun h => ⟨sub_nonneg.1 (by simpa [hb₂] using h 0), by simpa [hb₂] using h 1,
        by simpa [hb₂] using h 2, by
          have := h 3
          simp [hb₂] at this
          linarith⟩,
        fun ⟨g₀, g₁, g₂, g₃⟩ i => by fin_cases i <;> simp [hb₂] <;> linarith⟩
    have he₂ : (∃ i, b₂.coord i q = 0) ↔
        τ q = 1 ∨ u 0 q = 0 ∨ u 1 q = 0 ∨ τ q = u 0 q + u 1 q := by
      simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, hb₂]
      simp [sub_eq_zero, sub_sub, eq_comm (a := (1 : ℝ))]
    simp only [mem_union, mem_ofPred_eq, (hc₁ q).1, (hc₁ q).2.2, hc₂, he₂, hR₂]
    constructor
    · rintro (⟨⟨g₀, g₁, g₂, g₃⟩, e⟩ | ⟨⟨g₀, g₁, g₂⟩, g₃, g₄, e⟩)
      · exact ⟨⟨by linarith, g₂, by linarith, e.le⟩, .inr (.inr (.inr e.symm))⟩
      · refine ⟨⟨g₄, g₀, g₁, g₃⟩, ?_⟩
        rcases e with e | e | e
        exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e))]
    · rintro ⟨⟨g₀, g₁, g₂, g₃⟩, e⟩
      have h₂ : 0 ≤ u 2 q := by linarith
      rcases e with e | e | e | e
      exacts [.inr ⟨⟨g₁, g₂, h₂⟩, g₃, g₀, .inl e⟩, .inr ⟨⟨g₁, g₂, h₂⟩, g₃, g₀, .inr (.inl e)⟩,
        .inr ⟨⟨g₁, g₂, h₂⟩, g₃, g₀, .inr (.inr e)⟩,
        .inl ⟨⟨e.le, h₂, g₁, by linarith⟩, e.symm⟩]
  refine ⟨h₁.trans h₂, b₂, (hp₂.comp hp₁).mono (by simp), isBounded_ne_trans hbd₁ hbd₂, ?_⟩
  rw [show ⇑(h₁.trans h₂) = h₂ ∘ h₁ from rfl, image_comp, hrim, image_union, himg₁,
    EqOn.image_eq_self hR₁fix, hmid,
    image_union, himg₂, EqOn.image_eq_self hR₂fix, hlast]

/-- **A vertical prism goes to a tetrahedron.** -/
theorem exists_verticalPrism_tetrahedron {m : ℕ} {v : ℕ → ℂ} (hv : Plane.IsSimple m v) {a c : ℝ}
    (hac : a < c) :
    ∃ (H : ℝ × ℂ ≃ₜ ℝ × ℂ) (b : AffineBasis (Fin 4) ℝ (ℝ × ℂ)),
      HasPieces (49 * ((6 ^ m + 1) * 4)) H ∧ Bornology.IsBounded {q | H q ≠ q} ∧
      H '' prismSurface a c (Plane.chain v 0 m) = frontier (convexHull ℝ (range b)) := by
  obtain ⟨B, h, hh, -, hhb, himg⟩ := hv.exists_bounded_straightening
  obtain ⟨G, hG, hGb, hGimg⟩ := exists_suspension h hh hhb a c
  obtain ⟨H, b, hH, hHb, hHimg⟩ := exists_triangularPrism_tetrahedron B hac
  refine ⟨G.trans H, b, hH.comp hG, isBounded_ne_trans hGb hHb, ?_⟩
  have key : ∀ (I : Set ℝ) (S : Set ℂ), I ⊆ Icc a c → G '' (I ×ˢ S) = I ×ˢ (h '' S) := by
    intro I S hI
    ext ⟨t, w⟩
    constructor
    · rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ (hGimg s (hI hs) z).symm.trans he
      exact ⟨hs, z, hz, rfl⟩
    · rintro ⟨ht, z, hz, rfl⟩
      exact ⟨(t, z), ⟨ht, hz⟩, hGimg t (hI ht) z⟩
  rw [show ⇑(G.trans H) = H ∘ G from rfl, image_comp, prismSurface, image_union, key _ _ subset_rfl,
    key _ _ (by rintro t (rfl | rfl) <;> simp [hac.le]), ← Jordan.cell_image, himg]
  exact hHimg

end LowDimensionalTopology.Tower
