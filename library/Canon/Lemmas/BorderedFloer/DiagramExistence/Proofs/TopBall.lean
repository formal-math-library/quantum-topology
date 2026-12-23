/-
The part above the middle level of a height with one maximum.
-/
import Canon.Bridge.Proofs.Manifold3.Sides.Half
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.MiddleLevel
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Recognition
import Canon.Lemmas.BorderedFloer.DiagramExistence.SaddleTubes
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace

/-!
# Above the middle level

Seen downwards from the maximum, the saddles above the middle level have slabs, whose middle rims
are the descending circles.  Outside the open slabs there is a small ball about the maximum and
the product of its sphere with an interval, so one ball; and the middle level stays connected
without the circles.

## Main definitions

* `BorderedFloer.IsUpperSlabs`: slabs and descending circles above the middle level.

## Main results

* `BorderedFloer.IsMiddleFlow.isManifold_upper`: the part above is a manifold with the middle
  level as boundary.
* `BorderedFloer.nonempty_homeomorph_closedBall`: a ball with a product over its sphere is a ball.
* `BorderedFloer.IsMiddleFlow.exists_homeomorph_ball`: a product under a small ball is a ball.
* `BorderedFloer.IsMiddleFlow.exists_isUpperSlabs`: **the slabs exist**.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}

/-- Slabs of the saddles above the middle level `c` with their descending circles `b`: they cut
what lies above the level into a ball, and the circles leave the level connected. -/
structure IsUpperSlabs (W : BordismB M N) (f : W.carrier → ℝ) (high c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) {n : ℕ} (e : Fin n → Sutured.SlabPoint → W.carrier)
    (b : Fin n → Circle → W.carrier) : Prop where
  /-- The slabs lie in the body above the level. -/
  slabsInBody : SlabsInBody e {q | c ≤ f q} {q | f q = c}
  /-- Outside the open slabs there are only balls. -/
  component_ball : ∀ z ∈ slabComplement e {q | c ≤ f q},
    Nonempty (connectedComponentIn (slabComplement e {q | c ≤ f q}) z ≃ₜ closedBall (0 : E3) 1)
  /-- The circles are smooth. -/
  contMDiff_circle : ∀ i, ContMDiff (𝓡 1) (𝓡∂ 3) ∞ (b i)
  /-- The circles have no double points. -/
  injective_circle : ∀ i, Injective (b i)
  /-- The circles are immersed. -/
  injective_mfderiv_circle : ∀ i z, Injective (mfderiv (𝓡 1) (𝓡∂ 3) (b i) z)
  /-- The circles are the middles of the rims. -/
  range_circle : ∀ i, range (b i) = middleRim e i
  /-- Together they are the points of the middle level that run into saddles above. -/
  iUnion_range_circle : (⋃ i, range (b i)) =
    {q | f q = c ∧ ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = high ∧
      Tendsto (fun t => Θ t q) atTop (𝓝 p)}
  /-- The middle level is connected without them. -/
  isConnected : IsConnected ({q | f q = c} \ ⋃ i, range (b i))

/-- A ball and a product over its sphere, meeting only along the sphere, form a ball. -/
theorem nonempty_homeomorph_closedBall {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : closedBall (0 : E3) 1 → X} {B : sphere (0 : E3) 1 × Icc (0 : ℝ) 1 → X}
    (hA : Continuous A) (hAi : Injective A) (hB : Continuous B) (hBi : Injective B)
    (h0 : ∀ u, B (u, 0) = A ⟨u, sphere_subset_closedBall u.2⟩)
    (hsep : ∀ u t, B (u, t) ∈ range A → t = 0) :
    Nonempty (↥(range A ∪ range B) ≃ₜ closedBall (0 : E3) 1) := by
  classical
  have hin : ∀ x : closedBall (0 : E3) 1, ‖(x : E3)‖ ≤ 1 / 2 →
      (2 : ℝ) • (x : E3) ∈ closedBall (0 : E3) 1 := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    linarith
  have hdir : ∀ x : E3, 1 / 2 ≤ ‖x‖ → ‖x‖⁻¹ • x ∈ sphere (0 : E3) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (by linarith)]
  have hpar : ∀ x : closedBall (0 : E3) 1, 1 / 2 ≤ ‖(x : E3)‖ →
      2 * ‖(x : E3)‖ - 1 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith, by linarith [mem_closedBall_zero_iff.1 x.2]⟩
  let shell : closedBall (0 : E3) 1 → X := fun x =>
    if hx : 1 / 2 ≤ ‖(x : E3)‖ then B (⟨_, hdir _ hx⟩, ⟨_, hpar x hx⟩) else A x
  let core : closedBall (0 : E3) 1 → X := fun x =>
    if hx : ‖(x : E3)‖ ≤ 1 / 2 then A ⟨_, hin x hx⟩ else A x
  let h : closedBall (0 : E3) 1 → X := fun x =>
    if ‖(x : E3)‖ ≤ 1 / 2 then core x else shell x
  have hshell : ContinuousOn shell {x | 1 / 2 ≤ ‖(x : E3)‖} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hB.comp (f := fun x : {x : closedBall (0 : E3) 1 | 1 / 2 ≤ ‖(x : E3)‖} =>
      ((⟨_, hdir _ x.2⟩ : sphere (0 : E3) 1), (⟨_, hpar _ x.2⟩ : Icc (0 : ℝ) 1)))
      (Continuous.prodMk ?_ ?_)).congr fun x => ?_
    rotate_left 2
    · simp only [Set.domRestrict_apply, shell, comp_apply]
      rw [dif_pos (show 1 / 2 ≤ ‖(x.1 : E3)‖ from x.2)]
    · exact Continuous.subtype_mk (((by fun_prop : Continuous fun x : {x : closedBall (0 : E3) 1 |
        1 / 2 ≤ ‖(x : E3)‖} => ‖(x.1 : E3)‖).inv₀ fun x => ne_of_gt (by
          linarith [show 1 / 2 ≤ ‖(x.1 : E3)‖ from x.2])).smul (by fun_prop)) _
    · fun_prop
  have hcore : ContinuousOn core {x | ‖(x : E3)‖ ≤ 1 / 2} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hA.comp (f := fun x : {x : closedBall (0 : E3) 1 | ‖(x : E3)‖ ≤ 1 / 2} =>
      (⟨_, hin _ x.2⟩ : closedBall (0 : E3) 1)) (by fun_prop)).congr fun x => ?_
    simp only [Set.domRestrict_apply, core, comp_apply]
    rw [dif_pos (show ‖(x.1 : E3)‖ ≤ 1 / 2 from x.2)]
  have heq : ∀ x : closedBall (0 : E3) 1, ‖(x : E3)‖ = 1 / 2 → core x = shell x := fun x hx => by
    simp only [core, shell, dif_pos hx.le, dif_pos hx.ge]
    rw [show (⟨2 * ‖(x : E3)‖ - 1, hpar x hx.ge⟩ : Icc (0 : ℝ) 1) = 0 from
      Subtype.ext (by show 2 * ‖(x : E3)‖ - 1 = 0; linarith), h0]
    exact congrArg A (Subtype.ext (by simp [hx]))
  have hc : Continuous h :=
    continuous_if_le (by fun_prop) continuous_const hcore hshell fun x hx => heq x hx
  have hout : ∀ x : closedBall (0 : E3) 1, ¬‖(x : E3)‖ ≤ 1 / 2 →
      h x ∉ range A := fun x hx hmem => by
    have hx' := (not_le.1 hx).le
    simp only [h, shell, if_neg hx, dif_pos hx'] at hmem
    have h1 := congrArg Subtype.val (hsep _ _ hmem)
    simp only [Set.Icc.coe_zero] at h1
    linarith [not_le.1 hx]
  have hins : ∀ x : closedBall (0 : E3) 1, ‖(x : E3)‖ ≤ 1 / 2 → h x ∈ range A := fun x hx => by
    simp only [h, core, if_pos hx, dif_pos hx]
    exact mem_range_self _
  have hinj : Injective h := fun x y he => by
    by_cases hx : ‖(x : E3)‖ ≤ 1 / 2 <;> by_cases hy : ‖(y : E3)‖ ≤ 1 / 2
    · simp only [h, core, if_pos hx, if_pos hy, dif_pos hx, dif_pos hy] at he
      exact Subtype.ext (smul_right_injective E3 (two_ne_zero' ℝ)
        (congrArg Subtype.val (hAi he)))
    · exact absurd (he ▸ hins x hx) (hout y hy)
    · exact absurd (he.symm ▸ hins y hy) (hout x hx)
    · simp only [h, shell, if_neg hx, if_neg hy, dif_pos (not_le.1 hx).le,
        dif_pos (not_le.1 hy).le] at he
      have h1 := hBi he
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h1
      have hn : ‖(x : E3)‖ = ‖(y : E3)‖ := by linarith [h1.2]
      rw [hn] at h1
      exact Subtype.ext (smul_right_injective E3
        (inv_ne_zero (ne_of_gt (by linarith [not_le.1 hy]))) h1.1)
  have hrange : range h = range A ∪ range B := by
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      by_cases hx : ‖(x : E3)‖ ≤ 1 / 2
      · exact .inl (hins x hx)
      · simp only [h, shell, if_neg hx, dif_pos (not_le.1 hx).le]
        exact .inr (mem_range_self _)
    · rintro _ ⟨z, rfl⟩
      have hz : ‖(1 / 2 : ℝ) • (z : E3)‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [mem_closedBall_zero_iff.1 z.2]
      refine ⟨⟨(1 / 2 : ℝ) • (z : E3), mem_closedBall_zero_iff.2 (by linarith)⟩, ?_⟩
      simp only [h, core, if_pos hz, dif_pos hz]
      exact congrArg A (Subtype.ext (by simp [smul_smul]))
    · rintro _ ⟨⟨u, t⟩, rfl⟩
      have ht : 0 ≤ (1 + (t : ℝ)) / 2 := by linarith [t.2.1]
      have hz : ‖((1 + (t : ℝ)) / 2) • (u : E3)‖ = (1 + (t : ℝ)) / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht, mem_sphere_zero_iff_norm.1 u.2, mul_one]
      set x : closedBall (0 : E3) 1 := ⟨((1 + (t : ℝ)) / 2) • (u : E3),
        mem_closedBall_zero_iff.2 (by linarith [t.2.2])⟩
      have hx : 1 / 2 ≤ ‖(x : E3)‖ := hz.symm ▸ by linarith [t.2.1]
      refine ⟨x, ?_⟩
      have h1 : h x = shell x := by
        simp only [h]
        split_ifs with h2
        · exact heq x (le_antisymm h2 hx)
        · rfl
      rw [h1]
      simp only [shell, dif_pos hx]
      refine congrArg B (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · show ‖((1 + (t : ℝ)) / 2) • (u : E3)‖⁻¹ • ((1 + (t : ℝ)) / 2) • (u : E3) = u
        rw [hz, inv_smul_smul₀ (ne_of_gt (by linarith [t.2.1]))]
      · show 2 * ‖((1 + (t : ℝ)) / 2) • (u : E3)‖ - 1 = t
        rw [hz]
        ring
  exact ⟨((hc.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).symm⟩

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)

include F

omit [IsEmpty N.carrier] in
/-- Between the lower value and the maximum the zeros are the saddles above. -/
theorem eq_high_of_mem_Ioo {q : W.carrier} (hq : f q ∈ Ioo low (f top)) (hv : v' q = 0) :
    Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = high := by
  obtain ⟨hc, rfl | h | ⟨h, -⟩⟩ := F.critical_of_zero
    ((F.height.pos.trans F.height.lt_low).trans hq.1) hv
  · exact absurd hq.2 (lt_irrefl _)
  · exact absurd h hq.1.ne'
  · exact ⟨hc, h⟩

/-- What lies above the middle level is a manifold with the level as boundary. -/
theorem isManifold_upper : IsTopologicalManifoldWithBoundary 3 {q | c ≤ f q} ∧
    Subtype.val '' manifoldBoundary 3 {q | c ≤ f q} = {q | f q = c} := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  have hfc := F.height.contMDiff.continuous
  have hU : {q | c ≤ f q} = {q | q ∈ {q | 0 < f q} ∧ 0 ≤ f q - c} := Set.ext fun q =>
    ⟨fun h => ⟨F.middle_pos.trans_le h, sub_nonneg.2 h⟩, fun h => sub_nonneg.1 h.2⟩
  obtain ⟨h1, h2⟩ := SurfaceSide.isManifold_side (N := {q | 0 < f q}) (S := {q | f q = c})
    (f := fun q => f q - c) (isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3))
    (isOpen_lt continuous_const hfc) (hfc.sub continuous_const).continuousOn
    (fun q _ => sub_eq_zero) fun s hs => by
      have hdf : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f s ≠ 0 := fun h0 => F.field_middle hs
        ((F.eq_zero_iff s).2 (.inr
        ⟨F.height.contMDiff.contMDiffAt.mdifferentiableAt (by simp), h0⟩))
      obtain ⟨Φ, hsΦ, hint, -, -, hΦ⟩ :=
        Sutured.exists_levelChart F.height.contMDiff (F.middle_mem_interior hs) hdf
      refine ⟨Φ.trans ((Homeomorph.prodComm ℝ ℂ).toOpenPartialHomeomorph.trans
        (((Complex.orthonormalBasisOneI.repr.toHomeomorph).toOpenPartialHomeomorph.trans
          euclideanToHalfSpace).prod (Homeomorph.addRight (-c)).toOpenPartialHomeomorph)),
        ?_, fun x hx => ?_, fun x hx => ?_⟩
      · simp [hsΦ, euclideanToHalfSpace]
      · exact (F.height.isInteriorPoint_iff x).1 (hint hx.1)
      · have e : (Φ x).1 = f x := hΦ x hx.1
        simp [e, sub_eq_add_neg]
  rw [← hU] at h1
  refine ⟨h1, Set.ext fun q => ?_⟩
  have key : ∀ (A : Set W.carrier) (hA : A = {q | q ∈ {q | 0 < f q} ∧ 0 ≤ f q - c}) (x : A),
      x ∈ manifoldBoundary 3 A ↔ f x = c := by
    rintro A rfl x
    rw [h2 x]
    refine or_iff_left fun hb => hb ?_
    exact (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) (x : W.carrier)).1
      ((F.height.isInteriorPoint_iff _).2 x.2.1)
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key _ hU x).1 hx
  · exact fun hq => ⟨⟨q, ge_of_eq hq⟩, (key _ hU _).2 hq, rfl⟩

omit [IsEmpty N.carrier] F in
/-- A product over the sphere of a small ball, glued to the ball, is a ball. -/
theorem exists_homeomorph_ball {a ρ : ℝ} {φ : OpenPartialHomeomorph W.carrier E3} (hρ : 0 < ρ)
    (hρK : closedBall 0 ρ ⊆ φ.target) (hcap : {q | a ≤ f q} = φ.symm '' closedBall 0 ρ)
    (hfφ : ∀ x ∈ closedBall 0 ρ, f (φ.symm x) = f top - ‖x‖ ^ 2) (hρ2 : ρ ^ 2 = f top - a)
    {τ : W.carrier → ℝ} {S : Set W.carrier} (hτ : ∀ y, f y = a → τ y < a)
    (H : {y : W.carrier // f y = a} × Icc (0 : ℝ) 1 ≃ₜ S)
    (hH0 : ∀ y, (H (y, 0) : W.carrier) = y)
    (hfH : ∀ z, f (H z) = a + (z.2 : ℝ) * (τ z.1 - a)) :
    Nonempty (↥(S ∪ {q | a ≤ f q}) ≃ₜ closedBall (0 : E3) 1) := by
  have hn : ∀ x : E3, ‖x‖ ≤ 1 → ρ • x ∈ closedBall (0 : E3) ρ := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le hx
  set A : closedBall (0 : E3) 1 → W.carrier := fun x => φ.symm (ρ • (x : E3)) with hA
  have hAc : Continuous A := φ.continuousOn_symm.comp_continuous (by fun_prop) fun x =>
    hρK (hn _ (mem_closedBall_zero_iff.1 x.2))
  have hAi : Injective A := fun x y e => Subtype.ext (smul_right_injective E3 hρ.ne'
    (φ.symm.injOn (hρK (hn _ (mem_closedBall_zero_iff.1 x.2)))
      (hρK (hn _ (mem_closedBall_zero_iff.1 y.2))) e))
  have hAr : range A = {q | a ≤ f q} := by
    rw [hcap]
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, hn _ (mem_closedBall_zero_iff.1 x.2), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨ρ⁻¹ • u, ?_⟩, by simp [A, smul_smul, mul_inv_cancel₀ hρ.ne']⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
        inv_mul_le_iff₀ hρ, mul_one]
      exact mem_closedBall_zero_iff.1 hu
  set L : sphere (0 : E3) 1 → {y : W.carrier // f y = a} := fun u =>
    ⟨A ⟨u, sphere_subset_closedBall u.2⟩, by
      rw [hA, hfφ _ (hn _ (mem_sphere_zero_iff_norm.1 u.2).le), norm_smul,
        mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg hρ.le, hρ2]
      ring⟩ with hL
  have hLc : Continuous L := by fun_prop
  have hLi : Injective L := fun u u' e => Subtype.ext <|
    congrArg (fun x : closedBall (0 : E3) 1 => (x : E3)) (hAi (congrArg Subtype.val e))
  have hLs : Surjective L := fun ⟨y, hy⟩ => by
    obtain ⟨⟨x, hx⟩, rfl⟩ : y ∈ range A := hAr ▸ hy.ge
    have h1 := hfφ _ (hn x (mem_closedBall_zero_iff.1 hx))
    rw [show f (φ.symm (ρ • x)) = a from hy, norm_smul, Real.norm_of_nonneg hρ.le] at h1
    have h2 : ρ * ‖x‖ = ρ :=
      (pow_left_inj₀ (by positivity) hρ.le two_ne_zero).1 (by linarith)
    exact ⟨⟨x, mem_sphere_zero_iff_norm.2 (mul_left_cancel₀ hρ.ne' (h2.trans (mul_one ρ).symm))⟩,
      rfl⟩
  set B : sphere (0 : E3) 1 × Icc (0 : ℝ) 1 → W.carrier := fun z => H (L z.1, z.2) with hB
  have hBi : Injective B := fun z z' e => by
    have h1 := H.injective (Subtype.ext e)
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (hLi h1.1) h1.2
  have hBr : range B = S := by
    ext q
    refine ⟨fun ⟨z, hz⟩ => hz ▸ (H _).2, fun hq => ?_⟩
    obtain ⟨⟨y, t⟩, hy⟩ := H.surjective ⟨q, hq⟩
    obtain ⟨u, rfl⟩ := hLs y
    exact ⟨(u, t), congrArg Subtype.val hy⟩
  rw [← hAr, ← hBr, union_comm]
  refine nonempty_homeomorph_closedBall hAc hAi (by fun_prop) hBi (fun u => hH0 _)
    fun u t ht => ?_
  have h1 : a ≤ f (B (u, t)) := hAr.subset ht
  rw [show f (B (u, t)) = _ from hfH _] at h1
  have h2 := hτ _ (L u).2
  exact Subtype.ext (le_antisymm (show (t : ℝ) ≤ 0 by nlinarith) t.2.1)

/-- **The slabs above the middle level exist.** -/
theorem exists_isUpperSlabs :
    ∃ (n : ℕ) (e : Fin n → Sutured.SlabPoint → W.carrier) (b : Fin n → Circle → W.carrier),
      IsUpperSlabs W f high c Θ e b := by
  obtain ⟨hlc, hch⟩ := F.mem
  obtain ⟨a, ρ, φ, ⟨hha, hat⟩, hρ, -, -, hρK, hcap, hfφ, hρ2⟩ := F.exists_topSphere
  obtain ⟨n, p, Φ, hp, hΦ, hrange⟩ := F.exists_saddles_upper
  have hhigh : ∀ j, Canon.IsCriticalPoint (𝓡∂ 3) f (p j) ∧ f (p j) = high := fun j =>
    hrange.subset (mem_range_self j)
  set g : W.carrier → ℝ := fun q => -(f q - c)
  set Ψ : ℝ → W.carrier → W.carrier := fun t q => Θ (-t) q
  set β := -(a - c)
  obtain ⟨r, η, htube, -⟩ := Sutured.exists_isSaddleTube (β := β) (c := -(high - c))
    F.flow.neg hΦ hp (fun q hq hv => hrange ▸ F.eq_high_of_mem_Ioo
      ⟨by linarith [hq.2], by linarith [hq.1]⟩ (neg_eq_zero.1 hv))
    (fun j => congrArg (fun x => -(x - c)) (hhigh j).2) (by simp only [β]; linarith)
    (by linarith) isOpen_univ fun _ _ _ _ => mem_univ _
  set e := Sutured.saddleSlab g Ψ (fun _ => 2) Φ r η
  have hfe : ∀ i w, f (e i w) ∈ Ico c a := fun i w => by
    obtain ⟨h1, h2⟩ := (htube.saddleSlab_height i w).1
    simp only [β] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hiff : ∀ i w, f (e i w) = c ↔ ‖(w.1 : E2)‖ = 1 := fun i w => by
    rw [← (htube.saddleSlab_height i w).2]
    exact ⟨fun h => neg_eq_zero.2 (sub_eq_zero.2 h), fun h => sub_eq_zero.1 (neg_eq_zero.1 h)⟩
  have hcircle : ∀ i, ∃ L : Circle → W.carrier, ContMDiff (𝓡 1) (𝓡∂ 3) ∞ L ∧ Injective L ∧
      (∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 3) L z)) ∧
      range L = {q | q ∈ (𝓡∂ 3).interior W.carrier ∧ g q = 0 ∧
        Tendsto (fun t => Ψ t q) atBot (𝓝 (p i))} := fun i => by
    refine (hΦ i).exists_ascendingCircle F.flow.neg
      (by simp only [g, (hhigh i).2]; linarith) fun q h1 h2 hv => ?_
    simp only [g, (hhigh i).2] at h1 h2
    have := (F.eq_high_of_mem_Ioo (q := q) ⟨by linarith, by linarith⟩ (neg_eq_zero.1 hv)).2
    linarith
  choose b hb1 hb2 hb3 hb4 using hcircle
  have hrim : ∀ i, range (b i) = middleRim e i := fun i => by
    rw [hb4 i]
    ext q
    constructor
    · rintro ⟨-, hq, hlim⟩
      obtain ⟨w, hw, he⟩ := htube.exists_slab_eq_of_tendsto i hq.le hlim
      exact ⟨w, ⟨(htube.saddleSlab_height i w).2.1 (he ▸ hq), hw⟩, he⟩
    · rintro ⟨w, ⟨hn, hw⟩, rfl⟩
      exact ⟨(F.height.isInteriorPoint_iff _).2 (F.middle_pos.trans_le (hfe i w).1),
        (htube.saddleSlab_height i w).2.2 hn, htube.tendsto_atBot_slab i hw⟩
  have hunion : (⋃ i, range (b i)) = {q | f q = c ∧ ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧
      f p = high ∧ Tendsto (fun t => Θ t q) atTop (𝓝 p)} := by
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [hb4 i] at hi
      refine ⟨by linarith [show -(f q - c) = 0 from hi.2.1], p i, (hhigh i).1, (hhigh i).2, ?_⟩
      simpa [Ψ, comp_def] using hi.2.2.comp tendsto_neg_atTop_atBot
    · rintro ⟨hq, s, hs, hsh, hlim⟩
      obtain ⟨i, rfl⟩ : s ∈ range p := hrange ▸ ⟨hs, hsh⟩
      exact ⟨i, hb4 i ▸ ⟨F.middle_mem_interior hq, by simp [g, hq],
        hlim.comp tendsto_neg_atBot_atTop⟩⟩
  obtain ⟨hman, hbd⟩ := F.isManifold_upper
  have hbody : SlabsInBody e {q | c ≤ f q} {q | f q = c} :=
    ⟨hman, (isClosed_le continuous_const F.height.contMDiff.continuous).isCompact, hbd,
      htube.isEmbedding_saddleSlab, fun i => range_subset_iff.2 fun w => (hfe i w).1, hiff,
      htube.disjoint_saddleSlab⟩
  -- the product below the ball
  obtain ⟨H, hH⟩ := htube.exists_homeomorph_slabFree
  set τ : W.carrier → ℝ := fun y => c - Sutured.faceHeight g Ψ β e y
  have hlevel : {y | g y = β} = {y | f y = a} := by
    ext y
    simp [g, β]
  have hsplit : slabComplement e {q | c ≤ f q} = Sutured.slabFree g β e ∪ {q | a ≤ f q} := by
    ext q
    constructor
    · rintro ⟨hq, hout⟩
      rcases le_total (f q) a with h | h
      · exact .inl ⟨⟨by simp only [g, β]; linarith, by
          simp only [g]; linarith [show c ≤ f q from hq]⟩,
          fun i hi => hout (mem_iUnion.2 ⟨i, hi⟩)⟩
      · exact .inr h
    · rintro (⟨hI, hout⟩ | hq)
      · exact ⟨show c ≤ f q by linarith [show -(f q - c) ≤ 0 from hI.2],
          fun hmem => (mem_iUnion.1 hmem).elim fun i hi => hout i hi⟩
      · refine ⟨(hch.le.trans hha.le).trans hq, fun hmem => ?_⟩
        obtain ⟨i, w, -, rfl⟩ := mem_iUnion.1 hmem
        exact (hfe i w).2.not_ge hq
  have hI : ∀ (y : {y : W.carrier // f y = a}), g y.1 = β := fun y => by simp [g, β, y.2]
  let H' : {y : W.carrier // f y = a} × Icc (0 : ℝ) 1 ≃ₜ Sutured.slabFree g β e :=
    ((Homeomorph.setCongr hlevel).symm.prodCongr (Homeomorph.refl _)).trans H
  have hH' : ∀ z, (H' z : W.carrier) = Sutured.levelPoint g Ψ
      (β + (z.2 : ℝ) * (Sutured.faceHeight g Ψ β e z.1 - β)) z.1 := fun z => hH _
  obtain ⟨hball⟩ := exists_homeomorph_ball hρ hρK hcap hfφ hρ2 (τ := τ)
    (fun y hy => by
      obtain ⟨h1, -⟩ := htube.faceHeight_mem y
      simp only [β] at h1
      simp only [τ]
      linarith) H'
    (fun y => by
      rw [hH']
      simp only [Set.Icc.coe_zero, zero_mul, add_zero]
      exact F.flow.neg.levelPoint_self (htube.field_ne_zero_of_eq_lower (hI y)) (hI y))
    (fun z => by
      have h1 : g (H' z) = β + (z.2 : ℝ) * (Sutured.faceHeight g Ψ β e z.1 - β) := by
        rw [hH']
        refine Sutured.IsHeightFlow.height_levelPoint (htube.exists_time_segment (hI z.1) ?_)
        have h2 := (htube.faceHeight_mem (z.1 : W.carrier)).1
        constructor <;> nlinarith [z.2.2.1, z.2.2.2]
      simp only [g, β] at h1
      simp only [τ]
      linear_combination -h1)
  have hK : slabComplement e {q | c ≤ f q} ≃ₜ closedBall (0 : E3) 1 :=
    (Homeomorph.setCongr hsplit).trans hball
  have hconn : IsPreconnected (slabComplement e {q | c ≤ f q}) := by
    have : PreconnectedSpace (closedBall (0 : E3) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    have h1 : PreconnectedSpace (slabComplement e {q | c ≤ f q}) :=
      ⟨by simpa using isPreconnected_univ.image _ hK.symm.continuous.continuousOn⟩
    exact isPreconnected_iff_preconnectedSpace.2 h1
  refine ⟨n, e, b, ⟨hbody, fun z hz => ?_, hb1, hb2, hb3, hrim, hunion, ?_, ?_⟩⟩
  · exact ⟨(Homeomorph.setCongr (subset_antisymm (connectedComponentIn_subset _ _)
      (hconn.subset_connectedComponentIn hz Subset.rfl))).trans hK⟩
  · -- a point of the level off the circles
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨u, hu⟩ := exists_norm_eq E3 hρ.le
      set y : {y : W.carrier // f y = a} := ⟨φ.symm u, by
        rw [hfφ u (mem_closedBall_zero_iff.2 hu.le), hu, hρ2]; ring⟩
      refine ⟨H' (y, 1), ?_, fun hmem => (mem_iUnion.1 hmem).elim fun i _ => i.elim0⟩
      have h0 : Sutured.faceHeight g Ψ β e y = 0 := Sutured.faceHeight_of_notMem
        fun ⟨⟨i, _⟩, _⟩ => i.elim0
      have h1 : g (H' (y, 1)) = 0 := by
        rw [hH']
        simp only [h0, Set.Icc.coe_one, one_mul, add_sub_cancel]
        exact Sutured.IsHeightFlow.height_levelPoint (htube.exists_time_segment (hI y)
          ⟨(htube.lower_lt.trans htube.neg).le, h0.ge⟩)
      simp only [g] at h1
      show f _ = c
      linarith
    · obtain ⟨u, hu⟩ := exists_norm_eq E2 zero_le_one
      set w : Sutured.SlabPoint := (⟨u, mem_closedBall_zero_iff.2 hu.le⟩, ⟨1, by norm_num⟩)
      refine ⟨e ⟨0, hn⟩ w, (hiff _ w).2 hu, fun hmem => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      rw [hrim i] at hi
      obtain ⟨w', ⟨-, hw'⟩, he⟩ := hi
      obtain ⟨-, rfl⟩ := htube.saddleSlab_injective he
      simp [w] at hw'
  · have hL : {q | f q = c} \ ⋃ i, range (b i) =
        {q | f q = c ∧ ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → f p = high →
          ¬Tendsto (fun t => Θ t q) atTop (𝓝 p)} \ ∅ := by
      rw [hunion]
      ext q
      simp only [Set.mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, not_false_eq_true, and_true]
      exact and_congr_right fun hq => ⟨fun h p h1 h2 h3 => h ⟨hq, p, h1, h2, h3⟩,
        fun h ⟨_, p, h1, h2, h3⟩ => h p h1 h2 h3⟩
    rw [hL]
    exact F.isPreconnected_middle_sdiff finite_empty

end IsMiddleFlow

end BorderedFloer
