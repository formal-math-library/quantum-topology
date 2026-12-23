/-
Generic paths of Morse functions which agree outside a compact set.
-/
import Canon.Lemmas.Manifold.CubicPerturbation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenericPath
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generic paths with compact support

On a manifold without boundary, compact or not, two Morse functions with values strictly between
`-1` and `1` which agree outside a compact set, where they have no critical point, are joined by a
family which outside a larger compact set is constant in time, keeps the bounds, and is Morse but
for finitely many times of one birth or death each.  The perturbations of the straight path are
cubic polynomials in charts cut off by bumps with compact support, taken small.

## Main results

* `Sutured.Moves.exists_path_isBirthPoint_of_compact`: the degenerate points are births.
* `Sutured.Moves.exists_generic_path_of_compact`: moreover at different times.
-/

noncomputable section

open Set Filter Function Module Canon Canon.BirthJet
open scoped Manifold ContDiff Topology

namespace Sutured.Moves

/-- An affine family containing the cubic polynomials moving linearly in time on each of finitely
many pieces has parameters arbitrarily near `0` without bad points on any piece. -/
theorem exists_mem_forall_not_isBadJet_of_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι Q : Type*} [Finite ι] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {b : ℝ → ℝ} {V : ι → Set (ℝ × E)}
    {B : ι → ℝ × E → ℝ} {Λ : ι → Q →ₗ[ℝ] ℝ × E → ℝ} (hV : ∀ i, IsOpen (V i))
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (V i)) (hΛ : ∀ i p, ContDiffOn ℝ ∞ (Λ i p) (V i))
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ i, ∀ z ∈ V i, b z.1 ≠ 0)
    (hspan : ∀ i, ∀ z ∈ V i, ∀ q q' : Cubic E, ∃ p : Q,
      Λ i p =ᶠ[𝓝 z] fun y => b y.1 * (q.eval y.2 + y.1 * q'.eval y.2))
    (hQ : Nonempty ι → 0 < finrank ℝ Q) {S : Set Q} (hS : S ∈ 𝓝 (0 : Q)) :
    ∃ p ∈ S, ∀ i, ∀ z ∈ V i, ¬IsBadJet (B i + Λ i p) z := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, mem_of_mem_nhds hS, fun i => isEmptyElim i⟩
  set bad : ι → Set Q := fun i => {p | ∃ z ∈ V i, IsBadJet (B i + Λ i p) z}
  have hall : dimH (⋃ i, bad i) < finrank ℝ Q := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => dimH (bad i))
    rw [dimH_iUnion, ← hi]
    exact dimH_setOf_exists_isBadJet_lt (hV i) (hB i) (hΛ i) hb (hb0 i) (hspan i) (hQ hι)
  obtain ⟨O, hOS, hO, h0O⟩ := mem_nhds_iff.1 hS
  obtain ⟨p, hp, hpO⟩ :=
    (dense_compl_of_dimH_lt_finrank hall).exists_mem_open hO ⟨0, h0O⟩
  exact ⟨p, hOS hpO, fun i z hz h => hp (mem_iUnion.2 ⟨i, z, hz, h⟩)⟩

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] [T2Space P] [NeZero n] {f₀ f₁ : P → ℝ} {K : Set P}

/-- Two Morse functions with values in `(-1, 1)` that agree outside a compact set without critical
points there are joined by a family with the same properties whose degenerate critical points are
births and deaths. -/
theorem exists_path_isBirthPoint_of_compact (h₀ : IsMorseFunction (𝓡 n) f₀)
    (h₁ : IsMorseFunction (𝓡 n) f₁) (hK : IsCompact K) (heq : ∀ x ∉ K, f₁ x = f₀ x)
    (hcrit : ∀ x ∉ K, ¬IsCriticalPoint (𝓡 n) f₀ x) (hlt₀ : ∀ x, |f₀ x| < 1)
    (hlt₁ : ∀ x, |f₁ x| < 1) :
    ∃ F : ℝ → P → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × P => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧
      (∃ L, IsCompact L ∧ K ⊆ L ∧ ∀ t, ∀ x ∉ L, F t x = f₀ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |F t x| < 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (F t) x →
        ¬IsNondegenerateCriticalPoint (𝓡 n) (F t) x →
          t ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPoint n F t x := by
  classical
  set E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := ⟨EuclideanSpace.single 0 1, 0, fun h => by
    simpa using congrArg (fun v : E => v 0) h⟩
  let bump : ∀ x : P, SmoothBumpFunction (𝓡 n) x := fun _ => Classical.arbitrary _
  set W : P → Set P := fun x => interior {y | bump x y = 1}
  have hxW : ∀ x, x ∈ W x := fun x => mem_interior_iff_mem_nhds.2 (bump x).eventuallyEq_one
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover W fun x _ => isOpen_interior.mem_nhds (hxW x)
  set e : s → OpenPartialHomeomorph P E := fun i => chartAt E (i : P)
  set ψ : s → P → E := fun i x => bump i x • e i x
  have hψ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (ψ i) := fun i =>
    (bump i).contMDiff_smul contMDiffOn_chart
  set L : Set P := K ∪ ⋃ i : s, tsupport (bump i)
  have hL : IsCompact L := hK.union (isCompact_iUnion fun i => (bump i).hasCompactSupport)
  have hψ0 : ∀ i, ∀ x ∉ L, ψ i x = 0 := fun i x hx => by
    simp only [ψ, image_eq_zero_of_notMem_tsupport
      fun h => hx (Or.inr (mem_iUnion.2 ⟨i, h⟩)), zero_smul]
  obtain ⟨κ, _, A, hκ, hA, hA0, hA1, hAψ, hspan⟩ := exists_cubicPerturbation hψ
  set B : ℝ → P → ℝ := fun t x => (1 - t) * f₀ x + t * f₁ x
  have hBs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × P => B q.1 q.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (h₀.1.comp contMDiff_snd)).add
      (contMDiff_fst.mul (h₁.1.comp contMDiff_snd))
  set H : (κ → ℝ) × ℝ → P → ℝ := fun a x => B a.2 x + A a.1 a.2 x
  have hH : ContMDiff (𝓘(ℝ, (κ → ℝ) × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : ((κ → ℝ) × ℝ) × P => H q.1 q.2 :=
    (hBs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add hA
  have hB0 : ∀ t, H (0, t) = B t := fun t => funext fun x => by simp [H]
  have hout : ∀ a, ∀ x ∉ L, H a x = f₀ x := fun a x hx => by
    simp only [H, B, hAψ _ _ x fun i => hψ0 i x hx, heq x fun h => hx (Or.inl h)]
    ring
  have hnocrit : ∀ {f : P → ℝ} {x : P}, x ∉ K → f =ᶠ[𝓝 x] f₀ → ¬IsCriticalPoint (𝓡 n) f x :=
    fun hx he hc => hcrit _ hx ((isCriticalPoint_iff_of_eventuallyEq he).1 hc)
  have hBlt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |B t x| < 1 := fun t ht x => by
    have := convex_Ioo (-1 : ℝ) 1 (abs_lt.1 (hlt₀ x)) (abs_lt.1 (hlt₁ x))
      (sub_nonneg.2 ht.2) ht.1 (by ring)
    exact abs_lt.2 (by simpa [B] using this)
  have hWc : IsCompact (L \ ⋃ i : s, W i) := hL.diff (isOpen_iUnion fun _ => isOpen_interior)
  have hsmall : ∀ᶠ p in 𝓝 (0 : κ → ℝ),
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ L, |H (p, q.1) q.2| < 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (L \ ⋃ i : s, W i), IsCriticalPoint (𝓡 n) (H (p, q.1)) q.2 →
        IsNondegenerateCriticalPoint (𝓡 n) (H (p, q.1)) q.2 := by
    have hmap : Continuous fun r : (κ → ℝ) × ℝ × P => ((r.1, r.2.1), r.2.2) := by
      fun_prop
    refine ((isCompact_Icc.prod hL).eventually_forall_of_forall_eventually fun q hq => ?_).and
      ((isCompact_Icc.prod hWc).eventually_forall_of_forall_eventually fun q hq => ?_)
    · exact ((hH.continuous.comp hmap).abs.tendsto ((0 : κ → ℝ), q)).eventually
        (eventually_lt_nhds (by simpa [hB0] using hBlt q.1 hq.1 q.2))
    · refine (hmap.tendsto ((0 : κ → ℝ), q)).eventually
        ((isOpen_setOf_critical_imp_nondegenerate hH).mem_nhds (x := ((0, q.1), q.2)) ?_)
      show IsCriticalPoint (𝓡 n) (H (0, q.1)) q.2 → _
      rw [hB0]
      have hqK : q.2 ∉ K := fun h => hq.2.2 (by
        obtain ⟨x, hx, hxq⟩ := mem_iUnion₂.1 (hs h)
        exact mem_iUnion.2 ⟨⟨x, hx⟩, hxq⟩)
      refine fun hc => absurd hc (hnocrit hqK ?_)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hqK] with y hy
      simp only [B, heq y hy]
      ring
  have hWs : ∀ i : s, W i ⊆ (e i).source := fun i x hx => (bump i).support_subset_source (by
    simp [show bump i x = 1 from interior_subset (s := {y | bump i y = 1}) hx])
  set U : s → Set (ℝ × E) := fun i => Ioo (0 : ℝ) 1 ×ˢ (e i '' W i)
  have hU : ∀ i, IsOpen (U i) := fun i =>
    isOpen_Ioo.prod ((e i).isOpen_image_of_subset_source isOpen_interior (hWs i))
  have hsub : ∀ i, U i ⊆ univ ×ˢ (e i).target := fun i q hq => by
    obtain ⟨x, hx, hxq⟩ := hq.2
    exact ⟨trivial, hxq ▸ (e i).map_source (hWs i hx)⟩
  let Λ : s → (κ → ℝ) →ₗ[ℝ] ℝ × E → ℝ := fun i =>
    LinearMap.pi fun y => (LinearMap.proj ((e i).symm y.2)).comp ((LinearMap.proj y.1).comp A)
  have hat : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ P := fun i =>
    IsManifold.chart_mem_maximalAtlas _
  obtain ⟨p, ⟨hplt, hpout⟩, hp⟩ := exists_mem_forall_not_isBadJet_of_span (Λ := Λ)
    (b := fun t => t * (1 - t)) (B := fun i q => B q.1 ((e i).symm q.2)) hU
    (fun i => (contDiffOn_familyInChart hBs (hat i)).mono (hsub i))
    (fun i p => (contDiffOn_familyInChart (K := A p) (hA.comp
      (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
        (hat i)).mono (hsub i)) (by fun_prop)
    (fun i z hz => mul_ne_zero hz.1.1.ne' (sub_pos.2 hz.1.2).ne')
    (fun i z hz q q' => by
      obtain ⟨p, hp⟩ := hspan i q q'
      refine ⟨p, ((hU i).eventually_mem hz).mono ?_⟩
      rintro ⟨t, y⟩ ⟨-, x, hx, rfl⟩
      have h1 : bump i x = 1 := interior_subset (s := {y | bump i y = 1}) hx
      have hx' : ψ i x = e i x := by simp [ψ, h1]
      show A p t ((e i).symm (e i x)) = _
      rw [(e i).left_inv (hWs i hx), hp, hx']
      rfl) (fun h => have := hκ h; finrank_pos) hsmall
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × P => H (p, q.1) q.2 :=
    hH.comp (((contDiff_const (c := p)).prodMk contDiff_id).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd)
  refine ⟨fun t x => H (p, t) x, hF, funext fun x => by simp [H, hA0, B],
    funext fun x => by simp [H, hA1, B],
    ⟨L, hL, subset_union_left, fun t x hx => hout _ x hx⟩, fun t ht x => ?_,
    fun t ht x hc hnd => ?_⟩
  · by_cases hx : x ∈ L
    exacts [hplt (t, x) ⟨ht, hx⟩, (congrArg (|·|) (hout (p, t) x hx)).trans_lt (hlt₀ x)]
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne fun h => hnd ?_, ht.2.lt_of_ne fun h => hnd ?_⟩ <;> subst h
    · have e0 : H (p, 0) = f₀ := funext fun x => by simp [H, hA0, B]
      simp only [e0] at hc ⊢
      exact h₀.2 x hc
    · have e1 : H (p, 1) = f₁ := funext fun x => by simp [H, hA1, B]
      simp only [e1] at hc ⊢
      exact h₁.2 x hc
  refine ⟨htI, ?_⟩
  have hxL : x ∈ L := by_contra fun h => hnocrit (fun hK' => h (Or.inl hK'))
    (by filter_upwards [hL.isClosed.isOpen_compl.mem_nhds h] with y hy using hout _ y hy) hc
  obtain ⟨i, hx⟩ := mem_iUnion.1
    (by_contra fun h => hnd (hpout (t, x) ⟨ht, hxL, h⟩ hc) : x ∈ ⋃ i : s, W i)
  exact ⟨e i, hat i, hWs i hx,
    (exists_isDegenerateJet_iff (F := fun t x => H (p, t) x) hF (hat i) (hWs i hx)).2 ⟨hc, hnd⟩,
    hp i _ ⟨htI, mem_image_of_mem _ hx⟩⟩

/-- Two Morse functions with values in `(-1, 1)` that agree outside a compact set without critical
points there are joined by a family, constant outside a compact set and with values in `(-1, 1)`,
which is Morse except at finitely many times of one birth or death each. -/
theorem exists_generic_path_of_compact (h₀ : IsMorseFunction (𝓡 n) f₀)
    (h₁ : IsMorseFunction (𝓡 n) f₁) (hK : IsCompact K) (heq : ∀ x ∉ K, f₁ x = f₀ x)
    (hcrit : ∀ x ∉ K, ¬IsCriticalPoint (𝓡 n) f₀ x) (hlt₀ : ∀ x, |f₀ x| < 1)
    (hlt₁ : ∀ x, |f₁ x| < 1) :
    ∃ F : ℝ → P → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × P => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧
      (∃ L, IsCompact L ∧ K ⊆ L ∧ ∀ t, ∀ x ∉ L, F t x = f₀ x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |F t x| < 1) ∧
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsMorseFunction (𝓡 n) (F t)) ∧
        ∀ t ∈ T, ∃ z, IsBirthPoint n F t z ∧ ∀ x, x ≠ z → IsCriticalPoint (𝓡 n) (F t) x →
          IsNondegenerateCriticalPoint (𝓡 n) (F t) x := by
  classical
  obtain ⟨F, hF, hF0, hF1, ⟨L, hL, hKL, hFL⟩, hFlt, hdeg⟩ :=
    exists_path_isBirthPoint_of_compact h₀ h₁ hK heq hcrit hlt₀ hlt₁
  have hbad : IsClosed {q : ℝ × P | IsCriticalPoint (𝓡 n) (F q.1) q.2 ∧
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F q.1) q.2} := by
    rw [← isOpen_compl_iff]
    convert isOpen_setOf_critical_imp_nondegenerate hF using 1
    ext q
    simp [imp_iff_not_or]
  set D : Set (ℝ × P) := Icc (0 : ℝ) 1 ×ˢ L ∩ {q : ℝ × P | IsCriticalPoint (𝓡 n) (F q.1) q.2 ∧
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F q.1) q.2}
  have hnocrit : ∀ {f : P → ℝ} {x : P}, x ∉ L → f =ᶠ[𝓝 x] f₀ → ¬IsCriticalPoint (𝓡 n) f x :=
    fun hx he hc => hcrit _ (fun h => hx (hKL h)) ((isCriticalPoint_iff_of_eventuallyEq he).1 hc)
  have hmemD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (F t) x →
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F t) x → (t, x) ∈ D := fun t ht x hc hn =>
    ⟨⟨ht, by_contra fun h => hnocrit h
      (by filter_upwards [hL.isClosed.isOpen_compl.mem_nhds h] with y hy using hFL t y hy) hc⟩,
      hc, hn⟩
  have hD : ∀ q ∈ D, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPoint n F q.1 q.2 := fun q hq =>
    hdeg q.1 hq.1.1 q.2 hq.2.1 hq.2.2
  have hfin : D.Finite := by
    refine ((isCompact_Icc.prod hL).inter_right hbad).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun q hq => ?_)
    obtain ⟨e, he, hqe, hb⟩ := (hD q hq).2
    have hev := hb.eventually_eq (isOpen_univ.prod e.open_target)
      (contDiffOn_familyInChart hF he) ⟨trivial, e.map_source hqe⟩
    have hmap : Tendsto (fun r : ℝ × P => (r.1, e r.2)) (𝓝 q) (𝓝 (q.1, e q.2)) :=
      continuousAt_fst.prodMk ((e.continuousAt hqe).comp continuousAt_snd)
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 ((hmap.eventually hev).and
      (continuousAt_snd.eventually (e.open_source.mem_nhds hqe)))
    refine ⟨O, hOo, Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨hqO, hq⟩)⟩
    obtain ⟨v, hv⟩ := (exists_isDegenerateJet_iff hF he (hO r hr.1).2).2 hr.2.2
    have h := (hO r hr.1).1 v hv
    exact Prod.ext (congrArg Prod.fst h :) (e.injOn (hO r hr.1).2 hqe (congrArg Prod.snd h :))
  set Z : Finset P := (hfin.image Prod.snd).toFinset
  have hZ : ∀ q ∈ D, q.2 ∈ Z := fun q hq => (Set.Finite.mem_toFinset _).2 (mem_image_of_mem _ hq)
  obtain ⟨V, hV, hVd⟩ := Z.finite_toSet.t2_separation
  choose b hb using fun z : P =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := z)).mem_iff.1
      ((hV z).2.mem_nhds (hV z).1)
  set c : Z → ℝ := fun z => ((Fintype.equivFin Z z : ℕ) : ℝ)
  set ψ : P → ℝ := fun x => ∑ z : Z, c z * b z.1 x
  have hψs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ :=
    ContMDiff.sum fun z _ => contMDiff_const.mul (b z.1).contMDiff
  have hψ : ∀ z : Z, ψ =ᶠ[𝓝 (z : P)] fun _ => c z := fun z => by
    filter_upwards [(hV z.1).2.mem_nhds (hV z.1).1, (b z.1).eventuallyEq_one] with x hx hx1
    show ∑ w : Z, c w * b w.1 x = c z
    rw [Finset.sum_eq_single z (fun w _ hw => ?_) (by simp), hx1, Pi.one_apply, mul_one]
    rw [image_eq_zero_of_notMem_tsupport (fun h => disjoint_left.1
      (hVd w.2 z.2 fun e => hw (Subtype.ext e)) ((hb w.1).2 h) hx), mul_zero]
  set L₂ : Set P := L ∪ ⋃ z : Z, tsupport (b z.1)
  have hL₂ : IsCompact L₂ := hL.union (isCompact_iUnion fun z => (b z.1).hasCompactSupport)
  obtain ⟨r, hr, hrD⟩ : ∃ r > (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 := by
    have : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 :=
      hfin.eventually_all.2 fun q hq => by
        have h := (hD q hq).1
        have h1 : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)
        have h2 : Tendsto (fun r : ℝ => q.1 + 2 * r) (𝓝 0) (𝓝 q.1) := by
          simpa using h1.const_add q.1
        exact (h1.eventually (eventually_lt_nhds h.1)).and (h2.eventually (eventually_lt_nhds h.2))
    obtain ⟨r, hr, hr0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr0, hr⟩
  set γ : ℝ → ℝ := fun t => Real.smoothTransition (t / r) * Real.smoothTransition ((1 - t) / r)
  have hγ : ContDiff ℝ ∞ γ := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop
  have hγ1 : ∀ t ∈ Icc r (1 - r), γ t = 1 := fun t ht => by
    simp only [γ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).2 ht.1),
      Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith [ht.2])), one_mul]
  set H : ℝ × ℝ → P → ℝ := fun q x => F (q.2 + q.1 * γ q.2 * ψ x) x
  have hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × ℝ) × P => H q.1 q.2 := by
    refine hF.comp (ContMDiff.prodMk ?_ contMDiff_snd)
    have h1 := (contDiff_fst (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞)).mul (hγ.comp contDiff_snd)
    exact ((contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ)).contMDiff.comp contMDiff_fst).add
      ((h1.contMDiff.comp contMDiff_fst).mul (hψs.comp contMDiff_snd))
  have hHout : ∀ a, ∀ x ∉ L₂, H a x = f₀ x := fun a x hx => hFL _ x fun h => hx (Or.inl h)
  set O : Set (ℝ × P) := Ioo r (1 - r) ×ˢ ⋃ z : Z, interior (V z.1 ∩ {x | ψ x = c z})
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_iUnion fun _ => isOpen_interior)
  have hDO : D ⊆ O := fun q hq => ⟨⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩,
    mem_iUnion.2 ⟨⟨q.2, hZ q hq⟩, mem_interior_iff_mem_nhds.2 (Filter.inter_mem
      ((hV q.2).2.mem_nhds (hV q.2).1) (hψ ⟨q.2, hZ q hq⟩))⟩⟩
  have hmap : Continuous fun u : ℝ × ℝ × P => ((u.1, u.2.1), u.2.2) := by fun_prop
  have hH0 : ∀ t, H (0, t) = F t := fun t => funext fun x => by simp [H]
  have hout : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ L₂, |H (ε, q.1) q.2| < 1) ∧
      ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ L₂) \ O, IsCriticalPoint (𝓡 n) (H (ε, q.1)) q.2 →
        IsNondegenerateCriticalPoint (𝓡 n) (H (ε, q.1)) q.2 := by
    refine ((isCompact_Icc.prod hL₂).eventually_forall_of_forall_eventually fun q hq => ?_).and
      (((isCompact_Icc.prod hL₂).diff hO).eventually_forall_of_forall_eventually fun q hq => ?_)
    · exact ((hH.continuous.comp hmap).abs.tendsto ((0 : ℝ), q)).eventually
        (eventually_lt_nhds (by simpa [hH0] using hFlt q.1 hq.1 q.2))
    · refine (hmap.tendsto ((0 : ℝ), q)).eventually
        ((isOpen_setOf_critical_imp_nondegenerate hH).mem_nhds (x := ((0, q.1), q.2)) ?_)
      show IsCriticalPoint (𝓡 n) (H (0, q.1)) q.2 → _
      rw [hH0]
      exact fun hc => by_contra fun hn => hq.2 (hDO (hmemD q.1 hq.1.1 q.2 hc hn))
  have hsmallε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ z : Z, |ε * c z| < r) ∧
      ∀ q ∈ D, ∀ q' ∈ D, q ≠ q' → ∀ z z' : Z, (z : P) = q.2 → (z' : P) = q'.2 →
        q.1 - ε * c z ≠ q'.1 - ε * c z' := by
    refine ((eventually_all.2 fun z => ?_).filter_mono nhdsWithin_le_nhds).and
      (hfin.eventually_all.2 fun q hq => hfin.eventually_all.2 fun q' hq' => ?_)
    · exact (continuous_abs.comp (continuous_id.mul continuous_const)).continuousAt.eventually
        (eventually_lt_nhds (by simpa using hr))
    · by_cases hqq : q = q'
      · exact Eventually.of_forall fun _ h => absurd hqq h
      by_cases ht : q.1 = q'.1
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _ z z' hz hz' heq
        have : c z = c z' := by
          rw [ht] at heq
          exact mul_left_cancel₀ hε.ne' (by linarith)
        simp only [c, Nat.cast_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at this
        exact hqq (Prod.ext ht (by rw [← hz, ← hz', this]))
      · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
        refine (eventually_all.2 fun z => eventually_all.2 fun z' => ?_).mono
          fun ε hε _ z z' _ _ => hε z z'
        have hcont : Continuous fun ε : ℝ => (q.1 - ε * c z) - (q'.1 - ε * c z') := by fun_prop
        refine (hcont.continuousAt.eventually_ne (x := 0) (y := 0)
          (by simpa [sub_eq_zero] using ht)).mono fun ε h e => h (sub_eq_zero.2 e)
  obtain ⟨ε, ⟨hε1, hε2⟩, hεlt, hε3⟩ := (hsmallε.and (hout.filter_mono nhdsWithin_le_nhds)).exists
  set G : ℝ → P → ℝ := fun t => H (ε, t)
  set T : Finset ℝ := (hfin.image fun q : ℝ × P => q.1 - ε * ψ q.2).toFinset
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × P => G q.1 q.2 :=
    hH.comp (((contDiff_const (c := ε)).prodMk contDiff_id).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd)
  have hψz : ∀ z : Z, ψ z = c z := fun z => (hψ z).self_of_nhds
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (G t) x →
      ¬IsNondegenerateCriticalPoint (𝓡 n) (G t) x →
        ∃ z : Z, x = z ∧ (t + ε * c z, x) ∈ D ∧ t ∈ T := by
    intro t ht x hc hn
    have hxL : x ∈ L₂ := by_contra fun h => hnocrit (fun h' => h (Or.inl h'))
      (by filter_upwards [hL₂.isClosed.isOpen_compl.mem_nhds h] with y hy using hHout _ y hy) hc
    have hxO : (t, x) ∈ O := by_contra fun h => hn (hε3 (t, x) ⟨⟨ht, hxL⟩, h⟩ hc)
    obtain ⟨htr, hxU⟩ := hxO
    obtain ⟨z, hxz⟩ := mem_iUnion.1 hxU
    have hex : G t =ᶠ[𝓝 x] F (t + ε * c z) := by
      filter_upwards [isOpen_interior.mem_nhds hxz] with y hy
      simp only [G, H, hγ1 t ⟨htr.1.le, htr.2.le⟩, show ψ y = c z from (interior_subset hy).2,
        mul_one]
    have hmem : (t + ε * c z, x) ∈ D := by
      have := abs_lt.1 (hε1 z)
      exact hmemD _ ⟨by linarith [htr.1], by linarith [htr.2]⟩ x
        ((isCriticalPoint_iff_of_eventuallyEq hex).1 hc)
        fun h => hn (IsNondegenerateCriticalPoint.congr_of_eventuallyEq h hex)
    have hxz' : x = z := by_contra fun hne => disjoint_left.1 (hVd (hZ _ hmem) z.2 hne) (hV x).1
      (interior_subset hxz).1
    refine ⟨z, hxz', hmem, (Set.Finite.mem_toFinset _).2 ⟨_, hmem, ?_⟩⟩
    show t + ε * c z - ε * ψ x = t
    rw [hxz', hψz, add_sub_cancel_right]
  refine ⟨G, hGs, funext fun x => by simp [G, H, γ, hF0],
    funext fun x => by simp [G, H, γ, hF1],
    ⟨L₂, hL₂, hKL.trans subset_union_left, fun t x hx => hHout _ x hx⟩, fun t ht x => ?_,
    T, fun t ht => ?_, fun t ht hT =>
      ⟨contMDiff_familyMember hGs t, fun x hc => by_contra fun hn => hT ?_⟩, fun t ht => ?_⟩
  · by_cases hx : x ∈ L₂
    exacts [hεlt (t, x) ⟨ht, hx⟩, by simp only [G, hHout _ x hx]; exact hlt₀ x]
  · obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.mem_coe.1 ht)
    have := abs_lt.1 (hε1 ⟨q.2, hZ q hq⟩)
    simp only [show ψ q.2 = _ from hψz ⟨q.2, hZ q hq⟩]
    exact ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  · exact (key t ht x hc hn).choose_spec.2.2
  obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
  set z : Z := ⟨q.2, hZ q hq⟩
  have hb' := abs_lt.1 (hε1 z)
  have hI : q.1 - ε * c z ∈ Ioo r (1 - r) :=
    ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  simp only [show ψ q.2 = c z from hψz z]
  refine ⟨q.2, ?_, fun x hx hc => by_contra fun hn => ?_⟩
  · obtain ⟨e, he, hqe, hbj⟩ := (hD q hq).2
    refine ⟨e, he, hqe, isBirthJet_congr ?_ (IsBirthJet.comp_add (ε * c z)
      (by rwa [sub_add_cancel]))⟩
    have hsym : Tendsto (fun w : ℝ × EuclideanSpace ℝ (Fin n) => (w.1, e.symm w.2))
        (𝓝 (q.1 - ε * c z, e q.2)) (𝓝 (q.1 - ε * c z, q.2)) := by
      have := continuousAt_fst.prodMk ((e.continuousAt_symm (e.map_source hqe)).comp
        (x := (q.1 - ε * c z, e q.2)) (f := Prod.snd) continuousAt_snd)
      simpa [ContinuousAt, e.left_inv hqe] using this
    filter_upwards [hsym.eventually (prod_mem_nhds (isOpen_Ioo.mem_nhds hI) (hψ z))] with w hw
    simp only [G, H, hγ1 w.1 ⟨hw.1.1.le, hw.1.2.le⟩, show ψ (e.symm w.2) = c z from hw.2, mul_one]
  · have hI' : q.1 - ε * c z ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
    obtain ⟨z', hz', hmem, -⟩ := key _ hI' x hc hn
    refine hε2 q hq _ hmem (fun h => hx (congrArg Prod.snd h).symm) z z' rfl hz'.symm ?_
    show q.1 - ε * c z = q.1 - ε * c z + ε * c z' - ε * c z'
    ring

end Sutured.Moves

end
