/-
The fundamental group of the image of the top in a folded space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Fold
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Homotopy.Lifting

/-!
# The image of the top of a folded space

A compact space is made into another one by gluing its top to its bottom.  If it retracts to the top
and to the bottom, in a way that respects the other gluings, then the image of the top is a retract
of the infinite cyclic covering of the quotient, so its fundamental group injects.

## Main result

* `ComplementaryLemmas.PreferredClosure.homotopic_of_isFolding`
-/

open Set Topology Function Filter
open scoped unitInterval
open FurtherProofs.InstantonKnot (IsFolding)

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : X → ℝ} {q : X → Y}
  {R : Set Y}

/-- A map of the space that respects the gluings at height one goes down to the image of the top. -/
theorem exists_shift [CompactSpace X] [T2Space Y] (he : Continuous e) (hq : IsFolding e q)
    (hR : q '' {x | e x = 1} = R) {b : X → R} (hb : Continuous b)
    (h : ∀ x x', e x = e x' → q x = q x' → b x = b x') :
    ∃ φ : C(R, R), ∀ x (hx : e x = 1), φ ⟨q x, hR ▸ mem_image_of_mem q hx⟩ = b x := by
  have : CompactSpace {x | e x = 1} :=
    isCompact_iff_compactSpace.1 (isClosed_eq he continuous_const).isCompact
  let p : C({x | e x = 1}, R) := ⟨fun x => ⟨q x, hR ▸ mem_image_of_mem q x.2⟩,
    (hq.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hp : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous <| by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hR.ge hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let b' : C({x | e x = 1}, R) := ⟨fun x => b x, hb.comp continuous_subtype_val⟩
  have hf : FactorsThrough b' p := fun x x' hx =>
    h _ _ ((show e x = 1 from x.2).trans (show e x' = 1 from x'.2).symm) (congrArg Subtype.val hx)
  exact ⟨hp.lift b' hf, fun x hx => DFunLike.congr_fun (hp.lift_comp b' hf) ⟨x, hx⟩⟩

/-- Retractions of the space to the top and to the bottom give maps of all floors of the infinite
cyclic covering. -/
theorem exists_floors [CompactSpace X] [T2Space Y] (he : Continuous e) (hq : IsFolding e q)
    (hR : q '' {x | e x = 1} = R) {a b : X → R} (ha : Continuous a) (hb : Continuous b)
    (ha1 : ∀ x, e x = 1 → (a x : Y) = q x) (hb1 : ∀ x, e x = -1 → (b x : Y) = q x)
    (ha2 : ∀ x x', e x = e x' → q x = q x' → a x = a x')
    (hb2 : ∀ x x', e x = e x' → q x = q x' → b x = b x') :
    ∃ f : ℤ → C(X, R), (∀ x, f 0 x = b x) ∧
      (∀ n x x', e x = e x' → q x = q x' → f n x = f n x') ∧
        ∀ n x x', e x = 1 → e x' = -1 → q x = q x' → f n x = f (n + 1) x' := by
  obtain ⟨φ, hφ⟩ := exists_shift he hq hR hb hb2
  have hR' : q '' {x | -e x = 1} = R := by
    rw [← hR, hq.top_eq_bottom]
    simp only [neg_eq_iff_eq_neg]
  obtain ⟨ψ, hψ⟩ := exists_shift he.neg hq.neg hR' ha fun x x' h => ha2 x x' (neg_injective h)
  let f : ℤ → C(X, R)
    | .ofNat n => ⟨φ^[n] ∘ b, (φ.continuous.iterate n).comp hb⟩
    | .negSucc n => ⟨ψ^[n] ∘ a, (ψ.continuous.iterate n).comp ha⟩
  refine ⟨f, fun x => rfl, ?_, ?_⟩
  · rintro (n | n) x x' h h'
    · exact congrArg φ^[n] (hb2 x x' h h')
    · exact congrArg ψ^[n] (ha2 x x' h h')
  · rintro (n | n) x x' hx hx' h
    · show φ^[n] (b x) = φ^[n + 1] (b x')
      rw [iterate_succ_apply, ← hφ x hx]
      exact congrArg _ (congrArg φ (Subtype.ext (h.trans (hb1 x' hx').symm)))
    · rcases n with _ | n
      · exact Subtype.ext ((ha1 x hx).trans (h.trans (hb1 x' hx').symm))
      · show ψ^[n + 1] (a x) = ψ^[n] (a x')
        rw [iterate_succ_apply, ← hψ x' (neg_eq_iff_eq_neg.2 hx')]
        exact congrArg _ (congrArg ψ (Subtype.ext ((ha1 x hx).trans h)))

/-- The height, as a map to the circle. -/
theorem exists_heightMap [CompactSpace X] [T2Space Y] (he : Continuous e) (hq : IsFolding e q) :
    ∃ E : C(Y, Circle), ∀ x, E (q x) = Circle.exp (Real.pi * (1 + e x)) := by
  let Θ : C(X, Circle) := ⟨fun x => Circle.exp (Real.pi * (1 + e x)), by fun_prop⟩
  have hQ : IsQuotientMap (⟨q, hq.continuous⟩ : C(X, Y)) :=
    hq.continuous.isClosedMap.isQuotientMap hq.continuous hq.surjective
  have hend (x) (hx : e x = 1 ∨ e x = -1) : Θ x = 1 := by
    rcases hx with hx | hx
    · simp only [Θ, ContinuousMap.coe_mk, hx]
      rw [show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
    · simp [Θ, hx]
  have hΘ : FactorsThrough Θ (⟨q, hq.continuous⟩ : C(X, Y)) := fun x x' hx => by
    rcases hq.height x x' hx with h1 | h1 | h1
    · simp only [Θ, ContinuousMap.coe_mk, h1]
    · rw [hend x (.inl h1.1), hend x' (.inr h1.2)]
    · rw [hend x (.inr h1.1), hend x' (.inl h1.2)]
  exact ⟨hQ.lift Θ hΘ, DFunLike.congr_fun (hQ.lift_comp Θ hΘ)⟩

/-- A map to the folded space with a real lift of its height goes down to the image of the top,
where it does not change at height zero. -/
theorem exists_retracted [CompactSpace X] [T2Space Y] (he : Continuous e)
    (he1 : ∀ x, e x ∈ Icc (-1 : ℝ) 1) (hq : IsFolding e q) (hR : q '' {x | e x = 1} = R)
    {a b : X → R} (ha : Continuous a) (hb : Continuous b) (ha1 : ∀ x, e x = 1 → (a x : Y) = q x)
    (hb1 : ∀ x, e x = -1 → (b x : Y) = q x) (ha2 : ∀ x x', e x = e x' → q x = q x' → a x = a x')
    (hb2 : ∀ x x', e x = e x' → q x = q x' → b x = b x') {W : Type*} [TopologicalSpace W]
    [CompactSpace W] [T2Space W] (H : C(W, Y)) (h : C(W, ℝ))
    (hH : ∀ w x, q x = H w → Circle.exp (h w) = Circle.exp (Real.pi * (1 + e x))) :
    ∃ G : C(W, R), ∀ w, h w = 0 → H w ∈ R → (G w : Y) = H w := by
  obtain ⟨f, hf0, hf1, hf2⟩ := exists_floors he hq hR ha hb ha1 hb1 ha2 hb2
  have hπ := Real.pi_pos
  let P : Set (W × ℤ × X) :=
    {p | q p.2.2 = H p.1 ∧ h p.1 = 2 * Real.pi * p.2.1 + Real.pi * (1 + e p.2.2)}
  have hP : IsCompact P := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
    obtain ⟨N, hN⟩ := exists_int_gt (C + 1)
    have hK : IsCompact (univ ×ˢ Icc (-N) N ×ˢ univ : Set (W × ℤ × X)) :=
      isCompact_univ.prod ((finite_Icc _ _).isCompact.prod isCompact_univ)
    refine hK.of_isClosed_subset
      ((isClosed_eq (hq.continuous.comp (by fun_prop)) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))) ?_
    rintro ⟨w, n, x⟩ ⟨-, hn⟩
    have h0 := (norm_nonneg _).trans (hC w trivial)
    have h1 := abs_le.1 (hC w trivial)
    rw [show h w = 2 * Real.pi * n + Real.pi * (1 + e x) from hn] at h1
    have h2 : 0 ≤ Real.pi * (1 + e x) := mul_nonneg hπ.le (by linarith [(he1 x).1])
    have h3 : Real.pi * (1 + e x) ≤ Real.pi * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [(he1 x).2]) hπ.le
    have h4 : C < 2 * Real.pi * N := by nlinarith [Real.two_le_pi]
    refine ⟨trivial, ⟨le_of_not_gt fun h5 => ?_, le_of_not_gt fun h5 => ?_⟩, trivial⟩
    · have h6 : (n : ℝ) + 1 ≤ -N := by exact_mod_cast h5
      nlinarith
    · have h6 : (N : ℝ) + 1 ≤ n := by exact_mod_cast h5
      nlinarith
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  let π : C(P, W) := ⟨fun p => p.1.1, by fun_prop⟩
  have hπs : Surjective π := fun w => by
    obtain ⟨x, hx⟩ := hq.surjective (H w)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hH w x hx)
    exact ⟨⟨(w, n, x), hx, by linarith⟩, rfl⟩
  let F : C(P, R) := ⟨fun p => f p.1.2.1 p.1.2.2, by
    have h1 : Continuous fun p : ℤ × X => f p.1 p.2 :=
      continuous_prod_of_discrete_left.2 fun n => (f n).continuous
    exact h1.comp (continuous_snd.comp continuous_subtype_val)⟩
  have key (n n' : ℤ) (x x' : X) (hx : q x = q x') (hn : n < n')
      (h1 : 2 * Real.pi * n + Real.pi * (1 + e x) = 2 * Real.pi * n' + Real.pi * (1 + e x')) :
      f n x = f n' x' := by
    have h2 : 2 * (n : ℝ) + e x = 2 * n' + e x' :=
      mul_left_cancel₀ hπ.ne' (by linarith)
    have h3 : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hn
    have h4 : (n' : ℝ) ≤ n + 1 := by linarith [(he1 x).2, (he1 x').1]
    obtain rfl : n' = n + 1 := le_antisymm (by exact_mod_cast h4) hn
    push_cast at h2
    exact hf2 n x x' (by linarith [(he1 x).2, (he1 x').1]) (by linarith [(he1 x).2, (he1 x').1]) hx
  have hF : FactorsThrough F π := by
    rintro ⟨⟨w, n, x⟩, hx, hn⟩ ⟨⟨w', n', x'⟩, hx', hn'⟩ (rfl : w = w')
    have h1 := hn.symm.trans hn'
    have h2 := hx.trans hx'.symm
    rcases lt_trichotomy n n' with h3 | rfl | h3
    · exact key n n' x x' h2 h3 h1
    · exact hf1 n x x' (by simpa [hπ.ne'] using h1) h2
    · exact (key n' n x' x h2.symm h3 h1.symm).symm
  have hQ := π.continuous.isClosedMap.isQuotientMap π.continuous hπs
  refine ⟨hQ.lift F hF, fun w hw hwR => ?_⟩
  rw [← hR, hq.top_eq_bottom] at hwR
  obtain ⟨x, hx, hxw⟩ := hwR
  have h1 := DFunLike.congr_fun (hQ.lift_comp F hF) ⟨(w, 0, x), hxw, by
    rw [show e x = -1 from hx, hw]
    simp⟩
  refine (congrArg Subtype.val h1).trans ?_
  exact (congrArg Subtype.val (hf0 x)).trans ((hb1 x hx).trans hxw)

/-- **The image of the top of a folded space injects on fundamental groups** if the space retracts
to the top and to the bottom, with respect for the gluings at each height. -/
theorem homotopic_of_isFolding [CompactSpace X] [T2Space Y] (he : Continuous e)
    (he1 : ∀ x, e x ∈ Icc (-1 : ℝ) 1) (hq : IsFolding e q) (hR : q '' {x | e x = 1} = R)
    {a b : X → R} (ha : Continuous a) (hb : Continuous b) (ha1 : ∀ x, e x = 1 → (a x : Y) = q x)
    (hb1 : ∀ x, e x = -1 → (b x : Y) = q x) (ha2 : ∀ x x', e x = e x' → q x = q x' → a x = a x')
    (hb2 : ∀ x x', e x = e x' → q x = q x' → b x = b x') {y z : R} {γ γ' : Path y z}
    (h : (γ.map continuous_subtype_val).Homotopic (γ'.map continuous_subtype_val)) :
    γ.Homotopic γ' := by
  obtain ⟨H⟩ := h
  obtain ⟨E, hE⟩ := exists_heightMap he hq
  have hER (p : R) : E p = 1 := by
    obtain ⟨x, hx, hxp⟩ := hR.ge p.2
    rw [← hxp, hE, show e x = 1 from hx, show Real.pi * (1 + 1) = 2 * Real.pi by ring,
      Circle.exp_two_pi]
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace (I × I) := SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let H' : C(I × I, Y) := H.toContinuousMap
  have h0 (t) : H' (0, t) = γ t := H.apply_zero t
  have h1 (t) : H' (1, t) = γ' t := H.apply_one t
  have h2 (s) : H' (s, 0) = y := H.source s
  have h3 (s) : H' (s, 1) = z := H.target s
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (E.comp H') (0, 0) 0 (by rw [Circle.exp_zero, ContinuousMap.comp_apply, h2, hER])
  have hL (w) : Circle.exp (L w) = E (H' w) := congrFun hL w
  -- the lift vanishes on the sides of the square
  have hconst (c : C(I, I × I)) (hc : ∀ t, ∃ p : R, H' (c t) = p) (t t' : I) :
      L (c t) = L (c t') :=
    Circle.isCoveringMap_exp.const_of_comp (g := L.comp c) (L.comp c).continuous (fun t t' => by
      obtain ⟨p, hp⟩ := hc t
      obtain ⟨p', hp'⟩ := hc t'
      simp only [ContinuousMap.comp_apply, hL, hp, hp', hER]) t t'
  have hL0' (t) : L (0, t) = 0 :=
    (hconst ⟨fun t => (0, t), by fun_prop⟩ (fun t => ⟨_, h0 t⟩) t 0).trans hL0
  have hL1 (s) : L (s, 0) = 0 :=
    (hconst ⟨fun s => (s, 0), by fun_prop⟩ (fun s => ⟨_, h2 s⟩) s 0).trans hL0
  have hL2 (s) : L (s, 1) = 0 :=
    (hconst ⟨fun s => (s, 1), by fun_prop⟩ (fun s => ⟨_, h3 s⟩) s 0).trans (hL0' 1)
  have hL3 (t) : L (1, t) = 0 :=
    (hconst ⟨fun t => (1, t), by fun_prop⟩ (fun t => ⟨_, h1 t⟩) t 0).trans (hL1 1)
  obtain ⟨G, hG⟩ := exists_retracted he he1 hq hR ha hb ha1 hb1 ha2 hb2 H' L fun w x hx => by
    rw [hL, ← hx, hE]
  have hG' (w) (p : R) (hw : L w = 0) (hp : H' w = p) : G w = p :=
    Subtype.ext ((hG w hw (hp ▸ p.2)).trans hp)
  exact ⟨⟨⟨G, fun t => hG' _ _ (hL0' t) (h0 t), fun t => hG' _ _ (hL3 t) (h1 t)⟩, by
    rintro s _ (rfl | rfl)
    · exact (hG' _ _ (hL1 s) (h2 s)).trans γ.source.symm
    · exact (hG' _ _ (hL2 s) (h3 s)).trans γ.target.symm⟩⟩

end ComplementaryLemmas.PreferredClosure
