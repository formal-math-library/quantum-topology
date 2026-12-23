/-
The braid relation of three parallels from the homology of a cable with two like parallels.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.HandleValue
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Circle
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Zigzag
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.SwapMaps
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FiniteDimension
import Canon.Lasagna.SphereProduct.Proofs.CapCup.Space
import Canon.Lemmas.StatementNotions.StrandExchange.Rank

/-!
# Three parallels and two like ones

The outer two of three parallels of a component are alike.  They lie in one narrow tube, the other
strands of the cable in one each.  If the part of the homology on which the exchange of two like
parallels of a narrow tube is `-1` is no bigger than the homology without the two, the exchanges of
the three parallels satisfy the braid relation: the embedding of the homology without a pair in this
part, for the component and for its reverse, leaves no room.

## Main definitions and results

* `Lasagna.Theory.finrank_eq_of_isPlaced`: the places of parallels do not matter.
* `Lasagna.SubTube.exists_isNarrowMotion`: every matching of strands is that of a motion.
* `Lasagna.HasLikeBound`: the bound for two like parallels.
* `FoamCat.KirbyColour.exchange_braid_of_hasLikeBound`: the braid relation.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Module

noncomputable section

namespace Lasagna

variable {m : ℕ}

/-- **The homology of parallels at real places** has the same dimension at all places. -/
theorem Theory.finrank_eq_of_isPlaced {R : Type} [Field R] {N : ℕ} (A : Theory.{0} R N)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    {K K' : SphereLink} {σ : Type} [Fintype σ] {cmp : σ → Fin m} {dir : σ → ℝ} {q q' : σ → ℂ}
    (h : Shape.IsPlaced T K cmp q dir) (h' : Shape.IsPlaced T K' cmp q' dir)
    (hq : ∀ a, (q a).im = 0) (hq' : ∀ a, (q' a).im = 0) :
    finrank R (⨁ d, A.space K d) = finrank R (⨁ d, A.space K' d) := by
  obtain ⟨lam, hlam, -⟩ := Shape.exists_bends (σ := σ) one_pos
  have e : ∀ a, ((q a).re : ℂ) = q a := fun a => Complex.ext rfl (hq a).symm
  have e' : ∀ a, ((q' a).re : ℂ) = q' a := fun a => Complex.ext rfl (hq' a).symm
  obtain ⟨E, -⟩ := A.exists_motionEquiv (T := T) (K := K) (K' := K')
    (Shape.isMotion_linePath (q₀ := fun a => (q a).re) (q₁ := fun a => (q' a).re) h.dir_sq hlam
      (fun a b hc hab => h.place_injective a b hc (by rw [← e, ← e b, hab]))
      fun a b hc hab => h'.place_injective a b hc (by rw [← e', ← e' b, hab]))
    (by simpa only [Shape.linePath_zero, e] using h)
    (by simpa only [Shape.linePath_one, e'] using h')
  exact E.finrank_eq

namespace SubTube

variable {N : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {k₀ : (Fin N → ℕ) × (Fin N → ℕ)}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N} {T' : Knot.Tube L'} {ε : ℝ}
  {c : Fin N → Fin m} {δ p : Fin N → ℝ}

/-- **Every matching of the strands** of narrow tubes with those of the tube is that of a motion. -/
theorem exists_isNarrowMotion (h : IsSubTube T T' ε c δ p) {C : ℝ} (hC : C < 1)
    (hroom : ∀ j, |p j| + 2 * ε ≤ C) (f : Strand k₀ ≃ Strand k)
    (hf : ∀ a, (f a).1 = c a.1 ∧ (f a).direction = δ a.1 * a.direction) :
    ∃ P, IsNarrowMotion ε c δ p f P := by
  have hst := isPlaced_push h (Shape.isPlaced_cable T' k₀)
  have hpl := Shape.isPlaced_cable T k
  obtain ⟨C', hC', hCle⟩ := exists_norm_point_le (k := k)
  obtain ⟨lam, hlam, hlam'⟩ := Shape.exists_bends (σ := Strand k₀) (η := (1 - max C C') / 2)
    (by linarith [max_lt hC hC'])
  have e₀ : ∀ a : Strand k₀, ((place ε (δ a.1) (p a.1) a.point).re : ℂ) =
      place ε (δ a.1) (p a.1) a.point := fun a =>
    Complex.ext rfl (by rw [im_place, Shape.point_im]; rfl)
  have e₁ : ∀ a : Strand k, (a.point.re : ℂ) = a.point := fun a =>
    Complex.ext rfl (by rw [Shape.point_im]; rfl)
  refine ⟨Shape.linePath (fun a => (place ε (δ a.1) (p a.1) a.point).re) (fun a => (f a).point.re)
    lam, hf, Shape.isMotion_linePath hst.dir_sq hlam (fun a b hc hab => ?_) fun a b hc hab => ?_,
    fun a => (Shape.linePath_zero _ _ _ a).trans (e₀ a),
    fun a => (Shape.linePath_one _ _ _ a).trans (e₁ _), fun a s hs => ?_⟩
  · exact hst.place_injective a b hc (by rw [← e₀, ← e₀ b, hab])
  · exact f.injective (hpl.place_injective _ _ (((hf a).1.trans hc).trans (hf b).1.symm)
      (by rw [← e₁, ← e₁ (f b), hab]))
  · exact Shape.norm_linePath_lt a (C := max C C') (η := (1 - max C C') / 2)
      (((abs_re_place_le h.pos (h.dir_sq _) _).trans (hroom _)).trans (le_max_left _ _))
      (((Complex.abs_re_le_norm _).trans (hCle _)).trans (le_max_right _ _)) (hlam' a).1
      (hlam' a).2 (by linarith [max_lt hC hC']) hs

end SubTube

/-- **The bound for two like parallels** of a component of a tube: with all parallels directed like
their components, the part of the homology of the cable on which the exchange of the two is `-1` is
no bigger than the homology of the cable without them. -/
def HasLikeBound {R : Type} [Field R] {A : Theory.{0} R 2}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) : Prop :=
  ∀ (q : Fin m → ℕ) (j : Fin m) (hq : q j = 2)
    (π : CablePerm ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ))),
    π.onStrands = Equiv.swap ⟨j, .inl ⟨0, by simp [hq]⟩⟩ ⟨j, .inl ⟨1, by simp [hq]⟩⟩ →
      finrank R (End.eigenspace (A.permMap (hfac (q, 0)) π) (-1)) ≤
        finrank R (⨁ d, A.space (cable T (Function.update q j 0, 0)) d)

end Lasagna

namespace FoamCat.KirbyColour

open Lasagna (Strand cable)
open Lasagna.SubTube

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n}

/-- **The parallels of a component with one parallel after the birth of a pair**: the outer two,
and the others, of which the one of the component has turned. -/
theorem exists_outerPair (hm : m i = 1) :
    ∃ H : Parallel m ⊕ Bool ≃ Parallel (addPair m i),
      (∀ a, (H (.inl a)).1 = a.1 ∧
        parallelSign (H (.inl a)).2 = (if a.1 = i then -1 else 1) * parallelSign a.2) ∧
      H (.inr true) = ⟨i, ⟨0, by simp [addPair]⟩⟩ ∧
        H (.inr false) = ⟨i, ⟨2, by simp [addPair, hm]⟩⟩ := by
  have h1 : 1 < addPair m i i := by simp [addPair]
  have h2 : 2 < addPair m i i := by simp [addPair, hm]
  refine ⟨(pairEquiv (Nat.zero_le (m i))).trans (swapParallel (addPair m i) i 1 2 h1 h2),
    fun a => ?_, ?_, ?_⟩
  · obtain ⟨e, e'⟩ := swapParallel_spec h1 h2 (pairEquiv (Nat.zero_le (m i)) (.inl a))
    rw [Equiv.trans_apply, e']
    refine ⟨e, ?_⟩
    show parallelSign (if a.1 = i then Equiv.swap 1 2 (newNumber i 0 a) else newNumber i 0 a) = _
    by_cases ha : a.1 = i
    · have h0 : (a.2 : ℕ) = 0 := by
        have h := a.2.isLt
        have := congrArg m ha
        omega
      simp [newNumber, skipPair, ha, h0, parallelSign]
    · simp [newNumber, ha]
  · refine parallel_ext (swapParallel_spec h1 h2 _).1 ((swapParallel_spec h1 h2 _).2.trans ?_)
    show (if i = i then Equiv.swap 1 2 (posNumber 0) else posNumber 0) = 0
    rw [if_pos rfl]
    decide
  · refine parallel_ext (swapParallel_spec h1 h2 _).1 ((swapParallel_spec h1 h2 _).2.trans ?_)
    show (if i = i then Equiv.swap 1 2 (negNumber 0) else negNumber 0) = 2
    rw [if_pos rfl]
    decide

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Narrow tubes about the three parallels of a component and the others**: the outer two lie in
one tube, the others in one each. -/
theorem exists_outerTube (T : Knot.Tube L) (hm : m i = 1) :
    ∃ (M : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M) (S : Knot.Tube K) (q : Fin M → ℕ)
      (j : Fin M) (hq : q j = 2) (ε C : ℝ) (c : Fin M → Fin n) (δ p : Fin M → ℝ)
      (G : Strand ((q, 0) : (Fin M → ℕ) × (Fin M → ℕ)) ≃ Parallel (addPair m i))
      (G' : Parallel m ≃ Strand ((Function.update q j 0, 0) : (Fin M → ℕ) × (Fin M → ℕ))),
      IsSubTube T.toSphere S.toSphere ε c δ p ∧ C < 1 ∧ (∀ j, |p j| + 2 * ε ≤ C) ∧
      (∀ a, (G a).1 = c a.1 ∧ parallelSign (G a).2 = δ a.1 * a.direction) ∧
      G ⟨j, .inl ⟨0, by simp [hq]⟩⟩ = ⟨i, ⟨0, by simp [addPair]⟩⟩ ∧
      G ⟨j, .inl ⟨1, by simp [hq]⟩⟩ = ⟨i, ⟨2, by simp [addPair, hm]⟩⟩ ∧
      ∀ a, c (G' a).1 = a.1 ∧
        δ (G' a).1 * (G' a).direction = (if a.1 = i then -1 else 1) * parallelSign a.2 := by
  set M := Fintype.card (Option (Parallel m))
  let u : Option (Parallel m) ≃ Fin M := Fintype.equivFin (Option (Parallel m))
  let s : Parallel m → ℝ := fun a => (if a.1 = i then -1 else 1) * parallelSign a.2
  have hs : ∀ a, s a * s a = 1 := fun a => by
    simp only [s]
    rw [mul_mul_mul_comm, parallelSign_mul_self]
    split_ifs <;> norm_num
  let c : Fin M → Fin n := fun j => (u.symm j).elim i fun a => a.1
  let δ : Fin M → ℝ := fun j => (u.symm j).elim 1 s
  let p : Fin M → ℝ := fun j => (u.symm j).elim 0 fun a => Lasagna.copyRadius a.2
  let q : Fin M → ℕ := fun j => (u.symm j).elim 2 fun _ => 1
  have hq₀ : q (u none) = 2 := by simp [q]
  have hq₁ : ∀ a, q (u (some a)) = 1 := fun a => by simp [q]
  -- the tubes
  obtain ⟨C, hC, hCle⟩ := Lasagna.exists_norm_point_le (k := ((m, 0) : (Fin n → ℕ) × (Fin n → ℕ)))
  have hr : ∀ a : Parallel m, |Lasagna.copyRadius a.2| ≤ C := fun a => by
    have h := hCle ⟨a.1, .inl a.2⟩
    rwa [Strand.point, Sum.elim_inl, Complex.norm_real, Real.norm_eq_abs] at h
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hr ⟨i, ⟨0, by simp [hm]⟩⟩)
  obtain ⟨ε, hε, K, S, hS⟩ := exists_subTube T c δ p
    (fun j => by
      simp only [δ]
      rcases u.symm j with _ | a
      exacts [one_mul 1, hs a])
    (fun j j' h h' => u.symm.injective (by
      simp only [c, p] at h h'
      generalize u.symm j = a at h h' ⊢
      generalize u.symm j' = b at h h' ⊢
      rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · exact absurd h' (Strand.copyRadius_pos _).ne
      · exact absurd h' (Strand.copyRadius_pos _).ne'
      · exact congrArg some (parallel_ext h (Strand.copyRadius_injective h'))))
    (η := (1 - C) / 4) (by linarith)
  -- the strands
  let g : Parallel m ⊕ Bool → Strand ((q, 0) : (Fin M → ℕ) × (Fin M → ℕ)) :=
    Sum.elim (fun a => ⟨u (some a), .inl ⟨0, by simp [hq₁]⟩⟩)
      fun b => ⟨u none, .inl ⟨cond b 0 1, by cases b <;> simp [hq₀]⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Option.some_injective _ (u.injective (congrArg Sigma.fst h)))
      · exact absurd (u.injective (congrArg Sigma.fst h)) (by simp)
      · exact absurd (u.injective (congrArg Sigma.fst h)) (by simp)
      · have h := Sum.inl_injective (eq_of_heq (Sigma.mk.inj h).2)
        cases a <;> cases b <;> simp_all
    · rintro ⟨j, ⟨y, hy⟩ | ⟨y, hy⟩⟩
      · obtain ⟨o, rfl⟩ := u.surjective j
        have hy' : y < q (u o) := hy
        rcases o with _ | a
        · rw [hq₀] at hy'
          interval_cases y
          exacts [⟨.inr true, rfl⟩, ⟨.inr false, rfl⟩]
        · rw [hq₁] at hy'
          interval_cases y
          exact ⟨.inl a, rfl⟩
      · exact absurd hy (Nat.not_lt_zero y)
  let g' : Parallel m → Strand ((Function.update q (u none) 0, 0) : (Fin M → ℕ) × (Fin M → ℕ)) :=
    fun a => ⟨u (some a), .inl ⟨0, by simp [hq₁]⟩⟩
  have hg' : Function.Bijective g' := by
    refine ⟨fun a b h => Option.some_injective _ (u.injective (congrArg Sigma.fst h)), ?_⟩
    rintro ⟨j, ⟨y, hy⟩ | ⟨y, hy⟩⟩
    · obtain ⟨o, rfl⟩ := u.surjective j
      have hy' : y < Function.update q (u none) 0 (u o) := hy
      rcases o with _ | a
      · simp at hy'
      · rw [Function.update_of_ne (by simp), hq₁] at hy'
        interval_cases y
        exact ⟨a, rfl⟩
    · exact absurd hy (Nat.not_lt_zero y)
  obtain ⟨H, hH, hH₀, hH₂⟩ := exists_outerPair hm
  refine ⟨M, K, S, q, u none, hq₀, ε, (1 + C) / 2, c, δ, p, (Equiv.ofBijective g hg).symm.trans H,
    Equiv.ofBijective g' hg', hS, by linarith, fun j => ?_, fun a => ?_, ?_, ?_, fun a => ?_⟩
  · have : |p j| ≤ C := by
      simp only [p]
      rcases u.symm j with _ | a
      exacts [by simpa using hC0, hr a]
    linarith
  · obtain ⟨x, rfl⟩ := hg.surjective a
    rw [Equiv.trans_apply, show (Equiv.ofBijective g hg).symm (g x) = x from
      (Equiv.ofBijective g hg).symm_apply_apply x]
    rcases x with a | b
    · simpa [c, δ, g, s, Strand.direction] using hH a
    · cases b
      · rw [hH₂]
        simp [c, δ, g, Strand.direction, parallelSign]
      · rw [hH₀]
        simp [c, δ, g, Strand.direction, parallelSign]
  · rw [Equiv.trans_apply, ← hH₀]
    exact congrArg H ((Equiv.ofBijective g hg).symm_apply_apply (.inr true))
  · rw [Equiv.trans_apply, ← hH₂]
    exact congrArg H ((Equiv.ofBijective g hg).symm_apply_apply (.inr false))
  · simp [c, δ, g', s, Strand.direction]

variable {R : Type} [Field R] {A : Lasagna.Theory.{0} R 2}
  (hfac : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K) q,
    A.FactorsThroughSymmetricGroups S.toSphere q)
  (hlike : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K),
    Lasagna.HasLikeBound (hfac S))

include hlike in
/-- **The bound for the outer two of three parallels**: the third one turns. -/
theorem finrank_eigenspace_swapMap_le (T : Knot.Tube L) (hm : m i = 1)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T' : Knot.Tube K} {ε : ℝ} {p : Fin n → ℝ}
    (hT' : IsSubTube T.toSphere T'.toSphere ε id (fun j => if j = i then -1 else 1) p) :
    finrank R (End.eigenspace (swapMap (addPair m i) i T (hfac T) 0 2 (by simp [addPair])
      (by simp [addPair, hm]) rfl).toLinearMap (-1)) ≤
        finrank R (⨁ d, A.space (framedCable T' m) d) := by
  obtain ⟨M, K, S, q, j, hq, ε, C, c, δ, p, G, G', hS, hC, hroom, hG, hG₀, hG₁, hG'⟩ :=
    exists_outerTube T hm
  -- the cable of the narrow tubes
  have hg := isTarget_sortTarget (addPair m i)
  set g := sortTarget (addPair m i)
  obtain ⟨P, hP⟩ := exists_isNarrowMotion hS hC hroom (G.trans g) fun a =>
    ⟨(hg _).1.trans (hG a).1, (hg _).2.trans (hG a).2⟩
  obtain ⟨e, he, -⟩ :=
    A.exists_motionEquiv hP.motion (hP.isPlaced_start hS) (hP.isPlaced_end T.toSphere)
  -- the exchange
  set a₀ : Strand ((q, 0) : (Fin M → ℕ) × (Fin M → ℕ)) := ⟨j, .inl ⟨0, by simp [hq]⟩⟩
  set a₁ : Strand ((q, 0) : (Fin M → ℕ) × (Fin M → ℕ)) := ⟨j, .inl ⟨1, by simp [hq]⟩⟩
  obtain ⟨π₀, hπ₀⟩ := Strand.exists_cablePerm (Equiv.swap a₀ a₁) (swap_strand_spec rfl rfl)
  obtain ⟨π, hπ⟩ := Strand.exists_cablePerm (Equiv.swap (g (G a₀)) (g (G a₁)))
    (swap_strand_spec (by rw [(hg _).1, (hg _).1, hG₀, hG₁])
      (by rw [(hg _).2, (hg _).2, (hG _).2, (hG _).2]; rfl))
  have h₁ := hP.comp_permMap (hfac T) (hfac S) hS hC hroom he π₀ π fun a => by
    rw [hπ, hπ₀, (G.trans g).injective.map_swap]
    rfl
  have h₂ : ∀ v, targetMap T (hfac T) hg (swapMap (addPair m i) i T (hfac T) 0 2
      (by simp [addPair]) (by simp [addPair, hm]) rfl v) =
        A.permMap (hfac T _) π (targetMap T (hfac T) hg v) := fun v => by
    refine (targetMap_parallelPerm (hfac T) _ rfl hg v).trans ?_
    refine LinearMap.congr_fun (targetMap_trans (hfac T) hg _ π fun a => ?_) v
    rw [hπ, Equiv.trans_apply, swapParallel, g.injective.map_swap, hG₀, hG₁]
  rw [← StatementNotions.finrank_eigenspace_eq (s := A.permMap (hfac S (q, 0)) π₀)
    (e.trans (targetMap T (hfac T) hg).symm) fun v => (targetMap T (hfac T) hg).injective (by
      have h₁ := LinearMap.congr_fun h₁ v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁
      simp [h₁, h₂])]
  -- the others
  refine (hlike S q j hq π₀ hπ₀).trans_eq (A.finrank_eq_of_isPlaced (T := T.toSphere)
    ((isPlaced_push hS (Lasagna.Shape.isPlaced_cable S.toSphere _)).reindex G'
      (fun a => (hG' a).1.symm) (fun _ => rfl) fun a => (hG' a).2.symm)
    (isPlaced_push hT' (isPlaced_framedCable T' m)) (fun a => ?_) fun a => ?_)
  · rw [im_place, Lasagna.Shape.point_im]
  · rw [im_place, Complex.ofReal_im]

section

variable [CharZero R]

include hfac in
/-- **The exchange of the outer two of three parallels, the birth and the death of a pair.** -/
theorem exchange_birth_death (hA : A.IsKhRTwo) (T : Knot.Tube L) (hm : m i = 1) :
    let s := swapMap (addPair m i) i T (hfac T) 0 2 (by simp [addPair]) (by simp [addPair, hm]) rfl
    let C := birthMap A T (Nat.zero_le (m i)) (rfl : addPair m i = addPair m i)
    let P := deathMap A T (Nat.zero_le (m i)) (rfl : addPair m i = addPair m i)
    (∀ v, s (s v) = v) ∧ (∀ u, P (C u) = u + u) ∧ ∀ u, P (s (C u)) = u := by
  obtain ⟨x, hx, hcap⟩ := exists_isHandleValue hA
  refine ⟨fun v => swapMap_swapMap_self (hfac T) _ _ _ v, fun u => ?_, fun u => ?_⟩
  · have h := LinearMap.congr_fun
      (deathMap_comp_birthMap (T := T) hA hx (Nat.zero_le (m i)) (rfl : addPair m i = _)) u
    rwa [LinearMap.smul_apply, two_smul] at h
  · have h := swapMap_birthMap (hfac T) (j := 0) (j' := 1) (x := 0) (y := 2) (x' := 0) (y' := 0)
      (Lasagna.Theory.ignoresSweptFields_of_ignoresFraming hA.ignoresFraming T.toSphere)
      (hasUniqueGeneratorShells_of_cap hA hcap T) (rfl : addPair m i = _) (Nat.zero_le (m i))
      hm.ge (by simp [addPair]) (by simp [addPair, hm]) rfl (by simp [hm]) (by simp [hm]) rfl
      (.inr (by decide)) (fun l hl => by
        obtain rfl : l = 0 := by omega
        decide) u
    show deathMap A T _ _ (swapMap (addPair m i) i T (hfac T) 0 2 _ _ _ (birthMap A T _ _ u)) = u
    rw [h, swapMap_self]
    exact LinearMap.congr_fun (deathMap_succ_comp_birthMap A T (Nat.zero_le (m i)) hm.ge rfl) u

include hlike in
/-- **The braid relation of three parallels** from the bound for two like ones. -/
theorem exchange_braid_of_hasLikeBound (hA : A.IsKhRTwo) (T : Knot.Tube L) (hm : m i = 1) :
    let s : Module.End R (⨁ d, A.space (framedCable T (addPair m i)) d) :=
      (swapMap (addPair m i) i T (hfac T) 0 2 (by simp [addPair]) (by simp [addPair, hm])
        rfl).toLinearMap
    let U : Module.End R (⨁ d, A.space (framedCable T (addPair m i)) d) :=
      birthMap A T (Nat.zero_le (m i)) rfl ∘ₗ deathMap A T (Nat.zero_le (m i)) rfl
    s * (1 - U) * s = (1 - U) * s * (1 - U) := by
  intro s U
  have hδ : ∀ j : Fin n, (if j = i then -1 else 1 : ℝ) * (if j = i then -1 else 1) = 1 :=
    fun j => by split_ifs <;> norm_num
  -- the component turned twice
  obtain ⟨ε, -, K, T', hT'⟩ := exists_subTube T id (fun j => if j = i then -1 else 1) 0 hδ
    (fun _ _ h _ => h) one_pos
  obtain ⟨ε', -, K', T'', hT''⟩ := exists_subTube T' id (fun j => if j = i then -1 else 1) 0 hδ
    (fun _ _ h _ => h) one_pos
  have := hA.finiteDimensional_space (framedCable T (addPair m i))
  have := hA.finiteDimensional_space (framedCable T' (addPair m i))
  obtain ⟨h₁, h₂, h₃⟩ := exchange_birth_death hfac hA T hm
  obtain ⟨h₁', h₂', h₃'⟩ := exchange_birth_death hfac hA T' hm
  refine StatementNotions.exchange_braid_of_finrank h₁ h₂ h₃
    ((finrank_eigenspace_swapMap_le hfac hlike T hm hT').trans
      ((StatementNotions.finrank_le_finrank_of_exchange h₁' h₂' h₃').trans
        ((finrank_eigenspace_swapMap_le hfac hlike T' hm hT'').trans_eq ?_)))
  refine A.finrank_eq_of_isPlaced (T := T.toSphere)
    ((isPlaced_push hT' (isPlaced_push hT'' (isPlaced_framedCable T'' m))).reindex (.refl _)
      (fun _ => rfl) (fun _ => rfl) fun a => ?_)
    (isPlaced_framedCable T m) (fun a => ?_) fun a => ?_
  · exact (one_mul _).symm.trans ((congrArg (· * _) (hδ a.1).symm).trans (mul_assoc _ _ _))
  · rw [im_place, im_place, Complex.ofReal_im]
  · exact Complex.ofReal_im _

end

end FoamCat.KirbyColour

end
