/-
Regular projections and Gauss diagrams of links in thickened surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Virtual.GaussDiagram
import Canon.Bridge.Proofs.Virtual.SurfaceLinkModel
import Canon.Lemmas.GaussDiagram.ReadOff
import Canon.Lemmas.Virtual.GaussDiagramMap

/-!
# Gauss diagrams of links in thickened surfaces in the two parts of the library

Let `P` be modelled by `L` (`Virtual.SurfaceLink.IsModelledBy`).  Then the projection of `P` is
regular exactly when that of `L` is generic, and the successor form of a Gauss diagram of `P` is a
Gauss diagram of `L`.

## Main results

* `Virtual.SurfaceLink.IsModelledBy.isRegular_iff`: regular projections are generic projections.
* `Virtual.SurfaceLink.IsModelledBy.isGaussDiagramOf`: the Gauss diagrams correspond.
-/

open scoped Manifold ContDiff
open Module Real

noncomputable section

namespace Virtual

/-- Positivity of a pair, as positivity of the frame that it forms. -/
theorem isPositivePair_iff_isPositiveFrame
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (u v : EuclideanSpace ℝ (Fin 2)) :
    IsPositivePair o u v ↔ Canon.IsPositiveFrame o (Canon.planeFrame u v) := by
  have h : (fun k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) => if (k : ℕ) = 0 then u else v) =
      Canon.planeFrame u v := by
    funext k
    obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).surjective k
    fin_cases j <;> simp [Canon.planeFrame]
  simp only [IsPositivePair, Canon.IsPositiveFrame, h]
  exact exists_congr fun f => exists_congr fun hf => and_congr_left' eq_comm

/-- A positive factor on both vectors keeps the positivity of a pair. -/
theorem isPositivePair_smul_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (o : Orientation ℝ V (Fin d)) {c : ℝ} (hc : 0 < c) (u v : V) :
    IsPositivePair o (c • u) (c • v) ↔ IsPositivePair o u v := by
  refine exists_congr fun f => exists_congr fun hf => and_congr_right fun _ => ?_
  have h : (fun k : Fin d => if (k : ℕ) = 0 then c • u else c • v) =
      fun k : Fin d => c • if (k : ℕ) = 0 then u else v := by
    funext k
    split_ifs <;> rfl
  rw [h, f.map_smul_univ (fun _ => c) _]
  rw [smul_eq_mul, Finset.prod_const]
  exact mul_pos_iff_of_pos_left (pow_pos hc _)

namespace SurfaceLink

variable {P : SurfaceLink} {L : Canon.LinkInThickenedSurface}
  {e : P.S ≃ₘ⟮P.model, 𝓡 2⟯ L.surface.carrier} {hn : P.n = L.link.numComponents}

/-- The projection of a link read with period one. -/
theorem shadow_eq_of_model
    (hc : ∀ i t, (L.link.curve (Fin.cast hn i) t).1 = e (P.proj i (2 * π * t)))
    (i : Fin P.n) : L.link.shadow (Fin.cast hn i) = e ∘ fun t => P.proj i (2 * π * t) :=
  funext (hc i)

/-- The velocity of the projection read with period one. -/
theorem shadowVelocity_eq_of_model
    (hc : ∀ i t, (L.link.curve (Fin.cast hn i) t).1 = e (P.proj i (2 * π * t)))
    (i : Fin P.n) (t : ℝ) :
    L.link.shadowVelocity (Fin.cast hn i) t =
      (2 * π) • (mfderiv P.model (𝓡 2) e (P.proj i (2 * π * t)) (P.tangent i (2 * π * t)) :
        EuclideanSpace ℝ (Fin 2)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) P.model (P.proj i) (2 * π * t) :=
    ((contMDiff_fst.comp (P.link.contMDiff i)).mdifferentiable (by simp)) _
  have hl : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * π * s) t :=
    mdifferentiableAt_iff_differentiableAt.2 hl.differentiableAt
  have h3 : MDifferentiableAt P.model (𝓡 2) e (P.proj i (2 * π * t)) :=
    e.mdifferentiable (by simp) _
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * π * s) t (1 : ℝ) =
      (2 * π) • (1 : ℝ) := by
    rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
    exact hl.deriv
  let c : ℝ → ℝ := fun s => 2 * π * s
  have hcomp : L.link.shadow (Fin.cast hn i) = e ∘ (P.proj i ∘ c) := shadow_eq_of_model hc i
  let A : P.E →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv P.model (𝓡 2) e (P.proj i (c t))
  let B : ℝ →L[ℝ] P.E := mfderiv 𝓘(ℝ, ℝ) P.model (P.proj i) (c t)
  let C : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c t
  have hC : C 1 = (2 * π) • (1 : ℝ) := hd
  have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (e ∘ (P.proj i ∘ c)) t = A.comp (B.comp C) :=
    (mfderiv_comp t h3 (h1.comp t h2)).trans
      (congrArg (fun D : ℝ →L[ℝ] P.E => A.comp D) (mfderiv_comp t h1 h2))
  show (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (L.link.shadow (Fin.cast hn i)) t : ℝ →L[ℝ] _) (1 : ℝ) =
    (2 * π) • A (B 1)
  rw [hcomp]
  refine Eq.trans (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => D 1) e1) ?_
  show A (B (C 1)) = _
  rw [hC, map_smul, map_smul]

/-- Two parameters of one point of a link differ by a period. -/
theorem eq_or_of_proj_eq (P : SurfaceLink) {i j : Fin P.n} {s t : ℝ}
    (hp : P.proj i s = P.proj j t) (hh : P.height i s = P.height j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) :=
  P.link.injective (Prod.ext hp (Subtype.ext hh))

/-- The projection, height and tangent of a link have period `2π`. -/
theorem tangent_add_int_mul (P : SurfaceLink) (i : Fin P.n) (s : ℝ) (k : ℤ) :
    P.proj i (s + k * (2 * π)) = P.proj i s ∧ P.height i (s + k * (2 * π)) = P.height i s ∧
      (P.tangent i (s + k * (2 * π)) : P.E) = P.tangent i s := by
  have hper := (P.link.periodic i).int_mul k
  refine ⟨congrArg Prod.fst (hper s), congrArg (fun x => (x.2 : ℝ)) (hper s), ?_⟩
  have hf : P.proj i ∘ (fun u : ℝ => u + k * (2 * π)) = P.proj i :=
    funext fun u => congrArg Prod.fst (hper u)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) P.model (P.proj i) (s + k * (2 * π)) :=
    ((contMDiff_fst.comp (P.link.contMDiff i)).mdifferentiable (by simp)) _
  have hl : HasDerivAt (fun u : ℝ => u + k * (2 * π)) 1 s := (hasDerivAt_id s).add_const _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + k * (2 * π)) s :=
    mdifferentiableAt_iff_differentiableAt.2 hl.differentiableAt
  have h3 := mfderiv_comp s h1 h2
  rw [hf] at h3
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + k * (2 * π)) s (1 : ℝ) = (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact hl.deriv
  show (mfderiv 𝓘(ℝ, ℝ) P.model (P.proj i) (s + k * (2 * π)) (1 : ℝ) : P.E) =
    mfderiv 𝓘(ℝ, ℝ) P.model (P.proj i) s (1 : ℝ)
  rw [h3]
  show _ = mfderiv 𝓘(ℝ, ℝ) P.model (P.proj i) (s + k * (2 * π))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + k * (2 * π)) s (1 : ℝ))
  rw [hd]

variable (hc : ∀ i t, (L.link.curve (Fin.cast hn i) t).1 = e (P.proj i (2 * π * t)))
  (hh : ∀ i t, L.link.height (Fin.cast hn i) t = P.height i (2 * π * t))

include hc in
/-- Two points lie over one point of the surface exactly when their projections do so. -/
theorem shadow_eq_iff_of_model (i j : Fin P.n) (s t : ℝ) :
    L.link.shadow (Fin.cast hn i) s = L.link.shadow (Fin.cast hn j) t ↔
      P.proj i (2 * π * s) = P.proj j (2 * π * t) := by
  rw [shadow_eq_of_model hc, shadow_eq_of_model hc]
  exact e.injective.eq_iff

include hc in
/-- Linear independence of two velocities is that of the two tangent vectors. -/
theorem linearIndependent_iff_of_model (i j : Fin P.n) (s t : ℝ)
    (h : P.proj i (2 * π * s) = P.proj j (2 * π * t)) :
    LinearIndependent ℝ ![L.link.shadowVelocity (Fin.cast hn i) s,
        L.link.shadowVelocity (Fin.cast hn j) t] ↔
      LinearIndependent ℝ (M := P.E)
        ![P.tangent i (2 * π * s), P.tangent j (2 * π * t)] := by
  rw [shadowVelocity_eq_of_model hc, shadowVelocity_eq_of_model hc]
  let A : P.E →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv P.model (𝓡 2) e (P.proj i (2 * π * s))
  have hA : Function.Injective ((2 * π) • A).toLinearMap := fun x y hxy =>
    (e.mfderivToContinuousLinearEquiv (by simp) (P.proj i (2 * π * s))).injective
      (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (mul_pos two_pos pi_pos).ne' hxy)
  let D : P.S → (P.E →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun y => mfderiv P.model (𝓡 2) e y
  have hi : D (P.proj j (2 * π * t)) = A := (congrArg D h).symm
  have hfun : (![(2 * π) • A (P.tangent i (2 * π * s)),
      (2 * π) • (mfderiv P.model (𝓡 2) e (P.proj j (2 * π * t)) (P.tangent j (2 * π * t)) :
        EuclideanSpace ℝ (Fin 2))] : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
      ((2 * π) • A).toLinearMap ∘
        (![P.tangent i (2 * π * s), P.tangent j (2 * π * t)] : Fin 2 → P.E) := by
    funext k
    fin_cases k
    · rfl
    · exact congrArg (fun B : P.E →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        (2 * π) • B (P.tangent j (2 * π * t))) hi
  show LinearIndependent ℝ (![(2 * π) • A (P.tangent i (2 * π * s)),
      (2 * π) • (mfderiv P.model (𝓡 2) e (P.proj j (2 * π * t)) (P.tangent j (2 * π * t)) :
        EuclideanSpace ℝ (Fin 2))] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ↔ _
  rw [hfun]
  exact LinearMap.linearIndependent_iff_of_injOn ((2 * π) • A).toLinearMap hA.injOn

include hc in
/-- A regular projection is generic. -/
theorem isGeneric_of_isRegular (h : P.IsRegular) : L.link.IsGeneric := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hsame : ∀ {i j : Fin P.n} {s t : ℝ}, s ∈ Set.Ico (0 : ℝ) 1 → t ∈ Set.Ico (0 : ℝ) 1 →
      P.proj i (2 * π * s) = P.proj j (2 * π * t) →
      P.height i (2 * π * s) = P.height j (2 * π * t) →
      (Fin.cast hn i, s) = (Fin.cast hn j, t) := by
    intro i j s t hs ht hp hH
    obtain ⟨rfl, k, hk⟩ := P.eq_or_of_proj_eq hp hH
    have hst : s - t = k := mul_left_cancel₀ h2π.ne' (by linear_combination hk)
    have h1 : |((k : ℤ) : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    subst this
    simp only [Int.cast_zero, sub_eq_zero] at hst
    rw [hst]
  refine ⟨fun i t => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i', Fin.cast hn i' = i := (finCongr hn).surjective i
    rw [shadowVelocity_eq_of_model hc]
    refine smul_ne_zero h2π.ne' fun h0 => h.1 i (2 * π * t) ?_
    exact (e.mfderivToContinuousLinearEquiv (by simp) _).injective (h0.trans (map_zero _).symm)
  · obtain ⟨i, s⟩ := p
    obtain ⟨j, t⟩ := q
    obtain ⟨l, u⟩ := r
    obtain ⟨i, rfl⟩ : ∃ i', Fin.cast hn i' = i := (finCongr hn).surjective i
    obtain ⟨j, rfl⟩ : ∃ j', Fin.cast hn j' = j := (finCongr hn).surjective j
    obtain ⟨l, rfl⟩ : ∃ l', Fin.cast hn l' = l := (finCongr hn).surjective l
    rw [shadow_eq_iff_of_model hc] at hpq hpr
    rcases h.2.1 i j l _ _ _ hpq (hpq.symm.trans hpr) with hH | hH | hH
    · exact Or.inl (hsame hp hq hpq hH)
    · exact Or.inr (Or.inr (hsame hq hr (hpq.symm.trans hpr) hH))
    · exact Or.inr (Or.inl (hsame hp hr hpr hH))
  · obtain ⟨i, s⟩ := p
    obtain ⟨j, t⟩ := q
    obtain ⟨i, rfl⟩ : ∃ i', Fin.cast hn i' = i := (finCongr hn).surjective i
    obtain ⟨j, rfl⟩ : ∃ j', Fin.cast hn j' = j := (finCongr hn).surjective j
    rw [shadow_eq_iff_of_model hc] at hpq
    exact (linearIndependent_iff_of_model hc i j s t hpq).2
      (h.2.2 i j _ _ hpq fun hH => hne (hsame hp hq hpq hH))

include hc in
/-- A generic projection is regular. -/
theorem isRegular_of_isGeneric (h : L.link.IsGeneric) : P.IsRegular := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hnorm : ∀ (i : Fin P.n) (s : ℝ), ∃ s' ∈ Set.Ico (0 : ℝ) 1,
      P.proj i (2 * π * s') = P.proj i s ∧ P.height i (2 * π * s') = P.height i s ∧
        (P.tangent i (2 * π * s') : P.E) = P.tangent i s := fun i s => by
    refine ⟨Int.fract (s / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have e1 : 2 * π * Int.fract (s / (2 * π)) = s + ((-⌊s / (2 * π)⌋ : ℤ) : ℝ) * (2 * π) := by
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ h2π.ne']
      push_cast
      ring
    rw [e1]
    exact P.tangent_add_int_mul i s _
  refine ⟨fun i s h0 => h.immersed (Fin.cast hn i) (s / (2 * π)) ?_,
    fun i j l s t u hst htu => ?_, fun i j s t hst hne => ?_⟩
  · have key := shadowVelocity_eq_of_model (L := L) hc i (s / (2 * π))
    have e1 : 2 * π * (s / (2 * π)) = s := mul_div_cancel₀ _ h2π.ne'
    rw [key, e1]
    have e2 : (mfderiv P.model (𝓡 2) e (P.proj i s) (P.tangent i s) :
        EuclideanSpace ℝ (Fin 2)) = 0 :=
      (congrArg (mfderiv P.model (𝓡 2) e (P.proj i s)) h0).trans
        (ContinuousLinearMap.map_zero _)
    refine (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (2 * π) • x) e2).trans ?_
    exact smul_zero (M := ℝ) (A := EuclideanSpace ℝ (Fin 2)) (2 * π)
  · obtain ⟨s', hs, ps, gs, -⟩ := hnorm i s
    obtain ⟨t', ht, pt, gt, -⟩ := hnorm j t
    obtain ⟨u', hu, pu, gu, -⟩ := hnorm l u
    rcases h.double (Fin.cast hn i, s') (Fin.cast hn j, t') (Fin.cast hn l, u') hs ht hu
      ((shadow_eq_iff_of_model hc i j s' t').2 (by rw [ps, pt, hst]))
      ((shadow_eq_iff_of_model hc i l s' u').2 (by rw [ps, pu, hst, htu])) with he | he | he
    all_goals obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
    all_goals have he1' := Fin.cast_injective hn he1
    · exact Or.inl (by rw [← gs, ← gt, show i = j from he1', show s' = t' from he2])
    · exact Or.inr (Or.inr (by rw [← gs, ← gu, show i = l from he1', show s' = u' from he2]))
    · exact Or.inr (Or.inl (by rw [← gt, ← gu, show j = l from he1', show t' = u' from he2]))
  · obtain ⟨s', hs, ps, gs, ds⟩ := hnorm i s
    obtain ⟨t', ht, pt, gt, dt⟩ := hnorm j t
    have hne' : (Fin.cast hn i, s') ≠ (Fin.cast hn j, t') := fun he => hne (by
      obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
      rw [← gs, ← gt, show i = j from Fin.cast_injective hn he1, show s' = t' from he2])
    have hp : P.proj i (2 * π * s') = P.proj j (2 * π * t') := by rw [ps, pt, hst]
    have hli : LinearIndependent ℝ ![L.link.shadowVelocity (Fin.cast hn i) s',
        L.link.shadowVelocity (Fin.cast hn j) t'] :=
      h.transverse (Fin.cast hn i, s') (Fin.cast hn j, t') hs ht hne'
        ((shadow_eq_iff_of_model hc i j s' t').2 hp)
    have hli' := (linearIndependent_iff_of_model hc i j s' t' hp).1 hli
    have hfun : (![P.tangent i (2 * π * s'), P.tangent j (2 * π * t')] : Fin 2 → P.E) =
        ![P.tangent i s, P.tangent j t] :=
      congrArg₂ (fun a b : P.E => ![a, b]) ds dt
    exact cast (congrArg (fun w : Fin 2 → P.E => LinearIndependent ℝ w) hfun) hli'

include hc hh in
/-- A Gauss diagram of a link goes to one of the same link read through a diffeomorphism. -/
theorem isGaussDiagramOf_of_model
    (ho : P.orientation.Preserves (Manifold.Orientation.ofOther L.surface.orientation) e)
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    G.toSuccessor.IsGaussDiagramOf L.link := by
  classical
  obtain ⟨hreg, ends, θ, hends, hinc, hθ, harr, hall⟩ := hG
  have h2π : (0 : ℝ) < 2 * π := by positivity
  choose circ hcirc using G.mem_iff
  have hmem : ∀ x, x ∈ ends (circ x) := fun x => by
    rw [← Cycle.mem_coe_iff, ← hends]
    exact (hcirc x _).2 rfl
  have huniq : ∀ {x i}, x ∈ ends i → circ x = i := fun {x i} hx => by
    refine ((hcirc x i).1 ?_).symm
    rw [hends, Cycle.mem_coe_iff]
    exact hx
  -- the place of an end with period one
  let v : Fin G.arrows × Bool → Fin L.link.numComponents × ℝ := fun x =>
    (Fin.cast hn (circ x), θ x / (2 * π))
  have hvmem : ∀ x, (v x).2 ∈ Set.Ico (0 : ℝ) 1 := fun x =>
    ⟨div_nonneg (hθ x).1 h2π.le, (div_lt_one h2π).2 (hθ x).2⟩
  have hvinj : Function.Injective v := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    have hcy : circ x = circ y := Fin.cast_injective hn h1
    have hθxy : θ x = θ y := (div_left_inj' h2π.ne').1 h2
    by_contra hne
    have hpw : (ends (circ x)).Pairwise fun a b => θ a ≠ θ b := (hinc _).imp ne_of_lt
    have : Std.Symm fun a b : Fin G.arrows × Bool => θ a ≠ θ b := ⟨fun _ _ h => h.symm⟩
    exact hpw.forall (hmem x) (hcy ▸ hmem y) hne hθxy
  have hmul : ∀ x, 2 * π * (v x).2 = θ x := fun x => mul_div_cancel₀ _ h2π.ne'
  have hend : ∀ a, (a, false) ∈ ends (circ (a, false)) ∧ (a, true) ∈ ends (circ (a, true)) :=
    fun a => ⟨hmem _, hmem _⟩
  have hcross : ∀ a, P.proj (circ (a, false)) (θ (a, false)) =
        P.proj (circ (a, true)) (θ (a, true)) ∧
      P.height (circ (a, true)) (θ (a, true)) < P.height (circ (a, false)) (θ (a, false)) ∧
      (G.sign a = 1 ↔ IsPositivePair (P.orientation.toFun (P.proj (circ (a, false)) (θ (a, false))))
        (P.tangent (circ (a, false)) (θ (a, false)))
        (P.tangent (circ (a, true)) (θ (a, true)))) := fun a => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := harr a _ _ (hend a).1 (hend a).2
    exact ⟨h1, h2, h3⟩
  have hshadow : ∀ a, L.link.shadow (v (a, false)).1 (v (a, false)).2 =
      L.link.shadow (v (a, true)).1 (v (a, true)).2 := fun a => by
    refine (shadow_eq_iff_of_model hc _ _ _ _).2 ?_
    rw [hmul, hmul]
    exact (hcross a).1
  have hheight : ∀ a, L.link.height (v (a, true)).1 (v (a, true)).2 <
      L.link.height (v (a, false)).1 (v (a, false)).2 := fun a => by
    show L.link.height (Fin.cast hn _) _ < L.link.height (Fin.cast hn _) _
    rw [hh, hh, hmul, hmul]
    exact (hcross a).2.1
  -- a double point is the place of an end
  have hdouble : ∀ p : Fin L.link.numComponents × ℝ, p.2 ∈ Set.Ico (0 : ℝ) 1 →
      (L.link.IsDoublePoint p ↔ ∃ x, v x = p) := by
    intro p hp
    constructor
    · rintro ⟨⟨j, t⟩, ht, hne, hsh⟩
      obtain ⟨i, s⟩ := p
      obtain ⟨i, rfl⟩ : ∃ i', Fin.cast hn i' = i := (finCongr hn).surjective i
      obtain ⟨j, rfl⟩ : ∃ j', Fin.cast hn j' = j := (finCongr hn).surjective j
      have hsh' : P.proj j (2 * π * t) = P.proj i (2 * π * s) :=
        (shadow_eq_iff_of_model hc j i t s).1 hsh
      have hlt : P.height j (2 * π * t) ≠ P.height i (2 * π * s) := fun hH => hne (by
        obtain ⟨rfl, k, hk⟩ := P.eq_or_of_proj_eq hsh' hH
        refine ⟨rfl, -k, ?_⟩
        show s = t + ((-k : ℤ) : ℝ)
        push_cast
        exact mul_left_cancel₀ h2π.ne' (by linear_combination -hk))
      have hb : ∀ {w : ℝ}, w ∈ Set.Ico (0 : ℝ) 1 → 0 ≤ 2 * π * w ∧ 2 * π * w < 2 * π :=
        fun hw => ⟨mul_nonneg h2π.le hw.1, by nlinarith [hw.2]⟩
      have hval : ∀ {x : Fin G.arrows × Bool} {w : ℝ} {l : Fin P.n},
          x ∈ ends l → θ x = 2 * π * w → v x = (Fin.cast hn l, w) := fun {x w l} hx hw => by
        refine Prod.ext (congrArg (Fin.cast hn) (huniq hx)) ?_
        show θ x / (2 * π) = w
        rw [hw, mul_div_cancel_left₀ _ h2π.ne']
      rcases hlt.lt_or_gt with hlt | hlt
      · obtain ⟨a, ha, -, ha', -⟩ := hall i _ j _ (hb hp).1 (hb hp).2 (hb ht).1 (hb ht).2
          ⟨hsh'.symm, hlt⟩
        exact ⟨(a, false), hval ha ha'⟩
      · obtain ⟨a, -, ha, -, ha'⟩ := hall j _ i _ (hb ht).1 (hb ht).2 (hb hp).1 (hb hp).2
          ⟨hsh', hlt⟩
        exact ⟨(a, true), hval ha ha'⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      have hne : ∀ c, ¬((v (a, !c)).1 = (v (a, c)).1 ∧
          ∃ k : ℤ, (v (a, c)).2 = (v (a, !c)).2 + k) := by
        rintro c ⟨h1, k, hk⟩
        have h1' := hvmem (a, c)
        have h2' := hvmem (a, !c)
        have hk1 : |((k : ℤ) : ℝ)| < 1 :=
          abs_lt.2 ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩
        have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
        subst hk0
        have := hvinj (Prod.ext h1 (by simpa using hk.symm))
        simp at this
      refine ⟨v (a, !b), hvmem _, hne b, ?_⟩
      cases b
      · exact (hshadow a).symm
      · exact hshadow a
  refine ⟨isGeneric_of_isRegular hc hreg, fun x => v (GaussDiagramB.endFlip G.arrows x),
    hvinj.comp (Equiv.injective _), fun p => ⟨?_, fun ⟨hp, hd⟩ => ?_⟩, fun a => ?_, fun x => ?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨hvmem _, (hdouble _ (hvmem _)).2 ⟨_, rfl⟩⟩
  · obtain ⟨x, hx⟩ := (hdouble p hp).1 hd
    exact ⟨GaussDiagramB.endFlip G.arrows x, by simpa using hx⟩
  · simp only [GaussDiagramB.endFlip_apply, Bool.not_true, Bool.not_false]
    refine ⟨hshadow a, hheight a, ?_⟩
    rw [GaussDiagramB.toSuccessor_isPositive, (hcross a).2.2,
      ← isPositivePair_iff_isPositiveFrame]
    show _ ↔ IsPositivePair _ (L.link.shadowVelocity (Fin.cast hn _) _)
      (L.link.shadowVelocity (Fin.cast hn _) _)
    rw [shadowVelocity_eq_of_model hc, shadowVelocity_eq_of_model hc]
    refine Iff.trans ?_ (isPositivePair_smul_iff _ h2π _ _).symm
    rw [hmul, hmul]
    have key := positivePair_mfderiv_iff_of_preservesAt (ho (P.proj (circ (a, false)) (θ (a, false))))
      (P.tangent (circ (a, false)) (θ (a, false))) (P.tangent (circ (a, true)) (θ (a, true)))
    have hpt : L.link.shadow (v (a, false)).1 (v (a, false)).2 =
        e (P.proj (circ (a, false)) (θ (a, false))) := by
      show L.link.shadow (Fin.cast hn _) _ = _
      rw [shadow_eq_of_model hc, Function.comp_apply, hmul]
    rw [show L.surface.orientation.orient (L.link.shadow (Fin.cast hn (circ (a, false)))
      (v (a, false)).2) = L.surface.orientation.orient
        (e (P.proj (circ (a, false)) (θ (a, false)))) from congrArg _ hpt, ← (hcross a).1]
    exact key.symm
  · obtain ⟨w, rfl⟩ := (GaussDiagramB.endFlip G.arrows).surjective x
    rw [GaussDiagramB.toSuccessor_next]
    simp only [GaussDiagramB.endFlip_apply, Bool.not_not]
    show (v (G.next w)).1 = (v w).1 ∧ _
    have hw := hmem w
    have hnx : G.next w = (ends (circ w)).next w hw := G.next_eq_list_next hends hw
    have hcn : circ (G.next w) = circ w := huniq (by rw [hnx]; exact List.next_mem _ _ _)
    refine ⟨congrArg (Fin.cast hn) hcn, ?_⟩
    obtain ⟨k, hk1, hk2, hk3⟩ := GaussDiagramB.exists_next_window (hinc (circ w))
      (fun e _ => hθ e) hw
    rw [← hnx] at hk1 hk2 hk3
    refine ⟨(θ (G.next w) + k * (2 * π) - θ w) / (2 * π), div_pos (by linarith) h2π,
      (div_le_one h2π).2 (by linarith), ⟨k, ?_⟩, fun u hu hd => ?_⟩
    · show θ w / (2 * π) + _ = θ (G.next w) / (2 * π) + k
      field_simp
      ring
    · obtain ⟨hu1, hu2⟩ := hu
      have hd' : L.link.IsDoublePoint ((v w).1, Int.fract u) := by
        obtain ⟨q, hq, hne, hsh⟩ := hd
        refine ⟨q, hq, fun ⟨h1, m, hm⟩ => hne ⟨h1, m + ⌊u⌋, ?_⟩, hsh.trans ?_⟩
        · have hfr : Int.fract u + ⌊u⌋ = u := Int.fract_add_floor u
          dsimp only at hm ⊢
          push_cast
          linarith
        · show L.link.shadow (Fin.cast hn _) u = L.link.shadow (Fin.cast hn _) (Int.fract u)
          rw [shadow_eq_of_model hc]
          show e (P.proj _ (2 * π * u)) = e (P.proj _ (2 * π * Int.fract u))
          have e1 : 2 * π * Int.fract u = 2 * π * u + ((-⌊u⌋ : ℤ) : ℝ) * (2 * π) := by
            rw [Int.fract]
            push_cast
            ring
          rw [e1, (P.tangent_add_int_mul _ _ _).1]
      obtain ⟨c, hc'⟩ := (hdouble _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).1 hd'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hc'
      have hcw : circ c = circ w := Fin.cast_injective hn h1
      have hθc : θ c = 2 * π * Int.fract u := (hmul c).symm.trans (congrArg (2 * π * ·) h2)
      have e2 : θ c + ⌊u⌋ * (2 * π) = 2 * π * u := by
        rw [hθc, Int.fract]
        ring
      refine hk3 c (hcw ▸ hmem c) ⌊u⌋ ⟨?_, ?_⟩ <;> rw [e2]
      · have := hmul w
        dsimp only [v] at hu1
        rw [div_lt_iff₀ h2π] at hu1
        linarith
      · dsimp only [v] at hu2
        rw [← add_div, lt_div_iff₀ h2π] at hu2
        linarith
  · show (Finset.univ.filter fun i => (G.circle i).length = 0).card = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_equiv (finCongr hn) fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hends, Cycle.length_coe]
    constructor
    · intro hi x hx
      have he : circ _ = i := Fin.cast_injective hn hx
      have := hmem (GaussDiagramB.endFlip G.arrows x)
      rw [he, List.length_eq_zero_iff.1 hi] at this
      exact List.not_mem_nil this
    · intro hi
      by_contra hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne)
      refine hi (GaussDiagramB.endFlip G.arrows y) ?_
      show Fin.cast hn (circ _) = Fin.cast hn i
      rw [show GaussDiagramB.endFlip G.arrows (GaussDiagramB.endFlip G.arrows y) = y by simp,
        huniq hy]

/-- **Regular projections are generic projections.** -/
theorem IsModelledBy.isRegular_iff {P : SurfaceLink} {L : Canon.LinkInThickenedSurface}
    (h : P.IsModelledBy L) : P.IsRegular ↔ L.link.IsGeneric := by
  obtain ⟨e, -, hn, hl⟩ := h
  exact ⟨isGeneric_of_isRegular (e := e) fun i t => (hl i t).1,
    isRegular_of_isGeneric (e := e) fun i t => (hl i t).1⟩

/-- **The successor form of a Gauss diagram of a link is a Gauss diagram of its model.** -/
theorem IsModelledBy.isGaussDiagramOf {P : SurfaceLink} {L : Canon.LinkInThickenedSurface}
    (h : P.IsModelledBy L) {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    G.toSuccessor.IsGaussDiagramOf L.link := by
  obtain ⟨e, ho, hn, hl⟩ := h
  exact isGaussDiagramOf_of_model (fun i t => (hl i t).1) (fun i t => (hl i t).2) ho hG

end SurfaceLink

end Virtual
