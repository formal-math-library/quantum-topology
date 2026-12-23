/-
A cyclic triangle is reached, unchanged over its disc, from arcs with a tail that can be tucked.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.CyclicSlots
import Canon.FoamCategories.Ball.Proofs.Insertions.Enlarge
import Canon.FoamCategories.Ball.Proofs.Insertions.Fine
import Canon.FoamCategories.Ball.Proofs.Insertions.LegTurn
import Canon.FoamCategories.Ball.Proofs.Insertions.LevelledTurnExists
import Canon.FoamCategories.Ball.Proofs.Insertions.Offsets
import Canon.FoamCategories.Ball.Proofs.Insertions.TriangleTail
import Canon.Lemmas.FloerLinks.Ball.Proofs.Insertions.TurnedArcs

/-!
# The turn of a cyclic triangle

Between its rim and a larger one the legs of the arcs of a cyclic triangle turn so that the leg of
the tail comes next to that of the following arc, on the side of the tail, and under all others.
The other legs keep their order, so over the larger disc the tail can be tucked: beside the
following arc and along the rim a path leads from it to its end.

## Main results

* `Canon.Link.CyclicArcs.exists_isTuckable`.
-/

noncomputable section

open Set Filter Topology Real

namespace Canon.Link.CyclicArcs

open Canon.LinkCobordism DescendingArcs

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- **A cyclic triangle is reached from arcs with a tail that can be tucked** by a fine surface
without critical points in general position over its disc. -/
theorem exists_isTuckable (hL : L.IsGeneric) (A : L.CyclicArcs c r m) :
    ∃ (L₁ : Link) (T : LinkCobordism L₁ L) (r₁ : ℝ) (comp : Fin m → Fin L₁.numComponents)
      (lo hi : Fin m → ℝ) (j : Fin m) (t : ℝ) (e : Bool) (p : ℝ),
      r < r₁ ∧ L₁.IsGeneric ∧ T.IsFine ∧ (∀ q ∈ T.carrier, ¬ T.IsCriticalPoint q) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (roundDisc c r)) ∧
      (∀ q ∈ T.carrier, q.2 ∈ Icc (0 : ℝ) 1 → (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 = r ^ 2 →
        ∀ v ∈ tangentSpan T.carrier q, v.2 = 0 →
          (q.1 0 - c.1) * v.1 0 + (q.1 1 - c.2) * v.1 1 = 0 → v = 0) ∧
      (∀ q ∈ T.carrier, ∀ q' ∈ T.carrier, q.2 ∈ Icc (0 : ℝ) 1 →
        (q.1 0 - c.1) ^ 2 + (q.1 1 - c.2) ^ 2 = r ^ 2 → q.2 = q'.2 →
          shadowPoint q = shadowPoint q' → q = q') ∧
      L₁.HasCleanRim c r ∧ L₁.IsTuckable c r₁ comp lo hi j t e p := by
  classical
  obtain ⟨j₀, j₁, t₀, t₁, t, e, e₁, hT₀⟩ := A.exists_isTriangleTail hL
  obtain ⟨η, hη, hlen, hsimple⟩ := A.isRimArcs.exists_simpleLength A.rim
  obtain ⟨z, hz, hper, hinj, A₁, hA₁c, hA₁l, hA₁h⟩ := A.exists_switched hL
  obtain ⟨r₂, A₂, hA₂c, -, -, hC⟩ := A₁.exists_enlarged one_pos
  rw [hA₁l, hA₁h] at hC
  have hcA : A₂.comp = A.comp := hA₂c.trans hA₁c
  rw [← hcA] at hT₀ hsimple
  have hgen' : (L.lifted z hz hper hL.immersed hinj).IsGeneric :=
    hL.congr_shadow (Equiv.refl _) fun _ => rfl
  -- the slots
  set x₀ : Fin m × Bool := (j₀, e)
  set x₁ : Fin m × Bool := (j₁, e₁) with hx₁
  have hx : x₁ ≠ x₀ := fun h => hT₀.ne (congrArg Prod.fst h).symm
  set θ : Fin m × Bool → ℝ :=
    fun x => rayAngle c 0 (L.shadow (A₂.comp x.1) (A₂.endParam x)) with hθdef
  have hθ : ∀ x, circlePlanePoint c r₂ (θ x) = L.shadow (A₂.comp x.1) (A₂.endParam x) :=
    fun x => by
      have h := circlePlanePoint_rayAngle c 0 (L.shadow (A₂.comp x.1) (A₂.endParam x))
      have h' : L.sqDist c (A₂.comp x.1) (A₂.endParam x) = r₂ ^ 2 := (endParam_mem_leg hC x).2
      rw [sqDist] at h'
      rwa [h', sqrt_sq A₂.radius_pos.le] at h
  have hθinj : Function.Injective θ := fun x y hxy => by
    obtain ⟨hj, hs⟩ := A₂.rim_injective _ _ _ (A₂.endParam_mem x) _ (A₂.endParam_mem y)
      ((hθ x).symm.trans ((congrArg _ hxy).trans (hθ y)))
    obtain ⟨j, f⟩ := x
    obtain ⟨j', f'⟩ := y
    obtain rfl : j = j' := hj
    exact Prod.ext rfl (leg_eq_of_mem hC (endParam_mem_leg hC (j, f)).1
      (hs ▸ (endParam_mem_leg hC (j, f')).1))
  set sgn := -tailSign e * planeCross (deriv (L.shadow (A₂.comp j₁)) t₁)
    (deriv (L.shadow (A₂.comp j₀)) t₀) * tailSign e₁ with hsgn
  obtain ⟨p, hp, hpord, hafter, hbefore, hbetween⟩ := exists_slotOrder hθinj hx (0 < sgn)
  obtain ⟨r₁, R, V, φ, hT, hswap⟩ := exists_isTwist_swapped hgen' A₂ hC hp hθ fun x y => by
    have hmem : ∀ x, θ x ∈ Ioc (0 : ℝ) (2 * π) := fun x => by
      simp only [hθdef, rayAngle, mem_Ioc, zero_add]
      have h₁ := Complex.neg_pi_lt_arg (rayTurn c 0 (L.shadow (A₂.comp x.1) (A₂.endParam x)))
      have h₂ := Complex.arg_le_pi (rayTurn c 0 (L.shadow (A₂.comp x.1) (A₂.endParam x)))
      constructor <;> linarith
    linarith [(hmem x).1, (hmem y).2]
  have hr := hC.pos
  have hr₁ : 0 < r₁ := hr.trans hT.lt₁
  have hsq₂ : r₁ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ (hT.lt.trans hT.lt₂) hr₁.le two_ne_zero
  have hsqR : r₁ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr₁.le hT.lt.le 2
  -- legs meet only where that of the tail is one of them
  have honly : ∀ x y, x ≠ y → ∀ s ∈ A₂.legParams A.lo A.hi x, ∀ u ∈ A₂.legParams A.lo A.hi y,
      L.turnedShadow c V (A₂.comp x.1) s = L.turnedShadow c V (A₂.comp y.1) u →
        x = x₀ ∧ y ≠ x₀ ∨ y = x₀ ∧ x ≠ x₀ := by
    intro x y hxy s hs u hu he
    by_cases hx' : x = x₀
    · exact .inl ⟨hx', fun h => hxy (hx'.trans h.symm)⟩
    by_cases hy' : y = x₀
    · exact .inr ⟨hy', hx'⟩
    have h := hswap x y hxy s hs u hu he
    rw [hT.slot_lt_iff y x, hpord y x hy' hx'] at h
    rcases lt_or_gt_of_ne (hθinj.ne hxy) with h' | h'
    · exact absurd (h.1 h') h'.not_gt
    · exact absurd (h.2 h') h'.not_gt
  -- the levels and the moving curves
  set ℓ : Fin m × Bool → ℝ :=
    fun x => if x = x₀ then -1 else ((2 * (x.1 : ℕ) + x.2.toNat : ℕ) : ℝ) with hℓdef
  have hℓpos : ∀ {x}, x ≠ x₀ → ℓ x₀ < ℓ x := fun {x} hx' => by
    simp only [hℓdef, if_true, hx', if_false]
    exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have hℓ : Function.Injective ℓ := fun x y h => by
    by_cases hx' : x = x₀ <;> by_cases hy' : y = x₀
    · rw [hx', hy']
    · exact absurd (hx' ▸ h) (hℓpos hy').ne
    · exact absurd (hy' ▸ h).symm (hℓpos hx').ne
    · simp only [hℓdef, hx', hy', if_false] at h
      exact layerOrder_injective (Nat.cast_injective h)
  obtain ⟨μ, G, hM, hμ0, hG1, hlev, hcross⟩ := exists_legTurn A₂ hC hη hlen hsimple
    (hT.lt₁.trans hT.lt) hT.lt₂ hT.contDiff hT.periodic hT.eq_zero hℓ
  set K := hM.linkAt 0 with hK
  have hKs : ∀ i, K.shadow i = L.turnedShadow c V i := fun i => funext fun s => by
    have h := hM.shadow_eq i 0 s
    rw [hμ0, one_mul] at h
    exact h
  obtain ⟨μ', G', hG⟩ := A₂.exists_isLevelledTurn hC (hT.lt₁.le.trans hT.lt.le) hT.lt₂
    hT.contDiff hT.periodic hT.eq_zero
  have hgenK : K.IsGeneric := (hG.isGeneric_startLink hC hT hgen').congr_shadow (Equiv.refl _)
    fun i => (hKs i).trans (hG.shadow_startLink i).symm
  have hKd : ∀ i s, K.sqDist c i s = L.sqDist c i s := fun i s => by
    show ((K.shadow i s).1 - c.1) ^ 2 + ((K.shadow i s).2 - c.2) ^ 2 = _
    rw [hKs]
    exact sqDist_turnAbout c _ _
  have hKr : ∀ i s, K.radialSpeed c i s = L.radialSpeed c i s := fun i s => by
    show ((K.shadow i s).1 - c.1) * (deriv (K.shadow i) s).1 +
      ((K.shadow i s).2 - c.2) * (deriv (K.shadow i) s).2 = _
    rw [hKs]
    exact radial_deriv_turnAbout ((hT.contDiff i).differentiable (by simp) s)
      ((L.contDiff_shadow_infty i).differentiable (by simp) s)
  have hrest : ∀ i s, L.sqDist c i s ≤ r ^ 2 → K.shadow i s = L.shadow i s := fun i s h => by
    rw [hKs, turnedShadow, hM.eq_zero i s h, turnAbout_zero]
  have hKdd : ∀ {i j : Fin L.numComponents} {s u : ℝ}, K.shadow i s = K.shadow j u →
      L.sqDist c i s = L.sqDist c j u := fun {i j s u} h => by
    rw [← hKd, ← hKd]
    simp only [sqDist, h]
  obtain ⟨lo, hi, hin, hD, hkey⟩ := hC.exists_rimParams hT.lt₁ (hT.lt.trans hT.lt₂)
  have hlh : ∀ j, lo j < hi j := fun j => by linarith [(hin j).1.2, (hin j).2.1, hC.lt_b j]
  have hsub : ∀ {j s}, s ∈ Icc (lo j) (hi j) → s ∈ Icc (A₂.lo j) (A₂.hi j) := fun {j s} hs =>
    ⟨(hin j).1.1.le.trans hs.1, hs.2.trans (hin j).2.2.le⟩
  have hcore : ∀ {j s}, s ∈ Ioo (A.lo j) (A.hi j) → s ∈ Icc (lo j) (hi j) := fun {j s} hs =>
    ⟨((hin j).1.2.trans hs.1).le, (hs.2.trans (hin j).2.1).le⟩
  have hdisc : ∀ {j s}, s ∈ Ioo (A.lo j) (A.hi j) → L.sqDist c (A₂.comp j) s < r ^ 2 :=
    fun {j s} hs => (hC.mem_iff j s (hsub (hcore hs))).2 hs
  -- the double points over the larger disc
  have hmeet : ∀ {j j' s u}, s ∈ Icc (lo j) (hi j) → u ∈ Icc (lo j') (hi j') →
      K.shadow (A₂.comp j) s = K.shadow (A₂.comp j') u → ¬ (j = j' ∧ s = u) →
        (s ∈ Ioo (A.lo j) (A.hi j) ∧ u ∈ Ioo (A.lo j') (A.hi j') ∧
          L.shadow (A₂.comp j) s = L.shadow (A₂.comp j') u) ∨
        ∃ f f', s ∈ A₂.legParams A.lo A.hi (j, f) ∧ u ∈ A₂.legParams A.lo A.hi (j', f') ∧
          ((j, f) = x₀ ∧ (j', f') ≠ x₀ ∨ (j', f') = x₀ ∧ (j, f) ≠ x₀) := by
    intro j j' s u hs hu he hne
    have hd : L.sqDist c (A₂.comp j) s = L.sqDist c (A₂.comp j') u := hKdd he
    by_cases hsc : s ∈ Ioo (A.lo j) (A.hi j)
    · have h1 := hdisc hsc
      have h2 : L.sqDist c (A₂.comp j') u < r ^ 2 := hd ▸ h1
      rw [hrest _ _ h1.le, hrest _ _ h2.le] at he
      exact .inl ⟨hsc, (hC.mem_iff j' u (hsub hu)).1 h2, he⟩
    · have huc : u ∉ Ioo (A.lo j') (A.hi j') := fun h =>
        hsc ((hC.mem_iff j s (hsub hs)).1 (show L.sqDist c (A₂.comp j) s < r ^ 2 from
          hd.symm ▸ hdisc h))
      obtain ⟨f, hf⟩ := exists_legParams (hsub hs) hsc
      obtain ⟨f', hf'⟩ := exists_legParams (hsub hu) huc
      rw [hKs, hKs] at he
      refine .inr ⟨f, f', hf, hf', honly _ _ (fun h => hne ?_) s hf u hf' he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
      exact ⟨rfl, injOn_sqDist_leg hC _ hf hf' hd⟩
  have htail : ∀ {s}, s ∈ Icc (lo j₀) (hi j₀) → ∀ {f}, s ∈ A₂.legParams A.lo A.hi (j₀, f) →
      (s ∈ tailParams (lo j₀) (hi j₀) t e ↔ f = e) := by
    intro s hs f hf
    simp only [tailParams, mem_ofPred_eq, hs, true_and, tailSign]
    cases f <;> cases e <;>
      simp only [legParams, Bool.false_eq_true, if_false, if_true] at hf ⊢ <;>
      simp <;> linarith [hf.1, hf.2, hT₀.mem.1, hT₀.mem.2]
  have htailcore : ∀ {s}, s ∈ Ioo (A.lo j₀) (A.hi j₀) →
      (s ∈ tailParams (lo j₀) (hi j₀) t e ↔ s ∈ tailParams (A.lo j₀) (A.hi j₀) t e) :=
    fun {s} hs => ⟨fun h => ⟨Ioo_subset_Icc_self hs, h.2⟩, fun h => ⟨hcore hs, h.2⟩⟩
  -- the ends over the larger rim
  set E : Fin m × Bool → ℝ := fun x => if x.2 then hi x.1 else lo x.1 with hEdef
  have hE : ∀ x, E x ∈ Icc (lo x.1) (hi x.1) ∧ E x ∈ A₂.legParams A.lo A.hi x ∧
      L.sqDist c (A₂.comp x.1) (E x) = r₁ ^ 2 ∧
      K.shadow (A₂.comp x.1) (E x) = circlePlanePoint c r₁ (φ x) := by
    intro x
    have hm : E x ∈ Icc (lo x.1) (hi x.1) ∧ E x ∈ A₂.legParams A.lo A.hi x ∧
        L.sqDist c (A₂.comp x.1) (E x) = r₁ ^ 2 := by
      obtain ⟨j, f⟩ := x
      cases f <;> simp only [hEdef, legParams, Bool.false_eq_true, if_false, if_true]
      · exact ⟨left_mem_Icc.2 (hlh j).le, Ioo_subset_Icc_self (hin j).1, (hD j).1⟩
      · exact ⟨right_mem_Icc.2 (hlh j).le, Ioo_subset_Icc_self (hin j).2, (hD j).2⟩
    exact ⟨hm.1, hm.2.1, hm.2.2, by rw [hKs]; exact hT.slot x _ hm.2.1 hm.2.2⟩
  have hends : ∀ {j u}, u ∈ Icc (lo j) (hi j) → L.sqDist c (A₂.comp j) u = r₁ ^ 2 →
      ∃ f, u = E (j, f) := by
    intro j u hu h
    have hn : u ∉ Ioo (lo j) (hi j) := fun h' =>
      ((hkey j u (hsub hu)).2.2 h').ne h
    rcases not_and_or.1 hn with h' | h'
    · exact ⟨false, le_antisymm (not_lt.1 h') hu.1⟩
    · exact ⟨true, le_antisymm hu.2 (not_lt.1 h')⟩
  have hφinj : Function.Injective φ := fun x y h => hp (le_antisymm
    (not_lt.1 fun h' => ((hT.slot_lt_iff y x).2 h').ne' h)
    (not_lt.1 fun h' => ((hT.slot_lt_iff x y).2 h').ne h))
  have hangle : ∀ {y : Fin m × Bool} {ψ : ℝ}, ψ ∈ uIcc (φ x₀) (φ x₁) →
      circlePlanePoint c r₁ ψ = circlePlanePoint c r₁ (φ y) → ψ = φ y := fun {y ψ} hψ h => by
    refine (circlePlanePoint_inj hr₁ hr₁ h (abs_lt.2 ⟨?_, ?_⟩)).2 <;>
      rcases mem_uIcc.1 hψ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        linarith [hT.span x₀ y, hT.span y x₀, hT.span x₁ y, hT.span y x₁]
  -- arcs over the larger disc
  have hcover : ∀ i s, K.shadow i s ∈ roundDisc c r₁ →
      ∃ j, A₂.comp j = i ∧ ∃ k : ℤ, s + k ∈ Icc (lo j) (hi j) := by
    intro i s h
    have h' : L.sqDist c i s ≤ r₁ ^ 2 := (hKd i s).ge.trans h
    obtain ⟨j, rfl, k, hk⟩ := A₂.cover i s (h'.trans hsq₂.le)
    refine ⟨j, rfl, k, (hkey j _ hk).1.1 ?_⟩
    show L.sqDist c _ (s + k) ≤ _
    simp only [sqDist, L.shadow_add_int]
    exact h'
  have harcs : K.IsRimArcs c r₁ A₂.comp lo hi :=
    { lt := hlh
      rim := fun j u hu => (hKd _ _).trans (by
        rcases hu with rfl | rfl
        exacts [(hD j).1, (hD j).2])
      mem_disc := fun j u hu => (hKd _ _).le.trans ((hkey j u (hsub hu)).1.2 hu)
      eq_imp := fun j j' s hs u hu h => by
        obtain ⟨hi', k, hk⟩ := K.eq_imp _ _ _ _ h
        exact A₂.inj j j' s (hsub hs) u (hsub hu)
          (by rw [hk, hi']; exact ((L.lifted z hz hper hL.immersed hinj).curve_add_int _ s k).symm)
      cover := fun i u _ h =>
        let ⟨j, hj, k, hk⟩ := hcover i u h
        ⟨j, k, hj, hk⟩ }
  have hleave : ∀ i, ∃ w, K.shadow i w ∉ roundDisc c r₁ := fun i => by
    obtain ⟨w, -⟩ := A.leaves i
    by_cases h : K.shadow i w ∈ roundDisc c r₁
    · obtain ⟨j, rfl, -⟩ := hcover i w h
      exact ⟨A₂.lo j, fun h' => (show L.sqDist c (A₂.comp j) (A₂.lo j) ≤ r₁ ^ 2 from
        (hKd _ _).ge.trans h').not_gt ((A₂.sqDist_lo j).symm ▸ hsq₂)⟩
    · exact ⟨w, h⟩
  have hKcur : ∀ (i : Fin L.numComponents) (s : ℝ) (k : ℤ), K.curve i (s + k) = K.curve i s :=
    fun i s k => K.curve_add_int i s k
  have hrim₁ : K.HasCleanRim c r₁ := by
    intro i s h
    obtain ⟨j, rfl, k, hk⟩ := hcover i s (le_of_eq (α := ℝ) h)
    have hs₁ : L.sqDist c (A₂.comp j) (s + k) = r₁ ^ 2 := by
      rw [← hKd]; simpa only [sqDist, K.shadow_add_int] using h
    obtain ⟨f, hf⟩ := hends hk hs₁
    refine ⟨?_, fun l u he => ?_⟩
    · have hne := radialSpeed_leg_ne hC (j, f) (hf ▸ (hE (j, f)).2.1)
      rw [show K.radialSpeed c (A₂.comp j) s = K.radialSpeed c (A₂.comp j) (s + k) by
        simp only [radialSpeed, K.shadow_add_int, K.deriv_shadow_add_int], hKr]
      exact hne
    · obtain ⟨j', rfl, k', hk'⟩ := hcover l u (le_of_eq (α := ℝ)
        ((congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) he).symm.trans h))
      have he' : K.shadow (A₂.comp j) (s + k) = K.shadow (A₂.comp j') (u + k') := by
        rw [K.shadow_add_int, K.shadow_add_int]; exact he
      obtain ⟨f', hf'⟩ := hends hk' ((hKdd he').symm.trans hs₁)
      rw [hf, hf', (hE (j, f)).2.2.2, (hE (j', f')).2.2.2] at he'
      have := hφinj (circlePlanePoint_inj hr₁ hr₁ he'
        (abs_lt.2 ⟨by linarith [hT.span (j, f) (j', f')],
          by linarith [hT.span (j', f') (j, f)]⟩)).2
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ this
      rw [← hKcur _ s k, ← hKcur _ u k', hf, hf']
  -- the path
  have hσ : ∀ f : Bool, tailSign f = 1 ∨ tailSign f = -1 := fun f => by
    cases f <;> simp [tailSign]
  have hderiv : ∀ {j s}, s ∈ Ioo (A.lo j) (A.hi j) →
      deriv (K.shadow (A₂.comp j)) s = deriv (L.shadow (A₂.comp j)) s := fun {j s} hs =>
    Filter.EventuallyEq.deriv_eq (((L.continuous_sqDist c _).continuousAt.eventually
      (gt_mem_nhds (hdisc hs))).mono fun u hu => hrest _ u hu.le)
  set J := Icc (lo j₁) (hi j₁) with hJ
  set obs := (⋃ (j) (_ : j ≠ j₀ ∧ j ≠ j₁), K.shadow (A₂.comp j) '' Icc (lo j) (hi j)) ∪
    K.shadow (A₂.comp j₀) '' (Icc (lo j₀) (hi j₀) \ tailParams (lo j₀) (hi j₀) t e) with hobs
  have hobscl : IsClosed obs := by
    refine (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      (isCompact_Icc.image (K.contDiff_shadow_infty _).continuous).isClosed).union
      (IsCompact.image ?_ (K.contDiff_shadow_infty _).continuous).isClosed
    rw [show Icc (lo j₀) (hi j₀) \ tailParams (lo j₀) (hi j₀) t e =
      Icc (lo j₀) (hi j₀) ∩ {s | tailSign e * s ≤ tailSign e * t} by
        ext s; simp [tailParams]; tauto]
    exact isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
  set d := E x₁ - t₁ with hd
  have hd0 : 0 < tailSign e₁ * d := by
    rw [hd, hx₁, hEdef]
    cases e₁ <;> simp only [tailSign, Bool.false_eq_true, if_false, if_true] <;>
      linarith [hT₀.mem₁.1, hT₀.mem₁.2, (hin j₁).1.2, (hin j₁).2.1]
  have hdne : d ≠ 0 := fun h => hd0.ne' (by rw [h, mul_zero])
  set aB := if e₁ then A.hi j₁ else A.lo j₁ with haB
  set y₀ := (aB - t₁) / d with hy₀def
  have hy₀ : y₀ ∈ Ico (0 : ℝ) 1 := by
    rw [hy₀def, haB, mem_Ico, hd, hx₁, hEdef]
    cases e₁ <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact ⟨div_nonneg_of_nonpos (by linarith [hT₀.mem₁.1])
        (by linarith [hT₀.mem₁.1, (hin j₁).1.2]),
        (div_lt_one_of_neg (by linarith [hT₀.mem₁.1, (hin j₁).1.2])).2
          (by linarith [(hin j₁).1.2])⟩
    · exact ⟨div_nonneg (by linarith [hT₀.mem₁.2]) (by linarith [hT₀.mem₁.2, (hin j₁).2.1]),
        (div_lt_one (by linarith [hT₀.mem₁.2, (hin j₁).2.1])).2 (by linarith [(hin j₁).2.1])⟩
  have hsegJ : ∀ {y}, y ∈ Icc (0 : ℝ) 1 → t₁ + y * d ∈ J ∧
      tailSign e₁ * t₁ ≤ tailSign e₁ * (t₁ + y * d) := fun {y} hy => by
    refine ⟨?_, by nlinarith [hy.1]⟩
    have h := (convex_Icc (lo j₁) (hi j₁)).add_smul_sub_mem (hcore hT₀.mem₁) (hE x₁).1 hy
    simpa [hd, hJ] using h
  have hmiss : ∀ {s}, s ∈ J → tailSign e₁ * t₁ ≤ tailSign e₁ * s →
      K.shadow (A₂.comp j₁) s ∉ obs := by
    intro s hs hge h
    have hcase : ∀ {j u}, u ∈ Icc (lo j) (hi j) → j ≠ j₁ →
        K.shadow (A₂.comp j) u = K.shadow (A₂.comp j₁) s →
        j = j₀ ∧ u ∈ tailParams (lo j₀) (hi j₀) t e := by
      intro j u hu hj he
      rcases hmeet hu hs he (fun h' => hj h'.1) with ⟨hu', hs', he'⟩ | ⟨f, f', hf, -, h'⟩
      · obtain ⟨-, rfl, rfl⟩ := hT₀.piece_cross s (Ioo_subset_Icc_self hs') hge j u
          (Ioo_subset_Icc_self hu') he'.symm (fun h' => hj h'.1.symm)
        exact ⟨rfl, (htailcore hu').2 ⟨Ioo_subset_Icc_self hu', hT₀.beyond⟩⟩
      · rcases h' with ⟨h', -⟩ | ⟨h', -⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h'
          exact ⟨rfl, (htail hu hf).2 rfl⟩
        · exact absurd (congrArg Prod.fst h') hT₀.ne.symm
    rcases h with h | ⟨u, hu, he⟩
    · obtain ⟨j, hj, u, hu, he⟩ := mem_iUnion₂.1 h
      exact hj.1 (hcase hu hj.2 he).1
    · exact hu.2 (hcase hu.1 hT₀.ne he).2
  have hinjJ : InjOn (K.shadow (A₂.comp j₁)) J := fun s hs u hu he => by
    by_contra hsu
    rcases hmeet hs hu he (fun h => hsu h.2) with ⟨hs', hu', he'⟩ | ⟨f, f', -, -, h⟩
    · exact hsu (hT₀.simple j₁ (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self hu') he')
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hT₀.ne (congrArg Prod.fst h).symm
  have hcrossK : -tailSign e * planeCross (deriv (K.shadow (A₂.comp j₁)) t₁)
      (deriv (K.shadow (A₂.comp j₀)) t₀) ≠ 0 := by
    refine mul_ne_zero (by rcases hσ e with h | h <;> simp [h])
      (planeCross_ne_zero_of_isGeneric hgenK (p := (A₂.comp j₁, t₁)) (q := (A₂.comp j₀, t₀))
        (fun h => hT₀.lower.ne (congrArg (· 2) (L.curve_eq_of_sameParam h))) ?_)
    show K.shadow (A₂.comp j₁) t₁ = K.shadow (A₂.comp j₀) t₀
    rw [hrest _ _ (hdisc hT₀.mem₁).le, hrest _ _ (hdisc hT₀.mem₀).le]
    exact hT₀.meet.symm
  have hpath := eventually_joinedIn_offset (c := c) (r₁ := r₁)
    (K.contDiff_shadow_infty (A₂.comp j₁)) (K.contDiff_shadow_infty (A₂.comp j₀))
    (J := J) isCompact_Icc hinjJ hobscl (q := t₁) (d := d) (x₀ := y₀) (t₀ := t₀)
    (k := -tailSign e) (φ := φ x₁) hy₀ (fun y hy => (hsegJ hy).1)
    (fun y hy => hmiss (hsegJ hy).1 (hsegJ hy).2)
    (fun y hy => by
      refine (hKd _ _).trans_lt ((hkey j₁ _ (hsub (hsegJ (Ico_subset_Icc_self hy)).1)).2.2 ?_)
      have h₁ := hy.1
      have h₂ := hy.2
      have h₃ := hcore hT₀.mem₁
      have h₄ := (hin j₁).1.2.trans hT₀.mem₁.1
      have h₅ := hT₀.mem₁.2.trans (hin j₁).2.1
      rw [hd, hx₁, hEdef]
      cases e₁ <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        constructor <;> nlinarith)
    (by rw [show t₁ + d = E x₁ by simp [hd]]; exact (hE x₁).2.2.2)
    (fun y hy => by
      have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy₀.1.trans hy.1, hy.2⟩
      have hs := hsub (hsegJ hy').1
      show 0 < d * K.radialSpeed c (A₂.comp j₁) (t₁ + y * d)
      rw [hKr]
      have hyd : 0 ≤ tailSign e₁ * ((t₁ + y * d) - aB) := by
        have : aB - t₁ = y₀ * d := by rw [hy₀def, div_mul_cancel₀ _ hdne]
        rw [show t₁ + y * d - aB = (y - y₀) * d by linarith, mul_left_comm]
        exact mul_nonneg (by linarith [hy.1]) hd0.le
      revert hd0 hyd
      rw [haB]
      cases e₁ <;> simp only [tailSign, Bool.false_eq_true, if_false, if_true] <;> intro hd0 hyd
      · exact mul_pos_of_neg_of_neg (by linarith)
          (hC.speed_neg j₁ _ ⟨hs.1, by linarith⟩)
      · exact mul_pos (by linarith) (hC.speed_pos j₁ _ ⟨by linarith, hs.2⟩))
    (fun y _ => hgenK.immersed _ _)
    (by rw [hrest _ _ (hdisc hT₀.mem₀).le, hrest _ _ (hdisc hT₀.mem₁).le]; exact hT₀.meet)
    hcrossK
  set κ := -tailSign e * planeCross (deriv (K.shadow (A₂.comp j₁)) t₁)
    (deriv (K.shadow (A₂.comp j₀)) t₀) * d with hκ
  have hκsgn : 0 < sgn ↔ 0 < κ := by
    have e' : κ = sgn * (tailSign e₁ * d) := by
      rw [hκ, hsgn, hderiv hT₀.mem₁, hderiv hT₀.mem₀]
      rcases hσ e₁ with h | h <;> rw [h] <;> ring
    rw [e', mul_pos_iff_of_pos_right hd0]
  have hκne : κ ≠ 0 := mul_ne_zero hcrossK hdne
  have hφne : φ x₁ ≠ φ x₀ := hφinj.ne hx
  -- a small offset
  obtain ⟨ε, hε0, hεt, hεφ, hjoin⟩ : ∃ ε > (0 : ℝ), ε < |t₀ - t| ∧
      |κ * ε| < |φ x₀ - φ x₁| ∧
      JoinedIn (roundDisc c r₁ \ (K.shadow (A₂.comp j₁) '' J ∪ obs))
        (circlePlanePoint c r₁ (φ x₁ + κ * ε))
        (K.shadow (A₂.comp j₀) (t₀ + -tailSign e * ε)) := by
    have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < |t₀ - t| := nhdsWithin_le_nhds (gt_mem_nhds
      (abs_pos.2 (sub_ne_zero.2 fun h => hT₀.beyond.ne (by rw [h]))))
    have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |κ * ε| < |φ x₀ - φ x₁| :=
      ((continuous_const.mul continuous_id).abs.tendsto' (0 : ℝ) 0 (by simp)).eventually
        (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 hφne.symm))) |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h0, h, h', h''⟩ := (eventually_mem_nhdsWithin.and (h₁.and (h₂.and hpath))).exists
    exact ⟨ε, h0, h, h', h''⟩
  set q := t₀ + -tailSign e * ε with hq
  have hσσ : tailSign e * tailSign e = 1 := by rcases hσ e with h | h <;> rw [h] <;> norm_num
  have hqσ : tailSign e * q = tailSign e * t₀ - ε := by
    rw [hq]; linear_combination (-ε) * hσσ
  have htt : |t₀ - t| = tailSign e * t₀ - tailSign e * t := by
    rw [← mul_sub, ← abs_of_pos (a := tailSign e * (t₀ - t)) (by linarith [hT₀.beyond]), abs_mul]
    rcases hσ e with h | h <;> simp [h]
  have hfree : ∀ {s}, tailSign e * t < tailSign e * s → tailSign e * s ≤ tailSign e * q →
      s ∈ Ioo (A.lo j₀) (A.hi j₀) ∧ s ≠ t₀ := fun {s} h₁ h₂ => by
    have h₃ : tailSign e * s < tailSign e * t₀ := by linarith
    refine ⟨?_, fun h => h₃.ne (by rw [h])⟩
    rcases hσ e with h | h <;> rw [h] at h₁ h₃ <;>
      constructor <;> linarith [hT₀.mem₀.1, hT₀.mem₀.2, hT₀.mem.1, hT₀.mem.2]
  have hqmem : q ∈ tailParams (lo j₀) (hi j₀) t e := by
    have h : tailSign e * t < tailSign e * q := by linarith
    exact ⟨hcore (hfree h le_rfl).1, h⟩
  obtain ⟨rk, hrk⟩ := hT₀.exists_rank
  have hobsSub : K.tuckObstacle A₂.comp lo hi j₀ t e ⊆ K.shadow (A₂.comp j₁) '' J ∪ obs := by
    rintro x (h | h)
    · obtain ⟨j, hj, hx'⟩ := mem_iUnion₂.1 h
      by_cases hj' : j = j₁
      · subst hj'
        exact .inl hx'
      · exact .inr (.inl (mem_iUnion₂.2 ⟨j, ⟨hj, hj'⟩, hx'⟩))
    · exact .inr (.inr h)
  have hTuck : K.IsTuckable c r₁ A₂.comp lo hi j₀ t e q :=
    { radius_pos := hr₁
      isRimArcs := harcs
      rim := hrim₁
      leaves := hleave
      isGeneric := hgenK
      mem_arc := ⟨(hin j₀).1.2.trans hT₀.mem.1, hT₀.mem.2.trans (hin j₀).2.1⟩
      exists_rank := ⟨rk, fun j j' s hs u hu hn hn' he hz' => by
        have hne : ¬ (j = j' ∧ s = u) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hz'
        rcases hmeet hs hu he hne with ⟨hs', hu', he'⟩ | ⟨f, f', hf, hf', h⟩
        · refine hrk j j' s (Ioo_subset_Icc_self hs') u (Ioo_subset_Icc_self hu')
            (fun h => hn ⟨h.1, ?_⟩) (fun h => hn' ⟨h.1, ?_⟩) he' ?_
          · obtain ⟨rfl, h⟩ := h; exact (htailcore hs').2 h
          · obtain ⟨rfl, h⟩ := h; exact (htailcore hu').2 h
          have h₁ := hcross j j' s (Ioo_subset_Icc_self hs') u (Ioo_subset_Icc_self hu') hne he'
          have h₂ := hcross j' j u (Ioo_subset_Icc_self hu') s (Ioo_subset_Icc_self hs')
            (fun h => hne ⟨h.1.symm, h.2.symm⟩) he'.symm
          rw [← h₁, ← h₂]
          exact hz'
        · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
          · exact absurd ⟨rfl, (htail hs hf).2 rfl⟩ hn
          · exact absurd ⟨rfl, (htail hu hf').2 rfl⟩ hn'⟩
      tail_under := fun s hs j u hu he hne => by
        rcases hmeet hs.1 hu he hne with ⟨hs', hu', he'⟩ | ⟨f, f', hf, hf', h⟩
        · obtain ⟨e₂, e₃, e₄⟩ := hT₀.tail_cross s ((htailcore hs').1 hs) j u
            (Ioo_subset_Icc_self hu') he' hne
          have h₁ := hcross j₀ j s (Ioo_subset_Icc_self hs') u (Ioo_subset_Icc_self hu') hne he'
          have h₂ := hcross j j₀ u (Ioo_subset_Icc_self hu') s (Ioo_subset_Icc_self hs')
            (fun h => hne ⟨h.1.symm, h.2.symm⟩) he'.symm
          show G (A₂.comp j₀) 0 s 2 < G (A₂.comp j) 0 u 2
          rw [h₁, h₂, e₂, e₃, e₄]
          exact hT₀.lower
        · obtain rfl := (htail hs.1 hf).1 hs
          have hoth : (j, f') ≠ x₀ := h.elim And.right fun h => absurd rfl h.2
          have hle : ∀ {j u}, u ∈ Icc (lo j) (hi j) → L.sqDist c (A₂.comp j) u ≤ R ^ 2 :=
            fun {j u} h => ((hkey j u (hsub h)).1.2 h).trans hsqR
          show G (A₂.comp j₀) 0 s 2 < G (A₂.comp j) 0 u 2
          rw [show G (A₂.comp j₀) 0 s 2 = ℓ x₀ from hlev _ s hf (hle hs.1),
            show G (A₂.comp j) 0 u 2 = ℓ (j, f') from hlev (j, f') u hf' (hle hu)]
          exact hℓpos hoth
      place_mem := hqmem
      free := fun s hs hle hmem => by
        obtain ⟨hs', hst⟩ := hfree hs.2 hle
        have hcase : ∀ {j u}, u ∈ Icc (lo j) (hi j) → ¬ (j₀ = j ∧ s = u) →
            K.shadow (A₂.comp j₀) s = K.shadow (A₂.comp j) u → False := by
          intro j u hu hne he
          rcases hmeet hs.1 hu he hne with ⟨-, hu', he'⟩ | ⟨f, f', hf, -, -⟩
          · exact hst (hT₀.tail_cross s ((htailcore hs').1 hs) j u (Ioo_subset_Icc_self hu') he'
              hne).1
          · exact (legParams_subset hC _ hf).2 hs'
        rcases hmem with h | ⟨u, hu, he⟩
        · obtain ⟨j, hj, u, hu, he⟩ := mem_iUnion₂.1 h
          exact hcase hu (fun h => hj h.1.symm) he.symm
        · exact hcase hu.1 (fun h => hu.2 (h.2 ▸ hs)) he.symm
      joined := by
        refine (hjoin.symm.mono (sdiff_subset_sdiff_right hobsSub)).trans ?_
        rw [show (if e then hi j₀ else lo j₀) = E x₀ from rfl, (hE x₀).2.2.2]
        refine joinedIn_roundDisc_diff fun ψ hψ hmem => ?_
        -- the angles from the offset to the slot of the tail
        have hside : ((0 < sgn ∧ φ x₁ < ψ ∧ ψ ≤ φ x₀) ∨ (¬ 0 < sgn ∧ φ x₀ ≤ ψ ∧ ψ < φ x₁)) := by
          by_cases hs : 0 < sgn
          · have hκ' := mul_pos (hκsgn.1 hs) hε0
            have hlt := (hT.slot_lt_iff x₁ x₀).2 (hafter hs)
            rw [abs_of_pos hκ', abs_of_pos (sub_pos.2 hlt)] at hεφ
            rw [uIcc_of_le (by linarith)] at hψ
            exact .inl ⟨hs, by linarith [hψ.1], hψ.2⟩
          · have hκ' : κ * ε < 0 := mul_neg_of_neg_of_pos
              ((not_lt.1 fun h => hs (hκsgn.2 h)).lt_of_ne hκne) hε0
            have hlt := (hT.slot_lt_iff x₀ x₁).2 (hbefore hs)
            rw [abs_of_neg hκ', abs_of_neg (sub_neg.2 hlt)] at hεφ
            rw [uIcc_of_ge (by linarith)] at hψ
            exact .inr ⟨hs, hψ.1, by linarith [hψ.2]⟩
        have hψ' : ψ ∈ uIcc (φ x₀) (φ x₁) := mem_uIcc.2 (by
          rcases hside with ⟨-, h, h'⟩ | ⟨-, h, h'⟩
          exacts [.inr ⟨h.le, h'⟩, .inl ⟨h, h'.le⟩])
        have hcase : ∀ {j u}, u ∈ Icc (lo j) (hi j) →
            K.shadow (A₂.comp j) u = circlePlanePoint c r₁ ψ →
              j = j₀ ∧ u ∈ tailParams (lo j₀) (hi j₀) t e := by
          intro j u hu he
          have hu₁ : L.sqDist c (A₂.comp j) u = r₁ ^ 2 := by
            rw [← hKd]
            show ((K.shadow _ u).1 - c.1) ^ 2 + ((K.shadow _ u).2 - c.2) ^ 2 = _
            rw [he, sqDist_circlePlanePoint]
          obtain ⟨f, rfl⟩ := hends hu hu₁
          rw [(hE (j, f)).2.2.2] at he
          have hψy := hangle hψ' he.symm
          suffices h : (j, f) = x₀ by
            obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
            exact ⟨rfl, (htail hu (hE _).2.1).2 rfl⟩
          by_contra hne
          have hne' : φ (j, f) ≠ φ x₀ := hφinj.ne hne
          rcases hside with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;> rw [hψy] at h h'
          · exact (hbetween (j, f)).1
              ⟨(hT.slot_lt_iff _ _).1 h, (hT.slot_lt_iff _ _).1 (h'.lt_of_ne hne')⟩
          · exact (hbetween (j, f)).2
              ⟨(hT.slot_lt_iff _ _).1 (h.lt_of_ne hne'.symm), (hT.slot_lt_iff _ _).1 h'⟩
        rcases hmem with h | ⟨u, hu, he⟩
        · obtain ⟨j, hj, u, hu, he⟩ := mem_iUnion₂.1 h
          exact hj (hcase hu he).1
        · exact hu.2 (hcase hu.1 he).2 }
  -- the inner rim
  have hrim : K.HasCleanRim c r := by
    intro i s h
    have h' : L.sqDist c i s = r ^ 2 := (hKd i s).symm.trans h
    refine ⟨by rw [hKr]; exact (A.rim i s h').1, fun l u he => ?_⟩
    have hu : L.sqDist c l u = r ^ 2 := (hKdd he).symm.trans h'
    rw [hrest _ _ h'.le, hrest _ _ hu.le] at he
    obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ ((A.rim i s h').2 l u he)
    rw [hk, hKcur]
  have hsurf := hM.exists_surface (f := fun τ => τ) contDiff_id hL fun q hq =>
    ⟨(A.rim q.1 q.2 hq).1, fun q' h =>
      L.eq_imp _ _ _ _ ((A.rim q.1 q.2 hq).2 q'.1 q'.2 h)⟩
  rw [hM.linkAt_eq (τ := 1) hG1] at hsurf
  obtain ⟨S, -, hreg, hgen, htrans, hinjS⟩ := hsurf
  obtain ⟨T, hfine, hregT, hgenT, htransT, hinjT⟩ := exists_isFine_of_regular hreg
    (IsSliceAt.isGenericOver_univ S.slice_zero hgenK)
    (IsSliceAt.isGenericOver_univ S.slice_one hL)
    (isClosed_le (by fun_prop) continuous_const) hgen A.radius_pos htrans hinjS
  exact ⟨K, T, r₁, A₂.comp, lo, hi, j₀, t, e, q, hT.lt₁, hgenK, hfine, hregT, hgenT, htransT,
    hinjT, hrim, hTuck⟩

end Canon.Link.CyclicArcs

end
