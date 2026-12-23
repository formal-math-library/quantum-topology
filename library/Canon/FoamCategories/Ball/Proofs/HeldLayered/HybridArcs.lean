/-
Descending arcs of a hybrid link over a larger disc.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.Hybrid
import Canon.FoamCategories.Ball.Proofs.HeldLayered.TwistedSlice
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Path
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircledArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CrossinglessPair

/-!
# Arcs of hybrid links

A link that is the carried inside of one link and the outside of another over a disc has, over a
larger disc, the arcs of the first continued by the legs of the second between the two rims.  They
descend in the order of the first arcs when of two legs that cross the one below is that of the
lower of these arcs.  A circle of the first link inside the disc stays one beside them.

## Main results

* `Canon.Link.AgreesOn.without`: a component off the part does not count for agreement.
* `FloerLinks.HeldLayered.exists_hybridArcs`: **the arcs of the hybrid.**
* `FloerLinks.HeldLayered.exists_hybridArcs_circled`: **the arcs and the circle of the hybrid.**
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.Link

variable {L M : Link}

/-- A component whose shadow misses the part does not count for agreement over it. -/
theorem AgreesOn.without {Ω : Set (ℝ × ℝ)} (h : L.AgreesOn M Ω) {i : Fin L.numComponents}
    (hi : ∀ s, L.shadow i s ∉ Ω) : (L.without i).AgreesOn M Ω where
  mem_iff x hx := by
    refine (h.mem_iff x hx).trans ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨l, u, rfl⟩ := mem_iUnion.1 hm
      obtain ⟨l', rfl⟩ := L.exists_withoutIndex (i := i) (l := l) fun e => hi u (e ▸ hx)
      exact mem_iUnion.2 ⟨l', u, rfl⟩
    · obtain ⟨l', u, rfl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨L.withoutIndex i l', u, rfl⟩
  exists_pos_smul l s := h.exists_pos_smul (L.withoutIndex i l) s

end Canon.Link

namespace FloerLinks.HeldLayered

open Canon Canon.Link

variable {L L' M P P' : Canon.Link} {c : ℝ × ℝ} {r r₁ : ℝ} {m m' n : ℕ}

/-- An interval of parameters over a part where two links agree is carried increasingly to
parameters of the second. -/
private theorem exists_lift_of_agreesOn {Ω : Set (ℝ × ℝ)} (h : L.AgreesOn M Ω)
    {i : Fin L.numComponents} {x y : ℝ} (hxy : x ≤ y) (hmem : ∀ s ∈ Icc x y, L.shadow i s ∈ Ω)
    {k : Fin M.numComponents} {t : ℝ} (h₀ : M.curve k t = L.curve i x) :
    ∃ φ : ℝ → ℝ, φ x = t ∧ ContinuousOn φ (Icc x y) ∧ StrictMonoOn φ (Icc x y) ∧
      ∀ s ∈ Icc x y, M.curve k (φ s) = L.curve i s := by
  obtain ⟨φ, hc, h0, hφ⟩ := M.exists_lift (left_mem_Icc.2 hxy) (L.smooth i).continuous.continuousOn
    (fun s hs => (h.mem_iff _ (hmem s hs)).2 (mem_iUnion.2 ⟨i, s, rfl⟩)) h₀
  refine ⟨φ, h0, hc, strictMonoOn_lift hc hφ fun s hs => ?_, hφ⟩
  obtain ⟨a, ha, hd⟩ :=
    h.exists_pos_smul i s (hmem s (Ioo_subset_Icc_self hs)) k (φ s) (hφ s (Ioo_subset_Icc_self hs))
  exact ⟨a, ha, hd ▸ ((L.smooth i).differentiable (by simp) s).hasDerivAt⟩

/-- Velocities that differ by a factor have shadows that differ by it. -/
private theorem deriv_shadow_eq_smul {i : Fin L.numComponents} {k : Fin M.numComponents}
    {s t w : ℝ} (h : deriv (L.curve i) s = w • deriv (M.curve k) t) :
    deriv (L.shadow i) s = w • deriv (M.shadow k) t := by
  simp [Link.deriv_shadow, h]

/-- The velocity of the height is the height of the velocity. -/
private theorem deriv_height (L : Canon.Link) (i : Fin L.numComponents) (s : ℝ) :
    deriv (fun u => L.curve i u 2) s = deriv (L.curve i) s 2 :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
    ((L.smooth i).differentiable (by simp) s).hasDerivAt).deriv

/-- Where the shadow of a carried link stops, it stops before, and there the height grows
alike. -/
private theorem steady_carried (J : P.RimCarry P' c r) {i : Fin L.numComponents} {s d : ℝ}
    (h : deriv (L.shadow i) s ≠ 0 ∨ 0 < d * deriv (fun u => L.curve i u 2) s) :
    deriv ((L.embedded J.contDiff_space J.space.injective J.injective_fderiv_space).shadow i) s
        ≠ 0 ∨
      0 < d * deriv (fun u =>
        (L.embedded J.contDiff_space J.space.injective J.injective_fderiv_space).curve i u 2)
          s := by
  set E := L.embedded J.contDiff_space J.space.injective J.injective_fderiv_space
  have hsh : E.shadow i = J.plane ∘ L.shadow i :=
    funext fun u => J.planeProj_space (L.curve i u)
  rw [or_iff_not_imp_left, not_ne_iff, hsh,
    fderiv_comp_deriv s (J.contDiff_plane.differentiable (by simp) _)
      ((L.contDiff_shadow_infty i).differentiable (by simp) s)]
  intro h0
  replace h0 : deriv (L.shadow i) s = 0 :=
    J.injective_fderiv_plane _ (h0.trans (map_zero _).symm)
  replace h := h.resolve_left (not_not_intro h0)
  set v := deriv (L.curve i) s
  have hv : v = v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    have h' := Prod.ext_iff.1 ((L.deriv_shadow i s).symm.trans h0)
    ext l
    fin_cases l
    · simpa using h'.1
    · simpa using h'.2
    · simp
  set e₂ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  set w := fderiv ℝ J.space (L.curve i s) e₂
  have hd : deriv (E.curve i) s = v 2 • w := by
    show deriv (J.space ∘ L.curve i) s = _
    rw [fderiv_comp_deriv s (J.contDiff_space.differentiable (by simp) _)
      ((L.smooth i).differentiable (by simp) s)]
    rw [show deriv (L.curve i) s = v 2 • e₂ from hv, map_smul]
  -- the image of the vertical is vertical and not downwards
  set x := L.curve i s
  have hline : HasDerivAt (fun u : ℝ => J.space (x + u • e₂)) w 0 := by
    have h1 : HasDerivAt (fun u : ℝ => x + u • e₂) e₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add x
    exact (J.contDiff_space.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)
  have hproj : ∀ u : ℝ, FoamCat.planeProj (x + u • e₂) = FoamCat.planeProj x := fun u => by
    simp [FoamCat.planeProj, e₂]
  have hhor : w 0 = 0 ∧ w 1 = 0 := by
    constructor
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        hline).unique ((hasDerivAt_const (0 : ℝ)
          ((J.plane (FoamCat.planeProj x)).1)).congr_of_eventuallyEq (.of_forall fun u => by
            have := congrArg Prod.fst (J.planeProj_space (x + u • e₂))
            rwa [hproj] at this))
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0
        hline).unique ((hasDerivAt_const (0 : ℝ)
          ((J.plane (FoamCat.planeProj x)).2)).congr_of_eventuallyEq (.of_forall fun u => by
            have := congrArg Prod.snd (J.planeProj_space (x + u • e₂))
            rwa [hproj] at this))
  have hmono : Monotone fun u : ℝ => J.space (x + u • e₂) 2 := fun u u' huu' => by
    rcases huu'.eq_or_lt with rfl | hlt
    · rfl
    exact (J.space_lt _ _ ((hproj u).trans (hproj u').symm) (by simpa [e₂] using hlt)).le
  have hw : 0 < w 2 := by
    refine lt_of_le_of_ne ?_ fun h2 => ?_
    · have := hmono.deriv_nonneg (x := (0 : ℝ))
      have hd' : HasDerivAt (fun u : ℝ => J.space (x + u • e₂) 2) (w 2) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hline
      rwa [hd'.deriv] at this
    · have hw0 : w = 0 := by
        ext l
        fin_cases l
        exacts [hhor.1, hhor.2, h2.symm]
      exact absurd (J.injective_fderiv_space x (hw0.trans (map_zero _).symm)) (by simp [e₂])
  rw [deriv_height] at h
  have he : deriv (fun u => E.curve i u 2) s = v 2 * w 2 := by
    refine (deriv_height E i s).trans ?_
    rw [hd]
    simp
  exact lt_of_lt_of_eq (mul_pos h hw) ((mul_assoc _ _ _).trans (congrArg (d * ·) he.symm))

/-- **The arcs of the hybrid**: the carried arcs of `A` continued by the legs of `B` are
descending arcs over the larger disc in the order of `A`, with the ends of the legs in the slots
`p`. -/
theorem exists_hybridArcs (A : L.DescendingArcs c r m) (B : L'.DescendingArcs c r₁ m')
    (J : P.RimCarry P' c r) (hlt : r < r₁)
    (hin : (L.embedded J.contDiff_space J.space.injective J.injective_fderiv_space).AgreesOn M
      (roundDisc c r))
    (hout : L'.AgreesOn M (openRoundDisc c r)ᶜ) {a b : Fin m' → ℝ}
    (hcore : ∀ j, B.lo j < a j ∧ a j < b j ∧ b j < B.hi j ∧
      L'.sqDist c (B.comp j) (a j) = r ^ 2 ∧ L'.sqDist c (B.comp j) (b j) = r ^ 2 ∧
      (∀ s ∈ Icc (B.lo j) (a j), L'.radialSpeed c (B.comp j) s < 0) ∧
      (∀ s ∈ Icc (b j) (B.hi j), 0 < L'.radialSpeed c (B.comp j) s) ∧
      ∀ s ∈ Icc (B.lo j) (B.hi j),
        L'.shadow (B.comp j) s ∈ openRoundDisc c r ↔ s ∈ Ioo (a j) (b j))
    (σ : Fin n ≃ Fin m × Bool) (σ' : Fin n ≃ Fin m' × Bool)
    (hflag : ∀ i, (σ' i).2 = (σ i).2)
    (hends : ∀ i, J.space (L.curve (A.comp (σ i).1) (A.endParam (σ i))) =
      L'.curve (B.comp (σ' i).1) (if (σ' i).2 then b (σ' i).1 else a (σ' i).1))
    (hlegs : ∀ i l, i ≠ l → ∀ s ∈ B.legParams a b (σ' i), ∀ u ∈ B.legParams a b (σ' l),
      L'.shadow (B.comp (σ' i).1) s = L'.shadow (B.comp (σ' l).1) u →
        A.legBelow σ i l = true →
          L'.curve (B.comp (σ' i).1) s 2 < L'.curve (B.comp (σ' l).1) u 2)
    {p : Equiv.Perm (Fin n)} {e₁ : Fin n → PictureEnd} (he₁ : L'.IsRimList c r₁ e₁)
    (he₁σ : ∀ i, e₁ (p i) = (L'.curve (B.comp (σ' i).1) (B.endParam (σ' i)), (σ i).2)) :
    ∃ A₁ : M.DescendingArcs c r₁ m, A₁.dir = A.dir ∧
      (∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), ∃ t ∈ Icc (A₁.lo j) (A₁.hi j),
        M.curve (A₁.comp j) t = J.space (L.curve (A.comp j) s)) ∧
      M.IsRimList c r₁ e₁ ∧
      ∀ i, e₁ (p i) = (M.curve (A₁.comp (σ i).1) (A₁.endParam (σ i)), (σ i).2) := by
  set E := L.embedded J.contDiff_space J.space.injective J.injective_fderiv_space
  have hr := A.radius_pos
  have hsub : openRoundDisc c r ⊆ openRoundDisc c r₁ := fun Q hQ =>
    lt_of_lt_of_le hQ (pow_le_pow_left₀ hr.le hlt.le 2)
  -- the shadows of the legs and of the carried arcs
  set leg : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i => L'.curve (B.comp (σ' i).1)
  have hlegIcc : ∀ i, ∀ u ∈ B.legParams a b (σ' i),
      u ∈ Icc (B.lo (σ' i).1) (B.hi (σ' i).1) := fun i u hu => by
    obtain ⟨h1, h2, h3, -⟩ := hcore (σ' i).1
    simp only [DescendingArcs.legParams] at hu
    split_ifs at hu <;> constructor <;> linarith [hu.1, hu.2]
  have hlegout : ∀ i, ∀ u ∈ B.legParams a b (σ' i),
      L'.shadow (B.comp (σ' i).1) u ∈ (openRoundDisc c r)ᶜ := fun i u hu h => by
    have h' := ((hcore (σ' i).1).2.2.2.2.2.2.2 u (hlegIcc i u hu)).1 h
    simp only [DescendingArcs.legParams] at hu
    split_ifs at hu <;> linarith [hu.1, hu.2, h'.1, h'.2]
  have hEdisc : ∀ j, ∀ s ∈ Icc (A.lo j) (A.hi j), E.shadow (A.comp j) s ∈ roundDisc c r :=
    fun j s hs => by
      rw [show E.shadow (A.comp j) s = J.plane (L.shadow (A.comp j) s) from
        J.planeProj_space _, J.mem_roundDisc]
      exact A.shadow_mem hs
  -- the lifts, arc by arc
  have harc : ∀ j, ∃ (k : Fin M.numComponents) (φ ψ χ : ℝ → ℝ),
      (ContinuousOn φ (Icc (B.lo (σ' (σ.symm (j, false))).1) (a (σ' (σ.symm (j, false))).1)) ∧
        StrictMonoOn φ (Icc (B.lo (σ' (σ.symm (j, false))).1) (a (σ' (σ.symm (j, false))).1)) ∧
        ∀ u ∈ Icc (B.lo (σ' (σ.symm (j, false))).1) (a (σ' (σ.symm (j, false))).1),
          M.curve k (φ u) = leg (σ.symm (j, false)) u) ∧
      (ContinuousOn ψ (Icc (A.lo j) (A.hi j)) ∧ StrictMonoOn ψ (Icc (A.lo j) (A.hi j)) ∧
        ∀ s ∈ Icc (A.lo j) (A.hi j), M.curve k (ψ s) = E.curve (A.comp j) s) ∧
      (ContinuousOn χ (Icc (b (σ' (σ.symm (j, true))).1) (B.hi (σ' (σ.symm (j, true))).1)) ∧
        StrictMonoOn χ (Icc (b (σ' (σ.symm (j, true))).1) (B.hi (σ' (σ.symm (j, true))).1)) ∧
        ∀ u ∈ Icc (b (σ' (σ.symm (j, true))).1) (B.hi (σ' (σ.symm (j, true))).1),
          M.curve k (χ u) = leg (σ.symm (j, true)) u) ∧
      φ (a (σ' (σ.symm (j, false))).1) = ψ (A.lo j) ∧
      ψ (A.hi j) = χ (b (σ' (σ.symm (j, true))).1) := by
    intro j
    set i₀ := σ.symm (j, false)
    set i₁ := σ.symm (j, true)
    have hf₀ : (σ' i₀).2 = false := by simp [hflag, i₀]
    have hf₁ : (σ' i₁).2 = true := by simp [hflag, i₁]
    have hp₀ : B.legParams a b (σ' i₀) = Icc (B.lo (σ' i₀).1) (a (σ' i₀).1) := by
      simp [DescendingArcs.legParams, hf₀]
    have hp₁ : B.legParams a b (σ' i₁) = Icc (b (σ' i₁).1) (B.hi (σ' i₁).1) := by
      simp [DescendingArcs.legParams, hf₁]
    have hab₀ := (hcore (σ' i₀).1).1.le
    have hab₁ := (hcore (σ' i₁).1).2.2.1.le
    have h0 := hlegout i₀ (B.lo (σ' i₀).1) (by rw [hp₀]; exact left_mem_Icc.2 hab₀)
    obtain ⟨k, t₀, ht₀⟩ := mem_iUnion.1 ((hout.mem_iff (leg i₀ (B.lo (σ' i₀).1)) h0).2
      (mem_iUnion.2 ⟨_, _, rfl⟩))
    obtain ⟨φ, -, hφc, hφm, hφ⟩ := exists_lift_of_agreesOn hout hab₀
      (fun u hu => hlegout i₀ u (by rw [hp₀]; exact hu)) ht₀
    have hj₀ : E.curve (A.comp j) (A.lo j) = leg i₀ (a (σ' i₀).1) := by
      have h := hends i₀
      simp only [hf₀, i₀, Equiv.apply_symm_apply, DescendingArcs.endParam, Bool.false_eq_true,
        if_false] at h
      exact h
    have hj₁ : E.curve (A.comp j) (A.hi j) = leg i₁ (b (σ' i₁).1) := by
      have h := hends i₁
      simp only [hf₁, i₁, Equiv.apply_symm_apply, DescendingArcs.endParam, if_true] at h
      exact h
    obtain ⟨ψ, hψ0, hψc, hψm, hψ⟩ := exists_lift_of_agreesOn hin (A.lo_lt j).le (hEdisc j)
      (k := k) (t := φ (a (σ' i₀).1))
      ((hφ _ (right_mem_Icc.2 hab₀)).trans hj₀.symm)
    obtain ⟨χ, hχ0, hχc, hχm, hχ⟩ := exists_lift_of_agreesOn hout hab₁
      (fun u hu => hlegout i₁ u (by rw [hp₁]; exact hu)) (k := k) (t := ψ (A.hi j))
      ((hψ _ (right_mem_Icc.2 (A.lo_lt j).le)).trans hj₁)
    exact ⟨k, φ, ψ, χ, ⟨hφc, hφm, hφ⟩, ⟨hψc, hψm, hψ⟩, ⟨hχc, hχm, hχ⟩, hψ0.symm, hχ0.symm⟩
  choose k φ ψ χ hφ hψ hχ hφψ hψχ using harc
  set τ : Fin n → ℝ → ℝ := fun i => if (σ i).2 then χ (σ i).1 else φ (σ i).1
  have hτ : ∀ i, StrictMonoOn (τ i) (B.legParams a b (σ' i)) ∧
      ∀ u ∈ B.legParams a b (σ' i), M.curve (k (σ i).1) (τ i u) = leg i u := fun i => by
    obtain ⟨⟨j, β⟩, rfl⟩ := σ.symm.surjective i
    have hf : (σ' (σ.symm (j, β))).2 = β := by simp [hflag]
    cases β <;> simp only [τ, DescendingArcs.legParams, hf, Equiv.apply_symm_apply,
      Bool.false_eq_true, if_false, if_true]
    exacts [⟨(hφ j).2.1, (hφ j).2.2⟩, ⟨(hχ j).2.1, (hχ j).2.2⟩]
  set i₀ : Fin m → Fin n := fun j => σ.symm (j, false)
  set i₁ : Fin m → Fin n := fun j => σ.symm (j, true)
  have hf₀ : ∀ j, (σ' (i₀ j)).2 = false := fun j => by simp [hflag, i₀]
  have hf₁ : ∀ j, (σ' (i₁ j)).2 = true := fun j => by simp [hflag, i₁]
  set lo := fun j => τ (i₀ j) (B.endParam (σ' (i₀ j)))
  set hi := fun j => τ (i₁ j) (B.endParam (σ' (i₁ j)))
  have hlo : ∀ j, lo j = φ j (B.lo (σ' (i₀ j)).1) := fun j => by
    simp [lo, τ, DescendingArcs.endParam, hflag, i₀]
  have hhi : ∀ j, hi j = χ j (B.hi (σ' (i₁ j)).1) := fun j => by
    simp [hi, τ, DescendingArcs.endParam, hflag, i₁]
  have hchain : ∀ j, lo j < ψ j (A.lo j) ∧ ψ j (A.lo j) < ψ j (A.hi j) ∧ ψ j (A.hi j) < hi j :=
    fun j => by
      obtain ⟨h1, h2, h3, -⟩ := hcore (σ' (i₀ j)).1
      obtain ⟨g1, g2, g3, -⟩ := hcore (σ' (i₁ j)).1
      rw [hlo, hhi, ← hφψ, hψχ]
      refine ⟨(hφ j).2.1 (left_mem_Icc.2 h1.le) (right_mem_Icc.2 h1.le) h1, ?_,
        (hχ j).2.1 (left_mem_Icc.2 g3.le) (right_mem_Icc.2 g3.le) g3⟩
      rw [hφψ, ← hψχ]
      exact (hψ j).2.1 (left_mem_Icc.2 (A.lo_lt j).le) (right_mem_Icc.2 (A.lo_lt j).le) (A.lo_lt j)
  -- the pieces of an arc
  have hpiece : ∀ j, ∀ s ∈ Icc (lo j) (hi j),
      (∃ v ∈ Ioo (A.lo j) (A.hi j), ψ j v = s) ∨
        ∃ i, (σ i).1 = j ∧ ∃ u ∈ B.legParams a b (σ' i), τ i u = s := by
    intro j s hs
    by_cases h1 : s ≤ ψ j (A.lo j)
    · obtain ⟨u, hu, he⟩ := intermediate_value_Icc (hcore (σ' (i₀ j)).1).1.le (hφ j).1
        (show s ∈ Icc _ _ from ⟨(hlo j).symm.le.trans hs.1, h1.trans (hφψ j).ge⟩)
      refine .inr ⟨i₀ j, by simp [i₀], u, ?_, by simpa [τ, i₀] using he⟩
      simpa [DescendingArcs.legParams, hf₀] using hu
    by_cases h2 : ψ j (A.hi j) ≤ s
    · obtain ⟨u, hu, he⟩ := intermediate_value_Icc (hcore (σ' (i₁ j)).1).2.2.1.le (hχ j).1
        (show s ∈ Icc _ _ from ⟨(hψχ j).ge.trans h2, hs.2.trans (hhi j).le⟩)
      refine .inr ⟨i₁ j, by simp [i₁], u, ?_, by simpa [τ, i₁] using he⟩
      simpa [DescendingArcs.legParams, hf₁] using hu
    obtain ⟨v, hv, he⟩ := intermediate_value_Ioo (A.lo_lt j).le (hψ j).1
      (show s ∈ Ioo _ _ from ⟨not_le.1 h1, not_le.1 h2⟩)
    exact .inl ⟨v, hv, he⟩
  have hshM : ∀ {K : Canon.Link} {i j} {s t : ℝ}, M.curve j t = K.curve i s →
      M.shadow j t = K.shadow i s := fun e => congrArg (fun x => (x 0, x 1)) e
  have hEopen : ∀ j, ∀ v ∈ Ioo (A.lo j) (A.hi j), E.shadow (A.comp j) v ∈ openRoundDisc c r :=
    fun j v hv => by
      rw [show E.shadow (A.comp j) v = J.plane (L.shadow (A.comp j) v) from J.planeProj_space _,
        J.mem_openRoundDisc]
      exact A.mem_open j v hv
  have hψv : ∀ j, ∀ v ∈ Ioo (A.lo j) (A.hi j), M.curve (k j) (ψ j v) = E.curve (A.comp j) v :=
    fun j v hv => (hψ j).2.2 v (Ioo_subset_Icc_self hv)
  have hend : ∀ i, B.endParam (σ' i) ∈ B.legParams a b (σ' i) := fun i => by
    obtain ⟨h1, -, h3, -⟩ := hcore (σ' i).1
    simp only [DescendingArcs.legParams, DescendingArcs.endParam]
    split_ifs
    exacts [right_mem_Icc.2 h3.le, left_mem_Icc.2 h1.le]
  have hlegeq : ∀ i i', ∀ u ∈ B.legParams a b (σ' i), ∀ u' ∈ B.legParams a b (σ' i'),
      leg i u = leg i' u' → i = i' ∧ u = u' := fun i i' u hu u' hu' he => by
    obtain ⟨hj, rfl⟩ := B.inj _ _ u (hlegIcc i u hu) u' (hlegIcc i' u' hu') he
    refine ⟨σ'.injective (Prod.ext hj ?_), rfl⟩
    have := (hcore (σ' i').1).2.1
    simp only [DescendingArcs.legParams, hj] at hu hu'
    cases h1 : (σ' i).2 <;> cases h2 : (σ' i').2 <;> simp [h1, h2] at hu hu' ⊢ <;> linarith
  have hexcl : ∀ j, ∀ v ∈ Ioo (A.lo j) (A.hi j), ∀ i, ∀ u ∈ B.legParams a b (σ' i),
      M.shadow (k j) (ψ j v) ≠ M.shadow (k (σ i).1) (τ i u) := fun j v hv i u hu he => by
    rw [hshM (hψv j v hv), hshM ((hτ i).2 u hu)] at he
    exact hlegout i u hu (he ▸ hEopen j v hv)
  have hinjM : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ s' ∈ Icc (lo j') (hi j'),
      M.curve (k j) s = M.curve (k j') s' → j = j' ∧ s = s' := by
    intro j j' s hs s' hs' he
    rcases hpiece j s hs with ⟨v, hv, rfl⟩ | ⟨i, rfl, u, hu, rfl⟩ <;>
      rcases hpiece j' s' hs' with ⟨v', hv', rfl⟩ | ⟨i', rfl, u', hu', rfl⟩
    · rw [hψv j v hv, hψv j' v' hv'] at he
      obtain ⟨rfl, rfl⟩ := A.inj j j' v (Ioo_subset_Icc_self hv) v' (Ioo_subset_Icc_self hv')
        (J.space.injective he)
      exact ⟨rfl, rfl⟩
    · exact absurd (hshM he) (hexcl j v hv i' u' hu')
    · exact absurd (hshM he.symm) (hexcl j' v' hv' i u hu)
    · rw [(hτ i).2 u hu, (hτ i').2 u' hu'] at he
      obtain ⟨rfl, rfl⟩ := hlegeq i i' u hu u' hu' he
      exact ⟨rfl, rfl⟩
  have hspeed : ∀ i, ∀ u ∈ B.legParams a b (σ' i), ∃ w : ℝ, 0 < w ∧
      L'.radialSpeed c (B.comp (σ' i).1) u = w * M.radialSpeed c (k (σ i).1) (τ i u) ∧
      deriv (L'.shadow (B.comp (σ' i).1)) u = w • deriv (M.shadow (k (σ i).1)) (τ i u) := by
    intro i u hu
    obtain ⟨w, hw, hd⟩ := hout.exists_pos_smul _ u (hlegout i u hu) _ _ ((hτ i).2 u hu)
    have hsh : deriv (L'.shadow (B.comp (σ' i).1)) u =
        w • deriv (M.shadow (k (σ i).1)) (τ i u) := deriv_shadow_eq_smul hd
    refine ⟨w, hw, ?_, hsh⟩
    simp only [Link.radialSpeed, hsh, hshM ((hτ i).2 u hu), Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have hlegne : ∀ i, ∀ u ∈ B.legParams a b (σ' i),
      L'.radialSpeed c (B.comp (σ' i).1) u ≠ 0 := fun i u hu => by
    obtain ⟨-, -, -, -, -, h1, h2, -⟩ := hcore (σ' i).1
    simp only [DescendingArcs.legParams] at hu
    split_ifs at hu
    exacts [(h2 u hu).ne', (h1 u hu).ne]
  -- a leg does not cross itself
  have hradial : ∀ i, ∀ u ∈ B.legParams a b (σ' i), ∀ u' ∈ B.legParams a b (σ' i),
      L'.shadow (B.comp (σ' i).1) u = L'.shadow (B.comp (σ' i).1) u' → u = u' := by
    intro i u hu u' hu' he
    obtain ⟨-, -, -, -, -, h1, h2, -⟩ := hcore (σ' i).1
    have hd := fun t => L'.hasDerivAt_sqDist_self c (B.comp (σ' i).1) t
    have he' : L'.sqDist c (B.comp (σ' i).1) u = L'.sqDist c (B.comp (σ' i).1) u' := by
      simp only [Link.sqDist, he]
    simp only [DescendingArcs.legParams] at hu hu'
    split_ifs at hu hu'
    · refine (strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (L'.continuous_sqDist c _).continuousOn fun t ht => ?_).injOn hu hu' he'
      rw [(hd t).deriv]
      linarith [h2 t (interior_subset ht)]
    · refine (strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (L'.continuous_sqDist c _).continuousOn fun t ht => ?_).injOn hu hu' he'
      rw [(hd t).deriv]
      linarith [h1 t (interior_subset ht)]
  refine ⟨{
    comp := k
    lo := lo
    hi := hi
    dir := A.dir
    dir_eq := A.dir_eq
    radius_pos := hr.trans hlt
    lo_lt := fun j => (hchain j).1.trans ((hchain j).2.1.trans (hchain j).2.2)
    hi_lt := fun j => ?_
    cover := fun i s hs => ?_
    inj := hinjM
    mem_open := fun j s hs => ?_
    sqDist_lo := fun j => ?_
    sqDist_hi := fun j => ?_
    speed_lo := fun j => ?_
    speed_hi := fun j => ?_
    rim_injective := fun j j' s hs u hu he => ?_
    later_higher := fun j j' s hs u hu hord he => ?_
    steady := fun j s hs => ?_ }, rfl, fun j s hs => ?_,
    hout.isRimList he₁ fun Q hQ => fun h => hQ.2 (hsub h), fun i => ?_⟩
  · by_contra! hge
    have h := hinjM j j (lo j) (left_mem_Icc.2 ((hchain j).1.trans ((hchain j).2.1.trans
      (hchain j).2.2)).le) (lo j + 1) ⟨by linarith, hge⟩
      (by rw [M.periodic (k j) (lo j)])
    linarith [h.2]
  · by_cases hQ : M.shadow i s ∈ openRoundDisc c r
    · obtain ⟨l, v, hv⟩ := mem_iUnion.1 ((hin.mem_iff _ (le_of_lt (α := ℝ) hQ)).1
        (mem_iUnion.2 ⟨i, s, rfl⟩))
      have hL : L.shadow l v ∈ roundDisc c r := by
        rw [← J.mem_roundDisc, ← show E.shadow l v = J.plane (L.shadow l v) from
          J.planeProj_space _, ← hshM hv.symm]
        exact le_of_lt (α := ℝ) hQ
      obtain ⟨j, rfl, z, hz⟩ := A.cover l v hL
      have he : M.curve (k j) (ψ j (v + z)) = M.curve i s := by
        rw [(hψ j).2.2 _ hz]
        exact (E.curve_add_int _ v z).trans hv
      obtain ⟨rfl, z', hz'⟩ := M.eq_imp _ _ _ _ he
      have h1 := (hψ j).2.1.monotoneOn (left_mem_Icc.2 (A.lo_lt j).le) hz hz.1
      have h2 := (hψ j).2.1.monotoneOn hz (right_mem_Icc.2 (A.lo_lt j).le) hz.2
      exact ⟨j, rfl, -z', by push_cast; constructor <;> linarith [(hchain j).1, (hchain j).2.2]⟩
    · obtain ⟨l, v, hv⟩ := mem_iUnion.1 ((hout.mem_iff _ hQ).1 (mem_iUnion.2 ⟨i, s, rfl⟩))
      have hQ' : L'.shadow l v = M.shadow i s := (hshM hv.symm).symm
      obtain ⟨j', rfl, z, hz⟩ := B.cover l v (hQ' ▸ hs)
      have hnot : v + z ∉ Ioo (a j') (b j') := fun h => hQ (hQ' ▸ by
        rw [← L'.shadow_add_int _ v z]
        exact ((hcore j').2.2.2.2.2.2.2 _ hz).2 h)
      obtain ⟨x, rfl, hx⟩ : ∃ x : Fin m' × Bool, x.1 = j' ∧ v + z ∈ B.legParams a b x := by
        rcases le_or_gt (v + z) (a j') with h | h
        · exact ⟨(j', false), rfl, by simp [DescendingArcs.legParams, hz.1, h]⟩
        · exact ⟨(j', true), rfl, by
            simp [DescendingArcs.legParams, hz.2, not_lt.1 fun h' => hnot ⟨h, h'⟩]⟩
      obtain ⟨i', rfl⟩ := σ'.surjective x
      have he : M.curve (k (σ i').1) (τ i' (v + z)) = M.curve i s := by
        rw [(hτ i').2 _ hx]
        exact (L'.curve_add_int _ v z).trans hv
      obtain ⟨rfl, z', hz'⟩ := M.eq_imp _ _ _ _ he
      refine ⟨(σ i').1, rfl, -z', ?_⟩
      rw [show s + ((-z' : ℤ) : ℝ) = τ i' (v + z) by push_cast; linarith]
      obtain ⟨⟨j, β⟩, rfl⟩ := σ.symm.surjective i'
      simp only [Equiv.apply_symm_apply]
      have hβ : (σ' (σ.symm (j, β))).2 = β := by simp [hflag]
      have hc := hchain j
      cases β
      · simp only [DescendingArcs.legParams, hβ, Bool.false_eq_true, if_false] at hx
        simp only [τ, Equiv.apply_symm_apply, Bool.false_eq_true, if_false]
        have h1 := (hφ j).2.1.monotoneOn (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
        have h2 := (hφ j).2.1.monotoneOn hx (right_mem_Icc.2 (hx.1.trans hx.2)) hx.2
        rw [hφψ] at h2
        exact ⟨(hlo j).symm ▸ h1, by linarith⟩
      · simp only [DescendingArcs.legParams, hβ, if_true] at hx
        simp only [τ, Equiv.apply_symm_apply, if_true]
        have h1 := (hχ j).2.1.monotoneOn (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
        have h2 := (hχ j).2.1.monotoneOn hx (right_mem_Icc.2 (hx.1.trans hx.2)) hx.2
        rw [← hψχ] at h1
        exact ⟨by linarith, (hhi j).symm ▸ h2⟩
  · rcases hpiece j s (Ioo_subset_Icc_self hs) with ⟨v, hv, rfl⟩ | ⟨i, rfl, u, hu, rfl⟩
    · rw [hshM (hψv j v hv)]
      exact hsub (hEopen j v hv)
    · rw [hshM ((hτ i).2 u hu)]
      have hne : u ≠ B.endParam (σ' i) := fun h => by
        subst h
        obtain ⟨⟨j, β⟩, rfl⟩ := σ.symm.surjective i
        simp only [Equiv.apply_symm_apply] at hs
        cases β
        exacts [hs.1.ne rfl, hs.2.ne rfl]
      refine B.mem_open _ _ ?_
      have hI := hlegIcc i u hu
      obtain ⟨h1, h2, h3, -⟩ := hcore (σ' i).1
      simp only [DescendingArcs.legParams, DescendingArcs.endParam] at hu hne
      split_ifs at hu hne
      exacts [⟨by linarith [hu.1], hI.2.lt_of_ne hne⟩, ⟨hI.1.lt_of_ne' hne, by linarith [hu.2]⟩]
  · have h := hshM ((hτ (i₀ j)).2 _ (hend _))
    simp only [i₀, Equiv.apply_symm_apply] at h
    simp only [Link.sqDist, lo, i₀, h]
    exact B.sqDist_endParam _
  · have h := hshM ((hτ (i₁ j)).2 _ (hend _))
    simp only [i₁, Equiv.apply_symm_apply] at h
    simp only [Link.sqDist, hi, i₁, h]
    exact B.sqDist_endParam _
  · obtain ⟨w, hw, hsp, -⟩ := hspeed (i₀ j) _ (hend _)
    have h := (hcore (σ' (i₀ j)).1).2.2.2.2.2.1 (B.lo (σ' (i₀ j)).1)
      (left_mem_Icc.2 (hcore _).1.le)
    rw [show B.endParam (σ' (i₀ j)) = B.lo (σ' (i₀ j)).1 by
      simp [DescendingArcs.endParam, hf₀]] at hsp
    rw [hsp] at h
    simpa [lo, i₀, DescendingArcs.endParam, hf₀] using neg_of_mul_neg_right h hw.le
  · obtain ⟨w, hw, hsp, -⟩ := hspeed (i₁ j) _ (hend _)
    have h := (hcore (σ' (i₁ j)).1).2.2.2.2.2.2.1 (B.hi (σ' (i₁ j)).1)
      (right_mem_Icc.2 (hcore _).2.2.1.le)
    rw [show B.endParam (σ' (i₁ j)) = B.hi (σ' (i₁ j)).1 by
      simp [DescendingArcs.endParam, hf₁]] at hsp
    rw [hsp] at h
    simpa [hi, i₁, DescendingArcs.endParam, hf₁] using pos_of_mul_pos_right h hw.le
  · obtain ⟨i, rfl, rfl⟩ : ∃ i, (σ i).1 = j ∧ τ i (B.endParam (σ' i)) = s := by
      rcases hs with rfl | rfl
      exacts [⟨i₀ j, by simp [i₀], rfl⟩, ⟨i₁ j, by simp [i₁], rfl⟩]
    obtain ⟨i', rfl, rfl⟩ : ∃ i, (σ i).1 = j' ∧ τ i (B.endParam (σ' i)) = u := by
      rcases hu with rfl | rfl
      exacts [⟨i₀ j', by simp [i₀], rfl⟩, ⟨i₁ j', by simp [i₁], rfl⟩]
    rw [hshM ((hτ i).2 _ (hend i)), hshM ((hτ i').2 _ (hend i'))] at he
    obtain ⟨hj, hp⟩ := B.rim_injective _ _ _ (B.endParam_mem _) _ (B.endParam_mem _) he
    obtain ⟨rfl, -⟩ := hlegeq i i' _ (hend i) _ (hend i') (by simp only [leg, hj, hp])
    exact ⟨rfl, rfl⟩
  · rcases hpiece j s hs with ⟨v, hv, rfl⟩ | ⟨i, rfl, x, hx, rfl⟩ <;>
      rcases hpiece j' u hu with ⟨w, hw, rfl⟩ | ⟨l, rfl, y, hy, rfl⟩
    · rw [hψv j v hv, hψv j' w hw]
      rw [hshM (hψv j v hv), hshM (hψv j' w hw)] at he
      have he' : L.shadow (A.comp j) v = L.shadow (A.comp j') w :=
        J.plane.injective ((J.planeProj_space _).symm.trans (he.trans (J.planeProj_space _)))
      refine J.space_lt _ _ he' (A.later_higher j j' v (Ioo_subset_Icc_self hv) w
        (Ioo_subset_Icc_self hw) (hord.imp_right fun h => ?_) he')
      obtain ⟨rfl, h⟩ := h
      have hm := (hψ j).2.1.lt_iff_lt (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hw)
      have hm' := (hψ j).2.1.lt_iff_lt (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self hv)
      refine ⟨rfl, ?_⟩
      rcases A.dir_eq j with hd | hd <;> rw [hd] at h ⊢
      · simpa using hm.1 (by linarith)
      · simpa using hm'.1 (by linarith)
    · exact absurd he (hexcl j v hv l y hy)
    · exact absurd he.symm (hexcl j' w hw i x hx)
    · rw [(hτ i).2 x hx, (hτ l).2 y hy]
      rw [hshM ((hτ i).2 x hx), hshM ((hτ l).2 y hy)] at he
      rcases eq_or_ne i l with rfl | hne
      · exfalso
        obtain rfl := hradial i x hx y hy he
        exact hord.elim (lt_irrefl _) fun h => lt_irrefl _ h.2
      refine hlegs i l hne x hx y hy he ?_
      simp only [DescendingArcs.legBelow, DescendingArcs.legTable, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine hord.imp_right fun ⟨hj, hlt'⟩ => ⟨hj, ?_⟩
      have hfl : (σ i).2 ≠ (σ l).2 := fun h => hne (σ.injective (Prod.ext hj h))
      have hsplit : ∀ i, ∀ x ∈ B.legParams a b (σ' i), if (σ i).2 then
          ψ (σ i).1 (A.hi (σ i).1) ≤ τ i x else τ i x ≤ ψ (σ i).1 (A.lo (σ i).1) := by
        intro i x hx
        obtain ⟨⟨j, β⟩, rfl⟩ := σ.symm.surjective i
        have hβ : (σ' (σ.symm (j, β))).2 = β := by simp [hflag]
        cases β <;> simp only [DescendingArcs.legParams, hβ, Bool.false_eq_true, if_false,
          if_true] at hx <;> simp only [τ, Equiv.apply_symm_apply, Bool.false_eq_true, if_false,
          if_true]
        · rw [← hφψ]
          exact (hφ j).2.1.monotoneOn hx (right_mem_Icc.2 (hx.1.trans hx.2)) hx.2
        · rw [hψχ]
          exact (hχ j).2.1.monotoneOn (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
      have hi' := hsplit i x hx
      have hl' := hsplit l y hy
      rw [hj] at hlt' hi'
      have hc := (hchain (σ l).1).2.1
      rw [hj]
      rcases A.dir_eq (σ l).1 with hd | hd <;> rw [hd] at hlt' ⊢ <;>
        revert hfl hi' hl' <;> cases (σ i).2 <;> cases (σ l).2 <;>
        simp <;> intros <;> linarith
  · rcases hpiece j s hs with ⟨v, hv, rfl⟩ | ⟨i, rfl, u, hu, rfl⟩
    · obtain ⟨w, hw, hd⟩ :=
        hin.exists_pos_smul _ v (hEdisc j v (Ioo_subset_Icc_self hv)) _ _ (hψv j v hv)
      rcases steady_carried J (A.steady j v (Ioo_subset_Icc_self hv)) with h | h
      · refine .inl fun h0 => h ?_
        exact (deriv_shadow_eq_smul hd).trans (by rw [h0, smul_zero])
      · refine .inr ?_
        replace h : 0 < A.dir j * (w • deriv (M.curve (k j)) (ψ j v)) 2 :=
          lt_of_lt_of_eq h (by rw [← hd]; exact congrArg _ (deriv_height E _ v))
        rw [deriv_height]
        simp only [PiLp.smul_apply, smul_eq_mul] at h
        rw [mul_left_comm] at h
        exact pos_of_mul_pos_right h hw.le
    · obtain ⟨w, hw, hsp, -⟩ := hspeed i u hu
      refine .inl fun h0 => hlegne i u hu ?_
      rw [hsp]
      simp [Link.radialSpeed, h0]
  · have h1 := (hψ j).2.1.monotoneOn (left_mem_Icc.2 (A.lo_lt j).le) hs hs.1
    have h2 := (hψ j).2.1.monotoneOn hs (right_mem_Icc.2 (A.lo_lt j).le) hs.2
    exact ⟨ψ j s, ⟨by linarith [(hchain j).1], by linarith [(hchain j).2.2]⟩, (hψ j).2.2 s hs⟩
  · rw [he₁σ]
    refine Prod.ext ?_ rfl
    obtain ⟨⟨j, β⟩, rfl⟩ := σ.symm.surjective i
    have h := (hτ (σ.symm (j, β))).2 _ (hend _)
    simp only [Equiv.apply_symm_apply] at h ⊢
    cases β <;> exact h.symm

/-- An interval of one period is carried to an interval of one period. -/
private theorem lift_add_one {i : Fin L.numComponents} {k : Fin M.numComponents} {x : ℝ}
    {θ : ℝ → ℝ} (hc : ContinuousOn θ (Icc x (x + 1))) (hm : StrictMonoOn θ (Icc x (x + 1)))
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΨ : Injective Ψ)
    (hθ : ∀ s ∈ Icc x (x + 1), M.curve k (θ s) = Ψ (L.curve i s)) : θ (x + 1) = θ x + 1 := by
  have hx : x ≤ x + 1 := by linarith
  have he : M.curve k (θ x) = M.curve k (θ (x + 1)) := by
    rw [hθ _ (left_mem_Icc.2 hx), hθ _ (right_mem_Icc.2 hx)]
    exact congrArg Ψ (L.periodic i x).symm
  obtain ⟨-, z, hz⟩ := M.eq_imp _ _ _ _ he
  have hlt := hm (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) (by linarith)
  have hz0 : (0 : ℝ) < z := by linarith
  have hz1 : 0 < z := by exact_mod_cast hz0
  obtain rfl | hz2 : z = 1 ∨ 2 ≤ z := by omega
  · simpa using hz
  have hz2' : (2 : ℝ) ≤ z := by exact_mod_cast hz2
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo hx hc
    (show θ x + 1 ∈ Ioo (θ x) (θ (x + 1)) from ⟨by linarith, by linarith⟩)
  have h1 : Ψ (L.curve i u) = Ψ (L.curve i x) := by
    rw [← hθ _ (Ioo_subset_Icc_self hu), hu', M.periodic k (θ x), hθ _ (left_mem_Icc.2 hx)]
  obtain ⟨-, w, hw⟩ := L.eq_imp _ _ _ _ (hΨ h1)
  have hw1 : (w : ℝ) < 0 := by linarith [hu.1]
  have hw2 : (-1 : ℝ) < w := by linarith [hu.2]
  have : w < 0 := by exact_mod_cast hw1
  have : -1 < w := by exact_mod_cast hw2
  omega

/-- **The arcs and the circle of the hybrid**: the carried circle stays beside the continued
arcs. -/
theorem exists_hybridArcs_circled (A : L.CircledArcs c r m) (B : L'.DescendingArcs c r₁ m')
    (J : P.RimCarry P' c r) (hlt : r < r₁)
    (hin : (L.embedded J.contDiff_space J.space.injective J.injective_fderiv_space).AgreesOn M
      (roundDisc c r))
    (hout : L'.AgreesOn M (openRoundDisc c r)ᶜ) {a b : Fin m' → ℝ}
    (hcore : ∀ j, B.lo j < a j ∧ a j < b j ∧ b j < B.hi j ∧
      L'.sqDist c (B.comp j) (a j) = r ^ 2 ∧ L'.sqDist c (B.comp j) (b j) = r ^ 2 ∧
      (∀ s ∈ Icc (B.lo j) (a j), L'.radialSpeed c (B.comp j) s < 0) ∧
      (∀ s ∈ Icc (b j) (B.hi j), 0 < L'.radialSpeed c (B.comp j) s) ∧
      ∀ s ∈ Icc (B.lo j) (B.hi j),
        L'.shadow (B.comp j) s ∈ openRoundDisc c r ↔ s ∈ Ioo (a j) (b j))
    (σ : Fin n ≃ Fin m × Bool) (σ' : Fin n ≃ Fin m' × Bool)
    (hflag : ∀ i, (σ' i).2 = (σ i).2)
    (hends : ∀ i, J.space ((L.without A.circle).curve (A.arcs.comp (σ i).1)
        (A.arcs.endParam (σ i))) =
      L'.curve (B.comp (σ' i).1) (if (σ' i).2 then b (σ' i).1 else a (σ' i).1))
    (hlegs : ∀ i l, i ≠ l → ∀ s ∈ B.legParams a b (σ' i), ∀ u ∈ B.legParams a b (σ' l),
      L'.shadow (B.comp (σ' i).1) s = L'.shadow (B.comp (σ' l).1) u →
        A.arcs.legBelow σ i l = true →
          L'.curve (B.comp (σ' i).1) s 2 < L'.curve (B.comp (σ' l).1) u 2)
    {p : Equiv.Perm (Fin n)} {e₁ : Fin n → PictureEnd} (he₁ : L'.IsRimList c r₁ e₁)
    (he₁σ : ∀ i, e₁ (p i) = (L'.curve (B.comp (σ' i).1) (B.endParam (σ' i)), (σ i).2)) :
    ∃ A₁ : M.CircledArcs c r₁ m, A₁.arcs.dir = A.arcs.dir ∧
      range (M.curve A₁.circle) = J.space '' range (L.curve A.circle) ∧
      (M.without A₁.circle).IsRimList c r₁ e₁ ∧
      ∀ i, e₁ (p i) = ((M.without A₁.circle).curve (A₁.arcs.comp (σ i).1)
        (A₁.arcs.endParam (σ i)), (σ i).2) := by
  set E := L.embedded J.contDiff_space J.space.injective J.injective_fderiv_space
  have hr := A.radius_pos
  have hsub : openRoundDisc c r ⊆ openRoundDisc c r₁ := fun Q hQ =>
    lt_of_lt_of_le hQ (pow_le_pow_left₀ hr.le hlt.le 2)
  have hcirc : ∀ s, E.shadow A.circle s ∈ openRoundDisc c r := fun s => by
    rw [show E.shadow A.circle s = J.plane (L.shadow A.circle s) from J.planeProj_space _,
      J.mem_openRoundDisc]
    exact A.mem_open s
  -- the component that is the circle
  obtain ⟨k, t₀, ht₀⟩ := mem_iUnion.1 ((hin.mem_iff (E.curve A.circle (A.base - 1))
    (le_of_lt (α := ℝ) (hcirc (A.base - 1)))).2 (mem_iUnion.2 ⟨_, _, rfl⟩))
  obtain ⟨θ, -, hθc, hθm, hθ⟩ := exists_lift_of_agreesOn hin
    (show A.base - 1 ≤ A.base + 1 by linarith) (fun s _ => le_of_lt (α := ℝ) (hcirc s)) ht₀
  have hθ₁ : θ A.base = θ (A.base - 1) + 1 := by
    have hsub' : Icc (A.base - 1) (A.base - 1 + 1) ⊆ Icc (A.base - 1) (A.base + 1) :=
      Icc_subset_Icc le_rfl (by linarith)
    simpa using lift_add_one (Ψ := id) (L := E) (hθc.mono hsub') (hθm.mono hsub') injective_id
      fun s hs => hθ s (hsub' hs)
  have hθ₂ : θ (A.base + 1) = θ A.base + 1 := by
    have hsub' : Icc A.base (A.base + 1) ⊆ Icc (A.base - 1) (A.base + 1) :=
      Icc_subset_Icc (by linarith) le_rfl
    exact lift_add_one (Ψ := id) (L := E) (hθc.mono hsub') (hθm.mono hsub') injective_id
      fun s hs => hθ s (hsub' hs)
  have hsurj : ∀ t, ∃ v ∈ Icc A.base (A.base + 1), ∃ z : ℤ, t = θ v + z := fun t => by
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc (by linarith : A.base ≤ A.base + 1)
      (hθc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (show θ A.base + Int.fract (t - θ A.base) ∈ Icc (θ A.base) (θ (A.base + 1)) from
        ⟨by linarith [Int.fract_nonneg (t - θ A.base)],
          by linarith [(Int.fract_lt_one (t - θ A.base))]⟩)
    exact ⟨v, hv, ⌊t - θ A.base⌋, by rw [he, Int.fract]; ring⟩
  have hrange : range (M.curve k) = range (E.curve A.circle) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨v, hv, z, rfl⟩ := hsurj t
      rw [M.curve_add_int, hθ v (Icc_subset_Icc (by linarith) le_rfl hv)]
      exact mem_range_self v
    · rintro _ ⟨s, rfl⟩
      have hs : s - ⌊s - A.base⌋ ∈ Icc (A.base - 1) (A.base + 1) :=
        ⟨by linarith [Int.floor_le (s - A.base)], by linarith [Int.lt_floor_add_one (s - A.base)]⟩
      refine ⟨θ (s - ⌊s - A.base⌋), (hθ _ hs).trans ?_⟩
      exact (congrArg (E.curve A.circle) (by push_cast; ring)).trans
        (E.curve_add_int A.circle s (-⌊s - A.base⌋))
  have hshk : ∀ t, M.shadow k t ∈ openRoundDisc c r := fun t => by
    obtain ⟨s, hs⟩ := hrange.subset (mem_range_self t)
    rw [show M.shadow k t = E.shadow A.circle s from
      congrArg (fun x => (x 0, x 1)) hs.symm]
    exact hcirc s
  -- the rest of the inside
  have hin₀ : ((L.without A.circle).embedded J.contDiff_space J.space.injective
      J.injective_fderiv_space).AgreesOn (M.without k) (roundDisc c r) := by
    refine ⟨fun x hx => ⟨fun hm => ?_, fun hm => ?_⟩, fun l s hs j t e => ?_⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hm
      obtain ⟨l, s, hls⟩ := mem_iUnion.1 ((hin.mem_iff _ hx).1
        (mem_iUnion.2 ⟨M.withoutIndex k j, t, rfl⟩))
      obtain ⟨l', rfl⟩ := L.exists_withoutIndex (i := A.circle) (l := l) fun e => by
        subst e
        obtain ⟨u, hu⟩ := hrange.superset (mem_range_self s)
        exact M.withoutIndex_ne k j (M.eq_imp _ _ _ _ ((hu.trans hls).symm)).1
      exact mem_iUnion.2 ⟨l', s, hls⟩
    · obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hm
      obtain ⟨j, t, hjt⟩ := mem_iUnion.1 ((hin.mem_iff _ hx).2
        (mem_iUnion.2 ⟨L.withoutIndex A.circle l, s, rfl⟩))
      obtain ⟨j', rfl⟩ := M.exists_withoutIndex (i := k) (l := j) fun e => by
        subst e
        obtain ⟨u, hu⟩ := hrange.subset (mem_range_self t)
        exact L.withoutIndex_ne A.circle l
          (L.eq_imp _ _ _ _ (J.space.injective (hu.trans hjt)).symm).1
      exact mem_iUnion.2 ⟨j', t, hjt⟩
    · exact hin.exists_pos_smul (L.withoutIndex A.circle l) s hs (M.withoutIndex k j) t e
  have hout₀ : L'.AgreesOn (M.without k) (openRoundDisc c r)ᶜ :=
    (hout.symm.without fun t h => h (hshk t)).symm
  obtain ⟨A₁, hdir, hinner, he, hσ₁⟩ :=
    exists_hybridArcs A.arcs B J hlt hin₀ hout₀ hcore σ σ' hflag hends hlegs he₁ he₁σ
  -- the circle read from the base in the direction
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, A.base + A.dir * s ∈ Icc (A.base - 1) (A.base + 1) :=
    fun s hs => by
      rcases A.dir_eq with hd | hd <;> rw [hd] <;> constructor <;> linarith [hs.1, hs.2]
  have hends' : θ (A.base + A.dir * 1) = θ A.base + A.dir * 1 := by
    rcases A.dir_eq with hd | hd <;> rw [hd]
    · simpa using hθ₂
    · simp only [mul_one, ← sub_eq_add_neg]
      linarith
  set g : ℝ → ℝ := fun s => A.dir * (θ (A.base + A.dir * s) - θ A.base)
  have hd2 : A.dir * A.dir = 1 := by rcases A.dir_eq with hd | hd <;> rw [hd] <;> norm_num
  have hgθ : ∀ s, θ A.base + A.dir * g s = θ (A.base + A.dir * s) := fun s => by
    simp only [g, ← mul_assoc, hd2]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by
    simp only [g, hends']
    linarith
  have hgm : StrictMonoOn g (Icc 0 1) := fun s hs u hu hsu => by
    rcases A.dir_eq with hd | hd <;> simp only [g, hd]
    · have := hθm (hd ▸ hI s hs) (hd ▸ hI u hu) (by linarith)
      linarith
    · have := hθm (hd ▸ hI u hu) (hd ▸ hI s hs) (by linarith)
      linarith
  have hgc : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.mul ((hθc.comp (continuousOn_const.add
      (continuousOn_const.mul continuousOn_id)) hI).sub continuousOn_const)
  have hgsurj : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, g s = t := fun t ht =>
    intermediate_value_Icc zero_le_one hgc (by rw [hg0, hg1]; exact ht)
  have hvel : ∀ v ∈ Icc (A.base - 1) (A.base + 1), ∃ w : ℝ, 0 < w ∧
      deriv (E.curve A.circle) v = w • deriv (M.curve k) (θ v) := fun v hv =>
    hin.exists_pos_smul A.circle v (le_of_lt (α := ℝ) (hcirc v)) k (θ v) (hθ v hv)
  have hsh : ∀ v ∈ Icc (A.base - 1) (A.base + 1),
      M.shadow k (θ v) = J.plane (L.shadow A.circle v) := fun v hv =>
    (congrArg (fun x => (x 0, x 1)) (hθ v hv)).trans (J.planeProj_space _)
  refine ⟨{
    circle := k
    arcs := A₁
    base := θ A.base
    dir := A.dir
    pos := A.pos
    dir_eq := A.dir_eq
    mem_open := fun t => hsub (hshk t)
    base_immersed := ?_
    later_higher := fun t ht t' ht' hlt' he' hne => ?_
    steady := fun t ht => ?_
    below := fun j t ht u he' => ?_ }, hdir, ?_, he, hσ₁⟩
  · obtain ⟨w, hw, hd⟩ := hvel A.base ⟨by linarith, by linarith⟩
    intro h0
    refine A.base_immersed (J.injective_fderiv_plane (L.shadow A.circle A.base) ?_)
    rw [map_zero, ← fderiv_comp_deriv A.base (J.contDiff_plane.differentiable (by simp) _)
      ((L.contDiff_shadow_infty A.circle).differentiable (by simp) _),
      show (J.plane ∘ L.shadow A.circle : ℝ → ℝ × ℝ) = E.shadow A.circle from
        funext fun v => (J.planeProj_space _).symm]
    exact (deriv_shadow_eq_smul hd).trans (by rw [h0, smul_zero])
  · obtain ⟨s, hs, rfl⟩ := hgsurj t ht
    obtain ⟨u, hu, rfl⟩ := hgsurj t' ht'
    rw [hgθ, hgθ] at he' ⊢
    rw [hθ _ (hI s hs), hθ _ (hI u hu)]
    rw [hsh _ (hI s hs), hsh _ (hI u hu)] at he'
    exact J.space_lt _ _ (J.plane.injective he') (A.later_higher s hs u hu
      ((hgm.lt_iff_lt hs hu).1 hlt') (J.plane.injective he') fun h => hne
        ⟨by rw [h.1, hg0], by rw [h.2, hg1]⟩)
  · obtain ⟨s, hs, rfl⟩ := hgsurj t ht
    rw [hgθ]
    obtain ⟨w, hw, hd⟩ := hvel _ (hI s hs)
    rcases steady_carried J (A.steady s hs) with h | h
    · exact .inl fun h0 => h ((deriv_shadow_eq_smul hd).trans (by rw [h0, smul_zero]))
    · refine .inr ?_
      replace h : 0 < A.dir * (w • deriv (M.curve k) (θ (A.base + A.dir * s))) 2 :=
        lt_of_lt_of_eq h (by rw [← hd]; exact congrArg _ (deriv_height E _ _))
      rw [deriv_height]
      simp only [PiLp.smul_apply, smul_eq_mul] at h
      rw [mul_left_comm] at h
      exact pos_of_mul_pos_right h hw.le
  · -- an arc point over the circle is a carried one
    have hopen : (M.without k).shadow (A₁.comp j) t ∈ openRoundDisc c r := he' ▸ hshk u
    obtain ⟨l, v, hlv⟩ := mem_iUnion.1 ((hin₀.mem_iff _ (le_of_lt (α := ℝ) hopen)).1
      (mem_iUnion.2 ⟨A₁.comp j, t, rfl⟩))
    change J.space ((L.without A.circle).curve l v) = _ at hlv
    have hshv : J.plane ((L.without A.circle).shadow l v) =
        (M.without k).shadow (A₁.comp j) t :=
      (J.planeProj_space _).symm.trans (congrArg FoamCat.planeProj hlv)
    obtain ⟨j', rfl, z, hz⟩ := A.arcs.cover l v
      ((J.mem_roundDisc _).1 (hshv ▸ le_of_lt (α := ℝ) hopen))
    obtain ⟨t', ht', ht''⟩ := hinner j' _ hz
    rw [(L.without A.circle).curve_add_int, hlv] at ht''
    obtain ⟨rfl, rfl⟩ := A₁.inj j' j t' ht' t ht ht''
    obtain ⟨s, hs⟩ := hrange.subset (mem_range_self u)
    change J.space (L.curve A.circle s) = _ at hs
    have hsh' : (L.without A.circle).shadow (A.arcs.comp j') (v + z) = L.shadow A.circle s := by
      refine J.plane.injective ?_
      rw [(L.without A.circle).shadow_add_int, hshv, he']
      exact (congrArg FoamCat.planeProj hs).symm.trans (J.planeProj_space _)
    have h := A.below j' _ hz s hsh'
    rw [(L.without A.circle).curve_add_int] at h
    rw [← hlv, ← hs]
    have hpl : FoamCat.planeProj ((L.without A.circle).curve (A.arcs.comp j') v) =
        FoamCat.planeProj (L.curve A.circle s) := by
      rw [(L.without A.circle).shadow_add_int] at hsh'
      exact hsh'
    split_ifs at h ⊢
    · exact J.space_lt _ _ hpl h
    · exact J.space_lt _ _ hpl.symm h
  · rw [← range_comp]
    exact hrange

end FloerLinks.HeldLayered

end
