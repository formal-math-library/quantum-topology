import Canon.Lemmas.Braid.DiscMotion.RotSegment
import Mathlib.Topology.Subpath

/-!
# Every motion of the punctures is a product of rotations

A path in the space of configurations of `n` points of the disc, from one standard configuration
to another, is homotopic to a product of rotation paths.  This is the geometric heart of the
fact that the half twists generate the mapping class group of the punctured disc.

The proof cuts the path into pieces, each in the pattern neighbourhood of one of its points, and
replaces the points of division by nearby configurations whose points have pairwise distinct
real parts.  Between two such configurations in one pattern neighbourhood the straight path
crosses the walls between chambers one after the other; each crossing is a rotation path, up to
straight paths inside chambers, by `Braid.segClass_eq_rot`.  A class of paths is called *tame*
when it is a rotation word between straight paths inside the chambers of its ends; the tame
classes are closed under composition, and the pieces are tame.

## Main results

* `Braid.isRotWord_of_path`: the class of every path of configurations between two standard
  configurations is a rotation word.
-/

namespace Braid

variable {n : ℕ}

/-- The product of two rotation words is a rotation word. -/
theorem IsRotWord.trans {α β γ : Equiv.Perm (Fin n)}
    {q : Path.Homotopic.Quotient (stdConf n α) (stdConf n β)}
    {q' : Path.Homotopic.Quotient (stdConf n β) (stdConf n γ)} (h : IsRotWord n α β q)
    (h' : IsRotWord n β γ q') : IsRotWord n α γ (q.trans q') := by
  induction h with
  | refl α => rwa [Path.Homotopic.Quotient.refl_trans]
  | cons α β i b q _ ih =>
    rw [Path.Homotopic.Quotient.trans_assoc]
    exact IsRotWord.cons α γ i b _ (ih h')

/-- The tuples of points of the open unit disc form an open set. -/
theorem isOpen_discTuples (n : ℕ) : IsOpen {R : Fin n → ℂ | ∀ k, ‖R k‖ < 1} := by
  have h : {R : Fin n → ℂ | ∀ k, ‖R k‖ < 1} = ⋂ k, {R : Fin n → ℂ | ‖R k‖ < 1} := by
    ext R
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const

/-! ### Tame classes -/

/-- A homotopy class of paths of configurations between two configurations that lie in chambers
is *tame* if it is the class of the straight path from its source to the standard configuration
of the chamber of the source, followed by a rotation word, followed by the class of the straight
path from the standard configuration of the chamber of the target to the target. -/
def Tame (x y : DiscConf n) (q : Path.Homotopic.Quotient x y) : Prop :=
  ∃ (α β : Equiv.Perm (Fin n)) (hx : x.1 ∈ chamber α) (hy : y.1 ∈ chamber β)
    (w : Path.Homotopic.Quotient (stdConf n α) (stdConf n β)), IsRotWord n α β w ∧
    q = (segClass x (stdConf n α)
        ((injConvex_chamber α).segInj hx (stdConf_mem_chamber α))).trans
      (w.trans (segClass (stdConf n β) y
        ((injConvex_chamber β).segInj (stdConf_mem_chamber β) hy)))

/-- The product of two tame classes is tame. -/
theorem Tame.trans {x y z : DiscConf n} {q : Path.Homotopic.Quotient x y}
    {q' : Path.Homotopic.Quotient y z} (h : Tame x y q) (h' : Tame y z q') :
    Tame x z (q.trans q') := by
  obtain ⟨α, β, hx, hy, w, hw, rfl⟩ := h
  obtain ⟨β', γ, hy', hz, w', hw', rfl⟩ := h'
  obtain rfl := chamber_eq hy hy'
  refine ⟨α, γ, hx, hz, w.trans w', hw.trans hw', ?_⟩
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [segClass_trans_symm_assoc]

/-- A tame class between two standard configurations is a rotation word. -/
theorem Tame.isRotWord {α β : Equiv.Perm (Fin n)}
    {q : Path.Homotopic.Quotient (stdConf n α) (stdConf n β)}
    (h : Tame (stdConf n α) (stdConf n β) q) : IsRotWord n α β q := by
  obtain ⟨α', β', hx, hy, w, hw, rfl⟩ := h
  obtain rfl := chamber_eq (stdConf_mem_chamber α) hx
  obtain rfl := chamber_eq (stdConf_mem_chamber β) hy
  rwa [segClass_self, segClass_self, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- Tameness of the class of a path does not depend on the names of its ends. -/
theorem tame_of_cast {x y x' y' : DiscConf n} (hx : x' = x) (hy : y' = y) (γ : Path x y)
    (h : Tame x' y' (Path.Homotopic.Quotient.mk (γ.cast hx hy))) :
    Tame x y (Path.Homotopic.Quotient.mk γ) := by
  subst hx hy
  exact h

/-! ### Straight paths in a pattern neighbourhood -/

/-- The straight path between two configurations in chambers, both in the pattern neighbourhood
of an injective tuple, is tame: it crosses the walls between the two chambers one at a time, and
each crossing is a rotation. -/
theorem tame_segClass {Q : Fin n → ℂ} (hQ : Function.Injective Q) {α β : Equiv.Perm (Fin n)}
    {G G' : DiscConf n} (hGα : G.1 ∈ chamber α) (hG'β : G'.1 ∈ chamber β)
    (hG : G.1 ∈ patternNhd Q) (hG' : G'.1 ∈ patternNhd Q) :
    Tame G G' (segClass G G' ((injConvex_patternNhd hQ).segInj hG hG')) := by
  induction hN : (inversions α β).card using Nat.strong_induction_on generalizing α G with
  | _ N ih =>
  by_cases hαβ : α = β
  · subst hαβ
    refine ⟨α, α, hGα, hG'β, Path.Homotopic.Quotient.refl _, IsRotWord.refl α, ?_⟩
    rw [Path.Homotopic.Quotient.refl_trans,
      segClass_trans (injConvex_chamber α) hGα (stdConf_mem_chamber α) hG'β]
  · obtain ⟨a, b, hab, hβ⟩ := exists_adjacent_inversion hαβ
    obtain ⟨i, ha⟩ : ∃ i : Fin (n - 1), (α a : ℕ) = i :=
      ⟨⟨(α a : ℕ), by have := (α b).isLt; omega⟩, rfl⟩
    have hb : (α b : ℕ) = i + 1 := by rw [hab, ha]
    have hαab : α a < α b := by
      rw [Fin.lt_def]
      exact Nat.lt_of_succ_le hab.ge
    -- the points `a` and `b` of `Q` are one above the other
    have hre : (Q a).re = (Q b).re := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact lt_asymm ((hG' a b).1 h) (hG'β b a hβ)
      · exact lt_asymm ((hG b a).1 h) (hGα a b hαab)
    have him : (Q a).im ≠ (Q b).im := fun h =>
      hαab.ne (congrArg α (hQ (Complex.ext hre h)))
    -- the configuration just behind the wall
    obtain ⟨G'', hG''⟩ : ∃ G'' : DiscConf n, G''.1 = swapRe a b G.1 :=
      ⟨⟨swapRe a b G.1, (injConvex_patternNhd hQ).injective _ (swapRe_mem_patternNhd hre hG),
        norm_swapRe_lt a b G.2.2⟩, rfl⟩
    have hG''N : G''.1 ∈ patternNhd Q := by
      rw [hG'']
      exact swapRe_mem_patternNhd hre hG
    have hG''c : G''.1 ∈ chamber (BraidGroup.adjSwap n i * α) := by
      rw [hG'']
      exact swapRe_mem_chamber ha hb hGα
    obtain ⟨ε, hε, hε''⟩ : ∃ ε : Bool, 0 < dirSign ε * ((G.1 b).im - (G.1 a).im) ∧
        0 < dirSign ε * ((G''.1 b).im - (G''.1 a).im) := by
      rcases lt_or_gt_of_ne him with h | h
      · refine ⟨true, ?_, ?_⟩
        · have h1 := (hG a b).2 h
          simp only [dirSign, cond_true, one_mul]
          linarith
        · have h1 := (hG''N a b).2 h
          simp only [dirSign, cond_true, one_mul]
          linarith
      · refine ⟨false, ?_, ?_⟩
        · have h1 := (hG b a).2 h
          simp only [dirSign, cond_false]
          linarith
        · have h1 := (hG''N b a).2 h
          simp only [dirSign, cond_false]
          linarith
    obtain ⟨α', β', hx, hy, w, hw, hq⟩ := ih _
      (by rw [← hN]; exact card_inversions_adjSwap_lt ha hb hβ) hG''c hG''N rfl
    obtain rfl := chamber_eq hG''c hx
    obtain rfl := chamber_eq hG'β hy
    refine ⟨α, β, hGα, hG'β, (Path.Homotopic.Quotient.mk (rotPath n i ε α)).trans w,
      IsRotWord.cons α β i ε w hw, ?_⟩
    rw [← segClass_trans (injConvex_patternNhd hQ) hG hG''N hG', hq,
      segClass_eq_rot ha hb ε hGα hG''c hε hε'' _
        ((injConvex_chamber α).segInj hGα (stdConf_mem_chamber α))
        ((injConvex_chamber _).segInj (stdConf_mem_chamber _) hG''c)]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [segClass_trans_symm_assoc]

/-! ### Paths of configurations -/

/-- The part of the path `γ` up to the time `τ` is *tame up to straight paths*: followed by the
straight path from `γ τ` to any configuration `G` in a chamber, inside the pattern neighbourhood
of any configuration, it is tame. -/
def TameUpTo {x y : DiscConf n} (γ : Path x y) (τ : unitInterval) : Prop :=
  ∀ (Q : DiscConf n) (hτ : (γ τ).1 ∈ patternNhd Q.1) (G : DiscConf n)
    (hG : G.1 ∈ patternNhd Q.1), (Function.Injective fun k => (G.1 k).re) →
    Tame (γ 0) G ((Path.Homotopic.Quotient.mk (γ.subpath 0 τ)).trans
      (segClass (γ τ) G ((injConvex_patternNhd Q.2.1).segInj hτ hG)))

/-- A path of configurations that starts in a chamber is tame up to the time `0`. -/
theorem tameUpTo_zero {x y : DiscConf n} (γ : Path x y)
    (hx : Function.Injective fun k => (x.1 k).re) : TameUpTo γ 0 := by
  intro Q hτ G hG hGre
  rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨α, hα⟩ := exists_mem_chamber (R := (γ 0).1) (by rw [γ.source]; exact hx)
  obtain ⟨β, hβ⟩ := exists_mem_chamber hGre
  exact tame_segClass Q.2.1 hα hβ hτ hG

/-- If a path of configurations is tame up to the time `τ` and stays in one pattern
neighbourhood from `τ` to `τ'`, it is tame up to the time `τ'`. -/
theorem tameUpTo_of_le {x y : DiscConf n} (γ : Path x y) {τ τ' : unitInterval} (hle : τ ≤ τ')
    (Q₀ : DiscConf n) (hQ₀ : ∀ s ∈ Set.Icc τ τ', (γ s).1 ∈ patternNhd Q₀.1)
    (h : TameUpTo γ τ) : TameUpTo γ τ' := by
  intro Q₁ hτ' G hG hGre
  have hK₀ := injConvex_patternNhd Q₀.2.1
  have hK₁ := injConvex_patternNhd Q₁.2.1
  have hτ₀ : (γ τ).1 ∈ patternNhd Q₀.1 := hQ₀ τ ⟨le_rfl, hle⟩
  have hτ'₀ : (γ τ').1 ∈ patternNhd Q₀.1 := hQ₀ τ' ⟨hle, le_rfl⟩
  -- a configuration in a chamber near `γ τ'`
  obtain ⟨R, ⟨⟨hR₀, hR₁⟩, hRd⟩, hRre⟩ := exists_mem_injective_re
    (((isOpen_patternNhd Q₀.1).inter (isOpen_patternNhd Q₁.1)).inter (isOpen_discTuples n))
    (Q := (γ τ').1) ⟨⟨hτ'₀, hτ'⟩, (γ τ').2.2⟩
  obtain ⟨H, rfl⟩ : ∃ H : DiscConf n, H.1 = R := ⟨⟨R, hK₀.injective R hR₀, hRd⟩, rfl⟩
  obtain ⟨β, hβ⟩ := exists_mem_chamber hRre
  obtain ⟨β', hβ'⟩ := exists_mem_chamber hGre
  have h3 := (h Q₀ hτ₀ H hR₀ hRre).trans (tame_segClass Q₁.2.1 hβ hβ' hR₁ hG)
  have e1 : Path.Homotopic.Quotient.mk (γ.subpath 0 τ') =
      (Path.Homotopic.Quotient.mk (γ.subpath 0 τ)).trans
        (Path.Homotopic.Quotient.mk (γ.subpath τ τ')) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath γ 0 τ τ'⟩).symm
  have e2 : Path.Homotopic.Quotient.mk (γ.subpath τ τ') =
      segClass (γ τ) (γ τ') (hK₀.segInj hτ₀ hτ'₀) := by
    refine mk_eq_segClass hK₀ _ (fun s => ?_) _
    have hs : γ.subpath τ τ' s ∈ γ '' Set.Icc τ τ' := by
      rw [← Path.range_subpath_of_le γ τ τ' hle]
      exact Set.mem_range_self s
    obtain ⟨s', hs', hs'eq⟩ := hs
    rw [← hs'eq]
    exact hQ₀ s' hs'
  refine (congrArg (Tame (γ 0) G) ?_).mpr h3
  rw [e1, e2, ← segClass_trans hK₀ hτ₀ hR₀ hτ'₀, ← segClass_trans hK₁ hτ' hR₁ hG]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [segClass_trans_symm_assoc]

/-- The class of a path of configurations between two configurations in chambers is tame. -/
theorem tame_of_path {x y : DiscConf n} (γ : Path x y)
    (hx : Function.Injective fun k => (x.1 k).re)
    (hy : Function.Injective fun k => (y.1 k).re) :
    Tame x y (Path.Homotopic.Quotient.mk γ) := by
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s : unitInterval => {τ : unitInterval | (γ τ).1 ∈ patternNhd (γ s).1})
    (fun s => (isOpen_patternNhd _).preimage (continuous_subtype_val.comp γ.continuous))
    (fun τ _ => Set.mem_iUnion.2 ⟨τ, mem_patternNhd_self _⟩)
  have hall : ∀ k, TameUpTo γ (t k) := by
    intro k
    induction k with
    | zero =>
      rw [ht0]
      exact tameUpTo_zero γ hx
    | succ k ih =>
      obtain ⟨s, hs⟩ := hcov k
      exact tameUpTo_of_le γ (hmono (Nat.le_succ k)) (γ s) (fun τ hτ => hs hτ) ih
  have h1 := hall m
  rw [hm m le_rfl] at h1
  have h2 := h1 (γ 1) (mem_patternNhd_self _) (γ 1) (mem_patternNhd_self _)
    (by rw [γ.target]; exact hy)
  rw [segClass_self, Path.Homotopic.Quotient.trans_refl, Path.subpath_zero_one] at h2
  exact tame_of_cast γ.source γ.target γ h2

/-- **Every motion of the punctures is a product of rotations.**  The homotopy class of a path
of configurations of `n` points of the disc from the standard configuration with the labels
permuted by `α` to the one with the labels permuted by `β` is a product of classes of rotation
paths. -/
theorem isRotWord_of_path (n : ℕ) (α β : Equiv.Perm (Fin n))
    (γ : Path (stdConf n α) (stdConf n β)) :
    IsRotWord n α β (Path.Homotopic.Quotient.mk γ) :=
  (tame_of_path γ (injective_re_of_mem_chamber (stdConf_mem_chamber α))
    (injective_re_of_mem_chamber (stdConf_mem_chamber β))).isRotWord

end Braid
