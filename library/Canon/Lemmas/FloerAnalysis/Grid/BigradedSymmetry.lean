/-
The bigraded hat homology of link Floer theory through the graded homology of a filtered complex.
-/
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry
import Canon.Lemmas.FloerAnalysis.Grid.ReflectionOne

/-!
# The bigraded hat homology and the associated graded complex

The hat differential of link Floer theory, which avoids both basepoints, consists of the entries
of the differential of the filtered hat complex between generators of one level.  So the totals
of the bigraded hat homology at the Alexander gradings are the totals `levelRank` of the filtered
complex, and the normalisation of the Alexander grading by symmetry says that these are
symmetric.

## Main results

* `FloerAnalysis.Grid.nonempty_gradedPieceHomology_equiv_bigradedHomology`.
* `FloerAnalysis.Grid.finsum_finrank_bigradedHomology`: the totals at an integral grading.
* `FloerAnalysis.Grid.finsum_finrank_bigradedHomology_eq_reflection_iff`: the symmetry.
* `FloerAnalysis.Grid.eq_offset_and_isHatTau_iff_of_symmetric`: the constant between a symmetric
  Alexander grading and the levels.
-/

namespace FloerAnalysis.Grid

open HeegaardFloer GridConcordance Module
open scoped Manifold

variable {G : Type} (C : GridConcordance.FilteredComplex) (e : C.Generator ≃ G)
  {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {M : G → ℤ} {A : G → Fin 1 → ℚ}
  {κ : ℚ} (hM : ∀ x, M (e x) = C.maslov x) (hA : ∀ x, A (e x) 0 = (C.level x : ℚ) + κ)
  (hδ : ∀ x y, δ (Finsupp.single (e x) 1) (e y) =
    if C.level x = C.level y then C.d (Finsupp.single x 1) y else 0)

include hA in
/-- A chain of bidegree `(k, s + κ)`, carried to the filtered complex, lives at the level `s`. -/
private theorem level_of_mem_bigradedPiece {k s : ℤ} {v : G →₀ ZMod 2}
    (hv : v ∈ bigradedPiece M A k fun _ => (s : ℚ) + κ) {x : C.Generator} (hx : v (e x) ≠ 0) :
    C.level x = s := by
  have h : A (e x) = fun _ => (s : ℚ) + κ :=
    ((Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hx)).2
  exact_mod_cast add_right_cancel ((hA x).symm.trans (congrFun h 0))

include hδ in
/-- On chains supported at the level `s` the bigraded differential is the part at the level `s`
of the differential. -/
private theorem apply_domLCongr {s : ℤ} {w : C.Generator →₀ ZMod 2}
    (hw : ∀ x, w x ≠ 0 → C.level x = s) (y : C.Generator) :
    δ (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e w) (e y) =
      if C.level y = s then C.d w y else 0 := by
  classical
  have hw' : w ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | C.level x = s} :=
    (Finsupp.mem_supported _ _).2 fun x hx => hw x (Finsupp.mem_support_iff.1 hx)
  rw [Finsupp.supported_eq_span_single] at hw'
  clear hw
  induction hw' using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    rw [Finsupp.domLCongr_single, hδ]
    change C.level x = s at hx
    subst hx
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [map_add, Finsupp.add_apply, hu, hv]
    split_ifs <;> simp
  | smul c u _ hu =>
    simp only [map_smul, Finsupp.smul_apply, hu]
    split_ifs <;> simp

include hM hA hδ in
/-- The bigraded homology of the entries between generators of one level, at the grading `s + κ`, is
the homology of the associated graded complex at the level `s`. -/
theorem nonempty_gradedPieceHomology_equiv_bigradedHomology (k s : ℤ) :
    Nonempty (GradedPieceHomology C.grading C.filtration C.d k s ≃ₗ[ZMod 2]
      bigradedHomology δ M A k fun _ => (s : ℚ) + κ) := by
  classical
  let g := Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e
  have hg : ∀ w x, g w (e x) = w x := fun w x => by simp [g]
  have hgi : ∀ v x, g.symm v x = v (e x) := fun v x => by
    rw [← hg (g.symm v) x, g.apply_symm_apply]
  -- a chain at the level `s` in degree `j`
  have hpiece : ∀ j v, v ∈ bigradedPiece M A j (fun _ => (s : ℚ) + κ) →
      g.symm v ∈ C.grading j ∧ g.symm v ∈ C.filtration s := fun j v hv => by
    constructor <;> refine (Finsupp.mem_supported _ _).2 fun x hx => ?_ <;>
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hgi] at hx
    · exact (hM x).symm.trans
        ((Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hx)).1
    · exact (level_of_mem_bigradedPiece C e hA hv hx).le
  -- the part at the level `s`
  have hproj : ∀ j w, w ∈ C.grading j →
      g (w.filter fun x => C.level x = s) ∈ bigradedPiece M A j fun _ => (s : ℚ) + κ :=
      fun j w hw => by
    refine (Finsupp.mem_supported _ _).2 fun p hp => ?_
    obtain ⟨x, rfl⟩ := e.surjective p
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hg, Finsupp.filter_apply] at hp
    split_ifs at hp with h
    · refine ⟨(hM x).trans ((Finsupp.mem_supported _ _).1 hw (Finsupp.mem_support_iff.2 hp)),
        funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, hA, h]
    · exact absurd rfl hp
  have hrest : ∀ w ∈ C.filtration s,
      w - w.filter (fun x => C.level x = s) ∈ C.filtration (s - 1) := fun w hw => by
    refine (Finsupp.mem_supported _ _).2 fun x hx => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.filter_apply] at hx
    split_ifs at hx with h
    · exact absurd (sub_self _) hx
    · rw [sub_zero] at hx
      have : C.level x ≤ s := (Finsupp.mem_supported _ _).1 hw (Finsupp.mem_support_iff.2 hx)
      change C.level x ≤ s - 1
      omega
  -- the differential of the part at the level `s`
  have hkey : ∀ w ∈ C.filtration s, ∀ y, C.level y = s →
      δ (g (w.filter fun x => C.level x = s)) (e y) = C.d w y := fun w hw y hy => by
    rw [apply_domLCongr C e hδ (s := s) (fun x hx => ?_) y, if_pos hy]
    · have h := C.gradedFiltered.d_level _ _ (hrest w hw)
      rw [map_sub] at h
      by_contra hne
      have : C.level y ≤ s - 1 := (Finsupp.mem_supported _ _).1 h (Finsupp.mem_support_iff.2 (by
        rw [Finsupp.sub_apply, sub_ne_zero]
        exact Ne.symm hne))
      omega
    · rw [Finsupp.filter_apply] at hx
      split_ifs at hx with h
      exacts [h, absurd rfl hx]
  let P := bigradedPiece M A k (fun _ => (s : ℚ) + κ) ⊓ LinearMap.ker δ
  have hcyc : ∀ v ∈ P, g.symm v ∈ gradedPieceCycles C.grading C.filtration C.d k s := fun v hv => by
    obtain ⟨h1, h2⟩ := hpiece k v hv.1
    refine mem_gradedPieceCycles.2 ⟨⟨h1, h2⟩, (Finsupp.mem_supported _ _).2 fun y hy => ?_⟩
    have hle : C.level y ≤ s :=
      (Finsupp.mem_supported _ _).1 (C.gradedFiltered.d_level _ _ h2) hy
    change C.level y ≤ s - 1
    by_contra hlt
    refine Finsupp.mem_support_iff.1 hy ?_
    have h := apply_domLCongr C e hδ (s := s) (w := g.symm v)
      (fun x hx => level_of_mem_bigradedPiece C e hA hv.1 (hgi v x ▸ hx)) y
    rw [if_pos (by omega), show g (g.symm v) = v from g.apply_symm_apply v,
      show δ v = 0 from hv.2, Finsupp.zero_apply] at h
    exact h.symm
  let φ : P →ₗ[ZMod 2] GradedPieceHomology C.grading C.filtration C.d k s :=
    Submodule.mkQ _ ∘ₗ g.symm.toLinearMap.restrict hcyc
  have hsurj : Function.Surjective φ := fun q => by
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [mem_gradedPieceCycles] at hw
    have hker : δ (g (w.filter fun x => C.level x = s)) = 0 := Finsupp.ext fun p => by
      obtain ⟨y, rfl⟩ := e.surjective p
      by_cases hy : C.level y = s
      · rw [hkey w hw.1.2 y hy]
        by_contra hne
        have : C.level y ≤ s - 1 :=
          (Finsupp.mem_supported _ _).1 hw.2 (Finsupp.mem_support_iff.2 hne)
        omega
      · rw [apply_domLCongr C e hδ (s := s) (fun x hx => ?_) y, if_neg hy]
        · rfl
        · rw [Finsupp.filter_apply] at hx
          split_ifs at hx with h
          exacts [h, absurd rfl hx]
    refine ⟨⟨g (w.filter fun x => C.level x = s), hproj k w hw.1.1, hker⟩,
      (Submodule.Quotient.eq _).2 ?_⟩
    change g.symm (g _) - w ∈ gradedPieceBoundaries C.grading C.filtration C.d k s
    rw [g.symm_apply_apply, ← neg_sub]
    refine neg_mem (Submodule.mem_sup_right ⟨sub_mem hw.1.1 ?_, hrest w hw.1.2⟩)
    simpa using (hpiece k _ (hproj k w hw.1.1)).1
  have hker : LinearMap.ker φ =
      ((bigradedPiece M A (k + 1) fun _ => (s : ℚ) + κ).map δ).comap P.subtype := by
    ext ⟨v, hv⟩
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    change g.symm v ∈ gradedPieceBoundaries C.grading C.filtration C.d k s ↔ _
    constructor
    · intro h
      obtain ⟨_, ⟨u, ⟨huG, huF⟩, rfl⟩, l, ⟨-, hlF⟩, hul⟩ := Submodule.mem_sup.1 h
      refine ⟨g (u.filter fun x => C.level x = s), hproj _ u huG, Finsupp.ext fun p => ?_⟩
      obtain ⟨y, rfl⟩ := e.surjective p
      change δ (g (u.filter fun x => C.level x = s)) (e y) = v (e y)
      by_cases hy : C.level y = s
      · rw [hkey u huF y hy, ← hgi v y, ← hul, Finsupp.add_apply, left_eq_add]
        by_contra hne
        have : C.level y ≤ s - 1 :=
          (Finsupp.mem_supported _ _).1 hlF (Finsupp.mem_support_iff.2 hne)
        omega
      · rw [apply_domLCongr C e hδ (s := s) (fun x hx => ?_) y, if_neg hy]
        · by_contra hne
          exact hy (level_of_mem_bigradedPiece C e hA hv.1 (Ne.symm hne))
        · rw [Finsupp.filter_apply] at hx
          split_ifs at hx with h
          exacts [h, absurd rfl hx]
    · rintro ⟨u, hu, huv⟩
      obtain ⟨huG, huF⟩ := hpiece _ u hu
      have hd : g.symm v - C.d (g.symm u) ∈ C.grading k ⊓ C.filtration (s - 1) := by
        refine ⟨sub_mem (hpiece k v hv.1).1
          (by simpa using C.gradedFiltered.d_grade _ _ huG),
          (Finsupp.mem_supported _ _).2 fun y hy => ?_⟩
        have hle : C.level y ≤ s := (Finsupp.mem_supported _ _).1
          (sub_mem (hpiece k v hv.1).2 (C.gradedFiltered.d_level _ _ huF)) hy
        change C.level y ≤ s - 1
        by_contra hlt
        refine Finsupp.mem_support_iff.1 hy ?_
        have h := apply_domLCongr C e hδ (s := s) (w := g.symm u)
          (fun x hx => level_of_mem_bigradedPiece C e hA hu (hgi u x ▸ hx)) y
        rw [if_pos (by omega), show g (g.symm u) = u from g.apply_symm_apply u,
          show δ u = v from huv] at h
        rw [Finsupp.sub_apply, hgi, h, sub_self]
      have h := Submodule.add_mem_sup (S := (C.grading (k + 1) ⊓ C.filtration s).map C.d)
        ⟨g.symm u, ⟨huG, huF⟩, rfl⟩ hd
      rwa [add_sub_cancel] at h
  exact ⟨(φ.quotKerEquivOfSurjective hsurj).symm.trans (Submodule.quotEquivOfEq _ _ hker)⟩

include hM hA hδ in
/-- The totals of the bigraded homology at the gradings `s + κ`. -/
theorem finsum_finrank_bigradedHomology (s : ℤ) :
    ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k fun _ => (s : ℚ) + κ) = levelRank C s :=
  finsum_congr fun k =>
    (nonempty_gradedPieceHomology_equiv_bigradedHomology C e hM hA hδ k s).some.finrank_eq.symm

include hA in
/-- Off the translate by `κ` of the integers the bigraded homology vanishes. -/
theorem subsingleton_bigradedHomology {t : Fin 1 → ℚ} (ht : ∀ s : ℤ, t 0 ≠ (s : ℚ) + κ) (k : ℤ) :
    Subsingleton (bigradedHomology δ M A k t) := by
  have h0 : bigradedPiece M A k t = ⊥ := by
    rw [bigradedPiece, Set.eq_empty_of_forall_notMem (s := {x | M x = k ∧ A x = t}) fun p hp => ?_,
      Finsupp.supported_empty]
    obtain ⟨x, rfl⟩ := e.surjective p
    exact ht _ ((congrFun hp.2 0).symm.trans (hA x))
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)
  have hv : (v : G →₀ ZMod 2) = 0 :=
    (Submodule.mem_bot _).1 (h0.le v.2.1)
  rw [show v = 0 from Subtype.ext hv]
  exact zero_mem _

include hA in
/-- Off the translate by `κ` of the integers the totals vanish. -/
theorem finsum_finrank_bigradedHomology_eq_zero {t : Fin 1 → ℚ} (ht : ∀ s : ℤ, t 0 ≠ (s : ℚ) + κ) :
    ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k t) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  have := subsingleton_bigradedHomology C e (δ := δ) (M := M) hA ht k
  exact finrank_zero_of_subsingleton

omit hA

include hM hδ in
/-- The normalisation by symmetry of a knot with one pair of basepoints says that the totals of
the filtered complex at the levels `s` and `-s` agree, if the levels are the Alexander gradings. -/
theorem finsum_finrank_bigradedHomology_eq_reflection_iff
    (hA : ∀ x, A (e x) 0 = (C.level x : ℚ)) :
    (∀ t : Fin 1 → ℚ, ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k t) =
        ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k
          (alexanderReflection (id : Fin 1 → Fin 1) t))) ↔
      ∀ s : ℤ, levelRank C (-s) = levelRank C s := by
  have hA' : ∀ x, A (e x) 0 = (C.level x : ℚ) + 0 := fun x => by rw [hA, add_zero]
  have hrank : ∀ s : ℤ, ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k fun _ => (s : ℚ)) =
      levelRank C s := fun s => by
    rw [← finsum_finrank_bigradedHomology C e hM hA' hδ s]
    rw [show (fun _ : Fin 1 => (s : ℚ) + 0) = fun _ => (s : ℚ) from funext fun _ => add_zero _]
  have hneg : ∀ s : ℤ, alexanderReflection (id : Fin 1 → Fin 1) (fun _ => (s : ℚ)) =
      fun _ => ((-s : ℤ) : ℚ) := fun s => by
    rw [alexanderReflection_id]
    push_cast
    rfl
  constructor
  · intro h s
    have h1 := h fun _ => (s : ℚ)
    rw [hneg, hrank, hrank] at h1
    exact h1.symm
  · intro h t
    by_cases ht : ∃ s : ℤ, t 0 = s
    · obtain ⟨s, hs⟩ := ht
      obtain rfl : t = fun _ => (s : ℚ) := funext fun j => by rw [Subsingleton.elim j 0, hs]
      rw [hneg, hrank, hrank, h]
    · push Not at ht
      rw [finsum_finrank_bigradedHomology_eq_zero C e hA' (by simpa using ht),
        finsum_finrank_bigradedHomology_eq_zero C e hA' fun s hs => ?_]
      rw [alexanderReflection_id, add_zero] at hs
      exact ht (-s) (by push_cast; linarith)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

include hM hA hδ in
/-- **The offset of a symmetric Alexander grading.**  If the Alexander gradings are the levels
plus a constant `κ` and are normalised by symmetry, and the tilde complex of a diagram of a knot
with `m + 1` columns is a shift by `(μ, ν)` of `C ⊗ W^m`, then `κ = ν`, so the gradings are
integers, and the grid `τ`-invariant is the least level of `C` raised by `κ`. -/
theorem eq_offset_and_isHatTau_iff_of_symmetric {m : ℕ} {G' : Grid.Diagram (m + 1)}
    (hG : G'.Presents K) {μ ν : ℤ}
    (hequiv : (tildeComplex G').Equivalent (shiftComplex (C.tensor (wPower m)) μ ν))
    (hsym : ∀ t : Fin 1 → ℚ, ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k t) =
        ∑ᶠ k : ℤ, finrank (ZMod 2) (bigradedHomology δ M A k
          (alexanderReflection (id : Fin 1 → Fin 1) t))) (t : ℤ) :
    κ = ν ∧ (G'.IsHatTau t ↔
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} (t - ν)) := by
  refine ⟨?_, isHatTau_iff_of_tildeComplex hG hequiv t⟩
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h₀
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀ hequiv
  -- the support of `C` is symmetric about `-ν`
  have hmem : ∀ s : ℤ, s ∈ levelSupport C ↔ -s - 2 * ν ∈ levelSupport C := fun s => by
    have h := mem_levelSupport_neg_of_isHatKnotComplex h₀ (s + ν)
    rw [levelSupport_eq_of_equivalent e₀, mem_levelSupport_shiftComplex,
      mem_levelSupport_shiftComplex, add_sub_cancel_right] at h
    rwa [show -(s + ν) - ν = -s - 2 * ν by ring] at h
  -- and about `-κ`
  have hrefl : ∀ s ∈ levelSupport C, ∃ s' ∈ levelSupport C, (s' : ℚ) = -s - 2 * κ := by
    intro s hs
    have h1 : levelRank C s ≠ 0 := levelRank_ne_zero_of_mem_levelSupport C hs
    rw [← finsum_finrank_bigradedHomology C e hM hA hδ s, hsym, alexanderReflection_id] at h1
    by_contra hne
    refine h1 (finsum_finrank_bigradedHomology_eq_zero C e hA fun s' hs' => ?_)
    refine hne ⟨s', support_levelRank_subset C ?_, by linarith⟩
    rw [Function.mem_support, ← finsum_finrank_bigradedHomology C e hM hA hδ s']
    rw [hs'] at h1
    exact h1
  have hne : (levelSupport C).Nonempty := by
    obtain ⟨a, ha⟩ := levelSupport_nonempty C₀ hc hdc hnc
    rw [levelSupport_eq_of_equivalent e₀, mem_levelSupport_shiftComplex] at ha
    exact ⟨_, ha⟩
  have hfin : (levelSupport C).Finite :=
    (Set.finite_range C.level).subset (levelSupport_subset_range C)
  obtain ⟨a, ha, hmax⟩ := hfin.exists_maximalFor id _ hne
  have hle : ∀ s ∈ levelSupport C, s ≤ a := fun s hs => (le_total s a).elim id fun h => hmax hs h
  -- both reflections send the largest level to the least
  obtain ⟨b, hb, hbκ⟩ := hrefl a ha
  obtain ⟨b', hb', hb'κ⟩ := hrefl _ ((hmem a).1 ha)
  have h1 : ((-b - 2 * ν : ℤ) : ℚ) ≤ a := Int.cast_le.2 (hle _ ((hmem b).1 hb))
  have h2 : (b' : ℚ) ≤ a := Int.cast_le.2 (hle _ hb')
  push_cast at h1 hb'κ
  linarith

end FloerAnalysis.Grid
