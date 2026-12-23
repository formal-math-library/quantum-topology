/-
Rational Alexander gradings with symmetric homology and the grid τ-invariant.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry

/-!
# Rational levels

An Alexander grading with rational values that falls by integers along the differential filters a
complex by its integral parts.  The associated graded homology at an integral level is nonzero
exactly when the bigraded homology is nonzero at some rational grading with that integral part.
So if the bigraded homology is symmetric about zero, the largest and the least level in the
support are `⌊a⌋` and `⌊-a⌋` for one `a`, and comparison with the symmetric support of the hat
complex of a knot leaves no shift: the grading was integral to start with.

## Main results

* `FloerAnalysis.Grid.mem_levelSupport_iff_bigraded`.
* `FloerAnalysis.Grid.isHatTau_iff_of_tildeComplex_rational`.
-/

namespace FloerAnalysis.Grid

open _root_.Grid HeegaardFloer GridConcordance Module
open scoped Manifold

section Floor

variable {C : GridConcordance.FilteredComplex} {A : C.Generator → ℚ}
  {δ : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2)}
  (hA : ∀ x, C.level x = ⌊A x⌋)
  (hint : ∀ x y, C.d (Finsupp.single x 1) y ≠ 0 → ∃ n : ℤ, A x - A y = n)
  (hδ : ∀ x y, δ (Finsupp.single x 1) y = if A x = A y then C.d (Finsupp.single x 1) y else 0)

include hA hint hδ in
/-- At the grading `s` the bigraded differential of the part at `s` of a chain of level at most
`⌊s⌋` is the differential. -/
private theorem apply_filter {s : ℚ} {w : C.Generator →₀ ZMod 2}
    (hw : w ∈ C.filtration ⌊s⌋) {y : C.Generator} (hy : A y = s) :
    δ (w.filter fun x => A x = s) y = C.d w y := by
  classical
  rw [GridConcordance.FilteredComplex.filtration, Finsupp.supported_eq_span_single] at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    change C.level x ≤ ⌊s⌋ at hx
    dsimp only
    by_cases hxs : A x = s
    · rw [Finsupp.filter_single_of_pos (fun x => A x = s) hxs, hδ, if_pos (hxs.trans hy.symm)]
    · rw [Finsupp.filter_single_of_neg (fun x => A x = s) hxs, map_zero, Finsupp.zero_apply]
      by_contra hne
      obtain ⟨n, hn⟩ := hint x y (Ne.symm hne)
      have hle := C.level_le_of_mem_support x y (Finsupp.mem_support_iff.2 (Ne.symm hne))
      rw [hA] at hx hle
      rw [hA, hy] at hle
      have hn0 : n = 0 := by
        have h1 : ⌊A x⌋ = ⌊s⌋ + n := by
          rw [show A x = s + n by linarith, Int.floor_add_intCast]
        omega
      exact hxs (by rw [hn0, Int.cast_zero, hy] at hn; linarith)
  | zero =>
    rw [show (0 : C.Generator →₀ ZMod 2).filter (fun x => A x = s) = 0 from by
      ext; simp [Finsupp.filter_apply]]
    simp
  | add u v _ _ hu hv =>
    rw [Finsupp.filter_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hu, hv]
  | smul c u _ hu =>
    rw [Finsupp.filter_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hu]

include hδ in
/-- The bigraded differential keeps the grading. -/
private theorem apply_eq_zero_of_ne {s : ℚ} {v : C.Generator →₀ ZMod 2}
    (hv : ∀ x, v x ≠ 0 → A x = s) {y : C.Generator} (hy : A y ≠ s) : δ v y = 0 := by
  classical
  have hv' : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x = s} :=
    (Finsupp.mem_supported _ _).2 fun x hx => hv x (Finsupp.mem_support_iff.1 hx)
  rw [Finsupp.supported_eq_span_single] at hv'
  clear hv
  induction hv' using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    rw [hδ, if_neg]
    exact fun h => hy (h.symm.trans hx)
  | zero => simp
  | add u v _ _ hu hv => simp [map_add, hu, hv]
  | smul c u _ hu => simp [map_smul, hu]

/-- A coefficient of a boundary comes from an entry at a generator in the chain. -/
private theorem exists_entry_ne_zero {v : C.Generator →₀ ZMod 2} {y : C.Generator}
    (h : C.d v y ≠ 0) : ∃ x, v x ≠ 0 ∧ C.d (Finsupp.single x 1) y ≠ 0 := by
  by_contra hall
  push Not at hall
  refine h ?_
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply,
    hall x (Finsupp.mem_support_iff.1 hx), smul_zero]

include hA hint hδ in
/-- The level support of the filtration by the integral parts: the integral parts of the gradings
at which the bigraded homology is not zero. -/
theorem mem_levelSupport_iff_bigraded (k : ℤ) :
    k ∈ levelSupport C ↔ ∃ s : ℚ, ⌊s⌋ = k ∧ ∃ e : ℤ,
      Nontrivial (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s) := by
  classical
  have hpiece : ∀ (j : ℤ) (s : ℚ) (v : C.Generator →₀ ZMod 2),
      v ∈ bigradedPiece C.maslov (fun x (_ : Fin 1) => A x) j (fun _ => s) ↔
        ∀ x, v x ≠ 0 → C.maslov x = j ∧ A x = s := fun j s v => by
    refine (Finsupp.mem_supported _ v).trans (forall_congr' fun x => ?_)
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    refine imp_congr_right fun _ => and_congr Iff.rfl ?_
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  have hfilter : ∀ (j : ℤ) (s : ℚ) (w : C.Generator →₀ ZMod 2), w ∈ C.grading j →
      w.filter (fun x => A x = s) ∈
        bigradedPiece C.maslov (fun x (_ : Fin 1) => A x) j (fun _ => s) := fun j s w hw => by
    refine (hpiece j s _).2 fun x hx => ?_
    rw [Finsupp.filter_apply] at hx
    split_ifs at hx with h
    · exact ⟨(Finsupp.mem_supported _ _).1 hw (Finsupp.mem_support_iff.2 hx), h⟩
    · exact absurd rfl hx
  have hmem : ∀ (j : ℤ) (s : ℚ) (v : C.Generator →₀ ZMod 2),
      v ∈ bigradedPiece C.maslov (fun x (_ : Fin 1) => A x) j (fun _ => s) →
        v ∈ C.grading j ∧ v ∈ C.filtration ⌊s⌋ ∧ v.filter (fun x => A x = s) = v :=
    fun j s v hv => by
    refine ⟨(Finsupp.mem_supported _ _).2 fun x hx =>
        ((hpiece j s v).1 hv x (Finsupp.mem_support_iff.1 hx)).1,
      (Finsupp.mem_supported _ _).2 fun x hx => ?_, Finsupp.ext fun x => ?_⟩
    · change C.level x ≤ ⌊s⌋
      rw [hA, ((hpiece j s v).1 hv x (Finsupp.mem_support_iff.1 hx)).2]
    · rw [Finsupp.filter_apply]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h ((hpiece j s v).1 hv x (Ne.symm hne)).2
  -- at a grading `s` the coefficients of a chain below the level `⌊s⌋` vanish
  have hzero : ∀ {s : ℚ} {v : C.Generator →₀ ZMod 2} {y : C.Generator},
      v ∈ C.filtration (⌊s⌋ - 1) → A y = s → v y = 0 := fun {s v y} hv hy => by
    by_contra hne
    have : C.level y ≤ ⌊s⌋ - 1 :=
      (Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hne)
    rw [hA, hy] at this
    omega
  constructor
  · rintro ⟨e, he⟩
    by_contra hne
    push Not at hne
    refine (@not_nontrivial_iff_subsingleton _).2 (Submodule.Quotient.subsingleton_iff.2
      (eq_top_iff.2 fun w _ => ?_)) he
    obtain ⟨w, hw⟩ := w
    change w ∈ gradedPieceBoundaries C.grading C.filtration C.d e k
    rw [mem_gradedPieceCycles] at hw
    let S : Finset ℚ := (w.support.image A).filter fun s => ⌊s⌋ = k
    have hb : ∀ s ∈ S, ∃ u ∈ bigradedPiece C.maslov (fun x (_ : Fin 1) => A x) (e + 1)
        (fun _ => s), δ u = w.filter fun x => A x = s := fun s hs => by
      have hsk : ⌊s⌋ = k := (Finset.mem_filter.1 hs).2
      have hcyc : δ (w.filter fun x => A x = s) = 0 := Finsupp.ext fun y => by
        by_cases hy : A y = s
        · rw [apply_filter hA hint hδ (hsk ▸ hw.1.2) hy, Finsupp.zero_apply]
          exact hzero (hsk ▸ hw.2) hy
        · refine apply_eq_zero_of_ne hδ (fun x hx => ?_) hy
          exact ((hpiece e s _).1 (hfilter e s w hw.1.1) x hx).2
      have hsub : Subsingleton
          (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s) :=
        hne s hsk e
      have h : (⟨_, hfilter e s w hw.1.1, hcyc⟩ :
          ↥(bigradedPiece C.maslov (fun x (_ : Fin 1) => A x) e (fun _ => s) ⊓ LinearMap.ker δ)) ∈
          (((bigradedPiece C.maslov (fun x (_ : Fin 1) => A x) (e + 1) (fun _ => s)).map δ).comap
            (bigradedPiece C.maslov (fun x (_ : Fin 1) => A x) e (fun _ => s) ⊓
              LinearMap.ker δ).subtype) := (Submodule.Quotient.mk_eq_zero _).1 (hsub.elim _ _)
      exact h
    choose u hu hδu using hb
    have hkey : w - C.d (∑ s ∈ S.attach, u s s.2) ∈ C.grading e ⊓ C.filtration (k - 1) := by
      have hG : (∑ s ∈ S.attach, u s s.2) ∈ C.grading (e + 1) :=
        sum_mem fun s _ => (hmem _ _ _ (hu s s.2)).1
      have hF : (∑ s ∈ S.attach, u s s.2) ∈ C.filtration k := sum_mem fun s _ => by
        simpa [(Finset.mem_filter.1 s.2).2] using (hmem _ _ _ (hu s s.2)).2.1
      refine ⟨sub_mem hw.1.1 (by simpa using C.gradedFiltered.d_grade _ _ hG),
        (Finsupp.mem_supported _ _).2 fun y hy => ?_⟩
      have hle : C.level y ≤ k := (Finsupp.mem_supported _ _).1
        (sub_mem hw.1.2 (C.gradedFiltered.d_level _ _ hF)) hy
      change C.level y ≤ k - 1
      by_contra hlt
      refine Finsupp.mem_support_iff.1 hy ?_
      have hyk : ⌊A y⌋ = k := by rw [← hA]; omega
      have hfe : ∀ s : {s // s ∈ S}, C.d (u s s.2) y = if A y = s then w y else 0 := fun s => by
        by_cases h : A y = s
        · rw [if_pos h, ← apply_filter hA hint hδ (hmem _ _ _ (hu s s.2)).2.1 h,
            (hmem _ _ _ (hu s s.2)).2.2, hδu, Finsupp.filter_apply, if_pos h]
        · rw [if_neg h]
          by_contra hne'
          -- an entry from a generator at `s` to `y` would make the two gradings equal
          obtain ⟨x, hx, hxy⟩ := exists_entry_ne_zero hne'
          obtain ⟨n, hn⟩ := hint x y hxy
          have hxs : A x = s := ((hpiece _ _ _).1 (hu s s.2) x hx).2
          have hn0 : n = 0 := by
            have h1 : ⌊A x⌋ = ⌊A y⌋ + n := by
              rw [show A x = A y + n by linarith, Int.floor_add_intCast]
            rw [hxs, (Finset.mem_filter.1 s.2).2, hyk] at h1
            omega
          exact h (by rw [hn0, Int.cast_zero, hxs] at hn; linarith)
      rw [Finsupp.sub_apply, map_sum, Finsupp.finsetSum_apply,
        Finset.sum_congr rfl fun s _ => hfe s,
        Finset.sum_attach S (f := fun s => if A y = s then w y else 0), Finset.sum_ite_eq]
      split_ifs with hmemS
      · exact sub_self _
      · rw [sub_zero]
        by_contra hwy
        exact hmemS (Finset.mem_filter.2
          ⟨Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 hwy, rfl⟩, hyk⟩)
    have hGF : (∑ s ∈ S.attach, u s s.2) ∈ C.grading (e + 1) ⊓ C.filtration k :=
      sum_mem fun (s : {s // s ∈ S}) _ => ⟨(hmem _ _ _ (hu s s.2)).1, by
        simpa [(Finset.mem_filter.1 s.2).2] using (hmem _ _ _ (hu s s.2)).2.1⟩
    have h := Submodule.add_mem_sup (S := (C.grading (e + 1) ⊓ C.filtration k).map C.d)
      ⟨_, hGF, rfl⟩ hkey
    rwa [add_sub_cancel] at h
  · rintro ⟨s, rfl, e, he⟩
    refine ⟨e, Submodule.Quotient.nontrivial_iff.2 fun htop => ?_⟩
    refine (@not_nontrivial_iff_subsingleton _).2 (Submodule.Quotient.subsingleton_iff.2
      (eq_top_iff.2 fun v _ => ?_)) he
    obtain ⟨v, hv, hdv⟩ := v
    obtain ⟨hvG, hvF, hvv⟩ := hmem e s v hv
    have hlow : C.d v ∈ C.filtration (⌊s⌋ - 1) := by
      refine (Finsupp.mem_supported _ _).2 fun y hy => ?_
      have hle : C.level y ≤ ⌊s⌋ :=
        (Finsupp.mem_supported _ _).1 (C.gradedFiltered.d_level _ _ hvF) hy
      change C.level y ≤ ⌊s⌋ - 1
      by_contra hlt
      obtain ⟨x, hx, hxy⟩ := exists_entry_ne_zero (Finsupp.mem_support_iff.1 hy)
      obtain ⟨n, hn⟩ := hint x y hxy
      have hxs : A x = s := ((hpiece e s v).1 hv x hx).2
      have hn0 : n = 0 := by
        have h1 : ⌊A x⌋ = ⌊A y⌋ + n := by
          rw [show A x = A y + n by linarith, Int.floor_add_intCast]
        rw [hxs, ← hA y] at h1
        omega
      have hy' : A y = s := by rw [hn0, Int.cast_zero, hxs] at hn; linarith
      refine Finsupp.mem_support_iff.1 hy ?_
      rw [← apply_filter hA hint hδ hvF hy', hvv, show δ v = 0 from hdv, Finsupp.zero_apply]
    have h1 : (⟨v, mem_gradedPieceCycles.2 ⟨⟨hvG, hvF⟩, hlow⟩⟩ :
        gradedPieceCycles C.grading C.filtration C.d e ⌊s⌋) ∈
        (⊤ : Submodule (ZMod 2) _) := Submodule.mem_top
    rw [← htop] at h1
    obtain ⟨_, ⟨u, ⟨huG, huF⟩, rfl⟩, l, ⟨-, hlF⟩, hul⟩ := Submodule.mem_sup.1 h1
    have hul' : C.d u + l = v := hul
    refine ⟨u.filter fun x => A x = s, hfilter _ s u huG, Finsupp.ext fun y => ?_⟩
    change δ (u.filter fun x => A x = s) y = v y
    by_cases hy : A y = s
    · rw [apply_filter hA hint hδ huF hy, ← hul', Finsupp.add_apply, hzero hlF hy, add_zero]
    · rw [apply_eq_zero_of_ne hδ (fun x hx => ((hpiece _ s _).1 (hfilter _ s u huG) x hx).2) hy]
      by_contra hne
      exact hy ((hpiece e s v).1 hv y (Ne.symm hne)).2

/-- The total over the Maslov gradings is not zero exactly when some group is not zero. -/
theorem finsum_finrank_bigradedHomology_ne_zero_iff (s : ℚ) :
    ∑ᶠ e : ℤ, finrank (ZMod 2)
        (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s) ≠ 0 ↔
      ∃ e : ℤ, Nontrivial
        (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype C.Generator := Fintype.ofFinite _
  have hfi : ∀ e : ℤ, Module.Finite (ZMod 2)
      (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s) := fun e =>
    Module.Finite.of_surjective (R := ZMod 2)
      (Submodule.mkQ _ : ↥(bigradedPiece C.maslov (fun x (_ : Fin 1) => A x) e (fun _ => s) ⊓
        LinearMap.ker δ) →ₗ[ZMod 2]
          (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s))
      (Submodule.mkQ_surjective _)
  have hfin : (Function.support fun e : ℤ => finrank (ZMod 2)
      (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s)).Finite := by
    refine (Set.finite_range C.maslov).subset fun e he => ?_
    by_contra hne
    refine he ?_
    have : Subsingleton (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s) := by
      refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)
      have hv : (v : C.Generator →₀ ZMod 2) = 0 := Finsupp.ext fun x => by
        by_contra hx
        exact hne ⟨x, ((Finsupp.mem_supported _ _).1 v.2.1 (Finsupp.mem_support_iff.2 hx)).1⟩
      rw [show v = 0 from Subtype.ext hv]
      exact zero_mem _
    exact finrank_zero_of_subsingleton
  rw [finsum_eq_sum _ hfin, ← pos_iff_ne_zero, Finset.sum_pos_iff]
  refine exists_congr fun e => ⟨fun he => ?_, fun he => ?_⟩
  · exact Module.nontrivial_of_finrank_pos (R := ZMod 2) he.2
  · have h := finrank_pos (R := ZMod 2)
      (M := (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) e fun _ => s))
    exact ⟨hfin.mem_toFinset.2 h.ne', h⟩

include hA hint hδ in
/-- A filtration by integral parts of a symmetric rational grading is not shifted against a
complex with symmetric level support. -/
theorem eq_zero_of_symmetric_bigraded {C₀ : GridConcordance.FilteredComplex} {μ κ : ℤ}
    (e : C₀.Equivalent (shiftComplex C μ κ))
    (hC₀ : ∀ a, a ∈ levelSupport C₀ ↔ -a ∈ levelSupport C₀) (hne : (levelSupport C₀).Nonempty)
    (hT : ∀ s : ℚ, ∑ᶠ d : ℤ, finrank (ZMod 2)
        (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) d fun _ => -s) =
      ∑ᶠ d : ℤ, finrank (ZMod 2)
        (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) d fun _ => s)) :
    κ = 0 := by
  classical
  let S : Set ℚ := {s | ∃ d : ℤ,
    Nontrivial (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) d fun _ => s)}
  have hsymm : ∀ s, s ∈ S → -s ∈ S := fun s hs =>
    (finsum_finrank_bigradedHomology_ne_zero_iff (-s)).1
      ((hT s).symm ▸ (finsum_finrank_bigradedHomology_ne_zero_iff s).2 hs)
  have hmem : ∀ a, a ∈ levelSupport C₀ ↔ ∃ s ∈ S, ⌊s⌋ = a - κ := fun a => by
    rw [levelSupport_eq_of_equivalent e, mem_levelSupport_shiftComplex,
      mem_levelSupport_iff_bigraded hA hint hδ]
    exact exists_congr fun s => and_comm
  have hfin : S.Finite := by
    refine (Set.finite_range A).subset fun s ⟨d, hd⟩ => ?_
    by_contra hs
    refine (@not_nontrivial_iff_subsingleton _).2 (Submodule.Quotient.subsingleton_iff.2
      (eq_top_iff.2 fun v _ => ?_)) hd
    have hv : (v : C.Generator →₀ ZMod 2) = 0 := Finsupp.ext fun x => by
      by_contra hx
      exact hs ⟨x, congrFun
        ((Finsupp.mem_supported _ _).1 v.2.1 (Finsupp.mem_support_iff.2 hx)).2 0⟩
    rw [show v = 0 from Subtype.ext hv]
    exact zero_mem _
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨s₀, hs₀, -⟩ := (hmem a₀).1 ha₀
  obtain ⟨a, ha, hmax⟩ := hfin.exists_maximalFor id S ⟨s₀, hs₀⟩
  have hle : ∀ s ∈ S, s ≤ a := fun s hs => (le_total s a).elim id fun h => hmax hs h
  -- the largest level of `C₀` and its negative
  have htop : ⌊a⌋ + κ ∈ levelSupport C₀ := (hmem _).2 ⟨a, ha, by ring⟩
  have hbot : ⌊-a⌋ + κ ∈ levelSupport C₀ := (hmem _).2 ⟨-a, hsymm a ha, by ring⟩
  obtain ⟨s, hs, hsk⟩ := (hmem _).1 ((hC₀ _).1 htop)
  obtain ⟨s', hs', hsk'⟩ := (hmem _).1 ((hC₀ _).1 hbot)
  have h1 : ⌊-a⌋ ≤ ⌊s⌋ := Int.floor_le_floor (by linarith [hle (-s) (hsymm s hs)])
  have h2 : ⌊s'⌋ ≤ ⌊a⌋ := Int.floor_le_floor (hle s' hs')
  have h3 : ⌊a⌋ + ⌊-a⌋ ≤ 0 ∧ -1 ≤ ⌊a⌋ + ⌊-a⌋ := by
    rw [Int.floor_neg]
    have := Int.floor_le_ceil a
    have := Int.ceil_le_floor_add_one a
    omega
  omega

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

include hA hint hδ in
/-- **The grid `τ`-invariant from a complex with a rational Alexander grading normalised by
symmetry.** -/
theorem isHatTau_iff_of_tildeComplex_rational {m : ℕ} {G : Diagram (m + 1)} (hG : G.Presents K)
    {μ κ : ℤ} (e : (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d)
    (hT : ∀ s : ℚ, ∑ᶠ d : ℤ, finrank (ZMod 2)
        (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) d fun _ => -s) =
      ∑ᶠ d : ℤ, finrank (ZMod 2)
        (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) d fun _ => s))
    (t : ℤ) :
    (μ = 0 ∧ κ = 0) ∧ (G.IsHatTau t ↔
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} t) := by
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀ e
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h₀
  have hne := levelSupport_nonempty C₀ hc hdc hnc
  have hκ := eq_zero_of_symmetric_bigraded hA hint hδ e₀
    (mem_levelSupport_neg_of_isHatKnotComplex h₀) hne hT
  refine isHatTau_iff_of_tildeComplex_symmetric hG e hdeg (fun a => ?_) (fun a => ?_) t
  · have h := mem_levelSupport_neg_of_isHatKnotComplex h₀ a
    rw [levelSupport_eq_of_equivalent e₀, mem_levelSupport_shiftComplex,
      mem_levelSupport_shiftComplex, hκ, sub_zero, sub_zero] at h
    exact h
  · rw [← mem_levelSupport_iff_gridHomology h₀ hG 0, ← mem_levelSupport_iff_gridHomology h₀ hG 0]
    exact mem_levelSupport_neg_of_isHatKnotComplex h₀ a

end Floor

end FloerAnalysis.Grid
