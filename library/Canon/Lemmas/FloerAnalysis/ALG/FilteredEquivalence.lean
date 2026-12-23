/-
Filtered chain homotopy equivalence of relatively graded complexes is an equivalence relation.
-/
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Canon.Lemmas.FloerAnalysis.ALG.Cancellation
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws

/-!
# Filtered chain homotopy equivalence of relatively graded complexes

## Main results

* `FloerAnalysis.AreFilteredHomotopyEquivalent.refl`, `.symm`, `.trans`: an equivalence relation
  between relatively graded filtered complexes.
* `FloerAnalysis.AreFilteredHomotopyEquivalent.of_generatorEquiv`: relabelling the generators.
* `FloerAnalysis.AreFilteredHomotopyEquivalent.map_levels`: the levels may be pushed forward by a
  monotone map, for example shifted.
* `FloerAnalysis.AreFilteredHomotopyEquivalent.of_cancellation`: cancelling two generators of one
  level joined by the differential.
* `FloerAnalysis.AreFilteredHomotopyEquivalent.nonempty_homologyEquiv`: the homologies are
  isomorphic.
-/

namespace FloerAnalysis

open HeegaardFloer

variable {G G' G'' Γ : Type*}

/-- A generator in the value of a composite comes from one in the value of the first map. -/
theorem exists_of_mem_support_comp {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)} {x : G} {z : G''}
    (h : z ∈ ((g ∘ₗ f) (Finsupp.single x 1)).support) :
    ∃ y ∈ (f (Finsupp.single x 1)).support, z ∈ (g (Finsupp.single y 1)).support := by
  obtain ⟨y, hy, hz⟩ := Counts.exists_of_comp_entry_ne_zero (Finsupp.mem_support_iff.1 h)
  exact ⟨y, Finsupp.mem_support_iff.2 hy, Finsupp.mem_support_iff.2 hz⟩

/-- A generator in the value of a sum of maps is in the value of one of them. -/
theorem mem_support_add {f g : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {x : G} {y : G'}
    (h : y ∈ ((f + g) (Finsupp.single x 1)).support) :
    y ∈ (f (Finsupp.single x 1)).support ∨ y ∈ (g (Finsupp.single x 1)).support := by
  classical
  rw [LinearMap.add_apply] at h
  exact Finset.mem_union.1 (Finsupp.support_add h)

variable [Preorder Γ] {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {deg : G → G → ℤ → Prop} {A : G → Γ} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
  {deg' : G' → G' → ℤ → Prop} {A' : G' → Γ}
  {d'' : (G'' →₀ ZMod 2) →ₗ[ZMod 2] (G'' →₀ ZMod 2)}
  {deg'' : G'' → G'' → ℤ → Prop} {A'' : G'' → Γ}

/-- The levels of a complex may be pushed forward by a monotone map. -/
theorem IsRelativelyGradedComplex.map_levels {Γ' : Type*} [Preorder Γ']
    (h : IsRelativelyGradedComplex d deg A) {φ : Γ → Γ'} (hφ : Monotone φ) :
    IsRelativelyGradedComplex d deg (φ ∘ A) where
  d_comp_d := h.d_comp_d
  exists_grading := h.exists_grading
  deg_of_mem_support := h.deg_of_mem_support
  level_le_of_mem_support x y hy := hφ (h.level_le_of_mem_support x y hy)
  exists_level_le := h.exists_level_le.imp' φ fun _ hs x => hφ (hs x)

namespace AreFilteredHomotopyEquivalent

/-- Every relatively graded filtered complex is equivalent to itself. -/
theorem refl (h : IsRelativelyGradedComplex d deg A) :
    AreFilteredHomotopyEquivalent d deg A d deg A := by
  classical
  refine ⟨h, h, LinearMap.id, LinearMap.id, 0, 0, Eq, fun x x' hx => ?_, fun x' x hx => ?_,
    ?_, by simp, by simp, rfl, rfl, LinearMap.ext fun v => by simp, LinearMap.ext fun v => by simp⟩
  · rw [LinearMap.id_apply, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hx
    exact ⟨hx.symm, hx ▸ le_rfl⟩
  · rw [LinearMap.id_apply, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hx
    exact ⟨hx, hx ▸ le_rfl⟩
  · rintro x _ y _ m rfl rfl
    exact Iff.rfl

/-- The relation is symmetric. -/
theorem symm (e : AreFilteredHomotopyEquivalent d deg A d' deg' A') :
    AreFilteredHomotopyEquivalent d' deg' A' d deg A := by
  obtain ⟨h1, h2, f, g, h, h', R, hf, hg, hR, hh, hh', fd, gd, r, r'⟩ := e
  exact ⟨h2, h1, g, f, h', h, fun x' x => R x x', hg, hf,
    fun x x' y y' m hx hy => (hR x' x y' y m hx hy).symm, hh', hh, gd, fd, r', r⟩

/-- The relation is transitive. -/
theorem trans (e : AreFilteredHomotopyEquivalent d deg A d' deg' A')
    (e' : AreFilteredHomotopyEquivalent d' deg' A' d'' deg'' A'') :
    AreFilteredHomotopyEquivalent d deg A d'' deg'' A'' := by
  obtain ⟨h1, -, f, g, h, h', R, hf, hg, hR, hh, hh', fd, gd, r, r'⟩ := e
  obtain ⟨-, h3, p, q, k, k', S, hp, hq, hS, hk, hk', pd, qd, s, s'⟩ := e'
  refine ⟨h1, h3, p ∘ₗ f, g ∘ₗ q, h + g ∘ₗ k ∘ₗ f, k' + p ∘ₗ h' ∘ₗ q,
    fun x z => ∃ y, R x y ∧ S y z, fun x z hz => ?_, fun z x hx => ?_, ?_, fun x y hy => ?_,
    fun z w hw => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hzy⟩ := exists_of_mem_support_comp hz
    exact ⟨⟨y, (hf x y hy).1, (hp y z hzy).1⟩, (hp y z hzy).2.trans (hf x y hy).2⟩
  · obtain ⟨y, hy, hxy⟩ := exists_of_mem_support_comp hx
    exact ⟨⟨y, (hg y x hxy).1, (hq z y hy).1⟩, (hg y x hxy).2.trans (hq z y hy).2⟩
  · rintro x z y w m ⟨x', hx, hx'⟩ ⟨y', hy, hy'⟩
    exact (hR x x' y y' m hx hy).trans (hS x' z y' w m hx' hy')
  · rcases mem_support_add hy with hy | hy
    · exact hh x y hy
    · obtain ⟨y', hy', hyy'⟩ := exists_of_mem_support_comp hy
      obtain ⟨x', hx', hxy'⟩ := exists_of_mem_support_comp hy'
      obtain ⟨hdeg, hle⟩ := hk x' y' hxy'
      exact ⟨(hR y y' x x' 1 (hg y' y hyy').1 (hf x x' hx').1).2 hdeg,
        ((hg y' y hyy').2.trans hle).trans (hf x x' hx').2⟩
  · rcases mem_support_add hw with hw | hw
    · exact hk' z w hw
    · obtain ⟨w', hw', hww'⟩ := exists_of_mem_support_comp hw
      obtain ⟨z', hz', hzw'⟩ := exists_of_mem_support_comp hw'
      obtain ⟨hdeg, hle⟩ := hh' z' w' hzw'
      exact ⟨(hS w' w z' z 1 (hp w' w hww').1 (hq z z' hz').1).1 hdeg,
        ((hp w' w hww').2.trans hle).trans (hq z z' hz').2⟩
  · rw [LinearMap.comp_assoc, fd, ← LinearMap.comp_assoc, pd, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, qd, ← LinearMap.comp_assoc, gd, LinearMap.comp_assoc]
  · refine LinearMap.ext fun a => ?_
    have hr := LinearMap.congr_fun r a
    have hs := congrArg g (LinearMap.congr_fun s (f a))
    have hfa := LinearMap.congr_fun fd a
    have hgk := LinearMap.congr_fun gd (k (f a))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub] at hr hs hfa hgk ⊢
    rw [← hfa, hgk] at hs
    calc _ = (d (h a) + h (d a)) + (d (g (k (f a))) + g (k (f (d a)))) := by abel
      _ = (g (f a) - a) + (g (q (p (f a))) - g (f a)) := by rw [hr, hs]
      _ = _ := by abel
  · refine LinearMap.ext fun c => ?_
    have hr := congrArg p (LinearMap.congr_fun r' (q c))
    have hs := LinearMap.congr_fun s' c
    have hqc := LinearMap.congr_fun qd c
    have hpk := LinearMap.congr_fun pd (h' (q c))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub] at hr hs hqc hpk ⊢
    rw [← hqc, hpk] at hr
    calc _ = (d'' (k' c) + k' (d'' c)) + (d'' (p (h' (q c))) + p (h' (q (d'' c)))) := by abel
      _ = (p (q c) - c) + (p (f (g (q c))) - p (q c)) := by rw [hr, hs]
      _ = _ := by abel

/-- A bijection of the generators that carries the differential, the relative grading and the
levels of one complex to those of the other gives an equivalence. -/
theorem of_generatorEquiv (h : IsRelativelyGradedComplex d deg A)
    (h' : IsRelativelyGradedComplex d' deg' A') (σ : G ≃ G')
    (hdeg : ∀ x y m, deg x y m ↔ deg' (σ x) (σ y) m) (hA : ∀ x, A' (σ x) = A x)
    (hd : ∀ x, Finsupp.mapDomain σ (d (Finsupp.single x 1)) = d' (Finsupp.single (σ x) 1)) :
    AreFilteredHomotopyEquivalent d deg A d' deg' A' := by
  classical
  let e : (G →₀ ZMod 2) ≃ₗ[ZMod 2] (G' →₀ ZMod 2) := Finsupp.domLCongr σ
  have hs : ∀ x, e (Finsupp.single x (1 : ZMod 2)) = Finsupp.single (σ x) 1 :=
    fun x => Finsupp.domLCongr_single σ x 1
  have hs' : ∀ y, e.symm (Finsupp.single y (1 : ZMod 2)) = Finsupp.single (σ.symm y) 1 :=
    fun y => by rw [LinearEquiv.symm_apply_eq, hs, σ.apply_symm_apply]
  have hed : ∀ v, e (d v) = d' (e v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [map_add, hv, hw]
    | single x a =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, hs, ← hd,
        Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  refine ⟨h, h', e.toLinearMap, e.symm.toLinearMap, 0, 0, fun x x' => σ x = x',
    fun x x' hx => ?_, fun x' x hx => ?_, ?_, by simp, by simp, LinearMap.ext hed,
    LinearMap.ext fun v => e.injective ?_, ?_, ?_⟩
  · rw [LinearEquiv.coe_coe, hs, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hx
    exact ⟨hx.symm, hx ▸ (hA x).le⟩
  · rw [LinearEquiv.coe_coe, hs', Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hx
    subst hx
    refine ⟨σ.apply_symm_apply x', ?_⟩
    rw [← hA, σ.apply_symm_apply]
  · rintro x _ y _ m rfl rfl
    exact hdeg x y m
  · simp [hed]
  · exact LinearMap.ext fun v => by simp
  · exact LinearMap.ext fun v => by simp

/-- The levels may be pushed forward by a monotone map; a shift of levels is the case of a
translation. -/
theorem map_levels {Γ' : Type*} [Preorder Γ']
    (e : AreFilteredHomotopyEquivalent d deg A d' deg' A') {φ : Γ → Γ'} (hφ : Monotone φ) :
    AreFilteredHomotopyEquivalent d deg (φ ∘ A) d' deg' (φ ∘ A') := by
  obtain ⟨h1, h2, f, g, h, h', R, hf, hg, hR, hh, hh', rest⟩ := e
  exact ⟨h1.map_levels hφ, h2.map_levels hφ, f, g, h, h', R,
    fun x x' hx => ⟨(hf x x' hx).1, hφ (hf x x' hx).2⟩,
    fun x' x hx => ⟨(hg x' x hx).1, hφ (hg x' x hx).2⟩, hR,
    fun x y hy => ⟨(hh x y hy).1, hφ (hh x y hy).2⟩,
    fun x y hy => ⟨(hh' x y hy).1, hφ (hh' x y hy).2⟩, rest⟩

open Cancellation in
/-- Two generators `x`, `y` with `y` in the differential of `x` and `y` not of lower level cancel:
the complex is equivalent to the one on the other generators. -/
theorem of_cancellation (h : IsRelativelyGradedComplex d deg A) {x y : G} (hxy : x ≠ y)
    (hx : d (Finsupp.single x 1) y = 1) (hA : A x ≤ A y) :
    AreFilteredHomotopyEquivalent d deg A (reduced d x y)
      (fun z w m => deg (z : G) w m) (fun z : Rest x y => A z) := by
  have hd := h.d_comp_d
  have hyx : y ∈ (d (Finsupp.single x 1)).support := by simp [hx]
  have hmod : ∀ {z : G} {w : G}, y ∈ (d (Finsupp.single z 1)).support →
      w ∈ (d (Finsupp.single x 1)).support → deg z w 1 ∧ A w ≤ A z := by
    intro z w hz hw
    refine ⟨?_, ((h.level_le_of_mem_support x w hw).trans hA).trans
      (h.level_le_of_mem_support z y hz)⟩
    have h1 := h.deg_add z y x 1 (-1) (h.deg_of_mem_support z y hz)
      (h.deg_symm x y 1 (h.deg_of_mem_support x y hyx))
    simpa using h.deg_add z x w (1 + -1) 1 h1 (h.deg_of_mem_support x w hw)
  refine ⟨h, ⟨reduced_comp_reduced hd hxy hx, exists_grading_of_laws (fun z => h.deg_self z)
    (fun z w => h.deg_symm z w) (fun z w v => h.deg_add z w v), fun z w hw => ?_,
    fun z w hw => ?_, h.exists_level_le.imp fun _ hs z => hs z⟩,
    proj d x y, incl d x y, homotopy x y, 0, fun z w => deg z w 0, fun z w hw => ?_,
    fun w z hz => ?_, ?_, fun z w hw => ?_, by simp, proj_comp hd hxy hx, incl_comp hd hxy hx,
    incl_comp_proj hd hxy hx, ?_⟩
  · rcases mem_support_reduced hx hw with hw | ⟨hz, hw⟩
    · exact h.deg_of_mem_support _ _ hw
    · exact (hmod hz hw).1
  · rcases mem_support_reduced hx hw with hw | ⟨hz, hw⟩
    · exact h.level_le_of_mem_support _ _ hw
    · exact (hmod hz hw).2
  · rcases mem_support_proj hw with hwz | ⟨rfl, hw⟩
    · dsimp only
      rw [hwz]
      exact ⟨h.deg_self z, le_rfl⟩
    · refine ⟨?_, (h.level_le_of_mem_support x w hw).trans hA⟩
      simpa using h.deg_add z x w (-1) 1
        (h.deg_symm x z 1 (h.deg_of_mem_support x z hyx)) (h.deg_of_mem_support x w hw)
  · rcases mem_support_incl hz with hzw | ⟨rfl, hw⟩
    · dsimp only
      rw [hzw]
      exact ⟨h.deg_self _, le_rfl⟩
    · refine ⟨?_, hA.trans (h.level_le_of_mem_support _ y hw)⟩
      simpa using h.deg_add z y w 1 (-1) (h.deg_of_mem_support z y hyx)
        (h.deg_symm w y 1 (h.deg_of_mem_support w y hw))
  · intro z z' w w' m hz hw
    constructor
    · intro hm
      simpa using h.deg_add (z' : G) z w' (-0) m (h.deg_symm z z' 0 hz)
        (by simpa using h.deg_add z w w' m 0 hm hw)
    · intro hm
      simpa using h.deg_add z z' w 0 m hz
        (by simpa using h.deg_add (z' : G) w' w m (-0) hm (h.deg_symm w w' 0 hw))
  · obtain ⟨rfl, rfl⟩ := mem_support_homotopy hw
    exact ⟨h.deg_of_mem_support w z hyx, hA⟩
  · exact LinearMap.ext fun v => by simp [proj_comp_incl hxy]

/-- Equivalent complexes have isomorphic homology. -/
theorem nonempty_homologyEquiv (e : AreFilteredHomotopyEquivalent d deg A d' deg' A') :
    Nonempty (differentialHomology d ≃ₗ[ZMod 2] differentialHomology d') := by
  obtain ⟨-, -, f, g, h, h', R, -, -, -, -, -, fd, gd, r, r'⟩ := e
  exact ⟨homologyEquivOfHomotopic f g fd gd h h' r r'⟩

end AreFilteredHomotopyEquivalent

end FloerAnalysis
