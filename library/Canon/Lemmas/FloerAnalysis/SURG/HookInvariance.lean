/-
Filtered equivalent knot complexes have isomorphic hooks.
-/
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Lemmas.FloerAnalysis.ALG.LevelPieces
import Canon.Lemmas.FloerAnalysis.ALG.Staircase
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence

/-!
# The hooks depend on the filtered homotopy type alone

A map of free modules over `F₂[U]` gives a map of full complexes.  If it does not raise the
Alexander levels, with those of the target lowered by a number `b`, it raises neither level of
the plane when the second level of the target is lowered by `⌊b⌋`, the levels being integers.  So a
filtered equivalence up to a shift gives an equivalence of every subquotient on a convex set of
levels: the hook of `s` goes to the hook of `s + ⌊b⌋`.

## Main definition

* `FloerAnalysis.Surgery.infinityMap f`: the map of full complexes that `f` induces.

## Main results

* `FloerAnalysis.Surgery.nonempty_hatSurgeryHomology_equiv_of_equivalent`,
  `FloerAnalysis.Surgery.regionRank_max_eq_of_equivalent`.
* `FloerAnalysis.DoublyPointed.AreRelativelyEquivalent.exists_hatSurgeryHomology_equiv`: equivalent
  minus complexes of diagrams have the same hooks up to one shift of the labels.
-/

open HeegaardFloer KnotFloer Finsupp Module

noncomputable section

namespace FloerAnalysis.Surgery

variable {G G' G'' : Type*}

/-- The map of full complexes induced by a map of free modules over `F₂[U]`: when `f` sends `x`
to a sum of terms `U ^ k · y`, it sends `[x, a]` to the sum of the `[y, a - k]`. -/
def infinityMap (f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun p => toInfinity p.2 (f (single p.1 1))

variable (f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2)))
  (g : (G' →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G'' →₀ MvPolynomial (Fin 1) (ZMod 2)))

/-- The value at a basis element. -/
theorem infinityMap_single (p : G × ℤ) :
    infinityMap f (single p 1) = toInfinity p.2 (f (single p.1 1)) := by
  rw [infinityMap, linearCombination_single, one_smul]

/-- The induced endomorphism is the differential of the full complex. -/
theorem infinityMap_eq_infinityDifferential
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    infinityMap δ = infinityDifferential δ :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring ((infinityMap_single δ p).trans
    (infinityDifferential_single p).symm)

/-- The induced map is the map read at every place. -/
theorem infinityMap_toInfinity (a : ℤ) (v : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    infinityMap f (toInfinity a v) = toInfinity a (f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single y q =>
    induction q using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [toInfinity_single_monomial, ← smul_single_one _ c, map_smul, infinityMap_single,
        ← smul_single_one y (MvPolynomial.monomial m c), map_smul, toInfinity_monomial_smul]
    | add q r hq hr => simp only [single_add, map_add, hq, hr]

/-- A composite induces the composite. -/
theorem infinityMap_comp : infinityMap (g ∘ₗ f) = infinityMap g ∘ₗ infinityMap f :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by
    simp only [LinearMap.comp_apply, lsingle_apply, infinityMap_single, infinityMap_toInfinity])

/-- A sum induces the sum. -/
theorem infinityMap_add (h : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    infinityMap (f + h) = infinityMap f + infinityMap h :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.add_apply, infinityMap_single,
      map_add])

/-- A difference induces the difference. -/
theorem infinityMap_sub (h : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    infinityMap (f - h) = infinityMap f - infinityMap h :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.sub_apply, infinityMap_single,
      map_sub])

/-- The identity induces the identity. -/
theorem infinityMap_id :
    infinityMap (LinearMap.id : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
      (ZMod 2)] (G →₀ MvPolynomial (Fin 1) (ZMod 2))) = LinearMap.id :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by
    rw [LinearMap.comp_apply, lsingle_apply, infinityMap_single, LinearMap.id_apply,
      show (1 : MvPolynomial (Fin 1) (ZMod 2)) = MvPolynomial.monomial 0 1 from rfl,
      toInfinity_single_monomial]
    simp)

variable {f} {A : G → ℤ} {A' : G' → ℤ} {b b' : Fin 1 → ℚ}

/-- A map that carries the Alexander levels lowered by `b` into those lowered by `b'` raises
neither level of the plane when the second is lowered by `k` resp. `k'`, provided an integer at
most `b 0 - b' 0` above another is at most `k - k'` above it. -/
theorem level_le_of_mem_support_infinityMap
    (hf : ∀ s, ∀ c ∈ alexanderLevel id (fun x => (fun _ => (A x : ℚ)) - b) s,
      f c ∈ alexanderLevel id (fun y => (fun _ => (A' y : ℚ)) - b') s)
    {k k' : ℤ} (hk : ∀ m n : ℤ, (n : ℚ) - b' 0 ≤ m - b 0 → n - k' ≤ m - k) {p : G × ℤ}
    {q : G' × ℤ} (hq : q ∈ (infinityMap f (single p 1)).support) :
    (q.2, q.2 + A' q.1 - k') ≤ (p.2, p.2 + A p.1 - k) := by
  classical
  rw [infinityMap_single, toInfinity, liftAddHom_apply] at hq
  obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hq)
  obtain ⟨m, hm, hq⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
  have := MinusLaws.mem_alexanderLevel_iff.1 (hf _ _ (single_mem_alexanderLevel p.1)) y m hm 0
  simp only [Pi.sub_apply, Subsingleton.elim (α := Fin 1) _ 0, Finset.filter_true,
    Finset.univ_unique, Finset.sum_singleton] at this
  have := hk (A p.1) (A' y - m 0) (by push_cast; linarith)
  simp only [Prod.mk_le_mk]
  omega

/-- The homology of a component on a set of levels is that of the block on the basis elements
with those levels. -/
theorem nonempty_levelComponent_equiv_projection {Γ : Type*} (lev : G × ℤ → Γ) (S : Set Γ)
    (P : Set (G × ℤ)) (h : ∀ p, lev p ∈ S ↔ p ∈ P)
    (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) :
    Nonempty (differentialHomology (levelComponent lev lev S D) ≃ₗ[ZMod 2]
      differentialHomology (projection D P P)) := by
  refine ⟨homologyEquivOfEquiv (Finsupp.domLCongr (R := ZMod 2) (Equiv.subtypeEquivRight h)) ?_⟩
  refine Counts.ext_entries fun x q => ?_
  obtain ⟨y, rfl⟩ := (Equiv.subtypeEquivRight h).surjective q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single,
    Equiv.symm_apply_apply]
  rw [levelComponent_single, projection_apply_single]
  rfl

variable {ι : Fin 1 → Fin 1 → ℚ} {gA : ℤ → AddSubgroup (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {gB : ℤ → AddSubgroup (G' →₀ MvPolynomial (Fin 1) (ZMod 2))} (C : KnotComplex G)
  (C' : KnotComplex G')

/-- **Equivalent knot complexes have the same hooks**: with the levels of the second lowered by
`b`, the hook of `s` of the first is the hook of `s + ⌊b⌋` of the second. -/
theorem nonempty_hatSurgeryHomology_equiv_of_equivalent
    (e : FilteredHomotopyEquivalent ι gA (alexanderLevel id fun x _ => (C.alexander x : ℚ))
      C.differential gB
      (alexanderLevel id fun y => (fun _ => (C'.alexander y : ℚ)) - b) C'.differential) (s : ℤ) :
    Nonempty (hatSurgeryHomology C s ≃ₗ[ZMod 2] hatSurgeryHomology C' (s + ⌊b 0⌋)) := by
  obtain ⟨hd, hd', φ, ψ, H, H', -, -, -, -, f2, g2, u2, v2, fd, gd, r, r'⟩ := e
  have h0 : (fun x : G => (fun _ : Fin 1 => (C.alexander x : ℚ))) =
      fun x => (fun _ => (C.alexander x : ℚ)) - (0 : Fin 1 → ℚ) :=
    funext fun x => (sub_zero _).symm
  rw [h0] at f2 g2 u2 hd
  set k := ⌊b 0⌋ with hk
  let L : G × ℤ → ℤ × ℤ := fun p => (p.2, p.2 + C.alexander p.1 - 0)
  let L' : G' × ℤ → ℤ × ℤ := fun p => (p.2, p.2 + C'.alexander p.1 - k)
  have same : ∀ (c : ℚ) (j : ℤ) (m n : ℤ), (n : ℚ) - c ≤ m - c → n - j ≤ m - j :=
    fun c j m n h => by
    have : (n : ℤ) ≤ m := by exact_mod_cast (sub_le_sub_iff_right c).1 h
    omega
  have hb := Int.floor_le (b 0)
  have lf : ∀ x, ∀ y ∈ (infinityMap φ (single x 1)).support, L' y ≤ L x := fun x y hy =>
    level_le_of_mem_support_infinityMap f2 (fun m n h => by
      rw [Pi.zero_apply] at h
      have : n - m ≤ k := Int.le_floor.2 (by push_cast; linarith)
      omega) hy
  have lg : ∀ x, ∀ y ∈ (infinityMap ψ (single x 1)).support, L y ≤ L' x := fun x y hy =>
    level_le_of_mem_support_infinityMap g2 (fun m n h => by
      rw [Pi.zero_apply] at h
      have : ((n + k : ℤ) : ℚ) ≤ m := by push_cast; rw [hk]; linarith
      have : n + k ≤ m := by exact_mod_cast this
      omega) hy
  have ld : ∀ x, ∀ y ∈ (infinityMap C.differential (single x 1)).support, L y ≤ L x := fun x y hy =>
    level_le_of_mem_support_infinityMap hd.d_mem_level (same _ _) hy
  have ld' : ∀ x, ∀ y ∈ (infinityMap C'.differential (single x 1)).support, L' y ≤ L' x :=
    fun x y hy => level_le_of_mem_support_infinityMap hd'.d_mem_level (same _ _) hy
  have lh : ∀ x, ∀ y ∈ (infinityMap H (single x 1)).support, L y ≤ L x := fun x y hy =>
    level_le_of_mem_support_infinityMap u2 (same _ _) hy
  have lh' : ∀ x, ∀ y ∈ (infinityMap H' (single x 1)).support, L' y ≤ L' x := fun x y hy =>
    level_le_of_mem_support_infinityMap v2 (same _ _) hy
  have := ordConnected_hookRegion s
  obtain ⟨E⟩ := nonempty_levelComponent_equiv_projection L (hookRegion s)
    (regionBasis C.alexander (hookRegion s)) (fun p => by
      simp only [L, hookRegion, regionBasis, Set.mem_ofPred_eq, sub_zero])
    (infinityDifferential C.differential)
  obtain ⟨E'⟩ := nonempty_levelComponent_equiv_projection L' (hookRegion s)
    (regionBasis C'.alexander (hookRegion (s + k))) (fun p => by
      simp only [L', hookRegion, regionBasis, Set.mem_ofPred_eq]
      omega)
    (infinityDifferential C'.differential)
  refine ⟨E.symm.trans ((homologyEquivOfHomotopic (levelComponent L L' _ (infinityMap φ))
    (levelComponent L' L _ (infinityMap ψ)) ?_ ?_ (levelComponent L L _ (infinityMap H))
    (levelComponent L' L' _ (infinityMap H')) ?_ ?_).trans E')⟩
  all_goals simp only [← infinityMap_eq_infinityDifferential]
  · rw [← levelComponent_comp ld lf, ← levelComponent_comp lf ld', ← infinityMap_comp, fd,
      infinityMap_comp]
  · rw [← levelComponent_comp ld' lg, ← levelComponent_comp lg ld, ← infinityMap_comp, gd,
      infinityMap_comp]
  · rw [← levelComponent_comp lh ld, ← levelComponent_comp ld lh, ← levelComponent_comp lf lg,
      ← levelComponent_id (A := L) (C := hookRegion s), ← levelComponent_add, ← levelComponent_sub,
      ← infinityMap_comp, ← infinityMap_comp, ← infinityMap_comp, ← infinityMap_id,
      ← infinityMap_add, ← infinityMap_sub, r]
  · rw [← levelComponent_comp lh' ld', ← levelComponent_comp ld' lh', ← levelComponent_comp lg lf,
      ← levelComponent_id (A := L') (C := hookRegion s), ← levelComponent_add,
      ← levelComponent_sub, ← infinityMap_comp, ← infinityMap_comp, ← infinityMap_comp,
      ← infinityMap_id, ← infinityMap_add, ← infinityMap_sub, r']

/-- Equivalent knot complexes have equal ranks of the hooks. -/
theorem regionRank_max_eq_of_equivalent
    (e : FilteredHomotopyEquivalent ι gA (alexanderLevel id fun x _ => (C.alexander x : ℚ))
      C.differential gB
      (alexanderLevel id fun y => (fun _ => (C'.alexander y : ℚ)) - b) C'.differential) (s : ℤ) :
    regionRank (infinityDifferential C.differential) C.alexander
        {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
      regionRank (infinityDifferential C'.differential) C'.alexander
        {p : ℤ × ℤ | max p.1 (p.2 - (s + ⌊b 0⌋)) = 0} :=
  (nonempty_hatSurgeryHomology_equiv_of_equivalent C C' e s).elim fun E => E.finrank_eq

end FloerAnalysis.Surgery

namespace FloerAnalysis.DoublyPointed

variable {P Q : DoublyPointed} {J : P.Path} {J' : Q.Path}

/-- **Equivalent diagrams have the same hooks** up to one shift of the labels. -/
theorem AreRelativelyEquivalent.exists_hatSurgeryHomology_equiv
    (h : P.AreRelativelyEquivalent J Q J') (C : KnotComplex P.D.Generator)
    (C' : KnotComplex Q.D.Generator) (hC : C.differential = P.differential J)
    (hC' : C'.differential = Q.differential J')
    (hA : P.IsRelativeGrading C.maslov fun x _ => (C.alexander x : ℚ))
    (hA' : Q.IsRelativeGrading C'.maslov fun y _ => (C'.alexander y : ℚ)) :
    ∃ k : ℤ, ∀ s, Nonempty (hatSurgeryHomology C s ≃ₗ[ZMod 2] hatSurgeryHomology C' (s + k)) := by
  obtain ⟨a, b, e⟩ := h _ _ hA _ _ hA'
  rw [← hC, ← hC'] at e
  exact ⟨⌊b 0⌋, Surgery.nonempty_hatSurgeryHomology_equiv_of_equivalent C C' e⟩

end FloerAnalysis.DoublyPointed
