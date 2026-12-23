/-
Colours of a core spread over the whole system.
-/
import Canon.Lemmas.CubeComplex.ExactCover.Kernel

/-!
# Spread colours

Below a subgroup `J` of the stabiliser of a core there are a subgroup `U` of finite index and,
for each orbit of hyperplanes under `J`, a subgroup between `J` and `U`, such that a core carrying
translates of two hyperplanes within reach but not near is a translate of the core by `U`. The
translates by these subgroups colour hyperplanes of the whole system invariantly under their
intersection. On a core outside the orbit under `U` the shifts move a bounded way; on a translate
by `U` they are those of a set of colours of the core.

## Main results

* `CubeComplex.ExactCover.Threshold.exists_spread`.
* `Spread.isColouring`, `dist_shift_le`, `shift_translate`.
-/

open MulAction
open scoped Pointwise Classical

universe u

namespace CubeComplex.ExactCover

variable {G V P α : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G α]

/-- The subgroups that spread the colours of a core. -/
structure Spread (X : HalfspaceSystem V P) (C : α → Set V) (K D : ℕ) (N : Subgroup G) (a : α)
    (J U : Subgroup G) (Ec : Set P → Subgroup G) : Prop where
  /-- The family. -/
  family : IsCoreFamily G X C
  /-- The threshold. -/
  threshold : Threshold X C K D N
  /-- The bound on pairwise crossing hyperplanes. -/
  dimension : ∀ s : Finset P, (s : Set P).Pairwise X.Crosses → s.card ≤ D
  /-- The small subgroup fixes the core. -/
  le_stabilizer : J ≤ stabilizer G a
  /-- It lies in the big one. -/
  le : J ≤ U
  /-- The big one is deep. -/
  le_threshold : U ≤ N
  /-- It meets the stabiliser in the small one. -/
  mem_of_fix : ∀ u ∈ U, u • a = a → u ∈ J
  /-- It identifies no more hyperplanes of the core. -/
  inj : ∀ u ∈ U, ∀ p, X.CutsSet (C a) p → X.CutsSet (C a) (u • p) → ∃ j ∈ J, j • p = u • p
  /-- The groups of the colours lie in it. -/
  colour_le : ∀ c, Ec c ≤ U
  /-- They contain the small one. -/
  le_colour : ∀ c, J ≤ Ec c
  /-- They contain what fixes their hyperplanes. -/
  stabilizer_le : ∀ q, X.CutsSet (C a) q → U ⊓ stabilizer G q ≤ Ec (orbit J q)
  /-- Their intersection has finite index. -/
  finiteIndex : (⨅ c, Ec c).FiniteIndex
  /-- Only translates of the core join two colours within reach but not near. -/
  apart : ∀ p q, X.CutsSet (C a) p → X.CutsSet (C a) q → X.NearIn (C a) (reach K D) p q →
    ¬X.NearIn (C a) K p q → ∀ e ∈ Ec (orbit J p), ∀ e' ∈ Ec (orbit J q), ∀ b,
    X.CutsSet (C b) (e • p) → X.CutsSet (C b) (e' • q) → ∃ u ∈ U, u • a = b

variable {X : HalfspaceSystem V P} {C : α → Set V} {δ K D : ℕ} {N : Subgroup G} {a : α}
  {J U : Subgroup G} {Ec : Set P → Subgroup G}

/-- Colours can be spread. -/
theorem Threshold.exists_spread (hC : IsCoreFamily G X C) (hB : Bounds X C δ K D)
    (hN : Threshold X C K D N) (hJa : J ≤ stabilizer G a) (hJN : J ≤ N)
    (hJi : J.relIndex (stabilizer G a) ≠ 0) :
    ∃ (U : Subgroup G) (Ec : Set P → Subgroup G), Spread X C K D N a J U Ec := by
  obtain ⟨U, hUf, hJU, hUN, hUa, hUinj⟩ := hN.exists_extension hC hJa hJN hJi
  obtain ⟨W, hW, -, hWc⟩ := hC.exists_finite_walls hJa hJi
  have := hW.to_subtype
  have hpair : ∀ i : W × W, ∃ E : Subgroup G, E.FiniteIndex ∧ J ≤ E ∧ E ≤ U ∧
      (∀ r, r ∈ orbit J (i.1 : P) ∨ r ∈ orbit J (i.2 : P) → U ⊓ stabilizer G r ≤ E) ∧
      ((∃ p q, p ∈ orbit J (i.1 : P) ∧ q ∈ orbit J (i.2 : P) ∧ X.CutsSet (C a) p ∧ X.CutsSet (C a) q ∧
          X.NearIn (C a) (reach K D) p q ∧ ¬X.NearIn (C a) K p q) →
        ∃ p q, p ∈ orbit J (i.1 : P) ∧ q ∈ orbit J (i.2 : P) ∧ ∀ e ∈ E, ∀ b b',
          X.CutsSet (C b) p → X.CutsSet (C b') q → e • b' = b → ∃ u ∈ U, u • a = b) := fun i => by
    by_cases h : ∃ p q, p ∈ orbit J (i.1 : P) ∧ q ∈ orbit J (i.2 : P) ∧ X.CutsSet (C a) p ∧
        X.CutsSet (C a) q ∧ X.NearIn (C a) (reach K D) p q ∧ ¬X.NearIn (C a) K p q
    swap
    · exact ⟨U, hUf, hJU, le_rfl, fun _ _ => inf_le_left, fun h' => absurd h' h⟩
    obtain ⟨p, q, hp, hq, hpc, hqc, hnear, hfar⟩ := h
    obtain ⟨E, hEf, hJE, hEU, hEs, hEp⟩ :=
      hN.exists_pair hC hB hJa hJN hJi hUf hJU hUN hUa hUinj hpc hqc hnear hfar
    refine ⟨E, hEf, hJE, hEU, fun r hr => hEs r ?_, fun _ => ⟨p, q, hp, hq, hEp⟩⟩
    rcases hr with hr | hr
    · rw [← orbit_eq_iff.2 hp] at hr
      obtain ⟨j, hj⟩ := hr
      exact ⟨j, j.2, Or.inl hj⟩
    · rw [← orbit_eq_iff.2 hq] at hr
      obtain ⟨j, hj⟩ := hr
      exact ⟨j, j.2, Or.inr hj⟩
  choose E hEf hJE hEU hEs hEp using hpair
  set Ec : Set P → Subgroup G := fun c =>
    U ⊓ ⨅ i : W × W, if orbit J (i.1 : P) = c ∨ orbit J (i.2 : P) = c then E i else U with hEc
  have hEci : ∀ c i, orbit J (i.1 : P) = c ∨ orbit J (i.2 : P) = c → Ec c ≤ E i := fun c i h =>
    inf_le_right.trans ((iInf_le _ i).trans_eq (if_pos h))
  have hfin : (U ⊓ ⨅ i, E i).FiniteIndex := by
    have := hUf
    have := Subgroup.finiteIndex_iInf hEf
    infer_instance
  refine ⟨U, Ec, hC, hN, hB.dimension, hJa, hJU, hUN, hUa, hUinj, fun c => inf_le_left,
    fun c => le_inf hJU (le_iInf fun i => ?_), fun q hq => le_inf inf_le_left (le_iInf fun i => ?_),
    Subgroup.finiteIndex_of_le (H := U ⊓ ⨅ i, E i) (le_iInf fun c =>
      le_inf inf_le_left (le_iInf fun i => ?_)),
    fun p q hp hq hnear hfar e he e' he' b hb hb' => ?_⟩
  · split_ifs
    exacts [hJE i, hJU]
  · split_ifs with h
    · refine hEs i q ?_
      rcases h with h | h
      exacts [Or.inl (h ▸ mem_orbit_self q), Or.inr (h ▸ mem_orbit_self q)]
    · exact inf_le_left
  · split_ifs
    exacts [inf_le_right.trans (iInf_le _ i), inf_le_left]
  obtain ⟨i, hi, hiW⟩ := hWc p hp
  obtain ⟨k, hk, hkW⟩ := hWc q hq
  have h1 : orbit J (i • p) = orbit J p := orbit_eq_iff.2 ⟨⟨i, hi⟩, rfl⟩
  have h2 : orbit J (k • q) = orbit J q := orbit_eq_iff.2 ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨p₀, q₀, hp₀, hq₀, hap⟩ := hEp (⟨_, hiW⟩, ⟨_, hkW⟩)
    ⟨p, q, h1.symm ▸ mem_orbit_self p, h2.symm ▸ mem_orbit_self q, hp, hq, hnear, hfar⟩
  obtain ⟨m, hm⟩ : p ∈ orbit J p₀ := by
    rw [orbit_eq_iff.2 hp₀, show ((⟨_, hiW⟩ : W) : P) = i • p from rfl, h1]
    exact mem_orbit_self p
  obtain ⟨m', hm'⟩ : q ∈ orbit J q₀ := by
    rw [orbit_eq_iff.2 hq₀, show ((⟨_, hkW⟩ : W) : P) = k • q from rfl, h2]
    exact mem_orbit_self q
  set s := e * m with hs
  set s' := e' * m' with hs'
  have hsE : s ∈ E (⟨_, hiW⟩, ⟨_, hkW⟩) :=
    mul_mem (hEci _ (⟨_, hiW⟩, ⟨_, hkW⟩) (Or.inl h1) he) (hJE _ m.2)
  have hs'E : s' ∈ E (⟨_, hiW⟩, ⟨_, hkW⟩) :=
    mul_mem (hEci _ (⟨_, hiW⟩, ⟨_, hkW⟩) (Or.inr h2) he') (hJE _ m'.2)
  have hsp : s • p₀ = e • p := by rw [hs, mul_smul, show (m : G) • p₀ = p from hm]
  have hsq : s' • q₀ = e' • q := by rw [hs', mul_smul, show (m' : G) • q₀ = q from hm']
  have c1 : X.CutsSet (C (s⁻¹ • b)) p₀ := by
    rw [← inv_smul_smul s p₀]
    exact (hsp ▸ hb).smul hC.smul_step s⁻¹ (hC.smul_mem s⁻¹ b)
  have c2 : X.CutsSet (C (s'⁻¹ • b)) q₀ := by
    rw [← inv_smul_smul s' q₀]
    exact (hsq ▸ hb').smul hC.smul_step s'⁻¹ (hC.smul_mem s'⁻¹ b)
  obtain ⟨v, hv, hva⟩ := hap (s⁻¹ * s') (mul_mem (inv_mem hsE) hs'E) _ _ c1 c2
    (by rw [mul_smul, smul_inv_smul])
  exact ⟨s * v, mul_mem (hEU _ hsE) hv, by rw [mul_smul, hva, smul_inv_smul]⟩

variable (X C a J Ec) in
/-- The colour of a translate of a hyperplane of the core by the group of its orbit. -/
noncomputable def spreadColour (M : Set (Set P)) (p : P) : Option (Set P) :=
  if h : ∃ c ∈ M, ∃ q, X.CutsSet (C a) q ∧ orbit J q = c ∧ ∃ e ∈ Ec c, e • q = p then some h.choose
  else none

namespace Spread

variable (hS : Spread X C K D N a J U Ec) {M : Set (Set P)}
include hS

/-- A translate of a hyperplane of the core by the group of its orbit has its colour. -/
theorem colour_eq {q : P} (hq : X.CutsSet (C a) q) (hM : orbit J q ∈ M) {e : G}
    (he : e ∈ Ec (orbit J q)) : spreadColour X C a J Ec M (e • q) = some (orbit J q) := by
  have h : ∃ c ∈ M, ∃ q', X.CutsSet (C a) q' ∧ orbit J q' = c ∧ ∃ e' ∈ Ec c, e' • q' = e • q :=
    ⟨_, hM, q, hq, rfl, e, he, rfl⟩
  rw [spreadColour, dif_pos h, Option.some.injEq]
  obtain ⟨-, q', hq', horb, e', he', heq⟩ := h.choose_spec
  have hu : (e'⁻¹ * e) • q = q' := by rw [mul_smul, ← heq, inv_smul_smul]
  obtain ⟨j, hj, hjq⟩ := hS.inj _ (mul_mem (inv_mem (hS.colour_le _ he')) (hS.colour_le _ he)) q hq
    (by rwa [hu])
  rw [← horb, ← hu, ← hjq]
  exact orbit_eq_iff.2 ⟨⟨j, hj⟩, rfl⟩

/-- A coloured hyperplane is such a translate. -/
theorem exists_of_ne_none {p : P} (h : spreadColour X C a J Ec M p ≠ none) :
    ∃ q, X.CutsSet (C a) q ∧ orbit J q ∈ M ∧ (∃ e ∈ Ec (orbit J q), e • q = p) ∧
      spreadColour X C a J Ec M p = some (orbit J q) := by
  by_cases hex : ∃ c ∈ M, ∃ q, X.CutsSet (C a) q ∧ orbit J q = c ∧ ∃ e ∈ Ec c, e • q = p
  · obtain ⟨c, hc, q, hq, rfl, e, he, rfl⟩ := hex
    exact ⟨q, hq, hc, ⟨e, he, rfl⟩, hS.colour_eq hq hc he⟩
  · exact absurd (dif_neg hex) h

/-- On the core the spread colours are those of the orbits. -/
theorem colour_of_cuts {p : P} (hp : X.CutsSet (C a) p) :
    spreadColour X C a J Ec M p = classColour X (C a) J M p := by
  by_cases hM : orbit J p ∈ M
  · rw [classColour, if_pos ⟨hp, hM⟩]
    simpa using hS.colour_eq hp hM (e := 1) (one_mem _)
  · rw [classColour, if_neg fun h => hM h.2]
    by_contra hne
    obtain ⟨q, hq, hqM, ⟨e, he, rfl⟩, -⟩ := hS.exists_of_ne_none hne
    obtain ⟨j, hj, hjq⟩ := hS.inj e (hS.colour_le _ he) q hq hp
    refine hM ?_
    rw [← hjq, show orbit J (j • q) = orbit J q from orbit_eq_iff.2 ⟨⟨j, hj⟩, rfl⟩]
    exact hqM

/-- The intersection of the groups of the orbits keeps the colours. -/
theorem colour_smul {d : G} (hd : d ∈ ⨅ c, Ec c) (p : P) :
    spreadColour X C a J Ec M (d • p) = spreadColour X C a J Ec M p := by
  have key : ∀ {d : G}, d ∈ ⨅ c, Ec c → ∀ {p : P}, spreadColour X C a J Ec M p ≠ none →
      spreadColour X C a J Ec M (d • p) = spreadColour X C a J Ec M p := by
    intro d hd p hp
    obtain ⟨q, hq, hqM, ⟨e, he, rfl⟩, hcol⟩ := hS.exists_of_ne_none hp
    rw [hcol, ← mul_smul, hS.colour_eq hq hqM (mul_mem (Subgroup.mem_iInf.1 hd _) he)]
  by_cases hp : spreadColour X C a J Ec M p = none
  · rw [hp]
    by_contra hne
    exact hne (by simpa [hp] using (key (inv_mem hd) hne).symm)
  · exact key hd hp

/-- The small subgroup keeps the colours. -/
theorem le_iInf_colour : J ≤ ⨅ c, Ec c :=
  le_iInf hS.le_colour

/-- The spread colours are a colouring of the core. -/
theorem isColouring : X.IsColouring (C a) (spreadColour X C a J Ec M) := by
  have hJN : J ≤ N := hS.le.trans hS.le_threshold
  have hcl := hS.threshold.isColouring_classColour hS.family (a := a) hJN M
  have hloc : ∀ {v w q}, v ∈ C a → w ∈ C a → X.Step v q w →
      spreadColour X C a J Ec M q = classColour X (C a) J M q :=
    fun hv hw hq => hS.colour_of_cuts (hq.cutsSet hv hw)
  refine ⟨fun v hv w hw w' hw' q q' hq hq' hne he => ?_,
    fun v hv w hw w' hw' q q' p p' hq hq' hne hne' hd hcr he he' => ?_⟩
  · rw [hloc hv hw hq] at hne he
    rw [hloc hv hw' hq'] at he
    exact hcl.unique v hv w hw w' hw' q q' hq hq' hne he
  have back : ∀ {w q p}, w ∈ C a → X.Step v q w → spreadColour X C a J Ec M q ≠ none →
      spreadColour X C a J Ec M q = spreadColour X C a J Ec M p →
      ∃ n ∈ N, n • q = p := by
    intro w q p hw hq hne he
    obtain ⟨r, -, -, ⟨e, he', rfl⟩, hr⟩ := hS.exists_of_ne_none (p := p) (he ▸ hne)
    rw [hloc hv hw hq] at hne
    rw [hr, hloc hv hw hq, classColour, if_pos (classColour_ne_none.1 hne),
      Option.some.injEq] at he
    obtain ⟨j, hj⟩ : r ∈ orbit J q := he ▸ mem_orbit_self r
    exact ⟨e * j, mul_mem (hS.le_threshold (hS.colour_le _ he')) (hJN j.2), by
      rw [mul_smul, show (j : G) • q = r from hj]⟩
  obtain ⟨n, hn, hnq⟩ := back hw hq hne he
  obtain ⟨m, hm, hmq⟩ := back hw' hq' hne' he'
  exact hS.threshold.crosses_of_smul hS.family hn hm ⟨w, hq⟩ ⟨w', hq'⟩ (by rwa [hnq, hmq])

/-- Between two vertices of a core outside the orbit of the core under the big subgroup the
shift moves a bounded way. -/
theorem dist_shift_le {b : α} (hb : ¬∃ u ∈ U, u • a = b) {o o' : V} (ho : o ∈ C b)
    (ho' : o' ∈ C b) {x : V} (hx : x ∈ C a) :
    X.graph.dist x (X.colourShift (C a) (spreadColour X C a J Ec M) o o' x) ≤ (K + 2) * D := by
  have : Nonempty V := hS.family.nonempty
  obtain ⟨l, hl, hnd⟩ := HalfspaceSystem.exists_geodesic (X := X) o o'
  rw [hS.isColouring.shift_eq (hS.family.convex a) hl]
  refine HalfspaceSystem.dist_colourWalk_le (hS.family.convex a) hS.dimension
    (K := K) (Y := {c | c ≠ none ∧ ∃ p, X.CutsSet (C b) p ∧ spreadColour X C a J Ec M p = c})
    (fun p q hp hq hpY hqY hnear => by_contra fun hfar => hb ?_) (fun p hp => ?_) hx
  · obtain ⟨hpne, p', hp', hpp⟩ := hpY
    obtain ⟨hqne, q', hq', hqq⟩ := hqY
    have source : ∀ {r r' : P}, X.CutsSet (C a) r → spreadColour X C a J Ec M r ≠ none →
        spreadColour X C a J Ec M r' = spreadColour X C a J Ec M r →
        ∃ e ∈ Ec (orbit J r), e • r = r' := by
      intro r r' hr hne he
      obtain ⟨s, -, -, ⟨e, he', rfl⟩, hs⟩ := hS.exists_of_ne_none (p := r') (he ▸ hne)
      rw [hS.colour_of_cuts hr] at hne he
      rw [hs, classColour, if_pos (classColour_ne_none.1 hne), Option.some.injEq] at he
      obtain ⟨j, hj⟩ : s ∈ orbit J r := he ▸ mem_orbit_self s
      exact ⟨e * j, mul_mem (he ▸ he') (hS.le_colour _ j.2), by
        rw [mul_smul, show (j : G) • r = s from hj]⟩
    obtain ⟨e, he, rfl⟩ := source hp hpne hpp
    obtain ⟨e', he', rfl⟩ := source hq hqne hqq
    exact hS.apart p q hp hq (hnear.mono (le_max_right _ _)) hfar e he e' he' b hp' hq'
  · by_cases hne : spreadColour X C a J Ec M p = none
    exacts [Or.inl hne, Or.inr ⟨hne, p, ⟨o, ho, o', ho', hl.side_ne_of_mem hnd hp⟩, rfl⟩]

/-- Between translates by the big subgroup of two vertices of the core the shift is that of the
colours whose groups contain the translating element. -/
theorem shift_translate {g : G} (hg : g ∈ U) {o o' : V} (ho : o ∈ C a) (ho' : o' ∈ C a) :
    X.colourShift (C a) (spreadColour X C a J Ec M) (g • o) (g • o') =
      X.colourShift (C a) (classColour X (C a) J {c ∈ M | g ∈ Ec c}) o o' := by
  obtain ⟨l, hl, hnd⟩ := HalfspaceSystem.exists_geodesic (X := X) o o'
  have hC := hS.family
  rw [hS.isColouring.shift_eq (hC.convex a) (hl.smul hC.smul_step g),
    (hS.threshold.isColouring_classColour hC (hS.le.trans hS.le_threshold) _).shift_eq
      (hC.convex a) hl]
  have hcol : ∀ p ∈ l, spreadColour X C a J Ec M (g • p) =
      classColour X (C a) J {c ∈ M | g ∈ Ec c} p := by
    intro p hp
    have hcut : X.CutsSet (C a) p := ⟨o, ho, o', ho', hl.side_ne_of_mem hnd hp⟩
    by_cases hc : orbit J p ∈ M ∧ g ∈ Ec (orbit J p)
    · rw [hS.colour_eq hcut hc.1 hc.2, classColour, if_pos ⟨hcut, hc⟩]
    · rw [classColour, if_neg fun h => hc h.2]
      by_contra hne
      obtain ⟨q, hq, hqM, ⟨e, he, heq⟩, -⟩ := hS.exists_of_ne_none hne
      have hu : (g⁻¹ * e) • q = p := by rw [mul_smul, heq, inv_smul_smul]
      obtain ⟨j, hj, hjq⟩ := hS.inj _ (mul_mem (inv_mem hg) (hS.colour_le _ he)) q hq
        (by rwa [hu])
      have horb : orbit J p = orbit J q := by
        rw [← hu, ← hjq]
        exact orbit_eq_iff.2 ⟨⟨j, hj⟩, rfl⟩
      refine hc (horb ▸ ⟨hqM, ?_⟩)
      have hfix : (e * j⁻¹)⁻¹ * g ∈ U ⊓ stabilizer G p := by
        refine Subgroup.mem_inf.2
          ⟨U.mul_mem (U.inv_mem (U.mul_mem (hS.colour_le _ he) (hS.le (J.inv_mem hj)))) hg, ?_⟩
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul]
        conv_rhs => rw [← hu, ← hjq, inv_smul_smul, heq]
      have hmem := mul_mem (mul_mem he (hS.le_colour _ (inv_mem hj)))
        (horb ▸ hS.stabilizer_le p hcut hfix)
      simpa [mul_assoc] using hmem
  refine HalfspaceSystem.colourWalk_congr (g • ·) (fun p hp => by rw [hcol p hp])
    fun p hp v hv w hw q hq hne => ?_
  rw [hS.colour_of_cuts (hq.cutsSet hv hw), hcol p hp]
  rw [hcol p hp] at hne
  obtain ⟨-, hpM, hpg⟩ := classColour_ne_none.1 hne
  simp only [classColour, if_pos (classColour_ne_none.1 hne)]
  constructor <;> intro h
  · obtain ⟨hq', he⟩ : X.CutsSet (C a) q ∧ orbit J q = orbit J p := by
      split_ifs at h with hq'
      exact ⟨hq'.1, Option.some.inj h⟩
    rw [if_pos ⟨hq', he ▸ ⟨hpM, hpg⟩⟩, he]
  · split_ifs at h with hq'
    rw [if_pos ⟨hq'.1, hq'.2.1⟩, Option.some.inj h]

end Spread

end CubeComplex.ExactCover
