/-
Surfaces traced by motions that turn a link outside a disc.
-/
import Canon.FoamCategories.Ball.Proofs.Insertions.LevelledTurn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CriticalTransport
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TracedSlices

/-!
# Surfaces of turns

Moving curves whose shadows are those of a link turned about a centre, by angles that vanish over
a disc, trace a surface without critical points that is in general position over the disc and
crosses its rim transversally, at no two points over one, if the link does.

## Main definitions

* `Canon.Link.IsTurnMotion`: such moving curves;
* `Canon.Link.IsTurnMotion.linkAt`: the link at a time.

## Main results

* `Canon.Link.DescendingArcs.IsCore.rim_crossed`: the rim of a core is crossed cleanly;
* `Canon.Link.IsTurnMotion.exists_surface`: **the surface**, the time changed by a smooth map.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.Link

open Canon.LinkCobordism

/-- The moving curves `G` have the shadows of `L` turned about `c` by the share `μ` of the angles
`V`, which vanish over the disc of radius `r`. -/
structure IsTurnMotion (L : Link) (c : ℝ × ℝ) (r : ℝ) (V : Fin L.numComponents → ℝ → ℝ)
    (μ : ℝ → ℝ) (G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (uncurry (G i))
  periodic : ∀ i τ, Periodic (G i τ) 1
  deriv_ne_zero : ∀ i τ t, deriv (G i τ) t ≠ 0
  eq_imp : ∀ i j τ t t', G i τ t = G j τ t' → i = j ∧ ∃ k : ℤ, t' = t + k
  contDiff_turn : ∀ i, ContDiff ℝ ∞ (V i)
  shadow_eq : ∀ i τ s, (G i τ s 0, G i τ s 1) = turnAbout c (μ τ * V i s) (L.shadow i s)
  eq_zero : ∀ i s, L.sqDist c i s ≤ r ^ 2 → V i s = 0

variable {L : Link} {c : ℝ × ℝ} {r : ℝ}

/-- The rim of a core is crossed transversally, at no two points over one. -/
theorem DescendingArcs.IsCore.rim_crossed {r₂ : ℝ} {m : ℕ} {A : L.DescendingArcs c r₂ m}
    {a b : Fin m → ℝ} (hC : A.IsCore r a b) : ∀ p : Fin L.numComponents × ℝ,
    L.sqDist c p.1 p.2 = r ^ 2 → L.radialSpeed c p.1 p.2 ≠ 0 ∧
      ∀ q, L.shadow p.1 p.2 = L.shadow q.1 q.2 → SameParam p q := by
  rintro ⟨i, s⟩ hd
  have hle : r ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hC.pos.le hC.lt.le 2
  obtain ⟨j, rfl, k, hk⟩ := A.cover i s (hd.trans_le hle)
  have hout : s + k ∉ Ioo (a j) (b j) := fun hm => by
    have h1 : L.sqDist c (A.comp j) (s + k) < r ^ 2 := (hC.mem_iff j _ hk).2 hm
    simp only [sqDist, L.shadow_add_int] at h1
    exact h1.ne hd
  refine ⟨?_, fun q hq => ?_⟩
  · have e : L.radialSpeed c (A.comp j) s = L.radialSpeed c (A.comp j) (s + k) := by
      simp only [radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int]
    show L.radialSpeed c (A.comp j) s ≠ 0
    rw [e]
    rcases not_and_or.1 hout with h' | h'
    · exact (hC.speed_neg j _ ⟨hk.1, not_lt.1 h'⟩).ne
    · exact (hC.speed_pos j _ ⟨not_lt.1 h', hk.2⟩).ne'
  · obtain ⟨l, u⟩ := q
    have hdl : L.sqDist c l u = r ^ 2 := by
      rw [← hd]; exact congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) hq.symm
    obtain ⟨j', rfl, k', hk'⟩ := A.cover l u (hdl.trans_le hle)
    obtain ⟨rfl, e⟩ := hC.simple j j' _ hk _ hk'
      (by rw [L.shadow_add_int, L.shadow_add_int]; exact hq) hout
    exact ⟨rfl, k - k', by push_cast; linarith⟩

namespace IsTurnMotion

variable {V : Fin L.numComponents → ℝ → ℝ} {μ : ℝ → ℝ}
  {G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The link at a time. -/
abbrev linkAt (h : L.IsTurnMotion c r V μ G) (τ : ℝ) : Link where
  numComponents := L.numComponents
  curve i := G i τ
  smooth i := (h.contDiff i).comp (contDiff_const.prodMk contDiff_id)
  periodic i := h.periodic i τ
  deriv_ne_zero i := h.deriv_ne_zero i τ
  eq_imp i j s t := h.eq_imp i j τ s t

/-- At a time at which the curves are those of the link, the link is that one. -/
theorem linkAt_eq (h : L.IsTurnMotion c r V μ G) {τ : ℝ} (he : ∀ i, G i τ = L.curve i) :
    h.linkAt τ = L := by
  simp only [linkAt]
  congr 1
  exact funext he

/-- **The surface of a turn motion** has no critical points, is in general position over the disc
and crosses its rim transversally, at no two points over one. -/
theorem exists_surface (h : L.IsTurnMotion c r V μ G) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hL : L.IsGeneric) (hrim : ∀ p : Fin L.numComponents × ℝ, L.sqDist c p.1 p.2 = r ^ 2 →
      L.radialSpeed c p.1 p.2 ≠ 0 ∧ ∀ q, L.shadow p.1 p.2 = L.shadow q.1 q.2 → SameParam p q) :
    ∃ S : LinkCobordism (h.linkAt (f 0)) (h.linkAt (f 1)),
      (∀ τ ∈ Icc (0 : ℝ) 1, S.IsSliceAt τ (h.linkAt (f τ))) ∧
      (∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, S.IsGenericOver τ (roundDisc c r)) ∧
      (∀ p ∈ S.carrier, p.2 ∈ Icc (0 : ℝ) 1 → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
        ∀ v ∈ tangentSpan S.carrier p, v.2 = 0 →
          (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0) ∧
      ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
        (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
          shadowPoint p = shadowPoint q → p = q := by
  obtain ⟨S, hS⟩ := exists_isTracedBy (A := h.linkAt (f 0)) (B := h.linkAt (f 1))
    (c := fun i τ => G i (f τ))
    (fun i => (h.contDiff i).comp ((hf.comp contDiff_fst).prodMk contDiff_snd))
    (fun i τ => h.periodic i (f τ)) (fun i τ => h.deriv_ne_zero i (f τ))
    (fun i j τ => h.eq_imp i j (f τ)) (fun _ => rfl) (Equiv.refl _) (fun _ => CircleReparam.id)
    fun _ _ => rfl
  have hslice : ∀ τ ∈ Icc (0 : ℝ) 1, S.IsSliceAt τ (h.linkAt (f τ)) := fun τ hτ => hS τ hτ
  have hshadow : ∀ τ i s, (h.linkAt τ).shadow i s = turnAbout c (μ τ * V i s) (L.shadow i s) :=
    fun τ i s => h.shadow_eq i τ s
  have hsq : ∀ τ i s, ((((h.linkAt τ).shadow i s).1 - c.1) ^ 2 +
      (((h.linkAt τ).shadow i s).2 - c.2) ^ 2) = L.sqDist c i s := fun τ i s => by
    rw [hshadow, sqDist_turnAbout]; rfl
  have hdisc : ∀ τ i s, (h.linkAt τ).shadow i s ∈ roundDisc c r ↔ L.sqDist c i s ≤ r ^ 2 :=
    fun τ i s => by
      rw [← hsq τ i s]
      exact Iff.rfl
  have hrest : ∀ τ i s, L.sqDist c i s ≤ r ^ 2 → (h.linkAt τ).shadow i s = L.shadow i s :=
    fun τ i s hd => by rw [hshadow, h.eq_zero i s hd, mul_zero, turnAbout_zero]
  have hspeed : ∀ τ i s, (h.linkAt τ).radialSpeed c i s = L.radialSpeed c i s := fun τ i s => by
    have e : (h.linkAt τ).shadow i = fun u => turnAbout c (μ τ * V i u) (L.shadow i u) :=
      funext (hshadow τ i)
    have hd := radial_deriv_turnAbout (c := c) (t := fun u => μ τ * V i u) (z := L.shadow i)
      (s := s)
      (((h.contDiff_turn i).differentiable (by simp) s).const_mul (μ τ))
      ((L.contDiff_shadow_infty i).differentiable (by simp) s)
    unfold Link.radialSpeed
    rw [e]
    exact hd
  refine ⟨S, hslice, fun p hp => (hslice p.2 (S.mem_slab p hp)).not_isCriticalPoint,
    fun τ hτ => ?gen,
    fun p hp hpt hpr v hv hv2 hrad => ?trans, fun p hp q hq hpt hpr htime hsh => ?inj⟩
  case gen =>
    refine (hslice τ hτ).isGenericOver (fun i s hm => ?_) (fun p q hne he hm => ?_)
      fun p q x he he' hm => ?_
    · have hd := (hdisc (f τ) i s).1 hm
      rcases hd.eq_or_lt with e | hlt
      · intro h0
        refine (hrim (i, s) e).1 ?_
        rw [← hspeed (f τ)]
        simp [radialSpeed, h0]
      · have hev : (h.linkAt (f τ)).shadow i =ᶠ[𝓝 s] L.shadow i :=
          ((L.continuous_sqDist c i).continuousAt.eventually (gt_mem_nhds hlt)).mono
            fun u hu => hrest (f τ) i u (le_of_lt hu)
        rw [hev.deriv_eq]
        exact hL.immersed i s
    · have hd := (hdisc (f τ) p.1 p.2).1 hm
      have hd' := (hdisc (f τ) q.1 q.2).1 (he ▸ hm)
      have he' : L.shadow p.1 p.2 = L.shadow q.1 q.2 := by
        rw [← hrest (f τ) _ _ hd, ← hrest (f τ) _ _ hd']; exact he
      rcases hd.eq_or_lt with e | hlt
      · exact absurd ((hrim p e).2 q he') hne
      · have hev : ∀ x : Fin L.numComponents × ℝ, L.sqDist c x.1 x.2 < r ^ 2 →
            deriv ((h.linkAt (f τ)).shadow x.1) x.2 = deriv (L.shadow x.1) x.2 := fun x hx =>
          Filter.EventuallyEq.deriv_eq
            (((L.continuous_sqDist c x.1).continuousAt.eventually (gt_mem_nhds hx)).mono
              fun u hu => hrest (f τ) x.1 u (le_of_lt hu))
        have hlt' : L.sqDist c q.1 q.2 < r ^ 2 := by
          simp only [sqDist, ← he']; exact hlt
        show planeCross (deriv ((h.linkAt (f τ)).shadow p.1) p.2)
          (deriv ((h.linkAt (f τ)).shadow q.1) q.2) ≠ 0
        rw [hev p hlt, hev q hlt']
        exact hL.planeCross_ne_zero hne he'
    · have h1 := hrest (f τ) _ _ ((hdisc (f τ) p.1 p.2).1 hm)
      have h2 := hrest (f τ) _ _ ((hdisc (f τ) q.1 q.2).1 (he ▸ hm))
      have h3 := hrest (f τ) _ _ ((hdisc (f τ) x.1 x.2).1 (he' ▸ hm))
      exact hL.sameParam_or (h1.symm.trans (he.trans h2)) (h1.symm.trans (he'.trans h3))
  case trans =>
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hslice p.2 hpt).1.subset
      (show p.1 ∈ {x | (x, p.2) ∈ S.carrier} from hp))
    have hpeq : p = ((h.linkAt (f p.2)).curve i s, p.2) := Prod.ext hs.symm rfl
    obtain ⟨w, hw, hpos⟩ := (hslice p.2 hpt).2 i s
    rw [hpeq] at hv
    rw [← hs] at hpr hrad
    rw [← S.span_pair_eq_tangentSpan hpos, Submodule.mem_span_pair] at hv
    obtain ⟨y, z, rfl⟩ := hv
    obtain rfl : y = 0 := by simpa [hw.ne'] using hv2
    have hd : L.sqDist c i s = r ^ 2 := (hsq (f p.2) i s).symm.trans hpr
    have hne := (hrim (i, s) hd).1
    rw [← hspeed (f p.2)] at hne
    have hder := (((h.linkAt (f p.2)).smooth i).differentiable (by simp) s).hasDerivAt
    have e : deriv ((h.linkAt (f p.2)).shadow i) s =
        (deriv ((h.linkAt (f p.2)).curve i) s 0, deriv ((h.linkAt (f p.2)).curve i) s 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hder).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hder)).deriv
    have hz : z * (h.linkAt (f p.2)).radialSpeed c i s = 0 := by
      simp only [radialSpeed, e, shadow]
      simp only [zero_smul, zero_add, Prod.smul_fst, PiLp.smul_apply, smul_eq_mul] at hrad
      linear_combination hrad
    rw [(mul_eq_zero.1 hz).resolve_right hne]
    simp
  case inj =>
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hslice p.2 hpt).1.subset
      (show p.1 ∈ {x | (x, p.2) ∈ S.carrier} from hp))
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 ((hslice p.2 hpt).1.subset
      (show q.1 ∈ {x | (x, p.2) ∈ S.carrier} by rw [mem_ofPred_eq, htime]; exact hq))
    rw [← hs] at hpr
    have he : (h.linkAt (f p.2)).shadow i s = (h.linkAt (f p.2)).shadow l u := by
      simp only [shadowPoint, ← hs, ← hu] at hsh
      exact hsh
    have hd : L.sqDist c i s = r ^ 2 := (hsq (f p.2) i s).symm.trans hpr
    have hd' : L.sqDist c l u = r ^ 2 := by rw [← hsq (f p.2) l u, ← he]; exact hpr
    have hsame := (hrim (i, s) hd).2 (l, u) (by
      rw [← hrest (f p.2) _ _ hd.le, ← hrest (f p.2) _ _ hd'.le]; exact he)
    refine Prod.ext ?_ htime
    rw [← hs, ← hu]
    exact ((h.linkAt (f p.2)).curve_eq_of_sameParam hsame).symm

end IsTurnMotion

/-- A levelled turn is a turn motion. -/
theorem DescendingArcs.IsLevelledTurn.isTurnMotion {r₂ R : ℝ} {m : ℕ}
    {A : L.DescendingArcs c r₂ m} {V : Fin L.numComponents → ℝ → ℝ} {μ : ℝ → ℝ}
    {G : Fin L.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (h : A.IsLevelledTurn R V μ G)
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (hV0 : ∀ i s, L.sqDist c i s ≤ r ^ 2 → V i s = 0) :
    L.IsTurnMotion c r V μ G :=
  ⟨h.contDiff, h.periodic, h.deriv_ne_zero, h.eq_imp, hV, h.shadow_eq, hV0⟩

end Canon.Link

end
