/-
The plane diagram of push-offs of the components of a link along its horizontal normals.
-/
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Diagram.CableFamilyMarking
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneUnique

/-!
# Push-offs of a link along its horizontal normals, and the cables of its diagrams

Let the plane diagram `D` be the projection of a link `L` in `ℝ³`.  A link made of push-offs of
components of `L` along their horizontal normals, at small levels, is projected to parallels of
the components of `D`; so a cable of a code of `D` is a code of this link.

## Main results

* `Diagram.exists_pos_planeDet_deriv_parallel`: near a closed immersed curve the parallels run
  across the quarter turn of its velocity.
* `Diagram.PlaneDiagram.IsProjectionOf.exists_familyDiagram`: the diagram of the parallels is the
  projection of the link of the push-offs.
* `Diagram.PD.IsMarking.exists_pos_presents_cable`: the cable of a code with the levels given by
  the copies presents the projection of the link of the push-offs.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- Near a closed immersed plane curve, the velocity of a parallel and the quarter turn of the
velocity of the curve form a positive pair. -/
theorem exists_pos_planeDet_deriv_parallel {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0) :
    ∃ ε > 0, ∀ s t, |s| ≤ ε →
      0 < planeDet (deriv (parallel γ s) t) (quarter (deriv γ t)) := by
  set f : ℝ × ℝ → ℝ := fun p =>
    planeDet (deriv (parallel γ p.1) p.2) (quarter (deriv γ p.2)) with hf
  have hcγ : Continuous (deriv γ) := hγ.continuous_deriv (by exact_mod_cast le_top)
  have hc : Continuous f := by
    have h1 : Continuous fun p : ℝ × ℝ => deriv (parallel γ p.1) p.2 := by
      have h2 := ((contDiff_parallel hγ).continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := ((0 : ℝ), (1 : ℝ))))
      refine h2.congr fun p => ?_
      have h3 := ((contDiff_parallel hγ).differentiable (by simp)).differentiableAt.hasFDerivAt
        (x := p)
      exact (h3.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
    simp only [hf, planeDet, quarter_apply_zero, quarter_apply_one]
    fun_prop
  have h0 : ∀ t, 0 < f (0, t) := by
    intro t
    have e : parallel γ 0 = γ := funext (parallel_zero γ)
    simp only [hf, e, planeDet, quarter_apply_zero, quarter_apply_one]
    have h1 : deriv γ t 0 ≠ 0 ∨ deriv γ t 1 ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      refine hd t ?_
      ext i
      fin_cases i
      · simpa using hc.1
      · simpa using hc.2
    rcases h1 with h1 | h1 <;> nlinarith [mul_self_pos.2 h1, mul_self_nonneg (deriv γ t 0),
      mul_self_nonneg (deriv γ t 1)]
  obtain ⟨ε, hε, hmem⟩ := NormalBand.exists_pos_forall_mem_of_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
    (h := fun y : ℝ × ℝ => |y.1|) continuous_fst.abs (S := {q | q.1 = q.2})
    (R := {q | 0 < f q.1}) (isClosed_eq continuous_fst continuous_snd)
    (isOpen_lt continuous_const (hc.comp continuous_fst)) (by
      rintro ⟨s, t⟩ - q - - hs -
      obtain rfl : s = 0 := abs_nonpos_iff.1 hs
      exact h0 t)
  refine ⟨min ε 1, lt_min hε one_pos, fun s t hs => ?_⟩
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hmemK : ((s, toIcoMod hT 0 t) : ℝ × ℝ) ∈
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi) := by
    have := toIcoMod_mem_Ico hT 0 t
    rw [zero_add] at this
    exact ⟨abs_le.1 (hs.trans (min_le_right _ _)), this.1, this.2.le⟩
  have h : 0 < f (s, toIcoMod hT 0 t) :=
    hmem _ hmemK _ hmemK rfl (hs.trans (min_le_left _ _)) (hs.trans (min_le_left _ _))
  simp only [hf, NormalBand.periodic_toIcoMod (NormalBand.periodic_deriv
      (parallel_periodic hper s)) hT,
    NormalBand.periodic_toIcoMod (NormalBand.periodic_deriv hper) hT] at h
  exact h

namespace PlaneDiagram

variable {n M : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The diagram of the parallels.**  Let `D` be the projection of `L` and let the parallels of
`D` form a grid for the heights of `L`.  A link whose curve `a` is the push-off of the component
`own a` along its horizontal normal at the level `lev a`, the levels on one component being
different and inside the grid, is projected to a plane diagram made of these parallels, in which
the heights of `L` tell the overcrossings. -/
theorem IsProjectionOf.exists_familyDiagram (hD : D.IsProjectionOf L) {ε₀ δ : ℝ}
    (hgrid : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) {own : Fin M → Fin n} {lev : Fin M → ℝ}
    (hlev : ∀ a, |lev a| ≤ ε₀) (hext : ∀ a b, own a = own b → lev a = lev b → a = b)
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) M}
    (hC : ∀ a t, C a t = L (own a) t + lev a • leftNormal (deriv (L (own a)) t)) :
    ∃ Dk : PlaneDiagram M, (∀ a t, Dk a t = parallel (D (own a)) (lev a) t) ∧
      (∀ a b s t, Dk a s = Dk b t → ¬ SameParam a b s t →
        (Dk.IsOver a s ↔ L (own b) t 2 < L (own a) s 2)) ∧
      Dk.IsProjectionOf C := by
  have hz : ∀ a t, C a t 2 = L (own a) t 2 := fun a t => by
    rw [hC a t]
    simp
  have hwin : ∀ {a b : Fin M} {s t : ℝ},
      parallel (D (own a)) (lev a) s = parallel (D (own b)) (lev b) t → ¬ SameParam a b s t →
      ∃ u v, D.IsCrossingParam (own a) (own b) u v ∧ |s - u| < δ ∧ |t - v| < δ := by
    intro a b s t h hne
    rcases hgrid.complete _ _ _ _ s t (hlev a) (hlev b) h with ⟨hl, hs⟩ | h'
    · exact absurd ⟨hext a b hs.1 hl, hs.2⟩ hne
    · exact h'
  have heq : ∀ {i j j' : Fin n} {a b a' b' t : ℝ}, D.IsCrossingParam i j a b →
      D.IsCrossingParam i j' a' b' → |t - a| < δ → |t - a'| < δ → a = a' := by
    intro i j j' a b a' b' t h h' h1 h2
    by_contra hne
    have h3 := hgrid.separated _ _ _ _ _ _ _ h h' hne
    have h4 := abs_lt.1 h1
    have h5 := abs_lt.1 h2
    have h6 : |a - a'| < 2 * δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith [hgrid.δ_pos]
  have htriple : ∀ {a b c : Fin M} {s t u : ℝ},
      parallel (D (own a)) (lev a) s = parallel (D (own b)) (lev b) t →
      parallel (D (own b)) (lev b) t = parallel (D (own c)) (lev c) u →
      SameParam a b s t ∨ SameParam b c t u ∨ SameParam a c s u := by
    intro a b c s t u h h'
    by_contra hc
    rw [not_or, not_or] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨p, q, hpq, hs, ht⟩ := hwin h h1
    obtain ⟨p', q', hpq', ht', hu'⟩ := hwin h' h2
    obtain ⟨p'', q'', hpq'', hs'', hu''⟩ := hwin (h.trans h') h3
    have e1 : q = p' := heq hpq.symm hpq' ht ht'
    have e2 : p = p'' := heq hpq hpq'' hs hs''
    have e3 : q' = q'' := heq hpq'.symm hpq''.symm hu' hu''
    subst e1 e2 e3
    rcases D.no_triple hpq.1 hpq'.1 with h6 | h6 | h6
    · exact hpq.2 h6
    · exact hpq'.2 h6
    · exact hpq''.2 h6
  have hzne : ∀ {a b : Fin M} {s t : ℝ},
      parallel (D (own a)) (lev a) s = parallel (D (own b)) (lev b) t → ¬ SameParam a b s t →
      L (own a) s 2 ≠ L (own b) t 2 := by
    intro a b s t h hne e
    obtain ⟨u, v, huv, hs, ht⟩ := hwin h hne
    have h1 := hgrid.height _ _ _ _ huv s t hs ht
    have h2 := hgrid.height _ _ _ _ huv.symm t s ht hs
    simp only [e, lt_self_iff_false, false_iff] at h1 h2
    rcases hD.height_lt_or huv.1 huv.2 with ⟨-, h3⟩ | ⟨-, h3⟩
    exacts [h2 h3, h1 h3]
  have hiff : ∀ {a b : Fin M} {s t : ℝ},
      parallel (D (own a)) (lev a) s = parallel (D (own b)) (lev b) t → ¬ SameParam a b s t →
      ((∃ (c : Fin M) (u : ℝ), parallel (D (own a)) (lev a) s = parallel (D (own c)) (lev c) u ∧
        ¬ SameParam a c s u ∧ L (own c) u 2 < L (own a) s 2) ↔
          L (own b) t 2 < L (own a) s 2) := by
    intro a b s t h hne
    refine ⟨?_, fun hlt => ⟨b, t, h, hne, hlt⟩⟩
    rintro ⟨c, u, h', hne', hlt⟩
    rcases htriple h.symm h' with h1 | h1 | h1
    · exact absurd h1.symm hne
    · exact absurd h1 hne'
    · obtain ⟨rfl, k, hk⟩ := h1
      have e : L (own b) t = L (own b) u := by
        rw [show t = u + k • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith,
          (L.periodic (own b)).zsmul k u]
      rw [e]
      exact hlt
  refine ⟨{
    toFun := fun a => parallel (D (own a)) (lev a)
    contDiff' := fun a => contDiff_parallel_right (D.contDiff _) _
    periodic' := fun a => parallel_periodic (D.periodic _) _
    deriv_ne_zero' := fun a t => hgrid.deriv_ne_zero _ _ t (hlev a)
    transversal' := fun a b s t h hne => by
      obtain ⟨u, v, huv, hs, ht⟩ := hwin h hne
      exact linearIndependent_of_planeDet_ne_zero (left_ne_zero_of_mul
        (hgrid.planeDet_pos _ _ _ _ huv _ _ s t (hlev a) (hlev b) hs ht).ne')
    no_triple' := fun a b c s t u h h' => htriple h h'
    IsOver := fun a s => ∃ (b : Fin M) (t : ℝ),
      parallel (D (own a)) (lev a) s = parallel (D (own b)) (lev b) t ∧
        ¬ SameParam a b s t ∧ L (own b) t 2 < L (own a) s 2
    isOver_periodic' := fun a t => by
      refine exists_congr fun b => exists_congr fun u => ?_
      rw [parallel_periodic (D.periodic _) _ t, L.periodic _ t]
      refine and_congr_right fun _ => and_congr_left fun _ => not_congr ?_
      exact ⟨fun ⟨h1, k, hk⟩ => ⟨h1, k - 1, by push_cast; linarith⟩,
        fun ⟨h1, k, hk⟩ => ⟨h1, k + 1, by push_cast; linarith⟩⟩
    isOver_crossing' := fun a s ⟨b, t, h, hne, _⟩ => ⟨b, t, h, hne⟩
    isOver_xor' := fun a b s t h hne => by
      rw [hiff h hne, hiff h.symm (fun hs => hne hs.symm)]
      exact ⟨fun h1 => lt_asymm h1, fun h1 => lt_of_le_of_ne (not_lt.1 h1) (hzne h hne).symm⟩ },
    fun a t => rfl, fun a b s t h hne => hiff h hne, fun a t => ?_,
    fun a b s t h hne => by rw [hz, hz]; exact hiff h hne⟩
  rw [hC a t]
  show parallel (D (own a)) (lev a) t =
    vertProj (L (own a) t + lev a • leftNormal (deriv (L (own a)) t))
  obtain ⟨h2, h3⟩ := hD.deriv_apply (own a) t
  ext k
  fin_cases k
  · simp [parallel, vertProj, hD.1 (own a) t, h2, h3]
  · simp [parallel, vertProj, hD.1 (own a) t, h2, h3]

end PlaneDiagram

namespace PD

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **A cable of a code is a code of push-offs.**  Let `P` be placed on the projection `D` of `L`.
For all small levels, growing with the number of the copy, the cable of `P` presents a plane
diagram which is the projection of every link of the push-offs of `L` along its horizontal normals
at these levels, and on which the velocity of each push-off is on the positive side of the
horizontal normal of its component. -/
theorem IsMarking.exists_pos_presents_cable (hP : P.IsMarking o D comp par)
    {e : P.Component ≃ Fin n} (he : ∀ d, e (P.componentOf d) = comp d)
    (hD : D.IsProjectionOf L) (m : P.Component → ℕ) {oE : (P.cable m).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple m x.1).1, x.2)) :
    ∃ ε₀ > 0, ∀ {M : ℕ} (own : Fin M → Fin n) (num : Fin M → ℕ) (lev : Fin M → ℝ),
      (∀ a, num a < m (e.symm (own a))) →
      (∀ i j, j < m (e.symm i) → ∃ a, own a = i ∧ num a = j) →
      (∀ a b, own a = own b → num a = num b → a = b) → (∀ a, |lev a| ≤ ε₀) →
      (∀ a b, own a = own b → num a < num b → lev a < lev b) →
      ∀ C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) M,
        (∀ a t, C a t = L (own a) t + lev a • leftNormal (deriv (L (own a)) t)) →
        ∃ Dk : PlaneDiagram M, (P.cable m).Presents oE Dk ∧ Dk.IsProjectionOf C ∧
          ∀ a t, 0 < planeDet (deriv (Dk a) t) (quarter (deriv (D (own a)) t)) := by
  have hz : ∀ i j s t, D.IsCrossingParam i j s t → (D.IsOver i s ↔ L j t 2 < L i s 2) :=
    fun i j s t h => hD.2 i j s t h.1 h.2
  obtain ⟨ε₀, δ, hgrid⟩ := D.exists_isFamilyGrid (z := fun i t => L i t 2)
    (fun i => (EuclideanSpace.proj (2 : Fin 3)).continuous.comp (L.contDiff i).continuous)
    (fun i t => by
      show L i (t + 2 * Real.pi) 2 = L i t 2
      rw [L.periodic i t])
    (fun i j a b h => by
      rcases hD.height_lt_or h.1 h.2 with ⟨-, h1⟩ | ⟨-, h1⟩
      exacts [h1.ne', h1.ne])
  choose η hη hη' using fun i =>
    exists_pos_planeDet_deriv_parallel (D.contDiff i) (D.periodic i) (D.deriv_ne_zero i)
  obtain ⟨η₀, hη₀, hle⟩ := NormalBand.exists_pos_forall_le η hη
  refine ⟨min ε₀ η₀, lt_min hgrid.ε_pos hη₀,
    fun {M} own num lev hnum hex hext hlev hlt C hC => ?_⟩
  have hlev' : ∀ a, |lev a| ≤ ε₀ := fun a => (hlev a).trans (min_le_left _ _)
  obtain ⟨Dk, hDk, hover, hproj⟩ := hD.exists_familyDiagram hgrid hlev' (fun a b h1 h2 => by
    refine hext a b h1 ?_
    rcases lt_trichotomy (num a) (num b) with h3 | h3 | h3
    · exact absurd h2 (hlt a b h1 h3).ne
    · exact h3
    · exact absurd h2 (hlt b a h1.symm h3).ne') hC
  refine ⟨Dk, hP.presents_cable_family he hgrid hnum hex hext hlev' hlt hDk hover hz hoE, hproj,
    fun a t => ?_⟩
  rw [show (Dk a : ℝ → EuclideanSpace ℝ (Fin 2)) = parallel (D (own a)) (lev a) from
    funext (hDk a)]
  exact hη' _ _ t (((hlev a).trans (min_le_right _ _)).trans (hle _))

end PD

end Diagram
