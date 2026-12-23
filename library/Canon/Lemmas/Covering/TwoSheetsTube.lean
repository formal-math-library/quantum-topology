/-
Coverings with two sheets of a tube without its axis.
-/
import Canon.Lemmas.Covering.DoubleCover
import Canon.Lemmas.FundamentalGroup.Product
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# Coverings with two sheets of a tube without its axis

Let `e` be an open embedding of `Y × ℂ`, with `Y` simply connected.  A covering with two sheets that
is given off the axis `z = 0` of this tube and has no section there is the map `(y, z) ↦ (y, z²)`,
so any two of them are isomorphic.

## Main results

* `IsCoveringMap.exists_log_lift`
* `IsCoveringMap.exists_isomorphism_of_tube`
-/

open Set Topology Filter

/-- A lift of an open map to the source of a local homeomorphism is open. -/
theorem IsLocalHomeomorph.isOpenMap_of_comp {A E B : Type*} [TopologicalSpace A]
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B} (hp : IsLocalHomeomorph p) {s : A → E}
    (hs : Continuous s) (h : IsOpenMap (p ∘ s)) : IsOpenMap s := by
  refine IsOpenMap.of_nhds_le fun a V hV => ?_
  obtain ⟨e, he, rfl⟩ := hp (s a)
  have h1 := h.image_mem_nhds (inter_mem hV (hs.continuousAt (e.open_source.mem_nhds he)))
  filter_upwards [e.open_source.mem_nhds he, (e.continuousAt he) h1] with n hn ⟨b, hb, hbn⟩
  exact e.injOn hb.2 hn hbn ▸ hb.1

namespace IsCoveringMap

variable {X Y N N' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
  [TopologicalSpace N'] {D : Set X} {q : N → D} {q' : N' → D}

/-- A covering with two sheets of a tube without its axis that has no section is parametrised by the
logarithms of the second coordinate, up to multiples of `4πi`. -/
theorem exists_log_lift [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hq : IsCoveringMap q) (h2 : ∀ x, (q ⁻¹' {x}).ncard = 2) {e : Y × ℂ → X}
    (he : IsOpenEmbedding e) (heD : ∀ p, e p ∈ D ↔ p.2 ≠ 0)
    (hs : ¬ ∃ s : X → N, ContinuousOn s (range e ∩ D) ∧ ∀ x ∈ range e ∩ D, (q (s x) : X) = x) :
    ∃ s : Y × ℂ → N, Continuous s ∧ IsOpenMap s ∧ (∀ p, (q (s p) : X) = e (p.1, Complex.exp p.2)) ∧
      (∀ n, (q n : X) ∈ range e → n ∈ range s) ∧ ∀ a b, s a = s b ↔
        a.1 = b.1 ∧ ∃ k : ℤ, b.2 = a.2 + k * (2 * (2 * Real.pi * Complex.I)) := by
  obtain ⟨τ, hτ, hτn, hττ⟩ := hq.exists_homeomorph_of_ncard_preimage_eq_two h2
  have hfib : ∀ {m n}, q m = q n → m = n ∨ m = τ n := fun {m n} h => by
    by_contra! hc
    exact hc.2 (eq_of_ne_of_ncard_preimage_eq_two h2 hc.1 h (hτn n) (hτ n))
  let c : C(Y × ℂ, D) := ⟨fun p => ⟨e (p.1, Complex.exp p.2), (heD _).2 (Complex.exp_ne_zero _)⟩,
    (he.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hc₀ : IsOpenMap fun p : Y × ℂ => e (p.1, Complex.exp p.2) :=
    he.isOpenMap.comp (IsOpenMap.id.prodMap Complex.isOpenMap_exp)
  have hc : IsOpenMap c := hc₀.subtype_mk _
  have := SimplyConnectedSpace.prod (X := Y) (Y := ℂ)
  obtain ⟨a₀⟩ : Nonempty (Y × ℂ) := inferInstance
  obtain ⟨n₀, hn₀⟩ := nonempty_of_ncard_ne_zero (s := q ⁻¹' {c a₀}) (by simp [h2])
  obtain ⟨s, ⟨-, hqs⟩, -⟩ := hq.existsUnique_continuousMap_lifts c a₀ n₀ hn₀
  have hqs' : ∀ p, q (s p) = c p := congrFun hqs
  have hce : ∀ {a b}, c a = c b → a.1 = b.1 ∧ ∃ k : ℤ, b.2 = a.2 + k * (2 * Real.pi * Complex.I) :=
    fun {a b} h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he.injective (congrArg Subtype.val h))
      exact ⟨h1, Complex.exp_eq_exp_iff_exists_int.1 h2.symm⟩
  let T : Y × ℂ → Y × ℂ := fun p => (p.1, p.2 + 2 * Real.pi * Complex.I)
  have hcT : ∀ p, c (T p) = c p := fun p => Subtype.ext (by simp [c, T, Complex.exp_periodic p.2])
  have hlog : ∀ x ∈ range e ∩ D, ∃ a : Y × ℂ, e (a.1, Complex.exp a.2) = x := by
    rintro _ ⟨⟨⟨y, z⟩, rfl⟩, hx⟩
    exact ⟨(y, Complex.log z), by rw [Complex.exp_log ((heD _).1 hx)]⟩
  have hTn : ∀ p, s (T p) ≠ s p := by
    classical
    intro p hp
    have hper : ∀ p, s (T p) = s p := congrFun (hq.eq_of_comp_eq (s.continuous.comp (by fun_prop))
      s.continuous (funext fun p => by simp [hqs', hcT]) p hp)
    have hper' : ∀ (k : ℤ) (p : Y × ℂ), s (p.1, p.2 + k * (2 * Real.pi * Complex.I)) = s p :=
      fun k p => Function.Periodic.int_mul (f := fun z => s (p.1, z)) (fun z => hper (p.1, z)) k p.2
    let σ : X → N := fun x => if h : ∃ a : Y × ℂ, e (a.1, Complex.exp a.2) = x then s h.choose
      else n₀
    have hσ : ∀ a : Y × ℂ, σ (e (a.1, Complex.exp a.2)) = s a := fun a => by
      have h : ∃ b : Y × ℂ, e (b.1, Complex.exp b.2) = e (a.1, Complex.exp a.2) := ⟨a, rfl⟩
      obtain ⟨h1, k, hk⟩ := hce (a := a) (b := h.choose) (Subtype.ext h.choose_spec.symm)
      have h3 : h.choose = (a.1, a.2 + k * (2 * Real.pi * Complex.I)) := Prod.ext h1.symm hk
      exact (dif_pos h).trans ((congrArg s h3).trans (hper' k a))
    refine hs ⟨σ, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨a, rfl⟩ := hlog x hx
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, hσ]
      refine Tendsto.mono_left ?_ (hc₀.nhds_le a)
      exact tendsto_map'_iff.2 ((s.continuous.tendsto a).congr fun b => (hσ b).symm)
    · obtain ⟨a, rfl⟩ := hlog x hx
      rw [hσ, hqs']
      rfl
  have hT : ∀ p, s (T p) = τ (s p) := fun p =>
    (hfib (by rw [hqs', hqs', hcT])).resolve_left (hTn p)
  have hT2 : ∀ (k : ℤ) (p : Y × ℂ), s (p.1, p.2 + k * (2 * (2 * Real.pi * Complex.I))) = s p :=
    fun k p => Function.Periodic.int_mul (f := fun z => s (p.1, z)) (fun z => by
      have h : (p.1, z + 2 * (2 * Real.pi * Complex.I)) = T (T (p.1, z)) :=
        Prod.ext rfl (by simp only [T]; ring)
      simp only [h, hT, hττ]) k p.2
  refine ⟨s, s.continuous, hq.isLocalHomeomorph.isOpenMap_of_comp s.continuous (hqs ▸ hc),
    fun p => congrArg Subtype.val (hqs' p), fun n hn => ?_, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := hlog _ ⟨hn, (q n).2⟩
    rcases hfib (show q n = q (s a) from (Subtype.ext ha.symm).trans (hqs' a).symm) with h | h
    · exact ⟨a, h.symm⟩
    · exact ⟨T a, (hT a).trans h.symm⟩
  · obtain ⟨h1, k, hk⟩ := hce ((hqs' a).symm.trans ((congrArg q h).trans (hqs' b)))
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
    · exact ⟨h1, j, by rw [hk]; push_cast; ring⟩
    · have h3 : b = T (a.1, a.2 + j * (2 * (2 * Real.pi * Complex.I))) :=
        Prod.ext h1.symm (by rw [hk]; push_cast; simp only [T]; ring)
      rw [h3, hT, hT2] at h
      exact absurd h.symm (hτn _)
  · rintro ⟨h1, k, hk⟩
    have h3 : b = (a.1, a.2 + k * (2 * (2 * Real.pi * Complex.I))) := Prod.ext h1.symm hk
    rw [h3, hT2]

/-- Two coverings with two sheets of a tube without its axis that have no section are isomorphic. -/
theorem exists_isomorphism_of_tube [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hq : IsCoveringMap q) (hq' : IsCoveringMap q') (h2 : ∀ x, (q ⁻¹' {x}).ncard = 2)
    (h2' : ∀ x, (q' ⁻¹' {x}).ncard = 2) {e : Y × ℂ → X} (he : IsOpenEmbedding e)
    (heD : ∀ p, e p ∈ D ↔ p.2 ≠ 0)
    (hs : ¬ ∃ s : X → N, ContinuousOn s (range e ∩ D) ∧ ∀ x ∈ range e ∩ D, (q (s x) : X) = x)
    (hs' : ¬ ∃ s : X → N', ContinuousOn s (range e ∩ D) ∧ ∀ x ∈ range e ∩ D, (q' (s x) : X) = x) :
    ∃ φ : N → N', ∀ n, (q n : X) ∈ range e →
      ContinuousAt φ n ∧ q' (φ n) = q n ∧ ∀ m, q m = q n → φ m = φ n → m = n := by
  classical
  obtain ⟨s, -, hso, hqs, hsr, hse⟩ := hq.exists_log_lift h2 he heD hs
  obtain ⟨s', hsc', -, hqs', -, hse'⟩ := hq'.exists_log_lift h2' he heD hs'
  obtain ⟨a₀⟩ : Nonempty (Y × ℂ) := inferInstance
  let φ : N → N' := fun n => if h : ∃ a, s a = n then s' h.choose else s' a₀
  have hφ : ∀ a, φ (s a) = s' a := fun a => by
    have h : ∃ b, s b = s a := ⟨a, rfl⟩
    exact (dif_pos h).trans ((hse' _ _).2 ((hse _ _).1 h.choose_spec))
  refine ⟨φ, fun n hn => ?_⟩
  obtain ⟨a, rfl⟩ := hsr n hn
  refine ⟨?_, ?_, fun m hm h => ?_⟩
  · rw [ContinuousAt, hφ]
    refine Tendsto.mono_left ?_ (hso.nhds_le a)
    exact tendsto_map'_iff.2 ((hsc'.tendsto a).congr fun b => (hφ b).symm)
  · exact Subtype.ext (by rw [hφ, hqs', hqs])
  · obtain ⟨b, rfl⟩ := hsr m (hm ▸ hn)
    rw [hφ, hφ] at h
    exact (hse _ _).2 ((hse' _ _).1 h)

end IsCoveringMap
