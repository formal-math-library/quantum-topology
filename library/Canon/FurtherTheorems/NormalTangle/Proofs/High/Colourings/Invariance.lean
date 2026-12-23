/-
Isotopic framed tangles have the same number of colourings.
-/
import Canon.HigherFusion.Ribbon.Proofs.CurveFamily
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Schemes

/-!
# The number of colourings does not change under isotopies

## Main results

* `FieldTheoryResults.FramedCurves.numColourings_eq_of_isIsotopic`
-/

open Matrix hiding row
open Set Filter Topology Function InnerProductSpace FurtherNotions.SpinReduction HigherFusion.Ribbon
open FurtherTheorems FurtherTheorems.FramedCurves HigherBord

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The points of a family at heights near the unit interval. -/
def near (T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)) :
    Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :=
  T ∩ {y | y.1 height ∈ Ioo (-1 : ℝ) 2}

section Near

variable (h : IsFamily a b T f)
include h

theorem isFramedAt_near {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (hy : y ∈ near T) :
    IsFramedAt (near T) f y :=
  (h.framed y hy.1).congr (W := {y | y.1 height ∈ Ioo (-1 : ℝ) 2})
    (isOpen_Ioo.preimage (by fun_prop)) hy.2 (by rw [near, inter_assoc, inter_self]) fun _ _ => rfl

/-- The curves of a family in the cube are a family of curves. -/
theorem isCurveFamily_near : IsCurveFamily (near T) heightCLM 0 1 (-1) 2 where
  lt_left := by norm_num
  lt := one_pos
  lt_right := by norm_num
  mem_range y hy := hy.2
  submersion y hy := (isFramedAt_near h hy).submersive
  proper c d p q hc hd := by
    have hK : IsCompact (((WithLp.toLp 2 : (Fin (k + 2) → ℝ) → EuclideanSpace ℝ (Fin (k + 2))) ''
        Set.pi univ fun _ => Icc (-1 : ℝ) 2) ×ˢ Icc p q) :=
      ((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)).prod
        isCompact_Icc
    have h1 : near T ∩ (heightCLM ⁻¹' Icc c d) ×ˢ Icc p q =
        T ∩ (heightCLM ⁻¹' Icc c d) ×ˢ Icc p q := by
      ext y
      exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy =>
        ⟨⟨hy.1, hc.trans_le hy.2.1.1, hy.2.1.2.trans_lt hd⟩, hy.2⟩⟩
    rw [h1]
    refine hK.of_isClosed_subset (h.isClosed.inter
      ((isClosed_Icc.preimage heightCLM.continuous).prod isClosed_Icc)) fun y hy =>
        ⟨⟨y.1.ofLp, fun i _ => ?_, rfl⟩, hy.2.2⟩
    induction i using Fin.lastCases with
    | last => exact ⟨hc.le.trans hy.2.1.1, hy.2.1.2.trans hd.le⟩
    | cast i =>
      have h2 := h.mem_Ioo y hy.1 i
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  regular y hy hy' := by
    obtain ⟨s, hs⟩ : ∃ s, f y = signFrame s := by
      by_cases h0 : y.1 height ≤ 0
      · obtain ⟨l, -, -, hl⟩ := h.bottom y.2
        obtain ⟨p, hp, hyp⟩ := (hl y.1 h0).1.1 hy.1
        exact ⟨_, (hl y.1 h0).2 p hp hyp⟩
      · have h1 : 1 ≤ y.1 height := not_lt.1 fun h1 => hy' ⟨not_le.1 h0, h1⟩
        obtain ⟨l, -, -, hl⟩ := h.top y.2
        obtain ⟨p, hp, hyp⟩ := (hl y.1 h1).1.1 hy.1
        exact ⟨_, (hl y.1 h1).2 p hp hyp⟩
    have h1 := isFramedAt_near h hy
    obtain ⟨-, c, F, hc, hF, -, honto⟩ := id h1.submersive
    refine ⟨hy, c, F, hc, hF, fun _ _ => trivial, fun w _ => ?_⟩
    obtain ⟨v, hv, hv2⟩ := honto w.2 trivial
    refine ⟨v + (w.1 - v.1 height) • (up k, 0), ?_, Prod.ext ?_ ?_⟩
    · rw [map_add, map_smul, hv, isTangent_up h1 hs c F hF, smul_zero, add_zero]
    · show (v + (w.1 - v.1 height) • (up k, 0)).1 height = w.1
      simp [up]
    · show (v + (w.1 - v.1 height) • (up k, 0)).2 = w.2
      simpa using hv2

/-- The directions of the curves of a family. -/
theorem isFibreField_cross : IsFibreField (near T) fun y => cross (f y) := by
  refine ⟨continuous_cross.comp_continuousOn fun y hy =>
    (isFramedAt_near h hy).continuousWithinAt, fun y hy => ?_⟩
  have h1 := h.framed y hy.1
  refine ⟨cross_ne_zero h1.linearIndependent, ?_⟩
  have h2 := cross_mem_tangentSpace (M := h.curves y.2) (x := y.1) hy.1
  rw [h.curves_frameAt hy.1] at h2
  have h3 := h1.mem_tangentSpace_iff.1 h2
  exact fun c F hF => h3 c F (hF.congr_inter (W := {y | y.1 height ∈ Ioo (-1 : ℝ) 2})
    (isOpen_Ioo.preimage (by fun_prop)) hy.2 (by rw [near, inter_assoc, inter_self]))

end Near

/-- A moving point that is always one of finitely many other moving points, which do not meet, stays
with the same one. -/
theorem eq_of_forall_exists_eq {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X] {F : ℝ → X}
    {G : ι → ℝ → X} (hF : Continuous F) (hG : ∀ z, Continuous (G z))
    (hi : ∀ s, Injective fun z => G z s) (h : ∀ s, ∃ z, G z s = F s) {z : ι} {s₀ : ℝ}
    (h0 : F s₀ = G z s₀) (s : ℝ) : F s = G z s := by
  have h1 : {s | F s = G z s}ᶜ = ⋃ z' : {z' // z' ≠ z}, {s | F s = G z'.1 s} := by
    ext s
    rw [mem_compl_iff, mem_iUnion]
    constructor
    · intro hs
      obtain ⟨z', hz'⟩ := h s
      exact ⟨⟨z', fun hz => hs (hz ▸ hz'.symm)⟩, hz'.symm⟩
    · rintro ⟨⟨z', hz'⟩, hs⟩ hs'
      exact hz' (hi s (hs.symm.trans hs'))
  have h2 : IsClopen {s | F s = G z s} := ⟨isClosed_eq hF (hG z), isClosed_compl_iff.1
    (h1 ▸ isClosed_iUnion_of_finite fun z' => isClosed_eq hF (hG z'))⟩
  exact (Set.ext_iff.1 (h2.eq_univ ⟨s₀, h0⟩) s).2 (mem_univ s)

theorem continuous_place (t : ℝ) :
    Continuous fun r => (place r t : EuclideanSpace ℝ (Fin (k + 2))) := by
  rw [funext fun r => place_eq r t]
  fun_prop

/-- **Families have constant schemes.** -/
theorem exists_forall_isScheme (h : IsFamily a b T f) : ∃ (m n : ℕ)
    (e : Fin m × Bool ≃ Fin a.length ⊕ Fin b.length) (ω : Fin m ⊕ Fin n → ℤˣ), ∀ u,
      ∃ (p : Fin a.length → ℝ) (q : Fin b.length → ℝ) (T' : Set (EuclideanSpace ℝ (Fin (k + 2))))
        (arc : Fin m → ℝ → EuclideanSpace ℝ (Fin (k + 2)))
        (circle : Fin n → ℝ → EuclideanSpace ℝ (Fin (k + 2))),
        IsScheme (h.curves u) p q T' arc circle e ω := by
  have hv := isFibreField_cross h
  obtain ⟨P⟩ := (isCurveFamily_near h).nonempty_slice_slabCurves hv (w := up k) (by simp [up]) 0
  obtain ⟨A, C, hA, hC, -, -, hP, -⟩ := (isCurveFamily_near h).exists_param_family hv 0 P
  obtain ⟨p, hp, hp', hpT⟩ := h.exists_positions h.bottom (t := -1) (by simp)
  obtain ⟨q, hq, hq', hqT⟩ := h.exists_positions h.top (t := 2) (by simp)
  have hpos : ∀ u, HasPositions (h.curves u) (fun i => p i u) fun i => q i u := fun u => by
    refine ⟨hp' u, hq' u, fun x hx => ⟨(hpT u x hx).1, fun i hi => ?_⟩,
      fun x hx => ⟨(hqT u x hx).1, fun i hi => ?_⟩⟩
    · rw [h.curves_frameAt ((hpT u x hx).1.2 ⟨i, hi⟩)]
      exact (hpT u x hx).2 i hi
    · rw [h.curves_frameAt ((hqT u x hx).1.2 ⟨i, hi⟩)]
      exact (hqT u x hx).2 i hi
  have hsub : ∀ u, slice (near T) u ⊆ (h.curves u).carrier := fun u x hx => hx.1
  have hsub' : ∀ u, (h.curves u).carrier ∩ heightCLM ⁻¹' Icc (0 : ℝ) 1 ⊆ slice (near T) u :=
    fun u x hx => ⟨hx.1, by
      have h1 := hx.2.1
      have h2 := hx.2.2
      constructor <;> simp at h1 h2 ⊢ <;> linarith⟩
  have hP' : ∀ u, IsSlabParam (slice (near T) u) heightCLM 0 1
      (fun x => cross ((h.curves u).frameAt x)) (fun i t => A i (u, t)) fun j t => C j (u, t) :=
    fun u => { hP u with
      arc_forward := fun i t ht => by
        rw [h.curves_frameAt ((hP u).arc_mem i t).1]
        exact (hP u).arc_forward i t ht
      circle_forward := fun j t => by
        rw [h.curves_frameAt (((Set.ext_iff.1 (hP u).union_eq _).1
          (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1).1]
        exact (hP u).circle_forward j t }
  obtain ⟨e, he⟩ := exists_ends (hpos 0) (hsub 0) (hsub' 0) (hP' 0)
  have he' : ∀ u i ε, A i (u, beyond ε 0) =
      endPoint (fun i => p i u) (fun i => q i u) (e (i, ε)) := fun u i ε => by
    refine eq_of_forall_exists_eq (F := fun u => A i (u, beyond ε 0))
      (G := fun z u => endPoint (fun i => p i u) (fun i => q i u) z)
      ((hA i).continuous.comp (by fun_prop)) (fun z => ?_) (fun u => (hpos u).injective_endPoint)
      (fun u => (hpos u).exists_endPoint (hsub u ((hP u).arc_mem i _)) ?_) (he i ε) u
    · rcases z with r | r
      · exact (continuous_place 0).comp (hp r).continuous
      · exact (continuous_place 1).comp (hq r).continuous
    · cases ε
      · simpa using (hP u).arc_zero i
      · simpa using (hP u).arc_one i
  obtain ⟨ω, hω⟩ := exists_isScheme_of_isParam (hpos 0) (hsub 0) (hsub' 0) (hP' 0) he
  have hturn : ∀ {B : ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))}, Continuous B →
      (∀ u t, B (u, t) ∈ slice (near T) u) → ((∀ u, (f (B (u, 1), u) = f (B (0, 1), 0)) ∧
        f (B (u, 0), u) = f (B (0, 0), 0)) ∨ ∀ u, B (u, 1) = B (u, 0)) → ∀ {r},
      HasTurning (fun t => completion ((h.curves 0).frameAt (B (0, t)))) r → ∀ u,
        HasTurning (fun t => completion ((h.curves u).frameAt (B (u, t)))) r := by
    intro B hB hBT hB1 r hr u
    have h1 : ∀ u t, (h.curves u).frameAt (B (u, t)) = f (B (u, t), u) := fun u t =>
      h.curves_frameAt (hBT u t).1
    have h2 : Continuous fun x : ℝ × ℝ => f (B x, x.1) :=
      ContinuousOn.comp_continuous (s := T) (fun y hy => (h.framed y hy).continuousWithinAt)
        (hB.prodMk continuous_fst) fun x => (hBT _ _).1
    have h3 : ∀ x : ℝ × ℝ, LinearIndependent ℝ (f (B x, x.1)) := fun x =>
      (h.framed _ (hBT _ _).1).linearIndependent
    simp only [h1] at hr ⊢
    refine HasTurning.of_homotopy_of_ends (H := fun x => completion (f (B x, x.1)))
      (continuousOn_completion.comp_continuous h2 h3) (fun x => completion_mem (h3 x)) ?_ hr u
    rcases hB1 with h4 | h4
    · exact .inl fun s => ⟨congrArg completion (h4 s).1, congrArg completion (h4 s).2⟩
    · exact .inr fun s => by simp only [h4]
  refine ⟨_, _, e, ω, fun u => ⟨_, _, _, _, _, hpos u, hsub u, hsub' u, hP' u, he' u, fun i => ?_,
    fun j => ?_⟩⟩
  · refine hturn (hA i).continuous (fun u t => (hP u).arc_mem i t) (.inl fun u => ?_)
      (hω.hasTurning_arc i) u
    have h1 : ∀ u ε, f (A i (u, beyond ε 0), u) = endFrame (e (i, ε)) := fun u ε => by
      rw [← h.curves_frameAt (hsub u ((hP u).arc_mem i _)), he', ((hpos u).endPoint_mem _).2]
    have h2 : ∀ u, f (A i (u, 1), u) = endFrame (e (i, true)) := fun u => by simpa using h1 u true
    have h3 : ∀ u, f (A i (u, 0), u) = endFrame (e (i, false)) := fun u => by simpa using h1 u false
    exact ⟨by rw [h2, h2], by rw [h3, h3]⟩
  · exact hturn (hC j).continuous (fun u t => ((Set.ext_iff.1 (hP u).union_eq _).1
      (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1) (.inr fun u => by
        simpa using (hP u).circle_periodic j 0) (hω.hasTurning_circle j) u

/-- The lists of colours at the ends have the right lengths. -/
theorem length_eq_of_numColourings_ne_zero {M : FramedCurves k a b} {S : Type*} [MulAction ℤˣ S]
    {x y : List S} (h : numColourings M x y ≠ 0) : x.length = a.length ∧ y.length = b.length := by
  obtain ⟨⟨c, rfl, rfl⟩⟩ := (Nat.card_ne_zero.1 h).1
  exact ⟨by simpa using congrArg List.length (isRow_bottom M).map_eq,
    by simpa using congrArg List.length (isRow_top M).map_eq⟩

theorem exists_ofFn_eq {S : Type*} {x : List S} {n : ℕ} (h : x.length = n) :
    ∃ f : Fin n → S, List.ofFn f = x := by
  subst h
  exact ⟨x.get, List.ofFn_get x⟩

/-- **Isotopic framed tangles have the same numbers of colourings.** -/
theorem numColourings_eq_of_isIsotopic {M N : FramedCurves k a b} (h : M.IsIsotopic N) {S : Type*}
    [MulAction ℤˣ S] (x y : List S) : numColourings M x y = numColourings N x y := by
  obtain ⟨T, f, hT, hM, hN⟩ := h.exists_isFamily
  obtain rfl := hT.curves_eq_of_has hM
  obtain rfl := hT.curves_eq_of_has hN
  by_cases hxy : x.length = a.length ∧ y.length = b.length
  · obtain ⟨m, n, e, ω, hs⟩ := exists_forall_isScheme hT
    obtain ⟨p, q, T', arc, circle, h0⟩ := hs 0
    obtain ⟨p', q', T'', arc', circle', h1⟩ := hs 1
    obtain ⟨x, rfl⟩ := exists_ofFn_eq hxy.1
    obtain ⟨y, rfl⟩ := exists_ofFn_eq hxy.2
    rw [h0.numColourings_eq, h1.numColourings_eq]
  · rw [not_imp_comm.1 length_eq_of_numColourings_ne_zero hxy,
      not_imp_comm.1 length_eq_of_numColourings_ne_zero hxy]

end FieldTheoryResults.FramedCurves
