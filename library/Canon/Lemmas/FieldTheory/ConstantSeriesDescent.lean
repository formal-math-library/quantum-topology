/-
Weiss descent of series with a constant term alone.
-/
import Canon.Lemmas.FieldTheory.SeriesDescent

/-!
# Weiss descent of constant series

Descent of formal series is asked up to terms of high degree.  When the series have a term of
degree zero alone nothing is neglected: it says that for every Weiss cover the map of the Čech
complex to the complex of the whole is a quasi-isomorphism.

## Main results

* `SatisfiesWeissDescent.d_mem`: the differential of an element is an element.
* `satisfiesWeissDescent_iff_isCosheaf`: descent of constant series.
-/

open TopologicalSpace WeissDescent

universe v w

variable {X : Type w} [TopologicalSpace X]

/-- A quasi-isomorphism stays one when the differential of the target is changed outside its
pieces. -/
theorem IsQuasiIsoOn.congr_target {A B : Type*} [AddCommGroup A] [AddCommGroup B] {C : ℤ → Set A}
    {dC : ℤ → A → A} {D : ℤ → Set B} {dD dD' : ℤ → B → B} {f : A → B}
    (h : IsQuasiIsoOn C dC D dD f) (hD : ∀ m, Set.EqOn (dD' m) (dD m) (D m)) :
    IsQuasiIsoOn C dC D dD' f where
  source := h.source
  target :=
    { zero_mem := h.target.zero_mem
      sub_mem := h.target.sub_mem
      d_mem := fun m a ha => (hD m ha).symm ▸ h.target.d_mem m a ha
      d_sub := fun m a ha b hb => by
        rw [hD m (h.target.sub_mem m a ha b hb), hD m ha, hD m hb, h.target.d_sub m a ha b hb]
      d_d := fun m a ha => by
        rw [hD m ha, hD _ (h.target.d_mem m a ha), h.target.d_d m a ha] }
  map_mem := h.map_mem
  map_sub := h.map_sub
  map_d m c hc := by rw [hD m (h.map_mem m c hc), h.map_d m c hc]
  exists_cocycle m x hx h0 := by
    obtain ⟨c, hc, hc0, y, hy, e⟩ := h.exists_cocycle m x hx ((hD m hx).symm.trans h0)
    exact ⟨c, hc, hc0, y, hy, e.trans (hD _ hy).symm⟩
  exists_primitive m c hc h0 y hy e := h.exists_primitive m c hc h0 y hy (e.trans (hD _ hy))

namespace WeissDescent.IsCosheaf

variable {A : Type v} [AddCommGroup A] {S : Opens X → ℤ → Set A} {d d' : A → A}

/-- A cosheaf has a complex on each open. -/
theorem isComplexOn (h : IsCosheaf S d) (U : Opens X) : IsComplexOn (S U) fun _ => d :=
  (h U PUnit (fun _ => U) ⟨fun _ => le_rfl, fun _ hs => ⟨PUnit.unit, hs⟩⟩).target

/-- A cosheaf stays one when its differential is changed outside its elements. -/
theorem of_eqOn (h : IsCosheaf S d) (hd : ∀ U q, Set.EqOn d' d (S U q)) : IsCosheaf S d' :=
  fun U ι V hV => ((h U ι V hV).congr
    (fun _ _ hc => funext fun p => funext fun i => congrArg (· + _) (hd _ _ (hc.1 p i)))
    fun _ _ _ => rfl).congr_target (hd U)

/-- The zero complexes are a cosheaf. -/
theorem zero (hd : d 0 = 0) : IsCosheaf (fun (_ : Opens X) _ => {0}) d := fun U ι V _ => by
  have hC (m : ℤ) : {c : CechFamily A ι | IsCechCochain (fun _ _ => {0}) V m c} = {0} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨fun _ _ => rfl, by simp⟩,
      fun c hc => funext fun p => funext (hc.1 p)⟩
  have h0 (m : ℤ) : cechDifferential d m (0 : CechFamily A ι) = 0 := by
    funext p i
    simp [cechDifferential, hd]
  simp only [hC]
  constructor
  · constructor <;> simp [h0]
  · constructor <;> simp [hd]
  all_goals simp [h0, hd, cechAugmentation]

end WeissDescent.IsCosheaf

variable {P : ℕ → Type v} [∀ j, AddCommGroup (P j)] {S : Opens X → ℤ → Set ((j : ℕ) → P j)}
  {d : ((j : ℕ) → P j) → (j : ℕ) → P j}

/-- The differential of an element is an element. -/
theorem SatisfiesWeissDescent.d_mem (h : SatisfiesWeissDescent S d) {U : Opens X} {q : ℤ}
    {x : (j : ℕ) → P j} (hx : x ∈ S U q) : d x ∈ S U (q + 1) :=
  (h.mem_iff U _ _).2 fun k => by
    obtain ⟨y, hy, e⟩ := ((h.isCosheaf k).isComplexOn U).d_mem q _ ⟨x, hx, rfl⟩
    rw [h.truncate_d U q x hx k, ← e]
    exact (h.mem_iff U _ y).1 hy k

/-- **Descent of constant series.**  A precosheaf of complexes of series which have a term of degree
zero alone satisfies descent if and only if for every Weiss cover of an open the map of the Čech
complex to the complex of the open is a quasi-isomorphism. -/
theorem satisfiesWeissDescent_iff_isCosheaf (hS : ∀ U q, ∀ x ∈ S U q, ∀ j, j ≠ 0 → x j = 0) :
    SatisfiesWeissDescent S d ↔ IsCosheaf S d := by
  have h0 (x : (j : ℕ) → P j) : truncate 0 x = 0 := funext fun j => if_neg j.not_lt_zero
  have ht {x : (j : ℕ) → P j} (hx : ∀ j, j ≠ 0 → x j = 0) (k : ℕ) : truncate (k + 1) x = x :=
    funext fun j => by
      rcases j with _ | j
      · exact if_pos k.succ_pos
      · simp [truncate, hx]
  have hi (k : ℕ) : (fun U q => truncate (k + 1) '' S U q) = S := funext fun U => funext fun q =>
    (Set.image_congr fun x hx => ht (hS U q x hx) k).trans (Set.image_id' _)
  refine ⟨fun h => ?_, fun h => ⟨fun k => ?_, fun U q x => ⟨fun hx k => ?_, fun hx => ?_⟩,
    fun U q x hx k => ?_⟩⟩
  · have h1 := h.isCosheaf 1
    rw [hi 0] at h1
    exact h1.of_eqOn fun U q x hx => (ht (hS _ _ _ (h.d_mem hx)) 0).symm
  · rcases k with _ | k
    · have e : (fun U q => truncate 0 '' S U q) = fun _ _ => {0} :=
        funext fun U => funext fun q => by
          simpa only [h0] using Set.Nonempty.image_const ⟨0, (h.isComplexOn U).zero_mem q⟩ 0
      exact e ▸ IsCosheaf.zero (h0 _)
    · rw [hi k]
      exact h.of_eqOn fun U q x hx => ht (hS _ _ _ ((h.isComplexOn U).d_mem q x hx)) k
  · rcases k with _ | k
    · exact h0 x ▸ (h.isComplexOn U).zero_mem q
    · exact (ht (hS U q x hx) k).symm ▸ hx
  · have hx0 (j : ℕ) (hj : j ≠ 0) : x j = 0 := by
      simpa [truncate] using hS U q _ (hx (j + 1)) j hj
    exact ht hx0 0 ▸ hx 1
  · rcases k with _ | k
    · rw [h0, h0]
    · rw [ht (hS U q x hx)]
