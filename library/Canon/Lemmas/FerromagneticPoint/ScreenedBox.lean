/-
A box on the torus that is screened by four constant paths.
-/
import Canon.Lemmas.FerromagneticPoint.LongCrossings
import Canon.Lemmas.FerromagneticPoint.Ring
import Canon.Lemmas.FerromagneticPoint.ToldRegions
import Canon.Lemmas.FerromagneticPoint.TorusLayers

/-!
# A screened box

The difference of the truth and a sample of the posterior is screened from a box on the torus if it
is constant along long paths through the four rectangles between this box and a larger one: the four
paths meet and make a ring around the box.  If the bonds tell the left side of rectangles from their
right side well enough, then such paths exist with high probability.

## Main results

* `AdditionalLemmas.RandomBond.isScreened_box`: four paths screen a box.
* `AdditionalLemmas.RandomBond.exists_pairProb_not_isScreened_box_le`: a large box is screened with high
  probability.
-/

open Finset
open scoped Classical
open ComparisonTheorems.RandomBond
open ToricCode (edgeFaces)

namespace AdditionalLemmas.RandomBond

section Network

variable {V E : Type*} {ends : E → V × V}

/-- A larger window contains more paths. -/
theorem linked_mono {W W' : Set V} (hW : W ⊆ W') {P : V → Prop} {u v : V}
    (h : Linked ends W P u v) : Linked ends W' P u v :=
  Relation.ReflTransGen.mono
    (fun _ _ h => ⟨h.1, h.2.imp fun _ he => ⟨inside_mono hW he.1, he.2⟩⟩) _ _ h

/-- A path into `U` that does not pass from the side `A i` to the side `B i` of any set `R i` stays
in these sets. -/
theorem exists_linked_of_barriers {ι : Type*} {U : Set V} {R A B : ι → Set V} {P : V → Prop}
    (hU : ∀ e u v, ends e = (u, v) ∨ ends e = (v, u) → u ∉ U → v ∈ U → ∃ i, v ∈ A i)
    (hR : ∀ i e u v, ends e = (u, v) ∨ ends e = (v, u) → u ∈ R i → v ∈ U → v ∈ R i ∨ u ∈ B i)
    (hA : ∀ i, A i ⊆ R i) (hP : ∀ i, ∀ u ∈ A i, ∀ v ∈ B i, ¬Linked ends (R i) P u v) {u v : V}
    (hu : u ∉ U) (h : Linked ends Set.univ P u v) (hv : v ∈ U) :
    ∃ i, v ∈ R i ∧ ∃ w ∈ A i, Linked ends (R i) P w v := by
  induction h with
  | refl => exact absurd hv hu
  | @tail v v' _ h ih =>
    obtain ⟨h', e, -, he⟩ := h
    by_cases hv' : v ∈ U
    · obtain ⟨i, hi, w, hw, hwv⟩ := ih hv'
      have hi' := (hR i e v v' he hi hv).resolve_right fun h => hP i w hw v h hwv
      refine ⟨i, hi', w, hw, hwv.tail ⟨h', e, ?_, he⟩⟩
      rcases he with he | he <;> simp [inside, he, hi, hi']
    · obtain ⟨i, hi⟩ := hU e v v' he hv' hv
      exact ⟨i, hA i hi, v', hi, .refl⟩

/-- What is screened from a region by another one is screened from a smaller one by a larger one. -/
theorem IsScreened.mono {U₁ U₂ U₁' U₂' : Set V} {τ : V → ZMod 2} (h : IsScreened ends U₁ U₁' τ)
    (hU : U₂ ⊆ U₁) (hU' : U₁' ⊆ U₂') : IsScreened ends U₂ U₂' τ := by
  obtain ⟨σ, h₀, h₁, a, ha⟩ := h
  exact ⟨σ, fun v hv => h₀ v fun hv' => hv (hU' hv'), h₁, a, fun v hv => ha v (hU hv)⟩

/-- Symmetries of the network keep what is screened. -/
theorem IsScreened.of_comp {U U' : Set V} {τ : V → ZMod 2} (φ : V ≃ V) (ψ : E ≃ E)
    (hends : ∀ e, ends (ψ e) = Prod.map φ φ (ends e))
    (h : IsScreened ends (φ ⁻¹' U) (φ ⁻¹' U') (τ ∘ φ)) : IsScreened ends U U' τ := by
  obtain ⟨σ, h₀, h₁, a, ha⟩ := h
  refine ⟨σ ∘ φ.symm, fun v hv => h₀ _ (by simpa), fun e he => ?_, a, fun v hv => ?_⟩
  · have := h₁ (ψ.symm e)
    have h2 := hends (ψ.symm e)
    rw [ψ.apply_symm_apply] at h2
    simp only [cut_apply, h2, Prod.map_fst, Prod.map_snd, Function.comp_apply,
      φ.symm_apply_apply] at he this ⊢
    exact this he
  · simpa using ha (φ.symm v) (by simpa)

end Network

variable {L : ℕ} [NeZero L] {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : ℕ}

/-- The coordinates of two neighbours. -/
theorem val_of_edgeFaces (hL : 1 < L) {e : ZMod L × ZMod L × Fin 2} {u v : ZMod L × ZMod L}
    (h : edgeFaces L e = (u, v) ∨ edgeFaces L e = (v, u)) :
    u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val ∨
        u.2.val = 0 ∧ v.2.val + 1 = L ∨ v.2.val = 0 ∧ u.2.val + 1 = L) ∨
      u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val ∨
        u.1.val = 0 ∧ v.1.val + 1 = L ∨ v.1.val = 0 ∧ u.1.val + 1 = L) := by
  have := val_edgeFaces hL e
  rcases h with h | h <;> rw [h] at this <;> dsimp only at this <;> omega

/-- **A ring.** Constant paths through the four rectangles between two boxes meet and screen the
inner box. -/
theorem isScreened_box (hx₁ : x₁ < x₂) (hx₂ : x₂ ≤ x₃) (hx₃ : x₃ < x₄) (hx₄ : x₄ + 2 ≤ L)
    (hy₁ : y₁ < y₂) (hy₂ : y₂ ≤ y₃) (hy₃ : y₃ < y₄) (hy₄ : y₄ + 2 ≤ L)
    {τ : ZMod L × ZMod L → ZMod 2}
    (h₁ : ∃ a, ∃ u ∈ box L x₁ x₂ y₁ y₁, ∃ v ∈ box L x₁ x₂ y₄ y₄,
      Linked (edgeFaces L) (box L x₁ x₂ y₁ y₄) (fun w => τ w = a) u v)
    (h₂ : ∃ a, ∃ u ∈ box L x₃ x₄ y₁ y₁, ∃ v ∈ box L x₃ x₄ y₄ y₄,
      Linked (edgeFaces L) (box L x₃ x₄ y₁ y₄) (fun w => τ w = a) u v)
    (h₃ : ∃ a, ∃ u ∈ box L x₁ x₁ y₁ y₂, ∃ v ∈ box L x₄ x₄ y₁ y₂,
      Linked (edgeFaces L) (box L x₁ x₄ y₁ y₂) (fun w => τ w = a) u v)
    (h₄ : ∃ a, ∃ u ∈ box L x₁ x₁ y₃ y₄, ∃ v ∈ box L x₄ x₄ y₃ y₄,
      Linked (edgeFaces L) (box L x₁ x₄ y₃ y₄) (fun w => τ w = a) u v) :
    IsScreened (edgeFaces L) (box L x₂ x₃ y₂ y₃) (box L x₁ x₄ y₁ y₄) τ := by
  obtain ⟨a, u₁, hu₁, v₁, hv₁, h₁⟩ := h₁
  obtain ⟨b, u₂, hu₂, v₂, hv₂, h₂⟩ := h₂
  obtain ⟨c, u₃, hu₃, v₃, hv₃, h₃⟩ := h₃
  obtain ⟨d, u₄, hu₄, v₄, hv₄, h₄⟩ := h₄
  have hbox {x₁' x₂' y₁' y₂' x₁ x₂ y₁ y₂ : ℕ} (h1 : x₁ ≤ x₁') (h2 : x₂' ≤ x₂) (h3 : y₁ ≤ y₁')
      (h4 : y₂' ≤ y₂) : box L x₁' x₂' y₁' y₂' ⊆ box L x₁ x₂ y₁ y₂ := fun v hv => by
    rw [mem_box] at hv ⊢
    omega
  -- the four paths have the same value
  have h5 {u v u' v' : ZMod L × ZMod L} {a b : ZMod 2} {W W' : Set (ZMod L × ZMod L)}
      (hu : u ∈ box L x₁ x₁ y₁ y₄) (hv : v ∈ box L x₄ x₄ y₁ y₄) (hu' : u' ∈ box L x₁ x₄ y₁ y₁)
      (hv' : v' ∈ box L x₁ x₄ y₄ y₄) (hW : W ⊆ box L x₁ x₄ y₁ y₄) (hW' : W' ⊆ box L x₁ x₄ y₁ y₄)
      (h : Linked (edgeFaces L) W (fun w => τ w = a) u v)
      (h' : Linked (edgeFaces L) W' (fun w => τ w = b) u' v') : a = b := by
    obtain ⟨w, hw, hw'⟩ := exists_of_linked_of_linked (by omega) (by omega) hx₄ hy₄ hu hv hu' hv'
      (linked_mono hW h) (linked_mono hW' h')
    exact hw.symm.trans hw'
  obtain rfl : c = a := h5 (hbox le_rfl le_rfl le_rfl (by omega) hu₃)
    (hbox le_rfl le_rfl le_rfl (by omega) hv₃) (hbox le_rfl (by omega) le_rfl le_rfl hu₁)
    (hbox le_rfl (by omega) le_rfl le_rfl hv₁) (hbox le_rfl le_rfl le_rfl (by omega))
    (hbox le_rfl (by omega) le_rfl le_rfl) h₃ h₁
  obtain rfl : c = b := h5 (hbox le_rfl le_rfl le_rfl (by omega) hu₃)
    (hbox le_rfl le_rfl le_rfl (by omega) hv₃) (hbox (by omega) le_rfl le_rfl le_rfl hu₂)
    (hbox (by omega) le_rfl le_rfl le_rfl hv₂) (hbox le_rfl le_rfl le_rfl (by omega))
    (hbox (by omega) le_rfl le_rfl le_rfl) h₃ h₂
  obtain rfl : d = c := h5 (hbox le_rfl le_rfl (by omega) le_rfl hu₄)
    (hbox le_rfl le_rfl (by omega) le_rfl hv₄) (hbox le_rfl (by omega) le_rfl le_rfl hu₁)
    (hbox le_rfl (by omega) le_rfl le_rfl hv₁) (hbox le_rfl le_rfl (by omega) le_rfl)
    (hbox le_rfl (by omega) le_rfl le_rfl) h₄ h₁
  -- no other path passes
  have key : ∀ u ∉ box L x₁ x₄ y₁ y₄, ∀ v ∈ box L x₂ x₃ y₂ y₃,
      ¬Linked (edgeFaces L) Set.univ (fun w => τ w ≠ d) u v := fun u hu v hv h => by
    have hP : ∀ i, ∀ u ∈ (![box L x₁ x₁ y₁ y₄, box L x₄ x₄ y₁ y₄, box L x₁ x₄ y₁ y₁,
        box L x₁ x₄ y₄ y₄] : Fin 4 → _) i, ∀ v ∈ (![box L x₂ x₂ y₁ y₄, box L x₃ x₃ y₁ y₄,
          box L x₁ x₄ y₂ y₂, box L x₁ x₄ y₃ y₃] : Fin 4 → _) i, ¬Linked (edgeFaces L)
            ((![box L x₁ x₂ y₁ y₄, box L x₃ x₄ y₁ y₄, box L x₁ x₄ y₁ y₂, box L x₁ x₄ y₃ y₄] :
              Fin 4 → _) i) (fun w => τ w ≠ d) u v := fun i => by
      fin_cases i
      · exact (not_linked_of_linked hx₁ (by omega) (by omega) hy₄ hu₁ hv₁ h₁).1
      · exact (not_linked_of_linked hx₃ (by omega) (by omega) hy₄ hu₂ hv₂ h₂).2
      · intro u hu v hv h
        obtain ⟨w, hw, hw'⟩ := exists_of_linked_of_linked (by omega) hy₁ hx₄ (by omega) hu₃ hv₃ hu
          hv h₃ h
        exact hw' hw
      · intro u hu v hv h
        obtain ⟨w, hw, hw'⟩ := exists_of_linked_of_linked (by omega) hy₃ hx₄ (by omega) hu₄ hv₄ hv
          hu h₄ h.symm
        exact hw' hw
    have key := exists_linked_of_barriers (U := box L x₁ x₄ y₁ y₄)
      (fun e u v he hu hv => ?_) (fun i e u v he hu hv => ?_) (fun i => ?_) hP hu h
      (hbox (by omega) (by omega) (by omega) (by omega) hv)
    · obtain ⟨i, hi, w, hw, hwv⟩ := key
      refine hP i w hw v ?_ hwv
      rw [mem_box] at hv
      fin_cases i <;> simp [mem_box] at hi ⊢ <;> omega
    · have := val_of_edgeFaces (by omega) he
      rw [mem_box] at hu hv
      obtain h6 | h6 | h6 | h6 : v.1.val = x₁ ∨ v.1.val = x₄ ∨ v.2.val = y₁ ∨ v.2.val = y₄ := by
        omega
      exacts [⟨0, ⟨h6.ge, h6.le⟩, hv.2⟩, ⟨1, ⟨h6.ge, h6.le⟩, hv.2⟩, ⟨2, hv.1, h6.ge, h6.le⟩,
        ⟨3, hv.1, h6.ge, h6.le⟩]
    · have := val_of_edgeFaces (by omega) he
      rw [mem_box] at hv
      fin_cases i <;> simp [mem_box] at hu ⊢ <;> omega
    · fin_cases i <;> exact hbox (by omega) (by omega) (by omega) (by omega)
  refine ⟨behind (edgeFaces L) Set.univ (box L x₁ x₄ y₁ y₄)ᶜ τ d,
    fun v hv => behind_eq_zero fun _ => hv, fun e he => ?_, d, fun v hv => ?_⟩
  · rwa [← (cut_behind (W := Set.univ) ⟨Set.mem_univ _, Set.mem_univ _⟩).resolve_left he]
  · rw [behind_eq (A := (box L x₁ x₄ y₁ y₄)ᶜ) (Set.mem_univ v) fun u hu => key u hu v hv]
    linear_combination CharTwo.add_self_eq_zero (τ v)

/-- The coordinates of a face near another one. -/
theorem natAbs_valMinAbs_sub_le_iff {n k : ℕ} (hkn : k ≤ n) (hn : n + k < L) (x : ZMod L) :
    (x - n).valMinAbs.natAbs ≤ k ↔ n ≤ x.val + k ∧ x.val ≤ n + k := by
  constructor
  · intro h
    have h1 : ((n + (x - n).valMinAbs : ℤ) : ZMod L) = x := by
      push_cast
      exact add_sub_cancel _ _
    have h2 : (x.val : ℤ) = n + (x - n).valMinAbs := by
      rw [← Int.emod_eq_of_lt (b := L) (show 0 ≤ n + (x - n).valMinAbs by omega) (by omega),
        ← ZMod.val_intCast, h1]
    omega
  · intro h
    have h1 : (x - n).valMinAbs = x.val - n := by
      refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by constructor <;> omega⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
    omega

omit [NeZero L] in
/-- **One box on the torus.** Suppose that the bonds in one rectangle twice as long as high tell its
left side from its right side well enough.  Then the difference of the truth and the sample is
screened from a large box with high probability. -/
theorem exists_pairProb_not_isScreened_box_le {q : ℝ} {b : ℕ} (hq : 0 < q ∧ q < 1) (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) {η : ℝ}
    (hη : 0 < η) : ∃ N, ∀ R ≥ N, ∀ (L : ℕ) [NeZero L], 4 * R + 2 ≤ L → ∀ u,
      pairProb (noise fun _ => q) (cut (edgeFaces L)) (fun x s => ¬IsScreened (edgeFaces L)
        {w | radius (w - u) ≤ R} {w | radius (w - u) ≤ 2 * R} (x + s)) ≤ η := by
  obtain ⟨N₁, hN₁⟩ := exists_pairProb_row_le hq hb h (show 0 < η / 4 by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_pairProb_column_le hq hb h (show 0 < η / 4 by positivity)
  refine ⟨N₁ + N₂ + 1, fun R hR L _ hL u => ?_⟩
  -- the box is moved to a place far from the seam
  obtain ⟨z, hz⟩ : ∃ z, ∀ w, w + z - u = w - (((2 * R : ℕ) : ZMod L), ((2 * R : ℕ) : ZMod L)) :=
    ⟨u - (((2 * R : ℕ) : ZMod L), ((2 * R : ℕ) : ZMod L)), fun w => by abel⟩
  have hψ : ∀ e, edgeFaces L ((Equiv.addRight z.1).prodCongr
      ((Equiv.addRight z.2).prodCongr (Equiv.refl _)) e) =
        Prod.map (Equiv.addRight z) (Equiv.addRight z) (edgeFaces L e) := fun ⟨x, y, i⟩ => by
    fin_cases i
    · exact Prod.ext rfl (Prod.ext rfl (sub_add_eq_add_sub y 1 z.2).symm)
    · exact Prod.ext rfl (Prod.ext (sub_add_eq_add_sub x 1 z.1).symm rfl)
  have hw : ∀ (k : ℕ), k ≤ 2 * R → ∀ w, radius (w + z - u) ≤ k ↔
      w ∈ box L (2 * R - k) (2 * R + k) (2 * R - k) (2 * R + k) := fun k hk w => by
    rw [hz, radius, max_le_iff, mem_box]
    have h1 := natAbs_valMinAbs_sub_le_iff hk (by omega) w.1
    have h2 := natAbs_valMinAbs_sub_le_iff hk (by omega) w.2
    exact (h1.and h2).trans (by omega)
  have hr := fun r => pairProb_symmetry (p := fun _ => q) _ _ hψ (fun _ => rfl) r
  have key {r r₁ r₂ r₃ r₄ : (ZMod L × ZMod L → ZMod 2) → (ZMod L × ZMod L → ZMod 2) → Prop}
      (h₁ : pairProb (noise fun _ => q) (cut (edgeFaces L)) r₁ ≤ η / 4)
      (h₂ : pairProb (noise fun _ => q) (cut (edgeFaces L)) r₂ ≤ η / 4)
      (h₃ : pairProb (noise fun _ => q) (cut (edgeFaces L)) r₃ ≤ η / 4)
      (h₄ : pairProb (noise fun _ => q) (cut (edgeFaces L)) r₄ ≤ η / 4)
      (h : ∀ x s, r x s → r₁ x s ∨ r₂ x s ∨ r₃ x s ∨ r₄ x s) :
      pairProb (noise fun _ => q) (cut (edgeFaces L)) r ≤ η := by
    refine (pairProb_le_sum (noise_nonneg (fun _ => hq.1.le) fun _ => hq.2.le) (J := univ)
      (R := ![r₁, r₂, r₃, r₄]) fun x s hxs => ?_).trans ?_
    · obtain h | h | h | h := h x s hxs
      exacts [⟨0, mem_univ _, h⟩, ⟨1, mem_univ _, h⟩, ⟨2, mem_univ _, h⟩, ⟨3, mem_univ _, h⟩]
    · rw [Fin.sum_univ_four]
      exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by ring)
  refine key
    ((hr _).trans_le (hN₂ R (by omega) L 0 R 0 (4 * R) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)))
    ((hr _).trans_le (hN₂ R (by omega) L (3 * R) (4 * R) 0 (4 * R) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)))
    ((hr _).trans_le (hN₁ R (by omega) L 0 (4 * R) 0 R (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)))
    ((hr _).trans_le (hN₁ R (by omega) L 0 (4 * R) (3 * R) (4 * R) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega))) fun x s hxs => ?_
  by_contra! hc
  refine hxs (.of_comp _ _ hψ ((isScreened_box (τ := (x + s) ∘ Equiv.addRight z) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc.1 hc.2.1
      hc.2.2.1 hc.2.2.2).mono (fun w h => ?_) fun w h => ?_))
  · have := (hw R (by omega) w).1 h
    rw [mem_box] at this ⊢
    omega
  · refine (hw (2 * R) le_rfl w).2 ?_
    rw [mem_box] at h ⊢
    omega

end AdditionalLemmas.RandomBond
