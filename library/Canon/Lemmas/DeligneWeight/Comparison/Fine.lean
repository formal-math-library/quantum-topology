/-
The Čech complex of a fine complex with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.CechComplex

/-!
# Fine complexes with local conditions

A complex with local conditions is fine if for each choice of neighbourhoods of the points its
elements can be glued from elements given near the points, as differential forms can with a
partition of unity.  The cohomology of its Čech complex is that of the complex itself.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.IsFine F`: the complex `F` is fine.
* `FurtherNotions.DeligneWeight.LocalComplex.constHom F`: the elements of `F` as constant Čech cochains.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.IsFine.bijectiveBetween_constHom`,
  `FurtherNotions.DeligneWeight.LocalComplex.IsFine.isQuasiIso_constHom`: for a fine complex this map is
  a quasi-isomorphism, in one step of the filtration or in all.
* `FurtherNotions.DeligneWeight.LocalComplex.isFine_of_sum`: complexes with partitions of unity are
  fine.
-/

open Topology Set

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v

variable {X : Type u} (F : LocalComplex.{u, v} X)

/-- The Čech cochain with the constant value `a` at the single points. -/
def cechConst : F.A →+ F.Cech where
  toFun a := Pi.single 0 fun _ => a
  map_zero' := by
    funext b x
    rcases b with _ | b <;> rfl
  map_add' a a' := by
    funext b x
    rcases b with _ | b
    · rfl
    · simp

@[simp] theorem cechConst_zero (a : F.A) (x : Fin 1 → X) : F.cechConst a 0 x = a := rfl

@[simp] theorem cechConst_succ (a : F.A) (b : ℕ) (x : Fin (b + 2) → X) :
    F.cechConst a (b + 1) x = 0 := rfl

theorem cechD_cechConst (a : F.A) : F.cechD (F.cechConst a) = F.cechConst (F.d a) := by
  funext b x
  rcases b with _ | _ | b <;> simp [cechD_apply, cechFace_succ, Fin.sum_univ_two]

/-- The elements of a complex with local conditions as constant Čech cochains. -/
def constHom [TopologicalSpace X] : F.globalComplex.Hom F.cechComplex where
  toFun := F.cechConst
  map_d' a := (F.cechD_cechConst a).symm
  map_mem' := fun {n m a} ha => ⟨fun _ => univ, fun _ => Filter.univ_mem, fun b x => by
    rcases b with _ | b
    · have := F.anti (subset_univ (⋂ j : Fin 1, (univ : Set X))) ha
      rwa [Nat.cast_zero, sub_zero]
    · exact zero_mem _⟩

variable {F} in
/-- The alternating sum over the points that are left out of a tuple with a new first point. -/
theorem cechFace_cons (w : F.Cech) (b : ℕ) (y : X) (x : Fin (b + 1) → X) :
    F.cechFace w (b + 1) (Fin.cons y x : Fin (b + 2) → X) =
      w b x - ∑ j : Fin (b + 1), (-1 : ℤ) ^ (j : ℕ) •
        w b ((Fin.cons y x : Fin (b + 2) → X) ∘ j.succ.succAbove) := by
  rw [cechFace_succ, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [Function.comp_def]
  · exact Finset.sum_congr rfl fun j _ => by simp [pow_succ]

/-- A complex with local conditions is **fine** if for each choice `N` of neighbourhoods of the
points there is an additive way to glue elements given for the points: it glues equal ones to the
same element, and it respects the conditions over an open set that hold near the points. -/
def IsFine [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, N x ∈ 𝓝 x) → ∃ s : (X → F.A) →+ F.A, (∀ a, s (fun _ => a) = a) ∧
    ∀ V, IsOpen V → ∀ n m a, (∀ y, a y ∈ F.P (V ∩ N y) n m) → s a ∈ F.P V n m

variable {F} in
/-- A complex is fine if for each choice `N` of neighbourhoods the identity is a finite sum of
additive maps, each of which needs a condition over `V` only near a point.  Differential forms on a
closed manifold have such maps, the products with the functions of a partition of unity. -/
theorem isFine_of_sum [TopologicalSpace X] (h : ∀ N : X → Set X, (∀ x, N x ∈ 𝓝 x) →
    ∃ (t : Finset X) (ρ : X → F.A →+ F.A), (∀ a, ∑ y ∈ t, ρ y a = a) ∧
      ∀ y ∈ t, ∀ V n m a, a ∈ F.P (V ∩ N y) n m → ρ y a ∈ F.P V n m) : F.IsFine := by
  intro N hN
  obtain ⟨t, ρ, hρ, hP⟩ := h N hN
  refine ⟨∑ y ∈ t, (ρ y).comp (Pi.evalAddMonoidHom _ y), fun a => ?_, fun V _ n m a ha => ?_⟩
  · simpa using hρ a
  · simpa using sum_mem fun y hy => hP y hy V n m _ (ha y)

namespace IsFine

variable {F} [TopologicalSpace X] {n m : ℤ} {w : F.Cech} {c : F.A}

/-- In a fine complex an element belongs to a step if it does so near each point. -/
theorem mem_of_cechConst_mem (hF : F.IsFine) (h : F.cechConst c ∈ F.cechStep n m) :
    c ∈ F.P univ n m := by
  obtain ⟨N, hN, hc⟩ := h
  obtain ⟨s, hs, hsP⟩ := hF N hN
  rw [← hs c]
  refine hsP _ isOpen_univ _ _ _ fun y => ?_
  have := F.anti (V := univ ∩ N y) (fun p hp => mem_iInter.2 fun _ => hp.2) (hc 0 fun _ => y)
  rwa [Nat.cast_zero, sub_zero] at this

/-- A Čech cochain whose differential is constant, up to the step before, is constant up to
differentials and the step before. -/
theorem exists_cechConst (hF : F.IsFine) {B : ℕ} (hw : w ∈ F.cechStep n m)
    (hdw : F.cechD w - F.cechConst c ∈ F.cechStep (n + 1) (m - 1))
    (hB : ∃ N : X → Set X, (∀ x, N x ∈ 𝓝 x) ∧
      ∀ b ≥ B, ∀ x : Fin (b + 1) → X, w b x ∈ F.P (⋂ j, N (x j)) (n - b) (m - 1)) :
    ∃ a ∈ F.P univ n m, ∃ v ∈ F.cechStep (n - 1) m,
      w - F.cechConst a - F.cechD v ∈ F.cechStep n (m - 1) := by
  induction B generalizing w with
  | zero =>
    obtain ⟨N, hN, h⟩ := hB
    exact ⟨0, zero_mem _, 0, zero_mem _, by simpa using ⟨N, hN, fun b => h b b.zero_le⟩⟩
  | succ B ih =>
    obtain ⟨N₀, hN₀, h₀⟩ := hB
    obtain ⟨N₁, hN₁, h₁⟩ := id hw
    obtain ⟨N₂, hN₂, h₂⟩ := id hdw
    obtain ⟨N, hN, hNo, hNle⟩ : ∃ N : X → Set X, (∀ x, N x ∈ 𝓝 x) ∧ (∀ x, IsOpen (N x)) ∧
        ∀ x, N x ⊆ N₀ x ∧ N x ⊆ N₁ x ∧ N x ⊆ N₂ x :=
      ⟨fun x => interior (N₀ x ∩ N₁ x ∩ N₂ x), fun x => interior_mem_nhds.2 <|
        Filter.inter_mem (Filter.inter_mem (hN₀ x) (hN₁ x)) (hN₂ x), fun _ => isOpen_interior,
        fun x => ⟨fun _ h => (interior_subset h).1.1, fun _ h => (interior_subset h).1.2,
          fun _ h => (interior_subset h).2⟩⟩
    replace h₀ b hb (x : Fin (b + 1) → X) :=
      F.anti (iInter_mono fun j => (hNle (x j)).1) (h₀ b hb x)
    replace h₁ b (x : Fin (b + 1) → X) :=
      F.anti (iInter_mono fun j => (hNle (x j)).2.1) (h₁ b x)
    replace h₂ b (x : Fin (b + 1) → X) :=
      F.anti (iInter_mono fun j => (hNle (x j)).2.2) (h₂ b x)
    obtain ⟨s, hs, hsP⟩ := hF N hN
    have hface (z : Fin (B + 2) → X) :
        F.cechFace w (B + 1) z ∈ F.P (⋂ j, N (z j)) (n - B) (m - 1) := by
      have h3 : F.cechFace w (B + 1) z = (F.cechD w - F.cechConst c) (B + 1) z -
          (-1 : ℤ) ^ (B + 1) • F.d (w (B + 1) z) := by
        simp [cechD_apply]
      rw [h3]
      refine sub_mem ?_ (zsmul_mem ?_ _)
      · have := h₂ (B + 1) z
        rwa [show n + 1 - ((B + 1 : ℕ) : ℤ) = n - B by push_cast; ring] at this
      · have := F.d_mem (h₀ (B + 1) le_rfl z)
        rwa [show n - ((B + 1 : ℕ) : ℤ) + 1 = n - B by push_cast; ring] at this
    have hcons (b : ℕ) (x : Fin (b + 1) → X) (y : X) :
        (⋂ j, N (x j)) ∩ N y ⊆ ⋂ j, N ((Fin.cons y x : Fin (b + 2) → X) j) := fun p hp =>
      mem_iInter.2 fun j => Fin.cases hp.2 (fun j => mem_iInter.1 hp.1 j) j
    have hglue (x : Fin (B + 1) → X) :
        s (fun y => F.cechFace w (B + 1) (Fin.cons y x : Fin (B + 2) → X)) ∈
          F.P (⋂ j, N (x j)) (n - B) (m - 1) :=
      hsP _ (isOpen_iInter_of_finite fun _ => hNo _) _ _ _ fun y => F.anti (hcons B x y) (hface _)
    have hs' (x : Fin (B + 1) → X) : s (fun y => F.cechFace w (B + 1) (Fin.cons y x)) =
        w B x - ∑ j : Fin (B + 1), (-1 : ℤ) ^ (j : ℕ) •
          s fun y => w B ((Fin.cons y x : Fin (B + 2) → X) ∘ j.succ.succAbove) := by
      conv_rhs => rw [← hs (w B x)]
      simp only [← map_zsmul, ← map_sum, ← map_sub]
      congr 1
      funext y
      rw [cechFace_cons]
      simp
    rcases B with _ | B
    · refine ⟨s fun y => w 0 fun _ => y, hsP _ isOpen_univ _ _ _ fun y => ?_, 0, zero_mem _, N, hN,
        fun b x => ?_⟩
      · have := F.anti (V := univ ∩ N y) (fun p hp => mem_iInter.2 fun _ => hp.2) (h₁ 0 fun _ => y)
        rwa [Nat.cast_zero, sub_zero] at this
      · rcases b with _ | b
        · have := hglue x
          rw [hs', Fin.sum_univ_one] at this
          have hy (y : X) : (Fin.cons y x : Fin 2 → X) ∘ (0 : Fin 1).succ.succAbove = fun _ => y :=
            funext fun j => by
              rw [Subsingleton.elim j 0]
              rfl
          simp only [hy] at this
          simpa using this
        · have := h₀ (b + 1) (by omega) x
          simpa using this
    · let u : F.Cech := Pi.single B fun x => s fun y => w (B + 1) (Fin.cons y x)
      have hu : u ∈ F.cechStep (n - 1) m := by
        refine ⟨N, hN, fun b x => ?_⟩
        rcases eq_or_ne b B with rfl | hb
        · have := hsP _ (isOpen_iInter_of_finite fun _ => hNo _) _ _ _ fun y =>
            F.anti (hcons b x y) (h₁ (b + 1) (Fin.cons y x))
          rw [show n - ((b + 1 : ℕ) : ℤ) = n - 1 - b by push_cast; ring] at this
          simpa [u] using this
        · simp only [u, Pi.single_eq_of_ne hb]
          exact zero_mem _
      have hu' : F.cechD u ∈ F.cechStep n m := by
        simpa using cechD_mem hu
      have hstep (b : ℕ) (hb : b ≥ B + 1) (x : Fin (b + 1) → X) :
          (w - F.cechD u) b x ∈ F.P (⋂ j, N (x j)) (n - b) (m - 1) := by
        have hub : u b = 0 := Pi.single_eq_of_ne (by omega) _
        rw [Pi.sub_apply, Pi.sub_apply, cechD_apply, hub, Pi.zero_apply, map_zero, smul_zero,
          zero_add]
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hb)
        rcases eq_or_ne b B with rfl | hb'
        · have := hglue x
          rw [hs'] at this
          have hy (j : Fin (b + 2)) (y : X) :
              (Fin.cons y x : Fin (b + 3) → X) ∘ j.succ.succAbove = Fin.cons y (x ∘ j.succAbove) :=
            funext fun k => by
              refine Fin.cases rfl (fun k => ?_) k
              simp
          simp only [hy] at this
          rw [cechFace_succ]
          simpa [u] using this
        · have hub' : u b = 0 := Pi.single_eq_of_ne hb' _
          rw [cechFace_succ, hub']
          simpa using h₀ (b + 1) (by omega) x
      obtain ⟨a, ha, v, hv, h⟩ := ih (w := w - F.cechD u) (sub_mem hw hu')
        (by simpa [cechD_cechD] using hdw) ⟨N, hN, hstep⟩
      refine ⟨a, ha, u + v, add_mem hu hv, ?_⟩
      rw [map_add]
      convert h using 1
      abel

/-- **The Čech complex of a fine complex**, in one step of the filtration: if the complex is bounded
below, its elements as constant Čech cochains have the cohomology of the Čech complex. -/
theorem bijectiveBetween_constHom (hF : F.IsFine) {k : ℤ}
    (hk : ∀ V n, n < k → ∀ a ∈ F.P V n m, a ∈ F.P V n (m - 1)) :
    F.constHom.BijectiveBetween (m - 1) m := by
  have key {n : ℤ} {w : F.cechComplex} {c : F.globalComplex} (hw : w ∈ F.cechComplex.weight n m)
      (hdw : F.cechComplex.d w - F.constHom c ∈ F.cechComplex.weight (n + 1) (m - 1)) :
      ∃ a ∈ F.globalComplex.weight n m, ∃ v ∈ F.cechComplex.weight (n - 1) m,
        w - F.constHom a - F.cechComplex.d v ∈ F.cechComplex.weight n (m - 1) :=
    hF.exists_cechConst (B := (n - k + 1).toNat) hw hdw <| by
      obtain ⟨N, hN, h⟩ := hw
      exact ⟨N, hN, fun b hb x => hk _ _ (by omega) _ (h b x)⟩
  refine ⟨fun n x hx hfx => ?_, fun n y hy => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := FilteredComplex.mem_coboundaries.1 hfx
    obtain ⟨a, ha, v, hv, h⟩ := key (c := x) hy (by simpa using neg_mem hxy)
    refine FilteredComplex.mem_coboundaries.2 ⟨a, ha, hF.mem_of_cechConst_mem ?_⟩
    have h' := F.cechComplex.d_mem h
    rw [sub_add_cancel, map_sub, map_sub, F.cechComplex.d_d, sub_zero, ← F.constHom.map_d] at h'
    have := add_mem hxy h'
    rw [sub_add_sub_cancel, ← map_sub] at this
    exact this
  · obtain ⟨a, ha, v, hv, h⟩ := key (c := 0) hy.1 (by simpa using hy.2)
    refine ⟨a, ⟨ha, hF.mem_of_cechConst_mem ?_⟩, FilteredComplex.mem_coboundaries.2 ⟨v, hv, h⟩⟩
    have h' := F.cechComplex.d_mem h
    rw [map_sub, map_sub, F.cechComplex.d_d, sub_zero, ← F.constHom.map_d] at h'
    have := sub_mem (FilteredComplex.mem_cocycles.1 hy).2 h'
    rw [sub_sub_cancel] at this
    exact this

/-- **The Čech complex of a fine complex.**  If a fine complex is bounded below, its elements as
constant Čech cochains have the cohomology of the Čech complex, on all graded pieces. -/
theorem isQuasiIso_constHom (hF : F.IsFine) (hb : F.IsBoundedBelow) : F.constHom.IsQuasiIso :=
  fun m => let ⟨_, hk⟩ := hb m; hF.bijectiveBetween_constHom hk

end IsFine

end FurtherNotions.DeligneWeight.LocalComplex

end
