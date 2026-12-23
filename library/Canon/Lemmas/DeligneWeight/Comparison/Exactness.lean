/-
Čech complexes on all tuples of points and refinements of neighbourhoods.
-/
import Canon.Lemmas.DeligneWeight.Comparison.LocalComplex
import Mathlib.Tactic.Abel
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma

/-!
# Complexes that are exact at the points

A complex with local conditions is exact at the points of a space if each cocycle over a
neighbourhood of a point is a coboundary over a smaller neighbourhood, which may depend on the
cocycle.  On a paracompact space this is enough for the exactness of the Čech complex: its cochains
are homotopic to their pull-backs along a refinement, a map `τ` of the points that near each point
takes finitely many values.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.cechPrism F τ`: the homotopy between a Čech cochain and its
  pull-back along `τ`.
* `FurtherNotions.DeligneWeight.LocalComplex.IsPointwiseExact`: exactness at the points.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.IsPointwiseExact.exists_cechD`: exactness at the points
  gives exactness of the Čech complex.
-/

open Topology Set

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v v'

section Tuples

variable {X : Type u} {A : Type v} [AddCommGroup A]

/-- The alternating sum of a function on tuples over the entries that are left out. -/
def tupleFace {n : ℕ} (c : (Fin n → X) → A) (x : Fin (n + 1) → X) : A :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • c (x ∘ i.succAbove)

theorem tupleFace_cons {n : ℕ} (c : (Fin (n + 1) → X) → A) (y : X) (x : Fin (n + 1) → X) :
    tupleFace c (Fin.cons y x : Fin (n + 2) → X) =
      c x - tupleFace (fun t => c (Fin.cons y t : Fin (n + 1) → X)) x := by
  rw [tupleFace, Fin.sum_univ_succ, tupleFace, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg c (funext fun j => by simp)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (Fin.cons y x : Fin (n + 2) → X) ∘ i.succ.succAbove =
        Fin.cons y (x ∘ i.succAbove) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    rw [h, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

theorem tupleFace_sub {n : ℕ} (c e : (Fin n → X) → A) :
    tupleFace (c - e) = tupleFace c - tupleFace e := by
  funext x
  simp [tupleFace, smul_sub, Finset.sum_sub_distrib]

/-- The homotopy between a function on tuples and its pull-back along the map `τ` of the entries. -/
def tuplePrism (τ : X → X) : (n : ℕ) → ((Fin (n + 1) → X) → A) → (Fin n → X) → A
  | 0, _, _ => 0
  | n + 1, c, x => c (Fin.cons (x 0) (Fin.cons (τ (x 0)) (τ ∘ Fin.tail x))) -
      tuplePrism τ n (fun t => c (Fin.cons (x 0) t)) (Fin.tail x)

theorem tuplePrism_cons (τ : X → X) {n : ℕ} (c : (Fin (n + 2) → X) → A) (y : X) (x : Fin n → X) :
    tuplePrism τ (n + 1) c (Fin.cons y x) = c (Fin.cons y (Fin.cons (τ y) (τ ∘ x))) -
      tuplePrism τ n (fun t => c (Fin.cons y t)) x := by
  simp [tuplePrism]

theorem tuplePrism_sub (τ : X → X) {n : ℕ} (c e : (Fin (n + 1) → X) → A) :
    tuplePrism τ n (c - e) = tuplePrism τ n c - tuplePrism τ n e := by
  induction n with
  | zero =>
    funext x
    simp [tuplePrism]
  | succ n ih =>
    funext x
    have h := congrFun (ih (fun t => c (Fin.cons (x 0) t)) fun t => e (Fin.cons (x 0) t))
      (Fin.tail x)
    simp only [tuplePrism, Pi.sub_apply] at h ⊢
    rw [show (fun t : Fin (n + 1) → X => c (Fin.cons (x 0) t) - e (Fin.cons (x 0) t)) =
      (fun t => c (Fin.cons (x 0) t)) - fun t => e (Fin.cons (x 0) t) from rfl, h]
    abel

/-- The value of the homotopy at a tuple belongs to a subgroup if the values at the tuples of its
entries and of their images do. -/
theorem tuplePrism_mem (τ : X → X) (S : AddSubgroup A) {n : ℕ} {c : (Fin (n + 1) → X) → A}
    {x : Fin n → X} (h : ∀ t : Fin (n + 1) → X, (∀ i, ∃ j, t i = x j ∨ t i = τ (x j)) → c t ∈ S) :
    tuplePrism τ n c x ∈ S := by
  induction n with
  | zero => exact zero_mem _
  | succ n ih =>
    refine sub_mem (h _ fun i => ?_) (ih fun t ht => h _ fun i => ?_)
    · refine Fin.cases ⟨0, Or.inl (by simp)⟩ (fun k => ?_) i
      refine Fin.cases ⟨0, Or.inr (by simp)⟩ (fun l => ?_) k
      exact ⟨l.succ, Or.inr (by simp [Fin.tail])⟩
    · refine Fin.cases ⟨0, Or.inl (by simp)⟩ (fun k => ?_) i
      obtain ⟨j, hj⟩ := ht k
      exact ⟨j.succ, by simpa [Fin.tail] using hj⟩

/-- The homotopy formula. -/
theorem tupleFace_tuplePrism (τ : X → X) {n : ℕ} (c : (Fin (n + 1) → X) → A) (x : Fin (n + 1) → X) :
    tupleFace (tuplePrism τ n c) x + tuplePrism τ (n + 1) (tupleFace c) x = c (τ ∘ x) - c x := by
  induction n with
  | zero =>
    obtain ⟨y, t, rfl⟩ : ∃ y t, Fin.cons y t = x := ⟨x 0, Fin.tail x, Fin.cons_self_tail x⟩
    rw [tuplePrism_cons, tupleFace_cons]
    have h1 : tupleFace (tuplePrism τ 0 c) (Fin.cons y t : Fin 1 → X) = 0 := by
      simp [tupleFace, tuplePrism]
    have h2 : tupleFace (fun t : Fin 0 → X => c (Fin.cons y t))
        (Fin.cons (τ y) (τ ∘ t) : Fin 1 → X) = c (Fin.cons y t) := by
      rw [tupleFace, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
      exact congrArg c (congrArg (Fin.cons (α := fun _ => X) y) (Subsingleton.elim _ _))
    rw [h1, h2]
    simp [tuplePrism, Fin.comp_cons]
  | succ n ih =>
    obtain ⟨y, t, rfl⟩ : ∃ y t, Fin.cons y t = x := ⟨x 0, Fin.tail x, Fin.cons_self_tail x⟩
    rw [tupleFace_cons, tuplePrism_cons]
    have h1 : tupleFace (fun s : Fin n → X => tuplePrism τ (n + 1) c (Fin.cons y s)) t =
        tupleFace (fun s : Fin n → X => c (Fin.cons y (Fin.cons (τ y) (τ ∘ s)))) t -
          tupleFace (tuplePrism τ n fun s => c (Fin.cons y s)) t := by
      rw [show (fun s : Fin n → X => tuplePrism τ (n + 1) c (Fin.cons y s)) =
        (fun s => c (Fin.cons y (Fin.cons (τ y) (τ ∘ s)))) -
          tuplePrism τ n (fun s => c (Fin.cons y s)) from funext fun s => tuplePrism_cons τ c y s,
        tupleFace_sub, Pi.sub_apply]
    have h2 : (fun s : Fin (n + 2) → X => tupleFace c (Fin.cons y s)) =
        c - tupleFace (fun s => c (Fin.cons y s)) := funext fun s => tupleFace_cons c y s
    have h3 : tupleFace (fun s : Fin n → X => c (Fin.cons y (Fin.cons (τ y) (τ ∘ s)))) t =
        tupleFace (fun u => c (Fin.cons y (Fin.cons (τ y) u))) (τ ∘ t) := rfl
    have h4 := ih (fun s => c (Fin.cons y s)) t
    rw [h1, h3, tupleFace_cons, tupleFace_cons, h2, tuplePrism_sub, Pi.sub_apply, Fin.comp_cons]
    rw [← sub_eq_zero] at h4 ⊢
    rw [← h4]
    abel

/-- The homotopy commutes with additive maps. -/
theorem map_tuplePrism {B : Type v'} [AddCommGroup B] (f : A →+ B) (τ : X → X) {n : ℕ}
    (c : (Fin (n + 1) → X) → A) (x : Fin n → X) :
    f (tuplePrism τ n c x) = tuplePrism τ n (fun t => f (c t)) x := by
  induction n with
  | zero => exact map_zero f
  | succ n ih => rw [tuplePrism, map_sub, ih, tuplePrism]

end Tuples

/-- Let a neighbourhood `N x` of each point of a paracompact space be given.  There is a map `τ` of
the points that near each point `x` takes values in a finite set `S x` only, such that `x` is inside
the neighbourhoods `N a` of all `a` in `S x`. -/
theorem exists_locallyFinite_refinement {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {N : X → Set X} (hN : ∀ x, N x ∈ 𝓝 x) :
    ∃ (τ : X → X) (M : X → Set X) (S : X → Set X), (∀ x, M x ∈ 𝓝 x) ∧ (∀ x, (S x).Finite) ∧
      (∀ x, ∀ a ∈ S x, N a ∈ 𝓝 x) ∧ ∀ x y, (M x ∩ M y).Nonempty → τ y ∈ S x := by
  obtain ⟨V, hV, hVu, hVf, hVN⟩ := precise_refinement (fun x => interior (N x))
    (fun _ => isOpen_interior)
    (iUnion_eq_univ_iff.2 fun x => ⟨x, mem_interior_iff_mem_nhds.2 (hN x)⟩)
  obtain ⟨O, hOu, hO, hOV⟩ := exists_iUnion_eq_closure_subset hV hVf.point_finite hVu
  choose τ hτ using fun x => iUnion_eq_univ_iff.1 hOu x
  have hf : LocallyFinite fun a => closure (O a) := hVf.subset hOV
  refine ⟨τ, fun x => O (τ x) ∩ ⋂ a, ⋂ _ : x ∉ closure (O a), (closure (O a))ᶜ,
    fun x => {a | x ∈ closure (O a)}, fun x => Filter.inter_mem ((hO _).mem_nhds (hτ x))
      (hf.iInter_compl_mem_nhds (fun _ => isClosed_closure) x), fun x => hf.point_finite x,
    fun x a hx => mem_interior_iff_mem_nhds.1 (hVN a (hOV a hx)), fun x y ⟨z, hx, hy⟩ => ?_⟩
  by_contra h
  exact mem_iInter₂.1 hx.2 (τ y) h (subset_closure hy.1)

namespace LocalComplex

variable {X : Type u} (F : LocalComplex.{u, v} X) (τ : X → X)

/-- The pull-back of Čech cochains along a map `τ` of the points. -/
def cechPull (w : F.Cech) : F.Cech := fun b x => w b (τ ∘ x)

/-- The homotopy between a Čech cochain and its pull-back along `τ`. -/
def cechPrism (w : F.Cech) : F.Cech := fun b x => tuplePrism τ (b + 1) (w (b + 1)) x

theorem cechD_cechPrism (w : F.Cech) :
    F.cechD (F.cechPrism τ w) + F.cechPrism τ (F.cechD w) = F.cechPull τ w - w := by
  funext b x
  have h1 : F.cechFace (F.cechPrism τ w) b x = tupleFace (tuplePrism τ b (w b)) x := by
    cases b with
    | zero => simp [tupleFace, tuplePrism]
    | succ b => rfl
  have h2 : F.cechPrism τ (F.cechD w) b x =
      -((-1 : ℤ) ^ b • F.d (F.cechPrism τ w b x)) + tuplePrism τ (b + 1) (tupleFace (w b)) x := by
    have h3 : F.cechD w (b + 1) = tupleFace (w b) - fun t => (-1 : ℤ) ^ b • F.d (w (b + 1) t) := by
      funext t
      rw [cechD_apply, Pi.sub_apply, pow_succ, mul_neg_one, neg_smul, neg_add_eq_sub]
      rfl
    rw [cechPrism, h3, tuplePrism_sub, Pi.sub_apply, cechPrism, sub_eq_neg_add]
    congr 2
    exact (map_tuplePrism (((-1 : ℤ) ^ b • F.d : F.A →+ F.A)) τ (w (b + 1)) x).symm
  rw [Pi.add_apply, Pi.add_apply, cechD_apply, h1, h2, Pi.sub_apply, Pi.sub_apply, cechPull,
    ← tupleFace_tuplePrism τ (w b) x]
  abel

variable {F τ} {n m : ℤ} {w : F.Cech}

section

variable [TopologicalSpace X]

/-- The homotopy respects the filtration. -/
theorem cechPrism_mem {N : X → Set X} (hN : ∀ x, N x ∈ 𝓝 x) (hτ : ∀ x, N (τ x) ∈ 𝓝 x)
    (hw : ∀ b (x : Fin (b + 1) → X), w b x ∈ F.P (⋂ j, N (x j)) (n - b) m) :
    F.cechPrism τ w ∈ F.cechStep (n - 1) m := by
  refine ⟨fun x => N x ∩ N (τ x), fun x => Filter.inter_mem (hN x) (hτ x), fun b x =>
    tuplePrism_mem τ _ fun t ht => ?_⟩
  have h := hw (b + 1) t
  rw [show n - ((b + 1 : ℕ) : ℤ) = n - 1 - b by push_cast; ring] at h
  refine F.anti (fun y hy => mem_iInter.2 fun i => ?_) h
  obtain ⟨j, hj | hj⟩ := ht i
  · exact hj ▸ (mem_iInter.1 hy j).1
  · exact hj ▸ (mem_iInter.1 hy j).2

variable (F m) in
/-- The complex is **exact at the points** in the step `m` modulo the step before: a cocycle over a
neighbourhood of a point is a coboundary over a smaller one, which may depend on the cocycle. -/
def IsPointwiseExact : Prop :=
  ∀ x : X, ∀ N ∈ 𝓝 x, ∀ (n : ℤ) (a : F.A), a ∈ F.P N n m → F.d a ∈ F.P N (n + 1) (m - 1) →
    ∃ N' ∈ 𝓝 x, ∃ c ∈ F.P N' (n - 1) m, a - F.d c ∈ F.P N' n (m - 1)

end

variable [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- **Exactness of the Čech complex.**  If the complex is exact at the points of a paracompact space
and bounded below, a cocycle of the Čech complex in the step `m` modulo the step before is a
coboundary. -/
theorem IsPointwiseExact.exists_cechD (h : F.IsPointwiseExact m) {k : ℤ}
    (hk : ∀ V n, n < k → ∀ a ∈ F.P V n m, a ∈ F.P V n (m - 1)) (hw : w ∈ F.cechStep n m)
    (hdw : F.cechD w ∈ F.cechStep (n + 1) (m - 1)) :
    ∃ u ∈ F.cechStep (n - 1) m, w - F.cechD u ∈ F.cechStep n (m - 1) := by
  have key (B : ℕ) : ∃ u ∈ F.cechStep (n - 1) m, ∃ N : X → Set X, (∀ x, N x ∈ 𝓝 x) ∧
      ∀ b < B, ∀ x : Fin (b + 1) → X,
        (w - F.cechD u) b x ∈ F.P (⋂ j, N (x j)) (n - b) (m - 1) := by
    induction B with
    | zero => exact ⟨0, zero_mem _, fun _ => univ, fun _ => Filter.univ_mem, fun b hb => by omega⟩
    | succ B ih =>
      obtain ⟨u, hu, N, hN, hwu⟩ := ih
      set v := w - F.cechD u with hv
      have hDu := cechD_mem hu
      rw [sub_add_cancel] at hDu
      obtain ⟨N₁, hN₁, hv₁⟩ : v ∈ F.cechStep n m := sub_mem hw hDu
      obtain ⟨N₂, hN₂, hv₂⟩ : F.cechD v ∈ F.cechStep (n + 1) (m - 1) := by
        rwa [hv, map_sub, cechD_cechD, sub_zero]
      let N₃ : X → Set X := fun x => N x ∩ N₁ x ∩ N₂ x
      have hN₃ (x) : N₃ x ∈ 𝓝 x := Filter.inter_mem (Filter.inter_mem (hN x) (hN₁ x)) (hN₂ x)
      have h30 (x) : N₃ x ⊆ N x := fun y hy => hy.1.1
      have h31 (x) : N₃ x ⊆ N₁ x := fun y hy => hy.1.2
      have h32 (x) : N₃ x ⊆ N₂ x := fun y hy => hy.2
      obtain ⟨τ, M, S, hM, hS, hSN, hMS⟩ := exists_locallyFinite_refinement hN₃
      have hτ (x) : N₃ (τ x) ∈ 𝓝 x :=
        hSN x _ (hMS x x ⟨x, mem_of_mem_nhds (hM x), mem_of_mem_nhds (hM x)⟩)
      have hd (a : Fin (B + 1) → X) : F.d (v B a) ∈ F.P (⋂ j, N₃ (a j)) (n - B + 1) (m - 1) := by
        have h1 : F.cechFace v B a ∈ F.P (⋂ j, N (a j)) (n + 1 - B) (m - 1) := by
          cases B with
          | zero => exact zero_mem _
          | succ B => exact cechFace_mem (hwu B B.lt_succ_self) a
        have h2 : F.d (v B a) = (-1 : ℤ) ^ B • (F.cechD v B a - F.cechFace v B a) := by
          rw [cechD_apply, add_sub_cancel_right, smul_smul, ← mul_pow]
          simp
        rw [h2, show n - (B : ℤ) + 1 = n + 1 - B by ring]
        exact zsmul_mem (sub_mem (F.anti (iInter_mono fun _ => h32 _) (hv₂ B a))
          (F.anti (iInter_mono fun _ => h30 _) h1)) _
      have hex (x : X) (a : Fin (B + 1) → X) : ∃ N' ∈ 𝓝 x, (∀ j, a j ∈ S x) →
          ∃ c ∈ F.P N' (n - B - 1) m, v B a - F.d c ∈ F.P N' (n - B) (m - 1) := by
        by_cases ha : ∀ j, a j ∈ S x
        · obtain ⟨N', hN', c, hc⟩ := h x (⋂ j, N₃ (a j))
            (Filter.iInter_mem.2 fun j => hSN x _ (ha j)) (n - B) (v B a)
            (F.anti (iInter_mono fun _ => h31 _) (hv₁ B a)) (hd a)
          exact ⟨N', hN', fun _ => ⟨c, hc⟩⟩
        · exact ⟨univ, Filter.univ_mem, fun h => (ha h).elim⟩
      choose E hE hex using hex
      let M' : X → Set X := fun x =>
        M x ∩ N₃ (τ x) ∩ ⋂ a ∈ {a : Fin (B + 1) → X | ∀ j, a j ∈ S x}, E x a
      have hM' (x) : M' x ∈ 𝓝 x := Filter.inter_mem (Filter.inter_mem (hM x) (hτ x)) <|
        (Filter.biInter_mem (by
          have := Set.Finite.pi' (t := fun _ : Fin (B + 1) => S x) fun _ => hS x
          exact this)).2 fun a _ => hE x a
      have hc (x : Fin (B + 1) → X) : ∃ c ∈ F.P (⋂ j, M' (x j)) (n - B - 1) m,
          v B (τ ∘ x) - F.d c ∈ F.P (⋂ j, M' (x j)) (n - B) (m - 1) := by
        rcases (⋂ j, M' (x j)).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
        · refine ⟨0, zero_mem _, ?_⟩
          have ha : v B (τ ∘ x) ∈ F.P (⋂ j, M' (x j)) (n - B) m :=
            F.anti (iInter_mono fun j y hy => h31 _ hy.1.2) (hv₁ B (τ ∘ x))
          rw [map_zero, sub_zero]
          rw [h0] at ha ⊢
          exact F.mem_empty ha _
        · have hp (j) : p ∈ M (x j) := (mem_iInter.1 hp j).1.1
          have hS' : ∀ j, (τ ∘ x) j ∈ S (x 0) := fun j => hMS _ _ ⟨p, hp 0, hp j⟩
          obtain ⟨c, hc, hvc⟩ := hex (x 0) (τ ∘ x) hS'
          have hsub : ⋂ j, M' (x j) ⊆ E (x 0) (τ ∘ x) := fun y hy =>
            mem_iInter₂.1 (mem_iInter.1 hy 0).2 (τ ∘ x) hS'
          exact ⟨c, F.anti hsub hc, F.anti hsub hvc⟩
      choose c hc hvc using hc
      let e : F.Cech := Pi.single B fun x => (-1 : ℤ) ^ B • c x
      have he : e ∈ F.cechStep (n - 1) m := ⟨M', hM', fun b x => by
        rcases eq_or_ne b B with rfl | hb
        · simp only [e, Pi.single_eq_same]
          have h1 := hc x
          rw [show n - (b : ℤ) - 1 = n - 1 - b by ring] at h1
          exact zsmul_mem h1 _
        · simp only [e, Pi.single_eq_of_ne hb]
          exact zero_mem _⟩
      have hP : F.cechPrism τ v ∈ F.cechStep (n - 1) m := cechPrism_mem hN₃ hτ fun b x =>
        F.anti (iInter_mono fun _ => h31 _) (hv₁ b x)
      obtain ⟨N₄, hN₄, hPD⟩ : F.cechPrism τ (F.cechD v) ∈ F.cechStep (n + 1 - 1) (m - 1) :=
        cechPrism_mem hN₃ hτ fun b x => F.anti (iInter_mono fun _ => h32 _) (hv₂ b x)
      refine ⟨u - F.cechPrism τ v + e, add_mem (sub_mem hu hP) he, fun x => M' x ∩ N₄ x,
        fun x => Filter.inter_mem (hM' x) (hN₄ x), fun b hb x => ?_⟩
      have hface : F.cechFace e b x = 0 := by
        cases b with
        | zero => rfl
        | succ b =>
          rw [cechFace_succ]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [show e b = 0 from Pi.single_eq_of_ne (by omega) _, Pi.zero_apply, smul_zero]
      have h1 : (w - F.cechD (u - F.cechPrism τ v + e)) b x =
          F.cechPull τ v b x - (-1 : ℤ) ^ b • F.d (e b x) - F.cechPrism τ (F.cechD v) b x := by
        have h2 := congrFun (congrFun (F.cechD_cechPrism τ v) b) x
        simp only [Pi.add_apply, Pi.sub_apply] at h2
        rw [map_add, map_sub, Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.sub_apply,
          Pi.sub_apply, F.cechD_apply e, hface, add_zero, eq_sub_of_add_eq h2, hv]
        simp only [Pi.sub_apply]
        abel
      rw [h1]
      refine sub_mem ?_ ?_
      · rcases (Nat.lt_succ_iff.1 hb).eq_or_lt with rfl | hb
        · rw [show e b = fun x => (-1 : ℤ) ^ b • c x from Pi.single_eq_same _ _, map_zsmul,
            smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
          exact F.anti (iInter_mono fun _ => inter_subset_left) (hvc x)
        · rw [show e b = 0 from Pi.single_eq_of_ne hb.ne _, Pi.zero_apply, map_zero, smul_zero,
            sub_zero]
          exact F.anti (iInter_mono fun j y hy => h30 _ hy.1.1.2) (hwu b hb (τ ∘ x))
      · have h3 := hPD b x
        rw [add_sub_cancel_right] at h3
        exact F.anti (iInter_mono fun _ => inter_subset_right) h3
  obtain ⟨u, hu, N, hN, hwu⟩ := key (n - k + 1).toNat
  have hDu := cechD_mem hu
  rw [sub_add_cancel] at hDu
  obtain ⟨N₁, hN₁, hv₁⟩ : w - F.cechD u ∈ F.cechStep n m := sub_mem hw hDu
  refine ⟨u, hu, fun x => N x ∩ N₁ x, fun x => Filter.inter_mem (hN x) (hN₁ x), fun b x => ?_⟩
  by_cases hb : b < (n - k + 1).toNat
  · exact F.anti (iInter_mono fun _ => inter_subset_left) (hwu b hb x)
  · exact F.anti (iInter_mono fun _ => inter_subset_right) (hk _ _ (by omega) _ (hv₁ b x))

end LocalComplex

end FurtherNotions.DeligneWeight

end
