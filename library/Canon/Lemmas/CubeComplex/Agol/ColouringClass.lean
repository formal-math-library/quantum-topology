/-
Agreement of colourings along walks of decreasing colour.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Constructions

/-!
# Colourings seen from a wall

Two colourings by ordered colours agree below a wall `U` when they give the same colour to
every wall reached from `U` by a walk along which one of them decreases, and to the neighbours of
these walls. This is an equivalence relation which, at a wall, refines the relation at each
neighbour of smaller colour. Its classes are finite in number and are clopen: they depend on a
finite ball around the wall.
-/

open Relation

namespace CubeComplex.Agol

variable {W : Type*} (Γ : SimpleGraph W) {n : ℕ}

/-- The wall `U'` is reached from `U` by a walk of decreasing colour. -/
def LowerReach (c : W → Fin n) (U U' : W) : Prop :=
  ReflTransGen (fun A B => Γ.Adj A B ∧ c B < c A) U U'

/-- Two colourings agree on every wall reached by a walk from `U` decreasing for one of them,
and on the neighbours of these walls. -/
def LowerAgree (U : W) (c c' : W → Fin n) : Prop :=
  ∀ U', LowerReach Γ c U U' ∨ LowerReach Γ c' U U' → ∀ A, A = U' ∨ Γ.Adj U' A → c A = c' A

theorem LowerAgree.apply_eq {U : W} {c c' : W → Fin n} (h : LowerAgree Γ U c c') : c U = c' U :=
  h U (Or.inl ReflTransGen.refl) U (Or.inl rfl)

/-- Agreement below a wall gives equal colours on its neighbours. -/
theorem LowerAgree.eq_of_adj {U A : W} {c c' : W → Fin n} (h : LowerAgree Γ U c c')
    (hadj : Γ.Adj U A) : c A = c' A :=
  h U (Or.inl ReflTransGen.refl) A (Or.inr hadj)

theorem LowerAgree.symm {U : W} {c c' : W → Fin n} (h : LowerAgree Γ U c c') :
    LowerAgree Γ U c' c :=
  fun U' hU' A hA => (h U' hU'.symm A hA).symm

theorem LowerAgree.reach {U U' : W} {c c' : W → Fin n} (h : LowerAgree Γ U c c')
    (hr : LowerReach Γ c U U') : LowerReach Γ c' U U' := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail hr hstep ih =>
    exact ih.tail ⟨hstep.1, (h _ (Or.inl hr) _ (Or.inl rfl)) ▸
      (h _ (Or.inl (hr.tail hstep)) _ (Or.inl rfl)) ▸ hstep.2⟩

theorem LowerAgree.trans {U : W} {c c' c'' : W → Fin n} (h : LowerAgree Γ U c c')
    (h' : LowerAgree Γ U c' c'') : LowerAgree Γ U c c'' := by
  rintro U' (hr | hr) A hA
  · exact (h U' (Or.inl hr) A hA).trans (h' U' (Or.inl (h.reach Γ hr)) A hA)
  · exact (h U' (Or.inr (h'.symm.reach Γ hr)) A hA).trans (h' U' (Or.inr hr) A hA)

theorem lowerAgree_equivalence (U : W) : Equivalence (LowerAgree Γ (n := n) U) where
  refl _ _ _ _ _ := rfl
  symm h := h.symm Γ
  trans h h' := h.trans Γ h'

/-- Agreement at a wall gives agreement at each neighbour of smaller colour. -/
theorem LowerAgree.of_adj {U U' : W} {c c' : W → Fin n} (h : LowerAgree Γ U c c')
    (hadj : Γ.Adj U U') (hlt : c U' < c U) : LowerAgree Γ U' c c' := by
  have hstep : LowerReach Γ c U U' := ReflTransGen.single ⟨hadj, hlt⟩
  rintro A (hA | hA)
  · exact h A (Or.inl (hstep.trans hA))
  · exact h A (Or.inr ((h.reach Γ hstep).trans hA))

/-- The neighbours of smaller colour are the same for two colourings agreeing at a wall. -/
theorem LowerAgree.lt_iff {U U' : W} {c c' : W → Fin n} (h : LowerAgree Γ U c c')
    (hadj : Γ.Adj U U') : c U' < c U ↔ c' U' < c' U := by
  constructor <;> intro hlt
  · rw [← h.apply_eq, ← (h.of_adj Γ hadj hlt).apply_eq]; exact hlt
  · rw [h.apply_eq, ← ((h.symm Γ).of_adj Γ hadj hlt).apply_eq]; exact hlt

theorem lowerReach_comp_iff (σ : Γ ≃g Γ) (c : W → Fin n) (U U' : W) :
    LowerReach Γ (c ∘ σ) U U' ↔ LowerReach Γ c (σ U) (σ U') := by
  refine ⟨fun h => h.lift σ fun A B hAB => ⟨σ.map_adj_iff.2 hAB.1, hAB.2⟩, fun h => ?_⟩
  have := h.lift (p := fun A B => Γ.Adj A B ∧ (c ∘ σ) B < (c ∘ σ) A) σ.symm fun A B hAB =>
    ⟨σ.symm.map_adj_iff.2 hAB.1, by simpa using hAB.2⟩
  simpa [LowerReach, Function.onFun] using this

theorem lowerAgree_comp_iff (σ : Γ ≃g Γ) (c c' : W → Fin n) (U : W) :
    LowerAgree Γ U (c ∘ σ) (c' ∘ σ) ↔ LowerAgree Γ (σ U) c c' := by
  refine ⟨fun h A hA B hB => ?_, fun h A hA B hB => ?_⟩
  · simpa using h (σ.symm A) (by simpa [lowerReach_comp_iff] using hA) (σ.symm B)
      (hB.imp (congrArg σ.symm) fun h => σ.symm.map_adj_iff.2 h)
  · exact h (σ A) (by simpa [lowerReach_comp_iff] using hA) (σ B)
      (hB.imp (congrArg σ) fun h => σ.map_adj_iff.2 h)

section LocallyFinite

variable [Γ.LocallyFinite]

/-- The walls at distance at most `r` from a wall. -/
noncomputable def wallBall : ℕ → W → Finset W
  | 0, U => {U}
  | r + 1, U => by
    classical exact insert U ((Γ.neighborFinset U).biUnion (wallBall r))

theorem self_mem_wallBall (r : ℕ) (U : W) : U ∈ wallBall Γ r U := by
  classical
  cases r <;> simp [wallBall]

theorem mem_wallBall_of_lowerReach {c : W → Fin n} {U U' A : W} (h : LowerReach Γ c U U')
    (hA : A = U' ∨ Γ.Adj U' A) : ∀ r, (c U : ℕ) ≤ r → A ∈ wallBall Γ (r + 1) U := by
  classical
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    intro r _
    rcases hA with rfl | hA
    · exact self_mem_wallBall Γ (r + 1) A
    · rw [wallBall]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨A, (Γ.mem_neighborFinset _ _).2 hA, self_mem_wallBall Γ r A⟩)
  | head hstep _ ih =>
    intro r hr
    have hlt := Fin.lt_def.1 hstep.2
    obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [wallBall]
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨_, (Γ.mem_neighborFinset _ _).2 hstep.1, ih r (by omega)⟩)

/-- Colourings that are equal on the ball of radius `n + 1` agree below its centre. -/
theorem lowerAgree_of_eqOn {U : W} {c c' : W → Fin n}
    (h : ∀ A ∈ wallBall Γ (n + 1) U, c A = c' A) : LowerAgree Γ U c c' := fun _ hA B hB =>
  h B <| hA.elim (mem_wallBall_of_lowerReach Γ · hB n (c U).isLt.le)
    (mem_wallBall_of_lowerReach Γ · hB n (c' U).isLt.le)

theorem isClopen_setOf_lowerAgree (U : W) (c : W → Fin n) :
    IsClopen {c' | LowerAgree Γ U c c'} := by
  classical
  let res : (W → Fin n) → (wallBall Γ (n + 1) U → Fin n) := fun d A => d A
  have hres : Continuous res := continuous_pi fun A => continuous_apply (A : W)
  have heq : {c' | LowerAgree Γ U c c'} = res ⁻¹' (res '' {c' | LowerAgree Γ U c c'}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro d ⟨d', hd', hdd'⟩
    exact hd'.trans Γ (lowerAgree_of_eqOn Γ fun A hA => congrFun hdd' ⟨A, hA⟩)
  rw [heq]
  exact (isClopen_discrete _).preimage hres

/-- There are only finitely many classes below a wall. -/
theorem finite_lowerAgree_classes (U : W) :
    (Set.range fun c : W → Fin n => {c' | LowerAgree Γ U c c'}).Finite := by
  classical
  rcases isEmpty_or_nonempty (W → Fin n) with h | h
  · simp [Set.range_eq_empty]
  let ext : (wallBall Γ (n + 1) U → Fin n) → W → Fin n := fun d A =>
    if hA : A ∈ wallBall Γ (n + 1) U then d ⟨A, hA⟩ else h.some A
  refine (Set.finite_range fun d => {c' | LowerAgree Γ U (ext d) c'}).subset ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨fun A => c A, ?_⟩
  have hc : LowerAgree Γ U (ext fun A => c A) c :=
    lowerAgree_of_eqOn Γ fun A hA => by simp [ext, hA]
  exact Set.ext fun c' => ⟨(hc.symm Γ).trans Γ, hc.trans Γ⟩

end LocallyFinite

end CubeComplex.Agol
