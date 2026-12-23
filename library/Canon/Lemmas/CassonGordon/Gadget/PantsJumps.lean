/-
Jumps of locally constant functions on the pieces of the pants centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsPieces

/-!
# Locally constant functions on the sheets

A cochain of degree zero without coboundary over a contractible set is constant on each sheet, so
it is determined by its values over one point and extends from a contractible part.

## Main definitions and results

* `CassonGordon.PantsCentre.index`, `level`: the sheet of a point and functions of it.
* `CassonGordon.PantsCentre.isVanishingOn_over_of_fibre`: the value over one point decides.
* `CassonGordon.PantsCentre.exists_extension_zero`: extension from a contractible part.
-/

open Set Function Topology AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

/-- A cochain of degree zero without coboundary on a path connected set is constant on it. -/
theorem eq_of_isVanishingOn_pathConnected {X : Type} [TopologicalSpace X] {S : Set X}
    [PathConnectedSpace ↥S] {φ : singularCochain X ℚ 0}
    (h : IsVanishingOn (singularCoboundary ℚ X ℚ 0 φ) S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    φ (SingularSimplex.vertexAt x) = φ (SingularSimplex.vertexAt y) :=
  eq_of_path_of_isVanishingOn h
    ((PathConnectedSpace.somePath (⟨x, hx⟩ : ↥S) ⟨y, hy⟩).map continuous_subtype_val)
    fun _ => Subtype.coe_prop _

end AlgebraicTopology

namespace CassonGordon

namespace PantsCentre

variable {n : ℕ} [NeZero n] {a b : ℤ} {D : Set ℂ} {s : ℂ → ℂ}

open Classical in
/-- The sheet of a point for a root `s`, and `1` where there is none. -/
def index (s : ℂ → ℂ) (p : PantsCentre n a b) : rootsOfUnity n ℂ :=
  if h : (p.root / s p.x) ^ n = 1 then rootsOfUnity.mkOfPowEq _ h else 1

theorem root_eq_index_mul (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z) {p : PantsCentre n a b} (hp : p.x ∈ D) :
    p.root = ((index s p : ℂˣ) : ℂ) * s p.x := by
  have h : (p.root / s p.x) ^ n = 1 := by
    rw [div_pow, hs _ hp, p.root_pow]
    exact div_self (pantsFunction_ne_zero p.x_ne_zero p.x_ne_one)
  rw [index, dif_pos h, rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ (ne_zero_of_pow_eq h₀ hs hp)]

theorem index_eq (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z)
    {p : PantsCentre n a b} {g : rootsOfUnity n ℂ} (hp : p ∈ sheet D s g) : index s p = g :=
  Subtype.ext (Units.ext (mul_right_cancel₀ (ne_zero_of_pow_eq h₀ hs hp.1)
    ((root_eq_index_mul h₀ hs hp.1).symm.trans hp.2)))

/-- A function of the sheet, as a cochain of degree zero. -/
def level (s : ℂ → ℂ) :
    (rootsOfUnity n ℂ → ℚ) →ₗ[ℚ] singularCochain (PantsCentre n a b) ℚ 0 where
  toFun α σ := α (index s (SingularSimplex.toMap σ default))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem level_vertexAt (s : ℂ → ℂ) (α : rootsOfUnity n ℂ → ℚ) (p : PantsCentre n a b) :
    level s α (SingularSimplex.vertexAt p) = α (index s p) := by
  show α (index s (SingularSimplex.toMap (SingularSimplex.vertexAt p) default)) = _
  rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
  rfl

/-- A function of the sheet has no coboundary. -/
theorem isVanishingOn_coboundary_level (hDo : IsOpen D) (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    (hsc : ContinuousOn s D) (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z)
    (α : rootsOfUnity n ℂ → ℚ) :
    IsVanishingOn (singularCoboundary ℚ (PantsCentre n a b) ℚ 0 (level s α)) (x ⁻¹' D) := by
  rw [← iUnion_sheet h₀ hs]
  exact isVanishingOn_coboundary_iUnion (isOpen_sheet hDo h₀ hsc hs)
    (fun g g' hg => disjoint_sheet h₀ hs hg) α fun g p hp => by
      rw [level_vertexAt, index_eq h₀ hs hp]

omit [NeZero n] in
/-- A cochain without coboundary over a contractible set is constant on each sheet. -/
theorem eq_of_mem_sheet [ContractibleSpace ↥D] (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    (hsc : ContinuousOn s D) (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z)
    {φ : singularCochain (PantsCentre n a b) ℚ 0}
    (hφ : IsVanishingOn (singularCoboundary ℚ _ ℚ 0 φ) (x ⁻¹' D)) {g : rootsOfUnity n ℂ}
    {p q : PantsCentre n a b} (hp : p ∈ sheet D s g) (hq : q ∈ sheet D s g) :
    φ (SingularSimplex.vertexAt p) = φ (SingularSimplex.vertexAt q) :=
  have := contractibleSpace_sheet (n := n) (a := a) (b := b) h₀ hsc hs g
  eq_of_isVanishingOn_pathConnected (hφ.mono fun _ h => h.1) hp hq

/-- The point over `z` in the sheet `g`. -/
def sheetPoint (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z)
    (g : rootsOfUnity n ℂ) {z : ℂ} (hz : z ∈ D) : PantsCentre n a b :=
  mk z 0 (((g : ℂˣ) : ℂ) * s z) (h₀ z hz).1 (h₀ z hz).2 (by
    rw [mul_pow, hs z hz, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n (g : ℂˣ)).1 g.2,
      Units.val_one, one_mul])

omit [NeZero n] in
theorem sheetPoint_mem (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1)
    (hs : ∀ z ∈ D, s z ^ n = pantsFunction a b z) (g : rootsOfUnity n ℂ) {z : ℂ} (hz : z ∈ D) :
    sheetPoint h₀ hs g hz ∈ sheet D s g := by
  simpa [sheetPoint, sheet] using hz

/-- **The values over one point decide.** -/
theorem isVanishingOn_over_of_fibre [ContractibleSpace ↥D] (hDo : IsOpen D)
    (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    {φ : singularCochain (PantsCentre n a b) ℚ 0}
    (hφ : IsVanishingOn (singularCoboundary ℚ _ ℚ 0 φ) (x ⁻¹' D))
    (h : ∀ p : PantsCentre n a b, p.x = z₀ → p.fibre = 0 → φ (SingularSimplex.vertexAt p) = 0) :
    IsVanishingOn φ (x ⁻¹' D) := by
  obtain ⟨s, hsc, hs⟩ := exists_root (n := n) a b hDo h₀
  refine isVanishingOn_zero_iff.2 fun p hp => ?_
  rw [eq_of_mem_sheet h₀ hsc hs hφ (g := index s p) ⟨hp, root_eq_index_mul h₀ hs hp⟩
    (sheetPoint_mem h₀ hs (index s p) hz₀)]
  exact h _ (by simp [sheetPoint]) (by simp [sheetPoint])

/-- **Extension from a contractible part.** -/
theorem exists_extension_zero {E : Set ℂ} [ContractibleSpace ↥D] [ContractibleSpace ↥E]
    (hDo : IsOpen D) (hEo : IsOpen E) (h₀ : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) (hED : E ⊆ D)
    {w : singularCochain (PantsCentre n a b) ℚ 0}
    (hw : IsVanishingOn (singularCoboundary ℚ _ ℚ 0 w) (x ⁻¹' E)) :
    ∃ h : singularCochain (PantsCentre n a b) ℚ 0,
      IsVanishingOn (singularCoboundary ℚ _ ℚ 0 h) (x ⁻¹' D) ∧ IsVanishingOn (h - w) (x ⁻¹' E) := by
  obtain ⟨s, hsc, hs⟩ := exists_root (n := n) a b hDo h₀
  obtain ⟨z₀, hz₀⟩ : Nonempty ↥E := inferInstance
  have hsE : ∀ z ∈ E, s z ^ n = pantsFunction a b z := fun z hz => hs z (hED hz)
  let α : rootsOfUnity n ℂ → ℚ := fun g =>
    w (SingularSimplex.vertexAt (sheetPoint (fun z hz => h₀ z (hED hz)) hsE g hz₀))
  have hl := isVanishingOn_coboundary_level hDo h₀ hsc hs α
  refine ⟨level s α, hl, isVanishingOn_over_of_fibre hEo (fun z hz => h₀ z (hED hz)) hz₀
    (by rw [map_sub]; exact (hl.mono (preimage_mono hED)).sub hw) fun p hp hp' => ?_⟩
  have hpD : p.x ∈ D := hp ▸ hED hz₀
  rw [Pi.sub_apply, level_vertexAt, sub_eq_zero]
  refine congrArg (fun q => w (SingularSimplex.vertexAt q)) (ext ?_ ?_ ?_)
  · simp [sheetPoint, hp]
  · simp [sheetPoint, hp']
  · simp [sheetPoint, root_eq_index_mul h₀ hs hpD, hp]

end PantsCentre

end CassonGordon
