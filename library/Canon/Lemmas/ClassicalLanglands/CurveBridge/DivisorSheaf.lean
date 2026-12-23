import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineSections
import Canon.Lemmas.ClassicalLanglands.CurveBridge.FamilySheaf
import Canon.Lemmas.ClassicalLanglands.CurveBridge.GenericFibre
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# The line bundle of a divisor

On a smooth projective connected curve a divisor `D` gives the sheaf of rational functions with
poles bounded by `D`; near each point it has the frame given by a function whose order is `-D`.

## Main definitions

* `CurveBridge.divisorFamily`, `CurveBridge.divisorSection`, `CurveBridge.divisorValue`.

## Main results

* `CurveBridge.exists_isFrame_divisorSection`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]

/-- The function field, as a module over the local ring at a point. -/
abbrev FunctionAt (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] (_x : X) : Type u :=
  X.functionField

/-- The germ of a function acts on rational functions through the function field. -/
theorem germ_smul_eq {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) (a : Γ(X, U))
    (z : FunctionAt X x) : X.presheaf.germ U x hx a • z = X.germToFunctionField U a * z :=
  (Algebra.smul_def _ _).trans
    (congrArg (· * z) (Scheme.algebraMap_germ_eq_germToFunctionField X hx a))

variable {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- The constant families with poles bounded by a divisor. -/
def divisorFamily :
    letI := functionFieldAlgebra f
    (Place k X.functionField →₀ ℤ) → LocalFamily (FunctionAt X) :=
  letI := functionFieldAlgebra f
  fun D ↦
  { sections U :=
      { carrier := {s | (∀ x y : U, s x = s y) ∧ ∀ (y : closedPoints X) (hy : y.1 ∈ U),
          s ⟨y.1, hy⟩ ∈ CurveField.divisorLattice D (toPlace f y)}
        add_mem' hs ht := ⟨fun x y ↦ congrArg₂ (· + ·) (hs.1 x y) (ht.1 x y),
          fun y hy ↦ Submodule.add_mem _ (hs.2 y hy) (ht.2 y hy)⟩
        zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ Submodule.zero_mem _⟩
        smul_mem' a s hs := ⟨fun x y ↦ by
            have : Nonempty U := ⟨x⟩
            change X.presheaf.germ U x.1 x.2 a • s x = X.presheaf.germ U y.1 y.2 a • s y
            rw [germ_smul_eq, germ_smul_eq, hs.1 x y],
          fun y hy ↦ by
            have : Nonempty U := ⟨⟨y.1, hy⟩⟩
            have h1 : X.germToFunctionField U a ∈ CurveField.ordGE (toPlace f y) 0 := by
              rw [CurveField.ordGE_zero, CurveField.mem_regular, mem_toPlace_ring_iff]
              exact ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField X hy a⟩
            have h2 := CurveField.mul_mem_ordGE h1 (hs.2 y hy)
            rw [zero_add] at h2
            change X.presheaf.germ U y.1 hy a • s ⟨y.1, hy⟩ ∈ _
            rw [germ_smul_eq]
            exact h2⟩ }
    res_mem := fun h _ hs ↦
      ⟨fun x y ↦ hs.1 ⟨x.1, h x.2⟩ ⟨y.1, h y.2⟩, fun y hy ↦ hs.2 y (h hy)⟩
    mem_of_local := fun {U s} h ↦ by
      refine ⟨fun x y ↦ ?_, fun y hy ↦ ?_⟩
      · obtain ⟨V, hV, hxV, hs, -⟩ := h x.1 x.2
        obtain ⟨W, hW, hyW, ht, -⟩ := h y.1 y.2
        have : Nonempty V := ⟨⟨_, hxV⟩⟩
        have : Nonempty W := ⟨⟨_, hyW⟩⟩
        exact (hs ⟨x.1, hxV⟩ ⟨_, genericPoint_mem V⟩).trans
          (ht ⟨_, genericPoint_mem W⟩ ⟨y.1, hyW⟩)
      · obtain ⟨V, hV, hyV, -, hs⟩ := h y.1 hy
        exact hs y hyV }

variable (D : letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ)

/-- A rational function with poles bounded by the divisor on an open, as a section. -/
def divisorSection (U : X.Opens) (c : X.functionField)
    (hc : letI := functionFieldAlgebra f
      ∀ y : closedPoints X, y.1 ∈ U → c ∈ CurveField.divisorLattice D (toPlace f y)) :
    Γ((divisorFamily f D).sheaf, U) :=
  (⟨fun _ ↦ c, fun _ _ ↦ rfl, fun y hy ↦ hc y hy⟩ : (divisorFamily f D).sections U)

/-- The value at a point of a section of the sheaf of a divisor. -/
def divisorValue {V : X.Opens} (s : Γ((divisorFamily f D).sheaf, V)) (x : V) : X.functionField :=
  (show (divisorFamily f D).sections V from s).1 x

/-- The value of a multiple of the section of a function. -/
theorem divisorValue_frameMap {U V : X.Opens} (h : V ≤ U) {c : X.functionField}
    (hc : letI := functionFieldAlgebra f
      ∀ y : closedPoints X, y.1 ∈ U → c ∈ CurveField.divisorLattice D (toPlace f y))
    (a : Fin 1 → Γ(X, V)) (x : V) :
    divisorValue f D
        (frameMap (divisorFamily f D).sheaf (fun _ : Fin 1 ↦ divisorSection f D U c hc) h a) x =
      X.presheaf.germ V x.1 x.2 (a 0) • (c : FunctionAt X x.1) := by
  rw [frameMap, Fin.sum_univ_one]
  rfl

/-- A function whose order is minus the divisor on an open is a frame there. -/
theorem isFrame_divisorSection {U : X.Opens} {c : X.functionField} (hc0 : c ≠ 0)
    (hord : letI := functionFieldAlgebra f
      ∀ y : closedPoints X, y.1 ∈ U → CurveField.ord (toPlace f y) c = -D (toPlace f y))
    (hc : letI := functionFieldAlgebra f
      ∀ y : closedPoints X, y.1 ∈ U → c ∈ CurveField.divisorLattice D (toPlace f y)) :
    IsFrame (divisorFamily f D).sheaf fun _ : Fin 1 ↦ divisorSection f D U c hc := by
  let _ := functionFieldAlgebra f
  intro V h
  refine ⟨fun a b hab ↦ funext fun i ↦ ?_, fun s ↦ ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    refine TopCat.Presheaf.section_ext ⟨X.presheaf, X.IsSheaf⟩ V _ _ fun x hx ↦ ?_
    have h1 := congrArg (fun s ↦ divisorValue f D s ⟨x, hx⟩) hab
    simp only [divisorValue_frameMap, Algebra.smul_def] at h1
    exact IsFractionRing.injective (X.presheaf.stalk x) X.functionField
      (mul_right_cancel₀ hc0 h1)
  · by_cases hV : Nonempty V
    · let z₀ := divisorValue f D s ⟨_, genericPoint_mem V⟩
      have hz (x : V) : divisorValue f D s x = z₀ := (show (divisorFamily f D).sections V from s).2.1 x _
      obtain ⟨a, ha⟩ := exists_germToFunctionField_eq (U := V) (z₀ / c) fun x hx ↦ by
        rcases eq_genericPoint_or_isClosed f x with rfl | hcl
        · exact mem_range_algebraMap_stalk_genericPoint rfl _
        · rw [← mem_toPlace_ring_iff f ⟨x, hcl⟩]
          have hs := (show (divisorFamily f D).sections V from s).2.2 ⟨x, hcl⟩ hx
          change divisorValue f D s ⟨x, hx⟩ ∈ CurveField.ordGE _ _ at hs
          rw [hz, CurveField.mem_ordGE] at hs
          rcases eq_or_ne z₀ 0 with h0 | h0
          · rw [h0, zero_div]
            exact zero_mem _
          · rw [CurveField.mem_ring_iff _ (div_ne_zero h0 hc0), div_eq_mul_inv,
              CurveField.ord_mul _ h0 (inv_ne_zero hc0), CurveField.ord_inv,
              hord ⟨x, hcl⟩ (h hx)]
            have := hs.resolve_left h0
            omega
      refine ⟨fun _ ↦ a, Subtype.ext (funext fun x ↦ ?_)⟩
      refine (divisorValue_frameMap f D h hc _ x).trans ?_
      rw [germ_smul_eq, ha, div_mul_cancel₀ _ hc0]
      exact (hz x).symm
    · exact ⟨0, Subtype.ext (funext fun x ↦ absurd ⟨x⟩ hV)⟩

/-- Near each point a function of order minus the divisor gives a frame. -/
theorem exists_isFrame_divisorSection (x : X) :
    letI := functionFieldAlgebra f
    ∃ (U : X.Opens) (c : X.functionField)
      (hc : ∀ y : closedPoints X, y.1 ∈ U → c ∈ CurveField.divisorLattice D (toPlace f y)),
      x ∈ U ∧ c ≠ 0 ∧
        (∀ y : closedPoints X, y.1 ∈ U → CurveField.ord (toPlace f y) c = -D (toPlace f y)) ∧
        IsFrame (divisorFamily f D).sheaf fun _ : Fin 1 ↦ divisorSection f D U c hc := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨c, hc0, hc⟩ : ∃ c : X.functionField, c ≠ 0 ∧
      ∀ y : closedPoints X, y.1 = x → CurveField.ord (toPlace f y) c = -D (toPlace f y) := by
    by_cases hx : x ∈ closedPoints X
    · obtain ⟨π, hπ0, hπ⟩ := CurveField.exists_ord_eq_one (toPlace f ⟨x, hx⟩)
      refine ⟨π ^ (-D (toPlace f ⟨x, hx⟩)), zpow_ne_zero _ hπ0, fun y hy ↦ ?_⟩
      obtain rfl : y = ⟨x, hx⟩ := Subtype.ext hy
      rw [CurveField.ord_zpow, hπ, mul_one]
    · exact ⟨1, one_ne_zero, fun y hy ↦ absurd (hy ▸ y.2) hx⟩
  let B : Set X := Subtype.val ''
    {y : closedPoints X | CurveField.ord (toPlace f y) c ≠ -D (toPlace f y)}
  have hB : B.Finite := by
    refine Set.Finite.image _ ((((CurveField.finite_setOf_ord_ne_zero (k := k) c).union
      D.hasFiniteSupport).preimage (f := toPlace f) (toPlace_injective f).injOn).subset
        fun y hy ↦ ?_)
    by_contra hn
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, Function.mem_support, not_or,
      not_not] at hn
    exact hy (by rw [hn.1, hn.2, neg_zero])
  have hBc : IsClosed B := by
    rw [← B.biUnion_of_singleton]
    exact hB.isClosed_biUnion fun y ⟨z, _, hz⟩ ↦ hz ▸ z.2
  let U : X.Opens := ⟨Bᶜ, hBc.isOpen_compl⟩
  have hU : ∀ y : closedPoints X, y.1 ∈ U →
      CurveField.ord (toPlace f y) c = -D (toPlace f y) :=
    fun y hy ↦ not_not.1 fun h ↦ hy ⟨y, h, rfl⟩
  have hmem : ∀ y : closedPoints X, y.1 ∈ U → c ∈ CurveField.divisorLattice D (toPlace f y) :=
    fun y hy ↦ Or.inr (hU y hy).ge
  exact ⟨U, c, hmem, fun ⟨y, hy, hyx⟩ ↦ hy (hc y hyx), hc0, hU,
    isFrame_divisorSection f D hc0 hU hmem⟩

end ClassicalLanglands.CurveBridge
