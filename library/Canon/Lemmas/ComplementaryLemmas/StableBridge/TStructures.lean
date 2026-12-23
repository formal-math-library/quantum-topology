import Canon.CategoryTheory.Presentable.DGCategory.TStructure.Basic
import Canon.Lemmas.ComplementaryLemmas.StableBridge.Cubes
import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.InfinityCat.Stable.SquareTriangle
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# t-structures by connective parts and by degrees

A t-structure on a stable infinity-category is given by its connective and its coconnective part.
Their shifts are the two families of classes of a t-structure by degrees, and every such family
arises in this way.  The degrees of the shifts are homological, those of the families cohomological.

## Main definitions and results

* `ComplementaryLemmas.isFiberSequence_iff`: fibre sequences by cubes and by squares.
* `ComplementaryLemmas.tStructure`: the t-structure by degrees.
* `ComplementaryLemmas.isTStructure_of_tStructure`, `ComplementaryLemmas.le_iff_mem_connectiveFrom`,
  `ComplementaryLemmas.ge_iff_mem_coconnectiveUpTo`: the converse.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite Pretriangulated
open SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {C : SSet.{u}}

/-- The corners of a square, read as a cube. -/
theorem cubeCorner_cubeSquare (f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (S : Finset (Fin 2)) :
    cubeCorner (cubeSquare ≫ f) S =
      f.app _ (unitSquareVertex (memberIndex 0 S) (memberIndex 1 S)) := by
  refine congrArg (f.app (op ⦋0⦌)) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl

/-- Fibre sequences are the cofibre squares. -/
theorem isFiberSequence_iff (hC : IsStableCategory C) {a b c : C _⦋0⦌} :
    IsFiberSequence a b c ↔ ∃ F, IsCoexactTriangle C F ∧ squareCorner C F 0 0 = a ∧
      squareCorner C F 1 0 = b ∧ squareCorner C F 1 1 = c := by
  have := hC.quasicategory
  constructor
  · rintro ⟨q, hq, rfl, rfl, hz, rfl⟩
    have e : homOfVertex (diagramVertex (squareCube ≫ q)) = squareCube ≫ q :=
      homOfVertex_diagramVertex_eq _
    rw [isCartesianCube_iff_isPullbackSquare, isPullbackSquare_iff_isPushoutSquare_of_stable hC]
      at hq
    refine ⟨diagramVertex (squareCube ≫ q), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [squareCorner, e]
      exact hz
    · rwa [e]
    all_goals
      rw [squareCorner, e]
      rfl
  · rintro ⟨F, hF, rfl, rfl, rfl⟩
    have e : squareCube ≫ cubeSquare ≫ homOfVertex F = homOfVertex F := by
      rw [← Category.assoc, squareCube_cubeSquare, Category.id_comp]
    refine ⟨cubeSquare ≫ homOfVertex F, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isCartesianCube_iff_isPullbackSquare, e,
        isPullbackSquare_iff_isPushoutSquare_of_stable hC]
      exact hF.2
    · exact cubeCorner_cubeSquare _ _
    · exact cubeCorner_cubeSquare _ _
    · exact (cubeCorner_cubeSquare _ _).symm ▸ hF.1
    · exact cubeCorner_cubeSquare _ _

/-- The last two objects of a fibre sequence that starts with zero are isomorphic, and the last
object of a fibre sequence through zero is a suspension of the first. -/
theorem nonempty_iso_and_isSuspension (hC : IsStableCategory C) {a b c : C _⦋0⦌}
    (h : IsFiberSequence a b c) :
    (IsZeroVertex C a → Nonempty (hoObj b ≅ hoObj c)) ∧
      (IsZeroVertex C b → InfinityCat.IsSuspension C a c) := by
  obtain ⟨F, hF, rfl, rfl, rfl⟩ := (isFiberSequence_iff hC).1 h
  refine ⟨fun ha ↦ ?_, fun hb ↦
    ⟨F, (vertex_mem_fullSubcomplex_iff_pred _ _).2 ⟨hF, hb⟩, rfl, rfl⟩⟩
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨f, g, k, hT⟩ := exists_distTriang_of_isCoexactTriangle (φ := suspensionShiftIso hC)
    (fun _ ↦ Iff.rfl) hC hF
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1 (isZero_hoObj_of_isZeroVertex ha)
  exact ⟨asIso g⟩

/-- Suspension raises the degree by one. -/
theorem mem_shift_iff_of_isSuspension (hC : IsStableCategory C) (P : Set (C _⦋0⦌)) (n : ℤ)
    {x y : C _⦋0⦌} (h : InfinityCat.IsSuspension C x y) :
    (∃ p ∈ P, IsShift C n p x) ↔ ∃ p ∈ P, IsShift C (n + 1) p y := by
  have h₁ : IsShift C 1 x y := ⟨y, h, ⟨Iso.refl _⟩⟩
  refine ⟨fun ⟨p, hp, hx⟩ ↦ ⟨p, hp, SatakeTheory.DerivedFoundations.isShift_add hC hx h₁⟩,
    fun ⟨p, hp, hy⟩ ↦ ⟨p, hp, ?_⟩⟩
  have := SatakeTheory.DerivedFoundations.isShift_add hC hy (h₁.neg hC)
  rwa [add_neg_cancel_right] at this

variable {P Q : Set (C _⦋0⦌)}

/-- **The t-structure by degrees.** The classes of the cohomological degrees at most `n` and at
least `n` are the shifts of the connective and of the coconnective part. -/
def tStructure (h : IsTStructure C P Q) : SSet.TStructure C where
  isStable := isStable_of_isStableCategory h.isStableCategory
  le n x := x ∈ connectiveFrom C P (-n)
  ge n x := x ∈ coconnectiveUpTo C Q (-n)
  le_of_equiv {n _ _ _} hz hs := (FurtherTheory.isTStructure_degree h (-n)).connective_of_iso
    ((nonempty_iso_and_isSuspension h.isStableCategory hs).1 hz)
  ge_of_equiv {n _ _ _} hz hs := (FurtherTheory.isTStructure_degree h (-n)).coconnective_of_iso
    ((nonempty_iso_and_isSuspension h.isStableCategory hs).1 hz)
  le_shift {n _ _ _} hz hs := by
    have := mem_shift_iff_of_isSuspension h.isStableCategory P (-n)
      ((nonempty_iso_and_isSuspension h.isStableCategory hs).2 hz)
    rwa [show -n + 1 = -(n - 1) by ring] at this
  ge_shift {n _ _ _} hz hs := by
    have := mem_shift_iff_of_isSuspension h.isStableCategory Q (-n)
      ((nonempty_iso_and_isSuspension h.isStableCategory hs).2 hz)
    rwa [show -n + 1 = -(n - 1) by ring] at this
  le_mono hnm hx := SatakeTheory.DerivedFoundations.connectiveFrom_antitone h (neg_le_neg hnm) hx
  ge_mono hnm hx := SatakeTheory.DerivedFoundations.coconnectiveUpTo_monotone h (neg_le_neg hnm) hx
  orthogonal {n x y} hx hy := by
    have := h.isStableCategory.quasicategory
    obtain ⟨y', hy'⟩ := exists_isSuspension h.isStableCategory y
    refine (FurtherNotions.Generation.trivialFibrations_toUnit_homSpace_iff x y).2
      ((FurtherTheory.isTStructure_degree h (-n)).arrowsFill hx ⟨y', ?_, hy'⟩)
    have := (mem_shift_iff_of_isSuspension h.isStableCategory Q (-(n + 1)) hy').1 hy
    rwa [show -(n + 1) + 1 = -n by ring] at this
  truncation n x := by
    obtain ⟨F, hF, rfl, ha, y, hy, hs⟩ :=
      (FurtherTheory.isTStructure_degree h (-n)).exists_triangle x
    refine ⟨squareCorner C F 0 0, squareCorner C F 1 1, ha, ?_,
      (isFiberSequence_iff h.isStableCategory).2 ⟨F, hF, rfl, rfl, rfl⟩⟩
    refine (mem_shift_iff_of_isSuspension h.isStableCategory Q (-(n + 1)) hs).2 ?_
    rwa [show -(n + 1) + 1 = -n by ring]

/-- The connective part in degree zero. -/
theorem tStructure_le_zero_iff (h : IsTStructure C P Q) (x : C _⦋0⦌) :
    (tStructure h).le 0 x ↔ x ∈ P :=
  ⟨fun ⟨_, hp, e⟩ ↦ h.connective_of_iso e hp, fun hx ↦ ⟨x, hx, ⟨Iso.refl _⟩⟩⟩

/-- The coconnective part in degree zero. -/
theorem tStructure_ge_zero_iff (h : IsTStructure C P Q) (x : C _⦋0⦌) :
    (tStructure h).ge 0 x ↔ x ∈ Q :=
  ⟨fun ⟨_, hp, e⟩ ↦ h.coconnective_of_iso e hp, fun hx ↦ ⟨x, hx, ⟨Iso.refl _⟩⟩⟩

/-- Isomorphic objects are the last two objects of a fibre sequence that starts with zero. -/
theorem exists_isFiberSequence_of_iso (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (e : hoObj x ≅ hoObj y) : ∃ z, IsZeroVertex C z ∧ IsFiberSequence z x y := by
  have := hC.quasicategory
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq e.hom
  obtain ⟨v, hv⟩ := hC.exists_zero
  obtain ⟨w, hw, h₀, hpb⟩ :=
    exists_fiber_of_hasFiniteColimits_op (isStable_of_isStableCategory hC).2.2.2.1 hv f
  have hpo := (isPullbackSquare_iff_isPushoutSquare_of_stable hC w).1 hpb
  have hx : w.app _ (unitSquareVertex 1 0) = x :=
    ((unitSquareEdge 1 0 1 1).map w).src_eq.symm.trans ((congrArg (C.δ 1) hw).trans f.src_eq)
  have hy : w.app _ (unitSquareVertex 1 1) = y :=
    ((unitSquareEdge 1 0 1 1).map w).tgt_eq.symm.trans ((congrArg (C.δ 0) hw).trans f.tgt_eq)
  have hz : IsZeroVertex C (w.app _ (unitSquareVertex 0 1)) := h₀.symm ▸ hv
  refine ⟨w.app _ (unitSquareVertex 0 0), ?_, (isFiberSequence_iff hC).2
    ⟨diagramVertex w, ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · let := hoPreadditive hC
    let := suspensionHasShift hC
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := additive_shiftFunctor_hoFunctor hC
    let := cofiberPretriangulated hC (suspensionShiftIso hC)
    obtain ⟨δ, hδ⟩ := exists_isCofiberTriangle_of_square hC (suspensionShiftIso hC) hz hpo
      (((unitSquareEdge 0 0 1 0).map w).ofEq rfl hx) f rfl hw
    have : IsIso (Truncated.HomotopyCategory.homMk f.toTruncated) := hf ▸ e.isIso_hom
    exact isZeroVertex_of_iso ((isZero_hoObj_of_isZeroVertex hv).iso
      (Triangle.isZero₁_of_isIso₂ (C := hoFunctor.obj C) _ hδ this)) hv
  all_goals simp only [squareCorner, homOfVertex_diagramVertex_eq]
  exacts [hz, hpo, hx, hy]

/-- The objects of degree at most `n` are closed under isomorphism. -/
theorem TStructure.le_of_iso (t : SSet.TStructure C) {n : ℤ} {x y : C _⦋0⦌}
    (e : hoObj x ≅ hoObj y) (hx : t.le n x) : t.le n y :=
  have ⟨_, hz, h⟩ := exists_isFiberSequence_of_iso (isStableCategory_of_isStable t.isStable) e
  t.le_of_equiv hz h hx

/-- The objects of degree at least `n` are closed under isomorphism. -/
theorem TStructure.ge_of_iso (t : SSet.TStructure C) {n : ℤ} {x y : C _⦋0⦌}
    (e : hoObj x ≅ hoObj y) (hx : t.ge n x) : t.ge n y :=
  have ⟨_, hz, h⟩ := exists_isFiberSequence_of_iso (isStableCategory_of_isStable t.isStable) e
  t.ge_of_equiv hz h hx

/-- A suspension is the last object of a fibre sequence through zero. -/
theorem exists_isFiberSequence_of_isSuspension (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (h : InfinityCat.IsSuspension C x y) : ∃ z, IsZeroVertex C z ∧ IsFiberSequence x z y := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨hF, hz⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hF
  exact ⟨_, hz, (isFiberSequence_iff hC).2 ⟨F, hF, rfl, rfl, rfl⟩⟩

/-- **The connective and the coconnective part of a t-structure by degrees.** -/
theorem isTStructure_of_tStructure (t : SSet.TStructure C) :
    IsTStructure C {x | t.le 0 x} {x | t.ge 0 x} := by
  have hC := isStableCategory_of_isStable t.isStable
  have := hC.quasicategory
  refine ⟨hC, fun ⟨e⟩ hx ↦ TStructure.le_of_iso t e hx, fun ⟨e⟩ hx ↦ TStructure.ge_of_iso t e hx,
    fun h hx ↦ ?_, fun h hy ↦ ?_, fun hx hy h ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, hz, h⟩ := exists_isFiberSequence_of_isSuspension hC h
    exact t.le_mono (by omega) ((t.le_shift hz h).1 hx)
  · obtain ⟨z, hz, h⟩ := exists_isFiberSequence_of_isSuspension hC h
    exact t.ge_mono (by omega) ((t.ge_shift (n := 1) hz h).2 hy)
  · obtain ⟨z, hz, h⟩ := exists_isFiberSequence_of_isSuspension hC h
    exact FurtherNotions.Generation.subsingleton_hom_of_contractible
      (t.orthogonal hx ((t.ge_shift (n := 1) hz h).2 hy))
  · obtain ⟨a, c, ha, hc, h⟩ := t.truncation 0 x
    obtain ⟨F, hF, rfl, rfl, rfl⟩ := (isFiberSequence_iff hC).1 h
    obtain ⟨y, hy⟩ := exists_isSuspension hC (squareCorner C F 1 1)
    obtain ⟨z, hz, h⟩ := exists_isFiberSequence_of_isSuspension hC hy
    exact ⟨F, hF, rfl, ha, y, (t.ge_shift hz h).1 hc, hy⟩

/-- A family of classes of objects that is closed under isomorphism and compatible with suspension
consists of the shifts of its class in degree zero. -/
theorem mem_iff_exists_isShift (hC : IsStableCategory C) {R : ℤ → C _⦋0⦌ → Prop}
    (hiso : ∀ {n x y}, Nonempty (hoObj x ≅ hoObj y) → R n x → R n y)
    (hshift : ∀ {n x y}, InfinityCat.IsSuspension C x y → (R n x ↔ R (n - 1) y)) (n : ℤ)
    (x : C _⦋0⦌) : R n x ↔ ∃ p, R 0 p ∧ IsShift C (-n) p x := by
  have key : ∀ (m : ℕ) (k : ℤ) {a b : C _⦋0⦌}, IsIteratedSuspension C m a b →
      (R k a ↔ R (k - m) b) := fun m ↦ by
    induction m with
    | zero => exact fun k a b ⟨e⟩ ↦ by simpa using ⟨hiso ⟨e⟩, hiso ⟨e.symm⟩⟩
    | succ m ih =>
      rintro k a b ⟨c, hc, h⟩
      rw [hshift hc, ih _ h, Nat.cast_succ, ← sub_sub, sub_right_comm]
  have key' : ∀ (m : ℤ) {a b : C _⦋0⦌}, IsShift C m a b → (R 0 a ↔ R (-m) b) := fun m a b h ↦ by
    cases m with
    | ofNat m => simpa using key m 0 h
    | negSucc m => simpa using (key (m + 1) (m + 1) h).symm
  obtain ⟨p, hp⟩ := SatakeTheory.DerivedFoundations.exists_isShift hC n x
  have hpx : IsShift C (-n) p x := ((hp p).2 ⟨Iso.refl _⟩).neg hC
  refine ⟨fun h ↦ ⟨p, (key' _ hpx).2 (by rwa [neg_neg]), hpx⟩, fun ⟨q, hq, h⟩ ↦ ?_⟩
  simpa using (key' _ h).1 hq

/-- **A t-structure by degrees is that of its connective part.** -/
theorem le_iff_mem_connectiveFrom (t : SSet.TStructure C) (n : ℤ) (x : C _⦋0⦌) :
    t.le n x ↔ x ∈ connectiveFrom C {x | t.le 0 x} (-n) := by
  have hC := isStableCategory_of_isStable t.isStable
  refine mem_iff_exists_isShift (R := t.le) hC (fun ⟨e⟩ hx ↦ TStructure.le_of_iso t e hx)
    (fun h ↦ ?_) n x
  obtain ⟨z, hz, h⟩ := exists_isFiberSequence_of_isSuspension hC h
  exact t.le_shift hz h

/-- **A t-structure by degrees is that of its coconnective part.** -/
theorem ge_iff_mem_coconnectiveUpTo (t : SSet.TStructure C) (n : ℤ) (x : C _⦋0⦌) :
    t.ge n x ↔ x ∈ coconnectiveUpTo C {x | t.ge 0 x} (-n) := by
  have hC := isStableCategory_of_isStable t.isStable
  refine mem_iff_exists_isShift (R := t.ge) hC (fun ⟨e⟩ hx ↦ TStructure.ge_of_iso t e hx)
    (fun h ↦ ?_) n x
  obtain ⟨z, hz, h⟩ := exists_isFiberSequence_of_isSuspension hC h
  exact t.ge_shift hz h

end ComplementaryLemmas
