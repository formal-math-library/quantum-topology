import Canon.Lemmas.FurtherTheory.CornerGeneration.LineValues
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.BadArcHeights
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.Monogon
import Canon.Lemmas.QuantumTrace.SLn.Balanced
import Canon.Lemmas.QuantumTrace.SLn.EdgeFormLink
import Canon.Lemmas.QuantumTrace.SLn.SmallVertexCount
import Canon.Lemmas.QuantumTrace.SLn.TriangleFamily
import Canon.Lemmas.Skein.BadArcs
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Lemmas.Skein.MonogonEndChart
import Canon.Lemmas.Skein.ThreeEdgesCorner
import Canon.FurtherTheorems.SLnQuantumTrace
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Mathlib.GroupTheory.IndexNSmul

/-!
# Tests for the balanced Fock–Goncharov algebra and the reduced `SLₙ` skein algebra
-/

namespace FurtherTheorems.SLnQuantumTrace.Sanity

open Set Surface Skein IdealTriangulation
open scoped Manifold ContDiff

noncomputable section

universe u v t

section Balanced

variable {n : ℕ} {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-! ### Balanced exponents -/

/-- A small vertex of the triangle from three numerals. -/
abbrev sv {n : ℕ} (i j k : Fin n) (h : (i : ℕ) + j + k = n := by decide) : SmallVertex n :=
  ⟨![i, j, k], h⟩

/-- A function of the small vertices is balanced exactly when on each face it is, modulo `n`, an
integer combination of the three coordinates. -/
theorem mem_balancedExponents {k : lam.smallVertices n → ℤ} :
    k ∈ balancedExponents lam n ↔ ∀ f, ∃ c : Fin 3 → ℤ, ∀ b,
      (n : ℤ) ∣ k (lam.smallVertex f b) - ∑ i, c i * ((b.1 i : ℕ) : ℤ) := by
  have key : triangleBalancedExponents n = SLnTriangle.balancedExponents n := by
    refine le_antisymm (AddSubgroup.closure_le _ |>.2 ?_) fun k ⟨c, hc⟩ => ?_
    · rintro k (⟨i, rfl⟩ | hk)
      · exact ⟨Pi.single i 1, fun b => by simp [Pi.single_apply]⟩
      · exact ⟨0, fun b => by simpa using hk b⟩
    · have h : k = (∑ i, c i • fun b : SmallVertex n => ((b.1 i : ℕ) : ℤ)) +
          fun b => k b - ∑ i, c i * ((b.1 i : ℕ) : ℤ) := by
        funext b
        simp [Finset.sum_apply]
      rw [h]
      exact add_mem (sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (.inl ⟨i, rfl⟩)) _)
        (AddSubgroup.subset_closure (.inr hc))
  change (∀ f, _ ∈ triangleBalancedExponents n) ↔ _
  rw [key]
  rfl

/-- The exponents with values in `nℤ` are balanced: the balanced algebra contains the `n`-th powers
of the generators, the original Fock–Goncharov algebra. -/
theorem nsmul_mem_balancedExponents (k : lam.smallVertices n → ℤ) :
    n • k ∈ balancedExponents lam n :=
  mem_balancedExponents.2 fun f => ⟨0, fun b => by simp⟩

/-- For `n = 2` a function of the small vertices, the midpoints of the sides, is balanced exactly
when the function of the edges is balanced in the sense of Bonahon and Wong: an even sum on each
face. -/
theorem mem_balancedExponents_two {k : lam.smallVertices 2 → ℤ} {a : E → ℤ}
    (h : ∀ f j v, (v.1 (j + 2) : ℕ) = 0 → k (lam.smallVertex f v) = a (lam.side f j)) :
    k ∈ balancedExponents lam 2 ↔ a ∈ Surface.balancedExponents lam.side := by
  rw [mem_balancedExponents]
  refine forall_congr' fun f => ?_
  have hU : ∀ P : SmallVertex 2 → Prop, (∀ b, P b) ↔ P (sv 1 1 0) ∧ P (sv 0 1 1) ∧ P (sv 1 0 1) :=
    fun P => ⟨fun hP => ⟨hP _, hP _, hP _⟩, fun hP b => by
      have : b = sv 1 1 0 ∨ b = sv 0 1 1 ∨ b = sv 1 0 1 := by revert b; decide
      rcases this with rfl | rfl | rfl
      exacts [hP.1, hP.2.1, hP.2.2]⟩
  simp only [hU]
  rw [h f 0 (sv 1 1 0) rfl, h f 1 (sv 0 1 1) rfl, h f 2 (sv 1 0 1) rfl]
  simp only [Fin.sum_univ_three]
  change (∃ c : Fin 3 → ℤ, (2 : ℤ) ∣ a (lam.side f 0) - (c 0 * 1 + c 1 * 1 + c 2 * 0) ∧
    (2 : ℤ) ∣ a (lam.side f 1) - (c 0 * 0 + c 1 * 1 + c 2 * 1) ∧
    (2 : ℤ) ∣ a (lam.side f 2) - (c 0 * 1 + c 1 * 0 + c 2 * 1)) ↔ Even _
  refine ⟨fun ⟨c, h0, h1, h2⟩ => Int.even_iff.2 (by omega), fun he => ?_⟩
  refine ⟨![a (lam.side f 0), 0, a (lam.side f 1)], ?_⟩
  have := Int.even_iff.1 he
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-- For `n = 3` a function of the seven small vertices of the triangle is balanced exactly when its
values satisfy five congruences modulo `3`. -/
theorem mem_balancedExponents_three {k : triangle.smallVertices 3 → ℤ} {a b c d e f z : ℤ}
    (ha : k (triangle.smallVertex () (sv 2 1 0)) = a)
    (hb : k (triangle.smallVertex () (sv 1 2 0)) = b)
    (hc : k (triangle.smallVertex () (sv 0 2 1)) = c)
    (hd : k (triangle.smallVertex () (sv 0 1 2)) = d)
    (he : k (triangle.smallVertex () (sv 1 0 2)) = e)
    (hf : k (triangle.smallVertex () (sv 2 0 1)) = f)
    (hz : k (triangle.smallVertex () (sv 1 1 1)) = z) :
    k ∈ balancedExponents triangle 3 ↔
      3 ∣ a + b ∧ 3 ∣ c + d ∧ 3 ∣ e + f ∧ 3 ∣ a + c + e ∧ 3 ∣ z + e - a := by
  have hU : ∀ P : SmallVertex 3 → Prop, (∀ b, P b) ↔ P (sv 2 1 0) ∧ P (sv 1 2 0) ∧ P (sv 0 2 1) ∧
      P (sv 0 1 2) ∧ P (sv 1 0 2) ∧ P (sv 2 0 1) ∧ P (sv 1 1 1) :=
    fun P => ⟨fun hP => ⟨hP _, hP _, hP _, hP _, hP _, hP _, hP _⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ b => by
        have : b = sv 2 1 0 ∨ b = sv 1 2 0 ∨ b = sv 0 2 1 ∨ b = sv 0 1 2 ∨ b = sv 1 0 2 ∨
          b = sv 2 0 1 ∨ b = sv 1 1 1 := by revert b; decide
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  rw [mem_balancedExponents]
  simp only [hU, ha, hb, hc, hd, he, hf, hz, Fin.sum_univ_three]
  change (∀ _, ∃ x : Fin 3 → ℤ, 3 ∣ a - (x 0 * 2 + x 1 * 1 + x 2 * 0) ∧
    3 ∣ b - (x 0 * 1 + x 1 * 2 + x 2 * 0) ∧ 3 ∣ c - (x 0 * 0 + x 1 * 2 + x 2 * 1) ∧
    3 ∣ d - (x 0 * 0 + x 1 * 1 + x 2 * 2) ∧ 3 ∣ e - (x 0 * 1 + x 1 * 0 + x 2 * 2) ∧
    3 ∣ f - (x 0 * 2 + x 1 * 0 + x 2 * 1) ∧ 3 ∣ z - (x 0 * 1 + x 1 * 1 + x 2 * 1)) ↔ _
  refine ⟨fun h => ?_, fun h _ => ⟨![e, a - 2 * e, 0], ?_⟩⟩
  · obtain ⟨x, h⟩ := h ()
    omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega

/-- The balanced exponents have the rank of all exponents, the number of small vertices. -/
theorem finrank_balancedExponents [Fintype F] (hn : n ≠ 0) :
    Module.finrank ℤ (balancedExponents lam n) = Nat.card (lam.smallVertices n) := by
  have : (nsmulAddMonoidHom (α := lam.smallVertices n → ℤ) n).range.FiniteIndex :=
    ⟨by rw [AddSubgroup.index_range_nsmul]; exact pow_ne_zero _ hn⟩
  have : (balancedExponents lam n).FiniteIndex :=
    AddSubgroup.finiteIndex_of_le (H := (nsmulAddMonoidHom (α := lam.smallVertices n → ℤ) n).range)
      fun k ⟨l, hl⟩ => hl ▸ nsmul_mem_balancedExponents l
  rw [AddSubgroup.finrank_eq_of_finiteIndex, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-! ### The balanced algebra -/

section Algebra

variable [Fintype F] {R : Type*} [CommRing R] {w : Rˣ}

/-- A monomial lies in the balanced algebra exactly when its exponent is balanced. -/
theorem e_mem_balanced_iff [Nontrivial R] {k : lam.smallVertices n → ℤ} :
    QuantumTorus.e w (lam.nForm n) k ∈ balanced w lam n ↔ k ∈ balancedExponents lam n :=
  QuantumTorus.e_mem_latticeSubalgebra_iff

/-- For `n = 2` the balanced monomials are those of Bonahon and Wong. -/
theorem e_mem_balanced_two [Nontrivial R] {k : lam.smallVertices 2 → ℤ} {a : E → ℤ}
    (h : ∀ f j v, (v.1 (j + 2) : ℕ) = 0 → k (lam.smallVertex f v) = a (lam.side f j)) :
    QuantumTorus.e w (lam.nForm 2) k ∈ balanced w lam 2 ↔ a ∈ Surface.balancedExponents lam.side :=
  e_mem_balanced_iff.trans (mem_balancedExponents_two h)

/-- The balanced monomials span the balanced algebra. -/
theorem balanced_eq_span : Subalgebra.toSubmodule (balanced w lam n) =
    Submodule.span R (QuantumTorus.e w (lam.nForm n) '' balancedExponents lam n) :=
  rfl

end Algebra

/-- The small vertices of the `2`-triangulation are the midpoints of the edges. -/
theorem exists_midpoints : ∃ m : E ≃ lam.smallVertices 2,
    ∀ f k v, (v.1 (k + 2) : ℕ) = 0 → lam.smallVertex f v = m (lam.side f k) := by
  have key : ∀ {f g : F} {k l : Fin 3}, lam.side f k = lam.side g l ↔
      lam.smallVertex f (SmallVertex.alongSide (n := 2) k 0) =
        lam.smallVertex g (SmallVertex.alongSide l 0) := by
    intro f g k l
    have hz : ∀ a b : Fin 3, ((SmallVertex.alongSide (n := 2) a 0).point : Fin 3 → ℝ) (b + 2) = 0 →
        b = a := fun a b h =>
      SmallVertex.eq_of_alongSide_eq_zero a b _ ((SmallVertex.point_apply_eq_zero_iff _ _).1 h)
    have h0 : ∀ a : Fin 3, ((SmallVertex.alongSide (n := 2) a 0).point : Fin 3 → ℝ) (a + 2) = 0 :=
      fun a => (SmallVertex.point_apply_eq_zero_iff _ _).2 (SmallVertex.alongSide_apply a 0).2.2
    refine ⟨fun h => Subtype.ext (lam.faceMap_eq_faceMap_iff.2 ?_), fun h => ?_⟩
    · by_cases hfg : (f, k) = (g, l)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfg
        exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨k, l, hfg, h, h0 k, h0 l, ?_, ?_⟩ <;>
          simp only [SmallVertex.point, (SmallVertex.alongSide_apply l _).1,
            (SmallVertex.alongSide_apply l _).2.1, (SmallVertex.alongSide_apply k _).1,
            (SmallVertex.alongSide_apply k _).2.1] <;> rfl
    · rcases lam.faceMap_eq_faceMap_iff.1 (congrArg Subtype.val h) with ⟨rfl, hx⟩ |
        ⟨k', l', -, h', hk, hl, -⟩
      · rw [hz l k (by rw [← hx]; exact h0 k)]
      · rwa [hz k k' hk, hz l l' hl] at h'
  choose f k hfk using lam.side_surjective
  have hv : ∀ (g : F) (l : Fin 3) (v : SmallVertex 2), (v.1 (l + 2) : ℕ) = 0 →
      lam.smallVertex g v = lam.smallVertex (f (lam.side g l))
        (SmallVertex.alongSide (k (lam.side g l)) 0) := fun g l v h0 => by
    obtain ⟨j, rfl⟩ := SmallVertex.exists_eq_alongSide l v h0
    rw [show j = 0 from Subsingleton.elim (α := Fin 1) j 0]
    exact key.1 (hfk _).symm
  refine ⟨Equiv.ofBijective (fun e => lam.smallVertex (f e) (SmallVertex.alongSide (k e) 0))
    ⟨fun e e' h => ?_, fun v => ?_⟩, hv⟩
  · rw [← hfk e, ← hfk e']
    exact key.2 h
  · obtain ⟨⟨g, b⟩, hb⟩ := v.2
    have h3 : ∀ b : SmallVertex 2, ∃ l : Fin 3, (b.1 (l + 2) : ℕ) = 0 := by decide
    obtain ⟨l, hl⟩ := h3 b
    exact ⟨lam.side g l, (hv g l b hl).symm.trans (Subtype.ext hb)⟩

/-- **Bonahon and Wong's case.**  For `n = 2` the Fock–Goncharov torus is the Chekhov–Fock algebra
of the edges, for the square of the parameter, and the balanced algebra is the balanced
Chekhov–Fock algebra. -/
theorem exists_algEquiv_chekhovFock [Fintype F] {R : Type*} [CommRing R] (w : Rˣ) :
    ∃ Φ : ChekhovFock R (w ^ 2) lam.side ≃ₐ[R] FockGoncharovTorus R w lam 2,
      (∀ (a : E → ℤ) (k : lam.smallVertices 2 → ℤ),
        (∀ f j v, (v.1 (j + 2) : ℕ) = 0 → k (lam.smallVertex f v) = a (lam.side f j)) →
          Φ (QuantumTorus.e _ _ a) = QuantumTorus.e w (lam.nForm 2) k) ∧
      (ChekhovFock.balanced (w ^ 2) lam.side).map (Φ : _ →ₐ[R] _) = balanced w lam 2 := by
  obtain ⟨m, hm⟩ := exists_midpoints (lam := lam)
  let φ : (E → ℤ) ≃+ (lam.smallVertices 2 → ℤ) := AddEquiv.arrowCongr m (AddEquiv.refl ℤ)
  have hφ : ∀ a f j v, (v.1 (j + 2) : ℕ) = 0 → φ a (lam.smallVertex f v) = a (lam.side f j) :=
    fun a f j v h => by
      rw [hm f j v h]
      exact congrArg a (m.symm_apply_apply _)
  have hform : ∀ a b, lam.nForm 2 (φ a) (φ b) = 2 * edgeForm lam.side a b := fun a b =>
    nForm_two_eq_edgeForm lam _ _ a b (hφ a) (hφ b)
  let f : ChekhovFock R (w ^ 2) lam.side →ₐ[R] FockGoncharovTorus R w lam 2 :=
    QuantumTorus.lift (fun a => QuantumTorus.e w (lam.nForm 2) (φ a)) (fun a b => by
      rw [QuantumTorus.e_mul_e, hform, map_add, zpow_mul]
      rfl) (by rw [map_zero, QuantumTorus.e_zero])
  let g : FockGoncharovTorus R w lam 2 →ₐ[R] ChekhovFock R (w ^ 2) lam.side :=
    QuantumTorus.lift (fun k => QuantumTorus.e (w ^ 2) (edgeForm lam.side) (φ.symm k))
      (fun a b => by
      have := hform (φ.symm a) (φ.symm b)
      rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
      rw [QuantumTorus.e_mul_e, this, map_add, zpow_mul]
      rfl) (by rw [map_zero, QuantumTorus.e_zero])
  have hf : ∀ a, f (QuantumTorus.e _ _ a) = QuantumTorus.e w (lam.nForm 2) (φ a) :=
    QuantumTorus.lift_e _ _ _
  have hg : ∀ k, g (QuantumTorus.e _ _ k) = QuantumTorus.e (w ^ 2) (edgeForm lam.side) (φ.symm k) :=
    QuantumTorus.lift_e _ _ _
  have hbal : ∀ a, φ a ∈ balancedExponents lam 2 ↔ a ∈ Surface.balancedExponents lam.side :=
    fun a => mem_balancedExponents_two (hφ a)
  refine ⟨AlgEquiv.ofAlgHom f g (QuantumTorus.algHom_ext fun k => ?_)
    (QuantumTorus.algHom_ext fun a => ?_), fun a k h => ?_, ?_⟩
  · rw [AlgHom.comp_apply, hg, hf, φ.apply_symm_apply]
    rfl
  · rw [AlgHom.comp_apply, hf, hg, φ.symm_apply_apply]
    rfl
  · refine (hf a).trans (congrArg _ (funext fun v => ?_))
    obtain ⟨e, rfl⟩ := m.surjective v
    obtain ⟨f, j, rfl⟩ := lam.side_surjective e
    have h0 := (SmallVertex.alongSide_apply (n := 2) j 0).2.2
    rw [← hm f j _ h0, h f j _ h0, hφ a f j _ h0]
  · refine Subalgebra.toSubmodule_injective ?_
    change Submodule.map f.toLinearMap (Submodule.span R _) = Submodule.span R _
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨φ a, (hbal a).2 ha, (hf a).symm⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨φ.symm k, (hbal _).1 (by rwa [φ.apply_symm_apply]), (hf _).trans ?_⟩
      rw [φ.apply_symm_apply]

/-- **The quantum trace is balanced.**  There is a quantum trace with values in the balanced
algebras. -/
theorem exists_quantumTrace_mem_balanced {R : Type*} [CommRing R] (hn : 2 ≤ n) (w : Rˣ) :
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr ∧
        ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
          [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
          [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) x,
          Tr S o F E lam h x ∈ balanced w lam n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ε, hε, hval⟩ := SLnCounit.exists_isEvaluation (w ^ n) hn
  obtain ⟨Tr, hTr, h⟩ := SLnTriangle.exists_isSLnQuantumTrace_balanced hn w
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hg => (hg.existsUnique_isSLnSplittingHom hn (w ^ n)).exists) hε
    (fun _ _ _ hL hG _ hj => SLnCounit.exists_signCount_eq_of_isValue (w ^ n) hval hL hG hj)
  refine ⟨Tr, hTr, fun S _ _ _ o F E _ lam hs x => ?_⟩
  exact QuantumTorus.mem_latticeSubalgebra.2 (Submodule.span_mono
    (Set.image_mono fun _ ha => mem_balancedExponents.2 ha) (h S o F E lam hs x))

/-! ### The fractions of the balanced algebra -/

section Fractions

variable [Fintype F] {R : Type*} [CommRing R] [IsDomain R] {w : Rˣ}

/-- The balanced algebra inside its fractions. -/
def toFraction : balanced w lam n →ₐ[R] BalancedFraction w lam n :=
  OreLocalization.numeratorAlgHom R _

/-- The fractions are not all equal: zero is no denominator. -/
theorem nontrivial_fraction : Nontrivial (BalancedFraction w lam n) :=
  inferInstance

/-- The fractions form a division ring. -/
theorem isUnit_of_ne_zero (x : BalancedFraction w lam n) (hx : x ≠ 0) : IsUnit x :=
  hx.isUnit

/-- **The universal property of the fractions.**  The balanced algebra embeds in its fractions, and
an injective algebra map from it to a division ring extends in one way to the fractions. -/
theorem existsUnique_extension : Function.Injective (toFraction (w := w) (lam := lam) (n := n)) ∧
    ∀ {D : Type*} [DivisionRing D] [Algebra R D] (f : balanced w lam n →ₐ[R] D),
      Function.Injective f → ∃! g : BalancedFraction w lam n →ₐ[R] D, ∀ x, g (toFraction x) = f x :=
  ⟨OreLocalization.numeratorHom_injective, fun f hf => ⟨OreLocalization.liftInjective f hf,
    OreLocalization.liftInjective_numeratorHom f hf, OreLocalization.eq_liftInjective f hf⟩⟩

/-- For `n = 2` the fractions of the balanced algebra are the square root fraction algebra of
Bonahon and Wong. -/
theorem exists_algEquiv_balancedFraction :
    ∃ Ψ : BalancedFraction w lam 2 ≃ₐ[R] ChekhovFock.balancedFraction (w ^ 2) lam.side,
      ∀ (a : E → ℤ) (k : lam.smallVertices 2 → ℤ) (hk : QuantumTorus.e w _ k ∈ balanced w lam 2),
        (∀ f j v, (v.1 (j + 2) : ℕ) = 0 → k (lam.smallVertex f v) = a (lam.side f j)) →
          (Ψ (toFraction ⟨_, hk⟩)).1 = QuantumTorus.toFractionField _ _ (QuantumTorus.e _ _ a) := by
  obtain ⟨Φ, hΦ, hbal⟩ := exists_algEquiv_chekhovFock (lam := lam) w
  have : Finite E := Finite.of_surjective (fun p : F × Fin 3 => lam.side p.1 p.2) fun e => by
    obtain ⟨f, k, h⟩ := lam.side_surjective e
    exact ⟨(f, k), h⟩
  let i : ChekhovFock R (w ^ 2) lam.side →ₐ[R]
      QuantumTorus.FractionField R (w ^ 2) (edgeForm lam.side) := QuantumTorus.toFractionField _ _
  let j : balanced w lam 2 →ₐ[R] QuantumTorus.FractionField R (w ^ 2) (edgeForm lam.side) :=
    i.comp ((Φ.symm : _ →ₐ[R] _).comp (balanced w lam 2).val)
  have hj : Function.Injective j :=
    QuantumTorus.toFractionField_injective.comp (Φ.symm.injective.comp Subtype.val_injective)
  have hto : ∀ P ∈ ChekhovFock.balanced (w ^ 2) lam.side, ∃ p : balanced w lam 2, j p = i P :=
    fun P hP => ⟨⟨Φ P, hbal ▸ ⟨P, hP, rfl⟩⟩, congrArg i (Φ.symm_apply_apply P)⟩
  have hfrom : ∀ p : balanced w lam 2,
      Φ.symm p ∈ ChekhovFock.balanced (w ^ 2) lam.side := fun p => by
    obtain ⟨P, hP, e⟩ : (p : FockGoncharovTorus R w lam 2) ∈
        (ChekhovFock.balanced (w ^ 2) lam.side).map (Φ : _ →ₐ[R] _) := by
      rw [hbal]
      exact p.2
    rwa [Φ.symm_apply_eq.2 e.symm]
  have hmem : ∀ x, x ∈ ChekhovFock.balancedFraction (w ^ 2) lam.side ↔
      ∃ a b : balanced w lam 2, b ≠ 0 ∧ x = j a * (j b)⁻¹ := fun x => by
    constructor
    · rintro ⟨P, hP, Q, hQ, hQ0, rfl⟩
      obtain ⟨p, hp⟩ := hto P hP
      obtain ⟨q, hq⟩ := hto Q (ChekhovFock.range_squareHom_le_balanced _ _ hQ)
      refine ⟨p, q, fun h => hQ0 (QuantumTorus.toFractionField_injective ?_), by rw [hp, hq]⟩
      rw [h, map_zero] at hq
      rw [map_zero]
      exact hq.symm
    · rintro ⟨a, b, -, rfl⟩
      exact ChekhovFock.toFractionField_mul_inv_mem_balancedFraction _ _ (hfrom a) (hfrom b)
  have hore : ∀ a b : balanced w lam 2, a ≠ 0 → b ≠ 0 → ∃ u v : balanced w lam 2, u ≠ 0 ∧ v ≠ 0 ∧
      a * u = b * v := fun a b => MonomialBasis.exists_right_common_multiple
    ((QuantumTorus.basis w _).map
      (QuantumTorus.latticeEquiv w _ (balancedExponents lam 2)).toLinearEquiv)
    fun u v => ⟨((w ^ lam.nForm 2 u v : Rˣ) : R), by
      simp only [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply]
      rw [← map_mul, QuantumTorus.basis_mul_basis, map_smul]
      rfl⟩
  refine ⟨OreLocalization.equivSubalgebra j hj _ hore hmem, fun a k hk h => ?_⟩
  refine (OreLocalization.liftInjective_numeratorHom j hj _).trans ?_
  exact congrArg i (Φ.symm_apply_eq.2 (hΦ a k h).symm)

/-- **The fractions inside those of the whole torus.**  The fractions of the balanced algebra embed
into the fractions of the Fock–Goncharov torus, and there a monomial is a fraction of balanced
elements only if its exponent is balanced. -/
theorem exists_embedding :
    ∃ ι : BalancedFraction w lam n →ₐ[R] QuantumTorus.FractionField R w (lam.nForm n),
      Function.Injective ι ∧
      (∀ x : balanced w lam n, ι (toFraction x) =
        QuantumTorus.toFractionField w (lam.nForm n) x) ∧
      ∀ k, QuantumTorus.toFractionField w _ (QuantumTorus.e w (lam.nForm n) k) ∈ ι.range ↔
        k ∈ balancedExponents lam n := by
  let j : balanced w lam n →ₐ[R] QuantumTorus.FractionField R w (lam.nForm n) :=
    (QuantumTorus.toFractionField w (lam.nForm n)).comp (balanced w lam n).val
  have hj : Function.Injective j :=
    QuantumTorus.toFractionField_injective.comp Subtype.val_injective
  have hι := OreLocalization.liftInjective_numeratorHom j hj
  refine ⟨OreLocalization.liftInjective j hj, OreLocalization.liftInjective_injective j hj, hι,
    fun k => ⟨?_, fun hk => ⟨toFraction ⟨_, QuantumTorus.e_mem_latticeSubalgebra hk⟩, hι _⟩⟩⟩
  rintro ⟨x, hx⟩
  obtain ⟨r, s, hs, rfl⟩ := OreLocalization.exists_eq_inv_mul x
  -- the monomial divides the balanced element `s` into the balanced element `r`
  have key : (s : FockGoncharovTorus R w lam n) * QuantumTorus.e w (lam.nForm n) k = r := by
    refine QuantumTorus.toFractionField_injective ?_
    rw [map_mul]
    refine (congrArg (_ * ·) hx.symm).trans ?_
    refine (congrArg (· * _) (hι s).symm).trans ((map_mul _ _ _).symm.trans ?_)
    rw [mul_inv_cancel_left₀ (OreLocalization.numeratorHom_ne_zero hs)]
    exact hι r
  have hconj : ∀ s ∈ balanced w lam n, QuantumTorus.e w (lam.nForm n) (-k) * s *
      QuantumTorus.e w (lam.nForm n) k ∈ balanced w lam n := fun s hs => by
    refine Submodule.span_induction (fun _ ⟨l, hl, e⟩ => ?_) ?_ (fun x y _ _ hx hy => ?_)
      (fun c x _ hx => ?_) (QuantumTorus.mem_latticeSubalgebra.1 hs)
    · rw [← e, QuantumTorus.e_mul_e, smul_mul_assoc, QuantumTorus.e_mul_e,
        show -k + l + k = l by abel]
      exact Subalgebra.smul_mem _
        (Subalgebra.smul_mem _ (QuantumTorus.e_mem_latticeSubalgebra hl) _) _
    · rw [mul_zero, zero_mul]
      exact zero_mem _
    · rw [mul_add, add_mul]
      exact add_mem hx hy
    · rw [mul_smul_comm, smul_mul_assoc]
      exact Subalgebra.smul_mem _ hx c
  refine QuantumTorus.e_mem_latticeSubalgebra_iff.1 <|
    QuantumTorus.mem_latticeSubalgebra_of_mul_mem (balancedExponents lam n) (hconj s s.2)
      (fun h => hs (Subtype.ext ?_)) ?_
  · rwa [(QuantumTorus.isUnit_e k).mul_left_eq_zero, (QuantumTorus.isUnit_e (-k)).mul_right_eq_zero]
      at h
  · rw [mul_assoc, key, ← mul_assoc, QuantumTorus.e_mul_e_neg, smul_mul_assoc, one_mul]
    exact Subalgebra.smul_mem _ r.2 _

/-- The fractions do not depend on the choice of numerators and denominators. -/
theorem exists_algEquiv_of_oreSet
    (h : OreLocalization.OreSet (nonZeroDivisors (balanced w lam n))) :
    ∃ Φ : BalancedFraction w lam n ≃ₐ[R]
        @OreLocalization (balanced w lam n) _ (nonZeroDivisors (balanced w lam n)) h
          (balanced w lam n) _,
      ∀ x : balanced w lam n, Φ (toFraction x) = @OreLocalization.numeratorHom (balanced w lam n) _
        (nonZeroDivisors (balanced w lam n)) h x :=
  OreLocalization.exists_algEquiv_of_oreSet _ h

end Fractions

end Balanced

/-! ### Bad arcs -/

section Arcs

variable {n : ℕ}

/-- A corner arc is a simple arc over the standard curve of a chart at a boundary puncture, from one
of its ends to the other. -/
theorem isCornerArc_iff {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {i j : Fin n}
    {W : FramedWeb (𝓡∂ 2) S n} : IsCornerArc o i j W ↔
      ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedCorner o ψ ∧
        Prod.fst '' W.carrier = ψ '' cornerCurve ∧
        (W.IsSimpleArc {ψ (halfPlanePt 0 (-1))} {ψ (halfPlanePt 0 1)} i j ∨
          W.IsSimpleArc {ψ (halfPlanePt 0 1)} {ψ (halfPlanePt 0 (-1))} j i) := by
  simp only [IsCornerArc, sep_cornerCurve.1, sep_cornerCurve.2, image_singleton]

/-- **The bad arcs of the triangle.**  A corner arc of the triangle with the state `i` on the side
that leaves the corner and `j` on the side that arrives there is bad exactly for `i < j`. -/
theorem isBadArc_iff {i j : Fin n} {W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} n}
    (h : IsCornerArc ModelTriangle.orientation i j W) :
    IsBadArc ModelTriangle.orientation W ↔ i < j := by
  refine ⟨fun ⟨i', j', hij, h'⟩ => ?_, fun hij => ⟨i, j, hij, h⟩⟩
  obtain ⟨ψ, hψ, -, hs⟩ := isCornerArc_iff.1 h
  obtain ⟨ψ', hψ', -, hs'⟩ := isCornerArc_iff.1 h'
  obtain ⟨k, hk⟩ := exists_isSimpleArc_edgeSet hψ hs
  obtain ⟨k', hk'⟩ := exists_isSimpleArc_edgeSet hψ' hs'
  obtain ⟨-, rfl, rfl⟩ :=
    (hasCornerEnds_of_isSimpleArc hk).unique (hasCornerEnds_of_isSimpleArc hk')
  exact hij

/-- **The arcs around the corners of the triangle.**  At every corner and for any states `i` on the
side that leaves the corner and `j` on the side that arrives there, there are corner arcs in both
directions, and these arcs are bad exactly for `i < j`. -/
theorem exists_isCornerArc (k : Fin 3) (i j : Fin n) :
    ∃ W W' : FramedWeb (𝓡∂ 2) ModelTriangle.{0} n,
      IsCornerArc ModelTriangle.orientation i j W ∧
        W.IsSimpleArc (ModelTriangle.triangulation.edgeSet k)
          (ModelTriangle.triangulation.edgeSet (k + 2)) i j ∧
        (IsBadArc ModelTriangle.orientation W ↔ i < j) ∧
      IsCornerArc ModelTriangle.orientation i j W' ∧
        W'.IsSimpleArc (ModelTriangle.triangulation.edgeSet (k + 2))
          (ModelTriangle.triangulation.edgeSet k) j i ∧
        (IsBadArc ModelTriangle.orientation W' ↔ i < j) := by
  obtain ⟨ψ, hψ, h0, h1⟩ := exists_isOrientedCorner.{0} k
  obtain ⟨W, W', hW, hs, hW', hs'⟩ := exists_isSimpleArc hψ i j one_ne_zero
  have hc := isCornerArc_iff.2 ⟨ψ, hψ, hW, .inl hs⟩
  have hc' := isCornerArc_iff.2 ⟨ψ, hψ, hW', .inr hs'⟩
  exact ⟨W, W', hc, isSimpleArc_mono (singleton_subset_iff.2 h0) (singleton_subset_iff.2 h1) hs,
    isBadArc_iff hc, hc', isSimpleArc_mono (singleton_subset_iff.2 h1) (singleton_subset_iff.2 h0)
      hs', isBadArc_iff hc'⟩

/-- A surface without boundary has no bad arcs. -/
theorem not_isBadArc {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (h : (𝓡∂ 2).boundary S = ∅)
    (W : FramedWeb (𝓡∂ 2) S n) : ¬IsBadArc o W := by
  rintro ⟨i, j, -, hW⟩
  obtain ⟨ψ, hψ, -⟩ := isCornerArc_iff.1 hW
  have := (hψ.2.2.2.1 (halfPlanePt 0 1) (halfPlanePt_zero_ne_zero one_ne_zero)).2
    (by rw [halfPlanePt_val_zero, max_self])
  rw [h] at this
  exact this

/-- **The monogon has no bad arcs.**  The half-plane is a monogon with its vertex at infinity.  An
arc around this vertex cuts off a half-disc, so it is not a bad arc, whatever its states are. -/
theorem not_isBadArc_monogon {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    (hW : Prod.fst '' W.carrier = MonogonEnd.chart '' cornerCurve) :
    ¬IsBadArc halfPlaneOrientation W := fun ⟨_, _, _, ψ, hψ, h, _⟩ =>
  hψ.2.2.2.2 ⟨id, isOrientedHalfDisc_id, by
    rw [image_id, ← h, hW]; exact MonogonEnd.image_cornerCurve.symm⟩

/-- A surface has bad arcs exactly when it has bad arcs in the sense of Costantino and Lê, whose
states are signs: both go around its boundary punctures. -/
theorem exists_isBadArc_iff {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} (hn : 2 ≤ n) :
    (∃ W : FramedWeb (𝓡∂ 2) S n, IsBadArc o W) ↔
      ∃ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ, T.IsBadArc o := by
  constructor
  · rintro ⟨W, i, j, -, hW⟩
    obtain ⟨ψ, hψ, -⟩ := isCornerArc_iff.1 hW
    exact ⟨_, (isCornerArc_arcTangle_arch hψ hψ.isTangleParam_arch (-1) 1).isBadArc⟩
  · rintro ⟨T, T₀, ⟨ψ, f, hψ, -⟩, -⟩
    obtain ⟨W, -, hW, hs, -⟩ :=
      exists_isSimpleArc hψ (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ one_ne_zero
    exact ⟨W, _, _, Fin.mk_lt_mk.2 zero_lt_one, isCornerArc_iff.2 ⟨ψ, hψ, hW, .inl hs⟩⟩

end Arcs

section Reduced

variable {n : ℕ} {R : Type*} [CommRing R]

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {v : Rˣ}

/-- The quotient map is onto, and its kernel is the ideal of the bad arcs. -/
theorem ofStated_surjective_and_ker : Function.Surjective (ReducedSLnSkein.ofStated n o R v) ∧
    ∀ x, ReducedSLnSkein.ofStated n o R v x = 0 ↔ x ∈ badArcIdeal n o R v :=
  ⟨RingCon.mkₐ_surjective _, fun _ => (RingCon.eq _).trans (TwoSidedIdeal.mem_iff _ _).symm⟩

/-- **The universal property of the reduced algebra.**  An algebra map on the stated skein algebra
that kills the bad arcs factors in one way through the reduced algebra. -/
theorem existsUnique_lift {A : Type*} [Ring A] [Algebra R A] (φ : StatedSLnSkein n o R v →ₐ[R] A)
    (h : ∀ W, IsBadArc o W → φ (StatedSLnSkein.mk o R v W) = 0) :
    ∃! φ' : ReducedSLnSkein n o R v →ₐ[R] A, φ'.comp (ReducedSLnSkein.ofStated n o R v) = φ := by
  have hle : badArcIdeal n o R v ≤ TwoSidedIdeal.ker φ.toRingHom :=
    TwoSidedIdeal.span_le.2 fun _ ⟨W, hW, e⟩ => (TwoSidedIdeal.mem_ker _).2 (e ▸ h W hW)
  refine ⟨RingCon.liftₐ _ φ fun x y hxy => ?_, AlgHom.ext fun _ => rfl, fun φ' hφ' => ?_⟩
  · have := (TwoSidedIdeal.mem_ker _).1 (hle ((TwoSidedIdeal.rel_iff _ x y).1 hxy))
    exact sub_eq_zero.1 ((map_sub φ x y).symm.trans this)
  · refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := ofStated_surjective_and_ker.1 y
    exact DFunLike.congr_fun hφ' x

/-- **Either end of a bad arc may be the higher one.**  On a triangulated surface all bad arcs lie
in the ideal generated by those whose smaller state is at the lower end, if both ends lie on one
boundary edge, and in the ideal generated by those whose smaller state is then at the higher end. -/
theorem badArcIdeal_eq_span {F E : Type*} {lam : IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) {r : ℝ → ℝ → Prop} (hr : r = (· < ·) ∨ r = (· > ·)) :
    badArcIdeal n o R v = TwoSidedIdeal.span {x | ∃ W : FramedWeb (𝓡∂ 2) S n, IsBadArc o W ∧
      (∀ i j, i < j → ∀ p ∈ W.states i, ∀ q ∈ W.states j,
        connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
          connectedComponentIn ((𝓡∂ 2).boundary S) q.1 → r p.2 q.2) ∧
      StatedSLnSkein.mk o R v W = x} :=
  le_antisymm (badArcIdeal_le hlam hr fun W hW h => TwoSidedIdeal.subset_span ⟨W, hW, h, rfl⟩)
    (TwoSidedIdeal.span_mono fun _ ⟨W, hW, _, e⟩ => ⟨W, hW, e⟩)

/-- On a surface without boundary nothing is divided out. -/
theorem ofStated_bijective (h : (𝓡∂ 2).boundary S = ∅) :
    Function.Bijective (ReducedSLnSkein.ofStated n o R v) := by
  refine ⟨?_, ofStated_surjective_and_ker.1⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_lift (AlgHom.id R (StatedSLnSkein n o R v))
    fun W hW => absurd hW (not_isBadArc o h W)
  exact Function.LeftInverse.injective (g := φ) fun x => DFunLike.congr_fun hφ x

end

/-- **The quantum trace of the triangle kills the bad arcs.** -/
theorem apply_eq_zero_of_isBadArc {w : Rˣ}
    {φ : StatedSLnSkein n ModelTriangle.orientation.{0} R (w ^ n) →ₐ[R]
      FockGoncharovTorus R w ModelTriangle.triangulation n}
    (hφ : IsSLnTriangleMap.HasArcValues w ModelTriangle.triangulation () φ)
    {W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} n} (h : IsBadArc ModelTriangle.orientation W) :
    φ (StatedSLnSkein.mk _ R (w ^ n) W) = 0 := by
  obtain ⟨i, j, hij, hW⟩ := h
  obtain ⟨ψ, hψ, -, hs⟩ := isCornerArc_iff.1 hW
  obtain ⟨k, hk | hk⟩ := exists_isSimpleArc_edgeSet hψ hs
  · exact ((hφ.2 k i j W).1 hk).trans (if_neg hij.not_ge)
  · exact ((hφ.2 k i j W).2 hk).trans (if_neg hij.not_ge)

/-- So the quantum trace of the triangle is defined on the reduced skein algebra. -/
theorem exists_algHom_reduced (hn : 2 ≤ n) (w : Rˣ) :
    ∃ φ : ReducedSLnSkein n ModelTriangle.orientation.{0} R (w ^ n) →ₐ[R]
        FockGoncharovTorus R w ModelTriangle.triangulation n,
      IsSLnTriangleMap.HasArcValues w ModelTriangle.triangulation ()
        (φ.comp (ReducedSLnSkein.ofStated n _ R (w ^ n))) := by
  obtain ⟨φ, hφ⟩ := SLnTriangle.exists_forall_isSLnTriangleMap hn w ModelTriangle _ Unit (Fin 3)
    ModelTriangle.triangulation ModelTriangle.isSmooth_triangulation
  have hφ := (FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 (hφ (fun _ _ h => Prod.ext rfl h) ())).2
  obtain ⟨φ', h, -⟩ := existsUnique_lift φ fun _ => apply_eq_zero_of_isBadArc hφ
  exact ⟨φ', h ▸ hφ⟩

/-- A corner arc of the triangle with equal states is not zero in the reduced algebra. -/
theorem ofStated_ne_zero [Nontrivial R] (hn : 2 ≤ n) (w : Rˣ) {i : Fin n}
    {W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} n} (h : IsCornerArc ModelTriangle.orientation i i W) :
    ReducedSLnSkein.ofStated n ModelTriangle.orientation R (w ^ n)
      (StatedSLnSkein.mk _ R (w ^ n) W) ≠ 0 := by
  intro h0
  have : NeZero n := ⟨by omega⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_reduced (R := R) hn w
  obtain ⟨ψ, hψ, -, hs⟩ := isCornerArc_iff.1 h
  obtain ⟨k, hk⟩ := exists_isSimpleArc_edgeSet hψ hs
  have h1 := hk.imp (hφ.2 k i i W).1 (hφ.2 k i i W).2
  simp only [AlgHom.comp_apply, h0, map_zero, slnCornerValue, slnReverseCornerValue, le_rfl,
    if_true, FurtherTheory.CornerGeneration.climbingPaths_self, Finset.sum_singleton] at h1
  exact h1.elim (QuantumTorus.e_ne_zero _ ·.symm) (QuantumTorus.e_ne_zero _ ·.symm)

/-- **The reduced algebra for `n = 2`.**  Exactly the bad ones among the corner arcs of the triangle
are zero in the reduced algebra. -/
theorem ofStated_eq_zero_iff [Nontrivial R] (w : Rˣ) {i j : Fin 2}
    {W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} 2} (h : IsCornerArc ModelTriangle.orientation i j W) :
    ReducedSLnSkein.ofStated 2 ModelTriangle.orientation R (w ^ 2)
      (StatedSLnSkein.mk _ R (w ^ 2) W) = 0 ↔ i < j := by
  refine ⟨fun h0 => not_le.1 fun hji => ?_, fun hij => ofStated_surjective_and_ker.2 _ |>.2
    (TwoSidedIdeal.subset_span ⟨W, ⟨i, j, hij, h⟩, rfl⟩)⟩
  obtain rfl | hlt := hji.eq_or_lt
  · exact ofStated_ne_zero le_rfl w h h0
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by omega
  obtain ⟨φ, hφ⟩ := exists_algHom_reduced (R := R) le_rfl w
  obtain ⟨ψ, hψ, -, hs⟩ := isCornerArc_iff.1 h
  obtain ⟨k, hk | hk⟩ := exists_isSimpleArc_edgeSet hψ hs
  · refine (cornerValue_two_ne_zero w _ _ k).1 (((hφ.2 k 1 0 W).1 hk).symm.trans ?_)
    rw [AlgHom.comp_apply, h0, map_zero]
  · refine (cornerValue_two_ne_zero w _ _ k).2 (((hφ.2 k 1 0 W).2 hk).symm.trans ?_)
    rw [AlgHom.comp_apply, h0, map_zero]

end Reduced

end

end FurtherTheorems.SLnQuantumTrace.Sanity
