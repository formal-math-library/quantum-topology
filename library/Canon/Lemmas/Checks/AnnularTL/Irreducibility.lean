import Canon.Lemmas.Checks.AnnularTL.Dimension
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.NextWeight

/-!
# Irreducible annular modules are irreducible at every circle

Jones notes that a module over a planar algebra is indecomposable exactly when its spaces are, each
over the algebra of annular tangles from that circle to itself. For Hilbert modules of the
Temperley–Lieb planar algebra at a loop value other than zero this is proved here with the closed
subspaces of `AnnularTL.HilbertRep.IsIrreducible`. The loop value matters for one direction only:
a cap undoes its reflection, so no space is lost on the way to circles with more points.

## Main results

* `Checks.AnnularIrreducibility.eq_bot_or_eq_top`: the spaces of an irreducible module.
* `Checks.AnnularIrreducibility.isIrreducible_iff`: irreducibility circle by circle.
-/

universe u

namespace Checks.AnnularIrreducibility

open AnnularTL

variable {δ : ℝ} (V : ShadedRep.{u} δ)

/-- A space of an irreducible module has no proper nonzero closed subspace that is invariant under
the diagrams from its circle to itself. -/
theorem eq_bot_or_eq_top {V : ShadedRep.{u} δ} (hV : V.IsIrreducible) {x : ShadedObj}
    {W : Submodule ℂ (V.space x)} (hW : IsClosed (W : Set (V.space x)))
    (hinv : ∀ D : ShadedDiagram x x, ∀ v ∈ W, V.map D v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  let S : ∀ y, Submodule ℂ (V.space y) := fun y =>
    Submodule.span ℂ {v | ∃ (D : ShadedDiagram x y) (w : V.space x), w ∈ W ∧ V.map D w = v}
  have hS : ∀ y z (T : ShadedDiagram y z), ∀ v ∈ S y, V.map T v ∈ S z := fun y z T v hv => by
    refine (Submodule.span_le.2 ?_ : S y ≤ (S z).comap (V.map T).toLinearMap) hv
    rintro _ ⟨D, w, hw, rfl⟩
    have h : V.map T (V.map D w) = (δ : ℂ) ^ T.1.circles D.1 • V.map ⟨T.1.comp D.1, _⟩ w :=
      congr($(V.map_comp T D (T.2.comp D.2)) w)
    show V.map T (V.map D w) ∈ S z
    rw [h]
    exact (S z).smul_mem _ (Submodule.subset_span ⟨_, w, hw, rfl⟩)
  have hx : (S x).topologicalClosure = W := by
    refine le_antisymm ((S x).topologicalClosure_minimal (Submodule.span_le.2 ?_) hW) fun w hw =>
      (S x).le_topologicalClosure (Submodule.subset_span
        ⟨⟨_, Diagram.isShaded_id x⟩, w, hw, congr($(V.map_id x (Diagram.isShaded_id x)) w)⟩)
    rintro _ ⟨D, w, hw, rfl⟩
    exact hinv D w hw
  rcases hV.2 (fun y => (S y).topologicalClosure) ⟨fun y => (S y).isClosed_topologicalClosure,
    fun y z T v hv => map_mem_closure (V.map T).continuous hv (hS y z T)⟩ with h | h
  · exact .inl (hx.symm.trans (h x))
  · exact .inr (hx.symm.trans (h x))

/-- At a loop value other than zero some cap from the circle with two more points undoes its
reflection up to an invertible operator. -/
theorem exists_isUnit_comp_adjoint (hδ : δ ≠ 0) (x : ShadedObj) :
    ∃ (k : ℕ+) (C : ShadedDiagram (.marked k) x), (k : ℕ) = x.weight + 1 ∧
      IsUnit ((V.map C).comp (V.map ⟨C.1.adjoint, C.2.adjoint⟩) : V.space x →L[ℂ] V.space x) := by
  have key : ∀ (y : ShadedObj) (C : ShadedDiagram y x),
      IsUnit (V.map ⟨C.1.comp C.1.adjoint, C.2.comp C.2.adjoint⟩ : V.space x →L[ℂ] V.space x) →
      IsUnit ((V.map C).comp (V.map ⟨C.1.adjoint, C.2.adjoint⟩) : V.space x →L[ℂ] V.space x) :=
    fun y C h => by
      rw [V.map_comp C ⟨C.1.adjoint, C.2.adjoint⟩ (C.2.comp C.2.adjoint)]
      exact h.smul (Units.mk0 ((δ : ℂ) ^ _) (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hδ)))
  rcases x with s | k
  · obtain ⟨i, hs, hl⟩ : ∃ i : ℤ,
        Diagram.IsShaded (.marked 1) (.empty s) (Diagram.capAt 0 i) ∧
          ((Diagram.capAt 0 i).comp (Diagram.capAt 0 i).adjoint).loops = 0 := by
      cases s
      · exact ⟨0, (AnnularDimension.isShaded_iff_crossingParity (x := .marked 1)
          (y := .empty false) _).2 (by decide), by decide⟩
      · exact ⟨1, (AnnularDimension.isShaded_iff_crossingParity (x := .marked 1)
          (y := .empty true) _).2 (by decide), by decide⟩
    refine ⟨1, ⟨_, hs⟩, rfl, key _ _ ?_⟩
    have h : (⟨_, hs.comp hs.adjoint⟩ : ShadedDiagram (.empty s) (.empty s)) =
        ⟨_, Diagram.isShaded_id _⟩ :=
      Subtype.ext (Diagram.ext (funext fun u => by rcases u with u | u <;> exact u.2.elim0) hl)
    exact (congrArg V.map h).trans (V.map_id _ _) ▸ isUnit_one
  · refine ⟨k + 1, ShadedDiagram.cap k 0, rfl, key _ _ ?_⟩
    obtain ⟨j, hj⟩ := ShadedDiagram.exists_looselyEquivalent_rotation
      ⟨_, (ShadedDiagram.cap k 0).2.comp (ShadedDiagram.cap k 0).2.adjoint⟩
      (ShadedDiagram.throughCount_cap_comp_self k 0)
    rw [V.map_marked_eq _ hj]
    exact (IsUnit.of_pow_eq_one (V.map_rho_pow_eq_one k) k.ne_zero).pow j

/-- **Irreducibility circle by circle.** At a loop value other than zero a nonzero Hilbert module is
irreducible exactly when none of its spaces has a proper nonzero closed subspace that is invariant
under the diagrams from its circle to itself. -/
theorem isIrreducible_iff (hδ : δ ≠ 0) : V.IsIrreducible ↔ (∃ x, Nontrivial (V.space x)) ∧
    ∀ (x : ShadedObj) (W : Submodule ℂ (V.space x)), IsClosed (W : Set (V.space x)) →
      (∀ D : ShadedDiagram x x, ∀ v ∈ W, V.map D v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  refine ⟨fun hV => ⟨hV.1, fun x W => eq_bot_or_eq_top hV⟩, fun h => ⟨h.1, fun W hW => ?_⟩⟩
  have hcase : ∀ x, W x = ⊥ ∨ W x = ⊤ := fun x => h.2 x (W x) (hW.1 x) (hW.2 x x)
  have hup : ∀ (z : ShadedObj) (k : ℕ+), (k : ℕ) = z.weight + 1 → W z ≠ ⊥ →
      W (.marked k) ≠ ⊥ := by
    intro z k hk hz hb
    obtain ⟨k', C, hk', hu⟩ := exists_isUnit_comp_adjoint V hδ z
    obtain rfl : k' = k := PNat.coe_injective (hk'.trans hk.symm)
    obtain ⟨v, hv, hv0⟩ := (W z).exists_mem_ne_zero_of_ne_bot hz
    have h0 : V.map ⟨C.1.adjoint, C.2.adjoint⟩ v = 0 :=
      (Submodule.mem_bot ℂ).1 (hb ▸ hW.2 _ _ ⟨C.1.adjoint, C.2.adjoint⟩ v hv)
    obtain ⟨u, hu⟩ := hu
    have h1 : (u : V.space z →L[ℂ] V.space z) v = 0 := by
      rw [hu, ContinuousLinearMap.comp_apply, h0, map_zero]
    have h2 : (↑u⁻¹ : V.space z →L[ℂ] V.space z) ((u : V.space z →L[ℂ] V.space z) v) = v :=
      congr($(u.inv_mul) v)
    rw [h1, map_zero] at h2
    exact hv0 h2.symm
  have hdown : ∀ (z : ShadedObj) (k : ℕ+), (k : ℕ) = z.weight + 1 → W (.marked k) = ⊤ →
      W z = ⊤ := by
    intro z k hk ht
    obtain ⟨k', C, hk', hu⟩ := exists_isUnit_comp_adjoint V hδ z
    obtain rfl : k' = k := PNat.coe_injective (hk'.trans hk.symm)
    obtain ⟨u, hu⟩ := hu
    refine eq_top_iff.2 fun v _ => ?_
    have h1 : (u : V.space z →L[ℂ] V.space z) ((↑u⁻¹ : V.space z →L[ℂ] V.space z) v) = v :=
      congr($(u.mul_inv) v)
    rw [← h1, hu]
    exact hW.2 _ _ C _ (ht ▸ Submodule.mem_top)
  by_contra hne
  obtain ⟨⟨x, hx⟩, y, hy⟩ := (not_or.1 hne).imp not_forall.1 not_forall.1
  have hall : ∀ (n : ℕ) (k : ℕ+), (k : ℕ) = x.weight + 1 + n → W (.marked k) ≠ ⊥ := by
    intro n
    induction n with
    | zero => exact fun k hk => hup x k hk hx
    | succ n ih => exact fun k hk => hup (.marked ⟨x.weight + 1 + n, by omega⟩) k hk (ih _ rfl)
  have hsmall : ∀ (n : ℕ) (z : ShadedObj), z.weight + n = x.weight + 1 + y.weight →
      W z = ⊤ := by
    intro n
    induction n with
    | zero =>
      rintro (s | k) hz
      · have h0 : 0 + 0 = x.weight + 1 + y.weight := hz
        omega
      · exact (hcase _).resolve_left (hall _ k hz)
    | succ n ih =>
      exact fun z hz => hdown z ⟨z.weight + 1, by omega⟩ rfl
        (ih (.marked ⟨z.weight + 1, by omega⟩) (by
          show z.weight + 1 + n = _
          omega))
  exact hy (hsmall (x.weight + 1) y (by omega))

end Checks.AnnularIrreducibility
