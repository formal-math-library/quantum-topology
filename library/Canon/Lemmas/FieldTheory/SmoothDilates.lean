/-
Products of dilates are smooth.
-/
import Canon.FieldTheory.BV.LocalConstancy.DilationAction
import Canon.Lemmas.FieldTheory.SmoothTranslates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Products of dilates

For a smooth action of the dilations on a prefactorization algebra on `ℝⁿ` the products of several
dilates depend smoothly on all factors together, and their partial derivatives are the products in
which the infinitesimal dilation is applied to one element.  The factors are written `exp s`, so
that dilations are added.

## Main results

* `PrefactorizationAlgebra.DilationAction.exists_contDiffOn_dilates`: products of dilates are
  smooth.
-/

universe v u

open CategoryTheory TopologicalSpace Set
open scoped ContDiff Topology

noncomputable section

namespace PrefactorizationAlgebra.DilationAction

variable {R : Type u} [CommRing R] [Algebra ℝ R] {n : ℕ}
  {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
  {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
  (δ : F.DilationAction probe)

/-- A dilation followed by an extension map is a dilation. -/
theorem extend_dilate {t : ℝ} {U V W : Opens (EuclideanSpace ℝ (Fin n))}
    (h : t ∈ dilationDomain U V) (hV : V ≤ W) (h' : t ∈ dilationDomain U W) {p : ℤ}
    (a : (F.obj U).X p) :
    (F.extend hV).f p ((δ.dilate h).f p a) = (δ.dilate h').f p a := by
  have h1 : (1 : ℝ) ∈ dilationDomain V W := ⟨one_pos, fun y hy => by rw [one_smul]; exact hV hy⟩
  have h2 := δ.dilate_comp h h1 (by rwa [_root_.one_mul])
  rw [δ.dilate_one h1 hV] at h2
  have h3 : ∀ s (hs : s ∈ dilationDomain U W), s = t → δ.dilate hs = δ.dilate h' := by
    rintro _ _ rfl
    rfl
  rw [h3 _ _ (_root_.one_mul t)] at h2
  exact congrArg (fun f : F.obj U ⟶ F.obj W => f.f p a) h2

/-- The dilate of an open subset by `exp s`. -/
def expDilate (U : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨(fun y => Real.exp (-s) • y) ⁻¹' U, U.isOpen.preimage (continuous_const_smul _)⟩

theorem expDilate_le_iff {U V : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ} :
    expDilate U s ≤ V ↔ Real.exp s ∈ dilationDomain U V := by
  refine ⟨fun h => ⟨Real.exp_pos s, fun y hy => h ?_⟩, fun h y hy => ?_⟩
  · change Real.exp (-s) • Real.exp s • y ∈ U
    rwa [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · have h1 := h.2 (Real.exp (-s) • y) hy
    rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h1

/-- The dilation from an open subset to its dilate. -/
def toExpDilate (U : Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ) : F.obj U ⟶ F.obj (expDilate U s) :=
  δ.dilate (expDilate_le_iff.1 (le_refl (expDilate U s)))

theorem extend_toExpDilate {U V : Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (h : expDilate U s ≤ V) {p : ℤ} (a : (F.obj U).X p) :
    (F.extend h).f p ((δ.toExpDilate U s).f p a) = (δ.dilate (expDilate_le_iff.1 h)).f p a :=
  δ.extend_dilate _ h _ a

/-- The dilates of one element depend smoothly on the logarithm of the factor. -/
theorem exists_contDiffOn_expDilate (U V : Opens (EuclideanSpace ℝ (Fin n))) {p : ℤ}
    (a : (F.obj U).X p) {φ : (F.obj V).X p → ℝ} (hφ : φ ∈ probe V p) : ∃ g : ℝ → ℝ,
      (∀ s (hs : expDilate U s ≤ V), g s = φ ((F.extend hs).f p ((δ.toExpDilate U s).f p a))) ∧
      ContDiffOn ℝ ∞ g (interior {s | expDilate U s ≤ V}) ∧
      ∀ s (hs : s ∈ interior {s | expDilate U s ≤ V}), fderiv ℝ g s 1 =
        φ ((F.extend (interior_subset hs)).f p ((δ.toExpDilate U s).f p
          (δ.deriv.app U (add_zero p) a))) := by
  obtain ⟨g, hg, hg'⟩ := δ.smooth U V p a φ hφ
  have hmaps : MapsTo Real.exp {s | expDilate U s ≤ V} (dilationDomain U V) := fun s hs =>
    expDilate_le_iff.1 hs
  refine ⟨g ∘ Real.exp, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · rw [δ.extend_toExpDilate]
    exact (hg' _ (hmaps hs)).1
  · exact (hg.comp Real.contDiff_exp.contDiffOn hmaps).mono interior_subset
  · have h1 := (hg' _ (hmaps (interior_subset hs))).2.comp s
      (Real.hasDerivAt_exp s).hasDerivWithinAt hmaps
    rw [(h1.hasDerivAt (mem_interior_iff_mem_nhds.1 hs)).hasFDerivAt.fderiv, δ.extend_toExpDilate]
    simp [mul_right_comm, (Real.exp_pos s).ne']

/-- **Products of dilates are smooth in all factors together**, and their partial derivatives are
the products in which the infinitesimal dilation is applied to one element. -/
theorem exists_contDiffOn_dilates {k : ℕ} (U : Fin k → Opens (EuclideanSpace ℝ (Fin n)))
    (W : Opens (EuclideanSpace ℝ (Fin n))) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r)
    (a : ∀ j, (F.obj (U j)).X (p j)) {φ : (F.obj W).X r → ℝ} (hφ : φ ∈ probe W r) :
    ∃ g : (Fin k → ℝ) → ℝ,
      ContDiffOn ℝ ∞ g (interior {s | ∃ V : Fin k → Opens (EuclideanSpace ℝ (Fin n)),
        (∀ j, V j ≤ W) ∧ (Pairwise fun i j => Disjoint (V i) (V j)) ∧
          ∀ j, Real.exp (s j) ∈ dilationDomain (U j) (V j)}) ∧
      ∀ (s : Fin k → ℝ) (V : Fin k → Opens (EuclideanSpace ℝ (Fin n))) (hV : ∀ j, V j ≤ W)
        (hd : Pairwise fun i j => Disjoint (V i) (V j))
        (h : ∀ j, Real.exp (s j) ∈ dilationDomain (U j) (V j)),
        g s = φ (F.prod V hV hd hr fun j => (δ.dilate (h j)).f (p j) (a j)) ∧
        (s ∈ interior {s | ∃ V : Fin k → Opens (EuclideanSpace ℝ (Fin n)),
          (∀ j, V j ≤ W) ∧ (Pairwise fun i j => Disjoint (V i) (V j)) ∧
            ∀ j, Real.exp (s j) ∈ dilationDomain (U j) (V j)} →
          ∀ j, fderiv ℝ g s (Pi.single j 1) = φ (F.prod V hV hd hr fun l =>
            (δ.dilate (h l)).f (p l)
              (Function.update a j (δ.deriv.app (U j) (add_zero (p j)) (a j)) l))) := by
  classical
  have hbp : F.HasBoundedProducts probe := ⟨δ.isConvenientOn, δ.isScalarlyBounded_mul⟩
  -- products do not depend on the opens that contain the dilates
  have hprod : ∀ (s : Fin k → ℝ) (V : Fin k → Opens (EuclideanSpace ℝ (Fin n)))
      (hV : ∀ j, V j ≤ W) (hd : Pairwise fun i j => Disjoint (V i) (V j))
      (h : ∀ j, Real.exp (s j) ∈ dilationDomain (U j) (V j)) (b : ∀ j, (F.obj (U j)).X (p j)),
      F.prod V hV hd hr (fun j => (δ.dilate (h j)).f (p j) (b j)) =
        F.prod (fun j => expDilate (U j) (s j)) (fun j => (expDilate_le_iff.2 (h j)).trans (hV j))
          (fun i j hij => (hd hij).mono (expDilate_le_iff.2 (h i)) (expDilate_le_iff.2 (h j))) hr
          fun j => (δ.toExpDilate (U j) (s j)).f (p j) (b j) := fun s V hV hd h b =>
    (congrArg _ (funext fun j =>
      (δ.extend_toExpDilate (expDilate_le_iff.2 (h j)) (b j)).symm)).trans
        (F.prod_extend_family (fun j => expDilate_le_iff.2 (h j)) hV hd hr _)
  let g : (Fin k → ℝ) → ℝ := fun s =>
    if hs : (∀ j, expDilate (U j) (s j) ≤ W) ∧
      Pairwise fun i j => Disjoint (expDilate (U i) (s i)) (expDilate (U j) (s j)) then
      φ (F.prod _ hs.1 hs.2 hr fun j => (δ.toExpDilate (U j) (s j)).f (p j) (a j)) else 0
  have key := fun s (hs : s ∈ interior {s : Fin k → ℝ |
      ∃ V : Fin k → Opens (EuclideanSpace ℝ (Fin n)), (∀ j, V j ≤ W) ∧
        (Pairwise fun i j => Disjoint (V i) (V j)) ∧
          ∀ j, Real.exp (s j) ∈ dilationDomain (U j) (V j)}) =>
    hbp.contDiffAt_moving (fun j s => expDilate (U j) s) W hr
      (b := fun j s => (δ.toExpDilate (U j) s).f (p j) (a j))
      (fun j V χ hχ => (δ.exists_contDiffOn_expDilate (U j) V (a j) hχ).imp fun g hg =>
        ⟨hg.1, hg.2.1⟩) hφ (g := g) (fun s h₁ h₂ => dif_pos ⟨h₁, h₂⟩)
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hs) fun s ⟨V, hV, hd, h⟩ =>
        ⟨fun j => (expDilate_le_iff.2 (h j)).trans (hV j), fun i j hij =>
          (hd hij).mono (expDilate_le_iff.2 (h i)) (expDilate_le_iff.2 (h j))⟩)
  refine ⟨g, fun s hs => (key s hs).1.contDiffWithinAt, fun s V hV hd h => ⟨?_, fun hs j => ?_⟩⟩
  · rw [hprod s V hV hd h]
    exact dif_pos ⟨fun j => (expDilate_le_iff.2 (h j)).trans (hV j), fun i j hij =>
      (hd hij).mono (expDilate_le_iff.2 (h i)) (expDilate_le_iff.2 (h j))⟩
  · rw [hprod s V hV hd h]
    refine ((key s hs).2 j 1 ((δ.toExpDilate (U j) (s j)).f (p j)
      (δ.deriv.app (U j) (add_zero (p j)) (a j))) fun V hV χ hχ g' hg' => ?_).trans
        (congrArg φ (congrArg _ (funext fun l => ?_)))
    · obtain ⟨g'', hg'', -, hd⟩ := δ.exists_contDiffOn_expDilate (U j) V (a j) hχ
      have e : g' =ᶠ[𝓝 (s j)] g'' := Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hV)
        fun z hz => (hg' z hz).trans (hg'' z hz).symm
      rw [e.fderiv_eq, hd _ hV]
    · obtain rfl | hl := eq_or_ne l j
      · simp
      · simp [Function.update_of_ne hl]

end PrefactorizationAlgebra.DilationAction
