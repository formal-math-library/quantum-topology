/-
The fundamental group of the surface of a closure.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.FoldingGroup
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ClosureFold
import Canon.Lemmas.Surface.TypeCompact

/-!
# The surface of a closure injects on fundamental groups

If a sutured manifold `(M, γ)` retracts to `R₊` and to `R₋`, and the retractions are the projections
on the annuli, then paths in the surface of a closure of `(M, γ)` that are homotopic in the closed
manifold are homotopic in the surface.

## Main result

* `ComplementaryLemmas.PreferredClosure.homotopic_of_retractions`
-/

open Set Topology Function
open scoped Manifold ContDiff
open Sutured FurtherProofs.InstantonKnot

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {oY : Manifold.Orientation I Y}

/-- A map of `M` into one of the sides `R₊` and `R₋` that is the projection on the annuli extends to
the pieces of a closure. -/
theorem exists_retraction_pieces (C : γ.Closure oY) {f : M → ℝ} {g : ℝ → ℝ} (h : IsHeight γ f g)
    {R : Set M} {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (hR : C.surface = C.inclM '' R ∪ C.inclT '' {p | (p.1 : ℝ) = s}) {a : M → M} (ha : Continuous a)
    (haR : ∀ x, a x ∈ R) (ha1 : ∀ x ∈ R, a x = x)
    (hac : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, a (γ.collar i (z, t)) = γ.collar i (z, s)) :
    ∃ r : M ⊕ Icc (-1 : ℝ) 1 × C.T → C.surface, Continuous r ∧
      (∀ x ∈ R, (r (.inl x) : Y) = C.inclM x) ∧
      (∀ p : Icc (-1 : ℝ) 1 × C.T, (p.1 : ℝ) = s → (r (.inr p) : Y) = C.inclT p) ∧
      ∀ x x', piecesHeight f g x = piecesHeight f g x' →
        pieces C (.refl C.T) x = pieces C (.refl C.T) x' → r x = r x' := by
  let r : M ⊕ Icc (-1 : ℝ) 1 × C.T → C.surface := Sum.elim
    (fun x => ⟨C.inclM (a x), hR ▸ .inl ⟨_, haR x, rfl⟩⟩)
    fun p => ⟨C.inclT (⟨s, hs⟩, p.2), hR ▸ .inr ⟨_, rfl, rfl⟩⟩
  have key (x : M) (p : Icc (-1 : ℝ) 1 × C.T)
      (hg : ∃ i z, p.2 = C.edge i z ∧ x = γ.collar i (z, (p.1 : ℝ))) : r (.inl x) = r (.inr p) := by
    obtain ⟨i, z, hp, rfl⟩ := hg
    refine Subtype.ext ?_
    show C.inclM (a _) = C.inclT (_, p.2)
    rw [hac i z _ p.1.2, hp, C.glue]
  refine ⟨r, ?_, fun x hx => congrArg C.inclM (ha1 x hx), fun p hp => ?_, fun x x' h1 h2 => ?_⟩
  · exact ((C.inclM.continuous.comp ha).subtype_mk _).sumElim
      ((C.inclT.continuous.comp (by fun_prop)).subtype_mk _)
  · exact congrArg C.inclT (Prod.ext (Subtype.ext hp.symm) rfl)
  · have h3 := (pieces_eq_iff h C (.refl C.T) h1).1 h2
    rcases x with x | p <;> rcases x' with x' | p'
    · exact congrArg r (congrArg Sum.inl h3)
    · exact key x p' h3
    · exact (key x' p h3).symm
    · exact congrArg r (congrArg Sum.inr h3)

/-- **The surface of a closure injects on fundamental groups** if the sutured manifold retracts to
its two sides. -/
theorem homotopic_of_retractions [T2Space Y] (C : γ.Closure oY) (ht : γ.tori = ∅) {a b : M → M}
    (ha : Continuous a) (haR : ∀ x, a x ∈ γ.rPlus) (ha1 : ∀ x ∈ γ.rPlus, a x = x)
    (hac : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, a (γ.collar i (z, t)) = γ.collar i (z, 1))
    (hb : Continuous b) (hbR : ∀ x, b x ∈ γ.rMinus) (hb1 : ∀ x ∈ γ.rMinus, b x = x)
    (hbc : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, b (γ.collar i (z, t)) = γ.collar i (z, -1))
    {y z : C.surface} {p p' : Path y z}
    (h : (p.map continuous_subtype_val).Homotopic (p'.map continuous_subtype_val)) :
    p.Homotopic p' := by
  obtain ⟨f, g, hfg, hg, hf1⟩ := exists_isHeight_eq ht
  have : CompactSpace C.T := C.isOfType.compactSpace
  obtain ⟨r, hr, hr1, hr2, hr3⟩ := exists_retraction_pieces C hfg (s := 1) (by norm_num) rfl ha haR
    ha1 hac
  obtain ⟨r', hr', hr1', hr2', hr3'⟩ := exists_retraction_pieces C hfg (s := -1) (by norm_num)
    C.top_eq_bottom hb hbR hb1 hbc
  refine homotopic_of_isFolding (continuous_piecesHeight hfg) ?_
    (isFolding_pieces hfg C (.refl C.T)) (image_pieces_top hfg C (.refl C.T)) hr hr' ?_ ?_ hr3
    hr3' h
  · rintro (x | q)
    · exact ⟨hfg.neg_one_le x, hf1 x⟩
    · show g q.1 ∈ _
      exact (hg _ q.1.2).symm ▸ q.1.2
  · rintro (x | q) hx
    · exact hr1 x ((hfg.eq_one_iff x).1 hx)
    · exact hr2 q ((hfg.eq_one_iff' _ q.1.2).1 hx)
  · rintro (x | q) hx
    · exact hr1' x ((hfg.eq_neg_one_iff x).1 hx)
    · exact hr2' q ((hfg.eq_neg_one_iff' _ q.1.2).1 hx)

end ComplementaryLemmas.PreferredClosure
