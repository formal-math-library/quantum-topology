/-
The labels of a point do not depend on the drawing of the sphere around it.
-/
import Canon.DefectTQFT.Bord.Points
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.InvariantStates
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Labels

/-!
# The labels of a point in all drawings

A decorated sphere can be drawn with other points on its walls, another triangulation and another
equator.  The labels of a point inside it form the same vector space for all drawings.

## Main results

* `DefectTQFT.RTDefect.PointLabel.exists_equiv`: the labels in all drawings are one vector space.
-/

open CategoryTheory DefectTQFT.StratifiedComplex FurtherTheory MonoidalCategory FurtherNotions.RTDefect
  TensorCat

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- Only the walls matter that are there. -/
private theorem exists_label_iff {d : SphereDrawing P E} {left right : ℕ}
    {back : ∀ b, Fin (d.marks b).length → ℕ} (h : IsEquator d left right back) (f) :
    (∃ x : h.toEquatorialSphere.Label, x.hom = f) ↔ ∃ x : PointLabel h, x.hom = f := by
  have hb (b i m) (hm : m < (d.around b i).length) :
      m < h.toEquatorialSphere.back b i ↔ m < back b i := by simp [EquatorialSphere.back, hm]
  exact ⟨fun ⟨x, hx⟩ => (x.exists_of_back h hb).imp fun y hy => hy.trans hx,
    fun ⟨x, hx⟩ => (x.exists_of_back h.toEquatorialSphere.isEquator
      fun b i m hm => (hb b i m hm).symm).imp fun y hy => hy.trans hx⟩

/-- **The space of labels of a point does not depend on the drawing** of the sphere around it.

For a decorated sphere `S` there is one vector space `Z` such that in every drawing of `S`, with any
triangulation, any oriented points on the walls and any equator, the labels form a space isomorphic
to `Z`. -/
theorem PointLabel.exists_equiv [∀ i, RightRigidCategory (C i)] (hθ : ∀ i, IsRibbon (θ i))
    (S : PointSphere (RTDefect.higherData P E)) :
    ∃ (Z : Type v) (_ : AddCommGroup Z) (_ : Module k Z),
      ∀ (d : SphereDrawing P E) (_ : S.1.complex.Iso d.sphere) (left right : ℕ)
        (back : ∀ b, Fin (d.marks b).length → ℕ) (h : IsEquator d left right back),
        ∃ φ : PointLabel h ≃ Z, ∀ (a b : k) (x y z : PointLabel h),
          x.hom = a • y.hom + b • z.hom → φ x = a • φ y + b • φ z := by
  by_cases hS : ∃ (d : SphereDrawing P E) (_ : S.1.complex.Iso d.sphere) (left right : ℕ)
      (back : ∀ b, Fin (d.marks b).length → ℕ), IsEquator d left right back
  · obtain ⟨d₀, e₀, _, _, _, h₀⟩ := hS
    obtain ⟨L₀, hL₀⟩ := exists_submodule_label h₀.toEquatorialSphere
    refine ⟨L₀, inferInstance, inferInstance, fun d e _ _ _ h => ?_⟩
    obtain ⟨L, hL⟩ := exists_submodule_label h.toEquatorialSphere
    obtain ⟨φ⟩ := nonempty_linearEquiv_labels hθ
      ((class_mk_eq_mk_iff.2 ⟨e⟩).symm.trans (class_mk_eq_mk_iff.2 ⟨e₀⟩)) hL hL₀
    have hL' (f) : f ∈ L ↔ ∃ x : PointLabel h, x.hom = f := (hL f).trans (exists_label_iff h f)
    let ψ : PointLabel h ≃ L :=
      .ofBijective (fun x => ⟨x.hom, (hL' _).2 ⟨x, rfl⟩⟩) ⟨fun x y hxy => by
        cases x
        cases y
        cases congrArg Subtype.val hxy
        rfl, fun f => ((hL' _).1 f.2).imp fun x hx => Subtype.ext hx⟩
    refine ⟨ψ.trans φ.toEquiv, fun a b x y z hx => ?_⟩
    have hψ : ψ x = a • ψ y + b • ψ z := Subtype.ext hx
    simp [hψ]
  · exact ⟨PUnit, inferInstance, inferInstance, fun d e _ _ _ h =>
      (hS ⟨d, e, _, _, _, h⟩).elim⟩

end DefectTQFT.RTDefect
