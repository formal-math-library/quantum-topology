/-
The labels of a point are the states in the image of the cylinder.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellValues

/-!
# The labels of a point and the cylinder over its sphere

A Reshetikhin–Turaev theory with defects assigns to a decorated sphere the image of the map of the
ribbonised cylinder over it.  The labels of a point are the morphisms that the strands along all
pieces of the walls do not change.  Both are the same states.

## Main results

* `DefectTQFT.RTDefect.exists_isPuncturedRibbonisation_refl`: the cylinder has a ribbonisation.
* `DefectTQFT.RTDefect.PointLabel.range_strandState`: the states of the labels are the image of its
  map.
-/

open ComplementaryLemmas.RTDefect CategoryTheory DGGPR MonoidalCategory FurtherNotions.RTDefect TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

open _root_.DefectTQFT.RTDefect.MappingCylinder

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- The cylinder over a decorated sphere has a ribbonisation. -/
theorem exists_isPuncturedRibbonisation_refl (h : IsEquator d left right back) :
    ∃ W, IsPuncturedRibbonisation h (.refl _) W := by
  obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
  · exact exists_isPuncturedRibbonisation_of_size hN
  · exact (hasRibbonBraid_refl h hN).exists_isPuncturedRibbonisation
      (toHomeomorph_mem_decoratedGroup (StratifiedComplex.Iso.refl d.sphere)) (.refl ⟨⟩)

variable [IsAlgClosed k] {D : k} (Z : RTTheory k (regionProduct E d.regions).twist D)
  (M : CGP.UnitBall.Model) {W : DecoratedCobordism (strandSphere d) (strandSphere d)}

/-- The map of the ribbonised cylinder is that of the strands along all pieces of the walls. -/
theorem IsPuncturedRibbonisation.map_strandState_refl
    (hW : IsPuncturedRibbonisation h (.refl _) W) {ps : List (Module.End k _)}
    (hps : ∀ p, p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p) (u) :
    (Z.map W).hom (strandState Z M u) = strandState Z M (ps.prod u) := by
  obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
  · have h₁ : ps = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
      obtain @⟨_, _, b, i, -⟩ := (hps p).1 hp
      exact absurd hN (Fin.pos (place ⟨b, i⟩)).ne'
    rw [h₁]
    exact hW.map_strandState Z M hN u
  · exact (hW.isShellMap Z M hN).apply_refl Z M hN hps u

/-- **The labels of a point are the states of the sphere around it**: let `W` be a ribbonisation of
the cylinder over the decorated sphere `d`.  The states of the morphisms in
`DefectTQFT.RTDefect.PointLabel` are the image of the map that a Reshetikhin–Turaev theory assigns
to `W`. -/
theorem PointLabel.range_strandState (hW : IsPuncturedRibbonisation h (.refl _) W) :
    Set.range (fun x : PointLabel h => strandState Z M x.hom) = LinearMap.range (Z.map W).hom := by
  let ps := (finite_isPieceStrand h.toEquatorialSphere).toFinset.toList
  have hps (p) : p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p := by simp [ps]
  have hφ (u) := hW.map_strandState_refl Z M hps u
  ext ψ
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨strandState Z M x.hom, (hφ _).trans (by rw [x.prod_apply hps])⟩
  · rintro ⟨ψ, rfl⟩
    obtain ⟨u, rfl⟩ := strandState_surjective Z M ψ
    obtain ⟨y, hy⟩ := exists_label_iff_strand.2 (((prod_isPieceStrand hps).2 _).1 ⟨u, rfl⟩)
    obtain ⟨x, hx⟩ := PointLabel.exists_of_back (x := y) h fun b i m hm => by
      simp [EquatorialSphere.back, hm]
    exact ⟨x, (congrArg (strandState Z M) (hx.trans hy)).trans (hφ u).symm⟩

end DefectTQFT.RTDefect

end
