/-
The maps of the ribbonisations of shells on the states of labels.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.CarriedPieces
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.CylinderImage

/-!
# The images of the maps of shells

A Reshetikhin–Turaev theory assigns to the ribbonisation of a shell a map whose image consists of
states of labels.  These states are the image of the map of the ribbonised cylinder, which is a
projection.  Before or after the map of a shell this projection changes nothing, so the shells act
on the states of labels.

## Main results

* `DefectTQFT.RTDefect.IsShellRibbonisation.exists_map_eq`: every value is the state of a label.
* `DefectTQFT.RTDefect.IsShellRibbonisation.map_comp_map`: the ribbonised cylinder before or after.
-/

open CategoryTheory DGGPR FurtherNotions.RTDefect TensorCat
open Braid (BraidGroup)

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
  {h : IsEquator d left right back}
  [LeftRigidCategory (regionProduct E d.regions).carrier]

omit [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- The labels of a point are the morphisms that no strand along a piece of wall changes. -/
theorem PointLabel.exists_hom_eq_iff {u} : (∃ x : PointLabel h, x.hom = u) ↔
    ∀ p, IsPieceStrand h.toEquatorialSphere p → p u = u := by
  have hb (b i m) (hm : m < (d.around b i).length) :
      m < back b i ↔ m < h.toEquatorialSphere.back b i := by
    simp [EquatorialSphere.back, hm]
  refine Iff.trans ⟨?_, ?_⟩ exists_label_iff_strand
  · rintro ⟨x, rfl⟩
    exact x.exists_of_back h.toEquatorialSphere.isEquator hb
  · rintro ⟨x, rfl⟩
    exact x.exists_of_back h fun b i m hm => (hb b i m hm).symm

/-- The operator of the mapping cylinder of a symmetry carries labels to labels. -/
theorem PointLabel.exists_cylinderMap_eq (hθ : IsRibbon (regionProduct E d.regions).twist)
    {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}
    (hs : IsSymmetry d.around back d.sphere d.strand β π r)
    {ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj}
    (hρ : ∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) (x : PointLabel h) :
    ∃ y : PointLabel h, y.hom = cylinderMap (ends_toPerm hs) ρ x.hom := by
  refine exists_hom_eq_iff.2 fun p hp => ?_
  obtain ⟨p', hp', e⟩ := hs.exists_isPieceStrand hθ hρ hp
  rw [e, exists_hom_eq_iff.1 ⟨x, rfl⟩ p' hp']

variable [IsAlgClosed k] {D : k} (Z : RTTheory k (regionProduct E d.regions).twist D)
  (M : CGP.UnitBall.Model) {f : d.sphere.Space ≃ₜ d.sphere.Space}
  {V W : DecoratedCobordism (strandSphere d) (strandSphere d)}

/-- **The values of the ribbonisation of a shell are states of labels.** -/
theorem IsShellRibbonisation.exists_map_eq (hW : IsShellRibbonisation h f W)
    (v : Z.obj (strandSphere d)) :
    ∃ x : PointLabel h, (Z.map W).hom v = strandState Z M x.hom := by
  obtain ⟨u, rfl⟩ := strandState_surjective Z M v
  obtain ⟨f', hf, hW⟩ := hW
  obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
  · obtain ⟨x, rfl⟩ := PointLabel.exists_hom_eq_iff (h := h) (u := u) |>.2 fun p hp => by
      obtain @⟨_, _, b, i, -⟩ := hp
      exact absurd hN (Fin.pos (place ⟨b, i⟩)).ne'
    exact ⟨x, hW.map_strandState Z M hN x.hom⟩
  · obtain ⟨β, π, r, ρ, ps, g, ψ, hb, hρ, hps, hg, hψ, hu⟩ := hW.exists_map Z M
    have hs := (hb hN).isSymmetry hf.mem_right.1
    obtain ⟨x, hx⟩ := PointLabel.exists_hom_eq_iff (h := h).2
      (((prod_isPieceStrand hps).2 _).1 ⟨u, rfl⟩)
    obtain ⟨y, hy⟩ := x.exists_cylinderMap_eq Z.isModular.1.2 hs hρ
    exact ⟨y, by rw [hu, strandState_cylinderMap Z M (ends_toPerm hs) ρ hg hψ, hy, hx]⟩

/-- **The ribbonised cylinder before or after the ribbonisation of a shell** changes nothing: its
map is the projection to the states of labels. -/
theorem IsShellRibbonisation.map_comp_map (hW : IsShellRibbonisation h f W)
    (hV : IsPuncturedRibbonisation h (.refl _) V) :
    Z.map V ≫ Z.map W = Z.map W ∧ Z.map W ≫ Z.map V = Z.map W := by
  let ps := (finite_isPieceStrand h.toEquatorialSphere).toFinset.toList
  have hps (p) : p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p := by simp [ps]
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  constructor
  · ext v
    obtain ⟨u, rfl⟩ := strandState_surjective Z M v
    obtain ⟨f', hf, hW⟩ := hW
    obtain ⟨β, π, r, ρ, qs, g, ψ, -, -, hqs, -, -, hu⟩ := hW.exists_map Z M
    refine (congrArg (Z.map W).hom (hV.map_strandState_refl Z M hps u)).trans ?_
    rw [hu, hu, prod_eq_of_isPieceStrand hqs hps]
    exact congrArg (fun u => ψ.hom (strandState Z M (_ ≫ u ≫ _)))
      (LinearMap.congr_fun (prod_isPieceStrand hps).1 u)
  · ext v
    obtain ⟨x, hx⟩ := hW.exists_map_eq Z M v
    refine (congrArg (Z.map V).hom hx).trans ?_
    rw [hV.map_strandState_refl Z M hps, x.prod_apply hps, hx]

end DefectTQFT.RTDefect

end
