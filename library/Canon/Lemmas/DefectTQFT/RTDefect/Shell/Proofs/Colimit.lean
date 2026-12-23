/-
The labels of a point are the colimit over the punctures on the walls.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.CylinderImage
import Canon.Lemmas.LinearAlgebra.IdempotentLimit

/-!
# The state space of a decorated sphere as a colimit

The punctures on the walls of a decorated sphere are chosen.  For two choices the cylinder over the
sphere has a ribbonisation from the one to the other, and its map carries states to states.  The
state space of the sphere is the colimit of these maps.  It is the space of labels of a point with
this sphere around it.

## Main results

* `DefectTQFT.RTDefect.PointLabel.bijective_directLimit`: the labels are this colimit.
-/

open CategoryTheory DGGPR TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} [LeftRigidCategory (regionProduct E d.regions).carrier] {D : k}
  (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model)
  {W : DecoratedCobordism (strandSphere d) (strandSphere d)}

/-- **The labels of a point are the colimit of the state spaces** of the sphere around it.  For
every choice `t` of punctures on the walls let `V t` be the states of the sphere with these
punctures, and let `Ψ s t` be the maps of the ribbonised cylinders.  They compose, and for the
punctures `τ` of the drawing `d` the map is that of a ribbonisation `W` of the cylinder over `d`.
Then every element of the colimit comes from exactly one label. -/
theorem PointLabel.bijective_directLimit (hW : IsPuncturedRibbonisation h (.refl _) W)
    {T : Type*} [Preorder T] [DecidableEq T] (hT : ∀ s t : T, s ≤ t) {V : T → Type*}
    [∀ t, AddCommGroup (V t)] [∀ t, Module k (V t)] {Ψ : ∀ s t, s ≤ t → V s →ₗ[k] V t}
    (hΨ : ∀ r s t x, Ψ s t (hT s t) (Ψ r s (hT r s) x) = Ψ r t (hT r t) x) {τ : T}
    (e : Z.obj (strandSphere d) ≃ₗ[k] V τ)
    (he : ∀ x, Ψ τ τ (hT τ τ) (e x) = e ((Z.map W).hom x)) :
    Function.Bijective fun x : PointLabel h =>
      Module.DirectLimit.of k T V Ψ τ (e (strandState Z M x.hom)) := by
  have : Nonempty T := ⟨τ⟩
  obtain ⟨g, hg, hg'⟩ := Module.DirectLimit.exists_bijOn_range (f := Ψ) (φ := Ψ τ τ (hT τ τ))
    (a := fun t => Ψ t τ (hT t τ)) (b := fun t => Ψ τ t (hT τ t)) hT
    (fun t x => by simp only [hΨ]) (fun s t _ x => by simp only [hΨ])
  have key : Set.BijOn (Module.DirectLimit.of k T V Ψ τ) (LinearMap.range (Ψ τ τ (hT τ τ)))
      Set.univ := hg.congr fun x hx => (hg' τ hx).trans (by
    obtain ⟨y, rfl⟩ := hx
    exact congrArg (Module.DirectLimit.of k T V Ψ τ) (hΨ τ τ τ y))
  have hmem (ψ) : ψ ∈ LinearMap.range (Ψ τ τ (hT τ τ)) ↔
      ∃ x : PointLabel h, e (strandState Z M x.hom) = ψ := by
    have h₁ := PointLabel.range_strandState Z M hW
    constructor
    · rintro ⟨ψ, rfl⟩
      obtain ⟨x, hx⟩ := h₁.ge ⟨e.symm ψ, rfl⟩
      exact ⟨x, (congrArg e hx).trans (by rw [← he, e.apply_symm_apply])⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨ψ, hψ⟩ := h₁.le ⟨x, rfl⟩
      exact ⟨e ψ, (he ψ).trans (congrArg e hψ)⟩
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have h₁ := strandState_injective Z M
      (e.injective (key.injOn ((hmem _).2 ⟨x, rfl⟩) ((hmem _).2 ⟨y, rfl⟩) hxy))
    obtain ⟨_, _⟩ := x
    obtain ⟨_, _⟩ := y
    congr
  · obtain ⟨ψ, hψ, rfl⟩ := key.surjOn (Set.mem_univ z)
    obtain ⟨x, rfl⟩ := (hmem ψ).1 hψ
    exact ⟨x, rfl⟩

end DefectTQFT.RTDefect

end
