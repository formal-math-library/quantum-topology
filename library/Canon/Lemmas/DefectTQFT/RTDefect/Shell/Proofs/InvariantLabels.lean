/-
Invariant labels are the labels whose states the values of all rests of the ball fix.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.InvariantSphere
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellImage

/-!
# Invariant labels and invariant states

Let `H_f` be what remains of the ball on a decorated sphere `S` without its image under an embedding
`f` into itself.  The state of a label on `S` is invariant if `Z(H_f)` fixes it for all `f`.

The value of a bordism in the Reshetikhin–Turaev theory with defects is that of a ribbonisation of
it, and the space of `S` is the image of the idempotent that belongs to the cylinder over `S`.

## Main results

* `DefectTQFT.RTDefect.PointLabel.isInvariant_iff_forall_isRest`: invariant labels in terms of the
  ribbonisations of all `H_f`.
* `DefectTQFT.RTDefect.PointLabel.isInvariant_iff_forall_comp`: invariant labels in terms of the
  values of all `H_f` on the space of the sphere.
-/

open ComplementaryLemmas.RTDefect CategoryTheory DGGPR DefectTQFT.StratifiedComplex FurtherTheory TensorCat
open FurtherTheory.PointDefects (existsUnique_isRest isShell_iff_exists_isRest)

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} [LeftRigidCategory (regionProduct E d.regions).carrier] {D : k}
  (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model)
  {S : PointSphere (RTDefect.higherData P E)}

/-- **Invariant labels.**  Let `S` be a decorated sphere, drawn as `d`, and let `H` be what remains
of the ball on `S` without its image under an embedding `f` into itself.  For every `f` there is
such an `H`, with a ribbonisation `W`.  A label is invariant exactly if `Z(W)` fixes its state for
all `f`, `H` and `W`.

The strands on the sphere can have any labels.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.25
See more: cmrss-reshetikhin-turaev-tqfts p.17 -/
theorem PointLabel.isInvariant_iff_forall_isRest (x : PointLabel h)
    (like : HasLikeWalls d.around d.sphere d.strand) (e : S.1.complex.Iso d.sphere) :
    (∀ f : BallEmbedding S.1.complex, ∃ (H : DefectBordism S.1 S.1)
      (W : DecoratedCobordism (strandSphere d) (strandSphere d)),
        f.IsRest H ∧ IsRibbonisation h e H.toHom W) ∧
    (x.IsInvariant like ↔ ∀ (f : BallEmbedding S.1.complex) (H : DefectBordism S.1 S.1),
      f.IsRest H → ∀ W, IsRibbonisation h e H.toHom W →
        (Z.map W).hom (strandState Z M x.hom) = strandState Z M x.hom) := by
  refine ⟨fun f => ?_, fun hx f H hf W hW => ?_, fun hx => ?_⟩
  · obtain ⟨_, ⟨H, hf, -⟩, -⟩ := existsUnique_isRest S.2 f
    obtain ⟨W, hW⟩ := exists_isRibbonisation h like e (isShell_iff_exists_isRest.2 ⟨f, H, hf, rfl⟩)
    exact ⟨H, W, hf, hW⟩
  · exact (forall_map_eq_iff Z M like e).2 ⟨x, hx, rfl⟩ _
      (isShell_iff_exists_isRest.2 ⟨f, H, hf, rfl⟩) W hW
  · obtain ⟨y, hy, hyx⟩ := (forall_map_eq_iff Z M like e).1 fun H hH => by
      obtain ⟨f, H, hf, rfl⟩ := isShell_iff_exists_isRest.1 hH
      exact hx f H hf
    obtain ⟨x, _⟩ := x
    obtain ⟨y, _⟩ := y
    cases strandState_injective Z M hyx
    exact hy

/-- **Invariant labels are the invariant states of the theory with defects.**  This theory assigns
to the decorated sphere `S` the image `Y` of the idempotent `Z(V)`, where `V` is a ribbonisation of
the cylinder over `S`.  Let `i` be the inclusion and `p` the projection.  To a bordism `H` from `S`
to itself with a ribbonisation `W` it assigns the map `i`, then `Z(W)`, then `p`.

A label is invariant exactly if its state in `Y` is fixed by the maps of all `H` that remain of the
ball on `S` without its image under an embedding `f` into itself.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.25
See more: cmrss-reshetikhin-turaev-tqfts p.17 -/
theorem PointLabel.isInvariant_iff_forall_comp (x : PointLabel h)
    (like : HasLikeWalls d.around d.sphere d.strand) (e : S.1.complex.Iso d.sphere)
    {V : DecoratedCobordism (strandSphere d) (strandSphere d)}
    (hV : IsPuncturedRibbonisation h (.refl _) V) {Y : ModuleCat.{v} k}
    (i : Y ⟶ Z.obj (strandSphere d)) (p : Z.obj (strandSphere d) ⟶ Y)
    (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = Z.map V) :
    x.IsInvariant like ↔ ∀ (f : BallEmbedding S.1.complex) (H : DefectBordism S.1 S.1),
      f.IsRest H → ∀ W, IsRibbonisation h e H.toHom W →
        (i ≫ Z.map W ≫ p).hom (p.hom (strandState Z M x.hom)) = p.hom (strandState Z M x.hom) := by
  have hx : i.hom (p.hom (strandState Z M x.hom)) = strandState Z M x.hom := by
    obtain ⟨v, hv⟩ := (PointLabel.range_strandState Z M hV).le ⟨x, rfl⟩
    have h₁ : Z.map V ≫ Z.map V = Z.map V := by
      rw [← hpi, Category.assoc, reassoc_of% hip]
    refine (ConcreteCategory.congr_hom hpi (strandState Z M x.hom)).trans ?_
    rw [← show (Z.map V).hom v = strandState Z M x.hom from hv]
    exact ConcreteCategory.congr_hom h₁ v
  refine (x.isInvariant_iff_forall_isRest Z M like e).2.trans (forall₃_congr fun f H _ =>
    forall₂_congr fun W hW => ?_)
  have h₁ : (i ≫ Z.map W ≫ p).hom (p.hom (strandState Z M x.hom)) =
      p.hom ((Z.map W).hom (strandState Z M x.hom)) :=
    congrArg (fun y => p.hom ((Z.map W).hom y)) hx
  rw [h₁]
  refine ⟨congrArg p.hom, fun h₂ => ?_⟩
  obtain ⟨_, -, hW⟩ := hW
  have h₃ := ConcreteCategory.congr_hom (hW.map_comp_map Z hV).2 (strandState Z M x.hom)
  have h₄ := ConcreteCategory.congr_hom hpi ((Z.map W).hom (strandState Z M x.hom))
  exact (h₄.trans h₃).symm.trans ((congrArg i.hom h₂).trans hx)

end DefectTQFT.RTDefect
