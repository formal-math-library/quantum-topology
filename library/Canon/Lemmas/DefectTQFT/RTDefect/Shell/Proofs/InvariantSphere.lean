/-
Invariant labels are the invariant states of decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.Proofs.PuncturedBall
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Proofs.Exists
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellValues

/-!
# The invariant states of a decorated sphere

A ball with the decorated sphere `S` as boundary is embedded into itself by `f`, and `H_f` is what
remains of it without the image.  A vector on `S` is invariant if the values of all `H_f` fix it.
In a Reshetikhin–Turaev theory these are the states of the invariant labels.

## Main results

* `DefectTQFT.RTDefect.exists_drawing_and_map_eq_iff`: the invariant states on `S`.
-/

open ComplementaryLemmas.RTDefect CategoryTheory DGGPR DefectTQFT.StratifiedComplex FurtherTheory TensorCat
open FurtherTheory.PointDefects (isShell_iff_exists_isRest)

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- **The invariant states of a decorated sphere** `S`.  There is a drawing of `S` in which walls
with one label have like punctures.

Let `H` be what remains of the ball on `S` without its image under an embedding `f` into itself.  In
every such drawing `H` has a ribbonisation `W`, and the vectors that the maps `Z(W)` fix for all `f`
are the states of the invariant labels. -/
theorem exists_drawing_and_map_eq_iff (S : PointSphere (RTDefect.higherData P E)) :
    (∃ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (_ : IsEquator d left right back), HasLikeWalls d.around d.sphere d.strand ∧
        Nonempty (S.1.complex.Iso d.sphere)) ∧
    ∀ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (h : IsEquator d left right back) (like : HasLikeWalls d.around d.sphere d.strand)
      (e : S.1.complex.Iso d.sphere) [LeftRigidCategory (regionProduct E d.regions).carrier],
      (∀ (f : BallEmbedding S.1.complex) (H : DefectBordism S.1 S.1), f.IsRest H →
        ∃ W, IsRibbonisation h e H.toHom W) ∧
      ∀ {D : k} (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model)
        (ψ : Z.obj (strandSphere d)),
        (∀ (f : BallEmbedding S.1.complex) (H : DefectBordism S.1 S.1), f.IsRest H →
          ∀ W, IsRibbonisation h e H.toHom W → (Z.map W).hom ψ = ψ) ↔
            ∃ x : PointLabel h, x.IsInvariant like ∧ strandState Z M x.hom = ψ := by
  refine ⟨?_, fun d left right back h like e _ => ⟨fun f H hf => exists_isRibbonisation h like e
    (isShell_iff_exists_isRest.2 ⟨f, H, hf, rfl⟩), fun Z M ψ => ?_⟩⟩
  · obtain ⟨d, left, right, back, h, hd, like⟩ :=
      exists_hasLikeWalls (P := P) (E := E) ⟨_, rfl, S.2⟩
    exact ⟨d, left, right, back, h, like, class_mk_eq_mk_iff.1 hd.symm⟩
  · rw [← forall_map_eq_iff Z M like e]
    exact ⟨fun hψ _ hH => let ⟨f, H, hf, he⟩ := isShell_iff_exists_isRest.1 hH; he ▸ hψ f H hf,
      fun hψ f H hf => hψ _ (isShell_iff_exists_isRest.2 ⟨f, H, hf, rfl⟩)⟩

end DefectTQFT.RTDefect
