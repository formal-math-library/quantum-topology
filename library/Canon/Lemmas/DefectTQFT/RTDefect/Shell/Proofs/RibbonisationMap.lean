/-
The maps of the ribbonisations of shells.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.DrawnCylinderMap
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.InvariantStates
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PieceValues
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.TurnedRows
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.UniqueShellMap

/-!
# The maps of the ribbonisations of shells

The ribbonisation of the shell of a map of a decorated sphere is a cylinder with strands across the
pieces of wall, turns at the punctures, and an end that is read through the map.  A
Reshetikhin–Turaev theory assigns to it the product of the maps of these three parts.

## Main results

* `DefectTQFT.RTDefect.IsPuncturedRibbonisation.isShellMap`: the map of a ribbonisation.
-/

open ComplementaryLemmas.RTDefect BordismB BordismPresentation.ModularFunctor CategoryTheory DGGPR
  MonoidalCategory FurtherNotions.RTDefect TensorCat
open Braid (BraidGroup)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open _root_.DefectTQFT.RTDefect.MappingCylinder

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back} [IsAlgClosed k]
  [LeftRigidCategory (regionProduct E d.regions).carrier] {D : k}
  (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model)
  {f : d.sphere.Space ≃ₜ d.sphere.Space}
  {W : DecoratedCobordism (strandSphere d) (strandSphere d)}

open scoped Manifold ContDiff

/-- The map of a ribbonisation: the strands across the pieces of wall, the turns at the punctures
and the operator of the diffeomorphism. -/
theorem IsPuncturedRibbonisation.exists_map (hW : IsPuncturedRibbonisation h f W) :
    ∃ (β : BraidGroup (size d.marks)) (π : Equiv.Perm (Puncture d.marks)) (r : Puncture d.marks → ℤ)
      (ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj) (ps : List (Module.End k _))
      (g : (strandSphere d).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (strandSphere d).surface.carrier)
      (ψ : Z.obj (strandSphere d) ⟶ Z.obj (strandSphere d)),
      (0 < size d.marks → HasRibbonBraid h f β π r) ∧
        (∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) ∧
        (∀ p, p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p) ∧
        MovesLike β g ∧ IsCylinderOperator Z.map g ψ ∧
        ∀ u, (Z.map W).hom (strandState Z M u) = ψ.hom (strandState Z M
          (orderedTensorHom (fun i => (ρ false i).inv) ≫ ps.prod u ≫
            orderedTensorHom fun i => (ρ true i).hom)) := by
  let : RigidCategory (regionProduct E d.regions).carrier := {}
  obtain ⟨β, π, r, ρ, T, ls, es, g, hf, hg, hρ, hT, -, hl, hes, hc⟩ := hW
  obtain ⟨ps, hps, hv⟩ := exists_pieceStrands hl hes
  have hβ (i) : ends d (BraidGroup.toPerm _ β i) = ends d i := (hf i.pos).2.ends_toPerm i
  obtain ⟨S, ⟨P⟩⟩ := BordismPresentation.GenusZero.exists_standardSphere (size d.marks)
  obtain ⟨w, rfl, hw⟩ := (movesLike_iff (P := P)).1 hg
  obtain ⟨G, rfl⟩ := exists_surfaceIso hw fun i => congrArg (endObj StrandLabel.obj) (hβ i)
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder G
  refine ⟨_, π, r, ρ, ps, G.toDiffeomorph, Z.map A, fun h => (hf h).2, hρ, hps, hg, ⟨A, hA, rfl⟩,
    fun u => ?_⟩
  have e := hv _ (fun u => orderedTensorHom (fun i => (ρ false i).inv) ≫ u ≫
    orderedTensorHom fun i => (ρ true i).hom) (equatorEquiv_turns hT) u
  refine (congrArg (fun φ => φ.hom (strandState Z M u)) (hc.map_eq Z hA)).trans
    (congrArg (Z.map A).hom ((map_drawnCylinder Z M _ _).trans ?_))
  exact congrArg (fun u => fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id _) u)))
    e.symm

/-- **The map of a ribbonisation** is the map of the shell. -/
theorem IsPuncturedRibbonisation.isShellMap (hW : IsPuncturedRibbonisation h f W)
    (hN : 0 < size d.marks) : IsShellMap Z M h f (Z.map W) := by
  obtain ⟨β, π, r, ρ, ps, g, ψ, hf, H⟩ := hW.exists_map Z M
  exact ⟨β, π, r, ρ, ps, g, ψ, hf hN, H⟩

/-- On a sphere without punctures all ribbonisations have the identity as their map. -/
theorem IsPuncturedRibbonisation.map_strandState (hW : IsPuncturedRibbonisation h f W)
    (hN : size d.marks = 0) (u) : (Z.map W).hom (strandState Z M u) = strandState Z M u := by
  obtain ⟨β, π, r, ρ, ps, g, ψ, -, -, hps, hg, hψ, hu⟩ := hW.exists_map Z M
  have hp (q : Puncture d.marks) : False := (hN ▸ place q).elim0
  rw [hu, strandState_cylinderMap Z M (fun i => (hN ▸ i).elim0) ρ hg hψ]
  obtain rfl : ps = [] := List.eq_nil_iff_forall_not_mem.2 fun p h => by
    obtain @⟨_, _, b, i, -⟩ := (hps p).1 h
    exact hp ⟨b, i⟩
  obtain rfl : ρ = fun _ _ => Iso.refl _ := funext fun b => funext fun i => (hp ⟨b, i⟩).elim
  have := BraidGroup.subsingleton_of_le_one (hN.trans_le zero_le_one)
  obtain rfl : β = 1 := Subsingleton.elim β 1
  have h (b) := FurtherTheory.RTDefect.orderedTensorHom_id fun i => (d.strand b i).obj
  rw [cylinderMap, Anyon.braidMor_one]
  simp [h]

end DefectTQFT.RTDefect

end
