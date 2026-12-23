/-
Fillings with networks of a sheet and of sheets cut from it along a circle with matched collars.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.MatchedFillings
import Canon.DefectTQFT.Proofs.FRS.Filling.Existence
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheetPart

/-!
# Matched fillings with networks

A collar of a world sheet off a circle gives, through the rest, one of every sheet cut along the
circle.  Networks fitted to the connecting manifolds adapted to these collars are drawn in
fillings, one of the sheet for finitely many cuts, whose outgoing collars correspond through the
rests and stand vertically over the caps and over given interior points.

## Main results

* `DefectTQFT.FRS.exists_carried_family`: the fillings, one of the sheet.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR Manifold RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **One filling of the sheet for finitely many cuts.**  For a collar `c` of `X` off the circle
and its images on the cut sheets, networks fitted to the adapted connecting manifolds are the
figures of fillings of weight `0` read through embeddings whose collars have one speed and depth,
stand vertically over the closed caps and over `K`, and correspond through the rests. -/
theorem exists_carried_family {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ}
    (hf : IsCircleCollar X f r) (D : Double X) {ι : Type} [Finite ι]
    {i j i' j' : ι → C} {φ : ∀ m, bulkFields k A (i m) (j m)}
    {φ' : ∀ m, bulkFields k A (i' m) (j' m)}
    (Y : ∀ m, CircleCut X f r (i m) (j m) (i' m) (j' m) (φ m) (φ' m))
    (D' : ∀ m, Double (Y m).sheet) (c : BoundaryCollar X.carrier)
    (hc : ∀ m, range c.map ⊆ ((Y m).sheetPart hf).toPart.source)
    {K : Set X.carrier} (hK : IsClosed K) (hKi : K ⊆ (𝓡∂ 2).interior X.carrier)
    (N : Network X) (N' : ∀ m, Network (Y m).sheet)
    (hN : ∀ (W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface) e ρ δ,
      D.IsConnectingManifold W e → IsAdaptedTo D W e c ρ δ → IsFitted D W e N)
    (hN' : ∀ m (W : BordismB (DecoratedSurface.empty (C := C)).surface (D' m).surface.surface)
      e ρ δ, (D' m).IsConnectingManifold W e →
        IsAdaptedTo (D' m) W e (((Y m).sheetPart hf).mapCollar c (hc m)) ρ δ →
          IsFitted (D' m) W e (N' m)) :
    ∃ (M : DecoratedCobordism DecoratedSurface.empty D.surface)
      (e : M.toBordismB.carrier → X.carrier × ℝ)
      (M' : ∀ m, DecoratedCobordism DecoratedSurface.empty (D' m).surface)
      (e' : ∀ m, (M' m).toBordismB.carrier → (Y m).sheet.carrier × ℝ) (ρ δ : ℝ),
      (M.weight = 0 ∧ D.IsConnectingManifold M.toBordismB e ∧ HasFigureOf M e N ∧
        (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = N.couponFigure) ∧
      IsAdaptedTo D M.toBordismB e c ρ δ ∧
      (∀ σ ∈ Icc 0 δ, ∀ z, (D.incl z).1 ∈ K →
        e (M.toBordismB.outCollar (halfLineMk σ, z)) =
          ((D.incl z).1, (1 - σ) * (D.incl z).2)) ∧
      ∀ m, ((M' m).weight = 0 ∧ (D' m).IsConnectingManifold (M' m).toBordismB (e' m) ∧
        HasFigureOf (M' m) (e' m) (N' m) ∧
        (fun w => (e' m ∘ w.1, w.2)) '' (M' m).graph.figure.2 = (N' m).couponFigure) ∧
      IsAdaptedTo (D' m) (M' m).toBordismB (e' m)
        (((Y m).sheetPart hf).mapCollar c (hc m)) ρ δ ∧
      (∀ σ ∈ Icc 0 δ, ∀ y,
        ((∃ b, ∃ p ∈ hemisphere b, ((D' m).incl y).1 = (Y m).cap b p) ∨
          ∃ x ∈ K, x ∉ f '' equator ∧ ((D' m).incl y).1 = (Y m).rest x) →
        e' m ((M' m).toBordismB.outCollar (halfLineMk σ, y)) =
          (((D' m).incl y).1, (1 - σ) * ((D' m).incl y).2)) ∧
      ∀ σ ∈ Icc 0 δ, ∀ y z, (D.incl z).1 ∉ f '' equator →
        ((D' m).incl y).1 = (Y m).rest (D.incl z).1 → ((D' m).incl y).2 = (D.incl z).2 →
        (e (M.toBordismB.outCollar (halfLineMk σ, z))).1 ∉ f '' equator ∧
          e' m ((M' m).toBordismB.outCollar (halfLineMk σ, y)) =
            ((Y m).rest (e (M.toBordismB.outCollar (halfLineMk σ, z))).1,
              (e (M.toBordismB.outCollar (halfLineMk σ, z))).2) := by
  obtain ⟨W, e, W', e', ρ, δ, hD, had, hv, h⟩ := exists_matched_family hf D Y D' c
    (fun m => ((Y m).sheetPart hf).mapCollar c (hc m)) (fun _ => Equiv.refl _)
    (fun m s x _ => by
      have h : c.map (s, x) ∈ ((Y m).restPart hf).source := hc m (mem_range_self _)
      rw [CircleCut.restPart_source] at h
      exact ⟨h, congrFun ((Y m).coe_restPart hf) _⟩) hK hKi
  obtain ⟨G, hG, hG₂⟩ := (hN W e ρ δ hD had).exists_graph hD
  choose G' hG' hG₂' using fun m =>
    (hN' m (W' m) (e' m) ρ δ (h m).1 (h m).2.1).exists_graph (h m).1
  exact ⟨⟨W, G, 0⟩, e, fun m => ⟨W' m, G' m, 0⟩, e', ρ, δ, ⟨rfl, hD, hG, hG₂⟩, had, hv,
    fun m => ⟨⟨rfl, (h m).1, hG' m, hG₂' m⟩, (h m).2⟩⟩

end DefectTQFT.FRS

end
