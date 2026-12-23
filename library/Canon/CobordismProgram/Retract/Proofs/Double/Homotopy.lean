import Canon.CobordismProgram.Retract.Proofs.Double.Extension
import Canon.Lemmas.Bordism.Higher.ShiftPath
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# The positive part of the double is homotopic to the identity

For weights `w` at the vertices of a simplex the fold `τ y + (1 - τ) y²`, with `τ` the time of the
weights, pulls a framed bordism with free boundary back to a framed bordism with free boundary.
These bordisms form a natural homotopy from the positive part of the double, at the weights zero,
to the identity, at the weights one.

## Main definitions

* `CobordismProgram.Retract.homotopyTuple`: the bordism at given weights.
* `CobordismProgram.Retract.doublePairing`: the homotopy, a pairing with the interval.

## Main results

* `CobordismProgram.Retract.doublePairing_zero`, `doublePairing_one`: its two ends.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle
  HigherBord

namespace CobordismProgram.Retract

open Fold
open scoped ContDiff

noncomputable section

variable {n d l l' r m : ℕ} {k : Fin d → ℕ}

/-- The half-space of the graphs with inner dimension `n + 1` over the point. -/
abbrev doubleHalfSpace (n : ℕ) :=
  GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))

/-- The time of the weights, on the affine coordinates. -/
def weightTime (w : Fin (l + 1) → ℝ) (s : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (∑ i, s i * w i)

/-- The time of the weights is smooth. -/
theorem contDiff_weightTime (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (weightTime w) :=
  Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const)

/-- The time of the weights has values in the unit interval. -/
theorem weightTime_mem_Icc (w s : Fin (l + 1) → ℝ) : weightTime w s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- On the extended simplex it is the time of a motion. -/
theorem weightTime_eq_stepTime (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    weightTime w s.1 = ExtSimplex.stepTime w s := rfl

/-- The part over the half-space of a graph folded at the time of the weights. -/
def homotopyGraph (w : Fin (l + 1) → ℝ) (G : Set (FrGraph n d l)) : Set (FrGraph n d l) :=
  foldGraph (halfFold (weightTime w)) (halfMultiplier (weightTime w)) G ∩ doubleHalfSpace n d l

/-- Folding commutes with the spatial structure maps. -/
theorem preimage_map_homotopyGraph (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (G : Set (FrGraph n d l)) :
    GraphInf.map f ⁻¹' homotopyGraph w G = homotopyGraph (w ∘ f) (GraphInf.map f ⁻¹' G) := by
  have h : ∀ s, weightTime (w ∘ f) s.1 = weightTime w (ExtSimplex.map f s).1 := fun s => by
    rw [weightTime_eq_stepTime, weightTime_eq_stepTime, ExtSimplex.stepTime_map]
  have h₁ : halfFold (weightTime (w ∘ f)) =
      fun s => halfFold (weightTime w) (ExtSimplex.map f s) := by
    funext s y
    simp only [halfFold, h]
  have h₂ : halfMultiplier (weightTime (w ∘ f)) =
      fun s => halfMultiplier (weightTime w) (ExtSimplex.map f s) := by
    funext s y
    simp only [halfMultiplier, h]
  rw [homotopyGraph, homotopyGraph, h₁, h₂, foldGraph_preimage_map]
  rfl

/-- The fold of the part over the half-space is that of the whole. -/
theorem homotopyGraph_inter_halfSpace (w : Fin (l + 1) → ℝ) (G : Set (FrGraph n d l)) :
    homotopyGraph w (G ∩ doubleHalfSpace n d l) = homotopyGraph w G := by
  ext z
  refine ⟨fun ⟨⟨e, he, hz⟩, h0⟩ => ⟨⟨e, fun i => (he i).1, hz⟩, h0⟩, fun ⟨⟨e, he, hz⟩, h0⟩ =>
    ⟨⟨e, fun i => ⟨he i, ?_⟩, hz⟩, h0⟩⟩
  show (0 : ℝ) ≤ Function.update z.1.1.1 0 (halfFold (weightTime w) z.1.1.2.2 (z.1.1.1 0)) 0
  rw [Function.update_self, halfFold]
  obtain ⟨h₁, h₂⟩ := weightTime_mem_Icc w z.1.1.2.2.1
  have h0' : (0 : ℝ) ≤ z.1.1.1 0 := h0
  exact add_nonneg (mul_nonneg h₁ h0') (mul_nonneg (sub_nonneg.2 h₂) (mul_self_nonneg _))

/-- With the weight one at all vertices nothing is folded. -/
theorem homotopyGraph_one (p : StableFrBdryTuple n d m k l) (β : Fin m) :
    homotopyGraph (fun _ => 1) (p.1.1.2 β) = p.1.1.2 β := by
  obtain ⟨q, -, -, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, -⟩ := q.2
  obtain ⟨σ₀, -, hσG⟩ := hσ β
  obtain ⟨σ, -, hσ'⟩ := StrSimplex.exists_graphInf_eq (Nat.le_succ r) σ₀
  have hw : ∀ s : ExtSimplex l, weightTime (fun _ => 1) s.1 = 1 := fun s => by
    rw [weightTime_eq_stepTime, ExtSimplex.stepTime_one]
  rw [hG β, homotopyGraph_inter_halfSpace, homotopyGraph, ← hσG, ← hσ']
  ext z
  refine and_congr_left fun _ => ?_
  rw [mem_foldGraph_graphInf_iff, mem_graphInf_iff]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    have hx' : x ∈ σ.M := by
      simpa [halfFold, hw] using hx
    refine ⟨⟨x, hx'⟩, h1, h2.trans ?_⟩
    simp [halfFold, halfMultiplier, hw, liftVec_one, frameCoord]
  · rintro ⟨y, h1, h2⟩
    refine ⟨y.1, by simp [halfFold, hw], h1, h2.trans ?_⟩
    simp [halfFold, halfMultiplier, hw, liftVec_one, frameCoord]

/-- With the weight zero at all vertices it is the positive part of the double. -/
theorem homotopyGraph_zero (G : Set (FrGraph n d l)) :
    homotopyGraph (fun _ => 0) G = doubleGraph G ∩ doubleHalfSpace n d l := by
  have hw : ∀ s : ExtSimplex l, weightTime (fun _ => 0) s.1 = 0 := fun s => by
    rw [weightTime_eq_stepTime, ExtSimplex.stepTime_zero]
  have h₁ : halfFold (weightTime fun _ : Fin (l + 1) => (0 : ℝ)) = fun _ y => y * y := by
    funext s y
    simp [halfFold, hw]
  have h₂ : halfMultiplier (weightTime fun _ : Fin (l + 1) => (0 : ℝ)) = fun _ y => y + y := by
    funext s y
    simp [halfMultiplier, hw]
  rw [homotopyGraph, h₁, h₂]
  rfl

/-- The folded graphs of a tuple with free boundary form a tuple with free boundary. -/
theorem homotopyTuple_property (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n d m k l) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l,
      q.1.1 = p.1.1.1 ∧ ∀ β, GraphInf.IsTransverse p.1.1.1 (q.1.2 β) ∧
        GraphInf.IsInwardFramed (q.1.2 β) ∧
        homotopyGraph w (p.1.1.2 β) = q.1.2 β ∩ doubleHalfSpace n d l := by
  obtain ⟨q, hI, htr, hG⟩ := p.1.2
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := q.2
  choose σ₀ hσI hσG using hσ
  choose σ hσI' hσG' using fun β => StrSimplex.exists_graphInf_eq (Nat.le_succ r) (σ₀ β)
  have hI₀ : ∀ β, (σ β).I = p.1.1.1 := fun β => (hσI' β).trans ((hσI β).trans hI)
  have hGσ : ∀ β, (σ β).graphInf = q.1.2 β := fun β => (hσG' β).trans (hσG β)
  have hsupp : ∀ (τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l) (x : τ.M),
      x.1.toInf ∈ GraphInf.support _ _ τ.graphInf := fun τ x =>
    ⟨((x.1.toInf, 0), TotalSpace.mk' _ PUnit.unit 0),
      (mem_graphInf_iff τ _).2 ⟨x, rfl, by simp⟩, rfl⟩
  have hM : Pairwise (Function.onFun Disjoint fun β => (σ β).M) := fun β β' hne => by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := hsupp (σ β) ⟨x, hx⟩
    have h2 := hsupp (σ β') ⟨x, hx'⟩
    rw [hGσ] at h1 h2
    exact Set.disjoint_left.1 (hdisj hne) h1 h2
  obtain ⟨ρ, hρM, hρ⟩ := exists_bandFold σ hI₀ (fun β => hGσ β ▸ htr β)
    (fun β z hz h0 => p.2 β z (hG β ▸ ⟨hGσ β ▸ hz, h0.ge⟩) h0) hM
    (contDiff_weightTime w) (weightTime_mem_Icc w)
  refine ⟨⟨(p.1.1.1, fun β => (ρ β).graphInf), ⟨r + 1, fun β => ⟨ρ β, (hρ β).1, rfl⟩⟩,
    fun β β' hne => ?_⟩, rfl, fun β => ⟨(hρ β).2.1, (hρ β).2.2.1, ?_⟩⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    obtain ⟨x, hx, -⟩ := (mem_graphInf_iff (ρ β) z).1 hz
    obtain ⟨x', hx', -⟩ := (mem_graphInf_iff (ρ β') z').1 hz'
    have h : x'.1.toInf = x.1.toInf := hx'.symm.trans (hzz.trans hx)
    have hxx : x'.1 = x.1 :=
      Prod.ext (extendZero_injective _ (congrArg Prod.fst h))
        (congrArg (fun y : TotalInf d l => y.2) h :)
    exact Set.disjoint_left.1 (hρM hne) x.2 (hxx ▸ x'.2)
  · rw [hG β, homotopyGraph_inter_halfSpace, homotopyGraph, ← hGσ β]
    ext z
    exact and_congr_left fun h0 => ((hρ β).2.2.2 z h0).symm

/-- A tuple of framed bordisms with free boundary folded at the time of the weights. -/
def homotopyTuple (w : Fin (l + 1) → ℝ) (p : StableFrBdryTuple n d m k l) :
    StableFrBdryTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β => homotopyGraph w (p.1.1.2 β)), by
      obtain ⟨q, hI, h⟩ := homotopyTuple_property w p
      exact ⟨q, hI, fun β => (h β).1, fun β => (h β).2.2⟩⟩,
    fun β z hz h0 => by
      obtain ⟨q, -, h⟩ := homotopyTuple_property w p
      exact (h β).2.1 z ((h β).2.2.le hz).1 h0⟩

/-- The weights of a simplex of the interval. -/
def interWeight {L : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → ℝ :=
  fun j => (((SSet.stdSimplex.objEquiv a).toOrderHom j : ℕ) : ℝ)

/-- The homotopy from the positive part of the double to the identity of the framed bordisms with
free boundary, as a pairing with the interval. -/
def doublePairing (n d : ℕ) (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrBdryGamma n d).obj M).obj K ⊗ (Δ[1] : SSet.{0}) ⟶
      ((PBordFrBdryGamma n d).obj M).obj K where
  app L := TypeCat.ofHom fun p => homotopyTuple (interWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
    funext β
    exact (preimage_map_homotopyGraph f.unop.toOrderHom (interWeight p.2) (p.1.1.1.2 β)).symm

/-- The pairing commutes with the reindexing of the cuts. -/
theorem doublePairing_map (M : HigherCat.SegalGamma) (K K' : (Fin d → SimplexCategory)ᵒᵖ)
    (g : K ⟶ K') :
    ((PBordFrBdryGamma n d).obj M).map g ▷ (Δ[1] : SSet.{0}) ≫ doublePairing n d M K' =
      doublePairing n d M K ≫ ((PBordFrBdryGamma n d).obj M).map g := by
  ext L p
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
  funext β
  refine (congrArg (· ∩ doubleHalfSpace n d L.unop.len) (foldGraph_inter_box
    (φ := halfFold (weightTime (interWeight p.2)))
    (c := halfMultiplier (weightTime (interWeight p.2)))
    (boxFamily fun i => (p.1.1.1.1 i).reindex (g.unop i).toOrderHom) (p.1.1.1.2 β))).trans ?_
  exact Set.inter_right_comm _ _ _

/-- The pairing commutes with the unions of parts. -/
theorem doublePairing_app (M M' : HigherCat.SegalGamma) (f : M ⟶ M')
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrBdryGamma n d).map f).app K ▷ (Δ[1] : SSet.{0}) ≫ doublePairing n d M' K =
      doublePairing n d M K ≫ ((PBordFrBdryGamma n d).map f).app K := by
  ext L p
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
  funext j
  refine (congrArg (· ∩ doubleHalfSpace n d L.unop.len) (foldGraph_iUnion
    (φ := halfFold (weightTime (interWeight p.2)))
    (c := halfMultiplier (weightTime (interWeight p.2)))
    (G := fun β => p.1.1.1.2 β) (pairwise_disjoint_support p.1)
    {β | f.hom.toFun β.succ = j.succ})).trans ?_
  exact Set.iUnion₂_inter _ _

/-- The homotopy begins at the positive part of the double. -/
theorem doublePairing_zero (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ doublePairing n d M K =
      ((double n d ≫ PBordFrWallGamma.plusPart n d).app M).app K := by
  ext L p
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
  funext β
  have hw : interWeight (SSet.ι₀.app L p).2 = fun _ => 0 := funext fun _ => Nat.cast_zero
  exact (congrArg (homotopyGraph · (p.1.1.2 β)) hw).trans (homotopyGraph_zero _)

/-- The homotopy ends at the identity. -/
theorem doublePairing_one (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    SSet.ι₁ ≫ doublePairing n d M K = 𝟙 _ := by
  ext L p
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun _ => IntSimplex.ext rfl rfl) ?_))
  funext β
  have hw : interWeight (SSet.ι₁.app L p).2 = fun _ => 1 := funext fun _ => Nat.cast_one
  exact (congrArg (homotopyGraph · (p.1.1.2 β)) hw).trans (homotopyGraph_one p β)

end

end CobordismProgram.Retract
