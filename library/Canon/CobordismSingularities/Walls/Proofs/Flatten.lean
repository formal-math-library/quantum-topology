import Canon.CobordismSingularities.Test.Proofs.Flatten
import Canon.CobordismSingularities.Walls.Proofs.Defs

/-!
# Flattening bordisms with a domain wall along the wall

The flattening of the first coordinate is odd, so it moves a framed bordism with a domain wall to
one, and it commutes with the positive part and with the reflection in the wall.  It keeps apart
the translated sides.

## Main definitions

* `CobordismSingularities.Walls.flattenWall w p`: the flattened tuple at given weights.
* `CobordismSingularities.Walls.flattenWallPairing n d M K`: the homotopy from the identity.

## Main results

* `CobordismSingularities.Walls.plus_flattenWall`: the positive part is flattened.
* `CobordismSingularities.Walls.flattenWall_reflTuple`: it commutes with the reflection.
* `CobordismSingularities.Walls.IsSeparated.flattenWall`: separation is kept.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle Set
  HigherBord

noncomputable section

namespace CobordismSingularities.Walls

open Test CobordismProgram CobordismProgram.Fold
open CobordismProgram.Folded (flatten)
open CobordismProgram.Retract (weightTime contDiff_weightTime weightTime_mem_Icc
  weightTime_eq_stepTime interWeight)

variable {n d l l' m : ℕ} {k : Fin d → ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ}

/-! ### Oddness -/

/-- The flattened coordinate is odd. -/
theorem flatFold_neg (τ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) (y : ℝ) :
    flatFold τ s (-y) = -flatFold τ s y := by
  simp [flatFold, flatten]

/-- The rate of the flattening is even. -/
theorem flatRate_neg (τ : (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) (y : ℝ) :
    flatRate τ s (-y) = flatRate τ s y := by
  have h : (fun x => flatten (τ s.1) (-x)) = fun x => -flatten (τ s.1) x :=
    funext fun x => flatFold_neg τ s x
  have h' := congrArg (fun f => deriv f y) h
  simp only [deriv_comp_neg, deriv.fun_neg] at h'
  exact neg_injective h'

/-- The sign of a frame vector under the reflection. -/
def reflSign (i : Fin (n + 1)) : ℝ := if i = Fin.last n then -1 else 1

/-- The lift along the flattening commutes with a reflection that negates the coordinate. -/
theorem flatVec_reflect {V : Type*} [AddCommGroup V] [Module ℝ V] {h : V →ₗ[ℝ] ℝ} {v₀ : V}
    (L : V →ₗ[ℝ] V) (hL : ∀ u, h (L u) = -h u) (h₀ : L v₀ = -v₀) (c y : ℝ)
    (e : Fin (n + 1) → V) (i : Fin (n + 1)) :
    flatVec h v₀ c (-y) (fun j => reflSign j • L (e j)) i =
      reflSign i • L (flatVec h v₀ c y e i) := by
  have hlast : h (reflSign (Fin.last n) • L (e (Fin.last n))) = h (e (Fin.last n)) := by
    simp [reflSign, hL]
  have hw : flatWeight h c (-y) (fun j => reflSign j • L (e j)) = flatWeight h c y e := by
    rw [flatWeight, flatWeight, hlast]
    simp [collarShare]
  have hd : flatDenom h c (-y) (fun j => reflSign j • L (e j)) = flatDenom h c y e := by
    rw [flatDenom, flatDenom, hw, hlast]
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [flatVec, hw, hd, hlast]
    simp only [map_add, map_sub, map_smul, h₀, reflSign, if_true]
    module
  · simp only [flatVec, hw, hd]
    simp only [map_add, map_sub, map_smul, h₀, hL, reflSign, if_neg hi, if_true, one_smul]
    module

/-- The reflection of vectors of `ℝ^∞ × ℝ^d`. -/
def reflInf (d : ℕ) : ((ℕ → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (ℕ → ℝ) × (Fin d → ℝ) where
  toFun u := (reflSeq u.1, u.2)
  map_add' u v := by
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases hi : i = 0 <;> simp [reflSeq, hi, add_comm]
  map_smul' c u := by
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases hi : i = 0 <;> simp [reflSeq, hi]

/-- A triple with the vector and the value negated. -/
def negTriple (z : FrGraph n d l) : FrGraph n d l :=
  ((z.1.1, -z.1.2), TotalSpace.mk' _ PUnit.unit (-frameCoord z))

/-- The triples of a framed tuple are closed under negation. -/
theorem negTriple_mem (q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l) (β : Fin m)
    {z : FrGraph n d l} (hz : z ∈ q.1.2 β) : negTriple z ∈ q.1.2 β := by
  obtain ⟨⟨r, hσ⟩, -⟩ := q.2
  obtain ⟨σ, -, hG⟩ := hσ β
  rw [← hG, mem_graphInf_iff] at hz ⊢
  obtain ⟨x, hx, hv⟩ := hz
  refine ⟨x, hx, ?_⟩
  show -z.1.2 = _
  rw [hv, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ← neg_smul]
  rfl

/-- The reflection commutes with negation. -/
theorem reflTriple_negTriple (z : FrGraph n d l) :
    reflTriple (negTriple z) = negTriple (reflTriple z) := by
  refine Prod.ext (Prod.ext rfl ?_) (TotalSpace.ext rfl (heq_of_eq ?_))
  · exact map_neg (reflInf d) z.1.2
  · exact map_neg (negLast n) (frameCoord z)

/-- Reflection of one inclusion: flattening commutes with the reflection. -/
theorem reflTriple_mem_flatFoldGraph {G : Set (FrGraph n d l)}
    (hG : ∀ z ∈ G, negTriple z ∈ G) {z : FrGraph n d l} (hz : z ∈ flatFoldGraph τ G) :
    reflTriple z ∈ flatFoldGraph τ (reflTriple '' G) := by
  obtain ⟨e, he, hv⟩ := hz
  have hy : (reflTriple z).1.1.1 0 = -(z.1.1.1 0) := reflSeq_zero _
  have hs : (reflTriple z).1.1.2 = z.1.1.2 := rfl
  have hpush : pushPt (flatFold τ) (reflTriple z).1.1 =
      (reflSeq (pushPt (flatFold τ) z.1.1).1, z.1.1.2) := by
    refine Prod.ext (funext fun i => ?_) rfl
    show Function.update (reflSeq z.1.1.1) 0
        (flatFold τ z.1.1.2.2 (reflSeq z.1.1.1 0)) i = _
    by_cases hi : i = 0 <;> simp [pushPt, reflSeq, hi, flatFold_neg]
  refine ⟨fun i => reflSign i • reflInf d (e i), fun i => ?_, ?_⟩
  · by_cases hi : i = Fin.last n
    · subst hi
      refine ⟨_, hG _ (he (Fin.last n)), ?_⟩
      rw [hpush]
      refine Prod.ext (Prod.ext rfl ?_) (TotalSpace.ext rfl (heq_of_eq ?_))
      · show reflInf d (-(e (Fin.last n))) = reflSign (Fin.last n) • reflInf d (e (Fin.last n))
        simp [reflSign]
      · show negLast n (-(EuclideanSpace.single (Fin.last n) (1 : ℝ))) =
          EuclideanSpace.single (Fin.last n) (1 : ℝ)
        rw [map_neg, negLast_apply]
        simp
        module
    · refine ⟨_, he i, ?_⟩
      rw [hpush]
      refine Prod.ext (Prod.ext rfl ?_) (TotalSpace.ext rfl (heq_of_eq ?_))
      · show reflInf d (e i) = reflSign i • reflInf d (e i)
        simp [reflSign, hi]
      · show negLast n (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ)
        rw [negLast_apply]
        simp [Ne.symm hi]
  · have hL : ∀ u, coordInf d (reflInf d u) = -coordInf d u := fun u => reflSeq_zero u.1
    have h₀ : reflInf d (unitInf d) = -unitInf d := by
      refine Prod.ext (funext fun i => ?_) neg_zero.symm
      by_cases hi : i = 0 <;> simp [reflInf, unitInf, reflSeq, hi]
    show reflInf d z.1.2 = _
    rw [hv, map_sum, hy, hs, flatFold_neg, flatRate_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flatVec_reflect (reflInf d) hL h₀, map_smul, smul_smul]
    congr 1
    show frameCoord z i = negLast n (frameCoord z) i * reflSign i
    by_cases hi : i = Fin.last n
    · subst hi
      simp [negLast_apply, reflSign]
      ring
    · simp [negLast_apply, reflSign, hi]

/-- **Flattening commutes with the reflection** on the triples of a framed tuple. -/
theorem flatFoldGraph_image_reflTriple (q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) d m k l) (β : Fin m) :
    flatFoldGraph τ (reflTriple '' q.1.2 β) = reflTriple '' flatFoldGraph τ (q.1.2 β) := by
  refine Set.Subset.antisymm (fun z hz => ?_) ?_
  · have hneg : ∀ z ∈ reflTriple '' q.1.2 β, negTriple z ∈ reflTriple '' q.1.2 β := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, negTriple_mem q β hw, reflTriple_negTriple w⟩
    refine ⟨reflTriple z, ?_, reflTriple_reflTriple z⟩
    simpa [Set.image_image] using reflTriple_mem_flatFoldGraph hneg hz
  · rintro _ ⟨z, hz, rfl⟩
    exact reflTriple_mem_flatFoldGraph (fun _ => negTriple_mem q β) hz

/-! ### The flattened tuple -/

/-- A graph with a wall flattened at the time of the weights. -/
def flatWallGraph (w : Fin (l + 1) → ℝ) (G : Set (FrGraph n d l)) : Set (FrGraph n d l) :=
  flatFoldGraph (weightTime w) G

/-- Flattening commutes with the spatial structure maps. -/
theorem preimage_map_flatWallGraph (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (G : Set (FrGraph n d l)) :
    GraphInf.map f ⁻¹' flatWallGraph w G = flatWallGraph (w ∘ f) (GraphInf.map f ⁻¹' G) := by
  have h : ∀ s, weightTime (w ∘ f) s.1 = weightTime w (ExtSimplex.map f s).1 := fun s => by
    rw [weightTime_eq_stepTime, weightTime_eq_stepTime, ExtSimplex.stepTime_map]
  have h₁ : flatFold (weightTime (w ∘ f)) =
      fun s => flatFold (weightTime w) (ExtSimplex.map f s) := by
    funext s y
    simp only [flatFold, h]
  have h₂ : flatRate (weightTime (w ∘ f)) =
      fun s => flatRate (weightTime w) (ExtSimplex.map f s) := by
    funext s y
    simp only [flatRate, h]
  rw [flatWallGraph, flatWallGraph, flatFoldGraph, flatFoldGraph, h₁, h₂]
  rfl

/-- The flattened graphs of a tuple with a wall form one. -/
theorem flattenWall_property (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    ∃ q : StableWallTuple n d m k l, q.1.1.1 = p.1.1.1 ∧
      ∀ β, q.1.1.2 β = flatWallGraph w (p.1.1.2 β) := by
  obtain ⟨⟨r, hσ⟩, hdisj⟩ := p.1.2
  choose σ₀ hσI hσG using hσ
  choose σ hσI' hσG' using fun β => StrSimplex.exists_graphInf_eq (Nat.le_succ r) (σ₀ β)
  have hI₀ : ∀ β, (σ β).I = p.1.1.1 := fun β => (hσI' β).trans (hσI β)
  have hGσ : ∀ β, (σ β).graphInf = p.1.1.2 β := fun β => (hσG' β).trans (hσG β)
  choose ρ hρI hρG hρtr hρin using fun β => exists_strSimplex_flatFold (σ β)
    (hI₀ β ▸ hGσ β ▸ (p.2 β).1) (fun z hz h0 => (p.2 β).2 z (hGσ β ▸ hz) h0)
    (contDiff_weightTime w) (weightTime_mem_Icc w)
  refine ⟨⟨⟨(p.1.1.1, fun β => (ρ β).graphInf),
    ⟨r + 1, fun β => ⟨ρ β, (hρI β).trans (hI₀ β), rfl⟩⟩, fun β β' hne => ?_⟩,
    fun β => ⟨hI₀ β ▸ hρtr β, hρin β⟩⟩, rfl, fun β => (hρG β).trans (by rw [hGσ β]; rfl)⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
  simp only [hρG, hGσ] at hz hz'
  have h' := pushPt_mem_support_of_mem hz'
  rw [show z'.1.1 = z.1.1 from heq] at h'
  exact Set.disjoint_left.1 (hdisj hne) (pushPt_mem_support_of_mem hz) h'

/-- A tuple with a domain wall flattened at the time of the weights. -/
def flattenWall (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    StableWallTuple n d m k l :=
  ⟨⟨(p.1.1.1, fun β => flatWallGraph w (p.1.1.2 β)), by
      obtain ⟨q, hI, hG⟩ := flattenWall_property w p
      rw [← hI, ← funext hG]
      exact q.1.2⟩,
    fun β => by
      obtain ⟨q, hI, hG⟩ := flattenWall_property w p
      have h := q.2 β
      rw [hI, hG β] at h
      exact h⟩

/-- **The positive part of a flattened tuple is the flattened positive part.** -/
theorem plus_flattenWall (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    (flattenWall w p).plus = flattenTuple w p.plus := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  exact (flattenGraph_inter_halfSpace w (p.1.1.2 β)).symm

/-- **Flattening commutes with the reflection.** -/
theorem flattenWall_reflTuple (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    flattenWall w (reflTuple p) = reflTuple (flattenWall w p) :=
  Subtype.ext (Subtype.ext (Prod.ext rfl
    (funext fun β => flatFoldGraph_image_reflTriple p.1 β)))

/-- With the weight zero at all vertices nothing is flattened. -/
theorem flattenWall_zero (p : StableWallTuple n d m k l) : flattenWall (fun _ => 0) p = p := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  show flatWallGraph (fun _ => 0) (p.1.1.2 β) = p.1.1.2 β
  obtain ⟨⟨r, hσ⟩, -⟩ := p.1.2
  obtain ⟨σ₀, -, hσG⟩ := hσ β
  obtain ⟨σ, -, hσ'⟩ := StrSimplex.exists_graphInf_eq (Nat.le_succ r) σ₀
  have hw : ∀ s : ExtSimplex l, weightTime (fun _ => 0) s.1 = 0 := fun s => by
    rw [weightTime_eq_stepTime, ExtSimplex.stepTime_zero]
  rw [flatWallGraph, ← hσG, ← hσ']
  ext z
  rw [mem_flatFoldGraph_graphInf_iff, mem_graphInf_iff]
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    have hx' : x ∈ σ.M := by
      simpa [flatFold, hw] using hx
    refine ⟨⟨x, hx'⟩, h1, h2.trans ?_⟩
    simp [flatFold, flatRate, hw, flatVec_one, frameCoord]
  · rintro ⟨y, h1, h2⟩
    refine ⟨y.1, by simp [flatFold, hw], h1, h2.trans ?_⟩
    simp [flatFold, flatRate, hw, flatVec_one, frameCoord]

/-- The homotopy from the identity to the flattening, as a pairing with the interval. -/
def flattenWallPairing (n d : ℕ) (M : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrWallGamma n d).obj M).obj K ⊗ (Δ[1] : SSet.{0}) ⟶
      ((PBordFrWallGamma n d).obj M).obj K where
  app L := TypeCat.ofHom fun p => flattenWall (interWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    exact (preimage_map_flatWallGraph f.unop.toOrderHom (interWeight p.2) (p.1.1.1.2 β)).symm

/-- The homotopy begins at the identity. -/
theorem flattenWallPairing_zero (M : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) : SSet.ι₀ ≫ flattenWallPairing n d M K = 𝟙 _ := by
  ext L p
  have hw : interWeight (SSet.ι₀.app L p).2 = fun _ => 0 := funext fun _ => Nat.cast_zero
  exact (congrArg (fun w => flattenWall w p) hw).trans (flattenWall_zero p)

/-- **Flattening keeps the translated sides apart.** -/
theorem IsSeparated.flattenWall {e e' : ℕ → ℝ} (he : e 0 = e' 0)
    {p : StableWallTuple n d m k l} (h : IsSeparated n d e e' p.1.1.2)
    (w : Fin (l + 1) → ℝ) : IsSeparated n d e e' (Walls.flattenWall w p).1.1.2 := by
  intro β β' z hz z' hz' hq h0 h0' heq
  obtain ⟨u, hu, hup⟩ := pushPt_mem_support_of_mem hz
  obtain ⟨u', hu', hup'⟩ := pushPt_mem_support_of_mem hz'
  have hup1 : u.1.1.1 = Function.update z.1.1.1 0 _ := congrArg (fun q : TotalInf d l => q.1) hup
  have hup1' : u'.1.1.1 = Function.update z'.1.1.1 0 _ :=
    congrArg (fun q : TotalInf d l => q.1) hup'
  have hq' : u'.1.1.2 = u.1.1.2 := ((congrArg (fun q : TotalInf d l => q.2) hup').trans hq).trans
    (congrArg (fun q : TotalInf d l => q.2) hup).symm
  have hτ := weightTime_mem_Icc w
  have hz0 : z'.1.1.1 0 = -(z.1.1.1 0) := by
    have := congrFun heq 0
    simp only [Pi.add_apply, reflSeq_zero, he, add_left_inj] at this
    linarith
  refine h β β' u hu u' hu' hq' ?_ ?_ (funext fun i => ?_)
  · rw [hup1, Function.update_self]
    exact flatFold_nonneg hτ _ h0
  · rw [hup1', Function.update_self, hz0, flatFold_neg]
    exact neg_nonpos.2 (flatFold_nonneg hτ _ h0)
  · by_cases hi : i = 0
    · subst hi
      have hs : z'.1.1.2.2 = z.1.1.2.2 := congrArg Prod.snd hq
      simp [hup1, hup1', hz0, hs, flatFold_neg, he]
    · have := congrFun heq i
      simp [Pi.add_apply, reflSeq, hup1, hup1', hi] at this ⊢
      exact this

end CobordismSingularities.Walls
