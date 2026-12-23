import Canon.Lemmas.Bordism.Higher.Looped.Functors
import Canon.Lemmas.Bordism.Higher.LoopedBord
import Canon.Lemmas.Bordism.Higher.LoopedEmptyBoundary

/-!
# The midpoint fibres and the slabs of looped bordisms

A cell of the bordisms cut along `1 + l` directions and looped `l` times has empty boundary, so
its points stay between the first and the last interval in every direction but the last. Over a
closed range of heights inside the box in the last direction they therefore form a compact part
of the box, and properness makes the part of the cell over it compact, whatever `l` is.

## Main results

* `HigherBord.LoopedBord.hasEmptyBoundary_vertex`: the cells under the vertices have empty
  boundary.
* `HigherBord.LoopedBord.isCompact_midpointFibre`: the fibres over the midpoints are compact.
* `HigherBord.LoopedBord.isCompact_slab`: the slabs between the cuts are compact.
-/

open CategoryTheory Opposite Simplicial HigherCat

namespace HigherBord

/-- The part of a vertex with empty boundary in the first `l` directions over a closed range of
heights inside its box in the last direction is compact. -/
theorem PBordGamma.isCompact_total_inter_of_hasEmptyBoundary {k l : ℕ}
    {K : (Fin (1 + l) → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj K) _⦋0⦌)
    (hp : HasEmptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l)) (1 : ℕ) K _ p) {lo hi : ℝ}
    (hlo : (PBordGamma.intervals p (Fin.addNat 0 l)).a 0 (ExtSimplex.vertex 0) < lo)
    (hhi : hi < (PBordGamma.intervals p (Fin.addNat 0 l)).b (Fin.last _) (ExtSimplex.vertex 0)) :
    IsCompact (PBordGamma.total p 0 ∩
      {y | lo ≤ y.2.1 (Fin.addNat 0 l) ∧ y.2.1 (Fin.addNat 0 l) ≤ hi}) := by
  have havoid := IsPBordTuple.avoidsLower p.2 ((PBordGamma.hasEmptyBoundary_iff p).1 hp) 0
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  obtain ⟨C, hC, hCc, hmem⟩ := exists_isCompact_of_between σ.I (lastDir l)
    (Q := (fun t => (fun _ => t, ExtSimplex.vertex 0)) '' Set.Icc lo hi)
    (by
      rintro _ ⟨t, ⟨h₁, h₂⟩, rfl⟩ ⟨a, ha⟩
      obtain rfl := eq_lastDir_of_le ha
      rw [hI]
      exact ⟨hlo.trans_le h₁, h₂.trans_lt hhi⟩)
    (isCompact_Icc.image ((continuous_pi fun _ => continuous_id).prodMk continuous_const))
  have hcont : Continuous (Total.toInf (r := r) (d := 1 + l) (l := (⦋0⦌ : SimplexCategory).len)) :=
    (continuous_pi fun i => by
      unfold extendZero
      by_cases h : i < r
      · simp only [dif_pos h]
        exact (continuous_apply _).comp continuous_fst
      · simp only [dif_neg h]
        exact continuous_const).prodMk continuous_snd
  have hlast : Continuous fun z : Total r (1 + l) (⦋0⦌ : SimplexCategory).len =>
      z.2.1 (Fin.addNat 0 l) :=
    (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  have hK := ((σ.proper C hC hCc).inter_right
    ((isClosed_Icc (a := lo) (b := hi)).preimage hlast)).image hcont
  convert hK using 1
  ext y
  constructor
  · rintro ⟨hy, hc⟩
    obtain ⟨z, hz, rfl⟩ := hM.symm.subset hy
    refine ⟨z, ⟨⟨hz, hmem z.2 ⟨z.2.1 (Fin.addNat 0 l), hc, ?_⟩ fun a ha => ?_⟩, hc⟩, rfl⟩
    · refine Prod.ext (funext fun a => ?_) (ExtSimplex.ext_castSucc fun i => i.elim0)
      show z.2.1 (Fin.addNat 0 l) = z.2.1 a.1
      rw [eq_lastDir_of_le a.2]
    · have hbox := σ.subset_box z hz
      rw [hI] at hbox ⊢
      obtain ⟨h₁, h₂⟩ := between_of_avoidsLower havoid hy hbox (i := a)
        (lt_of_lt_of_le (Fin.lt_def.1 ha) (by simp))
      exact ⟨h₁.le, h₂.le⟩
  · rintro ⟨z, ⟨⟨hz, -⟩, hc⟩, rfl⟩
    exact ⟨hM.subset ⟨z, hz, rfl⟩, hc⟩

namespace LoopedBord

/-- The cell under a vertex of the looped bordisms has empty boundary in the looped
directions. -/
theorem hasEmptyBoundary_vertex {k l : ℕ} (K : Fin 1 → SimplexCategory)
    (x : ((LoopedBord k l).obj (op K)) _⦋0⦌) :
    HasEmptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l)) (1 : ℕ) _ _
      ((NUpleSimplicialSpace.iteratedLooping.toCell l ((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ))
        (gammaBase (PBordGamma (1 + k) (1 + l)) (PBordGamma.empty (1 + k) (1 + l) 0) (1 : ℕ))
        K).app (op ⦋0⦌) x) := by
  let incl := (emptyBoundaryIncl (n := 1) l (PBordGamma (1 + k) (1 + l))).app (1 : ℕ)
  let x₀ := gammaBase (emptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l)))
    (emptyBoundaryObj l _ (PBordGamma.empty (1 + k) (1 + l) 0)) (1 : ℕ)
  obtain ⟨z, rfl⟩ := (NUpleSimplicialSpace.bijective_iteratedLoopingMap_app (n := 1) l incl
    (fun M => PBordGamma.isComponentwiseMono_emptyBoundaryIncl (n := 1) (1 + k) (1 : ℕ) M)
    (isFull_emptyBoundaryIncl (n := 1) _ (1 : ℕ)) (x' := x₀) rfl K ⦋0⦌).2 x
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (NUpleSimplicialSpace.iteratedLoopingMap_app_comp_toCell (n := 1) l incl (x := x₀) rfl K)
    (op ⦋0⦌)) z
  refine Eq.subst (motive := HasEmptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l)) (1 : ℕ) _ _)
    h.symm ?_
  exact ((((NUpleSimplicialSpace.iteratedLooping.toCell l
    ((emptyBoundary (n := 1) l (PBordGamma (1 + k) (1 + l))).obj (1 : ℕ)) x₀ K).app
      (op ⦋0⦌)) z).2)

/-- In every number of loopings the fibre of the cell under an object over the midpoint of its
first interval in the last direction is compact. -/
theorem isCompact_midpointFibre {k l : ℕ} (x : (LoopedBord k l).Obj) :
    IsCompact (PBordGamma.total (LoopedBord.objCell x) 0 ∩
      {y | y.2.1 (Fin.addNat 0 l) =
        PBordGamma.midpoint (LoopedBord.objCell x) (Fin.addNat 0 l) 0}) := by
  have ha := (PBordGamma.intervals (LoopedBord.objCell x) (Fin.addNat 0 l)).lt 0
    (ExtSimplex.vertex 0)
  have hb := (PBordGamma.intervals (LoopedBord.objCell x) (Fin.addNat 0 l)).b_mono 0 (Fin.last _)
    (Fin.zero_le _) (ExtSimplex.vertex 0)
  convert PBordGamma.isCompact_total_inter_of_hasEmptyBoundary (LoopedBord.objCell x)
    (hasEmptyBoundary_vertex _ x)
    (lo := PBordGamma.midpoint (LoopedBord.objCell x) (Fin.addNat 0 l) 0)
    (hi := PBordGamma.midpoint (LoopedBord.objCell x) (Fin.addNat 0 l) 0) ?_ ?_ using 2
  · exact Set.ext fun _ => ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  all_goals
    unfold PBordGamma.midpoint
    linarith

/-- In every number of loopings the slab of the cell under an arrow between two cuts in the last
direction is compact. -/
theorem isCompact_slab {k l : ℕ} (a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌)
    {u v : ℝ} {j j'} (hu : u ∈ PBordGamma.cutInterval (LoopedBord.arrowCell a) (Fin.addNat 0 l) j)
    (hv : v ∈ PBordGamma.cutInterval (LoopedBord.arrowCell a) (Fin.addNat 0 l) j') :
    IsCompact (PBordGamma.total (LoopedBord.arrowCell a) 0 ∩
      {y | u ≤ y.2.1 (Fin.addNat 0 l) ∧ y.2.1 (Fin.addNat 0 l) ≤ v}) :=
  PBordGamma.isCompact_total_inter_of_hasEmptyBoundary _ (hasEmptyBoundary_vertex _ a) hu.2.1 hv.2.2

end LoopedBord

end HigherBord
