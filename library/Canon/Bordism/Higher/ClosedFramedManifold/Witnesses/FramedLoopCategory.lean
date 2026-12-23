import Canon.Bordism.Higher.BordFrGamma
import Canon.Lemmas.Bordism.Higher.FramedLoopComponents
import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.Bordism.Higher.NonemptyFibre
import Canon.Lemmas.Bordism.Higher.NonemptyTheory
import Canon.Lemmas.Tangle.Higher.EmptyFibre

/-!
# Loops of the framed bordism category

The empty tuples of framed bordisms are contractible and a constant diagram of points is
complete, so the levels of a framed bordism category over the empty pointed set are weakly
contractible.  A levelwise weak equivalence of `Γ`-objects with Kan levels is injective on the
components of their loopings.  A family of bordisms whose points avoid all the intervals is
empty at one parameter exactly when it is empty at every one, so two tuples with empty boundary
in one component are both empty or both non-empty.

## Main results

* `HigherBord.isWeakEquivalence_toUnit_frGammaLift_zero`
* `HigherBord.IsFramedBordismCategory.isWeakEquivalence_toUnit_obj_zero`
* `HigherBord.π₀_mk_eq_of_objMap_nFoldLoopGammaMap`
* `HigherBord.PBordSimplex.exists_mem_of_avoids_intervals`
* `HigherBord.extendedFrGamma.nonempty_iff_of_π₀_mk_eq`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {n : ℕ}

/-- The levels of the empty tuples of framed bordisms are weakly contractible. -/
theorem isWeakEquivalence_toUnit_frGammaLift_zero (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit (((frGammaLift.{w} n).obj (0 : ℕ)).obj K)) := by
  have e : ((frGammaLift.{w} n).obj (0 : ℕ)).Obj :=
    ULift.up (StableStrTuple.empty _ _ n 0 fun _ => IntSimplex.unitFamily 0 0)
  let M : Fin (1 + n) → SimplexCategory :=
    fun a => if h : (a : ℕ) < n then K.unop ⟨a, h⟩ else ⦋0⦌
  have hM : op (fun b : Fin n => M (loopDir b)) = K :=
    congrArg op (funext fun b => dif_pos (c := ((loopDir b : Fin (1 + n)) : ℕ) < n) b.isLt)
  have h := extendedFrGamma.isWeakEquivalence_toUnit_zero (op M) e
  exact hM ▸ h

/-- The levels of a framed bordism category over the empty pointed set are weakly
contractible. -/
theorem IsFramedBordismCategory.isWeakEquivalence_toUnit_obj_zero
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {k : frGammaLift.{w} n ⟶ B}
    (hk : IsFramedBordismCategory k) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((B.obj (0 : ℕ)).obj K)) := by
  obtain ⟨P, j, i, rfl, hj, hi⟩ := hk
  let c : (frGammaLift.{w} n).obj (0 : ℕ) ⟶ NUpleSimplicialSpace.const n (Δ[0] : SSet.{w}) :=
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hpt : IsWeakEquivalence (toUnit (Δ[0] : SSet.{w})) := by
    have : IsIso (toUnit (Δ[0] : SSet.{w})) :=
      ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
        toUnit_unique _ _⟩
    exact isWeakEquivalence_of_isIso _
  have hc : ∀ L, IsWeakEquivalence (c.app L) := fun L =>
    IsWeakEquivalence.of_comp_right hpt
      ((congrArg IsWeakEquivalence (toUnit_unique (c.app L ≫ toUnit _) _)).mpr
        (isWeakEquivalence_toUnit_frGammaLift_zero L))
  have h := (hi (0 : ℕ)).isWeakEquivalence_comp_app_of_isCompleteNFoldSegal (hj (0 : ℕ)) hc
    (isCompleteNFoldSegal_const_point n) K
  exact IsWeakEquivalence.of_comp_left h
    ((congrArg IsWeakEquivalence (toUnit_unique _ _)).mpr
      (isWeakEquivalence_toUnit_frGammaLift_zero K))

/-- A levelwise weak equivalence of `Γ`-objects with Kan levels is injective on the components
of their loopings. -/
theorem π₀_mk_eq_of_objMap_nFoldLoopGammaMap
    {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (g : B ⟶ B')
    (kB : ∀ m M, SSet.KanComplex ((B.obj m).obj M))
    (kB' : ∀ m M, SSet.KanComplex ((B'.obj m).obj M))
    (hg : ∀ m M, IsWeakEquivalence ((g.app m).app M)) {b : (B.obj (0 : ℕ)).Obj}
    {b' : (B'.obj (0 : ℕ)).Obj}
    (hb : ((g.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = b')
    {γ δ : ((nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk (objMap ((nFoldLoopGammaMap n
        (Functor.whiskerRight g (NUpleSimplicialSpace.extensionFunctor n)) hb).app (1 : ℕ)) γ) =
      SSet.π₀.mk (objMap ((nFoldLoopGammaMap n
        (Functor.whiskerRight g (NUpleSimplicialSpace.extensionFunctor n)) hb).app (1 : ℕ)) δ)) :
    SSet.π₀.mk γ = SSet.π₀.mk δ := by
  let Z := Functor.whiskerRight
    (Functor.whiskerRight g (NUpleSimplicialSpace.extensionFunctor n)) (renumberFunctor n)
  exact (isWeakEquivalence_iteratedLoopingMap_app n (Z.app (1 : ℕ))
    (objMap_app_gammaBase_of_eq Z hb (1 : ℕ)) (fun M => kB _ _) (fun M => kB' _ _)
    (fun M => hg _ _) (op (zeroIndex 1))).bijective_mapπ₀.1 h

namespace PBordSimplex

variable {r d l : ℕ} {k : Fin d → ℕ}

/-- A family of embedded bordisms none of whose points lies inside an interval, if it has a
point, has one over every parameter: its points stay between the first and the last intervals,
so the parameters with a point form a closed subset, and it is open. -/
theorem exists_mem_of_avoids_intervals (σ : PBordSimplex r n d k l)
    (hσ : ∀ x ∈ σ.M, ∀ i j, ¬((σ.I i).a j x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).b j x.2.2))
    (h : σ.M.Nonempty) (s : ExtSimplex l) : ∃ x ∈ σ.M, x.2.2 = s := by
  have := ExtSimplex.preconnectedSpace l
  have hmid : ∀ x ∈ σ.M, ∀ i,
      (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).a (Fin.last _) x.2.2 := fun x hx i => by
    have hbox := σ.subset_box x hx i
    exact ⟨not_lt.1 fun h' => hσ x hx i 0 ⟨hbox.1, h'⟩,
      not_lt.1 fun h' => hσ x hx i (Fin.last _) ⟨h', hbox.2⟩⟩
  have hclosed : IsClosed {s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'} := by
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 ht
    let C := insert t (Set.range u)
    let pos : (Fin d → ℝ) × ExtSimplex l → (Fin d → ℝ) × ExtSimplex l := fun q =>
      (fun i => (σ.I i).b 0 q.2 +
        q.1 i * ((σ.I i).a (Fin.last _) q.2 - (σ.I i).b 0 q.2), q.2)
    have hpos : Continuous pos :=
      (continuous_pi fun i => (((σ.I i).continuous_b 0).comp continuous_snd).add
        (((continuous_apply i).comp continuous_fst).mul
          ((((σ.I i).continuous_a _).comp continuous_snd).sub (((σ.I i).continuous_b 0).comp continuous_snd)))).prodMk
        continuous_snd
    let K := pos '' ((Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1) ×ˢ C) ∩
      {q | ∀ i, (σ.I i).b 0 q.2 ≤ q.1 i ∧ q.1 i ≤ (σ.I i).a (Fin.last _) q.2}
    have hK : IsCompact K := by
      refine ((((isCompact_univ_pi fun _ => isCompact_Icc).prod
        hut.isCompact_insert_range).image hpos)).inter_right ?_
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => (isClosed_le (((σ.I i).continuous_b 0).comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply i).comp continuous_fst)
          (((σ.I i).continuous_a _).comp continuous_snd))
    have hKbox : K ⊆ boxFamily σ.I := fun q hq i =>
      ⟨((σ.I i).lt 0 q.2).trans_le (hq.2 i).1, (hq.2 i).2.trans_lt ((σ.I i).lt _ q.2)⟩
    have hmem : ∀ x ∈ σ.M, x.2.2 ∈ C → x.2 ∈ K := fun x hx hxC => by
      refine ⟨⟨(fun i => if (σ.I i).a (Fin.last _) x.2.2 = (σ.I i).b 0 x.2.2 then 0 else
          (x.2.1 i - (σ.I i).b 0 x.2.2) / ((σ.I i).a (Fin.last _) x.2.2 - (σ.I i).b 0 x.2.2),
          x.2.2), ⟨fun i _ => ?_, hxC⟩, Prod.ext (funext fun i => ?_) rfl⟩, hmid x hx⟩
      · obtain ⟨h1, h2⟩ := hmid x hx i
        dsimp only
        split_ifs with he
        · exact ⟨le_rfl, zero_le_one⟩
        · have hlt : 0 < (σ.I i).a (Fin.last _) x.2.2 - (σ.I i).b 0 x.2.2 :=
            sub_pos.2 (lt_of_le_of_ne (h1.trans h2) (Ne.symm he))
          exact ⟨div_nonneg (sub_nonneg.2 h1) hlt.le, (div_le_one hlt).2 (by linarith)⟩
      · obtain ⟨h1, h2⟩ := hmid x hx i
        simp only [pos]
        split_ifs with he
        · linarith [he]
        · rw [div_mul_cancel₀ _ (sub_ne_zero.2 he)]
          ring
    have hcl : IsClosed ((fun x : Total r d l => x.2.2) '' (σ.M ∩ Prod.snd ⁻¹' K)) :=
      ((σ.proper K hKbox hK).image (continuous_snd.comp continuous_snd)).isClosed
    obtain ⟨x, ⟨hx, -⟩, hxt⟩ := hcl.mem_of_tendsto hut (Filter.Eventually.of_forall fun j => by
      obtain ⟨x, hx, hxu⟩ := hu j
      exact ⟨x, ⟨hx, hmem x hx (hxu ▸ Or.inr ⟨j, rfl⟩)⟩, hxu⟩)
    exact ⟨x, hx, hxt⟩
  obtain ⟨x₀, hx₀⟩ := h
  have hne : ({s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'}).Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have hs : s ∈ {s' : ExtSimplex l | ∃ x ∈ σ.M, x.2.2 = s'} := by
    rw [IsClopen.eq_univ ⟨hclosed, σ.isOpen_setOf_exists_mem⟩ hne]
    exact Set.mem_univ s
  exact hs

end PBordSimplex

namespace extendedFrGamma

variable {M : (Fin (1 + n) → SimplexCategory)ᵒᵖ}

/-- Two tuples with empty boundary that lie in one component are both empty or both
non-empty. -/
theorem nonempty_iff_of_π₀_mk_eq
    {q q' : (((emptyBoundary n (extendedFrGamma.{w} n)).obj (1 : ℕ)).obj M) _⦋0⦌}
    (h : SSet.π₀.mk q = SSet.π₀.mk q') :
    (q.1.down.1.2 0).Nonempty ↔ (q'.1.down.1.2 0).Nonempty := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel x y hxy =>
    obtain ⟨e⟩ := hxy
    obtain ⟨r, hr⟩ := e.edge.1.down.2.1
    obtain ⟨σ, hI, hG⟩ := hr 0
    have hav := (hasEmptyBoundary_iff e.edge.1).1 e.edge.2
    have hev : ∀ x ∈ σ.M, ∀ i j,
        ¬((σ.I i).a j x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).b j x.2.2) := fun x hx i j hj => by
      obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
      rw [hI] at hj
      exact hav i j 0 z (hG ▸ hz) (by rw [hzx]; exact hj)
    -- each end of the edge is the fibre over a parameter
    have key : ∀ f : Fin 1 → Fin 2,
        ((e.edge.1.down.spatial f).1.2 0).Nonempty ↔ σ.M.Nonempty := fun f => by
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨q, hq⟩ := hG.symm.subset hz
        exact ⟨q.1.1, q.2.1⟩
      · intro hne
        refine GraphInf.nonempty_preimage_map f fun t => ?_
        obtain ⟨x, hx, hxs⟩ := σ.toPBordSimplex.exists_mem_of_avoids_intervals hev hne t
        obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
        exact ⟨z, hG.subset hz, by rw [hzx]; exact hxs⟩
    have hend : ∀ {v : (((emptyBoundary n (extendedFrGamma.{w} n)).obj (1 : ℕ)).obj M) _⦋0⦌}
        (i : Fin 2),
        (((emptyBoundary n (extendedFrGamma.{w} n)).obj (1 : ℕ)).obj M).δ i e.edge = v →
        ((v.1.down.1.2 0).Nonempty ↔ σ.M.Nonempty) := by
      rintro v i rfl
      exact key _
    exact (hend 1 e.src_eq).trans (hend 0 e.tgt_eq).symm

end extendedFrGamma

end HigherBord
