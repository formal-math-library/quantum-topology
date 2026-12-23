import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Universe
import Canon.Bridge.Proofs.FactorizationHomology.Properties.SymMon
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.CoherentEdge

/-!
# Little discs over inert maps among families of balls

A family of little discs over an inert map is joined to the one with centres zero and radii one,
whose morphism of families of balls is exact.  So a map on families of pieces that sends exact
morphisms to coCartesian edges does so to the edges of little discs over inert maps.

## Main results

* `FactorizationHomology.FrOp.isCoCartesianEdge_app_of_path`
* `Canon.LittleDiscs.isCoCartesianEdge_upToFrOp`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {X Y : FrFam.{w} n}

/-- The ends of a continuous path of morphisms, as a simplex of the space of morphisms. -/
theorem FrFam.homEquiv'_symm_δ_pathSimplex (c : C(stdSimplex ℝ (Fin 2), X ⟶ Y)) (i : Fin 2) :
    (SimplicialCategory.homEquiv' X Y).symm
      ((SimplicialCategory.sHom X Y).δ i
        ((TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋1⦌)).symm c)) =
      c (stdSimplex.map (SimplexCategory.δ i) (default : stdSimplex ℝ (Fin 1))) :=
  (FrFam.homEquiv'_symm_eq _).trans rfl

namespace FrOp

variable {V : SSet.{w}} {q : V ⟶ NFin.{w}}

/-- Along a path of morphisms coCartesian values pass from one end to the other. -/
theorem isCoCartesianEdge_app_of_path (hq : InnerFibration q) (F : FrOp.{w} n ⟶ V)
    (c : C(stdSimplex ℝ (Fin 2), X ⟶ Y))
    (h : IsCoCartesianEdge q (F.app _ ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁
      (c (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) (default : stdSimplex ℝ (Fin 1)))))))) :
    IsCoCartesianEdge q (F.app _ ((ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁
      (c (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) (default : stdSimplex ℝ (Fin 1))))))) := by
  let γ : (SimplicialCategory.sHom X Y) _⦋1⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋1⦌)).symm c
  have h₀ : (SimplicialCategory.sHom X Y).δ 0 γ = SimplicialCategory.homEquiv' X Y
      (c (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) (default : stdSimplex ℝ (Fin 1))) ≫
        𝟙 Y) := by
    rw [Category.comp_id, ← FrFam.homEquiv'_symm_δ_pathSimplex c 0, Equiv.apply_symm_apply]
  let T := CoherentNerve.triangle
    (c (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) (default : stdSimplex ℝ (Fin 1))))
    (𝟙 Y) γ h₀
  have hδ : ∀ k : Fin 3, V.δ k (F.app _ T) = F.app _ ((FrOp.{w} n).δ k T) := fun k =>
    (SSet.δ_naturality_apply F k T).symm
  have key := IsCoCartesianEdge.comp_triangle hq (F.app _ T) ?_ ?_
  · rw [hδ 1] at key
    rw [show (FrOp.{w} n).δ 1 T = _ from CoherentNerve.δ_one_triangle _ _ γ h₀,
      FrFam.homEquiv'_symm_δ_pathSimplex c 1] at key
    exact key
  · rw [hδ 2, show (FrOp.{w} n).δ 2 T = _ from CoherentNerve.δ_two_triangle _ _ γ h₀]
    exact h
  · rw [hδ 0, show (FrOp.{w} n).δ 0 T = _ from CoherentNerve.δ_zero_triangle _ _ γ h₀]
    refine isCoCartesianEdge_of_isEquivalenceEdge hq ?_
    refine isEquivalenceEdge_app_of_homotopyInverse (𝟙 Y) (𝟙 Y)
      ((SimplicialCategory.sHom Y Y).σ 0 (SimplicialCategory.homEquiv' Y Y (𝟙 Y)))
      ((SimplicialCategory.sHom Y Y).σ 0 (SimplicialCategory.homEquiv' Y Y (𝟙 Y))) ?_ ?_ ?_ ?_
    all_goals simp only [Category.comp_id]
    all_goals first
      | exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
      | exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _

end FrOp

end FactorizationHomology

namespace Canon

open FactorizationHomology (FrFam FrOp Piece Emb1)

variable {n : ℕ}

namespace RectilinearFamily

variable {X Y : SegalGamma} (f : RectilinearFamily n X Y 0)

/-- Along an inert map a family moves to centres zero and radii one. -/
def straighten (hf : SegalGamma.IsInert f.map) : RectilinearFamily n X Y 1 where
  map := f.map
  centre i := ⟨fun s ↦ s.1 0 • f.centre i default,
    ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).smul continuous_const⟩
  radius i := ⟨fun s ↦ 1 - s.1 0 * (1 - f.radius i default), continuous_const.sub
    (((continuous_apply (0 : Fin 2)).comp continuous_subtype_val).mul continuous_const)⟩
  radius_pos i s := by
    have h₀ := s.2.1 0
    have h₁ : s.1 0 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ s.2.1 j) (Finset.mem_univ 0)).trans s.2.2.le
    have := f.radius_pos i default
    simp only [ContinuousMap.coe_mk]
    rcases h₁.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith
  inside i s h := by
    have h₀ := s.2.1 0
    have h₁ : s.1 0 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ s.2.1 j) (Finset.mem_univ 0)).trans s.2.2.le
    have h₂ := f.inside i default h
    have h₃ := norm_nonneg (f.centre i default)
    simp only [ContinuousMap.coe_mk, norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀]
    nlinarith
  separated i j _ hne h heq := by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
    exact absurd ((hf b).unique hb (heq.symm.trans hb)) hne
  centre_of_none i h := ContinuousMap.ext fun s ↦ by
    simp [f.centre_of_none i h]
  radius_of_none i h := ContinuousMap.ext fun s ↦ by
    simp [f.radius_of_none i h]
  radius_of_dim_zero h i := ContinuousMap.ext fun s ↦ by
    simp [f.radius_of_dim_zero h i]

/-- The first coordinate of the ends of the interval. -/
theorem map_δ_coord (i : Fin 2) :
    (stdSimplex.map (SimplexCategory.δ i) (default : stdSimplex ℝ (Fin 1))).1 0 =
      if i = 1 then 1 else 0 := by
  rw [show (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0 from Subsingleton.elim _ _,
    stdSimplex.map_vertex]
  fin_cases i <;> rfl

/-- At its first vertex the straightened family is the family. -/
theorem straighten_toBalls_one (hf : SegalGamma.IsInert f.map) :
    (f.straighten hf).toBalls (stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
      (default : stdSimplex ℝ (Fin 1))) = f.toBalls default := by
  refine Subtype.ext (funext fun i ↦ ?_)
  rcases hi : f.map.toFun i with - | j
  · exact ((f.straighten hf).toBalls_of_none _ hi).trans (f.toBalls_of_none _ hi).symm
  · refine ((f.straighten hf).toBalls_of_some _ hi).trans ((f.toBalls_of_some _ hi).trans ?_).symm
    refine congrArg (fun b ↦ (Sum.inr ⟨j, Emb1.ballAffine b⟩ :
      FrFam.Slot ((SegalGamma.balls n X).piece i) (SegalGamma.balls n Y))) ?_
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
      simp [ballMap, straighten, map_δ_coord]

/-- At its second vertex the straightened family is exact. -/
theorem isExact_straighten_toBalls_zero (hf : SegalGamma.IsInert f.map) :
    FrFam.Hom.IsExact ((f.straighten hf).toBalls (stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      (default : stdSimplex ℝ (Fin 1)))) := by
  intro j
  obtain ⟨i₀, hi₀, huniq⟩ := hf j
  let g := (f.straighten hf).toBalls (stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    (default : stdSimplex ℝ (Fin 1)))
  have hg : ∀ i, FrFam.Hom.index g i = f.map.toFun i :=
    congrFun ((f.straighten hf).index_toBalls _)
  have hid : ∀ i : {i // FrFam.Hom.index g i = some j}, FrFam.Hom.emb g i.2 = Emb1.id _ :=
    fun i ↦ by
    have hi : f.map.toFun i.1 = some j := (hg i.1).symm.trans i.2
    refine FrFam.Hom.emb_eq g (i := i.1) (j := j) (e := Emb1.id _) ?_
    refine ((f.straighten hf).toBalls_of_some _ (j := j) hi).trans
      (congrArg (fun e ↦ (Sum.inr ⟨j, e⟩ :
      FrFam.Slot ((SegalGamma.balls n X).piece i.1) (SegalGamma.balls n Y))) ?_)
    refine Eq.trans (congrArg Emb1.ballAffine (Subtype.ext (Prod.ext ?_ ?_))) Emb1.ballAffine_id <;>
      simp [ballMap, straighten, map_δ_coord]
  exact
    { disjoint := FrFam.Hom.disjoint_emb _
      exists_map_eq := fun q ↦ ⟨⟨i₀, (hg i₀).trans hi₀⟩, q, by rw [hid]; rfl⟩
      hasSmoothInverse := fun i ↦ by rw [hid]; exact Emb1.hasSmoothInverse_id _ }

end RectilinearFamily

namespace LittleDiscs

/-- The objects of an edge of little discs. -/
abbrev edgeSource (e : (nerve n) _⦋1⦌) : SegalGamma :=
  (ForgetEnrichment.to SSet.{0} (e.obj ⟨⟨0⟩⟩)).index

/-- The target of an edge of little discs. -/
abbrev edgeTarget (e : (nerve n) _⦋1⦌) : SegalGamma :=
  (ForgetEnrichment.to SSet.{0} (e.obj ⟨⟨1⟩⟩)).index

/-- The family of little discs under an edge. -/
abbrev edgeFamily (e : (nerve n) _⦋1⦌) :
    RectilinearFamily n (edgeSource e) (edgeTarget e) 0 :=
  edgeMap e

/-- The edge of families of pieces under an edge of little discs is that of its morphism of
families of balls. -/
theorem upToFrOp_edge (e : (nerve n) _⦋1⦌) :
    (upToFrOp.{w} n).app (op ⦋1⦌) (ULift.up e) =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁
        (X₀ := FrFam.of.{w} (SegalGamma.balls n (edgeSource e)).piece)
        (X₁ := FrFam.of.{w} (SegalGamma.balls n (edgeTarget e)).piece)
        ((edgeFamily e).toBalls default)) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun h ↦ (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁
    (X₀ := FrFam.of.{w} (SegalGamma.balls n (edgeSource e)).piece)
    (X₁ := FrFam.of.{w} (SegalGamma.balls n (edgeTarget e)).piece) h)) ?_
  exact (CoherentNerve.underlying_map _ _).trans ((FrFam.homEquiv'_symm_eq _).trans rfl)

/-- The map of chains under an edge has the map of pointed sets of its family. -/
theorem chain_hom (e : (nerve n) _⦋1⦌) :
    SegalGamma.IsInert (NerveSection.chain (toGamma n) e).hom ↔
      SegalGamma.IsInert (edgeFamily e).map :=
  Iff.rfl

/-- A map sending exact morphisms to coCartesian edges does so to little discs over inert maps. -/
theorem isCoCartesianEdge_upToFrOp {V : SSet.{w}} {q : V ⟶ InfinityCat.NFin.{w}}
    (hq : InnerFibration q) (F : FrOp.{w} n ⟶ V)
    (h : ∀ (X Y : FrFam.{w} n) (f : X ⟶ Y), FrFam.Hom.IsExact f →
      IsCoCartesianEdge q (F.app _ ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f))))
    (e : (nerve n) _⦋1⦌) (he : SegalGamma.IsInert (NerveSection.chain (toGamma n) e).hom) :
    IsCoCartesianEdge q ((upToFrOp.{w} n ≫ F).app (op ⦋1⦌) (ULift.up e)) := by
  let ρ := edgeFamily e
  have hρ : SegalGamma.IsInert ρ.map := (chain_hom e).1 he
  let c : C(stdSimplex ℝ (Fin 2), FrFam.of.{w} (SegalGamma.balls n (edgeSource e)).piece ⟶
      FrFam.of.{w} (SegalGamma.balls n (edgeTarget e)).piece) :=
    ⟨(ρ.straighten hρ).toBalls, (ρ.straighten hρ).continuous_toBalls⟩
  show IsCoCartesianEdge q (F.app _ ((upToFrOp.{w} n).app (op ⦋1⦌) (ULift.up e)))
  rw [upToFrOp_edge]
  have key := FactorizationHomology.FrOp.isCoCartesianEdge_app_of_path hq F c
    (h _ _ _ (ρ.isExact_straighten_toBalls_zero hρ))
  rw [show c _ = ρ.toBalls default from ρ.straighten_toBalls_one hρ] at key
  exact key

end LittleDiscs

end Canon
