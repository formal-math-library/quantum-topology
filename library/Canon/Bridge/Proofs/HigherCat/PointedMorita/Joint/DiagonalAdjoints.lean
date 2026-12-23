import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalMirror
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.ChainComponents
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.AdjointPair
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GammaGround
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.GroundPoints

/-!
# Adjoints over the diagonal of a Segal diagram

A map of Segal diagrams with a section and an involution exchanging it, with reversals on the two
grounds, duals at the points and left adjoints of edges with duals at their ends, has left
adjoints for the edges over degenerate ones with an end on the diagonal.

## Main results

* `HigherCat.GammaFibred.hasLeftAdjointsOverDiagonal_of_reversal`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open PointedMorita Bridge

variable {A B : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
  (hA : IsSegalDiagram A) (hB : IsSegalDiagram B)

/-- The pinned lifts of a chain with a unit and a counit, as data of an adjunction. -/
def HasDescent : Prop :=
  ∀ (h : IsPinned (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))))
    (x : WeakCalculus.Family (weakCalculus hA) 4)
    (η ε : WeakCalculus.FamilyHom (weakCalculus hA) 1),
    (weakCalculus hA).families.IsZigzagChain x η ε →
    x.restrict (vtx ![2, 3, 4]) = x.restrict (vtx ![0, 1, 2]) →
    ∀ Y₀ M₀ : WeakCalculus.Family (groundCalculus hA) 1,
      x.restrict (vtx ![1, 2]) = (groundHom hA).family Y₀ →
      x.restrict (vtx ![2, 3]) = (groundHom hA).family M₀ →
      ∀ c : levelPoint (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) 1,
        SSet.π₀.mk (mapPoint (pinnedι (A.obj ((1 : ℕ) : SegalGamma))) c) =
          SSet.π₀.mk (totalPoint hA (M₀.pt (𝟙 _))) →
        ∃ (ω : levelPoint (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) 4)
          (a : h.Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
          (b : h.Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3)) (_ : IsIso a) (_ : IsIso b)
          (η' : h.Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
          (ε' : h.Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)),
          h.IsTriangleData a b η' ε' ∧
            SSet.π₀.mk (edgeOf (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) ω 2 3) = SSet.π₀.mk c ∧
            SSet.π₀.mk (mapPoint (pinnedι (A.obj ((1 : ℕ) : SegalGamma)))
                (edgeOf (Bridge.pinned (A.obj ((1 : ℕ) : SegalGamma))) ω 1 2)) =
              SSet.π₀.mk (totalPoint hA (Y₀.pt (𝟙 _)))

variable {φ : A ⟶ B} {δ : B ⟶ A} {τ : A ⟶ A} {R : (gammaGround hA).Reversal}
  {R' : (gammaGround hB).Reversal}

/-- Left adjoints for the edges over degenerate ones with an end on the diagonal. -/
theorem hasLeftAdjointsOverDiagonal_of_reversal (hD : HasDescent hA) (hδ : δ ≫ φ = 𝟙 B)
    (hτ : τ ≫ τ = 𝟙 A) (hRφ : R.IsMap R' (gammaGroundMap hA hB φ))
    (hRδ : R'.IsMap R (gammaGroundMap hB hA δ)) (hRτ : R.IsMap R (gammaGroundMap hA hA τ))
    (hP : ∀ z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) 1, R.IsPoint (groundFamily hA z))
    (hdata : ∀ O, R.IsPoint O →
      ∃ L : (gammaGround hA).Duals O, L.σB = R.σ.ob O ∧ L.duals.e = R.cap O)
    (hF : (gammaGround hA).HasLeftAdjointChains) :
    HasLeftAdjointsOverDiagonal (φ.app ((1 : ℕ) : SegalGamma))
      (δ.app ((1 : ℕ) : SegalGamma)) := by
  intro h q hq ⟨e, w, hw⟩
  let z := mapPoint (pinnedι (A.obj ((1 : ℕ) : SegalGamma))) q
  let i := gammaGroundMap hA hB φ
  let j := gammaGroundMap hB hA δ
  have hob : ∀ {n : ℕ} {y : (gammaGround hB).base.Ob n}, i.base.ob (j.base.ob y) = y :=
    fun {n y} => by
      rw [← SquareData.Hom.comp_ob, ← gammaGroundMap_comp, hδ, (gammaGroundMap_id hB).1]
  have hmor : ∀ {n : ℕ} {f : (gammaGround hB).base.Mor n}, i.base.mor (j.base.mor f) = f :=
    fun {n f} => by
      rw [← SquareData.Hom.comp_mor, ← gammaGroundMap_comp, hδ, (gammaGroundMap_id hB).2]
  have hss : ∀ y : (gammaGround hA).base.Ob 0,
      (gammaGroundMap hA hA τ).base.ob ((gammaGroundMap hA hA τ).base.ob y) = y := fun y => by
    rw [← SquareData.Hom.comp_ob, ← gammaGroundMap_comp, hτ, (gammaGroundMap_id hA).1]
  -- the path of the image and that of the end on the diagonal
  obtain ⟨a, k, hk, ks, kt⟩ := (isFreeDegenerate_mapPoint_iff hA hB φ z).1 hq
  obtain ⟨u, hu, us, ut⟩ := (exists_path_groundFamily_iff hA _ _).2 hw
  have us' : (gammaGround hA).base.src u =
      (gammaGround hA).base.res (SimplexCategory.δ e) (groundFamily hA z) :=
    us.trans (restrict_groundFamily hA _ z).symm
  obtain ⟨v, hv⟩ : ∃ v : ⦋0⦌ ⟶ ⦋1⦌, v = SimplexCategory.δ e := ⟨_, rfl⟩
  rw [← hv] at us'
  obtain ⟨v', hvw⟩ : ∃ v' : ⦋0⦌ ⟶ ⦋1⦌,
      v = vtx ![0] ∧ v' = vtx ![1] ∨ v = vtx ![1] ∧ v' = vtx ![0] := by
    rw [hv]
    fin_cases e
    · exact ⟨vtx ![0], .inr ⟨by decide, rfl⟩⟩
    · exact ⟨vtx ![1], .inl ⟨by decide, rfl⟩⟩
  obtain ⟨p, hp, ps, pt, hip⟩ := PathClass.exists_compatiblePath (P := (gammaGround hA).paths)
    i.base j.base i.isPath_base j.isPath_base hmor hu (w := groundFamily hB w)
    (ut.trans (family_groundFamily hB hA δ w).symm)
    ((gammaGround hB).paths.isPath_resM v hk) (a := a)
    ((((gammaGround hB).base.src_resM v _).trans
      (congrArg (fun x => (gammaGround hB).base.res v x) ks)).trans
        ((i.base.ob_res v _).symm.trans (congrArg i.base.ob us'.symm)))
    ((((gammaGround hB).base.tgt_resM v _).trans
      (congrArg (fun x => (gammaGround hB).base.res v x) kt)).trans
        (((gammaGround hB).base.res_deg v a).trans ((gammaGround hB).base.deg_zero a)))
  obtain ⟨r, y, b, q', ω, η, ε, hr, rs, e₂₃, e₁₂, hq', qs, qt, e₂₃₄, hω⟩ :=
    Ground.Reversal.exists_zigzagChain_pair hRφ (hasLifts_gammaGround hB) hdata hF hRδ hRτ hob hmor
      hss hvw (hP z) hk ks kt hp (ps.trans us') pt hip
  -- the two edges as points
  have hM : SSet.π₀.mk z =
      SSet.π₀.mk (totalPoint hA (((gammaGround hA).base.tgt r).pt (𝟙 _))) :=
    (π₀_totalPoint_groundFamily hA z).symm.trans
      ((exists_path_family_iff hA _ _).1 ⟨r, hr, rs, rfl⟩)
  obtain ⟨zy, py, hpy, pys, pyt⟩ := exists_groundFamily_path hA y
  have hy : IsFreeDegenerate (mapPoint (φ.app ((1 : ℕ) : SegalGamma)) zy) := by
    have hc : (gammaGround hB).base.tgt (i.base.mor py) = (gammaGround hB).base.src q' := by
      exact (i.base.tgt_mor py).trans ((congrArg i.base.ob pyt).trans qs.symm)
    refine (isFreeDegenerate_mapPoint_iff hA hB φ zy).2
      ⟨b, (gammaGround hB).base.comp (i.base.mor py) q' hc,
        (gammaGround hB).paths.isPath_comp hc (i.isPath_base hpy) hq', ?_, ?_⟩
    · exact ((gammaGround hB).base.src_comp _ _ hc).trans
        ((i.base.src_mor py).trans (congrArg i.base.ob pys))
    · exact ((gammaGround hB).base.tgt_comp _ _ hc).trans qt
  have hzy : SSet.π₀.mk zy = SSet.π₀.mk (totalPoint hA (y.pt (𝟙 _))) :=
    (π₀_totalPoint_groundFamily hA zy).symm.trans
      ((exists_path_family_iff hA _ _).1 ⟨py, hpy, pys, pyt⟩)
  obtain ⟨ω', a', b', _, _, η', ε', ht, h₂₃, h₁₂⟩ := hD h ω η ε hω e₂₃₄ y _ e₁₂ e₂₃ q hM
  refine ⟨ω', a', b', inferInstance, inferInstance, η', ε', ht, h₂₃, ?_⟩
  obtain ⟨t, ht'⟩ := hy
  exact ⟨t, (π₀_mapPoint_eq _ (h₁₂.trans hzy.symm)).trans ht'⟩

end HigherCat.GammaFibred
