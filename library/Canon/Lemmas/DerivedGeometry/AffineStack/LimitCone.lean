import Canon.Lemmas.DerivedGeometry.AffineStack.LimitConeValues
import Canon.Lemmas.DerivedGeometry.FlatDescent.LimitCone
import Canon.Lemmas.InfinityCat.ConeRestriction

/-!
# Diagrams of algebras with quasi-isomorphic cone of the elements are limit cones

A coherent diagram of semifree algebras on a category `Q` with an initial object adjoined, read on
an equivalent small category, is a limit cone if the cone of its elements at the initial object is
a quasi-isomorphism.

## Main results

* `DerivedGeometry.AlgebraLiftData.exists_lift`, `DerivedGeometry.isLimitCone_of_unitDiagram`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.ConeCylinder
  SimplicialCategory CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u + 1} Q]
  {P₀ : Type u} [Category.{u} P₀]

namespace AlgebraLiftData

open JoinLiftData (back transfer transfer_back)

variable {c : nerve (WithInitial Q) ⟶ DGAlgebra k} {u' : P₀ ⥤ Q} {n : ℕ}
  (S : AlgebraLiftData c u' n) (e' : Q ⥤ P₀) (h : e' ⋙ u' = 𝟭 Q)

include h in
/-- The objects at the last level are those of the diagram. -/
theorem obj_last_back (q : Q) :
    algebraAt c u' (.of (e'.obj q)) = S.obj (.of q, Fin.last (n + 1)) :=
  (S.obj_last (.of (e'.obj q))).symm.trans
    (congrArg (fun E : Q ⥤ Q => S.obj (.of (E.obj q), Fin.last (n + 1))) h)

variable (ψ : (unitDiagram c (WithInitial.map u')).PairScalars (cubeFace.{u} n) S.start.1.obj)
  {m : ℕ} (ρ : ComposableArrows Q m) {j : Level.{u} m} {d : SimplexCategoryᵒᵖ}

/-- The simplex of maps of compatible maps, between the objects of the join. -/
noncomputable def joinValue (j : Level.{u} m)
    (b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d)
    (t : (Chains (apex m) (aboveApex m j)).obj d) :
    (sHom (S.obj (.star, 0)) (S.obj (.of (ρ.obj j.down), Fin.last (n + 1)))).obj d :=
  sCast (C := (semifreeAlgebras k).Obj) rfl (S.obj_last_back e' h _) (S.coneExt (back e' ρ) ψ j b t)

/-- With the maps of the family on the corner the simplices there are those of the family. -/
theorem sigma_joinValue
    (hψ : ∀ i, ψ.cone (ModuleDiagram.subIndex i) = S.cornerScalars.cone i)
    {b : (Chains (cubeVertex n (⟨0⟩ : Level.{u} (n + 1))) (topVertex n)).obj d}
    (hb : b ∈ (levelCorner n).obj d) (t : (Chains (apex m) (aboveApex m j)).obj d) :
    (⟨_, _, S.joinValue e' h ψ ρ j b t⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
      ⟨_, _, cornerValue S.fam ρ j b hb t⟩ := by
  refine (mk_sCast _ _ _).trans ?_
  rw [S.coneExt_eq_cornerMap (back e' ρ) hb t ψ hψ]
  refine (mk_sCast _ _ _).trans ?_
  have key : ∀ {ρ₁ ρ₂ : ComposableArrows Q m}, ρ₁ = ρ₂ →
      (⟨_, _, cornerValue S.fam ρ₁ j b hb t⟩ :
        Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
          ⟨_, _, cornerValue S.fam ρ₂ j b hb t⟩ := by
    rintro ρ₁ _ rfl
    rfl
  exact key (transfer_back e' h ρ)

include h in
/-- If the cone of the elements is a quasi-isomorphism, the family extends over the join. -/
theorem exists_lift [Algebra ℚ k]
    (hΦ : IsQuasiIsoAtVertices (unitDiagram c (WithInitial.map u')).complex.apexConeMap) :
    ∃ G : CoherentNerve.Family (join Q (n + 1)) S.obj,
      ∀ (r : ℕ) (x : (join Q (n + 1)).obj (op ⦋r⦌))
        (hx : x.1 ∈ (punctured Q (n + 1)).obj (op ⦋r⦌)) i j d s,
          G.app x i j d s = S.fam.app ⟨x.1, hx, x.2⟩ i j d s := by
  obtain ⟨ψ, hψc, hψa⟩ := S.exists_maps_to_pairs hΦ
  obtain ⟨G, hG, -, -⟩ := exists_join_extension S.fam
    (fun d q => sCast rfl (S.obj_last .star).symm (S.apexExt ψ q))
    (fun θ q => (congrArg (sCast _ _) (S.apexExt_map ψ θ q)).trans (sCast_map _ _ θ _).symm)
    (fun d q hq => by
      apply eq_of_sigma_eq
      refine (mk_sCast _ _ _).trans ?_
      rw [S.apexExt_eq_faceMap (cubeFace_mem_of_isKnown hq) ψ hψa]
      refine (mk_sCast _ _ _).trans ?_
      rw [faceValue_of_isKnown S.fam _ hq])
    (fun e d q u h₁ h₂ he he' => by
      apply eq_of_sigma_eq
      refine (mk_sCast _ _ _).trans ?_
      rw [S.apexExt_eq_faceMap (cubeFace_comp_mem he he' q u) ψ hψa]
      refine (mk_sCast _ _ _).trans ?_
      rw [faceValue_comp S.fam q u h₁ h₂])
    (fun m ρ j _ b t => S.joinValue e' h ψ ρ j b t)
    (fun m ρ j {d d'} θ b t =>
      (congrArg (sCast _ _) (S.coneExt_map (back e' ρ) t ψ θ b)).trans (sCast_map _ _ θ _).symm)
    (fun l m g ρ j d b t => congrArg (sCast _ _) (S.coneExt_comap (back e' ρ) ψ g j b t))
    (fun m ρ i j d b t u => by
      apply eq_of_sigma_eq
      refine (mk_sCast _ _ _).trans ?_
      rw [coneExt_comp]
      refine sigma_sComp_congr (mk_sCast _ _ _).symm ((S.fam_baseChain (back e' ρ) u).symm.trans ?_)
      exact sigma_app_of_eq S.fam (x := ⟨_, baseChain_mem _⟩)
        (y := ⟨_, baseChain_mem _⟩) (congrArg (baseChain n) (transfer_back e' h ρ)) i j d u)
    (fun m ρ j d b t hk =>
      (S.sigma_joinValue e' h ψ ρ hψc (mem_levelCorner_of_isKnown hk) t).trans
        (sigma_cornerValue_of_isKnown S.fam _ t hk))
    (fun m ρ j e d q b t h₁ h₂ he he' =>
      (S.sigma_joinValue e' h ψ ρ hψc (comp_mem_levelCorner he he' q b) t).trans
        (sigma_cornerValue_comp S.fam t he he' q b))
    (fun m ρ j d q b t => by
      apply eq_of_sigma_eq
      refine (mk_sCast _ _ _).trans ?_
      rw [eq_edge_top b]
      refine (congrArg (fun p => (⟨_, _, p⟩ :
        Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
          (S.coneExt_last (back e' ρ) t ψ q)).trans ?_
      refine sigma_sComp_congr (mk_sCast _ _ _).symm ((S.fam_lastCone (back e' ρ) t).symm.trans ?_)
      exact sigma_app_of_eq S.fam (x := ⟨_, lastCone_mem _⟩)
        (y := ⟨_, lastCone_mem _⟩) (congrArg (lastCone n) (transfer_back e' h ρ)) _ _ d t)
  exact ⟨G, hG⟩

end AlgebraLiftData

/-- A diagram of semifree algebras whose cone of the elements at the initial object is a
quasi-isomorphism is a limit cone. -/
theorem isLimitCone_of_unitDiagram [Algebra ℚ k] (e' : Q ⥤ P₀) (u' : P₀ ⥤ Q)
    (h : e' ⋙ u' = 𝟭 Q) (c : nerve (WithInitial Q) ⟶ DGAlgebra k)
    (hΦ : IsQuasiIsoAtVertices (unitDiagram c (WithInitial.map u')).complex.apexConeMap) :
    IsLimitCone (stdSimplex.isTerminalObj₀.from (DGAlgebra k)) c := by
  classical
  intro n σ τ _ hlast
  let σ' : (joinFaces Q n : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj :=
    toJoinBoundary Q n ≫ σ
  let obj : WithInitial Q × Fin (n + 2) → (semifreeAlgebras k).Obj := fun p =>
    if hp : ComposableArrows.mk₀ p ∈ (joinFaces Q n).obj (op ⦋0⦌) then
      EnrichedFunctor.obj (σ'.app (op ⦋0⦌) ⟨_, hp⟩) ⟨⟨0⟩⟩
    else unitDiagram.algebra c (WithInitial.map u') .star
  have hobj : ∀ {r : ℕ} (x : (joinFaces Q n).obj (op ⦋r⦌)) (i : Level.{u} r),
      EnrichedFunctor.obj (σ'.app (op ⦋r⦌) x) ⟨i⟩ =
        obj ((x.1 : ComposableArrows _ r).obj i.down) := fun {r} x i => by
    have hmk : ((joinFaces Q n : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ i.down).op x).1 =
        ComposableArrows.mk₀ ((x.1 : ComposableArrows _ r).obj i.down) :=
      ComposableArrows.ext₀ rfl
    have hp : ComposableArrows.mk₀ ((x.1 : ComposableArrows _ r).obj i.down) ∈
        (joinFaces Q n).obj (op ⦋0⦌) :=
      hmk ▸ (joinFaces Q n).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ i.down).op x.2
    refine Eq.trans ?_ (dif_pos hp).symm
    refine ((congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
      (semifreeAlgebras k).Obj => S.obj ⟨⟨0⟩⟩) (NatTrans.naturality_apply σ'
        (SimplexCategory.const ⦋0⦌ ⦋r⦌ i.down).op x))).symm.trans ?_
    exact congrArg (fun y => EnrichedFunctor.obj (σ'.app (op ⦋0⦌) y) ⟨⟨0⟩⟩) (Subtype.ext hmk)
  let S : AlgebraLiftData c u' n :=
    { obj := obj
      fam := Family.ofMap σ' hobj
      fam_lastSlice := fun {r} y i j d s => by
        refine (mk_sCast _ _ _).trans ?_
        rw [← hlast]
        rfl }
  obtain ⟨G, hG⟩ := S.exists_lift e' h hΦ
  refine ⟨G.toMap, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  ext d x
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj e))
    (hG d.unop.len x.1 x.2 i.as j.as e s)).trans ?_
  exact mk_sCast _ _ _

end DerivedGeometry
