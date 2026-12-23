import Canon.Bridge.Proofs.HigherBord.Embedded.Exists
import Canon.Bridge.Proofs.HigherBord.FieldTheory.Equivalence
import Canon.Bridge.Proofs.HigherBord.Natural.Tuples
import Canon.Bridge.Proofs.HigherBord.Smoothing.Tuples
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.EdgeImage
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.GammaLevelsEdge

/-!
# Closed manifolds and bordisms as the homotopy category of bordisms in one direction

The equivalence of closed manifolds and bordisms with the homotopy category of bordisms over
topological simplices, read in the homotopy category of the symmetric monoidal Segal space that
they give, sends manifolds and bordisms to their embedded copies, because restriction keeps the
manifold and the midpoints. Hence every bordism category in one direction has `nCob` as homotopy
category.

## Main results

* `HigherBord.exists_isEquivalenceToEmbeddedCopies_tupleComparison`
* `HigherBord.exists_isBordismEquivalence`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace HigherBord

variable {k : ℕ}

/-- The restriction of a vertex of the tuples has its manifold and its midpoints. -/
theorem isRestrictedTo_toOfDim {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌) :
    IsRestrictedTo (n := 1 + k) ((tupleRestrict (1 + k) (1 + 0) 1 K).app (op ⦋0⦌) p) p := by
  refine ⟨rfl, ?_, ?_⟩
  · show (_ + _) / 2 = (_ + _) / 2
    rw [← stdToExt_vertex_zero]
    rfl
  · show (_ + _) / 2 = (_ + _) / 2
    rw [← stdToExt_vertex_zero]
    rfl

/-- A change of the indices of the intervals that keeps the first and the last one keeps the
manifold and the midpoints. -/
theorem IsRestrictedTo.reindex {n : ℕ} {a b : Fin 1 → ℕ}
    {x : Canon.Bordism.BordismFamilyOfDim n 1 1 a 0}
    {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌} (h : IsRestrictedTo x p)
    (g : ∀ i, Fin (b i + 1) →o Fin (a i + 1)) (h₀ : g 0 0 = 0)
    (h₁ : g 0 (Fin.last _) = Fin.last _) :
    IsRestrictedTo (x.reindex (a := ⦋0⦌) (b := ⦋0⦌) some g (𝟙 _)) p := by
  obtain ⟨hx, hc₀, hc₁⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← hx]
    refine Set.ext fun q ↦ ⟨fun ⟨_, β, hβ, hq⟩ ↦ ?_, fun hq ↦ ⟨fun i ↦ ?_, 0, rfl, ?_⟩⟩
    · obtain rfl : β = 0 := Option.some_injective _ hβ
      rwa [Canon.TopologicalSimplex.map_id] at hq
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      have := (x.isBordismFamily 0).mem_box q hq 0
      simpa [Canon.Bordism.IntervalGrid.reindex, Canon.Bordism.IntervalFamily.reindex,
        Canon.TopologicalSimplex.map_id, h₀, h₁] using this
    · rwa [Canon.TopologicalSimplex.map_id]
  · rw [← hc₀]
    simp [Canon.Bordism.BordismFamilyOfDim.reindex, Canon.Bordism.IntervalGrid.reindex,
      Canon.Bordism.IntervalFamily.reindex, Canon.TopologicalSimplex.map_id, h₀]
  · rw [← hc₁]
    simp [Canon.Bordism.BordismFamilyOfDim.reindex, Canon.Bordism.IntervalGrid.reindex,
      Canon.Bordism.IntervalFamily.reindex, Canon.TopologicalSimplex.map_id, h₁]

/-- A functorial change of the multi-index that keeps the first and the last interval keeps the
manifold and the midpoints. -/
theorem IsRestrictedTo.levelMap {n : ℕ} {L L' : (Fin 1 → SimplexCategory)ᵒᵖ} (u : L ⟶ L')
    {x : ((((Canon.PBordOfDim n 1).levels.obj (Canon.SegalGamma.mk 1)).obj L)) _⦋0⦌}
    {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    {p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌}
    (h : IsRestrictedTo (n := n) x p) (h₀ : (u.unop 0).toOrderHom 0 = 0)
    (h₁ : (u.unop 0).toOrderHom (Fin.last _) = Fin.last _) :
    IsRestrictedTo (n := n)
      ((((Canon.PBordOfDim n 1).levels.obj (Canon.SegalGamma.mk 1)).map u).app (op ⦋0⦌) x) p :=
  h.reindex _ h₀ h₁

/-- The image of a vertex of the tuples under a change of multi-index whose map of intervals is
onto is restricted to it. -/
theorem isRestrictedTo_levelMap_toOfDim {L : (Fin 1 → SimplexCategory)ᵒᵖ}
    {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌) (u : K ⟶ L)
    (hu : Function.Surjective (u.unop 0).toOrderHom) :
    IsRestrictedTo (n := 1 + k)
      ((((Canon.PBordOfDim (1 + k) 1).levels.obj (Canon.SegalGamma.mk 1)).map u).app (op ⦋0⦌)
        ((tupleRestrict (1 + k) (1 + 0) 1 K).app (op ⦋0⦌) p)) p :=
  (isRestrictedTo_toOfDim (k := k) p).levelMap u (apply_zero_and_apply_last_of_surjective _ hu).1
    (apply_zero_and_apply_last_of_surjective _ hu).2

/-- The image of an object of the bordisms is restricted to it. -/
theorem isRestrictedTo_objZero (x : (LoopedBord k 0).Obj) :
    IsRestrictedTo (n := 1 + k)
      (((toOtherSlice (Canon.PBordOfDim (1 + k) 1) 1).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((ofGammaSpace (Canon.PBordOfDim (1 + k) 1)).obj (1 : ℕ)).objZero
          (NUpleSimplicialSpace.objMap ((tupleComparison (1 + k) (1 + 0)).app (1 : ℕ)) x)))
      (LoopedBord.objCell x) := by
  rw [show (toOtherSlice (Canon.PBordOfDim (1 + k) 1) 1).app (op ⦋0⦌) = _ from
    toFirstDirection_app _ _]
  exact (isRestrictedTo_levelMap_toOfDim (k := k) x
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
      fun _ ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).levelMap _
    (apply_zero_and_apply_last_of_surjective _ (surjective_eqToHom _)).1
    (apply_zero_and_apply_last_of_surjective _ (surjective_eqToHom _)).2

/-- The image of an arrow of the bordisms is restricted to it. -/
theorem isRestrictedTo_arrow (a : ((LoopedBord k 0).zeroSlice _⦋1⦌) _⦋0⦌) :
    IsRestrictedTo (n := 1 + k)
      (((toOtherSlice (Canon.PBordOfDim (1 + k) 1) 1).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((tupleComparison (1 + k) (1 + 0)).app (1 : ℕ)).app
          (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) a))
      (LoopedBord.arrowCell a) := by
  rw [show (toOtherSlice (Canon.PBordOfDim (1 + k) 1) 1).app (op ⦋1⦌) = _ from
    toFirstDirection_app _ _]
  exact isRestrictedTo_levelMap_toOfDim (k := k) a _ (surjective_eqToHom _)

/-- Bordisms in one direction over topological simplices form a symmetric monoidal model, whose
homotopy category closed manifolds and bordisms are, compatibly with embedded copies. -/
theorem exists_isEquivalenceToEmbeddedCopies_tupleComparison
    (hA : (Canon.PBordOfDim (1 + k) 1).IsSymmetricMonoidalNFoldSegalSpace)
    {y : ((ofGammaSpace (Canon.PBordOfDim (1 + k) (1 + 0))).obj (0 : ℕ)).Obj}
    (hy : (((tupleComparison (1 + k) (1 + 0)).app (0 : ℕ)).app
      (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌) (PBordGamma.empty (1 + k) (1 + 0) 0) = y) :
    ∃ F, IsEquivalenceToEmbeddedCopies k (tupleComparison (1 + k) (1 + 0)) hy F := by
  obtain ⟨F, hF, ⟨hFb⟩, η, hηφ, hη⟩ :=
    exists_equivalence_of_isEmbedded (k := k) (Nat.add_comm 1 k) hA
  let T := toOtherHo hA 1
  let U := T.asEquivalence.unitIso
  have hTi : T.inv.IsEquivalence := Functor.isEquivalence_inv T
  refine ⟨F ⋙ T.inv, ?_,
    ⟨fun M x j h ↦ T.inv.mapIso (η M _ j ⟨_, _, isRestrictedTo_objZero x, h⟩) ≪≫
        (U.app (HigherCat.hoCat.mk
          (NUpleSimplicialSpace.objMap ((tupleComparison (1 + k) (1 + 0)).app (1 : ℕ)) x))).symm,
    ?_⟩⟩
  rotate_left
  · intro M N f x x' a hs ht j j' hM hN hf
    by_cases he : PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) 0 =
        PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) (Fin.last _)
    · obtain ⟨rfl, hx⟩ := LoopedBord.exists_eq_eqToHom_of_midpoint_eq hs ht he
      obtain ⟨-, φ, hj, rfl⟩ := hf.2 he
      rw [hx]
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
      exact (Category.assoc _ _ _).symm.trans (congrArg (fun g ↦ CategoryStruct.comp g _)
        ((T.inv.map_comp _ _).symm.trans (congrArg T.inv.map (hηφ M N φ _ j j' _ _ hj))))
    obtain ⟨W, J, hW, rfl, rfl, rfl⟩ := hf.1 he
    obtain ⟨hs', ht', hf⟩ := HigherCat.hoCat.exists_map_homOfEdge_eq
      ((tupleComparison (1 + k) (1 + 0)).app (1 : ℕ)) a hs ht
    obtain ⟨pT, qT, hT⟩ := exists_eqToHom_conj (toOtherHo_map_homOfEdge hA _ hs' ht')
      (exists_imageEdge_eq (hA.isSegalSpace_segalSpaces (Canon.SegalGamma.mk 1))
        (toOtherSlice (Canon.PBordOfDim (1 + k) 1) 1)
        (G := (Canon.GammaSpace.segalSpacesMap (𝟙 (Canon.PBordOfDim (1 + k) 1))).app
          (Canon.SegalGamma.mk 1)) rfl
        ((((tupleComparison (1 + k) (1 + 0)).app (1 : ℕ)).app
          (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) a))
    have e₀ := congrArg Canon.SimplicialSpace.HomotopyCategory.pt pT
    have e₁ := congrArg Canon.SimplicialSpace.HomotopyCategory.pt qT
    let Φ : ((((Canon.PBordOfDim (1 + k) 1).segalSpaces.obj (Canon.SegalGamma.mk 1)) _⦋0⦌) _⦋0⦌) →
        (Canon.PBordOfDim (1 + k) 1).HomotopyCategory hA := fun z ↦ ⟨z⟩
    let v := ((toOtherSlice (Canon.PBordOfDim (1 + k) 1) 1).app (op ⦋1⦌)).app (op ⦋0⦌)
      ((((tupleComparison (1 + k) (1 + 0)).app (1 : ℕ)).app
        (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) a)
    let v₀ := (((Canon.PBordOfDim (1 + k) 1).segalSpaces.obj (Canon.SegalGamma.mk 1)).vertexMap
      ⦋1⦌ 0).app (op ⦋0⦌) v
    let v₁ := (((Canon.PBordOfDim (1 + k) 1).segalSpaces.obj (Canon.SegalGamma.mk 1)).vertexMap
      ⦋1⦌ 1).app (op ⦋0⦌) v
    have h₀ : ∃ (K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ),
        ∃ p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌,
        IsRestrictedTo (n := 1 + k) v₀ p ∧
        PBordGamma.IsEmbeddedClosedManifold p M (J ∘ W.inEnd) :=
      ⟨op (NUpleSimplicialSpace.loopIndex 0 (zeroIndex 1)), LoopedBord.objCell x,
        (show _ = v₀ from e₀) ▸ isRestrictedTo_objZero x, hM⟩
    have h₁ : ∃ (K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ),
        ∃ p : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌,
        IsRestrictedTo (n := 1 + k) v₁ p ∧
        PBordGamma.IsEmbeddedClosedManifold p N (J ∘ W.outEnd) :=
      ⟨op (NUpleSimplicialSpace.loopIndex 0 (zeroIndex 1)), LoopedBord.objCell x',
        (show _ = v₁ from e₁.symm) ▸ isRestrictedTo_objZero x', hN⟩
    have c₀ := iso_hom_eq_of_eq Φ (fun z hz ↦ η M z (J ∘ W.inEnd) hz) (show _ = v₀ from e₀)
      ⟨_, _, isRestrictedTo_objZero x, hM⟩ h₀
    have c₁ := iso_hom_eq_of_eq Φ (fun z hz ↦ η N z (J ∘ W.outEnd) hz) (show _ = v₁ from e₁.symm)
      ⟨_, _, isRestrictedTo_objZero x', hN⟩ h₁
    exact (map_comp_map_comp_inv_app U (F.map (Unoriented.BordismB.Hom.mk W)) _ _ _ pT qT _
      (hη M N W v J (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) (LoopedBord.arrowCell a) h₀ h₁
        (isRestrictedTo_arrow a) hW) hT _ _ c₀ c₁).trans
      (congrArg (_ ≫ ·) hf.symm)
  · refine ⟨(isSymmetricMonoidal_ofGammaSpace hA).loopGamma y,
      @Functor.isEquivalence_trans _ _ _ _ _ _ F T.inv hF hTi, ?_⟩
    have h :=
      hoSymmMonoidal_nonempty_comparisons ((isSymmetricMonoidal_ofGammaSpace hA).loopGamma y)
    let _ : MonoidalCategory
        (HigherCat.hoCat ((ofGammaSpace (Canon.PBordOfDim (1 + k) 1)).obj (1 : ℕ))) :=
      (hoSymmMonoidal ((isSymmetricMonoidal_ofGammaSpace hA).loopGamma y)).1
    let _ : SymmetricCategory
        (HigherCat.hoCat ((ofGammaSpace (Canon.PBordOfDim (1 + k) 1)).obj (1 : ℕ))) :=
      (hoSymmMonoidal ((isSymmetricMonoidal_ofGammaSpace hA).loopGamma y)).2
    exact @nonempty_braided_comp (Unoriented.BordismB.ClosedManifold k) _ _ _
      ((Canon.PBordOfDim (1 + k) 1).HomotopyCategory hA) _ _ _
      (HigherCat.hoCat ((ofGammaSpace (Canon.PBordOfDim (1 + k) 1)).obj (1 : ℕ))) _ _ _ F T.inv
      ⟨hFb⟩ (nonempty_braided_toOtherHo_inv hA h)

/-- Every object of the bordisms in one direction has a closed manifold embedded as its fibre
over the midpoint. -/
theorem exists_isEmbeddedClosedManifold_objCell (x : (LoopedBord k 0).Obj) :
    ∃ (M : Unoriented.BordismB.ClosedManifold k) (j : M.carrier → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M j :=
  (isRestrictedTo_objZero x).exists_isEmbeddedClosedManifold (Nat.add_comm 1 k)

/-- Every arrow of the bordisms in one direction between distinct midpoints has a slab, with any
embeddings of its ends. -/
theorem exists_isEmbeddedBordism_arrowCell {x x' : (LoopedBord k 0).Obj}
    {a : ((LoopedBord k 0).zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource _ a = NUpleSimplicialSpace.objZero _ x)
    (ht : edgeTarget _ a = NUpleSimplicialSpace.objZero _ x')
    (hne : PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) 0 ≠
      PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) (Fin.last _))
    {M N : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + 0) 0}
    {j' : N.carrier → TotalInf (1 + 0) 0}
    (hj : PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M j)
    (hj' : PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x') N j') :
    ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedBordism (LoopedBord.arrowCell a) (Fin.addNat 0 0)
          (PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) 0)
          (PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 0) (Fin.last _)) W J ∧
        J ∘ W.inEnd = j ∧ J ∘ W.outEnd = j' := by
  obtain ⟨hs', ht', -⟩ := HigherCat.hoCat.exists_map_homOfEdge_eq
    ((tupleComparison (1 + k) (1 + 0)).app (1 : ℕ)) a hs ht
  let τ := toOtherSlice (Canon.PBordOfDim (1 + k) 1) 1
  have hv : ∀ (i : Fin 2) z,
      ((((Canon.PBordOfDim (1 + k) 1).segalSpaces.obj (Canon.SegalGamma.mk 1)).vertexMap
        ⦋1⦌ i).app (op ⦋0⦌) ((τ.app (op ⦋1⦌)).app (op ⦋0⦌) z)) =
      (τ.app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((ofGammaSpace (Canon.PBordOfDim (1 + k) 1)).obj (1 : ℕ)).zeroSlice.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) z) := fun i z ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (τ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) (op ⦋0⦌)) z).symm
  refine (isRestrictedTo_arrow a).exists_isEmbeddedBordism (Nat.add_comm 1 k) ?_ hj ?_ hj' hne
  · exact ((hv 0 _).trans (congrArg ((τ.app (op ⦋0⦌)).app (op ⦋0⦌)) hs')).symm ▸
      isRestrictedTo_objZero x
  · exact ((hv 1 _).trans (congrArg ((τ.app (op ⦋0⦌)).app (op ⦋0⦌)) ht')).symm ▸
      isRestrictedTo_objZero x'

/-- Closed manifolds and bordisms are, as a symmetric monoidal category and by an inverse of reading
off fibres and slabs, the homotopy category of every bordism category in one direction. -/
theorem exists_isBordismEquivalence (A : BordGamma (1 + k) (1 + 0))
    {a : (A.obj.obj (0 : ℕ)).Obj}
    (ha : ((A.incl.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
      (PBordGamma.empty (1 + k) (1 + 0) 0) = a) :
    ∃ E : Unoriented.BordismB.ClosedManifold k ⥤
        HigherCat.hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)),
      IsBordismEquivalence A ha E := by
  have hA : (Canon.PBordOfDim (1 + k) 1).IsSymmetricMonoidalNFoldSegalSpace := by
    rw [Nat.add_comm 1 k]
    exact Canon.isSymmetricMonoidalNFoldSegalSpace_pBordOfDim k 1
  obtain ⟨F₀, hF₀⟩ := exists_isEquivalenceToEmbeddedCopies_tupleComparison hA
    (k := k) (y := (((tupleComparison (1 + k) (1 + 0)).app (0 : ℕ)).app
      (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌) (PBordGamma.empty (1 + k) (1 + 0) 0)) rfl
  have hF := hF₀.factorsThroughFibres exists_isEmbeddedClosedManifold_objCell
    fun _ _ _ hs ht hne _ _ _ _ hj hj' ↦ exists_isEmbeddedBordism_arrowCell hs ht hne hj hj'
  exact exists_isBordismEquivalence_of_model (tupleComparison (1 + k) (1 + 0))
    (isWeakEquivalence_tupleComparison fun m j ↦ hasSmoothing (1 + k) (1 + 0) m j)
    (isSymmetricMonoidal_ofGammaSpace hA) rfl F₀ hF₀ hF A ha

end HigherBord
