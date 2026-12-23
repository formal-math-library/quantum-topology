import Canon.AlgebraicTopology.Quasicategory.Monoidal.DeltaPow.Bimodule
import Canon.Models.RelativeFunctorSpaceOfHom
import Canon.Models.DiagonalNotCocartesian

universe u

namespace SSet.DeltaPowBimoduleSanity

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed RelativeFunctorSpaceOfHom

/-- The test category `C = Δᵒᵖ_{/[1]} × N(Δ^{n,op})`; it is not terminal over `N(Δ^{n+1,op})`. -/
abbrev patternC (n : ℕ) : SSet.{u} :=
  nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ) ⊗ nerveDeltaPowOp.{u} n

/-- The structure map `C ⟶ N(Δ^{n+1,op})`, `(x, I) ↦ (π(x), I)` through the join. -/
noncomputable def patternP (n : ℕ) : patternC.{u} n ⟶ nerveDeltaPowOp.{u} (n + 1) :=
  (bimodulePatternProj ▷ nerveDeltaPowOp.{u} n) ≫ nerveDeltaPowOpJoin n

/-- The join is an isomorphism. -/
instance isIso_nerveDeltaPowOpJoin (n : ℕ) : IsIso (nerveDeltaPowOpJoin.{u} n) :=
  inferInstanceAs (IsIso (nerveDeltaPowOpSplitIso.{u} n).inv)

/-- Every edge of the test category is coCartesian over `N(Δ^{n+1,op})`. -/
theorem isCocartesianEdge_patternP {n : ℕ} (e : (patternC.{u} n) _⦋1⦌) :
    IsCocartesianEdge (patternP n) e :=
  (isCocartesianEdge_comp_iso _ _ e).2
    (isCocartesianEdge_whiskerRight _ _ e (isCocartesianEdge_bimodulePatternProj _))

/-- The vertex `[0]` of `N(Δᵒᵖ)`. -/
abbrev deltaOpVertexZero : deltaOpNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋0⦌))

/-- The two end inclusions differ. -/
theorem bimoduleEndpoint_zero_ne_one : bimoduleEndpoint.{u} 0 ≠ bimoduleEndpoint 1 := by
  intro h
  have h' := congrArg (fun F : deltaOpNerve.{u} ⟶ _ =>
    ((AsSmall.down.obj ((F.app _ deltaOpVertexZero).obj 0)).unop.hom.toOrderHom 0 : Fin 2)) h
  change (0 : Fin 2) = 1 at h'
  exact absurd h' (by decide)

/-- The functor of `A_ε`: `(I_0, I') ↦ (ε-end of I_0, I')`. -/
noncomputable def endF (n : ℕ) (ε : Fin 2) : nerveDeltaPowOp.{u} (n + 1) ⟶ patternC.{u} n :=
  nerveDeltaPowOpSplit n ≫ (bimoduleEndpoint ε ▷ nerveDeltaPowOp.{u} n)

/-- `A_ε` is a section of `C ⟶ N(Δ^{n+1,op})`. -/
theorem endF_comp (n : ℕ) (ε : Fin 2) : endF.{u} n ε ≫ patternP n = 𝟙 _ := by
  rw [endF, patternP, Category.assoc, ← comp_whiskerRight_assoc, bimoduleEndpoint_comp_proj,
    MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact (nerveDeltaPowOpSplitIso.{u} n).hom_inv_id

/-- `A_ε` carries inert edges to inert edges: it is a `Δ^{n+1,op}`-algebra in `C`. The inert clause
is checked: the image of an inert edge lies over that same (inert) edge. -/
theorem endF_mem (n : ℕ) (ε : Fin 2) :
    relativeFunctorSpace.ofHom (endF.{u} n ε) (endF_comp n ε) ∈
      (deltaPowOperadAlgebras (𝟙 (nerveDeltaPowOp.{u} (n + 1))) (patternP n)).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex (relativeFunctorSpace.ofHom (endF.{u} n ε) (endF_comp n ε)) ≤
      deltaPowOperadAlgebras (𝟙 (nerveDeltaPowOp.{u} (n + 1))) (patternP n) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    intro e he
    rw [toHom_ofHom]
    refine ⟨?_, isCocartesianEdge_patternP _⟩
    have h : (patternP n).app _ ((endF.{u} n ε).app _ e) = e :=
      congrArg (fun φ => φ.app (op ⦋1⦌) e) (endF_comp.{u} n ε)
    change IsInertDeltaPowOpEdge ((patternP n).app _ ((endF.{u} n ε).app _ e))
    rw [h]
    exact he.1
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- The algebra `A_ε` as a vertex of `Alg^{n+1}_{Δ^{n+1,op}}(C)`. -/
noncomputable def endAlg (n : ℕ) (ε : Fin 2) :
    (deltaPowOperadAlgebras (𝟙 (nerveDeltaPowOp.{u} (n + 1))) (patternP n) : SSet.{u}) _⦋0⦌ :=
  ⟨_, endF_mem n ε⟩

/-- The functor of `A_ε` at `I` is the `ε`-end inclusion in the first factor. -/
theorem endF_at_fst (n : ℕ) (ε : Fin 2) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    lift (𝟙 _) (const I) ≫ nerveDeltaPowOpJoin n ≫ endF n ε ≫ fst _ _ = bimoduleEndpoint ε := by
  have hjs : nerveDeltaPowOpJoin.{u} n ≫ nerveDeltaPowOpSplit n = 𝟙 _ :=
    (nerveDeltaPowOpSplitIso.{u} n).inv_hom_id
  simp only [endF, Category.assoc, whiskerRight_fst, reassoc_of% hjs, lift_fst_assoc,
    Category.id_comp]

/-- Corollary 5.45 at `C = Δᵒᵖ_{/[1]} × N(Δ^{n,op})`: the sections of `Assoc^⊗(C)` of the two
algebras differ at every vertex `I` (their associative algebras at `I` are the two different end
inclusions). A section that did not depend on the algebra fails this. -/
theorem deltaPowAlgebraSection_endAlg_ne (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    (deltaPowAlgebraSection (patternP n) (endAlg n 0)).app _ I ≠
      (deltaPowAlgebraSection (patternP n) (endAlg n 1)).app _ I := by
  intro h
  have h0 : (deltaPowAlgebraSectionTotal (patternP n) (relativeFunctorSpace.toHom (endAlg n 0).1)
      (relativeFunctorSpace.toHom_comp_proj _)).app _ I =
      (deltaPowAlgebraSectionTotal (patternP n) (relativeFunctorSpace.toHom (endAlg n 1).1)
        (relativeFunctorSpace.toHom_comp_proj _)).app _ I :=
    congrArg Subtype.val h
  have h1 := congrArg (fun x => homOfVertex ((pullback.fst ((ihom deltaOpNerve.{u}).map
    (patternP.{u} n)) (algInternalHomBase (𝟙 deltaOpNerve.{u}) n)).app _ x)) h0
  simp only [homOfVertex_deltaPowAlgebraSectionTotal] at h1
  have h2 := congrArg (· ≫ fst _ _) h1
  simp only [endAlg, toHom_ofHom, Category.assoc, endF_at_fst] at h2
  exact bimoduleEndpoint_zero_ne_one h2

/-- The vertex `([1])` of `N(Δ^{1,op})`. -/
abbrev vertexOne : (nerveDeltaPowOp.{u} 1) _⦋0⦌ := nerveDeltaPowOp.vertex (fun _ => 1)

/-- The named instance `n = 1`, `I = ([1])`: the sections of `A_0` and `A_1` differ there, and both
lie over `I` (`SSet.deltaPowAlgebraSection_proj`). -/
example : (deltaPowAlgebraSection (patternP 1) (endAlg 1 0)).app _ vertexOne.{u} ≠
      (deltaPowAlgebraSection (patternP 1) (endAlg 1 1)).app _ vertexOne.{u} ∧
    (algInternalHomProj (𝟙 deltaOpNerve.{u}) (patternP 1)).app _
      ((deltaPowAlgebraSection (patternP 1) (endAlg 1 0)).app _ vertexOne.{u}) = vertexOne :=
  ⟨deltaPowAlgebraSection_endAlg_ne 1 _,
    congrArg (fun φ => φ.app (op ⦋0⦌) vertexOne.{u})
      (deltaPowAlgebraSection_proj (patternP 1) (endAlg 1 0))⟩

/-- The functor of the identity bimodule at `I`: `Δᵒᵖ_{/[1]} ⟶ C`, `x ↦ (x, I)`. -/
noncomputable def idBimodF (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ) ⟶ patternC.{u} n :=
  lift (𝟙 _) (const I)

/-- `x ↦ (x, I)` on `Δᵒᵖ_{/[1]} × Δ[0]` is the whiskering by the vertex `I`. -/
theorem fst_idBimodF (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    fst _ Δ[0] ≫ idBimodF n I =
      nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ) ◁ yonedaEquiv.symm I := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [idBimodF]
  · simp [idBimodF, yonedaEquiv_symm_zero]

/-- `x ↦ (x, I)` lies over `SSet.algInternalHomBase` at `I`. -/
theorem idBimodF_base (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    curry (fst _ Δ[0] ≫ idBimodF n I) ≫
        (ihom (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ))).map (patternP n) =
      yonedaEquiv.symm I ≫ algInternalHomBase bimodulePatternProj.{u} n := by
  rw [← curry_natural_right, algInternalHomBase, ← curry_natural_left, fst_idBimodF, patternP]

/-- The vertex of the total space named by `x ↦ (x, I)`. -/
noncomputable def idBimodPt (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    (algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst _ Δ[0] ≫ idBimodF n I)) (yonedaEquiv.symm I)
    (idBimodF_base n I))

/-- The vertex `idBimodPt n I` names the functor `x ↦ (x, I)`. -/
theorem homOfVertex_idBimodPt (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    homOfVertex ((pullback.fst
      ((ihom (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ))).map (patternP.{u} n))
      (algInternalHomBase bimodulePatternProj.{u} n)).app _ (idBimodPt n I)) = idBimodF n I := by
  have hv : (pullback.fst
      ((ihom (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ))).map (patternP.{u} n))
      (algInternalHomBase bimodulePatternProj.{u} n)).app _ (idBimodPt n I) =
        yonedaEquiv (curry (fst _ Δ[0] ≫ idBimodF n I)) := by
    unfold idBimodPt
    erw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  rw [homOfVertex, hv, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Definition 5.43 at `C = Δᵒᵖ_{/[1]} × N(Δ^{n,op})`: the identity bimodule at `I` lies in
`Bimod^⊗(C)`; the inert clause is checked (an inert edge `x → y` goes to `(x, I) → (y, I)`, over
an inert edge of `N(Δ^{n+1,op})`). -/
theorem idBimodPt_mem (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    idBimodPt n I ∈ (tensorBimodules (patternP.{u} n)).obj (op ⦋0⦌) := by
  rw [tensorBimodules, mem_algInternalHom_iff]
  intro e he
  rw [homOfVertex_idBimodPt]
  refine ⟨?_, isCocartesianEdge_patternP _⟩
  exact (isInertDeltaPowOpEdge_iff_head_tail _).2 ⟨he.1, isInertDeltaPowOpEdge_const I e⟩

/-- The identity bimodule at `I` as a vertex of `Bimod^⊗(C)`. -/
noncomputable def idBimod (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    (tensorBimodules (patternP.{u} n) : SSet.{u}) _⦋0⦌ :=
  ⟨idBimodPt n I, idBimodPt_mem n I⟩

/-- The functor of the `ε`-th component of `Π` at the identity bimodule at `I`. -/
theorem homOfVertex_restrict (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) (ε : Fin 2) :
    homOfVertex ((pullback.fst ((ihom deltaOpNerve.{u}).map (patternP.{u} n))
      (algInternalHomBase (𝟙 deltaOpNerve.{u}) n)).app _
        ((algInternalHomPrecomp (bimoduleEndpoint ε) (bimoduleEndpoint_comp_proj ε)
          (isPlanarInertEdge_bimoduleEndpoint ε) (patternP n)).app _ (idBimod n I)).1) =
      bimoduleEndpoint ε ≫ idBimodF n I := by
  have h : ((algInternalHomPrecomp (bimoduleEndpoint ε) (bimoduleEndpoint_comp_proj ε)
      (isPlanarInertEdge_bimoduleEndpoint ε) (patternP.{u} n)).app _ (idBimod n I)).1 =
        (algInternalHomTotalPrecomp (bimoduleEndpoint ε) (bimoduleEndpoint_comp_proj ε)
          (patternP n)).app _ (idBimodPt n I) := rfl
  rw [h, homOfVertex_algInternalHomTotalPrecomp, homOfVertex_idBimodPt]

/-- The two components of `Π` at the identity bimodule at `I` are the functors of the two ends
`x ↦ (ε-end of x, I)`, and they differ: `Π` restricts along both end inclusions, in order. A `Π`
that used one end twice fails this. -/
theorem tensorBimodulesRestrict_idBimod (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    ((tensorBimodulesRestrict (patternP.{u} n) ≫ pullback.fst _ _).app _ (idBimod n I) =
        (algInternalHomPrecomp (bimoduleEndpoint 0) (bimoduleEndpoint_comp_proj 0)
          (isPlanarInertEdge_bimoduleEndpoint 0) (patternP n)).app _ (idBimod n I)) ∧
      ((tensorBimodulesRestrict (patternP.{u} n) ≫ pullback.snd _ _).app _ (idBimod n I) =
        (algInternalHomPrecomp (bimoduleEndpoint 1) (bimoduleEndpoint_comp_proj 1)
          (isPlanarInertEdge_bimoduleEndpoint 1) (patternP n)).app _ (idBimod n I)) ∧
      bimoduleEndpoint 0 ≫ idBimodF n I ≠ bimoduleEndpoint 1 ≫ idBimodF n I := by
  refine ⟨by rw [tensorBimodulesRestrict, pullback.lift_fst],
    by rw [tensorBimodulesRestrict, pullback.lift_snd], fun h => ?_⟩
  have h2 := congrArg (· ≫ fst _ _) h
  simp only [idBimodF, Category.assoc, lift_fst, Category.comp_id] at h2
  exact bimoduleEndpoint_zero_ne_one h2

/-- The named instance `n = 1`, `I = ([1])`: the functors of the two ends of `Π` at the identity
bimodule differ. -/
example : homOfVertex ((pullback.fst ((ihom deltaOpNerve.{u}).map (patternP.{u} 1))
      (algInternalHomBase (𝟙 deltaOpNerve.{u}) 1)).app _
        ((algInternalHomPrecomp (bimoduleEndpoint 0) (bimoduleEndpoint_comp_proj 0)
          (isPlanarInertEdge_bimoduleEndpoint 0) (patternP 1)).app _ (idBimod 1 vertexOne)).1) ≠
    homOfVertex ((pullback.fst ((ihom deltaOpNerve.{u}).map (patternP.{u} 1))
      (algInternalHomBase (𝟙 deltaOpNerve.{u}) 1)).app _
        ((algInternalHomPrecomp (bimoduleEndpoint 1) (bimoduleEndpoint_comp_proj 1)
          (isPlanarInertEdge_bimoduleEndpoint 1) (patternP 1)).app _ (idBimod 1 vertexOne)).1) := by
  rw [homOfVertex_restrict, homOfVertex_restrict]
  exact (tensorBimodulesRestrict_idBimod 1 vertexOne).2.2

/-- On `N(Δᵒᵖ) × Δ[0]`, the `ε`-end of the identity bimodule at `I` is the functor of `A_ε`
at `I`. -/
theorem endpoint_idBimodF (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) (ε : Fin 2) :
    (bimoduleEndpoint ε ▷ Δ[0]) ≫ fst _ Δ[0] ≫ idBimodF n I =
      (deltaOpNerve.{u} ◁ yonedaEquiv.symm I) ≫ nerveDeltaPowOpJoin n ≫ endF n ε := by
  have hjs : nerveDeltaPowOpJoin.{u} n ≫ nerveDeltaPowOpSplit n = 𝟙 _ :=
    (nerveDeltaPowOpSplitIso.{u} n).inv_hom_id
  apply CartesianMonoidalCategory.hom_ext
  · simp [idBimodF, endF, reassoc_of% hjs]
  · simp [idBimodF, endF, reassoc_of% hjs, yonedaEquiv_symm_zero]

/-- On the space of all maps: the `ε`-end of the identity bimodule at `I` is the section of `A_ε`
at `I`. -/
theorem idBimodPt_precomp (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) (ε : Fin 2) :
    yonedaEquiv.symm (idBimodPt n I) ≫ algInternalHomTotalPrecomp (bimoduleEndpoint ε)
        (bimoduleEndpoint_comp_proj ε) (patternP.{u} n) =
      yonedaEquiv.symm I ≫ deltaPowAlgebraSectionTotal (patternP n)
        (relativeFunctorSpace.toHom (endAlg n ε).1) (relativeFunctorSpace.toHom_comp_proj _) := by
  have k5 : (yonedaEquiv.symm (idBimodPt n I) :
      Δ[0] ⟶ algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n)) =
        pullback.lift (curry (fst _ Δ[0] ≫ idBimodF n I)) (yonedaEquiv.symm I)
          (idBimodF_base n I) :=
    Equiv.symm_apply_apply _ _
  have k6 : (yonedaEquiv.symm (idBimodPt n I) :
      Δ[0] ⟶ algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n)) ≫ (pullback.fst
        ((ihom (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ))).map (patternP.{u} n))
        (algInternalHomBase bimodulePatternProj.{u} n) :
          algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n) ⟶ _) =
        curry (fst _ Δ[0] ≫ idBimodF n I) :=
    (congrArg (· ≫ _) k5).trans (pullback.lift_fst _ _ _)
  have k7 : (yonedaEquiv.symm (idBimodPt n I) :
      Δ[0] ⟶ algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n)) ≫ (pullback.snd
        ((ihom (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ))).map (patternP.{u} n))
        (algInternalHomBase bimodulePatternProj.{u} n) :
          algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n) ⟶ _) =
        yonedaEquiv.symm I :=
    (congrArg (· ≫ _) k5).trans (pullback.lift_snd _ _ _)
  have k1 : algInternalHomTotalPrecomp (bimoduleEndpoint ε) (bimoduleEndpoint_comp_proj ε)
      (patternP.{u} n) ≫ (pullback.fst ((ihom deltaOpNerve.{u}).map (patternP.{u} n))
        (algInternalHomBase (𝟙 deltaOpNerve.{u}) n) :
          algInternalHomTotal (𝟙 deltaOpNerve.{u}) (patternP.{u} n) ⟶ _) =
      (pullback.fst
        ((ihom (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ))).map (patternP.{u} n))
        (algInternalHomBase bimodulePatternProj.{u} n) :
          algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n) ⟶ _) ≫
        (pre (bimoduleEndpoint ε)).app (patternC.{u} n) :=
    pullback.lift_fst _ _ _
  have k3 : deltaPowAlgebraSectionTotal (patternP.{u} n)
      (relativeFunctorSpace.toHom (endAlg n ε).1) (relativeFunctorSpace.toHom_comp_proj _) ≫
        (pullback.fst ((ihom deltaOpNerve.{u}).map (patternP.{u} n))
          (algInternalHomBase (𝟙 deltaOpNerve.{u}) n) :
            algInternalHomTotal (𝟙 deltaOpNerve.{u}) (patternP.{u} n) ⟶ _) =
      curry (nerveDeltaPowOpJoin n ≫ relativeFunctorSpace.toHom (endAlg n ε).1) :=
    pullback.lift_fst _ _ _
  have k4 : deltaPowAlgebraSectionTotal (patternP.{u} n)
      (relativeFunctorSpace.toHom (endAlg n ε).1) (relativeFunctorSpace.toHom_comp_proj _) ≫
        (pullback.snd ((ihom deltaOpNerve.{u}).map (patternP.{u} n))
          (algInternalHomBase (𝟙 deltaOpNerve.{u}) n) :
            algInternalHomTotal (𝟙 deltaOpNerve.{u}) (patternP.{u} n) ⟶ _) = 𝟙 _ :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · calc _ = yonedaEquiv.symm (idBimodPt n I) ≫ (pullback.fst
            ((ihom (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ))).map (patternP.{u} n))
            (algInternalHomBase bimodulePatternProj.{u} n) :
              algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n) ⟶ _) ≫
            (pre (bimoduleEndpoint ε)).app (patternC.{u} n) :=
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) k1)
      _ = curry (fst _ Δ[0] ≫ idBimodF n I) ≫ (pre (bimoduleEndpoint ε)).app (patternC.{u} n) :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (pre (bimoduleEndpoint ε)).app (patternC.{u} n)) k6)
      _ = yonedaEquiv.symm I ≫
            curry (nerveDeltaPowOpJoin n ≫ relativeFunctorSpace.toHom (endAlg n ε).1) := by
          rw [curry_pre_app, ← curry_natural_left, endpoint_idBimodF, endAlg, toHom_ofHom]
      _ = _ := ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) k3)).symm
  · calc _ = yonedaEquiv.symm (idBimodPt n I) ≫ (pullback.snd
            ((ihom (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ))).map (patternP.{u} n))
            (algInternalHomBase bimodulePatternProj.{u} n) :
              algInternalHomTotal bimodulePatternProj.{u} (patternP.{u} n) ⟶ _) :=
          (Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (algInternalHomTotalPrecomp_snd _ _ _))
      _ = yonedaEquiv.symm I ≫ 𝟙 _ := k7.trans (Category.comp_id _).symm
      _ = _ := ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) k4)).symm

/-- The `ε`-end of the identity bimodule at `I` is the section of `A_ε` at `I`, in `Assoc^⊗(C)`. -/
theorem idBimod_precomp (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) (ε : Fin 2) :
    yonedaEquiv.symm (idBimod n I) ≫ algInternalHomPrecomp (bimoduleEndpoint ε)
        (bimoduleEndpoint_comp_proj ε) (isPlanarInertEdge_bimoduleEndpoint ε) (patternP.{u} n) =
      yonedaEquiv.symm I ≫ deltaPowAlgebraSection (patternP n) (endAlg n ε) := by
  rw [← cancel_mono (algInternalHom (𝟙 deltaOpNerve.{u}) (patternP.{u} n)).ι, Category.assoc,
    Category.assoc]
  exact idBimodPt_precomp n I ε

/-- `Π` sends the identity bimodule at `I` to `(A_0, A_1)` at `I`. -/
theorem idBimod_restrict (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    yonedaEquiv.symm (idBimod n I) ≫ tensorBimodulesRestrict (patternP.{u} n) =
      yonedaEquiv.symm I ≫ pullback.lift (deltaPowAlgebraSection (patternP n) (endAlg n 0))
        (deltaPowAlgebraSection (patternP n) (endAlg n 1))
        (by rw [deltaPowAlgebraSection_proj, deltaPowAlgebraSection_proj]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, tensorBimodulesRestrict, pullback.lift_fst,
      pullback.lift_fst]
    exact idBimod_precomp n I 0
  · rw [Category.assoc, Category.assoc, tensorBimodulesRestrict, pullback.lift_snd,
      pullback.lift_snd]
    exact idBimod_precomp n I 1

/-- The vertex of `Bimod^⊗_{A_0,A_1}(C)` over `I` given by the identity bimodule at `I`. -/
noncomputable def idBimodOver (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    (tensorBimodulesOver (patternP.{u} n) (endAlg n 0) (endAlg n 1)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm (idBimod n I)) (yonedaEquiv.symm I)
    (idBimod_restrict n I))

/-- Corollary 5.45 at `C = Δᵒᵖ_{/[1]} × N(Δ^{n,op})` with `A = A_0`, `B = A_1` (different
algebras): the identity bimodule at `I` gives a vertex of `Bimod^⊗_{A_0,A_1}(C)` lying over `I`
(`SSet.tensorBimodulesOverProj`) whose bimodule is the identity bimodule at `I`. -/
theorem idBimodOver_spec (n : ℕ) (I : (nerveDeltaPowOp.{u} n) _⦋0⦌) :
    (tensorBimodulesOverProj (patternP.{u} n) (endAlg n 0) (endAlg n 1)).app _
        (idBimodOver n I) = I ∧
      (pullback.fst _ _ : tensorBimodulesOver (patternP.{u} n) (endAlg n 0) (endAlg n 1) ⟶ _).app
        _ (idBimodOver n I) = idBimod n I := by
  constructor
  · change (pullback.snd _ _ :
      tensorBimodulesOver (patternP.{u} n) (endAlg n 0) (endAlg n 1) ⟶ _).app
        _ (idBimodOver n I) = I
    unfold idBimodOver
    erw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
    exact Equiv.apply_symm_apply _ _
  · unfold idBimodOver
    erw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
    exact Equiv.apply_symm_apply _ _

/-- The named instance `n = 1`, `I = ([1])`: a vertex of `Bimod^⊗_{A_0,A_1}(C)` over `([1])`. -/
example : (tensorBimodulesOverProj (patternP.{u} 1) (endAlg 1 0) (endAlg 1 1)).app _
    (idBimodOver 1 vertexOne) = vertexOne :=
  (idBimodOver_spec 1 vertexOne).1

section NonExample

open DiagonalNotCocartesian

/-- The inert map `δ 1 : [0] → [1]` (`0 ↦ 0`) in the one factor of `Δ¹`. -/
def deltaOneOne : (fun _ : Fin 1 => ⦋0⦌) ⟶ (fun _ : Fin 1 => ⦋1⦌) :=
  fun _ => SimplexCategory.δ 1

/-- The inert edge `[1] → [0]` of `N(Δ^{1,op})`, opposite to `δ 1`. -/
def inertEdgeOne : (nerveDeltaPowOp.{u} 1) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := op (AsSmall.up.obj (fun _ => ⦋1⦌)))
    (X₁ := op (AsSmall.up.obj (fun _ => ⦋0⦌))) (Quiver.Hom.op (AsSmall.up.map deltaOneOne))

/-- The functor `[1] ⥤ Δ^{1,op}` of the inert edge (on `ULift [1]`). -/
def edgeFunctor : ULift.{u} (Fin 2) ⥤ (AsSmall.{u} (Fin 1 → SimplexCategory))ᵒᵖ :=
  (ULift.orderIso (α := Fin 2)).monotone.functor ⋙ inertEdgeOne.{u}

/-- The map `Δ[1] ⟶ N(Δ^{1,op})` of the inert edge. -/
noncomputable def edgeMap : (Δ[1] : SSet.{u}) ⟶ nerveDeltaPowOp.{u} 1 :=
  (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap edgeFunctor.{u}

/-- The morphism `0 ⟶ 1` of `ULift [1]`. -/
def zeroOne : (⟨0⟩ : ULift.{u} (Fin 2)) ⟶ ⟨1⟩ := homOfLE (by decide)

/-- The functor of the inert edge sends `0 ⟶ 1` to the opposite of `δ 1`. -/
theorem edgeFunctor_map :
    edgeFunctor.{u}.map zeroOne = Quiver.Hom.op (AsSmall.up.map deltaOneOne) :=
  rfl

/-- `0 ⟶ 1` is strongly coCartesian for the functor of the inert edge: over `0` no factorization
exists (`δ 1 ∘ σ ≠ id` on `[1]`), over `1` it is unique. -/
theorem isStrongCocart_zeroOne : NerveHorn.IsStrongCocart edgeFunctor.{u} zeroOne := by
  intro z g β hβ
  obtain ⟨z⟩ := z
  fin_cases z
  · exfalso
    have hg : g = 𝟙 _ := Subsingleton.elim _ _
    subst hg
    rw [CategoryTheory.Functor.map_id, edgeFunctor_map] at hβ
    have h := congrArg (fun k => ((AsSmall.down.map k.unop) 0).toOrderHom 1) hβ
    change (SimplexCategory.δ (n := 0) 1).toOrderHom
      (((AsSmall.down.map β.unop) 0).toOrderHom 1) = 1 at h
    rw [show ((AsSmall.down.map β.unop) 0).toOrderHom 1 = 0 from
      Subsingleton.elim (α := Fin 1) _ _] at h
    exact absurd h (by decide)
  · refine ⟨𝟙 _, ⟨Subsingleton.elim _ _, ?_⟩, fun h _ => Subsingleton.elim _ _⟩
    rw [CategoryTheory.Functor.map_id]
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    funext k
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext x
    exact Subsingleton.elim (α := Fin 1) _ _

/-- The edge `0 → 1` of `Δ[1]` is the arrow `0 ⟶ 1` of `ULift [1]` under the nerve. -/
theorem isoNerve_edge :
    (stdSimplex.isoNerve.{u} 1).hom.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      ComposableArrows.mk₁ zeroOne.{u} :=
  CategoryTheory.Functor.ext (fun i => by fin_cases i <;> rfl)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The edge `0 → 1` of `Δ[1]` is inert for `edgeMap`: it lies over the inert edge `[1] → [0]`
and it is coCartesian. -/
theorem isDeltaPowInertEdge_edgeMap :
    IsDeltaPowInertEdge edgeMap.{u} (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  refine ⟨?_, isCocartesianEdge_iso_comp _ _ _ ?_⟩
  · intro k
    change SimplexCategory.IsInert ((AsSmall.down.map ((nerveMap edgeFunctor.{u}).app _
      ((stdSimplex.isoNerve.{u} 1).hom.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))).hom.unop) k)
    rw [isoNerve_edge]
    change SimplexCategory.IsInert (SimplexCategory.δ (n := 0) 1)
    refine ⟨0, by simp, ?_⟩
    ext i
    fin_cases i
    rfl
  · rw [isoNerve_edge]
    exact NerveHorn.isCocartesianEdge_nerveMap _ _ isStrongCocart_zeroOne

/-- The diagonal lies over `N(Δ^{1,op})`. -/
theorem diag_comp :
    lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) ≫ (fst (Δ[1] : SSet.{u}) Δ[1] ≫ edgeMap) = edgeMap := by
  rw [lift_fst_assoc, Category.id_comp]

/-- Non-example (Definitions 5.10, 5.12): the diagonal `Δ[1] ⟶ Δ[1] × Δ[1]` over `N(Δ^{1,op})` is
not an algebra: it carries the inert edge `0 → 1` to the diagonal edge, which lies over the same
inert edge of `N(Δ^{1,op})` but is not coCartesian. A reading of Definition 5.10 without its
coCartesian clause accepts it. -/
theorem diag_not_mem_deltaPowOperadAlgebras :
    relativeFunctorSpace.ofHom (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) diag_comp ∉
      (deltaPowOperadAlgebras edgeMap.{u} (fst (Δ[1] : SSet.{u}) Δ[1] ≫ edgeMap)).obj
        (op ⦋0⦌) := by
  intro hv
  have h := (isDeltaPowInertEdge_of_mem_deltaPowOperadAlgebras hv _
    isDeltaPowInertEdge_edgeMap).2
  rw [toHom_ofHom] at h
  have e : (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) := by
    rw [← yonedaEquiv_comp, Category.id_comp]
  rw [e] at h
  exact not_isCocartesianEdge_fst_comp_diagonal edgeMap h

end NonExample

section NonMember

open DiagonalNotCocartesian

/-- The inert edge `[1] → [0]` of `Δᵒᵖ` (made small), opposite to `δ 1 : [0] → [1]`. -/
def inertDeltaOpArrow : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) 1 :=
  ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.δ (n := 0) 1).op)

/-- The functor `[1] ⥤ Δᵒᵖ` of the inert edge (on `ULift [1]`). -/
def opEdgeFunctor : ULift.{u} (Fin 2) ⥤ AsSmall.{u} SimplexCategoryᵒᵖ :=
  (ULift.orderIso (α := Fin 2)).monotone.functor ⋙ inertDeltaOpArrow.{u}

/-- The map `Δ[1] ⟶ N(Δᵒᵖ)` of the inert edge: a generalized non-symmetric pattern `O = Δ[1]`. -/
noncomputable def opEdgeMap : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u} :=
  (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap opEdgeFunctor.{u} ≫ deltaOpNerveOfAsSmall

/-- The functor of the inert edge sends `0 ⟶ 1` to the opposite of `δ 1`. -/
theorem opEdgeFunctor_map :
    opEdgeFunctor.{u}.map zeroOne = AsSmall.up.map (SimplexCategory.δ (n := 0) 1).op :=
  rfl

/-- `0 ⟶ 1` is strongly coCartesian for the functor of the inert edge of `Δᵒᵖ`. -/
theorem isStrongCocart_opZeroOne : NerveHorn.IsStrongCocart opEdgeFunctor.{u} zeroOne := by
  intro z g β hβ
  obtain ⟨z⟩ := z
  fin_cases z
  · exfalso
    have hg : g = 𝟙 _ := Subsingleton.elim _ _
    subst hg
    rw [CategoryTheory.Functor.map_id, opEdgeFunctor_map] at hβ
    have h := congrArg (fun k : opEdgeFunctor.{u}.obj ⟨0⟩ ⟶ opEdgeFunctor.{u}.obj ⟨0⟩ =>
      (AsSmall.down.map k).unop.toOrderHom 1) hβ
    change (SimplexCategory.δ (n := 0) 1).toOrderHom
      ((AsSmall.down.map β).unop.toOrderHom 1) = 1 at h
    rw [show (AsSmall.down.map β).unop.toOrderHom 1 = 0 from
      Subsingleton.elim (α := Fin 1) _ _] at h
    exact absurd h (by decide)
  · refine ⟨𝟙 _, ⟨Subsingleton.elim _ _, ?_⟩, fun h _ => Subsingleton.elim _ _⟩
    rw [CategoryTheory.Functor.map_id]
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext x
    exact Subsingleton.elim (α := Fin 1) _ _

/-- The edge `0 → 1` of `Δ[1]` is inert for `opEdgeMap`: over the inert edge `[1] → [0]` of
`N(Δᵒᵖ)`, and coCartesian. -/
theorem isPlanarInertEdge_opEdgeMap :
    IsPlanarInertEdge opEdgeMap.{u} (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
  refine ⟨?_, isCocartesianEdge_iso_comp _ _ _ ?_⟩
  · change SimplexCategory.IsInert ((nerveMap opEdgeFunctor.{u}).app _
      ((stdSimplex.isoNerve.{u} 1).hom.app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))).hom.down.unop
    rw [isoNerve_edge]
    change SimplexCategory.IsInert (SimplexCategory.δ (n := 0) 1)
    refine ⟨0, by simp, ?_⟩
    ext i
    fin_cases i
    rfl
  · rw [isoNerve_edge]
    exact (isCocartesianEdge_comp_iso _ _ _).2
      (NerveHorn.isCocartesianEdge_nerveMap _ _ isStrongCocart_opZeroOne)

/-- The vertex of `N(Δ^{0,op})`. -/
abbrev pointZero : (nerveDeltaPowOp.{u} 0) _⦋0⦌ := nerveDeltaPowOp.vertex (fun k => k.elim0)

/-- The map `Δ[1] ⟶ N(Δ^{1,op})`, `x ↦ (opEdgeMap x, ∗)` through the join. -/
noncomputable def baseMap : (Δ[1] : SSet.{u}) ⟶ nerveDeltaPowOp.{u} 1 :=
  lift opEdgeMap (const pointZero) ≫ nerveDeltaPowOpJoin 0

/-- The diagonal `Δ[1] ⟶ Δ[1] × Δ[1]` lies over `SSet.algInternalHomBase` at the point. -/
theorem diag_base :
    (fst (Δ[1] : SSet.{u}) Δ[0] ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1])) ≫ (fst _ _ ≫ baseMap) =
      (Δ[1] ◁ yonedaEquiv.symm pointZero.{u}) ≫ (opEdgeMap ▷ _) ≫ nerveDeltaPowOpJoin 0 := by
  have hl : fst (Δ[1] : SSet.{u}) Δ[0] ≫ lift opEdgeMap (const pointZero) =
      (Δ[1] ◁ yonedaEquiv.symm pointZero.{u}) ≫ (opEdgeMap ▷ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [yonedaEquiv_symm_zero]
  simp only [baseMap, Category.assoc, lift_fst_assoc, Category.id_comp]
  rw [reassoc_of% hl]

/-- The vertex of the space of all maps `Δ[1] × Δ[k] ⟶ Δ[1] × Δ[1]` over the base named by the
diagonal. -/
noncomputable def diagPt :
    (algInternalHomTotal opEdgeMap.{u} (fst (Δ[1] : SSet.{u}) Δ[1] ≫ baseMap)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst _ Δ[0] ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])))
    (yonedaEquiv.symm pointZero) (by
      rw [← curry_natural_right, algInternalHomBase, ← curry_natural_left, diag_base]))

/-- The vertex `diagPt` names the diagonal. -/
theorem homOfVertex_diagPt :
    homOfVertex ((pullback.fst ((ihom (Δ[1] : SSet.{u})).map (fst (Δ[1] : SSet.{u}) Δ[1] ≫
      baseMap)) (algInternalHomBase opEdgeMap.{u} 0)).app _ diagPt) =
        lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) := by
  have hv : (pullback.fst ((ihom (Δ[1] : SSet.{u})).map (fst (Δ[1] : SSet.{u}) Δ[1] ≫
      baseMap)) (algInternalHomBase opEdgeMap.{u} 0)).app _ diagPt =
        yonedaEquiv (curry (fst _ Δ[0] ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]))) := by
    unfold diagPt
    erw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
  rw [homOfVertex, hv, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Non-member of `ALG^{1,0}_O(C)` (Definition A.73; outside the print's regime: `O`, `C` are not
∞-operads; it checks the inert clause of `SSet.algInternalHom`): the diagonal is a map over the
base but carries the inert edge `0 → 1` of `O = Δ[1]` to an edge of `C = Δ[1] × Δ[1]` that is not
coCartesian, so its vertex lies in the space of all maps and not in `ALG`. A reading of `ALG` as
all maps over the base accepts it. -/
theorem diagPt_not_mem_algInternalHom :
    diagPt.{u} ∉ (algInternalHom opEdgeMap.{u} (fst (Δ[1] : SSet.{u}) Δ[1] ≫ baseMap)).obj
      (op ⦋0⦌) := by
  intro hv
  have h := ((mem_algInternalHom_iff _).1 hv _ isPlanarInertEdge_opEdgeMap).2
  rw [homOfVertex_diagPt] at h
  have e : (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) := by
    rw [← yonedaEquiv_comp, Category.id_comp]
  rw [e] at h
  exact not_isCocartesianEdge_fst_comp_diagonal baseMap h

end NonMember

end SSet.DeltaPowBimoduleSanity
