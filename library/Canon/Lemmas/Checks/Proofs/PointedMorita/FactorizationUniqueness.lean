import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.FirstAlgebra
import Canon.Lemmas.Checks.Proofs.PointedMorita.FactorizationCells
import Canon.Lemmas.HigherCat.UnderlyingSegalZero

/-!
# Objects and 1-morphisms of the pointed Morita category given by one factorization algebra

The objects and the 1-morphisms of the pointed Morita category that are given by a factorization
algebra on `ℝⁿ` are unique: two objects, or two 1-morphisms, that are given by equivalent
factorization algebras are joined by a path.  For objects this means that they are equivalent.

## Main results

* `HigherCat.PointedPresentation.IsCell.π₀_mk_eq`
* `HigherCat.PointedPresentation.IsCell.isEquivalentObj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology HigherCat HigherCat.NUpleSimplicialSpace
open ComparisonTheorems.TCPresentation Checks.PointedMorita

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

/-- Every chain of globular morphisms to `K` comes from a chain of morphisms to `K`. -/
theorem exists_comp_toGlobular {d : ℕ} (σ : ComposableArrows (Globular.{u} K) d) :
    ∃ τ : ComposableArrows (Over (DeltaN.of.{u} K))ᵒᵖ d, τ ⋙ toGlobular K = σ := by
  obtain ⟨f, hf⟩ := Quotient.exists_rep (σ.obj 0).2
  have h {i j} (φ : i ⟶ j) : (σ.map φ).1.unop ≫ (σ.map (homOfLE (Fin.zero_le i))).1.unop ≫ f =
      (σ.map (homOfLE (Fin.zero_le j))).1.unop ≫ f := by
    rw [← Category.assoc, ← unop_comp]
    exact congrArg (fun ψ => Quiver.Hom.unop ψ ≫ f)
      (congrArg Subtype.val (σ.map_comp (homOfLE (Fin.zero_le i)) φ)).symm
  refine ⟨{ obj i := op (Over.mk ((σ.map (homOfLE (Fin.zero_le i))).1.unop ≫ f))
            map {i j} φ := (Over.homMk (σ.map φ).1.unop (h φ)).op
            map_id i := by
              exact Quiver.Hom.unop_inj (Over.OverMorphism.ext
                (congrArg (fun ψ => Quiver.Hom.unop (Subtype.val ψ)) (σ.map_id i)))
            map_comp φ ψ := by
              exact Quiver.Hom.unop_inj (Over.OverMorphism.ext
                (congrArg (fun ψ => Quiver.Hom.unop (Subtype.val ψ)) (σ.map_comp φ ψ))) },
    functor_eq_of_comp_eq (CategoryOfElements.π _) (fun i => ?_) rfl⟩
  exact Sigma.ext rfl (heq_of_eq ((congrArg ((globularMaps.{u} K).map
    (σ.map (homOfLE (Fin.zero_le i))).1) hf).trans (σ.map (homOfLE (Fin.zero_le i))).2))

instance : Epi (nerveMap (toGlobular.{u} K)) := by
  have (d : SimplexCategoryᵒᵖ) : Epi ((nerveMap (toGlobular.{u} K)).app d) :=
    (epi_iff_surjective _).2 fun σ => exists_comp_toGlobular σ
  exact NatTrans.epi_of_epi_app _

end FactorizationHomology

namespace HigherCat

/-- The map from the fold Segal space underlying an n-uple simplicial space is a weak homotopy
equivalence at the levels `(a, 0, …, 0)`, if all levels are Kan complexes. -/
theorem isWeakEquivalence_underlyingSegalCounit_app {N : ℕ} (X : NUpleSimplicialSpace.{u} N)
    (hX : ∀ k, SSet.KanComplex (X.obj k)) {K : Fin N → SimplexCategory}
    (hK : ∀ i : Fin N, 0 < (i : ℕ) → K i = ⦋0⦌) :
    IsWeakEquivalence (((underlyingSegalCounit N).app X).app (op K)) := by
  obtain _ | _ | N := N
  · exact isWeakEquivalence_id _
  · exact isWeakEquivalence_id _
  obtain ⟨a, rfl⟩ : ∃ a, (consFunctor (N + 1)).obj (a, zeroIndex (N + 1)) = K :=
    ⟨K 0, funext (Fin.cases rfl fun i => (hK i.succ i.1.succ_pos).symm)⟩
  have hS b k : SSet.KanComplex ((((splitFirst (N + 1)).obj X).obj b).obj k) :=
    hX (op ((consFunctor (N + 1)).obj (b.unop, k.unop)))
  have h : IsWeakEquivalence ((((splitFirst (N + 1)).obj X).obj (op ⦋0⦌)).map
      (toZero (zeroIndex (N + 1))).op) := by
    rw [hom_zeroIndex_ext (toZero _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  exact underlyingSegalCounit_induction N
    (P := fun _ η => IsWeakEquivalence ((η.app X).app (op _)))
    (isWeakEquivalence_stepCounit_app_app _ X _
      (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (N + 1)
        (((restrictObjects (N + 1)).obj ((splitFirst (N + 1)).obj X)).obj (op a))
        fun k => kanComplex_restrictObjects_obj_obj _ hS _ k)
      (isWeakEquivalence_restrictObjectsι_app_app_app _ hS _ _ h))

variable {m n k : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {P : PointedPresentation S n B}

/-- Equivalent factorization algebras are, on flag grids, equivalent algebras in the pointed
objects. -/
theorem PointedPresentation.areNaturallyEquivalentOver_of_toFam (P : PointedPresentation S n B)
    {F G : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj (op (zeroIndex m))}
    (hF : IsOperadMap (OpenFam.proj _) (P.pointedProj.app (op (zeroIndex m))) F)
    (hFG : AreNaturallyEquivalentOver P.values.proj (F ≫ P.forget.app _) (G ≫ P.forget.app _))
    {M N : nerve (Globular.{u} (flagIndex n k)) ⟶ P.pointedRows.obj (op (zeroIndex m))}
    (hMN : M ≫ P.pointedProj.app _ = N ≫ P.pointedProj.app _)
    (hM : AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
      (nerveMap (FlagGrid.toBase : CubeFlagGrid.{u} n k ⥤ _) ≫ M) (nerveMap FlagGrid.toFam ≫ F))
    (hN : AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
      (nerveMap (FlagGrid.toBase : CubeFlagGrid.{u} n k ⥤ _) ≫ N) (nerveMap FlagGrid.toFam ≫ G)) :
    AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m))) M N := by
  have h := P.isPointedMoritaRows.1 (op (zeroIndex m))
  have hq := h.1.isCoCartesianFibration
  have e := h.areNaturallyEquivalentOver_of_forget P.values.isSymmetricMonoidal (openFamInitial _)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hF.1 _) _).trans rfl) hFG
  have := Operators.quasicategory_total ⟨_, _, h.1⟩
  exact areNaturallyEquivalentOver_of_isLocalizationAt (I := FinPtd.{u})
    (FlagGrid.isLocalizationAt_toBase (lt_flagUpper n k)
      (fun _ _ _ h => sub_le_sub_right (Nat.cast_le.2 h) 1) (monotone_flagUpper n k)) hMN
    (CatTransfer.areNaturallyEquivalentOver_trans hq hM
      (CatTransfer.areNaturallyEquivalentOver_trans hq
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ e)
          (CatTransfer.areNaturallyEquivalentOver_symm hq hN)))

/-- **Two objects, or two 1-morphisms, of the pointed Morita category that are given by equivalent
factorization algebras are joined by a path.** -/
theorem PointedPresentation.IsCell.π₀_mk_eq (hk : k ≤ 1) (hkn : k ≤ n)
    {F G : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.values.total}
    (hFG : AreNaturallyEquivalentOver P.values.proj F G)
    {f g : ((B.obj (1 : ℕ)).obj (op (flagIndex (n + 1 + m) k))) _⦋0⦌} (hf : P.IsCell k F f)
    (hg : P.IsCell k G g) : SSet.π₀.mk f = SSet.π₀.mk g := by
  obtain ⟨M, F', ⟨y, hy, hyf⟩, hF, rfl, hM⟩ := hf
  obtain ⟨N, G', ⟨z, hz, hzg⟩, hG, rfl, hN⟩ := hg
  have hπ l : InfinityCat.IsSymmetricMonoidal (P.pointedProj.app l) :=
    (P.isPointedMoritaRows.1 l).1
  have := Operators.quasicategory_total ⟨_, _, hπ (op (zeroIndex m))⟩
  let K := flagIndex (n + 1 + m) k
  let ε := ((underlyingSegalCounit (n + 1 + m)).app (P.algebras.obj (1 : ℕ))).app (op K)
  have hK : (takeFunctor (n + 1) m).obj K (Fin.last n) = ⦋0⦌ := if_neg hkn.not_gt
  have hU {T : SSet.{u}} (f : T ⟶ P.pointedRows.obj (op (zeroIndex m))) :
      (f ≫ P.pointedRows.map (toZero ((dropFunctor (n + 1) m).obj K)).op) ≫ P.pointedProj.app _ =
        f ≫ P.pointedProj.app _ := by
    rw [Category.assoc, P.pointedProj.naturality]
    rfl
  have hMN : M ≫ P.pointedProj.app _ = N ≫ P.pointedProj.app _ := by
    refine (cancel_epi (nerveMap (toGlobular.{u} (flagIndex n k)))).1 ?_
    rw [← Category.assoc, ← Category.assoc, ← hU, ← hU]
    exact (congrArg (· ≫ _) hy.symm).trans ((firstAlgebra_comp hπ P.isAlgRowsEmbedding hK
      (ε.app _ y)).trans ((firstAlgebra_comp hπ P.isAlgRowsEmbedding hK (ε.app _ z)).symm.trans
        (congrArg (· ≫ _) hz)))
  obtain ⟨H, H₀, H₁, hH, hi⟩ := (CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerveMap (toGlobular.{u} (flagIndex n k)))
      (P.areNaturallyEquivalentOver_of_toFam hF hFG hMN hM hN)).exists_invertibleTransformation
  have key : SSet.π₀.mk (ε.app _ y) = SSet.π₀.mk (ε.app _ z) :=
    π₀_mk_eq_of_firstAlgebra
      (h := H ≫ P.pointedRows.map (toZero ((dropFunctor (n + 1) m).obj K)).op)
      hπ P.isAlgRowsEmbedding hK ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) H₀).trans
        hy.symm)) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) H₁).trans hz.symm))
      ((hU H).trans (hH.trans (congrArg (fst _ _ ≫ ·) ((congrArg (· ≫ _) H₀).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (hU H).symm))))))
      fun x => isEquivalenceEdge_mk'_app (e := H.app _ (_, _)) (by
        have hx : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) =
            H.app _ ((levelShape.{u} n m K).σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)) :=
          (SSet.yonedaEquiv_comp _ _).trans (congrArg (H.app _)
            (Prod.ext (congrArg (fun φ => (levelShape.{u} n m K).map (Quiver.Hom.op φ) x)
              (SimplexCategory.isTerminalZero.hom_ext _ _)) rfl))
        exact hx ▸ (hi x).nonempty_invStruct) _
  have hε := isWeakEquivalence_underlyingSegalCounit_app (P.algebras.obj (1 : ℕ))
    (HigherCat.Bridge.kanComplex_of_isAlgRows hπ ⟨_, P.isAlgRowsEmbedding⟩ (1 : ℕ)) (K := K)
    fun i hi => if_neg (hk.trans hi).not_gt
  have hyz : SSet.π₀.mk y = SSet.π₀.mk z := hε.bijective_mapπ₀.1 key
  exact hyf.symm.trans
    ((congrArg (SSet.mapπ₀ ((P.completion.app (1 : ℕ)).app (op K))) hyz).trans hzg)

/-- **Two objects of the pointed Morita category that are given by equivalent factorization algebras
are equivalent.** -/
theorem PointedPresentation.IsCell.isEquivalentObj
    {F G : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.values.total}
    (hFG : AreNaturallyEquivalentOver P.values.proj F G) {b c : (B.obj (1 : ℕ)).Obj}
    (hb : P.IsCell 0 F b) (hc : P.IsCell 0 G c) : IsEquivalentObj (B.obj (1 : ℕ)) b c :=
  (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
    (P.isCompletion (1 : ℕ)).2.1 _ _).2 (hb.π₀_mk_eq zero_le_one n.zero_le hFG hc)

end HigherCat
