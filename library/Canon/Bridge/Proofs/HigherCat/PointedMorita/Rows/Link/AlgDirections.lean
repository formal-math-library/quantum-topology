import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.PowerSegal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Existence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Segal

/-!
# The algebra directions of the `Γ`-object of rows are Segal

Let the rows be symmetric monoidal, let the degeneracies from the row at `(0, …, 0)` keep
coCartesian edges, be homotopy monomorphisms on the cores of maps out of every simplex into the
underlying infinity-categories and preserve colimits of simplicial objects there, and let that
row have good relative tensor products.  Then every value of a `Γ`-object of composite algebras
in the rows is a Segal space in each of the directions of the algebras.

## Main results

* `HigherCat.Bridge.predAlg_imagePred_eq_rowAlg`
* `HigherCat.Bridge.isSegalSpace_slice_of_isAlgRows`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- Uncurrying a functor and fixing the first argument gives back the value there. -/
private def constProdUncurryIso {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] (T : A ⥤ B) (W : B ⥤ C × A) (G : C ⥤ A ⥤ D) (c : C)
    (e : T ⋙ W ≅ Functor.prod' ((Functor.const A).obj c) (𝟭 A)) :
    T ⋙ W ⋙ Functor.uncurry.obj G ≅ G.obj c :=
  NatIso.ofComponents (fun u => (Functor.uncurry.obj G).mapIso (e.app u)) fun {u v} f => by
    refine ((Functor.uncurry.obj G).map_comp _ _).symm.trans ((congrArg
      (Functor.uncurry.obj G).map (e.hom.naturality f)).trans
        (((Functor.uncurry.obj G).map_comp _ _).trans (congrArg (_ ≫ ·) ?_)))
    show (G.map (𝟙 c)).app u ≫ (G.obj c).map f = (G.obj c).map f
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (l : Fin m → SimplexCategory)
  (hdeg : ∀ e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌, IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
    IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

include hπ

/-- The algebras of a row are the maps over the base into its powers with the images of composite
algebras of the row at `(0, …, 0)` as vertices. -/
theorem predAlg_imagePred_eq_rowAlg (k : SegalGamma) (I : Fin n → SimplexCategory) :
    predAlg (deltaPower.proj (π.app (op l)) n k)
      (ImagePred (deltaPowerPush (map_toZero_comp_app l) hdeg n k)
        (deltaPower.proj (π.app (op (zeroIndex m))) n k)
        (DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k))) I =
      rowAlg π n k I l := by
  let O := NDelta.over.{u} I
  let φ := deltaPowerPush (map_toZero_comp_app l) hdeg n k
  refine le_antisymm (fun Δ x hx => mem_rowAlg_of_vertices hx.1 fun v => ?_) fun Δ x hx => ?_
  · have hov := Subfunctor.map _ v.op hx.1
    obtain ⟨M', hM', hc', e⟩ := hx.2 v
    change M' ≫ φ = (homVertexEquiv O _).symm (((ihom O).obj _).map v.op x) at e
    replace hov : ((ihom O).obj _).map v.op x ∈ (fibre ((ihom O).map (deltaPower.proj (π.app
      (op l)) n k)) (homVertexEquiv O _ (NDelta.overProj.{u} I))).obj (op ⦋0⦌) := hov
    obtain ⟨M, hM⟩ := (homVertexEquiv O _).surjective (((ihom O).obj _).map v.op x)
    show ((ihom O).obj _).map v.op x ∈ _
    generalize ((ihom O).obj _).map v.op x = y at e hov hM ⊢
    subst hM
    rw [Equiv.symm_apply_apply] at e
    subst e
    refine ⟨⟨hov, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · show IsDeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj (π.app (op l)) n k)
        ((homVertexEquiv O _).symm (homVertexEquiv O _ (M' ≫ φ)))
      rw [Equiv.symm_apply_apply]
      exact isDeltaAlg_comp_deltaPowerPush _ hdeg (hπ _).isCoCartesianFibration
        (hπ _).isCoCartesianFibration n k (p := NDelta.overProj.{u} I) (M := M') hc'.2.2.1
    · refine ⟨homVertexEquiv O _ M', ?_, ?_⟩
      · rw [← predAlg_isComposite]
        refine ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv O _) hM'),
          (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
        show DeltaAlg.IsComposite _ I ((homVertexEquiv O _).symm (homVertexEquiv O _ M'))
        rw [Equiv.symm_apply_apply]
        exact hc'
      · exact congrArg (homVertexEquiv O _)
          ((congrArg (M' ≫ ·) (deltaPowerPush_ι _ hdeg n k).symm).trans (Category.assoc _ _ _).symm)
  · refine ⟨rowAlg_le_rowHom π k I l _ hx, fun v => ?_⟩
    obtain ⟨M, hM⟩ := (homVertexEquiv O _).surjective (((ihom O).obj _).map v.op x)
    have hv := (Subfunctor.map (rowAlg π n k I l) v.op hx).2
    rw [vertex_mem_fullSubcomplex_iff, ← hM] at hv
    obtain ⟨a, ha, e⟩ := hv
    obtain ⟨M', rfl⟩ := (homVertexEquiv O _).surjective a
    rw [← predAlg_isComposite] at ha
    have hc' : DeltaAlg.IsComposite _ I ((homVertexEquiv O _).symm (homVertexEquiv O _ M')) :=
      (vertex_mem_fullSubcomplex_iff _).1 ha.2
    rw [Equiv.symm_apply_apply] at hc'
    show ImagePred φ _ _ I ((homVertexEquiv O _).symm (((ihom O).obj _).map v.op x))
    rw [← hM, Equiv.symm_apply_apply]
    exact ⟨M', (homVertexEquiv O _).injective ((vertex_mem_fibre_iff _ _ _).1 ha.1), hc',
      (cancel_mono (deltaPower (π.app (op l)) n k).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (M' ≫ ·) (deltaPowerPush_ι _ hdeg n k)).trans
          ((homVertexEquiv O _).injective e)))⟩

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π n Y)

omit hπ in
/-- Putting a fixed multi-index after a variable one. -/
theorem exists_appendFunctor :
    ∃ φ : (Fin (n + 1) → SimplexCategory) ⥤ (Fin (n + 1 + m) → SimplexCategory),
      φ ⋙ takeFunctor (n + 1) m = 𝟭 _ ∧ φ ⋙ dropFunctor (n + 1) m = (Functor.const _).obj l ∧
      ∀ (i : Fin (n + 1)) (K : Fin (n + 1 + m) → SimplexCategory),
        (dropFunctor (n + 1) m).obj K = l →
          sliceFunctor (Fin.castAdd m i) K =
            sliceFunctor i ((takeFunctor (n + 1) m).obj K) ⋙ φ := by
  refine ⟨Functor.pi' fun j => Fin.addCases
    (fun i => Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) i)
    (fun i => (Functor.const _).obj (l i)) j, ?_, ?_, fun i K hK => ?_⟩
  · refine Functor.pi_ext _ _ fun i => ?_
    show Functor.pi' _ ⋙ (Functor.pi' _ ⋙ Pi.eval _ i) = _
    rw [Functor.pi'_eval, Functor.pi'_eval, Fin.addCases_left]
    rfl
  · refine Functor.pi_ext _ _ fun i => ?_
    show Functor.pi' _ ⋙ (Functor.pi' _ ⋙ Pi.eval _ i) = _
    rw [Functor.pi'_eval, Functor.pi'_eval, Fin.addCases_right]
    rfl
  · refine Functor.pi_ext _ _ fun j => ?_
    rw [Functor.assoc, Functor.pi'_eval]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left]
      show sliceFunctor (Fin.castAdd m i) K ⋙ Pi.eval _ (Fin.castAdd m j) = _
      rw [sliceFunctor, sliceFunctor, Functor.pi'_eval, Functor.pi'_eval]
      by_cases h : j = i
      · subst h
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg fun e => h (Fin.castAdd_injective _ _ e)]
        rfl
    | right j =>
      rw [Fin.addCases_right]
      show sliceFunctor (Fin.castAdd m i) K ⋙ Pi.eval _ (Fin.natAdd (n + 1) j) = _
      rw [sliceFunctor, Functor.pi'_eval,
        if_neg fun e => by have := congrArg Fin.val e; simp at this; omega, ← hK]
      rfl

include hdeg hY

variable
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)
  {G : (underlying (π.app (op (zeroIndex m))) : SSet.{u}) ⟶
    (underlying (π.app (op l)) : SSet.{u})}
  (hG : G ≫ (underlying (π.app (op l))).ι =
    (underlying (π.app (op (zeroIndex m)))).ι ≫ 𝒱.map (toZero l).op)
  (hmono : ∀ j : ℕ, IsHomotopyPullback (𝟙 _) (𝟙 _)
    (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map G)) (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map G)))
  (hpres : ∀ d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶
      (underlying (π.app (op (zeroIndex m))) : SSet.{u}), SSet.PreservesColimitOf G d)

include hgood hG hmono hpres

/-- The values of a `Γ`-object of composite algebras in the rows are Segal spaces in the
directions of the algebras, at the levels over a row whose degeneracy embeds and preserves
colimits. -/
theorem isSegalSpace_slice_of_isAlgRows (k : SegalGamma) (i : Fin n)
    (K : Fin (n + 1 + m) → SimplexCategory) (hK : (dropFunctor (n + 1) m).obj K = l) :
    IsSegalSpace ((Y.obj k).slice (Fin.castAdd m i.castSucc) K) := by
  have hn : 1 ≤ n := i.pos
  let q := π.app (op l)
  let P := ImagePred (deltaPowerPush (map_toZero_comp_app l) hdeg n k)
    (deltaPower.proj (π.app (op (zeroIndex m))) n k)
    (DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k))
  have hP : PredStable (deltaPower.proj q n k) P :=
    predStable_imagePred _ ((exists_predStable_deltaPower (hπ _) hn hgood).1 k)
  obtain ⟨φ, hT, hD, hS⟩ := exists_appendFunctor (n := n) l
  let F := 𝒱 ⋙ gammaAmbientFunctor n
  let e : φ.op ⋙ Functor.prod' (dropFunctor (n + 1) m).op (takeFunctor (n + 1) m).op ≅
      Functor.prod' ((Functor.const _).obj (op l)) (𝟭 _) :=
    NatIso.ofComponents
      (fun u => eqToIso (Prod.ext (congrArg op (Functor.congr_obj hD u.unop))
        (congrArg op (Functor.congr_obj hT u.unop)))) fun {a b} f => by
        refine Prod.ext (Quiver.Hom.unop_inj ?_) (Quiver.Hom.unop_inj ?_)
        · have h := Functor.congr_hom hD f.unop
          dsimp at h ⊢
          simp [h]
        · have h := Functor.congr_hom hT f.unop
          dsimp at h ⊢
          simp [h]
  let E : φ.op ⋙ (rowsAmbient 𝒱 n).obj k ≅ (algAmbient n).obj (rowBase 𝒱 n k l) :=
    constProdUncurryIso φ.op _ (F.flip.obj k) (op l) e
  obtain ⟨ι, hι⟩ := hY
  let f : φ.op ⋙ Y.obj k ⟶ (algAmbient n).obj (rowBase 𝒱 n k l) :=
    Functor.whiskerLeft φ.op (ι.app k) ≫ E.hom
  let g : predUple hP ⟶ (algAmbient n).obj (rowBase 𝒱 n k l) :=
    predUpleIncl hP ≫ (algAmbient n).map (deltaPower q n k).ι
  have hrange : ∀ u, Subcomplex.range (predIncl (deltaPower.proj q n k) P u ≫
      ((algAmbient n).map (deltaPower q n k).ι).app (op u)) = rowLevel π n k u l := fun u => by
    rw [Subcomplex.range_comp]
    refine congrArg (Subcomplex.image · _) ?_
    show Subcomplex.range (predIncl _ P u) = rowAlgLevel π n k _ l _
    unfold predIncl rowAlgLevel
    rw [predAlg_imagePred_eq_rowAlg hπ l hdeg]
    rfl
  have hf : ∀ u, Mono (f.app u) := fun u =>
    @mono_comp _ _ _ _ _ _ (hι k (φ.obj u.unop)).1 _ inferInstance
  have hg : ∀ u, Mono (g.app u) := fun u => by
    have : Mono (((algAmbient n).map (deltaPower q n k).ι).app u) :=
      inferInstanceAs (Mono ((ihom (SSet.stdSimplex.{u}.obj (u.unop (Fin.last n)))).map
        ((ihom (NDelta.over.{u} ((initFunctor n).obj u.unop))).map (deltaPower q n k).ι)))
    exact @mono_comp _ _ _ _ _ _ (mono_predIncl _ P u.unop) _ this
  obtain ⟨θ⟩ := nonempty_iso_of_range_eq f g fun u => by
    refine Eq.trans ?_ (hrange u.unop).symm
    show Subcomplex.range ((ι.app k).app (op (φ.obj u.unop)) ≫ E.hom.app u) = _
    rw [Subcomplex.range_comp, (hι k (φ.obj u.unop)).2]
    have key : ∀ (u' : Fin (n + 1) → SimplexCategory) (l' : Fin m → SimplexCategory)
        (hu : u' = u.unop) (hl : l' = l) (h : ((op l', op u') : _ × _) = (op l, u)),
        (rowLevel π n k u' l').image ((Functor.uncurry.obj (F.flip.obj k)).map (eqToHom h)) =
          rowLevel π n k u.unop l := by
      rintro _ _ rfl rfl h
      rw [eqToHom_refl, CategoryTheory.Functor.map_id]
      exact Subcomplex.image_id _
    exact key _ _ (Functor.congr_obj hT u.unop) (Functor.congr_obj hD u.unop)
      (Prod.ext (congrArg op (Functor.congr_obj hD u.unop))
        (congrArg op (Functor.congr_obj hT u.unop)))
  show IsSegalSpace ((sliceFunctor (Fin.castAdd m i.castSucc) K).op ⋙ Y.obj k)
  rw [hS i.castSucc K hK]
  exact (isSegalSpace_predUple_imagePred_deltaPowerPush (hπ _) (hπ _) (map_toZero_comp_app l)
    hdeg hgood hG hmono hpres k hP i ((takeFunctor (n + 1) m).obj K)).of_iso
      (Functor.isoWhiskerLeft (sliceFunctor i.castSucc ((takeFunctor (n + 1) m).obj K)).op θ.symm)

end HigherCat.Bridge
