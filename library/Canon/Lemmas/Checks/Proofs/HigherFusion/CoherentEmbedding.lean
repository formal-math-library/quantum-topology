import Canon.HigherFusion.GappedBoundary.Fus
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.FurtherProofs.CatC.Proofs.FullyFaithfulExtension

/-!
# Homotopy coherent functors that are full embeddings

A homotopy coherent functor between symmetric monoidal 3-categories has a strict model, a strict map
to a resolution of its target. When the strict model is fully faithful, the functor is, up to the
components of its values, the functor of a full embedding: a strict map to the target itself, out
of a model of the source.

## Main results

* `Checks.FullEmbedding.exists_of_coherent`: the full embedding of a homotopy coherent functor.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Simplicial Opposite

universe w

namespace Checks.FullEmbedding

open FurtherProofs

/-- The levelwise homotopy fibre product of a natural map and a levelwise weak equivalence is a
model of the source of the first map, with a family of paths between the two composites. -/
theorem exists_paths {n : ℕ} {B L T : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (f : B ⟶ T)
    (r : L ⟶ T) (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K))
    (kL : ∀ m K, SSet.KanComplex ((L.obj m).obj K)) (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K)) :
    ∃ (M : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (b : M ⟶ B) (l : M ⟶ L),
      (∀ m K, SSet.KanComplex ((M.obj m).obj K)) ∧ (∀ m K, IsWeakEquivalence ((b.app m).app K)) ∧
        ∀ m, ∃ q : M.obj m ⟶ Canon.pathDiagram (T.obj m),
          q ≫ Canon.pathDiagram.eval _ 0 = b.app m ≫ f.app m ∧
            q ≫ Canon.pathDiagram.eval _ 1 = l.app m ≫ r.app m := by
  let M : SegalGamma ⥤ NUpleSimplicialSpace.{w} n :=
    { obj := fun m => hoPullbackFunctor (f.app m) (r.app m)
      map := fun a => hoPullbackFunctor.map (B.map a) (L.map a) (T.map a) (f.naturality a).symm
        (r.naturality a).symm
      map_id := fun m => by
        ext K : 2
        simp [hoPullbackFunctor.map, hoPullbackFunctor]
      map_comp := fun a b => by
        ext K : 2
        dsimp only [hoPullbackFunctor.map, hoPullbackFunctor, NatTrans.comp_app]
        rw [hoPullback.map_comp]
        simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app] }
  refine ⟨M,
    { app := fun m =>
        { app := fun K => hoPullback.fst _ _
          naturality := fun _ _ φ => hoPullback.map_fst _ _ _ ((f.app m).naturality φ).symm
            ((r.app m).naturality φ).symm }
      naturality := fun _ _ a => NatTrans.ext (funext fun K =>
        hoPullback.map_fst _ _ _ (NatTrans.congr_app (f.naturality a) K).symm
          (NatTrans.congr_app (r.naturality a) K).symm) },
    { app := fun m =>
        { app := fun K => hoPullback.snd _ _
          naturality := fun _ _ φ => hoPullback.map_snd _ _ _ ((f.app m).naturality φ).symm
            ((r.app m).naturality φ).symm }
      naturality := fun _ _ a => NatTrans.ext (funext fun K =>
        hoPullback.map_snd _ _ _ (NatTrans.congr_app (f.naturality a) K).symm
          (NatTrans.congr_app (r.naturality a) K).symm) },
    fun m K => ?_, fun m K => ?_, fun m =>
      ⟨{ app := fun K => hoPullback.path _ _
         naturality := fun _ _ φ => hoPullback.map_path _ _ _ ((f.app m).naturality φ).symm
           ((r.app m).naturality φ).symm },
        NatTrans.ext (funext fun K => (hoPullback.condition₀ _ _).symm),
        NatTrans.ext (funext fun K => (hoPullback.condition₁ _ _).symm)⟩⟩
  · have := kB m K
    have := kL m K
    have := kT m K
    exact kanComplex_hoPullback _ _
  · have := kB m K
    have := kL m K
    have := kT m K
    exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (hr m K)

/-- In a square that commutes up to paths and whose sides are levelwise weak equivalences, one row
is fully faithful when the other is. -/
theorem isDwyerKanEquivalence_homSpaceMap_of_paths {n : ℕ}
    {X B L T : NUpleSimplicialSpace.{w} (n + 1)} {f : B ⟶ T} {r : L ⟶ T} {c : X ⟶ B} {g : X ⟶ L}
    (q : X ⟶ Canon.pathDiagram T) (h₀ : q ≫ Canon.pathDiagram.eval _ 0 = c ≫ f)
    (h₁ : q ≫ Canon.pathDiagram.eval _ 1 = g ≫ r) (hX : IsNFoldSegal X) (hB : IsNFoldSegal B)
    (hL : IsNFoldSegal L) (hT : IsNFoldSegal T) (hc : ∀ K, IsWeakEquivalence (c.app K))
    (hr : ∀ K, IsWeakEquivalence (r.app K))
    (hf : ∀ x y, IsDwyerKanEquivalence (homSpaceMap f x y)) (x y : X.Obj) :
    IsDwyerKanEquivalence (homSpaceMap g x y) := by
  have e₀ : IsDwyerKanEquivalence (homSpaceMap (c ≫ f) x y) :=
    (isDwyerKanEquivalence_homSpaceMapOfEq_iff_of isDwyerKanEquivalence_iff_of_levelwise
      (Category.comp_id (c ≫ f)) hX hT hB hT hc (fun _ => isWeakEquivalence_of_isIso _)
      rfl rfl rfl rfl rfl rfl rfl rfl).2 (hf _ _)
  rw [← h₀, CatC.isDwyerKanEquivalence_homSpaceMap_comp_eval_iff hX hT,
    ← CatC.isDwyerKanEquivalence_homSpaceMap_comp_eval_iff hX hT q 1, h₁] at e₀
  exact (isDwyerKanEquivalence_homSpaceMapOfEq_iff_of isDwyerKanEquivalence_iff_of_levelwise
    (Category.id_comp (g ≫ r)).symm hX hL hX hT (fun _ => isWeakEquivalence_of_isIso _) hr
    rfl rfl rfl rfl rfl rfl rfl rfl).2 e₀

/-- The ends of a family of paths have their values in the same components. -/
theorem π₀_mk_eq_of_paths {Y Z : SSet.{w}} {u v : Y ⟶ Z} (q : Y ⟶ pathSpace Z)
    (h₀ : q ≫ pathSpace.ev Z 0 = u) (h₁ : q ≫ pathSpace.ev Z 1 = v) (y : Y _⦋0⦌) :
    SSet.π₀.mk (u.app (op ⦋0⦌) y) = SSet.π₀.mk (v.app (op ⦋0⦌) y) := by
  subst h₀ h₁
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
    ⟨SSet.const y ≫ q, (Category.assoc _ _ _).trans (SSet.const_comp _ _),
      (Category.assoc _ _ _).trans (SSet.const_comp _ _)⟩
  exact SSet.π₀.sound e

/-- **A homotopy coherent functor that is fully faithful is a full embedding.** Let `Z` be a
homotopy coherent functor of symmetric monoidal 3-categories from `B` to `D` whose strict model is
fully faithful. Then some full embedding of `B` in `D` has the values of `Z`, up to the components
of the spaces of cells. -/
theorem exists_of_coherent {B D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (hB : IsSymmetricMonoidalComplete B) (hD : IsSymmetricMonoidalComplete D)
    (Z : (symmMonoidalFun B D).Obj)
    (hZ : ∀ x y, IsDwyerKanEquivalence
      (homSpaceMap ((symmMonoidalFun.strictify Z).app (1 : ℕ)) x y)) :
    ∃ F : FullEmbedding B D, ∀ (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
      (x : ((F.model.obj m).obj K) _⦋0⦌),
      SSet.π₀.mk (((F.incl.app m).app K).app (op ⦋0⦌) x) =
        SSet.π₀.mk ((@coherentHom.evalAt _ _ _
          (CategoryTheory.Prod.snd SegalGamma (Fin 3 → SimplexCategory)ᵒᵖ)
          (Functor.uncurry.obj B) (Functor.uncurry.obj D) (m, K)
            (((F.toBase.app m).app K).app (op ⦋0⦌) x)).app (op ⦋0⦌) Z) := by
  have kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K) := fun m => (hB.2 m).1.kanComplex_level
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m => (hD.2 m).1.kanComplex_level
  have hρ := symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app D
  obtain ⟨M, b, l, kM, hb, hq⟩ := exists_paths (symmMonoidalFun.strictify Z)
    (symmMonoidalFun.resolutionUnit D) kB kD (fun _ _ => inferInstance) hρ
  have hM : ∀ m, IsCompleteNFoldSegal (M.obj m) := fun m =>
    (isCompleteNFoldSegal_iff_of_levelwise (b.app m) (kM m) (kB m) (hb m)).2 (hB.2 m)
  refine ⟨{
    model := M
    model_complete := ⟨(isSymmetricMonoidal_iff_of_levelwise b kM kB hb).2 hB.1, hM⟩
    toBase := b
    toBase_weakEquivalence := hb
    incl := l
    fullyFaithful := ?_ }, fun m K x => ?_⟩
  · obtain ⟨q, h₀, h₁⟩ := hq (1 : ℕ)
    exact isDwyerKanEquivalence_homSpaceMap_of_paths q h₀ h₁ (hM _).1 (hB.2 _).1 (hD.2 _).1
      ((isNFoldSegal_iff_of_levelwise _ (kD _) (fun _ => inferInstance) (hρ _)).1 (hD.2 _).1)
      (hb _) (hρ _) hZ
  · obtain ⟨q, h₀, h₁⟩ := hq m
    refine (hρ m K).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact (π₀_mk_eq_of_paths (q.app K) (NatTrans.congr_app h₀ K) (NatTrans.congr_app h₁ K)
      x).symm.trans (symmMonoidalFun.π₀_mk_strictify Z m K _)

end Checks.FullEmbedding
