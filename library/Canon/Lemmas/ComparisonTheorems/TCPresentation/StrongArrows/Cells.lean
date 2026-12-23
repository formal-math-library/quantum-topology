/-
The cells of the Γ-object of composite algebras in rows, as algebras of strong arrows.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows
import Canon.Lemmas.HigherCat.AlgRowsObjects
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# The composite algebras in rows as algebras of strong arrows

The points of the `Γ`-object of composite algebras in a family of rows, at `⟨k⟩` and at a
multi-index `(I, [j], l)`, are the algebras of shape `I` in the `k`-th power of the strong arrows of
shape `([j], l)` whose values at the vertices of the `j`-simplex are composite algebras.

## Main results

* `ComparisonTheorems.TCPresentation.StrongArrows.exists_rowAlg_degenerate`: the composite algebras of the
  row at `(0, …, 0)` are algebras of every row.
* `ComparisonTheorems.TCPresentation.StrongArrows.bijOn_family`: the points are the algebras of strong
  arrows.
-/

universe v

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat MonoidalCategory

namespace ComparisonTheorems.TCPresentation.StrongArrows

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{v}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{v}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + m)}
  {k : SegalGamma} {K : Fin (n + 1 + m) → SimplexCategory} {I : Fin n → SimplexCategory}
  {l : Fin m → SimplexCategory}

/-- A multi-index with its last entries replaced by zero. -/
theorem exists_hom_zeroIndex (K : Fin (n + 1 + m) → SimplexCategory) :
    ∃ (K' : Fin (n + 1 + m) → SimplexCategory) (g : K ⟶ K')
      (hT : (takeFunctor (n + 1) m).obj K' = (takeFunctor (n + 1) m).obj K),
      (dropFunctor (n + 1) m).obj K' = zeroIndex m ∧
        (takeFunctor (n + 1) m).map g = eqToHom hT.symm := by
  let K' : Fin (n + 1 + m) → SimplexCategory := fun i => if i.1 < n + 1 then K i else ⦋0⦌
  have hT : (takeFunctor (n + 1) m).obj K = (takeFunctor (n + 1) m).obj K' :=
    funext fun i => (if_pos i.2).symm
  refine ⟨K', fun i => if h : i.1 < n + 1 then eqToHom (if_pos h).symm else
    SimplexCategory.const _ _ 0 ≫ eqToHom (if_neg h).symm, hT.symm,
    funext fun i => if_neg (by simp; omega), funext fun i => ?_⟩
  have e : ∀ {a b : Fin (n + 1) → SimplexCategory} (h : a = b),
      (eqToHom h : a ⟶ b) i = eqToHom (congrFun h i) := by
    rintro a _ rfl
    rfl
  exact (dif_pos i.2).trans (e hT).symm

/-- A composite algebra at a multi-index equal to `(0, …, 0)`. -/
theorem exists_rowAlg_of_eq {I' : Fin n → SimplexCategory} (hI : I' = I)
    {l' : Fin m → SimplexCategory} (hl : l' = zeroIndex m)
    {c : NDelta.over.{v} I ⟶ (deltaPower (π.app (op (zeroIndex m))) n k : SSet.{v})}
    (hc : DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) I c) :
    ∃ b : (rowAlg π n k I' l' : SSet.{v}) _⦋0⦌, rowValue b =
      (NDelta.overFunctor.{v} n).map (eqToHom hI) ≫ degenerate l' c := by
  subst hI hl
  have hv : homVertexEquiv _ _ c ∈
      (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I').obj (op ⦋0⦌) := by
    have e := (homVertexEquiv (NDelta.over.{v} I') _).symm_apply_apply c
    refine ⟨⟨(vertex_mem_fibre_iff _ _ _).2 ?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩,
      (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · exact (Equiv.symm_apply_eq _).1 ((homVertexEquiv_symm_map_app _ _).trans
        ((congrArg (· ≫ _) e).trans hc.2.2.1.1))
    · exact (congrArg (IsDeltaAlg _ _) e).mpr hc.2.2.1
    · exact (congrArg (DeltaAlg.IsComposite _ _) e).mpr hc
  rw [← rowAlg_zeroIndex] at hv
  refine ⟨⟨_, hv⟩, ?_⟩
  have hz : toZero (zeroIndex m) = 𝟙 (zeroIndex m) := hom_zeroIndex_ext _ _
  have hd : degenerate (zeroIndex m) c = c ≫ (deltaPower (π.app (op (zeroIndex m))) n k).ι := by
    rw [degenerate, hz, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      id_whiskerRight, Category.comp_id]
  refine Eq.trans ?_ ((congrArg (· ≫ _) ((NDelta.overFunctor.{v} n).map_id I')).trans
    ((Category.id_comp _).trans hd)).symm
  refine (homVertexEquiv_symm_map_app _ _).trans (congrArg (· ≫ _) ?_)
  exact (homVertexEquiv _ _).symm_apply_apply c

/-- A point of the `Γ`-object of all maps, as a chain of maps. -/
noncomputable def chainMap : (((rowsAmbient 𝒱 n).obj k).obj (op K)) _⦋0⦌ ≃
    (stdSimplex.{v}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)) ⟶
      (ihom (NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))).obj
        ((ihom (gammaUnder.{v}.obj (op k))).obj (𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) ⊗
          NDelta.{v} n)) :=
  (homVertexEquiv _ _).symm

/-- A map of multi-indices acts on the chain of maps of a point by composition on both sides. -/
theorem chainMap_map {K' : Fin (n + 1 + m) → SimplexCategory} (g : K ⟶ K')
    (x : (((rowsAmbient 𝒱 n).obj k).obj (op K')) _⦋0⦌) :
    chainMap ((((rowsAmbient 𝒱 n).obj k).map g.op).app _ x) =
      stdSimplex.{v}.map ((takeFunctor (n + 1) m).map g (Fin.last n)) ≫ chainMap x ≫
        (ihom _).map ((ihom (gammaUnder.{v}.obj (op k))).map
          (𝒱.map ((dropFunctor (n + 1) m).map g).op) ▷ NDelta.{v} n) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{v} n).map ((initFunctor n).map
          ((takeFunctor (n + 1) m).map g)))).app _ := by
  obtain ⟨f, rfl⟩ := chainMap.symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact (Equiv.eq_symm_apply _).1 rfl

/-- The cells of the `Γ`-object of composite algebras are the chains of maps of algebras. -/
theorem exists_cell_iff {ι : Y ⟶ rowsAmbient 𝒱 n} (h : IsAlgRowsEmbedding π ι)
    (x : (((rowsAmbient 𝒱 n).obj k).obj (op K)) _⦋0⦌) :
    (∃ y, ((ι.app k).app (op K)).app _ y = x) ↔ ∃ G, G ≫ rowMaps π n k _ _ = chainMap x := by
  have e : x ∈ (Subcomplex.range ((ι.app k).app (op K))).obj (op ⦋0⦌) ↔ _ :=
    iff_of_eq (congrArg (fun S : Subcomplex _ => x ∈ S.obj (op ⦋0⦌)) (h k K).2)
  refine e.trans ⟨?_, fun ⟨G, hG⟩ => ?_⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨(homVertexEquiv _ _).symm s.1, ?_⟩
    refine ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) (homVertexEquiv_symm_map_app _ _).symm).trans ?_
    exact (homVertexEquiv_symm_map_app _ _).symm
  · refine ⟨_, ⟨⟨homVertexEquiv _ _ G, vertex_mem_core _ _⟩, rfl⟩,
      chainMap.injective (Eq.trans ?_ hG)⟩
    refine (homVertexEquiv_symm_map_app _ _).trans ((congrArg (· ≫ _)
      (homVertexEquiv_symm_map_app _ _)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg (· ≫ _) ((homVertexEquiv _ _).symm_apply_apply G)

/-- The restriction along `θ` composes a map with `θ`. -/
theorem homVertexEquiv_symm_pre_app {A B C : SSet.{v}} (θ : A ⟶ B) (x : ((ihom B).obj C) _⦋0⦌) :
    (homVertexEquiv A C).symm (((MonoidalClosed.pre θ).app C).app _ x) =
      θ ≫ (homVertexEquiv B C).symm x := by
  obtain ⟨f, rfl⟩ := (homVertexEquiv B C).surjective x
  rw [pre_app_homVertexEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The composite algebras of the row at `(0, …, 0)` are algebras of every row. -/
theorem exists_rowAlg_degenerate {ι : Y ⟶ rowsAmbient 𝒱 n} (h : IsAlgRowsEmbedding π ι)
    (K : Fin (n + 1 + m) → SimplexCategory)
    {c : NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
      (deltaPower (π.app (op (zeroIndex m))) n k : SSet.{v})}
    (hc : DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n k) _ c) :
    ∃ b : (rowAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
      ((dropFunctor (n + 1) m).obj K) : SSet.{v}) _⦋0⦌, rowValue b = degenerate _ c := by
  obtain ⟨K', g, hT, hD, hg⟩ := exists_hom_zeroIndex (n := n) (m := m) K
  obtain ⟨b', hb'⟩ := exists_rowAlg_of_eq (congrArg (initFunctor n).obj hT) hD hc
  obtain ⟨y', hy'⟩ := (exists_cell_iff (K := K') h
    (chainMap.symm (SSet.const b' ≫ rowMaps _ _ _ _ _))).2
      ⟨SSet.const b', (chainMap.apply_symm_apply _).symm⟩
  obtain ⟨G, hG⟩ := (exists_cell_iff (K := K) h _).1 ⟨((Y.obj k).map g.op).app _ y', rfl⟩
  refine ⟨G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)), ?_⟩
  have hn : ((ι.app k).app (op K)).app _ (((Y.obj k).map g.op).app _ y') =
      (((rowsAmbient 𝒱 n).obj k).map g.op).app _ (((ι.app k).app (op K')).app _ y') :=
    congrArg (fun ψ => ψ.app (op ⦋0⦌) y') ((ι.app k).naturality g.op)
  rw [hy'] at hn
  have e := (hG.trans (congrArg chainMap hn)).trans (chainMap_map g _)
  rw [Equiv.apply_symm_apply] at e
  let θ : NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
      NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K')) :=
    (NDelta.overFunctor.{v} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map g))
  let φ := (ihom (gammaUnder.{v}.obj (op k))).map (𝒱.map ((dropFunctor (n + 1) m).map g).op) ▷
    NDelta.{v} n
  have e₁ : rowValue (G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) =
      θ ≫ rowValue b' ≫ φ := by
    have e₀ : (rowMaps π n k _ _).app _
        (G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) =
        ((MonoidalClosed.pre θ).app _).app _
          (((ihom _).map φ).app _ ((rowMaps π n k _ _).app _ b')) := by
      refine (congrArg (fun ψ => ψ.app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) e).trans ?_
      exact congrArg (fun z => ((MonoidalClosed.pre θ).app _).app _ (((ihom _).map φ).app _
        ((rowMaps π n k _ _).app _ z))) (InfinityCat.const_app_vertex b' _)
    rw [rowValue, e₀, homVertexEquiv_symm_pre_app, homVertexEquiv_symm_map_app]
  have hI : θ ≫ (NDelta.overFunctor.{v} n).map (eqToHom (congrArg (initFunctor n).obj hT)) =
      𝟙 _ := by
    have h' : (initFunctor n).map ((takeFunctor (n + 1) m).map g) ≫
        eqToHom (congrArg (initFunctor n).obj hT) = 𝟙 _ := by
      rw [hg, eqToHom_map, eqToHom_trans, eqToHom_refl]
    exact ((NDelta.overFunctor.{v} n).map_comp _ _).symm.trans
      ((congrArg _ h').trans ((NDelta.overFunctor.{v} n).map_id _))
  have hl : degenerate ((dropFunctor (n + 1) m).obj K') c ≫ φ = degenerate _ c := by
    have h' : 𝒱.map (toZero ((dropFunctor (n + 1) m).obj K')).op ≫
        𝒱.map ((dropFunctor (n + 1) m).map g).op = 𝒱.map (toZero _).op := by
      rw [← 𝒱.map_comp, ← op_comp]
      exact congrArg (fun f => 𝒱.map (Quiver.Hom.op f)) (hom_zeroIndex_ext _ _)
    simp only [degenerate, φ, Category.assoc]
    rw [← comp_whiskerRight, ← CategoryTheory.Functor.map_comp, h']
  rw [e₁, hb']
  refine (congrArg (θ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hl))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hI).trans (Category.id_comp _))

/-- The points of the `Γ`-object of composite algebras in rows are the composite algebras of strong
arrows. -/
theorem bijOn_family {ι : Y ⟶ rowsAmbient 𝒱 n} (h : IsAlgRowsEmbedding π ι) (k : SegalGamma)
    (K : Fin (n + 1 + m) → SimplexCategory) :
    Set.BijOn (fun y => family (chainMap (((ι.app k).app (op K)).app _ y))) Set.univ
      {F | ∃ M, M ≫ (strongArrows π _ _).ι = F ∧ ∀ v, IsCompositeAt π F v} := by
  refine ⟨fun y _ => ?_, fun y _ y' _ e => ?_, ?_⟩
  · obtain ⟨G, hG⟩ := (exists_cell_iff h _).1 ⟨y, rfl⟩
    obtain ⟨M, hM, hv⟩ := exists_strongArrows G
    rw [hM] at hv
    rw [hG] at hM hv
    exact ⟨M, hM, hv⟩
  · obtain ⟨G, hG⟩ := (exists_cell_iff h _).1 ⟨y, rfl⟩
    obtain ⟨G', hG'⟩ := (exists_cell_iff h _).1 ⟨y', rfl⟩
    have hm := (h k K).1
    have hinj : Function.Injective (((ι.app k).app (op K)).app (op ⦋0⦌)) :=
      (mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 hm) (op ⦋0⦌))
    refine hinj (chainMap.injective (hG.symm.trans (Eq.trans ?_ hG')))
    have e' : family (G ≫ rowMaps π n k _ _) = family (G' ≫ rowMaps π n k _ _) :=
      (congrArg family hG).trans (e.trans (congrArg family hG').symm)
    rw [← ofFamily_family _ _ (uncurry_comp_powerMaps rowAlg_le G), e',
      ofFamily_family _ _ (uncurry_comp_powerMaps rowAlg_le G')]
  · rintro F ⟨M, rfl, hF⟩
    obtain ⟨G, hG⟩ := exists_rowAlg_of_strongArrows
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      (fun c hc => exists_rowAlg_degenerate h K hc) M hF
    obtain ⟨y, hy⟩ := (exists_cell_iff h (chainMap.symm (G ≫ rowMaps _ _ _ _ _))).2
      ⟨G, (chainMap.apply_symm_apply _).symm⟩
    refine ⟨y, trivial, ?_⟩
    refine (congrArg (fun x => family (chainMap x)) hy).trans ?_
    refine (congrArg family (chainMap.apply_symm_apply _)).trans ?_
    rw [hG]
    exact family_ofFamily _ _

end ComparisonTheorems.TCPresentation.StrongArrows
