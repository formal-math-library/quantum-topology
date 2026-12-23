import Canon.Bridge.Proofs.FactorizationHomology.Finality.MappingSimplexEnlarge
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SliceColimit
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Factorisation

/-!
# Cofinality of the arrows in a slice

For a growing family of arrows to a vertex the simplices of the slice with, at each vertex, values
to the last vertex factoring through the arrow there enlarge the mapping simplex of the landing
parts, and contract onto the arrows.  So the arrows are cofinal in the part of the slice with
vertices in a class if the maps factoring through them model the spaces of maps from the class.

## Main definitions

* `SSet.coneSlice.landingGraph`, `SSet.coneSlice.graphSection`,
  `SSet.coneSlice.graphContraction`

## Main results

* `SSet.coneSlice.isCofinal_arrowsMap_of_cover`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CartesianMonoidalCategory (fst snd)

universe w v

noncomputable section

namespace SSet.coneSlice

open overVertex (fullSlice forget)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m m' : SimplexCategoryᵒᵖ}
  {y : (SimplicialNerve C) _⦋0⦌} {T : SSet.{max w v}} (G : T _⦋0⦌ → Arrow (point y))
  (Q : (SimplicialNerve C) _⦋0⦌ → Prop)

/-- The pairs of a simplex of the index and one of the slice with values from each vertex to the
last one factoring through the arrow at that vertex. -/
def landingGraph : (T ⊗ (fullSlice y Q : SSet.{max w v})).Subcomplex where
  obj m := {z | ∀ (a : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L),
    leg z.2.1 p ∈ (factorPart (arrowsAt G z.1 a) _).obj L}
  map {m m'} g z hz a L p := by
    show leg ((overVertex y).map g z.2.1) p ∈
      (factorPart (arrowsAt G (T.map g z.1) a) _).obj L
    rw [arrowsAt_map]
    exact leg_map_mem g a (hz _ L) p

variable {G} {Q}

theorem mappingSimplex_le_landingGraph :
    mappingSimplex (landingFamily G Q) ≤ landingGraph G Q :=
  fun _ _ hz a L p ↦ hz a a L p

/-- The maps factoring through an arrow of a chain factor through the later ones. -/
theorem IsArrowChain.factorPart_le {G' : Fin (m.unop.len + 1) → Arrow (point y)}
    (hG : IsArrowChain G') {a b : Fin (m.unop.len + 1)} (h : a ≤ b) (A : C) :
    factorPart (G' a) A ≤ factorPart (G' b) A := fun L f hf ↦ by
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g, hg⟩ := hG a b h L
  exact ⟨sComp f' g, (sComp_assoc _ _ _).trans (congrArg (sComp f') hg)⟩

theorem isRaisable_landingGraph (hG : IsGrowing G) :
    mappingSimplex.IsRaisable (landingGraph G Q) := fun {n} t {m} θ θ' hθ x hx a L p ↦ by
  have h : leg x.1 p ∈ (factorPart (arrowsAt G (T.map θ.op t) a) _).obj L := hx a L p
  show leg x.1 p ∈ (factorPart (arrowsAt G (T.map θ'.op t) a) _).obj L
  rw [arrowsAt_map (m := op ⦋n⦌)] at h ⊢
  exact (hG.isArrowChain (m := op ⦋n⦌) t).factorPart_le (hθ a) _ _ h

theorem isBoundedBy_landingGraph :
    mappingSimplex.IsBoundedBy (landingGraph G Q) (landingFamily G Q) := fun m v x hx a L p ↦ by
  have h : leg x.1 p ∈ (factorPart (arrowsAt G
    (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) a) _).obj L := hx a L p
  rwa [show arrowsAt G (T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v) a = G v from by
    show G _ = G v
    rw [← T.map_comp_apply, ← op_comp,
      Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, T.map_id_apply]] at h

variable (hG : IsGrowing G) (hQ : ∀ t z, point z = (G t).obj → Q z)

include hG in
theorem factorsChain_of_graph (z : (landingGraph G Q : SSet.{max w v}).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) : FactorsChain (arrowsAt G z.1.1) z.1.2.1 e := by
  intro a b L r ha hb
  refine (hG.isArrowChain z.1.1).factorPart_le ?_ _ _ (z.2 a L r)
  by_contra hab
  have hb₀ : (stdSimplex.objEquiv e).toOrderHom b = 0 :=
    le_antisymm (((stdSimplex.objEquiv e).toOrderHom.monotone (not_le.1 hab).le).trans ha.le)
      (Fin.zero_le _)
  exact (Fin.castSucc_lt_last b).ne
    (((overVertex.collapseExtend_castSucc _ b).trans (if_pos hb₀)).symm.trans hb)

/-- The arrows of the index, in the graph. -/
def graphSection : T ⟶ (landingGraph G Q : SSet.{max w v}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (𝟙 T) (arrowsMap hG hQ)) (by
    rintro m - ⟨t, rfl⟩ a L p
    exact leg_chainContract_mem (hG.isArrowChain t) (factorsChain_oneTime _ _) a
      (fun _ _ ha ↦ absurd ha (by simp [oneTime]))
      (fun _ L ↦ ⟨sId _ L, sId_comp _⟩) p)

theorem graphSection_snd :
    graphSection hG hQ ≫ (landingGraph G Q).ι ≫ snd T _ = arrowsMap hG hQ :=
  rfl

/-- The contraction of the graph, in the slice. -/
def graphContractionSnd : (landingGraph G Q : SSet.{max w v}) ⊗ Δ[1] ⟶
    (fullSlice y Q : SSet.{max w v}) where
  app m := ↾fun z ↦ ⟨chainContract (arrowsAt G z.1.1.1) z.1.1.2.1 z.2 (hG.isArrowChain _)
      (factorsChain_of_graph hG z.1 z.2),
    chainContract_mem_fullSlice (hG.isArrowChain _) _ (fun _ x hx ↦ hQ _ x hx)
      fun a _ ↦ z.1.1.2.2 a⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| by
    refine Eq.trans ?_ (map_chainContract g (hG.isArrowChain z.1.1.1)
      (factorsChain_of_graph hG z.1 z.2) fun a b L p ht hb ↦ ?_).symm
    · exact chainContract_congr (arrowsAt_map G g z.1.1.1) rfl rfl (hG.isArrowChain _)
        (factorsChain_of_graph hG ((landingGraph G Q : SSet.{max w v}).map g z.1)
          ((Δ[1] : SSet.{max w v}).map g z.2))
    · have h := factorsChain_of_graph hG ((landingGraph G Q : SSet.{max w v}).map g z.1)
        ((Δ[1] : SSet.{max w v}).map g z.2) a b L p ht hb
      exact (congrArg (fun G' : Fin (m'.unop.len + 1) → Arrow (point y) ↦
        _ ∈ (factorPart (G' b) _).obj L) (arrowsAt_map G g z.1.1.1)).mp h

/-- The contraction of the graph onto the arrows. -/
def graphContraction : (landingGraph G Q : SSet.{max w v}) ⊗ Δ[1] ⟶
    (landingGraph G Q : SSet.{max w v}) :=
  Subcomplex.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ (landingGraph G Q).ι ≫ fst T _)
    (graphContractionSnd hG hQ)) (by
    rintro m - ⟨⟨z, e⟩, rfl⟩ a L p
    exact leg_chainContract_mem (hG.isArrowChain _) (factorsChain_of_graph hG z e) a
      (fun L p _ ↦ z.2 a L p) (fun _ L ↦ ⟨sId _ L, sId_comp _⟩) p)

theorem graphContraction_app_val (z : (landingGraph G Q : SSet.{max w v}).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) :
    ((graphContraction hG hQ).app m (z, e)).1.2.1 = chainContract (arrowsAt G z.1.1) z.1.2.1 e
      (hG.isArrowChain _) (factorsChain_of_graph hG z e) :=
  rfl

theorem graphContraction_app_fst (z : (landingGraph G Q : SSet.{max w v}).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) :
    ((graphContraction hG hQ).app m (z, e)).1.1 = z.1.1 :=
  rfl

theorem graphSection_app_fst (t : T.obj m) : ((graphSection hG hQ).app m t).1.1 = t :=
  rfl

theorem graphSection_app_val (t : T.obj m) :
    ((graphSection hG hQ).app m t).1.2.1 = arrowChain (arrowsAt G t) (hG.isArrowChain t) :=
  rfl

theorem graphContraction_app_one (z : (landingGraph G Q : SSet.{max w v}).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 1) :
    ((graphContraction hG hQ).app m (z, e)).1.2.1 = ((graphSection hG hQ).app m z.1.1).1.2.1 :=
  chainContract_one (hG.isArrowChain _) _ (factorsChain_of_graph hG z e)
    (factorsChain_oneTime _ _) he

/-- The arrows are a right anodyne part of the graph. -/
theorem rightAnodyne_graphSection : rightAnodyne (graphSection hG hQ) := by
  let σ := graphSection hG hQ
  have hs : σ ≫ (landingGraph G Q).ι ≫ fst T _ = 𝟙 T := rfl
  have : Mono σ := mono_of_mono_fac hs
  have hext : ∀ {m : SimplexCategoryᵒᵖ} (z z' : (landingGraph G Q : SSet.{max w v}).obj m),
      z.1.1 = z'.1.1 → z.1.2.1 = z'.1.2.1 → z = z' :=
    fun _ _ h₁ h₂ ↦ Subtype.ext (Prod.ext h₁ (Subtype.ext h₂))
  suffices rightAnodyne (Subcomplex.range σ).ι by
    show rightAnodyne σ
    rw [← Subfunctor.toRange_ι σ]
    exact (rightAnodyne.cancel_left_of_respectsIso _ _).2 this
  refine rightAnodyne_of_deformation _ (graphContraction hG hQ) ?_ ?_
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      hext ((graphContraction hG hQ).app m
        ((ι₀ : (landingGraph G Q : SSet.{max w v}) ⟶ _).app m z)) z rfl ?_
    exact chainContract_zero (hG.isArrowChain _) (factorsChain_of_graph hG z _) fun _ ↦ rfl
  · rintro m ⟨z, e⟩ hz
    obtain ⟨-, he⟩ | ⟨⟨t, rfl⟩, -⟩ := hz
    · refine ⟨z.1.1, hext (σ.app m z.1.1) ((graphContraction hG hQ).app m (z, e))
        ((graphSection_app_fst hG hQ _).trans (graphContraction_app_fst hG hQ z e).symm) ?_⟩
      refine (graphContraction_app_one hG hQ z e fun i ↦ ?_).symm
      by_contra hne
      refine he (Set.eq_univ_of_forall fun j ↦ ?_)
      fin_cases j
      · exact Or.inl ⟨i, ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right hne).trans rfl⟩
      · exact Or.inr rfl
    · refine ⟨t, hext (σ.app m t) ((graphContraction hG hQ).app m (σ.app m t, e))
        (graphContraction_app_fst hG hQ _ e).symm ?_⟩
      refine Eq.symm ((graphContraction_app_val hG hQ _ e).trans ?_)
      exact (chainContract_congr rfl (graphSection_app_val hG hQ t) rfl (hG.isArrowChain _)
        (factorsChain_of_graph hG (σ.app m t) e)).trans
          ((chainContract_arrowChain (hG.isArrowChain t) _).trans
            (graphSection_app_val hG hQ t).symm)

variable [Quasicategory (SimplicialNerve C)]

include hG in
/-- Arrows whose images model the spaces of maps from the vertices in a class are cofinal in the
part of the slice with vertices in it. -/
theorem isCofinal_arrowsMap_of_cover
    (hmono : ∀ (e : T _⦋1⦌) (A : C), factorPart (G (T.δ 1 e)) A ≤ factorPart (G (T.δ 0 e)) A)
    (x : T _⦋0⦌ → (SimplicialNerve C) _⦋0⦌) (hx : ∀ t, point (x t) = (G t).obj)
    (hK : ∀ z, KanComplex (homSpace z y))
    (hKG : ∀ t z, KanComplex (upPart.{w} (factorPart (G t) (point z)) : SSet.{max w v}))
    (hcover : ∀ z, Q z → Canon.IsWeakEquivalence
      ((mappingSimplex fun t ↦ upPart.{w} (factorPart (G t) (point z))).ι ≫
        snd T (homSpace z y))) :
    IsCofinal (arrowsMap hG hQ) := by
  have := quasicategory_fullSubcomplex (X := SimplicialNerve C) Q
  rw [← graphSection_snd hG hQ]
  refine (isCofinal_of_rightAnodyne (rightAnodyne_graphSection hG hQ)).comp
    (mappingSimplex.isCofinal_snd_of_enlargement isRightFibration_toPart_fullSlice
      (landingFamily_mono hG) (fun t ↦ ?_) (fun a ↦ ?_) mappingSimplex_le_landingGraph
      (isRaisable_landingGraph hG) isBoundedBy_landingGraph)
  · show IsRightFibration_o ((landingIn (Q := Q) (factorPart (G t))).ι ≫
      toPart (fullSlice y Q) le_rfl)
    rw [← landingInIso_hom_toPart (G t)]
    exact IsRightFibration_o.comp (fun _ _ _ ↦ inferInstance)
      (isRightFibration_toPart_arrowPart (hx t))
  · have hQa : Q (underVertex a) := by
      have h := (yonedaEquiv a).2 0
      rwa [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _),
        Functor.map_id_apply] at h
    have := hK (underVertex a)
    refine (mappingSimplex.isWeakEquivalence_snd_iff_of_map
      (upPart_le_preimage_fibreUnit a fun t ↦ factorPart (G t)) (fun e _ _ hf ↦ hmono e _ _ hf)
      (fun e _ _ hσ ↦ landingFamily_mono hG e _ hσ) (isWeakEquivalence_fibreUnit a)
      fun t ↦ ?_).1 (hcover _ hQa)
    have := hKG t (underVertex a)
    exact isWeakEquivalence_fibreMap_fibreUnit a (fun t ↦ factorPart (G t)) t

end SSet.coneSlice

end
