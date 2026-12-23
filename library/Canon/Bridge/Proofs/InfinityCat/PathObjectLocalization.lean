import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization.FrameSpace
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Comparison
import Canon.Lemmas.InfinityCat.LocalizationBridge

/-!
# Simplicial categories with powers as localisations

Let `C` be a simplicial category whose coherent nerve is a quasicategory and which has powers by
simplices, and let `W` be a class of maps that contains the projections of the powers and becomes
invertible in the coherent nerve.  Then the map from the nerve of the underlying category to the
coherent nerve is the localisation at `W`.

See more: Lurie, *Higher algebra*, 1.3.4.7; Dwyer and Kan, *Function complexes in homotopical
algebra*.

## Main results

* `CoherentNerve.isLocalizationAt_ofNerve_of_powers`
* `CoherentNerve.isLocalization_ofNerve_of_powers`
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite

noncomputable section

namespace InfinityCat

open CobordismGeneral.Localisation

variable {A B V : SSet.{u}}

/-- A family pulled back along a map. -/
def FrameFamily.comap (φ : FrameFamily B V) (h : A ⟶ B) : FrameFamily A V where
  map m a := φ.map m (h.app m a)
  naturality θ a := by rw [NatTrans.naturality_apply h θ a, φ.naturality]
  inverts m a := φ.inverts m (h.app m a)

variable [Quasicategory V]

omit [Quasicategory V] in
/-- Pulling back is restricting along the simplices. -/
theorem frameFamilyMap_comap (φ : FrameFamily B V) (h : A ⟶ B) :
    frameFamilyMap (φ.comap h) = rowZeroMap h ≫ frameFamilyMap φ := by
  refine NatTrans.ext (funext fun m => ?_)
  refine (cancel_mono (core _).ι).1 ?_
  refine (cancel_mono (frameMaps V m.unop.len).ι).1 ?_
  show MonoidalClosed.curry ((φ.comap h).evalMap m) =
    (rowZeroMap h).app m ≫ MonoidalClosed.curry (φ.evalMap m)
  rw [← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry (SSet.hom_ext fun l => ?_)
  exact ConcreteCategory.hom_ext _ _ fun p => rfl

variable [Quasicategory A] (ρ : frameSpace V ⟶ classifyingDiagram V)

/-- Homotopic families give naturally equivalent maps. -/
theorem natEquiv_rectify {φ φ' : FrameFamily A V} (H : FrameFamily.Homotopy φ φ') :
    NatEquiv (diagonalMap (frameFamilyMap φ ≫ ρ)) (diagonalMap (frameFamilyMap φ' ≫ ρ)) := by
  refine natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_diagonalMap
    (frameFamilyHomotopy H ≫ ρ) (fun j => ?_) fun j => ?_)
  · rw [NatTrans.comp_app, ← Category.assoc, ι₀_frameFamilyHomotopy]
    rfl
  · rw [NatTrans.comp_app, ← Category.assoc, ι₁_frameFamilyHomotopy]
    rfl

/-- Rectifying the family of a map gives the map. -/
theorem natEquiv_rectify_ofMap
    (hρ : SSet.π₀.mk (Canon.mapSpace.ofHom (frameComparison V ≫ ρ)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (𝟙 (classifyingDiagram V)))) (g : A ⟶ V) :
    NatEquiv (diagonalMap (frameFamilyMap (FrameFamily.ofMap g) ≫ ρ)) g := by
  obtain ⟨H, H₀, H₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq
    ((isInjectivelyFibrant_classifyingDiagram :
      Canon.IsInjectivelyFibrant (classifyingDiagram V : SimplexCategoryᵒᵖ ⥤ SSet.{u}))) hρ
  refine natEquiv_of_areNaturallyEquivalent ?_
  rw [frameFamilyMap_ofMap]
  refine (congrArg (AreNaturallyEquivalent _)
    (diagonalMap_rowZeroMap_classifyingRow g)).mp ?_
  refine areNaturallyEquivalent_diagonalMap
    (Functor.whiskerRight (rowZeroMap g ≫ classifyingRow V) (tensorRight (Δ[1] : SSet.{u})) ≫ H)
    (fun j => ?_) fun j => ?_
  · show ι₀ ≫ (rowZeroMap g ≫ classifyingRow V).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₀_comp_assoc, H₀]
    simp
  · show ι₁ ≫ (rowZeroMap g ≫ classifyingRow V).app j ▷ Δ[1] ≫ H.app j = _
    rw [ι₁_comp_assoc, H₁]
    simp

end InfinityCat

namespace CoherentNerve

open InfinityCat InfinityCat.LocalizationExistence CobordismGeneral.Localisation

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {V : SSet.{max u v}}
  [Quasicategory V] (P : Powers C) (g : nerve C ⟶ V)

omit [SimplicialCategory C] in
/-- An edge is inverted when its composite with an inverted one is. -/
theorem isInvertibleEdge_app_of_comp {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)
    (hb : IsInvertibleEdge (Edge.mk' (g.app (op ⦋1⦌) (ComposableArrows.mk₁ b))))
    (hab : IsInvertibleEdge (Edge.mk' (g.app (op ⦋1⦌) (ComposableArrows.mk₁ (a ≫ b))))) :
    IsInvertibleEdge (Edge.mk' (g.app (op ⦋1⦌) (ComposableArrows.mk₁ a))) := by
  rw [isInvertibleEdge_iff_isEquivalenceEdge] at hb hab ⊢
  let T : (nerve C) _⦋2⦌ := ComposableArrows.mk₂ a b
  have h₀ : V.δ 0 (g.app _ T) = g.app (op ⦋1⦌) (ComposableArrows.mk₁ b) :=
    (δ_naturality_apply g 0 T).symm.trans
      (congrArg (g.app _) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have h₁ : V.δ 1 (g.app _ T) = g.app (op ⦋1⦌) (ComposableArrows.mk₁ (a ≫ b)) :=
    (δ_naturality_apply g 1 T).symm.trans
      (congrArg (g.app _) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have h₂ : V.δ 2 (g.app _ T) = g.app (op ⦋1⦌) (ComposableArrows.mk₁ a) :=
    (δ_naturality_apply g 2 T).symm.trans
      (congrArg (g.app _) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  exact h₂ ▸ (Canon.isEquivalenceEdge_triangle (g.app _ T) (h₀ ▸ hb)).2 (h₁ ▸ hab)

variable (hP : ∀ (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)),
  IsInvertibleEdge (Edge.mk' (g.app (op ⦋1⦌) (ComposableArrows.mk₁ (P.proj Y m t)))))

include hP in
/-- A map that inverts the projections inverts the frames' edges that fix the vertex. -/
theorem invertsEdges_frameFunctor {n : ℕ}
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) :
    InvertsEdges (Frame.fixedEdges n) (frameNerveMap (P.frameFunctor σ) ≫ g) := by
  intro e he
  obtain ⟨⟨m, i⟩, ⟨m', i'⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : i = i' := he
  refine (invertsEdge_iff (𝟙 V) _).1 ?_
  refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_app_of_comp g
    ((P.frameFunctor σ).map f) (P.proj _ m' 0) (hP _ _ _) ?_)
  · exact congrArg (g.app (op ⦋1⦌))
      (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ ((P.frameFunctor σ).map f))
        (G := (frameNerveMap (P.frameFunctor σ)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · rw [P.frameFunctor_map_proj σ f 0]
    exact hP _ _ _

/-- The family of maps out of frames given by a map out of the nerve. -/
def powerFamily : FrameFamily (SimplicialNerve C) V where
  map _ σ := frameNerveMap (P.frameFunctor σ) ≫ g
  naturality {m m'} θ σ := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ g) (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_)
    exact congrArg (fun F => (c : ComposableArrows _ l.unop.len) ⋙ F)
      (P.frameFunctor_comp σ θ.unop.toOrderHom)
  inverts _ σ := invertsEdges_frameFunctor P g hP σ

/-- The diagonals give a homotopy of families on the nerve. -/
def diagFamilyHomotopy :
    FrameFamily.Homotopy (FrameFamily.ofMap g)
      ((powerFamily P g hP).comap (ofNerve C)) where
  map _ x := P.diagHomotopy x ≫ g
  naturality θ x := by
    exact (congrArg (· ≫ g)
      (P.nerveMap_whiskerRight_diagHomotopy θ.unop.toOrderHom x)).symm.trans
      (Category.assoc _ _ _)
  ι₀_map m x := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (P.ι₀_diagHomotopy x))).trans ?_
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply g
      (stdSimplex.objEquiv ((Frame.toSimplex m.unop.len).app l c)).op x)
    refine congrArg (g.app l) ?_
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl
  ι₁_map m x := by
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (P.ι₁_diagHomotopy x))
  invertible m x k := by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
    refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_app_of_comp g
      (P.diag ((x : ComposableArrows C _).obj a.index) a.len) (P.proj _ a.len 0) (hP _ _ _) ?_)
    · exact ((component_comp (P.diagHomotopy x) g _).trans
        (congrArg (g.app _) (P.component_diagHomotopy x a))).symm
    · rw [P.diag_proj]
      refine isInvertibleEdge_of_edge_eq ?_ ((InfinityCat.isInvertibleEdge_id
        (nerveEquiv.symm ((x : ComposableArrows C _).obj a.index))).map g)
      exact congrArg (g.app _) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable [Quasicategory (SimplicialNerve C)]

omit [Quasicategory (SimplicialNerve C)] in
include hP in
/-- A map out of the nerve that inverts the projections factors through the coherent nerve. -/
theorem exists_natEquiv_ofNerve_comp :
    ∃ r : SimplicialNerve C ⟶ V, NatEquiv (ofNerve C ≫ r) g := by
  obtain ⟨ρ, hρ⟩ := exists_frameRectification V
  refine ⟨diagonalMap (frameFamilyMap (powerFamily P g hP) ≫ ρ), ?_⟩
  have h := natEquiv_rectify ρ (diagFamilyHomotopy P g hP)
  rw [frameFamilyMap_comap, Category.assoc, diagonalMap_rowZeroMap] at h
  exact natEquiv_trans (natEquiv_symm h) (natEquiv_rectify_ofMap ρ hρ g)

variable (r : SimplicialNerve C ⟶ V)
  (hS : ∀ (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)), IsInvertibleEdge
    (Edge.mk' ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (P.proj Y m t)))))

omit [Quasicategory V] [Quasicategory (SimplicialNerve C)] in
include hS in
/-- A map out of the coherent nerve inverts the projections. -/
theorem isInvertibleEdge_proj_comp (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)) :
    IsInvertibleEdge (Edge.mk' ((ofNerve C ≫ r).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (P.proj Y m t)))) :=
  isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (P.proj Y m t)))).map r) rfl
    ((hS Y m t).map r)

/-- The mixed simplices give a homotopy of families on the coherent nerve. -/
def mixFamilyHomotopy :
    FrameFamily.Homotopy (powerFamily P (ofNerve C ≫ r) (isInvertibleEdge_proj_comp P r hS))
      (FrameFamily.ofMap r) where
  map _ σ := P.mix σ ≫ r
  naturality θ σ := by
    exact (congrArg (· ≫ r)
      (P.nerveMap_whiskerRight_mix σ θ.unop.toOrderHom)).symm.trans (Category.assoc _ _ _)
  ι₀_map m σ := by
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (P.ι₀_mix σ))).trans
      (Category.assoc _ _ _)
  ι₁_map m σ := by
    refine (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (P.ι₁_mix σ))).trans
      (Category.assoc _ _ _)).trans ?_
    refine congrArg (Frame.toSimplex m.unop.len ≫ ·) ?_
    exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm))
  invertible m σ k := by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
    refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_proj_comp P r hS
      ((show EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (m.unop.len + 1)))) C from σ).obj ⟨⟨a.index⟩⟩) a.len 0)
    exact ((component_comp (P.mix σ) r _).trans
      (congrArg (r.app _) (P.component_mix σ a))).symm

include P hS in
/-- Maps out of the coherent nerve are naturally equivalent when their restrictions to the nerve
are. -/
theorem natEquiv_of_ofNerve_comp {r' : SimplicialNerve C ⟶ V}
    (h : NatEquiv (ofNerve C ≫ r) (ofNerve C ≫ r')) : NatEquiv r r' := by
  obtain ⟨ρ, hρ⟩ := exists_frameRectification V
  obtain ⟨K, K₀, K₁, hK⟩ := areNaturallyEquivalent_of_natEquiv h
  let H : FrameFamily.Homotopy
      (powerFamily P (ofNerve C ≫ r) (isInvertibleEdge_proj_comp P r hS))
      (powerFamily P (ofNerve C ≫ r') (isInvertibleEdge_proj_comp P r' hS)) :=
    { map := fun _ σ => frameNerveMap (P.frameFunctor σ) ▷ Δ[1] ≫ K
      naturality := fun {m m'} θ σ => by
        rw [← comp_whiskerRight_assoc]
        refine congrArg (fun f => f ▷ Δ[1] ≫ K)
          (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_)
        exact congrArg (fun F => (c : ComposableArrows _ l.unop.len) ⋙ F)
          (P.frameFunctor_comp σ θ.unop.toOrderHom)
      ι₀_map := fun m σ => by
        rw [ι₀_comp_assoc, K₀]
        rfl
      ι₁_map := fun m σ => by
        rw [ι₁_comp_assoc, K₁]
        rfl
      invertible := fun m σ k =>
        isInvertibleEdge_of_edge_eq rfl (hK ((frameNerveMap (P.frameFunctor σ)).app _ k)) }
  have e₁ := natEquiv_trans (natEquiv_symm (natEquiv_rectify ρ (mixFamilyHomotopy P r hS)))
    (natEquiv_rectify ρ H)
  have e₂ := natEquiv_rectify ρ (mixFamilyHomotopy P r' hS)
  exact natEquiv_trans (natEquiv_symm (natEquiv_rectify_ofMap ρ hρ r))
    (natEquiv_trans e₁ (natEquiv_trans e₂ (natEquiv_rectify_ofMap ρ hρ r')))

omit P g hP r hS in
/-- The map from the nerve of a simplicial category with powers to the coherent nerve is the
localisation, in homotopy categories of functors, at a class of maps that contains the
projections of the powers and becomes invertible in the coherent nerve. -/
theorem isLocalizationAt_ofNerve_of_powers (P : Powers C) (W : MorphismProperty C)
    (hW : ∀ (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)), W (P.proj Y m t))
    (hinv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      IsInvertibleEdge (Edge.mk' ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))) :
    IsLocalizationAt (· ∈ {e : (nerve C) _⦋1⦌ | W (e : ComposableArrows C 1).hom}) (ofNerve C) := by
  refine isLocalizationAt_of_extension ?_ ?_ ?_
  · intro e he
    obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact (invertsEdge_iff (𝟙 _) _).1 (hinv f he)
  · intro E _ g hg
    exact exists_natEquiv_ofNerve_comp P g fun Y m t => isInvertibleEdge_mk' (hg _ (hW Y m t))
  · intro E _ r r' h
    exact natEquiv_of_ofNerve_comp P r (fun Y m t => hinv _ (hW Y m t)) h

omit P g hP r hS in
/-- The map from the nerve of a simplicial category with powers to the coherent nerve is the
localisation at a class of maps that contains the projections of the powers and becomes
invertible in the coherent nerve. -/
theorem isLocalization_ofNerve_of_powers (P : Powers C) (W : MorphismProperty C)
    (hW : ∀ (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)), W (P.proj Y m t))
    (hinv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      IsInvertibleEdge (Edge.mk' ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))) :
    InfinityCat.IsLocalization (ofNerve C)
      {e : (nerve C) _⦋1⦌ | W (e : ComposableArrows C 1).hom} :=
  isLocalization_of_isLocalizationAt_mem (isLocalizationAt_ofNerve_of_powers P W hW hinv)

end CoherentNerve
