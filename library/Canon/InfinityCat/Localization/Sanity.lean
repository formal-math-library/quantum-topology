import Canon.InfinityCat.Localization
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.FullSubcomplex.Sanity
import Canon.Lemmas.InfinityCat.ArrowCollapse
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Tests for localisations of infinity-categories

The identity of a quasicategory is a localisation at every set of invertible edges and at no set
with another edge; a localisation inverts the chosen edges; the map from the nerve of
`{0 < 1}` to a point inverts all edges of the empty set and is no localisation at it; it is the
localisation at all the edges.

A functor inverting the edges factors through a localisation, uniquely up to natural equivalence;
so two localisations at the same edges have equivalent targets, and a localisation of a
quasicategory at invertible edges is an equivalence.  The map to the nerve of the homotopy
category is thus in general no localisation at the empty set.
-/

namespace InfinityCat

namespace LocalizationSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

universe u

variable {C D : SSet.{u}}

/-- The functor named by a vertex of the simplicial set of functors is the one curried to it. -/
theorem vertex_functor (G : C ⟶ D) :
    lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
      uncurry (yonedaEquiv.symm (yonedaEquiv (curry (fst C Δ[0] ≫ G)))) = G := by
  rw [Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc, lift_fst, Category.id_comp]

/-- A functor lies among the inverting functors exactly when it inverts each chosen edge. -/
theorem mem_invertingFunctors_iff (W : Set (C _⦋1⦌)) (G : C ⟶ D) :
    yonedaEquiv (curry (fst C Δ[0] ≫ G)) ∈ invertingFunctors W D ↔
      ∀ e ∈ W, InvertsEdge G e := by
  simp only [invertingFunctors, Set.mem_setOf_eq, vertex_functor]

/-- The identity of a quasicategory is a localisation at any set of invertible edges. -/
theorem isLocalization_id [Quasicategory C] (W : Set (C _⦋1⦌))
    (hW : ∀ e ∈ W, IsInvertibleEdge (Edge.mk' e)) : IsLocalization (𝟙 C) W := by
  refine ⟨inferInstance, fun E hE => ?_⟩
  have := hE
  have hall : ∀ g, g ∈ invertingFunctors W E := fun g e he =>
    EquivalenceSanity.isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' e).map
        (lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫ uncurry (yonedaEquiv.symm g))) rfl
      (EquivalenceSanity.isInvertibleEdge_map (hW e he) _)
  have := FullSubcomplexSanity.quasicategory (X := (ihom C).obj E) (P := invertingFunctors W E)
  let e : (ihom C).obj E ≅ (fullSubcomplex ((ihom C).obj E) (invertingFunctors W E) : SSet.{u}) :=
    { hom := Subcomplex.lift (𝟙 _) (fun _ x _ v => hall _)
      inv := (fullSubcomplex _ _).ι
      hom_inv_id := rfl
      inv_hom_id := rfl }
  refine ⟨e.hom, ?_, EquivalenceSanity.isEquivalence_of_iso e⟩
  rw [pre_id, NatTrans.id_app]
  rfl

/-- A localisation carries every chosen edge to an invertible edge. -/
theorem invertsEdge_of_isLocalization {f : C ⟶ D} {W : Set (C _⦋1⦌)}
    (h : IsLocalization f W) {e : C _⦋1⦌} (he : e ∈ W) : InvertsEdge f e := by
  obtain ⟨R, hR, -⟩ := h.2 D h.1
  have hv := (R.app _ (yonedaEquiv (curry (fst D Δ[0] ≫ 𝟙 D)))).2
  have hv' := (FullSubcomplexSanity.vertex_mem_iff _).1 hv
  have key : ((fullSubcomplex ((ihom C).obj D) (invertingFunctors W D)).ι.app _
      (R.app _ (yonedaEquiv (curry (fst D Δ[0] ≫ 𝟙 D))))) =
      yonedaEquiv (curry (fst C Δ[0] ≫ f)) := by
    have h1 : yonedaEquiv (curry (fst D Δ[0] ≫ 𝟙 D) ≫ R ≫
        (fullSubcomplex _ (invertingFunctors W D)).ι) =
        yonedaEquiv (curry (fst C Δ[0] ≫ f)) := by
      rw [hR, curry_pre_app, ← Category.assoc, whiskerRight_fst, Category.assoc, Category.comp_id]
    rw [yonedaEquiv_comp] at h1
    exact h1
  exact (mem_invertingFunctors_iff W f).1 (key ▸ hv') e he

/-- The identity of a quasicategory is a localisation at `W` only if each edge in `W` is
invertible. -/
theorem isInvertibleEdge_of_isLocalization_id {W : Set (C _⦋1⦌)}
    (h : IsLocalization (𝟙 C) W) {e : C _⦋1⦌} (he : e ∈ W) : IsInvertibleEdge (Edge.mk' e) :=
  EquivalenceSanity.isInvertibleEdge_of_edge_eq rfl (invertsEdge_of_isLocalization h he)

/-- The identity of the nerve of `{0 < 1}` is no localisation at the arrow `0 ⟶ 1`. -/
theorem not_isLocalization_id_arrow :
    ¬ IsLocalization (𝟙 (nerve (Fin 2))) {(nerve.edgeMk (homOfLE (zero_le_one' (Fin 2)))).edge} := by
  intro h
  have h1 : IsIso (homOfLE (zero_le_one' (Fin 2))) :=
    (EquivalenceSanity.isInvertibleEdge_nerve_iff _).1
      (EquivalenceSanity.isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (nerve.edgeMk (homOfLE (zero_le_one' (Fin 2)))).edge) rfl
        (isInvertibleEdge_of_isLocalization_id h (Set.mem_singleton _)))
  exact absurd (leOfHom (inv (homOfLE (zero_le_one' (Fin 2))))) (by decide)

/-- Evaluation of functors at an object. -/
noncomputable def evalObj {C E : SSet.{u}} (c : C _⦋0⦌) : (ihom C).obj E ⟶ E :=
  lift (const c) (𝟙 _) ≫ (ihom.ev C).app E

/-- Precomposition followed by evaluation at an object is evaluation at its image. -/
theorem pre_evalObj {C D E : SSet.{u}} (f : C ⟶ D) (c : C _⦋0⦌) :
    (pre f).app E ≫ evalObj c = evalObj (f.app _ c) := by
  have h1 : lift (const c) ((pre f).app E) = lift (const c) (𝟙 _) ≫ (C ◁ (pre f).app E) := by
    rw [lift_whiskerLeft, Category.id_comp]
  have h2 : lift (const (f.app _ c)) (𝟙 ((ihom D).obj E)) = lift (const c) (𝟙 _) ≫ f ▷ _ := by
    rw [lift_whiskerRight, const_comp]
  rw [evalObj, evalObj, ← Category.assoc, comp_lift, comp_const, Category.comp_id, h1,
    Category.assoc, id_tensor_pre_app_comp_ev, h2, Category.assoc]

/-- The evaluation of the vertex named by a functor is the value of the functor. -/
theorem evalObj_vertex {C E : SSet.{u}} (G : C ⟶ E) (c : C _⦋0⦌) :
    (evalObj c).app _ (yonedaEquiv (curry (fst C Δ[0] ≫ G))) = G.app _ c := by
  have h : curry (fst C Δ[0] ≫ G) ≫ evalObj c = const (G.app _ c) := by
    rw [evalObj, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
    have h1 : lift (const c) (curry (fst C Δ[0] ≫ G)) =
        lift (const c) (𝟙 Δ[0]) ≫ (C ◁ curry (fst C Δ[0] ≫ G)) := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [h1, Category.assoc, ← uncurry_eq, uncurry_curry, ← Category.assoc, lift_fst, const_comp]
  refine (SSet.yonedaEquiv_comp (curry (fst C Δ[0] ≫ G)) (evalObj c)).symm.trans ?_
  rw [h]
  exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ => E.map θ.op (G.app _ c))
    (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply E _ _)

/-- The map from the nerve of `{0 < 1}` to a point inverts every edge of the empty set but is
no localisation at it. -/
theorem not_isLocalization_empty_collapse (f : nerve (Fin 2) ⟶ nerve (Fin 1)) :
    ¬ IsLocalization f ∅ := by
  intro h
  obtain ⟨R, hR, hE⟩ := h.2 (nerve (Fin 2)) inferInstance
  let g : ((ihom (nerve (Fin 2))).obj (nerve (Fin 2))) _⦋0⦌ :=
    yonedaEquiv (curry (fst (nerve (Fin 2)) Δ[0] ≫ 𝟙 (nerve (Fin 2))))
  let v : (fullSubcomplex ((ihom (nerve (Fin 2))).obj (nerve (Fin 2)))
      (invertingFunctors ∅ (nerve (Fin 2))) : SSet) _⦋0⦌ :=
    ⟨g, (FullSubcomplexSanity.vertex_mem_iff _).2 fun e he => absurd he (Set.notMem_empty e)⟩
  obtain ⟨x, e, he⟩ := EquivalenceSanity.exists_invertible_edge_of_isEquivalence hE v
  let F : Fin 2 → ((fullSubcomplex ((ihom (nerve (Fin 2))).obj (nerve (Fin 2)))
      (invertingFunctors ∅ (nerve (Fin 2))) : SSet) ⟶ nerve (Fin 2)) := fun i =>
    (fullSubcomplex _ _).ι ≫ evalObj (nerveEquiv.symm i)
  let p : Fin 2 → (nerve (Fin 2)) _⦋0⦌ := fun i => nerveEquiv.symm i
  have hsrc : ∀ i, (F i).app _ (R.app _ x) = (evalObj (f.app _ (p i))).app _ x := fun i => by
    have hcomp : R ≫ F i = evalObj (f.app _ (p i)) := by
      rw [← pre_evalObj f (p i), ← hR, Category.assoc]
    exact congrArg (fun φ : _ ⟶ nerve (Fin 2) => φ.app (Opposite.op ⦋0⦌) x) hcomp
  have htgt : ∀ i, (F i).app _ v = nerveEquiv.symm i := fun i =>
    evalObj_vertex (𝟙 (nerve (Fin 2))) _
  have h0 := EquivalenceSanity.le_of_isInvertibleEdge
    (EquivalenceSanity.isInvertibleEdge_map he (F 1))
  have h1 : nerveEquiv ((F 0).app _ (R.app _ x)) ≤ nerveEquiv ((F 0).app _ v) :=
    leOfHom (nerve.homEquiv (e.map (F 0)))
  rw [hsrc, htgt] at h0 h1
  have heq : f.app (Opposite.op ⦋0⦌) (p 1) = f.app (Opposite.op ⦋0⦌) (p 0) :=
    nerveEquiv.injective (Subsingleton.elim _ _)
  rw [heq, Equiv.apply_symm_apply] at h0
  rw [Equiv.apply_symm_apply] at h1
  exact absurd (h0.trans h1) (by decide)

/-- Example: inverting the arrow `0 ⟶ 1` gives a point: the map from the nerve of `{0 < 1}` to a
point is the localisation at all edges. -/
theorem isLocalization_collapse :
    IsLocalization arrowToPoint (Set.univ : Set ((nerve (Fin 2)) _⦋1⦌)) :=
  isLocalization_of_isLocalizationAt_mem (by
    simpa only [Set.mem_univ] using SSet.isLocalizationAt_collapse)

open LocalizationExistence CobordismGeneral.Localisation in
/-- A functor that inverts the edges factors through a localisation up to natural equivalence. -/
theorem exists_factor {E : SSet.{u}} [Quasicategory C] [Quasicategory E] {f : C ⟶ D} {W : Set (C _⦋1⦌)}
    (h : IsLocalization f W) (g : C ⟶ E) (hg : ∀ e ∈ W, InvertsEdge g e) :
    ∃ G : D ⟶ E, AreNaturallyEquivalent (f ≫ G) g := by
  have := h.1
  have hQ := h.2 E inferInstance
  rw [invertingFunctors_eq W] at hQ
  obtain ⟨P, hP, -, -, G, -, hGP⟩ := hQ
  let v : (fullSubcomplex ((ihom C).obj E)
      {K | InvertsEdges (· ∈ W) (homOfVertex K)} : SSet.{u}) _⦋0⦌ :=
    ⟨diagramVertex g, (FullSubcomplexSanity.vertex_mem_iff _).2
      (show InvertsEdges (· ∈ W) (homOfVertex (diagramVertex g)) by
        rw [homOfVertex_diagramVertex_eq]
        exact fun e he => (invertsEdge_iff g e).1 (hg e he))⟩
  refine ⟨homOfVertex (G.app _ v),
    areNaturallyEquivalent_of_natEquiv ((natEquiv_iff_vertexIso _ _).2 ?_)⟩
  rw [← pre_app_diagramVertex, diagramVertex_homOfVertex_eq, ← hP]
  exact nonempty_hoIso_map (fullSubcomplex ((ihom C).obj E) _).ι
    (vertexIso_app_of_areNaturallyEquivalent hGP v)

open LocalizationExistence CobordismGeneral.Localisation in
/-- The factorisation through a localisation is unique up to natural equivalence. -/
theorem areNaturallyEquivalent_of_comp {E : SSet.{u}} [Quasicategory C] [Quasicategory E] {f : C ⟶ D}
    {W : Set (C _⦋1⦌)} (h : IsLocalization f W) {a b : D ⟶ E}
    (hab : AreNaturallyEquivalent (f ≫ a) (f ≫ b)) : AreNaturallyEquivalent a b := by
  have := h.1
  obtain ⟨P, hP, -, -, G, hPG, -⟩ := h.2 E inferInstance
  have hv : ∀ k : D ⟶ E, (P.app _ (diagramVertex k)).1 = diagramVertex (f ≫ k) := fun k => by
    rw [← pre_app_diagramVertex, ← hP]
    rfl
  have h' : ((ihom C).obj E).VertexIso (P.app _ (diagramVertex a)).1
      (P.app _ (diagramVertex b)).1 := by
    rw [hv, hv]
    exact (natEquiv_iff_vertexIso _ _).1 (natEquiv_of_areNaturallyEquivalent hab)
  obtain ⟨m⟩ := nonempty_hoIso_map G (vertexIso_fullSubcomplex h')
  obtain ⟨p⟩ := vertexIso_app_of_areNaturallyEquivalent hPG (diagramVertex a)
  obtain ⟨q⟩ := vertexIso_app_of_areNaturallyEquivalent hPG (diagramVertex b)
  exact areNaturallyEquivalent_of_natEquiv ⟨p ≪≫ m ≪≫ q.symm⟩

/-- Two localisations at the same edges differ by an equivalence of their targets. -/
theorem exists_isEquivalence_of_isLocalization [Quasicategory C] {D' : SSet.{u}} {f : C ⟶ D}
    {f' : C ⟶ D'}
    {W : Set (C _⦋1⦌)} (h : IsLocalization f W) (h' : IsLocalization f' W) :
    ∃ G : D ⟶ D', IsEquivalence G ∧ AreNaturallyEquivalent (f ≫ G) f' := by
  have := h.1
  have := h'.1
  obtain ⟨G, hG⟩ := exists_factor h f' fun _ he => invertsEdge_of_isLocalization h' he
  obtain ⟨G', hG'⟩ := exists_factor h' f fun _ he => invertsEdge_of_isLocalization h he
  refine ⟨G, ⟨h.1, h'.1, G', ?_, ?_⟩, hG⟩
  · refine (areNaturallyEquivalent_of_comp h ?_).symm
    rw [Category.comp_id, ← Category.assoc]
    exact (hG.comp_right G').trans hG'
  · refine areNaturallyEquivalent_of_comp h' ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (hG'.comp_right G).trans hG

/-- A localisation of a quasicategory at invertible edges is an equivalence. -/
theorem isEquivalence_of_isLocalization_invertible [Quasicategory C] {f : C ⟶ D}
    {W : Set (C _⦋1⦌)} (hW : ∀ e ∈ W, IsInvertibleEdge (Edge.mk' e)) (h : IsLocalization f W) :
    IsEquivalence f := by
  have := h.1
  obtain ⟨G, hG, hGf⟩ := exists_isEquivalence_of_isLocalization (isLocalization_id W hW) h
  rw [Category.id_comp] at hGf
  exact hG.of_areNaturallyEquivalent hGf

end LocalizationSanity

end InfinityCat
