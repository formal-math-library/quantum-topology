import Canon.Lemmas.FurtherTheorems.SemisimplicialRealisation.Diagonal

/-!
# The realisation of a simplicial space with free degeneracies

A simplicial space has free degeneracies when its simplices are, as spaces, those of a
semisimplicial space with surjections onto their vertices. Its realisation is that of the
semisimplicial space, so that the diagonal of its singular simplices is weakly equivalent to the
singular simplices of the realisation.

## Main definitions

* `ComparisonTheorems.CobordismComparison.pointClass`: the class of a point of a simplex.
* `ComparisonTheorems.CobordismComparison.realise N`: the map from the diagonal of the singular simplices
  of a simplicial space to those of its realisation.
* `ComparisonTheorems.CobordismComparison.degeneracies ι`: the degenerate simplices that a semisimplicial
  space over a simplicial space gives.

## Main results

* `ComparisonTheorems.CobordismComparison.isWeakEquivalence_realise`
* `ComparisonTheorems.CobordismComparison.isWeakEquivalence_realise_of_iso`
-/

open CategoryTheory Limits Opposite SemiSimplexCategory HigherCat CobordismProgram.Bisimplicial
open FurtherTheorems.SemisimplicialRealisation

noncomputable section

namespace ComparisonTheorems.CobordismComparison

variable (N : SimplexCategoryᵒᵖ ⥤ TopCat.{0})

/-- The geometric realisation of a simplicial space. -/
abbrev realization : TopCat.{0} :=
  SimplicialObject.geometricRealization.obj N

variable {N} {m n : SimplexCategory}

/-- The class of a point of a simplex of a simplicial space. -/
def pointClass (n : SimplexCategory) :
    C(N.obj (op n) × stdSimplex ℝ (Fin (n.len + 1)), realization N) :=
  (coend.ι ((SimplexCategory.realizationBifunctor.{0} (𝟭 SimplexCategory)).obj N) n).hom.comp
    ⟨fun p ↦ (p.1, ULift.up p.2), continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd)⟩

/-- The classes of points along a map of simplices agree. -/
theorem pointClass_map (α : m ⟶ n) (x : N.obj (op n)) (u : stdSimplex ℝ (Fin (m.len + 1))) :
    pointClass m (N.map α.op x, u) = pointClass n (x, stdSimplex.map α.toOrderHom u) :=
  ConcreteCategory.congr_hom (coend.condition ((SimplexCategory.realizationBifunctor.{0}
    (𝟭 SimplexCategory)).obj N) α) (x, ULift.up u)

variable (N) in
/-- The singular simplices of the realisation that the simplices of a simplicial space give. -/
def realise : diag.obj (N ⋙ TopCat.toSSet) ⟶ TopCat.toSSet.obj (realization N) where
  app L := ↾fun τ ↦ (TopCat.toSSetObjEquiv (realization N) L).symm ⟨fun t ↦
    pointClass L.unop (TopCat.toSSetObjEquiv (N.obj L) L τ t, t), by fun_prop⟩
  naturality L M α := by
    ext τ
    refine (TopCat.toSSetObjEquiv (realization N) M).injective (ContinuousMap.ext fun t ↦ ?_)
    exact pointClass_map α.unop (TopCat.toSSetObjEquiv (N.obj L) L τ
      (stdSimplex.map α.unop.toOrderHom t)) t

variable {A : SemiSimplicialObject TopCat.{0}} (ι : A ⟶ toSimplexCategory.op ⋙ N)

/-- The degenerate simplices that a map of semisimplicial spaces to a simplicial space gives. -/
def degenerate (n : SimplexCategory) : C(Degenerate A n, N.obj (op n)) :=
  ⟨fun x ↦ N.map x.1.2.1.op (ι.app (op x.1.1) x.2), continuous_sigma fun i ↦
    (N.map i.2.1.op).hom.continuous.comp (ι.app (op i.1)).hom.continuous⟩

/-- The image of the simplex with some of the vertices of `a`. -/
theorem degenerate_along {r : SemiSimplexCategory} (φ : n ⟶ toSimplexCategory.obj r)
    (a : A.obj (op r)) : degenerate ι n (along φ a) = N.map φ.op (ι.app (op r) a) := by
  obtain ⟨q, f, ε, hf, rfl⟩ := exists_comp_eq φ
  refine (congrArg (degenerate ι n) (along_comp_eq_mk f hf ε a)).trans ?_
  rw [op_comp, N.map_comp]
  exact congrArg (N.map f.op) (NatTrans.naturality_apply ι ε.op a)

/-- Degenerate simplices along a map of simplices. -/
theorem degenerate_map (α : m ⟶ n) (x : Degenerate A n) :
    degenerate ι m (along (α ≫ x.1.2.1) x.2) = N.map α.op (degenerate ι n x) := by
  refine (degenerate_along ι (α ≫ x.1.2.1) x.2).trans ?_
  rw [op_comp, N.map_comp]
  rfl

/-- The map to a simplicial space from the simplices, with degeneracies, of a semisimplicial space
over it. -/
def degeneracies : withDegeneracies A ⟶ N where
  app n := TopCat.ofHom (degenerate ι n.unop)
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun x ↦ degenerate_map ι α.unop x

/-- The map of realisations that a map of semisimplicial spaces to a simplicial space gives. -/
def realisationDesc : realisation A ⟶ realization N :=
  coend.desc (fun r ↦ TopCat.ofHom ((pointClass (toSimplexCategory.obj r)).comp
    ⟨fun p ↦ (ι.app (op r) p.1, p.2.down), ((ι.app (op r)).hom.continuous.comp
      continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd)⟩)) fun q r ε ↦
        ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Eq.trans ?_ (pointClass_map (toSimplexCategory.map ε) (ι.app (op r) p.1) p.2.down)
    exact congrArg (fun x ↦ pointClass _ (x, p.2.down)) (NatTrans.naturality_apply ι ε.op p.1)

/-- The image of the class of a point of a simplex. -/
theorem realisationDesc_point {r : SemiSimplexCategory} (a : A.obj (op r))
    (u : stdSimplex ℝ (Fin (r.len + 1))) :
    realisationDesc ι (point a u) = pointClass (toSimplexCategory.obj r) (ι.app (op r) a, u) :=
  ConcreteCategory.congr_hom (coend.ι_desc (F := (SimplexCategory.realizationBifunctor.{0}
    toSimplexCategory).obj A) _ _ r) (a, ULift.up u)

/-- The image of a point of a degenerate simplex. -/
theorem realisationDesc_evaluate (x : Degenerate A n) (u : stdSimplex ℝ (Fin (n.len + 1))) :
    realisationDesc ι (evaluate n (x, u)) = pointClass n (degenerate ι n x, u) :=
  (realisationDesc_point ι x.2 _).trans (pointClass_map x.1.2.1 (ι.app _ x.2) u).symm

/-- The points of a simplex without degeneracies. -/
theorem evaluate_along_id {r : SemiSimplexCategory} (a : A.obj (op r))
    (u : stdSimplex ℝ (Fin (r.len + 1))) :
    evaluate (toSimplexCategory.obj r) (along (𝟙 (toSimplexCategory.obj r)) a, u) = point a u :=
  (evaluate_along (𝟙 (toSimplexCategory.obj r)) a u).trans
    (congrArg (point a) (stdSimplex.map_id_apply u))

/-- **The realisation of a simplicial space with free degeneracies** is that of its semisimplicial
part. -/
theorem isIso_realisationDesc (h : ∀ n, IsHomeomorph (degenerate ι n)) :
    IsIso (realisationDesc ι) := by
  have h' : ∀ n, ∃ g : C(N.obj (op n), Degenerate A n), ∀ x, degenerate ι n (g x) = x := fun n ↦
    ⟨(h n).homeomorph.symm, (h n).homeomorph.apply_symm_apply⟩
  choose g hg using h'
  have hg' : ∀ {m n : SimplexCategory} (α : m ⟶ n) (x : N.obj (op n)),
      g m (N.map α.op x) = along (α ≫ (g n x).1.2.1) (g n x).2 := fun {m n} α x ↦
    (h m).injective ((hg m _).trans
      ((congrArg (N.map α.op) (hg n x)).symm.trans (degenerate_map ι α (g n x)).symm))
  let Ψ : realization N ⟶ realisation A := coend.desc (fun n ↦ TopCat.ofHom ((evaluate n).comp
    ⟨fun p ↦ (g n p.1, p.2.down), ((g n).continuous.comp continuous_fst).prodMk
      (continuous_uliftDown.comp continuous_snd)⟩)) fun m n α ↦
        ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Eq.trans ?_ (evaluate_along_comp α (g n p.1) p.2.down)
    exact congrArg (fun x ↦ evaluate m (x, p.2.down)) (hg' α p.1)
  have hΨ : ∀ {n : SimplexCategory} (x : N.obj (op n)) (u : stdSimplex ℝ (Fin (n.len + 1))),
      Ψ (pointClass n (x, u)) = evaluate n (g n x, u) := fun {n} x u ↦
    ConcreteCategory.congr_hom (coend.ι_desc (F := (SimplexCategory.realizationBifunctor.{0}
      (𝟭 SimplexCategory)).obj N) _ _ n) (x, ULift.up u)
  refine ⟨Ψ, ConcreteCategory.hom_ext _ _ fun p ↦ ?_, coend.hom_ext fun n ↦
    ConcreteCategory.hom_ext _ _ fun p ↦ ?_⟩
  · obtain ⟨r, a, u, rfl⟩ := exists_point_eq p
    have h₁ : g _ (ι.app (op r) a) = along (𝟙 (toSimplexCategory.obj r)) a :=
      (h _).injective ((hg _ _).trans ((degenerate_along ι (𝟙 _) a).trans
        (ConcreteCategory.congr_hom (N.map_id _) _)).symm)
    refine (congrArg Ψ (realisationDesc_point ι a u)).trans
      ((hΨ (n := toSimplexCategory.obj r) (ι.app (op r) a) u).trans ?_)
    rw [h₁]
    exact evaluate_along_id a u
  · exact (congrArg (realisationDesc ι) (hΨ p.1 p.2.down)).trans
      ((realisationDesc_evaluate ι _ _).trans
        (congrArg (fun x ↦ pointClass n (x, p.2.down)) (hg n p.1)))

/-- **The diagonal of the singular simplices of a simplicial space with free degeneracies** is
weakly equivalent to the singular simplices of its realisation. -/
theorem isWeakEquivalence_realise (h : ∀ n, IsHomeomorph (degenerate ι n)) :
    IsWeakEquivalence (realise N) := by
  have h₁ : IsWeakEquivalence (diag.map (Functor.whiskerRight (degeneracies ι) TopCat.toSSet)) := by
    have : ∀ n, IsIso ((degeneracies ι).app n) := fun n ↦
      (TopCat.isIso_iff_isHomeomorph _).2 (h n.unop)
    have := NatIso.isIso_of_isIso_app (degeneracies ι)
    exact isWeakEquivalence_of_isIso _
  have h₂ : diag.map (Functor.whiskerRight (degeneracies ι) TopCat.toSSet) ≫ realise N =
      evaluation A ≫ TopCat.toSSet.map (realisationDesc ι) := by
    ext L τ
    refine (TopCat.toSSetObjEquiv (realization N) L).injective (ContinuousMap.ext fun t ↦ ?_)
    exact (realisationDesc_evaluate ι _ _).symm
  have := isIso_realisationDesc ι h
  exact h₁.of_comp_left (h₂ ▸ (isWeakEquivalence_evaluation A).comp (isWeakEquivalence_of_isIso _))

variable (A) in
/-- The simplices of a semisimplicial space among those with degeneracies. -/
def withoutDegeneracies : A ⟶ toSimplexCategory.op ⋙ withDegeneracies A where
  app r := TopCat.ofHom ⟨fun a ↦ along (𝟙 (toSimplexCategory.obj r.unop)) a, continuous_along _⟩
  naturality r q ε := ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine (along_map (𝟙 _) ε.unop a).trans ?_
    refine Eq.trans ?_ (along_along (toSimplexCategory.map ε.unop) (𝟙 _) a).symm
    rw [Category.id_comp, Category.comp_id]

/-- The simplices with degeneracies are those of the semisimplicial space with surjections. -/
theorem degenerate_withoutDegeneracies (x : Degenerate A n) :
    degenerate (withoutDegeneracies A) n x = x := by
  refine (along_along x.1.2.1 (𝟙 _) x.2).trans ?_
  rw [Category.comp_id]
  exact along_eq_mk _ x.1.2.2 x.2

/-- The map to the singular simplices of the realisation is natural. -/
theorem map_realise {N' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (φ : N ⟶ N') :
    diag.map (Functor.whiskerRight φ TopCat.toSSet) ≫ realise N' =
      realise N ≫ TopCat.toSSet.map (SimplicialObject.geometricRealization.map φ) := by
  ext L τ
  refine (TopCat.toSSetObjEquiv (realization N') L).injective (ContinuousMap.ext fun t ↦ ?_)
  exact (ConcreteCategory.congr_hom (coend.ι_map ((SimplexCategory.realizationBifunctor.{0}
    (𝟭 SimplexCategory)).map φ) L.unop) (TopCat.toSSetObjEquiv (N.obj L) L τ t, ULift.up t)).symm

/-- **The diagonal of the singular simplices of a simplicial space** that is isomorphic to a
semisimplicial space with degeneracies is weakly equivalent to the singular simplices of its
realisation. -/
theorem isWeakEquivalence_realise_of_iso (φ : withDegeneracies A ≅ N) :
    IsWeakEquivalence (realise N) := by
  have h := isWeakEquivalence_realise (withoutDegeneracies A) fun n ↦
    (funext degenerate_withoutDegeneracies : ⇑(degenerate (withoutDegeneracies A) n) = id) ▸
      IsHomeomorph.id
  refine (isWeakEquivalence_of_isIso (diag.map (Functor.whiskerRight φ.hom
    TopCat.toSSet))).of_comp_left ?_
  rw [map_realise]
  exact h.comp (isWeakEquivalence_of_isIso _)

end ComparisonTheorems.CobordismComparison
