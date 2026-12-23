import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConeModule
import Canon.Lemmas.InfinityCat.AbelianCones.ConeDiagram

/-!
# Augmented diagrams of algebras under a diagram of modules

Let `D` be a coherent diagram of modules on `P` and let the algebras of `D` extend to a coherent
diagram on `P` with an initial object adjoined, with value `R` there.  The chains of paths from
the apex then give maps of algebras out of `R`, compatible as cones are.

## Main definitions

* `DerivedGeometry.ModuleDiagram.AlgebraCone D R`: such an extension;
* `DerivedGeometry.ModuleDiagram.AlgebraCone.scalars`: the maps of algebras.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] (D : ModuleDiagram k P)
  (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- A coherent diagram of algebras on `P` with an initial object adjoined that extends the
algebras of `D` and has the value `R` at that object. -/
structure AlgebraCone where
  /-- The simplices. -/
  simplex : ∀ {n : ℕ}, ComposableArrows (WithInitial P) n → (DGAlgebra k).obj (op ⦋n⦌)
  /-- They are natural in the chain. -/
  simplex_comap : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ComposableArrows (WithInitial P) n),
    (DGAlgebra k).map f.op (simplex x) =
      simplex (x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)
  /-- They extend the algebras of `D`. -/
  simplex_incl : ∀ {n : ℕ} (σ : ComposableArrows P n),
    simplex (σ ⋙ WithInitial.incl) = (moduleFamilyToAlgebra k).app _ (D.simplex σ)
  /-- The value at the initial object is `R`. -/
  simplex_star : simplex (ComposableArrows.mk₀ .star) = algebraVertex R

namespace AlgebraCone

variable {D R} (Y : D.AlgebraCone R)

/-- Simplices of one mapping object are equal if they are equal with their ends. -/
theorem eq_of_sigma {X X' : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    {p q : (SimplicialCategory.sHom X X').obj d}
    (h : (⟨X, X', p⟩ : Σ A B : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom A B).obj d) =
      ⟨X, X', q⟩) : p = q :=
  eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2

/-- A simplex, as a simplicial functor. -/
noncomputable abbrev functorOf {n : ℕ} (x : ComposableArrows (WithInitial P) n) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n)) (semifreeAlgebras k).Obj :=
  Y.simplex x

/-- The algebras at the vertices of the cone on a chain. -/
noncomputable def coneAlgebra (_ : D.AlgebraCone R) {n : ℕ} (σ : ComposableArrows P n)
    (a : Level.{u} (n + 1)) : (semifreeAlgebras k).Obj :=
  Fin.cases (motive := fun _ => (semifreeAlgebras k).Obj) R
    (fun j => (D.tuple (σ.obj j)).alg) a.down

/-- Above the apex the simplex of a cone is that of `D`. -/
theorem comp_aboveApex {n : ℕ} (σ : ComposableArrows P n) :
    (SimplicialThickening.functor (aboveApex n)).comp SSet (Y.functorOf (apexChain σ)) =
      (D.functorOf σ).comp SSet (moduleTuplesToAlgebras k) :=
  (Y.simplex_comap (SimplexCategory.δ 0) (apexChain σ)).trans
    ((congrArg Y.simplex (whiskerLeft_apexChain σ)).trans (Y.simplex_incl σ))

/-- The objects of a cone are the algebras. -/
theorem obj_functorOf {n : ℕ} (σ : ComposableArrows P n) (a : Level.{u} (n + 1)) :
    (Y.functorOf (apexChain σ)).obj ⟨a⟩ = Y.coneAlgebra σ a := by
  rcases eq_apex_or_aboveApex a with rfl | ⟨j, rfl⟩
  · have h := Y.simplex_comap (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) (apexChain σ)
    have hσ : (apexChain σ).whiskerLeft (SimplexCategory.toCat.map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)).toFunctor = ComposableArrows.mk₀ .star :=
      ComposableArrows.ext₀ rfl
    rw [hσ, Y.simplex_star] at h
    exact congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
      (semifreeAlgebras k).Obj => S.obj ⟨⟨0⟩⟩) h
  · exact (congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n))
      (semifreeAlgebras k).Obj => S.obj ⟨⟨j⟩⟩) (Y.comp_aboveApex σ)).trans
        (congrArg SemifreeTuple.alg (D.obj_functorOf σ ⟨j⟩))

/-- The coherent diagram of algebras on the cone on a chain. -/
noncomputable def diagram {n : ℕ} (σ : ComposableArrows P n) :
    Diagram (C := (semifreeAlgebras k).Obj) (Y.coneAlgebra σ) :=
  Diagram.ofFunctor (Y.functorOf (apexChain σ)) (Y.obj_functorOf σ)

/-- Above the apex the diagram of algebras is that of `D`. -/
theorem diagram_aboveApex {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (t : (Chains i j).obj d) :
    (Y.diagram σ).app (aboveApex n i) (aboveApex n j) d (Chains.push (aboveApex n) t) =
      ((moduleTuplesToAlgebras k).map _ _).app d ((D.diagram σ).app i j d t) := by
  have h₁ := congrArg
    (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n))
        (semifreeAlgebras k).Obj =>
      (⟨_, _, (S.map ⟨i⟩ ⟨j⟩).app d t⟩ :
        Σ A B : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom A B).obj d))
    (Y.comp_aboveApex σ)
  have h₂ := congrArg
    (fun p : Σ A B : (moduleTuples k).Obj, (SimplicialCategory.sHom A B).obj d =>
      (⟨(moduleTuplesToAlgebras k).obj p.1, (moduleTuplesToAlgebras k).obj p.2.1,
        ((moduleTuplesToAlgebras k).map p.1 p.2.1).app d p.2.2⟩ :
        Σ A B : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom A B).obj d))
    (mk_sCast (D.obj_functorOf σ i) (D.obj_functorOf σ j)
      (((D.functorOf σ).map ⟨i⟩ ⟨j⟩).app d t))
  exact eq_of_sigma
    ((mk_sCast (Y.obj_functorOf σ (aboveApex n i)) (Y.obj_functorOf σ (aboveApex n j))
      (((Y.functorOf (apexChain σ)).map ⟨aboveApex n i⟩ ⟨aboveApex n j⟩).app d
        (Chains.push (aboveApex n) t))).trans (h₁.trans h₂.symm))

/-- The diagrams of algebras are natural in the chain. -/
theorem diagram_comap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows P n) (j : Level.{u} m)
    (d : SimplexCategoryᵒᵖ) (s : (Chains (apex m) (aboveApex m j)).obj d) :
    (Y.diagram σ).app (apex n) (aboveApex n (levelMap f j)) d (Chains.push (coneMap f) s) =
      (Y.diagram (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)).app (apex m)
        (aboveApex m j) d s := by
  have h := congrArg
    (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} (m + 1)))
        (semifreeAlgebras k).Obj =>
      (⟨_, _, (S.map ⟨apex m⟩ ⟨aboveApex m j⟩).app d s⟩ :
        Σ A B : (semifreeAlgebras k).Obj, (SimplicialCategory.sHom A B).obj d))
    ((Y.simplex_comap (coneSimplexMap f) (apexChain σ)).trans
      (congrArg Y.simplex (apexChain_whiskerLeft f σ)))
  let τ := σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor
  exact eq_of_sigma
    ((mk_sCast (Y.obj_functorOf σ (apex n)) (Y.obj_functorOf σ (aboveApex n (levelMap f j)))
      (((Y.functorOf (apexChain σ)).map ⟨apex n⟩ ⟨aboveApex n (levelMap f j)⟩).app d
        (Chains.push (coneMap f) s))).trans (h.trans (mk_sCast (Y.obj_functorOf τ (apex m))
      (Y.obj_functorOf τ (aboveApex m j))
      (((Y.functorOf (apexChain τ)).map ⟨apex m⟩ ⟨aboveApex m j⟩).app d s)).symm))

/-- The maps of algebras at the levels of forms given by the chains from the apex. -/
noncomputable def levelAlgHom {n : ℕ} (σ : ComposableArrows P n) (j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (s : (Chains (apex n) (aboveApex n j)).obj d) :
    (tensorForms R.1).obj d ⟶ (tensorForms (D.tuple (σ.obj j.down)).alg.1).obj d :=
  ((Y.diagram σ).app (apex n) (aboveApex n j) d s).1.app d (𝟙 d)

/-- The maps out of `R` given by the chains from the apex. -/
noncomputable def scalars :
    D.ConeScalars (⊤ : (nerve P).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) R.1.obj where
  app i := ((constIncl R.1).app i.d ≫ Y.levelAlgHom i.σ.1 i.j i.d i.s).hom
  app_map i d' θ := by
    let F := ((Y.diagram i.σ.1).app (apex i.n) (aboveApex i.n i.j) i.d i.s).1
    refine congrArg (fun g : R.1 ⟶ _ => g.hom) ?_
    refine (congrArg (fun v => (constIncl R.1).app d' ≫ v.1.app d' (𝟙 d'))
      ((Y.diagram i.σ.1).app_map (apex i.n) (aboveApex i.n i.j) θ i.s)).trans ?_
    have hF : (tensorForms R.1).map θ ≫ F.app d' θ = F.app i.d (𝟙 i.d) ≫
        (tensorForms (D.indexTuple i).alg.1).map θ := by
      have h : (tensorForms R.1).map θ ≫ F.app d' (𝟙 i.d ≫ θ) = F.app i.d (𝟙 i.d) ≫
          (tensorForms (D.indexTuple i).alg.1).map θ := F.naturality θ (𝟙 i.d)
      rwa [Category.id_comp] at h
    have hc : (constIncl R.1).app d' = (constIncl R.1).app i.d ≫ (tensorForms R.1).map θ :=
      (Category.id_comp _).symm.trans ((constIncl R.1).naturality θ)
    change (constIncl R.1).app d' ≫ F.app d' (θ ≫ 𝟙 d') =
      ((constIncl R.1).app i.d ≫ F.app i.d (𝟙 i.d)) ≫ (tensorForms (D.indexTuple i).alg.1).map θ
    rw [Category.comp_id, hc]
    exact (Category.assoc _ _ _).trans ((congrArg _ hF).trans (Category.assoc _ _ _).symm)
  app_comap f σ j d b s := congrArg
    (fun v => ((constIncl R.1).app d ≫ v.1.app d (𝟙 d)).hom) (Y.diagram_comap f σ.1 j d s)
  app_comp σ i j d b s t := by
    refine congrArg (fun g : R.1 ⟶ _ => g.hom) (Eq.trans
      (congrArg (fun v => (constIncl R.1).app d ≫ v.1.app d (𝟙 d))
        (((Y.diagram σ.1).app_comp (apex _) (aboveApex _ i) (aboveApex _ j) d s
          (Chains.push (aboveApex _) t)).trans
            (congrArg (sComp _) (Y.diagram_aboveApex σ.1 i j d t)))) ?_)
    exact (Category.assoc _ _ _).symm

end AlgebraCone

end DerivedGeometry.ModuleDiagram
