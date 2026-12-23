import Canon.Lemmas.DerivedGeometry.FlatDescent.ApexSimplices
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModuleValues
import Canon.Lemmas.InfinityCat.InitialObjectChains

/-!
# Extending a diagram of modules to an initial object

Let the algebras of a coherent diagram of modules `D` on `P` extend to `P` with an initial object
adjoined, with value `R` there, and let a semifree module `K` over `R` map to the module of cones
into `D`.  Then `D` extends to a coherent diagram of modules over the algebras, with value `K` at
the initial object, whose chains from the apex act on the generators of `K` through the cones.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram.AlgebraCone.coneSimplex`: the simplices on the cones;
* `DerivedGeometry.ModuleDiagram.AlgebraCone.extension`: the diagram, with its restriction, its
  algebras and its value at the initial object.
-/

universe u

open CategoryTheory Opposite Simplicial CoherentNerve InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.ModuleDiagram.AlgebraCone

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] {D : ModuleDiagram k P}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (Y : D.AlgebraCone R)
  {K : SemifreeModule R.1.obj} (g : K.toDGModule ⟶ D.coneModule Y.scalars)

/-- The tuples at the vertices of the cone on a chain. -/
noncomputable def coneTuple (_ : D.AlgebraCone R) (K : SemifreeModule R.1.obj) {n : ℕ}
    (σ : ComposableArrows P n) (a : Level.{u} (n + 1)) : (moduleTuples k).Obj :=
  Fin.cases (motive := fun _ => (moduleTuples k).Obj) (oneTuple R K)
    (fun j => D.tuple (σ.obj j)) a.down

/-- The coherent diagram on the cone on a chain. -/
theorem exists_coneTupleDiagram {n : ℕ} (σ : ComposableArrows P n) :
    ∃ F : Diagram (Y.coneTuple K σ),
      (∀ (i j : Level.{u} n) (d : SimplexCategoryᵒᵖ) (t : (Chains i j).obj d),
        F.app (aboveApex n i) (aboveApex n j) d (Chains.push (aboveApex n) t) =
          (D.diagram σ).app i j d t) ∧
      ∀ (j : Level.{u} n) (d : SimplexCategoryᵒᵖ) (s : (Chains (apex n) (aboveApex n j)).obj d),
        F.app (apex n) (aboveApex n j) d s = Y.apexSimplex g σ j d s :=
  exists_coneDiagram (obj := Y.coneTuple K σ) (D.diagram σ) (fun j d s => Y.apexSimplex g σ j d s)
    (fun j {d _} θ s => Y.apexSimplex_map g σ j d s θ)
    fun i j d s t => Y.apexSimplex_comp g σ j d i s t

/-- The simplex on the cone on a chain. -/
noncomputable def coneSimplex {n : ℕ} (σ : ComposableArrows P n) :
    (moduleFamily k).obj (op ⦋n + 1⦌) :=
  (Y.exists_coneTupleDiagram g σ).choose.toFunctor

/-- The cone restricts to the simplex of the chain. -/
theorem map_δ_coneSimplex {n : ℕ} (σ : ComposableArrows P n) :
    (moduleFamily k).map (SimplexCategory.δ 0).op (Y.coneSimplex g σ) = D.simplex σ := by
  refine enrichedFunctor_ext_of_sigma fun i j d t => ?_
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  refine Eq.trans ?_
    (mk_sCast (D.obj_functorOf σ i) (D.obj_functorOf σ j) (((D.functorOf σ).map ⟨i⟩ ⟨j⟩).app d t))
  exact congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (moduleTuples k).Obj,
    (SimplicialCategory.sHom A B).obj d))
      ((Y.exists_coneTupleDiagram g σ).choose_spec.1 i j d t)

/-- The cones are natural in the chain. -/
theorem map_coneSimplex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows P n) :
    (moduleFamily k).map (coneSimplexMap f).op (Y.coneSimplex g σ) =
      Y.coneSimplex g (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) := by
  refine coneDiagram_functor_ext rfl ?_ fun j d s => ?_
  · have hf : SimplexCategory.δ 0 ≫ coneSimplexMap f = f ≫ SimplexCategory.δ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
    show (moduleFamily k).map (SimplexCategory.δ (n := m) 0).op
        ((moduleFamily k).map (coneSimplexMap f).op (Y.coneSimplex g σ)) =
      (moduleFamily k).map (SimplexCategory.δ (n := m) 0).op (Y.coneSimplex g _)
    rw [← Functor.map_comp_apply, ← op_comp, hf, op_comp, Functor.map_comp_apply]
    exact ((congrArg ((moduleFamily k).map f.op) (Y.map_δ_coneSimplex g σ)).trans
      (D.simplex_comap f σ)).trans (Y.map_δ_coneSimplex g _).symm
  · have h₁ := (Y.exists_coneTupleDiagram g σ).choose_spec.2 (levelMap f j) d
      (Chains.push (coneMap f) s)
    have h₂ := (Y.exists_coneTupleDiagram g
      (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)).choose_spec.2 j d s
    exact (congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (moduleTuples k).Obj,
      (SimplicialCategory.sHom A B).obj d)) h₁).trans
        ((congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (moduleTuples k).Obj,
          (SimplicialCategory.sHom A B).obj d)) (Y.apexSimplex_comap g σ d f j s).symm).trans
          (congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (moduleTuples k).Obj,
            (SimplicialCategory.sHom A B).obj d)) h₂.symm))

/-- The apex of every cone is the module `K`. -/
theorem map_const_coneSimplex {n : ℕ} (σ : ComposableArrows P n) :
    (moduleFamily k).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (Y.coneSimplex g σ) =
      tupleVertex (oneTuple R K) := by
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl := Chains.eq_id s
  exact (congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (moduleTuples k).Obj,
    (SimplicialCategory.sHom A B).obj d)) ((congrArg ((Y.exists_coneTupleDiagram g σ).choose.app (apex n) (apex n) d)
      (Chains.eq_id _)).trans ((Y.exists_coneTupleDiagram g σ).choose.app_id (apex n) d))).trans
    (congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (moduleTuples k).Obj,
      (SimplicialCategory.sHom A B).obj d)) (map_app_chainsId
        (show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0)) (moduleTuples k).Obj from
          tupleVertex (oneTuple R K)) ⟨0⟩ d)).symm

/-- The algebras of the cones are those of the given diagram. -/
theorem algebra_coneSimplex {n : ℕ} (σ : ComposableArrows P n) :
    (moduleFamilyToAlgebra k).app _ (Y.coneSimplex g σ) = Y.simplex (apexChain σ) := by
  refine coneDiagram_functor_ext (Y.obj_functorOf σ (apex n)).symm ?_ fun j d s => ?_
  · exact (congrArg (fun S => EnrichedFunctor.comp SSet S (moduleTuplesToAlgebras k))
      (Y.map_δ_coneSimplex g σ)).trans (Y.comp_aboveApex σ).symm
  · refine Eq.trans ?_ (mk_sCast (Y.obj_functorOf σ (apex n))
      (Y.obj_functorOf σ (aboveApex n j))
      (((Y.functorOf (apexChain σ)).map ⟨apex n⟩ ⟨aboveApex n j⟩).app d s))
    exact congrArg (fun v => (⟨_, _, v⟩ : Σ A B : (semifreeAlgebras k).Obj,
      (SimplicialCategory.sHom A B).obj d))
        ((congrArg (((moduleTuplesToAlgebras k).map _ _).app d)
          ((Y.exists_coneTupleDiagram g σ).choose_spec.2 j d s)).trans (Y.map_apexSimplex g σ j d s))

/-- Every tuple of a cone has one position. -/
theorem card_coneTuple {n : ℕ} (σ : ComposableArrows P n) (a : Level.{u} (n + 1)) :
    (show SemifreeTuple k from Y.coneTuple K σ a).index.card = 1 := by
  rcases eq_apex_or_aboveApex a with rfl | ⟨j, rfl⟩
  · rfl
  · exact D.card_tuple (σ.obj j)

/-- The values of a cone forget no position. -/
theorem indexHom_coneTupleDiagram_ne_none {n : ℕ} (σ : ComposableArrows P n)
    (a b : Level.{u} (n + 1)) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
    (c : Fin (show SemifreeTuple k from Y.coneTuple K σ a).index.card) :
    ((((Y.exists_coneTupleDiagram g σ).choose.app a b d s).1).app d (𝟙 d)).indexHom c ≠ none := by
  rcases eq_apex_or_aboveApex a with rfl | ⟨i, rfl⟩
  · rcases eq_apex_or_aboveApex b with rfl | ⟨j, rfl⟩
    · obtain rfl := Chains.eq_id s
      rw [(Y.exists_coneTupleDiagram g σ).choose.app_id (apex n) d]
      exact Option.some_ne_none c
    · rw [(Y.exists_coneTupleDiagram g σ).choose_spec.2 ⟨j⟩ d s, Y.apexSimplex_app]
      exact Option.some_ne_none _
  · rcases eq_apex_or_aboveApex b with rfl | ⟨j, rfl⟩
    · exact (false_of_chain_to_apex s).elim
    · rw [← push_aboveApex_belowApex s]
      refine (congrArg (fun v => (v.1.app d (𝟙 d)).indexHom c ≠ none)
        ((Y.exists_coneTupleDiagram g σ).choose_spec.1 ⟨i⟩ ⟨j⟩ d _)).mpr ?_
      intro h
      obtain rfl := D.eq_position _ c
      have := mem_fibre.1 ((D.fibre_levelMor σ ⟨i⟩ ⟨j⟩ d (Chains.push (belowApex n) s)).symm ▸
        Finset.mem_singleton_self (D.position (σ.obj i)))
      exact Option.some_ne_none _ (this.symm.trans h)

/-- A cone lies over the constant one-point set. -/
theorem toNFin_coneSimplex {n : ℕ} (σ : ComposableArrows P n) :
    (moduleFamilyToNFin k).app (op ⦋n + 1⦌) (Y.coneSimplex g σ) =
      NFin.{u + 1}.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op (NFin.pt 1) :=
  toNFin_eq_of_indexHom_ne_none (Y.exists_coneTupleDiagram g σ).choose.toFunctor
    (fun i => Y.card_coneTuple σ i) fun i j d s c =>
      Y.indexHom_coneTupleDiagram_ne_none g σ i j d s c

/-- There is an extension of the cones to all chains. -/
theorem exists_extension_simplices :
    ∃ S : ∀ {n : ℕ}, ComposableArrows (WithInitial P) n → (moduleFamily k).obj (op ⦋n⦌),
      (∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ComposableArrows (WithInitial P) n),
        (moduleFamily k).map f.op (S x) =
          S (x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)) ∧
      (∀ {n : ℕ} (σ : ComposableArrows P n), S (apexChain σ) = Y.coneSimplex g σ) ∧
      S (ComposableArrows.mk₀ .star) = tupleVertex (oneTuple R K) :=
  exists_extend_apexChain (fun σ => Y.coneSimplex g σ) (fun f σ => Y.map_coneSimplex g f σ)
    fun σ => Y.map_const_coneSimplex g σ

/-- The extension of the diagram to the initial object. -/
noncomputable def extension : ModuleDiagram k (WithInitial P) where
  simplex := (Y.exists_extension_simplices g).choose
  simplex_comap f x := (Y.exists_extension_simplices g).choose_spec.1 f x
  toNFin_simplex x := by
    refine eq_of_apexChain (X := NFin.{u + 1})
      (S := fun {n} x => (moduleFamilyToNFin k).app (op ⦋n⦌)
        ((Y.exists_extension_simplices g).choose x))
      (S' := fun {n} _ => NFin.{u + 1}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (NFin.pt 1))
      (fun f x => ?_) (fun f x => ?_) (fun σ => ?_) ?_ x
    · exact (NatTrans.naturality_apply (moduleFamilyToNFin k) f.op _).symm.trans
        (congrArg _ ((Y.exists_extension_simplices g).choose_spec.1 f x))
    · rw [← Functor.map_comp_apply, ← op_comp]
      rfl
    · exact (congrArg _ ((Y.exists_extension_simplices g).choose_spec.2.1 σ)).trans
        (Y.toNFin_coneSimplex g σ)
    · refine (congrArg _ (Y.exists_extension_simplices g).choose_spec.2.2).trans ?_
      exact ComposableArrows.ext₀ rfl

/-- On the chains from the apex it is the cone. -/
theorem extension_apexChain {n : ℕ} (σ : ComposableArrows P n) :
    (Y.extension g).simplex (apexChain σ) = Y.coneSimplex g σ :=
  (Y.exists_extension_simplices g).choose_spec.2.1 σ

/-- At the initial object it is the module `K`. -/
theorem extension_star :
    (Y.extension g).simplex (ComposableArrows.mk₀ .star) = tupleVertex (oneTuple R K) :=
  (Y.exists_extension_simplices g).choose_spec.2.2

/-- It extends the diagram. -/
theorem extension_incl {n : ℕ} (σ : ComposableArrows P n) :
    (Y.extension g).simplex (σ ⋙ WithInitial.incl) = D.simplex σ := by
  rw [← whiskerLeft_apexChain σ, ← (Y.extension g).simplex_comap, Y.extension_apexChain g σ]
  exact Y.map_δ_coneSimplex g σ

/-- Its algebras are the given ones. -/
theorem algebra_extension {n : ℕ} (x : ComposableArrows (WithInitial P) n) :
    (moduleFamilyToAlgebra k).app _ ((Y.extension g).simplex x) = Y.simplex x := by
  refine eq_of_apexChain (X := DGAlgebra k)
    (S := fun {n} x => (moduleFamilyToAlgebra k).app (op ⦋n⦌) ((Y.extension g).simplex x))
    (fun f x => ?_) (fun f x => Y.simplex_comap f x) (fun σ => ?_) ?_ x
  · exact (NatTrans.naturality_apply (moduleFamilyToAlgebra k) f.op _).symm.trans
      (congrArg _ ((Y.extension g).simplex_comap f x))
  · exact (congrArg _ (Y.extension_apexChain g σ)).trans (Y.algebra_coneSimplex g σ)
  · refine ((congrArg _ (Y.extension_star g)).trans ?_).trans Y.simplex_star.symm
    refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

end DerivedGeometry.ModuleDiagram.AlgebraCone
