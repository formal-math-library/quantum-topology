import Canon.Lemmas.DerivedGeometry.DG.TupleElements
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModuleValues
import Canon.Lemmas.InfinityCat.AbelianCones.ConeComplex

/-!
# The elements of a coherent diagram of modules

A coherent diagram of tuples with one module each on a category `P` is a natural family of
simplices of the family of modules indexed by the chains of `P`.  Its elements of each degree
form a coherent diagram of simplicial abelian groups, the chains of paths acting through the
simplices of maps, and with the differentials they form a complex of such diagrams.  Over a
`ℚ`-algebra the complexes of its values are fillable.

## Main definitions and results

* `DerivedGeometry.ModuleDiagram k P`: the coherent diagrams of one-module tuples;
* `DerivedGeometry.ModuleDiagram.elements D e`: the elements of degree `e`;
* `DerivedGeometry.ModuleDiagram.complex D`: the complex of the elements;
* `DerivedGeometry.ModuleDiagram.isFillable_valueComplex`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject InfinityCat DerivedGeometry.Koszul
  SimplicialCategory CoherentNerve

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (P : Type u) [Category.{u} P]

/-- A coherent diagram of tuples with one module each: a simplex of the family of modules for
every chain, natural in the chain and lying over the constant one-point set. -/
structure ModuleDiagram where
  /-- The simplices. -/
  simplex : ∀ {n : ℕ}, ComposableArrows P n → (moduleFamily k).obj (op ⦋n⦌)
  /-- The simplices are natural in the chain. -/
  simplex_comap : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows P n),
    (moduleFamily k).map f.op (simplex σ) =
      simplex (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)
  /-- There is one position throughout. -/
  toNFin_simplex : ∀ {n : ℕ} (σ : ComposableArrows P n),
    (moduleFamilyToNFin k).app (op ⦋n⦌) (simplex σ) =
      NFin.{u + 1}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (NFin.pt 1)

namespace ModuleDiagram

variable {k P} (D : ModuleDiagram k P)

/-- A simplex of the diagram, as a simplicial functor. -/
noncomputable abbrev functorOf {n : ℕ} (σ : ComposableArrows P n) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} n)) (moduleTuples k).Obj :=
  D.simplex σ

/-- The tuple at an object. -/
noncomputable def tuple (p : P) : SemifreeTuple k :=
  (D.functorOf (ComposableArrows.mk₀ p)).obj ⟨⟨0⟩⟩

/-- The objects of a simplex are the tuples at the objects of its chain. -/
theorem obj_functorOf {n : ℕ} (σ : ComposableArrows P n) (i : Level.{u} n) :
    (D.functorOf σ).obj ⟨i⟩ = D.tuple (σ.obj i.down) := by
  have h := D.simplex_comap (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.down) σ
  have hσ : σ.whiskerLeft (SimplexCategory.toCat.map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.down)).toFunctor = ComposableArrows.mk₀ (σ.obj i.down) :=
    ComposableArrows.ext₀ rfl
  rw [hσ] at h
  exact congrArg (fun S : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} 0))
    (moduleTuples k).Obj => S.obj ⟨⟨0⟩⟩) h

/-- Every tuple has one position. -/
theorem card_tuple (p : P) : (D.tuple p).index.card = 1 :=
  congrArg (fun F : ComposableArrows FinPtd.{u + 1} 0 => (F.obj 0).card)
    (D.toNFin_simplex (ComposableArrows.mk₀ p))

/-- The position of the module at an object. -/
noncomputable def position (p : P) : Fin (D.tuple p).index.card :=
  Fin.cast (D.card_tuple p).symm 0

/-- The position is the only one. -/
theorem eq_position (p : P) (a : Fin (D.tuple p).index.card) : a = D.position p := by
  have h := D.card_tuple p
  exact Fin.ext (by have := a.isLt; have := (D.position p).isLt; omega)

/-- The values of a simplex on chains of paths do not forget the position. -/
theorem indexHom_ne_none {n : ℕ} (σ : ComposableArrows P n) {i j : Level.{u} n}
    {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)
    (a : Fin (show SemifreeTuple k from (D.functorOf σ).obj ⟨i⟩).index.card) :
    ((((D.functorOf σ).map ⟨i⟩ ⟨j⟩).app d s).1.app d (𝟙 d)).indexHom a ≠ none :=
  indexHom_ne_none_of_toNFin _ (D.toNFin_simplex σ) s a

/-- The coherent diagram of tuples along a chain. -/
noncomputable def diagram {n : ℕ} (σ : ComposableArrows P n) :
    Diagram (C := (moduleTuples k).Obj) fun i : Level.{u} n => D.tuple (σ.obj i.down) :=
  Diagram.ofFunctor (D.functorOf σ) (D.obj_functorOf σ)

/-- The morphism of tuples at one level given by a chain of paths. -/
noncomputable def levelMor {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d) :
    (D.tuple (σ.obj i.down)).level d ⟶ (D.tuple (σ.obj j.down)).level d :=
  ((D.diagram σ).app i j d s).1.app d (𝟙 d)

/-- The position is alone over the position of the target. -/
theorem fibre_levelMor {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{u} n)
    (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d) :
    fibre (D.levelMor σ i j d s).indexHom (D.position (σ.obj j.down)) =
      {D.position (σ.obj i.down)} := by
  have hne : ∀ {X Y X' Y' : (moduleTuples k).Obj} (hX : X' = X) (hY : Y' = Y)
      (v : (SimplicialCategory.sHom X' Y').obj d),
      (∀ a, (v.1.app d (𝟙 d)).indexHom a ≠ none) →
        ∀ a, ((sCast hX hY v).1.app d (𝟙 d)).indexHom a ≠ none := by
    rintro X Y _ _ rfl rfl v h
    exact h
  ext c
  refine ⟨fun _ => Finset.mem_singleton.2 (D.eq_position _ c), fun _ => mem_fibre.2 ?_⟩
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1
    (hne (D.obj_functorOf σ i) (D.obj_functorOf σ j) _ (D.indexHom_ne_none σ s) c)
  exact hl.trans (congrArg some (D.eq_position _ l))

/-- The value at a level of an identity simplex is the identity. -/
theorem sId_app (X : SemifreeTuple k) (d : SimplexCategoryᵒᵖ) :
    (sId (C := (moduleTuples k).Obj) X d).1.app d (𝟙 d) = 𝟙 (X.level d) :=
  rfl

/-- The value at a level of a composite is the composite. -/
theorem sComp_app {X Y Z : (moduleTuples k).Obj} {d : SimplexCategoryᵒᵖ}
    (v : (SimplicialCategory.sHom X Y).obj d) (w : (SimplicialCategory.sHom Y Z).obj d) :
    (sComp v w).1.app d (𝟙 d) = v.1.app d (𝟙 d) ≫ w.1.app d (𝟙 d) :=
  rfl

/-- The elements of degree `e` of a coherent diagram of modules. -/
noncomputable def elements (e : ℤ) : AbDiagram P where
  obj p := (D.tuple p).degreePart (D.position p) e
  act σ i j d s := ModuleTuple.onDegree (D.levelMor σ i j d s) (D.fibre_levelMor σ i j d s) e
  act_map σ i j d d' θ s x := by
    have h := (D.diagram σ).app_map i j θ s
    refine Eq.trans ?_ ((D.tuple (σ.obj j.down)).onDegree_map
      ((D.diagram σ).app i j d s).1 θ (D.fibre_levelMor σ i j d s) ?_ e x)
    · refine DFunLike.congr_fun (ModuleTuple.onDegree_congr _ _ e ?_ _) _
      exact congrArg (fun v => v.1.app d' (𝟙 d')) h
    · exact (congrArg (fun v => fibre (v.1.app d' (𝟙 d')).indexHom
        (D.position (σ.obj j.down))) h).symm.trans (D.fibre_levelMor σ i j d' _)
  act_comap {m n} f σ i j d s := by
    have congr : ∀ {S S' : EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} m))
        (moduleTuples k).Obj} (_ : S = S') {X Y : (moduleTuples k).Obj} (h₁ : S.obj ⟨i⟩ = X)
        (h₂ : S.obj ⟨j⟩ = Y) (h₁' : S'.obj ⟨i⟩ = X) (h₂' : S'.obj ⟨j⟩ = Y),
        sCast h₁ h₂ ((S.map ⟨i⟩ ⟨j⟩).app d s) = sCast h₁' h₂' ((S'.map ⟨i⟩ ⟨j⟩).app d s) := by
      rintro S _ rfl X Y h₁ h₂ h₁' h₂'
      rfl
    refine ModuleTuple.onDegree_congr _ _ e ?_ _
    exact congrArg (fun v => v.1.app d (𝟙 d))
      (congr (S := (SimplicialThickening.functor (levelMap f)).comp SSet (D.functorOf σ))
        (D.simplex_comap f σ) (D.obj_functorOf σ (levelMap f i))
        (D.obj_functorOf σ (levelMap f j)) (D.obj_functorOf _ i) (D.obj_functorOf _ j))
  act_id σ i d := by
    have h : D.levelMor σ i i d (Chains.id i d) = 𝟙 _ :=
      (congrArg (fun v => v.1.app d (𝟙 d)) ((D.diagram σ).app_id i d)).trans (sId_app _ d)
    exact (ModuleTuple.onDegree_congr _ _ e h (by rw [← h]; exact D.fibre_levelMor σ i i d _)).trans
      (ModuleTuple.onDegree_id e _)
  act_comp σ i j l d s t := by
    have h : D.levelMor σ i l d (Chains.comp s t) =
        D.levelMor σ i j d s ≫ D.levelMor σ j l d t :=
      (congrArg (fun v => v.1.app d (𝟙 d)) ((D.diagram σ).app_comp i j l d s t)).trans
        (sComp_app _ _)
    exact (ModuleTuple.onDegree_congr _ _ e h (by rw [← h]; exact D.fibre_levelMor σ i l d _)).trans
      (ModuleTuple.onDegree_comp _ _ e _ _ _)

/-- The differential. -/
noncomputable def differential (e e' : ℤ) : AbDiagram.Hom (D.elements e) (D.elements e') where
  app p := (D.tuple p).degreeD (D.position p) e e'
  act_app σ i j d s x := by
    by_cases h : e' + 1 = e
    · refine Subtype.ext (((D.tuple (σ.obj j.down)).degreeD_apply h _).trans ?_)
      obtain rfl := eq_sub_of_add_eq h
      refine (ModuleTuple.d_onDegree (D.levelMor σ i j d s) (D.fibre_levelMor σ i j d s) e x).trans
        (congrArg Subtype.val ?_)
      exact congrArg ((D.elements (e - 1)).act σ i j d s)
        (Subtype.ext ((D.tuple (σ.obj i.down)).degreeD_apply h x).symm)
    · rw [SemifreeTuple.degreeD_of_ne _ h, SemifreeTuple.degreeD_of_ne _ h]
      exact (map_zero ((D.elements e').act σ i j d s)).symm

/-- The differential has square zero. -/
theorem differential_differential (e e' e'' : ℤ) (p : P) :
    (D.differential e e').app p ≫ (D.differential e' e'').app p = 0 := by
  by_cases h : e' + 1 = e
  · by_cases h' : e'' + 1 = e'
    · ext d x
      exact Subtype.ext (((D.tuple p).degreeD_apply h' _).trans
        ((congrArg (((D.tuple p).level d).obj (D.position p)).d
          ((D.tuple p).degreeD_apply h x)).trans ((((D.tuple p).level d).obj (D.position p)).d_d _)))
    · exact (congrArg ((D.differential e e').app p ≫ ·)
        ((D.tuple p).degreeD_of_ne h')).trans CategoryTheory.Limits.comp_zero
  · exact (congrArg (· ≫ (D.differential e' e'').app p)
      ((D.tuple p).degreeD_of_ne h)).trans CategoryTheory.Limits.zero_comp

/-- The complex of the elements. -/
noncomputable def complex : AbComplex P where
  obj := D.elements
  d := D.differential
  shape _ _ h p := (D.tuple p).degreeD_of_ne h
  d_comp_d := D.differential_differential

/-- Over a `ℚ`-algebra the complexes of the values are fillable. -/
theorem isFillable_valueComplex [Algebra ℚ k] (p : P) :
    IsFillable (D.complex.valueComplex p) where
  sphere e _ _ hx := ((D.tuple p).degreeWeights (D.position p) e).exists_faces_eq hx
  horn _ e' h _ v z hz hzF := (D.tuple p).exists_degreeD_eq h v z hzF
    (((D.tuple p).degreeD_apply (sub_add_cancel e' 1) z).symm.trans
      (congrArg Subtype.val (hz (e' - 1))))

end ModuleDiagram

end DerivedGeometry
