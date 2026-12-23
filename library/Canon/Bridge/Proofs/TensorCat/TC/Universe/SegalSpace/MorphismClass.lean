import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SourceTarget
import Canon.Other.Proofs.HigherCategory.SegalSpace.Adjoint
import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.SegalSpace.HomotopyCategory

/-!
# Morphisms and their classes in the homotopy category

In an injectively fibrant multi-simplicial space two morphisms between the same objects lie in one
component exactly when their classes in the homotopy category of the line along the first index
agree. Identities have identity classes and composites composite classes, so a composite is
determined up to a path by the components of its factors.

A prime marks the version in every universe of a notion of universe `0`.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen

namespace Canon

/-- An edge of the total space of a fibration whose image is homotopic to a degenerate edge
relative to its ends is homotopic to one over that degenerate edge. -/
theorem exists_edge_over_degenerate' {E B : SSet.{w}} (p : E ⟶ B) [Fibration p] {a b : E _⦋0⦌}
    (e : SSet.Edge a b) {z : B _⦋0⦌} (ha : p.app _ a = z) (hb : p.app _ b = z)
    (h : SSet.Edge.CompStruct ((e.map p).ofEq ha hb) (SSet.Edge.id z) (SSet.Edge.id z)) :
    ∃ e' : SSet.Edge a b, p.app _ e'.edge = (SSet.Edge.id z).edge := by
  let f : ∀ (j : Fin 3) (_ : j ≠ 1), (Δ[1] : SSet.{w}) ⟶ E :=
    fun j _ ↦ SSet.yonedaEquiv.symm (if j = 0 then (SSet.Edge.id b).edge else e.edge)
  have hf : SSet.horn.IsCompatible (n := 1) (i := 1) f := by
    intro j l hj hl hjl
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ l = 2 := by fin_cases j <;> fin_cases l <;> simp_all
    simp only [f]
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ ((SSet.Edge.id b).src_eq.trans e.tgt_eq.symm)
  have : HasLiftingProperty (Λ[2, 1] : SSet.Subcomplex (Δ[2] : SSet.{w})).ι p :=
    SSet.anodyneExtensions.horn_ι 1 p ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  have sq : CommSq hf.desc (Λ[2, 1] : SSet.Subcomplex (Δ[2] : SSet.{w})).ι p
      (SSet.yonedaEquiv.symm h.simplex) := ⟨SSet.horn.hom_ext' fun j hj ↦ by
    rw [SSet.horn.IsCompatible.ι_desc_assoc, SSet.horn.ι_ι_assoc,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    refine congrArg _ ?_
    fin_cases j
    · refine Eq.trans ?_ h.d₀.symm
      exact (NatTrans.naturality_apply p _ b).trans (congrArg _ hb)
    · exact absurd rfl hj
    · exact h.d₂.symm⟩
  have side : ∀ (j : Fin 3) (hj : j ≠ 1), E.δ j (SSet.yonedaEquiv sq.lift) =
      if j = 0 then (SSet.Edge.id b).edge else e.edge := fun j hj ↦ by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι 1 j hj, Category.assoc,
      sq.fac_left, SSet.horn.IsCompatible.ι_desc]
    exact Equiv.apply_symm_apply _ _
  let t : E _⦋2⦌ := SSet.yonedaEquiv sq.lift
  refine ⟨SSet.Edge.mk (E.δ 1 t) ?_ ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg (E.δ 1) (side 2 (by decide))).trans e.src_eq)
    exact (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ E (i := (1 : Fin 2))
      (j := (1 : Fin 2)) le_rfl) t).symm
  · refine Eq.trans ?_ ((congrArg (E.δ 0) (side 0 (by decide))).trans (SSet.Edge.id b).tgt_eq)
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ E (i := (0 : Fin 2))
      (j := (0 : Fin 2)) le_rfl) t
  · change p.app _ (E.δ 1 t) = _
    rw [SSet.δ_naturality_apply, ← h.d₁]
    refine congrArg _ ?_
    change p.app _ (SSet.yonedaEquiv sq.lift) = _
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

namespace MultiSimplicialSpace

open SimplicialSpace PathGroupoid

variable {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} {x y z : X.Object}

/-- The line along the first index at vanishing further indices. -/
abbrev firstLine' (X : MultiSimplicialSpace.{w} (n + 1)) : SimplicialSpace :=
  X.sliceAt' (op (MultiSimplex.zero n))

/-- An object as an object of the line along the first index. -/
abbrev lineObject' (x : X.Object) : ((firstLine' X) _⦋0⦌) _⦋0⦌ :=
  objectSimplex x (MultiSimplex.zero n)

/-- The ends of a morphism are the degenerate objects. -/
theorem vertexMap_hom' (f : (Hom x y).Object) (i : Fin 2) :
    ![lineObject' x, lineObject' y] i = ((firstLine' X).vertexMap' ⦋1⦌ i).app _ f.1 := by
  have key : ∀ (w : ((firstLine' X) _⦋0⦌) _⦋0⦌) (σ : ((firstLine' X) _⦋0⦌) _⦋0⦌),
      σ ∈ (SSet.Subcomplex.ofSimplex w).obj _ → w = σ := fun w σ hσ ↦ by
    obtain ⟨θ, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hσ
    rw [Subsingleton.elim θ (𝟙 _)]
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  fin_cases i
  · refine (key _ _ f.2.1).trans ?_
    exact congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
      ((X.slice.map θ.op).app (op (MultiSimplex.zero n))).app _ f.1) (by decide)
  · refine (key _ _ f.2.2).trans ?_
    exact congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
      ((X.slice.map θ.op).app (op (MultiSimplex.zero n))).app _ f.1) (by decide)

/-- The class of a morphism in the homotopy category of the line along the first index. -/
noncomputable def morphismClass' (f : (Hom x y).Object) :
    HomClass' (lineObject' x) (lineObject' y) :=
  SSet.π₀.mk (vertexFibre'.ofSimplex (b := ⦋1⦌) f.1 (vertexMap_hom' f))

theorem ofSimplex_edge' {L : SimplicialSpace.{w}} [∀ a, SSet.KanComplex (L.obj a)]
    {b : SimplexCategory} {t : Fin (b.len + 1) → (L _⦋0⦌) _⦋0⦌} (σ : (L.obj (op b)) _⦋0⦌)
    (h : ∀ i, t i = (L.vertexMap' b i).app _ σ) (i : Fin (b.len + 1)) :
    (VertexFibreSimplex'.edge (vertexFibre'.ofSimplex σ h) i).edge = (SSet.Edge.id (t i)).edge := by
  refine Eq.trans ?_ (homotopyEdge_fst' (t i))
  refine congrArg (fun p : (Δ[0] : SSet.{w}) ⊗ Δ[1] ⟶ L _⦋0⦌ ↦
    (homotopyEdge' p (SSet.yonedaEquiv (𝟙 Δ[0]))).edge) ?_
  rw [yonedaEquiv_symm_vertex']
  rfl

/-- Morphisms with one class lie in one component. -/
theorem π₀_mk_eq_of_morphismClass_eq' (hX : IsInjectivelyFibrant X) {f g : (Hom x y).Object}
    (h : morphismClass' f = morphismClass' g) : SSet.π₀.mk f = SSet.π₀.mk g := by
  let k := MultiSimplex.zero n
  have : ∀ a, SSet.KanComplex ((firstLine' X).obj a) :=
    fun a ↦ IsInjectivelyFibrant.kanComplex_obj hX _
  have := kanComplex_ends hX k
  have := fibration_source_target hX k
  obtain ⟨e, he⟩ := π₀_mk_eq_iff_related'.1 h
  let p := lift (X.sourceMap.app (op k)) (X.targetMap.app (op k))
  let c : ((X.slice.obj (op ⦋0⦌)).obj (op k) ⊗ (X.slice.obj (op ⦋0⦌)).obj (op k)) _⦋0⦌ :=
    (lineObject' x, lineObject' y)
  have end₀ : ∀ u : (Hom x y).Object, p.app _ u.1 = c := fun u ↦ by
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (vertexMap_hom' u 0).symm
      exact congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
        ((X.slice.map θ.op).app (op k)).app _ u.1) (by decide)
    · refine Eq.trans ?_ (vertexMap_hom' u 1).symm
      exact congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
        ((X.slice.map θ.op).app (op k)).app _ u.1) (by decide)
  have side : ∀ i : Fin 2, cls ((e.map ((firstLine' X).vertexMap' ⦋1⦌ i)).ofEq
      (vertexMap_hom' f i).symm (vertexMap_hom' g i).symm) = 𝟙 _ := fun i ↦ by
    refine (Category.id_comp _).symm.trans ?_
    rw [← cls_id]
    exact triangle_congr' (he i) (ofSimplex_edge' _ _ i) rfl (ofSimplex_edge' _ _ i)
  obtain ⟨s₀⟩ := nonempty_compStruct (a := (e.map ((firstLine' X).vertexMap' ⦋1⦌ 0)).ofEq
    (vertexMap_hom' f 0).symm (vertexMap_hom' g 0).symm) (b := SSet.Edge.id _) (c := SSet.Edge.id _)
    (by rw [side 0, Category.id_comp])
  obtain ⟨s₁⟩ := nonempty_compStruct (a := (e.map ((firstLine' X).vertexMap' ⦋1⦌ 1)).ofEq
    (vertexMap_hom' f 1).symm (vertexMap_hom' g 1).symm) (b := SSet.Edge.id _) (c := SSet.Edge.id _)
    (by rw [side 1, Category.id_comp])
  have hδ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ∧
      SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have hp : ((e.map p).ofEq (end₀ f) (end₀ g)).edge =
      (((e.map ((firstLine' X).vertexMap' ⦋1⦌ 0)).edge,
        (e.map ((firstLine' X).vertexMap' ⦋1⦌ 1)).edge) : _ × _) := Prod.ext
    (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
      ((X.slice.map θ.op).app (op k)).app _ e.edge) hδ.1)
    (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
      ((X.slice.map θ.op).app (op k)).app _ e.edge) hδ.2)
  obtain ⟨e', he'⟩ := exists_edge_over_degenerate' p e (end₀ f) (end₀ g)
    (SSet.Edge.CompStruct.mk (s₀.simplex, s₁.simplex)
      ((Prod.ext s₀.d₂ s₁.d₂).trans hp.symm) (Prod.ext s₀.d₀ s₁.d₀) (Prod.ext s₀.d₁ s₁.d₁))
  exact SSet.π₀.sound (SSet.Edge.mk (X := (Hom x y).obj (op k))
    ⟨e'.edge, ⟨(SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const _ _ 0, Eq.trans (congrArg (fun η : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
            ((firstLine' X) _⦋0⦌).map η.op (lineObject' x)) (Subsingleton.elim _ _))
            (congrArg Prod.fst he').symm⟩,
      (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const _ _ 0, Eq.trans (congrArg (fun η : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
            ((firstLine' X) _⦋0⦌).map η.op (lineObject' y)) (Subsingleton.elim _ _))
            (congrArg Prod.snd he').symm⟩⟩⟩
    (Subtype.ext e'.src_eq) (Subtype.ext e'.tgt_eq))

/-- Morphisms in one component have one class. -/
theorem morphismClass_eq_of_π₀_mk_eq' [∀ a, SSet.KanComplex ((firstLine' X).obj a)]
    {f g : (Hom x y).Object} (h : SSet.π₀.mk f = SSet.π₀.mk g) :
    morphismClass' f = morphismClass' g := by
  replace h := (SSet.π₀.mk_eq_mk_iff f g).1 h
  induction h with
  | rel a b E =>
    obtain ⟨E⟩ := E
    let e : SSet.Edge a.1 b.1 := E.map ((homι x y).app (op (MultiSimplex.zero n)))
    refine π₀_mk_eq_of_related' ⟨e, fun i ↦ ?_⟩
    refine triangle_congr' (a := SSet.Edge.id _) (b := SSet.Edge.id _) (c := SSet.Edge.id _)
      (by rw [cls_id, Category.comp_id]) (ofSimplex_edge' _ _ i).symm ?_ (ofSimplex_edge' _ _ i).symm
    fin_cases i
    · obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 E.edge.2.1
      refine Eq.trans ?_ (congrArg (fun η : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
        ((X.slice.map η.op).app (op (MultiSimplex.zero n))).app _ E.edge.1) (show
          SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide))
      rw [Subsingleton.elim θ (SimplexCategory.const _ _ 0)] at hθ
      exact (congrArg (fun η : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
        ((firstLine' X) _⦋0⦌).map η.op (lineObject' x)) (Subsingleton.elim _ _)).trans hθ
    · obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 E.edge.2.2
      refine Eq.trans ?_ (congrArg (fun η : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
        ((X.slice.map η.op).app (op (MultiSimplex.zero n))).app _ E.edge.1) (show
          SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide))
      rw [Subsingleton.elim θ (SimplexCategory.const _ _ 0)] at hθ
      exact (congrArg (fun η : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
        ((firstLine' X) _⦋0⦌).map η.op (lineObject' y)) (Subsingleton.elim _ _)).trans hθ
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The class of an identity morphism is the identity class. -/
theorem morphismClass_identity' [∀ a, SSet.KanComplex ((firstLine' X).obj a)] (x : X.Object) :
    morphismClass' (identity x) = HomClass'.id (lineObject' x) := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex'.ext ?_ ?_)
  · change (X.map _).app _ x = (X.map _).app _ ((X.map _).app _ x)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) _) x)
    refine congrArg (fun q ↦ (X.map q).app _ x) (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
    exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  · funext i; fin_cases i <;> rfl

/-- A composite has the composite class. -/
theorem IsComposite.morphismClass_eq' (hS : (firstLine' X).IsSegalSpace) {f : (Hom x y).Object}
    {g : (Hom y z).Object} {h : (Hom x z).Object} {σ : X.Simplices 2}
    (hσ : IsComposite f g h σ) :
    morphismClass' h = HomClass'.comp hS (morphismClass' f) (morphismClass' g) := by
  obtain ⟨h₂, h₀, h₁⟩ := hσ
  let v : Fin 3 → ((firstLine' X) _⦋0⦌) _⦋0⦌ :=
    fun i ↦ ((firstLine' X).vertexMap' ⦋2⦌ i).app _ σ
  have vert : ∀ (j : Fin 3) {a b : X.Object} (u : (Hom a b).Object), face j σ = u.1 →
      ∀ i, ![lineObject' a, lineObject' b] i = v ((SimplexCategory.δ j).toOrderHom i) :=
    fun j a b u hu i ↦ by
      rw [vertexMap_hom' u i, ← hu]
      exact vertexFibre'.const_map_apply (X := firstLine' X) (SimplexCategory.δ j) i _ σ
  let w := vertexFibre'.ofSimplex (X := firstLine' X) (b := ⦋2⦌) σ (x := v) fun _ ↦ rfl
  have cl : ∀ (j : Fin 3) {a b : X.Object} (u : (Hom a b).Object) (hu : face j σ = u.1),
      morphismClass' u =
        SSet.mapπ₀ (vertexFibre'.reindex _ (vert j u hu)) (SSet.π₀.mk w) := fun j a b u hu ↦ by
    refine congrArg SSet.π₀.mk (VertexFibreSimplex'.ext hu.symm (funext fun i ↦ ?_))
    exact congrArg (fun t ↦ CartesianMonoidalCategory.fst _ _ ≫ SSet.const t) (vert j u hu i)
  rw [cl 1 h h₁, cl 2 f h₂, cl 0 g h₀]
  exact (HomClass'.comp_triangle hS (SSet.π₀.mk w) (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) _ _ _).symm

/-- In an injectively fibrant Segal space composites of morphisms in one component lie in one
component. -/
theorem IsComposite.π₀_mk_eq' (hX : IsInjectivelyFibrant X) (hS : (firstLine' X).IsSegalSpace)
    {f f' : (Hom x y).Object} {g g' : (Hom y z).Object} {h h' : (Hom x z).Object}
    {σ σ' : X.Simplices 2} (hσ : IsComposite f g h σ) (hσ' : IsComposite f' g' h' σ')
    (hf : SSet.π₀.mk f = SSet.π₀.mk f') (hg : SSet.π₀.mk g = SSet.π₀.mk g') :
    SSet.π₀.mk h = SSet.π₀.mk h' := by
  have := hS.isKan
  refine π₀_mk_eq_of_morphismClass_eq' hX ?_
  rw [hσ.morphismClass_eq' hS, hσ'.morphismClass_eq' hS, morphismClass_eq_of_π₀_mk_eq' hf,
    morphismClass_eq_of_π₀_mk_eq' hg]

end MultiSimplicialSpace

end Canon
