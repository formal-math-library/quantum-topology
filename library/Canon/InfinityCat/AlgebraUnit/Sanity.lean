import Canon.AlgebraicTopology.HomotopyColimit.Cofinality.Sanity
import Canon.InfinityCat.AlgebraUnit
import Canon.InfinityCat.PresentableOperations
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.JoinFamiliesModulesEdges
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.InfinityCat.PrLTensor.TruthCharacters
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Tests for units of commutative algebra objects
-/

namespace InfinityCat.AlgebraUnitSanity

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite

universe u

variable {P : SSet.{u}} (q : P ⟶ NFin.{u})

/-- Composition with `q` acts on the vertices of maps by composition. -/
theorem ihom_map_vertex {K X Y : SSet.{u}} (p : X ⟶ Y) (e : K ⟶ X) :
    ((ihom K).map p).app _ (homVertexEquiv K X e) = homVertexEquiv K Y (e ≫ p) :=
  rfl

/-- The nullary operations are the edges over the arrow from `{*}` to `{*, 1}`. -/
theorem homVertexEquiv_mem_nullaryOperations_iff (e : (Δ[1] : SSet.{u}) ⟶ P) :
    homVertexEquiv _ _ e ∈ (nullaryOperations q).obj (op ⦋0⦌) ↔ e ≫ q = unitArrow :=
  (vertex_mem_fibre_iff _ _ _).trans
    ((Eq.congr_left (ihom_map_vertex q e)).trans (homVertexEquiv _ _).apply_eq_iff_eq)

/-- The two ends of the unit arrow are `{*}` and `{*, 1}`. -/
theorem unitArrow_ends :
    unitArrow.{u}.app _ (stdSimplex.obj₀Equiv.symm 0) = NFin.pt 0 ∧
      unitArrow.{u}.app _ (stdSimplex.obj₀Equiv.symm 1) = NFin.pt 1 := by
  constructor <;> rfl

/-- A vertex of the nullary operations is an edge whose target lies in the underlying
infinity-category and whose source lies over `{*}`. -/
theorem ends_of_nullary (e : (Δ[1] : SSet.{u}) ⟶ P) (h : e ≫ q = unitArrow) :
    q.app _ (e.app _ (stdSimplex.obj₀Equiv.symm 0)) = NFin.pt 0 ∧
      q.app _ (e.app _ (stdSimplex.obj₀Equiv.symm 1)) = NFin.pt 1 := by
  constructor
  · exact (congrArg (fun f => f.app _ (stdSimplex.obj₀Equiv.symm 0)) h).trans unitArrow_ends.1
  · exact (congrArg (fun f => f.app _ (stdSimplex.obj₀Equiv.symm 1)) h).trans unitArrow_ends.2

/-- The unit of an algebra object is its value on the arrow from `{*}` to `{*, 1}`. -/
theorem algebraUnit_apply (E : NFin.{u} ⟶ P)
    (hE : homVertexEquiv _ _ E ∈ (operadAlgebras (𝟙 NFin.{u}) q).obj (op ⦋0⦌)) :
    ((algebraUnit q).app _ ⟨_, hE⟩).1 = homVertexEquiv _ _ (unitArrow ≫ E) :=
  pre_app_vertex unitArrow P E

/-- The two images of a simplex of a fibre product agree. -/
theorem pullback_condition_app {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (a : (pullback f g).obj n) :
    f.app n ((pullback.fst f g).app n a) = g.app n ((pullback.snd f g).app n a) :=
  ConcreteCategory.congr_hom (congr_app (pullback.condition (f := f) (g := g)) n) a

/-- The edge of nullary operations that a vertex of the space of algebras with unit `η`
carries. -/
noncomputable def pathEdge {η : (nullaryOperations q : SSet.{u}) _⦋0⦌}
    (a : (algebrasWithUnit q η) _⦋0⦌) : (nullaryOperations q : SSet.{u}) _⦋1⦌ :=
  (yonedaEquiv
    (CartesianMonoidalCategory.lift (const (X := (Δ[1] : SSet.{u}))
        (((stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) :
          ((Δ[0] : SSet.{u}) ⊗ Δ[0]) _⦋0⦌))) (𝟙 _) ≫
      ((pullback.snd _ _ : algebrasWithUnit q η ⟶ _).app _ a).1.1 ≫
        (core (nullaryOperations q : SSet.{u})).ι))

/-- A vertex of the space of algebras with unit `η` carries an invertible edge from `η` to the
unit of its algebra, so its algebra has unit equivalent to `η`. -/
theorem pathEdge_spec {η : (nullaryOperations q : SSet.{u}) _⦋0⦌}
    (a : (algebrasWithUnit q η) _⦋0⦌) :
    IsInvertibleEdge (Edge.mk' (pathEdge q a)) ∧
      (nullaryOperations q : SSet.{u}).δ 1 (pathEdge q a) = η ∧
      (nullaryOperations q : SSet.{u}).δ 0 (pathEdge q a) =
        (algebraUnit q).app _ ((pullback.fst _ _ : algebrasWithUnit q η ⟶ _).app _ a).1 := by
  set x := (pullback.snd _ _ : algebrasWithUnit q η ⟶ _).app _ a with hx
  set v : ((Δ[0] : SSet.{u}) ⊗ Δ[0] : SSet.{u}) _⦋0⦌ :=
    (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  set Γ := CartesianMonoidalCategory.lift (const (X := (Δ[1] : SSet.{u})) v) (𝟙 _) ≫ x.1.1
  have hface : ∀ i : Fin 2, (nullaryOperations q : SSet.{u}).δ i (pathEdge q a) =
      (core (nullaryOperations q : SSet.{u})).ι.app _
        (SSet.yonedaEquiv (stdSimplex.δ i ≫ Γ)) := by
    intro i
    rw [pathEdge, ← Category.assoc]
    exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) _).trans
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _))
  refine ⟨?_, ?_, ?_⟩
  · exact isInvertibleEdge_of_edge_eq
      (by
        show (nullaryOperations q : SSet.{u}).map (𝟙 _) _ = _
        rw [Functor.map_id_apply, pathEdge, ← Category.assoc, SSet.yonedaEquiv_comp]
        rfl) ((SSet.yonedaEquiv Γ).2 (𝟙 _))
  · have h := x.2.1
    have e : stdSimplex.δ (1 : Fin 2) ≫ Γ = CartesianMonoidalCategory.lift
        (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) ≫ ι₀ ≫ x.1.1 := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;>
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact SSet.yonedaEquiv.injective (stdSimplex.obj₀Equiv.injective rfl)
    rw [hface 1, e, h, ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
    exact congrArg (fun z => (core (nullaryOperations q : SSet.{u})).ι.app _ z)
      (SSet.yonedaEquiv_const _)
  · have h := x.2.2
    have e : stdSimplex.δ (0 : Fin 2) ≫ Γ = CartesianMonoidalCategory.lift
        (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) ≫ ι₁ ≫ x.1.1 := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;>
          exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · exact SSet.yonedaEquiv.injective (stdSimplex.obj₀Equiv.injective rfl)
    have hc := pullback_condition_app _ _ a
    rw [hface 0, e, h, ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
    exact (congrArg (fun z => (core (nullaryOperations q : SSet.{u})).ι.app _ z) hc.symm)

/-- Every commutative algebra object, with the degenerate edge at its unit, is a point of the
space of algebras with that unit. -/
theorem nonempty_algebrasWithUnit (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    Nonempty ((algebrasWithUnit q ((algebraUnit q).app _ A)) _⦋0⦌) := by
  let a : (core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    ⟨A, fun e => isInvertibleEdge_of_edge_eq
      (by rw [Subsingleton.elim e (SimplexCategory.σ 0)]; rfl) (isInvertibleEdge_id A)⟩
  let c := (coreMap (algebraUnit q)).app _ a
  exact ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm a)
    (yonedaEquiv.symm ⟨⟨const c, const c⟩, rfl, rfl⟩) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _)).symm
      exact (SSet.yonedaEquiv_const c).symm)))⟩

/-- An invertible edge is an edge of the core. -/
theorem edge_mem_core {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) (he : IsInvertibleEdge e) :
    e.edge ∈ (core X).obj (op ⦋1⦌) := by
  intro f
  by_cases hf : f.toOrderHom 0 = f.toOrderHom 1
  · obtain ⟨g, rfl⟩ : ∃ g : ⦋0⦌ ⟶ ⦋1⦌, f = SimplexCategory.σ 0 ≫ g := by
      refine ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ (f.toOrderHom 0), ?_⟩
      ext i
      fin_cases i
      · rfl
      · exact congrArg Fin.val hf.symm
    exact isInvertibleEdge_of_edge_eq (by
      rw [op_comp, Functor.map_comp_apply]
      rfl) (isInvertibleEdge_id _)
  · obtain rfl : f = 𝟙 _ := by
      have key : ∀ a b : Fin 2, a ≤ b → ¬ a = b → a = 0 ∧ b = 1 := by decide
      obtain ⟨h₀, h₁⟩ := key _ _ (f.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)) hf
      ext i
      fin_cases i
      · exact congrArg Fin.val h₀
      · exact congrArg Fin.val h₁
    exact isInvertibleEdge_of_edge_eq (by rw [op_id, Functor.map_id_apply]; rfl) he

/-- The algebra over which a point of the space of algebras with unit `η` lies. -/
noncomputable def pointAlgebra {η : (nullaryOperations q : SSet.{u}) _⦋0⦌}
    (a : (algebrasWithUnit q η) _⦋0⦌) :
    (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌ :=
  ((pullback.fst _ _ : algebrasWithUnit q η ⟶ _).app _ a).1

/-- Every invertible edge from `η` to the unit of an algebra gives a point of the space of
algebras with unit `η` at that algebra. -/
theorem exists_algebrasWithUnit_of_edge {η : (nullaryOperations q : SSet.{u}) _⦋0⦌}
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    (e : Edge η ((algebraUnit q).app _ A)) (he : IsInvertibleEdge e) :
    ∃ a : (algebrasWithUnit q η) _⦋0⦌,
      pointAlgebra q a = A := by
  let a : (core (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    ⟨A, fun e => isInvertibleEdge_of_edge_eq
      (by rw [Subsingleton.elim e (SimplexCategory.σ 0)]; rfl) (isInvertibleEdge_id A)⟩
  let E : (Δ[1] : SSet.{u}) ⟶ (core (nullaryOperations q : SSet.{u}) : SSet.{u}) :=
    SSet.yonedaEquiv.symm ⟨e.edge, edge_mem_core e he⟩
  let c := (coreMap (algebraUnit q)).app _ a
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm
    ⟨⟨CartesianMonoidalCategory.snd _ _ ≫ E, yonedaEquiv.symm c⟩, ?_, ?_⟩) ?_), ?_⟩
  · rw [SSet.ι₀_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const (Subtype.ext ?_) |>.trans (SSet.comp_const _ _).symm
    exact (yonedaEquiv_symm_app_zero _).trans e.src_eq
  · rw [SSet.ι₁_snd_assoc, SSet.const_comp]
    refine Eq.trans (congrArg SSet.const (Subtype.ext ?_))
      ((congrArg (CartesianMonoidalCategory.snd _ _ ≫ ·) (yonedaEquiv_symm_zero c)).trans
        (SSet.comp_const _ _)).symm
    exact (yonedaEquiv_symm_app_one _).trans e.tgt_eq
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    erw [Equiv.apply_symm_apply]
  · refine congrArg Subtype.val (?_ : _ = a)
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans
        (Equiv.apply_symm_apply _ _))

/-- The algebra of a point of the space of algebras with unit `η` has unit `η`. -/
theorem hasUnit_of_point {η : (nullaryOperations q : SSet.{u}) _⦋0⦌}
    (a : (algebrasWithUnit q η) _⦋0⦌) :
    HasUnit q (pointAlgebra q a) η := by
  obtain ⟨⟨g, l, ⟨s⟩, ⟨t⟩⟩, h₂, h₃⟩ := pathEdge_spec q a
  have hs := (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have ht := (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have key : SSet.VertexIso (nullaryOperations q : SSet.{u})
      ((nullaryOperations q : SSet.{u}).δ 1 (pathEdge q a))
      ((nullaryOperations q : SSet.{u}).δ 0 (pathEdge q a)) :=
    ⟨⟨Truncated.HomotopyCategory.homMk (Edge.mk' (pathEdge q a)).toTruncated,
      Truncated.HomotopyCategory.homMk g.toTruncated, hs, by
        have hgl := ((Category.id_comp _).symm.trans (congrArg
            (· ≫ Truncated.HomotopyCategory.homMk g.toTruncated) ht.symm)).trans
          ((Category.assoc _ _ _).trans ((congrArg
            (Truncated.HomotopyCategory.homMk l.toTruncated ≫ ·) hs).trans (Category.comp_id _)))
        rw [hgl]
        exact ht⟩⟩
  rw [h₂, h₃] at key
  exact key

/-- An algebra over which a point of the space of algebras with unit `η` lies has unit `η`. -/
theorem hasUnit_of_exists_point {η : (nullaryOperations q : SSet.{u}) _⦋0⦌}
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    (h : ∃ a : (algebrasWithUnit q η) _⦋0⦌,
      pointAlgebra q a = A) :
    HasUnit q A η := by
  obtain ⟨a, rfl⟩ := h
  exact hasUnit_of_point q a

/-- In a quasicategory of nullary operations the points of the space of algebras with unit `η`
lie exactly over the algebras that have unit `η`. -/
theorem hasUnit_iff_exists_algebrasWithUnit [Quasicategory (nullaryOperations q : SSet.{u})]
    {η : (nullaryOperations q : SSet.{u}) _⦋0⦌}
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    HasUnit q A η ↔ ∃ a : (algebrasWithUnit q η) _⦋0⦌,
      pointAlgebra q a = A := by
  constructor
  · rintro ⟨m⟩
    obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
    refine exists_algebrasWithUnit_of_edge q A ε ((isInvertibleEdge_iff_edge ε).2 ?_)
    rw [isInvertibleEdge_iff_isIso_homMk, hε]
    exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
  · rintro ⟨a, rfl⟩
    exact hasUnit_of_point q a

/-- A simplicial set with one simplex in every degree is contractible. -/
theorem isContractible_of_unique {X : SSet.{u}} (x : X _⦋0⦌)
    (h : ∀ n, Subsingleton (X.obj n)) : X.IsContractible :=
  CofinalitySanity.isContractible_of_homotopy (yonedaEquiv.symm x)
    (CofinalitySanity.homotopyOfEq (by ext n y; exact @Subsingleton.elim _ (h n) _ _))

/-- A simplicial set without vertices is not contractible. -/
theorem not_isContractible_of_isEmpty {X : SSet.{u}} [IsEmpty (X _⦋0⦌)] :
    ¬ X.IsContractible := fun h => by
  have he : ∀ n, IsEmpty (X.obj n) := fun n =>
    ⟨fun x => isEmptyElim (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩
  let f : X ⟶ CofinalitySanity.emptySSet.{u} :=
    { app := fun n => ↾fun x => (he n).elim x
      naturality := fun n m φ => by ext x; exact (he n).elim x }
  obtain ⟨g, -⟩ := (h CofinalitySanity.emptySSet).1 f
  exact (g.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _))).elim

/-- In a simplicial subset generated by one vertex there is one simplex in every degree. -/
theorem subsingleton_fibre_obj {X Y : SSet.{u}} {p : X ⟶ Y} (hp : ∀ n, Function.Injective (p.app n))
    (y : Y _⦋0⦌) (n : SimplexCategoryᵒᵖ) : Subsingleton ((fibre p y).obj n) :=
  ⟨fun a b => Subtype.ext <| hp n <| by
    obtain ⟨d, hd⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.2
    obtain ⟨d', hd'⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 b.2
    rw [← hd, ← hd', Subsingleton.elim d d']⟩

/-- The identity of `N(Fin_*)` is an algebra object of the identity. -/
theorem id_mem_operadAlgebras :
    homVertexEquiv NFin.{u} NFin.{u} (𝟙 _) ∈
      (operadAlgebras (𝟙 NFin.{u}) (𝟙 NFin.{u})).obj (op ⦋0⦌) := by
  refine ⟨(vertex_mem_fibre_iff _ _ _).2 ?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
  · rw [CategoryTheory.Functor.map_id]; rfl
  · rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact ⟨Category.id_comp _, fun e he => he⟩

/-- In the terminal operad the space of commutative algebra objects with the given unit is
contractible: there is one algebra, and its unit is the unit arrow. -/
theorem isContractible_algebrasWithUnit_id (η : (nullaryOperations (𝟙 NFin.{u}) : SSet.{u}) _⦋0⦌) :
    (algebrasWithUnit (𝟙 NFin.{u}) η).IsContractible := by
  have hinj : ∀ (K : SSet.{u}) n, Function.Injective (((ihom K).map (𝟙 NFin.{u})).app n) := by
    intro K n a b h
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  have hops : ∀ n, Subsingleton ((nullaryOperations (𝟙 NFin.{u}) : SSet.{u}).obj n) := fun n =>
    subsingleton_fibre_obj (hinj _) _ n
  have halg : ∀ n, Subsingleton ((operadAlgebras (𝟙 NFin.{u}) (𝟙 NFin.{u}) : SSet.{u}).obj n) :=
    fun n => ⟨fun a b => by
      have := @Subsingleton.elim _ (subsingleton_fibre_obj (hinj NFin.{u}) _ n)
        (⟨a.1, a.2.1⟩ : (fibre _ (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _))).obj n) ⟨b.1, b.2.1⟩
      exact Subtype.ext (Subtype.mk.inj this)⟩
  have hcore : ∀ (X : SSet.{u}), (∀ n, Subsingleton (X.obj n)) →
      ∀ n, Subsingleton ((core X : SSet.{u}).obj n) := fun X hX n =>
    ⟨fun a b => Subtype.ext (@Subsingleton.elim _ (hX n) _ _)⟩
  have hhom : ∀ (K X : SSet.{u}), (∀ n, Subsingleton (X.obj n)) → Subsingleton (K ⟶ X) :=
    fun K X hX => ⟨fun f g => by ext n y; exact @Subsingleton.elim _ (hX n) _ _⟩
  let c : (core (nullaryOperations (𝟙 NFin.{u}) : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    (coreMap (algebraUnit (𝟙 NFin.{u}))).app _ ⟨⟨_, id_mem_operadAlgebras⟩, fun e =>
      isInvertibleEdge_of_edge_eq (by rw [Subsingleton.elim e (SimplexCategory.σ 0)]; rfl)
        (isInvertibleEdge_id _)⟩
  refine isContractible_of_unique ?_ fun ⟨n⟩ => ?_
  · refine yonedaEquiv (pullback.lift
      (yonedaEquiv.symm ⟨⟨_, id_mem_operadAlgebras⟩, fun e =>
        isInvertibleEdge_of_edge_eq (by rw [Subsingleton.elim e (SimplexCategory.σ 0)]; rfl)
          (isInvertibleEdge_id _)⟩)
      (yonedaEquiv.symm ⟨⟨const c, const c⟩, ?_, ?_⟩) ?_)
    all_goals exact @Subsingleton.elim _ (hhom _ _ (hcore _ hops)) _ _
  · have := hcore _ halg (op n)
    refine ⟨fun a b => ?_⟩
    have h₁ := @Subsingleton.elim _ (hcore _ halg (op n)) ((pullback.fst _ _ : algebrasWithUnit _ η ⟶ _).app (op n) a)
      ((pullback.fst _ _ : algebrasWithUnit _ η ⟶ _).app (op n) b)
    have h₂ : (pullback.snd _ _ : algebrasWithUnit _ η ⟶ _).app (op n) a =
        (pullback.snd _ _ : algebrasWithUnit _ η ⟶ _).app (op n) b :=
      Subtype.ext (Prod.ext (@Subsingleton.elim _ (hhom _ _ (hcore _ hops)) _ _)
        (@Subsingleton.elim _ (hhom _ _ (hcore _ hops)) _ _))
    have : yonedaEquiv.symm a = yonedaEquiv.symm b := by
      apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        refine (SSet.yonedaEquiv_comp (n := n) _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp (n := n) _ _).symm)
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h₁
      · apply SSet.yonedaEquiv.injective
        refine (SSet.yonedaEquiv_comp (n := n) _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp (n := n) _ _).symm)
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h₂
    exact SSet.yonedaEquiv.symm.injective this

/-- A simplicial set over `N(Fin_*)` with no vertex over `{*, 1, 2}`, such as the arrow from
`{*}` to `{*, 1}`, has no commutative algebra object. -/
theorem isEmpty_operadAlgebras_arrow :
    IsEmpty ((operadAlgebras (𝟙 NFin.{u}) unitArrow.{u} : SSet.{u}) _⦋0⦌) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨x, hx, hx'⟩ := E
  have h : (homVertexEquiv _ _).symm x ≫ unitArrow = 𝟙 _ :=
    ((vertex_mem_fullSubcomplex_iff _).1 hx').1
  have h₂ := congrArg (fun f => f.app _ (NFin.pt.{u} 2)) h
  simp only [NatTrans.comp_app, comp_apply, NatTrans.id_app, id_apply] at h₂
  obtain ⟨i, hi⟩ : ∃ i, ((homVertexEquiv _ _).symm x).app _ (NFin.pt.{u} 2) =
      stdSimplex.obj₀Equiv.symm i := ⟨_, (stdSimplex.obj₀Equiv.symm_apply_apply _).symm⟩
  rw [hi] at h₂
  fin_cases i
  · exact absurd (congrArg (fun v => (nerveEquiv v).card) (unitArrow_ends.1.symm.trans h₂))
      (by simp only [NFin.pt, Equiv.apply_symm_apply]; decide)
  · exact absurd (congrArg (fun v => (nerveEquiv v).card) (unitArrow_ends.2.symm.trans h₂))
      (by simp only [NFin.pt, Equiv.apply_symm_apply]; decide)

/-- A fibre product with a simplicial set without vertices has no vertices. -/
theorem isEmpty_pullback_vertices {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : IsEmpty (X _⦋0⦌)) : IsEmpty ((pullback f g) _⦋0⦌) :=
  ⟨fun a => h.elim ((pullback.fst f g).app _ a)⟩

/-- In the arrow as a simplicial set over `N(Fin_*)` a nullary operation has no commutative
algebra object with it as unit. -/
theorem not_isContractible_algebrasWithUnit_arrow
    (η : (nullaryOperations unitArrow.{u} : SSet.{u}) _⦋0⦌) :
    ¬ (algebrasWithUnit unitArrow.{u} η).IsContractible := by
  have := isEmpty_operadAlgebras_arrow.{u}
  have : IsEmpty ((core (operadAlgebras (𝟙 NFin.{u}) unitArrow.{u} : SSet.{u}) : SSet.{u}) _⦋0⦌) :=
    ⟨fun a => isEmptyElim a.1⟩
  have : IsEmpty ((algebrasWithUnit unitArrow.{u} η) _⦋0⦌) :=
    isEmpty_pullback_vertices _ _ inferInstance
  exact not_isContractible_of_isEmpty

/-- The nullary operation `𝟙` of the arrow. -/
theorem id_mem_nullaryOperations_arrow :
    homVertexEquiv _ _ (𝟙 (Δ[1] : SSet.{u})) ∈ (nullaryOperations unitArrow.{u}).obj (op ⦋0⦌) :=
  (homVertexEquiv_mem_nullaryOperations_iff _ _).2 (Category.id_comp _)

section Join

open ChainFactorization.JoinFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- The element that an operation without inputs of a join-semilattice takes as its value. -/
noncomputable def operationValue
    (v : (nullaryOperations (JoinFam.proj L) : SSet.{u}) _⦋0⦌) : L :=
  memOr (valueAt v.1 (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ⊥ 0

omit [OrderBot L] in
/-- The number of members at the end `i` of an operation without inputs. -/
theorem card_valueAt (v : (nullaryOperations (JoinFam.proj L) : SSet.{u}) _⦋0⦌) (i : Fin 2) :
    (valueAt v.1 (stdSimplex.obj₀Equiv.symm i)).card =
      ((unitArrow.{u}.app _ (stdSimplex.obj₀Equiv.symm i) :
        ComposableArrows FinPtd.{u} 0).left).card :=
  congrArg (fun φ : Δ[1] ⟶ NFin.{u} =>
    ((φ.app _ (stdSimplex.obj₀Equiv.symm i) : ComposableArrows FinPtd.{u} 0).left).card)
      (symm_comp_proj (le_refl (nullaryOperations (JoinFam.proj L))) v)

/-- An operation without inputs is determined by its value. -/
theorem operationValue_injective : Function.Injective (operationValue (L := L)) := by
  intro v w h
  refine Subtype.ext (symm_injective (hom_ext ((symm_comp_proj (le_refl _) v).trans
    (symm_comp_proj (le_refl _) w).symm) fun a => ?_))
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  refine ComposableArrows.ext₀ ?_
  fin_cases i
  · exact ext_memOr (card_valueAt v 0) (card_valueAt w 0) ⊥ fun j => by
      have hj : (0 : ℕ) = ((unitArrow.{u}.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        ComposableArrows FinPtd.{u} 0).left).card := rfl
      exact absurd j.2 (by omega)
  · exact ext_memOr (m := 1) (card_valueAt v 1) (card_valueAt w 1) ⊥ fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact h

/-- Along an edge the values increase. -/
theorem operationValue_le {v w : (nullaryOperations (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
    (e : Edge v w) : operationValue v ≤ operationValue w := by
  have h0 : (yonedaEquiv.symm e.edge).app _ (InitialVertex.V 0) = v :=
    ((ModFam.app_obj₀ (yonedaEquiv.symm e.edge) (0 : Fin 2)).trans (congrArg _ (Equiv.apply_symm_apply _ _))).trans
      ((congrArg (fun f => (nullaryOperations (JoinFam.proj L) : SSet.{u}).map f e.edge)
        (congrArg Quiver.Hom.op (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by
          ext j; fin_cases j; rfl))).trans e.src_eq)
  have h1 : (yonedaEquiv.symm e.edge).app _ (InitialVertex.V 1) = w :=
    ((ModFam.app_obj₀ (yonedaEquiv.symm e.edge) (1 : Fin 2)).trans (congrArg _ (Equiv.apply_symm_apply _ _))).trans
      ((congrArg (fun f => (nullaryOperations (JoinFam.proj L) : SSet.{u}).map f e.edge)
        (congrArg Quiver.Hom.op (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by
          ext j; fin_cases j; rfl))).trans e.tgt_eq)
  have h := le_of_edge (le_refl (nullaryOperations (JoinFam.proj L))) (yonedaEquiv.symm e.edge)
    (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) 0 ⊥
    (by rw [h0]; exact (card_valueAt v 1).symm ▸ Nat.one_pos)
  rwa [h0, h1] at h

/-- The value of the unit of an algebra is the element of the algebra. -/
theorem operationValue_algebraUnit
    (A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    operationValue ((algebraUnit (JoinFam.proj L)).app _ A) = ModFam.algebraValue A := by
  obtain ⟨E, rfl⟩ : ∃ E : {E : NFin.{u} ⟶ nerve (JoinFam L) //
      homVertexEquiv _ _ E ∈ (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L)).obj (op ⦋0⦌)},
      ⟨_, E.2⟩ = A :=
    ⟨⟨(homVertexEquiv _ _).symm A.1, (Equiv.apply_symm_apply _ _).symm ▸ A.2⟩,
      Subtype.ext (Equiv.apply_symm_apply _ _)⟩
  unfold operationValue valueAt ModFam.algebraValue algebraSection
  rw [algebraUnit_apply (JoinFam.proj L) E.1 E.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- Equivalent operations without inputs have the same value. -/
theorem operationValue_eq_of_vertexIso
    {v w : (nullaryOperations (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
    (h : SSet.VertexIso (nullaryOperations (JoinFam.proj L) : SSet.{u}) v w) :
    operationValue v = operationValue w := by
  obtain ⟨e⟩ := h
  let F : ((truncation 2).obj (nullaryOperations (JoinFam.proj L) : SSet.{u})).HomotopyCategory ⥤
      L :=
    Truncated.HomotopyCategory.lift (fun v => operationValue v)
      (fun e => homOfLE (operationValue_le (Edge.ofTruncated e)))
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
  have h₁ : F.obj ((hoFunctor.obj.equiv _).symm v) ≤ F.obj ((hoFunctor.obj.equiv _).symm w) :=
    leOfHom (F.map e.hom)
  have h₂ : F.obj ((hoFunctor.obj.equiv _).symm w) ≤ F.obj ((hoFunctor.obj.equiv _).symm v) :=
    leOfHom (F.map e.inv)
  exact le_antisymm h₁ h₂

/-- In a join-semilattice an algebra has the unit of another one only when they are equal: an
algebra above it does not. -/
theorem eq_of_hasUnit {A B : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
    (h : HasUnit (JoinFam.proj L) A ((algebraUnit (JoinFam.proj L)).app _ B)) : A = B := by
  refine ModFam.algebraValue_injective ?_
  rw [← operationValue_algebraUnit, ← operationValue_algebraUnit]
  exact (operationValue_eq_of_vertexIso h).symm

/-- An algebra has its own unit. -/
theorem hasUnit_algebraUnit {P : SSet.{u}} (q : P ⟶ NFin.{u})
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    HasUnit q A ((algebraUnit q).app _ A) :=
  ⟨Iso.refl _⟩

/-- In a join-semilattice at most one algebra, with one comparison, has a given operation as its
unit: an algebra above it is none. -/
theorem subsingleton_algebrasWithUnit
    (η : (nullaryOperations (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    Subsingleton ((algebrasWithUnit (JoinFam.proj L) η) _⦋0⦌) := by
  have hval : ∀ a : (algebrasWithUnit (JoinFam.proj L) η) _⦋0⦌,
      ModFam.algebraValue ((pullback.fst _ _ : algebrasWithUnit _ η ⟶ _).app _ a).1 =
        operationValue η := fun a => by
    obtain ⟨h₁, h₂, h₃⟩ := pathEdge_spec (JoinFam.proj L) a
    obtain ⟨g, -, -, -⟩ := h₁
    rw [← operationValue_algebraUnit, ← h₃]
    exact le_antisymm ((operationValue_le g).trans_eq (congrArg _ h₂))
      ((congrArg _ h₂).symm.trans_le (operationValue_le (Edge.mk' (pathEdge _ a))))
  have hsep : SSet.NerveLimit.VertexSeparated
      (core (nullaryOperations (JoinFam.proj L) : SSet.{u}) : SSet.{u}) := fun T F G hFG =>
    (cancel_mono (core _).ι).1 (vertexSeparated (le_refl _) _ _ fun t =>
      congrArg Subtype.val (hFG t))
  refine ⟨fun a b => ?_⟩
  have e₁ : (pullback.fst _ _ : algebrasWithUnit _ η ⟶ _).app _ a =
      (pullback.fst _ _ : algebrasWithUnit _ η ⟶ _).app _ b :=
    Subtype.ext (ModFam.algebraValue_injective ((hval a).trans (hval b).symm))
  have e₂ : (pullback.snd _ _ : algebrasWithUnit _ η ⟶ _).app _ a =
      (pullback.snd _ _ : algebrasWithUnit _ η ⟶ _).app _ b := by
    set x := (pullback.snd _ _ : algebrasWithUnit _ η ⟶ _).app _ a
    set y := (pullback.snd _ _ : algebrasWithUnit _ η ⟶ _).app _ b
    have hv : x.1.2 = y.1.2 := yonedaEquiv.injective ((pullback_condition_app _ _ a).symm.trans
      ((congrArg ((coreMap (algebraUnit _)).app _) e₁).trans (pullback_condition_app _ _ b)))
    refine Subtype.ext (Prod.ext (hsep _ _ fun z => ?_) hv)
    obtain ⟨⟨z₀, z₁⟩, z₂⟩ := z
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z₂
    fin_cases i
    · exact (congrArg (fun φ => φ.app _ (z₀, z₁)) (x.2.1.trans y.2.1.symm) : _)
    · exact (congrArg (fun φ => φ.app _ (z₀, z₁))
        (x.2.2.trans ((congrArg (CartesianMonoidalCategory.snd _ _ ≫ ·) hv).trans y.2.2.symm)) : _)
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ e₁).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  · exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ e₂).trans (SSet.yonedaEquiv_symm_comp _ _).symm)

end Join

section Conjunction

open InfinityCat.Conjunction

universe w

/-- An edge out of the empty family with constant value is the edge of that object. -/
theorem edge_eq_objectEdge {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T)
    (x : T _⦋0⦌) (C : Fin 0 → PresentableObj.{w, u})
    (f : ∀ j : Fin 1, piSSet (fun i : {i // FinPtd.fold.{u} 0 i = some j} => (C i.1).carrier) ⟶
      (PrLTensor.member hT).carrier)
    (hf : ∀ j, PreservesColimitsSeparately.{w} (f j)) (h : ∀ j, f j = SSet.const x) :
    PrLTensor.edge C (fun _ : Fin 1 => PrLTensor.member hT) (FinPtd.fold.{u} 0) f hf =
      PrLTensor.objectEdge hT x := by
  obtain rfl : C = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : f = fun _ => SSet.const x := funext h
  rfl

/-- **Example.**  Among presentable infinity-categories the truth values with conjunction are a
commutative algebra whose unit is truth: the empty conjunction. -/
theorem algebraUnit_conjunction :
    (algebraUnit PrLTensor.proj.{w, u}).app _ Conjunction.algebra.{w, u} =
      PrLTensor.objectOperation Conjunction.isPresentable_nerve.{w, u}
        (nerveEquiv.symm (ULift.up true)) := by
  refine Subtype.ext ((algebraUnit_apply PrLTensor.proj.{w, u} sectionMap
    Conjunction.algebra.{w, u}.2).trans (congrArg (homVertexEquiv _ _) ?_))
  rw [unitArrow, SSet.yonedaEquiv_symm_comp]
  refine congrArg SSet.yonedaEquiv.symm (Eq.trans ?_ (edge_eq_objectEdge (T := nerve Truth.{u})
    Conjunction.isPresentable_nerve (nerveEquiv.symm (ULift.up true)) (fun _ => truth)
    (fun j => all (ι := {i // FinPtd.fold.{u} 0 i = some j}))
    (fun _ => preservesColimitsSeparately_all) fun j => ?_))
  · exact congrArg
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · refine Conjunction.nerve_hom_ext fun v => Eq.trans ?_ (SSet.const_app_vertex
      (Y := nerve Truth.{u}) (nerveEquiv.symm (ULift.up true)) v).symm
    exact nerveEquiv.injective ((ULift.ext _ _ ((all_app_zero v).2 fun i => i.1.elim0)).trans
      (nerveEquiv.apply_symm_apply _).symm)

/-- **Example.**  The conjunction algebra has unit truth, so the space of algebras among
presentable infinity-categories with unit truth has a point. -/
theorem hasUnit_conjunction :
    HasUnit PrLTensor.proj.{w, u} Conjunction.algebra.{w, u}
      (PrLTensor.objectOperation Conjunction.isPresentable_nerve.{w, u}
        (nerveEquiv.symm (ULift.up true))) :=
  ⟨eqToIso (congrArg _ algebraUnit_conjunction.symm)⟩

/-- **Non-example.**  The conjunction algebra does not have falsity as its unit: the operation
of falsity is not equivalent to that of truth. -/
theorem not_hasUnit_conjunction_false :
    ¬ HasUnit PrLTensor.proj.{w, u} Conjunction.algebra.{w, u}
      (PrLTensor.objectOperation Conjunction.isPresentable_nerve.{w, u}
        (nerveEquiv.symm (ULift.up false))) := fun h => by
  obtain ⟨m⟩ := h
  exact not_vertexIso_objectOperation_false_true
    ⟨m ≪≫ eqToIso (congrArg _ algebraUnit_conjunction)⟩

/-- **Non-example.**  So no point of the space of algebras with falsity as unit lies over the
conjunction algebra. -/
theorem not_exists_algebrasWithUnit_conjunction_false :
    ¬ ∃ a : (algebrasWithUnit PrLTensor.proj.{w, u}
        (PrLTensor.objectOperation Conjunction.isPresentable_nerve.{w, u}
          (nerveEquiv.symm (ULift.up false)))) _⦋0⦌,
      pointAlgebra _ a = Conjunction.algebra.{w, u} := by
  intro h
  exact not_hasUnit_conjunction_false (hasUnit_of_exists_point _ _ h)

end Conjunction

end InfinityCat.AlgebraUnitSanity
