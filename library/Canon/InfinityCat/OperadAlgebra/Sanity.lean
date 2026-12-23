import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.CommutativeAlgebraObject
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ConstantSections
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# Tests of the algebras over an ∞-operad in an ∞-operad

* Inert edges. For the commutative ∞-operad the inert edges are the edges of the inert maps; in
  the trivial ∞-operad every edge is inert.
* Maps of ∞-operads. Identities and composites are maps of ∞-operads. The commutative ∞-operad
  receives exactly one map of ∞-operads from every map to `N(Fin_*)`, the map itself: it is the
  final ∞-operad. The inclusion of the trivial ∞-operad into a larger simplicial subset of
  `N(Fin_*)` is a map of ∞-operads if the larger class of maps can be cancelled along the inert
  maps, and it is not one for the inert maps together with the maps `⟨1⟩ → ⟨n⟩` to the base
  point: the edge of `⟨1⟩ → ⟨0⟩` is no longer coCartesian there. There is no map of ∞-operads
  from the commutative to the trivial ∞-operad.
* Algebras. The vertices of the simplicial set of `O`-algebras in `P` are the maps of ∞-operads;
  the simplicial set lies over the vertex `p` of the maps from `O` to `N(Fin_*)` and is full in
  the fibre over `p`: a simplex of the fibre lies in it as soon as its vertices do, and its edges
  are the natural transformations over `N(Fin_*)` between maps of ∞-operads. The algebras of
  `O` in the commutative ∞-operad form a point; the commutative ∞-operad has no algebra in the
  trivial one; a map over `N(Fin_*)` that is not a map of ∞-operads is a vertex of the fibre and
  not an algebra.
* Commutative algebra objects. The algebras over the commutative ∞-operad in a symmetric
  monoidal ∞-category are its commutative algebra objects. In a partial order with finite joins
  as tensor product every element `x` is one, and the simplicial set of algebras has an edge
  from the algebra of `x` to the algebra of `y` exactly when `x ≤ y`: it has edges that are not
  invertible.
-/

namespace InfinityCat

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

variable {O P Q : SSet.{u}}

/-! ### Inert edges -/

/-- For the commutative ∞-operad the inert edges are the edges of the inert maps. -/
theorem isInertEdgeOver_id_iff (e : NFin.{u} _⦋1⦌) :
    IsInertEdgeOver (𝟙 NFin.{u}) e ↔ NFin.IsInertEdge e :=
  ⟨fun h => h.1, fun h => ⟨h, isCoCartesianEdge_id e⟩⟩

/-- In the trivial ∞-operad every edge is inert. -/
theorem isInertEdgeOver_triv
    (e : (NFin.arrows (fun _ _ f => FinPtd.IsInert.{u} f) : SSet.{u}) _⦋1⦌) :
    IsInertEdgeOver (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι e :=
  ⟨(NFin.arrows.mem_one_iff FinPtd.IsInert.id e.1).1 e.2, NFin.arrows.isCoCartesianEdge_isInert e⟩

/-! ### Maps of ∞-operads -/

/-- The identity is a map of ∞-operads. -/
theorem isOperadMap_id (p : O ⟶ NFin.{u}) : IsOperadMap p p (𝟙 O) :=
  ⟨Category.id_comp p, fun _ he => he⟩

/-- Maps of ∞-operads compose. -/
theorem isOperadMap_comp {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}} {r : Q ⟶ NFin.{u}} {F : O ⟶ P}
    {G : P ⟶ Q} (hF : IsOperadMap p q F) (hG : IsOperadMap q r G) : IsOperadMap p r (F ≫ G) :=
  ⟨by rw [Category.assoc, hG.1, hF.1], fun e he => hG.2 _ (hF.2 e he)⟩

/-- The commutative ∞-operad is final: a map to `N(Fin_*)` over `N(Fin_*)` is a map of ∞-operads
to the commutative ∞-operad exactly when it is the structure map. -/
theorem isOperadMap_comm_iff (p F : O ⟶ NFin.{u}) : IsOperadMap p (𝟙 NFin.{u}) F ↔ F = p :=
  ⟨fun h => (Category.comp_id F).symm.trans h.1, by
    rintro rfl
    exact ⟨Category.comp_id _, fun e he => ⟨he.1, isCoCartesianEdge_id _⟩⟩⟩

/-- The only map of ∞-operads from the commutative ∞-operad to itself is the identity. -/
theorem isOperadMap_id_comm_iff (F : NFin.{u} ⟶ NFin.{u}) :
    IsOperadMap (𝟙 NFin.{u}) (𝟙 NFin.{u}) F ↔ F = 𝟙 NFin.{u} :=
  isOperadMap_comm_iff _ F

/-- The inclusion of the trivial ∞-operad into the simplicial subset of a class `W` of maps that
contains the identities and the inert maps is a map of ∞-operads, if `W` can be cancelled along
the inert maps: so it is for every ∞-operad cut out of `N(Fin_*)` by a class of maps. -/
theorem isOperadMap_homOfLE_triv (W : MorphismProperty FinPtd.{u})
    (hid : ∀ a : FinPtd.{u}, W (𝟙 a))
    (hin : ∀ ⦃a b : FinPtd.{u}⦄ (f : a ⟶ b), FinPtd.IsInert f → W f)
    (hcan : ∀ {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c), FinPtd.IsInert f → W (f ≫ g) → W g) :
    IsOperadMap (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι (NFin.arrows W).ι
      (Subcomplex.homOfLE (NFin.arrows.mono hin)) :=
  ⟨rfl, fun e he => ⟨he.1, NFin.arrows.isCoCartesianEdge_ι hid _ fun h hh =>
    hcan _ h ((NFin.arrows.mem_one_iff FinPtd.IsInert.id e.1).1 e.2) hh⟩⟩

/-- That inert edges go to coCartesian edges matters. The inclusion of the trivial ∞-operad into
the simplicial subset of the inert maps together with the maps from `⟨1⟩` to the base point lies
over `N(Fin_*)`, but it is not a map of ∞-operads: the edge of the inert map `⟨1⟩ → ⟨0⟩` is
not coCartesian in the larger subset. -/
theorem not_isOperadMap_homOfLE_inertOrZeroFromOne :
    ¬ IsOperadMap (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι
      (NFin.arrows FinPtd.inertOrZeroFromOne.{u}).ι
      (Subcomplex.homOfLE (NFin.arrows.mono fun _ _ _ hf => Or.inl hf)) := fun h =>
  NFin.arrows.not_isCoCartesianEdge_inertOrZeroFromOne _ rfl
    (h.2 ⟨ComposableArrows.mk₁ FinPtd.toZero.{u},
      (NFin.arrows.mem_one_iff FinPtd.IsInert.id _).2 FinPtd.isInert_toZero⟩
      (isInertEdgeOver_triv _)).2

/-- There is no map of ∞-operads from the commutative ∞-operad to the trivial one: the map
`⟨2⟩ → ⟨1⟩` that sends both points other than the base point to `1` is not inert. -/
theorem not_isOperadMap_comm_triv
    (F : NFin.{u} ⟶ (NFin.arrows (fun _ _ f => FinPtd.IsInert.{u} f) : SSet.{u})) :
    ¬ IsOperadMap (𝟙 NFin.{u}) (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι F := fun h => by
  have hmem := (F.app _ (NFin.fold 2).edge).2
  rw [show (F.app _ (NFin.fold 2).edge).1 = (NFin.fold 2).edge from
    congrFun (congrArg (fun φ => φ.app (op ⦋1⦌)) h.1) _] at hmem
  exact FinPtd.not_isInert_fold_two ((NFin.arrows.mem_one_iff FinPtd.IsInert.id _).1 hmem)

/-! ### Algebras -/

/-- The vertices of the simplicial set of `O`-algebras in `P` are the maps of ∞-operads. -/
theorem homVertexEquiv_mem_operadAlgebras_iff (p : O ⟶ NFin.{u}) (q : P ⟶ NFin.{u})
    (F : O ⟶ P) :
    homVertexEquiv O P F ∈ (operadAlgebras p q).obj (op ⦋0⦌) ↔ IsOperadMap p q F := by
  constructor
  · rintro ⟨-, h⟩
    have h' : IsOperadMap p q ((homVertexEquiv O P).symm (homVertexEquiv O P F)) :=
      (vertex_mem_fullSubcomplex_iff _).1 h
    rwa [Equiv.symm_apply_apply] at h'
  · intro h
    refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      exact congrArg (homVertexEquiv O _) h.1
    · change IsOperadMap p q ((homVertexEquiv O P).symm (homVertexEquiv O P F))
      rwa [Equiv.symm_apply_apply]

/-- The simplicial set of `O`-algebras in `P` lies over the vertex `p` of the simplicial set of
maps from `O` to `N(Fin_*)`: its simplices are simplices of functors over `N(Fin_*)`. -/
theorem operadAlgebras_ι_comp (p : O ⟶ NFin.{u}) (q : P ⟶ NFin.{u}) :
    (operadAlgebras p q).ι ≫ (ihom O).map q = SSet.const (homVertexEquiv O NFin.{u} p) := by
  have h : operadAlgebras p q ≤ fibre ((ihom O).map q) (homVertexEquiv O NFin.{u} p) :=
    inf_le_left
  rw [← Subcomplex.homOfLE_ι h, Category.assoc, fibre_ι_comp]
  rfl

/-- Every map `p : O ⟶ N(Fin_*)` has exactly one algebra in the commutative ∞-operad, the map
`p` itself. -/
theorem vertex_mem_operadAlgebras_comm_iff (p : O ⟶ NFin.{u})
    (x : ((ihom O).obj NFin.{u}) _⦋0⦌) :
    x ∈ (operadAlgebras p (𝟙 NFin.{u})).obj (op ⦋0⦌) ↔ x = homVertexEquiv O _ p := by
  obtain ⟨F, rfl⟩ := (homVertexEquiv O NFin.{u}).surjective x
  rw [homVertexEquiv_mem_operadAlgebras_iff, isOperadMap_comm_iff, Equiv.apply_eq_iff_eq]

/-- The commutative ∞-operad has no algebra in the trivial ∞-operad. -/
theorem operadAlgebras_comm_triv_obj_zero :
    (operadAlgebras (𝟙 NFin.{u}) (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι).obj
      (op ⦋0⦌) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨F, rfl⟩ := (homVertexEquiv _ _).surjective x
  exact not_isOperadMap_comm_triv F ((homVertexEquiv_mem_operadAlgebras_iff _ _ F).1 hx)

/-- The simplicial set of `O`-algebras in `P` is full in the fibre over `p`: a simplex of the
simplicial set of maps lies in it exactly when it lies in the fibre over the vertex `p` and all
its vertices are maps of ∞-operads. -/
theorem mem_operadAlgebras_iff (p : O ⟶ NFin.{u}) (q : P ⟶ NFin.{u}) {n : SimplexCategoryᵒᵖ}
    (x : ((ihom O).obj P).obj n) :
    x ∈ (operadAlgebras p q).obj n ↔
      x ∈ (fibre ((ihom O).map q) (homVertexEquiv O NFin.{u} p)).obj n ∧
        ∀ v : ⦋0⦌ ⟶ n.unop,
          IsOperadMap p q ((homVertexEquiv O P).symm (((ihom O).obj P).map v.op x)) :=
  Iff.rfl

/-- The edges of the simplicial set of `O`-algebras in `P`: the edge of the simplicial set of
maps given by `H : O ⊗ Δ[1] ⟶ P`, a natural transformation from `ι₀ ≫ H` to `ι₁ ≫ H`, lies in
it exactly when `H` lies over `p` and `ι₀ ≫ H`, `ι₁ ≫ H` are maps of ∞-operads. -/
theorem edge_mem_operadAlgebras_iff (p : O ⟶ NFin.{u}) (q : P ⟶ NFin.{u})
    (H : O ⊗ Δ[1] ⟶ P) :
    yonedaEquiv (MonoidalClosed.curry H) ∈ (operadAlgebras p q).obj (op ⦋1⦌) ↔
      H ≫ q = CartesianMonoidalCategory.fst O Δ[1] ≫ p ∧ IsOperadMap p q (ι₀ ≫ H) ∧
        IsOperadMap p q (ι₁ ≫ H) := by
  have h2 : yonedaEquiv (MonoidalClosed.curry H) ∈ (fullSubcomplex ((ihom O).obj P)
      {x | IsOperadMap p q ((homVertexEquiv O P).symm x)}).obj (op ⦋1⦌) ↔
        IsOperadMap p q (ι₀ ≫ H) ∧ IsOperadMap p q (ι₁ ≫ H) := by
    rw [FullSubcomplexSanity.edge_mem_iff, SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry,
      SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry]
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  exact and_congr (SymmetricMonoidalSanity.yonedaEquiv_curry_mem_fibre_iff p q H) h2

/-- The algebras of `O` in the commutative ∞-operad form a point: the simplicial set of algebras
is the simplicial subset of the vertex `p` and its degeneracies. -/
theorem operadAlgebras_comm (p : O ⟶ NFin.{u}) :
    operadAlgebras p (𝟙 NFin.{u}) = Subcomplex.ofSimplex (homVertexEquiv O NFin.{u} p) := by
  have hf : fibre ((ihom O).map (𝟙 NFin.{u})) (homVertexEquiv O NFin.{u} p) =
      Subcomplex.ofSimplex (homVertexEquiv O NFin.{u} p) := by
    rw [(ihom O).map_id]
    rfl
  refine le_antisymm (inf_le_left.trans hf.le) (le_inf hf.ge ?_)
  rw [Subcomplex.ofSimplex_le_iff]
  exact (vertex_mem_fullSubcomplex_iff _).2
    (by
      change IsOperadMap p (𝟙 NFin.{u}) ((homVertexEquiv O NFin.{u}).symm (homVertexEquiv O _ p))
      rw [Equiv.symm_apply_apply]
      exact (isOperadMap_comm_iff p p).2 rfl)

/-- That the vertices are maps of ∞-operads matters. The inclusion of the trivial ∞-operad into
the simplicial subset of the inert maps together with the maps from `⟨1⟩` to the base point is
a vertex of the fibre over the structure map, but it is not an algebra. -/
theorem homVertexEquiv_homOfLE_mem_fibre_notMem_operadAlgebras :
    homVertexEquiv _ _ (Subcomplex.homOfLE (NFin.arrows.mono
        (W := fun _ _ f => FinPtd.IsInert.{u} f) (W' := FinPtd.inertOrZeroFromOne.{u})
        fun _ _ _ hf => Or.inl hf)) ∈
      (fibre ((ihom _).map (NFin.arrows FinPtd.inertOrZeroFromOne.{u}).ι)
        (homVertexEquiv _ NFin.{u} (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι)).obj
          (op ⦋0⦌) ∧
    homVertexEquiv _ _ (Subcomplex.homOfLE (NFin.arrows.mono
        (W := fun _ _ f => FinPtd.IsInert.{u} f) (W' := FinPtd.inertOrZeroFromOne.{u})
        fun _ _ _ hf => Or.inl hf)) ∉
      (operadAlgebras (NFin.arrows fun _ _ f => FinPtd.IsInert.{u} f).ι
        (NFin.arrows FinPtd.inertOrZeroFromOne.{u}).ι).obj (op ⦋0⦌) :=
  ⟨(vertex_mem_fibre_iff _ _ _).2 rfl, fun h =>
    not_isOperadMap_homOfLE_inertOrZeroFromOne ((homVertexEquiv_mem_operadAlgebras_iff _ _ _).1 h)⟩

/-! ### Commutative algebra objects -/

/-- The algebras over the commutative ∞-operad in a symmetric monoidal ∞-category are its
commutative algebra objects. -/
theorem isOperadMap_comm_iff_isCommutativeAlgebraObject
    (C : SymmetricMonoidalInfinityCategory.{u}) (E : NFin.{u} ⟶ C.total) :
    IsOperadMap (𝟙 NFin.{u}) C.proj E ↔ C.IsCommutativeAlgebraObject E := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun e he => (h₂ e ⟨he, isCoCartesianEdge_id e⟩).2⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun e he => ⟨?_, h₂ e he.1⟩⟩
    change NFin.IsInertEdge ((E ≫ C.proj).app _ e)
    rw [h₁]
    exact he.1

/-- The vertices of the simplicial set of algebras over the commutative ∞-operad in a symmetric
monoidal ∞-category are its commutative algebra objects. -/
theorem homVertexEquiv_mem_operadAlgebras_comm_iff (C : SymmetricMonoidalInfinityCategory.{u})
    (E : NFin.{u} ⟶ C.total) :
    homVertexEquiv _ _ E ∈ (operadAlgebras (𝟙 NFin.{u}) C.proj).obj (op ⦋0⦌) ↔
      C.IsCommutativeAlgebraObject E :=
  (homVertexEquiv_mem_operadAlgebras_iff _ _ E).trans
    (isOperadMap_comm_iff_isCommutativeAlgebraObject C E)

section Join

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- In a partial order with finite joins as tensor product, every element `x` is an algebra over
the commutative ∞-operad, by the section of the constant families at `x`. -/
theorem isOperadMap_constSection (x : L) :
    IsOperadMap (𝟙 NFin.{u}) (JoinFam.proj L) (nerveMap (JoinFam.constSection x)) := by
  refine ⟨JoinFam.nerveMap_constSection_comp_proj x, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (congrArg (IsCoCartesianEdge (JoinFam.proj L))
    (nerveMap_app_mk₁ (JoinFam.constSection x) α)).mpr
      (JoinFam.isCoCartesianEdge_constSection_of_isInert x α he.1)

/-- The natural transformation from the section of the constant families at `x` to the section
of the constant families at `y`, for `x ≤ y`: its components are the identity maps of pointed
finite sets. -/
def constSectionHom {x y : L} (h : x ≤ y) :
    JoinFam.constSection.{u} x ⟶ JoinFam.constSection y where
  app _ := ⟨some, fun _ _ _ => h⟩
  naturality _ _ α := Subtype.ext (funext fun a => by
    change (α a).bind some = α a
    cases α a <;> rfl)

/-- The map `N(Fin_*) ⊗ Δ[1] ⟶ N(JoinFam L)` given by the natural transformation of `x ≤ y`. -/
def constSectionHomotopy {x y : L} (h : x ≤ y) : NFin.{u} ⊗ Δ[1] ⟶ nerve (JoinFam L) :=
  nerveHomotopy (constSectionHom h)

omit [OrderBot L] in
/-- The natural transformation of `x ≤ y` goes from the section of `x` to the section of `y` and
lies over the identity of `N(Fin_*)`. -/
theorem constSectionHomotopy_spec {x y : L} (h : x ≤ y) :
    ι₀ ≫ constSectionHomotopy h = nerveMap (JoinFam.constSection x) ∧
      ι₁ ≫ constSectionHomotopy h = nerveMap (JoinFam.constSection y) ∧
      constSectionHomotopy h ≫ JoinFam.proj L =
        CartesianMonoidalCategory.fst NFin.{u} Δ[1] ≫ 𝟙 NFin.{u} := by
  refine ⟨ι₀_nerveHomotopy _, ι₁_nerveHomotopy _, ?_⟩
  have hw : Functor.whiskerRight (constSectionHom h) (JoinFam.index L) =
      𝟙 (JoinFam.constSection x ⋙ JoinFam.index L) := by
    ext n
    rfl
  exact (nerveHomotopy_comp_nerveMap_eq_whiskerRight (constSectionHom h) (JoinFam.index L)).trans
    ((congrArg nerveHomotopy hw).trans (nerveHomotopy_id _))

/-- In a partial order with finite joins as tensor product, the simplicial set of algebras over
the commutative ∞-operad has an edge from the algebra of `x` to the algebra of `y` exactly when
`x ≤ y`. So for `x < y` it has an edge that is not invertible: the simplicial set of algebras is
neither discrete nor a Kan complex. -/
theorem exists_edge_operadAlgebras_constSection_iff (x y : L) :
    (∃ e ∈ (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L)).obj (op ⦋1⦌),
      ((ihom NFin.{u}).obj (nerve (JoinFam L))).δ 1 e =
        homVertexEquiv NFin.{u} (nerve (JoinFam L)) (nerveMap (JoinFam.constSection x)) ∧
      ((ihom NFin.{u}).obj (nerve (JoinFam L))).δ 0 e =
        homVertexEquiv NFin.{u} (nerve (JoinFam L)) (nerveMap (JoinFam.constSection y))) ↔
      x ≤ y := by
  constructor
  · rintro ⟨e, he, h₁, h₀⟩
    obtain ⟨g, rfl⟩ := yonedaEquiv.surjective e
    obtain ⟨H, rfl⟩ : ∃ H, MonoidalClosed.curry H = g :=
      ⟨MonoidalClosed.uncurry g, MonoidalClosed.curry_uncurry g⟩
    have h₁' : ι₀ ≫ H = nerveMap (JoinFam.constSection x) :=
      (homVertexEquiv NFin.{u} (nerve (JoinFam L))).injective
        ((SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry H).symm.trans h₁)
    have h₀' : ι₁ ≫ H = nerveMap (JoinFam.constSection y) :=
      (homVertexEquiv NFin.{u} (nerve (JoinFam L))).injective
        ((SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry H).symm.trans h₀)
    have hq := ((edge_mem_operadAlgebras_iff _ _ H).1 he).1
    have hs : (nerve (JoinFam L)).δ 1 (yonedaEquiv
        (CartesianMonoidalCategory.lift (const (NFin.pt.{u} 1)) (𝟙 Δ[1]) ≫ H)) =
        ComposableArrows.mk₀ (⟨1, fun _ => x⟩ : JoinFam L) :=
      (δ_one_component H _).trans (by rw [h₁']; rfl)
    have ht : (nerve (JoinFam L)).δ 0 (yonedaEquiv
        (CartesianMonoidalCategory.lift (const (NFin.pt.{u} 1)) (𝟙 Δ[1]) ≫ H)) =
        ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : JoinFam L) :=
      (δ_zero_component H _).trans (by rw [h₀']; rfl)
    have hp : (JoinFam.proj L).app _ (yonedaEquiv
        (CartesianMonoidalCategory.lift (const (NFin.pt.{u} 1)) (𝟙 Δ[1]) ≫ H)) =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u} 1)) := by
      have h := component_comp H (JoinFam.proj L) (NFin.pt.{u} 1)
      rw [hq] at h
      exact h.symm.trans ((component_fst_comp (𝟙 NFin.{u}) (NFin.pt 1)).trans
        (ComposableArrows.ext₁ rfl rfl rfl))
    obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (yonedaEquiv
      (CartesianMonoidalCategory.lift (const (NFin.pt.{u} 1)) (𝟙 Δ[1]) ≫ H))
    rw [hf] at hs ht hp
    obtain rfl : X = ⟨1, fun _ => x⟩ :=
      congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0) hs
    obtain rfl : Y = ⟨1, fun _ => y⟩ :=
      congrArg (fun s : ComposableArrows (JoinFam L) 0 => s.obj 0) ht
    obtain ⟨_, _, h3⟩ := (mk₁_eq_mk₁_iff _ _).1
      ((nerveMap_app_mk₁ (JoinFam.index L) f).symm.trans hp)
    exact f.2 (0 : Fin 1) (0 : Fin 1) (congrFun h3 (0 : Fin 1))
  · intro h
    obtain ⟨h0, h1, hq⟩ := constSectionHomotopy_spec h
    refine ⟨yonedaEquiv (MonoidalClosed.curry (constSectionHomotopy h)),
      (edge_mem_operadAlgebras_iff _ _ _).2 ⟨hq, ?_, ?_⟩, ?_, ?_⟩
    · rw [h0]
      exact isOperadMap_constSection x
    · rw [h1]
      exact isOperadMap_constSection y
    · exact (SymmetricMonoidalSanity.δ_one_yonedaEquiv_curry _).trans (congrArg _ h0)
    · exact (SymmetricMonoidalSanity.δ_zero_yonedaEquiv_curry _).trans (congrArg _ h1)

end Join

end InfinityCat
