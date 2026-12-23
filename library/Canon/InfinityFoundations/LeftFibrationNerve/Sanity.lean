import Canon.AlgebraicTopology.Quasicategory.Cocartesian
import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Sanity
import Canon.InfinityCat.CoherentNerve
import Canon.InfinityFoundations.LeftFibrationNerve
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex

/-!
# Tests of the ∞-category of left fibrations

The vertices of `LFib(S)` are the left fibrations over `S`, its edges the maps over `S`, and two
edges are homotopic exactly when the maps are homotopic over `S`.
-/

namespace InfinityFoundations

namespace LeftFibrationTests

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite Limits HomotopicalAlgebra SSet SSet.modelCategoryQuillen

/-- The lifting property used for objects of `LFib(S)` is that of a left fibration. -/
theorem leftFibrations_iff {X S : SSet.{u}} (p : X ⟶ S) :
    SSet.leftFibrations p ↔ SSet.IsLeftFibration p :=
  ⟨fun h _ i hi ↦ h _ (leftHornInclusions.intro i hi),
    fun h _ _ _ hf ↦ by cases hf with | intro i hi => exact h _ i hi⟩

/-! ### Objects, maps and homotopies -/

variable {S T : SSet.{u}}

/-- The vertex of `LFib(S)` of a left fibration. -/
noncomputable def vertex (X : SSet.LFib S) : (leftFibrationCategory S) _⦋0⦌ :=
  (CoherentNerve.ofNerve (SSet.LFib S)).app (op ⦋0⦌) (ComposableArrows.mk₀ X)

/-- The left fibration that a vertex of `LFib(S)` is. -/
def fibrationOf (v : (leftFibrationCategory S) _⦋0⦌) : SSet.LFib S :=
  EnrichedFunctor.obj v ⟨⟨0⟩⟩

/-- A vertex is the vertex of its left fibration: the vertices of `LFib(S)` are exactly the left
fibrations over `S`. -/
theorem vertex_bijective : Function.Bijective (vertex : SSet.LFib S → _) := by
  refine ⟨fun X Y h ↦ congrArg fibrationOf h, fun v ↦ ⟨fibrationOf v, ?_⟩⟩
  refine EnrichedFunctor.ext _ (fun i ↦ ?_) (fun i j ↦ ?_)
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i
    rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i
    fin_cases j
    refine (Category.comp_id _).trans ?_
    ext d σ
    have hp : ∀ p : (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 1))) ⟶
        SimplicialThickening.mk ⟨0⟩, p = 𝟙 _ := fun p ↦ by
      ext t
      have : t = ⟨0⟩ := ULift.ext _ _ (Fin.fin_one_eq_zero _)
      subst this
      exact iff_of_true (SimplicialThickening.Path.left p) (SimplicialThickening.Path.left _)
    refine (CoherentNerve.map_app_eq_constSimplex _ _ hp d σ).trans
      ((congrArg (fun f ↦ CoherentNerve.constSimplex f d) ?_).trans
        (CoherentNerve.map_app_eq_constSimplex v _ hp d σ).symm)
    exact ((CoherentNerve.underlying _).map_id _).trans
      ((CoherentNerve.underlying v).map_id _).symm

/-- Every vertex of `LFib(S)` is a left fibration over `S`. -/
theorem isLeftFibration_fibrationOf (v : (leftFibrationCategory S) _⦋0⦌) :
    SSet.IsLeftFibration (fibrationOf v).obj.hom :=
  (leftFibrations_iff _).1 (fibrationOf v).property

/-- The edge of `LFib(S)` of a map of left fibrations over `S`. -/
noncomputable def edge {X Y : SSet.LFib S} (g : X ⟶ Y) : (leftFibrationCategory S) _⦋1⦌ :=
  (CoherentNerve.ofNerve (SSet.LFib S)).app (op ⦋1⦌) (ComposableArrows.mk₁ g)

/-- Every edge of `LFib(S)` is a map of left fibrations over `S`. -/
theorem exists_eq_edge (e : (leftFibrationCategory S) _⦋1⦌) :
    ∃ (X Y : SSet.LFib S) (g : X ⟶ Y), g.hom.left ≫ Y.obj.hom = X.obj.hom ∧ e = edge g :=
  ⟨_, _, _, Over.w _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩

/-- An edge of the mapping complex `Fun_S(X, Y)` with ends `g₁` and `g₀` is a homotopy
`X × Δ[1] ⟶ Y` over `S`. -/
theorem exists_edge_iff_homotopy_over (X Y : SSet.LFib S) (g₀ g₁ : X ⟶ Y) :
    (∃ e : (sHom X Y) _⦋1⦌,
        (sHom X Y).δ 1 e = homEquiv' X Y g₀ ∧ (sHom X Y).δ 0 e = homEquiv' X Y g₁) ↔
      ∃ H : X.obj.left ⊗ Δ[1] ⟶ Y.obj.left, H ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom ∧
        SSet.ι₀ ≫ H = g₀.hom.left ∧ SSet.ι₁ ≫ H = g₁.hom.left := by
  constructor
  · rintro ⟨e, h₀, h₁⟩
    refine ⟨{
      app m := ↾fun p ↦ (e.1.app m (stdSimplex.objEquiv p.2).op) p.1
      naturality m k θ := by
        ext p
        exact ConcreteCategory.congr_hom (e.1.naturality θ (stdSimplex.objEquiv p.2).op) p.1 },
      ?_, ?_, ?_⟩
    · ext m p
      exact ConcreteCategory.congr_hom (e.2 m (stdSimplex.objEquiv p.2).op) p.1
    · ext m x
      exact ConcreteCategory.congr_hom
        (Functor.HomObj.congr_app (congrArg Subtype.val h₀) m (m.unop.const ⦋0⦌ 0).op) x
    · ext m x
      exact ConcreteCategory.congr_hom
        (Functor.HomObj.congr_app (congrArg Subtype.val h₁) m (m.unop.const ⦋0⦌ 0).op) x
  · rintro ⟨H, hH, h₀, h₁⟩
    let pr (m : SimplexCategoryᵒᵖ) (θ : m.unop ⟶ ⦋1⦌) (x : X.obj.left.obj m) :
        (X.obj.left ⊗ Δ[1] : SSet.{u}).obj m := (x, stdSimplex.objEquiv.symm θ)
    refine ⟨⟨{
      app m θ := ↾fun x ↦ H.app m (pr m θ.unop x)
      naturality {m k} g θ := by
        ext x
        exact NatTrans.naturality_apply H g (pr m θ.unop x) },
      fun m θ ↦ by
        ext x
        exact ConcreteCategory.congr_hom (congr_app hH m) (pr m θ.unop x)⟩,
      ?_, ?_⟩
    · refine Subtype.ext (Functor.HomObj.ext (funext fun m ↦ funext fun θ ↦ ?_))
      ext x
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h₀ m) x)
      refine congrArg (H.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
      ext i
      exact congrArg (fun k ↦ ((SimplexCategory.δ (1 : Fin 2)).toOrderHom k).val)
        (Subsingleton.elim (α := Fin 1) _ 0)
    · refine Subtype.ext (Functor.HomObj.ext (funext fun m ↦ funext fun θ ↦ ?_))
      ext x
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h₁ m) x)
      refine congrArg (H.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
      ext i
      exact congrArg (fun k ↦ ((SimplexCategory.δ (0 : Fin 2)).toOrderHom k).val)
        (Subsingleton.elim (α := Fin 1) _ 0)

/-- Two maps over `S` are homotopic edges of `LFib(S)` exactly when they are homotopic over `S`:
there is a triangle with the identity of the target and the two maps as faces if and only if
there is a homotopy over `S` from the first to the second. -/
theorem exists_triangle_iff_homotopy_over (X Y : SSet.LFib S) (g₀ g₁ : X ⟶ Y) :
    (∃ σ : (leftFibrationCategory S) _⦋2⦌,
        (leftFibrationCategory S).δ 0 σ = edge (𝟙 Y) ∧
        (leftFibrationCategory S).δ 1 σ = edge g₀ ∧
        (leftFibrationCategory S).δ 2 σ = edge g₁) ↔
      ∃ H : X.obj.left ⊗ Δ[1] ⟶ Y.obj.left, H ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom ∧
        SSet.ι₀ ≫ H = g₀.hom.left ∧ SSet.ι₁ ≫ H = g₁.hom.left :=
  (CoherentNerve.exists_two_simplex_iff g₀ g₁).trans (exists_edge_iff_homotopy_over X Y g₀ g₁)

/-! ### Examples over any base and over the edge -/

/-- The projection `S × K ⟶ S` of a Kan complex `K`. -/
def trivialBundle (S K : SSet.{u}) [SSet.KanComplex K] : SSet.LFib S :=
  ⟨Over.mk (fst S K), fun A B i hi ↦ by
    cases hi with
    | intro j hj =>
      refine ⟨fun {a b} sq ↦ ?_⟩
      obtain ⟨k, hk⟩ := KanComplex.hornFilling (a ≫ snd S K)
      exact ⟨⟨⟨lift b k, CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, ← sq.w]; rfl)
        (by rw [Category.assoc, lift_snd, ← hk]), lift_fst _ _⟩⟩⟩⟩

/-- The inclusion of the end of the edge is a left fibration over the edge; the inclusion of the
start is not one (`SSet.not_leftFibrations_stdSimplex_δ_one`). -/
theorem leftFibrations_endpoint :
    SSet.leftFibrations (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro A B i hi
  cases hi with
  | @intro n j hj =>
  refine ⟨fun {a b} sq ↦ ⟨⟨⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩⟩⟩
  obtain ⟨g, rfl⟩ := stdSimplex.{u}.map_surjective b
  have hx : (stdSimplex.obj₀Equiv.symm 0 : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
      Λ[n + 1, j].obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨Fin.last (n + 1), hj.ne', ?_⟩
    rintro ⟨k, hk⟩
    exact (Fin.last_pos.ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1)) hk
  have h0 : g.toOrderHom 0 = (1 : Fin 2) := by
    have e := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌))
      (⟨_, hx⟩ : (Λ[n + 1, j] : SSet.{u}) _⦋0⦌)
    have e' := congrArg (fun y ↦ (stdSimplex.objEquiv y).toOrderHom 0) e
    exact e'.symm.trans (congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (Subsingleton.elim (α := Fin 1) _ 0))
  have hg : ∀ i, g.toOrderHom i = (1 : Fin 2) := fun i ↦ by
    have := g.toOrderHom.monotone (Fin.zero_le i)
    rw [h0] at this
    exact le_antisymm (Fin.le_last (n := 1) _) this
  ext m x
  refine stdSimplex.objEquiv.injective ?_
  ext i
  exact congrArg Fin.val ((congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
    (Subsingleton.elim (α := Fin 1) _ 0)).trans
      (hg ((stdSimplex.objEquiv x).toOrderHom i)).symm)

/-- The end of the edge is a vertex of `LFib(Δ[1])` and the start is not; with right fibrations it
would be the other way round. -/
theorem exists_vertex_end_and_not_start :
    (∃ v : (leftFibrationCategory (Δ[1] : SSet.{u})) _⦋0⦌,
      (EnrichedFunctor.obj v ⟨⟨0⟩⟩).obj = Over.mk (stdSimplex.δ 0)) ∧
    ¬ ∃ v : (leftFibrationCategory (Δ[1] : SSet.{u})) _⦋0⦌,
      (EnrichedFunctor.obj v ⟨⟨0⟩⟩).obj = Over.mk (stdSimplex.δ 1) :=
  ⟨⟨vertex ⟨Over.mk (stdSimplex.δ 0), leftFibrations_endpoint⟩, rfl⟩, fun ⟨v, hv⟩ ↦
    LFib_obj_ne_stdSimplex_δ_one (fibrationOf v) hv⟩

/-- There are two maps over `S` that are different and homotopic over `S`, whenever `S` has a
vertex: so `LFib(S)` is not the nerve of the category of left fibrations. -/
theorem exists_homotopic_ne (s : S _⦋0⦌) :
    ∃ (X Y : SSet.LFib S) (g₀ g₁ : X ⟶ Y), g₀ ≠ g₁ ∧
      ∃ σ : (leftFibrationCategory S) _⦋2⦌,
        (leftFibrationCategory S).δ 0 σ = edge (𝟙 Y) ∧
        (leftFibrationCategory S).δ 1 σ = edge g₀ ∧
        (leftFibrationCategory S).δ 2 σ = edge g₁ := by
  have := HigherCat.kanComplex_nerve_codiscrete (ULift.{u} Bool)
  let K : SSet.{u} := nerve (Codiscrete (ULift.{u} Bool))
  let X : SSet.LFib S := ⟨Over.mk (𝟙 S), MorphismProperty.rlp_of_isIso _ (𝟙 S)⟩
  let Y := trivialBundle S K
  let k (b : Bool) : K _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk (ULift.up b))
  let g (b : Bool) : X ⟶ Y :=
    ObjectProperty.homMk (Over.homMk (lift (𝟙 S) (SSet.const (k b))) (lift_fst _ _))
  refine ⟨X, Y, g false, g true, fun h ↦ ?_, (exists_triangle_iff_homotopy_over X Y _ _).2 ?_⟩
  · have h' := congrArg
      (fun f : X ⟶ Y ↦ ((f.hom.left ≫ snd S K).app (op ⦋0⦌) s).obj 0) h
    exact absurd (congrArg (fun c : Codiscrete (ULift.{u} Bool) ↦ c.as.down) h') (by
      change ¬ (false = true)
      decide)
  · let E : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (X₀ := Codiscrete.mk (ULift.up.{u} false))
        (X₁ := Codiscrete.mk (ULift.up true)) ⟨⟩)
    refine ⟨lift (fst S Δ[1]) (snd S Δ[1] ≫ E), lift_fst _ _, ?_, ?_⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp [g, Y, trivialBundle, X]) ?_
      simp [g, Y, trivialBundle, X, SSet.ι₀, SSet.const_comp]
      exact congrArg _ (ComposableArrows.ext₀ rfl)
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp [g, Y, trivialBundle, X]) ?_
      simp [g, Y, trivialBundle, X, SSet.ι₁, SSet.const_comp]
      exact congrArg _ (ComposableArrows.ext₀ rfl)

/-- `LFib(S)` has triangles with a degenerate edge as one face and two different other faces, as
soon as `S` has a vertex.  A nerve of a category has none. -/
theorem exists_triangle_degenerate_ne (S : SSet.{u}) (s : S _⦋0⦌) :
    ∃ (σ : (leftFibrationCategory S) _⦋2⦌) (y : (leftFibrationCategory S) _⦋0⦌),
      (leftFibrationCategory S).δ 0 σ = (leftFibrationCategory S).σ 0 y ∧
        (leftFibrationCategory S).δ 1 σ ≠ (leftFibrationCategory S).δ 2 σ := by
  obtain ⟨X, Y, g₀, g₁, hg, σ, h0, h1, h2⟩ := exists_homotopic_ne s
  refine ⟨σ, vertex Y, h0.trans ?_, fun h ↦ hg ?_⟩
  · refine Eq.trans ?_ (NatTrans.naturality_apply (CoherentNerve.ofNerve (SSet.LFib S))
      (SimplexCategory.σ (0 : Fin 1)).op (ComposableArrows.mk₀ Y))
    exact congrArg ((CoherentNerve.ofNerve (SSet.LFib S)).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  · have h' := CoherentNerve.ofNerve_app_injective (SSet.LFib S) (op ⦋1⦌)
      ((h1.symm.trans h).trans h2)
    exact (Functor.congr_hom h' (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- `LFib(S)` is an ∞-category: the mapping complexes over `S` are Kan complexes. -/
theorem quasicategory_leftFibrationCategory (S : SSet.{u}) :
    (leftFibrationCategory S).Quasicategory :=
  SSet.LFib.quasicategory_nerve S

/-- The `n`-simplices of the mapping complex from `X` to `Y` are the maps `X × Δ[n] ⟶ Y` over
`S`: it is `Fun_S(X, Y)`. -/
theorem exists_mappingComplex_equiv (X Y : SSet.LFib S) (n : SimplexCategoryᵒᵖ) :
    Nonempty ((sHom X Y).obj n ≃
      {h : X.obj.left ⊗ SSet.stdSimplex.obj n.unop ⟶ Y.obj.left //
        h ≫ Y.obj.hom = fst _ _ ≫ X.obj.hom}) :=
  ⟨{toFun a := ⟨SSet.overSHomToMap a, by
      ext m z
      exact ConcreteCategory.congr_hom (a.2 m (stdSimplex.objEquiv z.2).op) z.1⟩
    invFun h := SSet.overSHomOfMap h.1 h.2
    left_inv a := Subtype.ext (Functor.HomObj.ext (by
      funext m f
      ext x
      rfl))
    right_inv h := Subtype.ext (by
      ext m z
      rfl) }⟩

/-- The ends of the edge of a map are the vertices of its source and target. -/
theorem edge_ends {X Y : SSet.LFib S} (g : X ⟶ Y) :
    (leftFibrationCategory S).δ 1 (edge g) = vertex X ∧
      (leftFibrationCategory S).δ 0 (edge g) = vertex Y :=
  ⟨(NatTrans.naturality_apply (CoherentNerve.ofNerve (SSet.LFib S))
      (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₁ g)).symm.trans
        (congrArg _ (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ X) rfl)),
    (NatTrans.naturality_apply (CoherentNerve.ofNerve (SSet.LFib S))
      (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ g)).symm.trans
        (congrArg _ (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ Y) rfl))⟩

/-- An edge between two vertices is a map between the left fibrations. -/
theorem nonempty_hom_of_edge {X Y : SSet.LFib S}
    (h : ∃ e : (leftFibrationCategory S) _⦋1⦌,
      (leftFibrationCategory S).δ 1 e = vertex X ∧ (leftFibrationCategory S).δ 0 e = vertex Y) :
    Nonempty (X ⟶ Y) := by
  obtain ⟨e, h₁, h₀⟩ := h
  obtain ⟨X', Y', g, -, rfl⟩ := exists_eq_edge e
  obtain rfl : X' = X := vertex_bijective.1 ((edge_ends g).1.symm.trans h₁)
  obtain rfl : Y' = Y := vertex_bijective.1 ((edge_ends g).2.symm.trans h₀)
  exact ⟨g⟩

/-- The empty left fibration over the edge. -/
def emptyOverEdge : SSet.LFib (Δ[1] : SSet.{u}) :=
  ⟨Over.mk (Subcomplex.ι (⊥ : Subcomplex (Δ[1] : SSet.{u}))), fun A B i hi ↦ by
    cases hi with
    | @intro n j hj =>
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hx : (stdSimplex.obj₀Equiv.symm 0 : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
        Λ[n + 1, j].obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      refine ⟨Fin.last (n + 1), hj.ne', ?_⟩
      rintro ⟨k, hk⟩
      exact (Fin.last_pos.ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1)) hk
    exact (a.app (op ⦋0⦌) ⟨_, hx⟩).2.elim⟩

/-- Over the edge there is a chain of two maps with none backwards: the empty fibration, the end
of the edge, the whole edge.  With Kan fibrations for objects there would be none. -/
theorem exists_strict_chain :
    ∃ a b c : (leftFibrationCategory (Δ[1] : SSet.{u})) _⦋0⦌,
      (∃ e : (leftFibrationCategory (Δ[1] : SSet.{u})) _⦋1⦌,
        (leftFibrationCategory Δ[1]).δ 1 e = a ∧ (leftFibrationCategory Δ[1]).δ 0 e = b) ∧
      (∃ e : (leftFibrationCategory (Δ[1] : SSet.{u})) _⦋1⦌,
        (leftFibrationCategory Δ[1]).δ 1 e = b ∧ (leftFibrationCategory Δ[1]).δ 0 e = c) ∧
      (¬ ∃ e : (leftFibrationCategory (Δ[1] : SSet.{u})) _⦋1⦌,
        (leftFibrationCategory Δ[1]).δ 1 e = b ∧ (leftFibrationCategory Δ[1]).δ 0 e = a) ∧
      ¬ ∃ e : (leftFibrationCategory (Δ[1] : SSet.{u})) _⦋1⦌,
        (leftFibrationCategory Δ[1]).δ 1 e = c ∧ (leftFibrationCategory Δ[1]).δ 0 e = b := by
  let B : SSet.LFib (Δ[1] : SSet.{u}) := ⟨Over.mk (stdSimplex.δ 0), leftFibrations_endpoint⟩
  let C : SSet.LFib (Δ[1] : SSet.{u}) :=
    ⟨Over.mk (𝟙 _), MorphismProperty.rlp_of_isIso _ (𝟙 (Δ[1] : SSet.{u}))⟩
  let f : emptyOverEdge.{u} ⟶ B := ObjectProperty.homMk (Over.homMk
    (stdSimplex.isTerminalObj₀.from _) (by
      ext n x
      exact x.2.elim))
  let g : B ⟶ C := ObjectProperty.homMk (Over.homMk (stdSimplex.δ 0) (Category.comp_id _))
  refine ⟨vertex emptyOverEdge, vertex B, vertex C, ⟨edge f, edge_ends f⟩, ⟨edge g, edge_ends g⟩,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k⟩ := nonempty_hom_of_edge h
    exact (k.hom.left.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2
  · obtain ⟨k⟩ := nonempty_hom_of_edge h
    have e := ConcreteCategory.congr_hom (congr_app (Over.w k.hom) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    have e' := congrArg (fun y ↦ (stdSimplex.objEquiv y).toOrderHom (0 : Fin 1)) e
    exact absurd ((congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (Subsingleton.elim (α := Fin 1) _ 0)).symm.trans e') (by decide)

/-! ### Left and right -/

/-- A vertex is a left fibration over `S` if the simplices that start in it are constant. -/
theorem leftFibrations_const {s : S _⦋0⦌} (h : ∀ (n : ℕ) (σ : Δ[n + 1] ⟶ S),
      σ.app _ (stdSimplex.obj₀Equiv.symm 0) = s → σ = SSet.const s) :
    SSet.leftFibrations (SSet.const s : Δ[0] ⟶ S) := by
  intro A B i hi
  cases hi with
  | @intro n j hj =>
  refine ⟨fun {a b} sq ↦ ⟨⟨⟨stdSimplex.isTerminalObj₀.from _,
    stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩⟩⟩
  have hx : (stdSimplex.obj₀Equiv.symm 0 : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
      Λ[n + 1, j].obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨Fin.last (n + 1), hj.ne', ?_⟩
    rintro ⟨k, hk⟩
    exact (Fin.last_pos.ne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1)) hk
  have h0 := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌))
    (⟨_, hx⟩ : (Λ[n + 1, j] : SSet.{u}) _⦋0⦌)
  rw [h n b (h0.symm.trans (by simp)), comp_const]

/-- The vertices of the horn `1 ⟵ 0 ⟶ 2`. -/
def hornVertex (i : Fin 3) : (Λ[2, 0] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by
    have h : ∃ j : Fin 3, j ≠ 0 ∧ i ≠ j := by decide +revert
    obtain ⟨j, hj, hij⟩ := h
    rw [mem_horn_iff_notMem_range]
    exact ⟨j, hj, fun ⟨k, hk⟩ ↦ hij hk⟩⟩

/-- A simplex of the horn `1 ⟵ 0 ⟶ 2` that starts in `1` or in `2` is constant. -/
theorem eq_const_hornVertex {i : Fin 3} (hi : i ≠ 0) (n : ℕ) (σ : Δ[n + 1] ⟶ (Λ[2, 0] : SSet.{u}))
    (h : σ.app _ (stdSimplex.obj₀Equiv.symm 0) = hornVertex i) :
    σ = SSet.const (hornVertex i) := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective σ
  let g := stdSimplex.objEquiv x.1
  have h0 : g.toOrderHom 0 = i :=
    congrArg (fun y : (Λ[2, 0] : SSet.{u}) _⦋0⦌ ↦ (stdSimplex.objEquiv y.1).toOrderHom 0) h
  obtain ⟨j, hj, hjg⟩ := (mem_horn_iff_notMem_range _ _).1 x.2
  have hg : ∀ k, g.toOrderHom k = i := fun k ↦ by
    have key : ∀ i j m : Fin 3, i ≠ 0 → j ≠ 0 → i ≤ m → i ≠ j → m ≠ j → m = i := by decide
    exact key i j _ hi hj (h0.symm.le.trans (g.toOrderHom.monotone (Fin.zero_le k)))
      (fun e ↦ hjg ⟨0, h0.trans e⟩) fun e ↦ hjg ⟨k, e⟩
  refine yonedaEquiv.injective (Subtype.ext (stdSimplex.objEquiv.injective ?_))
  rw [Equiv.apply_symm_apply]
  ext k
  exact congrArg Fin.val (hg k)

/-- The end `1` or `2` of the horn, as a left fibration over it. -/
def hornEnd {i : Fin 3} (hi : i ≠ 0) : SSet.LFib (Λ[2, 0] : SSet.{u}) :=
  ⟨Over.mk (SSet.const (hornVertex i) : Δ[0] ⟶ _), leftFibrations_const (eq_const_hornVertex hi)⟩

/-- Whatever maps to an end of the horn lies over this end. -/
theorem hom_app_eq_hornVertex {X : SSet.LFib (Λ[2, 0] : SSet.{u})} {i : Fin 3} {hi : i ≠ 0}
    (k : X ⟶ hornEnd hi) (z : X.obj.left _⦋0⦌) : X.obj.hom.app _ z = hornVertex i :=
  (ConcreteCategory.congr_hom (congr_app (Over.w k.hom) (op ⦋0⦌)) z).symm

/-- Over the horn `1 ⟵ 0 ⟶ 2` the ends `1` and `2` are two left fibrations with no map either
way, and only the empty left fibration maps to both.  With right fibrations for objects there is
no such pair, as every right fibration with a point has one over `0`. -/
theorem exists_disjoint_pair :
    ∃ a b : (leftFibrationCategory (Λ[2, 0] : SSet.{u})) _⦋0⦌,
      IsEmpty (Edge a b) ∧ IsEmpty (Edge b a) ∧
        ∀ c, Nonempty (Edge c a) → Nonempty (Edge c b) → ∀ d, Nonempty (Edge c d) := by
  have hom {X Y : SSet.LFib (Λ[2, 0] : SSet.{u})} (e : Edge (vertex X) (vertex Y)) :
      Nonempty (X ⟶ Y) := nonempty_hom_of_edge ⟨e.edge, e.src_eq, e.tgt_eq⟩
  have ne : hornVertex.{u} 1 ≠ hornVertex 2 := fun h ↦
    absurd (stdSimplex.obj₀Equiv.symm.injective (congrArg Subtype.val h)) (by decide)
  refine ⟨vertex (hornEnd (i := 1) (by decide)), vertex (hornEnd (i := 2) (by decide)),
    ⟨fun e ↦ ?_⟩, ⟨fun e ↦ ?_⟩, fun c ⟨e⟩ ⟨e'⟩ d ↦ ?_⟩
  · obtain ⟨k⟩ := hom e
    exact ne (hom_app_eq_hornVertex k (stdSimplex.obj₀Equiv.symm 0))
  · obtain ⟨k⟩ := hom e
    exact ne (hom_app_eq_hornVertex k (stdSimplex.obj₀Equiv.symm 0)).symm
  · obtain ⟨X, rfl⟩ := vertex_bijective.2 c
    obtain ⟨Y, rfl⟩ := vertex_bijective.2 d
    obtain ⟨k⟩ := hom e
    obtain ⟨k'⟩ := hom e'
    have he : ∀ (n : SimplexCategoryᵒᵖ) (z : X.obj.left.obj n), False := fun n z ↦
      ne ((hom_app_eq_hornVertex k _).symm.trans (hom_app_eq_hornVertex k'
        (X.obj.left.map (SimplexCategory.const ⦋0⦌ n.unop 0).op z)))
    let g : X.obj.left ⟶ Y.obj.left :=
      { app n := ↾fun z ↦ (he n z).elim
        naturality n m θ := by ext z; exact (he n z).elim }
    let g' : X ⟶ Y := ObjectProperty.homMk (Over.homMk g (by ext n z; exact (he n z).elim))
    exact ⟨Edge.mk (edge g') (edge_ends g').1 (edge_ends g').2⟩

end LeftFibrationTests

end InfinityFoundations
