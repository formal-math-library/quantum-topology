import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Models.ThinSimplicialSetsAndHammocks
import Mathlib.Data.ENat.Lattice

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits Simplicial Pretriangulated Triangulated

namespace SSet

namespace StabilizationSanity

variable {X : SSet.{u}}

/-- Maps into a product of two terminal simplicial sets are unique. -/
theorem hom_ext_tensor_of_isTerminal {S T R : SSet.{u}} (hS : IsTerminal S)
    (hT : IsTerminal T) (f g : R ⟶ S ⊗ T) : f = g :=
  CartesianMonoidalCategory.hom_ext f g (hS.hom_ext _ _) (hT.hom_ext _ _)

/-- The product of two terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensor {S T : SSet.{u}} (hS : IsTerminal S)
    (hT : IsTerminal T) : IsTerminal (S ⊗ T) :=
  IsTerminal.ofUniqueHom (fun R => lift (hS.from R) (hT.from R))
    fun _ _ => hom_ext_tensor_of_isTerminal hS hT _ _

/-- Let `K`, `L`, `S` and `T` be terminal. Then every fibre product of `K` and `L` over `S ⊗ T`
is terminal. -/
noncomputable def isTerminalPullback {K L S T : SSet.{u}} (p : K ⟶ S ⊗ T) (q : L ⟶ S ⊗ T)
    (hK : IsTerminal K) (hL : IsTerminal L) (hS : IsTerminal S) (hT : IsTerminal T) :
    IsTerminal (pullback p q) :=
  IsTerminal.ofUniqueHom
    (fun R => pullback.lift (hK.from R) (hL.from R) (hom_ext_tensor_of_isTerminal hS hT _ _))
    fun _ _ => pullback.hom_ext (hK.hom_ext _ _) (hL.hom_ext _ _)

/-- The simplicial set `Fun(L, T)` is terminal whenever `T` is. -/
noncomputable def isTerminalIhom {T : SSet.{u}} (hT : IsTerminal T) (L : SSet.{u}) :
    IsTerminal ((ihom L).obj T) :=
  hT.isTerminalObj (ihom L) T

/-- A terminal simplicial set has a vertex, namely the one given by the map from `Δ[0]`. -/
noncomputable def vertexOfIsTerminal {T : SSet.{u}} (hT : IsTerminal T) : T _⦋0⦌ :=
  yonedaEquiv (hT.from Δ[0])

/-- Path spaces in a terminal simplicial set are terminal. -/
noncomputable def isTerminalHomSpace {T : SSet.{u}} (hT : IsTerminal T) (x y : T _⦋0⦌) :
    IsTerminal (homSpace T x y) :=
  isTerminalPullback _ _ (isTerminalIhom hT _) stdSimplex.isTerminalObj₀ hT hT

/-- A terminal simplicial set is contractible: its map to the point is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) :
    trivialFibrations (toUnit T) := by
  haveI : IsIso (toUnit T) := isIso_of_isTerminal hT isTerminalTensorUnit (toUnit T)
  exact MorphismProperty.rlp_of_isIso _ _

/-- Cocone spaces of diagrams in a terminal simplicial set are terminal. -/
noncomputable def isTerminalCoconeSpace {T : SSet.{u}} (hT : IsTerminal T) {L : SSet.{u}}
    (d : L ⟶ T) : IsTerminal (coconeSpace d) :=
  isTerminalPullback _ _ (isTerminalIhom (isTerminalIhom hT _) _) hT
    (isTerminalIhom (isTerminalIhom hT _) _) (isTerminalIhom (isTerminalIhom hT _) _)

/-- Each vertex of a terminal simplicial set is initial. -/
theorem isHomInitial_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) (x : T _⦋0⦌) :
    IsHomInitial T x :=
  fun y => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hT x y)

/-- A terminal simplicial set has at most one vertex. -/
theorem vertex_eq_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) (x y : T _⦋0⦌) : x = y :=
  yonedaEquiv.symm.injective (hT.hom_ext _ _)

/-- The opposite of a terminal simplicial set is terminal. -/
noncomputable def isTerminalOp {T : SSet.{u}} (hT : IsTerminal T) : IsTerminal T.op :=
  hT.isTerminalObj opEquivalence.functor T

/-- A terminal simplicial set has fillers for all inner horns. -/
theorem quasicategory_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) : Quasicategory T := by
  constructor
  intros
  exact ⟨hT.from _, hT.hom_ext _ _⟩

/-- Maps to a terminal simplicial set are right exact. -/
theorem isRightExact_of_isTerminal {S T : SSet.{u}} (hT : IsTerminal T) (f : S ⟶ T) :
    IsRightExact f := fun _ _ d _ _ =>
  have hC := isTerminalCoconeSpace hT (d ≫ f)
  ⟨vertexOfIsTerminal hC, vertex_eq_of_isTerminal hT _ _,
    vertex_eq_of_isTerminal (isTerminalIhom (isTerminalIhom hT _) _) _ _,
    isHomInitial_of_isTerminal hC _⟩

/-- On vertices of `Fun(L, S)`, postcomposition with `f` is composition of diagrams with `f`. -/
theorem diagramVertex_map {S L T : SSet.{u}} (d : L ⟶ S) (f : S ⟶ T) :
    ((ihom L).map f).app _ (diagramVertex d) = diagramVertex (d ≫ f) := by
  simp only [diagramVertex, Category.assoc, ← yonedaEquiv_comp, ← curry_natural_right]

/-- Path spaces out of an initial vertex have a vertex. -/
theorem IsHomInitial.nonempty_homSpace {S : SSet.{u}} {x : S _⦋0⦌} (hx : IsHomInitial S x)
    (y : S _⦋0⦌) : Nonempty ((homSpace S x y) _⦋0⦌) := by
  have lifts := hx y (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι <|
    MorphismProperty.monomorphisms.infer_property _
  have sq : CommSq
      (Subcomplex.isInitialBot.to (homSpace S x y)) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of the path space from `x` to `y` gives an edge `x → y`. -/
theorem exists_edge_of_homSpace {S : SSet.{u}} {x y : S _⦋0⦌} (γ : (homSpace S x y) _⦋0⦌) :
    ∃ t : S _⦋1⦌, S.δ 1 t = x ∧ S.δ 0 t = y := by
  unfold homSpace at γ
  let m := yonedaEquiv.symm γ
  have hm : const (yonedaEquiv (m ≫ pullback.fst _ _)) = m ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, yonedaEquiv.symm_apply_apply]
  -- An endpoint of the edge is the value of the path there.
  have hev (j : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const j ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (m ≫ pullback.fst _ _))) =
        m ≫ pullback.fst _ _ ≫ lift (const j) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_const, lift_fst, Category.comp_id, Category.assoc]
    · simp only [comp_const, lift_snd, Category.comp_id, Category.assoc]
      exact hm
  have hsq := m ≫= pullback.condition
  have hx := hsq =≫ fst _ _
  have hy := hsq =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at hx hy
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (m ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app S), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hev _), hx,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hev _), hy,
      yonedaEquiv_const]

/-- An initial vertex has an edge to every vertex. -/
theorem exists_edge_of_isHomInitial {S : SSet.{u}} {x : S _⦋0⦌} (hx : IsHomInitial S x)
    (y : S _⦋0⦌) : ∃ t : S _⦋1⦌, S.δ 1 t = x ∧ S.δ 0 t = y :=
  (IsHomInitial.nonempty_homSpace hx y).elim fun γ => exists_edge_of_homSpace γ

/-- The simplicial set `Δ[1]` has no edge `1 → 0`. -/
theorem not_edge_one_zero (t : (Δ[1] : SSet.{u}) _⦋1⦌)
    (hs : (Δ[1] : SSet.{u}).δ 1 t = stdSimplex.obj₀Equiv.symm 1)
    (ht : (Δ[1] : SSet.{u}).δ 0 t = stdSimplex.obj₀Equiv.symm 0) : False := by
  have hle := stdSimplex.monotone_apply t (show (0 : Fin 2) ≤ 1 by decide)
  have t0 : t 0 = 1 := by exact congrArg stdSimplex.obj₀Equiv hs
  have t1 : t 1 = 0 := by exact congrArg stdSimplex.obj₀Equiv ht
  simp only [t0, t1] at hle
  exact absurd hle (by decide)

/-- The empty simplicial set, as the least subcomplex of the point. -/
abbrev emptySSet : SSet.{u} :=
  ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance (k : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj k) := ⟨fun x => by simpa using x.2⟩

instance (m : ℕ) : emptySSet.{u}.HasDimensionLT m where
  degenerate_eq_top _ _ := Set.eq_univ_of_forall fun x => isEmptyElim x

instance : emptySSet.{u}.Finite :=
  finite_of_hasDimensionLT _ 0 fun m hm => absurd hm (Nat.not_lt_zero m)

/-- The empty diagram in `S`. -/
noncomputable abbrev emptyDiagram (S : SSet.{u}) : emptySSet.{u} ⟶ S :=
  Subcomplex.isInitialBot.to S

/-- The vertex `j` of `Δ[1]`, as a map from the point. -/
noncomputable abbrev vertexMap (j : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm j)

/-- A simplicial set whose map to the point is a trivial fibration has a vertex. -/
theorem nonempty_of_trivialFibrations {L : SSet.{u}} (hL : trivialFibrations (toUnit L)) :
    Nonempty (L _⦋0⦌) := by
  have lifts := hL (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι <|
    MorphismProperty.monomorphisms.infer_property _
  have sq : CommSq
      (Subcomplex.isInitialBot.to L) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- Each vertex of a terminal simplicial set is final. -/
theorem isHomTerminal_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) (y : T _⦋0⦌) :
    IsHomTerminal T y :=
  fun x => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hT x y)

/-- The vertex `0` of `Δ[1]` is not final, for there is no edge `1 → 0`. -/
theorem not_isHomTerminal_zero : ¬ IsHomTerminal (Δ[1] : SSet.{u})
    (stdSimplex.obj₀Equiv.symm 0) := by
  intro h
  obtain ⟨γ⟩ := nonempty_of_trivialFibrations (h (stdSimplex.obj₀Equiv.symm 1))
  obtain ⟨t, hs, ht⟩ := exists_edge_of_homSpace γ
  exact not_edge_one_zero t hs ht

/-- The map `0 : Δ[0] ⟶ Δ[1]` takes no vertex to a final one. -/
theorem not_isHomTerminal_vertexMap_zero (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ¬ IsHomTerminal (Δ[1] : SSet.{u}) ((vertexMap.{u} 0).app _ x) := by
  obtain rfl : x = yonedaEquiv (𝟙 _) :=
    vertex_eq_of_isTerminal stdSimplex.isTerminalObj₀ _ _
  simp only [yonedaEquiv_symm_app_id, vertexMap]
  exact not_isHomTerminal_zero

/-- A vertex lies in the full subcomplex on `P` if and only if it satisfies `P`. -/
theorem mem_fullSubcomplex_zero {S : SSet.{u}} (P : S _⦋0⦌ → Prop) (x : S _⦋0⦌) :
    x ∈ (S.fullSubcomplex P).obj (Opposite.op ⦋0⦌) ↔ P x := by
  change (∀ g : ⦋0⦌ ⟶ ⦋0⦌, P (S.map g.op x)) ↔ P x
  refine ⟨fun h => by simpa using h (𝟙 _), fun hx g => ?_⟩
  rw [Subsingleton.elim g (𝟙 _)]
  simpa using hx

/-- The map that belongs to the vertex of `Fun(S, T)` given by `f` is `f` itself. -/
theorem homOfVertex_diagramVertex {S T : SSet.{u}} (f : S ⟶ T) :
    homOfVertex (diagramVertex f) = f := by
  simp [homOfVertex, diagramVertex]

/-- Non-instance: `0 : Δ[0] ⟶ Δ[1]` takes the initial vertex of `Δ[0]` to a vertex that is not
final. -/
theorem not_mapsInitialToTerminal_vertexMap_zero : ¬ MapsInitialToTerminal (vertexMap.{u} 0) :=
  fun h => not_isHomTerminal_vertexMap_zero _ <| h _ <|
    isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ (yonedaEquiv (𝟙 _))

/-- Characterisation: a functor that takes initial objects to final ones still does so after
composition with a functor that preserves final objects. -/
theorem mapsInitialToTerminal_comp {R S T : SSet.{u}} {f : R ⟶ S} {g : S ⟶ T}
    (hf : MapsInitialToTerminal f) (hg : PreservesTerminalVertices g) :
    MapsInitialToTerminal (f ≫ g) :=
  fun x hx => hg _ (hf x hx)

/-- Characterisation: `f` is a vertex of `Fun^0(S, T)` if and only if it takes initial objects to
final ones. -/
theorem diagramVertex_mem_funInitialToTerminal {S T : SSet.{u}} (f : S ⟶ T) :
    diagramVertex f ∈ (funInitialToTerminal S T).obj (Opposite.op ⦋0⦌) ↔
      MapsInitialToTerminal f := by
  unfold funInitialToTerminal
  rw [mem_fullSubcomplex_zero, homOfVertex_diagramVertex]

/-- Non-instance: `0 : Δ[0] ⟶ Δ[1]` does not preserve final objects. -/
theorem not_preservesTerminalVertices_vertexMap_zero : ¬ PreservesTerminalVertices
    (vertexMap.{u} 0) :=
  fun h => not_isHomTerminal_vertexMap_zero _ <| h _ <|
    isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ (yonedaEquiv (𝟙 _))

/-- Characterisation: in the version of `Fun^0(S, T)` for final objects, `f` is a vertex if and
only if it preserves final objects. -/
theorem diagramVertex_mem_funPreservingTerminal {S T : SSet.{u}} (f : S ⟶ T) :
    diagramVertex f ∈ (funPreservingTerminal S T).obj (Opposite.op ⦋0⦌) ↔
      PreservesTerminalVertices f := by
  unfold funPreservingTerminal
  rw [mem_fullSubcomplex_zero, homOfVertex_diagramVertex]

/-- Degenerate case: a functor of no variables is reduced, since the condition on each variable is
void. -/
theorem isReducedInEachVariable_of_isEmpty {J : Type u} [IsEmpty J] (A : J → SSet.{u})
    {T : SSet.{u}} (f : ∏ᶜ A ⟶ T) : IsReducedInEachVariable A f := by
  rintro _ ⟨i, _⟩
  exact (IsEmpty.false i).elim

/-- Non-instance: `0 : Δ[0] ⟶ Δ[1]` is not reduced as a functor of a single variable. -/
theorem not_isReducedInEachVariable_vertexMap_zero : ¬ IsReducedInEachVariable
    (fun _ : PUnit.{u + 1} => (Δ[0] : SSet.{u}))
    (Pi.π (fun _ : PUnit.{u + 1} => (Δ[0] : SSet.{u})) PUnit.unit ≫
      vertexMap.{u} 0) :=
  fun h => not_isHomTerminal_vertexMap_zero _
    (h (yonedaEquiv (Pi.lift fun _ => 𝟙 _)) ⟨PUnit.unit,
      isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _⟩)

/-- Characterisation: `f` is a vertex of `Fun_*(∏ᵢ Aᵢ, T)` if and only if it is reduced in each
variable. -/
theorem diagramVertex_mem_funReduced {J : Type u} (A : J → SSet.{u}) {T : SSet.{u}}
    (f : ∏ᶜ A ⟶ T) :
    diagramVertex f ∈ (funReduced A T).obj (Opposite.op ⦋0⦌) ↔ IsReducedInEachVariable A f := by
  unfold funReduced
  rw [mem_fullSubcomplex_zero, homOfVertex_diagramVertex]

/-- Degenerate case: the empty ∞-category has sequential colimits, because it admits no sequential
diagram. -/
theorem hasSequentialColimits_empty : HasSequentialColimits emptySSet.{u} := fun d =>
  isEmptyElim (d.app (Opposite.op ⦋0⦌) (ComposableArrows.mk₀ (⟨0⟩ : ULift.{u} ℕ)))

/-- Degenerate case: a terminal simplicial set has sequential colimits. -/
theorem hasSequentialColimits_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) :
    HasSequentialColimits T :=
  fun d =>
    have hC := isTerminalCoconeSpace hT d
    ⟨vertexOfIsTerminal hC, isHomInitial_of_isTerminal hC _⟩

/-- Characterisation (identity): the identity of `S` preserves sequential colimits. -/
theorem preservesSequentialColimits_id (S : SSet.{u}) : PreservesSequentialColimits (𝟙 S) := by
  intro d c hc
  unfold MapsToColimit
  rw [Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩

/-- Non-instance: the empty simplicial set is not differentiable, since the empty diagram has no
limit in it. -/
theorem not_isDifferentiable_empty : ¬ IsDifferentiable emptySSet.{u} := by
  rintro ⟨_, hfin, _⟩
  obtain ⟨c, -⟩ := hfin _ (emptyDiagram emptySSet.{u}.op)
  exact isEmptyElim (opObjEquiv (coconeApex c))

/-- Characterisation: any sequential colimit functor yields sequential colimits, since its cocone
at a diagram `d` is a colimit cocone under `d`. -/
theorem hasSequentialColimits_of_sequentialColimitFunctor {S : SSet.{u}}
    (F : SequentialColimitFunctor S) : HasSequentialColimits S := by
  intro d
  obtain ⟨m, hm⟩ : ∃ m : Δ[0] ⟶ (ihom seqIndex.{u}).obj S, yonedaEquiv m = diagramVertex d :=
    ⟨yonedaEquiv.symm (diagramVertex d), Equiv.apply_symm_apply _ _⟩
  have hconst : m ≫ (ihom seqIndex.{u}).map S.toEHomStdSimplexZero =
      const (diagramVertex (d ≫ S.toEHomStdSimplexZero)) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, hm, yonedaEquiv_const]
    exact diagramVertex_map d _
  have hsq : (m ≫ F.cocone) ≫ lift ((ihom seqIndex.{u}).map (S.evVertex 0))
        ((ihom seqIndex.{u}).map (S.evVertex 1)) =
      (m ≫ F.colim) ≫ lift (const (diagramVertex (d ≫ S.toEHomStdSimplexZero)))
        (curry (snd seqIndex.{u} S ≫ S.toEHomStdSimplexZero)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, comp_const]
      exact (m ≫= F.cocone_src).trans hconst
    · simp only [Category.assoc, lift_snd]
      exact m ≫= F.cocone_tgt
  let e : (coconeSpace d) _⦋0⦌ := yonedaEquiv (pullback.lift _ _ hsq)
  refine ⟨e, F.isColimit d e ?_ ?_⟩
  · rw [coconeApex, ← yonedaEquiv_comp, pullback.lift_snd]
    rw [yonedaEquiv_comp, hm]
  · rw [coconeLegs, ← yonedaEquiv_comp, pullback.lift_fst]
    rw [yonedaEquiv_comp, hm]

/-- Instance (the point): the simplicial set `Δ[0]` is differentiable. -/
theorem isDifferentiable_stdSimplex_zero :
    IsDifferentiable (Δ[0] : SSet.{u}) := by
  have hP := stdSimplex.isTerminalObj₀.{u}
  have hP' := isTerminalOp hP
  have hE (A B : SSet.{u}) := isTerminalIhom (isTerminalIhom hP A) B
  let F : SequentialColimitFunctor (Δ[0] : SSet.{u}) :=
    { colim := hP.from _
      cocone := (hE _ _).from _
      cocone_src := (hE _ _).hom_ext _ _
      cocone_tgt := (hE _ _).hom_ext _ _
      isColimit := fun d c _ _ => isHomInitial_of_isTerminal (isTerminalCoconeSpace hP d) c }
  refine ⟨quasicategory_of_isTerminal hP, fun _ _ d => ?_,
    hasSequentialColimits_of_isTerminal hP, ⟨F, isRightExact_of_isTerminal hP' _⟩⟩
  have hC := isTerminalCoconeSpace hP' d
  exact ⟨vertexOfIsTerminal hC, isHomInitial_of_isTerminal hC _⟩

/-- The sequential colimit functor of a terminal simplicial set. Exponentials of `T` are again
terminal, which leaves no choice for `colim` or for the cocone, and all vertices of cocone spaces
are initial. The same data already occurs inside `isDifferentiable_stdSimplex_zero`. Since a
terminal `T` is just a point, this does NOT provide a model at a genuine parameter. -/
noncomputable def sequentialColimitFunctorOfIsTerminal {T : SSet.{u}}
    (hT : IsTerminal T) : SequentialColimitFunctor T where
  colim := hT.from _
  cocone := isTerminalIhom (isTerminalIhom hT _) _ |>.from _
  cocone_src := isTerminalIhom (isTerminalIhom hT _) _ |>.hom_ext _ _
  cocone_tgt := isTerminalIhom (isTerminalIhom hT _) _ |>.hom_ext _ _
  isColimit := fun d c _ _ => isHomInitial_of_isTerminal (isTerminalCoconeSpace hT d) c

/-- Degenerate witness: on the point `Δ[0]` all fields of `SequentialColimitFunctor` can be
satisfied at once. -/
noncomputable def seqColimFunctorPoint :
    SequentialColimitFunctor (Δ[0] : SSet.{u}) :=
  sequentialColimitFunctorOfIsTerminal <| stdSimplex.isTerminalObj₀

/-- Characterisation: a morphism of `Cat*_∞` is a reduced functor that preserves sequential
colimits. -/
theorem catDiff_hom {S T : CatDiff.{u}} (φ : S ⟶ T) :
    PreservesTerminalVertices φ.hom.hom ∧
      PreservesSequentialColimits φ.hom.hom :=
  φ.property

end StabilizationSanity

end SSet

namespace StabilizationSanity

section

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ k : ℤ, (shiftFunctor D k).Additive]
  [Pretriangulated D]

/-- Degenerate case: a t-structure for which every object lies in `C_{≤0}` is compatible. -/
theorem isCompatible_of_ge_eq_top (τ : TStructure D)
    (hτ : ∀ Z : D, τ.ge 0 Z) : τ.IsCompatibleWithSequentialColimits := by
  intro _ _ _ _ W _ _ _
  exact hτ W

/-- Degenerate case: a t-structure for which `C_{≤0}` has only zero objects is compatible, because
zero objects have zero colimit. -/
theorem isCompatible_of_ge_isZero (τ : TStructure D)
    (hτ : ∀ Z : D, τ.ge 0 Z → IsZero Z) : τ.IsCompatibleWithSequentialColimits := by
  intro G _ _ hG W _ _ hW
  have hzero := fun k => hτ _ (hG k)
  have hcoprod : IsZero (∐ G) := by
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun k => (hzero k).eq_of_src _ _
  have hWzero : IsZero W := Triangle.isZero₃_of_isZero₁₂ _ hW hcoprod hcoprod
  exact (τ.ge 0).prop_of_iso ((hzero 0).iso hWzero) (hG 0)

end

section

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- Characterisation: a complex `L` lies in `N_dg(Ch(A))_{≥m}` exactly when
`H_i(L) = H^{-i}(L)` is zero for all `i < m`. -/
theorem cochain_homologicalGE_iff (L : CochainComplex B ℤ) (m : ℤ) :
    CochainComplex.homologicalGE m L ↔
      ∀ i < m, L.ExactAt (-i) :=
  (CochainComplex.isLE_iff (K := L) (-m)).trans
    ⟨fun h i hi => h (-i) (by omega),
      fun h j hj => by simpa only [neg_neg] using h (-j) (by omega)⟩

/-- Characterisation: a complex `L` lies in `N_dg(Ch(A))_{≤m}` exactly when `H_i(L)` is zero for
all `i > m`. -/
theorem cochain_homologicalLE_iff (L : CochainComplex B ℤ) (m : ℤ) :
    CochainComplex.homologicalLE m L ↔
      ∀ i > m, L.ExactAt (-i) :=
  (CochainComplex.isGE_iff (K := L) (-m)).trans
    ⟨fun h i hi => h (-i) (by omega),
      fun h j hj => by simpa only [neg_neg] using h (-j) (by omega)⟩

variable [HasDerivedCategory.{w} B]

/-- Characterisation: an object `Y` lies in `D(A)_{≥m}` exactly when `H_i(Y) = H^{-i}(Y)` is zero
for all `i < m`. -/
theorem derived_homologicalGE_iff (Y : DerivedCategory B) (m : ℤ) :
    DerivedCategory.homologicalGE m Y ↔
      ∀ i < m, IsZero ((DerivedCategory.homologyFunctor B (-i)).obj Y) := by
  have hY : DerivedCategory.homologicalGE m Y ↔ Y.IsLE (-m) :=
    ⟨fun h => ⟨h⟩, fun _ => DerivedCategory.TStructure.t.le_of_isLE Y (-m)⟩
  exact (hY.trans (DerivedCategory.isLE_iff Y (-m))).trans
    ⟨fun h i hi => h (-i) (by omega),
      fun h j hj => by simpa only [neg_neg] using h (-j) (by omega)⟩

/-- Characterisation: an object `Y` lies in `D(A)_{≤m}` exactly when `H_i(Y)` is zero for all
`i > m`. -/
theorem derived_homologicalLE_iff (Y : DerivedCategory B) (m : ℤ) :
    DerivedCategory.homologicalLE m Y ↔
      ∀ i > m, IsZero ((DerivedCategory.homologyFunctor B (-i)).obj Y) := by
  have hY : DerivedCategory.homologicalLE m Y ↔ Y.IsGE (-m) :=
    ⟨fun h => ⟨h⟩, fun _ => DerivedCategory.TStructure.t.ge_of_isGE Y (-m)⟩
  exact (hY.trans (DerivedCategory.isGE_iff Y (-m))).trans
    ⟨fun h i hi => h (-i) (by omega),
      fun h j hj => by simpa only [neg_neg] using h (-j) (by omega)⟩

end

section

variable {V : Type u} [Category.{v} V]
  [MonoidalCategory V] [BraidedCategory V]

/-- Characterisation: taking the unit object in (∗′) shows that the cocone itself is a colimit
cocone. -/
theorem isColimit_of_isTensorStableColimit (F : ℕ ⥤ CommMon V)
    (s : Cocone (F ⋙ CommMon.forget V))
    (hs : CommMon.IsTensorStableColimit F s) : Nonempty (IsColimit s) := by
  obtain ⟨hI⟩ := hs (𝟙_ V)
  exact ⟨isColimitOfReflects (𝟭 V) (IsColimit.mapCoconeEquiv (rightUnitorNatIso V) hI)⟩

/-- Agreement: if tensoring with each `Y` on the right preserves sequential colimits, as happens
in a closed category, then every colimit cocone satisfies (∗′). -/
theorem isTensorStableColimit_of_preserves
    [∀ Y : V, PreservesColimitsOfShape ℕ (tensorRight Y)] (F : ℕ ⥤ CommMon V)
    (s : Cocone (F ⋙ CommMon.forget V)) (hs : IsColimit s) :
    CommMon.IsTensorStableColimit F s :=
  fun Y => ⟨isColimitOfPreserves (tensorRight Y) hs⟩

end

end StabilizationSanity

namespace SSet

namespace StabilizationSanity

open SimplicialCategory

/-- All legs of a cocone `e` under `d : L ⟶ S`, packaged as a single map `Δ¹ × L ⟶ S`. It
restricts to `d` at `0` and to the constant map at the apex at `1`. -/
noncomputable def seqLegsMap {L S : SSet.{u}} {d : L ⟶ S}
    (e : (coconeSpace d) _⦋0⦌) : Δ[1] ⊗ L ⟶ S :=
  (Δ[1] ◁ (lift (𝟙 L) (stdSimplex.isTerminalObj₀.from L) ≫
      uncurry (yonedaEquiv.symm (coconeLegs e)) : L ⟶ (ihom Δ[1]).obj S)) ≫
    (ihom.ev Δ[1]).app S

/-- Restricting a curried map along `g` amounts to precomposing with `g` before currying. -/
theorem seqLeg_curry_eHomWhiskerRight {P P' R T : SSet.{u}} (g : P' ⟶ P)
    (h : P ⊗ R ⟶ T) :
    curry h ≫ eHomWhiskerRight SSet g T = curry (g ▷ R ≫ h) := by
  ext m x
  apply Functor.functorHom_ext
  intro k α
  ext y
  rfl

/-- The map `T ⟶ T^{Δ⁰}` onto constants is the currying of the second projection. -/
theorem seqLeg_toEHomStdSimplexZero_eq (T : SSet.{u}) :
    T.toEHomStdSimplexZero = curry (snd _ _) := by
  ext m x
  rfl

/-- If `r` describes the endpoint `j` of a transformation `γ` with values in `S^{Δ¹}`, then the
doubly uncurried `γ` restricts to `r` at `j`. -/
theorem seqLeg_evVertex_cond {L S R : SSet.{u}}
    (γ : R ⟶ (ihom L).obj (sHom Δ[1] S)) (r : L ⊗ R ⟶ S) (j : Fin 2)
    (hγ : γ ≫ (ihom L).map (S.evVertex j) =
      curry (r ≫ S.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (L ⊗ R) ≫
        uncurry (uncurry γ) =
      snd Δ[0] (L ⊗ R) ≫ r := by
  have hr : uncurry γ ≫ S.evVertex j = r ≫ S.toEHomStdSimplexZero := by
    rw [← uncurry_natural_right, hγ, uncurry_curry]
  apply curry_injective
  rw [← seqLeg_curry_eHomWhiskerRight]
  rw [curry_uncurry]
  change uncurry γ ≫ S.evVertex j = _
  rw [hr, seqLeg_toEHomStdSimplexZero_eq]
  refine Eq.trans (curry_natural_left _ _).symm ?_
  exact congrArg curry (whiskerLeft_snd _ _)

/-- For a vertex `x`, the endpoint `j` of the corresponding leg of a cocone, viewed as a map
`Δ⁰ ⟶ S`. -/
theorem seqLeg_const {L S : SSet.{u}} {d : L ⟶ S}
    (e : (coconeSpace d) _⦋0⦌) (x : L _⦋0⦌) (j : Fin 2) (r : L ⊗ Δ[0] ⟶ S)
    (hr : yonedaEquiv.symm e ≫ pullback.fst _ _ ≫ (ihom L).map (S.evVertex j) =
      curry (r ≫ S.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        lift (𝟙 Δ[1]) (const x) ≫ seqLegsMap e =
      lift (const x) (𝟙 Δ[0]) ≫ r := by
  let γ := yonedaEquiv.symm e ≫ pullback.fst _ _
  let incl : L ⟶ L ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hγ : yonedaEquiv.symm (coconeLegs e) = γ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv.apply_symm_apply]
    rfl
  have hlegs : Δ[1] ◁ (incl ≫ uncurry (yonedaEquiv.symm (coconeLegs e))) ≫
        (ihom.ev Δ[1]).app S =
      Δ[1] ◁ incl ≫ uncurry (uncurry γ) := by
    rw [hγ, MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).trans (congrArg _ (uncurry_eq (uncurry γ)).symm)
  have hev := seqLeg_evVertex_cond γ r j (by rw [← hr]; simp only [γ, Category.assoc])
  -- The inclusion of an endpoint commutes with the inclusion of the vertex.
  have hcomm (a : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
      a ≫ lift (𝟙 Δ[1]) (const x) ≫ Δ[1] ◁ incl =
        lift (𝟙 _) (const x ≫ incl) ≫ a ▷ _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_fst,
        whiskerRight_fst, lift_fst, lift_fst_assoc]
    · simp only [Category.assoc, whiskerLeft_snd, whiskerRight_snd, lift_snd, lift_snd_assoc]
      rw [← Category.assoc, comp_const]
  have hcomm' := hcomm (const (stdSimplex.obj₀Equiv.symm j)) =≫ uncurry (uncurry γ)
  simp only [Category.assoc] at hcomm'
  rw [seqLegsMap]
  erw [hlegs]
  change _ ≫ lift (𝟙 Δ[1]) (const x) ≫ Δ[1] ◁ incl ≫ uncurry (uncurry γ) = _
  rw [hcomm', hev]
  simp only [incl, lift_snd_assoc, comp_lift, IsTerminal.comp_from, IsTerminal.from_self,
    Category.comp_id]

/-- The source of the leg at `x` is `d(x)`. -/
theorem seqLeg_src {L S : SSet.{u}} {d : L ⟶ S}
    (e : (coconeSpace d) _⦋0⦌) (x : L _⦋0⦌) :
    S.δ 1 (yonedaEquiv (lift (𝟙 Δ[1]) (const x) ≫ seqLegsMap e)) =
      d.app _ x := by
  have hfst := congrArg (fun m ↦ yonedaEquiv.symm e ≫ m ≫ fst _ _) (pullback.condition
    (f := lift ((ihom L).map (S.evVertex 0))
      ((ihom L).map (S.evVertex 1)))
    (g := lift (const (diagramVertex (d ≫ S.toEHomStdSimplexZero)))
      (curry (snd L S ≫ S.toEHomStdSimplexZero))))
  simp only [Category.assoc, lift_fst, comp_const] at hfst
  have hend := seqLeg_const e x 0 (fst L Δ[0] ≫ d) (by
    rw [hfst, ← yonedaEquiv_symm_zero, diagramVertex, Equiv.symm_apply_apply, Category.assoc])
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), yonedaEquiv.symm_apply_apply]
  rw [stdSimplex.δ_one_eq_const, yonedaEquiv_symm_zero, hend]
  simp only [const_comp, lift_fst_assoc]

/-- The target of the leg at `x` is the apex of the cocone. -/
theorem seqLeg_tgt {L S : SSet.{u}} {d : L ⟶ S}
    (e : (coconeSpace d) _⦋0⦌) (x : L _⦋0⦌) :
    S.δ 0 (yonedaEquiv (lift (𝟙 Δ[1]) (const x) ≫ seqLegsMap e)) =
      coconeApex e := by
  have hsnd := congrArg (fun m ↦ yonedaEquiv.symm e ≫ m ≫ snd _ _) (pullback.condition
    (f := lift ((ihom L).map (S.evVertex 0))
      ((ihom L).map (S.evVertex 1)))
    (g := lift (const (diagramVertex (d ≫ S.toEHomStdSimplexZero)))
      (curry (snd L S ≫ S.toEHomStdSimplexZero))))
  simp only [Category.assoc, lift_snd] at hsnd
  have hend := seqLeg_const e x 1 (snd L Δ[0] ≫ yonedaEquiv.symm e ≫ pullback.snd _ _) (by
    rw [hsnd, ← Category.assoc (yonedaEquiv.symm e), ← curry_natural_left
      (yonedaEquiv.symm e ≫ pullback.snd _ _) (snd L S ≫ S.toEHomStdSimplexZero),
      whiskerLeft_snd_assoc]
    simp only [Category.assoc])
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), yonedaEquiv.symm_apply_apply]
  rw [stdSimplex.δ_zero_eq_const, yonedaEquiv_symm_zero, hend]
  apply yonedaEquiv.injective
  simp only [coconeApex, yonedaEquiv_symm_zero, comp_const, const_comp]

/-- Edges of `N(ℤ≥0)` never go down: the source is less than or equal to the target. -/
theorem seqIndex_le_of_edge (t : seqIndex.{u} _⦋1⦌) :
    ((seqIndex.{u}.δ 1 t).obj 0).down ≤
      ((seqIndex.{u}.δ 0 t).obj 0).down := by
  have hlt : (0 : Fin 2) ≤ 1 := by decide
  have hmap := leOfHom (t.map (homOfLE hlt))
  exact hmap

/-- Non-instance: `N(ℤ≥0)` fails to admit sequential colimits, since its identity diagram has no
cocone whatsoever. If `n` were the apex of one, its leg at `n + 1` would be an edge `n + 1 → n` of
`N(ℤ≥0)`. The direction matters: were cones used instead of cocones, the identity diagram would
have one at `0`.
Catalogue: qt-def-sequential-colimit. -/
theorem not_hasSequentialColimits_seqIndex : ¬ HasSequentialColimits seqIndex.{u} := by
  intro hcolim
  obtain ⟨cc, -⟩ := hcolim (𝟙 _)
  let next : seqIndex.{u} _⦋0⦌ := ComposableArrows.mk₀
    (⟨((coconeApex cc).obj 0).down + 1⟩ : ULift.{u} ℕ)
  have up := seqIndex_le_of_edge (yonedaEquiv (lift (𝟙 Δ[1]) (const next) ≫ seqLegsMap cc))
  rw [seqLeg_src, seqLeg_tgt] at up
  change ((coconeApex cc).obj 0).down + 1 ≤ ((coconeApex cc).obj 0).down at up
  exact Nat.not_succ_le_self _ up

end StabilizationSanity

end SSet

namespace SSet

namespace StabilizationSanity

open SimplicialCategory

namespace IntervalModel

/-- The `i`-th vertex of a simplex of dimension `n`. -/
def vtx {K : SSet.{u}} {n : ℕ} (p : Fin (n + 1)) (s : K _⦋n⦌) :
    K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ p).op s

/-- A vertex of `Δ[1]`, read as an element of `Fin 2`. -/
abbrev val (e : (Δ[1] : SSet.{u}) _⦋0⦌) : Fin 2 :=
  stdSimplex.obj₀Equiv e

/-- The vertex of `Δ[1]` with value `i`. -/
abbrev pt (j : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm j

/-- Along a simplex of `Δ[1]`, the vertices have increasing values. -/
private theorem val_vtx_mono {n : ℕ} (e : (Δ[1] : SSet.{u}) _⦋n⦌)
    {p q : Fin (n + 1)} (hpq : p ≤ q) : val (vtx p e) ≤ val (vtx q e) :=
  stdSimplex.monotone_apply e hpq

/-- A function on vertices that increases along each simplex induces a map to `Δ[1]`. -/
def toInterval (K : SSet.{u}) (φ : K _⦋0⦌ → Fin 2)
    (hφ : ∀ (n : ℕ) (s : K _⦋n⦌) (p q : Fin (n + 1)),
      p ≤ q → φ (vtx p s) ≤ φ (vtx q s)) :
    K ⟶ Δ[1] where
  app d := TypeCat.ofHom fun τ => stdSimplex.objMk
    ⟨fun k => φ (vtx (K := K) (n := d.unop.len) k τ), fun _ _ hkl => hφ _ τ _ _ hkl⟩
  naturality d d' θ := by
    ext τ
    apply Equiv.injective stdSimplex.objEquiv
    apply SimplexCategory.Hom.ext
    ext k
    change ((φ (K.map (SimplexCategory.const ⦋0⦌ _ k).op (K.map θ τ)) : ℕ)) =
      (φ (K.map (SimplexCategory.const ⦋0⦌ _ (θ.unop.toOrderHom k)).op τ) : ℕ)
    rw [← Functor.map_comp_apply, show θ ≫ (SimplexCategory.const ⦋0⦌ _ k).op =
      (SimplexCategory.const ⦋0⦌ _ k ≫ θ.unop).op from rfl, SimplexCategory.const_comp]

/-- A `0`-simplex is its own vertex `0`. -/
private theorem vtx_zero {K : SSet.{u}} (x : K _⦋0⦌) :
    vtx 0 x = x := by
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
  rw [vtx, hid]
  simp

/-- On vertices, the constant map at `y` takes the value `y`. -/
private theorem const_app_zero {S T : SSet.{u}} (t : T _⦋0⦌) (s : S _⦋0⦌) :
    (const t : S ⟶ T).app _ s = t :=
  vtx_zero t

/-- On vertices, `toInterval` is the function it was built from. -/
private theorem toInterval_app (K : SSet.{u}) (φ : K _⦋0⦌ → Fin 2) (hφ) (x : K _⦋0⦌) :
    (toInterval K φ hφ).app _ x = pt (φ x) := by
  apply Equiv.injective stdSimplex.obj₀Equiv
  change φ (vtx 0 x) = stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.symm (φ x))
  exact (congrArg φ (vtx_zero x)).trans (Equiv.apply_symm_apply _ _).symm

/-- The property that two maps into `Y` agree as soon as they agree on vertices. -/
def VertexDetermined (T : SSet.{u}) : Prop :=
  ∀ ⦃R : SSet.{u}⦄ (f g : R ⟶ T), (∀ x : R _⦋0⦌, f.app _ x = g.app _ x) → f = g

/-- `Δ[1]` is vertex-determined. -/
private theorem vertexDetermined_interval :
    VertexDetermined (Δ[1] : SSet.{u}) := by
  intro R f g hfg
  ext d y
  obtain ⟨d⟩ := d
  apply stdSimplex.ext
  intro k
  have hk := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ => s 0)
    (hfg (R.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at hk
  exact hk

/-- The evaluation map `K × Y^K ⟶ Y`, simplex by simplex. -/
def evv {K Y : SSet.{u}} {n : ℕ} (s : K _⦋n⦌)
    (E : ((ihom K).obj Y) _⦋n⦌) : Y _⦋n⦌ :=
  ((ihom.ev K).app Y).app _ (s, E)

/-- The value of an uncurried map on a simplex. -/
private theorem uncurry_app {K Y R : SSet.{u}} (φ : R ⟶ (ihom K).obj Y)
    {n : ℕ} (s : K _⦋n⦌) (r : R _⦋n⦌) :
    (uncurry φ).app _ (s, r) = evv s (φ.app _ r) :=
  rfl

/-- Evaluating a curried map on a simplex. -/
private theorem evv_curry {K Y R : SSet.{u}} (φ : K ⊗ R ⟶ Y)
    {n : ℕ} (s : K _⦋n⦌) (r : R _⦋n⦌) :
    evv s ((curry φ).app _ r) = φ.app _ (s, r) := by
  have e := uncurry_app (curry φ) s r
  rw [uncurry_curry] at e
  exact e.symm

/-- Evaluation is compatible with maps of the target. -/
private theorem evv_map {K Y Z : SSet.{u}} (φ : Y ⟶ Z) {n : ℕ} (s : K _⦋n⦌)
    (E : ((ihom K).obj Y) _⦋n⦌) :
    evv s (((ihom K).map φ).app _ E) = φ.app _ (evv s E) :=
  congrArg (fun t : K ⊗ (ihom K).obj Y ⟶ Z => t.app _ (s, E)) (ihom.ev_naturality K φ)

/-- The vertices of an evaluation are the evaluations of the vertices. -/
private theorem vtx_evv {K Y : SSet.{u}} {n : ℕ} (p : Fin (n + 1)) (s : K _⦋n⦌)
    (E : ((ihom K).obj Y) _⦋n⦌) :
    vtx p (evv s E) = evv (vtx p s) (vtx p E) := by
  have nat := NatTrans.naturality_apply ((ihom.ev K).app Y)
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ p).op
  exact (nat (s, E)).symm

/-- If `Y` is vertex-determined, then so is each exponential `Y^K`. -/
private theorem vertexDetermined_ihom {K Y : SSet.{u}}
    (vd : VertexDetermined Y) : VertexDetermined ((ihom K).obj Y) := by
  intro R f g hfg
  apply uncurry_injective
  apply vd
  rintro ⟨s, r⟩
  rw [uncurry_app, uncurry_app, hfg]

/-- For `Y` vertex-determined, a vertex of `Y^K` is known from its values at the vertices
of `K`. -/
private theorem ihom_vertex_ext {K Y : SSet.{u}} (vd : VertexDetermined Y)
    {E E' : ((ihom K).obj Y) _⦋0⦌} (hE : ∀ s, evv s E = evv s E') :
    E = E' := by
  apply yonedaEquiv.symm.injective
  apply uncurry_injective
  apply vd
  rintro ⟨s, o⟩
  rw [uncurry_app, uncurry_app]
  rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, const_app_zero, const_app_zero, hE]

/-- Two vertices of a pullback with the same projections are equal. -/
private theorem pullback_vertex_ext {S T R : SSet.{u}} {p : S ⟶ R} {q : T ⟶ R}
    {x y : (pullback p q) _⦋0⦌}
    (hp : (pullback.fst p q).app _ x = (pullback.fst p q).app _ y)
    (hq : (pullback.snd p q).app _ x = (pullback.snd p q).app _ y) :
    x = y := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  all_goals
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, hp, hq]

/-- Being vertex-determined passes to pullbacks. -/
private theorem vertexDetermined_pullback {S T R : SSet.{u}} {p : S ⟶ R} {q : T ⟶ R}
    (hS : VertexDetermined S) (hT : VertexDetermined T) :
    VertexDetermined (pullback p q) := by
  intro V f g hfg
  refine pullback.hom_ext (hS _ _ fun x => ?_) (hT _ _ fun x => ?_)
  · exact congrArg ((pullback.fst p q).app _) (hfg x)
  · exact congrArg ((pullback.snd p q).app _) (hfg x)

/-- Being vertex-determined passes to binary products. -/
private theorem vertexDetermined_tensor {S T : SSet.{u}}
    (hS : VertexDetermined S) (hT : VertexDetermined T) :
    VertexDetermined (S ⊗ T) := by
  intro V f g hfg
  refine CartesianMonoidalCategory.hom_ext _ _ (hS _ _ fun x => ?_) (hT _ _ fun x => ?_)
  · exact congrArg ((fst S T).app _) (hfg x)
  · exact congrArg ((snd S T).app _) (hfg x)

/-- The value at a vertex of `Δ¹` of a family of edges, in terms of `uncurry`. -/
private theorem comp_eval {R T : SSet.{u}} (φ : R ⟶ (ihom Δ[1]).obj T)
    (e : (Δ[1] : SSet.{u}) _⦋0⦌) :
    φ ≫ lift (const e) (𝟙 _) ≫ (ihom.ev Δ[1]).app T =
      lift (const e) (𝟙 R) ≫ uncurry φ := by
  rw [uncurry_eq]
  rw [← Category.assoc, ← Category.assoc]
  congr 1

/-- The vertex `(pt j, w)` of `Δ[1] × W` lies on the slice at `pt j`. -/
private theorem vertex_prod_eq {R : SSet.{u}} (j : Fin 2) (r : R _⦋0⦌) :
    ((pt j, r) : ((Δ[1] : SSet.{u}) ⊗ R) _⦋0⦌) =
      (lift (const (pt j)) (𝟙 R)).app _ r :=
  Prod.ext (const_app_zero (pt j) r).symm rfl

/-- Any two maps into a mapping space of a vertex-determined simplicial set are equal. -/
private theorem homSpace_hom_ext {Q : SSet.{u}} (vd : VertexDetermined Q)
    {s t : Q _⦋0⦌} {R : SSet.{u}} (f g : R ⟶ homSpace Q s t) : f = g := by
  have start (z : R ⟶ homSpace Q s t) :
      lift (const (pt 0)) (𝟙 R) ≫ uncurry (z ≫ pullback.fst _ _) = const s := by
    rw [← comp_eval]
    exact z ≫= pullback.condition_assoc (fst _ _)
  have finish (z : R ⟶ homSpace Q s t) :
      lift (const (pt 1)) (𝟙 R) ≫ uncurry (z ≫ pullback.fst _ _) = const t := by
    rw [← comp_eval]
    exact z ≫= pullback.condition_assoc (snd _ _)
  apply pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply uncurry_injective
  apply vd
  rintro ⟨e, r⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  rw [vertex_prod_eq]
  fin_cases j
  · exact congrArg (fun m => m.app _ r) ((start f).trans (start g).symm)
  · exact congrArg (fun m => m.app _ r) ((finish f).trans (finish g).symm)

/-- The constant family, indexed by `W`, at an edge `m` from `a` to `b`, as a map to the
mapping space. -/
noncomputable def homSpaceLift (R : SSet.{u}) {Q : SSet.{u}} {s t : Q _⦋0⦌}
    (γ : (Δ[1] : SSet.{u}) ⟶ Q) (hs : γ.app _ (pt 0) = s) (ht : γ.app _ (pt 1) = t) :
    R ⟶ homSpace Q s t :=
  pullback.lift (curry (fst _ _ ≫ γ)) (stdSimplex.isTerminalObj₀.from R) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
      rw [comp_const, comp_eval, uncurry_curry, lift_fst_assoc, const_comp, hs]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
      rw [comp_const, comp_eval, uncurry_curry, lift_fst_assoc, const_comp, ht])

/-- Let `a` be a vertex of a vertex-determined simplicial set. If `a` has an edge to each
vertex, then its mapping spaces are points, so `a` is initial. -/
private theorem isHomInitial_of_edges {Q : SSet.{u}} (vd : VertexDetermined Q)
    {s : Q _⦋0⦌}
    (edge : ∀ t, ∃ γ : (Δ[1] : SSet.{u}) ⟶ Q,
      γ.app _ (pt 0) = s ∧ γ.app _ (pt 1) = t) :
    IsHomInitial Q s := by
  intro t
  rcases edge t with ⟨γ, hsrc, htgt⟩
  refine StabilizationSanity.trivialFibrations_toUnit_of_isTerminal ?_
  exact IsTerminal.ofUniqueHom (fun V => homSpaceLift V γ hsrc htgt)
    (fun _ _ => homSpace_hom_ext vd _ _)

/-- A vertex, viewed as a degenerate simplex of dimension `n`. -/
def deg {K : SSet.{u}} (d : ℕ) (x : K _⦋0⦌) : K _⦋d⦌ :=
  K.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op x

/-- Every vertex of the degenerate simplex at `v` is `v`. -/
private theorem vtx_deg {K : SSet.{u}} {n : ℕ} (p : Fin (n + 1)) (x : K _⦋0⦌) :
    vtx p (deg n x) = x := by
  rw [vtx, deg]
  rw [← Functor.map_comp_apply, ← op_comp]
  exact vtx_zero x

/-- The values of an evaluation increase along a simplex. -/
private theorem val_evv_mono {K : SSet.{u}} {n : ℕ} (s : K _⦋n⦌)
    (E : ((ihom K).obj (Δ[1] : SSet.{u})) _⦋n⦌) {p q : Fin (n + 1)} (hpq : p ≤ q) :
    val (evv (vtx p s) (vtx p E)) ≤ val (evv (vtx q s) (vtx q E)) := by
  have mono := val_vtx_mono (evv s E) hpq
  rw [vtx_evv, vtx_evv] at mono
  exact mono

/-- Sequences in `{0 < 1}`, as the functor quasi-category `Fun(N(ℤ≥0), Δ[1])`. -/
abbrev Seq : SSet.{u} :=
  (ihom seqIndex.{u}).obj Δ[1]

/-- The least upper bound of a sequence in `{0 < 1}`: it is `1` iff some term is. -/
noncomputable def sup (E : Seq.{u} _⦋0⦌) : Fin 2 := by
  classical exact if ∃ k : seqIndex.{u} _⦋0⦌, val (evv k E) = 1 then 1 else 0

/-- The supremum bounds every term from above. -/
theorem le_sup (E : Seq.{u} _⦋0⦌) (m : seqIndex.{u} _⦋0⦌) :
    val (evv m E) ≤ sup E := by
  have top : ∀ x : Fin 2, x ≤ 1 := by decide
  have bot : ∀ x : Fin 2, x ≠ 1 → x ≤ 0 := by decide
  unfold sup
  split_ifs with hex
  · exact top _
  · exact bot _ fun hm => hex ⟨m, hm⟩

/-- Any upper bound of the terms bounds the supremum. -/
theorem sup_le (E : Seq.{u} _⦋0⦌) (c : Fin 2) (bd : ∀ k, val (evv k E) ≤ c) :
    sup E ≤ c := by
  unfold sup
  split_ifs with hex
  · rcases hex with ⟨m, hm⟩
    have hmc := bd m
    rw [hm] at hmc
    exact hmc
  · exact Fin.zero_le c

/-- Along a simplex of sequences, the suprema increase. -/
theorem sup_mono {n : ℕ} (E : Seq.{u} _⦋n⦌) {p q : Fin (n + 1)} (hpq : p ≤ q) :
    sup (vtx p E) ≤ sup (vtx q E) := by
  apply sup_le
  intro m
  have step := val_evv_mono (deg n m) E hpq
  rw [vtx_deg, vtx_deg] at step
  exact step.trans (le_sup _ m)

/-- `evVertex i`, which lands in `X^{Δ⁰}`, evaluates an edge at the vertex `i`. -/
private theorem evv_evVertex {B : SSet.{u}} (j : Fin 2) {n : ℕ}
    (o : (Δ[0] : SSet.{u}) _⦋n⦌) (γ : (sHom Δ[1] B) _⦋n⦌) :
    evv (K := Δ[0]) o ((B.evVertex j).app _ γ) =
      evv (K := Δ[1]) ((const (pt j)).app _ o) γ :=
  rfl

/-- Evaluating the image of a simplex under `X ≅ X^{Δ⁰}` gives the simplex back. -/
private theorem evv_toEHom {B : SSet.{u}} {n : ℕ}
    (o : (Δ[0] : SSet.{u}) _⦋n⦌) (s : B _⦋n⦌) :
    evv (K := Δ[0]) o ((B.toEHomStdSimplexZero).app _ s) = s := by
  change B.map (𝟙 _) s = s
  simp

/-- A vertex of `Δ[1]` is recovered from its value. -/
private theorem pt_val (e : (Δ[1] : SSet.{u}) _⦋0⦌) : pt (val e) = e :=
  Equiv.symm_apply_apply _ _

/-- The vertex `pt i` has value `i`. -/
private theorem val_pt (j : Fin 2) : val (pt.{u} j) = j :=
  Equiv.apply_symm_apply _ _

/-- The functor `Fun(N(ℤ≥0), Δ[1]) ⟶ Δ[1]` taking colimits, that is, suprema of sequences. -/
noncomputable def colim :
    Seq.{u} ⟶ Δ[1] :=
  toInterval _ sup fun _ s _ _ hpq => sup_mono s hpq

/-- On vertices, the colimit functor is the supremum. -/
theorem colim_app (E : Seq.{u} _⦋0⦌) :
    colim.app _ E = pt (sup E) :=
  toInterval_app _ _ _ _

/-- The colimit cocone on vertices, with value `F k` over `0` and the supremum of `F`
over `1`. -/
noncomputable def legVal
    (z : ((Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ Seq.{u})) _⦋0⦌) : Fin 2 :=
  if val z.1 = 0 then val (evv z.2.1 z.2.2) else sup z.2.2

/-- Along a simplex, the values of the colimit cocone can only grow. -/
theorem legVal_mono {d : ℕ}
    (z : ((Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ Seq.{u})) _⦋d⦌)
    {a b : Fin (d + 1)} (hab : a ≤ b) :
    legVal (vtx a z) ≤ legVal (vtx b z) := by
  rcases z with ⟨e, m, E⟩
  change (if val (vtx a e) = 0 then val (evv (vtx a m) (vtx a E)) else sup (vtx a E)) ≤
    (if val (vtx b e) = 0 then val (evv (vtx b m) (vtx b E)) else sup (vtx b E))
  by_cases hb : val (vtx b e) = 0
  · have ha : val (vtx a e) = 0 := Fin.le_zero_iff.mp ((val_vtx_mono e hab).trans hb.le)
    rw [if_pos ha, if_pos hb]
    exact val_evv_mono m E hab
  · rw [if_neg hb]
    refine le_trans ?_ (sup_mono E hab)
    split_ifs
    · exact le_sup _ _
    · exact le_rfl

/-- The colimit cocone as a single map out of a triple product. -/
noncomputable def legs :
    (Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ Seq.{u}) ⟶ Δ[1] :=
  toInterval _ legVal fun _ z _ _ hab => legVal_mono z hab

/-- The colimit cocone, natural in the sequence, as a functor
`Fun(N(ℤ≥0), Δ[1]) ⟶ Fun(N(ℤ≥0), Δ[1]^{Δ¹})`. Its leg at `k` is the edge `F k ⟶ sup F`. -/
noncomputable def cocone : Seq.{u} ⟶
    (ihom seqIndex.{u}).obj (sHom Δ[1] (Δ[1] : SSet.{u})) :=
  curry (curry legs)

/-- What the colimit cocone evaluates to. -/
theorem evv_cocone (E : Seq.{u} _⦋0⦌) (m : seqIndex.{u} _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) _⦋0⦌) :
    evv e (evv m (cocone.app _ E)) = pt (if val e = 0 then val (evv m E) else sup E) := by
  have inner := congrArg (evv e) (evv_curry (curry legs) m E)
  exact (inner.trans (evv_curry legs e (m, E))).trans (toInterval_app _ _ _ _)

/-- Restricting a leg of the colimit cocone to a vertex of `Δ¹`, with the result viewed
in `X^{Δ⁰}`. -/
theorem evv_evVertex_cocone (j : Fin 2) (E : Seq.{u} _⦋0⦌)
    (m : seqIndex.{u} _⦋0⦌) (o : (Δ[0] : SSet.{u}) _⦋0⦌) :
    evv o (evv m
      (((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex j)).app _ (cocone.app _ E))) =
      pt (if j = 0 then val (evv m E) else sup E) := by
  have value : evv (pt j) (evv m (cocone.app _ E)) =
      pt (if j = 0 then val (evv m E) else sup E) := by
    rw [evv_cocone, val_pt]
  refine Eq.trans ?_ value
  exact (congrArg (evv o) (evv_map _ m _)).trans
    ((evv_evVertex j o _).trans (congrArg (fun x => evv x _) (const_app_zero _ _)))

/-- The simplicial set `Fun(N(ℤ≥0), Δ[1]^{Δ⁰})` is vertex-determined. -/
theorem vertexDetermined_seq₀ :
    VertexDetermined ((ihom seqIndex.{u}).obj (sHom Δ[0] (Δ[1] : SSet.{u}))) := by
  have inner : VertexDetermined (sHom Δ[0] (Δ[1] : SSet.{u})) :=
    vertexDetermined_ihom vertexDetermined_interval
  exact vertexDetermined_ihom inner

/-- Two vertices of `Fun(N(ℤ≥0), Δ[1]^{Δ^d})` with the same values are equal. -/
theorem seq_vertex_ext {d : ℕ}
    {E E' : ((ihom seqIndex.{u}).obj (sHom Δ[d] (Δ[1] : SSet.{u}))) _⦋0⦌}
    (hE : ∀ m e, evv e (evv m E) = evv e (evv m E')) : E = E' := by
  refine ihom_vertex_ext (vertexDetermined_ihom vertexDetermined_interval) fun m => ?_
  exact ihom_vertex_ext vertexDetermined_interval (hE m)

/-- At the source, the legs of the colimit cocone give back the sequence. -/
theorem cocone_src :
    cocone.{u} ≫ (ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0)
      = (ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).toEHomStdSimplexZero) := by
  refine vertexDetermined_seq₀ _ _ (fun E => seq_vertex_ext (fun m o => ?_))
  have leg := evv_evVertex_cocone 0 E m o
  rw [if_pos rfl, pt_val] at leg
  exact leg.trans ((evv_toEHom o _).symm.trans (congrArg (evv o) (evv_map _ m E).symm))

/-- At the target, the legs of the colimit cocone are constant at the supremum. -/
theorem cocone_tgt :
    cocone.{u} ≫ (ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1)
      = colim ≫ curry
        (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero) := by
  refine vertexDetermined_seq₀ _ _ (fun E => seq_vertex_ext (fun m o => ?_))
  calc _ = pt (sup E) :=
        (evv_evVertex_cocone 1 E m o).trans (congrArg pt (if_neg (by decide)))
    _ = evv o ((Δ[1] : SSet.{u}).toEHomStdSimplexZero.app _ (colim.app _ E)) :=
        ((evv_toEHom o _).trans (colim_app E)).symm
    _ = _ := congrArg (evv o)
        (evv_curry (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero) m
          (colim.app _ E)).symm

section Cocones

variable (p : seqIndex.{u} ⟶ Δ[1])

/-- Cocones under `p` form a vertex-determined simplicial set. -/
theorem vertexDetermined_cocone : VertexDetermined (coconeSpace p) := by
  refine vertexDetermined_pullback ?_ vertexDetermined_interval
  exact vertexDetermined_ihom (vertexDetermined_ihom vertexDetermined_interval)

/-- Sequences in `Δ[1]^{Δ⁰}`, that is, `Fun(N(ℤ≥0), Δ[1]^{Δ⁰})`. -/
abbrev Seq₀ : SSet.{u} :=
  (ihom seqIndex.{u}).obj (sHom Δ[0] (Δ[1] : SSet.{u}))

/-- The only vertex of `Δ[0]`. -/
abbrev pt₀ : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

/-- Restricting a family of edges to a vertex of `Δ¹`, with the result viewed in
`X^{Δ⁰}`. -/
theorem evv_map_evVertex (j : Fin 2)
    (E : ((ihom seqIndex.{u}).obj (sHom Δ[1] (Δ[1] : SSet.{u}))) _⦋0⦌)
    (m : seqIndex.{u} _⦋0⦌) :
    evv pt₀ (evv m (((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex j)).app _ E)) =
      evv (pt j) (evv m E) := by
  refine (congrArg (evv pt₀) (evv_map _ m _)).trans ?_
  exact (evv_evVertex j pt₀ _).trans (congrArg (fun x => evv x _) (const_app_zero _ _))

/-- The vertex of `Fun(N(ℤ≥0), Δ[1])` given by `p` has the values of `p`. -/
theorem evv_diagramVertex (m : seqIndex.{u} _⦋0⦌) :
    evv m (diagramVertex p) = p.app _ m :=
  evv_curry (fst seqIndex.{u} Δ[0] ≫ p) m _

/-- The same values, after passing from `Δ[1]` to `Δ[1]^{Δ⁰}`. -/
theorem evv_diagramVertex_toEHom (m : seqIndex.{u} _⦋0⦌) :
    evv pt₀ (evv m (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero))) =
      p.app _ m :=
  (congrArg (evv pt₀) (evv_curry
    (fst seqIndex.{u} Δ[0] ≫ p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero) m _)).trans
      (evv_toEHom _ _)

/-- The equation defining the cocone space, read at one of its vertices. -/
theorem cocone_condition (c : (coconeSpace p) _⦋0⦌) :
    (lift
        ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
        ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1))).app _
      (coconeLegs c) =
    (lift
        (const (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero)))
        (curry
          (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero))).app _
      (coconeApex c) :=
  congrArg (fun ψ => ψ.app _ c)
    (pullback.condition (f := lift
      ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
      ((ihom seqIndex.{u}).map <| (Δ[1] : SSet.{u}).evVertex 1)))

/-- Every leg of a cocone has the diagram's value as its source. -/
theorem coconeLegs_zero (c : (coconeSpace p) _⦋0⦌) (m : seqIndex.{u} _⦋0⦌) :
    evv (pt 0) (evv m (coconeLegs c)) = p.app _ m := by
  have src :
      ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0)).app _ (coconeLegs c) =
      (const
        (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero))).app _ (coconeApex c) :=
    congrArg ((fst Seq₀.{u} Seq₀.{u} : Seq₀ ⊗ Seq₀ ⟶ Seq₀).app _) (cocone_condition p c)
  rw [const_app_zero] at src
  refine (evv_map_evVertex 0 _ m).symm.trans ?_
  exact (congrArg (fun E => evv pt₀ (evv m E)) src).trans (evv_diagramVertex_toEHom p m)

/-- Every leg of a cocone has the apex as its target. -/
theorem coconeLegs_one (c : (coconeSpace p) _⦋0⦌) (m : seqIndex.{u} _⦋0⦌) :
    evv (pt 1) (evv m (coconeLegs c)) = coconeApex c := by
  have tgt :
      ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1)).app _ (coconeLegs c) =
      (curry
        (snd seqIndex.{u} Δ[1] ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero)).app _
          (coconeApex c) :=
    congrArg ((snd Seq₀.{u} Seq₀.{u} : Seq₀ ⊗ Seq₀ ⟶ Seq₀).app _) (cocone_condition p c)
  refine (evv_map_evVertex 1 _ m).symm.trans
    ((congrArg (fun E => evv pt₀ (evv m E)) tgt).trans ?_)
  exact (congrArg (evv pt₀) (evv_curry _ m _)).trans (evv_toEHom _ _)

/-- Simplicial maps commute with taking vertices. -/
private theorem vtx_app {S T : SSet.{u}} (g : S ⟶ T) {d : ℕ} (a : Fin (d + 1))
    (s : S _⦋d⦌) : vtx a (g.app _ s) = g.app _ (vtx a s) := by
  have nat := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ ⦋d⦌ a).op s
  exact nat.symm

/-- Along a simplex, the values of a diagram in `Δ[1]` can only grow. -/
theorem val_p_mono {d : ℕ} (m : seqIndex.{u} _⦋d⦌) {a b : Fin (d + 1)} (hab : a ≤ b) :
    val (p.app _ (vtx a m)) ≤ val (p.app _ (vtx b m)) := by
  have mono := val_vtx_mono (p.app _ m) hab
  rw [vtx_app, vtx_app] at mono
  exact mono

/-- The nondegenerate edge `0 ⟶ 1` of `Δ[1]`. -/
abbrev ι₁ : (Δ[1] : SSet.{u}) _⦋1⦌ :=
  yonedaEquiv (𝟙 Δ[1])

/-- The `j`-th vertex of `ι₁` is `j`. -/
private theorem vtx_ι₁ (j : Fin 2) : vtx j ι₁.{u} = pt j := by
  refine stdSimplex.obj₀Equiv.injective ?_
  rw [Equiv.apply_symm_apply]
  fin_cases j <;> rfl

/-- The source of an edge of `Δ[1]` lies below its target. -/
private theorem val_edge_le
    (γ : ((ihom (Δ[1] : SSet.{u})).obj (Δ[1] : SSet.{u})) _⦋0⦌) :
    val (evv (pt 0) γ) ≤ val (evv (pt 1) γ) := by
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have hγ := val_evv_mono ι₁ (deg 1 γ) h01
  rw [vtx_deg, vtx_deg, vtx_ι₁, vtx_ι₁] at hγ
  exact hγ

/-- The apex of a cocone is an upper bound of the diagram. -/
theorem p_le_apex (c : (coconeSpace p) _⦋0⦌) (m : seqIndex.{u} _⦋0⦌) :
    val (p.app _ m) ≤ val (coconeApex c) :=
  calc val (p.app _ m) = val (evv (pt 0) (evv m (coconeLegs c))) :=
        congrArg val (coconeLegs_zero p c m).symm
    _ ≤ val (evv (pt 1) (evv m (coconeLegs c))) := val_edge_le _
    _ = val (coconeApex c) := congrArg val (coconeLegs_one p c m)

variable {p} in
/-- If the apex of a cocone is the supremum, it lies below the apex of any other
cocone. -/
theorem apex_le_of_colim {w : (coconeSpace p) _⦋0⦌}
    (hw : coconeApex w = colim.app _ (diagramVertex p))
    (c : (coconeSpace p) _⦋0⦌) :
    val (coconeApex w) ≤ val (coconeApex c) := by
  rw [hw, colim_app, val_pt]
  refine sup_le _ _ fun m => ?_
  exact (congrArg val (evv_diagramVertex p m)).trans_le (p_le_apex p c m)

/-- The function on vertices of `Δ[1]` sending `0` to `lo` and `1` to `up`. -/
def stepVal (lo up : Fin 2) (x : (Δ[1] : SSet.{u}) _⦋0⦌) : Fin 2 :=
  if val x = 0 then lo else up

/-- For `lo ≤ up`, the function `stepVal` is monotone along simplices. -/
private theorem stepVal_mono {lo up : Fin 2} (hle : lo ≤ up) {d : ℕ}
    (s : (Δ[1] : SSet.{u}) _⦋d⦌) {a b : Fin (d + 1)} (hab : a ≤ b) :
    stepVal lo up (vtx a s) ≤ stepVal lo up (vtx b s) := by
  unfold stepVal
  split_ifs with ha hb hb
  · exact le_rfl
  · exact hle
  · exact (ha (Fin.le_zero_iff.mp ((val_vtx_mono s hab).trans hb.le))).elim
  · exact le_rfl

/-- For `lo ≤ up`, the values of `stepVal` are at least `lo`. -/
private theorem le_stepVal {lo up : Fin 2} (hle : lo ≤ up)
    (x : (Δ[1] : SSet.{u}) _⦋0⦌) : lo ≤ stepVal lo up x := by
  unfold stepVal
  split_ifs
  exacts [le_rfl, hle]

/-- The values taken by the legs along an edge joining two cocones. -/
noncomputable def edgeLegVal (lo up : Fin 2)
    (z : ((Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ (Δ[1] : SSet.{u}))) _⦋0⦌) : Fin 2 :=
  if val z.1 = 0 then val (p.app _ z.2.1) else stepVal lo up z.2.2

/-- `edgeLegVal` is monotone along simplices when `lo` bounds the diagram and
`lo ≤ up`. -/
theorem edgeLegVal_mono {lo up : Fin 2} (hle : lo ≤ up)
    (bd : ∀ m, val (p.app _ m) ≤ lo) {d : ℕ}
    (z : ((Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ (Δ[1] : SSet.{u}))) _⦋d⦌)
    {a b : Fin (d + 1)} (hab : a ≤ b) :
    edgeLegVal p lo up (vtx a z) ≤ edgeLegVal p lo up (vtx b z) := by
  rcases z with ⟨e, m, x⟩
  change (if val (vtx a e) = 0 then val (p.app _ (vtx a m)) else stepVal lo up (vtx a x)) ≤
    (if val (vtx b e) = 0 then val (p.app _ (vtx b m)) else stepVal lo up (vtx b x))
  by_cases hb : val (vtx b e) = 0
  · have ha : val (vtx a e) = 0 := Fin.le_zero_iff.mp ((val_vtx_mono e hab).trans hb.le)
    rw [if_pos ha, if_pos hb]
    exact val_p_mono p m hab
  · rw [if_neg hb]
    split_ifs
    · exact (bd _).trans (le_stepVal hle _)
    · exact stepVal_mono hle x hab

/-- The legs along an edge joining two cocones, as a map out of a triple product. -/
noncomputable def edgeLegsU {lo up : Fin 2} (hle : lo ≤ up)
    (bd : ∀ m, val (p.app _ m) ≤ lo) :
    (Δ[1] : SSet.{u}) ⊗ (seqIndex.{u} ⊗ (Δ[1] : SSet.{u})) ⟶
      Δ[1] :=
  toInterval _ (edgeLegVal p lo up) fun _ z _ _ hab => edgeLegVal_mono p hle bd z hab

/-- The legs along an edge joining two cocones, as an edge of families of edges. -/
noncomputable def edgeLegs {lo up : Fin 2} (hle : lo ≤ up)
    (bd : ∀ m, val (p.app _ m) ≤ lo) :
    (Δ[1] : SSet.{u}) ⟶
      (ihom seqIndex.{u}).obj (sHom Δ[1] (Δ[1] : SSet.{u})) :=
  curry (curry (edgeLegsU p hle bd))

/-- The apex along an edge joining two cocones. -/
noncomputable def edgeApex {lo up : Fin 2} (hle : lo ≤ up) :
    (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  toInterval _ (stepVal lo up) fun _ z _ _ hab => stepVal_mono hle z hab

/-- What `edgeLegs` evaluates to. -/
theorem evv_edgeLegs {lo up : Fin 2} (hle : lo ≤ up)
    (bd : ∀ m, val (p.app _ m) ≤ lo)
    (x e : (Δ[1] : SSet.{u}) _⦋0⦌) (m : seqIndex.{u} _⦋0⦌) :
    evv e (evv m ((edgeLegs p hle bd).app _ x)) =
      pt (if val e = 0 then val (p.app _ m) else stepVal lo up x) := by
  have inner := congrArg (evv e) (evv_curry (curry (edgeLegsU p hle bd)) m x)
  exact (inner.trans (evv_curry (edgeLegsU p hle bd) e (m, x))).trans (toInterval_app _ _ _ _)

/-- `stepVal` takes its first value at the vertex `0`. -/
private theorem stepVal_zero (lo up : Fin 2) : stepVal.{u} lo up (pt 0) = lo :=
  if_pos (val_pt.{u} 0)

/-- `stepVal` takes its second value at the vertex `1`. -/
private theorem stepVal_one (lo up : Fin 2) : stepVal.{u} lo up (pt 1) = up :=
  if_neg (by
    intro h10
    rw [val_pt.{u}] at h10
    exact absurd h10 (by decide))

/-- `edgeLegs` at a vertex `x` agrees with the legs of any cocone having the matching
apex. -/
theorem edgeLegs_app {lo up : Fin 2} (hle : lo ≤ up)
    (bd : ∀ m, val (p.app _ m) ≤ lo)
    (x : (Δ[1] : SSet.{u}) _⦋0⦌) (c : (coconeSpace p) _⦋0⦌)
    (hc : coconeApex c = pt (stepVal lo up x)) :
    (edgeLegs p hle bd).app _ x = coconeLegs c := by
  refine seq_vertex_ext (fun m e => ?_)
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  rw [evv_edgeLegs]
  fin_cases j
  · exact (pt_val _).trans (coconeLegs_zero p c m).symm
  · exact ((coconeLegs_one p c m).trans hc).symm

/-- When the apex of `s` lies below that of `t` and above the diagram, the edge of cocones
joining `s` to `t`. -/
noncomputable def coconeEdge
    (s t : (coconeSpace p) _⦋0⦌) (hst : val (coconeApex s) ≤ val (coconeApex t))
    (bd : ∀ m, val (p.app _ m) ≤ val (coconeApex s)) :
    (Δ[1] : SSet.{u}) ⟶ coconeSpace p :=
  pullback.lift (edgeLegs p hst bd) (edgeApex hst) <| by
    refine vertexDetermined_tensor
      (S := Seq₀.{u}) (T := Seq₀.{u})
      vertexDetermined_seq₀ vertexDetermined_seq₀ _ _ (fun x => ?_)
    -- over each end of the interval sits one of the two given cocones
    have over : ∃ r : (coconeSpace p) _⦋0⦌,
        coconeApex r = pt (stepVal (val (coconeApex s)) (val (coconeApex t)) x) := by
      rcases stdSimplex.obj₀Equiv.symm.surjective x with ⟨j, rfl⟩
      fin_cases j
      · exact ⟨s, (pt_val _).symm.trans (congrArg pt (stepVal_zero _ _).symm)⟩
      · exact ⟨t, (pt_val _).symm.trans (congrArg pt (stepVal_one _ _).symm)⟩
    obtain ⟨r, hr⟩ := over
    have legs_eq := edgeLegs_app p hst bd x r hr
    have apex_eq : (edgeApex hst).app _ x = coconeApex r :=
      (toInterval_app _ _ _ _).trans hr.symm
    exact (congrArg
        (fun E => (lift
          ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 0))
          ((ihom seqIndex.{u}).map ((Δ[1] : SSet.{u}).evVertex 1))).app _ E)
        legs_eq).trans
      ((cocone_condition p r).trans (congrArg
        (fun y => (lift (const (diagramVertex (p ≫ (Δ[1] : SSet.{u}).toEHomStdSimplexZero)))
          (curry (snd seqIndex.{u} Δ[1] ≫
            (Δ[1] : SSet.{u}).toEHomStdSimplexZero))).app _ y)
        apex_eq.symm))

/-- The source of `coconeEdge` is the first cocone. -/
theorem coconeEdge_zero
    (s t : (coconeSpace p) _⦋0⦌) (hst : val (coconeApex s) ≤ val (coconeApex t))
    (bd : ∀ m, val (p.app _ m) ≤ val (coconeApex s)) :
    (coconeEdge p s t hst bd).app _ (pt 0) = s := by
  have hs : coconeApex s =
      pt (stepVal (val (coconeApex s)) (val (coconeApex t)) (pt.{u} 0)) :=
    (pt_val _).symm.trans (congrArg pt (stepVal_zero _ _).symm)
  have apex_eq : (edgeApex hst).app _ (pt.{u} 0) = coconeApex s :=
    (toInterval_app _ _ _ _).trans hs.symm
  refine pullback_vertex_ext ?_ ?_
  · exact (congrArg
        (fun ψ : (Δ[1] : SSet.{u}) ⟶
            (ihom seqIndex.{u}).obj (sHom Δ[1] (Δ[1] : SSet.{u})) => ψ.app _ (pt 0))
        (pullback.lift_fst _ _ _)).trans (edgeLegs_app p hst bd (pt 0) s hs)
  · exact (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1] => ψ.app _ (pt 0))
      (pullback.lift_snd _ _ _)).trans apex_eq

/-- The target of `coconeEdge` is the second cocone. -/
theorem coconeEdge_one
    (s t : (coconeSpace p) _⦋0⦌) (hst : val (coconeApex s) ≤ val (coconeApex t))
    (bd : ∀ m, val (p.app _ m) ≤ val (coconeApex s)) :
    (coconeEdge p s t hst bd).app _ (pt 1) = t := by
  have ht : coconeApex t =
      pt (stepVal (val (coconeApex s)) (val (coconeApex t)) (pt.{u} 1)) :=
    (pt_val _).symm.trans (congrArg pt (stepVal_one _ _).symm)
  have apex_eq : (edgeApex hst).app _ (pt.{u} 1) = coconeApex t :=
    (toInterval_app _ _ _ _).trans ht.symm
  refine pullback_vertex_ext ?_ ?_
  · exact (congrArg
        (fun ψ : (Δ[1] : SSet.{u}) ⟶
            (ihom seqIndex.{u}).obj (sHom Δ[1] (Δ[1] : SSet.{u})) => ψ.app _ (pt 1))
        (pullback.lift_fst _ _ _)).trans (edgeLegs_app p hst bd (pt 1) t ht)
  · exact (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ Δ[1] => ψ.app _ (pt 1))
      (pullback.lift_snd _ _ _)).trans apex_eq

variable {p} in
/-- If the apex of a cocone is the supremum, every value of the diagram is below it. -/
theorem p_le_of_colim {w : (coconeSpace p) _⦋0⦌}
    (hw : coconeApex w = colim.app _ (diagramVertex p))
    (m : seqIndex.{u} _⦋0⦌) : val (p.app _ m) ≤ val (coconeApex w) := by
  rw [hw, colim_app, val_pt]
  exact (congrArg val (evv_diagramVertex p m)).symm.trans_le (le_sup _ m)

variable {p} in
/-- Cocones with apex the supremum are colimit cocones. Such a cocone has an edge to each cocone,
and since the quasi-category of cocones is vertex-determined, the mapping spaces out of it are
points. -/
theorem isColimitCocone_of_colim {w : (coconeSpace p) _⦋0⦌}
    (hw : coconeApex w = colim.app _ (diagramVertex p)) : IsColimitCocone w := by
  refine isHomInitial_of_edges (vertexDetermined_cocone p) fun t => ?_
  have hwt := apex_le_of_colim hw t
  have bd := p_le_of_colim hw
  exact ⟨coconeEdge p w t hwt bd, coconeEdge_zero p w t hwt bd, coconeEdge_one p w t hwt bd⟩

end Cocones

/-- Check: a sequence constantly equal to `j` has supremum `j`. -/
theorem sup_diagramVertex_const (j : Fin 2) :
    sup (diagramVertex (const (pt.{u} j) : seqIndex.{u} ⟶ Δ[1])) = j := by
  have value : ∀ m,
      val (evv m (diagramVertex (const (pt.{u} j) : seqIndex.{u} ⟶ Δ[1]))) = j := by
    intro m
    have at_m := (evv_diagramVertex (const (pt.{u} j) : seqIndex.{u} ⟶ Δ[1]) m).trans
      (const_app_zero _ m)
    exact (congrArg val at_m).trans (val_pt.{u} j)
  apply le_antisymm
  · exact sup_le _ _ fun m => (value m).le
  · exact le_trans (value (nerveEquiv.symm (ULift.up 0))).symm.le (le_sup _ _)

/-- Check: the constant sequence at `j` has colimit `j`, so the colimit functor takes both values
and is not constant. -/
theorem colim_diagramVertex_const (j : Fin 2) :
    colim.app _ (diagramVertex (const (pt.{u} j) : seqIndex.{u} ⟶ Δ[1])) = pt j := by
  rw [colim_app, sup_diagramVertex_const.{u} j]

end IntervalModel

/-- Non-degenerate witness, built by the library and not taken from the source: `Δ[1]` has a
sequential colimit functor. Here `Δ[1]` is the nerve of the two-element lattice `{0 < 1}`, which is
isomorphic to `nerve (ULift Bool)`, the first target named in (d) above. The functor `colim` takes
a sequence `F : N(ℤ≥0) ⟶ Δ[1]` to its supremum; the leg at `k` of the natural cocone is
`F k ⟶ sup F`; and each of these cocones is initial in the quasi-category of cocones, having an
edge to every cocone and points as mapping spaces out of it. The example is not degenerate: `Δ[1]`
is not terminal, and `colim` is not constant (`IntervalModel.colim_diagramVertex_const`). Carried
from the shared examples page
`QT.Witnesses.AlgebraicTopology.Quasicategory.Stable.Stabilization`. -/
noncomputable def seqColimFunctorFin2 :
    SequentialColimitFunctor (Δ[1] : SSet.{u}) :=
  { colim := IntervalModel.colim, cocone := IntervalModel.cocone,
    cocone_src := IntervalModel.cocone_src, cocone_tgt := IntervalModel.cocone_tgt,
    isColimit := fun _ _ hw _ => IntervalModel.isColimitCocone_of_colim hw }

noncomputable example :
    SequentialColimitFunctor (Δ[1] : SSet.{u}) :=
  seqColimFunctorFin2

end StabilizationSanity

end SSet

namespace SSet

namespace StabilizationSanity

open ThinSimplicialSets

/-- An initial vertex of a thin simplicial set is below all vertices: the mapping space to any
vertex is contractible, so it has a vertex, and that vertex is an edge. -/
theorem rel_of_isHomInitial {S : SSet.{u}} (H : Thin S) {x : S _⦋0⦌}
    (hx : IsHomInitial S x) (y : S _⦋0⦌) : H.R x y := by
  let D := expIhom Δ[1] S
  let ends : (ihom Δ[1]).obj S ⟶ S ⊗ S := lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app S)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app S)
  let corner : Δ[0] ⟶ S ⊗ S := lift (const x) (const y)
  obtain ⟨v⟩ : Nonempty ((pullback ends corner) _⦋0⦌) := nonempty_of_trivialFibrations (hx y)
  -- the edge given by `v` relates its two ends
  have related := ExpData.rel_ev D H ((pullback.fst ends corner).app _ v) (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at related
  -- and these ends are `x` and `y`
  have ends_app (γ : ((ihom Δ[1]).obj S) _⦋0⦌) :
      ends.app _ γ = pair (D.ev (stdSimplex.obj₀Equiv.symm 0) γ)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) γ) :=
    Prod.ext (lift_const_ev_app _ γ) (lift_const_ev_app _ γ)
  have corner_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : corner.app _ o = pair x y :=
    Prod.ext (const_app_zero (X := Δ[0]) x o) (const_app_zero (X := Δ[0]) y o)
  have square := pullback_cond_app ends corner v
  rw [ends_app, corner_app] at square
  have src := congrArg Prod.fst square
  change D.ev (stdSimplex.obj₀Equiv.symm 0) _ = x at src
  have tgt := congrArg Prod.snd square
  change D.ev (stdSimplex.obj₀Equiv.symm 1) _ = y at tgt
  rw [← src, ← tgt]
  exact related

/-- For diagrams in a thin simplicial set, the apex of a colimit cocone is below the apex of any
other cocone. -/
theorem rel_coconeApex_of_isColimitCocone {L S : SSet.{u}} {d : L ⟶ S} (H : Thin S)
    {w : (coconeSpace d) _⦋0⦌} (hw : IsColimitCocone w) (t : (coconeSpace d) _⦋0⦌) :
    H.R (coconeApex w) (coconeApex t) := by
  have hwt := rel_of_isHomInitial (thinCocone d H) hw t
  exact hwt.2

/-- The natural number `m`, as a vertex of `N(ℤ≥0)`. -/
abbrev seqVertex (m : ℕ) :
    seqIndex.{u} _⦋0⦌ :=
  nerveEquiv.symm (⟨m⟩ : ULift.{u} ℕ)

/-- The values of a sequence in `N(A)` at the vertices `0, 1, 2, …` of `N(ℤ≥0)` increase. -/
theorem seqValue_monotone {A : Type u} [Preorder A] (s : seqIndex.{u} ⟶ nerve A) :
    Monotone fun m : ℕ => nerveEquiv (s.app _ (seqVertex m)) := by
  intro a b hab
  have step : (thinNerve (ULift.{u} ℕ)).R (seqVertex a) (seqVertex b) := by
    change nerveEquiv (seqVertex.{u} a) ≤ nerveEquiv (seqVertex.{u} b)
    iterate 2 rw [Equiv.apply_symm_apply]
    exact ULift.up_le.2 hab
  -- push the edge `a ⟶ b` forward along `s`
  have pushed := (thinNerve A).rel_app (edgeMap (thinNerve (ULift.{u} ℕ)) step ≫ s)
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at pushed
  change nerveEquiv (s.app _ ((edgeMap _ step).app _ (stdSimplex.obj₀Equiv.symm 0))) ≤
    nerveEquiv (s.app _ ((edgeMap _ step).app _ (stdSimplex.obj₀Equiv.symm 1))) at pushed
  rw [edgeMap_zero, edgeMap_one] at pushed
  exact pushed

/-- An increasing sequence in a preorder `A` comes from a sequence `N(ℤ≥0) ⟶ N(A)`. -/
theorem exists_seq_of_monotone {A : Type u} [Preorder A] (g : ℕ →o A) :
    ∃ s : seqIndex.{u} ⟶ nerve A, ∀ m : seqIndex.{u} _⦋0⦌,
      nerveEquiv (s.app _ m) = g (nerveEquiv m).down := by
  refine ⟨(thinNerve A).lift (fun m => nerveEquiv.symm (g (nerveEquiv m).down)) fun e => ?_,
    fun m => ?_⟩
  · change nerveEquiv (nerveEquiv.symm _) ≤ nerveEquiv (nerveEquiv.symm _)
    iterate 2 rw [Equiv.apply_symm_apply]
    exact g.monotone (ULift.down_le.2 ((thinNerve (ULift.{u} ℕ)).rel e))
  · exact (congrArg nerveEquiv ((thinNerve A).lift_app _ _ m)).trans
      (Equiv.apply_symm_apply _ _)

/-- Cocones under a sequence in `N(A)` correspond to upper bounds of its values: the apex of a
cocone is above all the values, and each upper bound occurs as an apex. -/
theorem exists_coconeApex_eq_iff {A : Type u} [Preorder A]
    (s : seqIndex.{u} ⟶ nerve A) (b : A) :
    (∃ w : (coconeSpace s) _⦋0⦌, nerveEquiv (coconeApex w) = b) ↔
      ∀ m : seqIndex.{u} _⦋0⦌, nerveEquiv (s.app _ m) ≤ b := by
  refine ⟨?_, fun bd => ?_⟩
  · rintro ⟨w, rfl⟩ m
    exact rel_coconeApex (thinNerve A) w m
  · have below : ∀ m : seqIndex.{u} _⦋0⦌,
        (thinNerve A).R (s.app _ m) (nerveEquiv.symm b) := by
      intro m
      change nerveEquiv (s.app _ m) ≤ nerveEquiv (nerveEquiv.symm b)
      rw [Equiv.apply_symm_apply]
      exact bd m
    exact ⟨mkCocone s (thinNerve A) (nerveEquiv.symm b) below,
      (congrArg nerveEquiv (coconeApex_mkCocone s (thinNerve A) _ _)).trans
        (Equiv.apply_symm_apply _ _)⟩

/-- The colimit cocones under a sequence in `N(A)` are those whose apex is a least upper bound of
the values of the sequence. -/
theorem isColimitCocone_nerve_iff {A : Type u} [Preorder A]
    (s : seqIndex.{u} ⟶ nerve A) (w : (coconeSpace s) _⦋0⦌) :
    IsColimitCocone w ↔
      IsLUB (Set.range fun m : seqIndex.{u} _⦋0⦌ => nerveEquiv (s.app _ m))
        (nerveEquiv (coconeApex w)) := by
  refine ⟨fun hw => ⟨?_, fun b hb => ?_⟩, fun least => ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact rel_coconeApex (thinNerve A) w m
  · obtain ⟨t, rfl⟩ := (exists_coconeApex_eq_iff s b).2 fun m => hb ⟨m, rfl⟩
    exact rel_coconeApex_of_isColimitCocone (thinNerve A) hw t
  · refine isColimitCocone_of_thin s (thinNerve A) w fun t => least.2 ?_
    rintro _ ⟨m, rfl⟩
    exact rel_coconeApex (thinNerve A) t m

/-- Sequential colimits in nerves of preorders: `N(A)` admits them if and only if each increasing
sequence in `A` has a least upper bound. -/
theorem hasSequentialColimits_nerve_iff (A : Type u) [Preorder A] :
    HasSequentialColimits (nerve A) ↔ ∀ g : ℕ →o A, ∃ b, IsLUB (Set.range g) b := by
  -- a sequence in `N(A)` and its underlying function on `ℕ` have the same values
  have same_range (s : seqIndex.{u} ⟶ nerve A) (g : ℕ → A)
      (hg : ∀ m : seqIndex.{u} _⦋0⦌, nerveEquiv (s.app _ m) = g (nerveEquiv m).down) :
      (Set.range fun m : seqIndex.{u} _⦋0⦌ => nerveEquiv (s.app _ m)) = Set.range g := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨m, rfl⟩
      exact ⟨_, (hg m).symm⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨seqVertex i, (hg _).trans
        (congrArg (fun z : ULift.{u} ℕ => g z.down) (Equiv.apply_symm_apply nerveEquiv _))⟩
  refine ⟨fun colimits g => ?_, fun bounds s => ?_⟩
  · obtain ⟨s, hs⟩ := exists_seq_of_monotone g
    obtain ⟨w, hw⟩ := colimits s
    refine ⟨nerveEquiv (coconeApex w), ?_⟩
    rw [← same_range s g hs]
    exact (isColimitCocone_nerve_iff s w).1 hw
  · obtain ⟨b, hb⟩ := bounds ⟨_, seqValue_monotone s⟩
    change IsLUB (Set.range fun i => nerveEquiv (s.app _ (seqVertex i))) b at hb
    have ranges := same_range s (fun i => nerveEquiv (s.app _ (seqVertex i))) fun m => by
      have hm : m = seqVertex (nerveEquiv m).down := (Equiv.symm_apply_apply nerveEquiv m).symm
      exact congrArg (fun z : seqIndex.{u} _⦋0⦌ => nerveEquiv (s.app _ z)) hm
    rw [← ranges] at hb
    obtain ⟨w, rfl⟩ := (exists_coconeApex_eq_iff s b).2 fun m => hb.1 ⟨m, rfl⟩
    exact ⟨w, (isColimitCocone_nerve_iff s w).2 hb⟩

/-- Instance: for a complete lattice the nerve admits sequential colimits, given by suprema. -/
theorem hasSequentialColimits_nerve_of_completeLattice (A : Type u) [CompleteLattice A] :
    HasSequentialColimits (nerve A) := by
  refine (hasSequentialColimits_nerve_iff A).2 fun g => ?_
  exact ⟨sSup (Set.range g), isLUB_sSup _⟩

/-- Instance: in `N(ℤ≥0 ∪ {∞})` all sequential colimits exist. The sequence `0 → 1 → 2 → ⋯` has
the vertex `∞` as its colimit, a value not taken at any finite stage. -/
theorem hasSequentialColimits_nerve_enat : HasSequentialColimits (nerve ℕ∞) ∧
    ∃ s : seqIndex.{0} ⟶ nerve ℕ∞,
      (∀ m : seqIndex.{0} _⦋0⦌, nerveEquiv (s.app _ m) = ((nerveEquiv m).down : ℕ∞)) ∧
      (∃ w : (coconeSpace s) _⦋0⦌, IsColimitCocone w) ∧
      ∀ w : (coconeSpace s) _⦋0⦌, IsColimitCocone w → nerveEquiv (coconeApex w) = ⊤ := by
  have complete : HasSequentialColimits (nerve ℕ∞) :=
    hasSequentialColimits_nerve_of_completeLattice ℕ∞
  obtain ⟨s, hs⟩ := exists_seq_of_monotone (A := ℕ∞)
    ⟨fun i => (i : ℕ∞), fun _ _ hij => Nat.cast_le.2 hij⟩
  refine ⟨complete, s, hs, complete s, fun w _ => ENat.eq_top_iff_forall_ge.2 fun i => ?_⟩
  -- the apex of any cocone already bounds every stage
  have bound : nerveEquiv (s.app _ (seqVertex.{0} i)) ≤ nerveEquiv (coconeApex w) :=
    rel_coconeApex (thinNerve ℕ∞) w (seqVertex.{0} i)
  rwa [hs, Equiv.apply_symm_apply] at bound

/-- Non-instance, by the same characterisation: `N(ℤ≥0)` lacks sequential colimits, since nothing
in it bounds the sequence `0 → 1 → 2 → ⋯` from above. -/
theorem not_hasSequentialColimits_nerve_nat : ¬ HasSequentialColimits (nerve ℕ) := by
  intro colimits
  obtain ⟨top, htop⟩ := (hasSequentialColimits_nerve_iff ℕ).1 colimits OrderHom.id
  have above : top + 1 ≤ top := htop.1 ⟨top + 1, rfl⟩
  exact Nat.not_succ_le_self top above

end StabilizationSanity

end SSet

namespace SSet

namespace StabilizationSanity

open Opposite

variable {Y : SSet.{u}}

/-! ### Subcomplexes spanned by vertices -/

/-- Membership in the full subcomplex on `V` is tested on vertices: a simplex belongs to it if and
only if `V` holds at all of its vertices. -/
theorem mem_fullSubcomplex_iff (V : Y _⦋0⦌ → Prop) {m : ℕ} (τ : Y _⦋m⦌) :
    τ ∈ (Y.fullSubcomplex V).obj (op ⦋m⦌) ↔
      ∀ j : Fin (m + 1), V (Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op τ) := by
  refine ⟨fun hτ j => hτ _, ?_⟩
  intro hτ g
  rw [SimplexCategory.eq_const_of_zero g]
  exact hτ _

/-- Among the subcomplexes whose vertices all satisfy `V`, the full subcomplex on `V` is the
largest. -/
theorem le_fullSubcomplex_iff (B : Y.Subcomplex) (V : Y _⦋0⦌ → Prop) :
    B ≤ Y.fullSubcomplex V ↔ ∀ y ∈ B.obj (op ⦋0⦌), V y := by
  constructor
  · intro hB y hy
    exact (mem_fullSubcomplex_zero V y).1 (hB _ hy)
  · intro hB m τ hτ g
    exact hB _ (B.map g.op hτ)

/-- The image of a map is contained in the full subcomplex on `V` if and only if `V` holds at the
image of each vertex. -/
theorem range_le_fullSubcomplex_iff {L : SSet.{u}} (g : L ⟶ Y) (V : Y _⦋0⦌ → Prop) :
    Subcomplex.range g ≤ Y.fullSubcomplex V ↔ ∀ l : L _⦋0⦌, V (g.app _ l) := by
  rw [le_fullSubcomplex_iff]
  refine ⟨fun hV l => hV _ ⟨l, rfl⟩, ?_⟩
  rintro hV _ ⟨l, rfl⟩
  exact hV l

/-- Allowing every vertex gives back all of `Y`. -/
theorem fullSubcomplex_true : Y.fullSubcomplex (fun _ => True) = ⊤ :=
  eq_top_iff.2 ((le_fullSubcomplex_iff _ _).2 fun _ _ => trivial)

/-- Allowing no vertex leaves no simplex at all. -/
theorem fullSubcomplex_false : Y.fullSubcomplex (fun _ => False) = ⊥ := by
  refine eq_bot_iff.2 fun m τ hτ => ?_
  exact False.elim (hτ (SimplexCategory.const ⦋0⦌ m.unop 0))

/-- The full subcomplex grows with the set of vertices spanning it. -/
theorem fullSubcomplex_mono {V W : Y _⦋0⦌ → Prop} (hVW : ∀ y, V y → W y) :
    Y.fullSubcomplex V ≤ Y.fullSubcomplex W :=
  (le_fullSubcomplex_iff _ _).2 fun y hy => hVW y ((mem_fullSubcomplex_zero V y).1 hy)

/-- Comparison with `InfinityCat.fullSubcomplex`, which takes a set of vertices and defines the
same simplicial subset. -/
theorem fullSubcomplex_eq_infinityCat (V : Y _⦋0⦌ → Prop) :
    Y.fullSubcomplex V = InfinityCat.fullSubcomplex Y {y | V y} :=
  rfl

/-- Example: the full subcomplex of `Δ[1]` on the vertex `0` does not contain the edge `0 → 1`,
because that edge ends at `1`. -/
theorem edge_notMem_fullSubcomplex : yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) ∉
    ((Δ[1] : SSet.{u}).fullSubcomplex
      (fun z => z = stdSimplex.obj₀Equiv.symm 0)).obj (op ⦋1⦌) := by
  intro hmem
  have htgt := congrArg stdSimplex.obj₀Equiv (hmem (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
  rw [Equiv.apply_symm_apply] at htgt
  exact absurd htgt (by decide)

/-- Example: in `Δ[1]` the vertex `0` spans only a point, namely the image of the map picking out
that vertex; neither the edge `0 → 1` nor any of its degeneracies belongs to it. -/
theorem fullSubcomplex_eq_range_vertexMap : (Δ[1] : SSet.{u}).fullSubcomplex
    (fun z => z = stdSimplex.obj₀Equiv.symm 0) = Subcomplex.range (vertexMap.{u} 0) := by
  have hge : Subcomplex.range (vertexMap.{u} 0) ≤ (Δ[1] : SSet.{u}).fullSubcomplex
      (fun z => z = stdSimplex.obj₀Equiv.symm 0) := by
    refine (range_le_fullSubcomplex_iff _ _).2 fun l => ?_
    have hl := (stdSimplex.obj₀Equiv l).isLt
    have hid := (stdSimplex.obj₀Equiv (yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))).isLt
    have only : l = yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    subst only
    simp only [yonedaEquiv_symm_app_id, vertexMap]
  refine le_antisymm ?_ hge
  intro m τ hτ
  induction m using Opposite.rec with | op m => ?_
  refine ⟨(stdSimplex.isTerminalObj₀.from (Δ[m.len] : SSet.{u})).app _
    (yonedaEquiv (𝟙 _)), stdSimplex.ext _ _ fun i => ?_⟩
  have hi := congrArg stdSimplex.obj₀Equiv (hτ (SimplexCategory.const ⦋0⦌ m i))
  rw [Equiv.apply_symm_apply] at hi
  exact hi.symm ▸ rfl

/-! ### Vertices of `Fun(A, B)` as functors -/

/-- Passing from a vertex of `Fun(A, B)` to its functor and back returns the vertex. -/
theorem diagramVertex_homOfVertex {A B : SSet.{u}} (t : ((ihom A).obj B) _⦋0⦌) :
    diagramVertex (homOfVertex t) = t := by
  have hid : fst A Δ[0] ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) = 𝟙 (A ⊗ Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [diagramVertex, homOfVertex, reassoc_of% hid, curry_uncurry, Equiv.apply_symm_apply]

/-- Taking the functor of a vertex is a bijection from the vertices of `Fun(A, B)` to the maps
`A ⟶ B`. -/
theorem homOfVertex_bijective (A B : SSet.{u}) : Function.Bijective
    (homOfVertex : ((ihom A).obj B) _⦋0⦌ → (A ⟶ B)) :=
  Function.bijective_iff_has_inverse.2
    ⟨diagramVertex, fun t => diagramVertex_homOfVertex t, fun f => homOfVertex_diagramVertex f⟩

/-- On objects, the functor of a vertex `t` of `Fun(A, B)` is given by evaluation: its value at
`a` is the image of `t` under the evaluation map at `a`. -/
theorem homOfVertex_app_zero {A B : SSet.{u}} (t : ((ihom A).obj B) _⦋0⦌) (a : A _⦋0⦌) :
    (homOfVertex t).app _ a = (evalAt B a).app _ t := by
  -- both sides evaluate the same point of `A ⊗ Fun(A, B)`
  have hleft : yonedaEquiv.symm a ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      A ◁ yonedaEquiv.symm t = lift (yonedaEquiv.symm a) (yonedaEquiv.symm t) := by
    have collapse : yonedaEquiv.symm a ≫ stdSimplex.isTerminalObj₀.from A = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, lift_snd, ← Category.assoc, collapse, Category.id_comp]
  have hright : yonedaEquiv.symm t ≫ lift (const a) (𝟙 _) =
      lift (yonedaEquiv.symm a) (yonedaEquiv.symm t) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc]
      iterate 2 rw [lift_fst]
      rw [comp_const, yonedaEquiv_symm_zero]
    · simp
  have hmaps : yonedaEquiv.symm a ≫ homOfVertex t = yonedaEquiv.symm t ≫ evalAt B a := by
    rw [homOfVertex, evalAt, uncurry_eq]
    iterate 3 rw [← Category.assoc]
    rw [Category.assoc _ _ (A ◁ _), hleft, hright]
  have hvert := congrArg yonedaEquiv hmaps
  rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at hvert

/-- Naturality in the target: pushing a vertex of `Fun(A, B)` forward along `g : B ⟶ E`
composes its functor with `g`. -/
theorem homOfVertex_map {A B E : SSet.{u}} (t : ((ihom A).obj B) _⦋0⦌) (g : B ⟶ E) :
    homOfVertex (((ihom A).map g).app _ t) = homOfVertex t ≫ g := by
  have ht := diagramVertex_map (homOfVertex t) g
  rw [diagramVertex_homOfVertex] at ht
  exact (congrArg homOfVertex ht).trans (homOfVertex_diagramVertex _)

/-- Comparison with Mathlib: simplicial sets form a simplicial category, and Mathlib identifies
the maps `A ⟶ B` with the vertices of its mapping object. Under that bijection a vertex of
`Fun(A, B)` corresponds to its functor. -/
theorem homOfVertex_eq_homEquiv'_symm {A B : SSet.{u}} (t : ((ihom A).obj B) _⦋0⦌) :
    homOfVertex t = (SimplicialCategory.homEquiv' A B).symm t :=
  rfl

/-! ### The full subcategory `Fun^0(A, B)` -/

/-- Fullness of `Fun^0(A, B)` in `Fun(A, B)`: a simplex belongs to it if and only if, at each of
its vertices, the corresponding functor takes initial objects to final ones. -/
theorem mem_funInitialToTerminal_iff {A B : SSet.{u}} {m : ℕ} (τ : ((ihom A).obj B) _⦋m⦌) :
    τ ∈ (funInitialToTerminal A B).obj (op ⦋m⦌) ↔
      ∀ j : Fin (m + 1), MapsInitialToTerminal
        (homOfVertex (((ihom A).obj B).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op τ)) :=
  mem_fullSubcomplex_iff _ τ

/-- An element of a preorder is an initial object of the nerve if and only if it is a least
element. -/
theorem isHomInitial_nerve_iff {A : Type u} [Preorder A] (x : A) :
    IsHomInitial (nerve A) (nerveEquiv.symm x) ↔ ∀ y : A, x ≤ y := by
  refine ⟨fun hx y => (trivialFibrations_toUnit_homSpace_nerve_iff x y).1 (hx _), ?_⟩
  intro least v
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective v
  exact (trivialFibrations_toUnit_homSpace_nerve_iff x y).2 (least y)

/-- An element of a preorder is a final object of the nerve if and only if it is a greatest
element. -/
theorem isHomTerminal_nerve_iff {A : Type u} [Preorder A] (x : A) :
    IsHomTerminal (nerve A) (nerveEquiv.symm x) ↔ ∀ y : A, y ≤ x := by
  refine ⟨fun hx y => (trivialFibrations_toUnit_homSpace_nerve_iff y x).1 (hx _), ?_⟩
  intro greatest v
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective v
  exact (trivialFibrations_toUnit_homSpace_nerve_iff y x).2 (greatest y)

/-- The objects of `Fun^0` between nerves of preorders are the functors whose value at any least
element is a greatest element. -/
theorem mapsInitialToTerminal_nerve_iff {A B : Type u} [Preorder A] [Preorder B]
    (f : nerve A ⟶ nerve B) :
    MapsInitialToTerminal f ↔
      ∀ x : A, (∀ y, x ≤ y) → ∀ z : B, z ≤ nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm x)) := by
  constructor
  · intro hf x least
    have final := hf _ ((isHomInitial_nerve_iff x).2 least)
    rw [← nerveEquiv.symm_apply_apply (f.app (op ⦋0⦌) (nerveEquiv.symm x))] at final
    exact (isHomTerminal_nerve_iff _).1 final
  · intro hf v hv
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
    have least := (isHomInitial_nerve_iff x).1 hv
    rw [← nerveEquiv.symm_apply_apply (f.app (op ⦋0⦌) (nerveEquiv.symm x))]
    exact (isHomTerminal_nerve_iff _).2 (hf x least)

/-- Example: the constant endofunctor of `N(0 < 1)` with value `1` belongs to `Fun^0`, as the
initial object `0` goes to the final object `1`. -/
theorem const_mem_funInitialToTerminal : diagramVertex
    (const (nerveEquiv.symm (1 : Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2)) ∈
      (funInitialToTerminal (nerve (Fin 2)) (nerve (Fin 2))).obj
        (op ⦋0⦌) := by
  rw [diagramVertex_mem_funInitialToTerminal]
  rw [mapsInitialToTerminal_nerve_iff]
  intro i _ j
  have hval : nerveEquiv ((const (nerveEquiv.symm (1 : Fin 2)) :
      nerve (Fin 2) ⟶ nerve (Fin 2)).app (op ⦋0⦌) (nerveEquiv.symm i)) = 1 :=
    (congrArg nerveEquiv (const_app_vertex _ _)).trans
      (Equiv.apply_symm_apply _ _)
  exact (Fin.le_last j).trans_eq hval.symm

/-- Non-example: the identity of `N(0 < 1)` does not belong to `Fun^0`, as it fixes the initial
object `0`, and `0` is not final. -/
theorem id_notMem_funInitialToTerminal : diagramVertex (𝟙 (nerve (Fin 2))) ∉
    (funInitialToTerminal (nerve (Fin 2)) (nerve (Fin 2))).obj
      (op ⦋0⦌) := by
  rw [diagramVertex_mem_funInitialToTerminal]
  rw [mapsInitialToTerminal_nerve_iff]
  intro hid
  have hval : nerveEquiv ((𝟙 (nerve (Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2)).app
      (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2))) = 0 := Equiv.apply_symm_apply _ _
  have hle := (hid 0 (fun j => Fin.zero_le j) 1).trans_eq hval
  exact absurd hle (by decide)

/-- Beyond the setting of the source: if `A` has no initial object, the condition is vacuous and
`Fun^0(A, B)` is all of `Fun(A, B)`. -/
theorem funInitialToTerminal_eq_top {A B : SSet.{u}}
    (hA : ∀ a : A _⦋0⦌, ¬ IsHomInitial A a) : funInitialToTerminal A B = ⊤ :=
  eq_top_iff.2 ((le_fullSubcomplex_iff _ _).2 fun _ _ a ha => (hA a ha).elim)

end StabilizationSanity

end SSet
