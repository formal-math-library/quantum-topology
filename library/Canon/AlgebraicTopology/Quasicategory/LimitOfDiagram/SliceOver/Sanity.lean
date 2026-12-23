import Canon.AlgebraicTopology.Quasicategory.Limit
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.SliceOver
import Canon.InfinityFoundations.MappingSpace.Sanity
import Canon.Lemmas.ComparisonTheorems.LimitOfDiagram.FinalVertex
import Canon.Lemmas.FurtherTheory.InfinityCat.CofinalAnodyne
import Canon.Lemmas.FoundationalLemmas.Cofinal.WeakEquivalence
import Canon.Lemmas.InfinityCat.CofinalStdSimplex
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Lemmas.Quasicategory.LeftExactCone
import Canon.Lemmas.Quasicategory.OverUnder
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.NerveZeroVertex
import Canon.Published2.InfinityCat.RightMappingSpaceMap
import Canon.Published2.InfinityCat.SliceOpposite.Sanity

/-!
# Tests for the slice over a diagram and final objects

* An object of an ∞-category is final exactly when every sphere with that last vertex has a filler,
  and exactly when all mapping spaces into it are contractible.  In the nerve of a category the
  final objects are the terminal objects.  The final object of a simplex is its last vertex.  The
  end of the path `0 ⟶ 1 ⟶ 2`, which is no ∞-category, is final.
* The objects of the slice `A/F` are the pairs of an object `a` of `A` and a natural transformation
  from the constant diagram at `a` to `F`.
* The slice `A/F` is `SSet.diagramSlice F`, the slice that the library builds from simplices with a
  last vertex.  Its projection to an ∞-category `A` is a right fibration, so `A/F` is an ∞-category.
* If `F` is empty, `A/F` is `A`; if `F` is a single object `x`, it is the slice over `x`.
* For a diagram in the nerve of a preorder, the final objects of `A/F` are the cones whose apex is a
  greatest lower bound of the values.
-/

namespace ComparisonTheorems.LimitOfDiagram

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite InfinityFoundations.MappingSpaceSanity

variable {I A C : SSet.{u}} {F : I ⟶ A}

/-! ### Final objects -/

/-- An object `x` is final exactly when the map `Δ⁰ ⟶ C` at `x` is final, in the form that
restriction to `x` is a homotopy equivalence on the sections of every right fibration. -/
theorem isFinalObject_iff_isCofinal (x : C _⦋0⦌) :
    IsFinalObject x ↔ InfinityCat.IsCofinal (SSet.const x : Δ[0] ⟶ C) :=
  have : Mono (SSet.const x : Δ[0] ⟶ C) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  (FurtherTheory.isCofinal_iff_rightAnodyne _).symm

/-- An object `x` of an ∞-category is final exactly when every sphere `∂Δ[n] ⟶ C`, `n ≥ 1`, with
last vertex `x` has a filler. -/
theorem isFinalObject_iff_boundary [SSet.Quasicategory C] (x : C _⦋0⦌) :
    IsFinalObject x ↔ ∀ (n : ℕ) (s : (∂Δ[n + 1] : SSet.{u}) ⟶ C),
      s.app _ (InfinityCat.boundaryVertex n (Fin.last (n + 1))) = x →
        ∃ t : Δ[n + 1] ⟶ C, ∂Δ[n + 1].ι ≫ t = s :=
  rightAnodyne_const_iff_isStronglyFinal x

/-- An object of an ∞-category is final exactly when all mapping spaces into it are contractible. -/
theorem isFinalObject_iff_isHomTerminal [SSet.Quasicategory C] (x : C _⦋0⦌) :
    IsFinalObject x ↔ SSet.IsHomTerminal C x :=
  (rightAnodyne_const_iff_isStronglyFinal x).trans
    (InfinityCat.isStronglyFinal_iff_isHomTerminal x)

/-- In the nerve of a category the final objects are the terminal objects. -/
theorem isFinalObject_nerve_iff {D : Type u} [Category.{v} D] (d : D) :
    IsFinalObject (C := nerve D) (nerveEquiv.symm d) ↔ Nonempty (IsTerminal d) :=
  (isFinalObject_iff_isHomTerminal _).trans (SSet.isHomTerminal_nerve_iff_isTerminal d)

/-- A map `f` out of a simplicial set with a final object `x` is final exactly when `f x` is a final
object. -/
theorem IsFinalObject.isCofinal_iff {x : C _⦋0⦌} (hx : IsFinalObject x) (f : C ⟶ A) :
    InfinityCat.IsCofinal f ↔ IsFinalObject (f.app _ x) := by
  rw [isFinalObject_iff_isCofinal, ← SSet.const_comp]
  exact (FoundationalLemmas.Cofinal.isCofinal_comp_iff ((isFinalObject_iff_isCofinal x).1 hx) f).symm

/-- A simplicial set with a final object is weakly contractible: the inclusion of the object is a
weak homotopy equivalence. -/
theorem IsFinalObject.isWeakEquivalence {x : C _⦋0⦌} (hx : IsFinalObject x) :
    HigherCat.IsWeakEquivalence (SSet.const x : Δ[0] ⟶ C) :=
  FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal ((isFinalObject_iff_isCofinal x).1 hx)

/-- The last vertex is the only final object of a standard simplex. -/
theorem isFinalObject_stdSimplex_iff {n : ℕ} (i : Fin (n + 1)) :
    IsFinalObject (C := (Δ[n] : SSet.{u})) (SSet.stdSimplex.obj₀Equiv.symm i) ↔ i = Fin.last n := by
  have h : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ (Δ[n] : SSet.{u})) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) :=
    SSet.yonedaEquiv.injective rfl
  rw [isFinalObject_iff_isCofinal, h]
  exact InfinityCat.isCofinal_stdSimplex_map_iff _

/-- A simplicial set that is not an ∞-category can have a final object: in the path `0 ⟶ 1 ⟶ 2`,
the horn `Λ[2, 1]`, the end `2` is final, and the vertices `0` and `1` are not. -/
theorem isFinalObject_horn_iff (i : Fin 3) :
    IsFinalObject (C := (Λ[2, 1] : SSet.{u})) (SSet.horn.const 0 1 i (op ⦋0⦌)) ↔ i = 2 := by
  constructor
  · intro h
    have h₁ : InfinityCat.IsCofinal (Λ[2, 1].ι : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2]) :=
      FurtherTheory.isCofinal_of_rightAnodyne fun X T q hq => ⟨fun {f g} sq =>
        let ⟨l, hl, hl'⟩ := hq 1 1 (by decide) f g sq.w
        ⟨⟨⟨l, hl, hl'⟩⟩⟩⟩
    exact (isFinalObject_stdSimplex_iff i).1 ((h.isCofinal_iff _).1 h₁)
  · rintro rfl
    have h₀ : InfinityCat.IsCofinal (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
      (InfinityCat.isCofinal_stdSimplex_map_iff _).2 rfl
    have h₁ : InfinityCat.IsCofinal (SSet.horn₂₁.ι₁₂ : Δ[1] ⟶ (Λ[2, 1] : SSet.{u})) :=
      FurtherTheory.isCofinal_of_rightAnodyne fun X T q hq =>
        haveI := FurtherTheory.rightAnodyne_of_isCofinal h₀ q hq
        SSet.horn₂₁.isPushout.flip.hasLiftingProperty q
    exact (((isFinalObject_stdSimplex_iff 1).2 rfl).isCofinal_iff _).1 h₁

/-- In a simplicial set that is not an ∞-category the condition on spheres is stronger than being
final: the end `2` of the path `0 ⟶ 1 ⟶ 2` is final, and no edge of it goes from `0` to `2`. -/
theorem exists_isFinalObject_and_not_extension :
    ∃ σ : (∂Δ[1] : SSet.{u}) ⟶ (Λ[2, 1] : SSet.{u}),
      IsFinalObject (σ.app _ (InfinityCat.boundaryVertex 0 1)) ∧
        ¬ ∃ τ : Δ[1] ⟶ (Λ[2, 1] : SSet.{u}), ∂Δ[1].ι ≫ τ = σ := by
  obtain ⟨σ, h₀, h₂⟩ := InfinityCat.exists_boundary_one (X := (Λ[2, 1] : SSet.{u}))
    (SSet.horn.const 0 1 0 (op ⦋0⦌)) (SSet.horn.const 0 1 2 (op ⦋0⦌))
  refine ⟨σ, h₂ ▸ (isFinalObject_horn_iff 2).2 rfl, fun h => ?_⟩
  obtain ⟨e⟩ := (InfinityCat.boundary_one_extension_iff σ).1 h
  refine (SSet.mem_horn_iff _ _).1 e.edge.2 (Set.eq_univ_iff_forall.2 fun j => ?_)
  fin_cases j
  · exact Or.inl ⟨0, congrArg (fun s => SSet.stdSimplex.obj₀Equiv s.1) (e.src_eq.trans h₀)⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨1, congrArg (fun s => SSet.stdSimplex.obj₀Equiv s.1) (e.tgt_eq.trans h₂)⟩

/-! ### The slice over a diagram -/

/-- The constant diagram at an object is the constant map as a diagram. -/
theorem constDiagram_app (a : A _⦋0⦌) :
    (SSet.constDiagram I A).app _ a = SSet.diagramVertex (SSet.const a) := by
  have e : (SSet.constDiagram I A).app _ a =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ SSet.constDiagram I A) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [e, SSet.constDiagram, ← curry_natural_left, whiskerLeft_snd, SSet.yonedaEquiv_symm_zero]
  rfl

/-- The cones over `F` are the pairs of an object `a` of `A` and a natural transformation from the
constant diagram at `a` to `F`. -/
theorem existsUnique_cone (a : A _⦋0⦌) (e : ((ihom I).obj A) _⦋1⦌)
    (h₁ : ((ihom I).obj A).δ 1 e = (SSet.constDiagram I A).app _ a)
    (h₀ : ((ihom I).obj A).δ 0 e = SSet.diagramVertex F) :
    ∃! c : (sliceOverDiagram F) _⦋0⦌, (pullback.snd _ _ : sliceOverDiagram F ⟶ A).app _ c = a ∧
      InfinityFoundations.coneOver ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c) = e := by
  obtain ⟨s, hs⟩ := coneOver_surjective (y := SSet.diagramVertex F) (n := ⦋0⦌) e (by
    rw [inr'_over]
    refine Eq.trans ?_ h₀
    refine congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => ((ihom I).obj A).map f.op e) ?_
    ext i : 3
    fin_cases i
    rfl)
  have h : (Export.sliceOverVertexForget (SSet.diagramVertex F)).app _ s =
      (SSet.constDiagram I A).app _ a := by
    rw [InfinityFoundations.coneOver_base, inl'_over, ← h₁, hs]
    rfl
  obtain ⟨c, hc, ha⟩ := pullback_exists _ _ s a h
  refine ⟨c, ⟨ha, (congrArg InfinityFoundations.coneOver hc).trans hs⟩, fun c' ⟨ha', he'⟩ => ?_⟩
  exact pullback_ext (coneOver_injective _ _ (he'.trans ((congrArg _ hc).trans hs).symm))
    (ha'.trans ha.symm)

/-- The cones over `F` are also the pairs of an object `a` of `A` and a homotopy `I × Δ¹ ⟶ A` from
the constant map at `a` to `F`. -/
theorem existsUnique_cone_of_homotopy (a : A _⦋0⦌) (h : I ⊗ Δ[1] ⟶ A)
    (h₀ : SSet.ι₀ ≫ h = SSet.const a) (h₁ : SSet.ι₁ ≫ h = F) :
    ∃! c : (sliceOverDiagram F) _⦋0⦌, (pullback.snd _ _ : sliceOverDiagram F ⟶ A).app _ c = a ∧
      InfinityFoundations.coneOver ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c) =
        SSet.yonedaEquiv (curry h) := by
  have e₀ : I ◁ SSet.stdSimplex.δ (1 : Fin 2) = fst I Δ[0] ≫ SSet.ι₀ := by
    rw [SSet.stdSimplex.δ_one_eq_const]
    rfl
  have e₁ : I ◁ SSet.stdSimplex.δ (0 : Fin 2) = fst I Δ[0] ≫ SSet.ι₁ := by
    rw [SSet.stdSimplex.δ_zero_eq_const]
    rfl
  refine existsUnique_cone a _ ?_ ?_
  · rw [← InfinityCat.yonedaEquiv_δ_comp, ← curry_natural_left, e₀, Category.assoc, h₀,
      constDiagram_app]
    rfl
  · rw [← InfinityCat.yonedaEquiv_δ_comp, ← curry_natural_left, e₁, Category.assoc, h₁]
    rfl

/-! ### The slice as an ∞-category over `A` -/

/-- The slice over a vertex by joins is the one by simplices with that last vertex. -/
theorem exists_sliceOverVertex_iso (x : C _⦋0⦌) :
    ∃ e : SSet.sliceOverVertex x ≅ SSet.vertexSlice C x,
      e.hom ≫ SSet.vertexSlice.π C x = Export.sliceOverVertexForget x ∧
        ∀ s : (SSet.sliceOverVertex x) _⦋0⦌,
          (e.hom.app _ s).1 = InfinityFoundations.coneOver s := by
  have hθ {m n : SimplexCategory} (θ : m ⟶ n) : SSet.vertexSlice.coneHom θ =
      AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌) := by
    rw [tensorHomOf_eq_addTop]
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    induction i using Fin.lastCases with
    | last =>
      exact (SSet.vertexSlice.coneFun_last θ).trans
        (SimplexCategory.addTop_map_apply_last θ).symm
    | cast i =>
      exact (SSet.vertexSlice.coneFun_castSucc θ i).trans
        (SimplexCategory.addTop_map_apply_castSucc θ i).symm
  let f : SSet.sliceOverVertex x ⟶ SSet.vertexSlice C x :=
    { app n := ↾fun s => ⟨InfinityFoundations.coneOver s, by
        rw [← inr'_over]
        exact InfinityFoundations.coneOver_vertex s⟩
      naturality m n θ := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (by
        change InfinityFoundations.coneOver ((SSet.sliceOverVertex x).map θ s) =
          C.map (SSet.vertexSlice.coneHom θ.unop).op (InfinityFoundations.coneOver s)
        rw [hθ]
        rfl) }
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine ⟨fun s t h => coneOver_injective _ _ (congrArg Subtype.val h), fun σ => ?_⟩
    obtain ⟨s, hs⟩ := coneOver_surjective (y := x) (n := n.unop) σ.1 (by
      rw [inr'_over]
      exact σ.2)
    exact ⟨s, Subtype.ext hs⟩
  refine ⟨asIso f, ?_, fun s => rfl⟩
  ext n s
  refine Eq.trans ?_ (InfinityFoundations.coneOver_base s).symm
  rw [inl'_over]
  refine congrArg (fun g : n.unop ⟶ ⦋n.unop.len + 1⦌ =>
    C.map g.op (InfinityFoundations.coneOver s)) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  exact (Fin.succAbove_last_apply i).symm

/-- The slice over a diagram is the one of the library that is made of simplices with a last
vertex: the two are isomorphic over `A`, and on objects the isomorphism keeps the cone. -/
theorem exists_iso_diagramSlice (F : I ⟶ A) :
    ∃ e : sliceOverDiagram F ≅ SSet.diagramSlice F,
      e.hom ≫ SSet.diagramSlice.π F = pullback.snd _ _ ∧
        ∀ c : (sliceOverDiagram F) _⦋0⦌, SSet.diagramSlice.coneEdge (e.hom.app _ c) =
          InfinityFoundations.coneOver ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c) := by
  obtain ⟨e, he, he'⟩ := exists_sliceOverVertex_iso (SSet.diagramVertex F)
  let f : sliceOverDiagram F ⟶ SSet.diagramSlice F :=
    pullback.map _ _ _ _ e.hom (𝟙 A) (𝟙 _) (by rw [Category.comp_id, he])
      (by rw [Category.comp_id, Category.id_comp])
  have : IsIso f := pullback.map_isIso _ _ _ _ _ _ _ _ _
  refine ⟨asIso f, (pullback.lift_snd _ _ _).trans (Category.comp_id _), fun c => ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
    f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e.hom) (op ⦋0⦌)) c
  exact (congrArg Subtype.val h).trans (he' _)

/-- The projection from the slice over an object of an ∞-category is a right fibration. -/
theorem isRightFibration_sliceOverVertexForget [SSet.Quasicategory C] (x : C _⦋0⦌) :
    InfinityCat.IsRightFibration (Export.sliceOverVertexForget x) := by
  have key (E E' : SSet.{u}) [E.Quasicategory] (hE : E.op = E') (y : E' _⦋0⦌) :
      InfinityCat.IsRightFibration (Export.sliceOverVertexForget y) := by
    subst hE
    have h := InfinityCat.isRightFibration_op
      (leftFibrations_sliceUnderVertexForget (SSet.opObjEquiv y))
    rw [← Published2.InfinityCat.SliceOppositeSanity.sliceUnderVertexOpIso_hom_forget] at h
    exact FoundationalLemmas.Cofinal.isRightFibration_of_isPullback (IsPullback.of_horiz_isIso
      (fst := (Published2.InfinityCat.sliceUnderVertexOpIso (SSet.opObjEquiv y)).inv) (g := 𝟙 _)
        ⟨(Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm⟩) h
  have : C.op.Quasicategory := SSet.JoyalHorn.quasicategory_op
  exact key C.op C (SSet.LeftExactCone.op_op C) x

/-- The projection `A/F ⟶ A` is a right fibration when `A` is an ∞-category. -/
theorem isRightFibration_snd [A.Quasicategory] (F : I ⟶ A) :
    InfinityCat.IsRightFibration (pullback.snd _ _ : sliceOverDiagram F ⟶ A) :=
  FoundationalLemmas.Cofinal.isRightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (isRightFibration_sliceOverVertexForget _)

/-- The slice over a diagram in an ∞-category is an ∞-category. -/
theorem quasicategory_sliceOverDiagram [A.Quasicategory] (F : I ⟶ A) :
    (sliceOverDiagram F).Quasicategory :=
  let p : sliceOverDiagram F ⟶ A := pullback.snd _ _
  have : SSet.InnerFibration p := (isRightFibration_snd F).innerFibration
  SSet.quasicategory_of_innerFibration p

/-! ### Small diagrams -/

/-- Over a diagram of empty shape the slice is `A`: every object of `A` is a cone in one way. -/
theorem isIso_snd_of_isInitial (hI : IsInitial I) (F : I ⟶ A) :
    IsIso (pullback.snd _ _ : sliceOverDiagram F ⟶ A) := by
  have hs (n : SimplexCategory) : Subsingleton (((ihom I).obj A).obj (op n)) :=
    ⟨fun a b => SSet.yonedaEquiv.symm.injective
      ((SSet.isTerminalIhomOfIsInitial hI A).hom_ext _ _)⟩
  have : IsIso (Export.sliceOverVertexForget (SSet.diagramVertex F)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine ⟨fun s t _ => coneOver_injective _ _ ((hs _).elim _ _), fun σ => ?_⟩
    obtain ⟨s, -⟩ := coneOver_surjective (y := SSet.diagramVertex F) (n := n.unop)
      (((ihom I).obj A).map (SimplexCategory.const _ ⦋0⦌ 0).op (SSet.diagramVertex F))
      ((hs _).elim _ _)
    exact ⟨s, (hs _).elim _ _⟩
  exact pullback_snd_iso_of_left_iso _ _

/-- The slice over a diagram of empty shape is isomorphic to `A`. -/
theorem nonempty_iso_of_isInitial (hI : IsInitial I) (F : I ⟶ A) :
    Nonempty (sliceOverDiagram F ≅ A) :=
  ⟨@asIso _ _ _ _ _ (isIso_snd_of_isInitial hI F)⟩

/-- An isomorphism of simplicial sets induces isomorphisms of the slices over objects. -/
theorem isIso_sliceOverVertexMap (φ : A ⟶ C) [IsIso φ] (x : A _⦋0⦌) :
    IsIso (Published2.InfinityCat.sliceOverVertexMap φ x) := by
  have hφ (n : SimplexCategoryᵒᵖ) : Function.Bijective (φ.app n) :=
    (isIso_iff_bijective (φ.app n)).1 inferInstance
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun s t h => coneOver_injective _ _ ((hφ _).1
    (congrArg InfinityFoundations.coneOver h)), fun t => ?_⟩
  obtain ⟨σ, hσ⟩ := (hφ _).2 (InfinityFoundations.coneOver t)
  obtain ⟨s, rfl⟩ := coneOver_surjective (y := x) (n := n.unop) σ ((hφ _).1 (by
    rw [NatTrans.naturality_apply, hσ]
    exact InfinityFoundations.coneOver_vertex t))
  exact ⟨s, coneOver_injective _ _ hσ⟩

/-- Over a diagram with one object `x` the slice is the slice over `x`. -/
theorem exists_iso_sliceOverVertex (x : A _⦋0⦌) :
    ∃ e : sliceOverDiagram (SSet.const x : Δ[0] ⟶ A) ≅ SSet.sliceOverVertex x,
      e.hom ≫ Export.sliceOverVertexForget x = pullback.snd _ _ := by
  have : IsIso (SSet.constDiagram Δ[0] A) := SSet.OverUnder.isIso_constMap_point A
  have key (y) (hy : (SSet.constDiagram Δ[0] A).app _ x = y) :
      ∃ e : pullback (Export.sliceOverVertexForget y) (SSet.constDiagram Δ[0] A) ≅
        SSet.sliceOverVertex x, e.hom ≫ Export.sliceOverVertexForget x = pullback.snd _ _ := by
    subst hy
    have := isIso_sliceOverVertexMap (SSet.constDiagram Δ[0] A) x
    let sq := IsPullback.of_horiz_isIso (⟨(Published2.InfinityCat.sliceOverVertexMap_forget
      (SSet.constDiagram Δ[0] A) x)⟩)
    exact ⟨sq.isoPullback.symm, sq.isoPullback_inv_snd⟩
  exact key _ (constDiagram_app x)

/-! ### Diagrams in a preorder -/

/-- The vertices of a simplex of `Hom(I, A)` are the restrictions of the map `I × Δⁿ ⟶ A` that it
is. -/
theorem app_uncurry {n : ℕ} (r : ((ihom I).obj A) _⦋n⦌) (G : I ⟶ A) (k : Fin (n + 1))
    (h : ((ihom I).obj A).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op r = SSet.diagramVertex G)
    (i : I _⦋0⦌) : (uncurry (SSet.yonedaEquiv.symm r)).app (op ⦋0⦌)
      (i, SSet.stdSimplex.obj₀Equiv.symm k) = G.app _ i := by
  have e : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k) ≫ SSet.yonedaEquiv.symm r =
      curry (fst I Δ[0] ≫ G) := by
    rw [InfinityFoundations.stdSimplex_map_comp_symm, h]
    exact Equiv.symm_apply_apply _ _
  have e' : I ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k) ≫
      uncurry (SSet.yonedaEquiv.symm r) = fst I Δ[0] ≫ G :=
    (uncurry_natural_left _ _).symm.trans ((congrArg uncurry e).trans (uncurry_curry _))
  exact congrArg (fun f : I ⊗ Δ[0] ⟶ A => f.app (op ⦋0⦌) (i, SSet.stdSimplex.obj₀Equiv.symm 0)) e'

/-- The edge, or simplex, of `Hom(I, A)` that a simplex of `A/F` is starts with the constant
diagrams at the vertices of its image in `A`. -/
theorem map_coneOver_castSucc {n : ℕ} (c : (sliceOverDiagram F) _⦋n⦌) (k : Fin (n + 1)) :
    ((ihom I).obj A).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ k.castSucc).op
        (InfinityFoundations.coneOver ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c)) =
      SSet.diagramVertex (SSet.const (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op
        ((pullback.snd _ _ : sliceOverDiagram F ⟶ A).app _ c))) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := Export.sliceOverVertexForget (SSet.diagramVertex F)) (g := SSet.constDiagram I A))
      (op ⦋n⦌)) c
  rw [← constDiagram_app, NatTrans.naturality_apply]
  refine Eq.trans ?_ (congrArg (((ihom I).obj A).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op)
    ((InfinityFoundations.coneOver_base
      ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app (op ⦋n⦌) c)).symm.trans h))
  rw [inl'_over]
  refine Eq.trans ?_ (Functor.map_comp_apply ((ihom I).obj A) _ _ _)
  refine congrArg (fun f : ⦋0⦌ ⟶ ⦋n + 1⦌ => ((ihom I).obj A).map f.op _) ?_
  exact SimplexCategory.Hom.ext_zero_left _ _ (Fin.succAbove_last_apply k).symm

/-- The simplex of `Hom(I, A)` that a simplex of `A/F` is ends at `F`. -/
theorem map_coneOver_last {n : ℕ} (c : (sliceOverDiagram F) _⦋n⦌) :
    ((ihom I).obj A).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op
        (InfinityFoundations.coneOver ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c)) =
      SSet.diagramVertex F := by
  rw [← inr'_over (n := ⦋n⦌)]
  exact InfinityFoundations.coneOver_vertex _

section Preorder

variable {P : Type u} [Preorder P] {F : I ⟶ nerve P}

/-- The apex of a cone over a diagram in a preorder lies below the values of the diagram. -/
theorem snd_le (c : (sliceOverDiagram F) _⦋0⦌) (i : I _⦋0⦌) :
    nerveEquiv ((pullback.snd _ _ : sliceOverDiagram F ⟶ nerve P).app _ c) ≤
      nerveEquiv (F.app _ i) := by
  have h := SSet.nerve_app_zero_le_app_one (lift (SSet.const i) (𝟙 Δ[1]) ≫ uncurry
    (SSet.yonedaEquiv.symm (InfinityFoundations.coneOver
      ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c))))
  have e (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (lift (SSet.const i) (𝟙 Δ[1]) : Δ[1] ⟶ I ⊗ Δ[1]).app _ v = (i, v) :=
    Prod.ext (SSet.const_app_vertex i v) rfl
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e, e] at h
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · refine congrArg nerveEquiv
      (Eq.symm ((app_uncurry _ _ 0 (map_coneOver_castSucc c 0) i).trans ?_))
    rw [SSet.const_app_vertex, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
      Functor.map_id_apply]
  · exact congrArg nerveEquiv (app_uncurry _ _ 1 (map_coneOver_last c) i)

/-- The end `0` of the cylinder over an object. -/
theorem ι₀_app (i : I _⦋0⦌) :
    (SSet.ι₀ : I ⟶ I ⊗ Δ[1]).app _ i = (i, SSet.stdSimplex.obj₀Equiv.symm 0) :=
  Prod.ext rfl (SSet.const_app_vertex (Z := I) (Y := Δ[1]) _ i)

/-- The end `1` of the cylinder over an object. -/
theorem ι₁_app (i : I _⦋0⦌) :
    (SSet.ι₁ : I ⟶ I ⊗ Δ[1]).app _ i = (i, SSet.stdSimplex.obj₀Equiv.symm 1) :=
  Prod.ext rfl (SSet.const_app_vertex (Z := I) (Y := Δ[1]) _ i)

/-- Every lower bound of the values of a diagram in a preorder is the apex of a cone. -/
theorem exists_snd_eq {a : P} (ha : ∀ i : I _⦋0⦌, a ≤ nerveEquiv (F.app _ i)) :
    ∃ c : (sliceOverDiagram F) _⦋0⦌,
      (pullback.snd _ _ : sliceOverDiagram F ⟶ nerve P).app _ c = nerveEquiv.symm a := by
  let a' : (nerve P) _⦋0⦌ := nerveEquiv.symm a
  have ha' (k : (Δ[0] : SSet.{u}) _⦋0⦌) (i : I _⦋0⦌) :
      nerveEquiv ((SSet.const a' : Δ[0] ⟶ nerve P).app _ k) ≤ nerveEquiv (F.app _ i) := by
    rw [SSet.const_app_vertex]
    exact ha i
  let f : I ⊗ Δ[1] ⟶ Δ[1] ⊗ (Δ[0] ⊗ I) :=
    lift (snd I Δ[1]) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (fst I Δ[1]))
  have hf (i : I _⦋0⦌) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      f.app (op ⦋0⦌) (i, v) = (v, SSet.stdSimplex.obj₀Equiv.symm 0, i) :=
    Prod.ext rfl (Prod.ext (SSet.const_app_vertex (Z := I ⊗ Δ[1]) (Y := Δ[0]) _ (i, v)) rfl)
  have hk (i : I _⦋0⦌) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (f ≫ SSet.nerveHomotopy _ F ha').app (op ⦋0⦌) (i, v) =
        (SSet.nerveHomotopy _ F ha').app _ (v, SSet.stdSimplex.obj₀Equiv.symm 0, i) :=
    congrArg ((SSet.nerveHomotopy _ F ha').app (op ⦋0⦌)) (hf i v)
  obtain ⟨c, ⟨hc, -⟩, -⟩ := existsUnique_cone_of_homotopy a' (f ≫ SSet.nerveHomotopy _ F ha')
    (SSet.nerve_hom_ext_of_vertices fun i => by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ι₀_app, hk, SSet.nerveHomotopy_app_zero,
        SSet.const_app_vertex, SSet.const_app_vertex])
    (SSet.nerve_hom_ext_of_vertices fun i => by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ι₁_app, hk, SSet.nerveHomotopy_app_one])
  exact ⟨c, hc⟩

/-- A simplex of the slice over a diagram in a preorder is determined by its image in the
preorder. -/
theorem snd_injective (F : I ⟶ nerve P) (n : ℕ) :
    Function.Injective ((pullback.snd _ _ : sliceOverDiagram F ⟶ nerve P).app (op ⦋n⦌)) := by
  refine fun c d h => pullback_ext (coneOver_injective _ _ ?_) h
  refine SSet.yonedaEquiv.symm.injective (uncurry_injective
    (SSet.nerve_hom_ext_of_vertices fun ⟨i, v⟩ => ?_))
  obtain ⟨k, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  induction k using Fin.lastCases with
  | last =>
    exact (app_uncurry _ _ _ (map_coneOver_last c) i).trans
      (app_uncurry _ _ _ (map_coneOver_last d) i).symm
  | cast k =>
    exact (app_uncurry _ _ _ (map_coneOver_castSucc c k) i).trans
      (app_uncurry _ _ _ ((map_coneOver_castSucc d k).trans (by rw [h])) i).symm

/-- In the nerve of a preorder, an object of the slice over a diagram is final exactly when its apex
is a greatest lower bound of the values of the diagram. -/
theorem isFinalObject_iff_isGLB (c : (sliceOverDiagram F) _⦋0⦌) :
    IsFinalObject c ↔ IsGLB (Set.range fun i : I _⦋0⦌ => nerveEquiv (F.app _ i))
      (nerveEquiv ((pullback.snd _ _ : sliceOverDiagram F ⟶ nerve P).app _ c)) := by
  have := quasicategory_sliceOverDiagram F
  let q : sliceOverDiagram F ⟶ nerve P := pullback.snd _ _
  rw [isFinalObject_iff_isHomTerminal]
  constructor
  · intro h
    refine ⟨by rintro _ ⟨i, rfl⟩; exact snd_le c i, fun a ha => ?_⟩
    obtain ⟨d, hd⟩ := exists_snd_eq (F := F) fun i => ha ⟨i, rfl⟩
    obtain ⟨v⟩ := SSet.nonempty_hom_of_trivialFibrations_toUnit (h d)
    obtain ⟨e⟩ := SSet.nonempty_edge_of_homSpace _ _ _ v
    have := SSet.nerve_app_zero_le_app_one (SSet.yonedaEquiv.symm e.edge ≫ q)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      e.yonedaEquiv_symm_app_zero, e.yonedaEquiv_symm_app_one] at this
    refine le_of_eq_of_le ?_ this
    exact (Equiv.apply_symm_apply nerveEquiv a).symm.trans (congrArg nerveEquiv hd.symm)
  · intro h d
    have hdc : nerveEquiv (q.app _ d) ≤ nerveEquiv (q.app _ c) := h.2 (by
      rintro _ ⟨i, rfl⟩
      exact snd_le d i)
    let t : Δ[1] ⟶ nerve P := SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE hdc)).edge
    have ht₀ : t.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = q.app _ d :=
      (SSet.Edge.yonedaEquiv_symm_app_zero _).trans (Equiv.symm_apply_apply _ _)
    have ht₁ : t.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = q.app _ c :=
      (SSet.Edge.yonedaEquiv_symm_app_one _).trans (Equiv.symm_apply_apply _ _)
    obtain ⟨E, -, hE⟩ := isRightFibration_snd F 0 1 (by decide) (SSet.const c) t
      (SSet.nerve_hom_ext_of_vertices fun v => by
        have hv : v.1 = SSet.stdSimplex.obj₀Equiv.symm 1 := by
          obtain ⟨j, hj, hv⟩ := (SSet.mem_horn_iff_notMem_range v.1 1).1 v.2
          obtain rfl : j = 0 := by
            fin_cases j
            exacts [rfl, absurd rfl hj]
          exact (Equiv.eq_symm_apply _).2 (Fin.eq_one_of_ne_zero _ fun h0 => hv ⟨0, h0⟩)
        exact (congrArg (q.app _) (SSet.const_app_vertex (Y := sliceOverDiagram F) c v)).trans
          (ht₁.symm.trans (congrArg (t.app _) hv.symm)))
    have hE' (k : Fin 2) : q.app _ (E.app _ (SSet.stdSimplex.obj₀Equiv.symm k)) =
        t.app _ (SSet.stdSimplex.obj₀Equiv.symm k) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hE (op ⦋0⦌)) _
    refine SSet.trivialFibrations_toUnit_of_isTerminal_obj (SSet.isTerminalHomSpaceOfVertexSeparated
      (fun {Z} f g hfg => ?_) E (snd_injective F 0 ((hE' 0).trans ht₀))
        (snd_injective F 0 ((hE' 1).trans ht₁)))
    have e : f ≫ q = g ≫ q := SSet.nerve_hom_ext_of_vertices fun z => congrArg (q.app _) (hfg z)
    ext n z
    exact snd_injective F n.unop.len (ConcreteCategory.congr_hom (NatTrans.congr_app e n) z)

end Preorder

end ComparisonTheorems.LimitOfDiagram
