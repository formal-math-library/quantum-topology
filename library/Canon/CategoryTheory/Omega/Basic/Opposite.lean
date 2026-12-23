import Canon.CategoryTheory.Omega.Basic
import Canon.AlgebraicTopology.Quasicategory.Monoidal.AlgebraObject

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

namespace OmegaOpposite

/-- `rev` carries the inert map `subinterval j l` of `Δ` to the inert map
`subinterval (n - j - l) l`. -/
theorem isInert_rev_map {a b : SimplexCategory} {α : a ⟶ b} (h : SimplexCategory.IsInert α) :
    SimplexCategory.IsInert (SimplexCategory.rev.map α) := by
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨b.len - j - a.len, by simp only [SimplexCategory.rev_obj]; omega, ?_⟩
  ext i : 3
  have hi : (i : ℕ) < a.len + 1 := i.isLt
  refine Fin.ext ?_
  exact (show (b.len + 1) - ((a.len + 1 - ((i : ℕ) + 1)) + j + 1) = (i : ℕ) + (b.len - j - a.len) by
    omega)

/-- `N(revᵒᵖ)` is an involution of `N(Δᵒᵖ)`. -/
theorem deltaOpRev_comp_deltaOpRev : deltaOpRev.{u} ≫ deltaOpRev = 𝟙 deltaOpNerve.{u} := by
  have h : SimplexCategory.rev.op ⋙ SimplexCategory.rev.op = 𝟭 SimplexCategoryᵒᵖ :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => Quiver.Hom.unop_inj (by simp))
  ext n x
  apply ULift.ext
  exact congrArg (fun G => x.down ⋙ G) h

/-- An edge that is `q`-coCartesian is `q ≫ r`-coCartesian for an involution `r` of the base. -/
theorem isCocartesianEdge_comp_of_involution {C X : SSet.{u}} (q : C ⟶ X) (r : X ⟶ X)
    (hr : r ≫ r = 𝟙 X) {e : C _⦋1⦌} (he : IsCocartesianEdge q e) : IsCocartesianEdge (q ≫ r) e := by
  intro n σ τ hσ sq
  have w : σ ≫ q = Λ[n + 2, 0].ι ≫ τ ≫ r := by
    have h := sq.w =≫ r
    simpa only [Category.assoc, hr, Category.comp_id] using h
  obtain ⟨⟨l⟩⟩ := he n σ (τ ≫ r) hσ ⟨w⟩
  refine ⟨⟨{ l := l.l, fac_left := l.fac_left, fac_right := ?_ }⟩⟩
  rw [← Category.assoc, l.fac_right, Category.assoc, hr, Category.comp_id]

/-- The reversal of `Δᵒᵖ_S` lies over `N(revᵒᵖ)`. -/
theorem revFunctor_proj (S : Type u) :
    nerveMap (deltaOpOver.revFunctor S) ≫ deltaOpOver.proj S = deltaOpOver.proj S ≫ deltaOpRev :=
  rfl

/-- The vertex of `Fun_B(A, C)` named by a functor `F : A ⟶ C` over `B`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3 (auxiliary; the
printed notion is `SSet.CategoricalAlgebra.op`).
Catalogue: ht-con-opposite-enriched-category. -/
def vertexOfHom {A B C : SSet.{u}} {f : A ⟶ B} {q : C ⟶ B} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (MonoidalClosed.curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← MonoidalClosed.curry_natural_right, Category.assoc, hF]))

/-- The functor named by `vertexOfHom F hF` is `F`. -/
theorem toHom_vertexOfHom {A B C : SSet.{u}} {f : A ⟶ B} {q : C ⟶ B} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, MonoidalClosed.uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- A vertex of `Fun_B(A, C)` names a functor over `B`. -/
theorem toHom_comp {A B C : SSet.{u}} {f : A ⟶ B} {q : C ⟶ B}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0])
      (yonedaEquiv (MonoidalClosed.curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, yonedaEquiv_symm_comp, hc,
    ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- A categorical algebra carries an edge over an inert map to a `p`-coCartesian edge. -/
theorem isCocartesianEdge_functor {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (C : CategoricalAlgebra p S) (e : (deltaOpOver S) _⦋1⦌)
    (he : IsInertDeltaOpEdge ((deltaOpOver.proj S).app _ e)) :
    IsCocartesianEdge p (C.functor.app _ e) := by
  obtain ⟨_, ⟨A, hA, rfl⟩, hCA⟩ := C.2
  exact hA C.1 hCA e he

/-- The functor of `C^○` lies over `N(Δᵒᵖ)` for `V^rev = p ≫ N(revᵒᵖ)`. -/
theorem opFunctor_comp_monoidalRev {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (C : CategoricalAlgebra p S) : C.opFunctor ≫ monoidalRev p = deltaOpOver.proj S := by
  have hC : C.functor ≫ p = deltaOpOver.proj S := toHom_comp C.1
  rw [CategoricalAlgebra.opFunctor, monoidalRev, Category.assoc, ← Category.assoc C.functor, hC,
    ← Category.assoc, revFunctor_proj, Category.assoc, deltaOpRev_comp_deltaOpRev,
    Category.comp_id]

/-- The functor of `C^○` carries an edge over an inert map to a `p ≫ N(revᵒᵖ)`-coCartesian edge. -/
theorem isCocartesianEdge_opFunctor {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (C : CategoricalAlgebra p S) (e : (deltaOpOver S) _⦋1⦌)
    (he : IsInertDeltaOpEdge ((deltaOpOver.proj S).app _ e)) :
    IsCocartesianEdge (monoidalRev p) (C.opFunctor.app _ e) :=
  isCocartesianEdge_comp_of_involution p deltaOpRev deltaOpRev_comp_deltaOpRev
    (isCocartesianEdge_functor C _ (by
      change IsInertDeltaOpEdge ((nerveMap (deltaOpOver.revFunctor S) ≫ deltaOpOver.proj S).app _ e)
      rw [revFunctor_proj]
      exact isInert_rev_map he))

/-- The vertex `C^○` of `Fun_{N(Δᵒᵖ)}(Δᵒᵖ_S, V⊗)` for `p ≫ N(revᵒᵖ)` is a categorical algebra. -/
theorem mem_categoricalAlgebras_op {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (C : CategoricalAlgebra p S) :
    vertexOfHom C.opFunctor (opFunctor_comp_monoidalRev C) ∈
      (categoricalAlgebras (monoidalRev p) S).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex (vertexOfHom C.opFunctor (opFunctor_comp_monoidalRev C)) ≤
      Subcomplex.largestWith _ 0 fun v => ∀ e, IsInertDeltaOpEdge ((deltaOpOver.proj S).app _ e) →
        IsCocartesianEdge (monoidalRev p) ((relativeFunctorSpace.toHom v).app _ e) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply, toHom_vertexOfHom]
    exact isCocartesianEdge_opFunctor C
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

/-- The value of `eqToHom` in the category of elements of `objectTuples S`. -/
theorem eqToHom_fst {S : Type u} {x y : (objectTuples S).Elements} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

/-- The reversal of `Δᵒᵖ_S` is an involution. -/
theorem revFunctor_comp_self (S : Type u) :
    deltaOpOver.revFunctor S ⋙ deltaOpOver.revFunctor S = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
  · obtain ⟨n, σ⟩ := x
    change (⟨n, (σ ∘ Fin.rev) ∘ Fin.rev⟩ : (objectTuples S).Elements) = ⟨n, σ⟩
    congr 1
    funext i
    exact congrArg σ (Fin.rev_rev i)
  · apply CategoryOfElements.ext
    rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val, eqToHom_fst, eqToHom_fst]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact congrArg Quiver.Hom.op (SimplexCategory.rev_map_rev_map f.1.unop)

end OmegaOpposite

/-- The opposite `C^○` of a `V`-enriched category `C` with set of objects `S`: the categorical
algebra over `V^rev = p ≫ N(revᵒᵖ)` (`monoidalRev p`) whose functor is `C` precomposed with the
reversal `([n], σ) ↦ ([n], σ ∘ rev)` of `Δᵒᵖ_S`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: ht-con-opposite-enriched-category. -/
def CategoricalAlgebra.op {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (C : CategoricalAlgebra p S) : CategoricalAlgebra (monoidalRev p) S :=
  ⟨OmegaOpposite.vertexOfHom C.opFunctor (OmegaOpposite.opFunctor_comp_monoidalRev C),
    OmegaOpposite.mem_categoricalAlgebras_op C⟩

namespace OmegaOpposite

open MonoidalClosed

/-- Precomposition with the reversal of `Δᵒᵖ_S`, from `Fun_{N(Δᵒᵖ)}(Δᵒᵖ_S, V⊗)` for `p` to the
same space for `q = p ≫ N(revᵒᵖ)`. -/
def revMap {V : SSet.{u}} (p q : V ⟶ deltaOpNerve.{u}) (h : p ≫ deltaOpRev = q) (S : Type u) :
    relativeFunctorSpace (deltaOpOver.proj S) p ⟶ relativeFunctorSpace (deltaOpOver.proj S) q :=
  pullback.lift (pullback.fst _ _ ≫ (pre (nerveMap (deltaOpOver.revFunctor S))).app V)
    (pullback.snd _ _) (by
      rw [Category.assoc, ← (pre (nerveMap (deltaOpOver.revFunctor S))).naturality, ← h,
        Functor.map_comp, ← Category.assoc, ← Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, const_comp]
      congr 1
      rw [← yonedaEquiv_comp]
      congr 1
      rw [← Category.assoc, ← curry_natural_right, curry_pre_app]
      congr 2
      simp only [Category.assoc]
      rw [whiskerRight_fst_assoc, ← Category.assoc (nerveMap _), revFunctor_proj, Category.assoc,
        deltaOpRev_comp_deltaOpRev, Category.comp_id])

/-- The functor named by `revMap` of `v` is the functor of `v` after the reversal. -/
theorem toHom_revMap {V : SSet.{u}} (p q : V ⟶ deltaOpNerve.{u}) (h : p ≫ deltaOpRev = q)
    (S : Type u) (v : (relativeFunctorSpace (deltaOpOver.proj S) p) _⦋0⦌) :
    relativeFunctorSpace.toHom ((revMap p q h S).app _ v) =
      nerveMap (deltaOpOver.revFunctor S) ≫ relativeFunctorSpace.toHom v := by
  have hv : (pullback.fst ((ihom (deltaOpOver S)).map q) _).app _ ((revMap p q h S).app _ v) =
      ((pre (nerveMap (deltaOpOver.revFunctor S))).app V).app _
        ((pullback.fst ((ihom (deltaOpOver S)).map p) _).app _ v) := by
    change ((revMap p q h S ≫ pullback.fst ((ihom (deltaOpOver S)).map q) _).app _ v) = _
    rw [revMap, pullback.lift_fst]; rfl
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, hv, homOfVertex, homOfVertex,
    ← yonedaEquiv_symm_comp, uncurry_pre_app, ← Category.assoc, ← Category.assoc]
  congr 1

/-- `revMap` for `p` followed by `revMap` back is the identity. -/
theorem revMap_comp_revMap {V : SSet.{u}} (p q : V ⟶ deltaOpNerve.{u}) (h : p ≫ deltaOpRev = q)
    (h' : q ≫ deltaOpRev = p) (S : Type u) : revMap p q h S ≫ revMap q p h' S = 𝟙 _ := by
  have hr : nerveMap (deltaOpOver.revFunctor S) ≫ nerveMap (deltaOpOver.revFunctor S) =
      𝟙 (deltaOpOver S) := by
    change nerveMap (deltaOpOver.revFunctor S ⋙ deltaOpOver.revFunctor S) = _
    rw [revFunctor_comp_self]; rfl
  apply pullback.hom_ext
  · rw [revMap, revMap, Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
      Category.assoc, ← NatTrans.comp_app, ← pre_map, hr, pre_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  · rw [revMap, revMap, Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

/-- `revMap` carries categorical algebras over `p` to categorical algebras over `q`. -/
def categoricalAlgebrasMap {V : SSet.{u}} (p q : V ⟶ deltaOpNerve.{u}) (h : p ≫ deltaOpRev = q)
    (S : Type u) : (categoricalAlgebras p S : SSet.{u}) ⟶ categoricalAlgebras q S :=
  Subcomplex.lift ((categoricalAlgebras p S).ι ≫ revMap p q h S) (by
    subst h
    rintro ⟨m⟩ _ ⟨s, rfl⟩
    refine InfinityOperad.Aux.mem_largestWith_of_forall fun g e he => ?_
    have hw : (relativeFunctorSpace (deltaOpOver.proj S) p).map g.op s.1 ∈
        (categoricalAlgebras p S).obj (op ⦋0⦌) := (categoricalAlgebras p S).map g.op s.2
    have hs := InfinityOperad.Aux.of_mem_largestWith hw
    change IsCocartesianEdge (p ≫ deltaOpRev) ((relativeFunctorSpace.toHom
      ((relativeFunctorSpace _ (p ≫ deltaOpRev)).map g.op ((revMap p _ rfl S).app _ s.1))).app _ e)
    have hn : (relativeFunctorSpace _ (p ≫ deltaOpRev)).map g.op ((revMap p _ rfl S).app _ s.1) =
        (revMap p _ rfl S).app _ ((relativeFunctorSpace (deltaOpOver.proj S) p).map g.op s.1) :=
      (NatTrans.naturality_apply (revMap p _ rfl S) g.op s.1).symm
    rw [hn, toHom_revMap]
    exact isCocartesianEdge_comp_of_involution p deltaOpRev deltaOpRev_comp_deltaOpRev
      (hs _ (by
        change IsInertDeltaOpEdge
          ((nerveMap (deltaOpOver.revFunctor S) ≫ deltaOpOver.proj S).app _ e)
        rw [revFunctor_proj]
        exact isInert_rev_map he)))

/-- `categoricalAlgebrasMap` there and back is the identity. -/
theorem categoricalAlgebrasMap_comp {V : SSet.{u}} (p q : V ⟶ deltaOpNerve.{u})
    (h : p ≫ deltaOpRev = q) (h' : q ≫ deltaOpRev = p) (S : Type u) :
    categoricalAlgebrasMap p q h S ≫ categoricalAlgebrasMap q p h' S = 𝟙 _ := by
  rw [← cancel_mono (categoricalAlgebras p S).ι, Category.assoc, categoricalAlgebrasMap,
    categoricalAlgebrasMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
    revMap_comp_revMap, Category.comp_id, Category.id_comp]

/-- `q ≫ N(revᵒᵖ) = p` for `q = p ≫ N(revᵒᵖ)`. -/
theorem comp_deltaOpRev_comp_deltaOpRev {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) :
    (p ≫ deltaOpRev) ≫ deltaOpRev = p := by
  rw [Category.assoc, deltaOpRev_comp_deltaOpRev, Category.comp_id]

end OmegaOpposite

/-- The map `Alg_{Δᵒᵖ_S}(V) ⟶ Alg_{Δᵒᵖ_S}(V^rev)` induced by `C ↦ C^○`, on all simplices:
precomposition with the reversal of `Δᵒᵖ_S`, over `V^rev = p ≫ N(revᵒᵖ)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: ht-con-opposite-enriched-category. -/
def categoricalAlgebrasOp {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    (categoricalAlgebras p S : SSet.{u}) ⟶ categoricalAlgebras (p ≫ deltaOpRev) S :=
  OmegaOpposite.categoricalAlgebrasMap p _ rfl S

/-- `C ↦ C^○` is an isomorphism `Alg_{Δᵒᵖ_S}(V) ≅ Alg_{Δᵒᵖ_S}(V^rev)` of simplicial sets, with
inverse `C ↦ C^○` from `V^rev` back to `V` (the involution on a fixed set of objects).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: ht-con-opposite-enriched-category. -/
def categoricalAlgebrasOpIso {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    (categoricalAlgebras p S : SSet.{u}) ≅ categoricalAlgebras (p ≫ deltaOpRev) S where
  hom := categoricalAlgebrasOp p S
  inv := OmegaOpposite.categoricalAlgebrasMap _ p
    (OmegaOpposite.comp_deltaOpRev_comp_deltaOpRev p) S
  hom_inv_id := OmegaOpposite.categoricalAlgebrasMap_comp _ _ _ _ S
  inv_hom_id := OmegaOpposite.categoricalAlgebrasMap_comp _ _ _ _ S

/-- The induced map `categoricalAlgebrasOp` is an isomorphism.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: ht-con-opposite-enriched-category. -/
theorem isIso_categoricalAlgebrasOp {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    IsIso (categoricalAlgebrasOp p S) :=
  (categoricalAlgebrasOpIso p S).isIso_hom

/-- On a vertex `C`, the induced map gives the categorical algebra whose functor is
`CategoricalAlgebra.opFunctor C`, the functor of `C^○`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: ht-con-opposite-enriched-category. -/
theorem categoricalAlgebrasOp_functor {V : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {S : Type u}
    (C : CategoricalAlgebra p S) :
    CategoricalAlgebra.functor ((categoricalAlgebrasOp p S).app _ C) = C.opFunctor :=
  OmegaOpposite.toHom_revMap p _ rfl S C.1

end SSet
