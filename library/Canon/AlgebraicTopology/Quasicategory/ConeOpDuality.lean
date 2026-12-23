import Canon.AlgebraicTopology.Quasicategory.OpDuality

/-!
# Cones in the opposite of an ∞-category

The cones over a diagram in a simplicial set `X` are the cocones under the opposite diagram in
`Xᵒᵖ`. So limits in an ∞-category are the colimits in its opposite.

## Main results

* `SSet.coneOpIso`: the opposite of the space of cones is the space of cocones.
* `SSet.isLimitCone_iff_isColimitCocone_coneOpIso`: a cone is a limit exactly when the cocone in
  the opposite is a colimit.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

attribute [local instance] opFunctor_isEquivalence opFunctor_monoidalClosedFunctor

/-- The opposite of a curried map, read through the exponential comparison, is the curried
opposite map.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_curry_comp_expComparison {K B Y : SSet.{u}} (g : K ⊗ B ⟶ Y) :
    opFunctor.map (curry g) ≫ (expComparison opFunctor.{u} K).natTrans.app Y =
      curry (inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} K B) ≫
        opFunctor.map g) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_expComparison, uncurry_curry,
    ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← Functor.map_comp, ← uncurry_eq, uncurry_curry]

/-- Precomposition on exponentials after currying is currying after whiskering.

Catalogue: qt-def-left-exact-functor. -/
theorem curry_comp_pre_app {A A' W X : SSet.{u}} (f : A' ⟶ A) (g : A ⊗ W ⟶ X) :
    curry g ≫ (pre f).app X = curry (f ▷ W ≫ g) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre, uncurry_curry, whisker_exchange_assoc,
    ← uncurry_eq, uncurry_curry]

/-- Evaluation at the vertex `i` of `Δ¹` is precomposition along `Δ⁰ ⟶ Δ¹`.

Catalogue: qt-def-left-exact-functor. -/
theorem evVertex_eq_pre_app (X : SSet.{u}) (i : Fin 2) :
    X.evVertex i = (pre (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1])).app X := by
  have h : curry ((ihom.ev Δ[1]).app X) ≫ X.evVertex i =
      curry (const (stdSimplex.obj₀Equiv.symm i) ▷ _ ≫ (ihom.ev Δ[1]).app X) := by
    ext n x
    apply Functor.functorHom_ext
    intro m g
    ext y
    rfl
  simp only [← uncurry_id_eq_ev, curry_uncurry] at h
  refine h.trans ?_
  apply uncurry_injective
  simp only [uncurry_curry, uncurry_id_eq_ev]
  exact (uncurry_pre _ _).symm

/-- The comparison `(X^{Δ⁰})ᵒᵖ ≅ (Xᵒᵖ)^{Δ⁰}`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def pointOpIso (X : SSet.{u}) : ((ihom Δ[0]).obj X).op ≅ (ihom Δ[0]).obj X.op :=
  asIso ((expComparison opFunctor.{u} Δ[0]).natTrans.app X) ≪≫
    (preIsoOfIso (stdSimplexOpIso.{u} 0).symm).app X.op

/-- The identification `X ≅ X^{Δ⁰}` commutes with the opposite.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_toEHomStdSimplexZero (X : SSet.{u}) :
    opFunctor.map X.toEHomStdSimplexZero ≫ (pointOpIso X).hom = X.op.toEHomStdSimplexZero := by
  have e (B : SSet.{u}) : B.toEHomStdSimplexZero = curry (snd _ _) := by ext n x; rfl
  rw [e, e]
  have h1 := opFunctor_map_curry_comp_expComparison (K := Δ[0]) (snd Δ[0] X)
  simp only [CartesianMonoidalCategory.inv_prodComparison_map_snd] at h1
  change opFunctor.map (curry (snd Δ[0] X)) ≫
      (expComparison opFunctor.{u} Δ[0]).natTrans.app X ≫
        (pre (stdSimplexOpIso.{u} 0).inv).app X.op = _
  exact ((reassoc_of% h1) _).trans ((curry_comp_pre_app _ _).trans
    (congrArg curry (whiskerRight_snd _ _)))

/-- Evaluation at a vertex of `Δ¹` commutes with the opposite; the vertex is reversed.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_evVertex (X : SSet.{u}) (i : Fin 2) :
    opFunctor.map (X.evVertex i) ≫ (pointOpIso X).hom =
      (pathOpIso X).hom ≫ X.op.evVertex i.rev := by
  have hv : (stdSimplexOpIso.{u} 0).inv ≫
      opFunctor.map (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) =
      (const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ Δ[1]) ≫ (stdSimplexOpIso.{u} 1).inv := by
    rw [opFunctor_map_const, comp_const, const_comp, ← stdSimplexOpIso_hom_vertex,
      Iso.hom_inv_id_app_apply]
  have hc : (expComparison opFunctor.{u} Δ[1]).natTrans.app X ≫
      (pre (opFunctor.map (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]))).app X.op =
      opFunctor.map ((pre (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1])).app X) ≫
        (expComparison opFunctor.{u} Δ[0]).natTrans.app X :=
    congrArg (fun t => t.natTrans.app X) (expComparison_whiskerLeft opFunctor.{u}
      (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]))
  have s1 : opFunctor.map (X.evVertex i) ≫ (pointOpIso X).hom =
      opFunctor.map ((pre (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1])).app X) ≫
        (expComparison opFunctor.{u} Δ[0]).natTrans.app X ≫
          (pre (stdSimplexOpIso.{u} 0).inv).app X.op :=
    congrArg (fun t => opFunctor.map t ≫ (pointOpIso X).hom) (evVertex_eq_pre_app X i)
  have s3 : (pre (opFunctor.map (const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]))).app X.op ≫
      (pre (stdSimplexOpIso.{u} 0).inv).app X.op =
      (pre (stdSimplexOpIso.{u} 1).inv).app X.op ≫
        (pre (const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ Δ[1])).app X.op :=
    congrArg (fun t => NatTrans.app t X.op)
      ((pre_map _ _).symm.trans ((congrArg pre hv).trans (pre_map _ _)))
  have s4 : (pathOpIso X).hom ≫ X.op.evVertex i.rev =
      (expComparison opFunctor.{u} Δ[1]).natTrans.app X ≫
        (pre (stdSimplexOpIso.{u} 1).inv).app X.op ≫
          (pre (const (stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ Δ[1])).app X.op :=
    (congrArg (fun t => (pathOpIso X).hom ≫ t) (evVertex_eq_pre_app X.op i.rev)).trans
      (Category.assoc _ _ _)
  exact s1.trans (((reassoc_of% hc) _).symm.trans
    ((congrArg (fun t => (expComparison opFunctor.{u} Δ[1]).natTrans.app X ≫ t) s3).trans
      s4.symm))

/-- The constant diagram at the vertex of a diagram `r : K ⟶ Z` is `curry (fst ≫ r)`.

Catalogue: qt-def-left-exact-functor. -/
theorem const_diagramVertex {K Z : SSet.{u}} (B : SSet.{u}) (r : K ⟶ Z) :
    (const (diagramVertex r) : B ⟶ (ihom K).obj Z) = curry (fst K B ≫ r) := by
  have h0 : (const (diagramVertex r) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj Z) =
      curry (fst K Δ[0] ≫ r) := by
    rw [← yonedaEquiv_symm_zero, diagramVertex, Equiv.symm_apply_apply]
  calc (const (diagramVertex r) : B ⟶ (ihom K).obj Z)
      = stdSimplex.isTerminalObj₀.from B ≫ const (diagramVertex r) := (comp_const _ _).symm
    _ = stdSimplex.isTerminalObj₀.from B ≫ curry (fst K Δ[0] ≫ r) := by rw [h0]
    _ = curry (fst K B ≫ r) := by rw [← curry_natural_left, whiskerLeft_fst_assoc]

variable (K : SSet.{u})

/-- The comparison of exponentials `((X^{Δ¹})^K)ᵒᵖ ≅ ((Xᵒᵖ)^{Δ¹})^{Kᵒᵖ}`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def legsOpIso (X : SSet.{u}) :
    ((ihom K).obj ((ihom Δ[1]).obj X)).op ≅ (ihom K.op).obj ((ihom Δ[1]).obj X.op) :=
  asIso ((expComparison opFunctor.{u} K).natTrans.app _) ≪≫ (ihom K.op).mapIso (pathOpIso X)

/-- The comparison of exponentials `((X^{Δ⁰})^K)ᵒᵖ ≅ ((Xᵒᵖ)^{Δ⁰})^{Kᵒᵖ}`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def endsOpIso (X : SSet.{u}) :
    ((ihom K).obj ((ihom Δ[0]).obj X)).op ≅ (ihom K.op).obj ((ihom Δ[0]).obj X.op) :=
  asIso ((expComparison opFunctor.{u} K).natTrans.app _) ≪≫ (ihom K.op).mapIso (pointOpIso X)

/-- Evaluation of the legs at a vertex of `Δ¹` commutes with the opposite, the vertex reversed.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_ihom_map_evVertex (X : SSet.{u}) (i : Fin 2) :
    opFunctor.map ((ihom K).map (X.evVertex i)) ≫ (endsOpIso K X).hom =
      (legsOpIso K X).hom ≫ (ihom K.op).map (X.op.evVertex i.rev) := by
  have hn := (expComparison opFunctor.{u} K).natTrans.naturality (X.evVertex i)
  have hv := opFunctor_map_evVertex X i
  change opFunctor.map ((ihom K).map (X.evVertex i)) ≫
      (expComparison opFunctor.{u} K).natTrans.app _ ≫ (ihom K.op).map (pointOpIso X).hom =
    ((expComparison opFunctor.{u} K).natTrans.app _ ≫ (ihom K.op).map (pathOpIso X).hom) ≫
      (ihom K.op).map (X.op.evVertex i.rev)
  have hm : (ihom K.op).map (opFunctor.map (X.evVertex i)) ≫ (ihom K.op).map (pointOpIso X).hom =
      (ihom K.op).map (pathOpIso X).hom ≫ (ihom K.op).map (X.op.evVertex i.rev) :=
    ((ihom K.op).map_comp _ _).symm.trans ((congrArg (ihom K.op).map hv).trans
      ((ihom K.op).map_comp _ _))
  exact ((reassoc_of% hn) _).trans
    ((congrArg (fun t => (expComparison opFunctor.{u} K).natTrans.app _ ≫ t) hm).trans
      (Category.assoc _ _ _).symm)

/-- The constant-diagram map `X ⟶ (X^{Δ⁰})^K` commutes with the opposite.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_curry_snd_toEHom (X : SSet.{u}) :
    opFunctor.map (curry (snd K X ≫ X.toEHomStdSimplexZero)) ≫ (endsOpIso K X).hom =
      curry (snd K.op X.op ≫ X.op.toEHomStdSimplexZero) := by
  change (opFunctor.map (curry (snd K X ≫ X.toEHomStdSimplexZero)) ≫
      (expComparison opFunctor.{u} K).natTrans.app _) ≫
        (ihom K.op).map (pointOpIso X).hom = _
  have eq : (inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} K X) ≫
      opFunctor.map (snd K X ≫ X.toEHomStdSimplexZero)) ≫ (pointOpIso X).hom =
      snd K.op X.op ≫ X.op.toEHomStdSimplexZero :=
    (Category.assoc _ _ _).trans ((congrArg (fun t =>
      inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} K X) ≫ t ≫ (pointOpIso X).hom)
        (opFunctor.map_comp _ _)).trans
      ((congrArg (fun t => inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} K X) ≫ t)
        (Category.assoc _ _ _)).trans
        ((congrArg (fun t => inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} K X) ≫
          opFunctor.map (snd K X) ≫ t) (opFunctor_map_toEHomStdSimplexZero X)).trans
          (CartesianMonoidalCategory.inv_prodComparison_map_snd_assoc _ _ _ _))))
  exact (congrArg (· ≫ (ihom K.op).map (pointOpIso X).hom)
    (opFunctor_map_curry_comp_expComparison (snd K X ≫ X.toEHomStdSimplexZero))).trans
      ((curry_natural_right _ _).symm.trans (congrArg curry eq))

/-- The constant diagram at the vertex of `p` commutes with the opposite.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_const_diagramVertex {X : SSet.{u}} (p : K ⟶ X) :
    opFunctor.map (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) :
        X ⟶ (ihom K).obj ((ihom Δ[0]).obj X)) ≫ (endsOpIso K X).hom =
      const (diagramVertex (opFunctor.map p ≫ X.op.toEHomStdSimplexZero)) := by
  rw [const_diagramVertex, const_diagramVertex]
  change (opFunctor.map (curry (fst K X ≫ p ≫ X.toEHomStdSimplexZero)) ≫
      (expComparison opFunctor.{u} K).natTrans.app _) ≫
        (ihom K.op).map (pointOpIso X).hom = _
  have eq : (inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} K X) ≫
      opFunctor.map (fst K X ≫ p ≫ X.toEHomStdSimplexZero)) ≫ (pointOpIso X).hom =
      fst K.op X.op ≫ opFunctor.map p ≫ X.op.toEHomStdSimplexZero := by
    have e3 : opFunctor.map (fst K X ≫ p ≫ X.toEHomStdSimplexZero) ≫ (pointOpIso X).hom =
        opFunctor.map (fst K X) ≫ opFunctor.map p ≫ X.op.toEHomStdSimplexZero :=
      (congrArg (· ≫ (pointOpIso X).hom) ((opFunctor.map_comp _ _).trans
        (congrArg (opFunctor.map (fst K X) ≫ ·) (opFunctor.map_comp _ _)))).trans
        ((Category.assoc _ _ _).trans (congrArg (opFunctor.map (fst K X) ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (opFunctor.map p ≫ ·)
            (opFunctor_map_toEHomStdSimplexZero X)))))
    exact (Category.assoc _ _ _).trans
      ((congrArg (inv (CartesianMonoidalCategory.prodComparison opFunctor.{u} K X) ≫ ·) e3).trans
        (CartesianMonoidalCategory.inv_prodComparison_map_fst_assoc _ _ _ _))
  exact (congrArg (· ≫ (ihom K.op).map (pointOpIso X).hom)
    (opFunctor_map_curry_comp_expComparison (fst K X ≫ p ≫ X.toEHomStdSimplexZero))).trans
      ((curry_natural_right _ _).symm.trans (congrArg curry eq))

/-- A pair of maps into `C × C` goes under the opposite, the two factors exchanged, to the pair of
their opposites.

Catalogue: qt-def-left-exact-functor. -/
theorem opFunctor_map_lift_comp_swap {A A' C C' : SSet.{u}} (e : C.op ≅ C') (a₀ a₁ : A ⟶ C)
    (b₀ b₁ : A' ⟶ C') (i : A.op ⟶ A') (h₀ : opFunctor.map a₁ ≫ e.hom = i ≫ b₀)
    (h₁ : opFunctor.map a₀ ≫ e.hom = i ≫ b₁) :
    opFunctor.map (lift a₀ a₁) ≫ tensorSelfOpSwap C ≫ (e.hom ⊗ₘ e.hom) = i ≫ lift b₀ b₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [tensorSelfOpSwap, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst,
      ← Functor.map_comp_assoc, lift_snd, h₀]
  · simp only [tensorSelfOpSwap, Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd,
      ← Functor.map_comp_assoc, lift_fst, h₁]

/-- The opposite of the cone space over `p : K ⟶ X` is the cocone space under
`pᵒᵖ : Kᵒᵖ ⟶ Xᵒᵖ`: a cone with apex `x` and legs `x ⟶ p(k)` is a cocone in `Xᵒᵖ` with apex `x`
and legs `p(k) ⟶ x`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def coneOpIso {X : SSet.{u}} (p : K ⟶ X) :
    (coneSpace p).op ≅ coconeSpace (opFunctor.map p) := by
  haveI := isIso_tensorSelfOpSwap ((ihom K).obj (SimplicialCategory.sHom Δ[0] X))
  let e₃ := asIso (tensorSelfOpSwap ((ihom K).obj (SimplicialCategory.sHom Δ[0] X))) ≪≫
    (endsOpIso K X ⊗ᵢ endsOpIso K X)
  have h₁ := opFunctor_map_lift_comp_swap (endsOpIso K X) _ _ _ _ _
    (opFunctor_map_ihom_map_evVertex K X 1) (opFunctor_map_ihom_map_evVertex K X 0)
  have h₂ := opFunctor_map_lift_comp_swap (endsOpIso K X) _ _ _ _ _
    ((opFunctor_map_const_diagramVertex K p).trans (Category.id_comp _).symm)
    ((opFunctor_map_curry_snd_toEHom K X).trans (Category.id_comp _).symm)
  have hiso : IsIso (pullback.map _ _ _ _ (legsOpIso K X).hom (𝟙 _) e₃.hom h₁ h₂) :=
    pullback.map_isIso _ _ _ _ _ _ _ _ _
  exact PreservesPullback.iso opFunctor.{u} _ _ ≪≫ @asIso _ _ _ _ _ hiso

/-- A map `f : P ⟶ Q` induces maps of mapping spaces `Map_P(a, b) ⟶ Map_Q(f a, f b)`.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def homSpaceMapAlong {P Q : SSet.{u}} (f : P ⟶ Q) (a b : P _⦋0⦌) :
    homSpace P a b ⟶ homSpace Q (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

/-- Along an isomorphism, the induced map of mapping spaces is an isomorphism.

Catalogue: qt-def-left-exact-functor. -/
theorem isIso_homSpaceMapAlong {P Q : SSet.{u}} (f : P ⟶ Q) [IsIso f] (a b : P _⦋0⦌) :
    IsIso (homSpaceMapAlong f a b) := by
  unfold homSpaceMapAlong
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{u})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

/-- Initial vertices are carried to initial vertices by an isomorphism.

Catalogue: qt-def-left-exact-functor. -/
theorem isHomInitial_map_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomInitial P v) : IsHomInitial Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  have := isIso_homSpaceMapAlong e.hom v w
  exact (trivialFibrations_toUnit_iff_of_iso (asIso (homSpaceMapAlong e.hom v w))).1 (h w)

/-- Agreement, cone by cone, of the cone-space model of limits with the opposite model: a cone `c`
over `p : K ⟶ X` is a limit cone exactly when the matching cocone under `pᵒᵖ` in `Xᵒᵖ`, its image
under `SSet.coneOpIso`, is a colimit cocone.

Catalogue: qt-def-left-exact-functor. -/
theorem isLimitCone_iff_isColimitCocone_coneOpIso {X : SSet.{u}} (p : K ⟶ X)
    (c : (coneSpace p) _⦋0⦌) :
    IsLimitCone c ↔ IsColimitCocone ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) := by
  refine (isHomTerminal_iff_isHomInitial_op _ c).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact isHomInitial_map_of_iso (coneOpIso K p) h
  · have h' := isHomInitial_map_of_iso (coneOpIso K p).symm h
    rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'

/-- The apex of the cocone matching a cone is the apex of the cone.

Catalogue: qt-def-left-exact-functor. -/
theorem coneOpIso_hom_snd {X : SSet.{u}} (p : K ⟶ X) :
    (coneOpIso K p).hom ≫ pullback.snd _ _ = opFunctor.map (pullback.snd _ _) := by
  unfold coneOpIso
  simp only [Iso.trans_hom, Category.assoc]
  erw [pullback.lift_snd, Category.comp_id, PreservesPullback.iso_hom_snd]

/-- The legs of the cocone matching a cone are the legs of the cone, through `SSet.legsOpIso`.

Catalogue: qt-def-left-exact-functor. -/
theorem coneOpIso_hom_fst {X : SSet.{u}} (p : K ⟶ X) :
    (coneOpIso K p).hom ≫ pullback.fst _ _ =
      opFunctor.map (pullback.fst _ _) ≫ (legsOpIso K X).hom := by
  unfold coneOpIso
  simp only [Iso.trans_hom, Category.assoc]
  erw [pullback.lift_fst, PreservesPullback.iso_hom_fst_assoc]
  rfl

/-- The comparison `(Q^{Δ¹})ᵒᵖ ≅ (Qᵒᵖ)^{Δ¹}` is natural in `Q`.

Catalogue: qt-def-left-exact-functor. -/
theorem pathOpIso_naturality {X Y : SSet.{u}} (F : X ⟶ Y) :
    opFunctor.map ((ihom Δ[1]).map F) ≫ (pathOpIso Y).hom =
      (pathOpIso X).hom ≫ (ihom Δ[1]).map (opFunctor.map F) := by
  have h1 : opFunctor.map ((ihom Δ[1]).map F) ≫
      (expComparison opFunctor.{u} Δ[1]).natTrans.app Y =
      (expComparison opFunctor.{u} Δ[1]).natTrans.app X ≫
        (ihom (opFunctor.{u}.obj Δ[1])).map (opFunctor.map F) :=
    (expComparison opFunctor.{u} Δ[1]).natTrans.naturality F
  have h2 : (ihom (opFunctor.{u}.obj Δ[1])).map (opFunctor.map F) ≫
      (preIsoOfIso (stdSimplexOpIso.{u} 1).symm).hom.app Y.op =
      (preIsoOfIso (stdSimplexOpIso.{u} 1).symm).hom.app X.op ≫
        (ihom Δ[1]).map (opFunctor.map F) :=
    (preIsoOfIso (stdSimplexOpIso.{u} 1).symm).hom.naturality (opFunctor.map F)
  simp only [pathOpIso, Iso.trans_hom, asIso_hom, Iso.app_hom, Category.assoc]
  rw [← Category.assoc, h1, Category.assoc, h2]

/-- The comparison `SSet.legsOpIso` is natural in `X`.

Catalogue: qt-def-left-exact-functor. -/
theorem legsOpIso_naturality {X Y : SSet.{u}} (F : X ⟶ Y) :
    opFunctor.map ((ihom K).map ((ihom Δ[1]).map F)) ≫ (legsOpIso K Y).hom =
      (legsOpIso K X).hom ≫ (ihom K.op).map ((ihom Δ[1]).map (opFunctor.map F)) := by
  have h1 := (expComparison opFunctor.{u} K).natTrans.naturality ((ihom Δ[1]).map F)
  have h2 : (ihom K.op).map (opFunctor.map ((ihom Δ[1]).map F)) ≫
      (ihom K.op).map (pathOpIso Y).hom =
      (ihom K.op).map (pathOpIso X).hom ≫ (ihom K.op).map ((ihom Δ[1]).map (opFunctor.map F)) :=
    ((ihom K.op).map_comp _ _).symm.trans ((congrArg (ihom K.op).map
      (pathOpIso_naturality F)).trans ((ihom K.op).map_comp _ _))
  exact ((reassoc_of% h1) _).trans ((congrArg
    (fun t => (expComparison opFunctor.{u} K).natTrans.app _ ≫ t) h2).trans
      (Category.assoc _ _ _).symm)

/-- A cocone is determined by its legs and its apex.

Catalogue: qt-def-left-exact-functor. -/
theorem coconeSpace_ext_of_legs_apex {X : SSet.{u}} {q : K ⟶ X}
    {c c' : (coconeSpace q) _⦋0⦌} (h₁ : coconeLegs c = coconeLegs c')
    (h₂ : coconeApex c = coconeApex c') : c = c' := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext <;> apply yonedaEquiv.injective <;>
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exacts [h₁, h₂]

end SSet
