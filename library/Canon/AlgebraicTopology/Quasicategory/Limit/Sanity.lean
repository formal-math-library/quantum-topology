import Canon.AlgebraicTopology.Quasicategory.Limit

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- The empty simplicial set. -/
def limitSanityEmpty : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}

/-- The face `δ 0 : ⦋0⦌ ⟶ ⦋1⦌` is the last vertex. -/
theorem limitSanity_δ_zero :
    (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))

/-- The face `δ 1 : ⦋0⦌ ⟶ ⦋1⦌` is the inclusion `Fin.castSucc`. -/
theorem limitSanity_δ_one :
    (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) =
      SimplexCategory.mkHom ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))

/-- The empty simplicial set is initial. -/
noncomputable def limitSanityEmpty_isInitial : IsInitial limitSanityEmpty.{u} :=
  IsInitial.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ TypeCat.ofHom fun x ↦ PEmpty.elim x
               naturality := fun _ _ _ ↦ by ext x; exact PEmpty.elim x })
    (fun _ _ ↦ by ext _ x; exact PEmpty.elim x)

/-- The empty coproduct of simplicial sets is initial. -/
noncomputable def limitSanity_isInitial_sigmaEmpty :
    IsInitial (∐ fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u})) :=
  IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun i ↦ PEmpty.elim i)
    (fun _ _ ↦ Sigma.hom_ext _ _ fun i ↦ PEmpty.elim i)

/-- Two maps out of `K ⊗ Z` agree when `K` is initial (its simplices are empty). -/
theorem limitSanity_hom_ext_of_isInitial {K Z Y : SSet.{u}} (hK : IsInitial K)
    (f g : K ⊗ Z ⟶ Y) : f = g := by
  ext n x
  exact PEmpty.elim ((fst K Z ≫ hK.to limitSanityEmpty).app n x)

/-- The internal hom out of an initial simplicial set is terminal. -/
noncomputable def limitSanity_isTerminal_ihom_of_isInitial {K : SSet.{u}} (hK : IsInitial K)
    (Y : SSet.{u}) : IsTerminal ((ihom K).obj Y) :=
  IsTerminal.ofUniqueHom (fun Z ↦ curry (fst K Z ≫ hK.to Y))
    (fun _ m ↦ by
      rw [← curry_uncurry m]
      exact congrArg curry (limitSanity_hom_ext_of_isInitial hK _ _))

/-- The internal hom into a terminal simplicial set is terminal. -/
noncomputable def limitSanity_isTerminal_ihom {Q : SSet.{u}} (hQ : IsTerminal Q) (K : SSet.{u}) :
    IsTerminal ((ihom K).obj Q) :=
  IsTerminal.isTerminalObj (ihom K) Q hQ

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def limitSanity_isTerminal_tensor {P Q : SSet.{u}} (hP : IsTerminal P)
    (hQ : IsTerminal Q) : IsTerminal (P ⊗ Q) :=
  IsTerminal.ofUniqueHom (fun Z ↦ lift (hP.from Z) (hQ.from Z))
    (fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hP.hom_ext _ _) (hQ.hom_ext _ _))

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def limitSanity_isTerminal_pullback {A B T : SSet.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (hA : IsTerminal A) (hB : IsTerminal B) (hT : IsTerminal T) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun _ ↦ pullback.lift (hA.from _) (hB.from _) (hT.hom_ext _ _))
    (fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _))

/-- Every vertex of a terminal simplicial set is terminal (its mapping spaces are points). -/
theorem limitSanity_isHomTerminal_of_isTerminal {Q : SSet.{u}} (hQ : IsTerminal Q)
    (v : Q _⦋0⦌) : IsHomTerminal Q v := fun w ↦ by
  have hH : IsTerminal (homSpace Q w v) :=
    limitSanity_isTerminal_pullback _ _ (limitSanity_isTerminal_ihom hQ Δ[1])
      stdSimplex.isTerminalObj₀ (limitSanity_isTerminal_tensor hQ hQ)
  have := isIso_of_isTerminal hH isTerminalTensorUnit (toUnit _)
  exact MorphismProperty.rlp_of_isIso _ _

/-- The cone space of a diagram in a terminal simplicial set is terminal. -/
noncomputable def limitSanity_isTerminal_coneSpace {K X : SSet.{u}} (hX : IsTerminal X)
    (F : K ⟶ X) : IsTerminal (coneSpace F) :=
  have h₁ : IsTerminal ((ihom K).obj ((ihom Δ[1]).obj X)) :=
    limitSanity_isTerminal_ihom (limitSanity_isTerminal_ihom hX _) _
  have h₀ : IsTerminal ((ihom K).obj ((ihom Δ[0]).obj X)) :=
    limitSanity_isTerminal_ihom (limitSanity_isTerminal_ihom hX _) _
  limitSanity_isTerminal_pullback _ _ h₁ hX (limitSanity_isTerminal_tensor h₀ h₀)

/-- Contractibility (`toUnit` a trivial fibration) is invariant under isomorphism. -/
theorem limitSanity_trivialFibrations_toUnit_of_iso {H H' : SSet.{u}} (e : H ≅ H')
    (h : trivialFibrations (toUnit H)) : trivialFibrations (toUnit H') := by
  rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- An isomorphism induces isomorphisms of mapping spaces. -/
instance limitSanity_isIso_homSpace_map {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f]
    (a b : X _⦋0⦌) : IsIso (homSpace.map f a b) := by
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  unfold homSpace.map
  exact pullback.map_isIso _ _ _ _ _ _ _ _ _

/-- Terminal vertices are invariant under isomorphism. -/
theorem limitSanity_isHomTerminal_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomTerminal P v) : IsHomTerminal Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  exact limitSanity_trivialFibrations_toUnit_of_iso (asIso (homSpace.map e.hom w v)) (h w)

/-- Over an initial shape the apex projection `coneSpace F ⟶ X` is an isomorphism. -/
theorem limitSanity_isIso_coneSpace_snd {K X : SSet.{u}} (hK : IsInitial K) (F : K ⟶ X) :
    IsIso (pullback.snd _ _ : coneSpace F ⟶ X) := by
  have h₁ := limitSanity_isTerminal_ihom_of_isInitial hK ((ihom Δ[1]).obj X)
  have h₀ := limitSanity_isTerminal_ihom_of_isInitial hK ((ihom Δ[0]).obj X)
  have : IsIso (lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))) :=
    isIso_of_isTerminal h₁ (limitSanity_isTerminal_tensor h₀ h₀) _
  exact pullback_snd_iso_of_left_iso _ _

/-- Over an initial shape a cone is a limit cone iff its apex is a terminal vertex. -/
theorem limitSanity_isLimitCone_iff_of_isInitial {K X : SSet.{u}} (hK : IsInitial K)
    (F : K ⟶ X) (c : (coneSpace F) _⦋0⦌) : IsLimitCone c ↔ IsHomTerminal X (coneApex c) := by
  have := limitSanity_isIso_coneSpace_snd hK F
  let e := asIso (pullback.snd _ _ : coneSpace F ⟶ X)
  refine ⟨fun h ↦ limitSanity_isHomTerminal_of_iso e h, fun h ↦ ?_⟩
  have h' := limitSanity_isHomTerminal_of_iso e.symm h
  rwa [Iso.symm_hom, coneApex, show (pullback.snd _ _ : coneSpace F ⟶ X) = e.hom from rfl,
    Iso.hom_inv_id_app_apply] at h'

/-- `f : X ⟶ Y` on exponentials, `X^K ⟶ Y^K` (it is `(ihom K).map f`). -/
noncomputable abbrev limitSanityExpMap (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    SimplicialCategory.sHom K X ⟶ SimplicialCategory.sHom K Y :=
  eHomWhiskerLeft SSet K f

/-- `f ∘ -` on `Δ¹`-paths commutes with evaluation at a vertex. -/
theorem limitSanity_evVertex_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (i : Fin 2) :
    limitSanityExpMap Δ[1] f ≫ Y.evVertex i = X.evVertex i ≫ limitSanityExpMap Δ[0] f :=
  eHom_whisker_exchange SSet _ f

/-- The identification `B ≅ B^{Δ⁰}` is natural. -/
theorem limitSanity_toEHom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ Y.toEHomStdSimplexZero = X.toEHomStdSimplexZero ≫ limitSanityExpMap Δ[0] f := by
  have e (B : SSet.{u}) : B.toEHomStdSimplexZero = curry (snd _ _) := by ext n x; rfl
  rw [e, e]
  change f ≫ curry (snd _ _) = curry (snd _ _) ≫ (ihom Δ[0]).map f
  rw [← curry_natural_left, whiskerLeft_snd, ← curry_natural_right]

/-- Postcomposition sends the vertex of a diagram to the vertex of the composite diagram. -/
theorem limitSanity_diagramVertex_map {K X Y : SSet.{u}} (q : K ⟶ X) (g : X ⟶ Y) :
    ((ihom K).map g).app _ (diagramVertex q) = diagramVertex (q ≫ g) := by
  rw [diagramVertex, diagramVertex, ← yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

/-- The map of cone spaces induced by `f : X ⟶ Y`, `c ↦ f ∘ c`. -/
noncomputable def limitSanityConeMap {K X Y : SSet.{u}} (p : K ⟶ X) (f : X ⟶ Y) :
    coneSpace p ⟶ coneSpace (p ≫ f) :=
  pullback.map _ _ _ _ ((ihom K).map (limitSanityExpMap Δ[1] f)) f
    ((ihom K).map (limitSanityExpMap Δ[0] f) ⊗ₘ (ihom K).map (limitSanityExpMap Δ[0] f))
    (by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc,
          lift_fst, lift_snd] <;>
        rw [← Functor.map_comp, ← Functor.map_comp, limitSanity_evVertex_naturality])
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
        rw [← curry_natural_right, Category.assoc, ← limitSanity_toEHom_naturality,
          ← curry_natural_left, whiskerLeft_snd_assoc]
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, comp_const]
        rw [const_comp, limitSanity_diagramVertex_map, Category.assoc,
          ← limitSanity_toEHom_naturality])

/-- The apex of the image cone is the image of the apex. -/
theorem limitSanity_coneApex_map {K X Y : SSet.{u}} (p : K ⟶ X) (f : X ⟶ Y)
    (c : (coneSpace p) _⦋0⦌) :
    coneApex ((limitSanityConeMap p f).app _ c) = f.app _ (coneApex c) := by
  change ((limitSanityConeMap p f ≫ pullback.snd _ _).app _ c) = _
  rw [limitSanityConeMap, pullback.lift_snd]
  rfl

/-- The legs of the image cone are the images of the legs. -/
theorem limitSanity_coneLegs_map {K X Y : SSet.{u}} (p : K ⟶ X) (f : X ⟶ Y)
    (c : (coneSpace p) _⦋0⦌) :
    coneLegs ((limitSanityConeMap p f).app _ c) =
      ((ihom K).map ((ihom Δ[1]).map f)).app _ (coneLegs c) := by
  change ((limitSanityConeMap p f ≫ pullback.fst _ _).app _ c) = _
  rw [limitSanityConeMap, pullback.lift_fst]
  rfl

/-- A cone is determined by its legs and its apex. -/
theorem limitSanity_coneSpace_ext {K X : SSet.{u}} {p : K ⟶ X} {c c' : (coneSpace p) _⦋0⦌}
    (h₁ : coneLegs c = coneLegs c') (h₂ : coneApex c = coneApex c') : c = c' := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext <;> apply yonedaEquiv.injective <;>
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exacts [h₁, h₂]

/-- In a strict bicategory, the mate of the identification `r ≫ 𝟙 = 𝟙 ≫ r` along `l ⊣ r` is
invertible. -/
theorem limitSanity_isIso_mateEquiv_symm_eqToHom {B : Type*} [Bicategory B]
    [Bicategory.Strict B] {c d : B} {l : c ⟶ d} {r : d ⟶ c} (adj : Bicategory.Adjunction l r)
    {g : c ⟶ c} {h : d ⟶ d} (hg : g = 𝟙 c) (hh : h = 𝟙 d) (e : r ≫ g = h ≫ r) :
    IsIso ((Bicategory.mateEquiv adj adj).symm (eqToHom e)) := by
  subst hg hh
  have he : eqToHom e =
      (Bicategory.rightUnitor r).hom ≫ 𝟙 r ≫ (Bicategory.leftUnitor r).inv := by
    simp only [Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, Category.id_comp, eqToHom_trans]
  have h₂ := Bicategory.conjugateEquiv_symm_apply adj adj (𝟙 r)
  rw [Bicategory.conjugateEquiv_symm_id] at h₂
  rw [he]
  have : IsIso ((Bicategory.leftUnitor l).inv ≫
      (Bicategory.mateEquiv adj adj).symm
        ((Bicategory.rightUnitor r).hom ≫ 𝟙 r ≫ (Bicategory.leftUnitor r).inv) ≫
      (Bicategory.rightUnitor l).hom) := by
    rw [← h₂]; infer_instance
  have := IsIso.of_isIso_comp_left (Bicategory.leftUnitor l).inv
    ((Bicategory.mateEquiv adj adj).symm
        ((Bicategory.rightUnitor r).hom ≫ 𝟙 r ≫ (Bicategory.leftUnitor r).inv) ≫
      (Bicategory.rightUnitor l).hom)
  exact IsIso.of_isIso_comp_right _ (Bicategory.rightUnitor l).hom

/-- A commutative square `f ≫ p = q ≫ v` gives `p^* ≫ f^* = v^* ≫ q^*`. -/
theorem limitSanity_res_square {A' A B' B : SSet.{u}} {f : A' ⟶ A} {q : A' ⟶ B'} {p : A ⟶ B}
    {v : B' ⟶ B} (w : f ≫ p = q ≫ v) (C : SSet.{u}) [Quasicategory C] :
    (ObjectProperty.homMk (restrictAlong p C) :
      (⟨(ihom B).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom A).obj C, inferInstance⟩) ≫
        (ObjectProperty.homMk (restrictAlong f C) :
          (⟨(ihom A).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom A').obj C, inferInstance⟩) =
      (ObjectProperty.homMk (restrictAlong v C) :
        (⟨(ihom B).obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom B').obj C, inferInstance⟩) ≫
        (ObjectProperty.homMk (restrictAlong q C) :
          (⟨(ihom B').obj C, inferInstance⟩ : QCat.{u}) ⟶ ⟨(ihom A').obj C, inferInstance⟩) := by
  apply ObjectProperty.hom_ext
  change (pre p).app C ≫ (pre f).app C = (pre v).app C ≫ (pre q).app C
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, w]

/-- The pullback square (6.4.7.1) after `op`. -/
theorem limitSanity_slice_square {A B : SSet.{u}} (f : A ⟶ B) (b : B _⦋0⦌) :
    opFunctor.map (pullback.fst (vertexSlice.π B b) f) ≫ opFunctor.map (vertexSlice.π B b) =
      opFunctor.map (pullback.snd (vertexSlice.π B b) f) ≫ opFunctor.map f := by
  rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]

/-- Evaluating the constant diagram `c_I(a)` at any vertex `i` of `I` returns `a`.
Catalogue: ht-con-constant-diagram-functor. -/
theorem constDiagram_comp_evalAt (I A : SSet.{u}) (i : I _⦋0⦌) :
    constDiagram I A ≫ evalAt A i = 𝟙 A := by
  rw [constDiagram, evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const i : A ⟶ I) (curry (snd I A)) =
      lift (const i : A ⟶ I) (𝟙 A) ≫ (I ◁ curry (snd I A)) by
        rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- The constant diagram `Δ⁰ ⟶ Δ¹` at the vertex `1`, evaluated at the vertex of `Δ⁰`, is `1`.
Catalogue: ht-con-constant-diagram-functor. -/
theorem constDiagram_evalAt_stdSimplex (i : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (evalAt Δ[1] i).app _ ((constDiagram (Δ[0] : SSet.{u}) Δ[1]).app _
      (stdSimplex.obj₀Equiv.symm 1)) = stdSimplex.obj₀Equiv.symm 1 := by
  rw [← NatTrans.comp_app_apply, constDiagram_comp_evalAt]
  rfl

/-- The projection `A/F ⟶ A` is the second projection of the pullback.
Catalogue: ht-con-slice-over-a-diagram. -/
theorem diagramSlice_π_eq {I A : SSet.{u}} (F : I ⟶ A) :
    diagramSlice.π F = pullback.snd _ _ := rfl

/-- The natural transformation of a cone is the underlying edge of its image in `Hom(I, A)/F`.
Catalogue: ht-def-cone. -/
theorem diagramSlice_coneEdge_eq {I A : SSet.{u}} {F : I ⟶ A} (c : (diagramSlice F) _⦋0⦌) :
    diagramSlice.coneEdge c = ((pullback.fst _ _ : diagramSlice F ⟶ _).app _ c).1 := rfl

/-- The natural transformation `λ` of a cone over `F` ends at `F`.
Catalogue: ht-def-cone, ht-con-slice-over-a-diagram. -/
theorem diagramSlice_coneEdge_target {I A : SSet.{u}} {F : I ⟶ A}
    (c : (diagramSlice F) _⦋0⦌) :
    ((ihom I).obj A).δ 0 (diagramSlice.coneEdge c) = diagramVertex F := by
  change ((ihom I).obj A).map (SimplexCategory.δ 0).op _ = _
  rw [limitSanity_δ_zero]
  exact ((pullback.fst _ _ : diagramSlice F ⟶ _).app _ c).2

/-- The natural transformation `λ` of a cone with apex `a` starts at the constant diagram
`c_I(a)`.
Catalogue: ht-def-cone, ht-con-slice-over-a-diagram. -/
theorem diagramSlice_coneEdge_source {I A : SSet.{u}} {F : I ⟶ A}
    (c : (diagramSlice F) _⦋0⦌) :
    ((ihom I).obj A).δ 1 (diagramSlice.coneEdge c) =
      (constDiagram I A).app _ ((diagramSlice.π F).app _ c) := by
  have h := congr_arg (fun φ => φ.app (Opposite.op ⦋0⦌) c)
    (pullback.condition (f := vertexSlice.π ((ihom I).obj A) (diagramVertex F))
      (g := constDiagram I A))
  simp only [NatTrans.comp_app_apply] at h
  change ((ihom I).obj A).map (SimplexCategory.δ 1).op _ = _
  rw [limitSanity_δ_one]
  exact h

/-- The empty ∞-category has no cones over its (empty) diagram: `A/F` is empty when `A` is.
Catalogue: ht-con-slice-over-a-diagram. -/
theorem diagramSlice_isEmpty :
    IsEmpty ((diagramSlice (𝟙 limitSanityEmpty.{u})) _⦋0⦌) :=
  ⟨fun c ↦ PEmpty.elim ((diagramSlice.π _).app _ c)⟩

/-- The empty ∞-category has no limit of the empty diagram (no final object).
Catalogue: ht-def-i-indexed-co-limits-exist. -/
theorem not_hasFatLimitsOfShape_empty :
    ¬ HasFatLimitsOfShape limitSanityEmpty.{u} limitSanityEmpty.{u} := by
  intro h
  obtain ⟨c, -⟩ := h (𝟙 _)
  exact PEmpty.elim (coneApex c)

/-- The empty ∞-category has, vacuously, all limits of type `Δ⁰`.
Catalogue: ht-def-i-indexed-co-limits-exist. -/
theorem hasFatLimitsOfShape_point_empty :
    HasFatLimitsOfShape (Δ[0] : SSet.{u}) limitSanityEmpty.{u} :=
  fun F ↦ PEmpty.elim (F.app _ (stdSimplex.obj₀Equiv.symm 0))

/-- The point `Δ⁰` has limits of every shape: each cone space over it is a point, whose vertex
is terminal.
Catalogue: ht-def-i-indexed-co-limits-exist. -/
theorem hasFatLimitsOfShape_stdSimplex (K : SSet.{u}) :
    HasFatLimitsOfShape K (Δ[0] : SSet.{u}) := fun F ↦
  have hC := limitSanity_isTerminal_coneSpace stdSimplex.isTerminalObj₀ F
  ⟨yonedaEquiv (hC.from Δ[0]), limitSanity_isHomTerminal_of_isTerminal hC _⟩

/-- Cisinski, Example 6.2.8: `X` has limits of the empty shape iff it has a terminal vertex
(a cone over the empty diagram is only an apex, and it is a limit iff the apex is terminal).
Catalogue: ht-def-i-indexed-co-limits-exist. -/
theorem hasFatLimitsOfShape_empty_iff (X : SSet.{u}) :
    HasFatLimitsOfShape limitSanityEmpty.{u} X ↔ ∃ v : X _⦋0⦌, IsHomTerminal X v := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h (limitSanityEmpty_isInitial.to X)
    exact ⟨coneApex c,
      (limitSanity_isLimitCone_iff_of_isInitial limitSanityEmpty_isInitial _ c).1 hc⟩
  · rintro ⟨v, hv⟩ F
    have := limitSanity_isIso_coneSpace_snd limitSanityEmpty_isInitial F
    let e := asIso (pullback.snd _ _ : coneSpace F ⟶ X)
    refine ⟨e.inv.app _ v,
      (limitSanity_isLimitCone_iff_of_isInitial limitSanityEmpty_isInitial F _).2 ?_⟩
    rwa [coneApex, show (pullback.snd _ _ : coneSpace F ⟶ X) = e.hom from rfl,
      Iso.inv_hom_id_app_apply]

/-- The empty ∞-category has no colimit of the empty diagram (no initial object).
Catalogue: ht-def-i-indexed-co-limits-exist. -/
theorem not_hasFatColimitsOfShape_emptySSet :
    ¬ HasFatColimitsOfShape limitSanityEmpty.{u} limitSanityEmpty.{u} := by
  intro h
  obtain ⟨c, -⟩ := h (𝟙 _)
  exact PEmpty.elim (coconeApex c)

/-- The empty ∞-category has, vacuously, all colimits of type `Δ⁰`.
Catalogue: ht-def-i-indexed-co-limits-exist. -/
theorem hasFatColimitsOfShape_point_emptySSet :
    HasFatColimitsOfShape (Δ[0] : SSet.{u}) limitSanityEmpty.{u} :=
  fun F ↦ PEmpty.elim (F.app _ (stdSimplex.obj₀Equiv.symm 0))

/-- The empty ∞-category is not complete.
Catalogue: ht-def-complete-cocomplete-category. -/
theorem not_isComplete_empty : ¬ IsComplete.{u} limitSanityEmpty.{u} :=
  fun h ↦ not_hasFatLimitsOfShape_empty (h _ fun _ ↦ small_self _)

/-- A complete ∞-category has limits of the empty diagram (a final object).
Catalogue: ht-def-complete-cocomplete-category. -/
theorem IsComplete.hasFatLimitsOfShape_empty {X : SSet.{u}} (h : IsComplete.{u} X) :
    HasFatLimitsOfShape limitSanityEmpty.{u} X :=
  h _ fun _ ↦ small_self _

/-- The point `Δ⁰` is complete, for every universe of smallness.
Catalogue: ht-def-complete-cocomplete-category. -/
theorem isComplete_stdSimplex : IsComplete.{w} (Δ[0] : SSet.{u}) :=
  fun K _ ↦ hasFatLimitsOfShape_stdSimplex K

/-- At `w = u` every simplicial set is small: completeness is having limits of every shape, not
only of the empty one.
Catalogue: ht-def-complete-cocomplete-category. -/
theorem isComplete_iff (X : SSet.{u}) :
    IsComplete.{u} X ↔ ∀ K : SSet.{u}, HasFatLimitsOfShape K X :=
  ⟨fun h K ↦ h K fun _ ↦ small_self _, fun h K _ ↦ h K⟩

/-- `G` sends `c` to a limit iff the image cone `G ∘ c` (apex `G(apex c)`, legs `G ∘ legs c`) is a
limit cone over `p ≫ G`.
Catalogue: ht-def-limit-preserving-functor. -/
theorem mapsToLimit_iff {K X Y : SSet.{u}} (G : X ⟶ Y) {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) :
    MapsToLimit G c ↔ IsLimitCone ((limitSanityConeMap p G).app _ c) := by
  constructor
  · rintro ⟨c', h₁, h₂, h₃⟩
    rwa [limitSanity_coneSpace_ext (h₂.trans (limitSanity_coneLegs_map p G c).symm)
      (h₁.trans (limitSanity_coneApex_map p G c).symm)] at h₃
  · exact fun h ↦ ⟨_, limitSanity_coneApex_map p G c, limitSanity_coneLegs_map p G c, h⟩

/-- The identity sends a limit cone to a limit cone.
Catalogue: ht-def-limit-preserving-functor. -/
theorem mapsToLimit_id {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
    (hc : IsLimitCone c) : MapsToLimit (𝟙 X) c := by
  unfold MapsToLimit
  rw [Category.comp_id]
  exact ⟨c, rfl, by simp only [CategoryTheory.Functor.map_id]; rfl, hc⟩

/-- The map `Δ¹ ⟶ Δ⁰` sends every cone over a vertex of `Δ¹`, limit or not, to a limit.
Catalogue: ht-def-limit-preserving-functor. -/
theorem mapsToLimit_stdSimplex_one (p : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (c : (coneSpace p) _⦋0⦌) :
    MapsToLimit (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) c :=
  (mapsToLimit_iff _ c).2 (limitSanity_isHomTerminal_of_isTerminal
    (limitSanity_isTerminal_coneSpace stdSimplex.isTerminalObj₀ _) _)

/-- The identity commutes with limits of every type.
Catalogue: ht-def-limit-preserving-functor. -/
theorem preservesFatLimitsOfShape_id (K X : SSet.{u}) : PreservesFatLimitsOfShape K (𝟙 X) :=
  fun _ c hc ↦ mapsToLimit_id c hc

/-- The identity of `Δ¹` commutes with limits of type `Δ⁰`.
Catalogue: ht-def-limit-preserving-functor. -/
theorem preservesFatLimitsOfShape_id_stdSimplex :
    PreservesFatLimitsOfShape (Δ[0] : SSet.{u}) (𝟙 (Δ[1] : SSet.{u})) :=
  preservesFatLimitsOfShape_id _ _

/-- A map out of the empty ∞-category commutes with limits of every type, vacuously.
Catalogue: ht-def-limit-preserving-functor. -/
theorem preservesFatLimitsOfShape_of_emptySSet (K : SSet.{u}) {Y : SSet.{u}}
    (G : limitSanityEmpty.{u} ⟶ Y) : PreservesFatLimitsOfShape K G :=
  fun _ c _ ↦ PEmpty.elim (coneApex c)

/-- The discrete diagram of a family is the map out of the coproduct given by the family.
Catalogue: ht-def-product-and-coproduct-of-a-family-of-objects. -/
theorem discreteDiagram_eq_desc {ι : Type u} {X : SSet.{u}} (x : ι → X _⦋0⦌) :
    discreteDiagram x = Sigma.desc fun i ↦ yonedaEquiv.symm (x i) := rfl

/-- The discrete diagram of `x` sends the `i`-th point to `x i`.
Catalogue: ht-def-product-and-coproduct-of-a-family-of-objects. -/
theorem discreteDiagram_ι {ι : Type u} {X : SSet.{u}} (x : ι → X _⦋0⦌) (i : ι) :
    yonedaEquiv (Sigma.ι (fun _ : ι ↦ (Δ[0] : SSet.{u})) i ≫ discreteDiagram x) = x i := by
  rw [discreteDiagram, Sigma.ι_desc, Equiv.apply_symm_apply]

/-- The discrete diagram of the pair of vertices `(0, 1)` of `Δ¹` sends the second point to `1`.
Catalogue: ht-def-product-and-coproduct-of-a-family-of-objects. -/
theorem discreteDiagram_ι_stdSimplex :
    yonedaEquiv (Sigma.ι (fun _ : ULift.{u} (Fin 2) ↦ (Δ[0] : SSet.{u})) ⟨1⟩ ≫
      discreteDiagram (X := Δ[1]) fun j ↦ stdSimplex.obj₀Equiv.symm j.down) =
        stdSimplex.obj₀Equiv.symm 1 :=
  discreteDiagram_ι _ _

/-- A product of the empty family is a terminal vertex: a cone over the empty discrete diagram
is a limit cone iff its apex is terminal.
Catalogue: ht-def-product-and-coproduct-of-a-family-of-objects. -/
theorem isLimitCone_discreteDiagram_empty_iff {X : SSet.{u}} (x : PEmpty.{u + 1} → X _⦋0⦌)
    (c : (coneSpace (discreteDiagram x)) _⦋0⦌) : IsLimitCone c ↔ IsHomTerminal X (coneApex c) :=
  limitSanity_isLimitCone_iff_of_isInitial limitSanity_isInitial_sigmaEmpty _ c

/-- Restriction along the identity is the identity.
Catalogue: ht-def-kan-extension. -/
theorem restrictAlong_id (B C : SSet.{u}) : restrictAlong (𝟙 B) C = 𝟙 _ := by
  rw [restrictAlong, pre_id, NatTrans.id_app]

/-- Restriction is contravariantly functorial: `(f ≫ g)^* = g^* ≫ f^*`.
Catalogue: ht-def-kan-extension. -/
theorem restrictAlong_comp {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) (C : SSet.{u}) :
    restrictAlong (f ≫ g) C = restrictAlong g C ≫ restrictAlong f C := by
  rw [restrictAlong, restrictAlong, restrictAlong, pre_map, NatTrans.comp_app]

/-- A vertex of `A/b` is a vertex `a` of `A` with an edge ending at `b`.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-and-its-base-change-map. -/
theorem sliceAlong_edge_target {A B : SSet.{u}} (f : A ⟶ B) (b : B _⦋0⦌)
    (c : (sliceAlong f b) _⦋0⦌) :
    B.δ 0 ((pullback.fst _ _ : sliceAlong f b ⟶ _).app _ c).1 = b := by
  change B.map (SimplexCategory.δ 0).op _ = _
  rw [limitSanity_δ_zero]
  exact ((pullback.fst _ _ : sliceAlong f b ⟶ _).app _ c).2

/-- The edge of a vertex `(a, e)` of `A/b` starts at `f(a)`.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-and-its-base-change-map. -/
theorem sliceAlong_edge_source {A B : SSet.{u}} (f : A ⟶ B) (b : B _⦋0⦌)
    (c : (sliceAlong f b) _⦋0⦌) :
    B.δ 1 ((pullback.fst _ _ : sliceAlong f b ⟶ _).app _ c).1 =
      f.app _ ((pullback.snd _ _ : sliceAlong f b ⟶ A).app _ c) := by
  have h := congr_arg (fun φ => φ.app (Opposite.op ⦋0⦌) c)
    (pullback.condition (f := vertexSlice.π B b) (g := f))
  simp only [NatTrans.comp_app_apply] at h
  change B.map (SimplexCategory.δ 1).op _ = _
  rw [limitSanity_δ_one]
  exact h

/-- `A/b` is empty when `A` is.
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-and-its-base-change-map. -/
theorem sliceAlong_isEmpty (f : limitSanityEmpty.{u} ⟶ Δ[0]) (b : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsEmpty ((sliceAlong f b) _⦋0⦌) :=
  ⟨fun c ↦ PEmpty.elim ((pullback.snd _ _ : sliceAlong f b ⟶ _).app _ c)⟩

/-- The base change map `q_! f^* ⟶ v^* p_!` is the mate of the identification
`p^* ≫ f^* = v^* ≫ q^*`.
Catalogue: ht-con-base-change-map-for-kan-extensions-pushforwards. -/
theorem leftBaseChange_mate {A' A B' B : SSet.{u}} {f : A' ⟶ A} {q : A' ⟶ B'} {p : A ⟶ B}
    {v : B' ⟶ B} (w : f ≫ p = q ≫ v) (C : SSet.{u}) [Quasicategory C]
    (P : LeftKanExtension p C) (Q : LeftKanExtension q C) :
    Bicategory.mateEquiv P.adj Q.adj (leftBaseChange w C P Q) =
      eqToHom (limitSanity_res_square w C) :=
  Equiv.apply_symm_apply _ _

/-- Cisinski (6.4.2.2), in adjunct form: transposed along `q_! ⊣ q^*` (through its unit), the base
change map `q_! f^* ⟶ v^* p_!` is the square `p^* f^* = v^* q^*` transposed along `p_! ⊣ p^*`
(through its counit).
Catalogue: ht-con-base-change-map-for-kan-extensions-pushforwards. -/
theorem leftBaseChange_homEquiv {A' A B' B : SSet.{u}} {f : A' ⟶ A} {q : A' ⟶ B'}
    {p : A ⟶ B} {v : B' ⟶ B} (w : f ≫ p = q ≫ v) (C : SSet.{u}) [Quasicategory C]
    (P : LeftKanExtension p C) (Q : LeftKanExtension q C) :
    Q.adj.homEquiv₂ (leftBaseChange w C P Q) ≫ (Bicategory.associator _ _ _).hom =
      P.adj.homEquiv₁.symm (eqToHom (limitSanity_res_square w C)) :=
  ((Bicategory.mateEquiv_eq_iff _ _ _ _).1 (Equiv.apply_symm_apply _ _)).symm

/-- The base change map of the identity square (`f = 𝟙`, `v = 𝟙`, one left Kan extension `p_!`)
is invertible.
Catalogue: ht-con-base-change-map-for-kan-extensions-pushforwards. -/
theorem isIso_leftBaseChange_id {A B : SSet.{u}} (p : A ⟶ B) (C : SSet.{u}) [Quasicategory C]
    (P : LeftKanExtension p C) :
    IsIso (leftBaseChange (f := 𝟙 A) (q := p) (p := p) (v := 𝟙 B)
      (by rw [Category.id_comp, Category.comp_id]) C P P) :=
  limitSanity_isIso_mateEquiv_symm_eqToHom P.adj
    (by apply ObjectProperty.hom_ext; exact restrictAlong_id A C)
    (by apply ObjectProperty.hom_ext; exact restrictAlong_id B C) _

/-- The base change map `f_*(F)/b ⟶ (f/b)_*(F/b)` is the mate of the identification of the two
restrictions along the square (6.4.7.1).
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-and-its-base-change-map. -/
theorem sliceBaseChange_mate {A B : SSet.{u}} (f : A ⟶ B) (b : B _⦋0⦌) (C : SSet.{u})
    [Quasicategory C] (U : RightKanExtension (opFunctor.map f) C)
    (U' : RightKanExtension (opFunctor.map (pullback.fst (vertexSlice.π B b) f)) C) :
    (Bicategory.mateEquiv U.adj U'.adj).symm (sliceBaseChange f b C U U') =
      eqToHom (limitSanity_res_square (limitSanity_slice_square f b) C) :=
  Equiv.symm_apply_apply _ _

/-- Cisinski (6.4.7.4), in adjunct form: transposed along `f^* ⊣ f_*` (through its counit), the
base change map `f_* q^* ⟶ p^* (f/b)_*` is the square `q^* (f/b)^* = f^* p^*` transposed along
`(f/b)^* ⊣ (f/b)_*` (through its unit).
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-and-its-base-change-map. -/
theorem sliceBaseChange_homEquiv {A B : SSet.{u}} (f : A ⟶ B) (b : B _⦋0⦌)
    (C : SSet.{u}) [Quasicategory C] (U : RightKanExtension (opFunctor.map f) C)
    (U' : RightKanExtension (opFunctor.map (pullback.fst (vertexSlice.π B b) f)) C) :
    U.adj.homEquiv₁.symm (sliceBaseChange f b C U U') =
      U'.adj.homEquiv₂ (eqToHom (limitSanity_res_square (limitSanity_slice_square f b) C)) ≫
        (Bicategory.associator _ _ _).hom :=
  (Bicategory.mateEquiv_eq_iff _ _ _ _).1 rfl

/-- The base change map does not depend on the chosen `(f/b)_*`: for two right Kan extensions
`U'`, `U''` of `f/b`, it changes by the canonical comparison `U'.obj ⟶ U''.obj` (the conjugate of
the identity of `(f/b)^*`).
Catalogue: ht-con-restriction-of-a-presheaf-to-a-slice-and-its-base-change-map. -/
theorem sliceBaseChange_conjugate {A B : SSet.{u}} (f : A ⟶ B) (b : B _⦋0⦌) (C : SSet.{u})
    [Quasicategory C] (U : RightKanExtension (opFunctor.map f) C)
    (U' U'' : RightKanExtension (opFunctor.map (pullback.fst (vertexSlice.π B b) f)) C) :
    sliceBaseChange f b C U U'' =
      sliceBaseChange f b C U U' ≫
        Bicategory.whiskerLeft _ (Bicategory.conjugateEquiv U'.adj U''.adj (𝟙 _)) := by
  have h := Bicategory.mateEquiv_conjugateEquiv_vcomp U.adj U'.adj U''.adj
    (eqToHom (limitSanity_res_square (limitSanity_slice_square f b) C)) (𝟙 _)
  simp only [Bicategory.leftAdjointSquareConjugate.vcomp,
    Bicategory.rightAdjointSquareConjugate.vcomp] at h
  erw [Bicategory.whiskerLeft_id, Category.id_comp] at h
  exact h

end SSet
