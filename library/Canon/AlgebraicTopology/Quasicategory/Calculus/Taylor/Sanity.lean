import Canon.AlgebraicTopology.Quasicategory.Calculus.Taylor

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

namespace SSet

namespace TaylorSanity

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminal_tensor_of_isTerminal {A B : SSet.{u}} (hA : IsTerminal A)
    (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun Y ↦ lift (hA.from Y) (hB.from Y))
    fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminal_pullback {A B Z : SSet.{u}} (f : A ⟶ Z) (g : B ⟶ Z) (hA : IsTerminal A)
    (hB : IsTerminal B) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Y ↦ pullback.lift (hA.from Y) (hB.from Y) (hZ.hom_ext _ _))
    fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hB.hom_ext _ _)

/-- `(X^L)^K` is terminal when `X` is. -/
noncomputable def isTerminal_ihom {X : SSet.{u}} (hX : IsTerminal X) (K L : SSet.{u}) :
    IsTerminal ((ihom K).obj ((ihom L).obj X)) :=
  (hX.isTerminalObj (ihom L)).isTerminalObj (ihom K)

/-- Mapping spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminal_homSpace {X : SSet.{u}} (hX : IsTerminal X) (x y : X _⦋0⦌) :
    IsTerminal (homSpace X x y) := by
  unfold homSpace
  exact isTerminal_pullback _ _ (hX.isTerminalObj (ihom Δ[1])) stdSimplex.isTerminalObj₀
    (isTerminal_tensor_of_isTerminal hX hX)

/-- The map from a terminal simplicial set to the unit is a trivial fibration. -/
lemma trivialFibrations_toUnit {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a terminal simplicial set is a terminal vertex. -/
lemma isHomTerminal_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomTerminal X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX w v)

/-- Every vertex of a terminal simplicial set is an initial vertex. -/
lemma isHomInitial_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (v : X _⦋0⦌) :
    IsHomInitial X v :=
  fun w ↦ trivialFibrations_toUnit (isTerminal_homSpace hX v w)

/-- A terminal simplicial set has at most one simplex in each degree. -/
lemma excisive_subsingleton_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X)
    (m : SimplexCategory) :
    Subsingleton (X.obj (op m)) :=
  ⟨fun _ _ ↦ yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

/-- The cocone space of a diagram in a terminal simplicial set is terminal. -/
noncomputable def isTerminal_coconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor_of_isTerminal (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- A vertex lies in a full subcomplex iff it satisfies the defining predicate. -/
lemma mem_fullSubcomplex_zero {Y : SSet.{u}} {S : Y _⦋0⦌ → Prop} {v : Y _⦋0⦌} :
    v ∈ (fullSubcomplex Y S).obj (op ⦋0⦌) ↔ S v := by
  constructor
  · intro h
    have h' : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, S (Y.map f.op v) := h
    simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h' (𝟙 _)
  · intro h
    have h' : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, S (Y.map f.op v) := fun f ↦ by
      rw [Subsingleton.elim f (𝟙 _)]
      simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h
    exact h'

/-- A constant map takes its value at every vertex. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp only [op_id, CategoryTheory.Functor.map_id, id_apply]
  exact key _

/-- `homOfVertex` inverts `diagramVertex`. -/
lemma homOfVertex_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) :
    homOfVertex (diagramVertex p) = p := by
  simp only [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- In a terminal simplicial set every poset diagram is a colimit diagram. -/
lemma isColimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (t : P) (ht : ∀ a ∈ A, a ≤ t) : IsColimitOver q A t ht := by
  let hC := isTerminal_coconeSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomInitial_of_isTerminal hC _⟩
  exact (excisive_subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

/-- Restriction of exponentials is precomposition. -/
theorem curry_eHomWhiskerRight_eq {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The constant map `B ⟶ B^{Δ⁰}` is `curry snd`. -/
theorem toEHomStdSimplexZero_eq_curry (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

/-- The leg condition `ev_i ∘ legs = apex` of a cone or cocone, uncurried. -/
theorem evVertex_cond_apex {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X)) (α : W ⟶ X)
    (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = α ≫ curry (snd K X ≫ X.toEHomStdSimplexZero)) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ snd K W ≫ α := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight_eq, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  rw [← uncurry_natural_right, h, uncurry_natural_left, uncurry_curry, whiskerLeft_snd_assoc,
    toEHomStdSimplexZero_eq_curry]
  refine (Category.assoc _ _ _).symm.trans ((curry_natural_left _ _).symm.trans (congrArg curry ?_))
  exact (whiskerLeft_snd _ _).trans (Category.assoc _ _ _).symm

/-- The leg condition `ev_i ∘ legs = p` of a cone or cocone, uncurried. -/
theorem evVertex_cond_diagram {K X W : SSet.{u}} (ℓ : W ⟶ (ihom K).obj (sHom Δ[1] X)) (α : W ⟶ X)
    (p : K ⟶ X) (i : Fin 2)
    (h : ℓ ≫ (ihom K).map (X.evVertex i) = α ≫ const (diagramVertex (p ≫ X.toEHomStdSimplexZero))) :
    (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ W) ≫
      uncurry (uncurry ℓ) = snd Δ[0] (K ⊗ W) ≫ fst K W ≫ p := by
  apply curry_injective
  rw [← curry_eHomWhiskerRight_eq, curry_uncurry]
  change uncurry ℓ ≫ X.evVertex i = _
  have hc : (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) : W ⟶ (ihom K).obj _) =
      curry (fst K W ≫ p ≫ X.toEHomStdSimplexZero) := by
    rw [show (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) : W ⟶ (ihom K).obj _) =
        stdSimplex.isTerminalObj₀.from W ≫ const (diagramVertex (p ≫ X.toEHomStdSimplexZero))
        from (comp_const _ _).symm, ← yonedaEquiv_symm_zero, diagramVertex,
      Equiv.symm_apply_apply, ← curry_natural_left, whiskerLeft_fst_assoc]
  rw [comp_const] at h
  rw [← uncurry_natural_right, h, hc, uncurry_curry, toEHomStdSimplexZero_eq_curry]
  refine (Category.assoc _ _ _).symm.trans ((curry_natural_left _ _).symm.trans (congrArg curry ?_))
  exact (whiskerLeft_snd _ _).trans (Category.assoc _ _ _).symm

/-- A map into the nerve of a poset is determined by its values on vertices. -/
theorem hom_ext_nerve_of_vertices {Y : SSet.{u}} {P : Type u} [PartialOrder P] {f g : Y ⟶ nerve P}
    (h : ∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) : f = g := by
  ext d y k
  induction d using Opposite.rec with | op d => ?_
  have := congrArg (fun s : (nerve P) _⦋0⦌ ↦ s.obj 0)
    (h (Y.map (SimplexCategory.const ⦋0⦌ d k).op y))
  simp only [NatTrans.naturality_apply] at this
  exact this

/-- Along `Δ¹ × Z ⟶ N(P)`, the value at `(0, z)` is below the value at `(1, z)`. -/
theorem le_of_stdSimplex_one_tensor {Z : SSet.{u}} {P : Type u} [PartialOrder P]
    (M : Δ[1] ⊗ Z ⟶ nerve P) (z : Z _⦋0⦌) :
    (M.app _ (stdSimplex.obj₀Equiv.symm 0, z)).obj 0 ≤
      (M.app _ (stdSimplex.obj₀Equiv.symm 1, z)).obj 0 := by
  let e : ((Δ[1] : SSet.{u}) ⊗ Z) _⦋1⦌ :=
    (stdSimplex.objMk OrderHom.id, Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
  have key (j : Fin 2) :
      (M.app _ e).obj j = (M.app _ (stdSimplex.obj₀Equiv.symm j, z)).obj 0 := by
    have he : ((Δ[1] : SSet.{u}) ⊗ Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e =
        (stdSimplex.obj₀Equiv.symm j, z) := by
      refine Prod.ext (stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl) ?_
      change Z.map _ (Z.map _ z) = z
      rw [← Functor.map_comp_apply, Subsingleton.elim (_ ≫ _) (𝟙 _),
        Functor.map_id_apply]
    rw [← he, NatTrans.naturality_apply]
    rfl
  rw [← key 0, ← key 1]
  exact leOfHom ((M.app _ e).map (homOfLE (by decide)))

/-- A vertex of `N(0 < 1)` below `0` is `0`. -/
theorem eq_zero_of_obj_le_zero {s : (nerve (Fin 2)) _⦋0⦌} (h : s.obj 0 ≤ 0) :
    s = nerveEquiv.symm 0 := by
  ext k
  fin_cases k
  exact le_antisymm h (Fin.zero_le _)

/-- Over a constant diagram at `0` in `N(0 < 1)`, every map to the cone space has its legs
constant at `0`. -/
theorem coneSpace_const_zero_legs {K W : SSet.{0}}
    (x : W ⟶ coneSpace (const (nerveEquiv.symm (0 : Fin 2)) : K ⟶ nerve (Fin 2))) :
    uncurry (uncurry (x ≫ pullback.fst _ _)) = const (nerveEquiv.symm 0) := by
  have hcond := x ≫= pullback.condition
  have h1 := evVertex_cond_diagram (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) _ 1
    (by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hcond)
  have hv (k : K _⦋0⦌) (w : W _⦋0⦌) :
      (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm 1, (k, w)) =
        nerveEquiv.symm 0 := by
    have e : ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ▷ (K ⊗ W)).app _
        (stdSimplex.obj₀Equiv.symm 0, (k, w)) = (stdSimplex.obj₀Equiv.symm 1, (k, w)) :=
      Prod.ext (const_app_zero (X := (Δ[0] : SSet.{0})) (Y := Δ[1]) _
        (stdSimplex.obj₀Equiv.symm 0)) rfl
    refine Eq.trans (congrArg (fun y ↦ (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ y)
      e.symm) ?_
    exact (congrArg (fun f ↦ f.app _ (stdSimplex.obj₀Equiv.symm 0, (k, w))) h1).trans
      (const_app_zero _ _)
  apply hom_ext_nerve_of_vertices
  rintro ⟨i, k, w⟩
  refine (?_ : _ = nerveEquiv.symm (0 : Fin 2)).trans
    (const_app_zero (Y := nerve (Fin 2)) _ _).symm
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · exact eq_zero_of_obj_le_zero ((le_of_stdSimplex_one_tensor
      (uncurry (uncurry (x ≫ pullback.fst _ _))) (k, w)).trans
      (congrArg (fun s : (nerve (Fin 2)) _⦋0⦌ ↦ s.obj 0) (hv k w)).le)
  · exact hv k w

/-- Over a constant diagram at `0` in `N(0 < 1)` with a vertex, every map to the cone space has
apex constant at `0`. -/
theorem coneSpace_const_zero_apex {K W : SSet.{0}} (k : K _⦋0⦌)
    (x : W ⟶ coneSpace (const (nerveEquiv.symm (0 : Fin 2)) : K ⟶ nerve (Fin 2))) :
    x ≫ pullback.snd _ _ = const (nerveEquiv.symm 0) := by
  have hcond := x ≫= pullback.condition
  have h0 := evVertex_cond_apex (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) 0
    (by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hcond)
  replace h0 := (congrArg (_ ≫ ·) (coneSpace_const_zero_legs x)).symm.trans h0
  erw [comp_const] at h0
  have e : (lift (const (stdSimplex.obj₀Equiv.symm 0)) (lift (const k) (𝟙 W)) :
      W ⟶ Δ[0] ⊗ (K ⊗ W)) ≫ snd _ _ ≫ snd _ _ ≫ x ≫ pullback.snd _ _ = x ≫ pullback.snd _ _ := by
    rw [lift_snd_assoc, lift_snd_assoc, Category.id_comp]
  rw [← e, ← h0]
  erw [comp_const]

/-- The legs of a cone or cocone, uncurried twice. -/
theorem legsMap_eq {K X : SSet.{u}} (v : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌) :
    legsMap v = Δ[1] ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      uncurry (uncurry (yonedaEquiv.symm v)) := by
  rw [legsMap, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← uncurry_eq]

/-- The map `X ⟶ X^{Δ¹}` to constant paths. -/
noncomputable abbrev constPathMap (X : SSet.{u}) : X ⟶ sHom Δ[1] X :=
  X.toEHomStdSimplexZero ≫ eHomWhiskerRight SSet (stdSimplex.isTerminalObj₀.from Δ[1]) X

/-- A constant path evaluates to its value at either end. -/
lemma constPathMap_evVertex (X : SSet.{u}) (i : Fin 2) :
    constPathMap X ≫ X.evVertex i = X.toEHomStdSimplexZero := by
  rw [constPathMap, evVertex, Category.assoc, ← eHomWhiskerRight_comp,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), eHomWhiskerRight_id, Category.comp_id]

/-- The constant cone over a constant diagram at `x`, with apex `x`. -/
noncomputable def constCone {K X : SSet.{u}} (x : X _⦋0⦌) :
    Δ[0] ⟶ coneSpace (const x : K ⟶ X) :=
  pullback.lift (curry (const x ≫ constPathMap X)) (const x) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← curry_natural_right,
        ← curry_natural_left, whiskerLeft_snd_assoc, Category.assoc, constPathMap_evVertex,
        ← Category.assoc, comp_const]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← curry_natural_right,
        Category.assoc, constPathMap_evVertex, comp_const, diagramVertex, ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, ← Category.assoc, comp_const])

/-- Over a constant diagram at `0` in `N(0 < 1)` with a vertex, the cone space is final. -/
noncomputable def isTerminalConeSpaceConstZero {K : SSet.{0}} (k : K _⦋0⦌) :
    IsTerminal (coneSpace (const (nerveEquiv.symm (0 : Fin 2)) : K ⟶ nerve (Fin 2))) :=
  IsTerminal.ofUniqueHom (fun W ↦ stdSimplex.isTerminalObj₀.from W ≫ constCone _)
    fun _ a ↦ pullback.hom_ext
      (uncurry_injective (uncurry_injective
        ((coneSpace_const_zero_legs a).trans (coneSpace_const_zero_legs _).symm)))
      ((coneSpace_const_zero_apex k a).trans (coneSpace_const_zero_apex k _).symm)

/-- A constant diagram at `0` in `N(0 < 1)` is a limit diagram over every nonempty `A`. -/
theorem isLimitOver_const_zero {P : Type} [Preorder P] (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a)
    (a : A) :
    IsLimitOver (const (nerveEquiv.symm (0 : Fin 2)) : nerve P ⟶ nerve (Fin 2)) A b hb := by
  unfold IsLimitOver
  erw [comp_const, comp_const]
  refine ⟨yonedaEquiv (constCone _), ?_, ?_,
    isHomTerminal_of_isTerminal (isTerminalConeSpaceConstZero (nerveEquiv.symm a)) _⟩
  · refine Eq.trans ?_ (const_app_zero _ _).symm
    exact (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv
      (coneSpace_const_zero_apex (nerveEquiv.symm a) _)).trans (yonedaEquiv_const _))
  · have hl : yonedaEquiv.symm (coneLegs (yonedaEquiv (constCone (K := nerve A)
        (X := nerve (Fin 2)) (nerveEquiv.symm 0)))) = constCone _ ≫ pullback.fst _ _ :=
      (Equiv.symm_apply_eq _).2 (yonedaEquiv_comp _ _).symm
    refine (legsMap_eq _).trans ((congrArg (fun g ↦ Δ[1] ◁ lift (𝟙 _)
      (stdSimplex.isTerminalObj₀.from _) ≫ uncurry (uncurry g)) hl).trans ?_)
    exact (congrArg (_ ≫ ·) (coneSpace_const_zero_legs _)).trans (comp_const _ _)

/-- A trivial fibration to the point has a vertex in its source. -/
theorem nonempty_of_trivialFibrations {Y : SSet.{u}} (h : trivialFibrations (toUnit Y)) :
    Nonempty (Y _⦋0⦌) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to Y) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit Y) (toUnit Δ[0]) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`: evaluate along `Δ¹`. -/
theorem exists_edge_of_homSpace {X : SSet.{u}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := yonedaEquiv.symm h
  have hm : const (yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (x ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      yonedaEquiv_const]

/-- An edge of the nerve of a poset goes up. -/
theorem le_of_edge_nerve {P : Type u} [PartialOrder P] {a b : (nerve P) _⦋0⦌}
    (e : (nerve P) _⦋1⦌) (h1 : (nerve P).δ 1 e = a) (h0 : (nerve P).δ 0 e = b) :
    a.obj 0 ≤ b.obj 0 := by
  subst h1 h0
  exact leOfHom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

/-- Along a map to the nerve of a poset, a vertex of `Map(v, w)` gives `f(v) ≤ f(w)`. -/
theorem le_of_homSpace {Q : SSet.{u}} {P : Type u} [PartialOrder P] (f : Q ⟶ nerve P)
    {v w : Q _⦋0⦌} (h : (homSpace Q v w) _⦋0⦌) : (f.app _ v).obj 0 ≤ (f.app _ w).obj 0 := by
  obtain ⟨e, h1, h0⟩ := exists_edge_of_homSpace h
  exact le_of_edge_nerve (f.app _ e) (by rw [← h1, δ_naturality_apply])
    (by rw [← h0, δ_naturality_apply])

/-- A vertex of `N(0 < 1)` above `1` is `1`. -/
theorem eq_one_of_one_le_obj {s : (nerve (Fin 2)) _⦋0⦌} (h : 1 ≤ s.obj 0) :
    s = nerveEquiv.symm 1 := by
  ext k
  fin_cases k
  exact le_antisymm (Fin.le_last _) h

/-- The constant cocone under a constant diagram at `x`, with apex `x`. -/
noncomputable def constCocone {K X : SSet.{u}} (x : X _⦋0⦌) :
    Δ[0] ⟶ coconeSpace (const x : K ⟶ X) :=
  pullback.lift (curry (const x ≫ constPathMap X)) (const x) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← curry_natural_right,
        Category.assoc, constPathMap_evVertex, comp_const, diagramVertex, ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply, ← Category.assoc, comp_const]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← curry_natural_right,
        ← curry_natural_left, whiskerLeft_snd_assoc, Category.assoc, constPathMap_evVertex,
        ← Category.assoc, comp_const])

/-- The apex of the constant cocone at `x` is `x`. -/
theorem coconeApex_constCocone {K X : SSet.{u}} (x : X _⦋0⦌) :
    coconeApex (yonedaEquiv (constCocone (K := K) x)) = x := by
  rw [coconeApex, ← yonedaEquiv_comp, constCocone, pullback.lift_snd, yonedaEquiv_const]

/-- The value of an uncurried diagram `C × K ⟶ D` at `(x, k)` is the functor at `k`, at `x`. -/
theorem uncurry_app_vertex {K C D : SSet.{u}} (q : K ⟶ (ihom C).obj D) (x : C _⦋0⦌)
    (k : K _⦋0⦌) : (uncurry q).app _ (x, k) = (homOfVertex (q.app _ k)).app _ x := by
  have e : yonedaEquiv.symm (q.app _ k) = const k ≫ q := by
    rw [← yonedaEquiv_symm_zero]
    exact (Equiv.symm_apply_eq _).2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply])
  rw [homOfVertex, e, uncurry_natural_left]
  change _ = (uncurry q).app _ (x, (const k).app _ ((stdSimplex.isTerminalObj₀.from C).app _ x))
  rw [const_app_zero]

/-- Evaluation at `x` is the value at `x` of the represented functor. -/
theorem evalAt_app {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (x : C _⦋0⦌) :
    (evalAt D x).app _ F = (homOfVertex F).app _ x := by
  rw [homOfVertex, uncurry_eq, yonedaEquiv_symm_zero]
  change ((ihom.ev C).app D).app _ ((const x).app _ F, F) =
    ((ihom.ev C).app D).app _ (x, (const F).app _ ((stdSimplex.isTerminalObj₀.from C).app _ x))
  rw [const_app_zero, const_app_zero]

noncomputable def isTerminal_coneSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminal_pullback _ _ (isTerminal_ihom hX K Δ[1]) hX
    (isTerminal_tensor_of_isTerminal (isTerminal_ihom hX K Δ[0]) (isTerminal_ihom hX K Δ[0]))

/-- A subcomplex containing every simplex of a terminal simplicial set is terminal. -/
noncomputable def isTerminal_toSSet {X : SSet.{u}} (hX : IsTerminal X) (A : X.Subcomplex)
    (hA : ∀ m σ, σ ∈ A.obj m) : IsTerminal (A : SSet.{u}) :=
  IsTerminal.ofUniqueHom (fun Y ↦ Subcomplex.lift (hX.from Y) fun m _ _ ↦ hA m _)
    fun _ _ ↦ by rw [← cancel_mono A.ι]; exact hX.hom_ext _ _

/-- The apex of a reflection into `S` lies in `S`. -/
lemma IsReflection.apex {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    {c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌} (h : IsReflection S c) : S (coconeApex c) :=
  (mem_fullSubcomplex_zero (S := fun d ↦ S (coconeApex d))).1 h.1

/-- In a terminal simplicial set every poset diagram is a limit diagram. -/
lemma isLimitOver_of_isTerminal {P : Type u} [Preorder P] {X : SSet.{u}} (hX : IsTerminal X)
    (q : nerve P ⟶ X) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) : IsLimitOver q A b hb := by
  let hC := isTerminal_coneSpace hX (nerveIncl A ≫ q)
  refine ⟨yonedaEquiv (hC.from Δ[0]), ?_, hX.hom_ext _ _, isHomTerminal_of_isTerminal hC _⟩
  exact (excisive_subsingleton_of_isTerminal hX ⦋0⦌).elim _ _

/-- Every functor into a terminal simplicial set is `n`-excisive. -/
lemma isNExcisive_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ) (F : C ⟶ D) :
    IsNExcisive n F :=
  fun _ _ ↦ isLimitOver_of_isTerminal hD _ _ _ _

/-- In a terminal simplicial set every cocone is a reflection into a class containing everything. -/
lemma isReflection_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (S : X _⦋0⦌ → Prop)
    (hS : ∀ v, S v) {x : X _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    IsReflection S c := by
  have hA : ∀ m σ, σ ∈ (fullSubcomplex (coconeSpace (yonedaEquiv.symm x))
      fun d ↦ S (coconeApex d)).obj m := fun _ _ _ ↦ hS _
  exact ⟨hA _ c, isHomInitial_of_isTerminal (isTerminal_toSSet (isTerminal_coconeSpace hX _) _ hA)
    _⟩

/-- `Fun(C, Δ⁰)` is terminal. -/
noncomputable def isTerminal_ihom_stdSimplexZero (C : SSet.{u}) :
    IsTerminal ((ihom C).obj (Δ[0] : SSet.{u})) :=
  stdSimplex.isTerminalObj₀.isTerminalObj (ihom C)

/-- A vertex, as a map from `Δ⁰`, is the constant map. -/
theorem yonedaEquiv_symm_eq_const {X : SSet.{u}} (x : X _⦋0⦌) : yonedaEquiv.symm x = const x :=
  yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const])

/-- The evaluation `C × Fun(C, D) ⟶ D` at a vertex `(y, F)` is `F(y)`. -/
theorem ev_app_vertex {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) (y : C _⦋0⦌) :
    ((ihom.ev C).app D).app (op ⦋0⦌) (y, F) = (homOfVertex F).app _ y := by
  rw [← evalAt_app]
  change _ = ((ihom.ev C).app D).app _ ((const y).app _ F, F)
  rw [const_app_zero]

/-- A constant functor evaluates to its value. -/
theorem evalAt_diagramVertex_const {C X : SSet.{u}} (y : X _⦋0⦌) (x : C _⦋0⦌) :
    (evalAt X x).app _ (diagramVertex (const y : C ⟶ X)) = y := by
  rw [evalAt_app, homOfVertex_diagramVertex, const_app_zero]

/-- The only final vertex of `N(0 < 1)` is `1`. -/
theorem eq_one_of_isHomTerminal {v : (nerve (Fin 2)) _⦋0⦌} (h : IsHomTerminal (nerve (Fin 2)) v) :
    v = nerveEquiv.symm 1 := by
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (h (nerveEquiv.symm 1))
  exact eq_one_of_one_le_obj (le_of_homSpace (𝟙 _) e)

/-- A constant functor at `0 ∈ N(0 < 1)` is `k`-excisive. -/
theorem isNExcisive_diagramVertex_const_zero (C : SSet.{0}) (k : ℕ) :
    IsNExcisive k (homOfVertex (diagramVertex
      (const (nerveEquiv.symm (0 : Fin 2)) : C ⟶ nerve (Fin 2)))) := by
  rw [homOfVertex_diagramVertex]
  intro q _
  erw [comp_const]
  exact isLimitOver_const_zero _ _ _ ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩

/-- Restriction along `θ : B ⟶ A` is precomposition with `θ`. -/
theorem homOfVertex_pre_app {A B D : SSet.{u}} (θ : B ⟶ A) (F : ((ihom A).obj D) _⦋0⦌) :
    homOfVertex (((MonoidalClosed.pre θ).app D).app _ F) = θ ≫ homOfVertex F := by
  have key : lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ θ ▷ Δ[0] =
      θ ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [homOfVertex, homOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_pre,
    uncurry_eq, whisker_exchange_assoc, reassoc_of% key]

/-- The apex of the constant cone at `x` is `x`. -/
theorem coneApex_constCone {K X : SSet.{u}} (x : X _⦋0⦌) :
    coneApex (yonedaEquiv (constCone (K := K) x)) = x := by
  rw [coneApex, ← yonedaEquiv_comp, constCone, pullback.lift_snd, yonedaEquiv_const]

/-- Over a constant diagram at `v`, a limit cone has apex above `v` along any map to the nerve
of a poset: the constant cone at `v` maps to it. -/
theorem le_coneApex_of_isLimitCone {K X : SSet.{u}} {P : Type u} [PartialOrder P]
    (g : X ⟶ nerve P) (v : X _⦋0⦌) {p : K ⟶ X} (hp : p = const v) (c : (coneSpace p) _⦋0⦌)
    (hc : IsLimitCone c) : (g.app _ v).obj 0 ≤ (g.app _ (coneApex c)).obj 0 := by
  subst hp
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (hc (yonedaEquiv (constCone v)))
  have h := le_of_homSpace (pullback.snd _ _ ≫ g) e
  change (g.app _ (coneApex _)).obj 0 ≤ (g.app _ (coneApex c)).obj 0 at h
  rwa [coneApex_constCone] at h

/-- Over a constant diagram at `v`, a colimit cocone has apex below `v` along any map to the nerve
of a poset: it maps to the constant cocone at `v`. -/
theorem coconeApex_le_of_isColimitCocone {K X : SSet.{u}} {P : Type u} [PartialOrder P]
    (g : X ⟶ nerve P) (v : X _⦋0⦌) {p : K ⟶ X} (hp : p = const v) (c : (coconeSpace p) _⦋0⦌)
    (hc : IsColimitCocone c) : (g.app _ (coconeApex c)).obj 0 ≤ (g.app _ v).obj 0 := by
  subst hp
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (hc (yonedaEquiv (constCocone v)))
  have h := le_of_homSpace (pullback.snd _ _ ≫ g) e
  change (g.app _ (coconeApex c)).obj 0 ≤ (g.app _ (coconeApex _)).obj 0 at h
  rwa [coconeApex_constCocone] at h

/-- In `Fun(C, N(0 < 1))`, a reflection of `F` into a class containing `F` has its apex below `F`
(it maps to the identity cocone). -/
theorem reflection_apex_le_aux {C : SSet.{0}} {F : ((ihom C).obj (nerve (Fin 2))) _⦋0⦌}
    {S : ((ihom C).obj (nerve (Fin 2))) _⦋0⦌ → Prop} (hF : S F)
    (p : (Δ[0] : SSet.{0}) ⟶ (ihom C).obj (nerve (Fin 2))) (hp : p = const F)
    (c : (coconeSpace p) _⦋0⦌)
    (h : c ∈ (fullSubcomplex (coconeSpace p) fun d ↦ S (coconeApex d)).obj (op ⦋0⦌))
    (hi : IsHomInitial (fullSubcomplex (coconeSpace p) fun d ↦ S (coconeApex d)) ⟨c, h⟩)
    (x : C _⦋0⦌) :
    ((evalAt (nerve (Fin 2)) x).app _ (coconeApex c)).obj 0 ≤
      ((evalAt (nerve (Fin 2)) x).app _ F).obj 0 := by
  subst hp
  have hd : yonedaEquiv (constCocone (K := Δ[0]) F) ∈
      (fullSubcomplex (coconeSpace (const F : (Δ[0] : SSet.{0}) ⟶ _))
        fun d ↦ S (coconeApex d)).obj (op ⦋0⦌) :=
    mem_fullSubcomplex_zero.2 (by show S _; rw [coconeApex_constCocone]; exact hF)
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (hi ⟨_, hd⟩)
  exact (le_of_homSpace ((fullSubcomplex _ fun d ↦ S (coconeApex d)).ι ≫ pullback.snd _ _ ≫
    evalAt (nerve (Fin 2)) x) e).trans_eq
    (congrArg (fun G ↦ ((evalAt (nerve (Fin 2)) x).app _ G).obj 0) (coconeApex_constCocone F))

/-- Along any map to the nerve of a poset, a cocone's apex lies above each value of the diagram. -/
theorem le_coconeApex {K X : SSet.{u}} {P : Type u} [PartialOrder P] (g : X ⟶ nerve P)
    {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    (g.app _ (p.app _ k)).obj 0 ≤ (g.app _ (coconeApex c)).obj 0 := by
  let x := yonedaEquiv.symm c
  have hcond := x ≫= pullback.condition
  have h0 := evVertex_cond_diagram (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) p 0
    (by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hcond)
  have h1 := evVertex_cond_apex (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) 1
    (by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hcond)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have key (i : Fin 2) {f : K ⊗ Δ[0] ⟶ X}
      (h : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) ≫
        uncurry (uncurry (x ≫ pullback.fst _ _)) = snd _ _ ≫ f) :
      (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm i, (k, pt)) =
        f.app _ (k, pt) := by
    have e : ((const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
        (K ⊗ Δ[0])).app _ (pt, (k, pt)) = (stdSimplex.obj₀Equiv.symm i, (k, pt)) :=
      Prod.ext (const_app_zero (X := (Δ[0] : SSet.{u})) (Y := Δ[1]) _ pt) rfl
    refine Eq.trans (congrArg (fun y ↦ (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ y)
      e.symm) ?_
    exact congrArg (fun f ↦ f.app _ (pt, (k, pt))) h
  have hx : (yonedaEquiv.symm c).app _ pt = c := by
    rw [yonedaEquiv_symm_eq_const, const_app_zero]
  have ha : (x ≫ pullback.snd _ _).app _ pt = coconeApex c :=
    congrArg (fun y ↦ (pullback.snd _ _ : coconeSpace p ⟶ X).app _ y) hx
  have hle := le_of_stdSimplex_one_tensor (uncurry (uncurry (x ≫ pullback.fst _ _)) ≫ g) (k, pt)
  have e0 := congrArg (fun s ↦ (g.app _ s).obj 0) (key 0 h0)
  have e1 := congrArg (fun s ↦ (g.app _ s).obj 0) ((key 1 h1).trans ha)
  exact e0.symm.le.trans (hle.trans e1.le)

/-- Composition of maps of simplicial sets, on a simplex. -/
theorem comp_app_apply' {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) {n : SimplexCategoryᵒᵖ}
    (a : A.obj n) : (f ≫ g).app _ a = g.app _ (f.app _ a) := rfl

/-- A map to a product, on a simplex. -/
theorem lift_app' {A B D : SSet.{u}} (f : A ⟶ B) (g : A ⟶ D) {n : SimplexCategoryᵒᵖ}
    (a : A.obj n) : (lift f g).app _ a = (f.app _ a, g.app _ a) := rfl

/-- A constant map to a nerve takes its value at every vertex. -/
theorem const_nerveEquiv_symm_app {X : SSet.{u}} {P : Type u} [Preorder P] (a : P)
    (x : X _⦋0⦌) : (const (nerveEquiv.symm a) : X ⟶ nerve P).app _ x = nerveEquiv.symm a :=
  const_app_zero _ _

/-- A constant functor at a vertex of a nerve evaluates to it. -/
theorem evalAt_diagramVertex_const_nerve {C : SSet.{u}} {P : Type u} [Preorder P] (a : P)
    (x : C _⦋0⦌) :
    (evalAt (nerve P) x).app _ (diagramVertex (const (nerveEquiv.symm a) : C ⟶ nerve P)) =
      nerveEquiv.symm a :=
  evalAt_diagramVertex_const _ _

/-- The legs of a cocone run from the diagram (at `0`) to the apex (at `1`). -/
theorem legsMap_coconeLegs_app {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (k : K _⦋0⦌) :
    (legsMap (coconeLegs c)).app _ (stdSimplex.obj₀Equiv.symm 0, k) = p.app _ k ∧
      (legsMap (coconeLegs c)).app _ (stdSimplex.obj₀Equiv.symm 1, k) = coconeApex c := by
  let x := yonedaEquiv.symm c
  have hl : yonedaEquiv.symm (coconeLegs c) = x ≫ pullback.fst _ _ :=
    (Equiv.symm_apply_eq _).2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
  have hcond := x ≫= pullback.condition
  have h0 := evVertex_cond_diagram (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) p 0
    (by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hcond)
  have h1 := evVertex_cond_apex (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) 1
    (by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hcond)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := (stdSimplex.isTerminalObj₀.from K).app _ k
  have key (i : Fin 2) {f : K ⊗ Δ[0] ⟶ X}
      (h : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) ≫
        uncurry (uncurry (x ≫ pullback.fst _ _)) = snd _ _ ≫ f) :
      (legsMap (coconeLegs c)).app _ (stdSimplex.obj₀Equiv.symm i, k) = f.app _ (k, pt) := by
    have e : ((const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
        (K ⊗ Δ[0])).app _ (pt, (k, pt)) = (stdSimplex.obj₀Equiv.symm i, (k, pt)) :=
      Prod.ext (const_app_zero (X := (Δ[0] : SSet.{u})) (Y := Δ[1]) _ pt) rfl
    have hL : legsMap (coconeLegs c) = Δ[1] ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (uncurry (x ≫ pullback.fst _ _)) :=
      (legsMap_eq _).trans (congrArg (fun g ↦ Δ[1] ◁ lift (𝟙 K)
        (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (uncurry g)) hl)
    refine (congrArg (fun f ↦ f.app _ (stdSimplex.obj₀Equiv.symm i, k)) hL).trans ?_
    show (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm i, (k, pt)) = _
    refine Eq.trans (congrArg (fun y ↦ (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ y)
      e.symm) ?_
    exact congrArg (fun f ↦ f.app _ (pt, (k, pt))) h
  have hx : (yonedaEquiv.symm c).app _ pt = c := by
    rw [yonedaEquiv_symm_eq_const, const_app_zero]
  exact ⟨key 0 h0, (key 1 h1).trans
    (congrArg (fun y ↦ (pullback.snd _ _ : coconeSpace p ⟶ X).app _ y) hx)⟩

/-- The legs of a cone run from the apex (at `0`) to the diagram (at `1`). -/
theorem legsMap_coneLegs_app {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
    (k : K _⦋0⦌) :
    (legsMap (coneLegs c)).app _ (stdSimplex.obj₀Equiv.symm 0, k) = coneApex c ∧
      (legsMap (coneLegs c)).app _ (stdSimplex.obj₀Equiv.symm 1, k) = p.app _ k := by
  let x := yonedaEquiv.symm c
  have hl : yonedaEquiv.symm (coneLegs c) = x ≫ pullback.fst _ _ :=
    (Equiv.symm_apply_eq _).2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)
  have hcond := x ≫= pullback.condition
  have h0 := evVertex_cond_apex (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) 0
    (by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hcond)
  have h1 := evVertex_cond_diagram (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) p 1
    (by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hcond)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := (stdSimplex.isTerminalObj₀.from K).app _ k
  have key (i : Fin 2) {f : K ⊗ Δ[0] ⟶ X}
      (h : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Δ[0]) ≫
        uncurry (uncurry (x ≫ pullback.fst _ _)) = snd _ _ ≫ f) :
      (legsMap (coneLegs c)).app _ (stdSimplex.obj₀Equiv.symm i, k) = f.app _ (k, pt) := by
    have e : ((const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
        (K ⊗ Δ[0])).app _ (pt, (k, pt)) = (stdSimplex.obj₀Equiv.symm i, (k, pt)) :=
      Prod.ext (const_app_zero (X := (Δ[0] : SSet.{u})) (Y := Δ[1]) _ pt) rfl
    have hL : legsMap (coneLegs c) = Δ[1] ◁ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (uncurry (x ≫ pullback.fst _ _)) :=
      (legsMap_eq _).trans (congrArg (fun g ↦ Δ[1] ◁ lift (𝟙 K)
        (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (uncurry g)) hl)
    refine (congrArg (fun f ↦ f.app _ (stdSimplex.obj₀Equiv.symm i, k)) hL).trans ?_
    show (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm i, (k, pt)) = _
    refine Eq.trans (congrArg (fun y ↦ (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ y)
      e.symm) ?_
    exact congrArg (fun f ↦ f.app _ (pt, (k, pt))) h
  have hx : (yonedaEquiv.symm c).app _ pt = c := by
    rw [yonedaEquiv_symm_eq_const, const_app_zero]
  exact ⟨(key 0 h0).trans
    (congrArg (fun y ↦ (pullback.snd _ _ : coneSpace p ⟶ X).app _ y) hx), key 1 h1⟩

/-- The edge `lift 𝟙 f ≫ legsMap L` ends at the leg's value at `1`. -/
theorem δ_zero_legsMap {K X : SSet.{u}} (L : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌)
    (f : Δ[1] ⟶ K) :
    X.δ 0 (yonedaEquiv (lift (𝟙 Δ[1]) f ≫ legsMap L)) =
      (legsMap L).app _ (stdSimplex.obj₀Equiv.symm 1, f.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, yonedaEquiv_comp,
    yonedaEquiv_const]
  rfl

/-- Maps into `Fun(C, N(P))` agree when they agree on vertices. -/
theorem hom_ext_ihom_nerve {K C : SSet.{u}} {P : Type u} [PartialOrder P]
    {f g : K ⟶ (ihom C).obj (nerve P)}
    (h : ∀ (k : K _⦋0⦌) (x : C _⦋0⦌),
      (homOfVertex (f.app _ k)).app _ x = (homOfVertex (g.app _ k)).app _ x) : f = g :=
  uncurry_injective (hom_ext_nerve_of_vertices fun ⟨x, k⟩ ↦ by
    rw [uncurry_app_vertex, uncurry_app_vertex]; exact h k x)

/-- A vertex of `N(0 < 1)` is `0` or `1`. -/
theorem eq_zero_or_eq_one (s : (nerve (Fin 2)) _⦋0⦌) :
    s = nerveEquiv.symm 0 ∨ s = nerveEquiv.symm 1 := by
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective s
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

end TaylorSanity

open TaylorSanity

/-- The two-element set `{0, 1}` of `Fin^i`. -/
def finInjPair : FinInj.{0} := ⟨{0, 1}⟩

/-- The one-element set `{0}` of `Fin^i`. -/
def finInjSingleton : FinInj.{0} := ⟨{0}⟩

/-- The degenerate `S`-pointed cone on `Δ⁰`. -/
noncomputable def pointedConeFunctorStdSimplexZero : PointedConeFunctor (Δ[0] : SSet.{0}) where
  obj := stdSimplex.isTerminalObj₀.from _
  obj_empty := stdSimplex.isTerminalObj₀.hom_ext _ _
  isFinal _ _ _ := isHomTerminal_of_isTerminal stdSimplex.isTerminalObj₀ _
  isStronglyCocartesian _ _ := fun _ ↦
    isColimitOver_of_isTerminal stdSimplex.isTerminalObj₀ _ _ _ _

/-- The degenerate `T_n` on functors `Δ⁰ ⟶ Δ⁰`. -/
noncomputable def tnOperatorStdSimplexZero (n : ℕ) :
    TnOperator pointedConeFunctorStdSimplexZero n (Δ[0] : SSet.{0}) where
  obj := 𝟙 _
  legs := (isTerminal_ihom_stdSimplexZero _).from _
  θ := (isTerminal_ihom_stdSimplexZero _).from _
  θ_zero := (isTerminal_ihom_stdSimplexZero _).hom_ext _ _
  θ_one := (isTerminal_ihom_stdSimplexZero _).hom_ext _ _
  legs_zero := (isTerminal_ihom_stdSimplexZero _).hom_ext _ _
  legs_one := (isTerminal_ihom_stdSimplexZero _).hom_ext _ _
  isLimit F := by
    intro A p
    have hP := isTerminal_ihom_stdSimplexZero (Δ[0] : SSet.{0})
    have hC := isTerminal_coneSpace hP p
    have hs := excisive_subsingleton_of_isTerminal hP
    exact ⟨yonedaEquiv (hC.from Δ[1]), (hs ⦋0⦌).elim _ _, hP.hom_ext _ _, (hs ⦋0⦌).elim _ _,
      hP.hom_ext _ _, isHomTerminal_of_isTerminal hC _, (hs ⦋1⦌).elim _ _⟩

/-- The degenerate `P_n F` for `F : Δ⁰ ⟶ Δ⁰`. -/
noncomputable def tnApproximationStdSimplexZero (n : ℕ)
    (F : ((ihom (Δ[0] : SSet.{0})).obj Δ[0]) _⦋0⦌) :
    (tnOperatorStdSimplexZero n).Approximation F where
  seq := (isTerminal_ihom_stdSimplexZero _).from _
  seq_edge _ :=
    (excisive_subsingleton_of_isTerminal (isTerminal_ihom_stdSimplexZero _) ⦋1⦌).elim _ _
  cocone := yonedaEquiv ((isTerminal_coconeSpace (isTerminal_ihom_stdSimplexZero _) _).from Δ[0])
  isColimit := isHomInitial_of_isTerminal
    (isTerminal_coconeSpace (isTerminal_ihom_stdSimplexZero _) _) _

/-- The degenerate Taylor tower of `F : Δ⁰ ⟶ Δ⁰`. -/
noncomputable def taylorTowerStdSimplexZero (F : ((ihom (Δ[0] : SSet.{0})).obj Δ[0]) _⦋0⦌) :
    TaylorTower F where
  tower := (isTerminal_ihom_stdSimplexZero _).from _
  cone := yonedaEquiv ((isTerminal_coneSpace (isTerminal_ihom_stdSimplexZero _) _).from Δ[0])
  apex_eq := (excisive_subsingleton_of_isTerminal (isTerminal_ihom_stdSimplexZero _) ⦋0⦌).elim _ _
  isApprox _ := ⟨yonedaEquiv ((isTerminal_coconeSpace (isTerminal_ihom_stdSimplexZero _) _).from
      Δ[0]), isReflection_of_isTerminal (isTerminal_ihom_stdSimplexZero _) _
      (fun _ ↦ isNExcisive_of_isTerminal stdSimplex.isTerminalObj₀ _ _) _,
    (excisive_subsingleton_of_isTerminal (isTerminal_ihom_stdSimplexZero _) ⦋1⦌).elim _ _⟩

/-- The degenerate map to the limit of the Taylor tower of `F : Δ⁰ ⟶ Δ⁰`. -/
noncomputable def taylorTowerLimitMapStdSimplexZero
    (F : ((ihom (Δ[0] : SSet.{0})).obj Δ[0]) _⦋0⦌) : (taylorTowerStdSimplexZero F).LimitMap where
  limit := (taylorTowerStdSimplexZero F).cone
  isLimit := isHomTerminal_of_isTerminal
    (isTerminal_coneSpace (isTerminal_ihom_stdSimplexZero _) _) _
  map := yonedaEquiv ((isTerminal_coneSpace (isTerminal_ihom_stdSimplexZero _) _).from Δ[1])
  map_src := (excisive_subsingleton_of_isTerminal
    (isTerminal_coneSpace (isTerminal_ihom_stdSimplexZero _) _) ⦋0⦌).elim _ _
  map_tgt := (excisive_subsingleton_of_isTerminal
    (isTerminal_coneSpace (isTerminal_ihom_stdSimplexZero _) _) ⦋0⦌).elim _ _

/-- `Fin^i` has no map `{0, 1} ⟶ {0}`: its maps are injective (not all maps of finite sets). -/
theorem isEmpty_finInj_hom_pair_singleton : IsEmpty (finInjPair ⟶ finInjSingleton) := by
  refine ⟨fun f ↦ ?_⟩
  have h0 : (f.down.1 ⟨0, by decide⟩).1 = 0 := Finset.mem_singleton.1 (f.down.1 ⟨0, by decide⟩).2
  have h1 : (f.down.1 ⟨1, by decide⟩).1 = 0 := Finset.mem_singleton.1 (f.down.1 ⟨1, by decide⟩).2
  exact absurd (congrArg Subtype.val (f.down.2 (Subtype.ext (h0.trans h1.symm)))) (by decide)

/-- `P(Fin k) ⟶ Fin^i` sends `U` to `U ⊆ ℕ`. -/
theorem cubeIncl_app_zero (k : ℕ) (U : ULift.{u} (Finset (Fin k))) :
    (FinInj.cubeIncl.{u} k).app (op ⦋0⦌) (nerveEquiv.symm U) =
      nerveEquiv.symm ⟨U.down.map Fin.valEmbedding⟩ :=
  nerveEquiv.injective rfl

/-- `{0, 2} ⊆ Fin 3` goes to `{0, 2} ⊆ ℕ`. -/
theorem cubeIncl_zero_two :
    (nerveEquiv ((FinInj.cubeIncl.{0} 3).app (op ⦋0⦌) (nerveEquiv.symm ⟨{0, 2}⟩))).set =
      {0, 2} := by
  rw [cubeIncl_app_zero, Equiv.apply_symm_apply]
  decide

/-- Test (HA 6.1.1.19, `|S| ≤ 1`): for every pointed cone on `N(0 < 1)`, `C_∅(0) = 0` and
`C_{5}(0) = 1`, the final vertex. -/
theorem pointedConeFunctor_obj_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2))) :
    J.obj.app (op ⦋0⦌) (nerveEquiv.symm 0, nerveEquiv.symm ⟨∅⟩) = nerveEquiv.symm 0 ∧
    J.obj.app (op ⦋0⦌) (nerveEquiv.symm 0, nerveEquiv.symm ⟨{5}⟩) = nerveEquiv.symm 1 := by
  refine ⟨?_, eq_one_of_isHomTerminal (J.isFinal _ ⟨{5}⟩ (by decide))⟩
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2))) J.obj_empty
  have e : (const (nerveEquiv.symm (⟨∅⟩ : FinInj.{0})) : nerve (Fin 2) ⟶ nerve FinInj.{0}).app
      (op ⦋0⦌) (nerveEquiv.symm 0) = nerveEquiv.symm ⟨∅⟩ := const_app_zero _ _
  rw [← e]
  exact h

/-- On `N(0 < 1)`, `C_S(x) = 1` for every nonempty `S`. -/
theorem PointedConeFunctor.obj_nonempty_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2)))
    (x : (nerve (Fin 2)) _⦋0⦌) (S : FinInj.{0}) (hS : S.set.Nonempty) :
    J.obj.app (op ⦋0⦌) (x, nerveEquiv.symm S) = nerveEquiv.symm 1 := by
  obtain ⟨s, hs⟩ := hS
  let f : (⟨{s}⟩ : FinInj.{0}) ⟶ S := ⟨⟨fun _ ↦ ⟨s, hs⟩, fun a b _ ↦
    Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩⟩
  let e : (nerve (Fin 2) ⊗ nerve FinInj.{0}) _⦋1⦌ :=
    ((nerve (Fin 2)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, ComposableArrows.mk₁ f)
  have hx (i : Fin 2) : ((nerve (Fin 2) ⊗ nerve FinInj.{0}).δ i e).1 = x := by
    change (nerve (Fin 2)).map _ ((nerve (Fin 2)).map _ x) = x
    rw [← Functor.map_comp_apply, Subsingleton.elim (_ ≫ _) (𝟙 _),
      Functor.map_id_apply]
  have hd0 : (nerve (Fin 2) ⊗ nerve FinInj.{0}).δ 0 e = (x, nerveEquiv.symm S) :=
    Prod.ext (hx 0) (ComposableArrows.ext₀ rfl)
  have hd1 : (nerve (Fin 2) ⊗ nerve FinInj.{0}).δ 1 e = (x, nerveEquiv.symm ⟨{s}⟩) :=
    Prod.ext (hx 1) (ComposableArrows.ext₀ rfl)
  refine eq_one_of_one_le_obj ?_
  have h1 := eq_one_of_isHomTerminal (J.isFinal x ⟨{s}⟩ (Finset.card_singleton s))
  have hle := le_of_edge_nerve (J.obj.app _ e) (by rw [← δ_naturality_apply, hd1])
    (by rw [← δ_naturality_apply, hd0])
  exact (congrArg (fun v : (nerve (Fin 2)) _⦋0⦌ ↦ v.obj 0) h1).symm.le.trans hle

/-- On `N(0 < 1)`, `C_S(x) = 1` at every nonempty `S ⊆ [m]`, read through `P([m]) ⟶ Fin^i`. -/
theorem PointedConeFunctor.obj_cubeIncl_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2)))
    (x : (nerve (Fin 2)) _⦋0⦌) {m : ℕ}
    (k : (nerve ({U | U.down.Nonempty} : Set (ULift.{0} (Finset (Fin m))))) _⦋0⦌) :
    J.obj.app _ (x, (FinInj.cubeIncl m).app _ ((nerveIncl _).app _ k)) = nerveEquiv.symm 1 := by
  have hk : (nerveIncl ({U | U.down.Nonempty} : Set (ULift.{0} (Finset (Fin m))))).app _ k =
      nerveEquiv.symm (nerveEquiv k).1 :=
    nerveEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  have hS : (FinInj.cubeIncl m).app _ ((nerveIncl _).app _ k) =
      nerveEquiv.symm ⟨(nerveEquiv k).1.down.map Fin.valEmbedding⟩ :=
    (congrArg _ hk).trans (cubeIncl_app_zero _ _)
  exact (congrArg (fun S ↦ J.obj.app _ (x, S)) hS).trans
    (J.obj_nonempty_nerve_fin_two x _ (nerveEquiv k).2.map)

/-- Test (HA 6.1.1.19, `|S| = 2`): on `N(0 < 1)`, `C_{0,1}(0) = 1 ⊔_0 1 = 1`. -/
theorem pointedConeFunctor_obj_pair_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2))) :
    J.obj.app (op ⦋0⦌) (nerveEquiv.symm 0, nerveEquiv.symm ⟨{0, 1}⟩) = nerveEquiv.symm 1 :=
  J.obj_nonempty_nerve_fin_two _ _ (Finset.insert_nonempty 0 {1})

/-- `(F ∘ C_S)(x) = F(C_S(x))`. -/
theorem precomp_app {C D : SSet.{u}} (J : PointedConeFunctor C) (n : ℕ)
    (S : (cube.{u} (n + 1)) _⦋0⦌) (F : ((ihom C).obj D) _⦋0⦌) (x : C _⦋0⦌) :
    (homOfVertex ((J.precomp n D).app (op ⦋0⦌) (S, F))).app (op ⦋0⦌) x =
      (homOfVertex F).app (op ⦋0⦌)
        (J.obj.app (op ⦋0⦌) (x, (FinInj.cubeIncl (n + 1)).app (op ⦋0⦌) S)) := by
  refine (uncurry_app_vertex (J.precomp n D) x (S, F)).symm.trans ?_
  simp only [PointedConeFunctor.precomp, uncurry_curry]
  exact ev_app_vertex F _

/-- For `F = id` on `N(0 < 1)` and any pointed cone: `(F ∘ C_∅)(0) = 0`, `(F ∘ C_{0})(0) = 1`. -/
theorem precomp_id_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2))) :
    (homOfVertex ((J.precomp 0 (nerve (Fin 2))).app (op ⦋0⦌)
      (nerveEquiv.symm ⟨∅⟩, diagramVertex (𝟙 _)))).app (op ⦋0⦌) (nerveEquiv.symm 0) =
        nerveEquiv.symm 0 ∧
    (homOfVertex ((J.precomp 0 (nerve (Fin 2))).app (op ⦋0⦌)
      (nerveEquiv.symm ⟨{0}⟩, diagramVertex (𝟙 _)))).app (op ⦋0⦌) (nerveEquiv.symm 0) =
        nerveEquiv.symm 1 := by
  refine ⟨(precomp_app _ _ _ _ _).trans ?_, (precomp_app _ _ _ _ _).trans ?_⟩ <;>
    rw [homOfVertex_diagramVertex]
  · exact (pointedConeFunctor_obj_nerve_fin_two J).1
  · exact eq_one_of_isHomTerminal (J.isFinal (nerveEquiv.symm 0)
      ⟨({0} : Finset (Fin 1)).map Fin.valEmbedding⟩ (by decide))

/-- `θ_F` runs from `F` to `T_n F`. -/
theorem TnOperator.θ_edge {C D : SSet.{u}} {J : PointedConeFunctor C} {n : ℕ}
    (T : TnOperator J n D) (F : ((ihom C).obj D) _⦋0⦌) :
    ((ihom C).obj D).δ 1 (yonedaEquiv (lift (𝟙 Δ[1]) (const F) ≫ T.θ)) = F ∧
      ((ihom C).obj D).δ 0 (yonedaEquiv (lift (𝟙 Δ[1]) (const F) ≫ T.θ)) = T.obj.app _ F := by
  have key (i : Fin 2) : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      lift (𝟙 Δ[1]) (const F) ≫ T.θ =
        const F ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ T.θ := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  constructor
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, key, T.θ_zero,
      Category.comp_id, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, key, T.θ_one,
      yonedaEquiv_comp, yonedaEquiv_const]

/-- `T_n(id) = const 1` on `N(0 < 1)`, for every pointed cone and every `n`. -/
theorem TnOperator.obj_id_nerve_fin_two {J : PointedConeFunctor (nerve (Fin 2))} {n : ℕ}
    (T : TnOperator J n (nerve (Fin 2))) :
    homOfVertex (T.obj.app _ (diagramVertex (𝟙 _))) = const (nerveEquiv.symm 1) := by
  obtain ⟨e, -, -, happ, -, hlim, -⟩ := T.isLimit (diagramVertex (𝟙 _))
  have hp : nerveIncl (Set.ofPred fun U : ULift.{0} (Finset (Fin (n + 1))) ↦ U.down.Nonempty) ≫
      lift (𝟙 _) (const (diagramVertex (𝟙 (nerve (Fin 2))))) ≫ J.precomp n (nerve (Fin 2)) =
        const (diagramVertex (const (nerveEquiv.symm (1 : Fin 2)) :
          nerve (Fin 2) ⟶ nerve (Fin 2))) := by
    refine hom_ext_ihom_nerve fun k x ↦ ?_
    rw [const_app_zero, homOfVertex_diagramVertex, const_nerveEquiv_symm_app, comp_app_apply',
      comp_app_apply', lift_app', const_app_zero, precomp_app, homOfVertex_diagramVertex]
    exact J.obj_cubeIncl_nerve_fin_two x k
  apply hom_ext_nerve_of_vertices
  intro x
  refine (eq_one_of_one_le_obj ?_).trans (const_nerveEquiv_symm_app _ x).symm
  have h := le_coneApex_of_isLimitCone (evalAt _ x) _ hp _ hlim
  rwa [evalAt_diagramVertex_const_nerve, happ, evalAt_app] at h

/-- Test (HA 6.1.1.23): `T_0 F = const F(*)`; on `N(0 < 1)`, `T_0(id) = const 1`. -/
theorem TnOperator.obj_id_zero_nerve_fin_two {J : PointedConeFunctor (nerve (Fin 2))}
    (T : TnOperator J 0 (nerve (Fin 2))) :
    homOfVertex (T.obj.app _ (diagramVertex (𝟙 _))) = const (nerveEquiv.symm 1) :=
  T.obj_id_nerve_fin_two

/-- The natural cone of `T_n` at `id` on `N(0 < 1)` runs from `T_n(id) = const 1` (at `0`) to
`id ∘ C_S = const 1` (at `1`): both ends of `legs` are pinned. -/
theorem TnOperator.legs_id_nerve_fin_two {J : PointedConeFunctor (nerve (Fin 2))} {n : ℕ}
    (T : TnOperator J n (nerve (Fin 2)))
    (S : (nerve (Set.ofPred fun U : ULift.{0} (Finset (Fin (n + 1))) ↦ U.down.Nonempty)) _⦋0⦌) :
    homOfVertex (T.legs.app _ (stdSimplex.obj₀Equiv.symm 0, (S, diagramVertex (𝟙 _)))) =
      const (nerveEquiv.symm 1) ∧
    homOfVertex (T.legs.app _ (stdSimplex.obj₀Equiv.symm 1, (S, diagramVertex (𝟙 _)))) =
      const (nerveEquiv.symm 1) := by
  have hv (i : Fin 2) : T.legs.app _ (stdSimplex.obj₀Equiv.symm i, (S, diagramVertex (𝟙 _))) =
      (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ T.legs).app _
        (S, diagramVertex (𝟙 (nerve (Fin 2)))) :=
    congrArg (fun y ↦ T.legs.app _ y)
      (Prod.ext (const_app_zero (X := nerve _ ⊗ (ihom (nerve (Fin 2))).obj (nerve (Fin 2)))
        (Y := (Δ[1] : SSet.{0})) (stdSimplex.obj₀Equiv.symm i)
        (S, diagramVertex (𝟙 (nerve (Fin 2))))).symm rfl)
  constructor
  · rw [hv, T.legs_zero]
    exact T.obj_id_nerve_fin_two
  · rw [hv, T.legs_one]
    apply hom_ext_nerve_of_vertices
    intro x
    change (homOfVertex ((J.precomp n _).app _ ((nerveIncl _).app _ S,
      diagramVertex (𝟙 (nerve (Fin 2)))))).app _ x = _
    rw [precomp_app, homOfVertex_diagramVertex, const_nerveEquiv_symm_app]
    exact J.obj_cubeIncl_nerve_fin_two x S

/-- `T_n G = const 0` on `N(0 < 1)` whenever `G = const 0`: the natural cone of `T_n` runs from
`T_n G` down to `G ∘ C_S = const 0`. -/
theorem TnOperator.obj_const_zero_nerve_fin_two {J : PointedConeFunctor (nerve (Fin 2))} {n : ℕ}
    (T : TnOperator J n (nerve (Fin 2))) (G : ((ihom (nerve (Fin 2))).obj (nerve (Fin 2))) _⦋0⦌)
    (hG : homOfVertex G = const (nerveEquiv.symm 0)) :
    homOfVertex (T.obj.app _ G) = const (nerveEquiv.symm 0) := by
  let S : (nerve (Set.ofPred fun U : ULift.{0} (Finset (Fin (n + 1))) ↦ U.down.Nonempty)) _⦋0⦌ :=
    nerveEquiv.symm ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩
  have hv (i : Fin 2) : T.legs.app _ (stdSimplex.obj₀Equiv.symm i, (S, G)) =
      (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ T.legs).app _ (S, G) :=
    congrArg (fun y ↦ T.legs.app _ y)
      (Prod.ext (const_app_zero (X := nerve _ ⊗ (ihom (nerve (Fin 2))).obj (nerve (Fin 2)))
        (Y := (Δ[1] : SSet.{0})) (stdSimplex.obj₀Equiv.symm i) (S, G)).symm rfl)
  have h0 : T.legs.app _ (stdSimplex.obj₀Equiv.symm 0, (S, G)) = T.obj.app _ G := by
    rw [hv, T.legs_zero]
    rfl
  have h1 : homOfVertex (T.legs.app _ (stdSimplex.obj₀Equiv.symm 1, (S, G))) =
      const (nerveEquiv.symm 0) := by
    rw [hv, T.legs_one]
    apply hom_ext_nerve_of_vertices
    intro x
    change (homOfVertex ((J.precomp n _).app _ ((nerveIncl _).app _ S, G))).app _ x = _
    rw [precomp_app, hG, const_nerveEquiv_symm_app, const_nerveEquiv_symm_app]
  apply hom_ext_nerve_of_vertices
  intro x
  refine (eq_zero_of_obj_le_zero ?_).trans (const_nerveEquiv_symm_app _ x).symm
  have h : ((evalAt _ x).app _ (T.legs.app _ (stdSimplex.obj₀Equiv.symm 0, (S, G)))).obj 0 ≤
      ((evalAt _ x).app _ (T.legs.app _ (stdSimplex.obj₀Equiv.symm 1, (S, G)))).obj 0 :=
    le_of_stdSimplex_one_tensor (T.legs ≫ evalAt _ x) (S, G)
  rw [evalAt_app, evalAt_app, h0, h1, const_nerveEquiv_symm_app] at h
  exact h

/-- The sequence of `P_n F` starts at `F`, with first map `θ_F : F ⟶ T_n F`. -/
theorem TnOperator.Approximation.first_edge {C D : SSet.{u}} {J : PointedConeFunctor C} {n : ℕ}
    {T : TnOperator J n D} {F : ((ihom C).obj D) _⦋0⦌} (A : T.Approximation F) :
    ((ihom C).obj D).δ 1 (A.seq.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE
      (show (⟨0⟩ : ULift.{u} ℕ) ≤ ⟨0 + 1⟩ from Nat.le_succ 0)))) = F ∧
    ((ihom C).obj D).δ 0 (A.seq.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE
      (show (⟨0⟩ : ULift.{u} ℕ) ≤ ⟨0 + 1⟩ from Nat.le_succ 0)))) = T.obj.app _ F := by
  rw [A.seq_edge 0]
  exact T.θ_edge F

/-- `P_n(id) = const 1 ≠ id` on `N(0 < 1)`: the apex of every approximation sits above
`T_n(id) = const 1`. -/
theorem TnOperator.Approximation.apex_id_nerve_fin_two {J : PointedConeFunctor (nerve (Fin 2))}
    {n : ℕ} {T : TnOperator J n (nerve (Fin 2))} (A : T.Approximation (diagramVertex (𝟙 _))) :
    homOfVertex (coconeApex A.cocone) = const (nerveEquiv.symm 1) := by
  let e : seqIndex.{0} _⦋1⦌ := ComposableArrows.mk₁ (homOfLE
    (show (⟨0⟩ : ULift.{0} ℕ) ≤ ⟨0 + 1⟩ from Nat.le_succ 0))
  have h1 : A.seq.app _ (seqIndex.{0}.δ 0 e) = T.obj.app _ (diagramVertex (𝟙 _)) :=
    (δ_naturality_apply A.seq 0 e).trans A.first_edge.2
  apply hom_ext_nerve_of_vertices
  intro x
  refine (eq_one_of_one_le_obj ?_).trans (const_nerveEquiv_symm_app _ x).symm
  have h := le_coconeApex (evalAt _ x) A.cocone (seqIndex.{0}.δ 0 e)
  rw [h1, evalAt_app, T.obj_id_nerve_fin_two, evalAt_app] at h
  exact (congrArg (fun v : (nerve (Fin 2)) _⦋0⦌ ↦ v.obj 0)
    (const_nerveEquiv_symm_app (X := nerve (Fin 2)) (1 : Fin 2) x)).symm.le.trans h

/-- Degenerate case `P_n(const 0) = const 0` on `N(0 < 1)`: `const 0` is already excisive. Every
`T_n^k(const 0)` is `const 0`, so the constant cocone at `const 0` is a cocone under the sequence,
and the colimit cocone (`isColimit`) maps to it. -/
theorem TnOperator.Approximation.apex_const_zero_nerve_fin_two
    {J : PointedConeFunctor (nerve (Fin 2))} {n : ℕ} {T : TnOperator J n (nerve (Fin 2))}
    (A : T.Approximation (diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) :
      nerve (Fin 2) ⟶ nerve (Fin 2)))) :
    homOfVertex (coconeApex A.cocone) = const (nerveEquiv.symm 0) := by
  have hiter (k : ℕ) : homOfVertex (((fun G : (ihom (nerve (Fin 2))).obj (nerve (Fin 2)) ⟶
      (ihom (nerve (Fin 2))).obj (nerve (Fin 2)) ↦ G ≫ T.obj)^[k] (𝟙 _)).app _
        (diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2)))) =
      const (nerveEquiv.symm 0) := by
    induction k with
    | zero => exact homOfVertex_diagramVertex _
    | succ k ih =>
      rw [Function.iterate_succ_apply', comp_app_apply']
      exact T.obj_const_zero_nerve_fin_two _ ih
  have hseq : A.seq = const (diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) :
      nerve (Fin 2) ⟶ nerve (Fin 2))) := by
    refine hom_ext_ihom_nerve fun v x ↦ ?_
    rw [const_app_zero, homOfVertex_diagramVertex, const_nerveEquiv_symm_app]
    have hv : seqIndex.{0}.δ 1 (ComposableArrows.mk₁ (homOfLE
        (show (⟨(v.obj 0).down⟩ : ULift.{0} ℕ) ≤ ⟨(v.obj 0).down + 1⟩ from Nat.le_succ _))) = v :=
      ComposableArrows.ext₀ rfl
    have hs := (δ_naturality_apply A.seq 1 _).trans
      ((congrArg (((ihom (nerve (Fin 2))).obj (nerve (Fin 2))).δ 1)
        (A.seq_edge (v.obj 0).down)).trans
        ((δ_naturality_apply _ 1 _).symm.trans (congrArg _ (T.θ_edge _).1)))
    rw [hv] at hs
    rw [hs, hiter, const_nerveEquiv_symm_app]
  apply hom_ext_nerve_of_vertices
  intro x
  refine (eq_zero_of_obj_le_zero ?_).trans (const_nerveEquiv_symm_app _ x).symm
  have h := coconeApex_le_of_isColimitCocone (evalAt _ x) _ hseq _ A.isColimit
  rwa [evalAt_diagramVertex_const_nerve, evalAt_app] at h

/-- The `k`-th stage of a Taylor tower is `k`-excisive (not `(k + 1)`-excisive only). -/
theorem TaylorTower.exists_isNExcisive {C D : SSet.{u}} {F : ((ihom C).obj D) _⦋0⦌}
    (t : TaylorTower F) (k : ℕ) :
    ∃ c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌, coconeEdge c = yonedaEquiv (lift (𝟙 Δ[1])
      (const (nerveEquiv.symm (⟨OrderDual.toDual k⟩ : ULift.{u} ℕᵒᵈ))) ≫
        legsMap (coneLegs t.cone)) ∧ IsNExcisive k (homOfVertex (coconeApex c)) := by
  obtain ⟨c, hc, he⟩ := t.isApprox k
  exact ⟨c, he, IsReflection.apex hc⟩

/-- The map to the limit of the tower starts at `F` (it is `F ⟶ lim P_n F`, not the reverse). -/
theorem TaylorTower.LimitMap.coneApex_src {C D : SSet.{u}} {F : ((ihom C).obj D) _⦋0⦌}
    {t : TaylorTower F} (L : t.LimitMap) : coneApex ((coneSpace t.tower).δ 1 L.map) = F := by
  rw [L.map_src, t.apex_eq]

/-- On `N(0 < 1)`, a `k`-excisive functor has `G(1) ≤ G(0)`: it carries the strongly cocartesian
cube `U ↦ C_U(0)` of a pointed cone (`0` at `∅`, `1` elsewhere) to a cartesian one. -/
theorem le_of_isNExcisive_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2))) (k : ℕ)
    (G : nerve (Fin 2) ⟶ nerve (Fin 2)) (hG : IsNExcisive k G) :
    (G.app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2) : (nerve (Fin 2)) _⦋0⦌)).obj 0 ≤
      (G.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2) : (nerve (Fin 2)) _⦋0⦌)).obj 0 := by
  let q := lift (const (nerveEquiv.symm (0 : Fin 2))) (FinInj.cubeIncl.{0} (k + 1)) ≫ J.obj
  obtain ⟨c, hc, -, hlim⟩ := hG q (J.isStronglyCocartesian (k + 1) _)
  have hp : nerveIncl ({U | U.down.Nonempty} : Set (ULift.{0} (Finset (Fin (k + 1))))) ≫ q ≫ G =
      const (G.app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2) : (nerve (Fin 2)) _⦋0⦌)) := by
    refine hom_ext_nerve_of_vertices fun a ↦ ?_
    rw [const_app_zero, comp_app_apply', comp_app_apply', comp_app_apply', lift_app',
      const_nerveEquiv_symm_app]
    exact congrArg (G.app _) (J.obj_cubeIncl_nerve_fin_two _ a)
  have h := le_coneApex_of_isLimitCone (𝟙 _) _ hp c hlim
  have e0 : (const (nerveEquiv.symm (0 : Fin 2)) : cube (k + 1) ⟶ nerve (Fin 2)).app (op ⦋0⦌)
      (nerveEquiv.symm ⟨∅⟩) = nerveEquiv.symm 0 := const_nerveEquiv_symm_app _ _
  have e1 : (FinInj.cubeIncl.{0} (k + 1)).app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩) =
      nerveEquiv.symm ⟨∅⟩ :=
    (cubeIncl_app_zero _ _).trans
      (congrArg (fun s ↦ nerveEquiv.symm (⟨s⟩ : FinInj.{0})) (Finset.map_empty _))
  have hq : q.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩) = nerveEquiv.symm 0 :=
    (congrArg₂ (fun a b ↦ J.obj.app _ (a, b)) e0 e1).trans
      (pointedConeFunctor_obj_nerve_fin_two J).1
  exact h.trans_eq (congrArg (fun v : (nerve (Fin 2)) _⦋0⦌ ↦ v.obj 0)
    (hc.trans (congrArg (G.app _) hq)))

/-- On `N(0 < 1)`, a `k`-excisive `G` above `id` is `const 1`. -/
theorem eq_const_one_of_isNExcisive_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2)))
    (k : ℕ) (G : nerve (Fin 2) ⟶ nerve (Fin 2)) (hG : IsNExcisive k G)
    (hid : ∀ x : (nerve (Fin 2)) _⦋0⦌, x.obj 0 ≤ (G.app _ x).obj 0) :
    G = (const (nerveEquiv.symm (1 : Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2)) := by
  have h1 : G.app (op ⦋0⦌) (nerveEquiv.symm 1) = nerveEquiv.symm 1 :=
    eq_one_of_one_le_obj (hid (nerveEquiv.symm 1))
  have h0 : G.app (op ⦋0⦌) (nerveEquiv.symm 0) = nerveEquiv.symm 1 := eq_one_of_one_le_obj
    ((congrArg (fun v : (nerve (Fin 2)) _⦋0⦌ ↦ v.obj 0) h1).symm.le.trans
      (le_of_isNExcisive_nerve_fin_two J k G hG))
  refine hom_ext_nerve_of_vertices fun x ↦ ?_
  rw [const_nerveEquiv_symm_app]
  rcases eq_zero_or_eq_one x with rfl | rfl
  · exact h0
  · exact h1

/-- Every Taylor tower of `id : N(0 < 1) ⟶ N(0 < 1)` is constant at `P_k(id) = const 1`. -/
theorem TaylorTower.tower_id_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2)))
    (t : TaylorTower (diagramVertex (𝟙 (nerve (Fin 2))))) (k : ℕ) :
    homOfVertex (t.tower.app (op ⦋0⦌) (nerveEquiv.symm (⟨OrderDual.toDual k⟩ : ULift.{0} ℕᵒᵈ))) =
      const (nerveEquiv.symm 1) := by
  obtain ⟨c, hc, he⟩ := t.isApprox k
  have hδ := congrArg (((ihom (nerve (Fin 2))).obj (nerve (Fin 2))).δ 0) he
  rw [coconeEdge, δ_zero_legsMap, δ_zero_legsMap, (legsMap_coconeLegs_app c _).2] at hδ
  have hv : (const (nerveEquiv.symm (⟨OrderDual.toDual k⟩ : ULift.{0} ℕᵒᵈ)) :
      (Δ[1] : SSet.{0}) ⟶ nerve (ULift.{0} ℕᵒᵈ)).app _ (stdSimplex.obj₀Equiv.symm 1) =
        nerveEquiv.symm (⟨OrderDual.toDual k⟩ : ULift.{0} ℕᵒᵈ) :=
    const_nerveEquiv_symm_app _ _
  have hT : t.tower.app (op ⦋0⦌) (nerveEquiv.symm ⟨OrderDual.toDual k⟩) = coconeApex c :=
    ((legsMap_coneLegs_app t.cone _).2.symm.trans (congrArg (fun w ↦
      (legsMap (coneLegs t.cone)).app _ (stdSimplex.obj₀Equiv.symm 1, w)) hv.symm)).trans hδ.symm
  refine (congrArg homOfVertex hT).trans ?_
  refine eq_const_one_of_isNExcisive_nerve_fin_two J k _ (IsReflection.apex hc) fun x ↦ ?_
  have hF : (yonedaEquiv.symm (diagramVertex (𝟙 (nerve (Fin 2))))).app _
      (stdSimplex.obj₀Equiv.symm 0) = diagramVertex (𝟙 _) := by
    rw [yonedaEquiv_symm_eq_const, const_app_zero]
  have hx : (evalAt (nerve (Fin 2)) x).app _ (diagramVertex (𝟙 (nerve (Fin 2)))) = x := by
    rw [evalAt_app, homOfVertex_diagramVertex]
    rfl
  have h := le_coconeApex (evalAt _ x) c (stdSimplex.obj₀Equiv.symm 0)
  rwa [hF, hx, evalAt_app] at h

/-- Degenerate case of an already excisive `F`: every Taylor tower of `const 0 : N(0 < 1) ⟶
N(0 < 1)` is constant at `P_k(const 0) = const 0`. `const 0` is `k`-excisive, so the identity
cocone lies in the class and the reflection maps to it. -/
theorem TaylorTower.tower_const_zero_nerve_fin_two
    (t : TaylorTower (diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) :
      nerve (Fin 2) ⟶ nerve (Fin 2)))) (k : ℕ) :
    homOfVertex (t.tower.app (op ⦋0⦌) (nerveEquiv.symm (⟨OrderDual.toDual k⟩ : ULift.{0} ℕᵒᵈ))) =
      const (nerveEquiv.symm 0) := by
  obtain ⟨c, ⟨h, hi⟩, he⟩ := t.isApprox k
  have hδ := congrArg (((ihom (nerve (Fin 2))).obj (nerve (Fin 2))).δ 0) he
  rw [coconeEdge, δ_zero_legsMap, δ_zero_legsMap, (legsMap_coconeLegs_app c _).2] at hδ
  have hv : (const (nerveEquiv.symm (⟨OrderDual.toDual k⟩ : ULift.{0} ℕᵒᵈ)) :
      (Δ[1] : SSet.{0}) ⟶ nerve (ULift.{0} ℕᵒᵈ)).app _ (stdSimplex.obj₀Equiv.symm 1) =
        nerveEquiv.symm (⟨OrderDual.toDual k⟩ : ULift.{0} ℕᵒᵈ) :=
    const_nerveEquiv_symm_app _ _
  have hT : t.tower.app (op ⦋0⦌) (nerveEquiv.symm ⟨OrderDual.toDual k⟩) = coconeApex c :=
    ((legsMap_coneLegs_app t.cone _).2.symm.trans (congrArg (fun w ↦
      (legsMap (coneLegs t.cone)).app _ (stdSimplex.obj₀Equiv.symm 1, w)) hv.symm)).trans hδ.symm
  refine (congrArg homOfVertex hT).trans ?_
  apply hom_ext_nerve_of_vertices
  intro x
  refine (eq_zero_of_obj_le_zero ?_).trans (const_nerveEquiv_symm_app _ x).symm
  have hle := reflection_apex_le_aux (S := fun G ↦ IsNExcisive k (homOfVertex G))
    (isNExcisive_diagramVertex_const_zero _ k) _ (yonedaEquiv_symm_eq_const _) c h hi x
  rwa [evalAt_diagramVertex_const_nerve, evalAt_app] at hle

/-- A limit cone over a Taylor tower gives a map to it (the space of such maps is contractible by
`IsLimitCone`). -/
theorem TaylorTower.nonempty_limitMap {C D : SSet.{u}} {F : ((ihom C).obj D) _⦋0⦌}
    (t : TaylorTower F) (h : ∃ c : (coneSpace t.tower) _⦋0⦌, IsLimitCone c) :
    Nonempty t.LimitMap := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (hc t.cone)
  obtain ⟨m, h1, h0⟩ := exists_edge_of_homSpace e
  exact ⟨⟨c, hc, m, h1, h0⟩⟩

/-- For the tower of `id` on `N(0 < 1)`, `lim_k P_k(id) = const 1`. -/
theorem TaylorTower.LimitMap.apex_id_nerve_fin_two (J : PointedConeFunctor (nerve (Fin 2)))
    {t : TaylorTower (diagramVertex (𝟙 (nerve (Fin 2))))} (L : t.LimitMap) :
    homOfVertex (coneApex L.limit) = const (nerveEquiv.symm 1) := by
  have hp : t.tower = const (diagramVertex (const (nerveEquiv.symm (1 : Fin 2)) :
      nerve (Fin 2) ⟶ nerve (Fin 2))) := by
    refine hom_ext_ihom_nerve fun v x ↦ ?_
    have hv : v = nerveEquiv.symm (⟨OrderDual.toDual (OrderDual.ofDual (nerveEquiv v).down)⟩ :
        ULift.{0} ℕᵒᵈ) := (nerveEquiv.symm_apply_apply v).symm
    have hr : (homOfVertex ((const (diagramVertex (const (nerveEquiv.symm (1 : Fin 2)) :
        nerve (Fin 2) ⟶ nerve (Fin 2)))).app _ v)).app _ x = nerveEquiv.symm 1 := by
      rw [const_app_zero, homOfVertex_diagramVertex, const_nerveEquiv_symm_app]
    refine ((congrArg (fun w ↦ (homOfVertex (t.tower.app _ w)).app _ x) hv).trans ?_).trans hr.symm
    exact (congrArg (fun H ↦ H.app _ x) (t.tower_id_nerve_fin_two J _)).trans
      (const_nerveEquiv_symm_app _ x)
  apply hom_ext_nerve_of_vertices
  intro x
  refine (eq_one_of_one_le_obj ?_).trans (const_nerveEquiv_symm_app _ x).symm
  have h := le_coneApex_of_isLimitCone (evalAt _ x) _ hp _ L.isLimit
  rwa [evalAt_diagramVertex_const_nerve, evalAt_app] at h

/-- Test (HA 6.1.2.1): a constant functor at a final object is `n`-reduced; here every functor
into a terminal simplicial set, for every `n`. -/
theorem isNReduced_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ+) (F : C ⟶ D) :
    IsNReduced n F := by
  have hF : IsTerminal ((ihom C).obj D) := hD.isTerminalObj (ihom C)
  exact ⟨yonedaEquiv ((isTerminal_coconeSpace hF _).from Δ[0]),
    isReflection_of_isTerminal hF _ (fun _ ↦ isNExcisive_of_isTerminal hD _ _) _,
    isHomTerminal_of_isTerminal hF _⟩

/-- A non-instance: the constant functor `Δ⁰ ⟶ N(0 < 1)` at the non-final vertex `0` is not
`1`-reduced: it is its own `0`-excisive approximation, and `0` is not final. -/
theorem not_isNReduced_one_const_zero_fin_two :
    ¬ IsNReduced 1 (const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) := by
  rintro ⟨c, ⟨h, hi⟩, hT⟩
  have hle := reflection_apex_le_aux
    (S := fun G ↦ IsNExcisive ((1 : ℕ+) - 1 : ℕ) (homOfVertex G))
    (isNExcisive_diagramVertex_const_zero _ _) _ (yonedaEquiv_symm_eq_const _) c h hi
    (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨e⟩ := nonempty_of_trivialFibrations (hT (diagramVertex
    (const (nerveEquiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))))
  have hge := le_of_homSpace (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)) e
  have h0 := evalAt_diagramVertex_const (C := (Δ[0] : SSet.{0})) (X := nerve (Fin 2))
    (nerveEquiv.symm (0 : Fin 2))    (stdSimplex.obj₀Equiv.symm 0)
  have h1 := evalAt_diagramVertex_const (C := (Δ[0] : SSet.{0})) (X := nerve (Fin 2))
    (nerveEquiv.symm (1 : Fin 2))    (stdSimplex.obj₀Equiv.symm 0)
  exact absurd ((congrArg (fun s : (nerve (Fin 2)) _⦋0⦌ ↦ s.obj 0) h1).symm.le.trans
    (hge.trans (hle.trans (congrArg (fun s : (nerve (Fin 2)) _⦋0⦌ ↦ s.obj 0) h0).le)))
    (by decide)

/-- `Exc^n_*(C, D) ⊆ Exc_n(C, D)`. -/
theorem excReduced_le_exc (n : ℕ) (C D : SSet.{u}) : excReduced n C D ≤ exc n C D :=
  fun _ _ h f ↦ (h f).1

/-- A non-instance: the constant functor at `0 ∈ N(0 < 1)` is `n`-excisive but not in
`Exc^n_*(Δ⁰, N(0 < 1))`. -/
theorem diagramVertex_const_zero_not_mem_excReduced (n : ℕ) :
    diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) ∉
      (excReduced n Δ[0] (nerve (Fin 2))).obj (op ⦋0⦌) := fun h ↦
  not_isNReduced_one_const_zero_fin_two (by
    have := (mem_fullSubcomplex_zero.1 h).2
    rwa [homOfVertex_diagramVertex] at this)

/-- Degenerate case `D = Δ⁰`: every functor is reduced and excisive,
`Exc^n_*(C, Δ⁰) = Fun(C, Δ⁰)`. -/
theorem excReduced_stdSimplex_zero (n : ℕ) (C : SSet.{u}) : excReduced n C Δ[0] = ⊤ :=
  le_antisymm le_top fun _ _ _ _ ↦ ⟨isNExcisive_of_isTerminal stdSimplex.isTerminalObj₀ _ _,
    isNReduced_of_isTerminal stdSimplex.isTerminalObj₀ _ _⟩

/-- A non-instance: the constant functor at `0 ∈ N(0 < 1)` is `1`-excisive but not
`1`-homogeneous. -/
theorem not_isHomogeneousOfDegree_one_const_zero :
    ¬ IsHomogeneousOfDegree 1
      (const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) :=
  fun h ↦ not_isNReduced_one_const_zero_fin_two h.2

/-- An `n`-homogeneous functor is `n`-excisive. -/
theorem IsHomogeneousOfDegree.isNExcisive {n : ℕ+} {C D : SSet.{u}} {F : C ⟶ D}
    (h : IsHomogeneousOfDegree n F) : IsNExcisive n F :=
  h.1

/-- A constant functor at a final object (here into `Δ⁰`) is `n`-homogeneous. -/
theorem isHomogeneousOfDegree_of_isTerminal {C D : SSet.{u}} (hD : IsTerminal D) (n : ℕ+)
    (F : C ⟶ D) : IsHomogeneousOfDegree n F :=
  ⟨isNExcisive_of_isTerminal hD _ _, isNReduced_of_isTerminal hD _ _⟩

/-- A non-instance: the constant functor at `0 ∈ N(0 < 1)` is not in `Homog^1(Δ⁰, N(0 < 1))`. -/
theorem diagramVertex_const_zero_not_mem_homog :
    diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) ∉
      (homog 1 Δ[0] (nerve (Fin 2))).obj (op ⦋0⦌) := fun h ↦
  not_isHomogeneousOfDegree_one_const_zero (by
    have := mem_fullSubcomplex_zero.1 h
    rwa [homOfVertex_diagramVertex] at this)

/-- Degenerate case `D = Δ⁰`: `Homog^n(C, Δ⁰) = Fun(C, Δ⁰)`. -/
theorem homog_stdSimplex_zero (n : ℕ+) (C : SSet.{u}) : homog n C Δ[0] = ⊤ :=
  le_antisymm le_top fun _ _ _ _ ↦ isHomogeneousOfDegree_of_isTerminal stdSimplex.isTerminalObj₀ _ _

/-- Agreement: `ν` is Mathlib's `MonoidalClosed.pre` along `C_* ⟶ C`, i.e. composition with the
forgetful functor. -/
theorem homOfVertex_restrictPointed {C D : SSet.{u}} (t : C _⦋0⦌) (F : ((ihom C).obj D) _⦋0⦌) :
    homOfVertex ((restrictPointed t D).app _ F) = homOfVertex (((MonoidalClosed.pre
      (comma.toProd (yonedaEquiv.symm t : Δ[0] ⟶ C) (𝟙 C) ≫ snd _ _)).app D).app _ F) ∧
    homOfVertex ((restrictPointed t D).app _ F) =
      (comma.toProd (yonedaEquiv.symm t : Δ[0] ⟶ C) (𝟙 C) ≫ snd _ _) ≫ homOfVertex F :=
  ⟨rfl, homOfVertex_pre_app _ F⟩

/-- `ν` of the constant functor at `0 ∈ N(0 < 1)` is constant at `0` on `N(0 < 1)_*`. -/
theorem restrictPointed_const (t : (nerve (Fin 2)) _⦋0⦌) :
    homOfVertex ((restrictPointed t (nerve (Fin 2))).app _ (diagramVertex
      (const (nerveEquiv.symm (0 : Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2)))) =
        const (nerveEquiv.symm 0) := by
  rw [(homOfVertex_restrictPointed _ _).2, homOfVertex_diagramVertex]
  exact comp_const _ _

end SSet

