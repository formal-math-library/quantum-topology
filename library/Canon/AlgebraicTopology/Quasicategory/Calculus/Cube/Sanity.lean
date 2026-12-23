import Canon.AlgebraicTopology.Quasicategory.Calculus.Cube

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

namespace Finset

/-- `P≤(-1)(S)` is empty: no set has a negative number of elements. -/
theorem subsetsLE_neg_one (S : Type) : subsetsLE S (-1) = ∅ :=
  Set.eq_empty_of_forall_notMem fun U (h : (U.card : ℤ) ≤ -1) ↦ by omega

/-- `{0} ∈ P≤1(Fin 2)` and `{0, 1} ∉ P≤1(Fin 2)`. -/
theorem singleton_mem_subsetsLE_one :
    ({0} : Finset (Fin 2)) ∈ subsetsLE (Fin 2) 1 ∧
      ({0, 1} : Finset (Fin 2)) ∉ subsetsLE (Fin 2) 1 :=
  ⟨show (({0} : Finset (Fin 2)).card : ℤ) ≤ 1 by decide,
    show ¬ ((({0, 1} : Finset (Fin 2)).card : ℤ) ≤ 1) by decide⟩

/-- `P>i(S)` is the complement of `P≤i(S)`. -/
theorem subsetsGT_eq_compl (S : Type) (i : ℤ) : subsetsGT S i = (subsetsLE S i)ᶜ := by
  ext U
  simp [subsetsGT, subsetsLE]

/-- `{0, 1} ∈ P>1(Fin 2)`. -/
theorem pair_mem_subsetsGT_one : ({0, 1} : Finset (Fin 2)) ∈ subsetsGT (Fin 2) 1 :=
  show (1 : ℤ) < (({0, 1} : Finset (Fin 2)).card : ℤ) by decide

end Finset

namespace SSet

namespace CubeSanity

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

/-- Colimit-diagram conditions over equal index sets agree. -/
theorem isColimitOver_congr {P : Type u} [Preorder P] {X : SSet.{u}} (q : nerve P ⟶ X)
    {A B : Set P} (h : A = B) (t : P) (hA : ∀ a ∈ A, a ≤ t) (hB : ∀ a ∈ B, a ≤ t) :
    IsColimitOver q A t hA ↔ IsColimitOver q B t hB := by
  subst h
  rfl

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

/-- In the nerve of a poset, a limit cone has the largest apex: every cone's apex lies below it. -/
theorem coneApex_le_of_isLimitCone {K : SSet.{u}} {P : Type u} [PartialOrder P]
    {p : K ⟶ nerve P} {c : (coneSpace p) _⦋0⦌} (hc : IsLimitCone c) (w : (coneSpace p) _⦋0⦌) :
    (coneApex w).obj 0 ≤ (coneApex c).obj 0 := by
  obtain ⟨h⟩ := nonempty_of_trivialFibrations (hc w)
  exact le_of_homSpace (pullback.snd _ _) h

/-- Along a map to the nerve of a poset, a colimit cocone's apex lies below every cocone's apex. -/
theorem coconeApex_le_of_isColimitCocone {K X : SSet.{u}} {P : Type u} [PartialOrder P]
    {p : K ⟶ X} {c : (coconeSpace p) _⦋0⦌} (hc : IsColimitCocone c) (w : (coconeSpace p) _⦋0⦌)
    (f : X ⟶ nerve P) : (f.app _ (coconeApex c)).obj 0 ≤ (f.app _ (coconeApex w)).obj 0 := by
  obtain ⟨h⟩ := nonempty_of_trivialFibrations (hc w)
  exact le_of_homSpace (pullback.snd _ _ ≫ f) h

/-- The apex of the constant cone at `x` is `x`. -/
theorem coneApex_constCone {K X : SSet.{u}} (x : X _⦋0⦌) :
    coneApex (yonedaEquiv (constCone (K := K) x)) = x := by
  rw [coneApex, ← yonedaEquiv_comp, constCone, pullback.lift_snd, yonedaEquiv_const]

/-- A vertex of `N(0 < 1)` above `1` is `1`. -/
theorem eq_one_of_one_le_obj {s : (nerve (Fin 2)) _⦋0⦌} (h : 1 ≤ s.obj 0) :
    s = nerveEquiv.symm 1 := by
  ext k
  fin_cases k
  exact le_antisymm (Fin.le_last _) h

/-- Under a constant diagram at `1` in `N(0 < 1)`, every map to the cocone space has its legs
constant at `1`. -/
theorem coconeSpace_const_one_legs {K W : SSet.{0}}
    (x : W ⟶ coconeSpace (const (nerveEquiv.symm (1 : Fin 2)) : K ⟶ nerve (Fin 2))) :
    uncurry (uncurry (x ≫ pullback.fst _ _)) = const (nerveEquiv.symm 1) := by
  have hcond := x ≫= pullback.condition
  have h0 := evVertex_cond_diagram (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) _ 0
    (by simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst _ _) hcond)
  have hv (k : K _⦋0⦌) (w : W _⦋0⦌) :
      (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm 0, (k, w)) =
        nerveEquiv.symm 1 := by
    have e : ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ▷ (K ⊗ W)).app _
        (stdSimplex.obj₀Equiv.symm 0, (k, w)) = (stdSimplex.obj₀Equiv.symm 0, (k, w)) :=
      Prod.ext (const_app_zero (X := (Δ[0] : SSet.{0})) (Y := Δ[1]) _
        (stdSimplex.obj₀Equiv.symm 0)) rfl
    refine Eq.trans (congrArg (fun y ↦ (uncurry (uncurry (x ≫ pullback.fst _ _))).app _ y)
      e.symm) ?_
    exact (congrArg (fun f ↦ f.app _ (stdSimplex.obj₀Equiv.symm 0, (k, w))) h0).trans
      (const_app_zero _ _)
  apply hom_ext_nerve_of_vertices
  rintro ⟨i, k, w⟩
  refine (?_ : _ = nerveEquiv.symm (1 : Fin 2)).trans
    (const_app_zero (Y := nerve (Fin 2)) _ _).symm
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases i
  · exact hv k w
  · exact eq_one_of_one_le_obj (((congrArg (fun s : (nerve (Fin 2)) _⦋0⦌ ↦ s.obj 0)
      (hv k w)).symm.le).trans (le_of_stdSimplex_one_tensor
      (uncurry (uncurry (x ≫ pullback.fst _ _))) (k, w)))

/-- Under a constant diagram at `1` in `N(0 < 1)` with a vertex, every map to the cocone space
has apex constant at `1`. -/
theorem coconeSpace_const_one_apex {K W : SSet.{0}} (k : K _⦋0⦌)
    (x : W ⟶ coconeSpace (const (nerveEquiv.symm (1 : Fin 2)) : K ⟶ nerve (Fin 2))) :
    x ≫ pullback.snd _ _ = const (nerveEquiv.symm 1) := by
  have hcond := x ≫= pullback.condition
  have h1 := evVertex_cond_apex (x ≫ pullback.fst _ _) (x ≫ pullback.snd _ _) 1
    (by simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd _ _) hcond)
  replace h1 := (congrArg (_ ≫ ·) (coconeSpace_const_one_legs x)).symm.trans h1
  erw [comp_const] at h1
  have e : (lift (const (stdSimplex.obj₀Equiv.symm 0)) (lift (const k) (𝟙 W)) :
      W ⟶ Δ[0] ⊗ (K ⊗ W)) ≫ snd _ _ ≫ snd _ _ ≫ x ≫ pullback.snd _ _ = x ≫ pullback.snd _ _ := by
    rw [lift_snd_assoc, lift_snd_assoc, Category.id_comp]
  rw [← e, ← h1]
  erw [comp_const]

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

/-- Under a constant diagram at `1` in `N(0 < 1)` with a vertex, the cocone space is final. -/
noncomputable def isTerminalCoconeSpaceConstOne {K : SSet.{0}} (k : K _⦋0⦌) :
    IsTerminal (coconeSpace (const (nerveEquiv.symm (1 : Fin 2)) : K ⟶ nerve (Fin 2))) :=
  IsTerminal.ofUniqueHom (fun W ↦ stdSimplex.isTerminalObj₀.from W ≫ constCocone _)
    fun _ a ↦ pullback.hom_ext
      (uncurry_injective (uncurry_injective
        ((coconeSpace_const_one_legs a).trans (coconeSpace_const_one_legs _).symm)))
      ((coconeSpace_const_one_apex k a).trans (coconeSpace_const_one_apex k _).symm)

/-- A constant diagram at `1` in `N(0 < 1)` is a colimit diagram under every nonempty `A`. -/
theorem isColimitOver_const_one {P : Type} [Preorder P] (A : Set P) (t : P)
    (ht : ∀ a ∈ A, a ≤ t) (a : A) :
    IsColimitOver (const (nerveEquiv.symm (1 : Fin 2)) : nerve P ⟶ nerve (Fin 2)) A t ht := by
  unfold IsColimitOver
  erw [comp_const, comp_const]
  refine ⟨yonedaEquiv (constCocone _), ?_, ?_,
    isHomInitial_of_isTerminal (isTerminalCoconeSpaceConstOne (nerveEquiv.symm a)) _⟩
  · refine Eq.trans ?_ (const_app_zero _ _).symm
    exact coconeApex_constCocone _
  · have hl : yonedaEquiv.symm (coconeLegs (yonedaEquiv (constCocone (K := nerve A)
        (X := nerve (Fin 2)) (nerveEquiv.symm 1)))) = constCocone _ ≫ pullback.fst _ _ :=
      (Equiv.symm_apply_eq _).2 (yonedaEquiv_comp _ _).symm
    refine (legsMap_eq _).trans ((congrArg (fun g ↦ Δ[1] ◁ lift (𝟙 _)
      (stdSimplex.isTerminalObj₀.from _) ≫ uncurry (uncurry g)) hl).trans ?_)
    exact (congrArg (_ ≫ ·) (coconeSpace_const_one_legs _)).trans (comp_const _ _)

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

end CubeSanity

open CubeSanity

/-- The decomposition `Fin 3 = {0} ⊔ {1} ⊔ {2}`: `T₋ = {0}`, `T = {1}`, `T₊ = {2}`. -/
def faceSign : Fin 3 → SignType := ![.neg, .zero, .pos]

/-- Addition `N(ℕ) × N(ℕ) ⟶ N(ℕ)`, a tensor map on the nerve of `(ℕ, ≤)` with unit `0`. -/
def addNerve : nerve ℕ ⊗ nerve ℕ ⟶ nerve ℕ where
  app _ := ↾fun x ↦ Monotone.functor (f := fun i ↦ x.1.obj i + x.2.obj i)
    fun _ _ h ↦ Nat.add_le_add (x.1.monotone h) (x.2.monotone h)
  naturality _ _ _ := rfl

/-- `max : N(0 < 1) × N(0 < 1) ⟶ N(0 < 1)`, a tensor map on the nerve of `Fin 2` with unit `0`. -/
def cubeMaxNerve : nerve (Fin 2) ⊗ nerve (Fin 2) ⟶ nerve (Fin 2) where
  app _ := ↾fun x ↦ Monotone.functor (f := fun i ↦ max (x.1.obj i) (x.2.obj i))
    fun _ _ h ↦ max_le_max (x.1.monotone h) (x.2.monotone h)
  naturality _ _ _ := rfl

/-- Agreement: for `S = Fin k`, `N(P(S))` (with its finiteness hypothesis) is the helper
`SSet.cube k` of `Calculus.Excisive`. -/
theorem cubeOn_fin (k : ℕ) :
    @cubeOn.{u, 0} (Fin k) (Finite.of_fintype _) = cube.{u} k := rfl

/-- `N(P(Fin 2))` has `2² = 4` vertices. -/
theorem card_cubeOn_fin_two_vertices : Nat.card ((cubeOn.{0, 0} (Fin 2)) _⦋0⦌) = 4 := by
  refine (Nat.card_congr (nerveEquiv (C := ULift.{0} (Finset (Fin 2))))).trans ?_
  simp [Fintype.card_finset]

/-- If `X` has no vertices there is no cube in `X`: `Cb^∅_X` has no vertices. -/
theorem isEmpty_cubeCategory_vertices :
    IsEmpty ((cubeCategory.{0, 0} (Fin 0) (nerve (Discrete PEmpty.{1}))) _⦋0⦌) :=
  ⟨fun v ↦ (nerveEquiv ((homOfVertex v).app (op ⦋0⦌)
    (nerveEquiv.symm (⟨∅⟩ : ULift.{0} (Finset (Fin 0)))))).as.elim⟩

/-- The `{1}`-face of the identity `Fin 3`-cube for `T₋ = {0}`, `T₊ = {2}` starts at `{0}`. -/
theorem cubeFace_faceSign_bot :
    (nerveEquiv ((cubeFace.{0, 0} faceSign (𝟙 (cubeOn.{0, 0} (Fin 3)))).app (op ⦋0⦌)
      (nerveEquiv.symm (⟨∅⟩ : ULift.{0} (Finset {s // faceSign s = .zero}))))).down = {0} := by
  decide

/-- Degenerate labelling `d ≡ -` (`T₋ = S`, `T = ∅`): the face of the identity cube is `S`. -/
theorem cubeFace_const_neg (S : Type) [Fintype S] [DecidableEq S]
    (x : ComposableArrows (ULift.{0} (Finset {_s : S // SignType.neg = .zero})) 0) :
    (((cubeFace.{0, 0} (fun _ : S ↦ .neg) (𝟙 (cubeOn.{0, 0} S))).app (op ⦋0⦌) x :
      ComposableArrows (ULift.{0} (Finset S)) 0).obj 0).down = Finset.univ := by
  change (Finset.univ.filter fun _ : S ↦ SignType.neg = .neg) ∪
    (x.obj 0).down.map (Function.Embedding.subtype _) = _
  ext s
  simp

/-- Degenerate labelling `d ≡ +` (`T₋ = ∅`, `T = ∅`): the face of the identity cube is `∅`. -/
theorem cubeFace_const_pos (S : Type) [Fintype S] [DecidableEq S]
    (x : ComposableArrows (ULift.{0} (Finset {_s : S // SignType.pos = .zero})) 0) :
    (((cubeFace.{0, 0} (fun _ : S ↦ .pos) (𝟙 (cubeOn.{0, 0} S))).app (op ⦋0⦌) x :
      ComposableArrows (ULift.{0} (Finset S)) 0).obj 0).down = ∅ := by
  change (Finset.univ.filter fun _ : S ↦ SignType.pos = .neg) ∪
    (x.obj 0).down.map (Function.Embedding.subtype _) = _
  ext s
  simp

/-- Agreement with the helper `SSet.IsCartesianCube` of `Calculus.Excisive` for `S = Fin k`. -/
theorem isCartesianCubeOn_iff {X : SSet.{u}} {k : ℕ} (q : cube.{u} k ⟶ X) :
    IsCartesianCubeOn.{u, 0} (S := Fin k) q ↔ IsCartesianCube q :=
  Iff.rfl

/-- The constant `Fin 2`-cube at `0` in `N(0 < 1)` is cartesian, although `0` is not final. -/
theorem isCartesianCubeOn_const_zero :
    IsCartesianCubeOn.{0, 0}
      (const (nerveEquiv.symm (0 : Fin 2)) : cubeOn.{0, 0} (Fin 2) ⟶ nerve (Fin 2)) :=
  isLimitOver_const_zero _ _ _ ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩

/-- Over a diagram constant at `1` in `N(0 < 1)`, a limit cone has apex `1`: the constant cone at
`1` maps to it. -/
theorem coneApex_eq_one_of_isLimitCone {K : SSet.{0}} {p : K ⟶ nerve (Fin 2)}
    (hp : p = const (nerveEquiv.symm 1)) (c : (coneSpace p) _⦋0⦌) (hc : IsLimitCone c) :
    (coneApex c).obj 0 = 1 := by
  subst hp
  have hle := coneApex_le_of_isLimitCone hc
    (yonedaEquiv (constCone (K := K) (X := nerve (Fin 2)) (nerveEquiv.symm 1)))
  erw [coneApex_constCone] at hle
  exact (by decide : ∀ a : Fin 2, 1 ≤ a → a = 1) _ hle

/-- Degenerate case `S = ∅`: the empty cube at the non-final vertex `0` of `N(0 < 1)` is not
cartesian (an `∅`-cube is cartesian iff its vertex is final). -/
theorem not_isCartesianCubeOn_empty_zero :
    ¬ IsCartesianCubeOn.{0, 0}
      (const (nerveEquiv.symm (0 : Fin 2)) : cubeOn.{0, 0} (Fin 0) ⟶ nerve (Fin 2)) := by
  rintro ⟨c, hapex, -, hc⟩
  have h1 := coneApex_eq_one_of_isLimitCone (hom_ext_nerve_of_vertices fun s ↦
    (Finset.Nonempty.ne_empty (nerveEquiv s).2 (Finset.eq_empty_of_isEmpty _)).elim) c hc
  rw [hapex.trans (const_app_zero (X := cubeOn.{0, 0} (Fin 0)) (Y := nerve (Fin 2)) _ _)] at h1
  exact absurd h1 (show (0 : Fin 2) ≠ 1 by decide)

/-- Agreement with the helper `SSet.IsStronglyCocartesianCube` of `Calculus.Excisive` for
`S = Fin k` (`P≤1` there is `card ≤ 1` over `ℕ`). -/
theorem isStronglyCocartesianCubeOn_iff {X : SSet.{u}} {k : ℕ} (q : cube.{u} k ⟶ X) :
    IsStronglyCocartesianCubeOn.{u, 0} (S := Fin k) q ↔ IsStronglyCocartesianCube q :=
  forall_congr' fun T ↦ isColimitOver_congr q (Set.ext fun U ↦ by
    simp only [Set.mem_ofPred_eq, Finset.subsetsLE]
    exact and_congr_right fun _ ↦ by omega) T _ _

/-- Every `Fin 2`-cube in `Δ⁰` is strongly cocartesian. -/
theorem isStronglyCocartesianCubeOn_stdSimplex_zero (q : cubeOn.{0, 0} (Fin 2) ⟶ Δ[0]) :
    IsStronglyCocartesianCubeOn q :=
  fun T ↦ isColimitOver_of_isTerminal stdSimplex.isTerminalObj₀ q _ T _

/-- The constant `Fin 2`-cube at `1` in `N(0 < 1)` is strongly cocartesian, although `1` is not
initial and `N(0 < 1)` is not terminal. -/
theorem isStronglyCocartesianCubeOn_one :
    IsStronglyCocartesianCubeOn.{0, 0}
      (const (nerveEquiv.symm (1 : Fin 2)) : cubeOn.{0, 0} (Fin 2) ⟶ nerve (Fin 2)) :=
  fun T ↦ isColimitOver_const_one _ _ _
    ⟨⟨∅⟩, Finset.empty_subset _, show ((∅ : Finset (Fin 2)).card : ℤ) ≤ 1 by decide⟩

/-- `Exc⁰(C, D)` (reduced `1`-excisive functors) lies in `Exc_1(C, D)`. -/
theorem excZero_le_exc_one (C D : SSet.{u}) : excZero C D ≤ exc 1 C D := by
  intro _ _ h f
  exact (h f).1

/-- A constant functor with non-final value `0 ∈ N(0 < 1)` is `n`-excisive for every `n`. -/
theorem diagramVertex_const_zero_mem_exc (C : SSet.{0}) (n : ℕ) :
    diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) : C ⟶ nerve (Fin 2)) ∈
      (exc n C (nerve (Fin 2))).obj (op ⦋0⦌) := by
  refine mem_fullSubcomplex_zero.2 ?_
  show IsNExcisive n (homOfVertex _)
  rw [homOfVertex_diagramVertex]
  intro q _
  erw [comp_const]
  exact isLimitOver_const_zero _ _ _ ⟨⟨{0}⟩, Finset.singleton_nonempty 0⟩

/-- Degenerate case: if `C` has no vertices, no cube maps into `C`, so `Exc_n(C, D) = Fun(C, D)`. -/
theorem exc_of_isEmpty_vertices (n : ℕ) (D : SSet.{0}) :
    exc n (nerve (Discrete PEmpty.{1})) D = ⊤ :=
  le_antisymm le_top fun _ _ _ _ q _ ↦
    (nerveEquiv (q.app (op ⦋0⦌) (nerveEquiv.symm (⟨∅⟩ : ULift.{0} (Finset (Fin (n + 1))))))).as.elim

/-- `Q_1` is the identity functor. -/
theorem monomialFunctor_one {C : SSet.{u}} (μ : C ⊗ C ⟶ C) (e : C _⦋0⦌) :
    monomialFunctor μ e 1 = 𝟙 C :=
  rfl

/-- For addition on `N(ℕ)` with unit `0`: `Q_3(2) = 6` and `Q_0(2) = 0`. -/
theorem monomialFunctor_addNerve :
    nerveEquiv ((monomialFunctor addNerve (nerveEquiv.symm 0) 3).app (op ⦋0⦌)
      (nerveEquiv.symm 2)) = 6 ∧
    nerveEquiv ((monomialFunctor addNerve (nerveEquiv.symm 0) 0).app (op ⦋0⦌)
      (nerveEquiv.symm 2)) = 0 :=
  ⟨rfl, rfl⟩

variable {C : SSet.{u}} (μ : C ⊗ C ⟶ C) (e : C _⦋0⦌) (σ ω : C ⟶ C)

/-- `Q_m` is polynomial of degree `≤ n` for `m ≤ n`. -/
theorem isPolynomialOfDegree_monomialFunctor {m n : ℕ} (h : m ≤ n) :
    IsPolynomialOfDegree.{w} μ e σ ω n (monomialFunctor μ e m) :=
  fun _ hQ _ _ ↦ hQ m h

/-- The identity functor is polynomial of degree `≤ 1`. -/
theorem isPolynomialOfDegree_id_one : IsPolynomialOfDegree.{w} μ e σ ω 1 (𝟙 C) :=
  fun _ hQ _ _ ↦ hQ 1 le_rfl

/-- Polynomial functors of degree `≤ n` are closed under the translations `Σ ∘ -`, `Ω ∘ -`. -/
theorem IsPolynomialOfDegree.comp_translation {n : ℕ} {G : C ⟶ C}
    (h : IsPolynomialOfDegree.{w} μ e σ ω n G) :
    IsPolynomialOfDegree.{w} μ e σ ω n (G ≫ σ) ∧ IsPolynomialOfDegree.{w} μ e σ ω n (G ≫ ω) :=
  ⟨fun P hQ hT hC ↦ (hT G (h P hQ hT hC)).1, fun P hQ hT hC ↦ (hT G (h P hQ hT hC)).2⟩

/-- `Poly_m ⊆ Poly_n` for `m ≤ n`. -/
theorem IsPolynomialOfDegree.mono {m n : ℕ} (hmn : m ≤ n) {G : C ⟶ C}
    (h : IsPolynomialOfDegree.{w} μ e σ ω m G) : IsPolynomialOfDegree.{w} μ e σ ω n G :=
  fun P hQ hT hC ↦ h P (fun k hk ↦ hQ k (hk.trans hmn)) hT hC

/-- For addition on `N(ℕ)`, `Q_2 = (x ↦ 2x)` is polynomial of degree `≤ 2`. -/
theorem isPolynomialOfDegree_addNerve :
    IsPolynomialOfDegree.{w} addNerve (nerveEquiv.symm 0) (𝟙 _) (𝟙 _) 2
      (monomialFunctor addNerve (nerveEquiv.symm 0) 2) :=
  isPolynomialOfDegree_monomialFunctor _ _ _ _ le_rfl

/-- The identity of `N(ℕ)` is a vertex of `Poly_1`. -/
theorem diagramVertex_id_mem_poly :
    diagramVertex (𝟙 (nerve ℕ)) ∈
      (poly.{w} addNerve (nerveEquiv.symm 0) (𝟙 _) (𝟙 _) 1).obj (op ⦋0⦌) := by
  refine mem_fullSubcomplex_zero.2 ?_
  show IsPolynomialOfDegree.{w} _ _ _ _ 1 (homOfVertex _)
  rw [homOfVertex_diagramVertex]
  exact isPolynomialOfDegree_id_one _ _ _ _

/-- A non-instance: for `max` on `N(0 < 1)` with unit `0` and trivial translations, the identity
is not polynomial of degree `≤ 0` (`Poly_0` is spanned by the constant functor at `0`: a colimit
apex of a diagram constant at `0` lies below the constant cocone at `0`). -/
theorem not_isPolynomialOfDegree_zero_id :
    ¬ IsPolynomialOfDegree.{w} cubeMaxNerve (nerveEquiv.symm 0) (𝟙 _) (𝟙 _) 0
      (𝟙 (nerve (Fin 2))) := by
  intro h
  have key := h (fun G ↦ G = const (nerveEquiv.symm (0 : Fin 2)))
    (fun m hm ↦ by obtain rfl := Nat.le_zero.1 hm; rfl)
    (fun F hF ↦ ⟨by rw [Category.comp_id]; exact hF, by rw [Category.comp_id]; exact hF⟩)
    (fun K _ p c hc hv ↦ by
      have hp : p = const (diagramVertex (const (nerveEquiv.symm (0 : Fin 2)) :
          nerve (Fin 2) ⟶ nerve (Fin 2))) := by
        apply uncurry_injective
        apply hom_ext_nerve_of_vertices
        rintro ⟨x, k⟩
        rw [uncurry_app_vertex, uncurry_app_vertex, hv, const_app_zero,
          homOfVertex_diagramVertex]
      subst hp
      apply hom_ext_nerve_of_vertices
      intro x
      have hle := coconeApex_le_of_isColimitCocone hc (yonedaEquiv (constCocone _))
        (evalAt (nerve (Fin 2)) x)
      rw [coconeApex_constCocone, evalAt_app, evalAt_app, homOfVertex_diagramVertex] at hle
      erw [const_app_zero] at hle
      erw [const_app_zero]
      exact eq_zero_of_obj_le_zero hle)
  have h1 := congrArg (fun f : nerve (Fin 2) ⟶ nerve (Fin 2) ↦
    (f.app (op ⦋0⦌) (nerveEquiv.symm 1)).obj 0) key
  simp only at h1
  exact absurd h1 (show (1 : Fin 2) ≠ 0 by decide)

end SSet

