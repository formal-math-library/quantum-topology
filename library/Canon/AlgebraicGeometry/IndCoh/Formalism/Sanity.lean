import Canon.AlgebraicGeometry.IndCoh.Formalism
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.Set.Lattice.Image
import Mathlib.RingTheory.Polynomial.Basic

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.FormalismSanity

section General

variable {𝒮 : Type u} [Category.{v} 𝒮] {cat : 𝒮 → Type u₁} [∀ X, Category.{v₁} (cat X)]
  {schematic : MorphismProperty 𝒮} [schematic.IsMultiplicative]
  (P : IndCohPushforward 𝒮 cat schematic) {X Y : 𝒮}

/-- The two unit laws of `f_*` agree at `𝟙_X`: `(𝟙_X)_*` applied to the unit isomorphism is the
unit isomorphism at `(𝟙_X)_* M`.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
theorem pushId_hom_app_push (X : 𝒮) (M : cat X) :
    (P.pushId X).hom.app ((P.push (𝟙 X) (schematic.id_mem X)).obj M) =
      (P.push (𝟙 X) (schematic.id_mem X)).map ((P.pushId X).hom.app M) := by
  rw [← cancel_epi ((P.pushComp (𝟙 X) (𝟙 X) (schematic.id_mem X) (schematic.id_mem X)).hom.app M),
    P.pushComp_id_right, P.pushComp_id_left]

variable {proper isOpen : MorphismProperty 𝒮}

/-- The two unit laws of `f^!` agree at `𝟙_X`: `(𝟙_X)^!` applied to the unit isomorphism is the
unit isomorphism at `(𝟙_X)^! M`.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
theorem shriekId_hom_app_shriek (E : ExceptionalPullback P proper isOpen) (X : 𝒮) (M : cat X) :
    (E.shriekId X).hom.app ((E.shriek (𝟙 X)).obj M) =
      (E.shriek (𝟙 X)).map ((E.shriekId X).hom.app M) := by
  rw [← cancel_epi ((E.shriekComp (𝟙 X) (𝟙 X)).hom.app M), E.shriekComp_id_left,
    E.shriekComp_id_right]

/-- On a proper map, `f^!` is the right adjoint of `f_*`.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
theorem exceptionalPullback_proper (E : ExceptionalPullback P proper isOpen) {f : X ⟶ Y}
    (hf : proper f) [(P.push f (E.proper_le f hf)).IsLeftAdjoint] :
    Nonempty (E.shriek f ≅ (P.push f (E.proper_le f hf)).rightAdjoint) :=
  ⟨(E.adjProper hf).rightAdjointUniq (Adjunction.ofIsLeftAdjoint _)⟩

/-- On an open embedding, `j^!` is the left adjoint of `j_*`.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
theorem exceptionalPullback_open (E : ExceptionalPullback P proper isOpen) {j : X ⟶ Y}
    (hj : isOpen j) [(P.push j (E.isOpen_le j hj)).IsRightAdjoint] :
    Nonempty (E.shriek j ≅ (P.push j (E.isOpen_le j hj)).leftAdjoint) :=
  ⟨(E.adjOpen hj).leftAdjointUniq (Adjunction.ofIsRightAdjoint _)⟩

/-- `ω_pt ≃ k`.
Catalogue: rt-con-dualizing-sheaf. -/
theorem dualizingSheaf_terminal (E : ExceptionalPullback P proper isOpen) {pt : 𝒮}
    (hpt : IsTerminal pt) (k : cat pt) : Nonempty (E.dualizingSheaf hpt k pt ≅ k) := by
  have h : hpt.from pt = 𝟙 pt := hpt.hom_ext _ _
  exact ⟨eqToIso (by rw [ExceptionalPullback.dualizingSheaf, h]) ≪≫ (E.shriekId pt).app k⟩

/-- `ω_X ≃ f^! ω_Y` for every `f : X → Y`.
Catalogue: rt-con-dualizing-sheaf. -/
theorem dualizingSheaf_shriek (E : ExceptionalPullback P proper isOpen) {pt : 𝒮}
    (hpt : IsTerminal pt) (k : cat pt) (f : X ⟶ Y) :
    Nonempty (E.dualizingSheaf hpt k X ≅ (E.shriek f).obj (E.dualizingSheaf hpt k Y)) := by
  have h : hpt.from X = f ≫ hpt.from Y := hpt.hom_ext _ _
  exact ⟨eqToIso (by rw [ExceptionalPullback.dualizingSheaf, h]) ≪≫
    (E.shriekComp f (hpt.from Y)).app k⟩

end General

section Toy

/-- The toy pushforward on `(Type u)ᵒᵖ`: `X ↦ Set X`, `f_* = f⁻¹` along `f.unop`, on
every map. -/
def setPush : IndCohPushforward (Type u)ᵒᵖ (fun X => Set X.unop) ⊤ where
  push f _ := (Set.preimage_kernImage (f := f.unop)).monotone_l.functor
  pushId _ := Iso.refl _
  pushComp _ _ _ _ := Iso.refl _
  pushComp_assoc _ _ _ _ _ _ _ := Subsingleton.elim _ _
  pushComp_id_left _ _ _ := Subsingleton.elim _ _
  pushComp_id_right _ _ _ := Subsingleton.elim _ _

/-- No `f^!` on the toy is right adjoint to every `f_*` and left adjoint to every `f_*`: at
`PEmpty → PUnit`, `∀_f ∅ = univ` while `∃_f ∅ = ∅`.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
theorem exceptionalPullback_top_top_isEmpty :
    IsEmpty (ExceptionalPullback setPush.{0} ⊤ ⊤) := by
  refine ⟨fun E => ?_⟩
  let f : op PUnit.{1} ⟶ op PEmpty.{1} :=
    (TypeCat.ofHom fun x : PEmpty.{1} => (x.elim : PUnit.{1})).op
  have h₁ : (E.shriek f).obj ∅ ≤ ∅ := leOfHom (((E.adjOpen (MorphismProperty.top_apply f)).homEquiv
    _ _).symm (homOfLE (Set.empty_subset _)))
  have h₂ : Set.univ ≤ (E.shriek f).obj ∅ :=
    leOfHom (((E.adjProper (MorphismProperty.top_apply f)).homEquiv _ _)
      (homOfLE fun x _ => PEmpty.elim x))
  exact (h₂.trans h₁) (Set.mem_univ PUnit.unit)

/-- `f^! = ∃_f` on the toy, with no proper maps and every map an open embedding. -/
def setExceptional : ExceptionalPullback setPush.{u} (fun _ _ _ => False) ⊤ where
  shriek f := (Set.image_preimage (f := f.unop)).monotone_l.functor
  shriekId _ := NatIso.ofComponents fun S => eqToIso (Set.image_id S)
  shriekComp f g := NatIso.ofComponents fun S => eqToIso (Set.image_comp f.unop g.unop S)
  shriekComp_assoc _ _ _ _ := Subsingleton.elim _ _
  shriekComp_id_left _ _ := Subsingleton.elim _ _
  shriekComp_id_right _ _ := Subsingleton.elim _ _
  proper_le := le_top
  isOpen_le := le_rfl
  adjProper hf := hf.elim
  adjOpen _ := (Set.image_preimage (f := _)).adjunction

/-- In the toy with no proper maps, `ω_X = ∃_{p_X}(k) = ∅`, not the `∀_{p_X}(k) = X` of the right
adjoint of `p_{X,*}`.
Catalogue: rt-con-dualizing-sheaf. -/
theorem setExceptional_dualizingSheaf :
    setExceptional.dualizingSheaf Types.isInitialPEmpty.{u}.op ∅ (op PUnit.{u + 1}) = ∅ :=
  Set.image_empty _

/-- On `Fin 2`, `IndCoh(0)` is a point and `IndCoh(1)` is empty. -/
abbrev twoCat (i : Fin 2) : Type := Discrete (Fin (1 - i.val))

/-- The maps of `Fin 2` with equal source and target (the identities). -/
def sameObj : MorphismProperty (Fin 2) := fun X Y _ => X = Y

instance : sameObj.IsMultiplicative where
  id_mem _ := rfl
  comp_mem _ _ h₁ h₂ := h₁.trans h₂

/-- `f_*^IndCoh` is asked for only on a class of maps: along `0 ⟶ 1` of `Fin 2` there is no
functor `IndCoh(0) → IndCoh(1)` (a point to the empty category), yet `IndCohPushforward` exists on
the identities.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
theorem indCohPushforward_partial :
    IsEmpty (twoCat 0 ⥤ twoCat 1) ∧ Nonempty (IndCohPushforward (Fin 2) twoCat sameObj) :=
  ⟨⟨fun F => Fin.elim0 (F.obj ⟨0⟩).as⟩, ⟨{
    push := fun {X Y} _ h => Discrete.functor fun a : Fin (1 - X.val) =>
      (⟨Fin.cast (congrArg (fun i : Fin 2 => 1 - i.val) h) a⟩ : twoCat Y)
    pushId := fun _ => NatIso.ofComponents (fun _ => eqToIso (Discrete.ext (by simp)))
      (fun _ => Subsingleton.elim _ _)
    pushComp := fun _ _ _ _ => NatIso.ofComponents (fun _ => eqToIso (Discrete.ext (by simp)))
      (fun _ => Subsingleton.elim _ _)
    pushComp_assoc := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
    pushComp_id_left := fun _ _ _ => Subsingleton.elim _ _
    pushComp_id_right := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩

end Toy

section IndCohShriek

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k) (n : ℕ)
  {𝒟 : Type u₂} [Category.{v₂} 𝒟]

/-- `≤nIndCoh^!(S) = IndCoh(S)` for `S` `n`-coconnective of finite type.
Catalogue: rt-con-indcoh-2. -/
theorem coconnectiveIndCohShriek_obj_of_isFiniteType
    (IndCoh : (ObjectProperty.FullSubcategory (M.coconnectiveFiniteType n))ᵒᵖ ⥤ 𝒟)
    [(M.coconnectiveFiniteType n).ι.op.HasPointwiseLeftKanExtension IndCoh]
    (S : M.CoconnectiveAffine n) (hS : M.IsFiniteType S.obj) :
    Nonempty ((M.coconnectiveIndCohShriek n IndCoh).obj (op S) ≅ IndCoh.obj (op ⟨S, hS⟩)) := by
  have : IsIso ((M.coconnectiveFiniteType n).ι.op.leftKanExtensionUnit IndCoh) :=
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _
      ((M.coconnectiveFiniteType n).ι.op.leftKanExtensionUnit IndCoh)).isIso_hom
  exact ⟨(asIso (((M.coconnectiveFiniteType n).ι.op.leftKanExtensionUnit IndCoh).app
    (op ⟨S, hS⟩))).symm⟩

/-- `≤nIndCoh^!(S)` receives `f^! : IndCoh(S₀) → IndCoh^!(S)` for every `S → S₀` of finite type
(the legs through the unit of the Kan extension; a pointwise right Kan extension also receives
such maps, so this does not separate left from right, see
`coconnectiveIndCohShriek_isPointwiseLeftKanExtensionAt`).
Catalogue: rt-con-indcoh-2. -/
theorem coconnectiveIndCohShriek_leg
    (IndCoh : (ObjectProperty.FullSubcategory (M.coconnectiveFiniteType n))ᵒᵖ ⥤ 𝒟)
    [(M.coconnectiveFiniteType n).ι.op.HasLeftKanExtension IndCoh] {S : M.CoconnectiveAffine n}
    (S₀ : ObjectProperty.FullSubcategory (M.coconnectiveFiniteType n)) (g : S ⟶ S₀.obj) :
    Nonempty (IndCoh.obj (op S₀) ⟶ (M.coconnectiveIndCohShriek n IndCoh).obj (op S)) :=
  ⟨((M.coconnectiveFiniteType n).ι.op.leftKanExtensionUnit IndCoh).app (op S₀) ≫
    (M.coconnectiveIndCohShriek n IndCoh).map g.op⟩

/-- The pointwise colimit formula `≤nIndCoh^!(S) = colim_{S → S₀, S₀ ft} IndCoh(S₀)`: at every
`S`, `≤nIndCoh^!` with the unit of the Kan extension is a pointwise left Kan extension (false for
the right Kan extension, whose value is a limit).
Catalogue: rt-con-indcoh-2. -/
theorem coconnectiveIndCohShriek_isPointwiseLeftKanExtensionAt
    (IndCoh : (ObjectProperty.FullSubcategory (M.coconnectiveFiniteType n))ᵒᵖ ⥤ 𝒟)
    [(M.coconnectiveFiniteType n).ι.op.HasPointwiseLeftKanExtension IndCoh]
    (S : M.CoconnectiveAffine n) :
    Nonempty ((Functor.LeftExtension.mk (M.coconnectiveIndCohShriek n IndCoh)
      ((M.coconnectiveFiniteType n).ι.op.leftKanExtensionUnit IndCoh)).IsPointwiseLeftKanExtensionAt
        (op S)) :=
  ⟨Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit _ IndCoh (op S)⟩

end IndCohShriek

section FiniteCohomology

variable (k : Type u) [Field k]

/-- `k` in degree `0` lies in `k-mod^{f.g.}`.
Catalogue: rt-def-mod-finite-dimensional-cohomology-k. -/
theorem finiteCohomology_single :
    (𝟭 (CochainComplex (ModuleCat.{u} k) ℤ)).finiteCohomology
      ((HomologicalComplex.single _ _ 0).obj (ModuleCat.of k k)) := by
  refine ⟨(Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_, fun n => ?_⟩
  · by_contra h
    exact hn (HomologicalComplex.isZero_single_obj_homology _ _ _ n h)
  · by_cases h : n = 0
    · subst h
      exact Module.Finite.equiv
        (HomologicalComplex.singleObjHomologySelfIso _ _ (ModuleCat.of k k)).toLinearEquiv.symm
    · show Module.Finite k
        (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of k k)).homology n)
      have := (ModuleCat.isZero_iff_subsingleton).1
        (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 (ModuleCat.of k k) n h)
      refine ⟨⟨∅, ?_⟩⟩
      rw [Finset.coe_empty, Submodule.span_empty]
      exact (Submodule.eq_bot_of_subsingleton (p := ⊤)).symm

/-- `k[x]` in degree `0` (cohomology not finite-dimensional) is not in `k-mod^{f.g.}`.
Catalogue: rt-def-mod-finite-dimensional-cohomology-k. -/
theorem not_finiteCohomology_polynomial :
    ¬ (𝟭 (CochainComplex (ModuleCat.{u} k) ℤ)).finiteCohomology
      ((HomologicalComplex.single _ _ 0).obj (ModuleCat.of k (Polynomial k))) := fun h => by
  have : Module.Finite k (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of k (Polynomial k))).homology 0) := h.2 0
  exact Polynomial.not_finite (R := k) (Module.Finite.equiv
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
      (ModuleCat.of k (Polynomial k))).toLinearEquiv)

/-- `⊕_n k[-n]`, `k` in every degree with zero differential. -/
noncomputable def everyDegree : CochainComplex (ModuleCat.{u} k) ℤ where
  X _ := ModuleCat.of k k
  d _ _ := 0

/-- `k` in every degree (infinitely many non-zero cohomologies) is not in `k-mod^{f.g.}`.
Catalogue: rt-def-mod-finite-dimensional-cohomology-k. -/
theorem not_finiteCohomology_everyDegree :
    ¬ (𝟭 (CochainComplex (ModuleCat.{u} k) ℤ)).finiteCohomology (everyDegree k) := fun h => by
  refine Set.infinite_univ (h.1.subset fun n _ => ?_)
  intro hz
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hz
  obtain ⟨x, hx⟩ := hz (1 : k) rfl
  exact zero_ne_one (α := k) hx

end FiniteCohomology

section FiniteDiscrete

variable (k : Type v) [Field k]

/-- `IndCoh(⊔_X Spec k) = Vect_k^X`, a `k`-vector space at each point of `X`. -/
abbrev FinSh (X : FintypeCat.{u}) : Type (max u (v + 1)) := X → ModuleCat.{v} k

variable {k} {W X Y Z : FintypeCat.{u}}

/-- Maps in `Vect_k^X` agree if they agree at every point. -/
theorem finSh_ext {F G : FinSh k X} {α β : F ⟶ G} (h : ∀ x, α x = β x) : α = β :=
  funext h

/-- Composition in `Vect_k^X` is pointwise. -/
theorem finSh_comp_app {F G H : FinSh k X} (α : F ⟶ G) (β : G ⟶ H) (x : X) :
    (α ≫ β) x = α x ≫ β x :=
  rfl

/-- `f^* = f^!`, precomposition with `f`. -/
@[simps, reducible]
def finPull (f : X ⟶ Y) : FinSh k Y ⥤ FinSh k X where
  obj G x := G (f x)
  map α x := α (f x)

/-- `f_*`, the direct sum over the fibres of `f`. -/
@[simps, reducible]
noncomputable def finPush (f : X ⟶ Y) : FinSh k X ⥤ FinSh k Y where
  obj F y := ⨁ fun x : {x : X // f x = y} => F x.1
  map φ y := biproduct.map fun x => φ x.1

/-- Maps out of the fibrewise direct sum are families of maps. -/
noncomputable def finPushPullEquiv (f : X ⟶ Y) (F : FinSh k X) (G : FinSh k Y) :
    ((finPush f).obj F ⟶ G) ≃ (F ⟶ (finPull f).obj G) where
  toFun α x := biproduct.ι (fun x' : {x' : X // f x' = f x} => F x'.1) ⟨x, rfl⟩ ≫ α (f x)
  invFun β y := biproduct.desc fun x => β x.1 ≫ eqToHom (congrArg G x.2)
  left_inv α := finSh_ext fun y => biproduct.hom_ext' _ _ fun ⟨x, hx⟩ => by
    subst hx
    simp
  right_inv β := finSh_ext fun x => by simp

/-- `finPushPullEquiv` at a point. -/
theorem finPushPullEquiv_app (f : X ⟶ Y) (F : FinSh k X) (G : FinSh k Y)
    (α : (finPush f).obj F ⟶ G) (x : X) : finPushPullEquiv f F G α x =
      biproduct.ι (fun x' : {x' : X // f x' = f x} => F x'.1) ⟨x, rfl⟩ ≫ α (f x) :=
  rfl

/-- The inverse of `finPushPullEquiv` at a point. -/
theorem finPushPullEquiv_symm_app (f : X ⟶ Y) (F : FinSh k X) (G : FinSh k Y)
    (β : F ⟶ (finPull f).obj G) (y : Y) : (finPushPullEquiv f F G).symm β y =
      biproduct.desc fun x : {x : X // f x = y} => β x.1 ≫ eqToHom (congrArg G x.2) :=
  rfl

/-- `f_* ⊣ f^*`. -/
noncomputable def finPushPullAdj (f : X ⟶ Y) : finPush (k := k) f ⊣ finPull f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := finPushPullEquiv f
      homEquiv_naturality_left_symm := fun _ _ => finSh_ext fun y =>
        biproduct.hom_ext' _ _ fun ⟨x, hx⟩ => by
          subst hx
          rw [finSh_comp_app, finPushPullEquiv_symm_app, finPushPullEquiv_symm_app]
          simp
      homEquiv_naturality_right := fun _ _ => finSh_ext fun _ => by
        rw [finSh_comp_app, finPushPullEquiv_app, finPushPullEquiv_app]
        simp }

/-- Maps into the fibrewise (finite) direct sum are families of maps. -/
noncomputable def finPullPushEquiv (f : X ⟶ Y) (G : FinSh k Y) (F : FinSh k X) :
    ((finPull f).obj G ⟶ F) ≃ (G ⟶ (finPush f).obj F) where
  toFun β y := biproduct.lift fun x => eqToHom (congrArg G x.2.symm) ≫ β x.1
  invFun α x := α (f x) ≫ biproduct.π (fun x' : {x' : X // f x' = f x} => F x'.1) ⟨x, rfl⟩
  left_inv β := finSh_ext fun x => by simp
  right_inv α := finSh_ext fun y => biproduct.hom_ext _ _ fun ⟨x, hx⟩ => by
    subst hx
    simp

/-- `finPullPushEquiv` at a point. -/
theorem finPullPushEquiv_app (f : X ⟶ Y) (G : FinSh k Y) (F : FinSh k X)
    (β : (finPull f).obj G ⟶ F) (y : Y) : finPullPushEquiv f G F β y =
      biproduct.lift fun x : {x : X // f x = y} => eqToHom (congrArg G x.2.symm) ≫ β x.1 :=
  rfl

/-- The inverse of `finPullPushEquiv` at a point. -/
theorem finPullPushEquiv_symm_app (f : X ⟶ Y) (G : FinSh k Y) (F : FinSh k X)
    (α : G ⟶ (finPush f).obj F) (x : X) : (finPullPushEquiv f G F).symm α x =
      α (f x) ≫ biproduct.π (fun x' : {x' : X // f x' = f x} => F x'.1) ⟨x, rfl⟩ :=
  rfl

/-- `f^* ⊣ f_*`. -/
noncomputable def finPullPushAdj (f : X ⟶ Y) : finPull (k := k) f ⊣ finPush f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := finPullPushEquiv f
      homEquiv_naturality_left_symm := fun _ _ => finSh_ext fun _ => by
        rw [finSh_comp_app, finPullPushEquiv_symm_app, finPullPushEquiv_symm_app]
        simp
      homEquiv_naturality_right := fun _ _ => finSh_ext fun y =>
        biproduct.hom_ext _ _ fun ⟨x, hx⟩ => by
          subst hx
          rw [finSh_comp_app, finPullPushEquiv_app, finPullPushEquiv_app]
          simp }

variable (k) in
/-- `IndCoh` on finite reduced `0`-dimensional `k`-schemes with `f_*` the fibrewise direct sum,
its unit and composition isomorphisms those of the left adjoints of `f^*`. -/
noncomputable def discretePush : IndCohPushforward FintypeCat.{u} (FinSh k) ⊤ where
  push f _ := finPush f
  pushId X := Adjunction.leftAdjointIdIso (finPushPullAdj (𝟙 X)) (Iso.refl _)
  pushComp f g _ _ := (Adjunction.leftAdjointCompIso (finPushPullAdj f) (finPushPullAdj g)
    (finPushPullAdj (f ≫ g)) (Iso.refl _)).symm
  pushComp_assoc f g h _ _ _ M := by
    have := congrArg (fun e => e.inv.app M) (Adjunction.leftAdjointCompIso_assoc
      (finPushPullAdj f) (finPushPullAdj g) (finPushPullAdj h) (finPushPullAdj (f ≫ g))
      (finPushPullAdj (g ≫ h)) (finPushPullAdj (f ≫ g ≫ h)) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (by ext; rfl))
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
      Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Category.comp_id] at this
    simp only [Iso.symm_hom]
    erw [eqToHom_refl, Category.id_comp]
    exact this.symm
  pushComp_id_left {X _} f _ M := by
    have := congrArg (fun e => e.inv.app M) (Adjunction.leftAdjointCompIso_id_comp
      (finPushPullAdj (𝟙 _)) (finPushPullAdj f) (Iso.refl _) (Iso.refl _) (by ext; rfl))
    simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Category.id_comp] at this
    have e := (finPush f).congr_map
      ((Adjunction.leftAdjointIdIso (finPushPullAdj (𝟙 X)) (Iso.refl _)).inv_hom_id_app M)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at e
    simp only [Iso.symm_hom]
    erw [this]
    exact e.trans (eqToHom_refl _ _).symm
  pushComp_id_right f _ M := by
    have := congrArg (fun e => e.inv.app M) (Adjunction.leftAdjointCompIso_comp_id
      (finPushPullAdj f) (finPushPullAdj (𝟙 _)) (Iso.refl _) (Iso.refl _) (by ext; rfl))
    simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
      Functor.whiskerLeft_app, Functor.rightUnitor_inv_app, Category.id_comp] at this
    simp only [Iso.symm_hom]
    erw [this, Iso.inv_hom_id_app]
    rfl

variable (k) in
/-- `f^! = f^*` on finite reduced `0`-dimensional `k`-schemes: right adjoint to `f_*` for every
(proper) `f`, left adjoint to `j_*` for every injection (open embedding) `j`. -/
noncomputable def discreteExceptional : ExceptionalPullback (discretePush k) ⊤
    (MorphismProperty.monomorphisms FintypeCat.{u}) where
  shriek f := finPull f
  shriekId _ := Iso.refl _
  shriekComp _ _ := Iso.refl _
  shriekComp_assoc _ _ _ _ := rfl
  shriekComp_id_left _ _ := rfl
  shriekComp_id_right _ _ := rfl
  proper_le := le_rfl
  isOpen_le := le_top
  adjProper {_ _ f} _ := finPushPullAdj f
  adjOpen {_ _ j} _ := finPullPushAdj j

end FiniteDiscrete

section Rational

/-- (0.1) `X ↦ IndCoh(X)`, `f ↦ f_*^IndCoh` on finite reduced `0`-dimensional `ℚ`-schemes
`⊔_X Spec ℚ`: `IndCoh(X) = Vect_ℚ^X`, `f_*` the direct sum over the fibres.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
noncomputable def ratPush : IndCohPushforward FintypeCat.{0} (FinSh ℚ) ⊤ :=
  discretePush ℚ

/-- `f^! = f^*` on finite reduced `0`-dimensional `ℚ`-schemes, every map proper and every
injection an open embedding.
Catalogue: rt-con-exceptional-shriek-pullback-functor. -/
noncomputable def ratExceptional : ExceptionalPullback ratPush ⊤
    (MorphismProperty.monomorphisms FintypeCat.{0}) :=
  discreteExceptional ℚ

/-- Non-degeneracy: the dualizing sheaf `ω_X = p_X^! ℚ` is `ℚ` at every point of `X`. -/
theorem ratExceptional_dualizingSheaf {pt : FintypeCat.{0}} (hpt : IsTerminal pt)
    (X : FintypeCat.{0}) (x : X) :
    ratExceptional.dualizingSheaf hpt (fun _ => ModuleCat.of ℚ ℚ) X x = ModuleCat.of ℚ ℚ :=
  rfl

end Rational

end AlgebraicGeometry.FormalismSanity
