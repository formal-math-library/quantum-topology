import Canon.AlgebraicGeometry.IndScheme.Spec
import Mathlib.Algebra.Polynomial.Div
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

universe v u₁ u₂ u

open CategoryTheory Limits Opposite MonoidalCategory
open scoped TensorProduct

namespace AlgebraicGeometry

variable {D : Type u₁} [Category.{v} D] {𝒜 : Type u₂} [Category.{v} 𝒜]

/-- For connective `R = ι S` (`ι` fully faithful), `⸣Spec⸣(R)` is the usual `Spec S`.
Catalogue: rt-def-prestack-spec-associated-commutative-algebra. -/
theorem Prestack.spec_obj_iso_yoneda {ι : Dᵒᵖ ⥤ 𝒜} (hf : ι.FullyFaithful) (S : D) :
    Nonempty ((Prestack.spec ι).obj (op (ι.obj (op S))) ≅ CategoryTheory.yoneda.obj S) :=
  ⟨NatIso.ofComponents (fun T => Equiv.toIso
    { toFun := fun (g : ι.obj (op S) ⟶ ι.obj T) => (hf.preimage g).unop
      invFun := fun h => ι.map h.op
      left_inv := fun (g : ι.obj (op S) ⟶ ι.obj T) => hf.map_preimage g
      right_inv := fun h => by simp }) (fun {T T'} g => by
        ext φ
        change (hf.preimage ((φ : ι.obj (op S) ⟶ ι.obj T) ≫ ι.map g)).unop =
          g.unop ≫ (hf.preimage φ).unop
        exact Quiver.Hom.op_inj (hf.map_injective
          (by simp [hf.map_preimage (φ : ι.obj (op S) ⟶ ι.obj T)])))⟩

/-- Degenerate: `⸣Spec⸣` of an initial algebra (`k`) is the point: every value is a singleton.
Catalogue: rt-def-prestack-spec-associated-commutative-algebra. -/
theorem Prestack.spec_obj_unique_of_isInitial (ι : Dᵒᵖ ⥤ 𝒜) {R : 𝒜} (hR : IsInitial R)
    (T : Dᵒᵖ) : Nonempty (Unique (((Prestack.spec ι).obj (op R)).obj T)) :=
  ⟨{ default := (hR.to (ι.obj T) : R ⟶ ι.obj T)
     uniq := fun f => hR.hom_ext (f : R ⟶ ι.obj T) _ }⟩

/-- Test (12.46): for connective `R = ι S` (`ι` fully faithful), the tautological map
`Hom(B, R) → Maps(⸢Spec⸣(R), ⸢Spec⸣(B))` is bijective (`B = k[t]`: `R ≅ Γ(⸢Spec⸣(R), O)`).
Catalogue: rt-def-prestack-spec-associated-commutative-algebra. -/
theorem Prestack.spec_map_bijective {ι : Dᵒᵖ ⥤ 𝒜} (hι : ι.FullyFaithful) (B : 𝒜) (S : D) :
    Function.Bijective (fun φ : B ⟶ ι.obj (op S) => (Prestack.spec ι).map φ.op) := by
  constructor
  · intro φ ψ h
    have h' : φ ≫ 𝟙 _ = ψ ≫ 𝟙 _ := congr_arg (fun η => η.app (op S) (𝟙 (ι.obj (op S)))) h
    simpa only [Category.comp_id] using h'
  · intro η
    refine ⟨η.app (op S) (𝟙 _), NatTrans.ext (funext fun T => ?_)⟩
    ext g
    obtain ⟨f, rfl⟩ : ∃ f : op S ⟶ T, ι.map f = g := ⟨hι.preimage g, hι.map_preimage g⟩
    have h := NatTrans.naturality_apply η f (𝟙 (ι.obj (op S)))
    change η.app T (𝟙 (ι.obj (op S)) ≫ ι.map f) = η.app (op S) (𝟙 (ι.obj (op S))) ≫ ι.map f at h
    rw [Category.id_comp] at h
    exact h.symm

/-- The structure sheaf `O_Y ∈ ComAlg(QCoh(Y))`, `Γ(S, y^*O_Y) = ι S`. -/
def Prestack.QCohAlgebra.structureSheaf (ι : Dᵒᵖ ⥤ 𝒜) (Y : Dᵒᵖ ⥤ Type v) :
    Prestack.QCohAlgebra ι Y where
  obj := (CostructuredArrow.proj CategoryTheory.yoneda Y).op ⋙ ι
  unit := 𝟙 _
  isPushout _ _ _ := IsPushout.id_horiz _

/-- Degenerate: `⸣Spec_Y⸣(O_Y) = Y`: every fibre of `⸣Spec_Y⸣(O_Y) → Y` is a single point.
Catalogue: rt-con-prestack-spec-relative-version. -/
theorem Prestack.QCohAlgebra.fibre_structureSheaf_unique (ι : Dᵒᵖ ⥤ 𝒜) (Y : Dᵒᵖ ⥤ Type v)
    (s : (CostructuredArrow CategoryTheory.yoneda Y)ᵒᵖ) :
    Nonempty (Unique ((structureSheaf ι Y).fibre.obj s)) :=
  ⟨{ default := ⟨𝟙 _, by simp [structureSheaf]⟩
     uniq := fun a => Subtype.ext (by have h := a.2; simp [structureSheaf] at h; exact h) }⟩

/-- Characterisation: the base change of a section `φ` of `Γ(S, y^*R)` along `S' → S` restricts
to `φ` followed by `ι S → ι S'`.
Catalogue: rt-con-prestack-spec-relative-version. -/
theorem Prestack.QCohAlgebra.fibre_map_spec {ι : Dᵒᵖ ⥤ 𝒜} {Y : Dᵒᵖ ⥤ Type v}
    (R : Prestack.QCohAlgebra ι Y) {s t : (CostructuredArrow CategoryTheory.yoneda Y)ᵒᵖ} (f : s ⟶ t)
    (φ : R.fibre.obj s) :
    R.obj.map f ≫ (R.fibre.map f φ).1 =
      φ.1 ≫ ι.map ((CostructuredArrow.proj CategoryTheory.yoneda Y).op.map f) :=
  (R.isPushout f).inl_desc _ _ _

/-- Degenerate: `⸣Spec_Y⸣(O_Y) ≅ Y` over `Y`: the structure map of `⸣Spec_Y⸣(O_Y)` is an iso.
Catalogue: rt-con-prestack-spec-relative-version. -/
theorem Prestack.QCohAlgebra.structureSheaf_relativeSpec_isIso (ι : Dᵒᵖ ⥤ 𝒜)
    (Y : Dᵒᵖ ⥤ Type v) : IsIso (structureSheaf ι Y).relativeSpec.hom := by
  have hF : IsTerminal (structureSheaf ι Y).fibre := by
    letI : ∀ s, Unique ((structureSheaf ι Y).fibre.obj s) := fun s =>
      (fibre_structureSheaf_unique ι Y s).some
    exact IsTerminal.ofUniqueHom
      (fun F => { app := fun _ => TypeCat.ofHom fun _ => default
                  naturality := fun _ _ _ => by ext; exact Subsingleton.elim _ _ })
      (fun F m => by ext; exact Subsingleton.elim _ _)
  have hT : IsTerminal (structureSheaf ι Y).relativeSpec :=
    hF.isTerminalObj (overEquivPresheafCostructuredArrow Y).inverse
  let e := hT.uniqueUpToIso (Over.mkIdTerminal (X := Y))
  have h : (structureSheaf ι Y).relativeSpec.hom = e.hom.left :=
    (Over.w e.hom).symm.trans (Category.comp_id _)
  rw [h]
  exact (Over.forget Y).map_isIso e.hom

/-- Characterisation: the points of `⸣Spec_Y⸣(R)` over an affine `y : S → Y`, i.e. the fibre of
`⸣Spec_Y⸣(R)(S) → Y(S)` over `y`, are the sections `Γ(S, y^*R) → O(S)` of `O(S) → Γ(S, y^*R)`.
Catalogue: rt-con-prestack-spec-relative-version. -/
theorem Prestack.QCohAlgebra.relativeSpec_hom_fibre_equiv {ι : Dᵒᵖ ⥤ 𝒜} {Y : Dᵒᵖ ⥤ Type v}
    (R : Prestack.QCohAlgebra ι Y) {S : D} (y : CategoryTheory.yoneda.obj S ⟶ Y) :
    Nonempty ({p : R.relativeSpec.left.obj (op S) //
      R.relativeSpec.hom.app (op S) p = yonedaEquiv y} ≃
        R.fibre.obj (op (CostructuredArrow.mk y))) :=
  ⟨(Equiv.subtypeEquivRight fun p => by
      change yonedaEquiv (yonedaEquiv.symm p.1) = _ ↔ _
      rw [Equiv.apply_symm_apply]).trans
    ((Equiv.sigmaSubtype (yonedaEquiv y)).trans
      (R.fibre.mapIso (eqToIso (by rw [Equiv.symm_apply_apply]))).toEquiv)⟩

/-- Agreement: a piece `Y_i ≅ Spec R` contributes `O_Y(i) ≅ R` (Mathlib's `Γ(Spec R) ≅ R`).
Catalogue: rt-con-pro-algebra-functions-o-y-ind-affine-ind-scheme. -/
theorem IndPresentation.proFunctions_obj_iso {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (P : IndPresentation Scheme.affinePoints Y) (i : P.I) {R : CommRingCat.{u}}
    (e : P.X.obj i ≅ Spec R) : Nonempty (P.proFunctions.obj (op i) ≅ R) :=
  ⟨(Scheme.Γ.mapIso e.op).symm ≪≫ Scheme.ΓSpecIso R⟩

/-- Characterisation: for ind-affine `Y`, each piece is recovered as `Y_i ≅ Spec O_Y(i)`.
Catalogue: rt-con-pro-algebra-functions-o-y-ind-affine-ind-scheme. -/
theorem IndPresentation.iso_spec_proFunctions {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (P : IndPresentation Scheme.affinePoints Y) (i : P.I) [IsAffine (P.X.obj i)] :
    Nonempty (P.X.obj i ≅ Spec (P.proFunctions.obj (op i))) :=
  ⟨(P.X.obj i).isoSpec⟩

/-- Degenerate: for a one-object index (`Y = Y_i` a single piece `X`), `O_Y` is the constant
pro-algebra at `Γ(X, O)`.
Catalogue: rt-con-pro-algebra-functions-o-y-ind-affine-ind-scheme. -/
theorem IndPresentation.proFunctions_iso_const_of_unique {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (P : IndPresentation Scheme.affinePoints Y) [Unique P.I] [∀ a b : P.I, Subsingleton (a ⟶ b)] :
    Nonempty (P.proFunctions ≅ (Functor.const _).obj (Scheme.Γ.obj (op (P.X.obj default)))) :=
  ⟨NatIso.ofComponents
    (fun i => eqToIso (congrArg (fun j => P.proFunctions.obj (op j)) (Subsingleton.elim _ _)))
    (fun {i j} f => by
      obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      obtain rfl := Subsingleton.elim i default
      obtain rfl := Subsingleton.elim j default
      obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Functor.const_obj_map]
      exact (Category.comp_id _).symm)⟩

section Pushforward

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The lax braided functor `pt → C` classifying a commutative algebra `A` sends the unit
to `A` itself, i.e. `f_*(O) = A`.
Catalogue: rt-con-pushforward-algebra-f-factorization-f-through-modules. -/
theorem _root_.CategoryTheory.Functor.unitCommMon_commMonToLaxBraidedObj (A : CommMon C) :
    Nonempty ((CommMon.EquivLaxBraidedFunctorPUnit.commMonToLaxBraidedObj A :
      Discrete PUnit.{u + 1} ⥤ C).unitCommMon ≅ A) :=
  ⟨(CommMon.equivLaxBraidedFunctorPUnit.{v, u₁, u} (C := C)).counitIso.app A⟩

/-- Characterisation: `f_*` factors as `QCoh(Y') → A-mod(QCoh(Y)) → QCoh(Y)` through `oblv_A`.
Catalogue: rt-con-pushforward-algebra-f-factorization-f-through-modules. -/
theorem _root_.CategoryTheory.Functor.toModUnitCommMon_comp_forget {C' : Type u₂} [Category.{v} C']
    [MonoidalCategory C'] [BraidedCategory C'] (G : C' ⥤ C) [G.LaxBraided] :
    G.toModUnitCommMon ⋙ CategoryTheory.Mod.forget (D := C) G.unitCommMon.X = G :=
  rfl

/-- Degenerate: for `f = id`, `A = f_*(O) = O` is the unit with its trivial algebra structure.
Catalogue: rt-con-pushforward-algebra-f-factorization-f-through-modules. -/
theorem _root_.CategoryTheory.Functor.unitCommMon_id_iso :
    Nonempty ((𝟭 C).unitCommMon ≅ CommMon.trivial C) :=
  ⟨Functor.mapCommMonIdIso.app (CommMon.trivial C)⟩

/-- Degenerate: for `f = id`, `A = O` acts on `F` by the left unitor `O ⊗ F ≅ F`.
Catalogue: rt-con-pushforward-algebra-f-factorization-f-through-modules. -/
theorem _root_.CategoryTheory.Functor.toModUnitCommMon_id_smul (M : C) :
    (((𝟭 C).toModUnitCommMon.obj M).mod.smul : 𝟙_ C ⊗ M ⟶ M) = (λ_ M).hom :=
  Category.id_comp _

/-- Characterisation: for `f = id`, which is affine, (3.6) is an equivalence
`QCoh(Y) ≃ O_Y-mod(QCoh(Y))`; every `O`-module acts by the left unitor.
Catalogue: rt-con-pushforward-algebra-f-factorization-f-through-modules. -/
theorem _root_.CategoryTheory.Functor.isEquivalence_toModUnitCommMon_id :
    (𝟭 C).toModUnitCommMon.IsEquivalence where
  faithful := ⟨fun h => congrArg CategoryTheory.Mod.Hom.hom h⟩
  full := ⟨fun φ => ⟨φ.hom, CategoryTheory.Mod.Hom.ext rfl⟩⟩
  essSurj := ⟨fun P => by
    have hP : (P.mod.smul : (𝟭 C).unitCommMon.X ⊗ P.X ⟶ P.X) = (λ_ P.X).hom := by
      have h := ModObj.one_smul (M := (𝟭 C).unitCommMon.X) P.X
      have h1 : (MonObj.one : 𝟙_ C ⟶ (𝟭 C).unitCommMon.X) = 𝟙 _ := Category.id_comp _
      rw [h1] at h
      change 𝟙 _ ▷ P.X ≫ _ = (λ_ P.X).hom at h
      rw [id_whiskerRight] at h
      exact (Category.id_comp _).symm.trans h
    exact ⟨P.X, ⟨
      { hom := CategoryTheory.Mod.Hom.mk' (𝟙 _) (by
          change (𝟙 _ ≫ (λ_ P.X).hom) ≫ 𝟙 _ = _ ◁ 𝟙 _ ≫ P.mod.smul
          rw [hP, Category.comp_id, MonoidalCategory.whiskerLeft_id]
          rfl)
        inv := CategoryTheory.Mod.Hom.mk' (𝟙 _) (by
          change P.mod.smul ≫ 𝟙 _ = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (λ_ P.X).hom
          rw [hP, MonoidalCategory.whiskerLeft_id]
          exact (Category.comp_id (λ_ P.X).hom).trans ((Category.id_comp _).symm.trans
            (Category.id_comp (𝟙 (𝟙_ C ⊗ P.X) ≫ (λ_ P.X).hom)).symm))
        hom_inv_id := CategoryTheory.Mod.Hom.ext (Category.comp_id _)
        inv_hom_id := CategoryTheory.Mod.Hom.ext (Category.comp_id _) }⟩⟩⟩

end Pushforward

section StarFunctor

/-- The functor `Type → pt` to the terminal braided category, lax braided. -/
abbrev starLaxBraided : (Functor.star (Type u)).LaxBraided where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := Subsingleton.elim _ _
  μ_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _
  braided _ _ := Subsingleton.elim _ _

attribute [local instance] starLaxBraided

/-- Non-instance: (3.6) is in general not an equivalence: for `Type → pt`, `A-mod(pt)` is a point,
and the two maps `id, not : Bool → Bool` have the same image.
Catalogue: rt-con-pushforward-algebra-f-factorization-f-through-modules. -/
theorem _root_.CategoryTheory.Functor.not_isEquivalence_toModUnitCommMon_star :
    ¬ (Functor.star (Type u)).toModUnitCommMon.IsEquivalence := by
  intro h
  have hne : (TypeCat.ofHom id : ULift.{u} Bool ⟶ ULift.{u} Bool) ≠
      TypeCat.ofHom fun b => ⟨!b.down⟩ := fun he => by
    have := congrArg (fun f : ULift.{u} Bool ⟶ ULift.{u} Bool => (f ⟨true⟩).down) he
    exact Bool.noConfusion this
  exact hne ((Functor.star (Type u)).toModUnitCommMon.map_injective
    (CategoryTheory.Mod.Hom.ext (Subsingleton.elim _ _)))

end StarFunctor

variable {I : Type u} [SmallCategory I] (A : Iᵒᵖ ⥤ CommRingCat.{u})

/-- Characterisation: `O(Y_i)^∨` is supported on `Y_i`: the ideal of `Y_i` in `O_Y` kills it.
Catalogue: rt-con-structure-sheaf-pushforward-o-formal-loop-space. -/
theorem directImageStructureSheaf_smul_eq_zero (i : I) (a : (limit A : CommRingCat.{u}))
    (ha : a ∈ RingHom.ker (limit.π A (op i)).hom) (m : directImageStructureSheaf A i) :
    a • m = 0 :=
  (ModuleCat.restrictScalars.smul_def _ a m).trans
    (by rw [RingHom.mem_ker.1 ha]; exact zero_smul _ _)

/-- Over a one-object index, `lim A → A_i` is an isomorphism. -/
theorem isIso_limit_π_of_unique [Unique I] [∀ a b : I, Subsingleton (a ⟶ b)] (i : I) :
    IsIso (limit.π A (op i)) :=
  isIso_π_of_isInitial (IsTerminal.ofUnique (h := fun _ => ⟨⟨eqToHom (Subsingleton.elim _ _)⟩,
    fun _ => Subsingleton.elim _ _⟩) i).op A

/-- Degenerate: for a one-object index (`Y = Y_i`), `O(Y_i)^∨` is `A_i` as a module over itself,
through the isomorphism `lim A ≅ A_i`.
Catalogue: rt-con-structure-sheaf-pushforward-o-formal-loop-space. -/
theorem directImageStructureSheaf_iso_self_of_unique [Unique I] [∀ a b : I, Subsingleton (a ⟶ b)]
    (i : I) : Nonempty ((ModuleCat.restrictScalars
      (inv (limit.π A (op i)) (I := isIso_limit_π_of_unique A i)).hom).obj
        (directImageStructureSheaf A i) ≅ ModuleCat.of (A.obj (op i)) (A.obj (op i))) :=
  haveI := isIso_limit_π_of_unique A i
  ⟨(ModuleCat.restrictScalarsComp'App (inv (limit.π A (op i))).hom (limit.π A (op i)).hom
      (RingHom.id _) (by rw [← CommRingCat.hom_comp, IsIso.inv_hom_id, CommRingCat.hom_id])
      (.of (A.obj (op i)) (A.obj (op i)))).symm ≪≫
    ModuleCat.restrictScalarsId'App (RingHom.id _) rfl _⟩

/-- Characterisation: the enhanced global sections of `O(Y_i)^∨` are `O(Y_i)`, with `O_Y` acting
through `O_Y → O(Y_i)`: `a · 1 = a|_{Y_i}`.
Catalogue: rt-con-structure-sheaf-pushforward-o-formal-loop-space. -/
theorem directImageStructureSheaf_smul_one (i : I) (a : (limit A : CommRingCat.{u})) :
    ((a • (show directImageStructureSheaf A i from (1 : A.obj (op i)))) : A.obj (op i)) =
      (limit.π A (op i)).hom a :=
  (ModuleCat.restrictScalars.smul_def _ a _).trans (mul_one ((limit.π A (op i)).hom a))

/-- `Tot(k) = 𝔸¹`, i.e. `Tot(k)(B) = B` naturally in `B`.
Catalogue: rt-con-tot-total-space-connective-complex-vector-spaces. -/
theorem totalSpace_self (k : Type u) [Field k] :
    Nonempty (totalSpace k k ≅ forget (CommAlgCat.{u} k)) :=
  ⟨NatIso.ofComponents (fun B => (TensorProduct.lid k B).toEquiv.toIso) (fun {B B'} f => by
    have h : (TensorProduct.lid k B').toLinearMap ∘ₗ f.hom.toLinearMap.lTensor k =
        f.hom.toLinearMap ∘ₗ (TensorProduct.lid k B).toLinearMap :=
      TensorProduct.ext' fun a b => by simp
    ext x
    exact LinearMap.congr_fun h x)⟩

/-- Degenerate: `Tot(0)` is the point.
Catalogue: rt-con-tot-total-space-connective-complex-vector-spaces. -/
theorem totalSpace_punit_subsingleton (k : Type u) [Field k] (B : CommAlgCat.{u} k) :
    Subsingleton ((totalSpace k PUnit.{u + 1}).obj B) := by
  change Subsingleton (PUnit.{u + 1} ⊗[k] B)
  have h : ∀ z : PUnit.{u + 1} ⊗[k] B, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- Characterisation: a subspace `V ⊆ W` gives a monomorphism `Tot(V) → Tot(W)` (the pieces of
the ind-scheme `Tot(W) = colim Tot(W_i)`), covariantly in `W`.
Catalogue: rt-con-tot-total-space-connective-complex-vector-spaces. -/
theorem totalSpace_injective_of_submodule (k : Type u) [Field k] {W : Type u} [AddCommGroup W]
    [Module k W] (V : Submodule k W) (B : CommAlgCat.{u} k) :
    Function.Injective
      (fun z : (totalSpace k V).obj B => (V.subtype.rTensor B z : (totalSpace k W).obj B)) :=
  Module.Flat.rTensor_preserves_injective_linearMap V.subtype V.injective_subtype

/-- `X` is a sheaf for jointly surjective étale families of affines (unique gluing), the
sheaf condition of `IsEtaleQuotient.isSheaf`. -/
def IsEtaleSheaf (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∀ ⦃S : AffineScheme.{u}⦄ (J : Type u) (T : J → AffineScheme.{u}) (g : ∀ j, T j ⟶ S),
    (∀ j, Etale (AffineScheme.forgetToScheme.map (g j))) →
    (∀ s : AffineScheme.forgetToScheme.obj S,
      ∃ j t, (AffineScheme.forgetToScheme.map (g j)).base t = s) →
    ∀ (q : ∀ j, X.obj (op (T j))),
    (∀ j j' (W : AffineScheme.{u}) (a : W ⟶ T j) (b : W ⟶ T j'), a ≫ g j = b ≫ g j' →
      X.map a.op (q j) = X.map b.op (q j')) →
    ∃! q₀ : X.obj (op S), ∀ j, X.map (g j).op q₀ = q j

/-- Degenerate: an étale sheaf `X` is, via `X → X`, the étale quotient of `X` by the trivial group.
Catalogue: rt-con-identification-formal-completion-tale-quotient-l. -/
theorem isEtaleQuotient_id (X : AffineScheme.{u}ᵒᵖ ⥤ Type u) (hX : IsEtaleSheaf X) :
    IsEtaleQuotient ((Functor.const _).obj (GrpCat.of PUnit.{u + 1})) (fun _ _ x => x)
      (𝟙 X) where
  act_naturality _ _ _ _ _ := rfl
  one_act _ _ := rfl
  mul_act _ _ _ _ := rfl
  map_act _ _ _ := rfl
  isSheaf := hX
  existsUnique _ x y h := ⟨PUnit.unit, by simpa using h, fun _ _ => rfl⟩
  locallySurjective S q := ⟨PUnit.{u + 1}, fun _ => S, fun _ => 𝟙 S,
    fun _ => by
      show Etale (AffineScheme.forgetToScheme.map (𝟙 S))
      rw [CategoryTheory.Functor.map_id]; infer_instance,
    fun s => ⟨PUnit.unit, s, by simp⟩, fun _ => ⟨q, by simp⟩⟩

/-- A nonempty affine scheme. -/
noncomputable abbrev specIntULift : AffineScheme.{u} :=
  AffineScheme.of (Spec (CommRingCat.of (ULift.{u} ℤ)))

/-- Non-instance: a nontrivial group acting trivially is not an étale quotient (not free).
Catalogue: rt-con-identification-formal-completion-tale-quotient-l. -/
theorem not_isEtaleQuotient_trivialAction :
    ¬ IsEtaleQuotient ((Functor.const AffineScheme.{u}ᵒᵖ).obj
      (GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))))) (fun _ _ x => x)
      (𝟙 ((Functor.const AffineScheme.{u}ᵒᵖ).obj PUnit.{u + 1})) := by
  intro h
  obtain ⟨g, -, hg⟩ := h.existsUnique (S := op specIntULift) PUnit.unit PUnit.unit rfl
  have h0 : (ULift.up (Multiplicative.ofAdd 0) : ULift.{u} (Multiplicative (ZMod 2))) = g :=
    hg (ULift.up (Multiplicative.ofAdd 0)) rfl
  have h1 : (ULift.up (Multiplicative.ofAdd 1) : ULift.{u} (Multiplicative (ZMod 2))) = g :=
    hg (ULift.up (Multiplicative.ofAdd 1)) rfl
  exact absurd (congrArg (fun z => Multiplicative.toAdd z.down) (h0.trans h1.symm))
    (by decide)

variable {k : Type u} [Field k] (B : Iᵒᵖ ⥤ CommAlgCat.{u} k)
  (x : B ⟶ (Functor.const _).obj (CommAlgCat.of k k))

/-- Degenerate: if `Y = Y_{j₀}` (a terminal piece), a pro-cotangent vector is determined by its
component `ξ_{j₀} ∈ T*_y(Y_{j₀})` (a limit, not a product).
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
theorem proCotangentSpace_ext_of_isTerminal {j₀ : I} (hj : IsTerminal j₀)
    {ξ η : proCotangentSpace B x} (h : ξ.1 j₀ = η.1 j₀) : ξ = η :=
  Subtype.ext (funext fun i => by rw [← ξ.2 (hj.from i), ← η.2 (hj.from i), h])

/-- Characterisation: if `F` has empty singular support on some `Y_i ⊇ Z`, its singular support on
`Y` is empty (it is cut out by every `SS_i`).
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
theorem singularSupportFibre_eq_empty
    (SS : ∀ i : I, Set (RingHom.ker (x.app (op i)).hom).Cotangent) {i₀ i : I} (f : i₀ ⟶ i)
    (h : SS i = ∅) : singularSupportFibre B x i₀ SS = ∅ :=
  Set.eq_empty_of_forall_notMem fun ξ hξ => by
    have hi := hξ i ⟨f⟩
    rw [h] at hi
    exact hi

/-- Degenerate: with no condition on any piece, the singular support is all of `T*_y(Y)`.
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
theorem singularSupportFibre_univ (i₀ : I) :
    singularSupportFibre B x i₀ (fun _ => Set.univ) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ => Set.mem_univ _

/-- Characterisation: the singular support is monotone in the schemewise supports `SS_i`.
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
theorem singularSupportFibre_mono (i₀ : I)
    (SS SS' : ∀ i : I, Set (RingHom.ker (x.app (op i)).hom).Cotangent) (h : ∀ i, SS i ⊆ SS' i) :
    singularSupportFibre B x i₀ SS ⊆ singularSupportFibre B x i₀ SS' :=
  fun _ hξ i hi => h i (hξ i hi)

/-- The restriction `T*_y(Y_j) → T*_y(Y_i)` of cotangent vectors to a smaller piece. -/
def restrictCotangent {i j : I} (f : i ⟶ j) (ξ : (RingHom.ker (x.app (op j)).hom).Cotangent) :
    (RingHom.ker (x.app (op i)).hom).Cotangent :=
  Ideal.mapCotangent _ _ (B.map f.op).hom (fun a ha => by
    rw [RingHom.mem_ker] at ha; rw [Ideal.mem_comap, RingHom.mem_ker]
    change (B.map f.op ≫ x.app (op i)).hom a = 0; rw [x.naturality]; exact ha) ξ

/-- Characterisation: the singular support of `F` on a piece `Y_i ⊇ Z` is the preimage of that on
`Z` (direct image along a closed embedding), so a covector of `Y` is in the singular support if and
only if its restriction to `Z` is.
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
theorem mem_singularSupportFibre_iff {i₀ : I}
    {SS : ∀ i : I, Set (RingHom.ker (x.app (op i)).hom).Cotangent}
    (h : ∀ ⦃i⦄ (f : i₀ ⟶ i), SS i = restrictCotangent B x f ⁻¹' SS i₀)
    (ξ : proCotangentSpace B x) : ξ ∈ singularSupportFibre B x i₀ SS ↔ ξ.1 i₀ ∈ SS i₀ := by
  refine ⟨fun hξ => hξ i₀ ⟨𝟙 i₀⟩, fun hξ i ⟨f⟩ => ?_⟩
  rw [h f]
  exact (congrArg (· ∈ SS i₀) (ξ.2 f)).mpr hξ

/-- Characterisation: the singular support does not depend on the piece `Z ⊆ Y` that carries `F`:
a larger piece gives the same covectors.
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
theorem singularSupportFibre_eq_of_hom {i₀ i₁ : I} (g : i₀ ⟶ i₁)
    {SS : ∀ i : I, Set (RingHom.ker (x.app (op i)).hom).Cotangent}
    (h : ∀ ⦃i⦄ (f : i₀ ⟶ i), SS i = restrictCotangent B x f ⁻¹' SS i₀) :
    singularSupportFibre B x i₁ SS = singularSupportFibre B x i₀ SS := by
  refine Set.Subset.antisymm (fun ξ hξ => (mem_singularSupportFibre_iff B x h ξ).2 ?_)
    fun ξ hξ i ⟨f⟩ => hξ i ⟨g ≫ f⟩
  have hg := hξ i₁ ⟨𝟙 i₁⟩
  rw [h g] at hg
  exact (congrArg (· ∈ SS i₀) (ξ.2 g)).mp hg

/-- The origin `t ↦ 0` of `𝔸¹_k = Spec k[t]`, a rational point of the one-piece
ind-scheme `𝔸¹_k`. -/
noncomputable abbrev originOfAffineLine (k : Type u) [Field k] :
    (Functor.const (Discrete PUnit.{u + 1})ᵒᵖ).obj (CommAlgCat.of k (Polynomial k)) ⟶
      (Functor.const _).obj (CommAlgCat.of k k) :=
  (Functor.const _).map (CommAlgCat.ofHom (Polynomial.aeval 0))

/-- Value: at the rational point `0 ∈ 𝔸¹(k)`, `T*_0(𝔸¹) = m/m^2 = k · dt` is nontrivial (it is
not a point): `dt ≠ 0`.
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
theorem proCotangentSpace_originOfAffineLine_nontrivial (k : Type u) [Field k] :
    Nontrivial (proCotangentSpace _ (originOfAffineLine k)) := by
  let m : Ideal (Polynomial k) := RingHom.ker (Polynomial.aeval (R := k) (0 : k))
  have hX : (Polynomial.X : Polynomial k) ∈ m := by
    change Polynomial.aeval (0 : k) Polynomial.X = 0
    rw [Polynomial.aeval_X]
  have hX2 : (Polynomial.X : Polynomial k) ∉ m ^ 2 := fun h => by
    have hle : m ≤ Ideal.span {Polynomial.X} := fun p hp => Ideal.mem_span_singleton.2
      (Polynomial.X_dvd_iff.2 ((Polynomial.coeff_zero_eq_aeval_zero p).trans hp))
    have h2 := Ideal.pow_right_mono hle 2 h
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
    have := Polynomial.X_pow_dvd_iff.1 h2 1 one_lt_two
    rw [Polynomial.coeff_X_one] at this
    exact one_ne_zero this
  have hcomp : ∀ (z : m.Cotangent) ⦃i j : Discrete PUnit.{u + 1}⦄ (f : i ⟶ j) h,
      Ideal.mapCotangent m m (AlgHom.id k (Polynomial k)) h z = z := fun z _ _ _ h => by
    obtain ⟨z, rfl⟩ := Ideal.toCotangent_surjective m z
    rfl
  refine ⟨⟨⟨fun _ => 0, fun i j f => map_zero _⟩,
    ⟨fun _ => m.toCotangent ⟨_, hX⟩, fun i j f => hcomp _ f _⟩, fun h => hX2 ?_⟩⟩
  have := congrArg (fun ξ : proCotangentSpace _ (originOfAffineLine k) => ξ.1 ⟨⟨⟩⟩) h
  exact (Ideal.toCotangent_eq_zero m ⟨_, hX⟩).1 this.symm

/-- The affine line as the ind-scheme with the pieces `{0} ⊆ 𝔸¹`. -/
noncomputable def pointInLine (k : Type) [Field k] : Boolᵒᵖ ⥤ CommAlgCat.{0} k where
  obj i := bif i.unop then .of k (Polynomial k) else .of k k
  map {i j} f := match i, j, f with
    | ⟨true⟩, ⟨true⟩, _ => 𝟙 _
    | ⟨true⟩, ⟨false⟩, _ => CommAlgCat.ofHom (Polynomial.aeval 0)
    | ⟨false⟩, ⟨false⟩, _ => 𝟙 _
    | ⟨false⟩, ⟨true⟩, f => absurd (leOfHom f.unop) (by decide)
  map_id i := by rcases i with ⟨_ | _⟩ <;> rfl
  map_comp {i j l} f g := by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;> rcases l with ⟨_ | _⟩ <;>
      first
        | rfl
        | exact absurd (leOfHom f.unop) (by decide)
        | exact absurd (leOfHom g.unop) (by decide)

/-- The origin of `pointInLine`. -/
noncomputable def originOfPointInLine (k : Type) [Field k] :
    pointInLine k ⟶ (Functor.const _).obj (CommAlgCat.of k k) where
  app i := match i with
    | ⟨true⟩ => CommAlgCat.ofHom (Polynomial.aeval 0)
    | ⟨false⟩ => 𝟙 _
  naturality i j f := by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;>
      first
        | rfl
        | exact absurd (leOfHom f.unop) (by decide)

/-- Value: a sheaf `F` on `𝔸¹` whose singular support at `0` is the whole cotangent line, such as
the direct image of the constant sheaf of `𝔸¹ ∖ 0`, has the whole cotangent line as singular support
on the ind-scheme with the pieces `{0} ⊆ 𝔸¹` too. The piece `{0}`, on which `F` does not live, does
not count, whatever set stands there.
Catalogue: rt-con-singular-support-sheaves-ind-schemes. -/
theorem singularSupportFibre_pointInLine (k : Type) [Field k]
    (SS : ∀ i : Bool, Set (RingHom.ker ((originOfPointInLine k).app (op i)).hom).Cotangent)
    (h : SS true = Set.univ) :
    singularSupportFibre (pointInLine k) (originOfPointInLine k) true SS = Set.univ :=
  Set.eq_univ_of_forall fun ξ i ⟨f⟩ => by
    obtain rfl : i = true := top_le_iff.1 (leOfHom f)
    exact h ▸ Set.mem_univ _

end AlgebraicGeometry
