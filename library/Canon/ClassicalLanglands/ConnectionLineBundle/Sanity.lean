import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.Lemmas.ClassicalLanglands.Connection.TrivialFamily
import Canon.Lemmas.ClassicalLanglands.Picard.EllipticWitness.Jacobian
import Canon.Lemmas.FurtherNotions.ConnectionFamilies
import Canon.Lemmas.FurtherNotions.ConnectionFamilies.Moduli

/-!
# Tests for rigidified line bundles with connection

A family is a rigidified line bundle with a connection. On an abelian variety over an algebraically
closed field of characteristic zero the line bundles with a connection are those in `Pic⁰`, the
families on one line bundle are a torsor under the one-forms, and there is a universal family, over
a smooth connected scheme of twice the dimension; some of these line bundles are not trivial.

Over a point, a global function `f` on a group scheme gives the family `(O, d + df)`: it is the
twist of the trivial family by `df`, and their tensor products add the functions. On the
multiplicative group `d + dT` is neither isomorphic to `d` nor its tensor square, and the trivial
family over a point is not universal. For the zero group the point carries the universal family
and a larger base does not, and no family over the empty base is universal. A one-form is
determined by an open cover. Maps of families compose, tensor products exist and are unique up
to a map, and two universal families have isomorphic bases.

The names with `Internal` keep statements with large types out of the library suggestions that Lean
computes for each file.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry

open scoped TensorProduct

namespace ClassicalLanglands.ConnectionLineBundleSanity

open TrivialFamily

open TrivialFamily renaming point → pt

attribute [local instance] sectionsAlgebra

section Field

variable {k : Type u} [Field k] (A : Over (Spec (CommRingCat.of k))) [GrpObj A]

/-- The family `(O, d + df)` over the base point, rigidified by evaluation at the identity. -/
def ofFunction (f : Γ(A.left, ⊤)) : ConnectionLineBundle A (pt k) where
  obj := functionsModule (A ⊗ pt k)
  isInvertible := Scheme.Modules.isInvertible_unit _
  connection := connection f
  rigidification := SheafOfModules.unitToPushforwardObjUnit
    (zeroSection A (pt k)).left.toRingCatSheafHom
  isIso_rigidification := by
    exact (Scheme.Modules.pullbackUnitIso (zeroSection A (pt k)).left).isIso_hom

lemma atZero_apply (f : Γ(A.left, ⊤)) (V : (A ⊗ pt k).left.Opens)
    (s : Γ((ofFunction A f).obj, V)) :
    (ofFunction A f).atZero V s =
      pullSection (zeroSection A (pt k)) le_rfl (toFun (X := A ⊗ pt k) s) := by
  change ((zeroSection A (pt k)).left.app V).hom _ =
    ((zeroSection A (pt k)).left.appLE V _ le_rfl).hom _
  rw [Scheme.Hom.app_eq_appLE]

lemma act_apply (f : Γ(A.left, ⊤)) {U : A.left.Opens} {V : (A ⊗ pt k).left.Opens}
    (h : V ≤ (fst A (pt k)).left ⁻¹ᵁ U) (P : vectorFields A U)
    (s : Γ((ofFunction A f).obj, V)) :
    toFun (X := A ⊗ pt k) ((ofFunction A f).connection.act h P s) =
      deriv f h P (toFun (X := A ⊗ pt k) s) :=
  rfl

lemma atZero_one (f : Γ(A.left, ⊤)) (V : (A ⊗ pt k).left.Opens) :
    (ofFunction A f).atZero V (1 : Γ((A ⊗ pt k).left, V)) = 1 :=
  (atZero_apply A f V _).trans (map_one _)

/-- The one-form `df`. -/
def formOf (f : Γ(A.left, ⊤)) : globalOneForms A :=
  ⟨fun U =>
    { toFun := fun P => vectorFieldApply P (restrictSections A le_top f)
      map_add' := fun _ _ => rfl
      map_smul' := fun a P => by
        change restrictSections A le_rfl a * vectorFieldApply P _ = a * vectorFieldApply P _
        rw [restrictSections_self] },
    fun U U' h P => (restrictSections_vectorFieldApply h P _).trans
      (congrArg _ (DerivedGeometry.restrictSections_restrictSections A le_top h f))⟩

omit [GrpObj A] in
lemma Internal.formOf_apply (f : Γ(A.left, ⊤)) (U : A.left.Opens) (P : vectorFields A U) :
    (formOf A f).1 U P = vectorFieldApply P (restrictSections A le_top f) :=
  rfl

lemma bijective_smul_one {Y : Over (Spec (CommRingCat.of k))} (W : Y.left.Opens) :
    Function.Bijective fun a : Γ(Y.left, W) => a * (1 : Γ(Y.left, W)) := by
  convert Function.bijective_id using 1
  funext a
  exact _root_.mul_one a

/-- Multiplication of functions as a pairing of sections. -/
def mulPairing (V : (A ⊗ pt k).left.Opens) : Γ(functionsModule (A ⊗ pt k), V) →+
    Γ(functionsModule (A ⊗ pt k), V) →+ Γ(functionsModule (A ⊗ pt k), V) :=
  AddMonoidHom.mk' (fun s => AddMonoidHom.mk'
      (fun t => (toFun s * toFun t : Γ((A ⊗ pt k).left, V)))
      fun t t' => mul_add (toFun s) (toFun t) (toFun t'))
    fun s s' => AddMonoidHom.ext fun t => add_mul (toFun s) (toFun s') (toFun t)

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The section one is a frame of the structure sheaf. -/
lemma one_isFrame (f : Γ(A.left, ⊤)) :
    ConnectionLineBundle.IsFrame (ofFunction A f).obj
      (show Γ((ofFunction A f).obj, ⊤) from (1 : Γ((A ⊗ pt k).left, ⊤))) := fun W h => by
  change Function.Bijective fun a : Γ((A ⊗ pt k).left, W) =>
    a * restrictSections (A ⊗ pt k) h 1
  rw [map_one]
  exact bijective_smul_one W

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The family `(O, d + df)` is the twist of the trivial one by `df`. -/
theorem Internal.ofFunction_isTwistOfTrivial (f : Γ(A.left, ⊤)) :
    (ofFunction A f).IsTwistOfTrivial ((1 : Γ((pt k).left, ⊤)) ⊗ₜ[k] formOf A f) := by
  refine ⟨(1 : Γ((A ⊗ pt k).left, ⊤)), one_isFrame A f, atZero_one A f ⊤, fun U V h P => ?_⟩
  change deriv f h P (restrictSections (A ⊗ pt k) le_top 1) =
    (pullGlobal V (1 : Γ((pt k).left, ⊤)) * pullSection _ h ((formOf A f).1 U P)) *
      restrictSections (A ⊗ pt k) le_top 1
  refine (congrArg (deriv f h P) (map_one _)).trans ((push_one_gauge A f h P).trans (Eq.symm ?_))
  exact (congrArg₂ (· * ·) ((congrArg (· * _) (map_one (pullGlobal V))).trans (_root_.one_mul _))
    (map_one (restrictSections (A ⊗ pt k) le_top))).trans (_root_.mul_one _)

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The product of functions makes `(O, d + d(f + g))` the tensor product of `(O, d + df)` and
`(O, d + dg)`. -/
theorem ofFunction_isTensor (f g : Γ(A.left, ⊤)) :
    ConnectionLineBundle.IsTensor (ofFunction A f) (ofFunction A g) (ofFunction A (f + g)) := by
  refine ⟨mulPairing A,
    fun V V' i s t => map_mul (restrictSections (A ⊗ pt k) i)
      (toFun (X := A ⊗ pt k) s) (toFun (X := A ⊗ pt k) t),
    fun V a s t => ⟨_root_.mul_assoc a (toFun (X := A ⊗ pt k) s) (toFun (X := A ⊗ pt k) t),
      mul_left_comm (toFun (X := A ⊗ pt k) s) a (toFun (X := A ⊗ pt k) t)⟩,
    fun V s t hs ht W h => ?_, fun U V h P s t => ?_, fun V s t => ?_⟩
  · have hs' : Function.Bijective fun a : Γ((A ⊗ pt k).left, W) =>
        a * restrictSections (A ⊗ pt k) h (toFun (X := A ⊗ pt k) s) := hs W h
    have ht' : Function.Bijective fun a : Γ((A ⊗ pt k).left, W) =>
        a * restrictSections (A ⊗ pt k) h (toFun (X := A ⊗ pt k) t) := ht W h
    change Function.Bijective fun a : Γ((A ⊗ pt k).left, W) =>
      a * restrictSections (A ⊗ pt k) h
        (toFun (X := A ⊗ pt k) s * toFun (X := A ⊗ pt k) t)
    convert hs'.comp ht' using 1
    funext a
    simp only [Function.comp_apply, map_mul]
    ring
  · let s' : Γ((A ⊗ pt k).left, V) := s
    let t' : Γ((A ⊗ pt k).left, V) := t
    change deriv (f + g) h P (s' * t') = deriv f h P s' * t' + s' * deriv g h P t'
    rw [mul_comm (deriv f h P s') t', fun_mul_deriv f h t' P s', fun_mul_deriv g h s' P t']
    refine Eq.trans (congrArg back ?_) (map_add back _ _)
    simp only [gaugeOn, gaugeApply, map_mul, map_add, vectorFieldApply_mul]
    ring
  · exact (atZero_apply A (f + g) V _).trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (atZero_apply A f V s).symm (atZero_apply A g V t).symm))

lemma pull_zeroSection {T T' : Over (Spec (CommRingCat.of k))} (g : T' ⟶ T)
    (V : (A ⊗ T).left.Opens) (x : Γ((A ⊗ T).left, V)) :
    pullSection (zeroSection A T') le_rfl (pullSection (A ◁ g) le_rfl x) =
      pullSection g (ConnectionLineBundle.preimage_zeroSection g V)
        (pullSection (zeroSection A T) le_rfl x) := by
  let W := (zeroSection A T').left ⁻¹ᵁ (A ◁ g).left ⁻¹ᵁ V
  have h₁ : W ≤ (zeroSection A T' ≫ A ◁ g).left ⁻¹ᵁ V := fun _ hy => hy
  have h₂ : W ≤ (g ≫ zeroSection A T).left ⁻¹ᵁ V := fun y hy =>
    ConnectionLineBundle.preimage_zeroSection (A := A) g V hy
  exact (pullSection_comp (zeroSection A T') (A ◁ g) le_rfl le_rfl h₁ x).trans
    ((pullSection_congr (ConnectionLineBundle.zeroSection_comp_map (A := A) g) h₁ h₂ x).trans
      (pullSection_comp g (zeroSection A T) le_rfl
        (ConnectionLineBundle.preimage_zeroSection (A := A) g V) h₂ x).symm)

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- A family over the base point maps identically to itself. -/
def idHom (f : Γ(A.left, ⊤)) :
    ConnectionLineBundle.Hom (𝟙 (pt k)) (ofFunction A f) (ofFunction A f) where
  map := Scheme.Modules.unitToPushforward (A ◁ 𝟙 (pt k)).left
  isIso_map := isIso_unitHom _
  isHorizontal := ⟨⟨𝟙 (pt k), whiskerLeft_snd A _⟩, fun _ V h P s =>
    (unitHom_app (A ◁ 𝟙 (pt k)) V ((ofFunction A f).connection.act h P s)).trans
      ((whisker_pull_deriv A f h _ P _).trans
        (congrArg (deriv f _ P) (unitHom_app (A ◁ 𝟙 (pt k)) V s).symm))⟩
  map_atZero V s :=
    (atZero_apply A f _ _).trans ((congrArg (pullSection (zeroSection A (pt k)) le_rfl)
      (unitHom_app (A ◁ 𝟙 (pt k)) V s)).trans ((pull_zeroSection A (𝟙 (pt k)) V _).trans
        (congrArg (pullSection (𝟙 (pt k)) _) (atZero_apply A f V s).symm)))

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- A map of families over the identity of the point takes one to a unit. -/
theorem hom_one_isUnit {f g : Γ(A.left, ⊤)}
    (φ : ConnectionLineBundle.Hom (𝟙 (pt k)) (ofFunction A f) (ofFunction A g)) :
    IsUnit (toFun (X := A ⊗ pt k)
      ((Scheme.Modules.Hom.app φ.map ⊤).hom (1 : Γ((A ⊗ pt k).left, ⊤)))) := by
  have he : IsIso (A ◁ 𝟙 (pt k)).left := by
    rw [whisker_id]; exact inferInstanceAs (IsIso (𝟙 (A ⊗ pt k).left))
  have : IsIso φ.map := isIso_of_isIso_adjoint _ _ φ.isIso_map
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (φ.map.app ⊤)).2
    (1 : Γ((A ⊗ pt k).left, ⊤))
  have e := Scheme.Modules.Hom.app_smul φ.map (U := ⊤) (toFun (X := A ⊗ pt k) a)
    (1 : Γ((A ⊗ pt k).left, ⊤))
  exact IsUnit.of_mul_eq_one_right _ ((e.symm.trans (congrArg _ (_root_.mul_one
    (toFun (X := A ⊗ pt k) a)))).trans ha)

/-- No family over the empty base is universal. -/
theorem not_isUniversal_of_isEmpty {S : Over (Spec (CommRingCat.of k))} [IsEmpty S.left]
    (P : ConnectionLineBundle A S) : ¬ P.IsUniversal := fun h => by
  obtain ⟨g, -, -⟩ := h (pt k) (ofFunction A 0)
  exact IsEmpty.false (g.left (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k))

omit [GrpObj A] in
set_option maxHeartbeats 1000000 in
-- unfolding the lift to the tensor product is slow
/-- The value of `r ⊗ ω` is the product of the pullbacks of `r` and of the value of `ω`. -/
theorem Internal.formValue_tmul {T : Over (Spec (CommRingCat.of k))} {U : A.left.Opens}
    {V : (A ⊗ T).left.Opens} (h : V ≤ (fst A T).left ⁻¹ᵁ U) (P : vectorFields A U)
    (r : Γ(T.left, ⊤)) (ω : globalOneForms A) :
    formValue h P (r ⊗ₜ[k] ω) = pullGlobal V r * pullSection (fst A T) h (ω.1 U P) :=
  rfl

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The trivial family is the twist by zero. -/
theorem Internal.ofFunction_zero_isTwistOfTrivial_zero : (ofFunction A 0).IsTwistOfTrivial 0 := by
  have h0 : formOf A 0 = 0 := Subtype.ext (funext fun U => LinearMap.ext fun P =>
    (congrArg (vectorFieldApply P) (map_zero _)).trans (map_zero _))
  have e := Internal.ofFunction_isTwistOfTrivial A 0
  rwa [h0, TensorProduct.tmul_zero] at e

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The twist by `c ⊗ df` is `(O, d + d(c f))`. -/
theorem Internal.ofFunction_smul_isTwistOfTrivial (c : k) (f : Γ(A.left, ⊤)) :
    (ofFunction A (c • f)).IsTwistOfTrivial
      ((c • (1 : Γ((pt k).left, ⊤))) ⊗ₜ[k] formOf A f) := by
  have h : formOf A (c • f) = c • formOf A f := Subtype.ext (funext fun U => LinearMap.ext fun P =>
    (congrArg (vectorFieldApply P) (map_smul (restrictSections A le_top) c f)).trans
      (map_smul (vectorFieldApply P) c _))
  have e := Internal.ofFunction_isTwistOfTrivial A (c • f)
  rwa [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] at e

end Field

/-- A tensor product does not depend on the order of the factors. -/
theorem isTensor_symm {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]
    {L₁ L₂ L : ConnectionLineBundle A T} (h : ConnectionLineBundle.IsTensor L₁ L₂ L) :
    ConnectionLineBundle.IsTensor L₂ L₁ L := by
  obtain ⟨β, hr, hs, hf, hd, hz⟩ := h
  exact ⟨fun V => (β V).flip, fun V V' i s t => hr V V' i t s,
    fun V a s t => ⟨(hs V a t s).2, (hs V a t s).1⟩, fun V s t a b => hf V t s b a,
    fun U V e P s t => (hd U V e P t s).trans (add_comm _ _),
    fun V s t => (hz V t s).trans (mul_comm _ _)⟩

/-- A family is non-zero on every non-empty open. -/
theorem eq_bot_of_subsingleton {k : Type u} [CommRing k]
    {A T : Over (Spec (CommRingCat.of k))} [GrpObj A] (L : ConnectionLineBundle A T)
    (V : (A ⊗ T).left.Opens) (h : ∀ W ≤ V, Subsingleton Γ(L.obj, W)) : V = ⊥ := by
  by_contra hV
  obtain ⟨x, hx⟩ := ((TopologicalSpace.Opens.ne_bot_iff_nonempty V).1 hV)
  obtain ⟨U, hxU, ⟨φ⟩⟩ := L.isInvertible x
  let V' : U.toScheme.Opens := U.ι ⁻¹ᵁ V
  have hle : U.ι ''ᵁ V' ≤ V := by
    rintro y ⟨z, hz, rfl⟩
    exact hz
  have hsub : Subsingleton Γ(L.obj.restrict U.ι, V') := h _ hle
  have hs : Subsingleton Γ(U.toScheme, V') :=
    ⟨fun a b => (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.toPresheaf _).mapIso φ).inv.app (op V'))).1 (@Subsingleton.elim _ hsub _ _)⟩
  have hn : Nonempty V' := ⟨⟨⟨x, hxU⟩, hx⟩⟩
  exact not_subsingleton Γ(U.toScheme, V') hs

/-- The rigidification of a family over a non-empty base is not zero. -/
theorem rigidification_ne_zero {k : Type u} [CommRing k] {A T : Over (Spec (CommRingCat.of k))}
    [GrpObj A] [Nontrivial Γ(T.left, ⊤)] (L : ConnectionLineBundle A T) :
    L.rigidification ≠ 0 := by
  intro h
  let O : T.left.Modules := SheafOfModules.unit T.left.ringCatSheaf
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (zeroSection A T).left
  have : IsIso ((adj.homEquiv L.obj O).symm L.rigidification) := L.isIso_rigidification
  have h0 : (adj.homEquiv L.obj O).symm L.rigidification = 0 := by
    rw [h]
    refine (adj.homEquiv_counit _ _ _).trans ?_
    rw [Functor.map_zero, Limits.zero_comp]
  rw [h0] at this
  have hid : 𝟙 O = 0 := by
    rw [← IsIso.inv_hom_id (0 : (Scheme.Modules.pullback (zeroSection A T).left).obj L.obj ⟶ O),
      Limits.comp_zero]
  have e := congrArg (fun φ : O ⟶ O =>
    (Scheme.Modules.Hom.app φ ⊤).hom (1 : Γ(T.left, ⊤))) hid
  exact one_ne_zero (α := Γ(T.left, ⊤)) e

/-- A global one-form that vanishes on the members of an open cover vanishes. -/
theorem Internal.oneForm_eq_zero_of_cover {k : Type u} [CommRing k]
    {A : Over (Spec (CommRingCat.of k))} (ω : globalOneForms A) {I : Type u}
    (U : A.left.Opens) (W : I → A.left.Opens) (hW : ∀ i, W i ≤ U) (hU : U ≤ iSup W)
    (h : ∀ i, ω.1 (W i) = 0) : ω.1 U = 0 := LinearMap.ext fun P =>
  A.left.sheaf.eq_of_locally_eq' W U (fun i => homOfLE (hW i)) hU (ω.1 U P) 0 fun i => by
    refine ((ω.2 U (W i) (hW i) P).trans ?_).trans (map_zero (restrictSections A (hW i))).symm
    rw [h i, LinearMap.zero_apply]

section General

variable {k : Type u} [CommRing k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- Two universal families have isomorphic bases, by maps that carry each to the other. -/
theorem exists_iso_of_isUniversal {S S' : Over (Spec (CommRingCat.of k))}
    {P : ConnectionLineBundle A S} {P' : ConnectionLineBundle A S'} (h : P.IsUniversal)
    (h' : P'.IsUniversal) : ∃ e : S' ≅ S, Nonempty (ConnectionLineBundle.Hom e.hom P P') ∧
      Nonempty (ConnectionLineBundle.Hom e.inv P' P) := by
  obtain ⟨f, ⟨φ⟩, -⟩ := h S' P'
  obtain ⟨g, ⟨ψ⟩, -⟩ := h' S P
  obtain ⟨i, -, hi⟩ := h S P
  obtain ⟨j, -, hj⟩ := h' S' P'
  exact ⟨⟨f, g,
    (hj _ (ConnectionLineBundle.nonempty_hom_comp ψ φ)).trans
      (hj _ (ConnectionLineBundle.nonempty_hom_self P')).symm,
    (hi _ (ConnectionLineBundle.nonempty_hom_comp φ ψ)).trans
      (hi _ (ConnectionLineBundle.nonempty_hom_self P)).symm⟩, ⟨φ⟩, ⟨ψ⟩⟩

/-- Two families have a tensor product, unique up to a map over the identity of the base. -/
theorem exists_tensor_unique {T : Over (Spec (CommRingCat.of k))}
    (L₁ L₂ : ConnectionLineBundle A T) : ∃ L, ConnectionLineBundle.IsTensor L₁ L₂ L ∧
      ∀ L', ConnectionLineBundle.IsTensor L₁ L₂ L' →
        Nonempty (ConnectionLineBundle.Hom (𝟙 T) L L') := by
  obtain ⟨L, -, hL⟩ := ConnectionLineBundle.exists_isTensor L₁ L₂
  exact ⟨L, hL, fun L' h => hL.nonempty_hom_id h⟩

end General

section ZeroGroup

variable {k : Type u} [Field k] (T : Over (Spec (CommRingCat.of k)))

/-- The trivial family over any base on the zero group. -/
def zeroFamily : ConnectionLineBundle (pt k) T where
  obj := functionsModule (pt k ⊗ T)
  isInvertible := Scheme.Modules.isInvertible_unit _
  connection := zeroConnection T
  rigidification := Scheme.Modules.unitToPushforward (zeroSection (pt k) T).left
  isIso_rigidification := (Scheme.Modules.pullbackUnitIso _).isIso_hom

variable {T}

instance : IsIso (zeroSection (pt k) T) :=
  ⟨⟨snd (pt k) T, lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _)
    (by rw [Category.assoc, Category.id_comp]; simp [zeroSection])⟩⟩

instance : IsIso (zeroSection (pt k) T).left :=
  ((Over.forget _).mapIso (asIso (zeroSection (pt k) T))).isIso_hom

variable (L : ConnectionLineBundle (pt k) T)

/-- On the zero group the rigidification trivialises a family. -/
def frameIso : functionsModule (pt k ⊗ T) ≅ L.obj :=
  @asIso _ _ _ _ (Scheme.Modules.unitToPushforward (zeroSection (pt k) T).left)
      (isIso_of_isIso_adjoint _ _ (Scheme.Modules.pullbackUnitIso _).isIso_hom) ≪≫
    (@asIso _ _ _ _ L.rigidification (isIso_of_isIso_adjoint _ _ L.isIso_rigidification)).symm

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
lemma atZero_frameIso (V : (pt k ⊗ T).left.Opens)
    (x : Γ(functionsModule (pt k ⊗ T), V)) :
    L.atZero V ((Scheme.Modules.Hom.app (frameIso L).hom V).hom x) =
      pullSection (zeroSection (pt k) T) le_rfl (toFun (X := pt k ⊗ T) x) := by
  have e : (frameIso L).hom ≫ L.rigidification =
      Scheme.Modules.unitToPushforward (zeroSection (pt k) T).left :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (@IsIso.inv_hom_id _ _ _ _ L.rigidification
        (isIso_of_isIso_adjoint _ _ L.isIso_rigidification))).trans (Category.comp_id _))
  exact (congrArg (fun f : functionsModule (pt k ⊗ T) ⟶ _ =>
    (Scheme.Modules.Hom.app f V).hom x) e).trans (unitHom_app (zeroSection (pt k) T) V x)

set_option maxHeartbeats 2000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- Over any map of bases, families on the zero group have a map. -/
theorem nonempty_hom {S : Over (Spec (CommRingCat.of k))} (g : T ⟶ S)
    (P : ConnectionLineBundle (pt k) S) : Nonempty (ConnectionLineBundle.Hom g P L) := by
  refine ⟨⟨(frameIso P).inv ≫ Scheme.Modules.unitToPushforward (pt k ◁ g).left ≫
    (Scheme.Modules.pushforward (pt k ◁ g).left).map (frameIso L).hom, ?_, ?_, ?_⟩⟩
  · let adj := Scheme.Modules.pullbackPushforwardAdjunction (pt k ◁ g).left
    have e := (adj.homEquiv_naturality_left_symm (frameIso P).inv
      (Scheme.Modules.unitToPushforward (pt k ◁ g).left ≫
        (Scheme.Modules.pushforward (pt k ◁ g).left).map (frameIso L).hom)).trans
      (congrArg ((Scheme.Modules.pullback (pt k ◁ g).left).map (frameIso P).inv ≫ ·)
        (adj.homEquiv_naturality_right_symm
          (Scheme.Modules.unitToPushforward (pt k ◁ g).left) (frameIso L).hom))
    refine (congrArg IsIso e).mpr ?_
    have := isIso_unitHom (pt k ◁ g).left
    exact IsIso.comp_isIso' (((Scheme.Modules.pullback _).mapIso (frameIso P)).isIso_inv)
      (IsIso.comp_isIso' this (frameIso L).isIso_hom)
  · refine ⟨⟨g, whiskerLeft_snd _ g⟩, fun U V h Q s => ?_⟩
    rw [vectorField_point Q, map_zero, map_zero, AddMonoidHom.zero_apply]
    exact (map_zero _).trans rfl
  · intro V s
    let x : Γ(functionsModule (pt k ⊗ S), V) :=
      (Scheme.Modules.Hom.app (frameIso P).inv V).hom s
    have hx : (Scheme.Modules.Hom.app (frameIso P).hom V).hom x = s :=
      congrArg (fun f : P.obj ⟶ P.obj => (Scheme.Modules.Hom.app f V).hom s)
        (frameIso P).inv_hom_id
    refine (atZero_frameIso L _
      ((Scheme.Modules.Hom.app (Scheme.Modules.unitToPushforward (pt k ◁ g).left) V).hom x)).trans
      ?_
    refine (congrArg (pullSection (zeroSection (pt k) T) le_rfl)
      (unitHom_app (pt k ◁ g) V x)).trans ?_
    refine (pull_zeroSection (pt k) g V _).trans (congrArg (pullSection g _) ?_)
    exact (atZero_frameIso P V x).symm.trans (congrArg (P.atZero V) hx)

/-- For the zero group the point carries the universal family. -/
theorem zeroFamily_isUniversal : (zeroFamily (pt k)).IsUniversal := fun T L =>
  ⟨toUnit T, nonempty_hom L _ _, fun _ _ => toUnit_unique _ _⟩

/-- For the zero group the multiplicative group carries no universal family. -/
theorem gm_not_isUniversal : ¬ (zeroFamily (gm k)).IsUniversal := fun h => by
  obtain ⟨g, -, hg⟩ := h (gm k) (zeroFamily (gm k))
  have e : 𝟙 (gm k) = toUnit (gm k) ≫ η[gm k] :=
    (hg _ (nonempty_hom _ _ _)).trans (hg _ (nonempty_hom _ _ _)).symm
  have h0 : (⊤ : (gm k).left.Opens) ≤ (toUnit (gm k) : gm k ⟶ pt k).left ⁻¹ᵁ ⊤ :=
    fun _ _ => trivial
  have h1 : pullSection (toUnit (gm k)) h0
      (pullSection η[gm k] (U := ⊤) (V := ⊤) (fun _ _ => trivial) (coord k)) = coord k :=
    (pullSection_comp (toUnit (gm k)) η[gm k] (U := ⊤) (fun _ _ => trivial) h0
        (fun _ _ => trivial) _).trans
      ((pullSection_congr e.symm (U := ⊤) _ (fun _ _ => trivial) _).trans
        ((pullSection_id _ _).trans (restrictSections_self _ _ _)))
  have h2 := killsPoint (gm k) ⊤ ⊤ h0
    (pullSection η[gm k] (U := ⊤) (V := ⊤) (fun _ _ => trivial) (coord k)) (euler k)
  rw [h1, euler_coord, map_one, _root_.one_mul] at h2
  exact coord_ne_zero k h2

end ZeroGroup

section MultiplicativeGroup

variable (k : Type u) [Field k]

set_option maxHeartbeats 4000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The trivial family on `Gm` is not carried to `(O, d + dT)`. -/
theorem isEmpty_hom_trivial_twisted :
    IsEmpty (ConnectionLineBundle.Hom (𝟙 (pt k)) (ofFunction (gm k) 0)
      (ofFunction (gm k) (coord k))) := ⟨fun φ => by
  let one : Γ((ofFunction (gm k) 0).obj, ⊤) := (1 : Γ((gm k ⊗ pt k).left, ⊤))
  have h1 : (ofFunction (gm k) 0).connection.act (U := ⊤) (V := ⊤) (fun _ _ => trivial)
      (euler k) one = 0 := by
    refine (act_apply (gm k) 0 (U := ⊤) (V := ⊤) (fun _ _ => trivial) (euler k) one).trans ?_
    refine (push_one_gauge (gm k) 0 _ (euler k)).trans ?_
    rw [map_zero, map_zero, map_zero]
    rfl
  have h2 := φ.isHorizontal.2 ⊤ ⊤ (fun _ _ => trivial) (euler k) one
  rw [h1, map_zero] at h2
  have h3 := eq_zero_of_deriv k one_ne_zero (coord k) rfl _ h2.symm (euler_coord k)
  have h4 := φ.map_atZero ⊤ one
  rw [show (ofFunction (gm k) 0).atZero ⊤ one = 1 from atZero_one (gm k) 0 ⊤, map_one] at h4
  have := nontrivial_top k (W := (zeroSection (gm k) (pt k)).left ⁻¹ᵁ
    (gm k ◁ 𝟙 (pt k)).left ⁻¹ᵁ ⊤) rfl
  exact zero_ne_one ((map_zero _).symm.trans ((congrArg _ h3.symm).trans h4))⟩

/-- The rigidification separates one from zero. -/
lemma atZero_ne (f : Γ((gm k).left, ⊤)) {s : Γ((ofFunction (gm k) f).obj, ⊤)}
    (h1 : (ofFunction (gm k) f).atZero ⊤ s = 1) :
    toFun (X := gm k ⊗ pt k) s ≠ 0 := fun h0 => by
  have := nontrivial_top k (W := (zeroSection (gm k) (pt k)).left ⁻¹ᵁ ⊤) rfl
  refine zero_ne_one (((atZero_apply (gm k) f ⊤ s).trans ?_).symm.trans h1)
  rw [h0, map_zero]

set_option maxHeartbeats 4000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- The trivial family on `Gm` is not a twist of itself by `dT`. -/
theorem Internal.trivial_not_isTwistOfTrivial :
    ¬ (ofFunction (gm k) 0).IsTwistOfTrivial
      ((1 : Γ((pt k).left, ⊤)) ⊗ₜ[k] formOf (gm k) (coord k)) := by
  rintro ⟨s, -, h1, h2⟩
  refine atZero_ne k 0 h1 ?_
  have hV : (⊤ : (gm k ⊗ pt k).left.Opens) ≤ (fst (gm k) (pt k)).left ⁻¹ᵁ ⊤ :=
    fun _ _ => trivial
  have e := h2 ⊤ ⊤ hV (euler k)
  let t : Γ((gm k ⊗ pt k).left, ⊤) := toFun (X := gm k ⊗ pt k) s
  have hr : restrictSections (gm k ⊗ pt k) le_top t = t := restrictSections_self _ _ _
  have e' : deriv 0 hV (euler k) t =
      (pullGlobal ⊤ (1 : Γ((pt k).left, ⊤)) *
        pullSection _ hV ((formOf (gm k) (coord k)).1 ⊤ (euler k))) * t :=
    ((congrArg (deriv 0 hV (euler k)) hr).symm.trans e).trans
      (congrArg (fun y : Γ((gm k ⊗ pt k).left, ⊤) =>
        (pullGlobal ⊤ (1 : Γ((pt k).left, ⊤)) *
          pullSection _ hV ((formOf (gm k) (coord k)).1 ⊤ (euler k))) * y) hr)
  refine eq_zero_of_deriv_eq k (c := 0) (d := 1) (by simp) 0 t hV (e'.trans ?_) (by simp)
  refine congrArg (· * t) ?_
  rw [map_one, _root_.one_mul]
  exact congrArg (pullSection _ hV) ((congrArg (vectorFieldApply (euler k))
    (restrictSections_self (gm k) ⊤ (coord k))).trans (euler_coord k))

set_option maxHeartbeats 4000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- On `Gm` the tensor square of the trivial family is not `(O, d + dT)`. -/
theorem not_isTensor_twisted :
    ¬ ConnectionLineBundle.IsTensor (ofFunction (gm k) 0) (ofFunction (gm k) 0)
      (ofFunction (gm k) (coord k)) := by
  rintro ⟨β, -, -, -, hL, hZ⟩
  let one : Γ((ofFunction (gm k) 0).obj, ⊤) := (1 : Γ((gm k ⊗ pt k).left, ⊤))
  have hV : (⊤ : (gm k ⊗ pt k).left.Opens) ≤ (fst (gm k) (pt k)).left ⁻¹ᵁ ⊤ :=
    fun _ _ => trivial
  have h1 : (ofFunction (gm k) 0).connection.act hV (euler k) one = 0 := by
    refine (act_apply (gm k) 0 hV (euler k) one).trans ?_
    refine (push_one_gauge (gm k) 0 _ (euler k)).trans ?_
    rw [map_zero, map_zero, map_zero]
    rfl
  have e := hL ⊤ ⊤ hV (euler k) one one
  rw [h1, map_zero, AddMonoidHom.zero_apply, map_zero, add_zero] at e
  refine atZero_ne k (coord k) ((hZ ⊤ one one).trans ?_)
    (eq_zero_of_deriv k one_ne_zero (coord k) rfl _ e (euler_coord k))
  exact (congrArg₂ (· * ·) (atZero_one (gm k) 0 ⊤) (atZero_one (gm k) 0 ⊤)).trans
    (_root_.mul_one _)

set_option maxHeartbeats 4000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- On `Gm` the trivial family over a point is not universal. -/
theorem trivial_not_isUniversal : ¬ (ofFunction (gm k) 0).IsUniversal := fun h => by
  obtain ⟨g, ⟨φ⟩, -⟩ := h (pt k) (ofFunction (gm k) (coord k))
  obtain rfl : g = 𝟙 (pt k) := toUnit_unique _ _
  exact (isEmpty_hom_trivial_twisted k).false φ

set_option maxHeartbeats 4000000 in
-- comparing the sections of the structure sheaf with functions is slow
/-- A map of the trivial family on `Gm` to itself does not change the sign of one. -/
theorem hom_one_ne_neg [NeZero (2 : k)]
    (φ : ConnectionLineBundle.Hom (𝟙 (pt k)) (ofFunction (gm k) 0) (ofFunction (gm k) 0)) :
    toFun (X := gm k ⊗ pt k)
        ((Scheme.Modules.Hom.app φ.map ⊤).hom (1 : Γ((gm k ⊗ pt k).left, ⊤))) ≠ -1 := by
  intro e
  have h4 := φ.map_atZero ⊤ (1 : Γ((gm k ⊗ pt k).left, ⊤))
  have h5 := (atZero_apply (gm k) 0 _ _).symm.trans (h4.trans
    ((congrArg _ (atZero_one (gm k) 0 ⊤)).trans (map_one _)))
  rw [e, map_neg, map_one] at h5
  have hn := nontrivial_top k (W := (zeroSection (gm k) (pt k)).left ⁻¹ᵁ
    (gm k ◁ 𝟙 (pt k)).left ⁻¹ᵁ ⊤) rfl
  have h2 : algebraMap k Γ((pt k).left, (zeroSection (gm k) (pt k)).left ⁻¹ᵁ
      (gm k ◁ 𝟙 (pt k)).left ⁻¹ᵁ ⊤) 2 = 0 := by
    rw [map_ofNat]; linear_combination -h5
  exact two_ne_zero ((algebraMap k _).injective (h2.trans (map_zero _).symm))

end MultiplicativeGroup

open Classical in
/-- Linear forms that restriction does not respect: `dT` on `Gm` and zero on the proper opens. -/
def brokenForm (k : Type u) [Field k] (U : (gm k).left.Opens) :
    vectorFields (gm k) U →ₗ[Γ((gm k).left, U)] Γ((gm k).left, U) :=
  if U = ⊤ then (formOf (gm k) (coord k)).1 U else 0

set_option maxHeartbeats 2000000 in
-- unfolding the membership in the global one-forms is slow
/-- These forms are no global one-form. -/
theorem Internal.brokenForm_not_mem (k : Type u) [Field k] [NeZero (2 : k)] :
    brokenForm k ∉ globalOneForms (gm k) := fun h => by
  obtain ⟨W, hW, hcov⟩ := exists_cover k
  have e := Internal.oneForm_eq_zero_of_cover ⟨brokenForm k, h⟩ ⊤ W (fun _ => le_top) hcov
    fun i => if_neg (hW i)
  have e' := DFunLike.congr_fun ((if_pos rfl).symm.trans e) (euler k)
  rw [LinearMap.zero_apply, Internal.formOf_apply, restrictSections_self, euler_coord, map_one,
    _root_.one_mul] at e'
  exact coord_ne_zero k e'

/-- A family is a rigidified line bundle with a connection along the group. -/
theorem exists_equiv_rigidified {k : Type u} [CommRing k] (A T : Over (Spec (CommRingCat.of k)))
    [GrpObj A] : ∃ e : ConnectionLineBundle A T ≃
      Σ R : RigidifiedLineBundle η[A] T, ConnectionAlong (fst A T) (snd A T) R.bundle.1,
      ∀ L, (e L).1.bundle.1 = L.obj ∧ HEq (e L).2 L.connection :=
  ⟨⟨fun L => ⟨L.toRigidified, L.connection⟩, fun R => .ofRigidified R.1 R.2,
    fun L => L.ofRigidified_toRigidified, fun ⟨⟨M, _⟩, _⟩ =>
      Sigma.ext (congrArg (RigidifiedLineBundle.mk M) (Iso.ext (Equiv.symm_apply_apply _ _)))
        HEq.rfl⟩,
    fun _ => ⟨rfl, HEq.rfl⟩⟩

section AbelianVariety

open FurtherNotions

variable {k : Type u} [Field k] [IsAlgClosed k] {A T : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A]

/-- Two families on an abelian variety have isomorphic line bundles exactly when one is the other
twisted by a one-form, which is then unique. -/
theorem Internal.nonempty_iso_iff_existsUnique (L L' : ConnectionLineBundle A T) :
    Nonempty (L.obj ≅ L'.obj) ↔ ∃! θ, ∃ M : ConnectionLineBundle A T, M.IsTwistOfTrivial θ ∧
      ConnectionLineBundle.IsTensor L M L' :=
  (ConnectionFamily.nonempty_iso_iff_exists_isTensor L L').trans
    ⟨fun h => h.elim fun M h =>
      (ConnectionLineBundle.exists_isTwistOfTrivial_of_iso h.1).elim fun θ hθ =>
        ⟨θ, ⟨M, hθ, h.2⟩, fun _ h' => h'.elim fun _ h' =>
          ConnectionLineBundle.IsTwistOfTrivial.Internal.unique h'.1
            (ConnectionLineBundle.IsTwistOfTrivial.Internal.of_hom
              (ConnectionFamily.nonempty_hom_of_isTensor h.2 h'.2
                (ConnectionLineBundle.nonempty_hom_self L').some).some hθ)⟩,
    fun h => h.exists.elim fun _ h => h.elim fun M h => ⟨M, h.1.elim fun s h =>
      (Scheme.Modules.IsGenerator.exists_iso_unit (z := s) h.1).elim fun e _ => ⟨e⟩, h.2⟩⟩

/-- The global one-forms on an abelian variety of dimension `g` form a space of dimension `g`. -/
theorem Internal.nonempty_globalOneForms_equiv {g : ℕ} (hg : topologicalKrullDim A.left = g) :
    Nonempty (globalOneForms A ≃ₗ[k] (Fin g → k)) := by
  have := IsAbelianVariety.smooth A
  exact (exists_invariantFrame (G := A)).elim fun F => F.rank_eq hg ▸ ⟨F.oneFormsEquiv⟩

variable [CharZero k]

/-- A line bundle on an abelian variety has an integrable connection exactly when it lies in
`Pic⁰`. -/
theorem exists_obj_iso_iff (N : (A ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.Modules) :
    (∃ L : ConnectionLineBundle A (𝟙_ _), Nonempty (L.obj ≅ N)) ↔ IsPicZero A N :=
  ConnectionFamily.exists_obj_iso_iff N

/-- An abelian variety of dimension `g` has a universal family, over a smooth connected scheme of
dimension `2 * g`. -/
theorem exists_isUniversal {g : ℕ} (hg : topologicalKrullDim A.left = g) :
    ∃ (S : Over (Spec (CommRingCat.of k))) (P : ConnectionLineBundle A S), P.IsUniversal ∧
      ConnectedSpace S.left ∧ SmoothOfRelativeDimension (2 * g) S.hom :=
  let ⟨S, _, P, hP, _, h, h', _⟩ := ConnectionFamily.exists_isUniversal hg
  ⟨S, P, hP, h, h'⟩

/-- On some abelian variety over the algebraic numbers there is a family whose line bundle is not
trivial. -/
theorem exists_not_iso_unit : ∃ (A : Over (Spec (CommRingCat.of (AlgebraicClosure ℚ))))
    (_ : GrpObj A) (_ : IsAbelianVariety A) (L : ConnectionLineBundle A (𝟙_ _)),
      IsEmpty (L.obj ≅ SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf) := by
  obtain ⟨A, i, hA, D, _, Q, hQ, hT, _, -, b, hb⟩ :=
    exists_isDualAbelianVariety_positive (AlgebraicClosure ℚ)
  obtain ⟨L, ⟨e⟩⟩ := ConnectionFamily.exists_obj_iso_of_point hQ hT b
  exact ⟨A, i, hA, L, ⟨fun e' => hb (hQ.eq_one_of_pullback_iso_unit hT ⟨e.symm ≪≫ e'⟩)⟩⟩

end AbelianVariety

end ClassicalLanglands.ConnectionLineBundleSanity

end
