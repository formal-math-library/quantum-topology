import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Slice
import Canon.Lemmas.LanglandsStatement.Semipurity.AutomorphismTransport

/-!
# An invariant module is fixed by the translations

Let `M` be quasi-coherent and invariant along `a, p : Z → X`, let `s` be a section of `p` and let
`s ≫ a` be an automorphism `e` of `X`, as for the action of a group and a rational point of it.
Then pushing `M` forward along `e` gives `M` back.

## Main results

* `ClassicalLanglands.nonempty_iso_transportModules_of_isInvariantAlong`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace RingHom.IsBaseChangeMap

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {φ : R →+* S} {ψ : S →+* T}
  {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup P]
  [Module T P]

/-- A semilinear map after a base change with base change composite is a base change. -/
theorem of_comp {u : M →+ N} (hu : φ.IsBaseChangeMap u) {v : N →+ P}
    (hv : ∀ (r : S) y, v (r • y) = ψ r • v y)
    (huv : (ψ.comp φ).IsBaseChangeMap (v.comp u)) : ψ.IsBaseChangeMap v where
  map_smul := hv
  existsUnique Q _ _ g hg := by
    obtain ⟨w, hw, huniq⟩ := huv.existsUnique Q (g.comp u) fun r x => by
      simp [hu.map_smul, hg]
    let : Module S Q := Module.compHom Q ψ
    let g' : N →ₗ[S] Q := { g with map_smul' := hg }
    let wv : N →ₗ[S] Q :=
      { w.toAddMonoidHom.comp v with
        map_smul' := fun r y => (congrArg w (hv r y)).trans (w.map_smul _ _) }
    have h : wv = g' := hu.hom_ext hw
    exact ⟨w, fun y => LinearMap.congr_fun h y, fun w' hw' => huniq w' fun x => hw' (u x)⟩

/-- A base change along a bijective map is bijective. -/
theorem bijective {u : M →+ N} (hu : φ.IsBaseChangeMap u) (hφ : Function.Bijective φ) :
    Function.Bijective u := by
  let e := RingEquiv.ofBijective φ hφ
  let : Module S M := Module.compHom M e.symm.toRingHom
  have hid : φ.IsBaseChangeMap (AddMonoidHom.id M) :=
    { map_smul := fun r x => congrArg (· • x) (e.symm_apply_apply r).symm
      existsUnique := fun Q _ _ v hv => by
        have hv' : ∀ (t : S) x, v (t • x) = t • v x := fun t x =>
          (hv (e.symm t) x).trans (congrArg (· • v x) (e.apply_symm_apply t))
        exact ⟨{ toFun := v, map_add' := v.map_add, map_smul' := hv' }, fun _ => rfl,
          fun w hw => LinearMap.ext hw⟩ }
  obtain ⟨f, hf⟩ := hid.exists_linearEquiv hu
  exact (funext hf : (f : M → N) = u) ▸ f.bijective

end RingHom.IsBaseChangeMap

namespace DerivedGeometry

attribute [local instance] sectionsAlgebra

section Basic

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Sections of a D-module agree when they agree near every point. -/
theorem dSections_ext_nhds {V : X.left.Opens} {m m' : DSections M V}
    (h : ∀ x ∈ V, ∃ (T : X.left.Opens) (hT : T ≤ V),
      x ∈ T ∧ restrictDSection M hT m = restrictDSection M hT m') : m = m' := by
  choose T hT hx he using h
  exact TopCat.Sheaf.eq_of_locally_eq'
    (⟨((forgetAction X).obj M).presheaf, Scheme.Modules.isSheaf _⟩ :
      TopCat.Sheaf Ab.{u} X.left.toTopCat)
    (fun x : V => T x x.2) V (fun x => homOfLE (hT x x.2))
    (fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx x hxV⟩) m m' fun x => he x x.2

/-- Conjugation by an isomorphism keeps vector fields. -/
theorem IsVectorField.transport {f : Y ⟶ X} [IsIso f.left] {T : Y.left.Opens} {U : X.left.Opens}
    (h : f.left ⁻¹ᵁ U ≤ T) {v : differentialOperatorsOn Y T} (hv : IsVectorField v) :
    IsVectorField (transportOperators f h v) := by
  intro V a b
  refine (sectionsPullback f V.1).injective ?_
  simp only [map_add, map_mul, transportOperators_apply]
  exact hv _ _ _

end Basic

/-- Operators on a chart are made of functions and coordinate derivations. -/
theorem operators_induction {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) {P : differentialOperatorsOn X U → Prop}
    (coeff : ∀ a, P (mulOn X U a)) (op : ∀ i, P ((differentialFrameOn X hU c).op i))
    (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y))
    (Q : differentialOperatorsOn X U) : P Q := by
  let Φ := differentialFrameOn X hU c
  have hone : P (Φ.opMonomial 0) := by
    rw [Φ.opMonomial_zero, ← map_one Φ.coeff, coe_differentialFrameOn_coeff]
    exact coeff 1
  have hmon : ∀ α, P (Φ.opMonomial α) := fun α => by
    induction α using Finsupp.induction with
    | zero => exact hone
    | single_add i m f _ _ hf =>
      rw [Φ.opMonomial_add]
      refine mul _ _ ?_ hf
      clear * - hone mul op
      induction m with
      | zero => rw [Finsupp.single_zero]; exact hone
      | succ m ih =>
        rw [Finsupp.single_add, Φ.opMonomial_add, Φ.opMonomial_single]
        exact mul _ _ ih (op i)
  obtain ⟨q, rfl⟩ := Φ.nf.surjective Q
  induction q using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [Φ.nf_monomial, coe_differentialFrameOn_coeff]
    exact mul _ _ (coeff a) (hmon α)
  | add q₁ q₂ h₁ h₂ => rw [map_add]; exact add _ _ h₁ h₂

namespace DModuleMap.IsUniversal

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] {p : Z ⟶ X} {s : X ⟶ Z}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {ψ : DModuleMap p M N}
  (hψ : ψ.IsUniversal) [((forgetAction X).obj M).IsQuasicoherent] (hs : s ≫ p = 𝟙 X)

/-- The restriction to the slice is a base change. -/
theorem isBaseChangeMap_sliceHom {U₀ W₀ : X.left.Opens} {V : Z.left.Opens}
    (hU₀ : IsAffineOpen U₀) (hV : IsAffineOpen V) (hW₀ : IsAffineOpen W₀)
    (hVp : V ≤ p.left ⁻¹ᵁ U₀) (hWV : W₀ ≤ s.left ⁻¹ᵁ V) :
    (s.left.appLE V W₀ hWV).hom.IsBaseChangeMap (M := Γ((forgetAction Z).obj N, V))
      (N := Γ((forgetAction X).obj M, W₀))
      ((restrictDSection M hWV).comp ((hψ.sliceHom hs).app V).hom) := by
  have hW₀U₀ : W₀ ≤ U₀ := hWV.trans (preimage_le_of_le_preimage hs hVp)
  have hv : ∀ (r : Γ(Z.left, V)) (y : Γ((forgetAction Z).obj N, V)),
      restrictDSection M hWV ((hψ.sliceHom hs).app V (functionSMul N r y)) =
        functionSMul M (s.left.appLE V W₀ hWV r)
          (restrictDSection M hWV ((hψ.sliceHom hs).app V y)) := fun r y => by
    refine (congrArg (restrictDSection M hWV) (hψ.sliceHom_functionSMul hs r y)).trans ?_
    refine (restrictDSection_operatorSMul hWV _ _).trans ?_
    exact congrArg (fun P => operatorSMul M P _) (ClassicalLanglands.restrictOperators_mulOn hWV _)
  have hl : s.left ≫ p.left = 𝟙 X.left := by rw [← Over.comp_left, hs]; rfl
  have hring : (s.left.appLE V W₀ hWV).hom.comp (p.left.appLE U₀ V hVp).hom =
      (X.left.presheaf.map (homOfLE hW₀U₀).op).hom := by
    rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    simp only [hl]
    exact congrArg CommRingCat.Hom.hom (Scheme.Modules.id_appLE (Y := X.left) hW₀U₀)
  refine RingHom.IsBaseChangeMap.of_comp (hψ.isBaseChangeMap hU₀ hV hVp) hv ?_
  rw [hring]
  have hcomp : (((restrictDSection M hWV).comp ((hψ.sliceHom hs).app V).hom :
      Γ((forgetAction Z).obj N, V) →+ Γ((forgetAction X).obj M, W₀))).comp
        ((restrictDSection N hVp).comp (ψ.app U₀)) =
      (((forgetAction X).obj M).presheaf.map (homOfLE hW₀U₀).op).hom := AddMonoidHom.ext fun m =>
    (congrArg (restrictDSection M hWV) (hψ.sliceHom_app hs hVp m)).trans
      (restrictDSection_restrictDSection _ _ _)
  exact hcomp ▸ ((forgetAction X).obj M).isBaseChangeMap_res hU₀ hW₀ hW₀U₀

end DModuleMap.IsUniversal

end DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] {a p : Z ⟶ X} {s : X ⟶ Z} (e : X ≅ X)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (φ : DModuleMap a M N)
  {ψ : DModuleMap p M N} (hψ : ψ.IsUniversal) [((forgetAction X).obj M).IsQuasicoherent]
  (hs : s ≫ p = 𝟙 X) (he : s ≫ a = e.hom)

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
include he in
theorem preimage_eq_of_comp_eq (U : X.left.Opens) :
    e.hom.left ⁻¹ᵁ U = s.left ⁻¹ᵁ (a.left ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, he]

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] in
include he in
/-- Pulling back along the automorphism is pulling back along the map and the slice. -/
theorem restrictSections_app_app {U : X.left.Opens} {V : Z.left.Opens}
    (hV : V ≤ a.left ⁻¹ᵁ U) (h : s.left ⁻¹ᵁ V ≤ e.hom.left ⁻¹ᵁ U) (b : Γ(X.left, U)) :
    s.left.app V (restrictSections Z hV (a.left.app U b)) =
      restrictSections X h (sectionsPullback e.hom U b) := by
  change (a.left.app U ≫ Z.left.presheaf.map (homOfLE hV).op ≫ s.left.app V) b =
    (e.hom.left.app U ≫ X.left.presheaf.map (homOfLE h).op) b
  rw [← Category.assoc]
  change (a.left.appLE U V hV ≫ s.left.app V) b = (e.hom.left.appLE U (s.left ⁻¹ᵁ V) h) b
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have hl : s.left ≫ a.left = e.hom.left := by rw [← Over.comp_left, he]
  simp only [hl]

omit [CharZero k] [Smooth X.hom] [((forgetAction X).obj M).IsQuasicoherent] in
/-- The function zero acts as zero. -/
private theorem zero_functionSMul {U : X.left.Opens} (m : DSections M U) :
    functionSMul M (0 : Γ(X.left, U)) m = 0 :=
  zero_smul Γ(X.left, U) (A := Γ((forgetAction X).obj M, U)) m

omit [CharZero k] [Smooth X.hom] [((forgetAction X).obj M).IsQuasicoherent] in
/-- The function one acts as the identity. -/
private theorem one_functionSMul {U : X.left.Opens} (m : DSections M U) :
    functionSMul M (1 : Γ(X.left, U)) m = m :=
  one_smul Γ(X.left, U) (α := Γ((forgetAction X).obj M, U)) m

/-- A map of algebras is additive, with variables in place of the algebras of operators. -/
private theorem algHom_add {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (x y : A) : f (x + y) = f x + f y :=
  map_add f x y

/-- A map of algebras is multiplicative, with variables in place of the algebras of operators. -/
private theorem algHom_mul {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (x y : A) : f (x * y) = f x * f y :=
  map_mul f x y

/-- The comparison of a module with its translate, on sections. -/
def translationApp (U : X.left.Opens) : DSections M U →+ DSections M (e.hom.left ⁻¹ᵁ U) :=
  (restrictDSection M (preimage_eq_of_comp_eq e he U).le).comp
    (((hψ.sliceHom hs).app (a.left ⁻¹ᵁ U)).hom.comp (φ.app U))

theorem translationApp_restrict {U U' : X.left.Opens} (h : U' ≤ U) (m : DSections M U) :
    translationApp e φ hψ hs he U' (restrictDSection M h m) =
      restrictDSection M (e.hom.left.preimage_mono h) (translationApp e φ hψ hs he U m) := by
  change restrictDSection M _ ((hψ.sliceHom hs).app _ (φ.app U' (restrictDSection M h m))) =
    restrictDSection M _ (restrictDSection M _ ((hψ.sliceHom hs).app _ (φ.app U m)))
  rw [φ.app_restrict, hψ.sliceHom_restrict hs]
  exact (restrictDSection_restrictDSection _ _ _).trans
    (restrictDSection_restrictDSection _ _ _).symm

/-- The comparison near a point, computed in any open over the given one. -/
theorem restrictDSection_translationApp {U : X.left.Opens} {V : Z.left.Opens}
    (hV : V ≤ a.left ⁻¹ᵁ U) (h : s.left ⁻¹ᵁ V ≤ e.hom.left ⁻¹ᵁ U) (m : DSections M U) :
    restrictDSection M h (translationApp e φ hψ hs he U m) =
      (hψ.sliceHom hs).app V (restrictDSection N hV (φ.app U m)) := by
  change restrictDSection M h
    (restrictDSection M _ ((hψ.sliceHom hs).app _ (φ.app U m))) = _
  rw [hψ.sliceHom_restrict hs]
  exact restrictDSection_restrictDSection _ _ _

/-- The comparison is semilinear. -/
theorem translationApp_functionSMul {U : X.left.Opens} (b : Γ(X.left, U)) (m : DSections M U) :
    translationApp e φ hψ hs he U (functionSMul M b m) =
      functionSMul M (sectionsPullback e.hom U b) (translationApp e φ hψ hs he U m) := by
  have h := preimage_eq_of_comp_eq e he U
  refine (congrArg (fun y => restrictDSection M h.le ((hψ.sliceHom hs).app _ y))
    (φ.app_smul U b m)).trans ?_
  refine (congrArg (restrictDSection M h.le) (hψ.sliceHom_functionSMul hs _ _)).trans ?_
  refine (restrictDSection_operatorSMul h.le _ _).trans (congrArg₂ (operatorSMul M) ?_ rfl)
  refine (restrictOperators_mulOn h.le _).trans (congrArg (mulOn X _) ?_)
  have h' := restrictSections_app_app e he (le_refl (a.left ⁻¹ᵁ U)) h.ge b
  rw [restrictSections_self] at h'
  rw [h', restrictSections_restrictSections, restrictSections_self]

/-- The comparison intertwines a coordinate derivation with its conjugate. -/
theorem translationApp_op [IsClosedImmersion s.left] {U : X.left.Opens} (hU : IsAffineOpen U)
    {d : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin d)) (j : Fin d) (m : DSections M U) :
    translationApp e φ hψ hs he U (operatorSMul M ((differentialFrameOn X hU c).op j) m) =
      operatorSMul M (transportOperators e.inv (inv_preimage_hom_preimage e U).le
        ((differentialFrameOn X hU c).op j)) (translationApp e φ hψ hs he U m) := by
  classical
  let D (i : Fin d) : differentialOperatorsOn X U := (differentialFrameOn X hU c).op i
  refine dSections_ext_nhds fun x hx => ?_
  obtain ⟨U₀, hxU₀, hU₀, d₀, ⟨c₀⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  obtain ⟨W, hsW, hW, n, ⟨cW⟩⟩ := exists_isAffineOpen_coordinateSystem Z (s.left x)
  have hx₀ : s.left x ∈ p.left ⁻¹ᵁ U₀ := by
    change p.left (s.left x) ∈ U₀
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hs]
    exact hxU₀
  have hxa : s.left x ∈ a.left ⁻¹ᵁ U := (preimage_eq_of_comp_eq e he U).le hx
  obtain ⟨g, hg, hxg⟩ := hW.exists_basicOpen_le
    (V := W ⊓ (a.left ⁻¹ᵁ U ⊓ p.left ⁻¹ᵁ U₀)) ⟨s.left x, hsW, hxa, hx₀⟩ hsW
  let V := Z.left.basicOpen g
  have hVa : V ≤ a.left ⁻¹ᵁ U := hg.trans (inf_le_right.trans inf_le_left)
  have hVp : V ≤ p.left ⁻¹ᵁ U₀ := hg.trans (inf_le_right.trans inf_le_right)
  have h' : s.left ⁻¹ᵁ V ≤ e.hom.left ⁻¹ᵁ U :=
    (s.left.preimage_mono hVa).trans (preimage_eq_of_comp_eq e he U).ge
  refine ⟨s.left ⁻¹ᵁ V, h', hxg, ?_⟩
  let w := restrictOperators X h'
    (transportOperators e.inv (inv_preimage_hom_preimage e U).le (D j))
  have hw : IsVectorField w :=
    ((isVectorField_restrictOperators_op hU c le_rfl j).transport _).restrict h'
  have hwc : ∀ i, w.1 ⟨_, le_rfl⟩ (restrictSections X h' (sectionsPullback e.hom U (c.coord i))) =
      if j = i then 1 else 0 := fun i => by
    refine (((transportOperators e.inv (inv_preimage_hom_preimage e U).le (D j)).2.1 ⟨_, le_rfl⟩
      ⟨_, h'⟩ h' _).symm).trans ?_
    rw [transportOperators_sectionsPullback e.inv_hom_id (inv_preimage_hom_preimage e U).le (D j) U
      le_rfl le_rfl]
    change restrictSections X h' (sectionsPullback e.hom U
      (((differentialFrameOn X hU c).op j).1 ⟨U, le_rfl⟩ (c.coord i))) = _
    rw [differentialFrameOn_op_apply, CoordinateSystem.deriv_coord, apply_ite (sectionsPullback
      e.hom U), apply_ite (restrictSections X h'), map_one, map_one, map_zero, map_zero]
  obtain ⟨v, hv, hvw⟩ := DModuleMap.IsUniversal.exists_vectorField_lift
    (hW.basicOpen g) (basicOpenCoordinates Z hW g cW) hw
  rw [restrictDSection_translationApp e φ hψ hs he hVa h', restrictDSection_operatorSMul,
    restrictDSection_translationApp e φ hψ hs he hVa h']
  refine Eq.trans ?_ (hψ.sliceHom_vectorField hs hU₀ c₀ (hW.basicOpen g) hVp hv hw hvw _)
  have hrep : RepresentsDerivative M U m c.coord fun i => operatorSMul M (D i) m := by
    intro U' hU' v' hv'
    refine (congrArg (fun P => operatorSMul M P (restrictDSection M hU' m))
      (vectorField_eq_sum hU c hU' hv')).trans ?_
    refine (sum_operatorSMul _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    refine (mul_operatorSMul _ _ _).trans ?_
    exact congrArg (functionSMul M _) (restrictDSection_operatorSMul hU' (D l) m).symm
  let R : DSections N V →+ DSections M (s.left ⁻¹ᵁ V) := ((hψ.sliceHom hs).app V).hom
  refine ((congrArg R (φ.app_derivative U m _ _ hrep V hVa v hv)).trans
    ((map_sum R _ _).trans ?_)).symm
  refine (Finset.sum_congr rfl fun i _ => hψ.sliceHom_functionSMul hs _ _).trans ?_
  refine
    (Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j) h)).trans ?_
  · rw [hvw, restrictSections_app_app e he hVa h', hwc, if_neg (Ne.symm hij)]
    exact zero_functionSMul _
  · rw [hvw, restrictSections_app_app e he hVa h', hwc, if_pos rfl]
    exact one_functionSMul _

/-- The comparison intertwines an operator with its conjugate. -/
theorem translationApp_operatorSMul [IsClosedImmersion s.left] {U : X.left.Opens}
    (P : differentialOperatorsOn X U) (m : DSections M U) :
    translationApp e φ hψ hs he U (operatorSMul M P m) =
      operatorSMul M (transportOperators e.inv (inv_preimage_hom_preimage e U).le P)
        (translationApp e φ hψ hs he U m) := by
  refine dSections_ext_nhds fun x hx => ?_
  obtain ⟨U₂, hxU₂, hU₂, d, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X (e.hom.left x)
  obtain ⟨g, hg, hxg⟩ := hU₂.exists_basicOpen_le (V := U₂ ⊓ U) ⟨e.hom.left x, hxU₂, hx⟩ hxU₂
  let U₁ := X.left.basicOpen g
  have h : U₁ ≤ U := hg.trans inf_le_right
  refine ⟨e.hom.left ⁻¹ᵁ U₁, e.hom.left.preimage_mono h, hxg, ?_⟩
  rw [← translationApp_restrict e φ hψ hs he h, restrictDSection_operatorSMul,
    restrictDSection_operatorSMul, ← translationApp_restrict e φ hψ hs he h]
  have key : ∀ Q : differentialOperatorsOn X U₁, ∀ m₁ : DSections M U₁,
      translationApp e φ hψ hs he U₁ (operatorSMul M Q m₁) =
        operatorSMul M (transportOperators e.inv (inv_preimage_hom_preimage e U₁).le Q)
          (translationApp e φ hψ hs he U₁ m₁) := by
    refine operators_induction (hU₂.basicOpen g) (basicOpenCoordinates X hU₂ g c)
      (fun a m₁ => ?_) (fun i m₁ => translationApp_op e φ hψ hs he (hU₂.basicOpen g) _ i m₁)
      (fun P₁ P₂ h₁ h₂ m₁ => ?_) fun P₁ P₂ h₁ h₂ m₁ => ?_
    · rw [Semipurity.transportOperators_mulOn]
      exact translationApp_functionSMul e φ hψ hs he a m₁
    · refine ((congrArg (translationApp e φ hψ hs he U₁) (add_operatorSMul P₁ P₂ m₁)).trans
        (map_add _ _ _)).trans ((congrArg₂ (· + ·) (h₁ m₁) (h₂ m₁)).trans ?_)
      exact (add_operatorSMul _ _ _).symm.trans
        (congrArg (fun Q => operatorSMul M Q _) (algHom_add _ P₁ P₂).symm)
    · refine ((congrArg (translationApp e φ hψ hs he U₁) (mul_operatorSMul P₁ P₂ m₁)).trans
        (h₁ _)).trans ((congrArg (operatorSMul M _) (h₂ m₁)).trans ?_)
      exact (mul_operatorSMul _ _ _).symm.trans
        (congrArg (fun Q => operatorSMul M Q _) (algHom_mul _ P₁ P₂).symm)
  exact key _ _

/-- Near every point the comparison is bijective. -/
theorem exists_bijective_translationApp (hφ : φ.IsUniversal) {U : X.left.Opens} {x : X.left}
    (hx : x ∈ U) : ∃ U' : X.left.Opens, U' ≤ U ∧ x ∈ U' ∧
      Function.Bijective (translationApp e φ hψ hs he U') := by
  have hx₁ : e.hom.left (e.inv.left x) = x := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e.inv_hom_id]
    rfl
  obtain ⟨U₁, hU₁, hxU₁, hU₁U⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨U₀, hU₀, hxU₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := e.inv.left x) trivial
  have ha : s.left (e.inv.left x) ∈ a.left ⁻¹ᵁ U₁ := by
    refine (preimage_eq_of_comp_eq e he U₁).le ?_
    change e.hom.left (e.inv.left x) ∈ U₁
    rwa [hx₁]
  have hp : s.left (e.inv.left x) ∈ p.left ⁻¹ᵁ U₀ := by
    change p.left (s.left (e.inv.left x)) ∈ U₀
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hs]
    exact hxU₀
  obtain ⟨V, hV, hxV, hVle⟩ :=
    exists_isAffineOpen_mem_and_subset (U := a.left ⁻¹ᵁ U₁ ⊓ p.left ⁻¹ᵁ U₀) ⟨ha, hp⟩
  have hVa : V ≤ a.left ⁻¹ᵁ U₁ := fun y hy => (hVle hy).1
  have hVp : V ≤ p.left ⁻¹ᵁ U₀ := fun y hy => (hVle hy).2
  obtain ⟨U', hU', hxU', hU'le⟩ :=
    exists_isAffineOpen_mem_and_subset (U := U₁ ⊓ e.inv.left ⁻¹ᵁ (s.left ⁻¹ᵁ V)) ⟨hxU₁, hxV⟩
  have hU'₁ : U' ≤ U₁ := fun y hy => (hU'le hy).1
  refine ⟨U', fun y hy => hU₁U (hU'₁ hy), hxU', ?_⟩
  let W₀ := e.hom.left ⁻¹ᵁ U'
  have hW₀ : IsAffineOpen W₀ := hU'.preimage_of_isIso e.hom.left
  have hWV : W₀ ≤ s.left ⁻¹ᵁ V :=
    (e.hom.left.preimage_mono fun y hy => (hU'le hy).2).trans
      (inv_preimage_hom_preimage e.symm _).le
  have hv' := hψ.isBaseChangeMap_sliceHom hs hU₀ hV hW₀ hVp hWV
  have hcomp' : (translationApp e φ hψ hs he U').comp (restrictDSection M hU'₁) =
      ((restrictDSection M hWV).comp ((hψ.sliceHom hs).app V).hom).comp
        ((restrictDSection N hVa).comp (φ.app U₁)) := AddMonoidHom.ext fun m => by
    have h : s.left ⁻¹ᵁ V ≤ e.hom.left ⁻¹ᵁ U₁ :=
      (s.left.preimage_mono hVa).trans (preimage_eq_of_comp_eq e he U₁).ge
    refine (translationApp_restrict e φ hψ hs he hU'₁ m).trans ?_
    refine (restrictDSection_restrictDSection h hWV _).symm.trans ?_
    exact congrArg (restrictDSection M hWV) (restrictDSection_translationApp e φ hψ hs he hVa h m)
  have hring' : (e.hom.left.app U').hom.comp (X.left.presheaf.map (homOfLE hU'₁).op).hom =
      (s.left.appLE V W₀ hWV).hom.comp (a.left.appLE U₁ V hVa).hom := by
    have hl' : s.left ≫ a.left = e.hom.left := by rw [← Over.comp_left, he]
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE,
      e.hom.left.app_eq_appLE, Scheme.Hom.map_appLE]
    simp only [hl']
    rfl
  refine (RingHom.IsBaseChangeMap.of_comp (M := Γ((forgetAction X).obj M, U₁))
    (N := Γ((forgetAction X).obj M, U')) (P := Γ((forgetAction X).obj M, W₀))
    (φ := (X.left.presheaf.map (homOfLE hU'₁).op).hom) (ψ := (e.hom.left.app U').hom)
    (v := translationApp e φ hψ hs he U')
    (((forgetAction X).obj M).isBaseChangeMap_res hU₁ hU' hU'₁)
    (translationApp_functionSMul e φ hψ hs he) ?_).bijective
      (ConcreteCategory.bijective_of_isIso (e.hom.left.app U'))
  rw [hring']
  have h₁ := (hφ.isBaseChangeMap hU₁ hV hVa).comp hv'
  exact hcomp'.symm ▸ h₁

/-- The comparison is bijective. -/
theorem bijective_translationApp (hφ : φ.IsUniversal) (U : X.left.Opens) :
    Function.Bijective (translationApp e φ hψ hs he U) := by
  have hinj : ∀ V : X.left.Opens, Function.Injective (translationApp e φ hψ hs he V) :=
    fun V m m' h => dSections_ext_nhds fun x hx => by
      obtain ⟨V', hV', hxV', hb⟩ := exists_bijective_translationApp e φ hψ hs he hφ hx
      refine ⟨V', hV', hxV', hb.1 ?_⟩
      rw [translationApp_restrict, translationApp_restrict, h]
  refine ⟨hinj U, fun n => ?_⟩
  choose V hV hxV hb using fun x : U =>
    exists_bijective_translationApp e φ hψ hs he hφ x.2
  choose m hm using fun x : U => (hb x).2 (restrictDSection M (e.hom.left.preimage_mono (hV x)) n)
  let F : TopCat.Sheaf Ab.{u} X.left.toTopCat :=
    ⟨((forgetAction X).obj M).presheaf, Scheme.Modules.isSheaf _⟩
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' V U (fun x => homOfLE (hV x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV _⟩) m fun i j => hinj _ <| by
      change translationApp e φ hψ hs he _ (restrictDSection M inf_le_left (m i)) =
        translationApp e φ hψ hs he _ (restrictDSection M inf_le_right (m j))
      rw [translationApp_restrict, translationApp_restrict, hm, hm]
      exact (restrictDSection_restrictDSection _ _ _).trans
        (restrictDSection_restrictDSection _ _ _).symm
  refine ⟨t, dSections_ext_nhds fun x hx => ?_⟩
  have hxU : e.hom.left x ∈ U := hx
  refine ⟨e.hom.left ⁻¹ᵁ V ⟨_, hxU⟩, e.hom.left.preimage_mono (hV _), hxV ⟨_, hxU⟩, ?_⟩
  exact (translationApp_restrict e φ hψ hs he (hV ⟨_, hxU⟩) t).symm.trans
    ((congrArg (translationApp e φ hψ hs he _) (ht ⟨_, hxU⟩)).trans (hm ⟨_, hxU⟩))

include hs he in
/-- A module invariant along `a` and `p` is fixed by pushing forward along the automorphism
`s ≫ a`, for a section `s` of `p`. -/
theorem nonempty_iso_transportModules_of_isInvariantAlong [IsClosedImmersion s.left]
    (hM : IsInvariantAlong a p M) : Nonempty (M ≅ (transportModules e).obj M) := by
  obtain ⟨N', φ', ψ', hφ', hψ'⟩ := hM
  let T (U : X.left.Opens) := AddEquiv.ofBijective (translationApp e φ' hψ' hs he U)
    (bijective_translationApp e φ' hψ' hs he hφ' U)
  refine ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (T U.unop).toAddMonoidHom
          naturality := fun U V i => by
            ext m
            exact translationApp_restrict e φ' hψ' hs he i.unop.le m }
        fun U P m => translationApp_operatorSMul e φ' hψ' hs he P m
      inv := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (T U.unop).symm.toAddMonoidHom
          naturality := fun U V i => by
            ext m
            refine (T V.unop).injective ?_
            refine ((T V.unop).apply_symm_apply _).trans ?_
            exact ((translationApp_restrict e φ' hψ' hs he i.unop.le _).trans
              (congrArg (restrictDSection M _) ((T U.unop).apply_symm_apply m))).symm }
        fun U P m => by
          refine (T U.unop).injective ?_
          refine ((T U.unop).apply_symm_apply _).trans ?_
          exact ((translationApp_operatorSMul e φ' hψ' hs he P _).trans
            (congrArg (operatorSMul M _) ((T U.unop).apply_symm_apply m))).symm
      hom_inv_id := by ext U m; exact (T U.unop).symm_apply_apply m
      inv_hom_id := by ext U m; exact (T U.unop).apply_symm_apply m }⟩

end ClassicalLanglands
