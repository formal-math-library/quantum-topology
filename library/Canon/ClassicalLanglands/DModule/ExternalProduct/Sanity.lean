import Canon.ClassicalLanglands.DModule.ExternalProduct
import Canon.Lemmas.ClassicalLanglands.DModule.HorizontalSection
import Canon.DerivedGeometry.DModulePullback.Sanity
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TwoPoints
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Associator
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Pairings

/-!
# Tests of external products of D-modules

Multiplication is a pairing `O × O → O` over the identities, it is universal on a smooth scheme in
characteristic zero, and the pairing out of the zero module into a non-zero one is not. The target
of a universal pairing is determined up to one isomorphism.

On smooth schemes in characteristic zero pairings are the maps of D-modules out of `p^*M ⊗ q^*N`,
which is universal, and every pairing obeys the Leibniz rule for all vector fields that extend
vector fields of the two factors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry TopologicalSpace

namespace ClassicalLanglands.ExternalProductTests

universe u

attribute [local instance] sectionsAlgebra

section General

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

theorem functionSMul_eq {U : X.left.Opens} (a b : Γ(X.left, U)) :
    functionSMul (structureModule X) a b = a * b :=
  congrArg (· * b) (restrictSections_self X U a)

theorem operatorSMul_eq {U : X.left.Opens} (v : differentialOperatorsOn X U) (b : Γ(X.left, U)) :
    operatorSMul (structureModule X) v b = v.1 ⟨U, le_rfl⟩ b :=
  rfl

/-- Multiplication of functions on two opens, on their intersection. -/
def mulRestrict (U V : X.left.Opens) : Γ(X.left, U) →+ Γ(X.left, V) →+ Γ(X.left, U ⊓ V) :=
  (AddMonoidHom.mul.comp
    (restrictSections X (inf_le_left : U ⊓ V ≤ U)).toRingHom.toAddMonoidHom).compl₂
      (restrictSections X (inf_le_right : U ⊓ V ≤ V)).toRingHom.toAddMonoidHom

theorem mulRestrict_apply (U V : X.left.Opens) (a : Γ(X.left, U)) (b : Γ(X.left, V)) :
    mulRestrict X U V a b = restrictSections X (inf_le_left : U ⊓ V ≤ U) a *
      restrictSections X (inf_le_right : U ⊓ V ≤ V) b :=
  rfl

/-- Multiplication of functions, as a pairing of `O` and `O` over the identities. -/
def mulPairing : DModulePairing (𝟙 X) (𝟙 X) (structureModule X) (structureModule X) (structureModule X) where
  app := mulRestrict X
  app_restrict {U U' V V'} h h' (a : Γ(X.left, U)) (b : Γ(X.left, V)) := by
    change mulRestrict X U' V' (restrictSections X h a) (restrictSections X h' b) =
      restrictSections X (inf_le_inf h h') (mulRestrict X U V a b)
    simp only [mulRestrict_apply, map_mul, restrictSections_restrictSections]
  app_smul_left U V (c : Γ(X.left, U)) (m : Γ(X.left, U)) (n : Γ(X.left, V)) := by
    refine Eq.trans ?_ (functionSMul_eq X _ _).symm
    refine (congrArg (fun z => mulRestrict X U V z n) (functionSMul_eq X c m)).trans ?_
    simp only [mulRestrict_apply, map_mul, mul_assoc]
    rfl
  app_smul_right U V (c : Γ(X.left, V)) (m : Γ(X.left, U)) (n : Γ(X.left, V)) := by
    refine Eq.trans ?_ (functionSMul_eq X _ _).symm
    refine (congrArg (fun z => mulRestrict X U V m z) (functionSMul_eq X c n)).trans ?_
    simp only [mulRestrict_apply, map_mul, mul_left_comm (restrictSections X _ m)]
    rfl
  app_derivative U V (m : Γ(X.left, U)) (n : Γ(X.left, V)) {r s} (a : Fin r → Γ(X.left, U))
      (m' : Fin r → Γ(X.left, U)) (b : Fin s → Γ(X.left, V)) (n' : Fin s → Γ(X.left, V)) hm hn := by
    intro W (hW : W ≤ U ⊓ V) v hv
    have e₁ : v.1 ⟨W, le_rfl⟩ (restrictSections X (hW.trans inf_le_left) m) =
        ∑ i, v.1 ⟨W, le_rfl⟩ (restrictSections X (hW.trans inf_le_left) (a i)) *
          restrictSections X (hW.trans inf_le_left) (m' i) :=
      (hm W (hW.trans inf_le_left) v hv).trans
        (Finset.sum_congr rfl fun i _ => functionSMul_eq X _ _)
    have e₂ : v.1 ⟨W, le_rfl⟩ (restrictSections X (hW.trans inf_le_right) n) =
        ∑ j, v.1 ⟨W, le_rfl⟩ (restrictSections X (hW.trans inf_le_right) (b j)) *
          restrictSections X (hW.trans inf_le_right) (n' j) :=
      (hn W (hW.trans inf_le_right) v hv).trans
        (Finset.sum_congr rfl fun j _ => functionSMul_eq X _ _)
    change v.1 ⟨W, le_rfl⟩ (restrictSections X hW (mulRestrict X U V m n)) = _
    rw [mulRestrict_apply, map_mul, restrictSections_restrictSections,
      restrictSections_restrictSections, hv ⟨W, le_rfl⟩]
    refine Eq.trans ?_ (Fin.sum_univ_add _).symm
    rw [e₁, e₂, Finset.mul_sum, Finset.mul_sum, add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_)
    · rw [Fin.append_left, Fin.append_left]
      refine Eq.trans ?_ (functionSMul_eq X _ _).symm
      change _ = v.1 ⟨W, le_rfl⟩ (restrictSections X hW (restrictSections X inf_le_left (a i))) *
        restrictSections X hW (mulRestrict X U V (m' i) n)
      rw [mulRestrict_apply, map_mul, restrictSections_restrictSections,
        restrictSections_restrictSections, restrictSections_restrictSections]
      ring
    · rw [Fin.append_right, Fin.append_right]
      refine Eq.trans ?_ (functionSMul_eq X _ _).symm
      change _ = v.1 ⟨W, le_rfl⟩ (restrictSections X hW (restrictSections X inf_le_right (b j))) *
        restrictSections X hW (mulRestrict X U V m (n' j))
      rw [mulRestrict_apply, map_mul, restrictSections_restrictSections,
        restrictSections_restrictSections, restrictSections_restrictSections]
      ring

/-- Multiplication of functions is a pairing. -/
theorem exists_pairing_mul :
    ∃ φ : DModulePairing (𝟙 X) (𝟙 X) (structureModule X) (structureModule X) (structureModule X),
      ∀ (U V : X.left.Opens) (a : Γ(X.left, U)) (b : Γ(X.left, V)),
        φ.app U V a b = restrictSections X (inf_le_left : U ⊓ V ≤ U) a *
          restrictSections X (inf_le_right : U ⊓ V ≤ V) b :=
  ⟨mulPairing X, fun _ _ _ _ => rfl⟩

/-- The pairing of a zero module with `O` into `O` is not universal, unless `O` is zero. -/
theorem not_isExternalProduct_of_isZero
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : Limits.IsZero M)
    (hX : (𝟙 (structureModule X)) ≠ 0) (φ : DModulePairing (𝟙 X) (𝟙 X) M (structureModule X) (structureModule X)) : ¬ φ.IsExternalProduct := by
  intro h
  have hm : ∀ (U V : X.left.Opens) (m : DSections M U) (n : DSections (structureModule X) V),
      φ.app U V m n = 0 := fun U V m n => by
    have h0 : m = 0 := congrArg (fun f : M ⟶ M => (f.val.app (op U)).hom m) (hM.eq_of_src (𝟙 M) 0)
    rw [h0, map_zero]
    rfl
  refine hX ((h (structureModule X) φ).unique (fun U V m n => rfl) fun U V m n => ?_)
  rw [hm]
  exact map_zero _

end General

/-- The targets of two universal pairings are isomorphic by exactly one isomorphism that carries
one pairing to the other. -/
theorem existsUnique_iso_of_isExternalProduct {k : Type u} [CommRing k]
    {X Y Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {E E' : SheafOfModules.{u} (differentialOperatorSheaf Z)} {φ : DModulePairing p q M N E}
    {φ' : DModulePairing p q M N E'} (h : φ.IsExternalProduct) (h' : φ'.IsExternalProduct) :
    ∃! e : E ≅ E', ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
      (e.hom.val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))).hom (φ.app U V m n) =
        φ'.app U V m n := by
  obtain ⟨g, hg, hu⟩ := h E' φ'
  obtain ⟨g', hg', -⟩ := h' E φ
  refine ⟨⟨g, g', (h E φ).unique (fun U V m n => ?_) fun _ _ _ _ => rfl,
    (h' E' φ').unique (fun U V m n => ?_) fun _ _ _ _ => rfl⟩, hg, fun e he => Iso.ext (hu _ he)⟩
  · exact (congrArg (g'.val.app _) (hg U V m n)).trans (hg' U V m n)
  · exact (congrArg (g.val.app _) (hg' U V m n)).trans (hg U V m n)

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- On a smooth scheme multiplication exhibits `O` as `O ⊗ O`. -/
theorem isExternalProduct_mulPairing : (mulPairing X).IsExternalProduct := by
  intro E ψ
  let t : (⊤ : X.left.Opens) ≤ (⊤ : X.left.Opens) ⊓ ⊤ := le_inf le_rfl le_rfl
  let n : sectionsModule X E ⊤ :=
    restrictModule X E t (ψ.app ⊤ ⊤ (1 : Γ(X.left, ⊤)) (1 : Γ(X.left, ⊤)))
  have h1 : RepresentsDerivative (structureModule X) ⊤ (1 : Γ(X.left, ⊤))
      (Fin.elim0 : Fin 0 → Γ(X.left, ⊤)) Fin.elim0 := by
    intro W hW w hw
    rw [Fin.sum_univ_zero]
    show w.1 ⟨W, le_rfl⟩ (restrictSections X hW (1 : Γ(X.left, ⊤))) = (0 : Γ(X.left, W))
    rw [map_one]
    have h := hw ⟨W, le_rfl⟩ 1 1
    simpa using h
  have hn : IsHorizontalSection E n := fun U θ => by
    refine (congrArg (θ.1 • ·) (restrictModule_trans t le_top _)).trans ?_
    exact ((ψ.app_derivative ⊤ ⊤ _ _ _ _ _ _ h1 h1) U (le_inf le_top le_top) θ.1 θ.2).trans
      (Fin.sum_univ_zero _)
  have hval : ∀ (U V : X.left.Opens) (a : Γ(X.left, U)) (b : Γ(X.left, V)),
      ψ.app U V a b =
        mulOn X (U ⊓ V) (restrictSections X inf_le_left a * restrictSections X inf_le_right b) •
          restrictModule X E (le_top : U ⊓ V ≤ ⊤) n := by
    intro U V a b
    have ha : functionSMul (structureModule X) a
        (restrictDSection (structureModule X) (le_top : U ≤ ⊤) (1 : Γ(X.left, ⊤))) = a := by
      show restrictSections X le_rfl a * restrictSections X le_top (1 : Γ(X.left, ⊤)) = a
      rw [map_one, mul_one, restrictSections_self]
    have hb : functionSMul (structureModule X) b
        (restrictDSection (structureModule X) (le_top : V ≤ ⊤) (1 : Γ(X.left, ⊤))) = b := by
      show restrictSections X le_rfl b * restrictSections X le_top (1 : Γ(X.left, ⊤)) = b
      rw [map_one, mul_one, restrictSections_self]
    refine (congrArg₂ (fun x y => ψ.app U V x y) ha hb).symm.trans ?_
    refine (ψ.app_smul_left U V a _ _).trans ((congrArg _ (ψ.app_smul_right U V b _ _)).trans ?_)
    refine (congrArg (fun z => functionSMul E _ (functionSMul E _ z))
      (ψ.app_restrict le_top le_top _ _)).trans ?_
    rw [map_mul]
    exact (SemigroupAction.mul_smul (α := (differentialOperatorSheaf X).obj.obj (op (U ⊓ V)))
      (β := E.val.obj (op (U ⊓ V))) _ _ _).symm.trans
        (congrArg (_ • ·) (restrictModule_trans t le_top _).symm)
  refine ⟨horizontalHom hn, fun U V a b => (hval U V a b).symm, fun g hg => ?_⟩
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun (a : Γ(X.left, U.unop)) => ?_)
  have hz : (mulPairing X).app U.unop U.unop a (1 : Γ(X.left, U.unop)) =
      restrictSections X inf_le_left a := by
    change restrictSections X _ a * restrictSections X _ (1 : Γ(X.left, U.unop)) = _
    rw [map_one, mul_one]
    rfl
  have e₁ := hg U.unop U.unop a (1 : Γ(X.left, U.unop))
  have e₂ : ((horizontalHom hn).val.app (op (U.unop ⊓ U.unop))).hom
      ((mulPairing X).app U.unop U.unop a (1 : Γ(X.left, U.unop))) =
      ψ.app U.unop U.unop a (1 : Γ(X.left, U.unop)) := (hval _ _ _ _).symm
  rw [hz] at e₁ e₂
  have e := e₁.trans e₂.symm
  have hu : (U.unop ⊓ U.unop : X.left.Opens) = U.unop := inf_idem _
  have back : ∀ f : (structureModule X) ⟶ E, (f.val.app U).hom a = restrictModule X E hu.ge
      ((f.val.app (op (U.unop ⊓ U.unop))).hom (restrictSections X inf_le_left a)) := fun f => by
    refine Eq.trans ?_ (PresheafOfModules.naturality_apply f.val (homOfLE hu.ge).op
      (restrictSections X inf_le_left a : Γ(X.left, U.unop ⊓ U.unop)))
    refine congrArg (f.val.app U).hom ?_
    exact ((restrictSections_restrictSections X inf_le_left hu.ge a).trans
      (restrictSections_self X U.unop a)).symm
  exact (back g).trans ((congrArg _ e).trans (back _).symm)

/-- The zero pairing of zero modules into the line at one of two points is not universal: two maps
out of the line compose to it. -/
theorem not_isExternalProduct_skyscraper : ∀ (k : Type) [Field k]
    (φ : DModulePairing (𝟙 (TwoPoints.space k)) (𝟙 (TwoPoints.space k))
      (TwoPoints.zeroModule k) (TwoPoints.zeroModule k) (TwoPoints.skyscraper k)),
    ¬ φ.IsExternalProduct := by
  intro k _ φ h
  have hm : ∀ (U V : (TwoPoints.space k).left.Opens) (m : DSections (TwoPoints.zeroModule k) U)
      (n : DSections (TwoPoints.zeroModule k) V), φ.app U V m n = 0 := fun U V m n => by
    have := TwoPoints.subsingleton_zeroModule k U
    rw [Subsingleton.elim m 0, map_zero]
    rfl
  have h0 : 𝟙 (TwoPoints.skyscraper k) = 0 := (h _ φ).unique (fun _ _ _ _ => rfl)
    fun U V m n => by
      rw [hm]
      exact map_zero _
  obtain ⟨m, hne⟩ := TwoPoints.exists_ne_zero (k := k)
  exact hne (congrArg (fun f : TwoPoints.skyscraper k ⟶ TwoPoints.skyscraper k =>
    (f.val.app _).hom m) h0)

section AffineLine

open DifferentialOperatorSheafTests DModulePullbackTests

/-- No pairing `O × O → O` on the affine line sends `(1, 1)` to the coordinate: the Leibniz rule
makes the value at `(1, 1)` horizontal. -/
theorem no_pairing_one_to_coordinate : ∀ (k : Type) [Field k]
    (φ : DModulePairing (𝟙 (specOver k (Polynomial k))) (𝟙 (specOver k (Polynomial k)))
      (structureModule (specOver k (Polynomial k))) (structureModule (specOver k (Polynomial k)))
      (structureModule (specOver k (Polynomial k)))),
    φ.app ⊤ ⊤ (1 : Γ((specOver k (Polynomial k)).left, ⊤))
        (1 : Γ((specOver k (Polynomial k)).left, ⊤)) ≠
      restrictSections (specOver k (Polynomial k)) le_top
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X) := by
  intro k _ φ h
  have hd : IsVectorField
      (derivationOperator (k := k) (A := Polynomial k) Polynomial.derivative') :=
    fun V a b => germ_injective fun x => localDerivation_mul _ (germ a x) (germ b x)
  have h1 : RepresentsDerivative (structureModule (specOver k (Polynomial k))) ⊤
      (1 : Γ((specOver k (Polynomial k)).left, ⊤))
      (Fin.elim0 : Fin 0 → Γ((specOver k (Polynomial k)).left, ⊤)) Fin.elim0 := by
    intro W hW w hw
    rw [Fin.sum_univ_zero]
    show w.1 ⟨W, le_rfl⟩ (restrictSections (specOver k (Polynomial k)) hW
      (1 : Γ((specOver k (Polynomial k)).left, ⊤))) =
      (0 : Γ((specOver k (Polynomial k)).left, W))
    rw [map_one]
    exact vectorField_one hw _
  have h0 : operatorSMul _ (derivationOperator (k := k) (A := Polynomial k) Polynomial.derivative')
      (restrictDSection _ (le_inf le_top le_top) (φ.app ⊤ ⊤ _ _)) = 0 :=
    ((φ.app_derivative ⊤ ⊤ _ _ _ _ _ _ h1 h1) ⊤ (le_inf le_top le_top) _ hd).trans
      (Fin.sum_univ_zero _)
  rw [h] at h0
  have h1 := derivationOperator_apply (k := k) (A := Polynomial k) Polynomial.derivative'
    Polynomial.X
  have h2 : (derivationOperator (k := k) (A := Polynomial k) Polynomial.derivative').1 ⟨⊤, le_rfl⟩
      (restrictSections (specOver k (Polynomial k)) (le_inf le_top le_top)
        (restrictSections (specOver k (Polynomial k)) le_top
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X))) = 0 := h0
  rw [restrictSections_restrictSections, restrictSections_self, h1] at h2
  have h3 := congrArg (fun f : Γ(Spec (CommRingCat.of (Polynomial k)), ⊤) =>
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom f) h2
  simp at h3

end AffineLine

section Linear

open LanglandsSatake SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

/-- On smooth schemes in characteristic zero the pairings are the maps of D-modules out of the
tensor product over the functions of the inverse images, `g` giving
`(m, n) ↦ g ((1 ⊗ m) ⊗ (1 ⊗ n))`. -/
theorem exists_equiv_pairing [Smooth Z.hom] (p : Z ⟶ X) (q : Z ⟶ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
    (E : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ e : (tensorOverFunctions (transferPullback p M) (transferPullback q N) ⟶ E) ≃
        DModulePairing p q M N E,
      ∀ (g : tensorOverFunctions (transferPullback p M) (transferPullback q N) ⟶ E)
        (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
        (e g).app U V m n = g.val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))
          (sectionTensor (transferPullback p M) (transferPullback q N) _
            (transferUnitOn p M inf_le_left m) (transferUnitOn q N inf_le_right n)) := by
  refine ⟨Equiv.ofBijective _ ((isExternalProduct_iff_bijective _).1
    (isExternalProduct_pairingOfMaps p q M N) E), fun g U V m n => congrArg (g.val.app _) ?_⟩
  rw [pairingOfMaps_transferUnit_app, restrict_transferUnitOn, restrict_transferUnitOn]

variable {p : Z ⟶ X} {q : Z ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- The Leibniz rule `v (m ⊠ n) = v₁ m ⊠ n + m ⊠ v₂ n` for every vector field `v` that extends `v₁`
along `p` and `v₂` along `q`. -/
theorem pairing_leibniz (φ : DModulePairing p q M N E) {U : X.left.Opens} {V : Y.left.Opens}
    {T : Z.left.Opens} (hT : T ≤ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) {v : differentialOperatorsOn Z T}
    (hv : IsVectorField v) {v₁ : differentialOperatorsOn X U} (hv₁ : IsVectorField v₁)
    {v₂ : differentialOperatorsOn Y V} (hv₂ : IsVectorField v₂)
    (h₁ : ∀ (A : X.left.Opens) (hA : A ≤ U) (T' : Z.left.Opens) (hT' : T' ≤ T)
      (h : T' ≤ p.left ⁻¹ᵁ A) (a : Γ(X.left, A)),
      v.1 ⟨T', hT'⟩ (restrictSections Z h ((p.left.app A).hom a)) =
        restrictSections Z h ((p.left.app A).hom (v₁.1 ⟨A, hA⟩ a)))
    (h₂ : ∀ (B : Y.left.Opens) (hB : B ≤ V) (T' : Z.left.Opens) (hT' : T' ≤ T)
      (h : T' ≤ q.left ⁻¹ᵁ B) (b : Γ(Y.left, B)),
      v.1 ⟨T', hT'⟩ (restrictSections Z h ((q.left.app B).hom b)) =
        restrictSections Z h ((q.left.app B).hom (v₂.1 ⟨B, hB⟩ b)))
    (m : DSections M U) (n : DSections N V) :
    operatorSMul E v (restrictDSection E hT (φ.app U V m n)) =
      restrictDSection E hT (φ.app U V (operatorSMul M v₁ m) n) +
        restrictDSection E hT (φ.app U V m (operatorSMul N v₂ n)) :=
  operatorSMul_pairing φ hT hv hv₁ hv₂ h₁ h₂ m n

/-- On one scheme `v (m ⊠ n) = v m ⊠ n + m ⊠ v n` for every pairing and every vector field. -/
theorem pairing_leibniz_id {M N E : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : DModulePairing (𝟙 X) (𝟙 X) M N E) {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (m : DSections M U) (n : DSections N U) :
    operatorSMul E v (restrictDSection E (le_inf le_rfl le_rfl) (φ.app U U m n)) =
      restrictDSection E (le_inf le_rfl le_rfl) (φ.app U U (operatorSMul M v m) n) +
        restrictDSection E (le_inf le_rfl le_rfl) (φ.app U U m (operatorSMul N v n)) :=
  operatorSMul_pairing_id φ hv m n

end Linear

end ClassicalLanglands.ExternalProductTests

end
