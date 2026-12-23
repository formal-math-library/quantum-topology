import Canon.AlgebraicTopology.ModelCategory.Transferred
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

universe w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.Transferred

/-- The test spaces `ℝⁿ` of Delta-generated spaces. -/
abbrev R : ℕ → Type := fun n ↦ Fin n → ℝ

instance (i j : ℕ) : IsGeneratedBy R (R i × R j) :=
  ((Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) finSumFinEquiv).symm.trans
    Homeomorph.sumArrowHomeomorphProdArrow).isQuotientMap.isGeneratedBy

/-- The Delta-generated coreflection `d(T)` of a space `T`. -/
abbrev dg (T : Type w) [TopologicalSpace T] : DeltaGenerated.{w} :=
  GeneratedByTopCat.of (WithGeneratedByTopology R T)

/-- A morphism of Delta-generated spaces from a continuous map. -/
abbrev mk {A B : DeltaGenerated.{w}} (f : A → B) (hf : Continuous f) : A ⟶ B :=
  ObjectProperty.homMk (TopCat.ofHom ⟨f, hf⟩)

/-- Underlying function of a morphism. -/
abbrev ap {A B : DeltaGenerated.{w}} (f : A ⟶ B) : A → B := f.hom.hom

lemma ap_comp {A B C : DeltaGenerated.{w}} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    ap (f ≫ g) x = ap g (ap f x) := rfl

lemma hom_ext' {A B : DeltaGenerated.{w}} {f g : A ⟶ B} (h : ∀ x, ap f x = ap g x) : f = g :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext h))

/-- Out of a Delta-generated coreflection, `R`-continuity suffices. -/
lemma continuous_from_dg {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z] (h : T → Z)
    (hh : ContinuousGeneratedBy R h) :
    Continuous (fun x : WithGeneratedByTopology R T ↦ h (WithGeneratedByTopology.equiv x)) := by
  rw [WithGeneratedByTopology.continuous_from_iff]
  exact fun _ f ↦ hh f

/-- A continuous map out of `d(T)`, precomposed with `T → d(T)`, is `R`-continuous. -/
lemma cgb_comp_equiv_symm {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    (h : WithGeneratedByTopology R T → Z) (hh : Continuous h) :
    ContinuousGeneratedBy R (fun x : T ↦ h (WithGeneratedByTopology.equiv.symm x)) :=
  fun i f ↦ hh.comp ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := R)
    (f : R i → T)).2 f.continuous)

/-- Into a Delta-generated coreflection, `R`-continuity suffices. -/
lemma continuous_into_dg {A : DeltaGenerated.{w}} {T : Type w} [TopologicalSpace T] (g : A → T)
    (hg : ContinuousGeneratedBy R g) :
    Continuous (WithGeneratedByTopology.equiv.symm ∘ g : A → WithGeneratedByTopology R T) := by
  rw [IsGeneratedBy.equiv_symm_comp_continuous_iff]
  exact (IsGeneratedBy.continuous_iff R g).2 hg

/-- The identity `d(T) → T`. -/
abbrev toT {T : Type w} [TopologicalSpace T] : WithGeneratedByTopology R T → T :=
  WithGeneratedByTopology.equiv (X := R) (Y := T)

/-- The identity `T → d(T)`. -/
abbrev ofT {T : Type w} [TopologicalSpace T] : T → WithGeneratedByTopology R T :=
  (WithGeneratedByTopology.equiv (X := R) (Y := T)).symm

/-- The cartesian product `A ⊗ B` of Canon's cartesian monoidal structure, as an object. -/
noncomputable abbrev Tn (A B : DeltaGenerated.{w}) : DeltaGenerated.{w} := A ⊗ B

/-- The concrete product `d(A × B)` of Delta-generated spaces. -/
abbrev P (A B : DeltaGenerated.{w}) : DeltaGenerated.{w} := dg (A × B)

/-- The point `(a, b)` of `d(A × B)`. -/
def ofP {A B : DeltaGenerated.{w}} (a : A) (b : B) : P A B :=
  (WithGeneratedByTopology.equiv (X := R) (Y := A × B)).symm (a, b)

/-- First projection of `d(A × B)`. -/
def pfst (A B : DeltaGenerated.{w}) : P A B ⟶ A :=
  mk (fun x ↦ (toT x).1)
    (continuous_fst.comp WithGeneratedByTopology.continuous_equiv)

/-- Second projection of `d(A × B)`. -/
def psnd (A B : DeltaGenerated.{w}) : P A B ⟶ B :=
  mk (fun x ↦ (toT x).2)
    (continuous_snd.comp WithGeneratedByTopology.continuous_equiv)

/-- Pairing into `d(A × B)`. -/
def plift {T A B : DeltaGenerated.{w}} (f : T ⟶ A) (g : T ⟶ B) : T ⟶ P A B :=
  mk (fun t ↦ ofT (ap f t, ap g t))
    (continuous_into_dg (T := A × B) (fun t ↦ (ap f t, ap g t))
      (Continuous.continuousGeneratedBy (by fun_prop)))

/-- `d(A × B) ⟶ A ⊗ B`. -/
noncomputable def eHom (A B : DeltaGenerated.{w}) : P A B ⟶ A ⊗ B := lift (pfst A B) (psnd A B)

/-- `A ⊗ B ⟶ d(A × B)`. -/
noncomputable def eInv (A B : DeltaGenerated.{w}) : A ⊗ B ⟶ P A B := plift (fst A B) (snd A B)

lemma eInv_eHom (A B : DeltaGenerated.{w}) : eInv A B ≫ eHom A B = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [eHom, Category.assoc, lift_fst, Category.id_comp]; exact hom_ext' fun _ ↦ rfl
  · rw [eHom, Category.assoc, lift_snd, Category.id_comp]; exact hom_ext' fun _ ↦ rfl

lemma fst_eHom {A B : DeltaGenerated.{w}} (a : A) (b : B) :
    ap (fst A B) (ap (eHom A B) (ofP a b)) = a := by
  rw [← ap_comp, eHom, lift_fst]; rfl

lemma snd_eHom {A B : DeltaGenerated.{w}} (a : A) (b : B) :
    ap (snd A B) (ap (eHom A B) (ofP a b)) = b := by
  rw [← ap_comp, eHom, lift_snd]; rfl

lemma eHom_eInv_apply {A B : DeltaGenerated.{w}} (z : Tn A B) :
    ap (eHom A B) (ofP (ap (fst A B) z) (ap (snd A B) z)) = z := by
  change ap (eInv A B ≫ eHom A B) z = z
  rw [eInv_eHom]; rfl

/-- Points of `A ⊗ B` are determined by their two projections. -/
lemma tensor_ext {A B : DeltaGenerated.{w}} {z z' : Tn A B} (h₁ : ap (fst A B) z = ap (fst A B) z')
    (h₂ : ap (snd A B) z = ap (snd A B) z') : z = z' := by
  rw [← eHom_eInv_apply z, ← eHom_eInv_apply z', h₁, h₂]

/-- The Delta-generated mapping space `Map(A, C) = d(C(A, C))`. -/
abbrev ihomObj (A C : DeltaGenerated.{w}) : DeltaGenerated.{w} :=
  dg (ContinuousMapGeneratedBy R A C)

/-- The point of `Map(A, C)` given by a continuous map. -/
def ofM {A C : DeltaGenerated.{w}} (g : ContinuousMapGeneratedBy R A C) : ihomObj A C :=
  (WithGeneratedByTopology.equiv (X := R) (Y := ContinuousMapGeneratedBy R A C)).symm g

/-- The map underlying a point of `Map(A, C)`. -/
abbrev fn {A C : DeltaGenerated.{w}} (u : ihomObj A C) : A → C :=
  toT (T := ContinuousMapGeneratedBy R A C) u

/-- Currying: a map `A ⊗ B ⟶ C` gives `B ⟶ Map(A, C)`. -/
noncomputable def curryHom {A B C : DeltaGenerated.{w}} (φ : Tn A B ⟶ C) : B ⟶ ihomObj A C :=
  let g : ContinuousMapGeneratedBy R (A × B) C :=
    ⟨fun x ↦ ap φ (ap (eHom A B) (ofP x.1 x.2)),
      cgb_comp_equiv_symm (T := A × B) _ (eHom A B ≫ φ).hom.hom.continuous⟩
  mk (fun b ↦ ofM (ContinuousMapGeneratedBy.curryEquiv g b))
    (continuous_into_dg (T := ContinuousMapGeneratedBy R A C) _
      (ContinuousMapGeneratedBy.curryEquiv g).prop)

/-- Uncurrying: a map `B ⟶ Map(A, C)` gives `A ⊗ B ⟶ C`. -/
noncomputable def uncurryHom {A B C : DeltaGenerated.{w}} (ψ : B ⟶ ihomObj A C) : Tn A B ⟶ C :=
  let ψ' : ContinuousMapGeneratedBy R B (ContinuousMapGeneratedBy R A C) :=
    ⟨fun b ↦ toT (T := ContinuousMapGeneratedBy R A C) (ap ψ b),
      ((WithGeneratedByTopology.continuous_equiv (X := R)
        (Y := ContinuousMapGeneratedBy R A C)).comp ψ.hom.hom.continuous).continuousGeneratedBy⟩
  eInv A B ≫ mk (fun x ↦ ContinuousMapGeneratedBy.curryEquiv.symm ψ' (toT (T := A × B) x))
    (continuous_from_dg (T := A × B) _ (ContinuousMapGeneratedBy.curryEquiv.symm ψ').prop)

lemma curryHom_apply {A B C : DeltaGenerated.{w}} (φ : Tn A B ⟶ C) (b : B) (a : A) :
    fn (ap (curryHom φ) b) a = ap φ (ap (eHom A B) (ofP a b)) := rfl

lemma uncurryHom_apply {A B C : DeltaGenerated.{w}} (ψ : B ⟶ ihomObj A C) (z : Tn A B) :
    ap (uncurryHom ψ) z = fn (ap ψ (ap (snd A B) z)) (ap (fst A B) z) := rfl

/-- The exponential law `(A ⊗ B ⟶ C) ≃ (B ⟶ Map(A, C))`. -/
noncomputable def homEquiv (A B C : DeltaGenerated.{w}) : (Tn A B ⟶ C) ≃ (B ⟶ ihomObj A C) where
  toFun := curryHom
  invFun := uncurryHom
  left_inv φ := hom_ext' fun z ↦ by
    rw [uncurryHom_apply, curryHom_apply, eHom_eInv_apply]
  right_inv ψ := hom_ext' fun b ↦ by
    change (_ : ContinuousMapGeneratedBy R A C) = _
    ext a
    change fn (ap (curryHom (uncurryHom ψ)) b) a = _
    rw [curryHom_apply, uncurryHom_apply, fst_eHom, snd_eHom]
    rfl

lemma homEquiv_naturality (A : DeltaGenerated.{w}) (X' X Y : DeltaGenerated.{w}) (f : X' ⟶ X)
    (g : (tensorLeft A).obj X ⟶ Y) :
    homEquiv A X' Y ((tensorLeft A).map f ≫ g) = f ≫ homEquiv A X Y g := hom_ext' fun b ↦ by
  change (_ : ContinuousMapGeneratedBy R A Y) = _
  ext a
  change fn (ap (curryHom ((A ◁ f) ≫ g)) b) a = fn (ap (curryHom g) (ap f b)) a
  rw [curryHom_apply, curryHom_apply, ap_comp]
  congr 1
  apply tensor_ext
  · rw [← ap_comp, whiskerLeft_fst, fst_eHom, fst_eHom]
  · rw [← ap_comp, whiskerLeft_snd, ap_comp, snd_eHom, snd_eHom]

/-- Delta-generated spaces are cartesian closed, for Canon's cartesian monoidal structure. -/
noncomputable instance monoidalClosed : MonoidalClosed DeltaGenerated.{w} where
  closed A :=
    { rightAdj := Adjunction.rightAdjointOfEquiv (F := tensorLeft A) (G_obj := ihomObj A)
        (homEquiv A) (homEquiv_naturality A)
      adj := Adjunction.adjunctionOfEquivRight (F := tensorLeft A) (G_obj := ihomObj A)
        (homEquiv A) (homEquiv_naturality A) }

/-- Delta-generated spaces are enriched over themselves: the mapping spaces `Map(A, B)`. -/
noncomputable instance enrichedSelf : EnrichedOrdinaryCategory DeltaGenerated.{w}
    DeltaGenerated.{w} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

/-- The map underlying a point of the internal hom `(ihom A).obj C`. -/
def fnI {A C : DeltaGenerated.{w}} (u : (ihom A).obj C) : A → C := fn (A := A) (C := C) u

/-- Currying, into the internal hom. -/
noncomputable def curryI {A B C : DeltaGenerated.{w}} (φ : Tn A B ⟶ C) : B ⟶ (ihom A).obj C :=
  curryHom φ

/-- Uncurrying, from the internal hom. -/
noncomputable def uncurryI {A B C : DeltaGenerated.{w}} (ψ : B ⟶ (ihom A).obj C) : Tn A B ⟶ C :=
  uncurryHom ψ

lemma curryI_apply {A B C : DeltaGenerated.{w}} (φ : Tn A B ⟶ C) (b : B) (a : A) :
    fnI (ap (curryI φ) b) a = ap φ (ap (eHom A B) (ofP a b)) := rfl

lemma uncurryI_apply {A B C : DeltaGenerated.{w}} (ψ : B ⟶ (ihom A).obj C) (z : Tn A B) :
    ap (uncurryI ψ) z = fnI (ap ψ (ap (snd A B) z)) (ap (fst A B) z) := rfl

lemma ihomI_ext {A C : DeltaGenerated.{w}} {u v : (ihom A).obj C} (h : ∀ a, fnI u a = fnI v a) :
    u = v :=
  ContinuousMapGeneratedBy.ext (funext h)

lemma curry_eq {A B C : DeltaGenerated.{w}} (f : A ⊗ B ⟶ C) :
    MonoidalClosed.curry f = curryI f := by
  change ((Adjunction.adjunctionOfEquivRight (F := tensorLeft A) (G_obj := ihomObj A)
    (homEquiv A) (homEquiv_naturality A)).homEquiv B C) f = _
  rw [Adjunction.adjunctionOfEquivRight, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

lemma ev_apply (X Y : DeltaGenerated.{w}) (z : Tn X ((ihom X).obj Y)) :
    ap ((ihom.ev X).app Y) z = fnI (ap (snd _ _) z) (ap (fst _ _) z) := rfl

/-- The enriched composition `Map(X, Y) ⊗ Map(Y, Z) ⟶ Map(X, Z)` is `(f, g) ↦ g ∘ f`. -/
lemma comp_apply (X Y Z : DeltaGenerated.{w}) (w : Tn ((ihom X).obj Y) ((ihom Y).obj Z))
    (x : X) :
    fnI (ap (MonoidalClosed.comp X Y Z) w) x = fnI (ap (snd _ _) w) (fnI (ap (fst _ _) w) x) := by
  rw [MonoidalClosed.comp, curry_eq, curryI_apply, MonoidalClosed.compTranspose, ap_comp,
    ap_comp]
  have h1 : ap (fst _ _) (ap (eHom _ _) (ofP x w)) = x := fst_eHom x w
  have h2 : ap (snd _ _) (ap (eHom _ _) (ofP x w)) = w := snd_eHom x w
  set y := ap (eHom _ _) (ofP x w)
  set u := ap (α_ X ((ihom X).obj Y) ((ihom Y).obj Z)).inv y
  have h3 : ap (fst _ _) (ap (fst _ _) u) = x := by
    change ap ((α_ _ _ _).inv ≫ fst _ _ ≫ fst _ _) y = x
    rw [associator_inv_fst_fst, h1]
  have h4 : ap (snd _ _) (ap (fst _ _) u) = ap (fst _ _) w := by
    change ap ((α_ _ _ _).inv ≫ fst _ _ ≫ snd _ _) y = _
    rw [associator_inv_fst_snd, ap_comp, h2]
  have h5 : ap (snd _ _) u = ap (snd _ _) w := by
    change ap ((α_ _ _ _).inv ≫ snd _ _) y = _
    rw [associator_inv_snd, ap_comp, h2]
  have h6 : ap (snd _ _) (ap ((ihom.ev X).app Y ▷ (ihom Y).obj Z) u) = ap (snd _ _) w := by
    rw [← ap_comp]; erw [whiskerRight_snd]; exact h5
  have h7 : ap (fst _ _) (ap ((ihom.ev X).app Y ▷ (ihom Y).obj Z) u) =
      ap ((ihom.ev X).app Y) (ap (fst _ _) u) := by
    rw [← ap_comp, ← ap_comp]; erw [whiskerRight_fst]; rfl
  rw [ev_apply]
  erw [h6, h7]
  rw [ev_apply]
  erw [h3, h4]

/-- The unit `K ⟶ Map(X, K ⊗ X)`, `k ↦ (x ↦ (k, x))`. -/
noncomputable def tensorUnit (K X : DeltaGenerated.{w}) : K ⟶ (ihom X).obj (Tn K X) :=
  curryI (lift (snd X K) (fst X K))

lemma tensorUnit_apply (K X : DeltaGenerated.{w}) (k : K) (x : X) :
    fnI (ap (tensorUnit K X) k) x = ap (eHom K X) (ofP k x) := by
  rw [tensorUnit, curryI_apply]
  apply tensor_ext
  · rw [← ap_comp, lift_fst, snd_eHom, fst_eHom]
  · rw [← ap_comp, lift_snd, fst_eHom, snd_eHom]

lemma tensor_key (K X Y L : DeltaGenerated.{w}) (φ : L ⟶ (ihom (Tn K X)).obj Y) (w : Tn K L)
    (x : X) :
    fnI (ap ((tensorUnit K X ⊗ₘ φ) ≫ MonoidalClosed.comp X (Tn K X) Y) w) x =
      fnI (ap φ (ap (snd K L) w)) (ap (eHom K X) (ofP (ap (fst K L) w) x)) := by
  have h1 : ap (fst _ _) (ap (tensorUnit K X ⊗ₘ φ) w) = ap (tensorUnit K X) (ap (fst K L) w) := by
    rw [← ap_comp, tensorHom_fst, ap_comp]
  have h2 : ap (snd _ _) (ap (tensorUnit K X ⊗ₘ φ) w) = ap φ (ap (snd K L) w) := by
    rw [← ap_comp, tensorHom_snd, ap_comp]
  rw [ap_comp, comp_apply, h1, h2, tensorUnit_apply]

lemma tensor_bijective (K X Y L : DeltaGenerated.{w}) :
    Function.Bijective fun φ : L ⟶ (ihom (Tn K X)).obj Y ↦
      (tensorUnit K X ⊗ₘ φ) ≫ MonoidalClosed.comp X (Tn K X) Y := by
  refine ⟨fun φ₁ φ₂ h ↦ hom_ext' fun l ↦ ihomI_ext fun z ↦ ?_, fun ψ ↦ ?_⟩
  · have := congrArg (fun u ↦ fnI u (ap (snd _ _) z))
      (congrArg (fun g ↦ ap g (ap (eHom K L) (ofP (ap (fst _ _) z) l))) h)
    simp only [tensor_key, snd_eHom, fst_eHom, eHom_eInv_apply] at this
    exact this
  · let χ : Tn (Tn K X) L ⟶ Y :=
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫ uncurryI ψ
    refine ⟨curryI χ, hom_ext' fun w ↦ ihomI_ext fun x ↦ ?_⟩
    simp only
    rw [tensor_key, curryI_apply, ap_comp, uncurryI_apply]
    have e1 : ap (fst _ _) (ap (lift (fst (Tn K X) L ≫ snd K X)
        (lift (fst (Tn K X) L ≫ fst K X) (snd (Tn K X) L)))
        (ap (eHom (Tn K X) L) (ofP (ap (eHom K X) (ofP (ap (fst K L) w) x)) (ap (snd K L) w)))) =
        x := by
      rw [← ap_comp, lift_fst, ap_comp, fst_eHom, snd_eHom]
    have e2 : ap (snd _ _) (ap (lift (fst (Tn K X) L ≫ snd K X)
        (lift (fst (Tn K X) L ≫ fst K X) (snd (Tn K X) L)))
        (ap (eHom (Tn K X) L) (ofP (ap (eHom K X) (ofP (ap (fst K L) w) x)) (ap (snd K L) w)))) =
        w := by
      rw [← ap_comp, lift_snd]
      apply tensor_ext
      · rw [← ap_comp, lift_fst, ap_comp, fst_eHom, fst_eHom]
      · rw [← ap_comp, lift_snd, snd_eHom]
    rw [e1, e2]

/-- `K ⊗ X`, with unit `k ↦ (x ↦ (k, x))`, is the tensor of `X` by `K` for the self-enrichment.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 4.2.
See more: May, Sigurdsson, Parametrized homotopy theory, arXiv:math/0411656, §1.2, eq. (1.2.1);
Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 2.3. -/
theorem isTensor (K X : DeltaGenerated.{w}) :
    Enriched.IsTensor K X (Tn K X) (tensorUnit K X) :=
  fun A Y μ ↦ (tensor_bijective K X Y A).existsUnique μ

/-- The counit `K ⟶ Map(Map(K, X), X)`, `k ↦ (u ↦ u k)`. -/
noncomputable def cotensorCounit (K X : DeltaGenerated.{w}) :
    K ⟶ (ihom ((ihom K).obj X)).obj X :=
  curryI (lift (snd _ _) (fst _ _) ≫ uncurryI (𝟙 ((ihom K).obj X)))

lemma cotensorCounit_apply (K X : DeltaGenerated.{w}) (k : K) (u : (ihom K).obj X) :
    fnI (ap (cotensorCounit K X) k) u = fnI u k := by
  have a1 : ap (snd _ _) (ap (lift (snd ((ihom K).obj X) K) (fst ((ihom K).obj X) K))
      (ap (eHom ((ihom K).obj X) K) (ofP u k))) = u := by
    rw [← ap_comp, lift_snd, fst_eHom]
  have a2 : ap (fst _ _) (ap (lift (snd ((ihom K).obj X) K) (fst ((ihom K).obj X) K))
      (ap (eHom ((ihom K).obj X) K) (ofP u k))) = k := by
    rw [← ap_comp, lift_fst, snd_eHom]
  rw [cotensorCounit, curryI_apply, ap_comp, uncurryI_apply]
  erw [a1, a2]

lemma cotensor_key (K X Y L : DeltaGenerated.{w}) (φ : L ⟶ (ihom Y).obj ((ihom K).obj X))
    (w : Tn L K) (y : Y) :
    fnI (ap ((φ ⊗ₘ cotensorCounit K X) ≫ MonoidalClosed.comp Y ((ihom K).obj X) X) w) y =
      fnI (fnI (ap φ (ap (fst L K) w)) y) (ap (snd L K) w) := by
  have h1 : ap (fst _ _) (ap (φ ⊗ₘ cotensorCounit K X) w) = ap φ (ap (fst L K) w) := by
    rw [← ap_comp, tensorHom_fst, ap_comp]
  have h2 : ap (snd _ _) (ap (φ ⊗ₘ cotensorCounit K X) w) =
      ap (cotensorCounit K X) (ap (snd L K) w) := by
    rw [← ap_comp, tensorHom_snd, ap_comp]
  rw [ap_comp, comp_apply, h1, h2, cotensorCounit_apply]

lemma cotensor_bijective (K X Y L : DeltaGenerated.{w}) :
    Function.Bijective fun φ : L ⟶ (ihom Y).obj ((ihom K).obj X) ↦
      (φ ⊗ₘ cotensorCounit K X) ≫ MonoidalClosed.comp Y ((ihom K).obj X) X := by
  refine ⟨fun φ₁ φ₂ h ↦ hom_ext' fun l ↦ ihomI_ext fun y ↦ ihomI_ext fun k ↦ ?_, fun ψ ↦ ?_⟩
  · have := congrArg (fun u ↦ fnI u y) (congrArg (fun g ↦ ap g (ap (eHom L K) (ofP l k))) h)
    simp only [cotensor_key, snd_eHom, fst_eHom] at this
    exact this
  · let θ : Tn K (Tn Y L) ⟶ X :=
      lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ uncurryI ψ
    refine ⟨curryI (curryI θ), hom_ext' fun w ↦ ihomI_ext fun y ↦ ?_⟩
    simp only
    rw [cotensor_key, curryI_apply, curryI_apply, ap_comp, uncurryI_apply]
    have e1 : ap (fst _ _) (ap (lift (snd K (Tn Y L) ≫ fst Y L)
        (lift (snd K (Tn Y L) ≫ snd Y L) (fst K (Tn Y L))))
        (ap (eHom K (Tn Y L)) (ofP (ap (snd L K) w) (ap (eHom Y L) (ofP y (ap (fst L K) w)))))) =
        y := by
      rw [← ap_comp, lift_fst, ap_comp, snd_eHom, fst_eHom]
    have e2 : ap (snd _ _) (ap (lift (snd K (Tn Y L) ≫ fst Y L)
        (lift (snd K (Tn Y L) ≫ snd Y L) (fst K (Tn Y L))))
        (ap (eHom K (Tn Y L)) (ofP (ap (snd L K) w) (ap (eHom Y L) (ofP y (ap (fst L K) w)))))) =
        w := by
      rw [← ap_comp, lift_snd]
      apply tensor_ext
      · rw [← ap_comp, lift_fst, ap_comp, snd_eHom, snd_eHom]
      · rw [← ap_comp, lift_snd, fst_eHom]
    rw [e1, e2]

/-- `Map(K, X)`, with counit `k ↦ (u ↦ u k)`, is the cotensor of `X` by `K` for the
self-enrichment.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition 4.2.
See more: May, Sigurdsson, Parametrized homotopy theory, arXiv:math/0411656, §1.2, eq. (1.2.1);
Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 2.3. -/
theorem isCotensor (K X : DeltaGenerated.{w}) :
    Enriched.IsCotensor K X ((ihom K).obj X) (cotensorCounit K X) :=
  fun A Y μ ↦ (cotensor_bijective K X Y A).existsUnique μ

example : HasLimits DeltaGenerated.{w} := inferInstance

example : HasColimits DeltaGenerated.{w} := inferInstance

end HT.Witnesses.AlgebraicTopology.ModelCategory.Transferred
