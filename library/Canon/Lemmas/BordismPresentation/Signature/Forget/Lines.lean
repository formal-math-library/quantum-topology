/-
2-cells which follow lines, forwarded to the bordism bicategory.
-/
import Canon.Lemmas.Bordism.Oriented.CylinderSegments
import Canon.Lemmas.Bordism.Oriented.LineMarks
import Canon.Lemmas.BordismPresentation.Signature.Forget.Composition

/-!
# Cells which follow lines, forwarded

Bordisms which are products over one map are compared by isomorphisms which keep the collars, so
carry segments to segments.  Comparisons which carry lines to lines are composed, and two mapping
cylinders which follow lines that a mark straightens have one class.  So a 2-cell which follows
lines is forwarded to every such 2-morphism of `BordismB.BordismBicat m`.

## Main definitions

* `BordismB.MonoidalCells.IsStrict`: a comparison which keeps the collars.
* `BordismB.MonoidalCells.Carries`: a comparison which carries lines to lines.

## Main results

* `BordismB.MonoidalCells.Forwards.of_isLineClass`: cells which follow lines are forwarded.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c : M.carrier}
  {X X' Y Y' Z : (BordismBicat m).carrier}

omit K in
/-- An isomorphism of bordisms which keeps the two collars at every coordinate. -/
def KeepsCollars {M₀ N₀ : ClosedOrientedManifold m} {S T : BordismB M₀ N₀}
    (q : CollarDiffeo S T) : Prop :=
  (∀ z, q (S.inCollar z) = T.inCollar z) ∧ ∀ z, q (S.outCollar z) = T.outCollar z

/-- An invertible 2-morphism which is the mapping cylinder of an isomorphism that keeps the two
collars at every coordinate. -/
def IsStrict {S T : X ⟶ Y} (i : S ≅ T) : Prop :=
  ∃ q : CollarDiffeo (M := CobBicat.as X) (N := CobBicat.as Y) S T,
    i.hom = Class.ofDiffeo q ∧ KeepsCollars q

omit K in
/-- Collar-keeping isomorphisms compose. -/
theorem KeepsCollars.trans {M₀ N₀ : ClosedOrientedManifold m} {S T U : BordismB M₀ N₀}
    {p : CollarDiffeo S T} {q : CollarDiffeo T U} (hp : KeepsCollars p) (hq : KeepsCollars q) :
    KeepsCollars (p.trans q) :=
  ⟨fun z => by simp [hp.1, hq.1], fun z => by simp [hp.2, hq.2]⟩

omit K in
/-- Disjoint unions of collar-keeping isomorphisms keep the collars. -/
theorem KeepsCollars.sum {M₀ N₀ M₁ N₁ : ClosedOrientedManifold m} {S T : BordismB M₀ N₀}
    {S' T' : BordismB M₁ N₁} {p : CollarDiffeo S T} {q : CollarDiffeo S' T'}
    (hp : KeepsCollars p) (hq : KeepsCollars q) : KeepsCollars (p.sum q) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, x | x⟩
    · exact congrArg Sum.inl (hp.1 (t, x))
    · exact congrArg Sum.inr (hq.1 (t, x))
  · rintro ⟨t, x | x⟩
    · exact congrArg Sum.inl (hp.2 (t, x))
    · exact congrArg Sum.inr (hq.2 (t, x))

omit K in
/-- Two bordisms which are products over one map have an isomorphism which keeps the collars. -/
theorem exists_keepsCollars {M₀ N₀ : ClosedOrientedManifold m} {S T : BordismB M₀ N₀}
    {α β : Type} {e : α → β} (hS : IsProductOver S e) (hT : IsProductOver T e) :
    ∃ q : CollarDiffeo S T, KeepsCollars q := by
  obtain ⟨f, k, hf, hk⟩ := hS
  obtain ⟨g, l, hg, hl⟩ := hT
  obtain rfl := eq_of_heq (hf.trans hg.symm)
  have hi : ∀ z, (k.symm.trans l) (S.inCollar z) = T.inCollar z := fun z => by
    rw [hk.collars_eq.1, hl.collars_eq.1]
    exact congrArg l (k.symm_apply_apply _)
  have ho : ∀ z, (k.symm.trans l) (S.outCollar z) = T.outCollar z := by
    rintro ⟨t, y⟩
    obtain ⟨x, rfl⟩ := (productChart_bijective hk.collars_eq.1 hk.collars_eq.2).2 y
    refine (congrArg (k.symm.trans l) (hk.collars_eq.2 t x)).trans ?_
    exact (congrArg l (k.symm_apply_apply _)).trans (hl.collars_eq.2 t x).symm
  exact ⟨⟨k.symm.trans l, hk.1.diffeomorph_symm.diffeomorph_trans hl.1,
    ⟨1, one_pos, fun z _ => hi z⟩, ⟨1, one_pos, fun z _ => ho z⟩⟩, hi, ho⟩

/-- The comparison between equal bordisms is strict. -/
theorem isStrict_eqToIso {S T : X ⟶ Y} (h : S = T) : IsStrict (eqToIso h) := by
  subst h
  exact ⟨CollarDiffeo.refl _, (Class.ofDiffeo_refl _).symm, fun _ => rfl, fun _ => rfl⟩

/-- Strict comparisons compose. -/
theorem IsStrict.trans {S T U : X ⟶ Y} {i : S ≅ T} {j : T ≅ U} (hi : IsStrict i)
    (hj : IsStrict j) : IsStrict (i ≪≫ j) := by
  obtain ⟨p, hp, hp'⟩ := hi
  obtain ⟨q, hq, hq'⟩ := hj
  exact ⟨p.trans q, (congrArg₂ Class.vcomp hp hq).trans (Class.vcomp_ofDiffeo p q), hp'.trans hq'⟩

/-- The tensor product of strict comparisons is strict. -/
theorem IsStrict.tensor {S T : X ⟶ Y} {S' T' : X' ⟶ Y'} {i : S ≅ T} {j : S' ≅ T'}
    (hi : IsStrict i) (hj : IsStrict j) :
    IsStrict ((BordismBicat m).monoidal.tensorHomIso i j) := by
  obtain ⟨p, hp, hp'⟩ := hi
  obtain ⟨q, hq, hq'⟩ := hj
  exact ⟨p.sum q, (congrArg₂ Class.sum hp hq).trans (Class.sum_ofDiffeo p q), hp'.sum hq'⟩

/-- Two bordisms which are products over one map have a strict comparison. -/
theorem exists_isStrict {S T : X ⟶ Y} {α β : Type} {e : α → β}
    (hS : IsProductOver (M := CobBicat.as X) (N := CobBicat.as Y) S e)
    (hT : IsProductOver (M := CobBicat.as X) (N := CobBicat.as Y) T e) :
    ∃ i : S ≅ T, IsStrict i := by
  obtain ⟨q, hq⟩ := exists_keepsCollars hS hT
  exact ⟨mapCyl q, q, rfl, hq⟩

include K in
/-- The comparison of an identity is strict. -/
theorem isStrict_idIso (hx : obj a = X) : IsStrict (K.idIso hx) := by
  subst hx
  exact ⟨K.idDiffeo a, rfl, (K.idDiffeo_collars a).1, (K.idDiffeo_collars a).2⟩

include K in
/-- The comparison of a tensor product of strict comparisons is strict. -/
theorem IsStrict.tensorCmp {hx : obj a = X} {hx' : obj a' = X'} {hy : obj b = Y}
    {hy' : obj b' = Y'} {f : a ⟶ b} {g : a' ⟶ b'} {f' : X ⟶ Y} {g' : X' ⟶ Y'}
    {i : K.bord hx hy f ≅ f'} {j : K.bord hx' hy' g ≅ g'} (hi : IsStrict i) (hj : IsStrict j) :
    IsStrict (K.tensorCmp i j) :=
  (isStrict_eqToIso _).trans (hi.tensor hj)

omit K in
/-- A class is the mapping cylinder of an isomorphism which carries exactly the lines `L` to the
lines `L'`. -/
def CarriesClass {M₀ N₀ : ClosedOrientedManifold m} {S T : BordismB M₀ N₀}
    (L : S.carrier → M₀.carrier ⊕ N₀.carrier → Prop)
    (L' : T.carrier → M₀.carrier ⊕ N₀.carrier → Prop) (c : Class S T) : Prop :=
  ∃ q : CollarDiffeo S T, c = Class.ofDiffeo q ∧ ∀ r e, L r e ↔ L' (q r) e

/-- Lines of the bordism of a 1-cell, read between `X` and `Y`. -/
def bordLines (hx : obj a = X) (hy : obj b = Y) {f : a ⟶ b}
    (L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop) :
    BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) (K.bord hx hy f) →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop := by
  subst hx hy
  exact L

/-- The comparison `i` carries the lines `L` exactly to the lines `L'`. -/
def Carries (hx : obj a = X) (hy : obj b = Y) {f : a ⟶ b}
    (L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop) {f' : X ⟶ Y}
    (i : K.bord hx hy f ≅ f')
    (L' : BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) f' →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop) : Prop :=
  CarriesClass (K.bordLines hx hy L) L' i.hom

include K

omit K in
/-- An isomorphism which keeps the collars onto a product carries segments to segments. -/
theorem productLines_iff_of_keepsCollars {M₀ N₀ : ClosedOrientedManifold m} {S T : BordismB M₀ N₀}
    {q : CollarDiffeo S T} (hq : KeepsCollars q) {u : M₀.carrier → N₀.carrier}
    {k : (Set.Icc (0 : ℝ) 1 × M₀.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ T.carrier}
    (hk : IsProduct T u k) (r : S.carrier) (e : M₀.carrier ⊕ N₀.carrier) :
    productLines r e ↔ productLines (q r) e := by
  have hS := hk.of_collars q.toDiffeomorph q.preserves hq.1 hq.2
  obtain ⟨⟨t, x⟩, rfl⟩ := (k.trans q.toDiffeomorph.symm).surjective r
  refine Iff.trans ?_ (iff_of_eq (congrArg (fun z => productLines z e)
    (q.apply_symm_apply (k (t, x))))).symm
  exact (hS.productLines_iff t x e).trans (hk.productLines_iff t x e).symm

/-- The segments of a bordism, read between `X` and `Y`, are its segments. -/
theorem bordLines_productLines (hx : obj a = X) (hy : obj b = Y) (f : a ⟶ b) :
    K.bordLines hx hy (f := f) productLines =
      productLines (M := CobBicat.as X) (N := CobBicat.as Y) (S := K.bord hx hy f) := by
  subst hx hy
  rfl

/-- A strict comparison with a product carries segments to segments. -/
theorem carries_productLines {hx : obj a = X} {hy : obj b = Y} {f : a ⟶ b} {f' : X ⟶ Y}
    {i : K.bord hx hy f ≅ f'} (hi : IsStrict i)
    (hf : ∃ u k, IsProduct (M := CobBicat.as X) (N := CobBicat.as Y) f' u k) :
    K.Carries hx hy productLines i productLines := by
  obtain ⟨q, hq, hq'⟩ := hi
  obtain ⟨u, k, hk⟩ := hf
  rw [Carries, K.bordLines_productLines hx hy f, hq]
  exact ⟨q, rfl, productLines_iff_of_keepsCollars hq' hk⟩

omit K in
/-- Mapping cylinders which carry lines glue to mapping cylinders which carry the lines of
composites. -/
theorem carriesClass_glue {U V W : CobBicat m} {S S' : U ⟶ V} {T T' : V ⟶ W}
    {A : BordismB (CobBicat.as U) (CobBicat.as W)}
    (d : CollarDiffeo (M := CobBicat.as U) (N := CobBicat.as W) A (glue S T))
    {L : BordismB.carrier S → U.as.carrier ⊕ V.as.carrier → Prop}
    {L' : BordismB.carrier S' → U.as.carrier ⊕ V.as.carrier → Prop}
    {N : BordismB.carrier T → V.as.carrier ⊕ W.as.carrier → Prop}
    {N' : BordismB.carrier T' → V.as.carrier ⊕ W.as.carrier → Prop}
    {LA : A.carrier → U.as.carrier ⊕ W.as.carrier → Prop}
    (hd : ∀ r e, LA r e ↔ (CobBicat.bicategoryCells m).compLines (f := S) (g := T) L N (d r) e)
    {c : Class (M := CobBicat.as U) (N := CobBicat.as V) S S'}
    {c' : Class (M := CobBicat.as V) (N := CobBicat.as W) T T'}
    (hc : CarriesClass L L' c) (hc' : CarriesClass N N' c') :
    CarriesClass LA ((CobBicat.bicategoryCells m).compLines (f := S') (g := T') L' N')
      (Class.vcomp (Class.ofDiffeo d)
        (Class.vcomp (Class.hglue c (Class.id T)) (Class.hglue (Class.id S') c'))) := by
  obtain ⟨p, rfl, hp⟩ := hc
  obtain ⟨q, rfl, hq⟩ := hc'
  refine ⟨d.trans (glueDiffeo p q), ?_, fun r e => (hd r e).trans (compLines_congr p q hp hq _ e)⟩
  refine (congrArg (Class.vcomp _) (((Class.hglue_eq_vcomp _ _).symm).trans
    (Class.hglue_ofDiffeo p q))).trans ?_
  exact Class.vcomp_ofDiffeo d (glueDiffeo p q)

/-- The comparison of a composite carries the lines of the composite to those of the gluing. -/
theorem compLines_compDiffeo {f : a ⟶ b} {g : b ⟶ c}
    (L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop)
    (N : (hom g).carrier → (obj b).carrier ⊕ (obj c).carrier → Prop)
    (r : (hom (f ≫ g)).carrier) (e : (obj a).carrier ⊕ (obj c).carrier) :
    K.toBicategoryCells.compLines L N r e ↔
      (CobBicat.bicategoryCells m).compLines (f := (hom f :
          CobBicat.of (obj a) ⟶ CobBicat.of (obj b)))
        (g := (hom g : CobBicat.of (obj b) ⟶ CobBicat.of (obj c))) L N (K.compDiffeo f g r) e := by
  have hG : Function.Injective (K.compDiffeo f g) := (K.compDiffeo f g).toDiffeomorph.injective
  have hl : ∀ w, K.compDiffeo f g r = glueL (hom f) (hom g) w ↔ r = K.inl f g w := fun w =>
    ⟨fun h => hG (h.trans (K.compDiffeo_inl f g w).symm), fun h => h ▸ K.compDiffeo_inl f g w⟩
  have hr : ∀ w, K.compDiffeo f g r = glueR (hom f) (hom g) w ↔ r = K.inr f g w := fun w =>
    ⟨fun h => hG (h.trans (K.compDiffeo_inr f g w).symm), fun h => h ▸ K.compDiffeo_inr f g w⟩
  rcases e with x | z
  · exact or_congr (exists_congr fun w => and_congr_left' (hl w).symm)
      (exists_congr fun w => exists_congr fun y => and_congr_left' (hr w).symm)
  · exact or_congr (exists_congr fun w => and_congr_left' (hr w).symm)
      (exists_congr fun w => exists_congr fun y => and_congr_left' (hl w).symm)

/-- Comparisons of composites carry the lines of composites. -/
theorem Carries.comp {hx : obj a = X} {hy : obj b = Y} {hz : obj c = Z} {f : a ⟶ b} {g : b ⟶ c}
    {L : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop}
    {N : (hom g).carrier → (obj b).carrier ⊕ (obj c).carrier → Prop} {f' : X ⟶ Y} {g' : Y ⟶ Z}
    {L' : BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) f' →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop}
    {N' : BordismB.carrier (M := CobBicat.as Y) (N := CobBicat.as Z) g' →
      (CobBicat.as Y).carrier ⊕ (CobBicat.as Z).carrier → Prop}
    {i : K.bord hx hy f ≅ f'} {j : K.bord hy hz g ≅ g'} (hi : K.Carries hx hy L i L')
    (hj : K.Carries hy hz N j N') :
    K.Carries hx hz (K.toBicategoryCells.compLines L N) (K.compCmp i j)
      ((CobBicat.bicategoryCells m).compLines (f := f') (g := g') L' N') := by
  subst hx hy hz
  refine carriesClass_glue (U := (show CobBicat m from obj a)) (V := (show CobBicat m from obj b))
    (W := (show CobBicat m from obj c)) (K.compDiffeo f g) (K.compLines_compDiffeo _ _) hi hj

omit K in
/-- Two isomorphisms which carry every point to a point of one line, where a mark straightens the
lines, have one class. -/
theorem vcomp_eq_of_isLineClass {U V : CobBicat m} {S T S' T' : U ⟶ V}
    {L₁ : BordismB.carrier S → U.as.carrier ⊕ V.as.carrier → Prop}
    {L₂ : BordismB.carrier T → U.as.carrier ⊕ V.as.carrier → Prop}
    {L₁' : BordismB.carrier S' → U.as.carrier ⊕ V.as.carrier → Prop}
    {L₂' : BordismB.carrier T' → U.as.carrier ⊕ V.as.carrier → Prop}
    {ci : Class (M := CobBicat.as U) (N := CobBicat.as V) S S'}
    {cj : Class (M := CobBicat.as U) (N := CobBicat.as V) T T'}
    {cη : Class (M := CobBicat.as U) (N := CobBicat.as V) S T}
    {cη' : Class (M := CobBicat.as U) (N := CobBicat.as V) S' T'}
    (hi : CarriesClass L₁ L₁' ci) (hj : CarriesClass L₂ L₂' cj) (hη : cη.IsLineClass L₁ L₂)
    (hη' : cη'.IsLineClass L₁' L₂') (h₁ : ∃ (φ : Tight U V) (k : S' ≅ companion φ),
        IsLineMark L₁' k)
    (h₂ : ∃ (φ : Tight U V) (k : T' ≅ companion φ), IsLineMark L₂' k) :
    Class.vcomp cη cj = Class.vcomp ci cη' := by
  obtain ⟨p, rfl, hpL⟩ := hi
  obtain ⟨q, rfl, hqL⟩ := hj
  obtain ⟨Θ, hΘ, hΘL⟩ := hη
  obtain ⟨P, hP, rfl⟩ := hΘ.exists_eq_ofDiffeo
  obtain ⟨Θ', hΘ', hΘL'⟩ := hη'
  obtain ⟨P', hP', rfl⟩ := hΘ'.exists_eq_ofDiffeo
  obtain ⟨φ₁, k₁, u₁, -, hu₁⟩ := h₁
  obtain ⟨φ, k, u, -, hu⟩ := h₂
  rw [Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
  have key : Class.ofDiffeo ((P.trans q).trans u) = Class.ofDiffeo ((p.trans P').trans u) := by
    refine ofDiffeo_eq_of_segments _ _ fun r => ?_
    have hseg : productLines (S := companion φ₁) (u₁ (p r)) (Sum.inl (foot φ₁ (u₁ (p r)))) :=
      (productLines_companion _ _ _).2 (Or.inl rfl)
    have hL₁ := (hu₁ _ _).2 hseg
    have h' := (hu _ _).1 (hΘL' _ _ hL₁)
    have h := (hu _ _).1 ((hqL _ _).1 (hΘL _ _ ((hpL _ _).2 hL₁)))
    rw [← hP'] at h'
    rw [← hP] at h
    exact (Sum.inl.inj (((productLines_companion _ _ _).1 h).resolve_right
        Sum.inl_ne_inr)).symm.trans
      (Sum.inl.inj (((productLines_companion _ _ _).1 h').resolve_right Sum.inl_ne_inr))
  have e : ∀ v : CollarDiffeo (M := CobBicat.as U) (N := CobBicat.as V) S T',
      Class.ofDiffeo v =
        Class.vcomp (Class.ofDiffeo (v.trans u)) (Class.ofDiffeo u.symm) := fun v =>
    ((Class.vcomp_ofDiffeo _ _).trans (congrArg Class.ofDiffeo
      (CollarDiffeo.ext fun r => by simp))).symm
  rw [e (P.trans q), e (p.trans P'), key]

/-- A 2-cell which follows lines is forwarded to every class which follows the lines. -/
theorem Forwards.of_isLineClass {hx : obj a = X} {hy : obj b = Y} {f g : a ⟶ b}
    {L₁ : (hom f).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop}
    {L₂ : (hom g).carrier → (obj a).carrier ⊕ (obj b).carrier → Prop} {f' g' : X ⟶ Y}
    {L₁' : BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) f' →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop}
    {L₂' : BordismB.carrier (M := CobBicat.as X) (N := CobBicat.as Y) g' →
      (CobBicat.as X).carrier ⊕ (CobBicat.as Y).carrier → Prop}
    {i : K.bord hx hy f ≅ f'} {j : K.bord hx hy g ≅ g'} {η : f ⟶ g} {η' : f' ⟶ g'}
    (hi : K.Carries hx hy L₁ i L₁') (hj : K.Carries hx hy L₂ j L₂')
    (hη : (hom₂ η).IsLineClass L₁ L₂)
    (hη' : Class.IsLineClass (M := CobBicat.as X) (N := CobBicat.as Y) L₁' L₂' η')
    (h₁ : ∃ (φ : Tight X Y) (k : f' ≅ companion φ), IsLineMark L₁' k)
    (h₂ : ∃ (φ : Tight X Y) (k : g' ≅ companion φ), IsLineMark L₂' k) :
    K.Forwards hx hy i j η η' := by
  subst hx hy
  exact vcomp_eq_of_isLineClass (U := (show CobBicat m from obj a))
    (V := (show CobBicat m from obj b)) hi hj hη hη' h₁ h₂

omit K in
/-- A disjoint union of two cylinders of diffeomorphisms is a product. -/
theorem isProduct_homSum_companion {φ : Tight X Y} {ψ : Tight X' Y'} :
    ∃ u k, IsProduct (homSum (companion φ) (companion ψ)) u k :=
  ⟨_, _, (isProduct_ofDiffeoChart (φ.sum ψ).1 (φ.sum ψ).2).of_collars
    (companionSumDiffeo φ ψ).toDiffeomorph (companionSumDiffeo φ ψ).preserves
    (fun ⟨_, x⟩ => by rcases x with x | x <;> rfl)
    (fun ⟨_, x⟩ => by rcases x with x | x <;> rfl)⟩

end MonoidalCells

end BordismB
