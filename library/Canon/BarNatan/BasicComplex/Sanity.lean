/-
Tests of the basic complexes `Ω₁` and `Ω₂`.
-/
import Canon.BarNatan.BasicComplex
import Canon.BarNatan.CobordismDegree
import Canon.Lemmas.BarNatan.ShiftedCircle
import Canon.Lemmas.BarNatan.SingleDoubleIso

/-!
# Tests of the basic complexes

* The surface of genus one: it is a split followed by a merge, has Euler characteristic and
  degree `-2`, is not the cylinder, and Khovanov's topological field theory sends it to the map
  `1 ↦ 2X`, `X ↦ 0`; its class is a non-zero morphism from `○{m}` to `○{m + 2}`.
* The circles `○{m}` are not zero, and two of them are isomorphic only for equal shifts.
* `Ω₁` and `Ω₂` are basic, with their chain objects and the differential of `Ω₂`, and so is every
  complex isomorphic to a basic one.
* In every basic complex the chain objects are zero or circles, and between two non-zero chain
  objects the differential is the surface of genus one, which is not zero; the kind of a basic
  complex, its degree shift and its height are determined by it.
* Khovanov's topological field theory sends the differential of a basic complex with two
  non-zero chain objects to the map `1 ↦ 2X`, `X ↦ 0`, which tells the surface of genus one from
  the other surfaces of degree `-2` between two circles.
* Not basic: the zero complex, and two circles in consecutive heights with the zero
  differential, with the cylinder as differential, with twice the surface of genus one as
  differential, or with two surfaces of genus one, each with one boundary circle, as
  differential.
-/

namespace BarNatan.BasicComplexSanity

open CategoryTheory Limits HomologicalComplex Cobordism

/-- The formal complex underlying an isomorphism of formal complexes. -/
noncomputable def objIso {K L : Kom (Mat_ (ShiftedSmoothing 0))} (e : K ≅ L) : K.obj ≅ L.obj :=
  (ObjectProperty.ι _).mapIso e

/-- The differentials go up by one: the height `s + 1` follows the height `s`. -/
theorem upRel (s : ℤ) : (ComplexShape.up ℤ).Rel s (s + 1) :=
  rfl

/-- Two circles `○{m}` and `○{m + 2}` in the heights `s` and `s + 1` with the zero
differential. -/
noncomputable def twoCircles (m s : ℤ) : Kom (Mat_ (ShiftedSmoothing 0)) :=
  ⟨double (0 : ShiftedSmoothing.circle m ⟶ ShiftedSmoothing.circle (m + 2)) (upRel s),
    s, s + 1, fun r hr => isZero_double_X _ _ r (by omega) (by omega)⟩

/-- The formal complex all of whose chain objects are zero. -/
noncomputable def zeroComplex : Kom (Mat_ (ShiftedSmoothing 0)) :=
  ⟨HomologicalComplex.zero, 0, 0, fun _ _ => isZero_zero _⟩

/-- Two circles `○{m}` in the heights `s` and `s + 1` with the cylinder as differential. -/
noncomputable def cylinders (m s : ℤ) : Kom (Mat_ (ShiftedSmoothing 0)) :=
  ⟨double (𝟙 (ShiftedSmoothing.circle m)) (upRel s),
    s, s + 1, fun r hr => isZero_double_X _ _ r (by omega) (by omega)⟩

/-- Two circles `○{m}` and `○{m + 2}` in the heights `s` and `s + 1` with twice the surface of
genus one as differential. -/
noncomputable def doubledHandle (m s : ℤ) : Kom (Mat_ (ShiftedSmoothing 0)) :=
  ⟨double ((2 : ℤ) • ShiftedSmoothing.handle m) (upRel s),
    s, s + 1, fun r hr => isZero_double_X _ _ r (by omega) (by omega)⟩

/-- Two surfaces of genus one with one boundary circle each, one on the circle at the bottom and
one on the circle at the top: a cobordism from one circle to one circle that is not
connected. -/
def puncturedTori : Cobordism (Smoothing.circles 1) (Smoothing.circles 1) where
  rel := ⊥
  decRel := fun x y => inferInstanceAs (Decidable (x = y))
  rel_pair := fun q => q.elim0
  rel_pair' := fun q => q.elim0
  genus := fun _ => 1
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The two surfaces of genus one with one boundary circle each, as a morphism from `○{m}` to
`○{m + 2}`: like the connected surface of genus one, they are of degree `-2`. -/
noncomputable def puncturedToriHom (m : ℤ) :
    ShiftedSmoothing.circle m ⟶ ShiftedSmoothing.circle (m + 2) :=
  (Mat_.embedding (ShiftedSmoothing 0)).map
    (X := ShiftedSmoothing.mk (Smoothing.circles 1) m)
    (Y := ShiftedSmoothing.mk (Smoothing.circles 1) (m + 2))
    ⟨Cob3l.homMk puncturedTori, by
      have h := Cob3l.homMk_mem_homogeneous puncturedTori
      have e : puncturedTori.degree = m - (m + 2) :=
        (by decide : puncturedTori.degree = -2).trans (by ring)
      rwa [e] at h⟩

/-- Two circles `○{m}` and `○{m + 2}` in the heights `s` and `s + 1` with the two surfaces of
genus one with one boundary circle each as differential. -/
noncomputable def twoTori (m s : ℤ) : Kom (Mat_ (ShiftedSmoothing 0)) :=
  ⟨double (puncturedToriHom m) (upRel s),
    s, s + 1, fun r hr => isZero_double_X _ _ r (by omega) (by omega)⟩

/-! ### The surface of genus one -/

/-- The surface of genus one between two circles is a split of the circle in two followed by
the merge of the two circles. -/
theorem handle_eq_comp : Cobordism.handle = (elementary 2 1).comp (elementary 1 2) := by decide

/-- The surface of genus one between two circles has Euler characteristic `-2` and degree
`-2`. -/
theorem eulerChar_handle : Cobordism.handle.eulerChar = -2 ∧ Cobordism.handle.deg = -2 := by
  decide

/-- The surface of genus one between two circles is not the cylinder. -/
theorem handle_ne_id : Cobordism.handle ≠ Cobordism.id (Smoothing.circles 1) := by decide

/-- Khovanov's topological field theory sends the surface of genus one between two circles to
the map `1 ↦ 2X`, `X ↦ 0`: its only non-zero matrix entry is the entry `2` from the state in
which the circle carries `1` to the state in which it carries `X`. -/
theorem khovanovEntry_handle (S S' : Finset (Smoothing.circles 1).Loop) :
    khovanovEntry Cobordism.handle S S' = if S = ∅ ∧ S' = Finset.univ then 2 else 0 := by
  revert S S'
  decide

/-- The two surfaces of genus one with one boundary circle each have Euler characteristic `-2`
and degree `-2`, as the connected surface of genus one has, and they are not that surface. -/
theorem eulerChar_puncturedTori : puncturedTori.eulerChar = -2 ∧ puncturedTori.deg = -2 ∧
    puncturedTori ≠ Cobordism.handle := by
  decide

/-- Khovanov's topological field theory sends the two surfaces of genus one with one boundary
circle each to the map `1 ↦ 4X`, `X ↦ 0`. -/
theorem khovanovEntry_puncturedTori (S S' : Finset (Smoothing.circles 1).Loop) :
    khovanovEntry puncturedTori S S' = if S = ∅ ∧ S' = Finset.univ then 4 else 0 := by
  revert S S'
  decide

/-! ### The circles `○{m}` and the morphism between them -/

/-- The formal direct sum `○{m}` has one summand, the circle with the shift `m`. -/
theorem circle_X (m : ℤ) : (ShiftedSmoothing.circle m).X PUnit.unit =
    ShiftedSmoothing.mk (Smoothing.circles 1) m :=
  rfl

/-- The circle `○{m}` is not a zero object. -/
theorem not_isZero_circle (m : ℤ) : ¬ IsZero (ShiftedSmoothing.circle m) :=
  ShiftedSmoothing.not_isZero_embedding_obj _ m

/-- The degree shifts are not idle: `○{m}` and `○{m'}` are isomorphic only for `m = m'`. -/
theorem nonempty_circle_iso_iff (m m' : ℤ) :
    Nonempty (ShiftedSmoothing.circle m ≅ ShiftedSmoothing.circle m') ↔ m = m' :=
  ⟨fun ⟨e⟩ => ShiftedSmoothing.shift_eq_of_iso_embedding_obj e, fun h => h ▸ ⟨Iso.refl _⟩⟩

/-- The morphism from `○{m}` to `○{m + 2}` has one entry, the class of the surface of genus
one. -/
theorem handle_apply (m : ℤ) :
    (ShiftedSmoothing.handle m PUnit.unit PUnit.unit).1 = Cob3l.homMk Cobordism.handle :=
  rfl

/-- The surface of genus one is not zero modulo the local relations: the morphism from `○{m}`
to `○{m + 2}` is not zero. -/
theorem handle_ne_zero (m : ℤ) : ShiftedSmoothing.handle m ≠ 0 := by
  intro h
  have h1 : (ShiftedSmoothing.handle m PUnit.unit PUnit.unit).1 = 0 :=
    congrArg Subtype.val (congrFun (congrFun h PUnit.unit) PUnit.unit)
  exact Cob3l.homMk_ne_zero_of_khovanovEntry_ne (C := Cobordism.handle) ∅ Finset.univ
    (by decide) h1

/-! ### The complexes `Ω₁` and `Ω₂` -/

/-- The chain object of `Ω₁` in its height is the circle, and its other chain objects are
zero. -/
theorem omegaOne_X (m s : ℤ) :
    Nonempty ((omegaOne m s).obj.X s ≅ ShiftedSmoothing.circle m) ∧
      ∀ r : ℤ, r ≠ s → IsZero ((omegaOne m s).obj.X r) :=
  ⟨⟨singleObjXSelf _ s _⟩, fun r hr => isZero_single_obj_X _ s _ r hr⟩

/-- The chain objects of `Ω₂` in its two heights are the circles `○{m}` and `○{m + 2}`, and
its other chain objects are zero. -/
theorem omegaTwo_X (m s : ℤ) :
    Nonempty ((omegaTwo m s).obj.X s ≅ ShiftedSmoothing.circle m) ∧
      Nonempty ((omegaTwo m s).obj.X (s + 1) ≅ ShiftedSmoothing.circle (m + 2)) ∧
      ∀ r : ℤ, r ≠ s → r ≠ s + 1 → IsZero ((omegaTwo m s).obj.X r) :=
  ⟨⟨doubleXIso₀ (ShiftedSmoothing.handle m) (upRel s)⟩,
    ⟨doubleXIso₁ (ShiftedSmoothing.handle m) (upRel s) (by omega)⟩,
    fun r h₀ h₁ => isZero_double_X (ShiftedSmoothing.handle m) (upRel s) r h₀ h₁⟩

/-- The differential of `Ω₂` between its two heights is the surface of genus one, between the
circles that are its two chain objects. -/
theorem omegaTwo_d (m s : ℤ) :
    ∃ (a : (omegaTwo m s).obj.X s ≅ ShiftedSmoothing.circle m)
      (b : (omegaTwo m s).obj.X (s + 1) ≅ ShiftedSmoothing.circle (m + 2)),
      (omegaTwo m s).obj.d s (s + 1) = a.hom ≫ ShiftedSmoothing.handle m ≫ b.inv :=
  ⟨doubleXIso₀ (ShiftedSmoothing.handle m) (upRel s),
    doubleXIso₁ (ShiftedSmoothing.handle m) (upRel s) (by omega),
    double_d (ShiftedSmoothing.handle m) (upRel s) (by omega)⟩

/-- The differential of `Ω₂` between its two heights is not zero, and its other differentials
are zero. -/
theorem omegaTwo_d_ne_zero (m s : ℤ) : (omegaTwo m s).obj.d s (s + 1) ≠ 0 ∧
    ∀ r r' : ℤ, r ≠ s → (omegaTwo m s).obj.d r r' = 0 := by
  refine ⟨fun h0 => handle_ne_zero m ?_, fun r r' hr =>
    double_d_eq_zero₀ (ShiftedSmoothing.handle m) (upRel s) r r' hr⟩
  obtain ⟨a, b, hd⟩ := omegaTwo_d m s
  have h1 : a.hom ≫ ShiftedSmoothing.handle m ≫ b.inv = 0 := hd.symm.trans h0
  have h2 : ShiftedSmoothing.handle m ≫ b.inv = 0 := by
    rw [← a.inv_hom_id_assoc (ShiftedSmoothing.handle m ≫ b.inv), h1, comp_zero]
  rw [← Category.comp_id (ShiftedSmoothing.handle m), ← b.inv_hom_id, ← Category.assoc, h2,
    zero_comp]

/-! ### Basic complexes -/

/-- `Ω₁`, with any degree shift and in any height, is basic: its chain object in its height is
the circle, and its other chain objects are zero. -/
theorem isBasic_omegaOne (m s : ℤ) : IsBasic (omegaOne m s) ∧
    Nonempty ((omegaOne m s).obj.X s ≅ ShiftedSmoothing.circle m) ∧
      ∀ r : ℤ, r ≠ s → IsZero ((omegaOne m s).obj.X r) :=
  ⟨⟨m, s, Or.inl ⟨Iso.refl _⟩⟩, omegaOne_X m s⟩

/-- `Ω₂`, with any degree shift and in any height, is basic: its chain objects in its two
heights are the circles `○{m}` and `○{m + 2}`, and its other chain objects are zero. -/
theorem isBasic_omegaTwo (m s : ℤ) : IsBasic (omegaTwo m s) ∧
    Nonempty ((omegaTwo m s).obj.X s ≅ ShiftedSmoothing.circle m) ∧
      Nonempty ((omegaTwo m s).obj.X (s + 1) ≅ ShiftedSmoothing.circle (m + 2)) ∧
      ∀ r : ℤ, r ≠ s → r ≠ s + 1 → IsZero ((omegaTwo m s).obj.X r) :=
  ⟨⟨m, s, Or.inr ⟨Iso.refl _⟩⟩, omegaTwo_X m s⟩

/-- A complex isomorphic to a basic complex is basic. -/
theorem isBasic_of_iso {K L : Kom (Mat_ (ShiftedSmoothing 0))} (e : K ≅ L) (h : IsBasic L) :
    IsBasic K := by
  obtain ⟨m, s, ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩⟩ := h
  · exact ⟨m, s, Or.inl ⟨e ≪≫ f⟩⟩
  · exact ⟨m, s, Or.inr ⟨e ≪≫ f⟩⟩

/-- Every chain object of a basic complex is zero or a circle with a degree shift. -/
theorem isBasic_X {K : Kom (Mat_ (ShiftedSmoothing 0))} (h : IsBasic K) (r : ℤ) :
    IsZero (K.obj.X r) ∨ ∃ m : ℤ, Nonempty (K.obj.X r ≅ ShiftedSmoothing.circle m) := by
  obtain ⟨m, s, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩ := h
  · by_cases hr : r = s
    · subst hr
      exact Or.inr ⟨m, ⟨isoX (objIso e) r ≪≫ singleObjXSelf _ r _⟩⟩
    · exact Or.inl ((isZero_single_obj_X _ s _ r hr).of_iso (isoX (objIso e) r))
  · by_cases h₀ : r = s
    · subst h₀
      exact Or.inr ⟨m, ⟨isoX (objIso e) r ≪≫
        doubleXIso₀ (ShiftedSmoothing.handle m) (upRel r)⟩⟩
    · by_cases h₁ : r = s + 1
      · subst h₁
        exact Or.inr ⟨m + 2, ⟨isoX (objIso e) (s + 1) ≪≫
          doubleXIso₁ (ShiftedSmoothing.handle m) (upRel s) (by omega)⟩⟩
      · exact Or.inl ((isZero_double_X (ShiftedSmoothing.handle m) (upRel s) r h₀ h₁).of_iso
          (isoX (objIso e) r))

/-- In a basic complex with non-zero chain objects in two consecutive heights, the differential
between them is not zero: the two chain objects are circles whose degree shifts differ by `2`,
and the differential is the surface of genus one between them. -/
theorem isBasic_d {K : Kom (Mat_ (ShiftedSmoothing 0))} (h : IsBasic K) (s : ℤ)
    (h₀ : ¬ IsZero (K.obj.X s)) (h₁ : ¬ IsZero (K.obj.X (s + 1))) :
    K.obj.d s (s + 1) ≠ 0 ∧
      ∃ (m : ℤ) (a : K.obj.X s ≅ ShiftedSmoothing.circle m)
        (b : K.obj.X (s + 1) ≅ ShiftedSmoothing.circle (m + 2)),
        K.obj.d s (s + 1) = a.hom ≫ ShiftedSmoothing.handle m ≫ b.inv := by
  obtain ⟨m, t, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩ := h
  · exfalso
    by_cases hs : s = t
    · exact h₁ ((isZero_single_obj_X _ t _ (s + 1) (by omega)).of_iso
        (isoX (objIso e) (s + 1)))
    · exact h₀ ((isZero_single_obj_X _ t _ s hs).of_iso (isoX (objIso e) s))
  · have hst : s = t := by
      by_contra hne
      by_cases hs : s = t + 1
      · exact h₁ ((isZero_double_X (ShiftedSmoothing.handle m) (upRel t) (s + 1) (by omega)
          (by omega)).of_iso (isoX (objIso e) (s + 1)))
      · exact h₀ ((isZero_double_X (ShiftedSmoothing.handle m) (upRel t) s hne hs).of_iso
          (isoX (objIso e) s))
    subst hst
    have hc : (isoX (objIso e) s).hom ≫ (omegaTwo m s).obj.d s (s + 1) =
        K.obj.d s (s + 1) ≫ (isoX (objIso e) (s + 1)).hom := (objIso e).hom.comm s (s + 1)
    have hK : K.obj.d s (s + 1) = (isoX (objIso e) s).hom ≫
        (omegaTwo m s).obj.d s (s + 1) ≫ (isoX (objIso e) (s + 1)).inv := by
      rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨a, b, hd⟩ := omegaTwo_d m s
    refine ⟨fun h0 => (omegaTwo_d_ne_zero m s).1 ?_,
      m, isoX (objIso e) s ≪≫ a, isoX (objIso e) (s + 1) ≪≫ b, ?_⟩
    · rw [← (isoX (objIso e) s).inv_hom_id_assoc ((omegaTwo m s).obj.d s (s + 1)), hc, h0,
        zero_comp, comp_zero]
    · rw [hK, hd, Iso.trans_hom, Iso.trans_inv]
      simp only [Category.assoc]

/-- The degree shift and the height of `Ω₁` are determined by the complex. -/
theorem nonempty_omegaOne_iso_iff (m s m' s' : ℤ) :
    Nonempty (omegaOne m s ≅ omegaOne m' s') ↔ m = m' ∧ s = s' := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨hm, hs⟩ => hm ▸ hs ▸ ⟨Iso.refl _⟩⟩
  obtain rfl : s = s' := eq_of_single_iso_single (not_isZero_circle m) (objIso e)
  exact ⟨(nonempty_circle_iso_iff m m').1 (nonempty_iso_of_single_iso_single (objIso e)), rfl⟩

/-- The degree shift and the height of `Ω₂` are determined by the complex. -/
theorem nonempty_omegaTwo_iso_iff (m s m' s' : ℤ) :
    Nonempty (omegaTwo m s ≅ omegaTwo m' s') ↔ m = m' ∧ s = s' := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨hm, hs⟩ => hm ▸ hs ▸ ⟨Iso.refl _⟩⟩
  have hpos := eq_or_eq_of_double_iso_double (not_isZero_circle m) (not_isZero_circle (m + 2))
    (ShiftedSmoothing.handle m) (ShiftedSmoothing.handle m')
    (upRel s)
    (upRel s') (by omega) (objIso e)
  obtain rfl : s = s' := by omega
  exact ⟨(nonempty_circle_iso_iff m m').1
    (double_iso_double (upRel s) (by omega)
      (objIso e)).1, rfl⟩

/-- No complex is both an `Ω₁` and an `Ω₂`. -/
theorem not_nonempty_omegaOne_iso_omegaTwo (m s m' s' : ℤ) :
    ¬ Nonempty (omegaOne m s ≅ omegaTwo m' s') := fun ⟨e⟩ =>
  not_nonempty_single_iso_double (not_isZero_circle m') (not_isZero_circle (m' + 2))
    (ShiftedSmoothing.handle m') (upRel s') (by omega)
    ⟨objIso e⟩

/-- The kind of a basic complex, its degree shift and its height are determined by it. -/
theorem isBasic_unique {K : Kom (Mat_ (ShiftedSmoothing 0))} (h : IsBasic K) :
    (∃! p : ℤ × ℤ, Nonempty (K ≅ omegaOne p.1 p.2) ∨ Nonempty (K ≅ omegaTwo p.1 p.2)) ∧
      ¬ ((∃ m s, Nonempty (K ≅ omegaOne m s)) ∧ ∃ m s, Nonempty (K ≅ omegaTwo m s)) := by
  have hmix : ∀ m s m' s', Nonempty (K ≅ omegaOne m s) → Nonempty (K ≅ omegaTwo m' s') →
      False := fun m s m' s' ⟨e⟩ ⟨e'⟩ =>
    not_nonempty_omegaOne_iso_omegaTwo m s m' s' ⟨e.symm ≪≫ e'⟩
  refine ⟨?_, fun ⟨⟨m, s, h₁⟩, ⟨m', s', h₂⟩⟩ => hmix m s m' s' h₁ h₂⟩
  obtain ⟨m, s, hK⟩ := h
  refine ⟨(m, s), hK, ?_⟩
  rintro ⟨m', s'⟩ hK'
  dsimp only at hK'
  rcases hK with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> rcases hK' with ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩
  · obtain ⟨rfl, rfl⟩ := (nonempty_omegaOne_iso_iff m' s' m s).1 ⟨e'.symm ≪≫ e⟩
    rfl
  · exact (hmix m s m' s' ⟨e⟩ ⟨e'⟩).elim
  · exact (hmix m' s' m s ⟨e'⟩ ⟨e⟩).elim
  · obtain ⟨rfl, rfl⟩ := (nonempty_omegaTwo_iso_iff m' s' m s).1 ⟨e'.symm ≪≫ e⟩
    rfl

/-- The zero complex is not basic. -/
theorem not_isBasic_zeroComplex : ¬ IsBasic zeroComplex := by
  rintro ⟨m, s, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
  · exact not_isZero_circle m ((isZero_zero _).of_iso
      ((singleObjXSelf _ s _).symm ≪≫ isoX (objIso e).symm s))
  · exact not_isZero_circle m ((isZero_zero _).of_iso
      ((doubleXIso₀ (ShiftedSmoothing.handle m) (upRel s)).symm ≪≫ isoX (objIso e).symm s))

/-- Two circles in consecutive heights with the zero differential do not make up a basic
complex: there are two non-zero chain objects, and the differential of `Ω₂` is not zero. -/
theorem not_isBasic_twoCircles (m s : ℤ) : ¬ IsBasic (twoCircles m s) := by
  rintro ⟨m', s', ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
  · exact not_nonempty_single_iso_double (not_isZero_circle m) (not_isZero_circle (m + 2)) 0
      (upRel s) (by omega) ⟨(objIso e).symm⟩
  · have hpos := eq_or_eq_of_double_iso_double (not_isZero_circle m)
      (not_isZero_circle (m + 2)) 0 (ShiftedSmoothing.handle m')
      (upRel s)
      (upRel s') (by omega) (objIso e)
    obtain rfl : s = s' := by omega
    exact handle_ne_zero m' (eq_zero_of_double_iso_double
      (upRel s) (by omega) (objIso e) rfl)

/-- Two circles in consecutive heights with the cylinder as differential do not make up a basic
complex: the degree shifts of the two circles of `Ω₂` differ by `2`. -/
theorem not_isBasic_cylinders (m s : ℤ) : ¬ IsBasic (cylinders m s) := by
  rintro ⟨m', s', ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
  · exact not_nonempty_single_iso_double (not_isZero_circle m) (not_isZero_circle m)
      (𝟙 (ShiftedSmoothing.circle m)) (upRel s) (by omega) ⟨(objIso e).symm⟩
  · have hpos := eq_or_eq_of_double_iso_double (not_isZero_circle m) (not_isZero_circle m)
      (𝟙 (ShiftedSmoothing.circle m)) (ShiftedSmoothing.handle m') (upRel s) (upRel s')
      (by omega) (objIso e)
    obtain rfl : s = s' := by omega
    obtain ⟨⟨e₀⟩, ⟨e₁⟩, -⟩ := double_iso_double (upRel s) (by omega) (objIso e)
    have h0 := (nonempty_circle_iso_iff m m').1 ⟨e₀⟩
    have h1 := (nonempty_circle_iso_iff m (m' + 2)).1 ⟨e₁⟩
    omega

/-- If two circles `○{m}` and `○{m + 2}` in the heights `s` and `s + 1` with the differential
`φ` make up a complex isomorphic to `Ω₂`, with any degree shift and in any height, then `φ`
differs from the surface of genus one by invertible morphisms of degree `0` of the circle. -/
theorem exists_comp_eq_of_iso_omegaTwo {m s m' s' : ℤ}
    {φ : ShiftedSmoothing.circle m ⟶ ShiftedSmoothing.circle (m + 2)}
    (e : double φ (upRel s) ≅ (omegaTwo m' s').obj) :
    ∃ f f' g : Cob3l.of (Smoothing.circles 1) ⟶ Cob3l.of (Smoothing.circles 1),
      f ∈ Cob3l.homogeneous (Smoothing.circles 1) (Smoothing.circles 1) 0 ∧
        f ≫ f' = 𝟙 (Cob3l.of (Smoothing.circles 1)) ∧
        (φ PUnit.unit PUnit.unit).1 ≫ g = f ≫ Cob3l.homMk Cobordism.handle := by
  have hpos := eq_or_eq_of_double_iso_double (not_isZero_circle m) (not_isZero_circle (m + 2))
    φ (ShiftedSmoothing.handle m') (upRel s) (upRel s') (by omega) e
  obtain rfl : s = s' := by omega
  obtain ⟨a, b, hab⟩ := exists_iso_comm_of_double_iso_double (upRel s) (by omega) e
  obtain rfl : m = m' := (nonempty_circle_iso_iff m m').1 ⟨a⟩
  -- the entries of the morphisms between the formal direct sums with one summand
  have h1 : (φ ≫ b.hom) PUnit.unit PUnit.unit =
      (a.hom ≫ ShiftedSmoothing.handle m) PUnit.unit PUnit.unit :=
    congrFun (congrFun hab PUnit.unit) PUnit.unit
  have h2 : (φ ≫ b.hom) PUnit.unit PUnit.unit =
      φ PUnit.unit PUnit.unit ≫ b.hom PUnit.unit PUnit.unit :=
    (Mat_.comp_apply φ b.hom PUnit.unit PUnit.unit).trans
      (Fintype.sum_eq_single PUnit.unit fun x hx => (hx rfl).elim)
  have h3 : (a.hom ≫ ShiftedSmoothing.handle m) PUnit.unit PUnit.unit =
      a.hom PUnit.unit PUnit.unit ≫ ShiftedSmoothing.handle m PUnit.unit PUnit.unit :=
    (Mat_.comp_apply a.hom (ShiftedSmoothing.handle m) PUnit.unit PUnit.unit).trans
      (Fintype.sum_eq_single PUnit.unit fun x hx => (hx rfl).elim)
  have h4 : (a.hom ≫ a.inv) PUnit.unit PUnit.unit =
      a.hom PUnit.unit PUnit.unit ≫ a.inv PUnit.unit PUnit.unit :=
    (Mat_.comp_apply a.hom a.inv PUnit.unit PUnit.unit).trans
      (Fintype.sum_eq_single PUnit.unit fun x hx => (hx rfl).elim)
  have h5 : (a.hom ≫ a.inv) PUnit.unit PUnit.unit =
      𝟙 (ShiftedSmoothing.mk (Smoothing.circles 1) m) :=
    (congrFun (congrFun a.hom_inv_id PUnit.unit) PUnit.unit).trans
      (Mat_.id_apply_self (ShiftedSmoothing.circle m) PUnit.unit)
  -- the same in `Cob³/l`
  refine ⟨(a.hom PUnit.unit PUnit.unit).1, (a.inv PUnit.unit PUnit.unit).1,
    (b.hom PUnit.unit PUnit.unit).1, ?_, congrArg Subtype.val (h4.symm.trans h5),
    congrArg Subtype.val (h2.symm.trans (h1.trans h3))⟩
  have h : (a.hom PUnit.unit PUnit.unit).1 ∈
      Cob3l.homogeneous (Smoothing.circles 1) (Smoothing.circles 1) (m - m) :=
    (a.hom PUnit.unit PUnit.unit).2
  rwa [sub_self] at h

/-- Two circles in consecutive heights with twice the surface of genus one as differential do
not make up a basic complex: over the integers the surface of genus one is not twice a morphism
that differs from it by isomorphisms of the two circles. -/
theorem not_isBasic_doubledHandle (m s : ℤ) : ¬ IsBasic (doubledHandle m s) := by
  rintro ⟨m', s', ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
  · exact not_nonempty_single_iso_double (not_isZero_circle m) (not_isZero_circle (m + 2))
      ((2 : ℤ) • ShiftedSmoothing.handle m) (upRel s) (by omega) ⟨(objIso e).symm⟩
  · obtain ⟨f, f', g, hf, hff', h⟩ := exists_comp_eq_of_iso_omegaTwo
      (φ := (2 : ℤ) • ShiftedSmoothing.handle m) (objIso e)
    refine Cob3l.comp_ne_comp_of_not_dvd (S₀ := ∅) (S₁ := Finset.univ) (c := 2) (c' := 4)
      (Cob3l.homMk Cobordism.handle) ((2 : ℤ) • Cob3l.homMk Cobordism.handle)
      (fun T T' => (Cob3l.khovanovCoeff_homMk _ T T').trans (khovanovEntry_handle T T'))
      (fun T T' => ?_) (by decide) (by decide) f f' g hf hff' h
    rw [Cob3l.khovanovCoeff_zsmul, Cob3l.khovanovCoeff_homMk, khovanovEntry_handle]
    split_ifs <;> rfl

/-- Two circles in consecutive heights with the two surfaces of genus one with one boundary
circle each as differential do not make up a basic complex: that surface also has degree `-2`,
but it is not connected, and Khovanov's topological field theory sends it to `1 ↦ 4X`, which
differs from `1 ↦ 2X` by no isomorphisms of the two circles. -/
theorem not_isBasic_twoTori (m s : ℤ) : ¬ IsBasic (twoTori m s) := by
  rintro ⟨m', s', ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩
  · exact not_nonempty_single_iso_double (not_isZero_circle m) (not_isZero_circle (m + 2))
      (puncturedToriHom m) (upRel s) (by omega) ⟨(objIso e).symm⟩
  · obtain ⟨f, f', g, hf, hff', h⟩ := exists_comp_eq_of_iso_omegaTwo
      (φ := puncturedToriHom m) (objIso e)
    exact Cob3l.comp_ne_comp_of_not_dvd (S₀ := ∅) (S₁ := Finset.univ) (c := 2) (c' := 4)
      (Cob3l.homMk Cobordism.handle) (Cob3l.homMk puncturedTori)
      (fun T T' => (Cob3l.khovanovCoeff_homMk _ T T').trans (khovanovEntry_handle T T'))
      (fun T T' => (Cob3l.khovanovCoeff_homMk _ T T').trans (khovanovEntry_puncturedTori T T'))
      (by decide) (by decide) f f' g hf hff' h

/-- Khovanov's topological field theory tells the differential of a basic complex from the
other surfaces of degree `-2` between two circles: in a basic complex with non-zero chain
objects in two consecutive heights, these are circles `○{m}` and `○{m + 2}`, and the matrix of
the differential between them has the one non-zero entry `2`, from the state in which the circle
carries `1` to the state in which it carries `X`. -/
theorem isBasic_d_khovanovCoeff {K : Kom (Mat_ (ShiftedSmoothing 0))} (h : IsBasic K) (s : ℤ)
    (h₀ : ¬ IsZero (K.obj.X s)) (h₁ : ¬ IsZero (K.obj.X (s + 1))) :
    ∃ (m : ℤ) (a : K.obj.X s ≅ ShiftedSmoothing.circle m)
      (b : K.obj.X (s + 1) ≅ ShiftedSmoothing.circle (m + 2)),
      ∀ S S' : Finset (Smoothing.circles 1).Loop,
        Cob3l.khovanovCoeff ((a.inv ≫ K.obj.d s (s + 1) ≫ b.hom) PUnit.unit PUnit.unit).1 S S' =
          if S = ∅ ∧ S' = Finset.univ then 2 else 0 := by
  obtain ⟨-, m, a, b, hd⟩ := isBasic_d h s h₀ h₁
  refine ⟨m, a, b, fun S S' => ?_⟩
  have e : a.inv ≫ K.obj.d s (s + 1) ≫ b.hom = ShiftedSmoothing.handle m := by
    rw [hd]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact (congrArg (fun φ : ShiftedSmoothing.circle m ⟶ ShiftedSmoothing.circle (m + 2) =>
      Cob3l.khovanovCoeff (φ PUnit.unit PUnit.unit).1 S S') e).trans
    ((Cob3l.khovanovCoeff_homMk Cobordism.handle S S').trans (khovanovEntry_handle S S'))

end BarNatan.BasicComplexSanity
