/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.FiberedCategory.CartesianAlong

/-!
# Cartesian arrows by components

Let the fibres of `π : 𝒳 ⥤ 𝒮` be the products of the fibres of functors `π k`, compatibly with
cocartesian arrows.  Then an arrow is cartesian exactly when its components are, so a square of the
base preserves cartesian arrows if it does so for each `π k`.  This holds in particular if two
opposite sides of the square are equivalences for `π k`.

## Main definitions and results

* `CategoryTheory.Functor.IsFibreProduct`: the fibres are products.
* `CategoryTheory.Functor.IsFibreProduct.of_models`: a criterion by models of the fibres.
* `CategoryTheory.Functor.IsFibreProduct.isCartesian_iff`
* `CategoryTheory.Functor.IsFibreProduct.preservesCartesianAlong`
* `CategoryTheory.Functor.IsInvertibleAlong`: the arrows that act as equivalences.
* `CategoryTheory.Functor.IsInvertibleAlong.preservesCartesianAlong`,
  `CategoryTheory.Functor.IsInvertibleAlong.preservesCartesianAlong_vertical`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]

section Product

variable {K : Type w} {𝒴 : K → Type u₃} [∀ k, Category.{v₃} (𝒴 k)]

/-- The functors `T k` over `𝒮` make the fibres of `π` products of those of the `ρ k`. -/
structure IsFibreProduct (π : 𝒳 ⥤ 𝒮) (ρ : ∀ k, 𝒴 k ⥤ 𝒮) (T : ∀ k, 𝒳 ⥤ 𝒴 k) : Prop where
  /-- The functors lie over the base. -/
  isHomLift {R S : 𝒮} {f : R ⟶ S} {a b : 𝒳} (φ : a ⟶ b) (h : π.IsHomLift f φ) (k : K) :
    (ρ k).IsHomLift f ((T k).map φ)
  /-- They keep cocartesian arrows. -/
  isStronglyCocartesian {R S : 𝒮} {f : R ⟶ S} {a b : 𝒳} (φ : a ⟶ b)
    (h : π.IsStronglyCocartesian f φ) (k : K) : (ρ k).IsStronglyCocartesian f ((T k).map φ)
  /-- Vertical arrows are families of vertical arrows. -/
  existsUnique {R : 𝒮} {a b : 𝒳} (ha : π.obj a = R) (hb : π.obj b = R)
    (g : ∀ k, (T k).obj a ⟶ (T k).obj b) (hg : ∀ k, (ρ k).IsHomLift (𝟙 R) (g k)) :
    ∃! h : a ⟶ b, π.IsHomLift (𝟙 R) h ∧ ∀ k, (T k).map h = g k
  /-- Families of objects come from objects. -/
  exists_obj {R : 𝒮} (x : ∀ k, 𝒴 k) (hx : ∀ k, (ρ k).obj (x k) = R) :
    ∃ a : 𝒳, π.obj a = R ∧ ∀ k, ∃ i : (T k).obj a ≅ x k, (ρ k).IsHomLift (𝟙 R) i.hom

namespace IsFibreProduct

variable {π : 𝒳 ⥤ 𝒮} {ρ : ∀ k, 𝒴 k ⥤ 𝒮} {T : ∀ k, 𝒳 ⥤ 𝒴 k} (h : IsFibreProduct π ρ T)
  (hπ : π.HasCocartesianLifts) {R S R' S' : 𝒮} {f : R ⟶ S}
include h hπ

/-- Arrows over an arrow of the base are families of such arrows. -/
theorem existsUnique_lift {a b : 𝒳} (ha : π.obj a = R) (hb : π.obj b = S)
    (g : ∀ k, (T k).obj a ⟶ (T k).obj b) (hg : ∀ k, (ρ k).IsHomLift f (g k)) :
    ∃! r : a ⟶ b, π.IsHomLift f r ∧ ∀ k, (T k).map r = g k := by
  obtain ⟨m, χ, hχ⟩ := hπ.exists_lift f ha
  have hT := h.isStronglyCocartesian χ hχ
  obtain ⟨r, ⟨hr, hr'⟩, hu⟩ := h.existsUnique (IsHomLift.codomain_eq π f χ) hb
    (fun k => IsStronglyCocartesian.map (ρ k) f ((T k).map χ) (g := 𝟙 S)
      (Category.comp_id f).symm (g k)) fun k => inferInstance
  refine ⟨χ ≫ r, ⟨isHomLift_comp_of_id_right χ r, fun k => ?_⟩, fun s ⟨hs, hs'⟩ => ?_⟩
  · rw [(T k).map_comp, hr', IsStronglyCocartesian.fac]
  · rw [← IsStronglyCocartesian.fac π f χ (g := 𝟙 S) (Category.comp_id f).symm s]
    refine congrArg (χ ≫ ·) (hu _ ⟨inferInstance, fun k => ?_⟩)
    have := h.isHomLift (f := 𝟙 S)
      (IsStronglyCocartesian.map π f χ (g := 𝟙 S) (Category.comp_id f).symm s) inferInstance k
    exact IsStronglyCocartesian.map_uniq (ρ k) f ((T k).map χ) _ _ _
      (by rw [← (T k).map_comp, IsStronglyCocartesian.fac, hs'])

/-- An arrow is cartesian if its components are. -/
theorem isCartesian_of_forall {a c : 𝒳} (φ : a ⟶ c) (hφ : π.IsHomLift f φ)
    (hT : ∀ k, (ρ k).IsCartesian f ((T k).map φ)) : π.IsCartesian f φ := by
  refine { universal_property := fun {b} κ hκ => ?_ }
  have hb := IsHomLift.domain_eq π f κ
  have hk := h.isHomLift κ hκ
  obtain ⟨r, ⟨hr, hr'⟩, hu⟩ := h.existsUnique hb (IsHomLift.domain_eq π f φ)
    (fun k => IsCartesian.map (ρ k) f ((T k).map φ) ((T k).map κ)) fun k => inferInstance
  refine ⟨r, ⟨hr, (h.existsUnique_lift hπ hb (IsHomLift.codomain_eq π f φ)
    (fun k => (T k).map κ) hk).unique ⟨isHomLift_comp_of_id_left r φ, fun k => ?_⟩
      ⟨hκ, fun k => rfl⟩⟩, fun s ⟨hs, hs'⟩ => hu s ⟨hs, fun k => ?_⟩⟩
  · rw [(T k).map_comp, hr', IsCartesian.fac]
  · have := h.isHomLift s hs k
    exact IsCartesian.map_uniq (ρ k) f ((T k).map φ) _ _ (by rw [← (T k).map_comp, hs'])

/-- The components of a cartesian arrow are cartesian. -/
theorem isCartesian_map {a c : 𝒳} (φ : a ⟶ c) (hφ : π.IsCartesian f φ) (k : K) :
    (ρ k).IsCartesian f ((T k).map φ) := by
  classical
  have hl := h.isHomLift (f := f) φ inferInstance
  have := hl k
  refine { universal_property := fun {x} κ hκ => ?_ }
  have ha := IsHomLift.domain_eq π f φ
  obtain ⟨b, hb, hi⟩ := h.exists_obj (R := R)
    (Function.update (fun j => (T j).obj a) k x) fun j => by
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self]
        exact IsHomLift.domain_eq (ρ j) f κ
      · rw [Function.update_of_ne hj]
        exact IsHomLift.domain_eq (ρ j) f ((T j).map φ)
  obtain ⟨i, hik⟩ : ∃ i : (T k).obj b ≅ x, (ρ k).IsHomLift (𝟙 R) i.hom := by
    have := hi k
    rwa [Function.update_self] at this
  have ho (j : K) (hj : j ≠ k) : ∃ i : (T j).obj b ⟶ (T j).obj a, (ρ j).IsHomLift (𝟙 R) i := by
    have := hi j
    rw [Function.update_of_ne hj] at this
    exact ⟨this.choose.hom, this.choose_spec⟩
  -- a family of arrows with a given member
  have ext {T₀ : 𝒮} {f₀ : R ⟶ T₀} {d : 𝒳} (g : ∀ j, j ≠ k → ((T j).obj b ⟶ (T j).obj d))
      (hg : ∀ j hj, (ρ j).IsHomLift f₀ (g j hj)) (g₀ : (T k).obj b ⟶ (T k).obj d)
      (hg₀ : (ρ k).IsHomLift f₀ g₀) : ∃ G : ∀ j, (T j).obj b ⟶ (T j).obj d,
        (∀ j, (ρ j).IsHomLift f₀ (G j)) ∧ (∀ j hj, G j = g j hj) ∧ G k = g₀ := by
    refine ⟨fun j => if hj : j = k then hj ▸ g₀ else g j hj, fun j => ?_, fun j hj => dif_neg hj,
      dif_pos rfl⟩
    by_cases hj : j = k
    · subst hj
      simpa using hg₀
    · simpa [hj] using hg j hj
  choose o ho using ho
  have hiκ : (ρ k).IsHomLift f (i.hom ≫ κ) := isHomLift_comp_of_id_left _ _
  obtain ⟨G, hG, -, hGk⟩ := ext (fun j hj => o j hj ≫ (T j).map φ)
    (fun j hj => have := ho j hj; have := hl j; isHomLift_comp_of_id_left _ _) (i.hom ≫ κ) hiκ
  have hc := IsHomLift.codomain_eq π f φ
  obtain ⟨κ', ⟨hκ', hκ''⟩, -⟩ := h.existsUnique_lift hπ hb hc G hG
  let r := IsCartesian.map π f φ κ'
  have hr : r ≫ φ = κ' := IsCartesian.fac π f φ κ'
  have hrl := h.isHomLift (f := 𝟙 R) r inferInstance
  have := hrl k
  have : (ρ k).IsHomLift (𝟙 R) i.inv := IsHomLift.lift_id_inv (ρ k) R i
  refine ⟨i.inv ≫ (T k).map r, ⟨isHomLift_id_comp _ _, ?_⟩, fun s ⟨hs, hs'⟩ => ?_⟩
  · rw [Category.assoc, ← (T k).map_comp, hr, hκ'', hGk, i.inv_hom_id_assoc]
  obtain ⟨G', hG', hGj, hGk'⟩ := ext (fun j _ => (T j).map r) (fun j _ => hrl j) (i.hom ≫ s)
    (isHomLift_id_comp _ _)
  obtain ⟨r', ⟨hr₁, hr₂⟩, -⟩ := h.existsUnique hb ha G' hG'
  have : r' = r := by
    refine IsCartesian.ext π f φ _ _ ((h.existsUnique_lift hπ hb hc G hG).unique
      ⟨isHomLift_comp_of_id_left r' φ, fun j => ?_⟩ ⟨hr ▸ hκ', fun j => by rw [hr, hκ'']⟩)
    by_cases hj : j = k
    · subst hj
      rw [(T j).map_comp, hr₂, hGk', hGk, Category.assoc, hs']
    · rw [(T j).map_comp, hr₂, hGj j hj, ← (T j).map_comp, hr, hκ'']
  rw [← this, hr₂, hGk', i.inv_hom_id_assoc]

/-- **An arrow is cartesian exactly when its components are.** -/
theorem isCartesian_iff {a c : 𝒳} (φ : a ⟶ c) (hφ : π.IsHomLift f φ) :
    π.IsCartesian f φ ↔ ∀ k, (ρ k).IsCartesian f ((T k).map φ) :=
  ⟨h.isCartesian_map hπ φ, h.isCartesian_of_forall hπ φ hφ⟩

/-- **Squares preserve cartesian arrows by components.** -/
theorem preservesCartesianAlong {u : R ⟶ R'} {v : S ⟶ S'} {f' : R' ⟶ S'}
    (hk : ∀ k, (ρ k).PreservesCartesianAlong f u v f') : π.PreservesCartesianAlong f u v f' :=
  fun _ _ φ hφ _ _ χa χc φ₁ hχa hχc hφ₁ hs => h.isCartesian_of_forall hπ φ₁ hφ₁ fun k =>
    hk k _ (h.isCartesian_map hπ φ hφ k) ((T k).map χa) ((T k).map χc) _
      (h.isStronglyCocartesian χa hχa k) (h.isStronglyCocartesian χc hχc k)
      (h.isHomLift φ₁ hφ₁ k) (by rw [← (T k).map_comp, hs, (T k).map_comp])

end IsFibreProduct

universe v₄ v₅ u₄ u₅ in
/-- The fibres are products if models of them are. -/
theorem IsFibreProduct.of_models {π : 𝒳 ⥤ 𝒮} {ρ : ∀ k, 𝒴 k ⥤ 𝒮} {T : ∀ k, 𝒳 ⥤ 𝒴 k}
    (hl : ∀ {R S : 𝒮} {f : R ⟶ S} {a b : 𝒳} (φ : a ⟶ b), π.IsHomLift f φ →
      ∀ k, (ρ k).IsHomLift f ((T k).map φ))
    (hc : ∀ {R S : 𝒮} {f : R ⟶ S} {a b : 𝒳} (φ : a ⟶ b), π.IsStronglyCocartesian f φ →
      ∀ k, (ρ k).IsStronglyCocartesian f ((T k).map φ))
    {A : 𝒮 → Type u₄} [∀ R, Category.{v₄} (A R)] {ι : ∀ R, A R ⥤ 𝒳}
    (hι : ∀ R, π.IsFibreModel R (ι R))
    {B : K → 𝒮 → Type u₅} [∀ k R, Category.{v₅} (B k R)] {ι' : ∀ k R, B k R ⥤ 𝒴 k}
    (hι' : ∀ k R, (ρ k).IsFibreModel R (ι' k R)) {G : ∀ R k, A R ⥤ B k R}
    (hG : ∀ R k, G R k ⋙ ι' k R = ι R ⋙ T k) (h : ∀ R, (Functor.pi' (G R)).IsEquivalence) :
    IsFibreProduct π ρ T := by
  let e R k : G R k ⋙ ι' k R ≅ ι R ⋙ T k := eqToIso (hG R k)
  have he R k x : (ρ k).IsHomLift (𝟙 R) ((e R k).hom.app x) := by
    have := (hι' k R).isHomLift (𝟙 ((G R k).obj x))
    have := IsHomLift.domain_eq (ρ k) (𝟙 R) ((ι' k R).map (𝟙 ((G R k).obj x)))
    simp only [e, eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_domain_lift_id _ this
  have he' R k x : (ρ k).IsHomLift (𝟙 R) ((e R k).inv.app x) :=
    have : (ρ k).IsHomLift (𝟙 R) ((e R k).app x).hom := he R k x
    IsHomLift.lift_id_inv (ρ k) R ((e R k).app x)
  have nat {R} k {x y : A R} (n : x ⟶ y) : (ι' k R).map ((G R k).map n) =
      (e R k).hom.app x ≫ (T k).map ((ι R).map n) ≫ (e R k).inv.app y := by
    have := (e R k).hom.naturality_assoc n ((e R k).inv.app y)
    rw [Iso.hom_inv_id_app, Category.comp_id] at this
    exact this
  refine ⟨hl, hc, fun {R a b} ha hb g hg => ?_, fun {R} x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := (hι R).exists_obj_eq a ha
    obtain ⟨y, rfl⟩ := (hι R).exists_obj_eq b hb
    choose m hm using fun k => (hι' k R).exists_map_eq
      ((e R k).hom.app x ≫ g k ≫ (e R k).inv.app y)
      (have := he R k x; have := he' R k y; have := hg k
       have : (ρ k).IsHomLift (𝟙 R) (g k ≫ (e R k).inv.app y) := isHomLift_id_comp _ _
       isHomLift_id_comp _ _)
    obtain ⟨n, hn⟩ := (Functor.pi' (G R)).map_surjective (X := x) (Y := y) m
    have hn' k : (G R k).map n = m k := congrFun hn k
    refine ⟨(ι R).map n, ⟨(hι R).isHomLift n, fun k => ?_⟩, fun r ⟨hr, hr'⟩ => ?_⟩
    · have := (nat k n).symm.trans ((congrArg _ (hn' k)).trans (hm k))
      rw [← Category.assoc, ← Category.assoc, cancel_mono, cancel_epi] at this
      exact this
    · obtain ⟨n', rfl⟩ := (hι R).exists_map_eq r hr
      refine congrArg _ ((Functor.pi' (G R)).map_injective (funext fun k =>
        (hι' k R).map_injective ?_))
      change (ι' k R).map ((G R k).map n') = (ι' k R).map ((G R k).map n)
      rw [nat, hr', hn', hm]
  · choose z hz using fun k => (hι' k R).exists_obj_eq (x k) (hx k)
    obtain rfl : x = fun k => (ι' k R).obj (z k) := funext hz
    let i := (Functor.pi' (G R)).objObjPreimageIso z
    let y := (Functor.pi' (G R)).objPreimage z
    have := (hι R).isHomLift (𝟙 y)
    let j k : (G R k).obj y ≅ z k := Pi.isoApp i k
    refine ⟨(ι R).obj y, IsHomLift.domain_eq π (𝟙 R) ((ι R).map (𝟙 y)), fun k =>
      ⟨((e R k).app y).symm ≪≫ (ι' k R).mapIso (j k), ?_⟩⟩
    have := he' R k y
    have := (hι' k R).isHomLift (j k).hom
    exact isHomLift_id_comp ((e R k).inv.app y) ((ι' k R).map (j k).hom)

end Product

section Invertible

variable (π : 𝒳 ⥤ 𝒮) {R S R' S' : 𝒮}

/-- The arrow `f` acts as an equivalence: the objects over its ends have lifts that are cartesian
and cocartesian. -/
structure IsInvertibleAlong (f : R ⟶ S) : Prop where
  /-- There are lifts out of the objects over the source. -/
  exists_from {a : 𝒳} (ha : π.obj a = R) :
    ∃ (b : 𝒳) (χ : a ⟶ b), π.IsStronglyCocartesian f χ ∧ π.IsStronglyCartesian f χ
  /-- There are lifts into the objects over the target. -/
  exists_to {b : 𝒳} (hb : π.obj b = S) :
    ∃ (a : 𝒳) (χ : a ⟶ b), π.IsStronglyCocartesian f χ ∧ π.IsStronglyCartesian f χ

namespace IsInvertibleAlong

variable {π} {f : R ⟶ S} {u : R ⟶ R'} {v : S ⟶ S'} {f' : R' ⟶ S'}

/-- All cocartesian arrows over an arrow that acts as an equivalence are cartesian. -/
theorem isStronglyCartesian (hf : π.IsInvertibleAlong f) {a b : 𝒳} (χ : a ⟶ b)
    [π.IsStronglyCocartesian f χ] : π.IsStronglyCartesian f χ := by
  obtain ⟨c, χ', h₁, h₂⟩ := hf.exists_from (IsHomLift.domain_eq π f χ)
  obtain ⟨i, hi, hi'⟩ := exists_iso_of_isStronglyCocartesian (π := π) (f := f) χ' χ
  have : π.IsStronglyCartesian (f ≫ 𝟙 S) (χ' ≫ i.hom) := inferInstance
  rwa [hi', Category.comp_id] at this

/-- A square preserves cartesian arrows if its horizontal sides act as equivalences. -/
theorem preservesCartesianAlong (hπ : π.HasCocartesianLifts) (hf : π.IsInvertibleAlong f)
    (hf' : π.IsInvertibleAlong f') (w : f ≫ v = u ≫ f') : π.PreservesCartesianAlong f u v f' := by
  refine .of_exists fun c hc => ?_
  obtain ⟨a, φ, hφ, hφ'⟩ := hf.exists_to hc
  obtain ⟨a₁, χ, hχ⟩ := hπ.exists_lift u (IsHomLift.domain_eq π f φ)
  obtain ⟨c₁, φ₁, h₁, h₁'⟩ := hf'.exists_from (IsHomLift.codomain_eq π u χ)
  have : π.IsStronglyCocartesian (f ≫ v) (χ ≫ φ₁) := w ▸ inferInstance
  let ν := IsStronglyCocartesian.map π f φ (g := v) rfl (χ ≫ φ₁)
  have hν : φ ≫ ν = χ ≫ φ₁ := IsStronglyCocartesian.fac π f φ rfl _
  have : π.IsStronglyCocartesian (f ≫ v) (φ ≫ ν) := hν ▸ this
  exact ⟨a, a₁, c₁, φ, χ, ν, φ₁, inferInstance, hχ,
    IsStronglyCocartesian.of_comp π (f := f) (φ := φ), hν.symm, inferInstance⟩

/-- A square preserves cartesian arrows if its vertical sides act as equivalences. -/
theorem preservesCartesianAlong_vertical (hu : π.IsInvertibleAlong u) (hv : π.IsInvertibleAlong v)
    (w : f ≫ v = u ≫ f') : π.PreservesCartesianAlong f u v f' := by
  intro a c φ hφ a₁ c₁ χa χc φ₁ hχa hχc hφ₁ hs
  have := hu.isStronglyCartesian χa
  have := hv.isStronglyCartesian χc
  refine { universal_property := fun {b} κ hκ => ?_ }
  obtain ⟨d, β, hβ, -⟩ := hu.exists_to (IsHomLift.domain_eq π f' κ)
  have : π.IsHomLift (f ≫ v) (β ≫ κ) := w ▸ inferInstance
  let γ := IsStronglyCartesian.map π v χc (g := f) rfl (β ≫ κ)
  have hγ : γ ≫ χc = β ≫ κ := IsStronglyCartesian.fac π v χc rfl _
  let r := IsCartesian.map π f φ γ
  have hr : r ≫ φ = γ := IsCartesian.fac π f φ γ
  have : π.IsHomLift u (r ≫ χa) := isHomLift_comp_of_id_left _ _
  let s := IsStronglyCocartesian.map π u β (g := 𝟙 R') (Category.comp_id u).symm (r ≫ χa)
  have hs' : β ≫ s = r ≫ χa := IsStronglyCocartesian.fac π u β _ _
  have hl {t : b ⟶ a₁} (ht : π.IsHomLift (𝟙 R') t) : π.IsHomLift f' (t ≫ φ₁) :=
    isHomLift_comp_of_id_left _ _
  refine ⟨s, ⟨inferInstance, ?_⟩, fun t ⟨ht, ht'⟩ => ?_⟩
  · have := hl (t := s) inferInstance
    refine IsStronglyCocartesian.ext π u β f' ?_
    rw [reassoc_of% hs', hs, reassoc_of% hr, hγ]
  · refine IsStronglyCocartesian.ext π u β (𝟙 R') ?_
    have : π.IsHomLift u (β ≫ t) := isHomLift_comp_of_id_right _ _
    let r' := IsStronglyCartesian.map π u χa (g := 𝟙 R) (Category.id_comp u).symm (β ≫ t)
    have hr' : r' ≫ χa = β ≫ t := IsStronglyCartesian.fac π u χa _ _
    have : π.IsHomLift f (r' ≫ φ) := isHomLift_comp_of_id_left _ _
    have : r' = r := by
      refine IsCartesian.ext π f φ _ _ (IsStronglyCartesian.ext π v χc f ?_)
      rw [hr, hγ, Category.assoc, ← hs, reassoc_of% hr', ht']
    rw [hs', ← hr', this]

end IsInvertibleAlong

end Invertible

end CategoryTheory.Functor
