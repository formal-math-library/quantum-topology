import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlongAdjunction
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Cartesian arrows and squares of the base

Let `π : 𝒳 ⥤ 𝒮` be a functor with cocartesian lifts and `f : R ⟶ S`.  A cartesian arrow over `f`
into `c` is the counit at `c` of a right adjoint of transport along `f`, preceded by the transport.
A commutative square of the base preserves cartesian arrows if their transports along the vertical
sides are cartesian again, which is the Beck–Chevalley condition for right adjoints; squares with
this property paste (compare Lurie, *Higher algebra*, Definition 4.7.4.13 and Lemma 4.7.4.15).

## Main definitions and results

* `CategoryTheory.Functor.HasCartesianAlong`: every object over the target has a cartesian arrow.
* `CategoryTheory.Functor.PreservesCartesianAlong`: the squares that preserve cartesian arrows.
* `CategoryTheory.Functor.PreservesCartesianAlong.comp`: pasting.
* `CategoryTheory.Functor.isCartesian_counit`: counits give cartesian arrows.
* `CategoryTheory.Functor.preservesCartesianAlong_of_mate`: invertible mates give preservation.
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] (π : 𝒳 ⥤ 𝒮)

/-- Every object over the target of `f` is the target of a cartesian arrow over `f`. -/
def HasCartesianAlong {R S : 𝒮} (f : R ⟶ S) : Prop :=
  ∀ c : 𝒳, π.obj c = S → ∃ (a : 𝒳) (φ : a ⟶ c), π.IsCartesian f φ

/-- The square `f ≫ v = u ≫ f'` *preserves cartesian arrows*: the transports along `u` and `v` of
an arrow cartesian over `f` are joined by an arrow cartesian over `f'`. -/
def PreservesCartesianAlong {R S R' S' : 𝒮} (f : R ⟶ S) (u : R ⟶ R') (v : S ⟶ S')
    (f' : R' ⟶ S') : Prop :=
  ∀ ⦃a c : 𝒳⦄ (φ : a ⟶ c), π.IsCartesian f φ →
    ∀ ⦃a₁ c₁ : 𝒳⦄ (χa : a ⟶ a₁) (χc : c ⟶ c₁) (φ₁ : a₁ ⟶ c₁),
      π.IsStronglyCocartesian u χa → π.IsStronglyCocartesian v χc → π.IsHomLift f' φ₁ →
      χa ≫ φ₁ = φ ≫ χc → π.IsCartesian f' φ₁

variable {π} {R S T : 𝒮} {f : R ⟶ S} {g : S ⟶ T}

/-- In the presence of cocartesian lifts cartesian arrows compose. -/
theorem HasCocartesianLifts.isCartesian_comp (hπ : π.HasCocartesianLifts) {a b c : 𝒳} {φ : a ⟶ b}
    {ψ : b ⟶ c} (hφ : π.IsCartesian f φ) (hψ : π.IsCartesian g ψ) :
    π.IsCartesian (f ≫ g) (φ ≫ ψ) := by
  refine { universal_property := fun {a'} κ hκ => ?_ }
  obtain ⟨m, χ, hχ⟩ := hπ.exists_lift f (IsHomLift.domain_eq π (f ≫ g) κ)
  let κ' : m ⟶ c := IsStronglyCocartesian.map π f χ (g := g) rfl κ
  have hκ' : χ ≫ κ' = κ := IsStronglyCocartesian.fac π f χ rfl κ
  let r : m ⟶ b := IsCartesian.map π g ψ κ'
  have hr : r ≫ ψ = κ' := IsCartesian.fac π g ψ κ'
  have : π.IsHomLift f (χ ≫ r) := isHomLift_comp_of_id_right χ r
  refine ⟨IsCartesian.map π f φ (χ ≫ r), ⟨inferInstance, ?_⟩, fun n ⟨hn, hn'⟩ => ?_⟩
  · rw [IsCartesian.fac_assoc, Category.assoc, hr, hκ']
  have : π.IsHomLift f (n ≫ φ) := isHomLift_comp_of_id_left n φ
  let r' : m ⟶ b := IsStronglyCocartesian.map π f χ (g := 𝟙 S) (Category.comp_id f).symm (n ≫ φ)
  have hr' : χ ≫ r' = n ≫ φ := IsStronglyCocartesian.fac π f χ _ _
  have : π.IsHomLift g (r' ≫ ψ) := isHomLift_comp_of_id_left r' ψ
  have h : r' ≫ ψ = r ≫ ψ := by
    refine IsStronglyCocartesian.ext π f χ g ?_
    rw [reassoc_of% hr', hn', hr, hκ']
  have : r' = r := IsCartesian.ext π g ψ r' r h
  exact IsCartesian.map_uniq π f φ (χ ≫ r) n (by rw [← hr', this])

/-- Cartesian arrows along `f` and `g` give cartesian arrows along the composite. -/
theorem HasCartesianAlong.comp (hπ : π.HasCocartesianLifts) (hf : π.HasCartesianAlong f)
    (hg : π.HasCartesianAlong g) : π.HasCartesianAlong (f ≫ g) := fun c hc => by
  obtain ⟨b, ψ, hψ⟩ := hg c hc
  obtain ⟨a, φ, hφ⟩ := hf b (IsHomLift.domain_eq π g ψ)
  exact ⟨a, φ ≫ ψ, hπ.isCartesian_comp hφ hψ⟩

variable {R' S' T' : 𝒮} {u : R ⟶ R'} {w : S ⟶ S'} {v : T ⟶ T'} {f' : R' ⟶ S'} {g' : S' ⟶ T'}

/-- To preserve cartesian arrows it suffices that for each object some cartesian arrow into it has
some transports with a cartesian arrow. -/
theorem PreservesCartesianAlong.of_exists {v : S ⟶ S'}
    (h : ∀ c : 𝒳, π.obj c = S → ∃ (a a₁ c₁ : 𝒳) (φ : a ⟶ c) (χa : a ⟶ a₁) (χc : c ⟶ c₁)
      (φ₁ : a₁ ⟶ c₁), π.IsCartesian f φ ∧ π.IsStronglyCocartesian u χa ∧
        π.IsStronglyCocartesian v χc ∧ χa ≫ φ₁ = φ ≫ χc ∧ π.IsCartesian f' φ₁) :
    π.PreservesCartesianAlong f u v f' := by
  intro a₀ c φ₀ hφ₀ a₂ c₂ χa₀ χc₀ φ₂ hχa₀ hχc₀ hφ₂ hsq₀
  obtain ⟨a, a₁, c₁, φ, χa, χc, φ₁, hφ, hχa, hχc, hsq, h₁⟩ :=
    h c (IsHomLift.codomain_eq π f φ₀)
  let i : a₀ ≅ a := IsCartesian.domainUniqueUpToIso π f φ φ₀
  have hi : π.IsHomLift (𝟙 R) i.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift π f φ φ₀
  have hiφ : i.hom ≫ φ = φ₀ := IsCartesian.fac π f φ φ₀
  have : π.IsStronglyCocartesian (𝟙 R ≫ u) (i.hom ≫ χa) := inferInstance
  rw [Category.id_comp] at this
  obtain ⟨α, hα, hα'⟩ :=
    exists_iso_of_isStronglyCocartesian (π := π) (f := u) χa₀ (i.hom ≫ χa)
  obtain ⟨γ, hγ, hγ'⟩ := exists_iso_of_isStronglyCocartesian (π := π) (f := v) χc χc₀
  have : π.IsHomLift f' (φ₁ ≫ γ.hom) := isHomLift_comp_of_id_right _ _
  have : π.IsHomLift f' (α.hom ≫ φ₁ ≫ γ.hom) := isHomLift_comp_of_id_left _ _
  have key : φ₂ = α.hom ≫ φ₁ ≫ γ.hom := IsStronglyCocartesian.ext π u χa₀ f' (by
    rw [hsq₀, reassoc_of% hα', reassoc_of% hsq, hγ', reassoc_of% hiφ])
  rw [key]
  infer_instance

/-- Squares that preserve cartesian arrows paste horizontally. -/
theorem PreservesCartesianAlong.comp (hπ : π.HasCocartesianLifts) (hfu : π.HasCartesianAlong f)
    (hgu : π.HasCartesianAlong g) (hfw : f ≫ w = u ≫ f') (hgv : g ≫ v = w ≫ g')
    (hf : π.PreservesCartesianAlong f u w f') (hg : π.PreservesCartesianAlong g w v g') :
    π.PreservesCartesianAlong (f ≫ g) u v (f' ≫ g') := by
  refine .of_exists fun c hc => ?_
  obtain ⟨b, ψ, hψ⟩ := hgu c hc
  obtain ⟨a, φ, hφ⟩ := hfu b (IsHomLift.domain_eq π g ψ)
  obtain ⟨a₁, χa, hχa⟩ := hπ.exists_lift u (IsHomLift.domain_eq π f φ)
  obtain ⟨b₁, χb, hχb⟩ := hπ.exists_lift w (IsHomLift.domain_eq π g ψ)
  obtain ⟨c₁, χc, hχc⟩ := hπ.exists_lift v hc
  have : π.IsHomLift (u ≫ f') (φ ≫ χb) := hfw ▸ (inferInstance : π.IsHomLift (f ≫ w) (φ ≫ χb))
  let φ₁ : a₁ ⟶ b₁ := IsStronglyCocartesian.map π u χa (g := f') rfl (φ ≫ χb)
  have hφ₁ : χa ≫ φ₁ = φ ≫ χb := IsStronglyCocartesian.fac π u χa rfl _
  have : π.IsHomLift (w ≫ g') (ψ ≫ χc) := hgv ▸ (inferInstance : π.IsHomLift (g ≫ v) (ψ ≫ χc))
  let ψ₁ : b₁ ⟶ c₁ := IsStronglyCocartesian.map π w χb (g := g') rfl (ψ ≫ χc)
  have hψ₁ : χb ≫ ψ₁ = ψ ≫ χc := IsStronglyCocartesian.fac π w χb rfl _
  refine ⟨a, a₁, c₁, φ ≫ ψ, χa, χc, φ₁ ≫ ψ₁, hπ.isCartesian_comp hφ hψ, hχa, hχc, ?_,
    hπ.isCartesian_comp (hf φ hφ χa χb φ₁ hχa hχb inferInstance hφ₁)
      (hg ψ hψ χb χc ψ₁ hχb hχc inferInstance hψ₁)⟩
  rw [reassoc_of% hφ₁, hψ₁, Category.assoc]

section Adjunction

variable {A : Type u₃} [Category.{v₃} A] {ιA : A ⥤ 𝒳} {B : Type u₄} [Category.{v₄} B]
  {ιB : B ⥤ 𝒳} {G : A ⥤ B} {H : B ⥤ A}

/-- Transport followed by the counit of a right adjoint is cartesian, when the functor to the fibre
over the source is full and reaches every object up to isomorphism. -/
theorem isCartesian_counit_of_essSurj (hlift : ∀ {y y' : A} (m : y ⟶ y'), π.IsHomLift (𝟙 R) (ιA.map m))
    (hfull : ∀ {y y' : A} (ψ : ιA.obj y ⟶ ιA.obj y'), π.IsHomLift (𝟙 R) ψ →
      ∃ m : y ⟶ y', ιA.map m = ψ)
    (hobj : ∀ a : 𝒳, π.obj a = R → ∃ (y : A) (i : ιA.obj y ≅ a), π.IsHomLift (𝟙 R) i.hom)
    (hB : π.IsFibreModel S ιB)
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, π.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m))
    (adj : G ⊣ H) (x : B) :
    π.IsCartesian f (τ (H.obj x) ≫ ιB.map (adj.counit.app x)) := by
  have := hτ (H.obj x)
  have := hB.isHomLift (adj.counit.app x)
  have : π.IsHomLift f (τ (H.obj x) ≫ ιB.map (adj.counit.app x)) :=
    isHomLift_comp_of_id_right _ _
  refine { universal_property := fun {a'} κ hκ => ?_ }
  obtain ⟨y, i, hi⟩ := hobj a' (IsHomLift.domain_eq π f κ)
  have := hτ y
  have : π.IsHomLift (𝟙 R) i.inv := IsHomLift.lift_id_inv π R i
  have : π.IsHomLift f (i.hom ≫ κ) := isHomLift_comp_of_id_left _ _
  obtain ⟨m, hm⟩ := hB.exists_map_eq (IsStronglyCocartesian.map π f (τ y) (g := 𝟙 S)
    (Category.comp_id f).symm (i.hom ≫ κ)) inferInstance
  have htr : ∀ n : y ⟶ H.obj x, ιA.map n ≫ τ (H.obj x) ≫ ιB.map (adj.counit.app x) =
      τ y ≫ ιB.map ((adj.homEquiv y x).symm n) := fun n => by
    rw [reassoc_of% (hnat n), adj.homEquiv_counit, ιB.map_comp]
  have := hlift (adj.homEquiv y x m)
  refine ⟨i.inv ≫ ιA.map (adj.homEquiv y x m), ⟨isHomLift_id_comp _ _, ?_⟩,
    fun h ⟨hh, hh'⟩ => ?_⟩
  · rw [Category.assoc, htr, Equiv.symm_apply_apply, hm, IsStronglyCocartesian.fac,
      i.inv_hom_id_assoc]
  obtain ⟨n, hn⟩ := hfull (i.hom ≫ h) (isHomLift_id_comp _ _)
  have := hB.isHomLift ((adj.homEquiv y x).symm n)
  have hh'' : τ y ≫ ιB.map ((adj.homEquiv y x).symm n) = i.hom ≫ κ := by
    rw [← htr n, hn, Category.assoc, hh']
  have hnm : n = adj.homEquiv y x m := (adj.homEquiv y x).symm_apply_eq.1 (hB.map_injective
    ((IsStronglyCocartesian.map_uniq π f (τ y) (Category.comp_id f).symm _ _ hh'').trans hm.symm))
  rw [← hnm, hn, i.inv_hom_id_assoc]

/-- Transport between models of the fibres followed by the counit of a right adjoint is
cartesian. -/
theorem isCartesian_counit (hA : π.IsFibreModel R ιA) (hB : π.IsFibreModel S ιB)
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, π.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m))
    (adj : G ⊣ H) (x : B) :
    π.IsCartesian f (τ (H.obj x) ≫ ιB.map (adj.counit.app x)) :=
  isCartesian_counit_of_essSurj hA.isHomLift hA.exists_map_eq
    (fun a ha => by
      obtain ⟨y, rfl⟩ := hA.exists_obj_eq a ha
      exact ⟨y, Iso.refl _, IsHomLift.id ha⟩)
    hB τ hτ hnat adj x

variable {v : S ⟶ S'} {A' : Type u₅} [Category.{v₅} A'] {ιA' : A' ⥤ 𝒳} {B' : Type u₆}
  [Category.{v₆} B'] {ιB' : B' ⥤ 𝒳} {G' : A' ⥤ B'} {H' : B' ⥤ A'} {U : A ⥤ A'} {V : B ⥤ B'}

/-- Transports around a square whose mates are invertible: the square of the base preserves
cartesian arrows. -/
theorem preservesCartesianAlong_of_mate (hA : π.IsFibreModel R ιA) (hB : π.IsFibreModel S ιB)
    (hA' : π.IsFibreModel R' ιA') (hB' : π.IsFibreModel S' ιB')
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, π.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m))
    (τ' : ∀ y : A', ιA'.obj y ⟶ ιB'.obj (G'.obj y))
    (hτ' : ∀ y, π.IsStronglyCocartesian f' (τ' y))
    (hnat' : ∀ {y y' : A'} (m : y ⟶ y'), ιA'.map m ≫ τ' y' = τ' y ≫ ιB'.map (G'.map m))
    (μ : ∀ y : A, ιA.obj y ⟶ ιA'.obj (U.obj y)) (hμ : ∀ y, π.IsStronglyCocartesian u (μ y))
    (ν : ∀ z : B, ιB.obj z ⟶ ιB'.obj (V.obj z)) (hν : ∀ z, π.IsStronglyCocartesian v (ν z))
    (hnatV : ∀ {z z' : B} (m : z ⟶ z'), ιB.map m ≫ ν z' = ν z ≫ ιB'.map (V.map m))
    (α : ∀ y : A, V.obj (G.obj y) ≅ G'.obj (U.obj y))
    (hα : ∀ y, τ y ≫ ν (G.obj y) ≫ ιB'.map (α y).hom = μ y ≫ τ' (U.obj y))
    (adj : G ⊣ H) (adj' : G' ⊣ H')
    (hmate : ∀ x : B, ∃ m : U.obj (H.obj x) ≅ H'.obj (V.obj x),
      G'.map m.hom ≫ adj'.counit.app (V.obj x) = (α (H.obj x)).inv ≫ V.map (adj.counit.app x)) :
    π.PreservesCartesianAlong f u v f' := by
  refine .of_exists fun c hc => ?_
  obtain ⟨x, rfl⟩ := hB.exists_obj_eq c hc
  obtain ⟨m, hm⟩ := hmate x
  refine ⟨_, _, _, τ (H.obj x) ≫ ιB.map (adj.counit.app x), μ (H.obj x), ν x,
    τ' (U.obj (H.obj x)) ≫ ιB'.map ((α (H.obj x)).inv ≫ V.map (adj.counit.app x)),
    isCartesian_counit hA hB τ hτ hnat adj x, hμ _, hν x, ?_, ?_⟩
  · rw [← reassoc_of% (hα (H.obj x)), ← ιB'.map_comp, Iso.hom_inv_id_assoc, Category.assoc,
      hnatV]
  · rw [← hm, ιB'.map_comp, ← reassoc_of% (hnat' m.hom)]
    have : π.IsHomLift (𝟙 R') (ιA'.mapIso m).hom := hA'.isHomLift m.hom
    have := isCartesian_counit hA' hB' τ' hτ' hnat' adj' (V.obj x)
    exact IsCartesian.of_iso_comp π f' _ (ιA'.mapIso m)

end Adjunction

end CategoryTheory.Functor
