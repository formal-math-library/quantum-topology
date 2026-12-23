/-
Gluing along a covering sieve and gluing on a cube of fibre products.
-/
import Canon.Lemmas.ComplementaryLemmas.StackDescent.Equivalence

/-!
# Gluing along sieves and on cubes

Let `p : 𝒳 ⥤ 𝒮` be a fibred category.  The cartesian cubes of a family `f i : U i ⟶ D` are the
cartesian functors to `p` from the category of all arrows to `D`.  So the functor which forgets the
apex of a cube is an equivalence exactly when restriction of cartesian functors to the sieve of the
family is one, and gluing along covering sieves, which needs no fibre products, is gluing on the
cubes of all covering families where fibre products exist.

## Main results

* `ComplementaryLemmas.StackDescent.isEquivalence_toCube`: cartesian functors from all arrows are cubes.
* `ComplementaryLemmas.StackDescent.isEquivalence_forget_iff`: **the two forms of descent agree.**
* `ComplementaryLemmas.StackDescent.forall_isEquivalence_restrictToSieve_iff`: the same on a site.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits Functor

namespace ComplementaryLemmas.StackDescent

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  {sq : ∀ i j, ChosenPullback (f i) (f j)}
  {sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)}

/-- Arrows to two members of a cube match when they agree at the apex. -/
theorem matches_of_comp_leg {X : CartesianCube p sq sq₃} {i j : ι} {x : 𝒳} {a : x ⟶ X.obj₁ i}
    {b : x ⟶ X.obj₁ j} (h : a ≫ X.leg i = b ≫ X.leg j) : Matches X.toDescentData a b := by
  have := X.isCartesian_leg i
  have := X.isCartesian_leg j
  obtain ⟨g, hg⟩ := exists_base rfl (obj_obj₁ X.toDescentData i) a
  obtain ⟨g', hg'⟩ := exists_base rfl (obj_obj₁ X.toDescentData j) b
  have hw : g ≫ f i = g' ≫ f j := base_unique (p := p) (a ≫ X.leg i) inferInstance
    (by rw [h]; infer_instance)
  obtain ⟨c, ⟨hc, d, hd, hd'⟩, -⟩ := existsUnique_matches X.toDescentData hw hg
  obtain rfl : c = b := IsStronglyCartesian.ext p (f j) (X.leg j) g' (by
    rw [← h, ← hd, ← hd', Category.assoc, Category.assoc, X.comm₀])
  exact ⟨d, hd, hd'⟩

variable {X Y : CartesianCube p sq sq₃}

/-- **A morphism of cartesian cubes is determined by its component at the apex.** -/
theorem cube_hom_ext {α β : X ⟶ Y}
    (h : CartesianCube.Hom.apex α = CartesianCube.Hom.apex β) : α = β := by
  refine CartesianCube.Hom.ext (hom_ext fun i => ?_) h
  have := Y.isCartesian_leg i
  have := DescentData.Hom.isHomLift₁ (CartesianCube.Hom.toHom α) i
  have := DescentData.Hom.isHomLift₁ (CartesianCube.Hom.toHom β) i
  refine IsStronglyCartesian.ext p (f i) (Y.leg i) (𝟙 _) ?_
  rw [CartesianCube.Hom.leg α, CartesianCube.Hom.leg β, h]

/-- **Every arrow between apexes over the identity extends to the cubes.** -/
theorem exists_cube_hom {u : X.apex ⟶ Y.apex} (hu : p.IsHomLift (𝟙 D) u) :
    ∃ α : X ⟶ Y, CartesianCube.Hom.apex α = u := by
  have hn (i : ι) : ∃ n : X.obj₁ i ⟶ Y.obj₁ i, p.IsHomLift (𝟙 (U i)) n ∧
      n ≫ Y.leg i = X.leg i ≫ u := by
    have := X.isCartesian_leg i
    have := Y.isCartesian_leg i
    exact (IsStronglyCartesian.universal_property p (f i) (Y.leg i) (𝟙 _) (f i)
      (Category.id_comp _).symm (X.leg i ≫ u)).exists
  choose n hn hn' using hn
  exact ⟨⟨homMk n hn fun i j => matches_of_comp_leg (by
    rw [Category.assoc, hn', Category.assoc, hn', ← Category.assoc, X.comm₀, Category.assoc]),
    u, hu, hn'⟩, rfl⟩

/-- A morphism of cartesian cubes is invertible when its component at the apex is. -/
theorem isIso_of_isIso_apex (α : X ⟶ Y) (h : IsIso (CartesianCube.Hom.apex α)) : IsIso α := by
  have := CartesianCube.Hom.isHomLift_apex α
  obtain ⟨β, hβ⟩ := exists_cube_hom (X := Y) (Y := X)
    (IsHomLift.lift_id_inv_isIso p D (CartesianCube.Hom.apex α))
  refine ⟨β, cube_hom_ext ?_, cube_hom_ext ?_⟩
  · exact (congrArg _ hβ).trans (IsIso.hom_inv_id (CartesianCube.Hom.apex α))
  · exact (congrArg (· ≫ _) hβ).trans (IsIso.inv_hom_id (CartesianCube.Hom.apex α))

variable {σ τ : (cartesianFunctors (BasedCategory.ofFunctor (Over.forget D)) p).FullSubcategory}

/-- **An arrow over the identity between the values at `D` extends to the cartesian functors.** -/
theorem exists_hom_of_apex {u : (functor σ).obj (apex D) ⟶ (functor τ).obj (apex D)}
    (hu : p.IsHomLift (𝟙 D) u) : ∃ α : σ ⟶ τ, (natTrans α).app (apex D) = u := by
  choose n hn hn' using fun Y : (BasedCategory.ofFunctor (Over.forget D)).obj =>
    exists_restrict (σ := σ) (τ := τ) (toApex Y) hu
  obtain ⟨α, hα⟩ := exists_hom n hn fun {Y Z} φ => ⟨_, toApex Z, by
    rw [comp_toApex, hn', hn', ← Category.assoc, map_comp_map_toApex]⟩
  have h := hn' (apex D)
  rw [show toApex (apex D) = 𝟙 _ from rfl, (functor σ).map_id, (functor τ).map_id,
    Category.comp_id, Category.id_comp] at h
  exact ⟨α, (hα _).trans h⟩

variable (p sq sq₃) in
/-- **Cartesian functors from all arrows to `D` are the cartesian cubes.** -/
theorem isEquivalence_toCube [p.IsFibered] {R : Sieve D} (hf : ∀ i, R (f i)) :
    (toCube (p := p) sq sq₃ hf).IsEquivalence where
  faithful := ⟨fun {σ τ α β} h => hom_ext_app fun Y =>
    app_eq_of_app_eq (toApex Y) (congrArg (fun γ => CartesianCube.Hom.apex γ) h :)⟩
  full := ⟨fun {σ τ} β =>
    (exists_hom_of_apex (CartesianCube.Hom.isHomLift_apex β)).imp fun _ h => cube_hom_ext h⟩
  essSurj := ⟨fun X => by
    let B := BasedCategory.ofFunctor (Over.forget D)
    let g (Y : B.obj) : B.p.obj Y ⟶ D := B.p.map (toApex Y)
    have hg {Y Z : B.obj} (φ : Y ⟶ Z) : g Y = B.p.map φ ≫ g Z :=
      (congrArg B.p.map (comp_toApex φ)).symm.trans (B.p.map_comp φ (toApex Z))
    let c (Y : B.obj) := IsPreFibered.pullbackMap X.apex_over (g Y)
    have hc (Y : B.obj) : p.IsStronglyCartesian (g Y) (c Y) := inferInstance
    let P {Y Z : B.obj} (φ : Y ⟶ Z) (m : IsPreFibered.pullbackObj X.apex_over (g Y) ⟶
        IsPreFibered.pullbackObj X.apex_over (g Z)) : Prop :=
      p.IsHomLift (B.p.map φ) m ∧ m ≫ c Z = c Y
    let σ : (cartesianFunctors B p).FullSubcategory := ofUnique _ P
      (fun {Y Z} φ => IsStronglyCartesian.universal_property p (g Z) (c Z) (B.p.map φ) (g Y)
        (hg φ) (c Y))
      (fun Y => ⟨by
        rw [B.p.map_id]
        exact IsHomLift.id (IsPreFibered.pullbackObj_proj _ _), Category.id_comp _⟩)
      (fun {Y Z W} φ ψ {m n} ⟨hm, hm'⟩ ⟨hn, hn'⟩ => ⟨by
        rw [B.p.map_comp]
        infer_instance, by rw [Category.assoc, hn', hm']⟩)
      (fun {Y Z} φ {m} ⟨hm, hm'⟩ => by
        have : p.IsStronglyCartesian (B.p.map φ ≫ g Z) (m ≫ c Z) := by
          rw [hm', ← hg]
          exact hc Y
        exact IsStronglyCartesian.of_comp p (g := g Z) (ψ := c Z))
    have h : p.IsStronglyCartesian (𝟙 D) (c (apex D)) := hc (apex D)
    obtain ⟨α, hα⟩ := exists_cube_hom (X := (toCube sq sq₃ hf).obj σ) (Y := X) h.toIsHomLift
    have : IsIso α := isIso_of_isIso_apex α
      (hα ▸ IsStronglyCartesian.isIso_of_base_isIso p (𝟙 D) (c (apex D)))
    exact ⟨σ, ⟨asIso α⟩⟩⟩

/-- **The two forms of descent agree.**  The cubes of a family are its descent data exactly when the
cartesian functors from all arrows to the base object are those from the sieve of the family. -/
theorem isEquivalence_forget_iff [p.IsFibered] {R : Sieve D} (hR : Sieve.ofArrows U f = R) :
    (CartesianCube.forget : CartesianCube p sq sq₃ ⥤ DescentData p sq sq₃).IsEquivalence ↔
      (restrictToSieve p R).IsEquivalence := by
  subst hR
  have h₁ := isEquivalence_toCube p sq sq₃ (Sieve.ofArrows_mk U f)
  have h₂ : (toDescentData (p := p) sq sq₃ (Sieve.ofArrows_mk U f)).IsEquivalence :=
    isEquivalence_toDescentData sq sq₃ _ <| by
      rintro Y g ⟨_, l, _, ⟨i⟩, hl⟩
      exact ⟨i, l, hl⟩
  have h := toCube_comp_forget (p := p) sq sq₃ (Sieve.ofArrows_mk U f)
  constructor
  · intro h₃
    have : (restrictToSieve p (Sieve.ofArrows U f) ⋙
        toDescentData sq sq₃ (Sieve.ofArrows_mk U f)).IsEquivalence := by
      rw [← h]
      infer_instance
    exact isEquivalence_of_comp_right _ (toDescentData sq sq₃ (Sieve.ofArrows_mk U f))
  · intro h₃
    have : (toCube (p := p) sq sq₃ (Sieve.ofArrows_mk U f) ⋙
        CartesianCube.forget).IsEquivalence := by
      rw [h]
      infer_instance
    exact isEquivalence_of_comp_left (toCube (p := p) sq sq₃ (Sieve.ofArrows_mk U f)) _

/-- The pullback of two arrows, as a chosen one. -/
noncomputable def chosenPullback {X₁ X₂ S : 𝒮} (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) [HasPullback f₁ f₂] :
    ChosenPullback f₁ f₂ where
  pullback := pullback f₁ f₂
  p₁ := pullback.fst f₁ f₂
  p₂ := pullback.snd f₁ f₂
  condition := pullback.condition
  isLimit := pullbackIsPullback f₁ f₂

/-- Triple fibre products exist where double ones do. -/
theorem nonempty_chosenPullback₃ [HasPullbacks 𝒮] {X₁ X₂ X₃ S : 𝒮} {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S}
    {f₃ : X₃ ⟶ S} (h₁₂ : ChosenPullback f₁ f₂) (h₂₃ : ChosenPullback f₂ f₃)
    (h₁₃ : ChosenPullback f₁ f₃) : Nonempty (ChosenPullback₃ h₁₂ h₂₃ h₁₃) := by
  let h := chosenPullback h₁₂.p₂ h₂₃.p₁
  obtain ⟨l⟩ : Nonempty (h₁₃.LiftStruct (h.p₁ ≫ h₁₂.p₁) (h.p₂ ≫ h₂₃.p₂) (h.p₁ ≫ h₁₂.p)) :=
    ChosenPullback.LiftStruct.nonempty (by
      rw [Category.assoc, Category.assoc, h₁₂.condition, ← h₂₃.condition, h.condition_assoc])
      (by simp)
  exact ⟨{ chosenPullback := h, l := l }⟩

/-- **Gluing along covering sieves is gluing on the cubes of covering families.** -/
theorem forall_isEquivalence_restrictToSieve_iff [p.IsFibered] [HasPullbacks 𝒮]
    (J : GrothendieckTopology 𝒮) :
    (∀ (D : 𝒮) (R : Sieve D), R ∈ J D → (restrictToSieve p R).IsEquivalence) ↔
      ∀ (D : 𝒮) (ι : Type max u₁ v₁) (U : ι → 𝒮) (f : ∀ i, U i ⟶ D), Sieve.ofArrows U f ∈ J D →
        ∀ (sq : ∀ i j, ChosenPullback (f i) (f j))
          (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)),
          (CartesianCube.forget : CartesianCube p sq sq₃ ⥤ DescentData p sq sq₃).IsEquivalence := by
  refine ⟨fun h D ι U f hf sq sq₃ => (isEquivalence_forget_iff rfl).2 (h D _ hf),
    fun h D R hR => ?_⟩
  let f (i : Σ Y, { g : Y ⟶ D // R g }) := i.2.1
  have hf : Sieve.ofArrows (fun i : Σ Y, { g : Y ⟶ D // R g } => i.1) f = R := by
    refine le_antisymm ?_ fun Y g hg => Sieve.ofArrows_mk _ f ⟨Y, g, hg⟩
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact i.2.2
  exact (isEquivalence_forget_iff hf).1 (h D _ _ f (by rwa [← hf] at hR)
    (fun i j => chosenPullback (f i) (f j)) fun i j k => (nonempty_chosenPullback₃ _ _ _).some)

end ComplementaryLemmas.StackDescent
