import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.CurveBridge.GenericFibre
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.IdealModule
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame

/-!
# The ideal sheaf of a morphism: tests

The sections are the functions killed by the morphism, in agreement with `Scheme.Hom.ker`; the
ideal of the identity is zero and that of the empty scheme is everything. On a smooth projective
curve over an algebraically closed field the ideal of a closed point is a line bundle, generated
by `1` away from the point and by a uniformiser near it.
-/

section

open CategoryTheory Limits TopologicalSpace AlgebraicSet

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Z Y : Scheme.{u}}

/-- For a quasi-compact morphism and an affine open, the sections of the ideal module are the
ideal of Mathlib's kernel ideal sheaf. -/
theorem exists_idealModule_range_eq_ker (i : Z ⟶ Y) [QuasiCompact i] :
    ∃ φ : idealModule i ⟶ SheafOfModules.unit Y.ringCatSheaf, Mono φ ∧
      ∀ U : Y.affineOpens, Set.range (Hom.app φ U.1) = (i.ker.ideal U : Set Γ(Y, U.1)) := by
  refine ⟨idealModuleι i, equalizer.ι_mono, fun U ↦ Set.ext fun a ↦ ?_⟩
  refine (mem_range_idealModuleι_app i a).trans ?_
  rw [i.ker_apply U]
  exact Iff.rfl

/-- The sections over any open are the functions killed by the morphism. -/
theorem exists_idealModule_range_eq (i : Z ⟶ Y) :
    ∃ φ : idealModule i ⟶ SheafOfModules.unit Y.ringCatSheaf, Mono φ ∧
      ∀ (U : Y.Opens) (a : Γ(Y, U)), a ∈ Set.range (Hom.app φ U) ↔ i.app U a = 0 :=
  ⟨idealModuleι i, equalizer.ι_mono, fun _ a ↦ mem_range_idealModuleι_app i a⟩

/-- The whole scheme has ideal zero. -/
theorem isZero_idealModule_id (Y : Scheme.{u}) : IsZero (idealModule (𝟙 Y)) := by
  rw [IsZero.iff_id_eq_zero]
  refine hom_ext _ _ fun U ↦ ?_
  ext a
  refine idealModuleι_app_injective (𝟙 Y) U ?_
  have h := (mem_range_idealModuleι_app (𝟙 Y) ((idealModuleι (𝟙 Y)).app U a)).1 ⟨a, rfl⟩
  exact Eq.trans h (map_zero _).symm

/-- The empty scheme has the structure sheaf as ideal. -/
theorem nonempty_idealModule_iso_unit_of_isEmpty (i : Z ⟶ Y) [IsEmpty Z] :
    Nonempty (idealModule i ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  have : IsIso (idealModuleι i) := Hom.isIso_iff_isIso_app.2 fun U ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨idealModuleι_app_injective i U, fun a ↦ (mem_range_idealModuleι_app i a).2 ?_⟩
    have h : i ⁻¹ᵁ U = ⊥ := Opens.ext (Set.ext fun z ↦ isEmptyElim z)
    have : Subsingleton Γ(Z, i ⁻¹ᵁ U) := by rw [h]; infer_instance
    exact Subsingleton.elim _ _
  exact ⟨asIso (idealModuleι i)⟩

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.CurveBridge

open AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}}

/-- A function vanishes at a point when it is not a unit there. -/
theorem residueField_app_eq_zero_iff (x : X) {U : X.Opens} (a : Γ(X, U)) :
    (X.fromSpecResidueField x).app U a = 0 ↔ x ∉ X.basicOpen a := by
  rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
  refine ⟨fun h hx ↦ ?_, fun h ↦ Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun s hs ↦ h ?_)⟩
  · obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
    have hs : s ∈ X.fromSpecResidueField x ⁻¹ᵁ X.basicOpen a := by
      change X.fromSpecResidueField x s ∈ X.basicOpen a
      rwa [Scheme.fromSpecResidueField_apply]
    rw [h] at hs
    exact hs
  · rwa [← Scheme.fromSpecResidueField_apply x s]

/-- A section of the ideal which on smaller opens generates the functions killed is a frame. -/
theorem isTrivializingSection_idealModule {Z : Scheme.{u}} (i : Z ⟶ X) {V : X.Opens}
    {g : Γ(X, V)} (t : Γ(idealModule i, V)) (ht : (idealModuleι i).app V t = g)
    (hinj : ∀ (W : X.Opens) (h : W ≤ V),
      Function.Injective fun c : Γ(X, W) ↦ c * X.presheaf.map (homOfLE h).op g)
    (hgen : ∀ (W : X.Opens) (h : W ≤ V) (b : Γ(X, W)), i.app W b = 0 →
      ∃ c, c * X.presheaf.map (homOfLE h).op g = b) :
    (idealModule i).IsTrivializingSection t := fun W h ↦ by
  have key (c : Γ(X, W)) : (idealModuleι i).app W (c • (idealModule i).presheaf.map (homOfLE h).op t)
      = c * X.presheaf.map (homOfLE h).op g := by
    rw [← ht]
    refine ((idealModuleι i).app_smul c _).trans ?_
    exact congrArg (fun q ↦ c * q)
      (ConcreteCategory.congr_hom ((idealModuleι i).mapPresheaf.naturality (homOfLE h).op) t)
  refine ⟨fun c c' hc ↦ hinj W h ?_, fun s ↦ ?_⟩
  · dsimp only
    rw [← key, ← key]
    exact congrArg _ hc
  · obtain ⟨c, hc⟩ := hgen W h _ ((mem_range_idealModuleι_app i _).1 ⟨s, rfl⟩)
    exact ⟨c, idealModuleι_app_injective i W ((key c).trans hc)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f] [IsLocallyNoetherian X]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve f] [IsLocallyNoetherian X] in
/-- On an integral scheme multiplication by a non-zero function is injective on smaller opens. -/
theorem injective_mul_res {V W : X.Opens} (h : W ≤ V) {g : Γ(X, V)} (hg : g ≠ 0) :
    Function.Injective fun c : Γ(X, W) ↦ c * X.presheaf.map (homOfLE h).op g := by
  rcases isEmpty_or_nonempty W with hW | hW
  · obtain rfl : W = ⊥ := Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ hW.false ⟨x, hx⟩)
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  · exact mul_left_injective₀ fun h0 ↦
      hg (map_injective_of_isIntegral X (homOfLE h) (by simpa using h0))

include f

/-- A closed point has a frame of its ideal on a neighbourhood, a function of order one there,
and the function `1` is a frame of its ideal on the complement. -/
theorem exists_frames_idealModule_closedPoint (y : closedPoints X) :
    let i := X.fromSpecResidueField (y : X)
    (∃ (V : X.Opens) (_ : Nonempty V) (t : Γ(idealModule i, V)) (g : Γ(X, V)), (y : X) ∈ V ∧
      (idealModule i).IsTrivializingSection t ∧ (idealModuleι i).app V t = g ∧
        Scheme.ord (X.germToFunctionField V g) (y : X) = 1) ∧
    ∃ (V₀ : X.Opens) (t₀ : Γ(idealModule i, V₀)), (∀ x, x ≠ (y : X) → x ∈ V₀) ∧
      (idealModule i).IsTrivializingSection t₀ ∧
        (idealModuleι i).app V₀ t₀ = (1 : Γ(X, V₀)) := by
  intro i
  constructor
  · have := isDiscreteValuationRing_stalk f y.2
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (y : X))
    obtain ⟨V₁, hy₁, π, hπ⟩ := X.presheaf.exists_germ_eq ϖ
    have : Nonempty V₁ := ⟨⟨_, hy₁⟩⟩
    have hπ0 : π ≠ 0 := by
      rintro rfl
      exact hϖ.ne_zero (by rw [← hπ, map_zero])
    have hη : genericPoint X ∈ X.basicOpen π := by
      rw [X.mem_basicOpen π _ (genericPoint_mem V₁)]
      exact ((map_ne_zero_iff _ (Scheme.germToFunctionField_injective X V₁)).2 hπ0).isUnit
    let D : Set X := (Set.univ \ (X.basicOpen π : Set X)) \ {(y : X)}
    have hD : IsClosed D := by
      have hfin : D.Finite :=
        (finite_compl_of_nonempty f (X.basicOpen π) ⟨_, hη⟩).subset Set.sdiff_subset
      rw [← D.biUnion_of_singleton]
      exact hfin.isClosed_biUnion fun x hx ↦
        (eq_genericPoint_or_isClosed f x).resolve_left fun h ↦ hx.1.2 (h ▸ hη)
    let V : X.Opens := V₁ ⊓ ⟨Dᶜ, hD.isOpen_compl⟩
    have hyV : (y : X) ∈ V := ⟨hy₁, fun h ↦ h.2 rfl⟩
    have hV : V ≤ V₁ := inf_le_left
    have hne : ∀ x ∈ V, x ≠ (y : X) → x ∈ X.basicOpen π := fun x hx hxy ↦
      by_contra fun h ↦ hx.2 ⟨⟨trivial, h⟩, hxy⟩
    have : Nonempty V := ⟨⟨_, hyV⟩⟩
    let g : Γ(X, V) := X.presheaf.map (homOfLE hV).op π
    have hgerm : X.germToFunctionField V g = X.germToFunctionField V₁ π :=
      germToFunctionField_map hV π
    have hg0 : g ≠ 0 := fun h ↦ hπ0 (Scheme.germToFunctionField_injective X V₁
      (by rw [← hgerm, h, map_zero, map_zero]))
    have hgy : (y : X) ∉ X.basicOpen g := fun h ↦ hϖ.not_isUnit (hπ ▸ by
      obtain ⟨hm, hu⟩ := (X.mem_basicOpen'' g _).1 h
      simpa [g, TopCat.Presheaf.germ_res_apply] using hu)
    obtain ⟨t, ht⟩ := (mem_range_idealModuleι_app i g).2 ((residueField_app_eq_zero_iff _ _).2 hgy)
    refine ⟨V, ‹_›, t, g, hyV, isTrivializingSection_idealModule i t ht
      (fun W h ↦ injective_mul_res h hg0) (fun W h b hb ↦ ?_), ht, ?_⟩
    · rcases isEmpty_or_nonempty W with hW | hW
      · obtain rfl : W = ⊥ :=
          Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ hW.false ⟨x, hx⟩)
        exact ⟨0, Subsingleton.elim _ _⟩
      have hπ' : X.germToFunctionField V₁ π ≠ 0 :=
        (map_ne_zero_iff _ (Scheme.germToFunctionField_injective X V₁)).2 hπ0
      obtain ⟨c, hc⟩ : ∃ c : Γ(X, W), X.germToFunctionField W c =
          X.germToFunctionField W b / X.germToFunctionField V₁ π := by
        refine exists_germToFunctionField_eq (U := W) _ fun x hx ↦ ?_
        change ∃ s : X.presheaf.stalk x, algebraMap _ X.functionField s =
          X.germToFunctionField W b / X.germToFunctionField V₁ π
        rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hx b,
          ← Scheme.algebraMap_germ_eq_germToFunctionField X (hV (h hx)) π]
        by_cases hxy : x = (y : X)
        · subst hxy
          have hb' : ¬ IsUnit (X.presheaf.germ W _ hx b) := fun hu ↦
            (residueField_app_eq_zero_iff _ b).1 hb ((X.mem_basicOpen b _ hx).2 hu)
          have hm : X.presheaf.germ W _ hx b ∈ Ideal.span {ϖ} := by
            rw [← hϖ.maximalIdeal_eq]
            exact hb'
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
          refine ⟨c, ?_⟩
          rw [← hc, hπ, map_mul, mul_div_cancel_right₀ _
            ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero)]
        · obtain ⟨u, hu⟩ := (X.mem_basicOpen π x (hV (h hx))).1 (hne x (h hx) hxy)
          refine ⟨X.presheaf.germ W x hx b * ↑u⁻¹, ?_⟩
          rw [← hu, map_mul, div_eq_mul_inv]
          congr 1
          exact map_units_inv _ u
      refine ⟨c, Scheme.germToFunctionField_injective X W ?_⟩
      rw [map_mul, germToFunctionField_map h g, hgerm, hc, div_mul_cancel₀ _ hπ']
    · have hc := coheight_eq_one f y
      have : Ring.KrullDimLE 1 (X.presheaf.stalk (y : X)) := krullDimLE_of_coheight_le hc.le
      have h1 : X.germToFunctionField V g = algebraMap (X.presheaf.stalk (y : X))
          X.functionField ϖ := by
        rw [hgerm, ← hπ, Scheme.algebraMap_germ_eq_germToFunctionField X hy₁ π]
      rw [Scheme.ord_eq_iff hc ((map_ne_zero_iff _ (Scheme.germToFunctionField_injective X V)).2 hg0),
        Scheme.ordHom, h1, Ring.ordFrac_irreducible hϖ]
      rfl
  · let V₀ : X.Opens := ⟨{(y : X)}ᶜ, y.2.isOpen_compl⟩
    have h1 : i.app V₀ 1 = 0 := (residueField_app_eq_zero_iff _ _).2 fun h ↦
      (X.basicOpen_le (1 : Γ(X, V₀)) h) rfl
    obtain ⟨t, ht⟩ := (mem_range_idealModuleι_app i (1 : Γ(X, V₀))).2 h1
    refine ⟨V₀, t, fun x hx ↦ hx, isTrivializingSection_idealModule i t ht (fun W h ↦ ?_)
      fun W h b _ ↦ ⟨b, by rw [map_one, mul_one]⟩, ht⟩
    intro c c' hc
    simpa only [map_one, mul_one] using hc

/-- The ideal of a closed point of a curve is a line bundle. -/
theorem isInvertible_idealModule_closedPoint (y : closedPoints X) :
    (idealModule (X.fromSpecResidueField (y : X))).IsInvertible := by
  obtain ⟨⟨V, _, t, _, hyV, ht, -, -⟩, ⟨V₀, t₀, hV₀, ht₀, -⟩⟩ :=
    exists_frames_idealModule_closedPoint f y
  refine isInvertible_of_isGenerator fun x ↦ ?_
  by_cases hx : x = (y : X)
  · exact ⟨V, hx ▸ hyV, t, ht⟩
  · exact ⟨V₀, hV₀ x hx, t₀, ht₀⟩

end ClassicalLanglands.CurveBridge

end
