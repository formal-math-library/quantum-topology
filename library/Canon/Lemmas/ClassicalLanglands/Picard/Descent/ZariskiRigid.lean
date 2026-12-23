import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiGlue

/-!
# Rigidified invertible modules have no automorphisms

Let `p : Z ⟶ T` have a section `σ` and let the functions of `T` over an open `V` give all the
functions over `p ⁻¹ V`. On a module `M` invertible over `p ⁻¹ V` a rigidification is seen through
the values it gives to sections along `σ`. An endomorphism of `M` over `p ⁻¹ V` keeping these
values is the identity: it is the multiplication by a function on `p ⁻¹ V`, which comes from
`V` and is `1` along `σ`. So the isomorphisms between rigidified modules over the members of an
open cover of `T` satisfy the cocycle identity.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_frame`: local frames of invertible modules.
* `AlgebraicGeometry.Scheme.Modules.exists_scalar`: their endomorphisms are functions.
* `AlgebraicGeometry.Scheme.Modules.IsValueOn.eq_self`: the rigidity.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {M : X.Modules}

/-- A module invertible after restriction along an open immersion has, near each point of the
range, a section that generates it freely on every smaller open. -/
theorem exists_frame {f : Y ⟶ X} [IsOpenImmersion f] (h : IsInvertible (M.restrict f)) {x : X}
    (hx : x ∈ f.opensRange) :
    ∃ (W : X.Opens) (e : Γ(M, W)), x ∈ W ∧ W ≤ f.opensRange ∧
      ∀ (W' : X.Opens) (hW : W' ≤ W),
        Function.Bijective fun a : Γ(X, W') ↦ a • M.res hW e := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨U, hU, ⟨φ⟩⟩ := h y
  let g := U.ι ≫ f
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let ψ : M.restrict g ≅ O.restrict g :=
    (restrictFunctorComp U.ι f).app M ≪≫ φ ≪≫ (restrictUnitIso g).symm
  have hg : f ''ᵁ U ≤ g.opensRange := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  let e : Γ(M, f ''ᵁ U) := appOn ψ.inv _ hg (show Γ(O, f ''ᵁ U) from (1 : Γ(X, f ''ᵁ U)))
  refine ⟨f ''ᵁ U, e, ⟨y, hU, rfl⟩, f.image_le_opensRange U, fun W' hW ↦ ?_⟩
  have key : ∀ a : Γ(X, W'), a • M.res hW e =
      appOn ψ.inv W' (hW.trans hg) (show Γ(O, W') from a) := fun a ↦ by
    rw [res_appOn, ← LinearMap.map_smul]
    congr 1
    change a * X.presheaf.map (homOfLE hW).op 1 = a
    rw [map_one, mul_one]
  simp only [key]
  exact ⟨Function.LeftInverse.injective (g := appOn ψ.hom W' (hW.trans hg)) fun a ↦ by
      rw [← appOn_comp, ψ.inv_hom_id, appOn_id],
    Function.RightInverse.surjective (g := appOn ψ.hom W' (hW.trans hg)) fun a ↦ by
      rw [← appOn_comp, ψ.hom_inv_id, appOn_id]⟩

/-- A linear map natural on the opens inside `P`, from a module with frames over `P` to itself,
is the multiplication by a function on `P`. -/
theorem exists_scalar {P : X.Opens}
    (hM : ∀ z ∈ P, ∃ (W : X.Opens) (e : Γ(M, W)), z ∈ W ∧ W ≤ P ∧
      ∀ (W' : X.Opens) (hW : W' ≤ W), Function.Bijective fun a : Γ(X, W') ↦ a • M.res hW e)
    (χ : ∀ W : X.Opens, W ≤ P → (Γ(M, W) →ₗ[Γ(X, W)] Γ(M, W)))
    (hχ : ∀ {W W' : X.Opens} (hW : W ≤ P) (h : W' ≤ W) (x : Γ(M, W)),
      M.res h (χ W hW x) = χ W' (h.trans hW) (M.res h x)) :
    ∃ A : Γ(X, P), ∀ (W : X.Opens) (hW : W ≤ P) (x : Γ(M, W)),
      χ W hW x = X.presheaf.map (homOfLE hW).op A • x := by
  choose F e hzF hFP hfr using fun z : P ↦ hM z.1 z.2
  choose a ha using fun z ↦ ((hfr z) (F z) le_rfl).2 (χ (F z) (hFP z) (e z))
  simp only [res_self] at ha
  have hloc : ∀ (z) (W' : X.Opens) (h : W' ≤ F z) (y : Γ(M, W')),
      χ W' (h.trans (hFP z)) y = X.presheaf.map (homOfLE h).op (a z) • y := fun z W' h y ↦ by
    obtain ⟨b, rfl⟩ := (hfr z W' h).2 y
    rw [LinearMap.map_smul, ← hχ (hFP z) h, ← ha z, res_smul, smul_smul, smul_smul, mul_comm]
  have hcov : P ≤ iSup F := fun z hz ↦ Opens.mem_iSup.2 ⟨⟨z, hz⟩, hzF ⟨z, hz⟩⟩
  obtain ⟨A, hA, -⟩ := X.sheaf.existsUnique_gluing' F P (fun z ↦ homOfLE (hFP z)) hcov a
    fun z z' ↦ (hfr z (F z ⊓ F z') inf_le_left).1 <| by
      refine (hloc z _ inf_le_left _).symm.trans ?_
      exact hloc z' _ inf_le_right _
  refine ⟨A, fun W hW y ↦ ?_⟩
  refine eq_of_forall_res_eq (fun z ↦ W ⊓ F z) (fun z ↦ inf_le_left) ?_ fun z ↦ ?_
  · rw [← inf_iSup_eq]
    exact le_inf le_rfl (hW.trans hcov)
  · rw [hχ hW inf_le_left, hloc z _ inf_le_right, res_smul]
    congr 1
    rw [← hA z]
    exact (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE (hFP z)).op
        (homOfLE inf_le_right).op) _).symm.trans
      (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE hW).op
        (homOfLE inf_le_left).op) _)

section Value

variable {T Z : Scheme.{u}} (p : Z ⟶ T) (σ : T ⟶ Z) {N : Z.Modules}

/-- Values along `σ` of the sections of `N` over the opens inside `p ⁻¹ V`, semilinear, natural
and with some value invertible near each point of `V`. -/
structure IsValueOn (V : T.Opens)
    (r : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → Γ(N, W) → Γ(T, σ ⁻¹ᵁ W)) : Prop where
  res : ∀ {W W' : Z.Opens} (hW : W ≤ p ⁻¹ᵁ V) (h : W' ≤ W) (x : Γ(N, W)),
    T.presheaf.map (homOfLE (σ.preimage_mono h)).op (r W hW x) = r W' (h.trans hW) (N.res h x)
  smul : ∀ {W : Z.Opens} (hW : W ≤ p ⁻¹ᵁ V) (a : Γ(Z, W)) (x : Γ(N, W)),
    r W hW (a • x) = σ.app W a * r W hW x
  exists_unit : ∀ t ∈ V, ∃ (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ V) (s : Γ(N, W)),
    t ∈ T.basicOpen (r W hW s)

variable {p σ}

/-- A function of the base pulled back and seen along a section is the function. -/
lemma app_map_app {V : T.Opens} (hσ : σ ≫ p = 𝟙 T) (v : Γ(T, V)) (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ V)
    (h : σ ⁻¹ᵁ W ≤ V) :
    σ.app W (Z.presheaf.map (homOfLE hW).op (p.app V v)) = T.presheaf.map (homOfLE h).op v := by
  have h1 : p.app V ≫ Z.presheaf.map (homOfLE hW).op ≫ σ.app W =
      T.presheaf.map (homOfLE h).op := by
    calc p.app V ≫ Z.presheaf.map (homOfLE hW).op ≫ σ.app W
        = p.appLE V W hW ≫ σ.appLE W (σ ⁻¹ᵁ W) le_rfl := by
          rw [← Scheme.Hom.app_eq_appLE σ]
          exact (Category.assoc _ _ _).symm
      _ = (σ ≫ p).appLE V (σ ⁻¹ᵁ W) (σ.preimage_mono hW) := Scheme.Hom.appLE_comp_appLE ..
      _ = (𝟙 T : T ⟶ T).appLE V (σ ⁻¹ᵁ W) h := by simp only [hσ]
      _ = T.presheaf.map (homOfLE h).op := by
        exact Category.id_comp _
  exact ConcreteCategory.congr_hom h1 v

variable {V : T.Opens} {r : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → Γ(N, W) → Γ(T, σ ⁻¹ᵁ W)}

/-- An endomorphism over `p ⁻¹ V` keeping the values along the section is the identity. -/
theorem IsValueOn.eq_self (hr : IsValueOn p σ V r) (hσ : σ ≫ p = 𝟙 T)
    (hp : Function.Surjective (p.app V))
    (hN : ∀ z ∈ p ⁻¹ᵁ V, ∃ (W : Z.Opens) (e : Γ(N, W)), z ∈ W ∧ W ≤ p ⁻¹ᵁ V ∧
      ∀ (W' : Z.Opens) (hW : W' ≤ W), Function.Bijective fun a : Γ(Z, W') ↦ a • N.res hW e)
    (χ : ∀ W : Z.Opens, W ≤ p ⁻¹ᵁ V → (Γ(N, W) →ₗ[Γ(Z, W)] Γ(N, W)))
    (hχ : ∀ {W W' : Z.Opens} (hW : W ≤ p ⁻¹ᵁ V) (h : W' ≤ W) (x : Γ(N, W)),
      N.res h (χ W hW x) = χ W' (h.trans hW) (N.res h x))
    (hrχ : ∀ (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ V) (x : Γ(N, W)), r W hW (χ W hW x) = r W hW x)
    (W : Z.Opens) (hW : W ≤ p ⁻¹ᵁ V) (x : Γ(N, W)) : χ W hW x = x := by
  obtain ⟨A, happ⟩ := exists_scalar hN χ hχ
  obtain ⟨v, rfl⟩ := hp A
  have hback := app_map_app (V := V) hσ
  have hv : v = 1 := by
    refine TopCat.Presheaf.IsSheaf.section_ext T.sheaf.2 fun t ht ↦ ?_
    obtain ⟨W₀, hW₀, s, hts⟩ := hr.exists_unit t ht
    have hle : σ ⁻¹ᵁ W₀ ≤ V := fun q hq ↦ by
      have : p (σ q) = q := congrArg (fun φ : T ⟶ T ↦ φ q) hσ
      exact this ▸ hW₀ hq
    let B := T.basicOpen (r W₀ hW₀ s)
    have hB : B ≤ σ ⁻¹ᵁ W₀ := T.basicOpen_le _
    refine ⟨B, hB.trans hle, hts, ?_⟩
    have h1 := hrχ W₀ hW₀ s
    rw [happ, hr.smul, hback v W₀ hW₀ hle] at h1
    have h2 := congr(T.presheaf.map (homOfLE hB).op $h1)
    rw [map_mul] at h2
    have hu := RingedSpace.isUnit_res_basicOpen T.toRingedSpace (r W₀ hW₀ s)
    refine ((ConcreteCategory.congr_hom
      (T.presheaf.map_comp (homOfLE hle).op (homOfLE hB).op) v).trans ?_).trans
      (map_one (T.presheaf.map (homOfLE (hB.trans hle)).op).hom).symm
    exact hu.mul_eq_right.1 h2
  rw [happ, hv, map_one, map_one, one_smul]

end Value

end AlgebraicGeometry.Scheme.Modules
