/-
The mapping class group of a surface modulo the Torelli group is the integral symplectic group.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.SymplecticRealisation
import Canon.Lemmas.StableMappingClass.Closing.Bridge.Proofs.CappedAction
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.RigidForm
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Surface.ClosedOriented
import Canon.Surface.ToHomeoMod
import Canon.Surface.TorelliGroup

/-!
# The symplectic representation of the mapping class group

In a symplectic basis of `H₁(S; ℤ)` the mapping classes of a surface `S` of genus `g` with at most
one boundary circle give exactly the integral symplectic matrices, and the Torelli group is the
kernel:

`1 → Torelli(S) → Mod(S) → Sp(2g, ℤ) → 1`.

Route: a marking of the bordered surface gives coordinates in which every isometry of the standard
form comes from a diffeomorphism; a disc is glued on for the closed surface.  The intersection form
is invariant under all of these, hence a multiple of the standard form, so its isometries are the
same.

## Main results

* `Checks.SymplecticRepresentation.exists_monoidHom_closed`,
  `Checks.SymplecticRepresentation.exists_monoidHom_bordered`: the exact sequence.
-/

open Function Module Set
open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff
open StableMappingClass
open StableMappingClass.Unimodular (isometries exists_eq_smul_form_of_finite)
open Surface.Johnson (Homology form expo)

noncomputable section

namespace Checks.SymplecticRepresentation

variable {g : ℕ}

/-- First homology with integral coefficients. -/
abbrev FirstHomology (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

/-- Let a set of isometries of a form with a symplectic basis realise all isometries of the
standard form, in some coordinates.  Then it contains all isometries of the form. -/
theorem mem_of_forall_mem_isometries {V : Type*} [AddCommGroup V] [Module ℤ V]
    {Q : LinearMap.BilinForm ℤ V} {b : Basis (Fin g ⊕ Fin g) ℤ V}
    (hb : ∀ i j, Q (b i) (b j) = -Matrix.J (Fin g) ℤ i j) {G : Set (Module.End ℤ V)}
    (hG : ∀ F ∈ G, ∀ x y, Q (F x) (F y) = Q x y) {T : Homology g →ₗ[ℤ] V} (hT : Surjective T)
    (h : ∀ A ∈ isometries (form (g := g)), ∃ F ∈ G, ∀ v, F (T v) = T (A v)) {L : V ≃ₗ[ℤ] V}
    (hL : ∀ x y, Q (L x) (L y) = Q x y) : (L : Module.End ℤ V) ∈ G := by
  have hinj : Injective T := Injective.of_comp (f := b.repr) <|
    OrzechProperty.injective_of_surjective_endomorphism
      ((b.repr : V →ₗ[ℤ] Homology g) ∘ₗ T) (b.repr.surjective.comp hT)
  let e : Homology g ≃ₗ[ℤ] V := LinearEquiv.ofBijective T ⟨hinj, hT⟩
  have hswap : ∀ x y, Q x y = -Q y x := fun x y => by
    have : Q = -LinearMap.flip Q := LinearMap.ext_basis b b fun i j => by
      have hJ := congrFun (congrFun (Matrix.J_transpose (Fin g) ℤ) j) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hJ
      simp [hb, hJ]
    exact LinearMap.congr_fun₂ this x y
  obtain ⟨c, hc⟩ := exists_eq_smul_form_of_finite (Q.compl₁₂ T T)
    (fun x => by have := hswap (T x) (T x); simp only [LinearMap.compl₁₂_apply]; omega)
    (Set.finite_singleton (Q.compl₁₂ T T)) fun A hA => by
      obtain ⟨F, hF, hFT⟩ := h A hA
      exact LinearMap.ext₂ fun x y => by simp [← hFT, hG F hF]
  have hcv : ∀ x y, Q (T x) (T y) = c * form x y := fun x y => LinearMap.congr_fun₂ hc x y
  by_cases hc0 : c = 0
  · obtain ⟨F, hF, -⟩ := h 1 (one_mem _)
    have hg : IsEmpty (Fin g ⊕ Fin g) := by
      refine ⟨fun i => ?_⟩
      have hz : ∀ x y, Q x y = 0 := fun x y => by
        obtain ⟨v, rfl⟩ := hT x
        obtain ⟨w, rfl⟩ := hT y
        rw [hcv, hc0, zero_mul]
      rcases i with i | i
      · simpa [Matrix.J] using (hb (.inl i) (.inr i)).symm.trans (hz _ _)
      · simpa [Matrix.J] using (hb (.inr i) (.inl i)).symm.trans (hz _ _)
    have : Subsingleton V := b.repr.subsingleton
    rwa [Subsingleton.elim (L : Module.End ℤ V) F]
  obtain ⟨F, hF, hFT⟩ := h ((e.trans L).trans e.symm) fun x y => by
    have he : ∀ v, T (((e.trans L).trans e.symm) v) = L (T v) := fun v => e.apply_symm_apply _
    have := hcv (((e.trans L).trans e.symm) x) (((e.trans L).trans e.symm) y)
    rw [he, he, hL, hcv] at this
    exact (mul_left_cancel₀ hc0 this).symm
  have : (L : Module.End ℤ V) = F := LinearMap.ext fun x => by
    obtain ⟨v, rfl⟩ := hT x
    rw [hFT]
    exact (e.apply_symm_apply _).symm
  rwa [this]

/-- The class of a loop is natural, also where the base point of the image has another name. -/
theorem map_loopClass_mapOfEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ) (f : C(X, Y)) {x : X} {y : Y} (h : f x = y)
    (a : FundamentalGroup X x) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom (Hurewicz.loopClass ψ x (Additive.ofMul a)) =
      Hurewicz.loopClass ψ y (Additive.ofMul (FundamentalGroup.mapOfEq f h a)) := by
  subst h
  rw [FundamentalGroup.mapOfEq_rfl_apply]
  exact Hurewicz.loopClass_map ψ f x (Additive.ofMul a)

section Representation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The exact sequence, for a surface with coordinates in which the isometries of the standard
form come from mapping classes. -/
theorem exists_monoidHom_of_coordinates {o : Manifold.Orientation I S}
    {b : Basis (Fin g ⊕ Fin g) ℤ (FirstHomology S)} (hb : Surface.IsSymplecticBasis o b)
    {T : Homology g →ₗ[ℤ] FirstHomology S} (hT : Surjective T)
    (h : ∀ A ∈ isometries (form (g := g)), ∃ φ : Surface.Mod o (∅ : Set S), ∀ v,
      Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) (T v) = T (A v)) :
    ∃ ρ : Surface.Mod o (∅ : Set S) →* Matrix.symplecticGroup (Fin g) ℤ,
      (∀ φ, (ρ φ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = LinearMap.toMatrix b b
        (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ))) ∧
      Surjective ρ ∧ ρ.ker = Surface.torelliGroup o := by
  let α : Surface.Mod o (∅ : Set S) →* Module.End ℤ (FirstHomology S) :=
    (Surface.HomeoMod.homologyAction o).comp (Surface.Mod.toHomeoMod o ∅)
  let ρ : Surface.Mod o (∅ : Set S) →* Matrix.symplecticGroup (Fin g) ℤ :=
    MonoidHom.mk' (fun φ => ⟨LinearMap.toMatrix b b (α φ),
      Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb _⟩) fun φ ψ =>
      Subtype.ext ((congrArg (LinearMap.toMatrix b b) (map_mul α φ ψ)).trans
        (LinearMap.toMatrix_mul b _ _))
  refine ⟨ρ, fun φ => rfl, fun M => ?_, ?_⟩
  · obtain ⟨Q, hQ, hQb⟩ := hb
    let L : FirstHomology S ≃ₗ[ℤ] FirstHomology S := Matrix.toLinOfInv b b
      (congrArg Subtype.val (mul_inv_cancel M)) (congrArg Subtype.val (inv_mul_cancel M))
    have hL : LinearMap.toMatrix b b (L : Module.End ℤ (FirstHomology S)) = M :=
      LinearMap.toMatrix_toLin b b M.1
    have hLQ : ∀ x y, Q (L x) (L y) = Q x y := by
      have hG : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ := by
        ext i j
        rw [LinearMap.BilinForm.toMatrix_apply, hQb, Matrix.neg_apply]
      have hc : Q.comp (L : Module.End ℤ (FirstHomology S)) L = Q := by
        refine (LinearMap.BilinForm.toMatrix b).injective ?_
        rw [LinearMap.BilinForm.toMatrix_comp b b, hL, hG, Matrix.mul_neg, Matrix.neg_mul,
          SymplecticGroup.mem_iff'.1 M.2]
      exact LinearMap.congr_fun₂ hc
    obtain ⟨φ, hφ⟩ := mem_of_forall_mem_isometries (G := range α) hQb (fun F ⟨φ, hφ⟩ x y => hφ ▸
      Surface.HomeoMod.apply_homologyAction hQ _ x y) hT
      (fun A hA => (h A hA).elim fun φ hφ => ⟨α φ, mem_range_self φ, hφ⟩) hLQ
    exact ⟨φ, Subtype.ext ((congrArg (LinearMap.toMatrix b b) hφ).trans hL)⟩
  · ext φ
    have hα : (Surface.torelliGroup.action o φ).hom.hom = α φ := by
      induction φ using QuotientGroup.induction_on with | H f => rfl
    have h1 : ρ φ = 1 ↔ α φ = 1 := by
      rw [← (LinearMap.toMatrix b b).injective.eq_iff, LinearMap.toMatrix_one]
      exact Subtype.ext_iff
    rw [MonoidHom.mem_ker, h1, ← hα]
    exact ⟨fun h => MonoidHom.mem_ker.2 (Iso.ext (ModuleCat.hom_ext h)), fun h => by
      rw [MonoidHom.mem_ker.1 h]
      rfl⟩

end Representation

section Bordered

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- Coordinates on the homology of a surface with one boundary circle in which every isometry of
the standard form comes from a mapping class. -/
theorem exists_coordinates_bordered (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g) :
    ∃ T : Homology g ≃ₗ[ℤ] FirstHomology S,
      ∀ A ∈ isometries (form (g := g)), ∃ φ : Surface.Mod o (∅ : Set S), ∀ v,
        Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) (T v) = T (A v) := by
  have := hS.pathConnectedSpace
  obtain ⟨c, hci, hcr⟩ := Assembly.exists_boundaryCircle_of_isOfType o hS
  have hx : c 1 ∈ (𝓡∂ 2).boundary S := hcr ▸ mem_range_self 1
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci fun z => hcr ▸ mem_range_self z
  obtain ⟨Θ, hΘ⟩ := exists_coordinates μ
  let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let T : Homology g ≃ₗ[ℤ] FirstHomology S :=
    Θ.symm.trans (Hurewicz.hurewiczAddEquiv ψ (c 1)).toIntLinearEquiv
  have hT : ∀ a, T (expo (μ a)) = Hurewicz.loopClass ψ (c 1) (Additive.ofMul a) := fun a => by
    show Hurewicz.hurewiczAddEquiv ψ (c 1) (Θ.symm (expo (μ a))) = _
    rw [← hΘ, Θ.symm_apply_apply, Hurewicz.hurewiczAddEquiv_apply]
  refine ⟨T, fun A hA => ?_⟩
  obtain ⟨α, hα⟩ := Torelli.exists_wordAction_eq hA
  obtain ⟨φ, hφ⟩ : (α : MulAut _) ∈ (markedAction (o := o) hx μ).range := by
    rw [range_markedAction hS hg hx μ c rfl hci hcr (ε := 1)
      (by rw [Units.val_one, zpow_one]; exact hμ)]
    exact α.2
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine ⟨QuotientGroup.mk f, fun v => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, expo (μ a) = v := by
    obtain ⟨a, ha⟩ := Hurewicz.loopClass_surjective ψ (c 1) (T v)
    exact ⟨a.toMul, T.injective ((hT _).trans ha)⟩
  have key := markedAction_mk_apply (o := o) hx μ f a
  rw [hφ] at key
  have hA' : A (expo (μ a)) = expo (μ (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
      (f.2.1.2 _ hx) a)) := by
    rw [← key, ← hα, Torelli.wordAction_apply, Johnson.homAction_expo]
  rw [hA', hT, hT]
  exact map_loopClass_mapOfEq ψ ((f : S ≃ₜ S) : C(S, S)) _ a

/-- **The exact sequence for a surface with one boundary circle**: in a symplectic basis the
mapping classes give all integral symplectic matrices, and the Torelli group is the kernel. -/
theorem exists_monoidHom_bordered {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : Surface.IsOfType S g 1 0) {b : Basis (Fin g ⊕ Fin g) ℤ (FirstHomology S)}
    (hb : Surface.IsSymplecticBasis o b) :
    ∃ ρ : Surface.Mod o (∅ : Set S) →* Matrix.symplecticGroup (Fin g) ℤ,
      (∀ φ, (ρ φ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = LinearMap.toMatrix b b
        (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ))) ∧
      Surjective ρ ∧ ρ.ker = Surface.torelliGroup o := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Subsingleton (FirstHomology S) := b.repr.subsingleton
    exact exists_monoidHom_of_coordinates hb (T := 0) (fun x => ⟨0, Subsingleton.elim _ _⟩)
      fun A _ => ⟨1, fun v => Subsingleton.elim _ _⟩
  · obtain ⟨T, hT⟩ := exists_coordinates_bordered o hS hg
    exact exists_monoidHom_of_coordinates hb (T := T) T.surjective hT

end Bordered

section Closed

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Coordinates on the homology of a closed surface in which every isometry of the standard form
comes from a mapping class. -/
theorem exists_coordinates_closed (Sg : Surface.ClosedOriented S g) (hg : 1 ≤ g) :
    ∃ T : Homology g →ₗ[ℤ] FirstHomology S, Surjective T ∧
      ∀ A ∈ isometries (form (g := g)), ∃ φ : Surface.Mod Sg.orientation (∅ : Set S), ∀ v,
        Surface.HomeoMod.homologyAction Sg.orientation (Surface.Mod.toHomeoMod Sg.orientation ∅ φ)
          (T v) = T (A v) := by
  obtain ⟨W, -, hW⟩ := exists_isOfType_one_circle g
  have := hW.t2Space
  have := hW.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.pathConnectedSpace
  obtain ⟨T, hT⟩ := exists_coordinates_bordered W.orientation hW hg
  obtain ⟨e, he⟩ := exists_isGluingOn_disc (o := W.orientation) Sg.orientation hW Sg.isOfType
  obtain ⟨Φ, hΦ, -⟩ := he.existsUnique_isExtensionHom
  let E : C(W.carrier, S) := ⟨e, he.1.continuous⟩
  let E' : FirstHomology W.carrier →ₗ[ℤ] FirstHomology S :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom E)).hom
  have hE' : Surjective E' := fun y => by
    obtain ⟨c, hci, hcr⟩ := Assembly.exists_boundaryCircle_of_isOfType W.orientation hW
    obtain ⟨μ, hμ⟩ := exists_marking_circleClass hW c hci fun z => hcr ▸ mem_range_self z
    obtain ⟨μ₀, hμ₀⟩ := exists_closedMarking hW he hci hcr μ hμ
    let ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
    obtain ⟨b, rfl⟩ := Hurewicz.loopClass_surjective ψ (e (c 1)) y
    obtain ⟨b, rfl⟩ := Additive.ofMul.surjective b
    obtain ⟨x, hx⟩ := PresentedGroup.mk_surjective _ (μ₀ b)
    have hb : FundamentalGroup.map E (c 1) (μ.symm x) = b :=
      μ₀.injective ((hμ₀ _).trans (by rw [μ.apply_symm_apply, hx]))
    exact ⟨Hurewicz.loopClass ψ (c 1) (Additive.ofMul (μ.symm x)),
      (Hurewicz.loopClass_map ψ E (c 1) _).trans (congrArg (Hurewicz.loopClass ψ _ <| .ofMul ·) hb)⟩
  refine ⟨E' ∘ₗ T, hE'.comp T.surjective, fun A hA => ?_⟩
  obtain ⟨φ, hφ⟩ := hT A hA
  refine ⟨Φ φ, fun v => ?_⟩
  obtain ⟨f, f', rfl, hf', -, hff', -⟩ := (hΦ.2.2.2 φ (Φ φ)).1 rfl
  have hsq : TopCat.ofHom E ≫ TopCat.ofHom ((f' : S ≃ₜ S) : C(S, S)) =
      TopCat.ofHom ((f : W.carrier ≃ₜ W.carrier) : C(W.carrier, W.carrier)) ≫ TopCat.ofHom E :=
    TopCat.hom_ext (ContinuousMap.ext hff')
  have hF := congrArg (fun u => (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map u).hom (T v)) hsq
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hF
  rw [← hf']
  exact hF.trans (congrArg E' (hφ v))

/-- **The exact sequence for a closed surface**: in a symplectic basis the mapping classes give all
integral symplectic matrices, and the Torelli group is the kernel. -/
theorem exists_monoidHom_closed (Sg : Surface.ClosedOriented S g)
    {b : Basis (Fin g ⊕ Fin g) ℤ (FirstHomology S)}
    (hb : Surface.IsSymplecticBasis Sg.orientation b) :
    ∃ ρ : Surface.Mod Sg.orientation (∅ : Set S) →* Matrix.symplecticGroup (Fin g) ℤ,
      (∀ φ, (ρ φ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = LinearMap.toMatrix b b
        (Surface.HomeoMod.homologyAction Sg.orientation
          (Surface.Mod.toHomeoMod Sg.orientation ∅ φ))) ∧
      Surjective ρ ∧ ρ.ker = Surface.torelliGroup Sg.orientation := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Subsingleton (FirstHomology S) := b.repr.subsingleton
    exact exists_monoidHom_of_coordinates hb (T := 0) (fun x => ⟨0, Subsingleton.elim _ _⟩)
      fun A _ => ⟨1, fun v => Subsingleton.elim _ _⟩
  · obtain ⟨T, hTs, hT⟩ := exists_coordinates_closed Sg hg
    exact exists_monoidHom_of_coordinates hb hTs hT

end Closed

end Checks.SymplecticRepresentation
