import Canon.Bridge.Proofs.CraneYetter.Category
import Canon.Bridge.Proofs.CraneYetter.Manifold
import Canon.CraneYetter.Invariant
import Canon.Lemmas.CraneYetter.TwistScalar
import Canon.Lemmas.CraneYetter.Unit

/-!
# The state sums of Crane, Kauffman and Yetter in the two parts of the library

The dumbbells of the generalised 15j symbol differ from the maps of the tetrahedra of
`Canon.StateSum.craneYetterSum` by double braidings after splittings. On simple labels these are
scalars made of the twist, which cancel over an oriented triangulation. So the two state sums of
a triangulated combinatorial 4-manifold, for one family and one choice of bases, are equal.

## Main results

* `CraneYetter.Bridge.finprod_fifteenJ_eq_prod_fourSimplexValue`: the products of the symbols of
  the 4-simplices agree.
* `CraneYetter.Bridge.stateSum_eq_craneYetterSum`: the state sums agree.
-/

universe w v u i w'

namespace CraneYetter.Bridge

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X)

section Network

variable {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : C}

include hθ in
/-- The closed network of five maps between braidings is the positive network of these maps,
times the scalars of the five double braidings. -/
theorem endScalar_network
    {u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃} {u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄}
    {u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄} {d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ}
    {d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ}
    {g₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₁₂₃ ⊗ X₀₁₃} {g₂ : X₀₃₄ ⊗ X₀₁₃ ⟶ X₁₃₄ ⊗ X₀₁₄}
    {g₀ : X₁₃₄ ⊗ X₁₂₃ ⟶ X₂₃₄ ⊗ X₁₂₄} {f₃ : X₁₂₄ ⊗ X₀₁₄ ⟶ X₀₂₄ ⊗ X₀₁₂}
    {f₁ : X₂₃₄ ⊗ X₀₂₄ ⟶ X₀₃₄ ⊗ X₀₂₃} {r₄ r₂ r₀ r₃ r₁ : k}
    (h₄ : u₄ = (β_ X₀₁₂ X₀₂₃).hom ≫ g₄ ≫ (β_ X₁₂₃ X₀₁₃).hom)
    (h₂ : u₂ = (β_ X₀₁₃ X₀₃₄).hom ≫ g₂ ≫ (β_ X₁₃₄ X₀₁₄).hom)
    (h₀ : u₀ = (β_ X₁₂₃ X₁₃₄).hom ≫ g₀ ≫ (β_ X₂₃₄ X₁₂₄).hom)
    (h₃ : (ᘁd₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄) =
      ((β_ X₁₂₄ X₀₁₄).inv ≫ f₃) ≫ (β_ X₀₁₂ X₀₂₄).inv)
    (h₁ : (ᘁd₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) =
      ((β_ X₂₃₄ X₀₂₄).inv ≫ f₁) ≫ (β_ X₀₂₃ X₀₃₄).inv)
    (k₄ : g₄ ≫ (β_ X₁₂₃ X₀₁₃).hom ≫ (β_ X₀₁₃ X₁₂₃).hom = r₄ • g₄)
    (k₂ : g₂ ≫ (β_ X₁₃₄ X₀₁₄).hom ≫ (β_ X₀₁₄ X₁₃₄).hom = r₂ • g₂)
    (k₀ : g₀ ≫ (β_ X₂₃₄ X₁₂₄).hom ≫ (β_ X₁₂₄ X₂₃₄).hom = r₀ • g₀)
    (k₃ : (β_ X₀₁₄ X₁₂₄).inv ≫ (β_ X₁₂₄ X₀₁₄).inv ≫ f₃ = r₃ • f₃)
    (k₁ : (β_ X₀₂₄ X₂₃₄).inv ≫ (β_ X₂₃₄ X₀₂₄).inv ≫ f₁ = r₁ • f₁) :
    TensorCat.endScalar k (fifteenJ.network θ u₄ u₂ u₀ d₃ d₁) =
      r₄ * r₂ * r₀ * r₃ * r₁ * Canon.StateSum.fifteenJPos k g₄ g₂ g₀ f₃ f₁ := by
  rw [network_eq_ribbonTrace θ u₄ u₂ u₀ d₃ d₁ _ _ _ _ _ h₄ h₂ h₀ h₃ h₁,
    ← catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
  change Canon.StateSum.tenJPos k (g₄ ≫ (β_ X₁₂₃ X₀₁₃).hom) (g₂ ≫ (β_ X₁₃₄ X₀₁₄).hom)
    (g₀ ≫ (β_ X₂₃₄ X₁₂₄).hom) ((β_ X₁₂₄ X₀₁₄).inv ≫ f₃) ((β_ X₂₃₄ X₀₂₄).inv ≫ f₁) = _
  rw [Canon.StateSum.tenJPos_eq_fifteenJPos, Category.assoc, Category.assoc, Category.assoc,
    k₄, k₂, k₀, k₃, k₁]
  simp only [Canon.StateSum.fifteenJPos, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Canon.catTrace_smul,
    smul_smul]
  exact (Canon.endScalar_smul _ _).trans (by ring)

include hθ in
/-- The mirror image of the closed network of five maps between braidings is the negative
network of these maps, times the scalars of the five double braidings. -/
theorem endScalar_networkMirror (hr : TensorCat.IsRibbon θ)
    {u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄} {u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄}
    {d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ} {d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ}
    {d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ}
    {g₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₂₃₄ ⊗ X₀₂₄} {g₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ X₁₂₄ ⊗ X₀₁₄}
    {f₀ : X₂₃₄ ⊗ X₁₂₄ ⟶ X₁₃₄ ⊗ X₁₂₃} {f₂ : X₁₃₄ ⊗ X₀₁₄ ⟶ X₀₃₄ ⊗ X₀₁₃}
    {f₄ : X₁₂₃ ⊗ X₀₁₃ ⟶ X₀₂₃ ⊗ X₀₁₂} {r₁ r₃ r₀ r₂ r₄ : k}
    (h₁ : u₁ = (β_ X₀₂₃ X₀₃₄).hom ≫ g₁ ≫ (β_ X₂₃₄ X₀₂₄).hom)
    (h₃ : u₃ = (β_ X₀₁₂ X₀₂₄).hom ≫ g₃ ≫ (β_ X₁₂₄ X₀₁₄).hom)
    (h₀ : (ᘁd₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₂₃ ⊗ X₁₃₄) =
      ((β_ X₂₃₄ X₁₂₄).inv ≫ f₀) ≫ (β_ X₁₂₃ X₁₃₄).inv)
    (h₂ : (ᘁd₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₁₃ ⊗ X₀₃₄) =
      ((β_ X₁₃₄ X₀₁₄).inv ≫ f₂) ≫ (β_ X₀₁₃ X₀₃₄).inv)
    (h₄ : (ᘁd₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₁₂ ⊗ X₀₂₃) =
      ((β_ X₁₂₃ X₀₁₃).inv ≫ f₄) ≫ (β_ X₀₁₂ X₀₂₃).inv)
    (k₁ : g₁ ≫ (β_ X₂₃₄ X₀₂₄).hom ≫ (β_ X₀₂₄ X₂₃₄).hom = r₁ • g₁)
    (k₃ : g₃ ≫ (β_ X₁₂₄ X₀₁₄).hom ≫ (β_ X₀₁₄ X₁₂₄).hom = r₃ • g₃)
    (k₀ : (β_ X₁₂₄ X₂₃₄).inv ≫ (β_ X₂₃₄ X₁₂₄).inv ≫ f₀ = r₀ • f₀)
    (k₂ : (β_ X₀₁₄ X₁₃₄).inv ≫ (β_ X₁₃₄ X₀₁₄).inv ≫ f₂ = r₂ • f₂)
    (k₄ : (β_ X₀₁₃ X₁₂₃).inv ≫ (β_ X₁₂₃ X₀₁₃).inv ≫ f₄ = r₄ • f₄) :
    TensorCat.endScalar k (fifteenJ.networkMirror θ u₁ u₃ d₀ d₂ d₄) =
      r₁ * r₃ * r₀ * r₂ * r₄ * Canon.StateSum.fifteenJNeg k g₁ g₃ f₀ f₂ f₄ := by
  rw [networkMirror_eq_ribbonTrace θ hr u₁ u₃ d₀ d₂ d₄ _ _ _ _ _ h₁ h₃ h₀ h₂ h₄,
    ← catTrace_eq_ribbonTrace hθ, ← TensorCat.otherEndScalar_eq k]
  change Canon.StateSum.tenJNeg k (g₁ ≫ (β_ X₂₃₄ X₀₂₄).hom) (g₃ ≫ (β_ X₁₂₄ X₀₁₄).hom)
    ((β_ X₂₃₄ X₁₂₄).inv ≫ f₀) ((β_ X₁₃₄ X₀₁₄).inv ≫ f₂) ((β_ X₁₂₃ X₀₁₃).inv ≫ f₄) = _
  rw [Canon.StateSum.tenJNeg_eq_fifteenJNeg, Category.assoc, Category.assoc,
    k₁, k₃, k₀, k₂, k₄]
  simp only [Canon.StateSum.fifteenJNeg, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Canon.catTrace_smul,
    smul_smul]
  exact (Canon.endScalar_smul _ _).trans (by ring)

end Network

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex) (o : T.Orientation 4)
  {ι : Type i} {J : ι → C} (B : Canon.StateSum.VertexBases k J)

/-- A colouring of the complex of a triangulation as a colouring of its manifold. -/
def csbColouring
    (c : Colouring T.complex.toPreAbstractSimplicialComplex ι
      fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) :
    Canon.StateSum.CSBColouring k J (combinatorialFourManifold T hT o) where
  face σ := c.face (triangleEquiv σ)
  tet τ := c.tet (tetrahedronEquiv τ)
  pos τ := c.plus (tetrahedronEquiv τ)
  neg τ := c.minus (tetrahedronEquiv τ)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C] in
/-- The colourings of the complex of a triangulation are those of its manifold. -/
theorem bijective_csbColouring :
    Function.Bijective (csbColouring (k := k) (J := J) hT o) := by
  let e₂ : ((T.complex.toPreAbstractSimplicialComplex.OrdTriangle → ι)) ≃
      ((orderedComplex T).Simplex 2 → ι) := triangleEquiv.symm.arrowCongr (Equiv.refl ι)
  let e₃ : ((T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → ι)) ≃
      ((orderedComplex T).Simplex 3 → ι) := tetrahedronEquiv.symm.arrowCongr (Equiv.refl ι)
  exact ((Equiv.sigmaCongr e₂ fun f => Equiv.sigmaCongr e₃ fun t => Equiv.prodCongr
    (Equiv.piCongrLeft' (fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Fin (Module.finrank k (J (f τ.face0) ⊗ J (f τ.face2) ⟶ J (t τ)))) tetrahedronEquiv.symm)
    (Equiv.piCongrLeft' (fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Fin (Module.finrank k (J (f τ.face1) ⊗ J (f τ.face3) ⟶ J (t τ))))
        tetrahedronEquiv.symm)).trans
    { toFun := fun x : Σ f : (orderedComplex T).Simplex 2 → ι,
          Σ t : (orderedComplex T).Simplex 3 → ι,
          (∀ τ : (orderedComplex T).Simplex 3, Fin (Module.finrank k
            (J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide))) ⟶
              J (t τ)))) ×
          (∀ τ : (orderedComplex T).Simplex 3, Fin (Module.finrank k
            (J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide))) ⟶
              J (t τ)))) =>
        ((⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ :
          Canon.StateSum.CSBColouring k J (combinatorialFourManifold T hT o)))
      invFun := fun l => ⟨l.face, l.tet, l.pos, l.neg⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).bijective

variable [Fintype ι] [DecidableEq ι] (hJ : Canon.IsCompleteSimpleFamily k J)

/-- The twist is a non-zero scalar on each member of a complete family. -/
theorem exists_twist_scalar (hJ : Canon.IsCompleteSimpleFamily k J) :
    ∃ t : ι → kˣ, ∀ a, θ.hom.app (J a) = (t a : k) • 𝟙 (J a) := by
  have key : ∀ a, ∃ u : kˣ, θ.hom.app (J a) = (u : k) • 𝟙 (J a) := by
    intro a
    have := hJ.hasScalarEnd a
    let f : J a ⟶ J a := θ.hom.app (J a)
    refine ⟨Units.mk0 (Canon.endScalar k f) fun h => hJ.id_ne_zero a ?_,
      (Canon.endScalar_smul_id (k := k) f).symm⟩
    have hc : f ≫ (θ.app (J a)).inv = 𝟙 (J a) := (θ.app (J a)).hom_inv_id
    rw [← Canon.endScalar_smul_id (k := k) f, h, zero_smul, Limits.zero_comp] at hc
    exact hc.symm
  exact ⟨fun a => (key a).choose, fun a => (key a).choose_spec⟩

include hθ hJ in
open Classical in
/-- The products of the symbols of the 4-simplices agree, for every colouring. -/
theorem finprod_fifteenJ_eq_prod_fourSimplexValue [TensorCat.IsSemisimple C]
    (hr : TensorCat.IsRibbon θ)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex ι
      fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) :
    ∏ᶠ ξ, fifteenJ k θ J B o c ξ =
      ∏ η, Canon.StateSum.fourSimplexValue B (csbColouring hT o c) η := by
  obtain ⟨t, ht⟩ := exists_twist_scalar (θ := θ) hJ
  set P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1}
  set r : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → kˣ := fun τ =>
    t (c.tet τ) * (t (c.face τ.face0))⁻¹ * (t (c.face τ.face2))⁻¹
  have hJ' : @Canon.IsCompleteSimpleFamily k _ C _ _ _ ι
      (fun a b => Classical.propDecidable (a = b)) J := by convert hJ
  have hin : ∀ τ, fifteenJ.inward k J B c τ = (β_ _ _).hom ≫
      (B _ _ _ (c.minus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.plus τ)) ≫ (β_ _ _).hom := by
    intro τ
    rw [splitting_eq_splitting hJ' B, Category.assoc]
    rfl
  have hout : ∀ τ, (ᘁ(fifteenJ.outward k J B c τ) :
      J (c.face τ.face2) ⊗ J (c.face τ.face0) ⟶ J (c.face τ.face3) ⊗ J (c.face τ.face1)) =
      ((β_ (J (c.face τ.face0)) (J (c.face τ.face2))).inv ≫
        B _ _ _ (c.plus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.minus τ)) ≫
      (β_ (J (c.face τ.face3)) (J (c.face τ.face1))).inv := by
    intro τ
    rw [leftAdjointMate_outward, splitting_eq_splitting hJ' B]
  have hup : ∀ τ, (B _ _ _ (c.minus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.plus τ)) ≫
      (β_ (J (c.face τ.face0)) (J (c.face τ.face2))).hom ≫
        (β_ (J (c.face τ.face2)) (J (c.face τ.face0))).hom =
      (r τ : k) • (B _ _ _ (c.minus τ) ≫
        Canon.StateSum.splitting k J B _ _ _ (c.plus τ)) := by
    intro τ
    rw [Category.assoc, comp_doubleBraiding_of_twist hr.1 (ht _) (ht _) (ht _),
      Linear.comp_smul]
  have hdown : ∀ τ, (β_ (J (c.face τ.face2)) (J (c.face τ.face0))).inv ≫
      (β_ (J (c.face τ.face0)) (J (c.face τ.face2))).inv ≫
        B _ _ _ (c.plus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.minus τ) =
      (((r τ)⁻¹ : kˣ) : k) •
        (B _ _ _ (c.plus τ) ≫ Canon.StateSum.splitting k J B _ _ _ (c.minus τ)) := by
    intro τ
    rw [← Category.assoc (β_ _ _).inv, ← Category.assoc ((β_ _ _).inv ≫ _), ← Linear.smul_comp]
    congr 1
    have h := congrArg (fun g => (((r τ)⁻¹ : kˣ) : k) • ((β_ _ _).inv ≫ (β_ _ _).inv ≫ g))
      (doubleBraiding_comp_of_twist hr.1 (ht (c.face τ.face0)) (ht (c.face τ.face2))
        (ht (c.tet τ)) (B _ _ _ (c.plus τ)))
    simp only [Linear.comp_smul, smul_smul, Iso.inv_hom_id_assoc] at h
    rw [show (((r τ)⁻¹ : kˣ) : k) * (t (c.tet τ) * (t (c.face τ.face0))⁻¹ *
      (t (c.face τ.face2))⁻¹ : kˣ) = 1 from (r τ).inv_mul, one_smul] at h
    rw [Category.assoc]
    exact h.symm
  have hval : ∀ η : (orderedComplex T).Simplex 4,
      fifteenJ k θ J B o c (fourSimplexEquiv η) =
        ((if fourSimplexEquiv η ∈ P then r (fourSimplexEquiv η).face4 *
              r (fourSimplexEquiv η).face2 * r (fourSimplexEquiv η).face0 *
              (r (fourSimplexEquiv η).face3)⁻¹ * (r (fourSimplexEquiv η).face1)⁻¹
            else (r (fourSimplexEquiv η).face4 * r (fourSimplexEquiv η).face2 *
              r (fourSimplexEquiv η).face0 * (r (fourSimplexEquiv η).face3)⁻¹ *
              (r (fourSimplexEquiv η).face1)⁻¹)⁻¹ : kˣ) : k) *
          Canon.StateSum.fourSimplexValue B (csbColouring hT o c) η := by
    intro η
    set ξ := fourSimplexEquiv η
    have hP : ξ ∈ P ↔ o.sign (simplexEquiv T 4 η) = 1 := by
      have hv : ∀ i, (simplexEquiv T 4 η).vertex i = ξ.toFun i := fun i => by
        rw [vertex_simplexEquiv]
        fin_cases i <;> rfl
      exact ⟨fun ⟨s, hs, h⟩ =>
        simplex_eq_of_vertex_eq (fun i => (hs i).trans (hv i).symm) ▸ h, fun h => ⟨_, hv, h⟩⟩
    rw [fifteenJ_eq_symbol J B hr]
    unfold fifteenJ.symbol
    by_cases h : ξ ∈ P
    · rw [if_pos h]
      simp only [P, Set.mem_ofPred_eq] at h
      rw [if_pos h,
        endScalar_network hθ (hin ξ.face4) (hin ξ.face2) (hin ξ.face0) (hout ξ.face3)
          (hout ξ.face1) (hup ξ.face4) (hup ξ.face2) (hup ξ.face0) (hdown ξ.face3)
          (hdown ξ.face1)]
      push_cast
      congr 1
      unfold Canon.StateSum.fourSimplexValue
      exact (if_pos (hP.1 h)).symm
    · rw [if_neg h]
      simp only [P, Set.mem_ofPred_eq] at h
      rw [if_neg h,
        endScalar_networkMirror hθ hr (hin ξ.face1) (hin ξ.face3) (hout ξ.face0) (hout ξ.face2)
          (hout ξ.face4) (hup ξ.face1) (hup ξ.face3) (hdown ξ.face0) (hdown ξ.face2)
          (hdown ξ.face4)]
      congr 1
      · simp only [mul_inv_rev, inv_inv, Units.val_mul]
        ring
      · unfold Canon.StateSum.fourSimplexValue
        exact (if_neg fun h' => h (hP.2 h')).symm
  rw [← finprod_comp_equiv fourSimplexEquiv, finprod_eq_prod_of_fintype]
  refine (Finset.prod_congr rfl fun η _ => hval η).trans ?_
  refine Finset.prod_mul_distrib.trans ?_
  refine Eq.trans (congrArg (· * _) ?_) (one_mul _)
  have hbal := finprod_dumbbell_eq_one o P (fun _ => Iff.rfl) r
  rw [← finprod_comp_equiv fourSimplexEquiv, finprod_eq_prod_of_fintype] at hbal
  refine ((Units.coe_prod _ _).symm.trans ?_).trans ((congrArg Units.val hbal).trans Units.val_one)
  congr!

include hθ hJ in
open Classical in
/-- The state sum of a triangulated combinatorial 4-manifold is the state sum of Crane, Yetter
and Kauffman of its ordered oriented combinatorial 4-manifold. -/
theorem stateSum_eq_craneYetterSum [TensorCat.IsSemisimple C] (hr : TensorCat.IsRibbon θ) :
    IsStateSum.stateSum k θ J B o =
      Canon.StateSum.craneYetterSum k J (combinatorialFourManifold T hT o) B := by
  unfold IsStateSum.stateSum Canon.StateSum.craneYetterSum
  rw [finsum_eq_of_bijective (csbColouring hT o) (bijective_csbColouring hT o)
    (g := fun l => Canon.StateSum.colouringWeight B l), finsum_eq_sum_of_fintype]
  intro c
  unfold Canon.StateSum.colouringWeight
  have hv : {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} = Set.univ :=
    Set.eq_univ_of_forall T.singleton_mem
  have he : Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge =
      Fintype.card ((orderedComplex T).Simplex 1) := by
    rw [← Nat.card_congr edgeEquiv, Nat.card_eq_fintype_card]
  rw [finsum_eq_sum_of_fintype, ← finprod_comp_equiv triangleEquiv, finprod_eq_prod_of_fintype,
    ← finprod_comp_equiv tetrahedronEquiv, finprod_eq_prod_of_fintype,
    finprod_fifteenJ_eq_prod_fourSimplexValue hθ hT o B hJ hr c, hv, Set.ncard_univ,
    Nat.card_eq_fintype_card, Canon.StateSum.card_simplex_zero, he]
  simp only [← qdim_eq_ribbonScalarDim hθ]
  rfl

end CraneYetter.Bridge
