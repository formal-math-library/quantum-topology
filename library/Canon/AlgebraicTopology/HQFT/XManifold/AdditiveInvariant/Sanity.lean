/-
Tests for additive invariants of X-cobordisms.
-/
import Canon.AlgebraicTopology.HQFT.XManifold.AdditiveInvariant
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.HQFT.AbsorbCylinder
import Canon.Lemmas.HQFT.StateSum.Cylinder.Compare
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows

/-!
# Tests for additive invariants of X-cobordisms

* An additive invariant vanishes on cylinders, and a homotopy quantum field theory rescaled by it is
  a homotopy quantum field theory: `ComplementaryLemmas.AdditiveInvariant.rescaled`.
* The Euler characteristic relative to the incoming base is an additive invariant:
  `ComplementaryLemmas.AdditiveInvariant.isAdditiveInvariant_relativeEuler`.
-/

noncomputable section

namespace ComplementaryLemmas.AdditiveInvariant

open HQFT AlgebraicTopology Manifold Set
open scoped TensorProduct Manifold ContDiff

universe u v w

section Rescaling

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {ρ : XCobordism.{u} X x n → ℤ}
  (hρ : XCobordism.IsAdditiveInvariant ρ)

include hρ

/-- An additive invariant does not change under a homotopy of the characteristic map relative to the
boundary. -/
theorem apply_of_homotopicRel (W : XCobordism.{u} X x n) (g : C(W.W, X))
    (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x)
    (h : W.charMap.HomotopicRel g ((𝓡∂ (n + 1)).boundary W.W)) :
    ρ (XCobordism.mk W.toCobordism g h₀ h₁) = ρ W := by
  have hW : W.basepoints ⊆ (𝓡∂ (n + 1)).boundary W.W := by
    rw [← W.range_union]
    exact Set.union_subset_union (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  exact hρ.homotopy W g h₀ h₁ (h.map fun F => ⟨F.toHomotopy, fun t w hw => F.prop t w (hW hw)⟩)

/-- An additive invariant vanishes on the cylinder with a constant characteristic map along the
segments. -/
theorem apply_cylinderCobordism (M : XManifold.{u} X x n) : ρ M.cylinderCobordism = 0 := by
  obtain ⟨u, h₀, h₁, D, -, -, h⟩ := M.cylinderCobordism.exists_absorbed₀
  have h1 := hρ.additive _ _ _ _ D
  rw [apply_of_homotopicRel hρ _ u h₀ h₁ h.symm] at h1
  exact add_eq_right.1 h1.symm

/-- **An additive invariant vanishes on every cylinder.** -/
theorem apply_cylinder {M : XManifold.{u} X x n} {W : XCobordism.{u} X x n} (C : M.Cylinder W) :
    ρ W = 0 := by
  let d := C.diffeomorphOfStandard
  let g : C(M.cylinderCobordism.W, X) := W.charMap.comp ⟨d, d.continuous⟩
  have hg₀ (m : M.M) : g (M.slice ⊥ m) = M.charMap m :=
    (congrArg W.charMap (C.zero m)).trans (C.base₀.charMap_comp m)
  have hg₁ (m : M.M) : g (M.slice ⊤ m) = M.charMap m :=
    (congrArg W.charMap (C.one m)).trans (C.base₁.charMap_comp m)
  have h₀ (p : M.M) (hp : p ∈ M.basepoints) : g (M.slice ⊥ p) = x :=
    (hg₀ p).trans (M.charMap_basepoint p hp)
  have h₁ (p : M.M) (hp : p ∈ M.basepoints) : g (M.slice ⊤ p) = x :=
    (hg₁ p).trans (M.charMap_basepoint p hp)
  let e : (XCobordism.mk M.cylinderCobordism.toCobordism g h₀ h₁).XHomeomorph W :=
    { toDiffeomorph := d
      isPreserving := C.isPreserving_diffeomorphOfStandard
      base₀ := { C.base₀ with charMap_comp := fun m => congrArg W.charMap (C.zero m).symm }
      base₁ := { C.base₁ with charMap_comp := fun m => congrArg W.charMap (C.one m).symm }
      incl₀_comp := C.zero
      incl₁_comp := C.one
      charMap_comp := fun _ => rfl }
  rw [← hρ.xHomeomorph _ _ e, hρ.homotopy M.cylinderCobordism g h₀ h₁ ?_,
    apply_cylinderCobordism hρ]
  let q : C(InstantonFloer.OrientedCylinder.Space n M.M, unitInterval × M.M) :=
    ⟨Manifold.ProdOverHalfSpace.toProd (m := n),
      (Manifold.ModelChange.homeomorph _ _ _).symm.continuous⟩
  refine ⟨⟨⟨⟨fun p => W.charMap (C.toDiffeomorph ((q p.2).2, (p.1 * (q p.2).1 : unitInterval))),
    ?_⟩, fun w => ?_, fun w => ?_⟩, fun t w hw => ?_⟩⟩
  · have := C.toDiffeomorph.continuous
    fun_prop
  · exact (congrArg (fun t : unitInterval => W.charMap (C.toDiffeomorph ((q w).2, t)))
      (zero_mul _)).trans (hg₀ (q w).2)
  · exact congrArg (fun t : unitInterval => W.charMap (C.toDiffeomorph ((q w).2, t))) (one_mul _)
  · rcases hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact (C.charMap_basepoint p hp _).trans (M.charMap_basepoint p hp).symm
    · exact (C.charMap_basepoint p hp _).trans (M.charMap_basepoint p hp).symm

variable {K : Type w} [CommRing K] (k : Kˣ) (H : HQFT.{u} X x n K)

/-- **Rescaling.** Multiplying the homomorphism of every X-cobordism by the power of a unit whose
exponent is an additive invariant turns a homotopy quantum field theory into another one. -/
def rescaled : HQFT.{u} X x n K where
  space := H.space
  act := H.act
  τ := (H.toData.rescale k ρ).τ
  projective := H.projective
  finite := H.finite
  act_comp := H.act_comp
  act_isotopic := H.act_isotopic
  tensorIso := H.tensorIso
  tensorIso_natural := H.tensorIso_natural
  tensorIso_swap := H.tensorIso_swap
  tensorIso_assoc := H.tensorIso_assoc
  unitIso := H.unitIso
  tensorIso_unit_right := H.tensorIso_unit_right
  tensorIso_unit_left := H.tensorIso_unit_left
  τ_natural {W W'} F := by
    change ((k ^ ρ W' : Kˣ) : K) • (H.τ W' ∘ₗ _) = _ ∘ₗ (((k ^ ρ W : Kˣ) : K) • H.τ W)
    rw [LinearMap.comp_smul, hρ.xHomeomorph _ _ F, H.τ_natural F]
  τ_disjointUnion {W₁ W₂ W} D := by
    change _ ∘ₗ (((k ^ ρ W : Kˣ) : K) • H.τ W) = TensorProduct.map
      (((k ^ ρ W₁ : Kˣ) : K) • H.τ W₁) (((k ^ ρ W₂ : Kˣ) : K) • H.τ W₂) ∘ₗ _
    rw [LinearMap.comp_smul, H.τ_disjointUnion D, hρ.disjointUnion _ _ _ D, zpow_add, Units.val_mul,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, LinearMap.smul_comp]
  τ_gluing {W₀ W₁ W} f G := by
    change ((k ^ ρ W : Kˣ) : K) • (H.τ W ∘ₗ _) = _ ∘ₗ (((k ^ ρ W₁ : Kˣ) : K) • H.τ W₁) ∘ₗ _ ∘ₗ
      (((k ^ ρ W₀ : Kˣ) : K) • H.τ W₀)
    rw [H.τ_gluing f G, hρ.additive _ _ _ f G, zpow_add, Units.val_mul, LinearMap.comp_smul,
      LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_smul, smul_smul]
  τ_cylinder {M W} C := by
    change ((k ^ ρ W : Kˣ) : K) • (H.τ W ∘ₗ _) = _
    rw [apply_cylinder hρ C, zpow_zero, Units.val_one, one_smul, H.τ_cylinder C]
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ := by
    change ((k ^ ρ (XCobordism.mk W.toCobordism g h₀ h₁) : Kˣ) : K) • (H.τ _ ∘ₗ _) =
      _ ∘ₗ (((k ^ ρ W : Kˣ) : K) • H.τ W)
    rw [apply_of_homotopicRel hρ W g h₀ h₁ hg, LinearMap.comp_smul,
      H.τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁]

/-- The rescaled theory has the rescaled assignments. -/
theorem rescaled_toData : (rescaled hρ k H).toData = H.toData.rescale k ρ := rfl

/-- The rescaled homomorphism of a disjoint union is the tensor product of the rescaled
homomorphisms of the pieces. -/
theorem rescale_disjointUnion {W₁ W₂ W : XCobordism.{u} X x n} (D : W₁.DisjointUnion W₂ W) :
    (H.tensorIso D.base₁).toLinearMap ∘ₗ (H.toData.rescale k ρ).τ W =
      TensorProduct.map ((H.toData.rescale k ρ).τ W₁) ((H.toData.rescale k ρ).τ W₂) ∘ₗ
        (H.tensorIso D.base₀).toLinearMap := (rescaled hρ k H).τ_disjointUnion D

end Rescaling

section Euler

/-- The Euler characteristic of a compact space made of two disjoint pieces. -/
theorem eulerCharacteristic_of_isCompl {A B Z : Type} [TopologicalSpace A] [T2Space A]
    [CompactSpace A] [TopologicalSpace B] [T2Space B] [CompactSpace B] [TopologicalSpace Z]
    [T2Space Z] {i : A → Z} {j : B → Z} (hi : Continuous i) (hj : Continuous j)
    (hi' : Function.Injective i) (hj' : Function.Injective j) (h : IsCompl (range i) (range j))
    {k l : ℕ} (hA : IsHomologyFinite A k) (hB : IsHomologyFinite B l) :
    eulerCharacteristic Z = eulerCharacteristic A + eulerCharacteristic B := by
  have := eulerCharacteristic_add_of_collars (F := PEmpty) (.of_isEmpty fun p => p.2.elim)
    (.of_isEmpty fun p => p.2.elim) hi hj hi' hj' (codisjoint_iff.1 h.codisjoint)
    (fun a b => ⟨fun hab => (Set.disjoint_left.1 h.disjoint ⟨a, rfl⟩ ⟨b, hab.symm⟩).elim,
      fun ⟨y, _⟩ => y.elim⟩) hA hB isHomologyFinite_of_isEmpty
  rwa [eulerCharacteristic_of_isEmpty (X := PEmpty), add_zero] at this

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The Euler characteristic of an X-cobordism relative to its incoming base. -/
def relativeEuler (W : XCobordism.{0} X x n) : ℤ :=
  eulerCharacteristic W.W - eulerCharacteristic W.base₀.M

/-- **The Euler characteristic relative to the incoming base is an additive invariant.** -/
theorem isAdditiveInvariant_relativeEuler :
    XCobordism.IsAdditiveInvariant (relativeEuler (X := X) (x := x) (n := n)) where
  xHomeomorph W W' F := congrArg₂ (· - ·)
    (eulerCharacteristic_eq_of_homeomorph F.toDiffeomorph.toHomeomorph)
    (eulerCharacteristic_eq_of_homeomorph F.base₀.toDiffeomorph.toHomeomorph)
  homotopy _ _ _ _ _ := rfl
  additive W₀ W₁ W f G := by
    obtain ⟨c₀, hc₀, hi₀, h₀⟩ := W₀.exists_baseCollar₁
    obtain ⟨c₁, hc₁, hi₁, h₁⟩ := W₁.exists_baseCollar₀
    have e₀ := hc₀.isLocalHomeomorph.isOpenEmbedding_of_injective hi₀
    have e₁ := (hc₁.isLocalHomeomorph.isOpenEmbedding_of_injective hi₁).comp
      (Topology.IsOpenEmbedding.id.prodMap f.toDiffeomorph.toHomeomorph.isOpenEmbedding)
    obtain ⟨n₀, f₀⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ (n + 1)) W₀.W
    obtain ⟨n₁, f₁⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ (n + 1)) W₁.W
    obtain ⟨n₂, f₂⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 n) W₀.base₁.M
    have h := eulerCharacteristic_add_of_collars e₀ e₁ G.isClosedEmbedding₀.continuous
      G.isClosedEmbedding₁.continuous G.isClosedEmbedding₀.injective G.isClosedEmbedding₁.injective
      G.range_union (fun a b => ⟨fun hab => ?_, ?_⟩) f₀ f₁ f₂
    · have hF := eulerCharacteristic_eq_of_homeomorph f.toDiffeomorph.toHomeomorph
      have hB := eulerCharacteristic_eq_of_homeomorph G.base₀.toDiffeomorph.toHomeomorph
      change eulerCharacteristic W₀.base₁.M = eulerCharacteristic W₁.base₀.M at hF
      change eulerCharacteristic W₀.base₀.M = eulerCharacteristic W.base₀.M at hB
      unfold relativeEuler
      omega
    · obtain ⟨y, hy⟩ := G.range_inter.subset ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩⟩
      refine ⟨y, (G.isClosedEmbedding₀.injective hy).symm.trans (h₀ y).symm,
        G.isClosedEmbedding₁.injective (hab.symm.trans (hy.symm.trans ((G.glue y).trans ?_)))⟩
      exact congrArg G.j₁ (h₁ _).symm
    · rintro ⟨y, rfl, rfl⟩
      exact (congrArg G.j₀ (h₀ y)).trans ((G.glue y).trans (congrArg G.j₁ (h₁ _).symm))
  disjointUnion W₁ W₂ W D := by
    obtain ⟨n₁, f₁⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ (n + 1)) W₁.W
    obtain ⟨n₂, f₂⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ (n + 1)) W₂.W
    obtain ⟨m₁, g₁⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 n) W₁.base₀.M
    obtain ⟨m₂, g₂⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 n) W₂.base₀.M
    have h := eulerCharacteristic_of_isCompl D.isLocalDiffeomorph_i.contMDiff.continuous
      D.isLocalDiffeomorph_j.contMDiff.continuous D.injective_i D.injective_j D.isCompl_range f₁ f₂
    have h₀ : eulerCharacteristic W.base₀.M = eulerCharacteristic W₁.base₀.M +
        eulerCharacteristic W₂.base₀.M := eulerCharacteristic_of_isCompl
      D.base₀.isLocalDiffeomorph_i.contMDiff.continuous
      D.base₀.isLocalDiffeomorph_j.contMDiff.continuous D.base₀.injective_i D.base₀.injective_j
      D.base₀.isCompl_range g₁ g₂
    unfold relativeEuler
    omega

/-- The value on a cylinder with both ends outgoing is the Euler characteristic of the manifold. -/
theorem relativeEuler_cup (M : XManifold.{0} X x n) :
    relativeEuler (FieldTheoryResults.HQFTUnique.cup M.cylinderCobordism) = eulerCharacteristic M.M := by
  have h := sub_eq_zero.1 (apply_cylinderCobordism isAdditiveInvariant_relativeEuler M)
  have h₀ : eulerCharacteristic (Model.emptyX X x n).M = 0 := eulerCharacteristic_of_isEmpty
  exact (congrArg₂ (· - ·) h h₀).trans (sub_zero _)

end Euler

end ComplementaryLemmas.AdditiveInvariant

end
