/-
Tests for the weights of the colourings of a shadow in a multiplicity-free category.
-/
import Canon.Lemmas.FurtherNotions.SymbolWeight.Semion
import Canon.Lemmas.FurtherNotions.SymbolWeight.Weight
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.Shadow.PointedSymbol
import Canon.Lemmas.TensorCat.VecG.FusionRules
import Canon.Lemmas.TensorCat.VecG.SingleBraiding
import Canon.FurtherNotions.SymbolWeight
import Canon.StatementNotions.ShadowWeight.Sanity
import Canon.TensorCat.FusionRules
import Canon.TensorCat.IsingModular.Sanity
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# Tests for the weights of colourings without multiplicities

Fusion categories are multiplicity-free if their fusion rules are at most one.  The Ising categories
are, and the representations of the alternating group of degree four are not: the rotations of a
tetrahedron occur twice in their tensor square.

Each colouring of a closed shadowed polyhedron has exactly one weight by 6j-symbols, and it is the
weight that is defined by contractions for all modular categories.  The weights are computed for a
sphere and for three discs on a circle, and their sum for the suspended tetrahedral graph.  With
symmetric vectors the symbols are numbers that depend on the six colours alone.  There are such
vectors for three anyons, but not for semions.
-/

namespace FurtherNotions.SymbolWeightSanity

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex FurtherTheory
  FurtherTheory.ShadowFrames FurtherTheory.ThreeDiscs StatementNotions StatementNotions.ShadowCircles
  StatementNotions.ShadowWeightSanity

universe w v u

/-! ### Multiplicity-free categories -/

section MultiplicityFree

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- **By the fusion rules.**  A category with the fusion rules `N` is multiplicity-free exactly if
these numbers are at most one. -/
theorem isMultiplicityFree_iff {ι : Type*} [Zero ι] {N : ι → ι → ι → ℕ} {L : ι → C}
    (h : RealisesFusionRules k N L) : IsMultiplicityFree k C ↔ ∀ i j l, N i j l ≤ 1 := by
  obtain ⟨-, hS, -, hL, hN⟩ := h
  refine ⟨fun h i j l => hN i j l ▸ h _ _ _ (hS i) (hS j) (hS l), fun h X Y Z hX hY hZ => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hL X hX
  obtain ⟨j, ⟨e'⟩⟩ := hL Y hY
  obtain ⟨l, ⟨e''⟩⟩ := hL Z hZ
  rw [fusionCoeff_congr k e e' e'', hN]
  exact h i j l

/-- **Graded vector spaces** of a group are multiplicity-free, for every associator. -/
theorem isMultiplicityFree_vecG {G : Type*} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    IsMultiplicityFree k (VecG k ω) := by
  classical
  exact (isMultiplicityFree_iff (VecG.hasFusionRules_single Additive.toMul rfl)).2 fun i j l => by
    split_ifs <;> simp

open Limits in
/-- **Ising categories** are multiplicity-free. -/
theorem isMultiplicityFree_of_isIsingFusion [IsAlgClosed k] (h : IsIsingFusion k C) :
    IsMultiplicityFree k C := by
  obtain ⟨hF, δ, X, hδ, hX, h0, hall, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩, b, ⟨hb⟩, ⟨e₄⟩⟩ :=
    (IsingModularSanity.isIsingFusion_iff_fusion_rules k C).1 h
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have key : ∀ {A Z : C}, Simple Z → Simple A → ∀ {B : C}, (B ≅ A) →
      Module.finrank k (Z ⟶ B) ≤ 1 := fun {A Z} hZ hA {B} e =>
    (Linear.homCongr k (Iso.refl Z) e).finrank_eq.trans_le (finrank_hom_simple_simple_le_one k Z A)
  have hsum : ∀ Z : C, Simple Z → Module.finrank k (Z ⟶ X ⊗ X) ≤ 1 := fun Z hZ => by
    rw [(Linear.homCongr k (Iso.refl Z) e₄).finrank_eq]
    have hb' : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := IsBilimit.binary_total hb
    have hinj : ∀ {A : C} (p : b.pt ⟶ A), Simple A →
        (∀ f : Z ⟶ b.pt, f ≫ p = 0 → f = 0) → Module.finrank k (Z ⟶ b.pt) ≤ 1 := fun {A} p hA h =>
      (LinearMap.finrank_le_finrank_of_injective (f := Linear.rightComp k Z p)
        ((injective_iff_map_eq_zero _).2 h)).trans (finrank_hom_simple_simple_le_one k Z A)
    have hzero : ∀ {A : C} (f : Z ⟶ A), Simple A → IsEmpty (Z ≅ A) → f = 0 := fun f hA h => by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact h.false (asIso f)
    rcases isEmpty_or_nonempty (Z ≅ 𝟙_ C) with hZ1 | ⟨⟨i⟩⟩
    · refine hinj b.snd hδ fun f hf => ?_
      rw [← Category.comp_id f, ← hb', Preadditive.comp_add, reassoc_of% hf,
        reassoc_of% hzero (f ≫ b.fst) h1 hZ1, zero_comp, zero_comp, add_zero]
    · refine hinj b.fst h1 fun f hf => ?_
      rw [← Category.comp_id f, ← hb', Preadditive.comp_add, reassoc_of% hf,
        reassoc_of% hzero (f ≫ b.snd) hδ ⟨fun j => h0.false (j.symm ≪≫ i)⟩, zero_comp, zero_comp,
        add_zero]
  intro A B Z hA hB hZ
  rcases hall A hA with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩ <;> rcases hall B hB with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩ <;>
    rw [fusionCoeff_congr k a b (Iso.refl Z)]
  · exact key hZ h1 (λ_ _)
  · exact key hZ hδ (λ_ _)
  · exact key hZ hX (λ_ _)
  · exact key hZ hδ (ρ_ _)
  · exact key hZ h1 e₁
  · exact key hZ hX e₂
  · exact key hZ hX (ρ_ _)
  · exact key hZ hX e₃
  · exact hsum Z hZ

/-- The rotations of a tetrahedron, as matrices for the three lines through the midpoints of
opposite edges. -/
def rotation (g : alternatingGroup (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
  let v : Fin 3 → Fin 4 → ℤ := ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
  (∑ x, v i (g.1 x) * v j x) / 4

/-- The representation of the alternating group of degree four by the rotations of a
tetrahedron. -/
noncomputable def tetrahedral : FDRep ℂ (alternatingGroup (Fin 4)) :=
  FDRep.of (V := Fin 3 → ℂ)
    { toFun := fun g => Matrix.toLin' ((rotation g).map (Int.castRingHom ℂ))
      map_one' := by
        rw [show rotation 1 = 1 by decide +kernel, Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.toLin'_one]
        rfl
      map_mul' := fun g h => by
        rw [show rotation (g * h) = rotation g * rotation h by revert g h; decide +kernel,
          Matrix.map_mul, Matrix.toLin'_mul]
        rfl }

theorem character_tetrahedral (g : alternatingGroup (Fin 4)) :
    tetrahedral.character g = ((rotation g).trace : ℤ) := by
  change LinearMap.trace ℂ (Fin 3 → ℂ) (Matrix.toLin' ((rotation g).map (Int.castRingHom ℂ))) = _
  rw [Matrix.trace_toLin'_eq]
  simp [Matrix.trace]

theorem card_alternatingGroup_four : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The rotations of a tetrahedron are an irreducible representation. -/
theorem simple_tetrahedral : Simple tetrahedral := by
  rw [FDRep.simple_iff_char_is_norm_one, card_alternatingGroup_four]
  simp only [character_tetrahedral]
  exact_mod_cast (by decide +kernel : ∑ g : alternatingGroup (Fin 4),
    (rotation g).trace * (rotation g⁻¹).trace = 12)

/-- The rotations of a tetrahedron occur twice in their tensor square. -/
theorem fusionCoeff_tetrahedral : fusionCoeff ℂ tetrahedral tetrahedral tetrahedral = 2 := by
  have : Invertible (Nat.card (alternatingGroup (Fin 4)) : ℂ) :=
    invertibleOfNonzero (by rw [card_alternatingGroup_four]; norm_num)
  have h := FDRep.scalar_product_char_eq_finrank_equivariant tetrahedral (tetrahedral ⊗ tetrahedral)
  have h' : ∑ g : alternatingGroup (Fin 4), (tetrahedral ⊗ tetrahedral).character g *
      tetrahedral.character g⁻¹ = 24 := by
    simp only [FDRep.char_tensor, Pi.mul_apply, character_tetrahedral]
    exact_mod_cast (by decide +kernel : ∑ g : alternatingGroup (Fin 4),
      (rotation g).trace * (rotation g).trace * (rotation g⁻¹).trace = 24)
  rw [h', card_alternatingGroup_four] at h
  exact_mod_cast (show (fusionCoeff ℂ tetrahedral tetrahedral tetrahedral : ℂ) = 2 by
    rw [TensorCat.fusionCoeff, ← h]; norm_num)

/-- **With multiplicities.**  The representations of the alternating group of degree four are not
multiplicity-free. -/
theorem not_isMultiplicityFree_fdRep :
    ¬IsMultiplicityFree ℂ (FDRep ℂ (alternatingGroup (Fin 4))) := fun h => by
  have h := h _ _ _ simple_tetrahedral simple_tetrahedral simple_tetrahedral
  rw [fusionCoeff_tetrahedral] at h
  omega

end MultiplicityFree

/-! ### Symmetric 6j-symbols -/

section Symmetric

variable {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] (k : Type w) [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsRibbon θ) (V : ι → C) (r : ι → k)

/-- **Symmetric normalised vectors**: one vector for any three legs.  The normalised transpositions
of the legs carry these vectors to each other, and the vectors of opposite legs pair to `1`. -/
structure SymmetricVectors where
  /-- The vector of three legs. -/
  vec : ∀ x y z : ι × Bool, multiplicitySpace V x y z
  swapFirst_vec : ∀ x y z, swapFirst k V r (vec x y z) = vec y x z
  swapLast_vec : ∀ x y z, swapLast k V r (vec x y z) = vec x z y
  germPairing_vec : ∀ x y z, Nontrivial (multiplicitySpace V x y z) →
    germPairing k hθ V (vec x y z) (vec (negLeg z) (negLeg y) (negLeg x)) = 1

namespace SymmetricVectors

variable {k hθ V r} (s : SymmetricVectors k hθ V r)

/-- **The symmetric 6j-symbol** of six colours. -/
noncomputable def sixJ (a b c d e f : ι × Bool) : k :=
  normalisedSixJ k θ V (s.vec a b c) (s.vec (negLeg c) d e) (s.vec (negLeg e) f (negLeg a))
    (s.vec (negLeg f) (negLeg d) (negLeg b))

/-- The vectors of equal legs are equal. -/
theorem recast_vec {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y') (hz : z = z') :
    recast V (s.vec x y z) = s.vec x' y' z' := by
  subst hx hy hz
  exact recast_self V _

/-- The vectors do not depend on the order of the legs. -/
theorem relist_vec {E : Type*} [DecidableEq E] (leg : E → ι × Bool) {p q : Fin 3 → E}
    (hq : Function.Injective q) (hpq : ∀ i, q i ∈ Set.range p) :
    relist k V r leg p q (s.vec (leg (p 0)) (leg (p 1)) (leg (p 2))) =
      s.vec (leg (q 0)) (leg (q 1)) (leg (q 2)) := by
  have h := listing_cases hq hpq
  rw [relist]
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;> (try rw [swapFirst_vec]) <;> (try rw [swapLast_vec]) <;>
    (try rw [swapFirst_vec])
  · exact s.recast_vec (by rw [h₁]) (by rw [h₁]) (by rw [h₁])
  · exact s.recast_vec (by rw [h₂]; rfl) (by rw [h₂]; rfl) (by rw [h₂]; rfl)
  · exact s.recast_vec (by rw [h₃]; rfl) (by rw [h₃]; rfl) (by rw [h₃]; rfl)
  · exact s.recast_vec (by rw [h₄]; rfl) (by rw [h₄]; rfl) (by rw [h₄]; rfl)
  · exact s.recast_vec (by rw [h₅]; rfl) (by rw [h₅]; rfl) (by rw [h₅]; rfl)
  · simp only [h₁, h₂, h₃, h₄, h₅, false_or] at h
    exact s.recast_vec (by rw [h]; rfl) (by rw [h]; rfl) (by rw [h]; rfl)

end SymmetricVectors

open Pointed in
attribute [local instance] fact_prime_seven in
/-- **Three anyons** `0`, `1` and `2` with the braiding `2 ^ (x * y)` have symmetric vectors. -/
theorem nonempty_symmetricVectors_bicharThree :
    Nonempty (SymmetricVectors (ZMod 7) (isRibbon_quadraticTwist bicharThree)
      (fun x : ZMod 3 => ⟨x⟩) fun x => 4 ^ x.val ^ 2) := by
  let V : ZMod 3 → Pointed bicharThree := fun x => ⟨x⟩
  let d : ZMod 3 × Bool → ZMod 3 := fun x => (legObj V x).deg
  let v : ∀ x y z, multiplicitySpace V x y z := fun x y z =>
    if h : 0 = d x + (d y + d z) then ofScalar 1 h else 0
  have hv : ∀ x y z, scalar (v x y z) = if 0 = d x + (d y + d z) then 1 else 0 := fun x y z => by
    simp only [v]
    split_ifs <;> rfl
  have hd : d = fun x => if x.2 then x.1 else -x.1 := by
    ext ⟨x, _ | _⟩ <;> rfl
  have h0 : ∀ x : ZMod 3 × Bool, (4 : ZMod 7) ^ x.1.val ^ 2 ≠ 0 := by decide
  have hc : ∀ x, capFactor V bicharThree.quadratic x = 1 := by
    rintro ⟨x, _ | _⟩
    · rfl
    · revert x
      decide
  have hn : ∀ x y z, 0 = d x + (d y + d z) →
      0 = d (negLeg z) + (d (negLeg y) + d (negLeg x)) := by
    simp only [hd]
    decide
  refine ⟨⟨v, fun x y z => hom_ext ?_, fun x y z => hom_ext ?_, fun x y z _ => ?_⟩⟩
  · rw [scalar_swapFirst, div_mul_eq_mul_div, div_eq_iff (h0 z), hv, hv]
    simp only [hd]
    revert x y z
    decide
  · rw [scalar_swapLast, div_mul_eq_mul_div, div_eq_iff (h0 x), hv, hv]
    simp only [hd]
    revert x y z
    decide
  · obtain ⟨f, hf⟩ := exists_ne (0 : multiplicitySpace V x y z)
    have h : 0 = d x + (d y + d z) := by_contra fun h => hf (hom_ext (scalar_eq_zero f h))
    refine (germPairing_eq ..).trans ((multiplicityPairing_eq V _ _ _).trans ?_)
    rw [hc, hc, hc, hv, hv, if_pos h, if_pos (hn _ _ _ h)]
    simp

open SymbolWeight in
/-- The braiding of a semion with itself, and of a unit object with itself. -/
theorem braiding_self {X : Semions} {g : Multiplicative (ZMod 2)} (e : X ≅ VecG.single ℂ _ g) :
    (β_ X X).hom = (VecG.semion.1.2 g g : ℂ) • 𝟙 _ := by
  rw [← cancel_mono (e.hom ⊗ₘ e.hom), ← BraidedCategory.braiding_naturality,
    VecG.braiding_hom_single_self, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
    Category.id_comp]

open SymbolWeight groupCohomology in
/-- **Symmetric vectors need not exist.**  In the semion category with dimensions `1` the exchange
of two semions changes the sign of a vector. -/
theorem isEmpty_symmetricVectors_semion {r : VecG.SemionClass → ℂ}
    (hr : ∀ a, r a ^ 2 = twistScalar ℂ (VecG.twist VecG.semion) a.out) :
    IsEmpty (SymmetricVectors ℂ VecG.isModular_semion.1.2 SimpleClass.out r) := by
  refine ⟨fun s => ?_⟩
  have key : ∀ g, r (VecG.semionClass g) * r (VecG.semionClass g) / r (VecG.semionClass 1) *
      VecG.semion.1.2 g g = 1 := fun g => by
    let x := (VecG.semionClass g, true)
    let z := (VecG.semionClass 1, true)
    have hn : Nontrivial (multiplicitySpace SimpleClass.out x x z) := by
      simp only [nontrivial_multiplicitySpace_iff, x, z, VecG.semionClass,
        VecG.classDeg_simpleClassEquiv]
      revert g
      decide
    have hv : s.vec x x z ≠ 0 := fun h0 => by
      have h := s.germPairing_vec _ _ _ hn
      rw [h0, germPairing_eq, Shadow.multiplicityPairing_eq_pairForm, map_zero] at h
      exact zero_ne_one h
    obtain ⟨e⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ
      (mulAbelianCocycles₃.toCocycle VecG.semion) g
    have hb : (β_ (legObj SimpleClass.out x) (legObj SimpleClass.out x)).hom = _ := braiding_self e
    have h := s.swapFirst_vec x x z
    rw [swapFirst, hb] at h
    simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, Category.comp_id, smul_smul] at h
    exact smul_left_injective ℂ hv (h.trans (one_smul ℂ _).symm)
  have h0 := key 1
  have h1 := key VecG.genTwo
  simp only [← pow_two, hr, VecG.twistScalar_semionClass, VecG.semion_braid] at h0 h1
  simp only [VecG.one_ne_genTwo, if_false, false_and, Units.val_one, mul_one, one_div]
    at h0
  norm_num [VecG.imagUnit, div_eq_mul_inv, h0] at h1

end Symmetric

/-! ### Weights -/

section Weights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hC : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  {r : SimpleClass C → k} (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out)
  (hr' : haveI := hC.1.1; ∀ a, r (SimpleClass.dual k a) = r a) (hm : IsMultiplicityFree k C)

include hS in
/-- **The weight by 6j-symbols is the weight** that contractions give in all modular categories. -/
theorem isSymbolWeight_iff (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → SimpleClass C) (hs : KeepsSheets T) (z : k) :
    IsSymbolWeight hC r ε F g φ z ↔ z = shadowWeight hC r ε F g φ :=
  SymbolWeight.isSymbolWeight_iff hC hS hr hr' ε F g φ hs hm hT hX z

include hS in
/-- **Each colouring has one weight,** whatever vectors are chosen. -/
theorem existsUnique_isSymbolWeight (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) (ε : T.RegionOrientation) (F : T.GermFrame)
    (g : Regions T.space → ℤ) (φ : Regions T.space → SimpleClass C) (hs : KeepsSheets T) :
    ∃! z, IsSymbolWeight hC r ε F g φ z := by
  simp only [isSymbolWeight_iff hC hS hr hr' hm hT hX]
  exact existsUnique_eq

include hS in
/-- **The frame does not matter.** -/
theorem isSymbolWeight_of_frame (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (ε : T.RegionOrientation) (F F' : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → SimpleClass C) (hs : KeepsSheets T) {z : k}
    (h : IsSymbolWeight hC r ε F g φ z) : IsSymbolWeight hC r ε F' g φ z := by
  rw [isSymbolWeight_iff hC hS hr hr' hm hT hX] at h ⊢
  rw [h, shadowWeight_eq_of_frame hC hS hr hr' hT hX ε F F' g φ hs]

open TetrahedralSphere in
/-- A sphere of gleam `n / 2` has no edges.  For the colour `a` its weight is
`dim a ^ 2 * r a ^ n`. -/
theorem isSymbolWeight_sphere (ε : sphere.RegionOrientation) (F : sphere.GermFrame) (n : ℤ)
    (a : SimpleClass C) (z : k) :
    IsSymbolWeight hC r ε F (fun _ => n) (fun _ => a) z (_hs := keepsSheets_sphere) ↔
      z = ribbonScalarDim k θ a.out ^ 2 * r a ^ n := by
  have h := not_isSingularEdge_of_discPoints_eq discPoints_sphere
  have h1 : IsEmpty (FirstEnds F) := ⟨fun e => h _ _ e.2.1⟩
  have h2 : ∀ n ≠ 0, IsEmpty {w : Fin 4 → ℝ // (sphere.branches w).ncard = n} := fun n hn =>
    ⟨fun ⟨w, hw⟩ => by
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := sphere.branches w) (by rwa [hw])
      exact h w x hx⟩
  have := h2 2 two_ne_zero
  have := h2 4 four_ne_zero
  let u := uniqueRegion discPoints_sphere isPreconnected_sphere sphereRegion
  simp only [IsSymbolWeight, IsEmpty.exists_iff, false_and, false_or, IsEmpty.forall_iff,
    true_and, finprod_of_isEmpty, finprod_unique, mul_one, exists_const, forall_const]
  rw [coe_region_eq_space discPoints_sphere isPreconnected_sphere, ShadowSanity.regionEuler_space,
    show sphere.eulerChar = 2 by
      rw [eulerChar, finsum_faces_sphere fun m => (-1 : ℤ) ^ (m + 1)]; norm_num, zpow_ofNat]

open Classical in
include hS in
/-- **Three discs on a circle** with the colours `φ i` and the gleams `g i / 2`.  The weight is the
product of the dimensions and the powers of the twists if the three colours have a vector in their
product, with the dual of a colour if its disc induces the opposite orientation on the circle, and
`0` otherwise. -/
theorem isSymbolWeight_threeDiscs (ε : threeDiscs.RegionOrientation) (F : threeDiscs.GermFrame)
    (g : Fin 3 → ℤ) (φ : Fin 3 → SimpleClass C) (z : k) :
    IsSymbolWeight hC r ε F (g ∘ regionsEquiv) (φ ∘ regionsEquiv) z
        (_hs := keepsSheets_threeDiscs) ↔
      z = if Subsingleton (multiplicitySpace SimpleClass.out (φ 0, inducesCircle ε 0)
        (φ 1, inducesCircle ε 1) (φ 2, inducesCircle ε 2)) then 0 else
          ∏ i, ribbonScalarDim k θ (φ i).out * r (φ i) ^ g i := by
  have := hC.1.1
  rw [SymbolWeight.isSymbolWeight_iff_of_valence hC hS hr hr' ε F _ _ keepsSheets_threeDiscs hm
    finite_faces ncard_branches_threeDiscs
    (eq_of_sameCorner (faceColour_eq_of_discOf (φ ∘ regionsEquiv) _)),
    shadowWeight_threeDiscs hC hS hr hr']
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  refine Eq.congr_right ?_
  split_ifs with h
  · rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · have := not_subsingleton_iff_nontrivial.1 h
    rw [(SymbolWeight.finrank_multiplicitySpace_le_one hm inferInstance _ _ _).antisymm
      Module.finrank_pos, Nat.cast_one, mul_one]

open SuspendedTetrahedron in
include hS in
/-- **The suspended tetrahedral graph** has two true vertices.  For gleams `0` each colouring `φ`
has one weight `z φ`, and the weights add up to the cube of `∑ dim²`. -/
theorem exists_isSymbolWeight_suspendedGraph_iff (ε : suspendedGraph.RegionOrientation)
    (F : suspendedGraph.GermFrame) :
    ∃ z : (Regions suspendedGraph.space → SimpleClass C) → k,
      (∀ φ x, IsSymbolWeight hC r ε F (fun _ => 0) φ x (_hs := keepsSheets_suspendedGraph) ↔
        x = z φ) ∧ ∑ᶠ φ, z φ = premodularDim k θ ^ 3 :=
  ⟨_, fun φ => isSymbolWeight_iff hC hS hr hr' hm (SpineModels.finite_faces_realise _)
    isClosedPLSimplePolyhedron_suspendedGraph ε F _ φ keepsSheets_suspendedGraph,
      finsum_shadowWeight_suspendedGraph hC hS hr hr' ε F⟩

/-- The leg `i` of the germ `p` at the true vertex `w`. -/
def quadLeg {ι : Type*} (ε : T.RegionOrientation) (F : T.GermFrame) (col : Finset E → ι) (w : E)
    (p : Fin 4) (i : Fin 3) : ι × Bool :=
  germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i)

/-- **The six colours at a vertex determine its symbol,** if there are symmetric normalised vectors.
If all edges are admissible, the weight is the product of the symmetric 6j-symbols at the true
vertices and of the weights of the regions. -/
theorem SymmetricVectors.isSymbolWeight (s : SymmetricVectors k hC.1.2 SimpleClass.out r)
    (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (φ : Regions T.space → SimpleClass C) {col : Finset E → SimpleClass C}
    (hφ : haveI := hC.1.1; col = faceColour φ (SimpleClass.unit k C)) (hs : KeepsSheets T)
    (h : ∀ w x, T.IsSingularEdge w x → Nontrivial (germSpace SimpleClass.out ε F col w x)) :
    IsSymbolWeight hC r ε F g φ
      ((∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
        ∏ᶠ w : {w : E // (T.branches w).ncard = 4},
          s.sixJ (quadLeg ε F col w 0 0) (quadLeg ε F col w 0 1) (quadLeg ε F col w 0 2)
            (quadLeg ε F col w 1 1) (quadLeg ε F col w 1 2) (quadLeg ε F col w 2 1)) := by
  subst hφ
  have := hC.1.1
  let col := faceColour φ (SimpleClass.unit k C)
  have hcol : ∀ u s t, T.SameCorner u s t → col s = col t := fun _ _ _ =>
    (colours_faceColour φ _).eq_of_sameCorner hT hX
  let u : ∀ e, firstSpace SimpleClass.out ε F col e := fun e => s.vec _ _ _
  let u' : ∀ e, secondSpace SimpleClass.out ε F col e := fun e => s.vec _ _ _
  have hv : ∀ w x, T.IsSingularEdge w x → germVectorOf k SimpleClass.out r ε F col u u' w x =
      s.vec (germLeg ε col w x (F.side w x 0)) (germLeg ε col w x (F.side w x 1))
        (germLeg ε col w x (F.side w x 2)) := fun w x hx => by
    by_cases hf : F.isFirst w x
    · rw [germVectorOf, dif_pos ⟨hx, hf⟩]
    · have hx' := isSingularEdge_symm hx
      have hf' : F.isFirst x w := not_not.1 ((not_congr (F.isFirst_spec w x hx)).1 hf)
      rw [germVectorOf, dif_neg fun h => hf h.2, dif_pos ⟨hx', hf'⟩]
      have e := fun i => germLeg_swap ε col (isOrderedFace_side F hx' i)
      refine (congrArg _ (s.recast_vec (e 2).symm (e 1).symm (e 0).symm)).trans
        (s.relist_vec (germLeg ε col w x) (F.side_spec w x hx).1 fun i => ?_)
      rw [range_revListing]
      exact side_mem_swap F F hx i
  have hu : ∀ e, germPairing k hC.1.2 SimpleClass.out (u e) (u' e) = 1 := fun e =>
    s.germPairing_vec _ _ _ (h _ _ e.2.1)
  have hp : ∀ w, numberAt k hC.1.2 SimpleClass.out ε F col
      (germVectorOf k SimpleClass.out r ε F col u u') (.inl w) = 1 := fun w => by
    have hp := fun i => (F.pair_spec w.1 w.2).1.subset ⟨i, rfl⟩
    have e := germLeg_pairNumbering ε F hcol w.2
    change germPairing k hC.1.2 SimpleClass.out
      (germVectorOf k SimpleClass.out r ε F col u u' w.1 (F.pairNumbering w.1 0))
        (recast _ (germVectorOf k SimpleClass.out r ε F col u u' w.1 (F.pairNumbering w.1 1))) = 1
    rw [hv _ _ (hp 0), hv _ _ (hp 1)]
    exact (congrArg (germPairing k hC.1.2 _ _) (s.recast_vec (e 2) (e 1) (e 0))).trans
      (s.germPairing_vec _ _ _ (h _ _ (hp 0)))
  refine .inr ⟨⟨u, u', hu, hp⟩, fun v v' hv' => congrArg _ ?_⟩
  have hval := fun w x => SimpleComplex.ncard_branches hT hX (w := w) (x := x)
  obtain ⟨_, rfl⟩ := hC.1.1.abelian
  have := hC.1.1.monoidalPreadditiveB
  have : MonoidalLinear k C := hC.1.1.monoidalLinear
  have hd := SymbolWeight.finrank_multiplicitySpace_le_one (V := SimpleClass.out) hm inferInstance
  refine Eq.trans ?_ ((SymbolWeight.contraction_eq_finprod hC.1.2 hT hval (fun e => hd _ _ _)
    hu hp).symm.trans (SymbolWeight.contraction_eq_finprod hC.1.2 hT hval (fun e => hd _ _ _)
      hv'.1 hv'.2))
  refine finprod_congr fun w => ?_
  have hp := fun i => (F.quad_spec w.1 w.2).1.subset ⟨i, rfl⟩
  have e := fun {p q i j} =>
    germLeg_quadNumbering ε F hcol w.2 (p := p) (q := q) (i := i) (j := j)
  change _ = quadValueOf k θ SimpleClass.out ε F col
    (germVectorOf k SimpleClass.out r ε F col u u') w.1
  rw [quadValueOf]
  dsimp only
  rw [hv _ _ (hp 0), hv _ _ (hp 1), hv _ _ (hp 2), hv _ _ (hp 3)]
  refine (congr (congr (congrArg (normalisedSixJ k θ SimpleClass.out _) ?_) ?_) ?_).symm
  · exact s.recast_vec (e (p := 0) (i := 2) (by decide) (by decide)) rfl rfl
  · exact s.recast_vec (e (p := 1) (i := 2) (by decide) (by decide)) rfl
      (e (p := 0) (i := 0) (by decide) (by decide))
  · exact s.recast_vec (e (p := 2) (i := 1) (by decide) (by decide))
      (e (p := 1) (i := 1) (by decide) (by decide)) (e (p := 0) (i := 1) (by decide) (by decide))

end Weights

/-! ### Values in the Ising category of quantum `sl₂` -/

section Values

open QuantumSl2.FundamentalQuotient

variable {k : Type} [Field k] [IsAlgClosed k] {s : kˣ} (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)

include hs in
/-- The quotient category of quantum `sl₂` at a root of unity of order `16` is multiplicity-free. -/
theorem isMultiplicityFree_quantumSl2 :
    IsMultiplicityFree k (QuantumSl2.FundamentalQuotient s) :=
  isMultiplicityFree_of_isIsingFusion (IsingModularSanity.isIsingFusion_fundamentalQuotient hs)

open SuspendedTetrahedron in
/-- For simple objects of the dimensions `1`, `√2` and `1` the weights of the colourings of the
suspended tetrahedral graph add up to `64`. -/
theorem exists_isSymbolWeight_suspendedGraph_quantumSl2
    {r : SimpleClass (QuantumSl2.FundamentalQuotient s) → k}
    (hr : ∀ a, r a ^ 2 = twistScalar k (twist s) a.out)
    (hr' : haveI := (isModular_twist_four hs).1.1; ∀ a, r (SimpleClass.dual k a) = r a)
    (ε : suspendedGraph.RegionOrientation) (F : suspendedGraph.GermFrame) :
    ∃ z : (Regions suspendedGraph.space → SimpleClass (QuantumSl2.FundamentalQuotient s)) → k,
      (∀ φ, IsSymbolWeight (isModular_twist_four hs) r ε F (fun _ => 0) φ (z φ)
        (_hs := keepsSheets_suspendedGraph) (_hm := isMultiplicityFree_quantumSl2 hs)) ∧
      ∑ᶠ φ, z φ = 64 := by
  obtain ⟨z, h, h'⟩ := exists_isSymbolWeight_suspendedGraph_iff (isModular_twist_four hs)
    (fun X _ => bijective_algebraMap_end_of_simple (by norm_num) hs X) hr hr'
    (isMultiplicityFree_quantumSl2 hs) ε F
  exact ⟨z, fun φ => (h φ _).2 rfl, by rw [h', premodularDim_twist_four hs]; norm_num⟩

end Values

end FurtherNotions.SymbolWeightSanity
