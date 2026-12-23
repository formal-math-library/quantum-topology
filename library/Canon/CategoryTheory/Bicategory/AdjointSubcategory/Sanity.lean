import Canon.CategoryTheory.Bicategory.AdjointSubcategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.GaloisConnection

open CategoryTheory Bicategory Set Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace CategoryTheory.Bicategory

/-- `Fin 2` as an object of `Cat`. -/
abbrev catTwo : Cat.{0, 0} := Cat.of (Fin 2)

/-- `Fin 1` as an object of `Cat`. -/
abbrev catOne : Cat.{0, 0} := Cat.of (Fin 1)

/-- `! : Fin 2 → Fin 1`. -/
def bangTwo : catTwo ⟶ catOne :=
  (show Monotone fun _ : Fin 2 => (0 : Fin 1) from monotone_const).functor.toCatHom

/-- `const 0 : Fin 1 → Fin 2`. -/
def constZero : catOne ⟶ catTwo :=
  (show Monotone fun _ : Fin 1 => (0 : Fin 2) from monotone_const).functor.toCatHom

/-- `const 1 : Fin 1 → Fin 2`. -/
def constOne : catOne ⟶ catTwo :=
  (show Monotone fun _ : Fin 1 => (1 : Fin 2) from monotone_const).functor.toCatHom

/-- `const 0 ⊣ !`. -/
def constZeroAdjBang : constZero ⊣ bangTwo :=
  (GaloisConnection.adjunction (l := fun _ : Fin 1 => (0 : Fin 2)) (u := fun _ : Fin 2 => 0)
    (fun a b => by revert a b; decide)).toCat

/-- `! ⊣ const 1`. -/
def bangAdjConstOne : bangTwo ⊣ constOne :=
  (GaloisConnection.adjunction (l := fun _ : Fin 2 => (0 : Fin 1)) (u := fun _ : Fin 1 => 1)
    (fun a b => by revert a b; decide)).toCat

/-- An adjunction in `Cat` between posets is a Galois connection. -/
theorem gc_of_catAdj {X Y : Type} [Preorder X] [Preorder Y] {F : Cat.of X ⟶ Cat.of Y}
    {G : Cat.of Y ⟶ Cat.of X} (adj : F ⊣ G) :
    @GaloisConnection X Y _ _ F.toFunctor.obj G.toFunctor.obj :=
  Adjunction.gc (X := X) (Y := Y) (Adjunction.ofCat adj)

theorem fin_one_le (x y : Fin 1) : x ≤ y := le_of_eq (Subsingleton.elim x y)

/-- `const 1` has no right adjoint: it does not preserve the bottom element. -/
theorem constOne_not_isLeftAdjoint : ¬ IsLeftAdjoint constOne := by
  rintro ⟨⟨⟨G, adj⟩⟩⟩
  have h : (1 : Fin 2) ≤ 0 := ((gc_of_catAdj adj) 0 0).2 (fin_one_le _ _)
  exact absurd h (by decide)

/-- `const 0` has no left adjoint: it does not preserve the top element. -/
theorem constZero_not_isRightAdjoint : ¬ IsRightAdjoint constZero := by
  rintro ⟨⟨⟨L, adj⟩⟩⟩
  have h : (1 : Fin 2) ≤ 0 := ((gc_of_catAdj adj) 1 0).1 (fin_one_le _ _)
  exact absurd h (by decide)

/-- `C^L` consists exactly of the 1-morphisms admitting a right adjoint. -/
theorem leftAdjoints_mem_iff {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) :
    (leftAdjoints B).mem f ↔ ∃ g, Nonempty (f ⊣ g) :=
  ⟨fun ⟨⟨r⟩⟩ => ⟨r.right, ⟨r.adj⟩⟩, fun ⟨_, ⟨adj⟩⟩ => .mk adj⟩

/-- In `Cat`: `const 1` is a right adjoint (of `!`) but not in `C^L`; `!` is in `C^L`. -/
theorem constOne_not_mem_leftAdjoints :
    (rightAdjoints Cat.{0, 0}).mem constOne ∧ ¬ (leftAdjoints Cat.{0, 0}).mem constOne ∧
      (leftAdjoints Cat.{0, 0}).mem bangTwo :=
  ⟨.mk bangAdjConstOne, constOne_not_isLeftAdjoint, .mk bangAdjConstOne⟩

/-- `B_L^1 = B_L`. -/
theorem leftAdjointsIter_one_mem_iff {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) :
    (leftAdjointsIter B 1).mem f ↔ (leftAdjoints B).mem f :=
  ⟨fun ⟨_, ⟨adj⟩, _⟩ => .mk adj, fun ⟨⟨r⟩⟩ => ⟨r.right, ⟨r.adj⟩, trivial⟩⟩

/-- `B_R^1 = B_R`. -/
theorem rightAdjointsIter_one_mem_iff {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) :
    (rightAdjointsIter B 1).mem f ↔ (rightAdjoints B).mem f :=
  ⟨fun ⟨_, ⟨adj⟩, _⟩ => .mk adj, fun ⟨⟨l⟩⟩ => ⟨l.left, ⟨l.adj⟩, trivial⟩⟩

/-- `! ∈ B_L` but `! ∉ B_L^2`: its right adjoint has no right adjoint. -/
theorem bangTwo_not_mem_leftAdjointsIter_two :
    (leftAdjointsIter Cat.{0, 0} 1).mem bangTwo ∧
      ¬ (leftAdjointsIter Cat.{0, 0} 2).mem bangTwo := by
  refine ⟨⟨constOne, ⟨bangAdjConstOne⟩, trivial⟩, ?_⟩
  rintro ⟨G, ⟨adj⟩, H, ⟨adj'⟩, -⟩
  have h := ((gc_of_catAdj adj) 1 0).1 (fin_one_le _ _)
  have h' := ((gc_of_catAdj adj') 0 0).2 (Fin.zero_le _)
  have : (1 : Fin 2) ≤ 0 := h.trans h'
  exact absurd this (by decide)

/-- `! ∈ B_R` but `! ∉ B_R^2`: its left adjoint has no left adjoint. -/
theorem bangTwo_not_mem_rightAdjointsIter_two :
    (rightAdjointsIter Cat.{0, 0} 1).mem bangTwo ∧
      ¬ (rightAdjointsIter Cat.{0, 0} 2).mem bangTwo := by
  refine ⟨⟨constZero, ⟨constZeroAdjBang⟩, trivial⟩, ?_⟩
  rintro ⟨L, ⟨adj⟩, K, ⟨adj'⟩, -⟩
  have h := ((gc_of_catAdj adj) 0 0).2 (fin_one_le _ _)
  have h' := ((gc_of_catAdj adj') 1 0).1 (fin_one_le _ _)
  have : (1 : Fin 2) ≤ 0 := h'.trans h
  exact absurd this (by decide)

/-- `! ∈ B_L` but `! ∉ B_L^∞`. -/
theorem bangTwo_not_mem_leftAdjointsInfty : ¬ (leftAdjointsInfty Cat.{0, 0}).mem bangTwo :=
  fun h => bangTwo_not_mem_leftAdjointsIter_two.2 (h 2)

/-- `! ∈ B_R` but `! ∉ B_R^∞`. -/
theorem bangTwo_not_mem_rightAdjointsInfty : ¬ (rightAdjointsInfty Cat.{0, 0}).mem bangTwo :=
  fun h => bangTwo_not_mem_rightAdjointsIter_two.2 (h 2)

/-- The underlying 1-morphism of a 1-morphism of `B^{d1}` has both a right and a left adjoint in
`B`. -/
theorem dualsForOneMorphisms_isLeftAdjoint_isRightAdjoint {B : Type*} [Bicategory B]
    {a b : DualsForOneMorphisms B} (φ : a ⟶ b) :
    IsLeftAdjoint (Subtype.val (Subtype.val φ)) ∧ IsRightAdjoint (Subtype.val (Subtype.val φ)) := by
  obtain ⟨_, ⟨adj⟩, -⟩ := (Subtype.property (Subtype.val φ)) 1
  obtain ⟨g, ⟨adj'⟩, -⟩ := (Subtype.property φ) 1
  exact ⟨.mk adj, .mk (⟨adj'.unit, adj'.counit, adj'.left_triangle, adj'.right_triangle⟩ :
    Subtype.val g ⊣ Subtype.val (Subtype.val φ))⟩

/-- `!` (left and right adjoint, but with finite adjoint chains) is not a 1-morphism of `B^{d1}`. -/
theorem bangTwo_not_mem_dualsForOneMorphisms
    (φ : (⟨⟨catTwo⟩⟩ : DualsForOneMorphisms Cat.{0, 0}) ⟶ ⟨⟨catOne⟩⟩) :
    Subtype.val (Subtype.val φ) ≠ bangTwo := fun h =>
  bangTwo_not_mem_leftAdjointsIter_two.2 (h ▸ (Subtype.property (Subtype.val φ)) 2)

end CategoryTheory.Bicategory

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace ClosedFramedManifold

variable {n : ℕ} {W Y : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
  [IsManifold (𝓑 n) ∞ W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y]

/-- A framing of `TW` restricts to a given framing of `(1) ⊕ TY` along the inward or along the
outward normal, never both: the normal is determined by the framings. -/
theorem restrictsTo_not_inward_and_outward (ψ : DFraming (𝓑 n) W (n + 1))
    (φ : DFraming (𝓡 n) Y (n + 1)) (ι : Y → W) (y : Y) :
    ¬ (RestrictsTo ψ φ ι 1 ∧ RestrictsTo ψ φ ι (-1)) := by
  rintro ⟨⟨ν₁, -, h₁, e₁⟩, ⟨ν₂, -, h₂, e₂⟩⟩
  have hk : 0 < n + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  have hX : n + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) = 0 :=
    by simp [Module.finrank_prod]
  let a : EuclideanSpace ℝ (Fin (n + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
    EuclideanSpace.single ⟨0, hk⟩ 1
  have ha : ∑ i, WithLp.ofLp a i = 1 := by simp [a]
  have e := (e₁ y a 0).trans (e₂ y a 0).symm
  simp only [ha, one_smul, map_zero, add_zero] at e
  set T := ψ.toFraming.toTrivialization
  have hb : ι y ∈ T.baseSet := ψ.toFraming.baseSet_eq_univ ▸ mem_univ _
  have e' : (T ⟨ι y, (0, ν₁ y)⟩).2 = (T ⟨ι y, (0, ν₂ y)⟩).2 := by
    refine Prod.ext ?_ e
    exact WithLp.ofLp_injective 2 (funext fun i => absurd i.2 (by omega))
  have hν : ν₁ y = ν₂ y := by
    have := congrArg (T.symm (ι y)) e'
    rw [T.symm_apply_apply_mk hb, T.symm_apply_apply_mk hb] at this
    exact congrArg Prod.snd this
  have := h₁ y
  have := h₂ y
  rw [hν] at *
  linarith

variable {Y₀ Y₁ : ClosedFramedManifold.{u} n}

/-- The incoming end of a framed bordism is framed along the inward normal, not the outward one. -/
theorem Cobordism.not_restrictsTo_outward_in (X : Cobordism Y₀ Y₁) (y : Y₀.carrier) :
    ¬ RestrictsTo X.framing Y₀.framing X.inclIn (-1) :=
  fun h =>
    restrictsTo_not_inward_and_outward X.framing Y₀.framing X.inclIn y ⟨X.restrictsTo_in, h⟩

/-- The outgoing end of a framed bordism is framed along the outward normal, not the inward one. -/
theorem Cobordism.not_restrictsTo_inward_out (X : Cobordism Y₀ Y₁) (y : Y₁.carrier) :
    ¬ RestrictsTo X.framing Y₁.framing X.inclOut 1 :=
  fun h =>
    restrictsTo_not_inward_and_outward X.framing Y₁.framing X.inclOut y ⟨h, X.restrictsTo_out⟩

/-- `Diffeomorphic` is reflexive (identity diffeomorphism, constant isotopy of framings), so every
framed bordism has a class. -/
theorem Cobordism.diffeomorphic_refl (X : Cobordism Y₀ Y₁) : X.Diffeomorphic X := by
  have hc : Continuous X.framing.toFraming.toTrivialization := by
    rw [← continuousOn_univ]
    have h : X.framing.toFraming.toTrivialization.source = univ := by
      rw [X.framing.toFraming.toTrivialization.source_eq, X.framing.toFraming.baseSet_eq_univ,
        preimage_univ]
    exact h ▸ X.framing.toFraming.toTrivialization.continuousOn
  refine ⟨Diffeomorph.refl _ _ _, X.framing, ⟨fun _ => X.framing, hc.comp continuous_snd, rfl, rfl⟩,
    rfl, rfl, fun x w => ?_, fun _ => ⟨X.restrictsTo_in, X.restrictsTo_out⟩⟩
  simp [Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- An object of `Bord^fr⟨0, 1⟩` is a finite set of (framed) points: a compact `0`-manifold. -/
theorem finite_carrier_of_dim_zero (Y : ClosedFramedManifold.{u} 0) : Finite Y.carrier := by
  have : DiscreteTopology Y.carrier := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    have hs : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
      refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 (mem_chart_source _ x))
      exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
        (Subsingleton.elim _ _)
    exact hs ▸ (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
  exact finite_of_compact_of_discrete

end ClosedFramedManifold

namespace CategoryTheory.Bicategory

/-- The class `C^L` of left adjoints of the 2-category `Cat`: a proper class of 1-morphisms, with
the non-identity `! : Fin 2 → Fin 1` but not `const 1 : Fin 1 → Fin 2`
(`catLeftAdjoints_mem_bangTwo_not_mem_constOne`).
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
def catLeftAdjoints : MorphismClass Cat.{0, 0} := leftAdjoints Cat.{0, 0}

/-- `catLeftAdjoints` is neither every 1-morphism nor only the identities: `! ∈ C^L`,
`const 1 ∉ C^L`.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
theorem catLeftAdjoints_mem_bangTwo_not_mem_constOne :
    catLeftAdjoints.mem bangTwo ∧ ¬ catLeftAdjoints.mem constOne :=
  show (leftAdjoints Cat.{0, 0}).mem bangTwo ∧ ¬ (leftAdjoints Cat.{0, 0}).mem constOne from
    ⟨.mk bangAdjConstOne, constOne_not_isLeftAdjoint⟩

/-- The object `Fin 2` of `Cat^L = (leftAdjoints Cat).Sub`, with the non-identity 1-morphism
`! : Fin 2 → Fin 1` of `Cat^L` out of it (`exists_hom_catTwoLeftAdjoints_val_eq_bangTwo`).
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
def catTwoLeftAdjoints : (leftAdjoints Cat.{0, 0}).Sub := ⟨catTwo⟩

/-- `! : Fin 2 → Fin 1` (a left adjoint) is a 1-morphism of `Cat^L` out of `catTwoLeftAdjoints`.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
theorem exists_hom_catTwoLeftAdjoints_val_eq_bangTwo :
    ∃ φ : catTwoLeftAdjoints ⟶ ⟨catOne⟩, Subtype.val φ = bangTwo :=
  ⟨(Subtype.mk bangTwo (.mk bangAdjConstOne) : catTwoLeftAdjoints ⟶ ⟨catOne⟩), rfl⟩

/-- No 1-morphism of `Cat^L` is `const 1 : Fin 1 → Fin 2` (a right adjoint without a right
adjoint): the 1-morphisms of `C^L` are only the left adjoints of `C`. Catches a sub-2-category
that keeps every 1-morphism of `C`.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
theorem leftAdjointsSub_hom_ne_constOne
    (φ : (⟨catOne⟩ : (leftAdjoints Cat.{0, 0}).Sub) ⟶ ⟨catTwo⟩) : Subtype.val φ ≠ constOne :=
  fun h => constOne_not_isLeftAdjoint (by rw [← h]; exact Subtype.property φ)

/-- `const 1 : Fin 1 → Fin 2` is not in the range of the underlying 1-morphism map of the
1-morphisms `Fin 1 ⟶ Fin 2` of `Cat^L`. Catches a sub-2-category that keeps every 1-morphism
of `C` (under which this range is everything).
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
theorem constOne_not_mem_range_leftAdjointsSub :
    constOne ∉ Set.range
      (Subtype.val : ((⟨catOne⟩ : (leftAdjoints Cat.{0, 0}).Sub) ⟶ ⟨catTwo⟩) →
        (catOne ⟶ catTwo)) := by
  rintro ⟨φ, h⟩
  exact leftAdjointsSub_hom_ne_constOne φ h

/-- In `C^L = LeftAdjointSub Cat`, no 1-morphism `Fin 1 ⟶ Fin 2` is `const 1`, a right adjoint
(of `!`) without a right adjoint: `LeftAdjointSub` keeps the left adjoints of `C` only, not all
1-morphisms and not the right adjoints.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
theorem leftAdjointSub_hom_val_ne_constOne :
    ∀ φ : (⟨Cat.of (Fin 1)⟩ : LeftAdjointSub Cat.{0, 0}) ⟶ ⟨Cat.of (Fin 2)⟩,
      Subtype.val φ ≠
        (show Monotone fun _ : Fin 1 => (1 : Fin 2) from monotone_const).functor.toCatHom := by
  intro φ h
  have hφ := Subtype.property φ
  rw [h] at hφ
  exact constOne_not_isLeftAdjoint hφ

/-- In `C^L = LeftAdjointSub Cat`, `const 0 : Fin 1 → Fin 2` (the left adjoint of `!`) is a
1-morphism: `C^L` keeps the left adjoints that are not identities.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
theorem exists_leftAdjointSub_hom_val_eq_constZero :
    ∃ φ : (⟨Cat.of (Fin 1)⟩ : LeftAdjointSub Cat.{0, 0}) ⟶ ⟨Cat.of (Fin 2)⟩,
      Subtype.val φ =
        (show Monotone fun _ : Fin 1 => (0 : Fin 2) from monotone_const).functor.toCatHom :=
  ⟨⟨constZero, .mk constZeroAdjBang⟩, rfl⟩

/-- `C^L` is locally full: on `Fin 2` in `LeftAdjointSub Cat`, the 1-morphisms `const 0` (left
adjoint of `const 1`) and `𝟙` carry the non-invertible 2-morphism `const 0 ⟶ 𝟙` of `Cat`
(`0 ≤ x`); a sub-2-category keeping only invertible 2-morphisms would have none.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
theorem exists_leftAdjointSub_two_cell_not_isIso :
    ∃ (f g : (⟨Cat.of (Fin 2)⟩ : LeftAdjointSub Cat.{0, 0}) ⟶ ⟨Cat.of (Fin 2)⟩) (θ : f ⟶ g),
      ¬ IsIso θ := by
  let c0 : Cat.of (Fin 2) ⟶ Cat.of (Fin 2) :=
    (show Monotone fun _ : Fin 2 => (0 : Fin 2) from monotone_const).functor.toCatHom
  let c1 : Cat.of (Fin 2) ⟶ Cat.of (Fin 2) :=
    (show Monotone fun _ : Fin 2 => (1 : Fin 2) from monotone_const).functor.toCatHom
  let adj : c0 ⊣ c1 :=
    (GaloisConnection.adjunction (l := fun _ : Fin 2 => (0 : Fin 2)) (u := fun _ : Fin 2 => 1)
      (fun a b => by revert a b; decide)).toCat
  let f : (⟨Cat.of (Fin 2)⟩ : LeftAdjointSub Cat.{0, 0}) ⟶ ⟨Cat.of (Fin 2)⟩ := ⟨c0, .mk adj⟩
  let θ : f ⟶ 𝟙 _ := NatTrans.toCatHom₂
    (F := (show Monotone fun _ : Fin 2 => (0 : Fin 2) from monotone_const).functor)
    (G := 𝟭 (Fin 2)) { app x := homOfLE (Fin.zero_le x) }
  refine ⟨f, 𝟙 _, θ, fun h => ?_⟩
  have h10 : (1 : Fin 2) ≤ 0 := leOfHom ((inv θ : Cat.Hom₂ _ _).toNatTrans.app (1 : Fin 2))
  exact absurd h10 (by decide)

/-- Mathlib's adjunction `f ⊣ g` in `B` is the source's: `unit : 𝟙 a ⟶ f ≫ g` is
`η_f : id_x ⇒ f^R ∘ f` and `counit : g ≫ f ⟶ 𝟙 b` is `ε_f : f ∘ f^R ⇒ id_y` (`≫` is
diagrammatic), with the zig-zag relations. Every 1-morphism of `LeftAdjointSub B` carries them.
Catalogue: qt-not-the-subcategory-c-l-of-left-adjoints-in-a-2-category-c. -/
theorem leftAdjointSub_hom_exists_unit_counit {B : Type*} [Bicategory B] {a b : LeftAdjointSub B}
    (φ : a ⟶ b) :
    ∃ (g : b.as ⟶ a.as) (η : 𝟙 a.as ⟶ Subtype.val φ ≫ g) (ε : g ≫ Subtype.val φ ⟶ 𝟙 b.as),
      leftZigzag η ε = (λ_ (Subtype.val φ)).hom ≫ (ρ_ (Subtype.val φ)).inv ∧
        rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv := by
  obtain ⟨⟨r⟩⟩ := Subtype.property φ
  exact ⟨r.right, r.adj.unit, r.adj.counit, r.adj.left_triangle, r.adj.right_triangle⟩

end CategoryTheory.Bicategory

local notation "K₁" => EuclideanSpace ℝ (Fin (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0))))

namespace ClosedFramedManifold.PosNeg

/-- The carrier `pt₊ ⊔ pt₋`: two copies of the point `ℝ⁰` (smooth structure: Mathlib's
`ChartedSpace.sum` / `IsManifold.disjointUnion`). -/
abbrev Carrier : Type := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- `pt₊ ⊔ pt₋` is discrete (a finite T1 space). -/
instance instDiscreteTopologyCarrier : DiscreteTopology Carrier := Finite.instDiscreteTopology

/-- The sign of the framing: `+1` on the first point, `-1` on the second. -/
def sgn : Carrier → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

local notation "Fib₀" => K₁ × EuclideanSpace ℝ (Fin 0)
local notation "Tot₀" => Bundle.TotalSpace Fib₀
  (Bundle.Trivial Carrier K₁ ×ᵇ TangentSpace (𝓡 0) (M := Carrier))

/-- `⟨b, (a, v)⟩ ↦ (b, (sgn b • a, v))` on `(1) ⊕ T(pt₊ ⊔ pt₋)`. -/
def fwd (p : Tot₀) : Carrier × Fib₀ :=
  (p.proj, (sgn p.proj • (show K₁ from p.2.1), p.2.2))

/-- The inverse of `fwd`. -/
def bwd (q : Carrier × Fib₀) : Tot₀ :=
  ⟨q.1, (sgn q.1 • q.2.1, q.2.2)⟩

/-- The trivialization `fwd` of `(1) ⊕ T(pt₊ ⊔ pt₋)`, a homeomorphism. -/
def homeomorph : Tot₀ ≃ₜ Carrier × Fib₀ where
  toFun := fwd
  invFun := bwd
  left_inv p := by
    have key : ∀ b : Carrier, sgn b * sgn b = 1 := by rintro (a | a) <;> norm_num [sgn]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    change sgn p.proj • sgn p.proj • (show K₁ from p.2.1) = (show K₁ from p.2.1)
    rw [smul_smul, key, one_smul]
  right_inv q := by
    have key : ∀ b : Carrier, sgn b * sgn b = 1 := by rintro (a | a) <;> norm_num [sgn]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change sgn q.1 • sgn q.1 • q.2.1 = q.2.1
    rw [smul_smul, key, one_smul]
  continuous_toFun := by
    have hd := (FiberBundle.Prod.isInducing_diag K₁ (Bundle.Trivial Carrier K₁)
      (EuclideanSpace ℝ (Fin 0)) (TangentSpace (𝓡 0))).continuous
    have h₁ : Continuous fun p : Tot₀ => (⟨p.1, p.2.1⟩ : Bundle.TotalSpace K₁
        (Bundle.Trivial Carrier K₁)) := continuous_fst.comp hd
    have h₀ := (Bundle.Trivial.homeomorphProd _ _).continuous.comp h₁
    have hb : Continuous fun p : Tot₀ => p.proj := continuous_fst.comp h₀
    refine hb.prodMk (Continuous.prodMk ?_ ?_)
    · exact ((continuous_of_discreteTopology (f := sgn)).comp hb).smul (continuous_snd.comp h₀)
    · exact (continuous_const (y := (0 : EuclideanSpace ℝ (Fin 0)))).congr fun _ =>
        Subsingleton.elim _ _
  continuous_invFun := by
    refine (FiberBundle.Prod.isInducing_diag K₁ (Bundle.Trivial Carrier K₁)
      (EuclideanSpace ℝ (Fin 0)) (TangentSpace (𝓡 0))).continuous_iff.2
      (Continuous.prodMk ?_ ?_)
    · exact (Bundle.Trivial.homeomorphProd _ _).symm.continuous.comp
        (continuous_fst.prodMk (((continuous_of_discreteTopology (f := sgn)).comp
          continuous_fst).smul (continuous_fst.comp continuous_snd)))
    · exact ((continuous_of_discreteTopology (f := fun b : Carrier =>
        (⟨b, 0⟩ : TangentBundle (𝓡 0) Carrier))).comp continuous_fst).congr fun q =>
          congrArg (fun v : EuclideanSpace ℝ (Fin 0) => (⟨q.1, v⟩ : TangentBundle (𝓡 0) Carrier))
            (Subsingleton.elim _ _)

/-- The `1`-framing of `pt₊ ⊔ pt₋`: `+1 ∈ ℝ ≃ ℝ ⊕ T_pt` at the first point, `-1` at the second. -/
def framing : DFraming (𝓡 0) Carrier 1 where
  finrank_le := by simp only [finrank_euclideanSpace, Fintype.card_eq_zero, zero_le]
  toFraming := Bundle.Framing.ofHomeomorph homeomorph (fun _ => rfl) fun b =>
    { map_add := fun x y => by
        change ((sgn b • (x + y).1 : K₁), (x + y).2) =
          ((sgn b • x.1 : K₁), x.2) + ((sgn b • y.1 : K₁), y.2)
        rw [Prod.fst_add, Prod.snd_add, smul_add]
        rfl
      map_smul := fun c x => by
        change ((sgn b • (c • x).1 : K₁), (c • x).2) = c • ((sgn b • x.1 : K₁), x.2)
        rw [Prod.smul_fst, Prod.smul_snd, smul_comm]
        rfl }

end ClosedFramedManifold.PosNeg

namespace ClosedFramedManifold

/-- `pt₊ ⊔ pt₋`, an object of `Bord^fr⟨0, 1⟩`: two points, the `(1)`-summand framed by `+1` at
the first and by `-1` at the second (the domain of the elbow).
Catalogue: qt-def-framed-bordism-category. -/
def posNegPoints_prepWitness : ClosedFramedManifold.{0} 0 where
  carrier := PosNeg.Carrier
  framing := PosNeg.framing

/-- `pt₊ ⊔ pt₋` has two points: it is neither empty nor a single point.
Catalogue: qt-def-framed-bordism-category. -/
theorem natCard_posNegPoints_prepWitness : Nat.card posNegPoints_prepWitness.carrier = 2 := by
  change Nat.card PosNeg.Carrier = 2
  rw [Nat.card_sum, Nat.card_unique (α := EuclideanSpace ℝ (Fin 0))]

end ClosedFramedManifold

namespace ClosedFramedManifold

/-- The framing of `pt₊ ⊔ pt₋` reads the two signs: on the line `(1)` it is the identity at the
first point and minus the identity at the second point, so the two points are framed
oppositely. -/
theorem posNegPoints_framing_apply (a : K₁) (v : EuclideanSpace ℝ (Fin 0)) :
    posNegPoints_prepWitness.framing.toFraming.toTrivialization ⟨Sum.inl 0, (a, v)⟩ =
        (Sum.inl 0, (a, v)) ∧
      posNegPoints_prepWitness.framing.toFraming.toTrivialization ⟨Sum.inr 0, (a, v)⟩ =
        (Sum.inr 0, (-a, v)) := by
  constructor
  · change ((Sum.inl 0 : PosNeg.Carrier), (((1 : ℝ) • a : K₁), v)) = (Sum.inl 0, (a, v))
    rw [one_smul]
  · change ((Sum.inr 0 : PosNeg.Carrier), (((-1 : ℝ) • a : K₁), v)) = (Sum.inr 0, (-a, v))
    rw [neg_one_smul]

/-- The two points of `pt₊ ⊔ pt₋` are not framed alike: a nonzero vector of the line `(1)` goes
to different vectors at the first and at the second point. -/
theorem posNegPoints_framing_ne (a : K₁) (ha : a ≠ 0) (v : EuclideanSpace ℝ (Fin 0)) :
    (posNegPoints_prepWitness.framing.toFraming.toTrivialization ⟨Sum.inl 0, (a, v)⟩).2 ≠
      (posNegPoints_prepWitness.framing.toFraming.toTrivialization ⟨Sum.inr 0, (a, v)⟩).2 := by
  rw [(posNegPoints_framing_apply a v).1, (posNegPoints_framing_apply a v).2]
  intro h
  have h1 : a = -a := congrArg Prod.fst h
  have h2 : a + a = 0 := by
    nth_rewrite 2 [h1]
    exact add_neg_cancel a
  have h3 : (2 : ℝ) • a = 0 := by rw [two_smul]; exact h2
  exact ha ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- Closed framed manifolds need not be connected: some object of `Bord^fr⟨0, 1⟩` consists of
two points.
Catalogue: qt-def-framed-bordism-category. -/
theorem exists_natCard_carrier_eq_two :
    ∃ Y : ClosedFramedManifold.{0} 0, Nat.card Y.carrier = 2 :=
  ⟨posNegPoints_prepWitness, natCard_posNegPoints_prepWitness⟩

/-- The framing is an arbitrary global frame of `(1) ⊕ TY`: some object of `Bord^fr⟨0, 1⟩` has two
points at which the same vector of the line `(1)` has different coordinates.
Catalogue: qt-def-framed-bordism-category. -/
theorem exists_framing_ne_at_two_points :
    ∃ (Y : ClosedFramedManifold.{0} 0) (x y : Y.carrier) (a : K₁),
      (Y.framing.toFraming.toTrivialization ⟨x, (a, 0)⟩).2 ≠
        (Y.framing.toFraming.toTrivialization ⟨y, (a, 0)⟩).2 := by
  have hk : 0 < 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) := by simp
  refine ⟨posNegPoints_prepWitness, Sum.inl 0, Sum.inr 0, EuclideanSpace.single ⟨0, hk⟩ 1,
    posNegPoints_framing_ne _ ?_ 0⟩
  intro h
  simpa using congrArg (fun v : K₁ => WithLp.ofLp v ⟨0, hk⟩) h

end ClosedFramedManifold
