import Canon.FurtherTheorems.GraphHQFT.StateSum
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Sanity
import Canon.FurtherTheorems.GraphHQFT.EnhancedBraiding.Sanity
import Canon.FurtherTheorems.GraphHQFT.Plexus.Sanity
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Closed
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.DualBases
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.ShortSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.SixJ
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Sphere
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.TorusGraph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.UnitTorus
import Canon.Lemmas.FurtherTheorems.GraphHQFT.StrandGraph
import Canon.Lemmas.TensorCat.PivotalFunctorDim

/-!
# Tests for the state sums of coloured `G`-graphs

* The weight of a coupon: without arcs it is a scalar (`couponWeight_noArc`), with one input and one
  output or with two inputs it is the trace of the composite (`couponWeight_one_one`,
  `couponWeight_two_zero`), and it is linear in the morphism (`couponWeight_linear`).
* Contracting the rim between two coupons composes their morphisms (`sum_couponWeight_mul`), and the
  identity pairs the states of the rims (`couponWeight_id`).
* The `6j`-symbols are the coefficients of the partition functions of tetrahedra
  (`sixJ_eq_tetrahedronWeight`) and zero for states beyond the rank (`sixJ_eq_zero`).  With the unit
  object on an edge, those of both orientations are inverse to each other (`sixJ_mul_sixJ`).
* The label of a face is the only element with its property (`isLabel_iff`).  The labels at a
  triangle multiply (`label_mul`), and a torus wound round a loop has the class of the loop as a
  label (`exists_label_eq`).  With one simple object in each degree there is one colouring of the
  faces (`nonempty_unique_faceColouring`), without one of the degree of a face there is none
  (`isEmpty_faceColouring`).
* There is one state sum (`isStateSum_unique`), over a category with direct sums
  (`hasFiniteBiproducts`) whose centre has the dimensions of the underlying objects (`dim_f`).
* Without arcs and coupons it is the invariant of the closed manifold with its map
  (`isStateSum_closed_iff`), for the sphere `(dim C₁)⁻¹` (`isStateSum_sphere_iff`).
* For presentations in the normal form the shorter formula gives the same
  (`isStateSum_iff_eq_stateSum`), also without a graph (`stateSum_eq_gradedStateSum`).
* Two coupons with scalars, joined by an arc in the torus with the colour of the unit object,
  multiply the invariant of the torus by their scalars (`isStateSum_torus_iff`).  For the vector
  spaces graded by a finite group the state sum is the product of the scalars
  (`exists_isStateSum_vecG`).
* If the arc has any colour `V`, and the coupons the morphisms `v : 𝟙 ⟶ V` and `w : V ⟶ 𝟙`, they
  multiply it by the number `v ≫ w` (`isStateSum_strandGraph_iff`).  The scalar of a colouring of
  the faces is then this number times the invariant of the torus if every degree has one simple
  object, of dimension `1` (`scalar_strandGraph`); for the vector spaces graded by a finite group it
  is this number (`exists_scalar_vecG`).
-/

noncomputable section

namespace FurtherTheory.GraphHQFT.StateSumSanity

open CategoryTheory MonoidalCategory TensorCat StateSum DefectTQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' v'' u u'

section Coupon

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- A coupon without arcs is a scalar: it multiplies the dimension of the face around it. -/
theorem couponWeight_noArc (f : 𝟙_ D ⟶ 𝟙_ D) (i : C) {a : k}
    (h : ε F ≫ F.map f ≫ η F = a • 𝟙 (𝟙_ C)) :
    couponWeight k F (A := ![]) (B := ![]) f ![i] ![i] (fun l => l.elim0) (fun l => l.elim0) =
      a * sphericalTrace k i (𝟙 i) := by
  refine (dif_pos ⟨rfl, rfl⟩).trans ?_
  rw [← smul_eq_mul, ← map_smul]
  refine congrArg (sphericalTrace k i) ?_
  calc
    _ = ((λ_ i).inv ≫ ε F ▷ i) ≫ F.map f ▷ i ≫ F.obj (𝟙_ D) ◁ 𝟙 i ≫ (η F ▷ i ≫ (λ_ i).hom) ≫ 𝟙 i :=
      rfl
    _ = (λ_ i).inv ≫ (ε F ≫ F.map f ≫ η F) ▷ i ≫ (λ_ i).hom := by simp
    _ = a • 𝟙 i := by
      rw [h, MonoidalLinear.smul_whiskerRight]
      simp

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem row_one (X : D) (j : C) :
    F.obj X ◁ ((λ_ j).inv ≫ ε F ▷ j) ≫ (α_ _ _ _).inv ≫ μ F X (𝟙_ D) ▷ j =
      F.map (ρ_ X).inv ▷ j := by
  have h := right_unitality_inv F X
  rw [← h]
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem corow_one (Y : D) (j : C) :
    δ F Y (𝟙_ D) ▷ j ≫ (α_ _ _ _).hom ≫ F.obj Y ◁ (η F ▷ j ≫ (λ_ j).hom) =
      F.map (ρ_ Y).hom ▷ j := by
  have h := right_unitality_hom F Y
  rw [← h]
  monoidal

/-- The weight of a coupon with one input and one output. -/
theorem couponWeight_one_one {X Y : D} (f : X ⟶ Y) {i j : C} (x : i ⟶ F.obj X ⊗ j)
    (y : F.obj Y ⊗ j ⟶ i) :
    couponWeight k F (A := ![X]) (B := ![Y]) (f ▷ 𝟙_ D) ![i, j] ![i, j] (fun | 0 => x)
      (fun | 0 => y) = sphericalTrace k i (x ≫ F.map f ▷ j ≫ y) := by
  refine (dif_pos ⟨rfl, rfl⟩).trans (congrArg (sphericalTrace k i) ?_)
  calc
    _ = (x ≫ F.obj X ◁ ((λ_ j).inv ≫ ε F ▷ j) ≫ (α_ _ _ _).inv ≫ μ F X (𝟙_ D) ▷ j) ≫
        F.map (f ▷ 𝟙_ D) ▷ j ≫ F.obj (Y ⊗ 𝟙_ D) ◁ 𝟙 j ≫ (δ F Y (𝟙_ D) ▷ j ≫ (α_ _ _ _).hom ≫
          F.obj Y ◁ (η F ▷ j ≫ (λ_ j).hom) ≫ y) ≫ 𝟙 i := rfl
    _ = x ≫ F.map (ρ_ X).inv ▷ j ≫ F.map (f ▷ 𝟙_ D) ▷ j ≫ F.map (ρ_ Y).hom ▷ j ≫ y := by
      rw [row_one, ← corow_one]
      simp
    _ = _ := by
      simp [← comp_whiskerRight_assoc, ← Functor.map_comp]

/-- The weight of a coupon with two inputs and no outputs: its arcs are read from left to right. -/
theorem couponWeight_two_zero {X Y : D} (f : X ⊗ Y ⟶ 𝟙_ D) {i j : C} (x : i ⟶ F.obj X ⊗ j)
    (x' : j ⟶ F.obj Y ⊗ i) :
    couponWeight k F (A := ![X, Y]) (B := ![]) (X ◁ (ρ_ Y).hom ≫ f) ![i, j, i] ![i]
      (fun | 0 => x | 1 => x') (fun l => l.elim0) =
        sphericalTrace k i (x ≫ F.obj X ◁ x' ≫ (α_ _ _ _).inv ≫
          (μ F X Y ≫ F.map f ≫ η F) ▷ i ≫ (λ_ i).hom) := by
  refine (dif_pos ⟨rfl, rfl⟩).trans (congrArg (sphericalTrace k i) ?_)
  calc
    _ = (x ≫ F.obj X ◁ (x' ≫ F.obj Y ◁ ((λ_ i).inv ≫ ε F ▷ i) ≫ (α_ _ _ _).inv ≫
          μ F Y (𝟙_ D) ▷ i) ≫ (α_ _ _ _).inv ≫ μ F X (Y ⊗ 𝟙_ D) ▷ i) ≫
        F.map (X ◁ (ρ_ Y).hom ≫ f) ▷ i ≫ F.obj (𝟙_ D) ◁ 𝟙 i ≫ (η F ▷ i ≫ (λ_ i).hom) ≫ 𝟙 i := rfl
    _ = x ≫ F.obj X ◁ (x' ≫ F.map (ρ_ Y).inv ▷ i) ≫ (α_ _ _ _).inv ≫ (μ F X (Y ⊗ 𝟙_ D) ≫
        F.map (X ◁ (ρ_ Y).hom)) ▷ i ≫ (F.map f ≫ η F) ▷ i ≫ (λ_ i).hom := by
      rw [row_one]
      simp
    _ = _ := by
      have h : F.obj X ◁ F.map (ρ_ Y).inv ≫ F.obj X ◁ F.map (ρ_ Y).hom = 𝟙 _ := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← F.map_comp, Iso.inv_hom_id, F.map_id,
          MonoidalCategory.whiskerLeft_id]
      have h' := congrArg (· ▷ i) h
      simp only [comp_whiskerRight, id_whiskerRight] at h'
      rw [← μ_natural_right]
      simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
        associator_inv_naturality_middle_assoc]
      rw [reassoc_of% h']

/-- The weight is linear in the morphism. -/
theorem couponWeight_linear {m n : ℕ} {A : Fin m → D} {B : Fin n → D}
    (f g h : tensorObj A ⟶ tensorObj B) (a : k) (hf : F.map h = a • F.map f + F.map g)
    (i : Fin (m + 1) → C) (j : Fin (n + 1) → C) (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc) :
    couponWeight k F h i j x y = a * couponWeight k F f i j x y + couponWeight k F g i j x y := by
  unfold couponWeight
  split_ifs with h'
  · rw [hf]
    simp [MonoidalPreadditive.add_whiskerRight]
  · simp

/-- A coupon between faces of different colours has the weight zero. -/
theorem couponWeight_eq_zero {m n : ℕ} {A : Fin m → D} {B : Fin n → D}
    (f : tensorObj A ⟶ tensorObj B) {i : Fin (m + 1) → C} {j : Fin (n + 1) → C} (h : i 0 ≠ j 0)
    (x : ∀ l, i l.castSucc ⟶ F.obj (A l) ⊗ i l.succ)
    (y : ∀ l, F.obj (B l) ⊗ j l.succ ⟶ j l.castSucc) : couponWeight k F f i j x y = 0 :=
  dif_neg fun h' => h h'.1.symm

/-- A morphism is the sum of the states of a rim with its coefficients. -/
theorem sum_trace_covec {X Y : C} (h : Function.Bijective (tracePairing (sphericalTrace k) X Y))
    (f : X ⟶ Y) : ∑ n ∈ Finset.range (Module.finrank k (X ⟶ Y)),
      sphericalTrace k X (f ≫ covec k X Y n) • vec k X Y n = f := by
  have := IsAdditiveSpherical.finite_hom (k := k) X Y
  have hf : (tracePairing (sphericalTrace k) X Y).flip = tracePairing (sphericalTrace k) Y X :=
    LinearMap.ext₂ fun f g => sphericalTrace_comp_comm k g f
  rw [Finset.sum_range]
  conv_rhs => rw [← (Module.finBasis k (X ⟶ Y)).sum_repr f]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [vec, dif_pos n.2, covec, dif_pos n.2, hf]
  exact congrArg (· • _) (AssociatorBlocks.tracePairing_inverseOrZero
    ((AssociatorBlocks.bijective_tracePairing_comm k X Y).2 h) _ _)

/-- Contracting the rim between two coupons composes their morphisms. -/
theorem sum_couponWeight_mul {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) {i j : C}
    (h : Function.Bijective (tracePairing (sphericalTrace k) i (F.obj Y ⊗ j)))
    (x : i ⟶ F.obj X ⊗ j) (y : F.obj Z ⊗ j ⟶ i) :
    ∑ n ∈ Finset.range (Module.finrank k (i ⟶ F.obj Y ⊗ j)),
      couponWeight k F (A := ![X]) (B := ![Y]) (f ▷ 𝟙_ D) ![i, j] ![i, j] (fun | 0 => x)
          (fun | 0 => covec k i (F.obj Y ⊗ j) n) *
        couponWeight k F (A := ![Y]) (B := ![Z]) (g ▷ 𝟙_ D) ![i, j] ![i, j]
          (fun | 0 => vec k i (F.obj Y ⊗ j) n) (fun | 0 => y) =
      couponWeight k F (A := ![X]) (B := ![Z]) ((f ≫ g) ▷ 𝟙_ D) ![i, j] ![i, j] (fun | 0 => x)
        (fun | 0 => y) := by
  simp only [couponWeight_one_one]
  conv_rhs => rw [F.map_comp, comp_whiskerRight, Category.assoc, ← Category.assoc x,
    ← sum_trace_covec h (x ≫ F.map f ▷ j), Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Linear.smul_comp, map_smul, smul_eq_mul, Category.assoc]

/-- A coupon with the identity pairs the states of the rims at its bases. -/
theorem couponWeight_id {X : D} {i j : C}
    (h : Function.Bijective (tracePairing (sphericalTrace k) i (F.obj X ⊗ j))) {m n : ℕ}
    (hm : m < Module.finrank k (i ⟶ F.obj X ⊗ j)) (hn : n < Module.finrank k (i ⟶ F.obj X ⊗ j)) :
    couponWeight k F (A := ![X]) (B := ![X]) (𝟙 X ▷ 𝟙_ D) ![i, j] ![i, j]
      (fun | 0 => vec k i (F.obj X ⊗ j) m) (fun | 0 => covec k i (F.obj X ⊗ j) n) =
        if m = n then 1 else 0 := by
  have := IsAdditiveSpherical.finite_hom (k := k) i (F.obj X ⊗ j)
  have hf : (tracePairing (sphericalTrace k) i (F.obj X ⊗ j)).flip =
      tracePairing (sphericalTrace k) (F.obj X ⊗ j) i :=
    LinearMap.ext₂ fun f g => sphericalTrace_comp_comm k g f
  rw [couponWeight_one_one, F.map_id, id_whiskerRight, Category.id_comp, vec, dif_pos hm, covec,
    dif_pos hn, hf]
  refine (AssociatorBlocks.tracePairing_inverseOrZero
    ((AssociatorBlocks.bijective_tracePairing_comm k _ _).2 h) _ _).trans ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp

end Coupon

section SixJ

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

open Classical PreAbstractSimplicialComplex in
/-- The `6j`-symbols are the coefficients of the partition functions of the tetrahedra in the model
of Barrett and Westbury. -/
theorem sixJ_eq_tetrahedronWeight {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    [K.IsOrdered] (P : Set (Fin 4 → V)) (ℓ : K.OrdEdge → {Y : C // IsSimpleObject k Y})
    (s : ∀ t : K.OrdTriangle, Fin (Module.finrank k ((StateSum.categoryModel k C).H (ℓ t.edge0)
      (ℓ t.edge1) (ℓ t.edge2)))) (σ : K.OrdTetrahedron) :
    sixJ k (σ.toFun ∈ P) (ℓ σ.face3.edge2).1 (ℓ σ.face3.edge1).1 (ℓ σ.face3.edge0).1
        (ℓ σ.face0.edge0).1 (ℓ σ.face0.edge1).1 (ℓ σ.face1.edge1).1
        ![s σ.face0, s σ.face1, s σ.face2, s σ.face3] =
      (StateSum.categoryModel k C).tetrahedronWeight
        (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P ℓ s σ :=
  (tetrahedronWeight_eq_sixJ P ℓ s σ).symm

/-- A `6j`-symbol is zero if one of its states has no vector. -/
theorem sixJ_eq_zero (pos : Prop) [Decidable pos] {a b c d e f : C} {s : Fin 4 → ℕ}
    (h : Module.finrank k (e ⟶ d ⊗ c) ≤ s 0 ∨ Module.finrank k (f ⟶ d ⊗ b) ≤ s 1 ∨
      Module.finrank k (f ⟶ e ⊗ a) ≤ s 2 ∨ Module.finrank k (b ⟶ c ⊗ a) ≤ s 3) :
    sixJ k pos a b c d e f s = 0 :=
  GraphHQFT.sixJ_eq_zero pos h

/-- With the unit object on one edge the `6j`-symbols of both orientations are inverse to each
other, up to the dimensions of two objects. -/
theorem sixJ_mul_sixJ (hC : IsNonDegenerate C) (a : C) {b c : C} (hb : IsSimpleObject k b)
    (hc : IsSimpleObject k c) {m n : ℕ} (hm : m < Module.finrank k (b ⟶ c ⊗ a))
    (hn : n < Module.finrank k (b ⟶ c ⊗ a)) :
    sixJ k True a b c (𝟙_ C) c b ![0, 0, m, n] * sixJ k False a b c (𝟙_ C) c b ![0, 0, m, n] =
      if m = n then (sphericalTrace k b (𝟙 b) * sphericalTrace k c (𝟙 c))⁻¹ else 0 := by
  obtain ⟨β, hβ, hb₁, hb₂⟩ := exists_coefficient (Iso.refl (𝟙_ C)) hC hb
  obtain ⟨γ, hγ, hc₁, hc₂⟩ := exists_coefficient (Iso.refl (𝟙_ C)) hC hc
  have h₁ : sixJ k True a b c (𝟙_ C) c b ![0, 0, m, n] =
      β * (γ * sphericalTrace k c (𝟙 c))⁻¹ * if n = m then 1 else 0 := by
    rw [← sphericalTrace_vec_covec hC b (c ⊗ a) hn hm]
    simp [sixJ, hb₁, hc₂, pad]
    ring
  have h₂ : sixJ k False a b c (𝟙_ C) c b ![0, 0, m, n] =
      γ * (β * sphericalTrace k b (𝟙 b))⁻¹ * if m = n then 1 else 0 := by
    rw [← sphericalTrace_vec_covec hC b (c ⊗ a) hm hn]
    simp [sixJ, hb₂, hc₁, pad]
    ring
  rw [h₁, h₂]
  by_cases h : m = n
  · simp [h]
    field_simp
  · simp [h]

end SixJ

section Labels

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : PlexusPresentation P}
  {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The label is the only element with the property of a label. -/
theorem isLabel_iff (r : Q.Face) (a : G) : Q.IsLabel φ r a ↔ Q.label φ r = a := by
  have h := (PlexusPresentation.existsUnique_isLabel φ r).choose_spec
  exact ⟨fun ha => (h.2 a ha).symm, fun e => e ▸ h.1⟩

/-- The labels of the faces at a side of a triangle, opposite to its vertices. -/
theorem label_mul (t : Q.Side) : Q.label φ (Quot.mk _ (t, 0)) * Q.label φ (Quot.mk _ (t, 2)) =
    Q.label φ (Quot.mk _ (t, 1)) :=
  PlexusPresentation.IsLabel.mul φ ((isLabel_iff φ _ _).2 rfl) ((isLabel_iff φ _ _).2 rfl)
    ((isLabel_iff φ _ _).2 rfl)

open TorusPlexus in
/-- For a map that winds the torus round a loop, the class of the loop is the label of a face. -/
theorem exists_label_eq (p : Path x x) :
    ∃ r, (torusPresentation (winding p) (winding_level p)).label φ r = φ (.mk p) :=
  (PlexusPresentationSanity.exists_isLabel φ p).imp fun r => (isLabel_iff φ r _).1

variable {C : Type u} {n : G → ℕ}

/-- With one simple object in each degree there is one colouring. -/
theorem nonempty_unique_faceColouring (I : G → C) :
    Nonempty (Unique (Q.FaceColouring φ fun a (_ : Fin 1) => I a)) :=
  ⟨⟨⟨fun r => I (Q.label φ r), fun _ => ⟨0, rfl⟩⟩⟩,
    fun c => Subtype.ext (funext fun r => (c.2 r).choose_spec.symm)⟩

/-- Without simple objects of the degree of a face there is none. -/
theorem isEmpty_faceColouring (I : ∀ a, Fin (n a) → C) {r : Q.Face} (h : n (Q.label φ r) = 0) :
    IsEmpty (Q.FaceColouring φ I) :=
  ⟨fun c => (finCongr h (c.2 r).choose).elim0⟩

end Labels

section NormalForm

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : StateSumPresentation P}
  {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) {n : G → ℕ}

/-- The faces can be coloured if every degree has a simple object. -/
theorem nonempty_faceColouring (hn : ∀ a, 0 < n a) : Nonempty (Q.FaceColouring φ n) :=
  StateSumPresentation.nonempty_faceColouring φ hn

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {R : ∀ a, Fin (n a) → C}
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] (U : P.graph.Leg → D) (V : Fin P.graph.arcs → D)
  (κ : ∀ (l : P.graph.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs c true).get i).2 != true) (U ⟨c, true, i⟩))

/-- Without arcs and coupons the shorter formula is the state sum of a triangulated manifold. -/
theorem stateSum_eq_gradedStateSum [IsEmpty (Fin P.graph.arcs)] [IsEmpty (Fin P.graph.coupons)]
    (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hR : ∀ a i, IsSimpleObject k (R a i)) {g : C(P.space.W, X)} (hg : ∀ m, Q.map.1.1 m = g m.1)
    {α : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    (hα : HQFT.HasEdgeHolonomy Q.T g φ α) (oT : Q.T.Orientation 3) (ho : oT.sign = Q.sign) :
    Q.stateSum φ R F U V κ f = HQFT.gradedStateSum k n R hR Q.T oT α :=
  StateSumPresentation.stateSum_eq_gradedStateSum φ F U V κ f hK hR hg hα oT ho

end NormalForm

section Value

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  (hS : IsGCentreConstruction γ S)

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem aux_crossing {A W T T' : C} (t : T ≅ 𝟙_ C) (j : 𝟙_ C ≅ W) {m : W ⟶ T'}
    {e : 𝟙_ C ⊗ A ≅ A ⊗ W} {e' : T ⊗ A ≅ A ⊗ T'}
    (h₁ : e.hom ≫ A ◁ j.inv = (λ_ A).hom ≫ (ρ_ A).inv)
    (h₂ : t.inv ▷ A ≫ e'.hom = e.hom ≫ A ◁ m) :
    A ◁ (t.hom ≫ j.hom ≫ m) ≫ e'.inv = A ◁ t.hom ≫ (ρ_ A).hom ≫ (pad t A).hom := by
  have h₃ : A ◁ j.hom = (ρ_ A).hom ≫ (λ_ A).inv ≫ e.hom := by
    rw [← cancel_mono (A ◁ j.inv), Category.assoc, Category.assoc, h₁]
    simp [← MonoidalCategory.whiskerLeft_comp]
  rw [Iso.comp_inv_eq, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, h₃]
  simp [pad, h₂]

omit [PivotalCategoryB γ.GCentre] in
/-- The unit object goes behind a face by the unitors. -/
theorem crossing_unit (hγ : γ.IsGFusion k) {g : G} {A : C} (hA : γ.component g A) (e : Bool) :
    A ◁ (signedIso (S.action.F g⁻¹) (X := 𝟙_ _) (Y := 𝟙_ _) (Functor.Monoidal.εIso _)
        (rfl : e = e)).hom.f ≫ (hS.enhancedBraiding hA (signed e (𝟙_ _))).inv =
      unitCrossing γ.GCentre (Grading.GCentre.forget γ) e A := by
  have h : mapUnit (Grading.GCentre.forget γ) (signedUnit (D := γ.GCentre) e) =
      (Grading.GCentre.forget γ).mapIso (signedUnit e) := Iso.ext (Category.comp_id _)
  rw [signedIso_unit, unitCrossing, h]
  exact aux_crossing ((Grading.GCentre.forget γ).mapIso (signedUnit e))
    ((Grading.GCentre.forget γ).mapIso (Functor.Monoidal.εIso (S.action.F g⁻¹)))
    (EnhancedBraidingSanity.enhancedBraiding_unit hS hγ hA)
    (hS.enhancedBraiding_naturality_left hA (signedUnit e).inv)

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Closed

variable {φ : FundamentalGroup.Concat X x ≃* G} {P : ColouredXGraph S φ}
  {Q : PlexusPresentation P.toXGraph} {n : G → ℕ} {I : ∀ a, Fin (n a) → C}

/-- There is at most one state sum. -/
theorem isStateSum_unique {z z' : k} (h : P.IsStateSum Q hS I z) (h' : P.IsStateSum Q hS I z') :
    z = z' :=
  h.eq_sum.trans h'.eq_sum.symm

/-- A state sum is one over a category with direct sums. -/
theorem hasFiniteBiproducts {z : k} (h : P.IsStateSum Q hS I z) : Limits.HasFiniteBiproducts C :=
  h.isGFusion.hasFiniteBiproducts

/-- The objects of the centre have the dimensions of the underlying objects. -/
theorem dim_f {z : k} (h : P.IsStateSum Q hS I z) (V : γ.GCentre) :
    (PivotalCategoryB.dim V).f = PivotalCategoryB.dim V.1 :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm.trans
    (h.isPivotalFunctor.leftTrace_map (𝟙 V)).symm

/-- **Closed manifolds.**  Without arcs and coupons the state sum is the invariant of the manifold
with its map. -/
theorem isStateSum_closed_iff [IsEmpty (Fin P.graph.arcs)] [IsEmpty (Fin P.graph.coupons)]
    (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (hγ : γ.IsGFusion k)
    (hF : IsPivotalFunctor (Grading.GCentre.forget γ))
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0) {g : C(P.space.W, X)}
    (hg : (g.comp ⟨_, continuous_subtype_val⟩).Homotopic Q.map.1.1) {z₀ : k}
    (h₀ : HQFT.IsGradedStateSum k γ φ P.space.orientation.toOrientation g z₀) (z : k) :
    P.IsStateSum Q hS I z ↔ z = z₀ := by
  have : IsEmpty P.graph.Leg := ⟨fun l => isEmptyElim l.1⟩
  have h := isStateSum_stateSum hS (fun l => isEmptyElim l) hK hγ hF hI hdim
  have h' : P.stateSum (PlexusPresentation.toStateSumPresentation fun l => isEmptyElim l) hS I =
      z₀ :=
    StateSumPresentation.stateSum_eq_of_isGradedStateSum _ _ _ _ _ hK hγ hI
      (by
        rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
        simp only [← StateSum.sphericalTrace_id]
        rwa [← FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace (hI 1)]) hg h₀
  exact ⟨fun hz => (isStateSum_unique hS hz h).trans h', fun hz => by rwa [hz, ← h']⟩

/-- For a presentation in the normal form the shorter formula gives the state sum. -/
theorem isStateSum_iff_eq_stateSum (Q : StateSumPresentation P.toXGraph)
    (h : ∀ c, Q.back (.inr c) < Q.front (.inr c))
    (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (hγ : γ.IsGFusion k)
    (hF : IsPivotalFunctor (Grading.GCentre.forget γ))
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0) (z : k) :
    P.IsStateSum (Q.toPlexusPresentation h) hS I z ↔ z = P.stateSum Q hS I :=
  have h' := StateSumPresentation.isStateSum_stateSum hS Q h hK hγ hF hI hdim
  ⟨fun hz => isStateSum_unique hS hz h', fun hz => hz ▸ h'⟩

end Closed

/-- **The sphere** without a graph and with the constant map has the state sum `(dim C₁)⁻¹`. -/
theorem isStateSum_sphere_iff (φ : FundamentalGroup.Concat X x ≃* G) (hγ : γ.IsGFusion k)
    (hF : IsPivotalFunctor (Grading.GCentre.forget γ)) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0) (z : k) :
    (ColouredXGraph.ofXCobordism S φ (SpherePlexus.cobordism x (.const _ x))).IsStateSum
      (SpherePlexus.presentation fun _ => rfl) hS I z ↔
        z = (FurtherTheorems.GraphHQFT.neutralDim k γ)⁻¹ := by
  have hd : PivotalCategoryB.categoryDim k (I 1) = FurtherTheorems.GraphHQFT.neutralDim k γ := by
    rw [FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace (hI 1),
      PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
    simp only [StateSum.sphericalTrace_id]
  let P := ColouredXGraph.ofXCobordism S φ (SpherePlexus.cobordism x (.const _ x))
  have : IsEmpty (Fin P.graph.arcs) := ⟨Fin.elim0⟩
  have : IsEmpty (Fin P.graph.coupons) := ⟨Fin.elim0⟩
  have hK := StateSum.isSingularManifold_simplexBoundary
  let Q : PlexusPresentation P.toXGraph := SpherePlexus.presentation fun _ => rfl
  have hQ (l : P.graph.Leg) : Q.number l = 2 := isEmptyElim l.1
  have h := isStateSum_stateSum (Q := Q) hS hQ hK hγ hF hI hdim
  have h' : P.stateSum (PlexusPresentation.toStateSumPresentation hQ) hS I =
      (FurtherTheorems.GraphHQFT.neutralDim k γ)⁻¹ := by
    refine (StateSumPresentation.stateSum_eq_gradedStateSum φ _ _ _ _ _ hK
      (fun a => (hI a).end_scalar) (g := .const _ x) (fun _ => rfl) (α := fun _ => 1)
        (fun _ => ⟨.refl x, fun _ => rfl, map_one φ⟩)
          (Manifold.sphereTriangulationOrientation 3) rfl).trans ?_
    rw [← hd] at hdim ⊢
    exact (HQFT.GradedStateSumSanity.gradedStateSum_sphereTriangulation hγ hI hdim).1
  exact ⟨fun hz => (isStateSum_unique hS hz h).trans h', fun hz => hz.trans h'.symm ▸ h⟩

open TorusPlexus

variable (φ : FundamentalGroup.Concat X x ≃* G) {f : C(TorusCobordism.Torus, X)}
  (hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x)

/-- **The state sum of a graph in the torus** with these colours is the product of the scalars and
the state sum invariant of the torus with its map. -/
theorem isStateSum_torus_iff (hγ : γ.IsGFusion k)
    (hF : IsPivotalFunctor (Grading.GCentre.forget γ)) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0) {z₀ : k}
    (h₀ : HQFT.IsGradedStateSum k γ φ (gGraph f hf).space.orientation.toOrientation f z₀)
    (a : Fin 2 → k) (z : k) :
    (torusGraph S φ hf a).IsStateSum (torusPresentation f hf) hS I z ↔ z = a 0 * a 1 * z₀ := by
  have h : (torusGraph S φ hf a).IsStateSum (torusPresentation f hf) hS I _ :=
    StateSumPresentation.isStateSum_stateSum (P := torusGraph S φ hf a) hS (presentation f hf) _
      isSingularManifold hγ hF hI hdim
  have h' : (torusGraph S φ hf a).stateSum (presentation f hf) hS I = a 0 * a 1 * z₀ := by
    refine (TorusPlexus.stateSum_unit hγ hI ?_ ?_ ?_ h₀).trans
      (congrArg (· * z₀) (Fin.prod_univ_two _))
    · rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
      simp only [← StateSum.sphericalTrace_id]
      rwa [← FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace (hI 1)]
    · refine fun l A hA => (dif_pos ?_).trans (crossing_unit hS hγ _ _)
      have h {b : G} (hb : b = 1) : γ.component b⁻¹ A := by rwa [hb, inv_one]
      exact h (elem_between l)
    · exact fun c => rfl
  rw [h'] at h
  exact ⟨fun hz => isStateSum_unique hS hz h, fun hz => hz ▸ h⟩

/-- **An arc with any colour.** In the torus two coupons with the morphisms `v : 𝟙 ⟶ V` and
`w : V ⟶ 𝟙`, joined by an arc with the colour `V`, multiply the invariant of the torus by the number
`v ≫ w`. -/
theorem isStateSum_strandGraph_iff (hγ : γ.IsGFusion k)
    (hF : IsPivotalFunctor (Grading.GCentre.forget γ)) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))
    (hdim : FurtherTheorems.GraphHQFT.neutralDim k γ ≠ 0) {z₀ : k}
    (h₀ : HQFT.IsGradedStateSum k γ φ (gGraph f hf).space.orientation.toOrientation f z₀)
    {V : Equivariant S.action} (hV : S.grading.component 1 V.obj)
    {v : 𝟙_ (Equivariant S.action) ⟶ V} {w : V ⟶ 𝟙_ (Equivariant S.action)} {a : k}
    (h : v.1 ≫ w.1 = a • 𝟙 (𝟙_ γ.GCentre)) (z : k) :
    (strandGraph φ hf hV v w).IsStateSum (torusPresentation f hf) hS I z ↔ z = a * z₀ := by
  have h₁ : (torusGraph S φ hf fun _ => 1).IsStateSum (torusPresentation f hf) hS I z₀ :=
    (isStateSum_torus_iff hS φ hf hγ hF hI hdim h₀ _ _).2 (by simp)
  have hends : (fun d => (torusGraph S φ hf fun _ => 1).colouring.hom
      ((torusPresentation f hf).track (.inr d))) = ends (𝟙 (𝟙_ γ.GCentre)) (𝟙 _) := by
    funext d
    match d with
    | (0 : Fin 2) =>
      change (1 : k) • (𝟙 (𝟙_ γ.GCentre) ≫ (λ_ (𝟙_ γ.GCentre)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)) =
        𝟙 _ ≫ (ρ_ (𝟙_ γ.GCentre)).inv
      simp [unitors_inv_equal]
    | (1 : Fin 2) =>
      change (1 : k) • (((𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ γ.GCentre)).hom) ≫ 𝟙 (𝟙_ γ.GCentre)) =
        (ρ_ (𝟙_ γ.GCentre)).hom ≫ 𝟙 _
      simp [unitors_equal]
  have h₂ : (strandGraph φ hf hV v w).IsStateSum (torusPresentation f hf) hS I (a * z₀) := by
    refine ⟨hγ, hF, hI, hdim, ?_⟩
    rw [h₁.eq_sum, mul_left_comm, mul_finsum]
    refine congrArg _ (finsum_congr fun c => ?_)
    rw [mul_left_comm]
    refine congrArg _ (Eq.trans (congrArg (a * ·) ?_) (scalar_ends (Q := torusPresentation f hf) hS
      (fun _ => rfl) isSingularManifold hγ.isNonDegenerate c h fun l =>
        toUnit_comp_signedIso v w _ _).symm)
    exact congrArg (fun f => PlexusPresentation.scalar hS (U := fun _ => 𝟙_ _) (V := fun _ => 𝟙_ _)
      _ _ f c) hends
  exact ⟨fun hz => isStateSum_unique hS hz h₂, fun hz => hz ▸ h₂⟩

/-- **The scalar of a colouring of the faces.** If every degree has one simple object, of dimension
`1`, then the scalar of an arc with any colour `V`, that joins coupons with the morphisms
`v : 𝟙 ⟶ V` and `w : V ⟶ 𝟙` in the torus, is the number `v ≫ w` times the invariant of the torus. -/
theorem scalar_strandGraph (hγ : γ.IsGFusion k)
    (hF : IsPivotalFunctor (Grading.GCentre.forget γ)) {I : G → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a fun _ : Fin 1 => I a)
    (hdim : ∀ a, sphericalTrace k (I a) (𝟙 _) = 1) {z₀ : k}
    (h₀ : HQFT.IsGradedStateSum k γ φ (gGraph f hf).space.orientation.toOrientation f z₀)
    (c : (torusPresentation f hf).FaceColouring φ fun a (_ : Fin 1) => I a)
    {V : Equivariant S.action} (hV : S.grading.component 1 V.obj)
    (v : 𝟙_ (Equivariant S.action) ⟶ V) (w : V ⟶ 𝟙_ (Equivariant S.action)) {a : k}
    (h : v.1 ≫ w.1 = a • 𝟙 (𝟙_ γ.GCentre)) :
    PlexusPresentation.scalar hS (U := fun _ => V.obj) (V := fun _ => V.obj) (fun _ => 1)
      (fun _ => (signedIso (S.action.F 1⁻¹) (V.u 1⁻¹).symm rfl).hom) (ends v.1 w.1) c = a * z₀ := by
  have h₁ : FurtherTheorems.GraphHQFT.neutralDim k γ = 1 := by
    rw [FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace (hI 1)]
    simp [hdim]
  have hc (r : (torusPresentation f hf).Face) : sphericalTrace k (c.1 r) (𝟙 _) = 1 := by
    obtain ⟨i, hi⟩ := c.2 r
    rw [← hi, hdim]
  obtain ⟨u⟩ := nonempty_unique_faceColouring (Q := torusPresentation f hf) φ I
  have hsum (F : (torusPresentation f hf).FaceColouring φ (fun a (_ : Fin 1) => I a) → k) :
      ∑ᶠ b, (∏ᶠ r, sphericalTrace k (b.1 r) (𝟙 _)) * F b = F c := by
    rw [finsum_eq_single _ c fun b hb => (hb ((u.2 b).trans (u.2 c).symm)).elim, finprod_congr hc,
      finprod_one, one_mul]
  have h₂ := ((isStateSum_strandGraph_iff hS φ hf hγ hF hI (h₁ ▸ one_ne_zero) h₀ hV h _).2
    rfl).eq_sum
  rw [h₁, inv_one, one_pow, one_mul] at h₂
  have key (g : (gGraph f hf).graph.Leg → G) (hg : ∀ l, g l = 1) :
      PlexusPresentation.scalar hS (U := fun _ => V.obj) (V := fun _ => V.obj) (fun _ => 1)
        (fun _ => (signedIso (S.action.F 1⁻¹) (V.u 1⁻¹).symm rfl).hom) (ends v.1 w.1) c =
      PlexusPresentation.scalar hS (U := fun _ => V.obj) (V := fun _ => V.obj) g
        (fun l => (signedIso (S.action.F (g l)⁻¹) (V.u (g l)⁻¹).symm rfl).hom)
          (ends v.1 w.1) c := by
    obtain rfl : g = fun _ => 1 := funext hg
    rfl
  exact (key _ fun l => inv_eq_one.2 (elem_between l)).trans (h₂.trans (hsum _)).symm

end Value

section Example

open TorusPlexus

variable {X : Type} [TopologicalSpace X] {x : X} {G : Type} [Group G] [Finite G]
  (φ : FundamentalGroup.Concat X x ≃* G) {f : C(TorusCobordism.Torus, X)}
  (hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x)

private theorem isRepresentativeSimples_single (g : G) :
    (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
      (MonoidHom.id G)).IsRepresentativeSimples ℂ g fun _ : Fin 1 => VecG.single ℂ 1 g := by
  let e : {b : G // MonoidHom.id G b = g} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨g, rfl⟩
      left_inv := fun b => Subtype.ext b.2.symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  exact VecG.isRepresentativeSimples_fibre _ Function.surjective_id g e

include hf in
private theorem isGradedStateSum_torus : HQFT.IsGradedStateSum ℂ
    (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)) φ
      (gGraph f hf).space.orientation.toOrientation f 1 := by
  obtain ⟨α, hα⟩ := exists_hasEdgeHolonomy (φ := φ) (f := f) (hf := hf)
  have : T2Space (gGraph f hf).space.W := (presentation f hf).T.toHomeomorph.t2Space
  have := ModelWithCorners.Boundaryless.of_boundary_eq_empty (presentation f hf).boundary_eq
  obtain ⟨oT, ho⟩ := (presentation f hf).isOfClass.exists_orientation_sign_eq
    (presentation f hf).isFundamentalCycle
  refine (HQFT.GradedStateSumSanity.isGradedStateSum_vecG_one_iff (presentation f hf).T oT
    isSingularManifold ?_ f (.refl f) α hα).2 rfl
  rw [← oT.signedChain_sign, ho]
  exact (presentation f hf).isFundamentalCycle

/-- **An example.**  For the vector spaces graded by a finite group the state sum of this graph is
the product of its scalars, for every map of the torus. -/
theorem exists_isStateSum_vecG (a : Fin 2 → ℂ) :
    let γ := VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
      (MonoidHom.id G)
    ∃ (_ : RightRigidCategory γ.GCentre) (_ : PivotalCategoryB γ.GCentre)
      (S : BraidedGCrossed ℂ G γ.GCentre) (hS : IsGCentreConstruction γ S),
      ∀ z, (torusGraph S φ hf a).IsStateSum (torusPresentation f hf) hS
        (fun g (_ : Fin 1) => VecG.single ℂ 1 g) z ↔ z = a 0 * a 1 := by
  intro γ
  obtain ⟨S, hS⟩ := GCentreConstructionSanity.exists_isGCentreConstruction_vecG (G := G)
  let i := Grading.GCentre.rightRigid γ
  let i' := Grading.GCentre.pivotal γ
  refine ⟨i, i', S, hS, fun z => ?_⟩
  have hI := isRepresentativeSimples_single (G := G)
  refine (isStateSum_torus_iff hS φ hf (VecG.isGFusion_gradingOfHom _ Function.surjective_id)
    (Grading.GCentre.isPivotalFunctor_forget γ) hI ?_ (isGradedStateSum_torus φ hf) a z).trans
      (by rw [mul_one])
  rw [FurtherTheorems.GraphHQFT.neutralDim_eq_sum_sphericalTrace (hI 1)]
  simp [StateSum.sphericalTrace_id, VecG.scalarDim_eq]

/-- For these vector spaces the scalar of a colouring of the faces, for an arc with any colour `V`
from `v` to `w`, is the number `v ≫ w`. -/
theorem exists_scalar_vecG :
    let γ := VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
      (MonoidHom.id G)
    ∃ (_ : RightRigidCategory γ.GCentre) (_ : PivotalCategoryB γ.GCentre)
      (S : BraidedGCrossed ℂ G γ.GCentre) (hS : IsGCentreConstruction γ S),
      ∀ (c : (torusPresentation f hf).FaceColouring φ fun g (_ : Fin 1) => VecG.single ℂ 1 g)
        {V : Equivariant S.action} (_ : S.grading.component 1 V.obj)
        (v : 𝟙_ (Equivariant S.action) ⟶ V) (w : V ⟶ 𝟙_ (Equivariant S.action)) {a : ℂ}
        (_ : v.1 ≫ w.1 = a • 𝟙 (𝟙_ γ.GCentre)),
        PlexusPresentation.scalar hS (U := fun _ => V.obj) (V := fun _ => V.obj) (fun _ => 1)
          (fun _ => (signedIso (S.action.F 1⁻¹) (V.u 1⁻¹).symm rfl).hom) (ends v.1 w.1) c = a := by
  intro γ
  obtain ⟨S, hS⟩ := GCentreConstructionSanity.exists_isGCentreConstruction_vecG (G := G)
  let i := Grading.GCentre.rightRigid γ
  let i' := Grading.GCentre.pivotal γ
  refine ⟨i, i', S, hS, fun c V hV v w a h => ?_⟩
  exact (scalar_strandGraph hS φ hf (VecG.isGFusion_gradingOfHom _ Function.surjective_id)
    (Grading.GCentre.isPivotalFunctor_forget γ) isRepresentativeSimples_single
      (fun g => by simp [StateSum.sphericalTrace_id, VecG.scalarDim_eq])
        (isGradedStateSum_torus φ hf) c hV v w h).trans (mul_one a)

end Example

end FurtherTheory.GraphHQFT.StateSumSanity
end
