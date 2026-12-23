/-
Symmetric monoidal functors descended along a change of colours.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Fillings

/-!
# Theories descended along a change of colours

Let `G : B ⥤ C` be full and strict on objects, `Z` a symmetric monoidal functor on cobordisms
coloured by `B` whose number on a closed one is a function `val` of its image, and suppose that
every finite set of colours has a level.  Then the universal construction of `val` is a symmetric
monoidal functor on cobordisms coloured by `C`: each space is one of `Z`, and each law is the law
of `Z` on lifts at one level.

## Main results

* `DefectTQFT.RT.Recolour.exists_descent`: the descended functor.
-/

open CategoryTheory MonoidalCategory DGGPR Set RibbonGraphB
open scoped TensorProduct
open LatticeConjectures.Skein (IsStrictOnObjects)

noncomputable section

universe v u v' u'

namespace DefectTQFT.RT.Recolour

section Conjugation

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {a a' b b' c c' d d' : M}
  {A A' B B' D D' : M}

/-- A square of products conjugated by isomorphisms. -/
theorem conj_tensor_square (eA : A ≅ a) (eA' : A' ≅ a') (eB : B ≅ b) (eB' : B' ≅ b') (eD : D ≅ d)
    (eD' : D' ≅ d') {f : a ⟶ b} {f' : a' ⟶ b'} {g : d ⟶ d'} {m : a ⊗ a' ⟶ d} {m' : b ⊗ b' ⟶ d'}
    (h : (f ⊗ₘ f') ≫ m' = m ≫ g) :
    ((eA.hom ≫ f ≫ eB.inv) ⊗ₘ (eA'.hom ≫ f' ≫ eB'.inv)) ≫
        (eB.hom ⊗ₘ eB'.hom) ≫ m' ≫ eD'.inv =
      ((eA.hom ⊗ₘ eA'.hom) ≫ m ≫ eD.inv) ≫ eD.hom ≫ g ≫ eD'.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← reassoc_of% h,
    tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id]

/-- An associativity square conjugated by isomorphisms. -/
theorem conj_assoc {P Q R p q r : M} (eP : P ≅ p) (eQ : Q ≅ q) (eR : R ≅ r) (eA : A ≅ a)
    (eB : B ≅ b) (eD : D ≅ d) (eD' : D' ≅ d') {m₁ : p ⊗ q ⟶ a} {m₂ : a ⊗ r ⟶ d}
    {m₃ : q ⊗ r ⟶ b} {m₄ : p ⊗ b ⟶ d'} {n : d ⟶ d'}
    (h : (m₁ ▷ r) ≫ m₂ ≫ n = (α_ p q r).hom ≫ (p ◁ m₃) ≫ m₄) :
    (((eP.hom ⊗ₘ eQ.hom) ≫ m₁ ≫ eA.inv) ▷ R) ≫ ((eA.hom ⊗ₘ eR.hom) ≫ m₂ ≫ eD.inv) ≫
        eD.hom ≫ n ≫ eD'.inv =
      (α_ P Q R).hom ≫ (P ◁ ((eQ.hom ⊗ₘ eR.hom) ≫ m₃ ≫ eB.inv)) ≫
        (eP.hom ⊗ₘ eB.hom) ≫ m₄ ≫ eD'.inv := by
  simp only [← tensorHom_id, ← id_tensorHom, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp] at h ⊢
  have hL : ((eP.hom ⊗ₘ eQ.hom) ≫ m₁) ⊗ₘ eR.hom =
      ((eP.hom ⊗ₘ eQ.hom) ⊗ₘ eR.hom) ≫ (m₁ ⊗ₘ 𝟙 r) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  have hR : eP.hom ⊗ₘ ((eQ.hom ⊗ₘ eR.hom) ≫ m₃) =
      (eP.hom ⊗ₘ (eQ.hom ⊗ₘ eR.hom)) ≫ (𝟙 p ⊗ₘ m₃) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [hL, hR, Category.assoc, Category.assoc, reassoc_of% h, associator_naturality_assoc]

/-- A left unit triangle conjugated by isomorphisms. -/
theorem conj_left_unit {o : M} {O : M} (e₀ : O ≅ o) (eA : A ≅ a) (eD : D ≅ d)
    {ι : 𝟙_ M ⟶ o} {m : o ⊗ a ⟶ d} {n : d ⟶ a} (h : (λ_ a).hom = (ι ▷ a) ≫ m ≫ n) :
    (λ_ A).hom = ((ι ≫ e₀.inv) ▷ A) ≫ ((e₀.hom ⊗ₘ eA.hom) ≫ m ≫ eD.inv) ≫
      eD.hom ≫ n ≫ eA.inv := by
  simp only [← tensorHom_id, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id, Category.comp_id] at h ⊢
  rw [MonoidalCategory.tensorHom_def', Category.assoc, ← tensorHom_id, ← reassoc_of% h,
    leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A right unit triangle conjugated by isomorphisms. -/
theorem conj_right_unit {o : M} {O : M} (e₀ : O ≅ o) (eA : A ≅ a) (eD : D ≅ d)
    {ι : 𝟙_ M ⟶ o} {m : a ⊗ o ⟶ d} {n : d ⟶ a} (h : (ρ_ a).hom = (a ◁ ι) ≫ m ≫ n) :
    (ρ_ A).hom = (A ◁ (ι ≫ e₀.inv)) ≫ ((eA.hom ⊗ₘ e₀.hom) ≫ m ≫ eD.inv) ≫
      eD.hom ≫ n ≫ eA.inv := by
  simp only [← id_tensorHom, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id, Category.comp_id] at h ⊢
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← id_tensorHom, ← reassoc_of% h,
    rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A braiding square conjugated by isomorphisms. -/
theorem conj_braided [BraidedCategory M] (eA : A ≅ a) (eB : B ≅ b) (eD : D ≅ d) (eD' : D' ≅ d')
    {m : a ⊗ b ⟶ d} {m' : b ⊗ a ⟶ d'} {n : d ⟶ d'} (h : m ≫ n = (β_ a b).hom ≫ m') :
    ((eA.hom ⊗ₘ eB.hom) ≫ m ≫ eD.inv) ≫ eD.hom ≫ n ≫ eD'.inv =
      (β_ A B).hom ≫ (eB.hom ⊗ₘ eA.hom) ≫ m' ≫ eD'.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, BraidedCategory.braiding_naturality_assoc]

end Conjugation

section Product

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

/-- `Q` is the filling of `S ⊔ T` made of `M` and `M'`: after the unit cylinder of the two empty
surfaces it is their disjoint union. -/
def IsProduct (M : DecoratedCobordism DecoratedSurface.empty S)
    (M' : DecoratedCobordism DecoratedSurface.empty T)
    (Q : DecoratedCobordism DecoratedSurface.empty (S.sum T)) : Prop :=
  ∃ (L : DecoratedCobordism ((DecoratedSurface.empty : DecoratedSurface C).sum
      DecoratedSurface.empty) DecoratedSurface.empty)
    (U X : DecoratedCobordism ((DecoratedSurface.empty : DecoratedSurface C).sum
      DecoratedSurface.empty) (S.sum T)),
    L.IsMappingCylinder
      (SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)).toDiffeomorph ∧
    M.IsDisjointUnion M' U ∧ L.IsGluing Q X ∧ X.IsDiffeomorphic U

/-- Every two fillings have a product. -/
theorem exists_isProduct (M : DecoratedCobordism DecoratedSurface.empty S)
    (M' : DecoratedCobordism DecoratedSurface.empty T) : ∃ Q, IsProduct M M' Q := by
  obtain ⟨U, -, hU⟩ := DecoratedCobordism.exists_isDisjointUnion M M'
  let e := SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)
  obtain ⟨L, -, hL⟩ := DecoratedCobordism.exists_isMappingCylinder e
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing L (U.relabelIn e.symm)
  have hd := hL.gluing_left hX
  rw [DecoratedCobordism.relabelIn_relabelIn, e.trans_symm,
    DecoratedCobordism.relabelIn_refl] at hd
  exact ⟨_, L, U, X, hL, hU, hX, hd⟩

/-- Products of diffeomorphic fillings are products. -/
theorem IsProduct.congr {M₁ M₂ : DecoratedCobordism DecoratedSurface.empty S}
    {M₁' M₂' : DecoratedCobordism DecoratedSurface.empty T}
    {Q₁ Q₂ : DecoratedCobordism DecoratedSurface.empty (S.sum T)} (h : IsProduct M₁ M₁' Q₁)
    (hM : M₁.IsDiffeomorphic M₂) (hM' : M₁'.IsDiffeomorphic M₂') (hQ : Q₁.IsDiffeomorphic Q₂) :
    IsProduct M₂ M₂' Q₂ := by
  obtain ⟨L, U, X, hL, hU, hX, hd⟩ := h
  obtain ⟨U', -, hU'⟩ := DecoratedCobordism.exists_isDisjointUnion M₂ M₂'
  obtain ⟨X', hX'⟩ := DecoratedCobordism.exists_isGluing L Q₂
  refine ⟨L, U', X', hL, hU', hX', ?_⟩
  have h1 := (cobordismLaws C).gluing_congr _ _ _ _ _ _
    (DecoratedCobordism.isDiffeomorphic_refl L) hQ hX hX'
  exact (h1.symm.trans hd).trans ((cobordismLaws C).union_congr _ _ _ _ _ _ hM hM' hU hU')

end Product

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {C : Type u'} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {G : B ⥤ C}
  {k : Type v} [Field k] {obj : DecoratedSurface B → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface B}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface B, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty} {s : C → B} {T₀ : Set C}
  (hG : IsStrictOnObjects G) (hZ : IsGraphFunctor obj map μ ε)
  {val : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hcongr : ∀ X X', X.IsDiffeomorphic X' → val X = val X')
  (hval : ∀ N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface B)
    DecoratedSurface.empty, ε.hom ≫ map N ≫ ε.inv =
      val (cobordism hG N (marks_empty G) (marks_empty G)) • 𝟙 (𝟙_ (ModuleCat.{v} k)))
  {obj' : DecoratedSurface C → ModuleCat.{v} k}
  {vec : ∀ S : DecoratedSurface C, DecoratedCobordism DecoratedSurface.empty S → obj' S}
  (hvec : ∀ S, IsRep val (vec S))

/-- A carried disjoint union is a disjoint union, for any names of the carried marks. -/
theorem isDisjointUnion_surfaceWith {S S' T T' : DecoratedSurface B}
    {M : DecoratedCobordism S T} {M' : DecoratedCobordism S' T'}
    {X : DecoratedCobordism (S.sum S') (T.sum T')} (h : M.IsDisjointUnion M' X)
    {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks)
    {A' : Set (MarkedPoint C S'.surface)} (hA' : A' = mark G '' S'.marks)
    {D : Set (MarkedPoint C T.surface)} (hD : D = mark G '' T.marks)
    {D' : Set (MarkedPoint C T'.surface)} (hD' : D' = mark G '' T'.marks) :
    (cobordism hG M hA hD).IsDisjointUnion (cobordism hG M' hA' hD')
      (cobordism hG X (marks_sum_surfaceWith G hA hA') (marks_sum_surfaceWith G hD hD')) := by
  subst hA hA' hD hD'
  exact isDisjointUnion hG h

/-- The isomorphism `e` carries the vector of a filling to that of every filling over it. -/
def IsLiftIso (hG : IsStrictOnObjects G)
    (map : ∀ {S T : DecoratedSurface B}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)
    (vec : ∀ S : DecoratedSurface C, DecoratedCobordism DecoratedSurface.empty S → obj' S)
    {S : DecoratedSurface B} {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks)
    (e : obj' (surfaceWith G S A hA) ≅ obj S) : Prop :=
  ∀ N M, (cobordism hG N (marks_empty G) hA).IsDiffeomorphic M →
    e.hom.hom (vec (surfaceWith G S A hA) M) = fillingVector map ε N

include hZ hcongr hval hvec

variable [G.Full]

section Level

variable (hl : IsLevel G map ε s T₀) {S T : DecoratedSurface B} (hS : IsLifted G s T₀ S)
  (hT : IsLifted G s T₀ T) {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks)
  {A' : Set (MarkedPoint C T.surface)} (hA' : A' = mark G '' T.marks)

include hl hS

/-- The chosen space is that of the lifted surface. -/
theorem exists_isLiftIso : ∃ e, IsLiftIso hG map ε vec hA e := by
  obtain ⟨f, hf, hfN⟩ := hl.exists_isRep hG hZ hcongr hval hS hA
  obtain ⟨e, he⟩ := (hvec _).exists_iso hf
  exact ⟨e, fun N M h => (he M).trans (hfN N M h)⟩

omit hZ hcongr hval hvec in
/-- Fillings lift. -/
theorem exists_lift_filling (M : DecoratedCobordism DecoratedSurface.empty (surfaceWith G S A hA)) :
    ∃ N : DecoratedCobordism DecoratedSurface.empty S,
      (cobordism hG N (marks_empty G) hA).IsDiffeomorphic M :=
  exists_lift_of_section hG hl.obj_section (S := DecoratedSurface.empty) (fun _ hp => hp.elim)
    (fun p hp => (hS p hp).1)
    (marks_empty G) hA M

omit hZ hcongr hval in
/-- The isomorphism with the lifted surface is unique. -/
theorem IsLiftIso.unique {e e' : obj' (surfaceWith G S A hA) ≅ obj S}
    (he : IsLiftIso hG map ε vec hA e) (he' : IsLiftIso hG map ε vec hA e') : e = e' := by
  refine Iso.ext ((hvec _).hom_ext fun M => ?_)
  obtain ⟨N, hN⟩ := exists_lift_filling hG hl hS hA M
  rw [he N M hN, he' N M hN]

include hT

omit hcongr hval hvec hT in
/-- A cobordism over one in `C` carries vectors to vectors of composites. -/
theorem map_comp_isLiftIso {eS : obj' (surfaceWith G S A hA) ≅ obj S}
    {eT : obj' (surfaceWith G T A' hA') ≅ obj T} (hSi : IsLiftIso hG map ε vec hA eS)
    (hTi : IsLiftIso hG map ε vec hA' eT) {N : DecoratedCobordism S T}
    {M : DecoratedCobordism (surfaceWith G S A hA) (surfaceWith G T A' hA')}
    (hN : (cobordism hG N hA hA').IsDiffeomorphic M) {M₀ X} (hX : M₀.IsGluing M X) :
    (eS.hom ≫ map N).hom (vec _ M₀) = eT.hom.hom (vec _ X) := by
  obtain ⟨P, hP⟩ := exists_lift_filling hG hl hS hA M₀
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing P N
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hSi P M₀ hP, map_fillingVector hZ hY]
  exact (hTi Y X ((cobordismLaws C).gluing_congr _ _ _ _ _ _ hP hN
    (isGluing hG hY (hA := marks_empty G) (hB := hA) (hC := hA')) hX)).symm

omit hvec in
/-- The product of two vectors is the vector of a product filling. -/
theorem μ_comp_isLiftIso {eS : obj' (surfaceWith G S A hA) ≅ obj S}
    {eT : obj' (surfaceWith G T A' hA') ≅ obj T} (hSi : IsLiftIso hG map ε vec hA eS)
    (hTi : IsLiftIso hG map ε vec hA' eT)
    {eST : obj' (surfaceWith G (S.sum T) _ (marks_sum_surfaceWith G hA hA')) ≅ obj (S.sum T)}
    (hSTi : IsLiftIso hG map ε vec (marks_sum_surfaceWith G hA hA') eST) {M M' Q}
    (hQ : IsProduct (S := surfaceWith G S A hA) (T := surfaceWith G T A' hA') M M' Q) :
    (μ S T).hom.hom (eS.hom.hom (vec _ M) ⊗ₜ[k] eT.hom.hom (vec _ M')) =
      eST.hom.hom (vec _ Q) := by
  obtain ⟨N, hN⟩ := exists_lift_filling hG hl hS hA M
  obtain ⟨N', hN'⟩ := exists_lift_filling hG hl hT hA' M'
  obtain ⟨R, hR⟩ := exists_lift_filling hG hl (hS.sum hT) (marks_sum_surfaceWith G hA hA') Q
  rw [hSi N M hN, hTi N' M' hN', hSTi R Q hR]
  obtain ⟨L, U, X, hL, hU, hX, hd⟩ := hQ
  obtain ⟨U₁, -, hU₁⟩ := DecoratedCobordism.exists_isDisjointUnion N N'
  let e := SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface B)
  obtain ⟨L₁, -, hL₁⟩ := DecoratedCobordism.exists_isMappingCylinder e
  obtain ⟨X₁, hX₁⟩ := DecoratedCobordism.exists_isGluing L₁ R
  have h0 := marks_sum_surfaceWith G (S := DecoratedSurface.empty) (T := DecoratedSurface.empty)
    (marks_empty G) (marks_empty G)
  have hmap : map X₁ = map U₁ := by
    refine hl.map_eq_of_image hG hZ hcongr hval ((isLifted_empty s T₀).sum (isLifted_empty s T₀))
      (hS.sum hT) h0 (marks_sum_surfaceWith G hA hA') ?_
    have h1 := (cobordismLaws C).cylinder_congr
      (SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)) _ L
      (isMappingCylinder hG hL₁ (hA := h0) (hB := marks_empty G)) hL
    have h2 := (cobordismLaws C).gluing_congr _ _ _ _ _ _ h1 hR
      (isGluing hG hX₁ (hA := h0) (hB := marks_empty G) (hC := marks_sum_surfaceWith G hA hA')) hX
    exact (h2.trans hd).trans ((cobordismLaws C).union_congr _ _ _ _ _ _ hN.symm hN'.symm hU
      (isDisjointUnion_surfaceWith hG hU₁ (marks_empty G) (marks_empty G) hA hA'))
  have h2 := congrArg (fun f => f.hom (ε.hom.hom (1 : k) ⊗ₜ[k] ε.hom.hom (1 : k)))
    (hZ.μ_natural N N' U₁ hU₁)
  simp only [← hmap, hZ.map_comp L₁ R X₁ hX₁, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h2
  refine h2.trans ?_
  have h3 := congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] ε.hom.hom (1 : k)))
    (hZ.left_unitality _ L₁ hL₁)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    one_smul] at h3
  exact congrArg (map R).hom h3.symm

end Level

variable (hlev : ∀ T₀ : Set C, T₀.Finite → ∃ s, IsLevel G map ε s T₀)

include hlev

omit hvec in
/-- Every surface has a space of the universal construction among those of the functor. -/
theorem exists_rep (S : DecoratedSurface C) :
    ∃ (R : DecoratedSurface B) (f : DecoratedCobordism DecoratedSurface.empty S → obj R),
      IsRep val f := by
  obtain ⟨s, hl⟩ := hlev _ (S.finite_marks.image MarkedPoint.colour)
  obtain ⟨f, hf, -⟩ := hl.exists_isRep hG hZ hcongr hval (hl.isLifted_liftSurface subset_rfl)
    (hl.marks_liftSurface S)
  exact ⟨_, f, hf⟩

/-- The map of a cobordism of `C`. -/
theorem exists_map {S T : DecoratedSurface C} (M : DecoratedCobordism S T) :
    ∃ φ : obj' S ⟶ obj' T, ∀ M₀ X, M₀.IsGluing M X → φ.hom (vec S M₀) = vec T X := by
  obtain ⟨s, hl⟩ := hlev (MarkedPoint.colour '' S.marks ∪ MarkedPoint.colour '' T.marks)
    ((S.finite_marks.image _).union (T.finite_marks.image _))
  have hS := hl.isLifted_liftSurface (S := S) subset_union_left
  have hT := hl.isLifted_liftSurface (S := T) subset_union_right
  have hA := hl.marks_liftSurface S
  have hA' := hl.marks_liftSurface T
  obtain ⟨eS, hSi⟩ := exists_isLiftIso hG hZ hcongr hval hvec hl hS hA
  obtain ⟨eT, hTi⟩ := exists_isLiftIso hG hZ hcongr hval hvec hl hT hA'
  obtain ⟨N, hN⟩ := exists_lift_of_section hG hl.obj_section (fun p hp => (hS p hp).1)
    (fun p hp => (hT p hp).1) hA hA' M
  refine ⟨eS.hom ≫ map N ≫ eT.inv, fun M₀ X hX => ?_⟩
  have e := map_comp_isLiftIso hG hZ hl hS hA hA' hSi hTi hN hX
  refine (congrArg eT.inv.hom e).trans ?_
  exact Iso.hom_inv_id_apply eT _

/-- The product of the spaces of two surfaces of `C` is the space of their union. -/
theorem exists_μ (S T : DecoratedSurface C) :
    ∃ m : obj' S ⊗ obj' T ≅ obj' (S.sum T), ∀ M M' Q, IsProduct M M' Q →
      m.hom.hom (vec S M ⊗ₜ[k] vec T M') = vec (S.sum T) Q := by
  obtain ⟨s, hl⟩ := hlev (MarkedPoint.colour '' S.marks ∪ MarkedPoint.colour '' T.marks)
    ((S.finite_marks.image _).union (T.finite_marks.image _))
  have hS := hl.isLifted_liftSurface (S := S) subset_union_left
  have hT := hl.isLifted_liftSurface (S := T) subset_union_right
  have hA := hl.marks_liftSurface S
  have hA' := hl.marks_liftSurface T
  obtain ⟨eS, hSi⟩ := exists_isLiftIso hG hZ hcongr hval hvec hl hS hA
  obtain ⟨eT, hTi⟩ := exists_isLiftIso hG hZ hcongr hval hvec hl hT hA'
  have hA'' := marks_sum_surfaceWith G (S := liftSurface s S) (T := liftSurface s T) hA hA'
  obtain ⟨eST, hSTi⟩ := exists_isLiftIso hG hZ hcongr hval hvec hl (hS.sum hT) hA''
  refine ⟨(eS ⊗ᵢ eT) ≪≫ μ _ _ ≪≫ eST.symm, fun M M' Q hQ => ?_⟩
  have e := μ_comp_isLiftIso hG hZ hcongr hval hl hS hT hA hA' hSi hTi hSTi hQ
  exact Eq.trans rfl ((congrArg eST.inv.hom e).trans (Iso.hom_inv_id_apply eST _))

omit hvec in
/-- **The descended functor**: the universal construction of `val` is a symmetric monoidal
functor, each of whose spaces is a space of the given one. -/
theorem exists_descent :
    ∃ (obj' : DecoratedSurface C → ModuleCat.{v} k)
      (map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T))
      (μ' : ∀ S T : DecoratedSurface C, obj' S ⊗ obj' T ≅ obj' (S.sum T))
      (ε' : 𝟙_ (ModuleCat.{v} k) ≅ obj' DecoratedSurface.empty),
      IsGraphFunctor obj' map' μ' ε' ∧
      (∀ S, Submodule.span k (Set.range fun M : DecoratedCobordism DecoratedSurface.empty S =>
        (ε'.hom ≫ map' M).hom (1 : k)) = ⊤) ∧
      (∀ (S : DecoratedSurface C) (x : obj' S),
        (∀ N : DecoratedCobordism S DecoratedSurface.empty, (map' N).hom x = 0) → x = 0) ∧
      (∀ X, ε'.hom ≫ map' X ≫ ε'.inv = val X • 𝟙 (𝟙_ (ModuleCat.{v} k))) ∧
      ∀ S, ∃ R, Nonempty (obj' S ≅ obj R) := by
  choose R vec hvec using exists_rep hG hZ hcongr hval hlev
  let obj' : DecoratedSurface C → ModuleCat.{v} k := fun S => obj (R S)
  choose map' hmap using fun (S T : DecoratedSurface C) (M : DecoratedCobordism S T) =>
    exists_map (obj' := obj') hG hZ hcongr hval hvec hlev M
  choose μ' hμ using exists_μ (obj' := obj') hG hZ hcongr hval hvec hlev
  have hc := cobordismLaws C
  obtain ⟨s₀, hl₀⟩ := hlev ∅ finite_empty
  obtain ⟨e₀, he₀⟩ := exists_isLiftIso (obj' := obj') hG hZ hcongr hval hvec hl₀
    (isLifted_empty s₀ ∅) (marks_empty G)
  let ε' : 𝟙_ (ModuleCat.{v} k) ≅ obj' DecoratedSurface.empty := ε ≪≫ e₀.symm
  -- the maps and products at any level
  have cmap : ∀ {s : C → B} {T₀ : Set C}, IsLevel G map ε s T₀ → ∀ {S T : DecoratedSurface B},
      IsLifted G s T₀ S → IsLifted G s T₀ T → ∀ {A : Set (MarkedPoint C S.surface)}
      (hA : A = mark G '' S.marks) {A' : Set (MarkedPoint C T.surface)}
      (hA' : A' = mark G '' T.marks) {eS : obj' (surfaceWith G S A hA) ≅ obj S}
      {eT : obj' (surfaceWith G T A' hA') ≅ obj T}, IsLiftIso hG map ε vec hA eS →
      IsLiftIso hG map ε vec hA' eT → ∀ {N : DecoratedCobordism S T}
      {M : DecoratedCobordism (surfaceWith G S A hA) (surfaceWith G T A' hA')},
      (cobordism hG N hA hA').IsDiffeomorphic M →
        map' _ _ M = eS.hom ≫ map N ≫ eT.inv := by
    intro s T₀ hl S T hS hT A hA A' hA' eS eT hSi hTi N M hN
    refine (hvec _).hom_ext fun M₀ => ?_
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M₀ M
    have e := map_comp_isLiftIso hG hZ hl hS hA hA' hSi hTi hN hX
    rw [hmap _ _ M M₀ X hX]
    exact ((congrArg eT.inv.hom e).trans (Iso.hom_inv_id_apply eT _)).symm
  have cμ : ∀ {s : C → B} {T₀ : Set C}, IsLevel G map ε s T₀ → ∀ {S T : DecoratedSurface B},
      IsLifted G s T₀ S → IsLifted G s T₀ T → ∀ {A : Set (MarkedPoint C S.surface)}
      (hA : A = mark G '' S.marks) {A' : Set (MarkedPoint C T.surface)}
      (hA' : A' = mark G '' T.marks) {eS : obj' (surfaceWith G S A hA) ≅ obj S}
      {eT : obj' (surfaceWith G T A' hA') ≅ obj T}
      {eST : obj' (surfaceWith G (S.sum T) _ (marks_sum_surfaceWith G hA hA')) ≅ obj (S.sum T)},
      IsLiftIso hG map ε vec hA eS → IsLiftIso hG map ε vec hA' eT →
      IsLiftIso hG map ε vec (marks_sum_surfaceWith G hA hA') eST →
        (μ' (surfaceWith G S A hA) (surfaceWith G T A' hA')).hom =
          (eS.hom ⊗ₘ eT.hom) ≫ (μ S T).hom ≫ eST.inv := by
    intro s T₀ hl S T hS hT A hA A' hA' eS eT eST hSi hTi hSTi
    refine (hvec _).tensor_ext (hvec _) fun M M' => ?_
    obtain ⟨Q, hQ⟩ := exists_isProduct M M'
    have e := μ_comp_isLiftIso hG hZ hcongr hval hl hS hT hA hA' hSi hTi hSTi hQ
    rw [hμ _ _ M M' Q hQ]
    exact ((congrArg eST.inv.hom e).trans (Iso.hom_inv_id_apply eST _)).symm.trans rfl
  -- a lift with its isomorphism
  have lifts : ∀ {s : C → B} {T₀ : Set C}, IsLevel G map ε s T₀ → ∀ {S : DecoratedSurface B},
      IsLifted G s T₀ S → ∀ {A : Set (MarkedPoint C S.surface)} (hA : A = mark G '' S.marks),
      ∃ e : obj' (surfaceWith G S A hA) ≅ obj S, IsLiftIso hG map ε vec hA e :=
    fun hl _ hS _ hA => exists_isLiftIso hG hZ hcongr hval hvec hl hS hA
  -- the filling vectors and closed values
  have hfv : ∀ {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S),
      fillingVector (fun {S T} => map' S T) ε' M = vec S M := by
    intro S M
    obtain ⟨I₁, -, hI₁⟩ :=
      DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty : DecoratedSurface B)
    have hI := isMappingCylinder hG hI₁ (hA := marks_empty G) (hB := marks_empty G)
    have h1 : ε.hom.hom (1 : k) = e₀.hom.hom (vec _ (cobordism hG I₁ (marks_empty G)
        (marks_empty G))) := by
      refine ((he₀ I₁ _ (DecoratedCobordism.isDiffeomorphic_refl _)).trans ?_).symm
      show (map I₁).hom (ε.hom.hom (1 : k)) = _
      rw [show map I₁ = 𝟙 _ from hZ.map_id _ I₁ hI₁]
      rfl
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing
      (cobordism hG I₁ (marks_empty G) (marks_empty G)) M
    show (map' _ S M).hom (e₀.inv.hom (ε.hom.hom (1 : k))) = _
    rw [h1]
    refine (congrArg (map' _ S M).hom (Iso.hom_inv_id_apply e₀ _)).trans ?_
    refine (hmap _ _ M _ X hX).trans ?_
    exact (hvec S).congr hcongr (hc.refl_gluing _ M X hI hX)
  have hinv : ∀ X, ε'.inv.hom (vec _ X) = val X := by
    intro X
    obtain ⟨N, hN⟩ := exists_lift_filling hG hl₀ (isLifted_empty s₀ ∅) (marks_empty G) X
    show ε.inv.hom (e₀.hom.hom (vec _ X)) = _
    rw [he₀ N X hN, inv_fillingVector hG hval N]
    exact hcongr _ _ hN
  refine ⟨obj', fun {S T} => map' S T, μ', ε', ?_, fun S => ?_, fun S x hx => ?_, fun X => ?_,
    fun S => ⟨R S, ⟨Iso.refl _⟩⟩⟩
  rotate_left
  · show Submodule.span k (Set.range fun M => fillingVector (fun {S T} => map' S T) ε' M) = ⊤
    rw [show (fun M => fillingVector (fun {S T} => map' S T) ε' M) = vec S from funext hfv]
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top]
    exact (hvec S).surjective
  · obtain ⟨a, rfl⟩ := (hvec S).surjective x
    refine ((hvec S).eq_zero_iff a).2 fun P => ?_
    have h := congrArg ε'.inv.hom (hx P)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero,
      smul_eq_mul] at h ⊢
    refine Eq.trans (Finset.sum_congr rfl fun M _ => ?_) h
    rw [hmap _ _ P M _ (DecoratedCobordism.exists_isGluing M P).choose_spec, hinv]
    rfl
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have h := hfv X
    simp only [fillingVector] at h
    simpa [h] using (congrArg ε'.inv.hom h).trans (hinv X)
  constructor
  case map_comp =>
    intro S T U M₁ M₂ X hX
    refine (hvec S).hom_ext fun M₀ => ?_
    obtain ⟨Y₁, hY₁⟩ := DecoratedCobordism.exists_isGluing M₀ M₁
    obtain ⟨Y₂, hY₂⟩ := DecoratedCobordism.exists_isGluing Y₁ M₂
    obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing M₀ X
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hmap _ _ X M₀ Y hY, hmap _ _ M₁ M₀ Y₁ hY₁,
      hmap _ _ M₂ Y₁ Y₂ hY₂]
    exact (hvec U).congr hcongr (hc.gluing_assoc M₀ M₁ M₂ Y₁ X Y₂ Y hY₁ hX hY₂ hY).symm
  case map_congr =>
    intro S T M M' h
    refine (hvec S).hom_ext fun M₀ => ?_
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M₀ M
    obtain ⟨X', hX'⟩ := DecoratedCobordism.exists_isGluing M₀ M'
    rw [hmap _ _ M M₀ X hX, hmap _ _ M' M₀ X' hX']
    exact (hvec T).congr hcongr
      (hc.gluing_congr _ _ _ _ _ _ (DecoratedCobordism.isDiffeomorphic_refl _) h hX hX')
  case map_id =>
    intro S I hI
    refine (hvec S).hom_ext fun M₀ => ?_
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M₀ I
    rw [hmap _ _ I M₀ X hX]
    exact (hvec S).congr hcongr (hc.gluing_refl I M₀ X hI hX)
  case μ_natural =>
    intro S T S' T' M M' X hX
    obtain ⟨s, hl⟩ := hlev (MarkedPoint.colour '' S.marks ∪ MarkedPoint.colour '' T.marks ∪
      MarkedPoint.colour '' S'.marks ∪ MarkedPoint.colour '' T'.marks)
      ((((S.finite_marks.image _).union (T.finite_marks.image _)).union
        (S'.finite_marks.image _)).union (T'.finite_marks.image _))
    have lS := hl.isLifted_liftSurface (S := S) fun _ h => Or.inl (Or.inl (Or.inl h))
    have lT := hl.isLifted_liftSurface (S := T) fun _ h => Or.inl (Or.inl (Or.inr h))
    have lS' := hl.isLifted_liftSurface (S := S') fun _ h => Or.inl (Or.inr h)
    have lT' := hl.isLifted_liftSurface (S := T') fun _ h => Or.inr h
    have aS := hl.marks_liftSurface S
    have aT := hl.marks_liftSurface T
    have aS' := hl.marks_liftSurface S'
    have aT' := hl.marks_liftSurface T'
    obtain ⟨N, hN⟩ := exists_lift_of_section hG hl.obj_section (fun p hp => (lS p hp).1)
      (fun p hp => (lT p hp).1) aS aT M
    obtain ⟨N', hN'⟩ := exists_lift_of_section hG hl.obj_section (fun p hp => (lS' p hp).1)
      (fun p hp => (lT' p hp).1) aS' aT' M'
    obtain ⟨U, -, hU⟩ := DecoratedCobordism.exists_isDisjointUnion N N'
    have hUX := hc.union_congr _ _ _ _ _ _ hN hN'
      (isDisjointUnion_surfaceWith hG hU aS aS' aT aT') hX
    have aSS := marks_sum_surfaceWith G (S := liftSurface s S) (T := liftSurface s S') aS aS'
    have aTT := marks_sum_surfaceWith G (S := liftSurface s T) (T := liftSurface s T') aT aT'
    obtain ⟨eS, iS⟩ := lifts hl lS aS
    obtain ⟨eT, iT⟩ := lifts hl lT aT
    obtain ⟨eS', iS'⟩ := lifts hl lS' aS'
    obtain ⟨eT', iT'⟩ := lifts hl lT' aT'
    obtain ⟨eSS, iSS⟩ := lifts hl (lS.sum lS') aSS
    obtain ⟨eTT, iTT⟩ := lifts hl (lT.sum lT') aTT
    have k₁ := cmap hl lS lT aS aT iS iT hN
    have k₂ := cmap hl lS' lT' aS' aT' iS' iT' hN'
    have k₃ := cmap hl (lS.sum lS') (lT.sum lT') _ _ iSS iTT hUX
    have k₄ := cμ hl lT lT' aT aT' iT iT' iTT
    have k₅ := cμ hl lS lS' aS aS' iS iS' iSS
    show (map' S T M ⊗ₘ map' S' T' M') ≫ (μ' T T').hom = (μ' S S').hom ≫ map' _ _ X
    refine ((congrArg₂ (fun a b => a ≫ b) (congrArg₂ (fun a b => a ⊗ₘ b) k₁ k₂) k₄).trans ?_).trans
      (congrArg₂ (fun a b => a ≫ b) k₅ k₃).symm
    exact conj_tensor_square eS eS' eT eT' eSS eTT (hZ.μ_natural N N' U hU)
  case associativity =>
    intro S T U M hM
    obtain ⟨s, hl⟩ := hlev (MarkedPoint.colour '' S.marks ∪ MarkedPoint.colour '' T.marks ∪
      MarkedPoint.colour '' U.marks)
      (((S.finite_marks.image _).union (T.finite_marks.image _)).union (U.finite_marks.image _))
    have lS := hl.isLifted_liftSurface (S := S) fun _ h => Or.inl (Or.inl h)
    have lT := hl.isLifted_liftSurface (S := T) fun _ h => Or.inl (Or.inr h)
    have lU := hl.isLifted_liftSurface (S := U) fun _ h => Or.inr h
    have aS := hl.marks_liftSurface S
    have aT := hl.marks_liftSurface T
    have aU := hl.marks_liftSurface U
    have aST := marks_sum_surfaceWith G (S := liftSurface s S) (T := liftSurface s T) aS aT
    have aTU := marks_sum_surfaceWith G (S := liftSurface s T) (T := liftSurface s U) aT aU
    have a₁ := marks_sum_surfaceWith G (S := (liftSurface s S).sum (liftSurface s T))
      (T := liftSurface s U) aST aU
    have a₂ := marks_sum_surfaceWith G (S := liftSurface s S)
      (T := (liftSurface s T).sum (liftSurface s U)) aS aTU
    obtain ⟨eS, iS⟩ := lifts hl lS aS
    obtain ⟨eT, iT⟩ := lifts hl lT aT
    obtain ⟨eU, iU⟩ := lifts hl lU aU
    obtain ⟨eST, iST⟩ := lifts hl (lS.sum lT) aST
    obtain ⟨eTU, iTU⟩ := lifts hl (lT.sum lU) aTU
    obtain ⟨e₁, i₁⟩ := lifts hl ((lS.sum lT).sum lU)
      a₁
    obtain ⟨e₂, i₂⟩ := lifts hl (lS.sum (lT.sum lU))
      a₂
    obtain ⟨N, -, hN⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.sumAssoc (liftSurface s S) (liftSurface s T) (liftSurface s U))
    have hNM := hc.cylinder_congr (SurfaceIso.sumAssoc S T U) _ M
      (isMappingCylinder hG hN
        (hA := a₁)
        (hB := a₂)) hM
    have k₁ := cmap hl ((lS.sum lT).sum lU) (lS.sum (lT.sum lU)) _ _ i₁ i₂ hNM
    have k₂ := cμ hl lS lT aS aT iS iT iST
    have k₃ := cμ hl (lS.sum lT) lU aST aU iST iU i₁
    have k₄ := cμ hl lT lU aT aU iT iU iTU
    have k₅ := cμ hl lS (lT.sum lU) aS aTU iS iTU i₂
    show ((μ' S T).hom ▷ obj' U) ≫ (μ' (S.sum T) U).hom ≫ map' _ _ M =
      (α_ (obj' S) (obj' T) (obj' U)).hom ≫ (obj' S ◁ (μ' T U).hom) ≫ (μ' S (T.sum U)).hom
    have hB := hZ.associativity _ _ _ N hN
    refine ((congrArg₂ (fun a b => (a ▷ obj' U) ≫ b) k₂
      (congrArg₂ (fun a b => a ≫ b) k₃ k₁)).trans ?_).trans (congrArg₂
        (fun a b => (α_ (obj' S) (obj' T) (obj' U)).hom ≫ (obj' S ◁ a) ≫ b) k₄ k₅).symm
    exact conj_assoc eS eT eU eST eTU e₁ e₂ hB
  case left_unitality =>
    intro S M hM
    obtain ⟨s, hl⟩ := hlev _ (S.finite_marks.image MarkedPoint.colour)
    have lS := hl.isLifted_liftSurface (S := S) subset_rfl
    have aS := hl.marks_liftSurface S
    have l0 := isLifted_empty (G := G) s (MarkedPoint.colour '' S.marks)
    have a₁ := marks_sum_surfaceWith G (S := DecoratedSurface.empty) (T := liftSurface s S)
      (marks_empty G) aS
    obtain ⟨eS, iS⟩ := lifts hl lS aS
    obtain ⟨e₁, i₁⟩ := lifts hl (l0.sum lS) a₁
    obtain ⟨N, -, hN⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.emptySum (liftSurface s S))
    have hNM := hc.cylinder_congr (SurfaceIso.emptySum S) _ M
      (isMappingCylinder hG hN (hA := a₁) (hB := aS)) hM
    have k₁ := cmap hl (l0.sum lS) lS _ _ i₁ iS hNM
    have k₂ := cμ hl l0 lS (marks_empty G) aS he₀ iS i₁
    show (λ_ (obj' S)).hom = (ε'.hom ▷ obj' S) ≫ (μ' _ S).hom ≫ map' _ _ M
    have hB := hZ.left_unitality _ N hN
    refine Eq.trans ?_
      (congrArg₂ (fun a b => (ε'.hom ▷ obj' S) ≫ a ≫ b) k₂ k₁).symm
    exact conj_left_unit e₀ eS e₁ hB
  case right_unitality =>
    intro S M hM
    obtain ⟨s, hl⟩ := hlev _ (S.finite_marks.image MarkedPoint.colour)
    have lS := hl.isLifted_liftSurface (S := S) subset_rfl
    have aS := hl.marks_liftSurface S
    have l0 := isLifted_empty (G := G) s (MarkedPoint.colour '' S.marks)
    have a₁ := marks_sum_surfaceWith G (S := liftSurface s S) (T := DecoratedSurface.empty) aS
      (marks_empty G)
    obtain ⟨eS, iS⟩ := lifts hl lS aS
    obtain ⟨e₁, i₁⟩ := lifts hl (lS.sum l0) a₁
    obtain ⟨N, -, hN⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.sumEmpty (liftSurface s S))
    have hNM := hc.cylinder_congr (SurfaceIso.sumEmpty S) _ M
      (isMappingCylinder hG hN (hA := a₁) (hB := aS)) hM
    have k₁ := cmap hl (lS.sum l0) lS _ _ i₁ iS hNM
    have k₂ := cμ hl lS l0 aS (marks_empty G) iS he₀ i₁
    show (ρ_ (obj' S)).hom = (obj' S ◁ ε'.hom) ≫ (μ' S _).hom ≫ map' _ _ M
    have hB := hZ.right_unitality _ N hN
    refine Eq.trans ?_
      (congrArg₂ (fun a b => (obj' S ◁ ε'.hom) ≫ a ≫ b) k₂ k₁).symm
    exact conj_right_unit e₀ eS e₁ hB
  case braided =>
    intro S T M hM
    obtain ⟨s, hl⟩ := hlev (MarkedPoint.colour '' S.marks ∪ MarkedPoint.colour '' T.marks)
      ((S.finite_marks.image _).union (T.finite_marks.image _))
    have lS := hl.isLifted_liftSurface (S := S) subset_union_left
    have lT := hl.isLifted_liftSurface (S := T) subset_union_right
    have aS := hl.marks_liftSurface S
    have aT := hl.marks_liftSurface T
    have a₁ := marks_sum_surfaceWith G (S := liftSurface s S) (T := liftSurface s T) aS aT
    have a₂ := marks_sum_surfaceWith G (S := liftSurface s T) (T := liftSurface s S) aT aS
    obtain ⟨eS, iS⟩ := lifts hl lS aS
    obtain ⟨eT, iT⟩ := lifts hl lT aT
    obtain ⟨e₁, i₁⟩ := lifts hl (lS.sum lT) a₁
    obtain ⟨e₂, i₂⟩ := lifts hl (lT.sum lS) a₂
    obtain ⟨N, -, hN⟩ := DecoratedCobordism.exists_isMappingCylinder
      (SurfaceIso.sumComm (liftSurface s S) (liftSurface s T))
    have hNM := hc.cylinder_congr (SurfaceIso.sumComm S T) _ M
      (isMappingCylinder hG hN (hA := a₁)
        (hB := a₂)) hM
    have k₁ := cmap hl (lS.sum lT) (lT.sum lS) _ _ i₁ i₂ hNM
    have k₂ := cμ hl lS lT aS aT iS iT i₁
    have k₃ := cμ hl lT lS aT aS iT iS i₂
    show (μ' S T).hom ≫ map' _ _ M = (β_ (obj' S) (obj' T)).hom ≫ (μ' T S).hom
    have hB := hZ.braided _ _ N hN
    refine (congrArg₂ (fun a b => a ≫ b) k₂ k₁).trans
      (Eq.trans ?_ (congrArg (fun a => (β_ (obj' S) (obj' T)).hom ≫ a) k₃).symm)
    exact conj_braided eS eT e₁ e₂ hB

end DefectTQFT.RT.Recolour

end
