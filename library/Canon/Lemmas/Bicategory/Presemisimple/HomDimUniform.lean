/-
The dimension of the categories of 1-morphisms is uniform within a component.
-/
import Canon.Lemmas.Bicategory.Biadjunction.Loop
import Canon.Lemmas.Bicategory.Presemisimple.EndSimple
import Canon.Lemmas.Bicategory.Presemisimple.TraceDecomposition
import Canon.Lemmas.CategoryTheory.Bicategory.SameComponent
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm

/-!
# The dimension of the categories of 1-morphisms is uniform within a component

In a finite presemisimple 2-category over an algebraically closed field every simple 1-morphism
between simple objects has a two-sided adjoint and its two loops are non-zero scalars, whose
product is its squared norm.  For a simple `h : A ⟶ B` and a simple object `C`, decomposing the
composites `h ≫ w` and `h* ≫ f` of `h` and its adjoint with the simple 1-morphisms out of `B` and
out of `A` and comparing the loops gives
`dim Hom(B, C) = dim Hom(A, C)`: the rotation of 2-morphisms by a full turn, which appears on the
multiplicity spaces of the two decompositions, commutes with the adjunction isomorphism between
them, so has the same trace on both.  Hence the categories of 1-morphisms between the simple
objects of one component all have one dimension, and so the summand of a component in the
dimension of the 2-category does not depend on the simple object chosen in it.  (Douglas and
Reutter, Proposition 1.2.27.)

## Main results

* `CategoryTheory.Bicategory.IsFinitePresemisimple.exists_biadjunction`: two-sided adjoints.
* `CategoryTheory.Bicategory.IsFinitePresemisimple.endScalar_sourceLoop_ne_zero`: loops are not
  zero.
* `CategoryTheory.Bicategory.IsFinitePresemisimple.homDim_eq_of_sameComponent`: uniformity.
* `CategoryTheory.Bicategory.IsFinitePresemisimple.componentDim_mk`: the dimension of a component
  is that of the endomorphisms of any of its simple objects.
-/

universe w' w v u u₁

namespace CategoryTheory.Bicategory

open Limits

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
  {k : Type w'} [Field k] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]

section Linear

variable {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ a}

variable (k) in
include k in
/-- Taking conjugates is additive. -/
theorem conjugateEquiv_map_add (adj₁ : f ⊣ g) (adj₂ : f' ⊣ g') (α β : f' ⟶ f) :
    conjugateEquiv adj₁ adj₂ (α + β) =
      conjugateEquiv adj₁ adj₂ α + conjugateEquiv adj₁ adj₂ β := by
  simp only [conjugateEquiv_apply', LocallyLinear.add_whiskerRight (k := k),
    LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Preadditive.comp_add]

/-- Taking conjugates commutes with scalars. -/
theorem conjugateEquiv_map_smul (adj₁ : f ⊣ g) (adj₂ : f' ⊣ g') (r : k) (α : f' ⟶ f) :
    conjugateEquiv adj₁ adj₂ (r • α) = r • conjugateEquiv adj₁ adj₂ α := by
  simp only [conjugateEquiv_apply', LocallyLinear.smul_whiskerRight,
    LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

variable (k) in
/-- The rotation by a full turn as a linear map. -/
def Biadjunction.rotateLinear (β : Biadjunction f g) (γ : Biadjunction f' g') :
    (f ⟶ f') →ₗ[k] (f ⟶ f') where
  toFun := Biadjunction.rotate β γ
  map_add' φ ψ := by
    simp only [Biadjunction.rotate_apply, conjugateEquiv_map_add k]
  map_smul' r φ := by
    simp only [Biadjunction.rotate_apply, conjugateEquiv_map_smul, RingHom.id_apply]

variable (k) in
/-- The bijection `(w ⟶ g ≫ y) ≃ (f ≫ w ⟶ y)` of an adjunction `g ⊣ f`, backwards, as a linear
equivalence. -/
def Adjunction.homEquivLinear (adj : g ⊣ f) (w : b ⟶ c) (y : a ⟶ c) :
    (f ≫ w ⟶ y) ≃ₗ[k] (w ⟶ g ≫ y) :=
  { adj.homEquiv₁.symm with
    map_add' := fun φ ψ => by
      simp [Adjunction.homEquiv₁_symm_apply, LocallyLinear.whiskerLeft_add (k := k)]
    map_smul' := fun r φ => by
      simp [Adjunction.homEquiv₁_symm_apply, LocallyLinear.whiskerLeft_smul] }

end Linear

namespace IsFinitePresemisimple

variable [hC : IsFinitePresemisimple k C] [IsAlgClosed k] {A B D : C}

omit [IsAlgClosed k] in
include hC in
/-- The categories of 1-morphisms are semisimple. -/
theorem isPresemisimple_hom (a b : C) : IsPresemisimple (a ⟶ b) :=
  (hC.isFiniteSemisimple a b).1.toIsPresemisimple

include hC in
/-- Every 2-endomorphism of a simple 1-morphism is a scalar. -/
theorem exists_eq_smul_id (f : A ⟶ B) [Simple f] (φ : f ⟶ f) : ∃ c : k, φ = c • 𝟙 f := by
  have := isPresemisimple_hom (k := k) A B
  have : Module.Finite k (End f) := (hC.isFiniteSemisimple A B).2.1 f f
  obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k f).2 φ
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

include hC in
/-- Every 2-endomorphism of the identity of a simple object is a scalar. -/
theorem exists_eq_smul_id_id (hA : IsSimple A) (φ : 𝟙 A ⟶ 𝟙 A) :
    ∃ c : k, φ = c • 𝟙 (𝟙 A) :=
  have := hC.presemisimple.simple_id_of_isSimple hA
  exists_eq_smul_id _ φ

include hC in
/-- A simple 1-morphism between simple objects has a two-sided adjoint: it is isomorphic to the
right adjoint of its right adjoint. -/
theorem exists_biadjunction (hA : IsSimple A) (f : A ⟶ B) [Simple f] :
    ∃ g : B ⟶ A, Nonempty (Biadjunction f g) := by
  have := hC.presemisimple.isLocallySemisimple
  have := isPresemisimple_hom (k := k) A A
  have := isPresemisimple_hom (k := k) A B
  have := hC.presemisimple.simple_id_of_isSimple hA
  obtain ⟨⟨g, adj⟩⟩ := (hC.presemisimple.isLeftAdjoint f).nonempty
  obtain ⟨⟨h, adj'⟩⟩ := (hC.presemisimple.isLeftAdjoint g).nonempty
  have hf : ¬IsZero f := fun hz => id_nonzero f (hz.eq_of_src _ _)
  obtain ⟨S, hS, p, hp⟩ := IsPresemisimple.exists_comp_simple_ne_zero (adj.unit_ne_zero hf)
  have := IsPresemisimple.isIso_of_simple hp
  let y : f ≫ g ⟶ 𝟙 A := p ≫ inv (adj.unit ≫ p)
  have hy : adj.unit ≫ y = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  let φ : f ⟶ h := adj'.homEquiv₂ y ≫ (λ_ h).hom
  have hφ : φ ≠ 0 := by
    intro h0
    refine id_nonzero (𝟙 A) ?_
    have h1 : adj'.homEquiv₂ y = 0 := (cancel_mono (λ_ h).hom).1 (h0.trans zero_comp.symm)
    have h2 : y = adj'.homEquiv₂.symm 0 := by rw [← h1, Equiv.symm_apply_apply]
    rw [← hy, h2, Adjunction.homEquiv₂_symm_apply, IsLocallyAdditive.zero_whiskerRight,
      zero_comp, comp_zero]
  obtain ⟨T, hT, q, hq⟩ := IsPresemisimple.exists_comp_simple_ne_zero hφ
  have := IsPresemisimple.isIso_of_simple hq
  let ψ : h ⟶ f := q ≫ inv (φ ≫ q)
  have hψ : φ ≫ ψ = 𝟙 f := by rw [← Category.assoc, IsIso.hom_inv_id]
  obtain ⟨c, hc⟩ : ∃ c : k, ψ ≫ φ = c • 𝟙 h := by
    obtain ⟨d, hd⟩ := exists_eq_smul_id (k := k) f
      ((conjugateEquiv adj adj).symm ((conjugateEquiv adj' adj').symm (ψ ≫ φ)))
    refine ⟨d, ?_⟩
    have := congrArg (fun x => conjugateEquiv adj' adj' (conjugateEquiv adj adj x)) hd
    simpa [conjugateEquiv_map_smul] using this
  have hc1 : c = 1 := by
    have h1 : φ = c • φ := calc
      φ = (φ ≫ ψ) ≫ φ := by rw [hψ, Category.id_comp]
      _ = c • φ := by rw [Category.assoc, hc, Linear.comp_smul, Category.comp_id]
    exact (smul_left_injective k hφ ((one_smul k φ).trans h1)).symm
  rw [hc1, one_smul] at hc
  exact ⟨g, ⟨⟨⟨adj'.unit ≫ g ◁ ψ, φ ▷ g ≫ adj'.counit, by
    calc
      _ = 𝟙 _ ⊗≫ adj'.unit ▷ g ⊗≫ g ◁ (ψ ≫ φ) ▷ g ⊗≫ g ◁ adj'.counit ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ leftZigzag adj'.unit adj'.counit ⊗≫ 𝟙 _ := by
        rw [hc]
        dsimp only [leftZigzag]
        bicategory
      _ = _ := by
        rw [adj'.left_triangle]
        bicategory, by
    calc
      _ = 𝟙 _ ⊗≫ f ◁ adj'.unit ⊗≫ (f ◁ g ◁ ψ ≫ φ ▷ (g ≫ f)) ⊗≫ adj'.counit ▷ f ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ (f ◁ adj'.unit ≫ φ ▷ (g ≫ h)) ⊗≫
            ((h ≫ g) ◁ ψ ≫ adj'.counit ▷ f) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ φ ▷ 𝟙 B ⊗≫ rightZigzag adj'.unit adj'.counit ⊗≫ 𝟙 A ◁ ψ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
        dsimp only [rightZigzag]
        bicategory
      _ = (ρ_ f).hom ≫ (φ ≫ ψ) ≫ (λ_ f).inv := by
        rw [adj'.right_triangle]
        bicategory
      _ = _ := by
        rw [hψ, Category.id_comp]⟩, adj⟩⟩⟩

include hC in
/-- The loop on the source of a simple 1-morphism out of a simple object is not zero. -/
theorem sourceLoop_ne_zero (hA : IsSimple A) {f : A ⟶ B} {g : B ⟶ A} [Simple f]
    (β : Biadjunction f g) : β.sourceLoop ≠ 0 := by
  have := hC.presemisimple.isLocallySemisimple
  have := isPresemisimple_hom (k := k) A A
  have := hC.presemisimple.simple_id_of_isSimple hA
  have hf : ¬IsZero f := fun hz => id_nonzero f (hz.eq_of_src _ _)
  obtain ⟨S, hS, p, hp⟩ :=
    IsPresemisimple.exists_comp_simple_ne_zero (β.rightAdj.unit_ne_zero hf)
  have := IsPresemisimple.isIso_of_simple hp
  let y : f ≫ g ⟶ 𝟙 A := p ≫ inv (β.rightAdj.unit ≫ p)
  have hy : β.rightAdj.unit ≫ y = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  let e := β.leftAdj.homEquiv₂ (g := f) (h := 𝟙 A)
  have hsmul : ∀ (c : k) z, e (c • z) = c • e z := fun c z => by
    simp [e, Adjunction.homEquiv₂_apply, LocallyLinear.smul_whiskerRight, Linear.comp_smul]
  obtain ⟨s, hs⟩ := exists_eq_smul_id (k := k) f (e y ≫ (λ_ f).hom)
  obtain ⟨t, ht⟩ := exists_eq_smul_id (k := k) f (e β.leftAdj.counit ≫ (λ_ f).hom)
  have he0 : e 0 = 0 := by rw [← zero_smul k (0 : f ≫ g ⟶ 𝟙 A), hsmul, zero_smul]
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, ← zero_comp, cancel_mono, ← he0] at ht
    exact β.leftAdj.counit_ne_zero (β.rightAdj.not_isZero_right hf) (e.injective ht)
  have hline : y = (s / t) • β.leftAdj.counit := e.injective <| by
    rw [hsmul, ← cancel_mono (λ_ f).hom, Linear.smul_comp, hs, ht, smul_smul,
      div_mul_cancel₀ s ht0]
  intro h0
  refine id_nonzero (𝟙 A) ?_
  rw [← hy, hline, Linear.comp_smul]
  exact (congrArg _ h0).trans (smul_zero _)

include hC in
/-- The scalar of an endomorphism of the identity of a simple object. -/
theorem endScalar_smul_eq (hA : IsSimple A) (φ : 𝟙 A ⟶ 𝟙 A) :
    endScalar k φ • 𝟙 (𝟙 A) = φ := by
  have := hC.presemisimple.simple_id_of_isSimple hA
  obtain ⟨c, rfl⟩ := exists_eq_smul_id_id (k := k) hA φ
  rw [endScalar_smul_id k (id_nonzero (𝟙 A))]

include hC in
/-- The scalar of the loop on the source of a simple 1-morphism out of a simple object is not
zero. -/
theorem endScalar_sourceLoop_ne_zero (hA : IsSimple A) {f : A ⟶ B} {g : B ⟶ A} [Simple f]
    (β : Biadjunction f g) : endScalar k β.sourceLoop ≠ 0 := fun h0 =>
  sourceLoop_ne_zero (k := k) hA β (by rw [← endScalar_smul_eq (k := k) hA β.sourceLoop, h0,
    zero_smul])

include hC in
/-- The squared norm of a simple 1-morphism is the product of the scalars of its loops. -/
theorem squaredNorm_eq_loops {f : A ⟶ B} {g : B ⟶ A} [Simple f] (β : Biadjunction f g) :
    squaredNorm k f = endScalar k β.sourceLoop * endScalar k β.targetLoop := by
  rw [squaredNorm_eq_squaredNormWith k (fun p _ _ t η => LocallyLinear.whiskerLeft_smul p t η)
    (fun t η r => LocallyLinear.smul_whiskerRight t η r) β.rightAdj β.leftAdj (Iso.refl f)
    (exists_eq_smul_id f)]
  simp [squaredNormWith, Biadjunction.sourceLoop, Biadjunction.targetLoop]

include hC in
/-- The loop on the source of a composite is the product of the loops on the sources. -/
theorem endScalar_sourceLoop_comp (hB : IsSimple B) {f : A ⟶ B} {g : B ⟶ A}
    {f' : B ⟶ D} {g' : D ⟶ B} (β : Biadjunction f g) (γ : Biadjunction f' g') :
    endScalar k (β.comp γ).sourceLoop =
      endScalar k γ.sourceLoop * endScalar k β.sourceLoop := by
  rw [β.sourceLoop_comp, ← endScalar_smul_eq (k := k) hB γ.sourceLoop]
  simp only [LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    LocallyLinear.whiskerLeft_smul, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    whiskerLeft_id]
  rw [endScalar_smul]
  have := hC.presemisimple.simple_id_of_isSimple hB
  rw [endScalar_smul_id k (id_nonzero (𝟙 B))]
  rfl

include hC in
/-- The loop on the target of a composite is the product of the loops on the targets. -/
theorem endScalar_targetLoop_comp (hB : IsSimple B) {f : A ⟶ B} {g : B ⟶ A}
    {f' : B ⟶ D} {g' : D ⟶ B} (β : Biadjunction f g) (γ : Biadjunction f' g') :
    endScalar k (β.comp γ).targetLoop =
      endScalar k β.targetLoop * endScalar k γ.targetLoop := by
  rw [β.targetLoop_comp, ← endScalar_smul_eq (k := k) hB β.targetLoop]
  simp only [LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    LocallyLinear.whiskerLeft_smul, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    whiskerLeft_id]
  rw [endScalar_smul]
  have := hC.presemisimple.simple_id_of_isSimple hB
  rw [endScalar_smul_id k (id_nonzero (𝟙 B))]
  rfl

section Family

variable {ι : Type u₁} {s : ι → (A ⟶ B)} {t : ι → (B ⟶ A)} (hs : ∀ i, Simple (s i))
  (hinj : ∀ i l, Nonempty (s i ≅ s l) → i = l)
  (hsurj : ∀ g : A ⟶ B, Simple g → ∃ i, Nonempty (g ≅ s i))
  (γ : ∀ i, Biadjunction (s i) (t i))

include hC hs hinj hsurj in
/-- The loop on the source of a 1-morphism `u` is the sum over the simple 1-morphisms of the
trace of the rotation on their multiplicity space times their loops. -/
theorem endScalar_sourceLoop_eq_sum [Fintype ι] (hA : IsSimple A) {u : A ⟶ B} {u' : B ⟶ A}
    (β : Biadjunction u u') :
    endScalar k β.sourceLoop = ∑ i, LinearMap.trace k _ (Biadjunction.rotateLinear k β (γ i)) *
      endScalar k (γ i).sourceLoop := by
  classical
  have := hC.presemisimple.isLocallySemisimple
  have := isPresemisimple_hom (k := k) A B
  have := hC.presemisimple.simple_id_of_isSimple hA
  obtain ⟨D⟩ := SimpleDecomposition.nonempty hsurj u
  have hsc : ∀ i (φ : s i ⟶ s i), ∃ c : k, φ = c • 𝟙 (s i) := fun i φ =>
    have := hs i
    exists_eq_smul_id (s i) φ
  choose d hd using fun j =>
    hsc (D.kind j) (D.incl j ≫ Biadjunction.rotate β (γ (D.kind j)) (D.π j))
  have htr : ∀ i, LinearMap.trace k _ (Biadjunction.rotateLinear k β (γ i)) =
      ∑ j ∈ Finset.univ.filter (fun j => D.kind j = i), d j := fun i => by
    have := hs i
    refine smul_left_injective k (id_nonzero (s i)) ?_
    change _ • 𝟙 (s i) = _ • 𝟙 (s i)
    rw [D.trace_smul_eq_sum_hom_to hs hinj hsc (fun i => Biadjunction.rotateLinear k β (γ i)) i,
      Finset.sum_subtype _ (p := fun j => D.kind j = i) (by simp), Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨l, rfl⟩ := j
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hd l
  have hloop : β.sourceLoop = ∑ j, d j • (γ (D.kind j)).sourceLoop := calc
    β.sourceLoop = β.rightAdj.unit ≫ (𝟙 u) ▷ u' ≫ β.leftAdj.counit := by
      simp [Biadjunction.sourceLoop]
    _ = ∑ j, β.rightAdj.unit ≫ (D.π j ≫ D.incl j) ▷ u' ≫ β.leftAdj.counit := by
      rw [← D.total]
      have hsum : (∑ j, D.π j ≫ D.incl j) ▷ u' = ∑ j, (D.π j ≫ D.incl j) ▷ u' :=
        map_sum (AddMonoidHom.mk' (fun x : u ⟶ u => x ▷ u')
          (fun x y => LocallyLinear.add_whiskerRight (k := k) x y u')) _ _
      rw [hsum, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rw [Biadjunction.sourceLoop_slide β (γ (D.kind j)), hd]
      simp [Biadjunction.sourceLoop, LocallyLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul]
  refine smul_left_injective k (id_nonzero (𝟙 A)) ?_
  change _ • 𝟙 (𝟙 A) = _ • 𝟙 (𝟙 A)
  rw [endScalar_smul_eq hA, Finset.sum_smul, hloop,
    ← Finset.sum_fiberwise_of_maps_to (g := D.kind) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, endScalar_smul_eq hA, htr, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]

include hC hs hinj hsurj in
/-- The loop on the target of a 1-morphism `u` is the sum over the simple 1-morphisms of the
trace of the rotation on their multiplicity space times their loops. -/
theorem endScalar_targetLoop_eq_sum [Fintype ι] (hB : IsSimple B) {u : A ⟶ B} {u' : B ⟶ A}
    (β : Biadjunction u u') :
    endScalar k β.targetLoop = ∑ i, LinearMap.trace k _ (Biadjunction.rotateLinear k (γ i) β) *
      endScalar k (γ i).targetLoop := by
  classical
  have := hC.presemisimple.isLocallySemisimple
  have := isPresemisimple_hom (k := k) A B
  have := hC.presemisimple.simple_id_of_isSimple hB
  obtain ⟨D⟩ := SimpleDecomposition.nonempty hsurj u
  have hsc : ∀ i (φ : s i ⟶ s i), ∃ c : k, φ = c • 𝟙 (s i) := fun i φ =>
    have := hs i
    exists_eq_smul_id (s i) φ
  choose d hd using fun j =>
    hsc (D.kind j) (Biadjunction.rotate (γ (D.kind j)) β (D.incl j) ≫ D.π j)
  have htr : ∀ i, LinearMap.trace k _ (Biadjunction.rotateLinear k (γ i) β) =
      ∑ j ∈ Finset.univ.filter (fun j => D.kind j = i), d j := fun i => by
    have := hs i
    refine smul_left_injective k (id_nonzero (s i)) ?_
    change _ • 𝟙 (s i) = _ • 𝟙 (s i)
    rw [D.trace_smul_eq_sum_hom_from hs hinj hsc
      (fun i => Biadjunction.rotateLinear k (γ i) β) i,
      Finset.sum_subtype _ (p := fun j => D.kind j = i) (by simp), Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨l, rfl⟩ := j
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hd l
  have hloop : β.targetLoop = ∑ j, d j • (γ (D.kind j)).targetLoop := calc
    β.targetLoop = β.leftAdj.unit ≫ u' ◁ 𝟙 u ≫ β.rightAdj.counit := by
      simp [Biadjunction.targetLoop]
    _ = ∑ j, β.leftAdj.unit ≫ u' ◁ (D.π j ≫ D.incl j) ≫ β.rightAdj.counit := by
      rw [← D.total]
      have hsum : u' ◁ (∑ j, D.π j ≫ D.incl j) = ∑ j, u' ◁ (D.π j ≫ D.incl j) :=
        map_sum (AddMonoidHom.mk' (fun x : u ⟶ u => u' ◁ x)
          (fun x y => LocallyLinear.whiskerLeft_add (k := k) u' x y)) _ _
      rw [hsum, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rw [Biadjunction.targetLoop_slide β (γ (D.kind j)), hd]
      simp [Biadjunction.targetLoop, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul]
  refine smul_left_injective k (id_nonzero (𝟙 B)) ?_
  change _ • 𝟙 (𝟙 B) = _ • 𝟙 (𝟙 B)
  rw [endScalar_smul_eq hB, Finset.sum_smul, hloop,
    ← Finset.sum_fiberwise_of_maps_to (g := D.kind) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, endScalar_smul_eq hB, htr, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]

end Family

/-- The representatives of the classes of simple 1-morphisms from `A` to `B`. -/
abbrev SimpleHom (A B : C) : Type v :=
  {x : Quotient (isIsomorphicSetoid (A ⟶ B)) // Simple x.out}

include hC in
/-- The dimension of a category of 1-morphisms as a sum over the classes of simple objects, for
a choice of two-sided adjoints. -/
theorem homDim_eq_sum_loops [Fintype (SimpleHom A B)] {t : SimpleHom A B → (B ⟶ A)}
    (γ : ∀ x, Biadjunction x.1.out (t x)) :
    homDim k A B = ∑ x, endScalar k (γ x).sourceLoop * endScalar k (γ x).targetLoop := by
  rw [homDim_eq_sum k (fun p _ _ t η => LocallyLinear.whiskerLeft_smul p t η)
    (fun t η r => LocallyLinear.smul_whiskerRight t η r)
    (fun x : SimpleHom A B => x.1.out) (fun x => x.2)
    (fun x y h => Subtype.ext (Quotient.out_equiv_out.1 h))
    (fun g hg => by
      obtain ⟨e⟩ : Nonempty ((⟦g⟧ : Quotient (isIsomorphicSetoid (A ⟶ B))).out ≅ g) :=
        Quotient.mk_out (s := isIsomorphicSetoid (A ⟶ B)) g
      exact ⟨⟨⟦g⟧, Simple.of_iso e⟩, ⟨e.symm⟩⟩)
    (fun x φ => have := x.2; exists_eq_smul_id x.1.out φ)]
  exact Finset.sum_congr rfl fun x _ => have := x.2; squaredNorm_eq_loops (γ x)

include hC in
/-- For a simple 1-morphism `A ⟶ B` between simple objects, the categories of 1-morphisms from
`B` and from `A` to a simple object have one dimension. -/
theorem homDim_eq_of_simple (hA : IsSimple A) (hB : IsSimple B) (hD : IsSimple D) (h : A ⟶ B)
    [Simple h] : homDim k B D = homDim k A D := by
  obtain ⟨r, ⟨β⟩⟩ := exists_biadjunction (k := k) hA h
  have := (hC.isFiniteSemisimple B D).finite_simpleClasses
  have := (hC.isFiniteSemisimple A D).finite_simpleClasses
  have := Fintype.ofFinite (SimpleHom B D)
  have := Fintype.ofFinite (SimpleHom A D)
  have hW : ∀ x : SimpleHom B D, ∃ g, Nonempty (Biadjunction x.1.out g) := fun x =>
    have := x.2
    exists_biadjunction (k := k) hB x.1.out
  have hF : ∀ x : SimpleHom A D, ∃ g, Nonempty (Biadjunction x.1.out g) := fun x =>
    have := x.2
    exists_biadjunction (k := k) hA x.1.out
  choose tW γW using hW
  choose tF γF using hF
  let W := fun x => (γW x).some
  let F := fun x => (γF x).some
  have hsurjA : ∀ g : A ⟶ D, Simple g → ∃ x : SimpleHom A D, Nonempty (g ≅ x.1.out) :=
    fun g hg => by
      obtain ⟨e⟩ : Nonempty ((⟦g⟧ : Quotient (isIsomorphicSetoid (A ⟶ D))).out ≅ g) :=
        Quotient.mk_out (s := isIsomorphicSetoid (A ⟶ D)) g
      exact ⟨⟨⟦g⟧, Simple.of_iso e⟩, ⟨e.symm⟩⟩
  have hsurjB : ∀ g : B ⟶ D, Simple g → ∃ x : SimpleHom B D, Nonempty (g ≅ x.1.out) :=
    fun g hg => by
      obtain ⟨e⟩ : Nonempty ((⟦g⟧ : Quotient (isIsomorphicSetoid (B ⟶ D))).out ≅ g) :=
        Quotient.mk_out (s := isIsomorphicSetoid (B ⟶ D)) g
      exact ⟨⟨⟦g⟧, Simple.of_iso e⟩, ⟨e.symm⟩⟩
  have htr : ∀ w f, LinearMap.trace k _ (Biadjunction.rotateLinear k (β.comp (W w)) (F f)) =
      LinearMap.trace k _ (Biadjunction.rotateLinear k (W w) (β.symm.comp (F f))) := fun w f => by
    let e := Adjunction.homEquivLinear k β.leftAdj w.1.out f.1.out
    rw [← LinearMap.trace_conj' (Biadjunction.rotateLinear k (β.comp (W w)) (F f)) e]
    congr 1
    refine LinearMap.ext fun z => ?_
    obtain ⟨p, rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change β.leftAdj.homEquiv₁.symm (Biadjunction.rotate (β.comp (W w)) (F f) p) =
      Biadjunction.rotate (W w) (β.symm.comp (F f)) (β.leftAdj.homEquiv₁.symm p)
    rw [Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₁_symm_apply,
      Biadjunction.rotate_comp (W w) ((Biadjunction.id B).comp (W w)) (β.symm.comp (F f)),
      Biadjunction.rotate_comp ((Biadjunction.id B).comp (W w)) ((β.symm.comp β).comp (W w))
        (β.symm.comp (F f)),
      Biadjunction.rotate_comp ((β.symm.comp β).comp (W w)) (β.symm.comp (β.comp (W w)))
        (β.symm.comp (F f)),
      Biadjunction.rotate_leftUnitor_inv, Biadjunction.rotate_whiskerRight,
      Biadjunction.rotate_cup, Biadjunction.rotate_associator, Biadjunction.rotate_whiskerLeft]
  refine mul_left_cancel₀ (endScalar_sourceLoop_ne_zero (k := k) hA β) ?_
  rw [homDim_eq_sum_loops W, homDim_eq_sum_loops F, Finset.mul_sum, Finset.mul_sum]
  calc ∑ w, endScalar k β.sourceLoop *
        (endScalar k (W w).sourceLoop * endScalar k (W w).targetLoop)
      = ∑ w, endScalar k (β.comp (W w)).sourceLoop * endScalar k (W w).targetLoop :=
        Finset.sum_congr rfl fun w _ => by
          rw [endScalar_sourceLoop_comp hB β (W w)]
          ring
    _ = ∑ w, ∑ f, (LinearMap.trace k _ (Biadjunction.rotateLinear k (W w) (β.symm.comp (F f))) *
          endScalar k (W w).targetLoop) * endScalar k (F f).sourceLoop :=
        Finset.sum_congr rfl fun w _ => by
          rw [endScalar_sourceLoop_eq_sum (fun x => x.2)
            (fun x y h => Subtype.ext (Quotient.out_equiv_out.1 h)) hsurjA F hA (β.comp (W w)),
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => by rw [htr]; ring
    _ = ∑ f, endScalar k (β.symm.comp (F f)).targetLoop * endScalar k (F f).sourceLoop := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [endScalar_targetLoop_eq_sum (fun x => x.2)
          (fun x y h => Subtype.ext (Quotient.out_equiv_out.1 h)) hsurjB W hD (β.symm.comp (F f)),
          Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun f _ => by
        rw [endScalar_targetLoop_comp hA β.symm (F f), Biadjunction.targetLoop_symm]
        ring

include hC in
/-- The adjoint of a simple 1-morphism in a biadjoint pair is simple. -/
theorem simple_of_biadjunction {f : A ⟶ B} {g : B ⟶ A} [Simple f] (δ : Biadjunction f g) :
    Simple g := by
  have := hC.presemisimple.isLocallySemisimple
  have := isPresemisimple_hom (k := k) B A
  have := isPresemisimple_hom (k := k) A B
  have hne : 𝟙 g ≠ 0 := fun h0 => δ.rightAdj.not_isZero_right
    (fun hz => id_nonzero f (hz.eq_of_src _ _)) ((IsZero.iff_id_eq_zero g).2 h0)
  obtain ⟨S, hS, p, hp⟩ := IsPresemisimple.exists_comp_simple_ne_zero hne
  rw [Category.id_comp] at hp
  obtain ⟨T, hT, ι, hι⟩ := IsPresemisimple.exists_simple_comp_ne_zero hp
  have := IsPresemisimple.isIso_of_simple hι
  let q : S ⟶ g := inv (ι ≫ p) ≫ ι
  have hq : q ≫ p = 𝟙 S := by rw [Category.assoc, IsIso.inv_hom_id]
  obtain ⟨c, hc⟩ : ∃ c : k, p ≫ q = c • 𝟙 g := by
    obtain ⟨d, hd⟩ := exists_eq_smul_id (k := k) f
      ((conjugateEquiv δ.rightAdj δ.rightAdj).symm (p ≫ q))
    refine ⟨d, ?_⟩
    have := congrArg (conjugateEquiv δ.rightAdj δ.rightAdj) hd
    simpa [conjugateEquiv_map_smul] using this
  have hc1 : c = 1 := by
    have h1 : p = c • p := calc
      p = p ≫ q ≫ p := by rw [hq, Category.comp_id]
      _ = c • p := by rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp]
    exact (smul_left_injective k hp ((one_smul k p).trans h1)).symm
  rw [hc1, one_smul] at hc
  exact Simple.of_iso (⟨p, q, hc, hq⟩ : g ≅ S)

include hC in
/-- The categories of 1-morphisms in the two directions between two simple objects have one
dimension: the two-sided adjoints exchange their simple objects and the two loops of each. -/
theorem homDim_comm (hA : IsSimple A) (hB : IsSimple B) : homDim k A B = homDim k B A := by
  have := (hC.isFiniteSemisimple A B).finite_simpleClasses
  have := Fintype.ofFinite (SimpleHom A B)
  have hW : ∀ x : SimpleHom A B, ∃ g, Nonempty (Biadjunction x.1.out g) := fun x =>
    have := x.2
    exists_biadjunction (k := k) hA x.1.out
  choose t γ using hW
  let W := fun x => (γ x).some
  have := hC.presemisimple.isLocallySemisimple
  have := isPresemisimple_hom (k := k) B A
  have := isPresemisimple_hom (k := k) A B
  rw [homDim_eq_sum_loops W,
    homDim_eq_sum k (fun p _ _ t η => LocallyLinear.whiskerLeft_smul p t η)
      (fun t η r => LocallyLinear.smul_whiskerRight t η r) t
      (fun x => have := x.2; simple_of_biadjunction (k := k) (W x))
      (fun x y ⟨e⟩ => Subtype.ext (Quotient.out_equiv_out.1
        ⟨((conjugateIsoEquiv (W x).rightAdj (W y).rightAdj).symm e).symm⟩))
      (fun g hg => by
        obtain ⟨g', ⟨δ⟩⟩ := exists_biadjunction (k := k) hB g
        have := simple_of_biadjunction (k := k) δ
        obtain ⟨e⟩ : Nonempty ((⟦g'⟧ : Quotient (isIsomorphicSetoid (A ⟶ B))).out ≅ g') :=
          Quotient.mk_out (s := isIsomorphicSetoid (A ⟶ B)) g'
        let x : SimpleHom A B := ⟨⟦g'⟧, Simple.of_iso e⟩
        exact ⟨x, ⟨conjugateIsoEquiv δ.leftAdj (W x).rightAdj e⟩⟩)
      (fun x φ => by
        have := x.2
        have := simple_of_biadjunction (k := k) (W x)
        exact exists_eq_smul_id (t x) φ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := x.2
  have := simple_of_biadjunction (k := k) (W x)
  rw [squaredNorm_eq_loops (W x).symm, Biadjunction.sourceLoop_symm, Biadjunction.targetLoop_symm]
  exact mul_comm _ _

include hC in
/-- The dimension of the categories of 1-morphisms is uniform within a component: for simple
objects `X`, `Y` and `Z` of one component, `dim Hom(Y, Z) = dim Hom(X, X)`. -/
theorem homDim_eq_of_sameComponent {X Y Z : {X : C // IsSimple X}} (hXY : SameComponent X Y)
    (hXZ : SameComponent X Z) : homDim k Y.1 Z.1 = homDim k X.1 X.1 := by
  have key : ∀ {X Y : {X : C // IsSimple X}}, SameComponent X Y →
      ∀ W : {X : C // IsSimple X}, homDim k Y.1 W.1 = homDim k X.1 W.1 := by
    intro X Y hXY W
    obtain ⟨f, hf⟩ := hXY
    have := hC.presemisimple.isLocallySemisimple
    have := isPresemisimple_hom (k := k) X.1 Y.1
    obtain ⟨S, hS, ι, -⟩ := IsPresemisimple.exists_simple_comp_ne_zero
      (α := 𝟙 f) (fun h0 => hf ((IsZero.iff_id_eq_zero f).2 h0))
    exact homDim_eq_of_simple X.2 Y.2 W.2 S
  calc homDim k Y.1 Z.1 = homDim k X.1 Z.1 := key hXY Z
    _ = homDim k Z.1 X.1 := homDim_comm X.2 Z.2
    _ = homDim k X.1 X.1 := key hXZ X

include hC in
/-- The dimension of a component is the dimension of the category of endomorphisms of any simple
object in it. -/
theorem componentDim_mk (X : {X : C // IsSimple X}) :
    componentDim k (Quot.mk SameComponent X : SimpleComponents C) = homDim k X.1 X.1 :=
  componentDim_eq k fun _ hY =>
    homDim_eq_of_sameComponent ((simpleComponents_mk_eq_iff hC.presemisimple).1 hY.symm)
      ((simpleComponents_mk_eq_iff hC.presemisimple).1 hY.symm)

end IsFinitePresemisimple

end CategoryTheory.Bicategory
