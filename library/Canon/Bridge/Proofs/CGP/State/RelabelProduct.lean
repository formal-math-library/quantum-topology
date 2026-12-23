/-
The product of a monoidal functor of decorated cobordisms, read through relabellings.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.LeftUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelCalculus
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionCongr
import Canon.Other.Proofs.TQFT.NonSemisimple.MonoidalFunctor

/-!
# The product through relabellings

A monoidal functor of decorated cobordisms sends a relabelling of surfaces to the map of the
relabelled identity cylinder.  For a relabelling `J` of a union `A ⊔ B` to a surface `C` the
product takes `x` and `y` to the image of `x ⊗ y` in the space of `A ⊔ B`, read in `C` through
`J`.  It inherits naturality, associativity, the units and the parts of multidegrees.

## Main definitions

* `CGP.RelabelProduct.relabelMap`: the map of a relabelling.
* `CGP.RelabelProduct.product`: the product read through a relabelling.

## Main results

* `CGP.RelabelProduct.natural`, `associativity`, `left_unitality`, `right_unitality`;
* `CGP.RelabelProduct.bijective_lift_product`, `span_product_eq`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R S T : DecoratedSurface r}

/-- Relabellings of the outgoing surface by one diffeomorphism agree. -/
theorem isDiffeomorphic_relabel_congr (M : DecoratedCobordism R S) {L L' : Relabelling S T}
    (h : ∀ x, L.toDiffeomorph x = L'.toDiffeomorph x) :
    (M.relabel L).IsDiffeomorphic (M.relabel L') := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl,
    fun y ↦ congrArg M.bordism.outFace (L.toDiffeomorph.symm_apply_eq.2
      ((L'.toDiffeomorph.apply_symm_apply y).symm.trans (h _).symm)),
    M.graph.isCarriedBy_id, ContinuousMap.id _,
    fun _ hp ↦ (postcomp_basePoints M.bordism L').superset
      ((postcomp_basePoints M.bordism L).subset hp), fun _ ↦ rfl, ?_⟩
  exact RelativeCohomologyOne.map_map _ _ _ _ _

end Canon.DecoratedCobordism

namespace CGP.RelabelProduct

open Canon Canon.DecoratedCobordism Canon.DecoratedSurface

universe u

variable {r : ℕ} [r.AtLeastTwo] {V : Canon.DecoratedSurface r → Type u}
  [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)] [∀ S, Module.Finite ℂ (V S)]
  {part : ∀ S : Canon.DecoratedSurface r, (Fin S.numComponents → ℤ) → Submodule ℂ (V S)}
  {IsMap : ∀ S T, Canon.DecoratedCobordism S T → (V S →ₗ[ℂ] V T) → Prop}
  {μ : ∀ S T, V S ⊗[ℂ] V T →ₗ[ℂ] V (S.disjointUnion T)}
  {ε : ℂ →ₗ[ℂ] V (Canon.DecoratedSurface.empty r)}
  (hF : IsMonoidalFunctor part IsMap μ ε)

variable {S T U A B C A' B' C' : Canon.DecoratedSurface r}

/-- The map of a relabelling: that of its mapping cylinder. -/
def relabelMap (L : Relabelling S T) : V S →ₗ[ℂ] V T :=
  (hF.exists_map S T (S.identityCylinder.relabel L)).choose

/-- The map of a relabelling is the map of its cylinder. -/
theorem isMap_relabelMap (L : Relabelling S T) :
    IsMap S T (S.identityCylinder.relabel L) (relabelMap hF L) :=
  (hF.exists_map S T (S.identityCylinder.relabel L)).choose_spec

/-- The map of a relabelling is the map of every cobordism diffeomorphic to its cylinder. -/
theorem relabelMap_eq {L : Relabelling S T} {M : Canon.DecoratedCobordism S T}
    {F : V S →ₗ[ℂ] V T} (h : M.IsDiffeomorphic (S.identityCylinder.relabel L))
    (hM : IsMap S T M F) : relabelMap hF L = F :=
  (hF.map_unique _ _ _ _ _ _ h hM (isMap_relabelMap hF L)).symm

/-- Relabellings by one diffeomorphism have one map. -/
theorem relabelMap_congr {L L' : Relabelling S T}
    (h : ∀ x, L.toDiffeomorph x = L'.toDiffeomorph x) :
    relabelMap hF L = relabelMap hF L' :=
  relabelMap_eq hF (isDiffeomorphic_relabel_congr _ fun x ↦ (h x).symm) (isMap_relabelMap hF L')

/-- The map of the composite of two relabellings is the composite of their maps. -/
theorem relabelMap_trans (L : Relabelling S T) (L' : Relabelling T U) :
    relabelMap hF (L.trans L') = relabelMap hF L' ∘ₗ relabelMap hF L :=
  hF.map_comp _ _ _ _ _ _ _ _ _
    ((isComposite_relabel_identityCylinder _ L').of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDiffeomorphic_refl _) (isDiffeomorphic_relabel_relabel _ L L'))
    (isMap_relabelMap hF L) (isMap_relabelMap hF L') (isMap_relabelMap hF _)

/-- The map of a relabelling whose diffeomorphism is the identity is the identity. -/
theorem relabelMap_self {L : Relabelling S S} (h : ∀ x, L.toDiffeomorph x = x) :
    relabelMap hF L = LinearMap.id := by
  obtain ⟨F, hM⟩ := hF.exists_map S S S.identityCylinder
  rw [relabelMap_eq hF (isDiffeomorphic_relabel_of_eq _ L h).symm hM]
  exact hF.map_id S _ F (isIdentity_identityCylinder S) hM

/-- The map of a relabelling is bijective. -/
theorem bijective_relabelMap (L : Relabelling S T) : Function.Bijective (relabelMap hF L) :=
  Function.bijective_iff_has_inverse.2 ⟨relabelMap hF L.symm,
    fun x ↦ LinearMap.congr_fun ((relabelMap_trans hF L L.symm).symm.trans
      (relabelMap_self hF fun y ↦ L.toDiffeomorph.symm_apply_apply y)) x,
    fun x ↦ LinearMap.congr_fun ((relabelMap_trans hF L.symm L).symm.trans
      (relabelMap_self hF fun y ↦ L.toDiffeomorph.apply_symm_apply y)) x⟩

/-- The product commutes with the maps of relabellings of the factors. -/
theorem relabelMap_sum (L : Relabelling S T) (L' : Relabelling A B) (x : V S) (y : V A) :
    relabelMap hF (L.sum L') (μ S A (x ⊗ₜ y)) =
      μ T B (relabelMap hF L x ⊗ₜ relabelMap hF L' y) := by
  let K := (S.identityCylinder.relabel L).disjointSum (A.identityCylinder.relabel L')
  obtain ⟨H, hH⟩ := hF.exists_map _ _ K
  rw [relabelMap_eq hF ((isDiffeomorphic_disjointSum_relabel _ L _ L').trans
    ((isDisjointUnion_identityCylinder S A).isDiffeomorphic_disjointSum.symm.relabel _)) hH]
  exact LinearMap.congr_fun (hF.natural _ _ _ _ _ _ K _ _ H (isDisjointUnion_disjointSum _ _)
    (isMap_relabelMap hF L) (isMap_relabelMap hF L') hH) (x ⊗ₜ y)

/-- The product along a relabelling of a union: `x` and `y` go to the image of `x ⊗ y`, read
through the relabelling. -/
def product (J : Relabelling (A.disjointUnion B) C) : V A →ₗ[ℂ] V B →ₗ[ℂ] V C :=
  (TensorProduct.mk ℂ (V A) (V B)).compr₂ (relabelMap hF J ∘ₗ μ A B)

theorem product_apply (J : Relabelling (A.disjointUnion B) C) (x : V A) (y : V B) :
    product hF J x y = relabelMap hF J (μ A B (x ⊗ₜ y)) :=
  rfl

/-- The product is bijective on the tensor product. -/
theorem bijective_lift_product (J : Relabelling (A.disjointUnion B) C) :
    Function.Bijective (TensorProduct.lift (product hF J)) := by
  have h : TensorProduct.lift (product hF J) = relabelMap hF J ∘ₗ μ A B :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [h]
  exact (bijective_relabelMap hF _).comp (hF.bijective_product A B)

/-- The product commutes with the maps of cobordisms: those of two cobordisms and of a cobordism
which is their union up to the relabellings. -/
theorem natural {J : Relabelling (A.disjointUnion B) C}
    {J' : Relabelling (A'.disjointUnion B') C'} {M : Canon.DecoratedCobordism A A'}
    {N : Canon.DecoratedCobordism B B'} {X : Canon.DecoratedCobordism C C'}
    {K : Relabelling C (A.disjointUnion B)} {K' : Relabelling C' (A'.disjointUnion B')}
    (h : (X.relabel K').IsDiffeomorphic ((M.disjointSum N).relabelIn K))
    (hK : ∀ p, K.toDiffeomorph (J.toDiffeomorph p) = p)
    (hK' : ∀ p, J'.toDiffeomorph (K'.toDiffeomorph p) = p)
    {F : V A →ₗ[ℂ] V A'} {G : V B →ₗ[ℂ] V B'} {H : V C →ₗ[ℂ] V C'}
    (hM : IsMap A A' M F) (hN : IsMap B B' N G) (hX : IsMap C C' X H) (x : V A) (y : V B) :
    product hF J' (F x) (G y) = H (product hF J x y) := by
  obtain ⟨H₀, hH₀⟩ := hF.exists_map _ _ (M.disjointSum N)
  obtain ⟨H₁, hH₁⟩ := hF.exists_map _ _ ((M.disjointSum N).relabelIn K)
  have h₁ : H₁ = H₀ ∘ₗ relabelMap hF K :=
    hF.map_comp _ _ _ _ _ _ _ _ _
      (IsComposite.relabel_left K (isComposite_identityCylinder_left _))
      (isMap_relabelMap hF K) hH₀ hH₁
  have h₂ : H₁ = relabelMap hF K' ∘ₗ H :=
    hF.map_comp _ _ _ _ _ _ _ _ _
      ((isComposite_relabel_identityCylinder _ K').of_isDiffeomorphic
        (isDiffeomorphic_refl _) (isDiffeomorphic_refl _) h) hX (isMap_relabelMap hF _) hH₁
  have key : ∀ z, H (relabelMap hF J z) = relabelMap hF J' (H₀ z) := fun z ↦ by
    have e := LinearMap.congr_fun (h₁.symm.trans h₂) (relabelMap hF J z)
    simp only [LinearMap.comp_apply] at e
    rw [← LinearMap.comp_apply (relabelMap hF K), ← relabelMap_trans,
      relabelMap_self hF (L := J.trans K) hK, LinearMap.id_apply] at e
    rw [e, ← LinearMap.comp_apply (relabelMap hF J'), ← relabelMap_trans,
      relabelMap_self hF (L := K'.trans J') hK', LinearMap.id_apply]
  rw [product_apply, product_apply, key]
  exact congrArg (relabelMap hF J') (LinearMap.congr_fun
    (hF.natural _ _ _ _ _ _ _ _ _ H₀ (isDisjointUnion_disjointSum M N) hM hN hH₀)
    (x ⊗ₜ y)).symm

/-- A cylinder of a relabelling is a mapping cylinder of a diffeomorphism equal to it. -/
theorem isMappingCylinder_relabel (L : Relabelling S T)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : IsOrientationPreserving S.surface.orientation T.surface.orientation f)
    (h : ∀ x, f x = L.toDiffeomorph x) :
    (S.identityCylinder.relabel L).IsMappingCylinder f hf := by
  obtain rfl : f = L.toDiffeomorph := Diffeomorph.ext h
  exact (isIdentity_identityCylinder S).relabel L

/-- The product is associative: relabellings of the two bracketings differing by `K`. -/
theorem associativity {AB BC : Canon.DecoratedSurface r} {P Q : Canon.DecoratedSurface r}
    {J₁ : Relabelling (A.disjointUnion B) AB} {J₂ : Relabelling (AB.disjointUnion C) P}
    {J₃ : Relabelling (B.disjointUnion C) BC} {J₄ : Relabelling (A.disjointUnion BC) Q}
    {K : Relabelling P Q}
    (h : ∀ p, K.toDiffeomorph
        (J₂.toDiffeomorph ((J₁.sum (Relabelling.refl C)).toDiffeomorph p)) =
      J₄.toDiffeomorph (((Relabelling.refl A).sum J₃).toDiffeomorph
        ((Relabelling.sumAssoc A B C).toDiffeomorph p)))
    (x : V A) (y : V B) (z : V C) :
    relabelMap hF K (product hF J₂ (product hF J₁ x y) z) =
      product hF J₄ x (product hF J₃ y z) := by
  have h₀ : relabelMap hF (Relabelling.sumAssoc A B C)
      (μ (A.disjointUnion B) C (μ A B (x ⊗ₜ y) ⊗ₜ z)) =
        μ A (B.disjointUnion C) (x ⊗ₜ μ B C (y ⊗ₜ z)) :=
    LinearMap.congr_fun (hF.associativity A B C _ _
      ((isIdentity_identityCylinder _).relabel (Relabelling.sumAssoc A B C))
      (isMap_relabelMap hF _)) ((x ⊗ₜ y) ⊗ₜ z)
  have id₀ : ∀ {R : Canon.DecoratedSurface r} (v : V R),
      relabelMap hF (Relabelling.refl R) v = v := fun v ↦
    LinearMap.congr_fun (relabelMap_self hF fun _ ↦ rfl) v
  rw [product_apply, product_apply, product_apply, product_apply]
  conv_lhs => arg 2; arg 2; arg 2; arg 3; rw [← id₀ z]
  conv_rhs => arg 2; arg 2; arg 2; rw [← id₀ x]
  rw [← relabelMap_sum, ← relabelMap_sum, ← h₀]
  simp only [← LinearMap.comp_apply (f := relabelMap hF _) (g := relabelMap hF _),
    ← relabelMap_trans]
  exact LinearMap.congr_fun (relabelMap_congr hF h) _

/-- The product with the image of the unit on the left. -/
theorem left_unitality {E : Canon.DecoratedSurface r}
    (Z : Relabelling (Canon.DecoratedSurface.empty r) E)
    {J : Relabelling (E.disjointUnion S) C} {K : Relabelling C S}
    (h : ∀ x, K.toDiffeomorph (J.toDiffeomorph (Sum.inr x)) = x) (y : V S) :
    relabelMap hF K (product hF J (relabelMap hF Z (ε 1)) y) = y := by
  have id₀ : relabelMap hF (Relabelling.refl S) y = y :=
    LinearMap.congr_fun (relabelMap_self hF fun _ ↦ rfl) y
  rw [product_apply]
  nth_rw 1 [← id₀]
  rw [← relabelMap_sum]
  simp only [← LinearMap.comp_apply (f := relabelMap hF _) (g := relabelMap hF _),
    ← relabelMap_trans]
  have h₀ := hF.left_unitality S _ _
    (isMappingCylinder_relabel _ (isOrientationPreserving_leftUnitor S) ?_)
    (isMap_relabelMap hF (((Z.sum (Relabelling.refl S)).trans J).trans K))
  · exact (LinearMap.congr_fun h₀ ((1 : ℂ) ⊗ₜ y)).trans (by simp)
  rintro (x | x)
  · exact isEmptyElim x
  · exact (h x).symm

/-- The product with the image of the unit on the right. -/
theorem right_unitality {E : Canon.DecoratedSurface r}
    (Z : Relabelling (Canon.DecoratedSurface.empty r) E)
    {J : Relabelling (S.disjointUnion E) C} {K : Relabelling C S}
    (h : ∀ x, K.toDiffeomorph (J.toDiffeomorph (Sum.inl x)) = x) (y : V S) :
    relabelMap hF K (product hF J y (relabelMap hF Z (ε 1))) = y := by
  have id₀ : relabelMap hF (Relabelling.refl S) y = y :=
    LinearMap.congr_fun (relabelMap_self hF fun _ ↦ rfl) y
  rw [product_apply]
  nth_rw 1 [← id₀]
  rw [← relabelMap_sum]
  simp only [← LinearMap.comp_apply (f := relabelMap hF _) (g := relabelMap hF _),
    ← relabelMap_trans]
  have h₀ := hF.right_unitality S _ _
    (isMappingCylinder_relabel _ (isOrientationPreserving_rightUnitor S) ?_)
    (isMap_relabelMap hF ((((Relabelling.refl S).sum Z).trans J).trans K))
  · exact (LinearMap.congr_fun h₀ (y ⊗ₜ (1 : ℂ))).trans (by simp)
  rintro (x | x)
  · exact (h x).symm
  · exact isEmptyElim x

/-- The products of two parts of multidegrees span the part to which the relabelling takes the
part of the concatenated multidegree. -/
theorem span_product_eq {J : Relabelling (A.disjointUnion B) C} {k : Fin A.numComponents → ℤ}
    {k' : Fin B.numComponents → ℤ} {j : Fin C.numComponents → ℤ}
    (h : (part (A.disjointUnion B) (Fin.append k k')).map (relabelMap hF J) = part C j) :
    Submodule.span ℂ {z | ∃ x ∈ part A k, ∃ y ∈ part B k', product hF J x y = z} = part C j := by
  rw [← h, ← hF.map_product_part, tensorMultidegreePart, TensorProduct.range_mapIncl,
    Submodule.map₂_eq_span_image2, Submodule.map_span, Submodule.map_span]
  simp only [Fin.append_left, Fin.append_right]
  refine congrArg _ (Set.ext fun z ↦ ⟨?_, ?_⟩)
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

end CGP.RelabelProduct

end
