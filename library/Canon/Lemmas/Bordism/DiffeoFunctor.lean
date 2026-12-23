/-
Symmetric monoidal functors on closed one-manifolds are determined by the circle.
-/
import Canon.Lemmas.Bordism.GeometricSplit

/-!
# Symmetric monoidal functors on closed one-manifolds

Closed oriented one-manifolds are disjoint unions of circles, and their orientation-preserving
diffeomorphisms permute the circles up to isotopy.  A symmetric monoidal functor `F` on the bordism
category therefore agrees, on manifolds and diffeomorphisms, with every symmetric monoidal functor
`P` of manifolds and diffeomorphisms that has the same value on the circle and does not see the
diffeomorphisms of the circle.

## Main definitions

* `BordismB.DiffeoFunctor C`: a symmetric monoidal functor of closed oriented one-manifolds and
  diffeomorphisms that does not see the diffeomorphisms of the circle.
* `BordismB.DiffeoFunctor.Compatible`: naturality of a comparison with respect to a diffeomorphism.
* `BordismB.DiffeoFunctor.union`: the comparison on a disjoint union.

## Main results

* `BordismB.DiffeoFunctor.exists_comparison`: an isomorphism of the values on the circle extends to
  all closed one-manifolds.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- A symmetric monoidal functor of closed oriented one-manifolds and orientation-preserving
diffeomorphisms that does not see the diffeomorphisms of the circle. -/
structure DiffeoFunctor (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The value on a manifold. -/
  obj : ClosedOrientedManifold 1 → C
  /-- The value on a diffeomorphism. -/
  map : ∀ {M N : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier),
    M.orientation.Preserves N.orientation d → (obj M ⟶ obj N)
  map_refl : ∀ M : ClosedOrientedManifold 1,
    map (Diffeomorph.refl (𝓡 1) M.carrier ∞) (preserves_refl M) = 𝟙 (obj M)
  map_trans : ∀ {M N L : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hd : M.orientation.Preserves N.orientation d) (e : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L.carrier)
    (he : N.orientation.Preserves L.orientation e),
    map (d.trans e) (preserves_trans hd he) = map d hd ≫ map e he
  map_circle : ∀ (d : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : circle.orientation.Preserves circle.orientation d), map d hd = 𝟙 (obj circle)
  /-- The value on a disjoint union. -/
  sum : ∀ M N : ClosedOrientedManifold 1, obj M ⊗ obj N ≅ obj (M.sum N)
  /-- The value on the empty manifold. -/
  empty : 𝟙_ C ≅ obj (ClosedOrientedManifold.empty 1)
  sum_map : ∀ {M N M' N' : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hd : M.orientation.Preserves N.orientation d) (e : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N'.carrier)
    (he : M'.orientation.Preserves N'.orientation e),
    (sum M M').hom ≫ map (sumCongr d e) (preserves_sumCongr hd he) =
      (map d hd ⊗ₘ map e he) ≫ (sum N N').hom
  sum_assoc : ∀ M N L : ClosedOrientedManifold 1, ((sum M N).hom ▷ obj L) ≫ (sum (M.sum N) L).hom ≫
    map (sumAssoc M N L) (preserves_sumAssoc M N L) =
      (α_ _ _ _).hom ≫ (obj M ◁ (sum N L).hom) ≫ (sum M (N.sum L)).hom
  sum_comm : ∀ M N : ClosedOrientedManifold 1,
    (sum M N).hom ≫ map (sumComm M N) (preserves_sumComm M N) = (β_ _ _).hom ≫ (sum N M).hom
  sum_empty : ∀ M : ClosedOrientedManifold 1,
    (obj M ◁ empty.hom) ≫ (sum M _).hom ≫ map (sumEmpty M) (preserves_sumEmpty M) = (ρ_ (obj M)).hom

namespace DiffeoFunctor

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  {F : ClosedOrientedManifold 1 ⥤ C} {P : DiffeoFunctor C} {M N L M' N' : ClosedOrientedManifold 1}
  {φ : F.obj M ≅ P.obj M} {ψ : F.obj N ≅ P.obj N} {χ : F.obj L ≅ P.obj L}
  {φ' : F.obj M' ≅ P.obj M'} {ψ' : F.obj N' ≅ P.obj N'}

variable (P) in
/-- The value on a diffeomorphism as an isomorphism. -/
def mapIso (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hd : M.orientation.Preserves N.orientation d) :
    P.obj M ≅ P.obj N where
  hom := P.map d hd
  inv := P.map d.symm (preserves_symm d hd)
  hom_inv_id := by
    rw [← P.map_trans, ← P.map_refl]
    congr 1
    exact Diffeomorph.ext d.symm_apply_apply
  inv_hom_id := by
    rw [← P.map_trans, ← P.map_refl]
    congr 1
    exact Diffeomorph.ext d.apply_symm_apply

/-- Comparisons of the values of `F` and `P` are compatible with a diffeomorphism. -/
def Compatible (φ : F.obj M ≅ P.obj M) (ψ : F.obj N ≅ P.obj N)
    (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hd : M.orientation.Preserves N.orientation d) :
    Prop :=
  F.map (Hom.ofDiffeo d hd : M ⟶ N) ≫ ψ.hom = φ.hom ≫ P.map d hd

theorem compatible_refl (φ : F.obj M ≅ P.obj M) :
    Compatible φ φ (Diffeomorph.refl (𝓡 1) _ ∞) (preserves_refl M) := by
  rw [Compatible, P.map_refl, Category.comp_id]
  exact (congrArg (· ≫ φ.hom) (F.map_id M)).trans (Category.id_comp φ.hom)

theorem Compatible.congr {d e : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier}
    {hd : M.orientation.Preserves N.orientation d} (h : Compatible φ ψ d hd)
    (hde : ∀ x, d x = e x) (he : M.orientation.Preserves N.orientation e) :
    Compatible φ ψ e he := by
  obtain rfl : d = e := Diffeomorph.ext hde
  exact h

theorem Compatible.trans {d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier}
    {hd : M.orientation.Preserves N.orientation d} {e : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L.carrier}
    {he : N.orientation.Preserves L.orientation e} (h : Compatible φ ψ d hd)
    (h' : Compatible ψ χ e he) : Compatible φ χ (d.trans e) (preserves_trans hd he) := by
  rw [Compatible] at *
  rw [← ofDiffeo_comp_ofDiffeo' d hd e he, F.map_comp, Category.assoc, h', reassoc_of% h,
    P.map_trans]

theorem Compatible.symm {d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier}
    {hd : M.orientation.Preserves N.orientation d} (h : Compatible φ ψ d hd) :
    Compatible ψ φ d.symm (preserves_symm d hd) := by
  have e : F.map (isoOfDiffeo d hd).hom ≫ ψ.hom = φ.hom ≫ (P.mapIso d hd).hom := h
  have e' : F.map (isoOfDiffeo d hd).inv ≫ φ.hom = ψ.hom ≫ (P.mapIso d hd).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← e, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id,
      Category.id_comp]
  exact e'

/-- Compatible comparisons determine one another. -/
theorem Compatible.eq {ψ' : F.obj N ≅ P.obj N} {d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier}
    {hd : M.orientation.Preserves N.orientation d} (h : Compatible φ ψ d hd)
    (h' : Compatible φ ψ' d hd) : ψ = ψ' :=
  Iso.ext ((cancel_epi (F.map (isoOfDiffeo d hd).hom)).1 (Eq.trans h (Eq.symm h')))

/-- A comparison can be carried along a diffeomorphism. -/
theorem exists_compatible (φ : F.obj M ≅ P.obj M) (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hd : M.orientation.Preserves N.orientation d) : ∃ ψ, Compatible φ ψ d hd :=
  ⟨(F.mapIso (isoOfDiffeo d hd)).symm ≪≫ φ ≪≫ P.mapIso d hd,
    (F.mapIso (isoOfDiffeo d hd)).hom_inv_id_assoc _⟩

/-- Every diffeomorphism of the circle is compatible. -/
theorem compatible_circle (i : F.obj circle ≅ P.obj circle)
    (d : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : circle.orientation.Preserves circle.orientation d) : Compatible i i d hd := by
  rw [Compatible, P.map_circle, Category.comp_id]
  exact (congrArg (fun f ↦ F.map f ≫ i.hom) (Hom.ofDiffeo_circle d hd)).trans
    ((congrArg (· ≫ i.hom) (F.map_id circle)).trans (Category.id_comp i.hom))

variable [F.Braided]

/-- Comparisons on two manifolds give one on their disjoint union. -/
def union (φ : F.obj M ≅ P.obj M) (ψ : F.obj N ≅ P.obj N) : F.obj (M ⊗ N) ≅ P.obj (M.sum N) :=
  (Functor.Monoidal.μIso F M N).symm ≪≫ (φ ⊗ᵢ ψ) ≪≫ P.sum M N

theorem μ_union (φ : F.obj M ≅ P.obj M) (ψ : F.obj N ≅ P.obj N) :
    μ F M N ≫ (union φ ψ).hom = (φ.hom ⊗ₘ ψ.hom) ≫ (P.sum M N).hom :=
  Functor.Monoidal.μ_δ_assoc F M N ((φ.hom ⊗ₘ ψ.hom) ≫ (P.sum M N).hom)

variable (F P) in
/-- The comparison on the empty manifold. -/
def unit : F.obj (ClosedOrientedManifold.empty 1) ≅ P.obj (ClosedOrientedManifold.empty 1) :=
  (Functor.Monoidal.εIso F).symm ≪≫ P.empty

/-- Disjoint unions of compatible comparisons. -/
theorem Compatible.sumCongr {d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier}
    {hd : M.orientation.Preserves N.orientation d} {e : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N'.carrier}
    {he : M'.orientation.Preserves N'.orientation e} (h : Compatible φ ψ d hd)
    (h' : Compatible φ' ψ' e he) : Compatible (M := M.sum M') (N := N.sum N') (union φ φ')
      (union ψ ψ') (ClosedOrientedManifold.sumCongr d e) (preserves_sumCongr hd he) := by
  have key : F.map ((Hom.ofDiffeo d hd : M ⟶ N) ⊗ₘ (Hom.ofDiffeo e he : M' ⟶ N')) ≫
      (union ψ ψ').hom = (union φ φ').hom ≫
        P.map (ClosedOrientedManifold.sumCongr d e) (preserves_sumCongr hd he) := by
    rw [← cancel_epi (μ F M M'), ← μ_natural_assoc, μ_union, reassoc_of% μ_union φ φ', P.sum_map,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h, h']
  exact (congrArg (fun f ↦ F.map f ≫ (union ψ ψ').hom)
    (Hom.ofDiffeo_tensor_ofDiffeo d hd e he)).symm.trans key

/-- Rebracketing is compatible. -/
theorem compatible_sumAssoc (φ : F.obj M ≅ P.obj M) (ψ : F.obj N ≅ P.obj N)
    (χ : F.obj L ≅ P.obj L) : Compatible (M := (M.sum N).sum L) (N := M.sum (N.sum L))
      (union (M := M ⊗ N) (union φ ψ) χ) (union (N := N ⊗ L) φ (union ψ χ)) (sumAssoc M N L)
      (preserves_sumAssoc M N L) := by
  have h₁ : (μ F M N ▷ F.obj L) ≫ μ F (M ⊗ N) L ≫ F.map (α_ M N L).hom ≫
      (union (N := N ⊗ L) φ (union ψ χ)).hom = (α_ _ _ _).hom ≫ (φ.hom ⊗ₘ ψ.hom ⊗ₘ χ.hom) ≫
        (P.obj M ◁ (P.sum N L).hom) ≫ (P.sum M (N.sum L)).hom := by
    rw [Functor.LaxMonoidal.associativity_assoc, μ_union, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, μ_union, Category.id_comp,
      Category.comp_id]
    rfl
  have h₂ : (μ F M N ▷ F.obj L) ≫ μ F (M ⊗ N) L ≫ (union (M := M ⊗ N) (union φ ψ) χ).hom =
      ((φ.hom ⊗ₘ ψ.hom) ⊗ₘ χ.hom) ≫ ((P.sum M N).hom ▷ P.obj L) ≫ (P.sum (M.sum N) L).hom := by
    rw [μ_union, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, μ_union, Category.id_comp, Category.comp_id]
    rfl
  have key : F.map (α_ M N L).hom ≫ (union (N := N ⊗ L) φ (union ψ χ)).hom =
      (union (M := M ⊗ N) (union φ ψ) χ).hom ≫ P.map (sumAssoc M N L)
        (preserves_sumAssoc M N L) := by
    rw [← cancel_epi (μ F (M ⊗ N) L), ← cancel_epi (μ F M N ▷ F.obj L), h₁]
    refine Eq.trans ?_ ((congrArg (· ≫ P.map (sumAssoc M N L) (preserves_sumAssoc M N L))
      h₂).symm.trans (by simp only [Category.assoc]))
    simp only [Category.assoc]
    rw [P.sum_assoc, associator_naturality_assoc]
  exact key

/-- Exchanging two summands is compatible. -/
theorem compatible_sumComm (φ : F.obj M ≅ P.obj M) (ψ : F.obj N ≅ P.obj N) :
    Compatible (M := M.sum N) (N := N.sum M) (union φ ψ) (union ψ φ) (sumComm M N)
      (preserves_sumComm M N) := by
  have key : F.map (β_ M N).hom ≫ (union ψ φ).hom =
      (union φ ψ).hom ≫ P.map (sumComm M N) (preserves_sumComm M N) := by
    rw [← cancel_epi (μ F M N), Functor.LaxBraided.braided_assoc, μ_union,
      reassoc_of% μ_union φ ψ, P.sum_comm, BraidedCategory.braiding_naturality_assoc]
  exact key

/-- Leaving out an empty summand is compatible. -/
theorem compatible_sumEmpty (φ : F.obj M ≅ P.obj M) :
    Compatible (M := M.sum (ClosedOrientedManifold.empty 1)) (N := M) (union φ (unit F P)) φ
      (sumEmpty M) (preserves_sumEmpty M) := by
  have key : F.map (ρ_ M).hom ≫ φ.hom = (union (N := 𝟙_ _) φ (unit F P)).hom ≫
      P.map (sumEmpty M) (preserves_sumEmpty M) := by
    have h : ε F ≫ (unit F P).hom = P.empty.hom := Functor.Monoidal.ε_η_assoc F P.empty.hom
    rw [← cancel_epi (μ F M (𝟙_ _)), ← cancel_epi (F.obj M ◁ ε F),
      reassoc_of% μ_union (N := 𝟙_ _) φ (unit F P), ← Functor.LaxMonoidal.right_unitality_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, h, Category.id_comp, tensorHom_def_assoc]
    exact (rightUnitor_naturality φ.hom).symm.trans (congrArg (fun f ↦ (φ.hom ▷ 𝟙_ C) ≫ f)
      (P.sum_empty M).symm)
  exact key

/-- Exchanging the first two of three summands is compatible. -/
theorem compatible_braidFirstDiffeo (φ : F.obj M ≅ P.obj M) (ψ : F.obj N ≅ P.obj N) :
    Compatible (M := M.sum (M.sum N)) (N := M.sum (M.sum N)) (union φ (union (N := N) φ ψ))
      (union φ (union (N := N) φ ψ)) (braidFirstDiffeo M N) (preserves_braidFirstDiffeo M N) :=
  ((compatible_sumAssoc φ φ ψ).symm.trans
    ((compatible_sumComm φ φ).sumCongr (compatible_refl ψ))).trans (compatible_sumAssoc φ φ ψ)

/-- The comparison on a union of circles given by one on the circle. -/
def circles (i : F.obj circle ≅ P.obj circle) : (n : ℕ) →
    (F.obj (BraidRep.tensorPow circle n) ≅ P.obj (BraidRep.tensorPow circle n))
  | 0 => unit F P
  | n + 1 => union i (circles i n)

variable {i : F.obj circle ≅ P.obj circle}

/-- For every point of a union of circles there is a compatible diffeomorphism of this union whose
inverse carries the point into the first circle. -/
theorem exists_compatible_symm_mem_range_inl (l : ℕ)
    (p : (BraidRep.tensorPow circle (l + 1)).carrier) :
    ∃ (π : (BraidRep.tensorPow circle (l + 1)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (BraidRep.tensorPow circle (l + 1)).carrier)
      (hπ : (BraidRep.tensorPow circle (l + 1)).orientation.Preserves
        (BraidRep.tensorPow circle (l + 1)).orientation π),
      (∃ x : circle.carrier, π.symm p = (Sum.inl x :
        circle.carrier ⊕ (BraidRep.tensorPow circle l).carrier)) ∧
      Compatible (circles i (l + 1)) (circles i (l + 1)) π hπ := by
  induction l with
  | zero =>
    refine ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, ?_, compatible_refl _⟩
    rcases p with x | q
    · exact ⟨x, rfl⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) q
  | succ l ih =>
    rcases p with x | q
    · exact ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, ⟨x, rfl⟩, compatible_refl _⟩
    · obtain ⟨π', hπ', ⟨y, hy⟩, h⟩ := ih q
      refine ⟨(braidFirstDiffeo circle (BraidRep.tensorPow circle l)).trans
          (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) π'),
        preserves_trans (preserves_braidFirstDiffeo circle (BraidRep.tensorPow circle l))
          (preserves_sumCongr (preserves_refl circle) hπ'), ⟨y, ?_⟩,
        (compatible_braidFirstDiffeo i (circles i l)).trans ((compatible_refl i).sumCongr h)⟩
      change (braidFirstDiffeo circle (BraidRep.tensorPow circle l)).symm
        (Sum.inr (π'.symm q)) = _
      rw [hy]
      exact braidFirstDiffeo_symm_inr_inl circle (BraidRep.tensorPow circle l) y

/-- **Coherence.**  Every orientation-preserving diffeomorphism between unions of circles is
compatible. -/
theorem compatible_circles (k l : ℕ) (d : (BraidRep.tensorPow circle k).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle l).carrier)
    (hd : (BraidRep.tensorPow circle k).orientation.Preserves
      (BraidRep.tensorPow circle l).orientation d) :
    Compatible (circles i k) (circles i l) d hd := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  induction k generalizing l with
  | zero =>
    cases l with
    | zero =>
      obtain rfl : d = Diffeomorph.refl (𝓡 1) (ClosedOrientedManifold.empty 1).carrier ∞ :=
        Diffeomorph.ext fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x
      exact compatible_refl (circles i 0)
    | succ l =>
      exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier)
        (d.symm (Sum.inl (1 : Circle)))
  | succ k ih =>
    cases l with
    | zero =>
      exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier)
        (d (Sum.inl (1 : Circle)))
    | succ l =>
      obtain ⟨π, hπ, ⟨x, hx⟩, h⟩ := exists_compatible_symm_mem_range_inl (i := i) l
        (d (Sum.inl (1 : Circle)))
      obtain ⟨f₁, f₂, hf₁, hf₂, e⟩ := exists_sumCongr_of_mem_range_inl
        (M := circle) (N := BraidRep.tensorPow circle k) (M' := circle)
        (N' := BraidRep.tensorPow circle l) (d.trans π.symm)
        (preserves_trans hd (preserves_symm π hπ)) (x₀ := (1 : Circle)) ⟨x, hx.symm⟩
      have h' := ((compatible_circle i f₁ hf₁).sumCongr (ih l f₂ hf₂)).trans h
      obtain rfl : d = (sumCongr f₁ f₂).trans π := by
        rw [← e]
        exact Diffeomorph.ext fun y ↦ (π.apply_symm_apply (d y)).symm
      exact h'

/-- **Functors on closed one-manifolds are determined by the circle.**  An isomorphism of the values
on the circle extends to all closed one-manifolds, compatibly with diffeomorphisms and disjoint
unions. -/
theorem exists_comparison (i : F.obj circle ≅ P.obj circle) :
    ∃ φ : ∀ M : ClosedOrientedManifold 1, F.obj M ≅ P.obj M,
      (∀ {M N : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
        (hd : M.orientation.Preserves N.orientation d), Compatible (φ M) (φ N) d hd) ∧
      φ circle = i ∧ φ (ClosedOrientedManifold.empty 1) = unit F P ∧
      ∀ M N : ClosedOrientedManifold 1, φ (M.sum N) = union (φ M) (φ N) := by
  have hex : ∀ M : ClosedOrientedManifold 1, ∃ (k : ℕ)
      (d : (BraidRep.tensorPow circle k).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier)
      (hd : (BraidRep.tensorPow circle k).orientation.Preserves M.orientation d)
      (φ : F.obj M ≅ P.obj M), Compatible (circles i k) φ d hd := fun M ↦ by
    obtain ⟨k, _, d, hd, rfl⟩ := exists_isGeometric_labeling M
    exact ⟨k, d, hd, exists_compatible _ d hd⟩
  choose k l hl φ hφ using hex
  have hlab : ∀ {M : ClosedOrientedManifold 1} {n : ℕ}
      (d : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier)
      (hd : (BraidRep.tensorPow circle n).orientation.Preserves M.orientation d),
      Compatible (circles i n) (φ M) d hd := fun {M n} d hd ↦
    ((compatible_circles n (k M) (d.trans (l M).symm)
      (preserves_trans hd (preserves_symm _ (hl M)))).trans (hφ M)).congr
        (fun x ↦ (l M).apply_symm_apply (d x)) hd
  have hnat : ∀ {M N : ClosedOrientedManifold 1} (d : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
      (hd : M.orientation.Preserves N.orientation d), Compatible (φ M) (φ N) d hd :=
    fun {M N} d hd ↦ ((hφ M).symm.trans (hlab ((l M).trans d) (preserves_trans (hl M) hd))).congr
      (fun x ↦ congrArg d ((l M).apply_symm_apply x)) hd
  have hempty : φ (ClosedOrientedManifold.empty 1) = unit F P :=
    (hlab (n := 0) (Diffeomorph.refl (𝓡 1) _ ∞) (preserves_refl _)).eq (compatible_refl _)
  have hcircle : ∀ M : ClosedOrientedManifold 1, φ (circle.sum M) = union i (φ M) := fun M ↦
    (hlab (n := k M + 1) (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (l M))
      (preserves_sumCongr (preserves_refl circle) (hl M))).eq ((compatible_refl i).sumCongr (hφ M))
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  refine ⟨φ, hnat, ?_, hempty, fun M ↦ induction_on_circles
    (P := fun M ↦ ∀ N, φ (M.sum N) = union (φ M) (φ N)) circle ?_ ?_ ?_ M⟩
  · have h := hnat (sumEmpty circle) (preserves_sumEmpty circle)
    rw [hcircle, hempty] at h
    exact h.eq (compatible_sumEmpty i)
  · intro M M' d hd h N
    have h' := hnat (sumCongr d (Diffeomorph.refl (𝓡 1) N.carrier ∞))
      (preserves_sumCongr hd (preserves_refl N))
    rw [h] at h'
    exact h'.eq ((hnat d hd).sumCongr (compatible_refl (φ N)))
  · intro N
    rw [hempty]
    have h := (hnat (emptySum N) (preserves_emptySum N)).symm
    exact h.eq (((compatible_sumComm (unit F P) (φ N)).trans (compatible_sumEmpty (φ N))).congr
      (fun x ↦ by rcases x with x | x; exacts [isEmptyElim x, rfl]) (preserves_emptySum N)).symm
  · intro M h N
    have h' := hnat (sumAssoc circle M N) (preserves_sumAssoc circle M N)
    rw [hcircle, h] at h'
    rw [hcircle]
    exact h'.symm.eq (compatible_sumAssoc i (φ M) (φ N)).symm

end DiffeoFunctor

end BordismB
