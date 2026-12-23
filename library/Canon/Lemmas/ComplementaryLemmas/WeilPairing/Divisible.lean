import Canon.Lemmas.ComplementaryLemmas.WeilPairing.TorsionMorphism
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.DimensionLower
import Canon.Lemmas.FurtherNotions.DualAbelianVariety

/-!
# The rational points of an abelian variety form a divisible group

Over an algebraically closed field of characteristic zero multiplication by `n ≠ 0` on an abelian
variety has finite fibres, as torsion morphisms from proper integral schemes are constant. So it
does not lower dimensions and is surjective.

## Main results

* `ComplementaryLemmas.WeilPairing.finite_preimage_pow`: the fibres are finite.
* `ComplementaryLemmas.WeilPairing.surjective_pow`: multiplication by `n` is surjective.
* `ComplementaryLemmas.WeilPairing.exists_pow_eq`: the rational points are divisible.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj TopologicalSpace
  AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas.WeilPairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Dimension

attribute [local instance] specializationOrder

/-- A locally quasi-finite closed map of an irreducible scheme of finite dimension to itself is
surjective. -/
theorem surjective_of_locallyQuasiFinite {X : Scheme.{u}} [IrreducibleSpace X] {g : ℕ}
    (hg : topologicalKrullDim X = g) (f : X ⟶ X) [LocallyQuasiFinite f] [UniversallyClosed f] :
    Function.Surjective f := by
  have hf : StrictMono f := fun a b hab ↦ by
    obtain ⟨hba, hne⟩ := lt_iff_le_and_ne.1 hab
    refine lt_iff_le_and_ne.2 ⟨(show b ⤳ a from hba).map f.continuous, fun h ↦ hne ?_⟩
    have := isDiscrete_iff_discreteTopology.1 (f.isDiscrete_preimage_singleton (f a))
    have hsp : (⟨b, h.symm⟩ : ↥(f ⁻¹' {f a})) ⤳ ⟨a, rfl⟩ := (subtype_specializes_iff _ _).2 hba
    exact congrArg Subtype.val hsp.eq.symm
  have hX : Order.krullDim X = g := by
    rw [← hg, topologicalKrullDim,
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  suffices hξ : f (genericPoint X) = genericPoint X by
    have h := (f.isClosedMap.isClosed_range).closure_subset_iff.2
      (Set.singleton_subset_iff.2 ⟨_, hξ⟩)
    rw [genericPoint_closure] at h
    exact fun x => h (Set.mem_univ x)
  by_contra hξ
  obtain ⟨p, hp⟩ := Order.le_krullDim_iff.1 hX.ge
  have hlt : (p.map f hf).last < genericPoint X := by
    refine lt_of_le_of_lt (b := f (genericPoint X)) ?_ (lt_iff_le_and_ne.2 ⟨?_, hξ⟩)
    · rw [LTSeries.last_map]
      exact hf.monotone (genericPoint_specializes p.last)
    · exact genericPoint_specializes _
  have h : ((g + 1 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim X :=
    Order.le_krullDim_iff.2 ⟨(p.map f hf).snoc _ hlt, by simp [hp]⟩
  rw [hX, Nat.cast_le] at h
  omega

end Dimension

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : Over (Spec (CommRingCat.of k))}
  [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]

/-- A morphism from a proper integral scheme to an abelian variety is constant if a multiple of it
is. -/
theorem apply_eq_of_pow_apply_eq {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]
    [IsProper X.hom] (g : X ⟶ A) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x y, (g ^ n).left x = (g ^ n).left y) (x y : X.left) : g.left x = g.left y := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) X.hom
  have hpt : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨x₀, -, hx₀⟩ := IsClosed.exists_closed_singleton isClosed_univ
    (Set.univ_nonempty (α := X.left))
  let p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom x₀ hx₀) (pointOfClosedPoint_comp _ _ _)
  have hp (z : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) : p.left z = x₀ :=
    pointOfClosedPoint_apply _ _ _ _
  obtain ⟨a, ha⟩ : ∃ a, a = p ≫ g := ⟨_, rfl⟩
  have hg : g ^ n = toUnit X ≫ a ^ n := by
    have : LocallyOfFiniteType ((g ^ n).left ≫ A.hom) := by rw [Over.w]; infer_instance
    refine Over.OverMorphism.ext (ext_of_apply_eq A.hom Set.univ isClosed_univ.isLocallyClosed
      dense_univ (fun z _ _ => ?_) (by rw [Over.w, Over.w]))
    rw [ha, ← MonObj.comp_pow, Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, hp]
    exact h z x₀
  let g' := g * (toUnit X ≫ a⁻¹)
  have hg' : g' ^ n = 1 := by
    rw [mul_pow, hg, ← comp_pow, ← comp_mul, inv_pow, mul_inv_cancel, comp_one]
  have hpg : p ≫ g' = η[A] := by
    rw [comp_mul, ← ha, comp_toUnit_assoc, toUnit_unit, Category.id_comp, mul_inv_cancel,
      Hom.one_def, toUnit_unit, Category.id_comp]
  have hg'₀ : g'.left x₀ = (η[A]).left (IsLocalRing.closedPoint k) := by
    rw [← hp (IsLocalRing.closedPoint k), ← Scheme.Hom.comp_apply, ← Over.comp_left, hpg]
  have key (z : X.left) : g.left z = g.left x₀ := by
    have e : g = g' ≫ (𝟙 A * (toUnit A ≫ a)) := by
      rw [comp_mul, Category.comp_id, comp_toUnit_assoc, _root_.mul_assoc, ← comp_mul,
        inv_mul_cancel, comp_one, _root_.mul_one]
    rw [e, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      apply_eq_of_pow_eq_one hn hg' hg'₀ z]
  rw [key x, key y]

variable (A) in
/-- Multiplication by `n ≠ 0` on an abelian variety has finite fibres. -/
theorem finite_preimage_pow {n : ℕ} (hn : n ≠ 0) (S : Closeds A.left)
    (hS : ∀ x ∈ S, ∀ y ∈ S, (𝟙 A ^ n).left x = (𝟙 A ^ n).left y) : (S : Set A.left).Finite := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsNoetherian A.left := {}
  obtain ⟨Bs, hBs, hS'⟩ := NoetherianSpace.exists_finset_irreducible S
  suffices h : ∀ B ∈ Bs, (B : Set A.left).Subsingleton by
    rw [hS', Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion]
    exact Bs.finite_toSet.biUnion fun B hB ↦ (h B hB).finite
  intro B hB
  have hBS : (B : Set A.left) ⊆ S := SetLike.coe_subset_coe.2 (hS' ▸ Finset.le_sup (f := id) hB)
  let I := IdealSheafData.vanishingIdeal B
  have : IsReduced I.subscheme := Scheme.isReduced_subscheme_vanishingIdeal B
  have hrange : Set.range I.subschemeι = B := by
    rw [I.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal]
  have : IrreducibleSpace I.subscheme := by
    have : IrreducibleSpace (B : Set A.left) := Subtype.irreducibleSpace (hBs ⟨B, hB⟩)
    let e := I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange)
    refine (irreducibleSpace_def _).2 ?_
    rw [Set.top_eq_univ, ← e.symm.surjective.range_eq, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ e.symm.continuous.continuousOn
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let X : Over (Spec (CommRingCat.of k)) := Over.mk (I.subschemeι ≫ A.hom)
  have : IsIntegral X.left := inferInstanceAs (IsIntegral I.subscheme)
  have : IsProper X.hom := inferInstanceAs (IsProper (I.subschemeι ≫ A.hom))
  let i : X ⟶ A := Over.homMk I.subschemeι
  have hi (z : X.left) : (i ^ n).left z = (𝟙 A ^ n).left (i.left z) := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, comp_pow, Category.comp_id]
  have hmem (z : X.left) : i.left z ∈ S := hBS (hrange.subset ⟨z, rfl⟩)
  rw [← hrange]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact apply_eq_of_pow_apply_eq i hn (fun x y => by
    rw [hi, hi]
    exact hS _ (hmem x) _ (hmem y)) x y

variable (A) in
/-- **Multiplication by `n ≠ 0` on an abelian variety is surjective.** -/
theorem surjective_pow {n : ℕ} (hn : n ≠ 0) : Function.Surjective (𝟙 A ^ n).left := by
  have := IsAbelianVariety.isIntegral A
  have : JacobsonSpace A.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.hom
  have : IsProper (𝟙 A ^ n).left := by
    have : IsProper ((𝟙 A ^ n).left ≫ A.hom) := by rw [Over.w]; infer_instance
    exact IsProper.of_comp _ A.hom
  have := LocallyQuasiFinite.of_finite_closedPoints (𝟙 A ^ n).left fun x hx => by
    have hx' : IsClosed ({(𝟙 A ^ n).left x} : Set A.left) := by
      simpa using (𝟙 A ^ n).left.isClosedMap _ hx
    exact (finite_preimage_pow A hn ⟨_, hx'.preimage (𝟙 A ^ n).left.continuous⟩
      fun y hy z hz => (show _ = _ from hy).trans (show _ = _ from hz).symm).inter_of_left _
  obtain ⟨g, hg⟩ := FurtherNotions.DualAbelianVariety.exists_topologicalKrullDim_eq A.hom
  exact surjective_of_locallyQuasiFinite hg _

/-- **The rational points of an abelian variety form a divisible group.** -/
theorem exists_pow_eq {n : ℕ} (hn : n ≠ 0) (a : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) :
    ∃ b, b ^ n = a := by
  obtain ⟨b, hb⟩ := exists_point_comp_eq (surjective_pow A hn) a
  exact ⟨b, by rw [← hb, comp_pow, Category.comp_id]⟩

end ComplementaryLemmas.WeilPairing
