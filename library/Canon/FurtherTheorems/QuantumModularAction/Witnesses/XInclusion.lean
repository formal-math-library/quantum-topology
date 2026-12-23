import Canon.Cluster.QuantumXVariety.Sanity
import Canon.Lemmas.Cluster.QuantumDoubleRelabel
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict

/-!
# The quantum torus algebra of a feed in that of its double

The quantum torus algebra of a feed embeds in that of its double, and the quantum mutations of the
doubles restrict to it.

## Main results

* `FurtherTheorems.QuantumDouble.exists_xHom`: the embedding.
* `FurtherTheorems.QuantumDouble.exists_xMutation`: the quantum mutation of the quantum torus algebras,
  for all multipliers.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open CategoryTheory
open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble
open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial

variable {I J : Type} [Finite I] [Finite J]

/-- The exponents of the generators `X` among those of the double. -/
def xInclusion (I : Type) : (I → ℤ) →+ (I ⊕ I → ℤ) where
  toFun c := Sum.elim 0 c
  map_zero' := by ext (j | j) <;> rfl
  map_add' c c' := by ext (j | j) <;> simp

omit [Finite I] in
/-- The exponents of the generator `X k` of the double. -/
theorem xInclusion_single [DecidableEq I] [DecidableEq (I ⊕ I)] (k : I) :
    xInclusion I (Pi.single k 1) = Pi.single (Sum.inr k) 1 := by
  ext (j | j) <;> simp [xInclusion, Pi.single_apply]

/-- The exponents of the generators `X` carry the form of the feed. -/
theorem form_xInclusion (f : Feed I) (a b : I → ℤ) :
    (doubleFeed f).torusForm (xInclusion I a) (xInclusion I b) = f.torusForm a b := by
  classical
  have h : ((doubleFeed f).torusForm.comp (xInclusion I)).compl₂ (xInclusion I) = f.torusForm := by
    refine form_ext fun a b => ?_
    change (doubleFeed f).torusForm (xInclusion I _) (xInclusion I _) = _
    rw [xInclusion_single, xInclusion_single, IsQuantumDouble.torusForm_single,
      IsQuantumDouble.torusForm_single]
    exact scaledSkew_inr_inr f a b
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- The quantum torus algebra of a feed embeds in that of its double. -/
theorem exists_xHom (f : Feed I) :
    ∃ j : QuantumTorusCat.of f ⟶ QuantumTorusCat.of (doubleFeed f),
      TorusHom.toRingHom j (SkewField.qRoot f) = SkewField.qRoot (doubleFeed f) ∧
        (∀ k, TorusHom.toRingHom j (SkewField.X f k) = IsQuantumDouble.X f k) ∧
          Function.Injective (TorusHom.toRingHom j) := by
  classical
  have hinj : Function.Injective (xInclusion I) := fun a b h => funext fun i =>
    congrFun h (Sum.inr i)
  set φ := mapLattice (R := ℚ[T;T⁻¹]) (q := laurentRoot) (xInclusion I) (form_xInclusion f) hinj
  have hX : ∀ k, φ (SkewField.X f k) = IsQuantumDouble.X f k := fun k => by
    exact (mapLattice_toFractionField_e _ _ _ _).trans
      (congrArg (fun v => toFractionField _ _ (e _ _ v))
        (@xInclusion_single I _ (fun a b => Classical.propDecidable (a = b)) k))
  have hq : φ (SkewField.qRoot f) = SkewField.qRoot (doubleFeed f) := φ.commutes _
  obtain ⟨j, hj⟩ := (QuantumTorusCatSanity.exists_hom_iff f (doubleFeed f) φ.toRingHom).2 (by
    have hX' : ∀ k, φ.toRingHom (SkewField.X f k) = IsQuantumDouble.X f k := hX
    have hq' : φ.toRingHom (SkewField.qRoot f) = SkewField.qRoot (doubleFeed f) := hq
    simp only [hX', hq']
    exact ⟨⟨fun k => QuantumTorusCatSanity.star_X _ _, QuantumTorusCatSanity.star_qRoot _⟩,
      fun k => QuantumTorusCatSanity.X_mem_subtractionFree _ _,
      QuantumTorusCatSanity.qRoot_mem_subtractionFree _⟩)
  have hj' : ∀ x, TorusHom.toRingHom j x = φ x := fun x => DFunLike.congr_fun hj x
  exact ⟨j, (hj' _).trans hq, fun k => (hj' _).trans (hX k), fun a b h =>
    mapLattice_injective _ _ _ ((hj' a).symm.trans (h.trans (hj' b)))⟩

/-- A homomorphism of division rings carries the right-hand sides of the quantum mutation formula
to those of the images. -/
theorem map_mutationImage {I : Type*} [Finite I] (f : Feed I) {D D' : Type*} [DivisionRing D]
    [DivisionRing D'] (ψ : D →+* D') (t : D) (X : I → D) (k j : I) :
    ψ (IsQuantumXVariety.mutationImage f t X k j) =
      IsQuantumXVariety.mutationImage f (ψ t) (fun i => ψ (X i)) k j := by
  unfold IsQuantumXVariety.mutationImage
  split_ifs
  · rw [map_inv₀]
  · rw [map_mul, QuantumXVarietySanity.map_mutationFactor, map_pow]

/-- The right-hand sides of the quantum mutation formula are subtraction-free. -/
theorem mutationImage_mem_subtractionFree (f : Feed I) (k j : I) :
    IsQuantumXVariety.mutationImage f (SkewField.qRoot f) (SkewField.X f) k j ∈
      SkewField.subtractionFree f := by
  have hpow : ∀ {x : f.SkewField}, x ∈ SkewField.subtractionFree f → ∀ n : ℕ,
      x ^ n ∈ SkewField.subtractionFree f := fun hx n => by
    induction n with
    | zero =>
      rw [pow_zero]
      exact QuantumTorusCatSanity.one_mem_subtractionFree f
    | succ n ih =>
      rw [pow_succ]
      exact QuantumTorusCatSanity.mul_mem_subtractionFree f ih hx
  have hzpow : ∀ {x : f.SkewField}, x ∈ SkewField.subtractionFree f → ∀ n : ℤ,
      x ^ n ∈ SkewField.subtractionFree f := fun hx n => by
    rcases n with n | n
    · rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact hpow hx n
    · rw [zpow_negSucc]
      exact QuantumTorusCatSanity.inv_mem_subtractionFree f (hpow hx _)
  have hX := QuantumTorusCatSanity.X_mem_subtractionFree f
  have hq := QuantumTorusCatSanity.qRoot_mem_subtractionFree f
  unfold IsQuantumXVariety.mutationImage
  split_ifs
  · exact QuantumTorusCatSanity.inv_mem_subtractionFree f (hX k)
  · refine QuantumTorusCatSanity.mul_mem_subtractionFree f (hX j) ?_
    unfold IsQuantumXVariety.mutationFactor
    refine List.prod_induction (· ∈ SkewField.subtractionFree f)
      (fun x y hx hy => QuantumTorusCatSanity.mul_mem_subtractionFree f hx hy)
      (QuantumTorusCatSanity.one_mem_subtractionFree f) fun x hx => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact hzpow (QuantumTorusCatSanity.add_mem_subtractionFree f
      (QuantumTorusCatSanity.one_mem_subtractionFree f)
      (QuantumTorusCatSanity.mul_mem_subtractionFree f (hpow (hpow hq _) _) (hzpow (hX k) _))) _

/-- The quantum mutation of the double restricts to the quantum torus algebras of the feeds. -/
theorem exists_xMutation [Fintype I] [DecidableEq I] [Fintype J] (f : Feed I) (g : Feed J) (k : I)
    (μ : I ≃ J) (hd : ∀ a, g.d (μ a) = f.d a)
    (hε : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b) :
    ∃ φ : QuantumTorusCat.of g ⟶ QuantumTorusCat.of f,
      TorusHom.toRingHom φ (SkewField.qRoot g) = SkewField.qRoot f ∧
        ∀ a, TorusHom.toRingHom φ (SkewField.X g (μ a)) =
          IsQuantumXVariety.mutationImage f (SkewField.qRoot f) (SkewField.X f) k a := by
  obtain ⟨i, hiq, hiX, hi⟩ := exists_xHom f
  obtain ⟨j, hjq, hjX, -⟩ := exists_xHom g
  set M := RingHomClass.toRingHom (relabelMutation f g k μ hd hε)
  have hMX : ∀ a, M (IsQuantumDouble.X g (μ a)) = TorusHom.toRingHom i
      (IsQuantumXVariety.mutationImage f (SkewField.qRoot f) (SkewField.X f) k a) := fun a => by
    rw [map_mutationImage, hiq, funext hiX]
    exact relabelMutation_X f g k μ hd hε a
  have hMq : M (SkewField.qRoot (doubleFeed g)) = TorusHom.toRingHom i (SkewField.qRoot f) :=
    (relabelMutation_qRoot f g k μ hd hε).trans hiq.symm
  have hmem : ∀ y, ∃ x, TorusHom.toRingHom i x = M (TorusHom.toRingHom j y) := by
    have h : (⊤ : Subfield g.SkewField) ≤
        (TorusHom.toRingHom i).fieldRange.comap (M.comp (TorusHom.toRingHom j)) := by
      rw [← QuantumTorusCatSanity.closure_X_qRoot g, Subfield.closure_le]
      rintro _ (⟨b, rfl⟩ | rfl)
      · obtain ⟨a, rfl⟩ := μ.surjective b
        exact ⟨_, ((congrArg M (hjX _)).trans (hMX a)).symm⟩
      · exact ⟨_, ((congrArg M hjq).trans hMq).symm⟩
    exact fun y => h (Subfield.mem_top y)
  choose r hr using hmem
  let φ : g.SkewField →+* f.SkewField :=
    { toFun := r
      map_one' := hi (by rw [hr, map_one, map_one, map_one])
      map_mul' := fun x y => hi (by rw [hr, map_mul, map_mul, map_mul, hr, hr])
      map_zero' := hi (by rw [hr, map_zero, map_zero, map_zero])
      map_add' := fun x y => hi (by rw [hr, map_add, map_add, map_add, hr, hr]) }
  have hφX : ∀ a, φ (SkewField.X g (μ a)) =
      IsQuantumXVariety.mutationImage f (SkewField.qRoot f) (SkewField.X f) k a := fun a =>
    hi ((hr _).trans ((congrArg M (hjX _)).trans (hMX a)))
  have hφq : φ (SkewField.qRoot g) = SkewField.qRoot f :=
    hi ((hr _).trans ((congrArg M hjq).trans hMq))
  obtain ⟨ψ, hψ⟩ := (QuantumTorusCatSanity.exists_hom_iff g f φ).2 (by
    refine ⟨⟨fun b => ?_, ?_⟩, fun b => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := μ.surjective b
      rw [hφX]
      have h1 := star_relabelMutation f g k μ hd hε (IsQuantumDouble.X g (μ a))
      have h2 : SkewField.star (doubleFeed g) (IsQuantumDouble.X g (μ a)) =
          MulOpposite.op (IsQuantumDouble.X g (μ a)) := QuantumTorusCatSanity.star_X _ _
      rw [h2, MulOpposite.unop_op] at h1
      have h3 := (congrArg (SkewField.star (doubleFeed f)) (hMX a)).symm.trans
        (h1.trans (congrArg MulOpposite.op (hMX a)))
      exact MulOpposite.unop_injective (hi ((QuantumTorusCatSanity.hom_star i _).trans
        (congrArg MulOpposite.unop h3)))
    · rw [hφq]
      exact QuantumTorusCatSanity.star_qRoot f
    · obtain ⟨a, rfl⟩ := μ.surjective b
      rw [hφX]
      exact mutationImage_mem_subtractionFree f k a
    · rw [hφq]
      exact QuantumTorusCatSanity.qRoot_mem_subtractionFree f)
  exact ⟨ψ, hψ ▸ hφq, fun a => hψ ▸ hφX a⟩

end FurtherTheorems.QuantumDouble
