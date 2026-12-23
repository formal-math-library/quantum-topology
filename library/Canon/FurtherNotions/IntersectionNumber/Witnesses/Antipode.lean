/-
Wall intersection numbers in a closed 4-manifold with a fundamental group of two elements.
-/
import Canon.FurtherNotions.IntersectionNumber.Witnesses.OrbitSpace
import Canon.FurtherNotions.IntersectionNumber.Witnesses.SphereProduct
import Canon.FurtherNotions.IntersectionNumber.Witnesses.WallForm

/-!
# The quotient of the product of two spheres by the antipodal maps

The antipodal maps of both factors together are an involution of `S² × S²` without fixed points.  It
preserves the orientation, so the quotient is a closed oriented 4-manifold, and `S² × S²` is its
universal cover.  As the involution acts by `-1` on the second homology, two classes with the
intersection number `m` have the Wall intersection number `m (1 - σ)`, where `σ` is the element of
the fundamental group other than the neutral one.

## Main results

* `FurtherNotions.Wall.SphereProduct.preservesOn_antipode`: the orientation.
* `FurtherNotions.Wall.SphereProduct.exists_isIntersectionNumber_antipode`: the Wall intersection
  numbers.
-/

open AlgebraicTopology CategoryTheory Set TopManifold Topology
open SingularHomology (integralH2 integralH2Map)
open SingularHomology.SphereProduct

noncomputable section

namespace FurtherNotions.Wall.SphereProduct

/-- Some classes have the intersection number `1`, for every orientation. -/
theorem exists_isIntersectionNumber_one (o : Orientation (2 + 2) (Factor × Factor)) :
    ∃ x y, MixedLemmas.IsIntersectionNumber o x y 1 := by
  obtain ⟨l⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  let ε : integralH2 Factor ≃ₗ[ℤ] ℤ := l.trans ULift.moduleEquiv
  obtain ⟨x, hx⟩ := exists_dualClass (k := 2) TopManifold.SphereProduct.isTopologicalManifold
    two_pos (fun _ _ h => notMem_empty _ (TopManifold.SphereProduct.boundary_eq ▸ h)) o
    (ε.toLinearMap ∘ₗ integralH2Map proj₁)
  have h := hx (integralH2Map (first TopManifold.SphereProduct.pole) (ε.symm 1))
  have h1 : ε (integralH2Map proj₁
      (integralH2Map (first TopManifold.SphereProduct.pole) (ε.symm 1))) = 1 := by
    rw [(proj_map _ _).1, LinearEquiv.apply_symm_apply]
  exact ⟨x, _, h1 ▸ h⟩

/-- The antipodal maps of both factors together preserve the orientation. -/
theorem preservesOn_antipode (o : Orientation (2 + 2) (Factor × Factor)) :
    o.PreservesOn o antipode univ := by
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have hN : IsTopologicalManifold (2 + 2) (Factor × Factor) :=
    TopManifold.SphereProduct.isTopologicalManifold
  have : ConnectedSpace ↥(manifoldInterior (2 + 2) (Factor × Factor)) :=
    Subtype.connectedSpace (manifoldInterior_eq_univ_iff.2
      TopManifold.SphereProduct.boundary_eq ▸ isConnected_univ)
  obtain ⟨o₁, h₁⟩ := exists_orientation_preservesOn antipode.isOpenEmbedding o
  rcases orientation_eq_or_eq_neg o₁ o with h | h
  · rwa [h] at h₁
  · obtain ⟨x, y, hxy⟩ := exists_isIntersectionNumber_one o₁
    obtain ⟨Q, -, hQ⟩ := MixedLemmas.exists_bilinForm_isIntersectionNumber hN two_pos o
    have h1 := (hQ _ _ _).1 (hxy.map antipode h₁)
    have h2 := (hQ _ _ _).1 (hxy.neg_orientation h)
    have h3 : ∀ x : integralH2 (Factor × Factor), (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
          (antipode : C(Factor × Factor, Factor × Factor)))).hom x = -x := map_antipode
    rw [h3, h3, _root_.map_neg, _root_.map_neg, LinearMap.neg_apply, neg_neg, ← h2] at h1
    norm_num at h1

/-- **A closed 4-manifold with a fundamental group of two elements**, the quotient of `S² × S²` by
the antipodal maps.  In its universal cover `S² × S²` two classes with the intersection number `m`
have the Wall intersection number `m (1 - σ)`. -/
theorem exists_isIntersectionNumber_antipode : ∃ (X : Type) (_ : TopologicalSpace X)
    (p : C(Factor × Factor, X)) (e₀ : Factor × Factor) (σ : FundamentalGroup.Concat X (p e₀)),
      CompactSpace X ∧ IsTopologicalManifold (2 + 2) X ∧
      (∀ q q', p q = p q' ↔ q' = q ∨ q' = (-q.1, -q.2)) ∧ σ ≠ 1 ∧ (∀ a, a = 1 ∨ a = σ) ∧
      ∀ (o : Orientation (2 + 2) (Factor × Factor)) {x y m},
        MixedLemmas.IsIntersectionNumber o x y m →
          IsIntersectionNumber o p (e₀ := e₀) ⊥ x y (.single 1 m - .single σ m) := by
  have := EuclideanSpace.pathConnectedSpace_sphere 1
  have := TopManifold.SphereProduct.simplyConnectedSpace
  have hE : IsTopologicalManifold (2 + 2) (Factor × Factor) :=
    TopManifold.SphereProduct.isTopologicalManifold
  have hτ : (antipode * antipode : Factor × Factor ≃ₜ Factor × Factor) = 1 :=
    Homeomorph.ext fun q => neg_neg q
  have hfree : ∀ q, antipode q ≠ q := fun q h =>
    ne_neg_of_mem_unit_sphere ℝ q.1 (congrArg Prod.fst h).symm
  obtain ⟨X, _, p, hX, hs, hp, ht, hdeck⟩ := exists_doubleCover hE hτ hfree
  let e₀ : Factor × Factor := (TopManifold.SphereProduct.pole, TopManifold.SphereProduct.pole)
  have hN : (FundamentalGroup.Concat.map p (rfl : p e₀ = p e₀)).range = ⊥ := range_eq_bot
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  let τ : deckTransformations p := ⟨antipode, ht⟩
  have hτ1 : τ ≠ 1 := fun h => hfree e₀ (congrArg (fun ρ : deckTransformations p => ρ.1 e₀) h)
  have hall : ∀ ρ : deckTransformations p, ρ = 1 ∨ ρ = τ := fun ρ =>
    (hdeck ρ.1 ρ.2).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (φ τ)
  have hinj : ∀ a b : FundamentalGroup.Concat X (p e₀),
      (a : FundamentalGroup.Concat X (p e₀) ⧸ (⊥ : Subgroup _)) = b → a = b := fun a b h =>
    inv_mul_eq_one.1 (Subgroup.mem_bot.1 (QuotientGroup.eq.1 h))
  refine ⟨X, _, p, e₀, σ, hs.compactSpace p.continuous, hX, fun q q' => ⟨fun h => ?_, ?_⟩, ?_,
    fun a => ?_, fun o {x y m} h => (isIntersectionNumber_iff hp hs (exists_orientation_base hE hX hp
      hs fun ρ => ?_) hN hφ).2 fun ρ => ?_⟩
  · obtain ⟨ρ, hρ, rfl⟩ := hp.exists_deck q q' h
    exact (hdeck ρ hρ).imp (fun h => congrArg (fun ρ : Factor × Factor ≃ₜ Factor × Factor => ρ q) h)
      fun h => congrArg (fun ρ : Factor × Factor ≃ₜ Factor × Factor => ρ q) h
  · rintro (rfl | rfl)
    exacts [rfl, (congrFun ht q).symm]
  · rintro rfl
    exact hτ1 (φ.injective (hσ.symm.trans (map_one φ).symm))
  · obtain ⟨ρ, hρ⟩ := φ.surjective (a : FundamentalGroup.Concat X (p e₀) ⧸ (⊥ : Subgroup _))
    rcases hall ρ with rfl | rfl
    · exact Or.inl (hinj _ _ (hρ.symm.trans (map_one φ)))
    · exact Or.inr (hinj _ _ (hρ.symm.trans hσ.symm))
  · rcases hall ρ with rfl | rfl
    exacts [preservesOn_id o univ, preservesOn_antipode o]
  · have h1 : (1 : FundamentalGroup.Concat X (p e₀) ⧸ (⊥ : Subgroup _)) ≠ φ τ := fun h =>
      hτ1 (φ.injective (h.symm.trans (map_one φ).symm))
    rw [hσ]
    rcases hall ρ with rfl | rfl
    · rw [map_one]
      simpa [h1.symm] using (push_id y).symm ▸ h
    · have h2 := h.zsmul_right (-1)
      rw [neg_one_zsmul, ← map_antipode y] at h2
      simpa [h1] using h2

end FurtherNotions.Wall.SphereProduct
