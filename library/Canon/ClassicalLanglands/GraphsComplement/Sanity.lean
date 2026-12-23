import Canon.ClassicalLanglands.GraphsComplement
import Canon.ClassicalLanglands.GraphNeighbourhood
import Canon.Lemmas.FurtherNotions.GraphsComplement.AffineLine

/-!
# Tests of the complement of the graphs

Besides the general tests, two examples are computed.

* Points `aᵢ` of the affine line that move over `Spec R`: their graphs are missed where the product
  of the functions `t - aᵢ` is invertible, so another moving point `b` misses them over the part of
  `Spec R` where the differences `b - aᵢ` are invertible, and meets them where it collides with one.
* One of the two points of `Spec (ℚ × ℚ)`: the complement contains the other point and misses the
  first, so it is a proper non-empty open.
-/

namespace ClassicalLanglands.GraphsComplementSanity

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]

/-- The empty family is missed everywhere. -/
theorem graphsComplementOpens_empty (x : PEmpty.{v + 1} → (S ⟶ X)) :
    graphsComplementOpens x = ⊤ := by
  refine TopologicalSpace.Opens.ext ?_
  change ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom))ᶜ = Set.univ
  simp [graphsIdeal]

variable [IsSeparated X.hom]

/-- A graph avoids the complement. -/
theorem graph_avoids (x : ι → (S ⟶ X)) (i : ι) (s : S.left) :
    (pullback.lift (x i).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom) s ∉
      graphsComplementOpens x := fun h ↦
  (mem_graphsComplementOpens x _).mp h i ⟨s, rfl⟩

/-- For the universal point, which moves over `S = X`, the complement is that of the diagonal. -/
theorem graphsComplementOpens_id :
    (graphsComplementOpens fun _ : Unit ↦ 𝟙 X : Set ↑(pullback X.hom X.hom)) =
      (Set.range (pullback.diagonal X.hom))ᶜ := by
  ext p
  simp [mem_graphsComplementOpens, pullback.diagonal]

/-- Two families are missed exactly where each of them is. -/
theorem graphsComplementOpens_sum (x : ι → (S ⟶ X)) (y : κ → (S ⟶ X)) :
    graphsComplementOpens (Sum.elim x y) = graphsComplementOpens x ⊓ graphsComplementOpens y := by
  refine TopologicalSpace.Opens.ext (Set.ext fun p ↦ ?_)
  simp [mem_graphsComplementOpens, Sum.forall]

/-- Relabelling along a surjection keeps the complement. -/
theorem graphsComplementOpens_surjective (φ : ι → κ) (hφ : Function.Surjective φ)
    (x : κ → (S ⟶ X)) : graphsComplementOpens (x ∘ φ) = graphsComplementOpens x := by
  refine le_antisymm (fun p hp ↦ ?_) (graphsComplementOpens_le_comp φ x)
  rw [mem_graphsComplementOpens] at hp ⊢
  intro j
  obtain ⟨i, rfl⟩ := hφ j
  exact hp i

/-- A family of points `(g, y)` of `X × S` lands in the complement exactly when it lies off the
graphs. -/
theorem mem_iff_liesOffGraphs {T : Over B} (x : ι → (S ⟶ X)) (g : T ⟶ S) (y : T ⟶ X) :
    (∀ t : T.left, (pullback.lift y.left g.left (by simp) : T.left ⟶ pullback X.hom S.hom) t ∈
        graphsComplementOpens x) ↔
      LiesOffGraphs (fun i ↦ (x i).left) g.left y.left := by
  simp only [mem_graphsComplementOpens]
  refine forall₂_congr fun t i ↦ not_congr ?_
  let q : Spec (T.left.residueField t) ⟶ pullback X.hom S.hom :=
    T.left.fromSpecResidueField t ≫ pullback.lift y.left g.left (by simp)
  let σ : S.left ⟶ pullback X.hom S.hom := pullback.lift (x i).left (𝟙 S.left) (by simp)
  have hq : ∀ z, q z = (pullback.lift y.left g.left (by simp) :
      T.left ⟶ pullback X.hom S.hom) t := fun z ↦ by simp [q]
  constructor
  · intro h
    have : IsClosedImmersion (σ ≫ pullback.snd X.hom S.hom) := by
      rw [pullback.lift_snd]; infer_instance
    have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ (pullback.snd X.hom S.hom)
    have : Surjective (pullback.fst q σ) := by
      rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst,
        Set.eq_univ_iff_forall]
      intro z
      rw [Set.mem_preimage, hq]
      exact h
    have : IsIso (pullback.fst q σ) := isIso_of_isClosedImmersion_of_surjective _
    have hl : q = (inv (pullback.fst q σ) ≫ pullback.snd q σ) ≫ σ := by
      rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    have h₁ := hl =≫ pullback.fst X.hom S.hom
    have h₂ := hl =≫ pullback.snd X.hom S.hom
    simp only [q, σ, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
      at h₁ h₂
    rw [h₁, reassoc_of% h₂]
  · intro h
    have e : q = (T.left.fromSpecResidueField t ≫ g.left) ≫ σ :=
      pullback.hom_ext
        (by simp only [q, σ, Category.assoc, pullback.lift_fst]; exact h)
        (by simp only [q, σ, Category.assoc, pullback.lift_snd, Category.comp_id])
    rw [← hq default, e]
    exact ⟨_, rfl⟩

noncomputable section AffineLine

open Polynomial

variable (k : Type u) {R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The affine line. -/
abbrev affineLine : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))

/-- The point `a` of the affine line, moving over the spectrum of the ring in which `a` lies. -/
def movingPoint (a : R) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) ⟶ affineLine k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (aeval (R := k) a).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (aeval (R := k) a).comp_algebraMap)

/-- Moving points `aᵢ` of the affine line are missed where the product of the functions `t - aᵢ` is
invertible. -/
theorem graphsComplementOpens_movingPoint {ι : Type v} [Fintype ι] (a : ι → R) :
    graphsComplementOpens (fun i ↦ movingPoint k (a i)) = Scheme.basicOpen _
      (∏ i, ((pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
          (Spec.map (CommRingCat.ofHom (algebraMap k R)))).appTop
            ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X) -
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
          (Spec.map (CommRingCat.ofHom (algebraMap k R)))).appTop
            ((Scheme.ΓSpecIso (.of R)).inv (a i)))) :=
  graphsComplementOpens_affineLine a _ fun _ ↦ rfl

/-- The moving point `b` of the affine line misses the moving points `aᵢ` exactly where all the
differences `b - aᵢ` are invertible. -/
theorem preimage_graph_movingPoint {ι : Type v} [Fintype ι] (a : ι → R) (b : R) :
    (pullback.lift (movingPoint k b).left (𝟙 _) ((Over.w _).trans (Category.id_comp _).symm) :
      Spec (.of R) ⟶ pullback (affineLine k).hom (Spec.map (CommRingCat.ofHom (algebraMap k R))))
        ⁻¹ᵁ graphsComplementOpens (fun i ↦ movingPoint k (a i)) =
      PrimeSpectrum.basicOpen (∏ i, (b - a i)) := by
  let ψ := (Scheme.ΓSpecIso (.of R)).inv
  let p := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
    (Spec.map (CommRingCat.ofHom (algebraMap k R)))
  let q := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
    (Spec.map (CommRingCat.ofHom (algebraMap k R)))
  let σ : Spec (.of R) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    pullback.lift (movingPoint k b).left (𝟙 _) ((Over.w _).trans (Category.id_comp _).symm)
  have hfst : σ.appTop (p.appTop ((Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X)) = ψ b := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_fst]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (aeval (R := k) b).toRingHom)) Polynomial.X).symm.trans
        (congrArg ψ (aeval_X (R := k) b))
  have hsnd (r : R) : σ.appTop (q.appTop (ψ r)) = ψ r := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_snd]
    rfl
  rw [graphsComplementOpens_movingPoint]
  refine (Scheme.preimage_basicOpen_top σ _).trans (Eq.trans ?_ (basicOpen_eq_of_affine _))
  refine congrArg (Spec (.of R)).basicOpen ((map_prod σ.appTop.hom _ _).trans
    ((Finset.prod_congr rfl fun i _ ↦ ?_).trans (map_prod ψ.hom (fun i ↦ b - a i) _).symm))
  exact (map_sub σ.appTop.hom _ _).trans ((congrArg₂ (· - ·) hfst (hsnd (a i))).trans
    (map_sub ψ.hom b (a i)).symm)

end AffineLine

noncomputable section TwoPoints

/-- The rational point as a scheme over itself. -/
abbrev rationalPoint : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))

/-- Two rational points: the spectrum of `ℚ × ℚ`. -/
abbrev twoPoints : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))))

/-- The point of the first factor. -/
abbrev firstPoint : rationalPoint ⟶ twoPoints :=
  Over.homMk (Spec.map (CommRingCat.ofHom (RingHom.fst ℚ ℚ))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp]
    exact Spec.map_id _)

/-- The point of the second factor. -/
abbrev secondPoint : rationalPoint ⟶ twoPoints :=
  Over.homMk (Spec.map (CommRingCat.ofHom (RingHom.snd ℚ ℚ))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp]
    exact Spec.map_id _)

instance : IsSeparated twoPoints.hom :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))))

/-- The second point lies in the complement of the first. -/
theorem secondPoint_mem (s : rationalPoint.left) :
    (pullback.lift secondPoint.left (𝟙 rationalPoint.left)
        ((Over.w secondPoint).trans (Category.id_comp _).symm) :
        rationalPoint.left ⟶ pullback twoPoints.hom rationalPoint.hom) s ∈
      graphsComplementOpens fun _ : Unit ↦ firstPoint := by
  rw [mem_graphsComplementOpens]
  rintro - ⟨t, ht⟩
  have h := congrArg (pullback.fst twoPoints.hom rationalPoint.hom) ht
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst, pullback.lift_fst] at h
  have hne : ((1, 0) : ℚ × ℚ) ∈
      (PrimeSpectrum.comap (RingHom.snd ℚ ℚ) s : PrimeSpectrum (ℚ × ℚ)).asIdeal :=
    Ideal.mem_comap.2 (Ideal.zero_mem (s : PrimeSpectrum ℚ).asIdeal)
  have hfst : ((1, 0) : ℚ × ℚ) ∉
      (PrimeSpectrum.comap (RingHom.fst ℚ ℚ) t : PrimeSpectrum (ℚ × ℚ)).asIdeal := fun h1 ↦
    (t : PrimeSpectrum ℚ).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_comap.1 h1))
  exact hfst ((congrArg PrimeSpectrum.asIdeal h).symm ▸ hne)

/-- The complement of the first point is neither empty nor everything. -/
theorem graphsComplementOpens_firstPoint :
    (graphsComplementOpens fun _ : Unit ↦ firstPoint) ≠ ⊥ ∧
      (graphsComplementOpens fun _ : Unit ↦ firstPoint) ≠ ⊤ := by
  let s : rationalPoint.left := (⊥ : PrimeSpectrum ℚ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((le_of_eq h) (secondPoint_mem s)).elim
  · exact graph_avoids (fun _ : Unit ↦ firstPoint) () s (h ▸ trivial)

/-- The complement of the graph of the universal point of two points is neither empty nor
everything: a pair of different points lies in it. -/
theorem graphsComplementOpens_universal :
    (graphsComplementOpens fun _ : Unit ↦ 𝟙 twoPoints) ≠ ⊥ ∧
      (graphsComplementOpens fun _ : Unit ↦ 𝟙 twoPoints) ≠ ⊤ := by
  let s : rationalPoint.left := (⊥ : PrimeSpectrum ℚ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs := secondPoint_mem s
    have e := preimage_graphsComplementOpens firstPoint fun _ : Unit ↦ 𝟙 twoPoints
    simp only [Category.comp_id] at e
    rw [← e, h] at hs
    exact hs
  · exact graph_avoids (fun _ : Unit ↦ 𝟙 twoPoints) () (firstPoint.left s) (h ▸ trivial)

end TwoPoints

end ClassicalLanglands.GraphsComplementSanity
