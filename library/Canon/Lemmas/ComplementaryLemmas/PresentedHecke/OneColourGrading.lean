import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.Rooted
import Canon.RepresentationTheory.Soergel.Diagrammatic.Karoubi

/-!
# Endomorphisms of degree zero in a model with one colour

## Main results

* `ComplementaryLemmas.SoergelCalculus.exists_smul_id_of_mem_deg_zero`: in a graded model with one colour
  in which every morphism is a combination of graphs, the endomorphisms of degree zero of a strand
  are the scalars.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W} {D : P.DiagrammaticHeckeModel cs} (G : D.Grading)

/-- A constant box is a scalar. -/
theorem box_algebraMap (c : k) : (D.gens.box (algebraMap k _ c) : 𝟙_ D.C ⟶ 𝟙_ D.C) = c • 𝟙 _ := by
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; rfl

/-- A homogeneous polynomial is a morphism of its degree. -/
theorem box_mem_deg {i : ℤ} {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ∈ G.deg _ _ i := by
  let b : SymmetricAlgebra k (Dual k h) →ₗ[k] (𝟙_ D.C ⟶ 𝟙_ D.C) := D.gens.box.toLinearMap
  have key (n : ℕ) : LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n ≤
      (G.deg (𝟙_ D.C) (𝟙_ D.C) (2 * n)).comap b := by
    induction n with
    | zero =>
      rintro _ hf
      rw [pow_zero] at hf
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
      change (D.gens.box (algebraMap k _ c) : 𝟙_ D.C ⟶ 𝟙_ D.C) ∈ G.deg _ _ (2 * (0 : ℕ))
      rw [box_algebraMap, Nat.cast_zero, mul_zero]
      exact Submodule.smul_mem _ _ (G.id_mem _)
    | succ n ih =>
      rw [pow_succ, Submodule.mul_le]
      rintro f hf _ ⟨x, rfl⟩
      have := G.comp_mem (G.box_mem x) (ih hf)
      change (D.gens.box (f * SymmetricAlgebra.ι k _ x) : 𝟙_ D.C ⟶ 𝟙_ D.C) ∈
        G.deg _ _ (2 * (n + 1 : ℕ))
      rw [← box_comp_box, Nat.cast_succ, mul_add, mul_one, add_comm]
      exact this
  exact (iSup₂_le fun n hn => hn ▸ key n :
    SymmetricAlgebra.doubledIntGrading k (Dual k h) i ≤ (G.deg _ _ i).comap b) hf

/-- A homogeneous polynomial at the left of an object has its degree. -/
theorem polyLeft_mem_deg {i : ℤ} {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (X : D.C) :
    D.gens.polyLeft f X ∈ G.deg X X i := by
  have h1 := G.tensor_mem (box_mem_deg G hf) (G.id_mem X)
  rw [tensorHom_id] at h1
  simpa [SoergelGenerators.polyLeft] using G.comp_mem (G.unitors_mem X).2.1 (G.comp_mem h1
    (G.unitors_mem X).1)

/-- A homogeneous polynomial at the right of an object has its degree. -/
theorem polyRight_mem_deg {i : ℤ} {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) (X : D.C) :
    D.gens.polyRight f X ∈ G.deg X X i := by
  have h1 := G.tensor_mem (G.id_mem X) (box_mem_deg G hf)
  rw [id_tensorHom] at h1
  simpa [SoergelGenerators.polyRight] using G.comp_mem (G.unitors_mem X).2.2.2 (G.comp_mem h1
    (G.unitors_mem X).2.2.1)

/-- A tree with a single top strand is the strand with two polynomials beside it. -/
theorem grow_endDot_rightUnitor {s : B} (f g : SymmetricAlgebra k (Dual k h)) :
    grow D f _ (D.gens.polyLeft g (D.gens.obj s) ≫ D.gens.endDot s) ≫ (ρ_ _).hom =
      D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.polyRight g (D.gens.obj s) := by
  rw [grow_apply, MonoidalCategory.whiskerLeft_comp, ← polyRight_whiskerRight]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality, reassoc_of% D.counit' s]

omit [Module.Free k h] [Module.Finite k h] in
/-- A homogeneous polynomial that is not constant has positive degree. -/
theorem eq_algebraMap_or_pos {i : ℤ} {f : SymmetricAlgebra k (Dual k h)}
    (hf : f ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    f = 0 ∨ 0 < i ∨ i = 0 ∧ ∃ c, f = algebraMap k _ c := by
  by_cases hi : ∃ n : ℕ, 2 * (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    rcases n.eq_zero_or_pos with rfl | hn
    · refine Or.inr (Or.inr ⟨by simp, ?_⟩)
      have hle : SymmetricAlgebra.doubledIntGrading k (Dual k h) (2 * (0 : ℕ)) ≤ 1 := by
        refine iSup₂_le fun m hm => ?_
        obtain rfl : m = 0 := by omega
        rw [pow_zero]
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (hle hf)
      exact ⟨c, rfl⟩
    · exact Or.inr (Or.inl (by positivity))
  · have : SymmetricAlgebra.doubledIntGrading k (Dual k h) i ≤ ⊥ :=
      iSup₂_le fun n hn => absurd ⟨n, hn⟩ hi
    exact Or.inl ((Submodule.mem_bot _).1 (this hf))

variable (D) in
/-- Putting an endomorphism of the unit at the left of an object. -/
def leftOf (X : D.C) : (𝟙_ D.C ⟶ 𝟙_ D.C) →ₗ[k] (X ⟶ X) where
  toFun b := (λ_ X).inv ≫ b ▷ X ≫ (λ_ X).hom
  map_add' a b := by simp
  map_smul' t b := by simp

variable (D) in
/-- Putting an endomorphism of the unit at the right of an object. -/
def rightOf (X : D.C) : (𝟙_ D.C ⟶ 𝟙_ D.C) →ₗ[k] (X ⟶ X) where
  toFun b := (ρ_ X).inv ≫ X ◁ b ≫ (ρ_ X).hom
  map_add' a b := by simp
  map_smul' t b := by simp

/-- Polynomials at the left add. -/
theorem polyLeft_add (f g : SymmetricAlgebra k (Dual k h)) (X : D.C) :
    D.gens.polyLeft (f + g) X = D.gens.polyLeft f X + D.gens.polyLeft g X :=
  (congrArg (leftOf D X) (map_add D.gens.box f g)).trans (map_add (leftOf D X) _ _)

/-- Polynomials at the right add. -/
theorem polyRight_add (f g : SymmetricAlgebra k (Dual k h)) (X : D.C) :
    D.gens.polyRight (f + g) X = D.gens.polyRight f X + D.gens.polyRight g X :=
  (congrArg (rightOf D X) (map_add D.gens.box f g)).trans (map_add (rightOf D X) _ _)

/-- Constant polynomials beside a strand are scalars. -/
theorem polyLeft_algebraMap (c : k) (X : D.C) :
    D.gens.polyLeft (algebraMap k _ c) X = c • 𝟙 X := by
  rw [SoergelGenerators.polyLeft, box_algebraMap, MonoidalLinear.smul_whiskerRight]
  simp

/-- Constant polynomials at the right are scalars. -/
theorem polyRight_algebraMap (c : k) (X : D.C) :
    D.gens.polyRight (algebraMap k _ c) X = c • 𝟙 X := by
  rw [SoergelGenerators.polyRight, box_algebraMap, MonoidalLinear.whiskerLeft_smul]
  simp

/-- In a model with one colour the endomorphisms of degree zero of a strand are the scalars. -/
theorem exists_smul_id_of_mem_deg_zero {s : B} (hD : trees D s [s] = ⊤)
    {φ : D.gens.obj s ⟶ D.gens.obj s} (hφ : φ ∈ G.deg _ _ 0) : ∃ c : k, φ = c • 𝟙 _ := by
  classical
  let := (G.isInternal (D.gens.obj s) (D.gens.obj s)).chooseDecomposition
  let π : (D.gens.obj s ⟶ D.gens.obj s) →ₗ[k] (D.gens.obj s ⟶ D.gens.obj s) :=
    (G.deg _ _ 0).subtype ∘ₗ DirectSum.component k ℤ _ 0 ∘ₗ
      (DirectSum.decomposeLinearEquiv (G.deg (D.gens.obj s) (D.gens.obj s))).toLinearMap
  have hπ₀ {x} (hx : x ∈ G.deg (D.gens.obj s) (D.gens.obj s) 0) : π x = x :=
    DirectSum.decompose_of_mem_same _ hx
  have hπ {x} {d : ℤ} (hx : x ∈ G.deg (D.gens.obj s) (D.gens.obj s) d) (hd : d ≠ 0) : π x = 0 :=
    DirectSum.decompose_of_mem_ne _ hx hd
  let N : Submodule k (D.gens.obj s ⟶ D.gens.obj s) := (Submodule.span k {𝟙 _}).comap π
  have hl : D.gens.polyLeft 0 (D.gens.obj s) = 0 := by
    simpa using polyLeft_algebraMap (D := D) 0 (D.gens.obj s)
  have hr : D.gens.polyRight 0 (D.gens.obj s) = 0 := by
    simpa using polyRight_algebraMap (D := D) 0 (D.gens.obj s)
  have key (f g : SymmetricAlgebra k (Dual k h)) :
      D.gens.polyLeft f (D.gens.obj s) ≫ D.gens.polyRight g (D.gens.obj s) ∈ N := by
    induction f using DirectSum.Decomposition.inductionOn
      (SymmetricAlgebra.doubledIntGrading k (Dual k h)) with
    | zero =>
      rw [hl, Limits.zero_comp]
      exact zero_mem N
    | add f f' hf hf' =>
      rw [polyLeft_add, Preadditive.add_comp]
      exact add_mem hf hf'
    | @homogeneous i f =>
      induction g using DirectSum.Decomposition.inductionOn
        (SymmetricAlgebra.doubledIntGrading k (Dual k h)) with
      | zero =>
        rw [hr, Limits.comp_zero]
        exact zero_mem N
      | add g g' hg hg' =>
        rw [polyRight_add, Preadditive.comp_add]
        exact add_mem hg hg'
      | @homogeneous j g =>
        have hfg (h0 : i + j ≠ 0) : D.gens.polyLeft (f : SymmetricAlgebra k (Dual k h))
            (D.gens.obj s) ≫ D.gens.polyRight g (D.gens.obj s) ∈ N :=
          Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (hπ (G.comp_mem (polyLeft_mem_deg G f.2 _)
            (polyRight_mem_deg G g.2 _)) h0) (zero_mem (Submodule.span k {𝟙 (D.gens.obj s)})))
        rcases eq_algebraMap_or_pos f.2 with hf | hi | ⟨rfl, c, hc⟩
        · rw [hf, hl, Limits.zero_comp]
          exact zero_mem N
        · rcases eq_algebraMap_or_pos g.2 with hg | hj | ⟨rfl, -⟩
          · rw [hg, hr, Limits.comp_zero]
            exact zero_mem N
          · exact hfg (by omega)
          · exact hfg (by omega)
        · rcases eq_algebraMap_or_pos g.2 with hg | hj | ⟨rfl, c', hc'⟩
          · rw [hg, hr, Limits.comp_zero]
            exact zero_mem N
          · exact hfg (by omega)
          · rw [hc, hc', polyLeft_algebraMap, polyRight_algebraMap, Linear.smul_comp,
              Category.id_comp]
            refine N.smul_mem _ (N.smul_mem _ ?_)
            exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (hπ₀ (G.id_mem _))
              (Submodule.mem_span_singleton_self _))
  have hφ' : π φ ∈ Submodule.span k {𝟙 _} := by
    have h1 : φ ≫ (ρ_ _).inv ∈ trees D s [s] := by rw [hD]; trivial
    have := (Submodule.span_le (p := N.comap (Linear.rightComp k _
      (show D.gens.wordObj [s] ⟶ D.gens.obj s from (ρ_ _).hom)))).2 ?_ h1
    · change (φ ≫ (ρ_ _).inv) ≫ (ρ_ _).hom ∈ N at this
      rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id] at this
    · rintro _ (- | ⟨f, ⟨g⟩⟩)
      change grow D f _ (D.gens.polyLeft g (D.gens.obj s) ≫ D.gens.endDot s) ≫ (ρ_ _).hom ∈ N
      rw [grow_endDot_rightUnitor]
      exact key f g
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hφ'
  exact ⟨c, by rw [← hπ₀ hφ, hc]⟩

end ComplementaryLemmas.SoergelCalculus
