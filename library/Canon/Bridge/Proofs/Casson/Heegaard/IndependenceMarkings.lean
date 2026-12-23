/-
All markings of a Heegaard splitting induce the same orientations of the loci.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.IndependenceFoxSum
import Canon.Bridge.Proofs.Casson.Heegaard.IndependencePresentation
import Canon.Bridge.Proofs.Casson.Heegaard.LocusSymplectic
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingChoice
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingCompare
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change

/-!
# Markings induce the same orientations

Two markings differ by an automorphism that keeps the word of the surface and a conjugation. It
keeps the symplectic form, and has determinant one on first homology, so the changes of the free
bases of the two handlebodies have determinants of the same sign.

## Main results

* `Bridge.isSymplecticOrientation_of_isMarking`
* `Bridge.isPresentationOrientation_pair_of_isMarking`
* `Bridge.exists_orientations_of_isMarking`: orientations that follow all markings exist.
-/

noncomputable section

open Function SU2Rep
open Casson.IsCassonOrientation
open Canon.CassonHeegaard (exponentMatrix)
open scoped Manifold ContDiff

namespace Bridge

/-- Conjugation does not change exponent sums. -/
theorem exponentMatrix_conj {ι κ : Type*} [DecidableEq κ] (w : ι → FreeGroup κ)
    (k : FreeGroup κ) : exponentMatrix (fun j => k * w j * k⁻¹) = exponentMatrix w := by
  ext i l
  simp [exponentMatrix]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ}
  [T2Space M] {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂} {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}
  {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ} {hψ' : x₀ ∈ puncturedSurface H₁ H₂ ψ'}
  {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))} {ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ ψ'))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ') ⟨x₀, hψ'⟩)}
  {x₁ x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}

/-- A marking gives the same symplectic orientation as any other. -/
theorem isSymplecticOrientation_of_isMarking (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hm' : IsMarking o H₁ H₂ x₀ hx₀ ψ' hψ' ℓ' c' x₁' x₂') {n : ℕ}
    [HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) n]
    {oS : Manifold.Orientation (𝓡 n)
      (irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))}
    (h : IsSymplecticOrientation
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (evenTerms c i))
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hψ⟩ (oddTerms c i)) oS) :
    IsSymplecticOrientation
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ'), ↥(H₁ ∩ H₂))) ⟨x₀, hψ'⟩ (evenTerms c' i))
      (fun i => FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ'), ↥(H₁ ∩ H₂))) ⟨x₀, hψ'⟩ (oddTerms c' i)) oS := by
  obtain ⟨hab, hall⟩ := h
  have hab' := isStandardGenerators_of_isMarking hs hm'
  obtain ⟨s, a, hsR, hj⟩ := exists_relatorEquiv_of_isMarking hs hm hm'
  have h0 : ∀ i : Fin g, (pairIdx g).symm (i, 0) = ⟨2 * (i : ℕ), by omega⟩ := fun i =>
    (pairIdx g).symm_apply_eq.2 (pairIdx_even i).symm
  have h1 : ∀ i : Fin g, (pairIdx g).symm (i, 1) = ⟨2 * (i : ℕ) + 1, by omega⟩ := fun i =>
    (pairIdx g).symm_apply_eq.2 (pairIdx_odd i).symm
  have key : ∀ ρ u v, goldmanPairing hab' ρ u v = goldmanPairing hab ρ u v := fun ρ u v => by
    refine goldmanForm_eq_of_relatorEquiv hab.commutatorProd_eq_one s.toMonoidHom hsR a
      (fun j => ?_) u.2 v.2
    refine Eq.trans ?_ ((hj j).trans ?_)
    · obtain ⟨i, e⟩ := j
      fin_cases e <;> simp [evenTerms, oddTerms, h0, h1]
    · refine congrArg (fun f => a * f * a⁻¹) ?_
      refine DFunLike.congr_fun (congrArg FreeGroup.lift (funext fun k => ?_))
        (s (FreeGroup.of j))
      obtain ⟨i, e⟩ := k
      fin_cases e <;> simp [evenTerms, oddTerms, h0, h1]
  have e : ∀ ρ (γ : Fin n → _), IsPositiveSymplecticFrame hab' ρ γ ↔
      IsPositiveSymplecticFrame hab ρ γ := fun ρ γ =>
    ⟨fun ⟨f, h, hd⟩ => ⟨f, (Matrix.ext fun i j => (key ρ (f i) (f j)).symm).trans h, hd⟩,
      fun ⟨f, h, hd⟩ => ⟨f, (Matrix.ext fun i j => key ρ (f i) (f j)).trans h, hd⟩⟩
  refine ⟨hab', fun ρ hρ => ?_⟩
  obtain ⟨⟨γ, hγ⟩, hp⟩ := hall ρ hρ
  exact ⟨⟨γ, (e ρ γ).2 hγ⟩, fun γ hγ => hp γ ((e ρ γ).1 hγ)⟩

/-- The changes of the two free bases between markings have determinants of one sign. -/
theorem det_changeWords_mul_pos (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hm' : IsMarking o H₁ H₂ x₀ hx₀ ψ' hψ' ℓ' c' x₁' x₂') :
    0 < (exponentMatrix (changeWords x₁' x₁)).det * (exponentMatrix (changeWords x₂' x₂)).det := by
  obtain ⟨s, a, hsR, hj⟩ := exists_relatorEquiv_of_isMarking hs hm hm'
  set J : C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  set J' : C(↥(puncturedSurface H₁ H₂ ψ'), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  set K₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  set K₂ : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨Set.inclusion fun _ hy => hy.2, continuous_inclusion fun _ hy => hy.2⟩
  set I₁ := FundamentalGroup.map K₁ ⟨x₀, hx₀⟩
  set I₂ := FundamentalGroup.map K₂ ⟨x₀, hx₀⟩
  set Y := fun k : Fin g × Fin 2 =>
    FundamentalGroup.map J ⟨x₀, hψ⟩ (c ((pairIdx g).symm k))
  set v := fun j : Fin g × Fin 2 => s (FreeGroup.of j)
  set w₁ := fun k => x₁.repr (I₁ (Y k))
  set w₂ := fun k => x₂.repr (I₂ (Y k))
  set w₁' := fun k => x₁'.repr (I₁ (FundamentalGroup.map J' ⟨x₀, hψ'⟩ (c' ((pairIdx g).symm k))))
  set w₂' := fun k => x₂'.repr (I₂ (FundamentalGroup.map J' ⟨x₀, hψ'⟩ (c' ((pairIdx g).symm k))))
  have hlift : ∀ {G : Type} [Group G] (x x' : FreeGroupBasis (Fin g) G)
      (I : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩ →* G) z,
      FreeGroup.lift (changeWords x' x) (FreeGroup.lift (fun k => x.repr (I (Y k))) z) =
        x'.repr (I (FreeGroup.lift Y z)) := fun x x' I z => by
    have hσ : FreeGroup.lift (changeWords x' x) = (x.repr.symm.trans x'.repr).toMonoidHom :=
      FreeGroup.ext_hom _ _ fun i => by simp [changeWords_eq]
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift (changeWords x' x)).comp (FreeGroup.lift fun k => x.repr (I (Y k))))
      ((x'.repr.toMonoidHom.comp I).comp (FreeGroup.lift Y)) fun i => ?_) z
    simp [hσ]
  have hE₁ : exponentMatrix w₁' =
      exponentMatrix fun j => FreeGroup.lift (changeWords x₁' x₁) (FreeGroup.lift w₁ (v j)) := by
    conv_rhs => rw [← exponentMatrix_conj _ (x₁'.repr (I₁ a))]
    congr 1
    funext j
    rw [hlift x₁ x₁' I₁]
    refine (congrArg (fun t => x₁'.repr (I₁ t)) (hj j)).trans ?_
    simp only [map_mul, map_inv]
    rfl
  have hE₂ : exponentMatrix w₂' =
      exponentMatrix fun j => FreeGroup.lift (changeWords x₂' x₂) (FreeGroup.lift w₂ (v j)) := by
    conv_rhs => rw [← exponentMatrix_conj _ (x₂'.repr (I₂ a))]
    congr 1
    funext j
    rw [hlift x₂ x₂' I₂]
    refine (congrArg (fun t => x₂'.repr (I₂ t)) (hj j)).trans ?_
    simp only [map_mul, map_inv]
    rfl
  have hD : 0 < (Canon.CassonHeegaard.homologyMatrix w₁ w₂).det := by
    rw [← det_homologyMatrix_eq c x₁ x₂ _ _ w₁ w₂ (fun q => ?_) (fun q => ?_)]
    · exact hm.2.2.2
    · simp only [w₁, Y, Equiv.symm_apply_apply]
      exact congrArg x₁.repr (Canon.fundamentalGroup_map_comp K₁ J _)
    · simp only [w₂, Y, Equiv.symm_apply_apply]
      exact congrArg x₂.repr (Canon.fundamentalGroup_map_comp K₂ J _)
  have hD' : 0 < (Canon.CassonHeegaard.homologyMatrix w₁' w₂').det := by
    rw [← det_homologyMatrix_eq c' x₁' x₂' _ _ w₁' w₂' (fun q => ?_) (fun q => ?_)]
    · exact hm'.2.2.2
    · simp only [w₁', Equiv.symm_apply_apply]
      exact congrArg x₁'.repr (Canon.fundamentalGroup_map_comp K₁ J' _)
    · simp only [w₂', Equiv.symm_apply_apply]
      exact congrArg x₂'.repr (Canon.fundamentalGroup_map_comp K₂ J' _)
  rw [Canon.CassonHeegaard.homologyMatrix_eq, hE₁, hE₂,
    ← Canon.CassonHeegaard.homologyMatrix_eq,
    Canon.CassonHeegaard.det_homologyMatrix_changeGenerators,
    Canon.CassonHeegaard.det_homologyMatrix_changeMarking,
    show (exponentMatrix v).det = 1 from det_exponentMatrix_eq_one s.toMonoidHom hsR,
    mul_one] at hD'
  exact (pos_iff_pos_of_mul_pos hD').2 hD

/-- A marking induces the same pair of orientations as any other, up to reversing both. -/
theorem isPresentationOrientation_pair_of_isMarking
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    (hm' : IsMarking o H₁ H₂ x₀ hx₀ ψ' hψ' ℓ' c' x₁' x₂')
    [HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩))}
    (h₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (h₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂) :
    IsPresentationOrientation x₁' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
        IsPresentationOrientation x₂' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
      IsPresentationOrientation x₁' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
        IsPresentationOrientation x₂' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂) := by
  rcases mul_pos_iff.1 (det_changeWords_mul_pos hs hm' hm) with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩
  · exact Or.inl ⟨(isPresentationOrientation_basisChange x₁ x₁' h₁).1 p₁,
      (isPresentationOrientation_basisChange x₂ x₂' h₂).1 p₂⟩
  · exact Or.inr ⟨(isPresentationOrientation_basisChange x₁ x₁' h₁).2 p₁,
      (isPresentationOrientation_basisChange x₂ x₂' h₂).2 p₂⟩

/-- Orientations that follow every marking exist. -/
theorem exists_orientations_of_isMarking (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    [HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)] :
    ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
        (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)))
      (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
        (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)))
      (oS : Manifold.Orientation (𝓡 (6 * g - 6))
        (irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))),
      ∀ (ψ' : EuclideanSpace ℝ (Fin 3) → M) (hψ' : x₀ ∈ puncturedSurface H₁ H₂ ψ')
        (ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ ψ')))
        (c' : FreeGroupBasis (Fin (2 * g))
          (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ') ⟨x₀, hψ'⟩))
        (x₁' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
        (x₂' : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
        IsMarking o H₁ H₂ x₀ hx₀ ψ' hψ' ℓ' c' x₁' x₂' →
          (IsPresentationOrientation x₁' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
              IsPresentationOrientation x₂' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∨
            IsPresentationOrientation x₁' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₁) ∧
              IsPresentationOrientation x₂' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o₂)) ∧
            IsSymplecticOrientation
              (fun i => FundamentalGroup.map
                ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
                ⟨x₀, hψ'⟩ (evenTerms c' i))
              (fun i => FundamentalGroup.map
                ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
                ⟨x₀, hψ'⟩ (oddTerms c' i))
              oS := by
  obtain ⟨o₁, h₁⟩ := Casson.exists_isPresentationOrientation x₁
  obtain ⟨o₂, h₂⟩ := Casson.exists_isPresentationOrientation x₂
  obtain ⟨oS, hS⟩ := Casson.exists_isSymplecticOrientation
    (isStandardGenerators_of_isMarking hs hm)
  exact ⟨o₁, o₂, oS, fun _ _ _ _ _ _ hm' =>
    ⟨isPresentationOrientation_pair_of_isMarking hs hm hm' h₁ h₂,
      isSymplecticOrientation_of_isMarking hs hm hm' ⟨hS.1, hS.2⟩⟩⟩

/-- A Heegaard splitting of a homology sphere has orientations of its loci that follow Casson's
conventions, when the loci are manifolds in trace coordinates. -/
theorem exists_isCassonOrientation (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (o : Manifold.Orientation (𝓡 3) M)
    (hx₀ : x₀ ∈ H₁ ∩ H₂)
    [c₁ : HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [c₂ : HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [cS : HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩) (6 * g - 6)] :
    ∃ (o₁ :
        Manifold.Orientation (𝓡 (3 * g - 3))
          (irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)))
      (o₂ :
        Manifold.Orientation (𝓡 (3 * g - 3))
          (irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)))
      (oS :
        Manifold.Orientation (𝓡 (6 * g - 6))
          (irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))),
      Casson.IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS := by
  obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, -, hm, -⟩ :=
    exists_isMarking_heegaardMarking hM hs o x₀ hx₀
  obtain ⟨o₁, o₂, oS, h⟩ := exists_orientations_of_isMarking hs hm
  exact ⟨o₁, o₂, oS, hM, ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩, h⟩

end Bridge
