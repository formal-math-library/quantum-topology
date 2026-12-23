/-
The Hirzebruch defect of closed three-manifolds over any model, and of p₁-bordisms without ends.
-/
import Canon.Bordism.P1.DisjointUnion
import Canon.Bordism.P1.Relabel
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.P1.DefectNatural
import Canon.Lemmas.Bordism.P1.Monoidal
import Canon.Lemmas.Bordism.P1.Proofs.HirzebruchDefect

/-!
# The Hirzebruch defect of a bordism without ends

The Hirzebruch defect is defined for manifolds over `ℝ³`.  A closed three-manifold over another
model, as a bordism between surfaces without points, has the defect of any copy over `ℝ³`.

## Main definitions

* `BordismB.hirzebruchDefect`: the defect of a p₁-structure on a closed three-manifold.
* `BordismB.P1Cobordism.defect`: the defect of a bordism without ends.

## Main results

* `BordismB.isHirzebruchDefect_iff_eq`: the defect of a copy over `ℝ³`.
* `BordismB.hirzebruchDefect_comap`, `BordismB.hirzebruchDefect_sum`: diffeomorphisms and disjoint
  unions.
* `BordismB.hirzebruchDefect_eq_of_isAdapted`: the defect from a filling.
* `BordismB.P1Cobordism.defect_eq_of_equiv`, `BordismB.P1Cobordism.defect_sum`: equivalent bordisms
  and disjoint unions.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace BordismB

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {q : Manifold.Orientation I P} {γ : P1Lift q 0}

/-- **The Hirzebruch defect of a p₁-structure on a closed three-manifold** over any model: that of a
copy of the manifold over `ℝ³`. -/
def hirzebruchDefect (γ : P1Lift q 0) : ℝ :=
  Classical.epsilon fun s => ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
    (o : Manifold.Orientation (𝓡 3) M) (ψ : M ≃ₘ^∞⟮𝓡 3, I⟯ P) (hψ : o.Preserves q ψ)
    (hc : ContMDiff (𝓡 3) I 1 ψ), IsHirzebruchDefect (γ.comap hψ hc γ.add_finrank) s

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {s : ℝ}

/-- **The defect of a copy over `ℝ³`.** -/
theorem isHirzebruchDefect_iff_eq [CompactSpace P] (ψ : M ≃ₘ^∞⟮𝓡 3, I⟯ P) (hψ : o.Preserves q ψ)
    (hc : ContMDiff (𝓡 3) I 1 ψ) :
    IsHirzebruchDefect (γ.comap hψ hc γ.add_finrank) s ↔ s = hirzebruchDefect γ := by
  have : CompactSpace M := ψ.symm.toHomeomorph.compactSpace
  have key : ∀ s, IsHirzebruchDefect (γ.comap hψ hc γ.add_finrank) s → s = hirzebruchDefect γ := by
    intro s hs
    obtain ⟨M₀, _, _, _, _, o₀, ψ₀, hψ₀, hc₀, h₀⟩ := Classical.epsilon_spec (p := fun s =>
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (o : Manifold.Orientation (𝓡 3) M) (ψ : M ≃ₘ^∞⟮𝓡 3, I⟯ P) (hψ : o.Preserves q ψ)
        (hc : ContMDiff (𝓡 3) I 1 ψ), IsHirzebruchDefect (γ.comap hψ hc γ.add_finrank) s)
      ⟨s, M, _, ‹_›, _, ‹_›, o, ψ, hψ, hc, hs⟩
    have hφ : o.Preserves o₀ (ψ.trans ψ₀.symm) := hψ.diffeomorph_trans hψ₀.diffeomorph_symm
    have hf : ∀ (f : M → P) (h : o.Preserves q f) (h' : ContMDiff (𝓡 3) I 1 f), f = ψ →
        γ.comap h h' γ.add_finrank = γ.comap hψ hc γ.add_finrank := by
      rintro _ _ _ rfl
      rfl
    have h₁ := h₀.comap (ψ.trans ψ₀.symm) hφ ((ψ.trans ψ₀.symm).contMDiff.of_le (by simp))
    have hφψ : o.Preserves q (ψ₀ ∘ ψ.trans ψ₀.symm) := hφ.diffeomorph_trans hψ₀
    exact (existsUnique_isHirzebruchDefect _).unique hs (((P1Lift.comap_comap γ hφ hψ₀ hφψ _
      hc₀ _ _).trans (hf _ hφψ _ (funext fun x => ψ₀.apply_symm_apply (ψ x)))) ▸ h₁)
  refine ⟨key s, ?_⟩
  rintro rfl
  obtain ⟨s, hs, -⟩ := existsUnique_isHirzebruchDefect (γ.comap hψ hc γ.add_finrank)
  exact key s hs ▸ hs

/-- A closed three-manifold over any model has a copy over `ℝ³`. -/
theorem exists_isHirzebruchDefect_comap [T2Space P] [CompactSpace P] [BoundarylessManifold I P]
    (q : Manifold.Orientation I P) : ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M) (ψ : M ≃ₘ^∞⟮𝓡 3, I⟯ P) (hψ : o.Preserves q ψ)
      (hc : ContMDiff (𝓡 3) I 1 ψ), ∀ γ : P1Lift q 0,
        IsHirzebruchDefect (γ.comap hψ hc γ.add_finrank) (hirzebruchDefect γ) := by
  obtain ⟨M, _, _, _, o, Φ, hΦ⟩ := exists_euclidean_oriented I finrank_euclideanSpace_fin P q
  have : T2Space M := Φ.symm.toHomeomorph.isEmbedding.t2Space
  exact ⟨M, _, this, _, ‹_›, o, Φ.symm, hΦ.diffeomorph_symm, Φ.symm.contMDiff.of_le (by simp),
    fun γ => (isHirzebruchDefect_iff_eq Φ.symm _ _).2 rfl⟩

section Closed

variable [T2Space P] [CompactSpace P] [BoundarylessManifold I P]

/-- Homotopic p₁-structures have the same defect. -/
theorem hirzebruchDefect_eq_of_homotopic {γ' : P1Lift q 0} (h : γ.Homotopic γ') :
    hirzebruchDefect γ = hirzebruchDefect γ' := by
  obtain ⟨M, _, _, _, _, o, ψ, hψ, hc, hd⟩ := exists_isHirzebruchDefect_comap q
  have hb : (𝓡 3).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  exact ((isHirzebruchDefect_iff_eq ψ hψ hc).1
    ((hd γ').of_homotopic (h.comap hψ hc _ (by simp [hb])))).symm

/-- **Diffeomorphisms which preserve orientation respect the defect.** -/
theorem hirzebruchDefect_comap {H' : Type} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} {P' : Type} [TopologicalSpace P']
    [ChartedSpace H' P'] [IsManifold I' ∞ P'] {q' : Manifold.Orientation I' P'}
    (γ' : P1Lift q' 0) (φ : P ≃ₘ^∞⟮I, I'⟯ P') (hφ : q.Preserves q' φ)
    (hφc : ContMDiff I I' 1 φ) :
    hirzebruchDefect (γ'.comap hφ hφc γ'.add_finrank) = hirzebruchDefect γ' := by
  have : CompactSpace P' := φ.toHomeomorph.compactSpace
  obtain ⟨M, _, _, _, _, o, ψ, hψ, hc, hd⟩ := exists_isHirzebruchDefect_comap q
  refine (isHirzebruchDefect_iff_eq (ψ.trans φ) (hψ.diffeomorph_trans hφ)
    ((ψ.trans φ).contMDiff.of_le (by simp))).1 ?_
  have h := hd (γ'.comap hφ hφc γ'.add_finrank)
  have e := P1Lift.comap_comap γ' hψ hφ (hψ.diffeomorph_trans hφ) hc hφc γ'.add_finrank
    γ'.add_finrank
  exact e ▸ h

/-- **The defect is additive** under disjoint unions. -/
theorem hirzebruchDefect_sum {P' : Type} [TopologicalSpace P'] [ChartedSpace H P']
    [IsManifold I ∞ P'] [T2Space P'] [CompactSpace P'] [BoundarylessManifold I P']
    {q' : Manifold.Orientation I P'} (γ : P1Lift q 0) (γ' : P1Lift q' 0) :
    hirzebruchDefect (γ.sum γ') = hirzebruchDefect γ + hirzebruchDefect γ' := by
  obtain ⟨M, _, _, _, _, o, ψ, hψ, hc, hd⟩ := exists_isHirzebruchDefect_comap q
  obtain ⟨M', _, _, _, _, o', ψ', hψ', hc', hd'⟩ := exists_isHirzebruchDefect_comap q'
  have h := (hd γ).sum (hd' γ')
  rw [← P1Lift.comap_sum γ γ' hψ hψ' (hψ.sumMap hψ') hc hc'
    ((ψ.sumCongrModel ψ').contMDiff.of_le (by simp))] at h
  exact ((isHirzebruchDefect_iff_eq (ψ.sumCongrModel ψ') _ _).1 h).symm

/-- **The defect from a filling.** -/
theorem hirzebruchDefect_eq_of_isAdapted [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]
    {γ' : P1Lift q 0} (h : γ.Homotopic γ') {hγ : P1Lift.IsSmoothFamily fun _ : ℝ => γ'}
    {W : Bounding I P q} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {D : TangentData ((𝓡∂ 1).prod I) W.carrier ((Fin 4 → ℂ) × G)} {R : ℝ}
    (hR : 0 < R) (hD : D.IsAdapted hγ R) {n : ℤ} (hn : IsSignature 1 W.orientation n) :
    hirzebruchDefect γ = integral ((𝓡∂ 1).prod I) W.orientation D.form - 3 * (n : ℝ) := by
  obtain ⟨M, _, _, _, _, o, ψ, hψ, hc, hd⟩ := exists_isHirzebruchDefect_comap q
  have : CompactSpace M := ψ.symm.toHomeomorph.compactSpace
  rw [hirzebruchDefect_eq_of_homotopic h]
  have hs : IsSmoothP1 (γ'.comap hψ hc γ'.add_finrank) :=
    P1Lift.isSmoothFamily_const_iff.1 (hγ.of_eq ψ.contMDiff fun _ _ _ => rfl)
  have hψs : q.Preserves q (ψ ∘ ψ.symm) := hψ.diffeomorph_symm.diffeomorph_trans hψ
  have hid : ∀ (f : P → P) (h : q.Preserves q f) (h' : ContMDiff I I 1 f), f = id →
      γ'.comap h h' γ'.add_finrank = γ' := by
    rintro _ _ _ rfl
    exact γ'.comap_id _ _
  have e := (P1Lift.comap_comap γ' hψ.diffeomorph_symm hψ hψs
    (ψ.symm.contMDiff.of_le (by simp)) hc γ'.add_finrank γ'.add_finrank).trans
    (hid _ hψs _ (funext ψ.apply_symm_apply))
  exact ((isHirzebruchDefect_iff_eq ψ hψ hc).1 (isHirzebruchDefect_of_diffeomorph hs ψ.symm
    hψ.diffeomorph_symm (fun x v => congrArg (fun β : P1Lift q 0 => β.toFun x (0, v)) e.symm)
    hR hD hn)).symm

end Closed

namespace P1Cobordism

variable {M N : P1Surface}

/-- **The Hirzebruch defect of a bordism without ends**, a closed three-manifold. -/
def defect (W : P1Cobordism M N) : ℝ := hirzebruchDefect W.p1Structure

/-- Relabelling the incoming end does not change the defect. -/
theorem defect_relabelIn {M' : P1Surface} (W : P1Cobordism M N)
    (f : M'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.manifold.carrier) (hf : M'.Preserves M f) :
    (W.relabelIn f hf).defect = W.defect := rfl

/-- Relabelling the outgoing end does not change the defect. -/
theorem defect_relabelOut {N' : P1Surface} (W : P1Cobordism M N)
    (g : N.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.manifold.carrier) (hg : N.Preserves N' g) :
    (W.relabelOut g hg).defect = W.defect := rfl

variable [IsEmpty M.manifold.carrier] [IsEmpty N.manifold.carrier]

/-- Equivalent bordisms have the same defect. -/
theorem defect_eq_of_equiv {W W' : P1Cobordism M N} (h : W.Equiv W') : W.defect = W'.defect := by
  obtain ⟨ψ, hψ, -, -, φ, hφ, h⟩ := h
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  rw [defect, hirzebruchDefect_eq_of_homotopic h, P1Lift.eq_comap hψ hc hφ]
  exact hirzebruchDefect_comap _ ψ hψ hc

/-- The defect of a disjoint union. -/
theorem defect_sum {M' N' : P1Surface} [IsEmpty M'.manifold.carrier] [IsEmpty N'.manifold.carrier]
    (W : P1Cobordism M N) (W' : P1Cobordism M' N') : (W.sum W').defect = W.defect + W'.defect :=
  hirzebruchDefect_sum _ _

end P1Cobordism

end BordismB

end
