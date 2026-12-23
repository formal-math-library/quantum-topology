/-
The spectral sequence from Khovanov cohomology to unreduced singular instanton homology, from its
analytic inputs.
-/
import Canon.InstantonFloer.CubeSpectralSequence.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.GaugeAnalysis.CubePages
import Canon.Lemmas.InstantonFloer.MeridianExists
import Canon.Lemmas.Khovanov.TotalHomology

/-!
# The spectral sequence of the cube of resolutions from its inputs

The ball, the diagram, the two pages and the convergence are supplied, so the statement follows
from: auxiliary data and tangent fields, cubes of resolutions, the isomorphism of the first page
with the Khovanov complex, and a cube complex that squares to zero and computes `I♯`.

Kronheimer and Mrowka, *Khovanov homology is an unknot-detector*, Sections 6 to 8.

## Main results

* `GaugeAnalysis.exists_spectralSequence_khovanov_unreducedHomology_of_inputs`
-/

open scoped Manifold Quaternion

noncomputable section

namespace GaugeAnalysis

open SingularInstanton CubePages

/-- Along an edge of the cube the value of the edges is taken. -/
theorem edgeCase_update {N : ℕ} {α : Type*} {u : Fin N → Fin 2} {i : Fin N} (h : u i = 0)
    (a b : α) : edgeCase (Function.update u i 1) u a b = a := by
  have hd : differing (Function.update u i 1) u = {i} := by
    ext k
    rcases eq_or_ne k i with rfl | hk <;> simp [differing, *]
  simp [edgeCase, hd]

/-- A cube complex that squares to zero has the first differential of the cube of resolutions on
its first page, and its spectral sequence converges. -/
theorem exists_firstPage_of_isCubeComplex {P : Diagram.PD} {o : P.Orientation}
    (X : ResolutionCubeData P o) {C : Type} [AddCommGroup C] {d : C →ₗ[ℤ] C} (hd : d ∘ₗ d = 0)
    {F : ℤ → Submodule ℤ C} (hX : X.IsCubeComplex d F) :
    (∀ q, F (q + 1) ≤ F q) ∧ FilteredComplex.Converges d d F F F ∧
      ∃ e : (DirectSum ℤ fun q => FilteredComplex.page d d F F F 1 q) ≃+
          DirectSum (Fin P.numCrossings → Fin 2) fun v =>
            unreducedHomology (X.ball v) (X.aux v) (X.field v),
        ∀ (q : ℤ) (x : FilteredComplex.page d d F F F 1 q),
          e (DirectSum.of (fun q => FilteredComplex.page d d F F F 1 q) (q + 1)
              (FilteredComplex.pageDifferential d d d F F F F hd hd 1 q x)) =
            X.firstDifferential
              (e (DirectSum.of (fun q => FilteredComplex.page d d F F F 1 q) q x)) := by
  obtain ⟨-, ε, f, χ, hε, -, -, hC⟩ := hX
  obtain ⟨e, H⟩ := exists_exhibits hC
  refine ⟨H.succ_le, converges H hd, ?_⟩
  obtain ⟨φ, hφ⟩ := exists_firstPage H hε hd
  refine ⟨φ, fun q x => (hφ q x).trans ?_⟩
  refine DFunLike.congr_fun ?_ _
  show cubeDifferential _ _ = cubeDifferential _ _
  congr 1
  funext u i hi
  show inducedHom _ _ (edgeCase _ _ _ _) = _
  rw [edgeCase_update hi]
  rfl

/-- The homologies of conjugate endomorphisms are isomorphic. -/
theorem nonempty_kerQuotient_addEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (δ : A →+ A) (L : B →ₗ[ℤ] B) (e : A ≃+ B) (he : ∀ x, e (δ x) = L (e x)) :
    Nonempty ((↥δ.ker ⧸ δ.range.addSubgroupOf δ.ker) ≃+
      (↥(LinearMap.ker L) ⧸ (LinearMap.range L).submoduleOf (LinearMap.ker L))) := by
  have hk : ∀ x, x ∈ δ.ker ↔ e x ∈ LinearMap.ker L := fun x => by
    rw [AddMonoidHom.mem_ker, LinearMap.mem_ker, ← he, e.map_eq_zero_iff]
  let E : ↥δ.ker ≃+ ↥(LinearMap.ker L) :=
    { toFun := fun x => ⟨e x.1, (hk _).1 x.2⟩
      invFun := fun y => ⟨e.symm y.1, (hk _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (map_add e _ _) }
  refine ⟨QuotientAddGroup.congr (δ.range.addSubgroupOf δ.ker)
    ((LinearMap.range L).submoduleOf (LinearMap.ker L)).toAddSubgroup E ?_⟩
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx⟩, rfl⟩
    exact ⟨e x, (he x).symm.trans (congrArg e hx)⟩
  · rintro ⟨x, hx⟩
    refine ⟨E.symm y, ⟨e.symm x, ?_⟩, E.apply_symm_apply y⟩
    show δ (e.symm x) = e.symm y.1
    refine e.injective ?_
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
    exact hx

/-- **The spectral sequence from Khovanov cohomology to `I♯`, from its inputs**: auxiliary data and
tangent fields for every ball, cubes of resolutions, the comparison of the first page with the
Khovanov complex, and a cube complex squaring to zero with homology `I♯`. -/
theorem exists_spectralSequence_khovanov_unreducedHomology_of_inputs {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hdata : ∀ B : HopfBall K, (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData B.arcLink A₀)) ∧
      Nonempty (TangentField B.arcLink.link))
    (hcube : ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
      Nonempty (ResolutionCubeData P o))
    (hpage : ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
      ∀ X : ResolutionCubeData P o,
        ∃ e : (DirectSum (Fin P.numCrossings → Fin 2) fun v =>
              unreducedHomology (X.ball v) (X.aux v) (X.field v)) ≃+
            (KhovanovB.EnhancedState P.mirror → ℤ),
          ∀ x, e (X.firstDifferential x) = KhovanovB.differential ℤ P.mirror (e x))
    (hcomplex : ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
      ∀ (X : ResolutionCubeData P o) (B : HopfBall K) (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ])
        (a : AuxData B.arcLink A₀) (J : TangentField B.arcLink.link),
        ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C) (_ : d ∘ₗ d = 0)
          (F : ℤ → Submodule ℤ C), X.IsCubeComplex d F ∧
            Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
              unreducedHomology B a J)) :
    Nonempty (HopfBall K) ∧
      (∀ B : HopfBall K, (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData B.arcLink A₀)) ∧
        Nonempty (TangentField B.arcLink.link)) ∧
      (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
        Nonempty (ResolutionCubeData P o) ∧
        ∀ X : ResolutionCubeData P o,
          (∃ e : (DirectSum (Fin P.numCrossings → Fin 2) fun v =>
                unreducedHomology (X.ball v) (X.aux v) (X.field v)) ≃+
              (KhovanovB.EnhancedState P.mirror → ℤ),
            ∀ x, e (X.firstDifferential x) = KhovanovB.differential ℤ P.mirror (e x)) ∧
          ∀ (B : HopfBall K) (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData B.arcLink A₀)
            (J : TangentField B.arcLink.link) (o' : P.mirror.Orientation),
            ∃ (C : Type) (_ : AddCommGroup C) (d : C →ₗ[ℤ] C) (hd : d ∘ₗ d = 0)
              (F : ℤ → Submodule ℤ C),
              X.IsCubeComplex d F ∧
              (∃ e : (DirectSum ℤ fun q => FilteredComplex.page d d F F F 1 q) ≃+
                  DirectSum (Fin P.numCrossings → Fin 2) fun v =>
                    unreducedHomology (X.ball v) (X.aux v) (X.field v),
                ∀ (q : ℤ) (x : FilteredComplex.page d d F F F 1 q),
                  e (DirectSum.of (fun q => FilteredComplex.page d d F F F 1 q) (q + 1)
                      (FilteredComplex.pageDifferential d d d F F F F hd hd 1 q x)) =
                    X.firstDifferential
                      (e (DirectSum.of (fun q => FilteredComplex.page d d F F F 1 q) q x))) ∧
              Nonempty ((DirectSum ℤ fun q => FilteredComplex.page d d F F F 2 q) ≃+
                DirectSum (ℤ × ℤ) fun ij => KhovanovB.homology ℤ P.mirror o' ij.1 ij.2) ∧
              FilteredComplex.Converges d d F F F ∧
              Nonempty ((↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+
                unreducedHomology B a J) := by
  refine ⟨SingularInstanton.nonempty_hopfBall K, hdata, Diagram.PD.exists_isDiagramOfSphere_link K,
    fun P o hP => ⟨hcube P o hP, fun X => ⟨hpage P o hP X, fun B A₀ a J o' => ?_⟩⟩⟩
  obtain ⟨C, _, d, hd, F, hX, hH⟩ := hcomplex P o hP X B A₀ a J
  obtain ⟨hF, hconv, φ, hφ⟩ := exists_firstPage_of_isCubeComplex X hd hX
  obtain ⟨e, he⟩ := hpage P o hP X
  obtain ⟨E₂⟩ := nonempty_secondPage hd hF X.firstDifferential φ hφ
  obtain ⟨E₃⟩ := nonempty_kerQuotient_addEquiv X.firstDifferential
    (KhovanovB.differential ℤ P.mirror) e he
  obtain ⟨E₄⟩ := KhovanovB.nonempty_directSum_homology_equiv_totalHomology ℤ P.mirror.isPlanar o'
  exact ⟨C, _, d, hd, F, hX, ⟨φ, hφ⟩, ⟨E₂.trans (E₃.trans E₄.toAddEquiv.symm)⟩, hconv, hH⟩

end GaugeAnalysis

end
