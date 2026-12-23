/-
The invariants of the two closed models with two tubes.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.Invariants
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubeModels

/-!
# The invariants of the two models

`S² × S²` and the sum of the two oriented projective planes are simply connected, of Euler
characteristic four and signature zero, and the form of the sum is odd.

* `BordismB.HandleCalculus.SquareFree.exists_models`
-/

open Set Function Module
open HandleCalculus.Wall Manifold
open AlgebraicTopology (eulerCharacteristic)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.HandleCalculus.SquareFree

variable {W : ClosedFour}

/-- A form which is a square minus a square has one weight of either sign. -/
theorem hasRealForm_of_hasDiagForm (h : HasDiagForm W 1 1) : HasRealForm W 1 1 := by
  obtain ⟨Q, φ, hQ, hφ⟩ := h
  let ι : H₂ W.carrier →+ (Fin 2 → ℝ) :=
    { toFun := fun x => ![((φ x).1 0 : ℝ), ((φ x).2 0 : ℝ)]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp }
  let c : (Fin 1 → ℤ) × (Fin 1 → ℤ) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun u => ![u.1 0, u.2 0]
      invFun := fun v => (fun _ => v 0, fun _ => v 1)
      left_inv := fun u => Prod.ext (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; rfl)
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun u v => by ext i; fin_cases i <;> simp }
  refine ⟨2, ![1, -1], Q, ι, hQ, fun i => by fin_cases i <;> norm_num, ?_,
    ⟨(φ.toAddEquiv.trans c).toIntLinearEquiv⟩, fun x y => ?_,
    by rw [Fin.sum_univ_two]; norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  · refine top_le_iff.1 fun v _ => ?_
    have hv : v = v 0 • ι (φ.symm (fun _ => 1, 0)) + v 1 • ι (φ.symm (0, fun _ => 1)) := by
      ext i
      fin_cases i <;> simp [ι]
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · rw [hφ]
    simp [ι, dotProduct, Fin.sum_univ_two]
    ring

/-- A hyperbolic form has one weight of either sign. -/
theorem hasRealForm_of_hyperbolic {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)}
    (hQ : IsHomologyIntersectionForm W.orientation Q) {e f : H₂ W.carrier} (hee : Q e e = 0)
    (hff : Q f f = 0) (hef : Q e f = 1) (hgen : ∀ x, ∃ m n : ℤ, x = m • e + n • f) :
    HasRealForm W 1 1 := by
  have hfe : Q f e = 1 := by rw [form_symm hQ, hef]
  have hm : ∀ m n : ℤ, Q (m • e + n • f) f = m ∧ Q (m • e + n • f) e = n := fun m n =>
    ⟨by simp [map_add, map_zsmul, hef, hff], by simp [map_add, map_zsmul, hee, hfe]⟩
  let cl : H₂ W.carrier →ₗ[ℤ] (Fin 2 → ℤ) := LinearMap.pi ![Q.flip f, Q.flip e]
  have hc : Bijective cl := by
    refine ⟨fun x y h => ?_, fun v => ⟨v 0 • e + v 1 • f, ?_⟩⟩
    · obtain ⟨m, n, rfl⟩ := hgen x
      obtain ⟨m', n', rfl⟩ := hgen y
      have h₀ := congrFun h 0
      have h₁ := congrFun h 1
      change Q (m • e + n • f) f = Q (m' • e + n' • f) f at h₀
      change Q (m • e + n • f) e = Q (m' • e + n' • f) e at h₁
      rw [(hm m n).1, (hm m' n').1] at h₀
      rw [(hm m n).2, (hm m' n').2] at h₁
      rw [h₀, h₁]
    · ext i
      fin_cases i
      · exact (hm _ _).1
      · exact (hm _ _).2
  let ι : H₂ W.carrier →+ (Fin 2 → ℝ) :=
    { toFun := fun x => ![(Q x f : ℝ) + Q x e, (Q x f : ℝ) - Q x e]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨2, ![1 / 2, -(1 / 2)], Q, ι, hQ, fun i => by fin_cases i <;> norm_num, ?_,
    ⟨LinearEquiv.ofBijective cl hc⟩, fun x y => ?_,
    by rw [Fin.sum_univ_two]; norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  · refine top_le_iff.1 fun v _ => ?_
    have hv : v = ((v 0 + v 1) / 2) • ι e + ((v 0 - v 1) / 2) • ι f := by
      ext i
      fin_cases i <;> simp [ι, hee, hff, hef, hfe] <;> ring
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · obtain ⟨m, n, rfl⟩ := hgen x
    obtain ⟨m', n', rfl⟩ := hgen y
    have hxy : Q (m • e + n • f) (m' • e + n' • f) = m * n' + n * m' := by
      simp [map_add, map_zsmul, hee, hff, hef, hfe]
      ring
    have hι : ∀ a b : ℤ, ι (a • e + b • f) = ![(a : ℝ) + b, (a : ℝ) - b] := fun a b => by
      change ![(Q (a • e + b • f) f : ℝ) + Q (a • e + b • f) e,
        (Q (a • e + b • f) f : ℝ) - Q (a • e + b • f) e] = _
      rw [(hm a b).1, (hm a b).2]
    rw [hxy, hι, hι]
    simp [Fin.sum_univ_two]
    ring

/-- **The two models.** -/
theorem exists_models :
    ∃ (X X' : ClosedFour) (F₁ F₂ : SphereModel → X.carrier) (G₁ G₂ : SphereModel → X'.carrier),
      Manifold.IsTwoTubeModel Prod.fst X.orientation F₁ F₂ ∧
      Manifold.IsTwoTubeModel (fun p => (BordismB.gluckTwist p).1) X'.orientation G₁ G₂ ∧
      SimplyConnectedSpace X.carrier ∧ SimplyConnectedSpace X'.carrier ∧
      eulerCharacteristic X.carrier = eulerCharacteristic X'.carrier ∧
      (∀ s, Manifold.IsSignature 1 X.orientation s ↔ Manifold.IsSignature 1 X'.orientation s) ∧
      ¬ HasEvenForm X' := by
  obtain ⟨X, ψ, F₁, F₂, hψ, hF⟩ := exists_sphereProductTubes
  obtain ⟨X', i₁, i₂, j₁, j₂, G₁, G₂, hd, hG⟩ := exists_projectivePlanesTubes
  have hsum := hd.isInteriorSum
  have := simplyConnectedSpace_projectivePlaneModel Kirby.ProjectivePlane.orientation
  have := simplyConnectedSpace_projectivePlaneModel (-Kirby.ProjectivePlane.orientation)
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SimplyConnectedSpace.prod
  have hX : SimplyConnectedSpace X.carrier :=
    ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hX' := HandleCalculus.simplyConnectedSpace_interiorSum hsum
  obtain ⟨r, s, hrs, hP, hP'⟩ := exists_planeSigns
  have hdiag : HasDiagForm X' 1 1 := by
    have h := HasDiagForm.sum hsum hP hP'
    rwa [hrs, add_comm s r, hrs] at h
  obtain ⟨Q, e, f, hQ, hee, hff, hef, hgen⟩ := exists_hyperbolicBasis ψ hψ
  have hsig := (hasRealForm_of_hyperbolic hQ hee hff hef hgen).isSignature
  have hsig' := (hasRealForm_of_hasDiagForm hdiag).isSignature
  refine ⟨X, X', F₁, F₂, G₁, G₂, hF, hG, hX, hX', ?_,
    fun t => ⟨fun ht => ht.eq_of_compactSpace hsig ▸ hsig',
      fun ht => ht.eq_of_compactSpace hsig' ▸ hsig⟩, fun hev => ?_⟩
  · have hplane : ∀ o, eulerCharacteristic (projectivePlaneModel o).carrier = 3 := fun o => by
      rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
        (projectivePlaneModelDiffeo o).toHomeomorph,
        Kirby.ProjectivePlane.eulerCharacteristic_eq]
    have h := hsum.eulerCharacteristic_add_two
    rw [hplane, hplane] at h
    rw [AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph,
      ((AlgebraicTopology.isHomologyFinite_sphere 2).prod_sphere 2).2,
      AlgebraicTopology.eulerCharacteristic_unitSphere]
    norm_num at h ⊢
    linarith
  · obtain ⟨R, φ, hR, hφ⟩ := hdiag
    simpa [hφ, dotProduct] using hev R hR (φ.symm (fun _ => 1, 0))

end BordismB.HandleCalculus.SquareFree
