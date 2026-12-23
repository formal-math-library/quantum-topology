/-
Lemmas only: the signed maps of a winding triple onto the column and the row.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SelectedTriangleMap
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedTriangles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingCounts

/-!
# The signed maps onto the column and the row

For a regular family over good paths of a winding triple, the signed counts of the triangles with
the two prescribed multiplicities of the class `t` are chain maps from the surgery's diagram to
the knot's, with the basepoint `w` onto the generators of level at most `t` and with `z` onto
those of level at least `t`.  They agree at the level `t`.

## Main results

* `FarFloer.LensSpace.finite_selectedTriangles`: the counted triangles are finitely many.
* `FarFloer.LensSpace.exists_selectedMaps`: the two maps.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FarFloer.Signs FarFloer.ContactIndependence
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.LensSpace

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} (Δ : MultiAnalyticData (F.tripleW a b))
  (hz : F.zPoint ∈ Δ.marked) [Fact ((1 : ℝ≥0∞) ≤ 4)]
  (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
  {J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn}
  (hJ : ∀ i j (h : i < j), Δ.IsGoodPath 4 i j h.ne (J i j))
  (hJz : ∀ i j (h : i < j), (F.zData Δ hz).IsGoodPath 4 i j h.ne (J i j))
  {K : EndomorphismFamily 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ)
    (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d)}
  (hK : Δ.IsRegularFamily 4 J 0 1 2 K)

include hz hadm hJ hJz hK in
/-- The triangles with prescribed multiplicities at both basepoints are finitely many. -/
theorem finite_selectedTriangles (A : (F.tripleW a b).Generator 0 2 → ℤ) (t : ℤ) :
    (∀ x y v, Finite ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0
      ((F.tripleW a b).ModuliPoints K) x y v)) ∧
    ∀ x y v, Finite ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0
      ((F.tripleZ a b).ModuliPoints K) x y v) := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨-, T, -, hfam⟩ := id hK
  refine ⟨fun x y v => ?_, fun x y v => ?_⟩
  · obtain ⟨M, hM⟩ := F.exists_multiplicity_bound_triangle hadm Δ h01 h12 h02 x y v 0 (t - A v)
    have := Δ.finite_trianglePoints_of_index_zero h01 h12 h02 hp hp' (hJ 0 1 (by decide))
      (hJ 1 2 (by decide)) (hJ 0 2 (by decide))
      (fun T _ => Δ.hasTriangleFredholm h01 h12 h02 (hJ 0 1 (by decide)).path
        (hJ 1 2 (by decide)).path (hJ 0 2 (by decide)).path hp hp' T)
      (fun T _ => Δ.hasTriangleFredholmIndex h01 h12 h02 (hJ 0 1 (by decide)).path
        (hJ 1 2 (by decide)).path (hJ 0 2 (by decide)).path hp hp' T) hK M x y v
    refine Finite.of_injective (fun p => (⟨⟨p.1.1, p.1.2.1, p.1.2.2.1, hM p.1.1 p.1.2.1
      ((p.1.2.1 ⟨0, one_pos⟩ 0).2 rfl) p.1.2.2.2
      (Δ.multiplicity_nonneg_of_trianglePoint hfam p.1.1 ⟨p.2⟩)⟩, p.2⟩ :
        (F.tripleW a b).TrianglePoints (fun _ _ _ ψ => ∀ q ∈ Δ.marked, ∀ m,
          IsTriangleMultiplicity q ψ m → m ≤ (M : ℤ)) 0 ((F.tripleW a b).ModuliPoints K) x y v))
      ?_
    rintro ⟨⟨ψ, hψ⟩, u⟩ ⟨⟨ψ', hψ'⟩, u'⟩ h
    cases h
    rfl
  · set Δ' := F.zData Δ hz
    obtain ⟨M, hM⟩ := F.exists_multiplicity_bound_triangle hadm Δ' h01 h12 h02 x y v (A v - t) 0
    have := Δ'.finite_trianglePoints_of_index_zero h01 h12 h02 hp hp' (hJz 0 1 (by decide))
      (hJz 1 2 (by decide)) (hJz 0 2 (by decide))
      (fun T _ => Δ'.hasTriangleFredholm h01 h12 h02 (hJz 0 1 (by decide)).path
        (hJz 1 2 (by decide)).path (hJz 0 2 (by decide)).path hp hp' T)
      (fun T _ => Δ'.hasTriangleFredholmIndex h01 h12 h02 (hJz 0 1 (by decide)).path
        (hJz 1 2 (by decide)).path (hJz 0 2 (by decide)).path hp hp' T) (K := K) hK M x y v
    refine Finite.of_injective (fun p => (⟨⟨p.1.1, p.1.2.1, p.1.2.2.1, hM p.1.1 p.1.2.1
      p.1.2.2.2 ((p.1.2.1 ⟨0, one_pos⟩ 0).2 rfl)
      (Δ'.multiplicity_nonneg_of_trianglePoint hfam p.1.1 ⟨p.2⟩)⟩, p.2⟩ :
        (F.tripleZ a b).TrianglePoints (fun _ _ _ ψ => ∀ q ∈ Δ'.marked, ∀ m,
          IsTriangleMultiplicity q ψ m → m ≤ (M : ℤ)) 0 ((F.tripleZ a b).ModuliPoints K) x y v))
      ?_
    rintro ⟨⟨ψ, hψ⟩, u⟩ ⟨⟨ψ', hψ'⟩, u'⟩ h
    cases h
    rfl

variable {Hb H : Fin d → ℝ → ℝ}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  {oab : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 1))}
  {obc : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 1 2 (show (1 : Fin 3) ≠ 2 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 1)) (torus (range ∘ (F.tripleW a b).curve 2))}
  {oac : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ)
    (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d))}
  {G : Set ((F.tripleW a b).Generator 0 1)}
  (o : TriangleOrientation oab obc oac (J 0 1) (J 1 2) (J 0 2) 𝒦 G) (hKmem : K ∈ 𝒦)

include hz hadm hJ hJz hK hW o hKmem in
/-- **The signed maps onto the column and the row.**  Each is a chain map; the first meets levels
at most `t`, the second at least `t`; they agree at `t`; a non-zero entry has a selected triangle
and an entry with one of them is a unit. -/
theorem exists_selectedMaps (hends : HasSignedEnds)
    (hcycW : blockedDifferential (D := (F.tripleW a b).pair 1 2 (by decide)) ∅ obc (J 1 2)
      (single (F.thetaGenerator a b) 1) = 0)
    (hcycZ : blockedDifferential (D := (F.tripleZ a b).pair 1 2 (by decide)) ∅ obc (J 1 2)
      (single (F.thetaGenerator a b) 1) = 0) (t : ℤ) :
    ∃ Pw Pz : ((F.tripleW a b).Generator 0 1 →₀ ℤ) →ₗ[ℤ] ((F.tripleW a b).Generator 0 2 →₀ ℤ),
      blockedDifferential (D := (F.tripleW a b).pair 0 2 (by decide)) ∅ oac (J 0 2) ∘ₗ Pw =
        Pw ∘ₗ blockedDifferential (D := (F.tripleW a b).pair 0 1 (by decide)) ∅ oab (J 0 1) ∧
      blockedDifferential (D := (F.tripleZ a b).pair 0 2 (by decide)) ∅ oac (J 0 2) ∘ₗ Pz =
        Pz ∘ₗ blockedDifferential (D := (F.tripleZ a b).pair 0 1 (by decide)) ∅ oab (J 0 1) ∧
      (∀ x v, Pw (single x 1) v ≠ 0 → F.coreGrading Hb v.1 ≤ t ∧
        Nonempty ((F.tripleW a b).TrianglePoints
          (F.columnSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleW a b).ModuliPoints K) x (F.thetaGenerator a b) v)) ∧
      (∀ x v, Pz (single x 1) v ≠ 0 → t ≤ F.coreGrading Hb v.1 ∧
        Nonempty ((F.tripleZ a b).TrianglePoints
          (F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleZ a b).ModuliPoints K) x (F.thetaGenerator a b) v)) ∧
      (∀ x v, F.coreGrading Hb v.1 = t → Pw (single x 1) v = Pz (single x 1) v) ∧
      (∀ x v, Nat.card ((F.tripleW a b).TrianglePoints
          (F.columnSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleW a b).ModuliPoints K) x (F.thetaGenerator a b) v) = 1 →
        IsUnit (Pw (single x 1) v)) ∧
      ∀ x v, Nat.card ((F.tripleZ a b).TrianglePoints
          (F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleZ a b).ModuliPoints K) x (F.thetaGenerator a b) v) = 1 →
        IsUnit (Pz (single x 1) v) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  obtain ⟨hbW, hsW⟩ := hends 3 (F.tripleW a b) Δ 0 1 2 h01.ne h12.ne h02.ne J (hJ 0 1 h01)
    (hJ 1 2 h12) (hJ 0 2 h02) K hK oab obc oac 𝒦 G o hKmem
  obtain ⟨hbZ, hsZ⟩ := hends 3 (F.tripleZ a b) (F.zData Δ hz) 0 1 2 h01.ne h12.ne h02.ne J
    (hJz 0 1 h01) (hJz 1 2 h12) (hJz 0 2 h02) K hK oab obc oac 𝒦 G o hKmem
  have := (hJ 0 1 h01).finite
  have := (hJ 1 2 h12).finite
  have := (hJ 0 2 h02).finite
  have := (hJz 0 1 h01).finite
  have := (hJz 1 2 h12).finite
  have := (hJz 0 2 h02).finite
  obtain ⟨hfinW, hfinZ⟩ := finite_selectedTriangles F Δ hz hadm hJ hJz hK
    (fun v => F.coreGrading Hb v.1) t
  obtain ⟨Pw, hPw, hcw⟩ := exists_selectedTriangleMap (N := F.tripleW a b) h01.ne h12.ne h02.ne
    (WindingFrame.isSpliceInvariant_columnSelection (t := t) (WindingFrame.level_coreGrading hW)
      (WindingFrame.level_theta_eq hW)) hbW hcycW
  obtain ⟨Pz, hPz, hcz⟩ := exists_selectedTriangleMap (N := F.tripleZ a b) h01.ne h12.ne h02.ne
    (WindingFrame.isSpliceInvariant_rowSelection (t := t) (WindingFrame.level_coreGrading hW)
      (WindingFrame.level_theta_eq hW)) hbZ hcycZ
  obtain ⟨-, T, -, hfam⟩ := id hK
  refine ⟨Pw, Pz, hcw, hcz, fun x v hne => ?_, fun x v hne => ?_, fun x v hv => ?_,
    fun x v h1 => hPw x v ▸ isUnit_finsum_triangleSign h1 (hsW _ _ _),
    fun x v h1 => hPz x v ▸ isUnit_finsum_triangleSign h1 (hsZ _ _ _)⟩
  · obtain ⟨p⟩ := nonempty_of_finsum_triangleSign_ne_zero fun h => hne ((hPw x v).trans h)
    have := WindingFrame.nonneg_triangles Δ hfam x _ v p.1.1 ⟨p.2⟩ _ (Or.inr p.1.2.2.2)
    simp only at this
    exact ⟨by omega, ⟨p⟩⟩
  · obtain ⟨p⟩ := nonempty_of_finsum_triangleSign_ne_zero fun h => hne ((hPz x v).trans h)
    have := WindingFrame.nonneg_triangles Δ hfam x _ v p.1.1 ⟨p.2⟩ _ (Or.inl p.1.2.2.2)
    simp only at this
    exact ⟨by omega, ⟨p⟩⟩
  refine (hPw x v).trans (Eq.trans ?_ (hPz x v).symm)
  obtain ⟨hw, hz'⟩ := F.points_notMem_familySet a b
  have hu : ∀ {p : S}, p ∉ (⋃ m, familySet (F.tripleW a b).curve m) →
      ∀ ψ : (F.tripleW a b).TriClass x (F.thetaGenerator a b) v,
      IsTriangleMultiplicity (S := (F.tripleW a b).Surface) p ψ 0 →
      ∀ _ : Fin 1, ∀ n, IsTriangleMultiplicity (S := (F.tripleW a b).Surface) p ψ n ↔ n = 0 :=
    fun hp ψ e _ n => ⟨fun hn => (existsUnique_isTriangleMultiplicity
      ((F.tripleW a b).notMem_circle hp 0) ((F.tripleW a b).notMem_circle hp 1)
      ((F.tripleW a b).notMem_circle hp 2) ψ).unique hn e, fun hn => hn ▸ e⟩
  let e : (F.tripleW a b).TrianglePoints (F.columnSelection a b (fun v => F.coreGrading Hb v.1) t)
      0 ((F.tripleW a b).ModuliPoints K) x (F.thetaGenerator a b) v ≃
        (F.tripleZ a b).TrianglePoints (F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleZ a b).ModuliPoints K) x (F.thetaGenerator a b) v :=
    { toFun := fun u => ⟨⟨u.1.1, hu hz' _ ((iff_of_eq (congrArg _
          (show t - F.coreGrading Hb v.1 = 0 by omega))).1 u.1.2.2.2), u.1.2.2.1,
        (iff_of_eq (congrArg _ (show F.coreGrading Hb v.1 - t = 0 by omega))).2
          ((u.1.2.1 ⟨0, one_pos⟩ 0).2 rfl)⟩, u.2⟩
      invFun := fun u => ⟨⟨u.1.1, hu hw _ ((iff_of_eq (congrArg _
          (show F.coreGrading Hb v.1 - t = 0 by omega))).1 u.1.2.2.2), u.1.2.2.1,
        (iff_of_eq (congrArg _ (show t - F.coreGrading Hb v.1 = 0 by omega))).2
          ((u.1.2.1 ⟨0, one_pos⟩ 0).2 rfl)⟩, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact finsum_eq_of_bijective e e.bijective fun _ => rfl

end FarFloer.LensSpace

end
