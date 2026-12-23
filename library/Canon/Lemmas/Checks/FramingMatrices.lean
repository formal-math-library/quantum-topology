/-
The families of matrices that give a framed local system.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart

/-!
# Framed local systems in matrices

A framed local system for `PGL_m` is a pair of a local system and a flat section of its bundle of
flags near the punctures.  With the fibres trivialised it is a family of matrices of the paths,
multiplicative up to scalars, and a family of frames, which the paths near a puncture carry to one
another up to upper triangular matrices.

## Main results

* `Checks.FramingMatrices.exists_isGivenByMatrices_iff`: the families that occur.
-/

open FockGoncharov CategoryTheory Matrix Topology
open scoped MatrixGroups

namespace Checks.FramingMatrices

variable {K : Type*} [Field K] {m : ℕ} {M : Type*} [TopologicalSpace M] {P : Finset M}

/-- Two invertible matrices have one class in `PGL_m(K)` exactly when they are proportional. -/
theorem mk_eq_mk_iff (u v : GL (Fin m) K) :
    ProjGenLinGroup.mk u = ProjGenLinGroup.mk v ↔ ∃ c : Kˣ, u.1 = c • v.1 := by
  rw [eq_comm, ProjGenLinGroup.mk_eq_mk_iff]
  refine exists_congr fun c => ⟨?_, fun h => Units.ext ?_⟩
  · rintro rfl
    simp [Units.smul_def, ← smul_eq_mul_diagonal]
  · rw [h]
    simp [Units.smul_def, ← smul_eq_mul_diagonal]

/-- **The pairs of a local system and a flat section, in matrices.**  Families of matrices `A` of
the paths and `B` of the points near the punctures give a framed local system exactly when they are
invertible, `A` is multiplicative and invariant under homotopy up to scalars, and near each puncture
`p` the matrix `A γ` of a path from `x` to `y` carries the frame `B p x` to `B p y` up to an upper
triangular matrix. -/
theorem exists_isGivenByMatrices_iff
    (A : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → Matrix (Fin m) (Fin m) K)
    (B : P → ↥((P : Set M)ᶜ) → Matrix (Fin m) (Fin m) K) :
    (∃ L : FramedLocalSystem K m P, L.IsGivenByMatrices A B) ↔
      (∀ ⦃a b⦄ (γ : Path a b), IsUnit (A γ)) ∧ (∀ p z, IsUnit (B p z)) ∧
      (∀ ⦃a b⦄ (γ δ : Path a b), γ.Homotopic δ → ∃ c : Kˣ, A γ = c • A δ) ∧
      (∀ ⦃a b d⦄ (γ : Path a b) (δ : Path b d), ∃ c : Kˣ, A (γ.trans δ) = c • (A δ * A γ)) ∧
      ∀ p : P, ∃ U ∈ 𝓝 (p : M), ∀ ⦃x y : ↥((P : Set M)ᶜ)⦄ (γ : Path x y), (∀ t, (γ t : M) ∈ U) →
        ∃ T : Matrix (Fin m) (Fin m) K, T.BlockTriangular id ∧ A γ * B p x = B p y * T := by
  constructor
  · rintro ⟨L, hA, hB⟩
    choose a ha hL using hA
    choose b hb hF using hB
    refine ⟨fun x y γ => ⟨a γ, ha γ⟩, fun p z => ⟨b p z, hb p z⟩, fun x y γ δ h => ?_,
      fun x y z γ δ => ?_, fun p => ?_⟩
    · rw [← ha γ, ← ha δ, ← mk_eq_mk_iff, ← hL γ, ← hL δ, transport, transport, Quotient.sound h]
    · rw [← ha γ, ← ha δ, ← ha (γ.trans δ), ← Units.val_mul, ← mk_eq_mk_iff, map_mul, ← hL γ,
        ← hL δ, ← hL]
      exact L.localSystem.map_comp (FundamentalGroupoid.fromPath ⟦γ⟧)
        (FundamentalGroupoid.fromPath ⟦δ⟧)
    · obtain ⟨U, hU, h⟩ := L.flag_flat p
      refine ⟨U, hU, fun x y γ hγ => ⟨((b p y)⁻¹ * (a γ * b p x) : GL (Fin m) K), ?_, ?_⟩⟩
      · have h := h x y γ hγ
        rw [hF, hF, hL] at h
        exact QuotientGroup.eq.1 h
      · rw [← ha γ, ← hb p x, ← hb p y, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_left]
  · rintro ⟨hA, hB, h₁, h₂, h₃⟩
    choose a ha using hA
    choose b hb using hB
    have hom : ∀ ⦃x y : ↥((P : Set M)ᶜ)⦄ (γ δ : Path x y), γ.Homotopic δ →
        ProjGenLinGroup.mk (a γ) = ProjGenLinGroup.mk (a δ) := fun x y γ δ h => by
      rw [mk_eq_mk_iff, ha, ha]
      exact h₁ γ δ h
    have mul : ∀ ⦃x y z : ↥((P : Set M)ᶜ)⦄ (γ : Path x y) (δ : Path y z),
        ProjGenLinGroup.mk (a (γ.trans δ)) =
          ProjGenLinGroup.mk (a δ) * ProjGenLinGroup.mk (a γ) := fun x y z γ δ => by
      rw [← map_mul, mk_eq_mk_iff, Units.val_mul, ha, ha, ha]
      exact h₂ γ δ
    let F : FundamentalGroupoid ↥((P : Set M)ᶜ) ⥤ SingleObj PGL(m, K) :=
      { obj := fun _ => SingleObj.star _
        map := fun {x y} => Quotient.lift (fun γ : Path x.as y.as => ProjGenLinGroup.mk (a γ))
          fun γ δ => hom γ δ
        map_id := fun x => mul_eq_left (a := ProjGenLinGroup.mk (a (Path.refl x.as))).1 <|
          (mul (Path.refl x.as) (Path.refl x.as)).symm.trans (hom _ _ ⟨Path.Homotopy.reflTrans _⟩)
        map_comp := by
          rintro x y z ⟨γ⟩ ⟨δ⟩
          exact mul γ δ }
    refine ⟨⟨F, fun p z => b p z, fun p => ?_⟩, fun x y γ => ⟨a γ, ha γ, rfl⟩,
      fun p z => ⟨b p z, hb p z, rfl⟩⟩
    obtain ⟨U, hU, h⟩ := h₃ p
    refine ⟨U, hU, fun x y γ hγ => QuotientGroup.eq.2 ?_⟩
    obtain ⟨T, hT, e⟩ := h γ hγ
    change ((b p y)⁻¹ * (a γ * b p x) : GL (Fin m) K).1.BlockTriangular id
    rwa [Units.val_mul, Units.val_mul, ha, hb, e, ← hb, Units.inv_mul_cancel_left]

end Checks.FramingMatrices
