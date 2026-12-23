/-
Trivialised torsors on a curve are determined by the sections of one bundle.
-/
import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.AffineGroup.Torsor.Modification
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Generation
import Canon.Lemmas.MainEquivalence.Uniformisation.IsomPoints

/-!
# Trivialised torsors and sections

A torsor on a curve with a trivialisation over the first of two charts is determined by the sections
of a large twist of a faithful associated bundle, as rows of functions on the chart.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P P' : AffineTorsor k H B} {n : ℕ} {c : Fin n → Fin n → H}

/-- The sections of an associated bundle are determined by their values at one point of the torsor
over the base. -/
theorem rows_ext_of_point (s : P →ₐ[B] B) {v v' : P.rows c}
    (h : ∀ l, s ((v : Fin n → P) l) = s ((v' : Fin n → P) l)) : v = v' := by
  obtain ⟨φ, hφ⟩ := P.exists_hom_unit_of_section s
  have key (v : P.rows c) (j : Fin n) : (v : Fin n → P) j =
      ∑ i, algebraMap B P (s ((v : Fin n → P) i)) * φ.toAlgHom (c i j) := by
    conv_lhs => rw [← AlgHom.id_apply (R := k) ((v : Fin n → P) j), ← hφ]
    rw [RightComodule.IsAlgebraCoaction.act_apply,
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2 j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  refine Subtype.ext (funext fun j => ?_)
  rw [key, key]
  simp only [h]

/-- Two points over the base give a map of torsors. -/
theorem exists_hom_of_points (s : P →ₐ[B] B) (s' : P' →ₐ[B] B) :
    ∃ f : Hom (AlgHom.id k B) P P', ∀ x, s' (f.toAlgHom x) = s x := by
  obtain ⟨f, hf⟩ := exists_hom_of_forall_mem_range (χ := AlgHom.id k B) Function.injective_id
    (x := s'.restrictScalars k) (y := s.restrictScalars k) s'.commutes s.commutes
    fun b => ⟨_, rfl⟩
  exact ⟨f, DFunLike.congr_fun hf⟩

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n a : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {T T' : TwoChartTorsor H C R}

/-- **Torsors with a trivialisation over the first chart are determined by the sections** of a large
twist of a faithful associated bundle. -/
theorem exists_hom_of_sections (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (τ : T.P₀ →ₐ[R ⊗[k] C.A₀] R ⊗[k] C.A₀) (τ' : T'.P₀ →ₐ[R ⊗[k] C.A₀] R ⊗[k] C.A₀)
    (hT : Function.Surjective (T.cech c (m - 1))) {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hw : T.IsFrame c m w) (h : ∀ i, ∃ x ∈ T'.sections c m, ∀ l,
      τ' ((x.1 : Fin n → T'.P₀) l) = τ (((w i).1 : Fin n → T.P₀) l)) :
    ∃ φ : TwoChartTorsor.Hom (AlgHom.id k R) T T', ∀ x, τ' (φ.map₀ x) = τ x := by
  obtain ⟨f₀, hf₀⟩ := AffineTorsor.exists_hom_of_points τ τ'
  obtain ⟨e, he, -⟩ := T.ι₀.existsUnique_extend (χ := AlgHom.id k _) (fun _ => rfl)
    (T'.ι₀.comp f₀ fun _ => rfl)
  -- the sections of the second chart
  have h₁ (i : Fin a) :
      ∃ v' : T'.P₁.rows c, T'.ι₁.mapRows v' = e.mapRows (T.ι₁.mapRows (w i).2) := by
    obtain ⟨x, hx, hxw⟩ := h i
    have hx' := sub_eq_zero.1 (LinearMap.mem_ker.1 hx)
    have hwi := sub_eq_zero.1 (LinearMap.mem_ker.1 (hw.mem i))
    have h₀ : f₀.mapRows (w i).1 = x.1 :=
      AffineTorsor.rows_ext_of_point τ' fun l => (hf₀ _).trans (hxw l).symm
    have h₂ : e.mapRows (T.ι₀.mapRows (w i).1) = T'.ι₀.mapRows x.1 := by
      rw [← h₀]
      exact Subtype.ext (funext fun l => DFunLike.congr_fun he _)
    refine ⟨x.2, smul_left_cancel (C.coord R ^ m) ?_⟩
    refine hx'.symm.trans (h₂.symm.trans ((congrArg e.mapRows hwi).trans ?_))
    exact e.mapRows_smul _ _
  let _ : Algebra (R ⊗[k] C.A₁) (R ⊗[k] C.A) := (C.res₁ R).toRingHom.toAlgebra
  have : IsScalarTower k (R ⊗[k] C.A₁) (R ⊗[k] C.A) := .of_algHom ((C.res₁ R).restrictScalars k)
  let _ : Algebra (R ⊗[k] C.A₁) T'.P := ((algebraMap (R ⊗[k] C.A) T'.P).comp (C.res₁ R)).toAlgebra
  have : IsScalarTower (R ⊗[k] C.A₁) (R ⊗[k] C.A) T'.P := .of_algebraMap_eq fun _ => rfl
  let g : AffineTorsor.Hom (IsScalarTower.toAlgHom k (R ⊗[k] C.A₁) (R ⊗[k] C.A)) T.P₁ T'.P :=
    e.comp T.ι₁ fun _ => rfl
  let g' : AffineTorsor.Hom (IsScalarTower.toAlgHom k (R ⊗[k] C.A₁) (R ⊗[k] C.A)) T'.P₁ T'.P :=
    T'.ι₁
  have hg : g.rowsImage c ≤ g'.rowsImage c := by
    rw [AffineTorsor.Hom.rowsImage, ← Submodule.map_subtype_top (T.P₁.rows c),
      ← hw.span_snd_eq_top hc hT, ← Submodule.map_comp, Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨v', hv'⟩ := h₁ i
    exact ⟨v', v'.2, congrArg Subtype.val hv'⟩
  obtain ⟨f₁, hf₁⟩ := g.exists_hom_of_rowsImage_le (C.res₁_injective R) hc htop g' hg
  exact ⟨{
    map₀ := f₀.toAlgHom
    map₁ := f₁.toAlgHom
    map := e.toAlgHom
    map_algebraMap₀ b := by simp [f₀.map_algebraMap]
    map_algebraMap₁ b := by simp [f₁.map_algebraMap]
    map_algebraMap b := by simp [e.map_algebraMap]
    isEquivariant₀ := f₀.isEquivariant
    isEquivariant₁ := f₁.isEquivariant
    isEquivariant := e.isEquivariant
    comm₀ := he
    comm₁ := hf₁.symm }, hf₀⟩

end ClassicalLanglands.BunG.TwoChartTorsor
