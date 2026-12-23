import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.AGS.CoendExistence
import Canon.Lemmas.AGS.GraphPresentation.Basic
import Canon.Lemmas.Hopf.FDRepBlocks
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The matrix entries are a basis of the coend algebra

Let the representations of a Hopf algebra form a fusion category.  The coend algebra `F` of this
category has as a basis the entries of the matrices of the irreducible representations, one from
each class, as in the theorem of Peter and Weyl.

## Main results

* `AGS.GraphPresentation.exists_basis_coend`: the entries of the matrices at the representations
  `τ^I` are a basis of `F`.
* `AGS.GraphPresentation.finrank_coend`: `dim F = ∑ d_I²` when `τ^I` has size `d_I × d_I`.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory CategoryTheory.Limits MonoidalCategory
open BraidedCategory TensorCat

noncomputable section

namespace AGS.GraphPresentation

universe u

variable {H : Type u} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] {D : GaugeData (fun _ : Unit => H) n} {v κ : H}

/-- The representations `τ^I` are one from each class of irreducible representations. -/
theorem exists_equiv_simpleClass (h : IsSymmetry D v κ) :
    ∃ c : ι ≃ SimpleClass (Hopf.FDRep ℂ H), ∀ I, Nonempty (object D I ≅ (c I).out) := by
  have hmk : ∀ I, ∃ a : SimpleClass (Hopf.FDRep ℂ H), Nonempty (object D I ≅ a.out) := fun I =>
    have := h.simple I
    ⟨SimpleClass.mk (object D I), (Quotient.exact (Quotient.out_eq
      (SimpleClass.mk (object D I))) : Nonempty (_ ≅ object D I)).map Iso.symm⟩
  have hout : ∀ {a b : SimpleClass (Hopf.FDRep ℂ H)}, Nonempty (a.out ≅ b.out) → a = b :=
    fun {a b} hab => (Quotient.out_eq a).symm.trans ((Quotient.sound hab).trans (Quotient.out_eq b))
  choose c hc using hmk
  refine ⟨Equiv.ofBijective c ⟨fun I J hIJ => ?_, fun a => ?_⟩, hc⟩
  · obtain ⟨f⟩ := hc I
    obtain ⟨g⟩ := hc J
    exact h.inequivalent I J ⟨f ≪≫ eqToIso (congrArg SimpleClass.out hIJ) ≪≫ g.symm⟩
  · obtain ⟨I, ⟨f⟩⟩ := h.exhaustive a.out inferInstance
    exact ⟨I, hout ((hc I).map fun g => g.symm ≪≫ f.symm)⟩

variable [IsFusion ℂ (Hopf.FDRep ℂ H)]

/-- There are finitely many classes of irreducible representations. -/
theorem finite_labels (h : IsSymmetry D v κ) : Finite ι :=
  have := SimpleClass.finite_of_isFiniteAbelian ℂ (Hopf.FDRep ℂ H)
  let ⟨c, _⟩ := exists_equiv_simpleClass h
  .of_equiv _ c.symm

variable [BraidedCategory (Hopf.FDRep ℂ H)]

/-- The coend algebra is the direct sum of the spaces of matrix units of the `τ^I`. -/
theorem exists_projections [Fintype ι] (h : IsSymmetry D v κ)
    (F : CoendAlgebra (Hopf.FDRep ℂ H)) :
    ∃ π : ∀ I, F.X ⟶ (object D I)ᘁ ⊗ object D I, (∀ I, F.ι (object D I) ≫ π I = 𝟙 _) ∧
      (∀ I J, I ≠ J → F.ι (object D I) ≫ π J = 0) ∧ ∑ I, π I ≫ F.ι (object D I) = 𝟙 F.X := by
  have := SimpleClass.finite_of_isFiniteAbelian ℂ (Hopf.FDRep ℂ H)
  let _ := Fintype.ofFinite (SimpleClass (Hopf.FDRep ℂ H))
  obtain ⟨c, hc⟩ := exists_equiv_simpleClass h
  let f := fun I => (hc I).some
  obtain ⟨e, he⟩ := exists_biproduct_iso_coend ℂ F
  -- the matrix units of `τ^I` are those of the representative of its class
  let t : ∀ I, (object D I)ᘁ ⊗ object D I ≅ ((c I).outᘁ : Hopf.FDRep ℂ H) ⊗ (c I).out := fun I =>
    { hom := (f I).invᘁ ⊗ₘ (f I).hom
      inv := (f I).homᘁ ⊗ₘ (f I).inv
      hom_inv_id := by
        rw [tensorHom_comp_tensorHom, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
          id_tensorHom_id]
      inv_hom_id := by
        rw [tensorHom_comp_tensorHom, ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id,
          id_tensorHom_id] }
  have ht : ∀ I, F.ι (object D I) = (t I).hom ≫ F.ι (c I).out := fun I => by
    have h₁ := F.dinatural _ _ (f I).inv
    show _ = ((f I).invᘁ ⊗ₘ (f I).hom) ≫ _
    rw [tensorHom_def', Category.assoc, h₁, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  let G := fun a : SimpleClass (Hopf.FDRep ℂ H) => (a.outᘁ : Hopf.FDRep ℂ H) ⊗ a.out
  refine ⟨fun I => e.inv ≫ biproduct.π G (c I) ≫ (t I).inv, fun I => ?_, fun I J hIJ => ?_, ?_⟩
  · rw [ht, ← he]
    simp [G]
  · rw [ht, ← he]
    simp [G, biproduct.ι_π_ne_assoc _ (c.injective.ne hIJ)]
  · have h₂ : ∀ I, (e.inv ≫ biproduct.π G (c I) ≫ (t I).inv) ≫ F.ι (object D I) =
        e.inv ≫ (biproduct.π G (c I) ≫ biproduct.ι G (c I)) ≫ e.hom := fun I => by
      rw [ht, ← he]
      simp [G]
    have h₃ : ∑ a, biproduct.π G a ≫ biproduct.ι G a = 𝟙 (⨁ G) := biproduct.hom_ext' _ _ fun b => by
      rw [Preadditive.comp_sum, Finset.sum_eq_single b (fun a _ hab => by
        rw [biproduct.ι_π_ne_assoc _ hab.symm, zero_comp]) (by simp)]
      simp
    rw [Finset.sum_congr rfl fun I _ => h₂ I, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      c.sum_comp fun a => biproduct.π G a ≫ biproduct.ι G a, h₃]
    exact (congrArg (e.inv ≫ ·) (Category.id_comp e.hom)).trans e.inv_hom_id

/-- **The entries of the matrices of the `τ^I` are a basis of the coend algebra.** -/
theorem exists_basis_coend (h : IsSymmetry D v κ) (F : CoendAlgebra (Hopf.FDRep ℂ H)) :
    ∃ e : Module.Basis (Σ I, n I × n I) ℂ F.X.V, ∀ I a b, e ⟨I, a, b⟩ = (F.ι (object D I)).1
      ((LinearMap.proj a : (n I → ℂ) →ₗ[ℂ] ℂ) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)) := by
  classical
  have := finite_labels h
  let _ := Fintype.ofFinite ι
  obtain ⟨π, h₁, h₂, h₃⟩ := exists_projections h F
  let e : F.X.V ≃ₗ[ℂ] ∀ I, ((object D I)ᘁ ⊗ object D I : Hopf.FDRep ℂ H).V :=
    { LinearMap.pi fun I => (π I).1 with
      invFun := fun x => ∑ I, (F.ι (object D I)).1 (x I)
      left_inv := fun x => (LinearMap.sum_apply _ _ x).symm.trans <| (LinearMap.congr_fun
        (map_sum (FDRep.intertwiners F.X F.X).subtype (fun I => π I ≫ F.ι (object D I)) _)
          x).symm.trans (congrArg (fun f : F.X ⟶ F.X => f.1 x) h₃)
      right_inv := fun x => funext fun J => by
        refine (map_sum (π J).1 _ _).trans ((Finset.sum_eq_single J (fun I _ hIJ =>
          congrArg (fun f => f.1 (x I)) (h₂ I J hIJ)) (by simp)).trans
            (congrArg (fun f => f.1 (x J)) (h₁ J))) }
  let b : ∀ I, Module.Basis (n I × n I) ℂ (Module.Dual ℂ (n I → ℂ) ⊗[ℂ] (n I → ℂ)) :=
    fun I => (Pi.basisFun ℂ (n I)).dualBasis.tensorProduct (Pi.basisFun ℂ (n I))
  let b' : ∀ I, Module.Basis (n I × n I) ℂ ((object D I)ᘁ ⊗ object D I : Hopf.FDRep ℂ H).V := b
  refine ⟨(Pi.basis b').map e.symm, fun I i j => ?_⟩
  have h₄ : b I (i, j) =
      (LinearMap.proj i : (n I → ℂ) →ₗ[ℂ] ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : n I → ℂ) := by
    simp only [b, Module.Basis.tensorProduct_apply, Pi.basisFun_apply]
    congr 1
    ext x
    simp
  show ∑ J, (F.ι (object D J)).1 (Pi.basis b' ⟨I, i, j⟩ J) = _
  rw [Finset.sum_eq_single I (fun J _ hJ => by simp [Pi.single_eq_of_ne hJ]) (by simp)]
  simp only [Pi.basis_apply, Pi.single_eq_same]
  exact congrArg (F.ι (object D I)).1 h₄

/-- The legs of the coend algebra at the `τ^I` span it. -/
theorem iSup_range_coend (h : IsSymmetry D v κ) (F : CoendAlgebra (Hopf.FDRep ℂ H)) :
    ⨆ I, LinearMap.range (F.ι (object D I)).1 = ⊤ := by
  obtain ⟨e, he⟩ := exists_basis_coend h F
  rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨⟨I, a, b⟩, rfl⟩
  exact Submodule.mem_iSup_of_mem I ⟨_, (he I a b).symm⟩

/-- **The dimension of the coend algebra**: `dim F = ∑ d_I²`, where the matrices of `τ^I` have
`d_I` rows. -/
theorem finrank_coend [Fintype ι] (h : IsSymmetry D v κ) (F : CoendAlgebra (Hopf.FDRep ℂ H)) :
    Module.finrank ℂ F.X.V = ∑ I, Fintype.card (n I) ^ 2 := by
  obtain ⟨e, -⟩ := exists_basis_coend h F
  simp [Module.finrank_eq_card_basis e, sq]

end AGS.GraphPresentation

end
