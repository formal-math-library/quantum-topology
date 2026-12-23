/-
Families of torsors with generating sections of a given Gram matrix are represented.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramGlue

/-!
# The algebra of families with a given Gram matrix

For matrices `G₀`, `G₁` over the charts over `R` with generalized inverses and `G₀ = t²ᵐ G₁` on
the overlap, the families of torsors over `R`-algebras with generating sections of the twist `m`
of this Gram matrix are represented by a finitely presented `R`-algebra: the closed subscheme of
the glued reductions of the bundle of `G K` on which the pairings of the rows take the values
`G`.

* `ClassicalLanglands.BunG.exists_gramAlgebra`: the universal family.
-/

noncomputable section

open TensorProduct Matrix RightComodule
open HopfAlgebra (AffineTorsor FrameRing IsSelfPairing)
open HopfAlgebra.FrameRing (frameMatrix invariantProjection)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {n a : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {m : ℤ}
  {G₀ K₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀)} {G₁ K₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)}

/-- The families with generating sections of a given Gram matrix over the algebras over `R` are
represented by a finitely presented algebra. -/
theorem exists_gramAlgebra (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hK₀ : G₀ * K₀ * G₀ = G₀) (hK₁ : G₁ * K₁ * G₁ = G₁)
    (hrel : ∀ i j,
      C.res₀ R (G₀ i j) = (↑(C.coord R ^ (2 * m)) : R ⊗[k] C.A) * C.res₁ R (G₁ i j)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra R B) (_ : IsScalarTower k R B)
      (U : TwoChartTorsor H C B) (v : Fin a → U.P₀.rows c × U.P₁.rows c),
      Algebra.FinitePresentation R B ∧ (∀ i, v i ∈ U.sections c m) ∧ U.IsGenerating v ∧
      U.IsGram σ v
        (G₀.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R B) (AlgHom.id k C.A₀)))
        (G₁.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R B) (AlgHom.id k C.A₁))) ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
        (T : TwoChartTorsor H C S) (w : Fin a → T.P₀.rows c × T.P₁.rows c),
        (∀ i, w i ∈ T.sections c m) → T.IsGenerating w →
        T.IsGram σ w
          (G₀.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S) (AlgHom.id k C.A₀)))
          (G₁.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R S)
            (AlgHom.id k C.A₁))) →
        ∃! ψ : B →ₐ[R] S, ∃ h : TwoChartTorsor.Hom (ψ.restrictScalars k) U T,
          ∀ i, h.mapPair (v i) = w i := by
  classical
  obtain ⟨B', _, _, _, _, ψ₀, ψ₁, hfp, hψ, huniv⟩ := exists_reductionSectionsAlgebra hc hμ htop
    (G₀ * K₀) (G₁ * K₁) (gramP m G₁ K₁) (gramQ m G₀ K₀)
    (by rw [← Matrix.mul_assoc, hK₀]) (by rw [← Matrix.mul_assoc, hK₁])
    (gramP_mul_gramQ hrel hK₁) (gramQ_mul_gramP hrel hK₀)
  let ι := IsScalarTower.toAlgHom k R B'
  let b₀ := Module.Free.chooseBasis k C.A₀
  let b₁ := Module.Free.chooseBasis k C.A₁
  let d₀ : Fin a × Fin a → B' ⊗[k] C.A₀ := fun ij ↦ ψ₀ (hσ.gramInvariant hc ij.1 ij.2) -
    Algebra.TensorProduct.map ι (AlgHom.id k C.A₀) (G₀ ij.1 ij.2)
  let d₁ : Fin a × Fin a → B' ⊗[k] C.A₁ := fun ij ↦ ψ₁ (hσ.gramInvariant hc ij.1 ij.2) -
    Algebra.TensorProduct.map ι (AlgHom.id k C.A₁) (G₁ ij.1 ij.2)
  let co₀ : Fin a × Fin a → Finset B' := fun ij ↦
    ((Algebra.TensorProduct.basis B' b₀).repr (d₀ ij)).support.image
      ((Algebra.TensorProduct.basis B' b₀).repr (d₀ ij))
  let co₁ : Fin a × Fin a → Finset B' := fun ij ↦
    ((Algebra.TensorProduct.basis B' b₁).repr (d₁ ij)).support.image
      ((Algebra.TensorProduct.basis B' b₁).repr (d₁ ij))
  let J : Ideal B' := Ideal.span (Finset.univ.biUnion co₀ ∪ Finset.univ.biUnion co₁ : Finset B')
  let mk : B' →ₐ[k] B' ⧸ J := Ideal.Quotient.mkₐ k J
  let gB := IsScalarTower.toAlgHom k R (B' ⧸ J)
  have hmk : mk.comp ι = gB := AlgHom.ext fun _ ↦ rfl
  have hd₀ : ∀ ij, Algebra.TensorProduct.map mk (AlgHom.id k C.A₀) (d₀ ij) = 0 := fun ij ↦ by
    rw [Algebra.TensorProduct.map_eq_zero_iff_forall_coeff b₀]
    intro i
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    by_cases hi : i ∈ ((Algebra.TensorProduct.basis B' b₀).repr (d₀ ij)).support
    · exact Ideal.subset_span (Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨ij, Finset.mem_univ _, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩))
    · rw [Finsupp.notMem_support_iff.1 hi]; exact zero_mem J
  have hd₁ : ∀ ij, Algebra.TensorProduct.map mk (AlgHom.id k C.A₁) (d₁ ij) = 0 := fun ij ↦ by
    rw [Algebra.TensorProduct.map_eq_zero_iff_forall_coeff b₁]
    intro i
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    by_cases hi : i ∈ ((Algebra.TensorProduct.basis B' b₁).repr (d₁ ij)).support
    · exact Ideal.subset_span (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨ij, Finset.mem_univ _, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩))
    · rw [Finsupp.notMem_support_iff.1 hi]; exact zero_mem J
  have hglue := hψ.map hc hμ htop _ _ _ _ (gramP_mul_gramQ hrel hK₁) mk
  rw [hmk] at hglue
  have hg₀ : ∀ i j, (Algebra.TensorProduct.map mk (AlgHom.id k C.A₀)).comp ψ₀
      (hσ.gramInvariant hc i j) = Algebra.TensorProduct.map gB (AlgHom.id k C.A₀) (G₀ i j) :=
    fun i j ↦ by
    have h := hd₀ (i, j)
    rw [map_sub, sub_eq_zero] at h
    rw [AlgHom.comp_apply, h, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id, hmk]
  have hg₁ : ∀ i j, (Algebra.TensorProduct.map mk (AlgHom.id k C.A₁)).comp ψ₁
      (hσ.gramInvariant hc i j) = Algebra.TensorProduct.map gB (AlgHom.id k C.A₁) (G₁ i j) :=
    fun i j ↦ by
    have h := hd₁ (i, j)
    rw [map_sub, sub_eq_zero] at h
    rw [AlgHom.comp_apply, h, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id, hmk]
  obtain ⟨U, v, η₀, η₁, hη₀, hη₁, hpt₀, hpt₁, hV₀, hV₁, hv, hvgen, hvG⟩ :=
    exists_gramFamily hrel hσ hc hμ htop hK₁ gB hglue hg₀ hg₁
  refine ⟨B' ⧸ J, inferInstance, inferInstance, inferInstance, inferInstance, U, v,
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Finset.finite_toSet _)), hv, hvgen,
    hvG, fun S _ _ _ _ T w hw hwgen hwG ↦ ?_⟩
  let gS := IsScalarTower.toAlgHom k R S
  obtain ⟨θ₀, θ₁, hθ₀, hθ₁, hW₀, hW₁, hφ, hφG₀, hφG₁⟩ :=
    exists_gluedReduction_of_sections hrel hσ hc hμ htop hK₀ hK₁ gS T w hw hwgen hwG
  obtain ⟨f', ⟨hf₀, hf₁⟩, hf'uniq⟩ := huniv S _ _ hφ
  have hgS : (f'.restrictScalars k).comp ι = gS := AlgHom.ext f'.commutes
  have hJ : J ≤ RingHom.ker f' := Ideal.span_le.2 fun x hx ↦ by
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hx
    rcases hx with ⟨ij, -, hx⟩ | ⟨ij, -, hx⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine (Algebra.TensorProduct.map_eq_zero_iff_forall_coeff b₀ (f'.restrictScalars k) _).1
        ?_ i
      rw [map_sub, ← AlgHom.comp_apply, hf₀, ← AlgHom.comp_apply (Algebra.TensorProduct.map _ _),
        ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hgS, hφG₀, sub_self]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine (Algebra.TensorProduct.map_eq_zero_iff_forall_coeff b₁ (f'.restrictScalars k) _).1
        ?_ i
      rw [map_sub, ← AlgHom.comp_apply, hf₁, ← AlgHom.comp_apply (Algebra.TensorProduct.map _ _),
        ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hgS, hφG₁, sub_self]
  let f : B' ⧸ J →ₐ[R] S := Ideal.Quotient.liftₐ J f' hJ
  have hfmk : (f.restrictScalars k).comp mk = f'.restrictScalars k := AlgHom.ext fun _ ↦ rfl
  refine ⟨f, exists_hom_of_frames hc hμ htop (f.restrictScalars k) hv hw hη₀ hη₁ hθ₀ hθ₁ hV₀ hV₁
    hW₀ hW₁ ?_ ?_, ?_⟩
  · rw [hpt₀, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hfmk, AlgHom.comp_id, hf₀]
  · rw [hpt₁, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, hfmk, AlgHom.comp_id, hf₁]
  rintro g ⟨h, hh⟩
  -- the frames of the images of the sections are those of the sections
  have hη₀' : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T.P₀.coaction
      (h.map₀.comp η₀).toLinearMap :=
    HopfAlgebra.FrameRing.isEquivariant_hom_comp hc h.hom₀ hη₀
  have hη₁' : (HopfAlgebra.FrameRing.coaction hc).IsEquivariant T.P₁.coaction
      (h.map₁.comp η₁).toLinearMap :=
    HopfAlgebra.FrameRing.isEquivariant_hom_comp hc h.hom₁ hη₁
  have hfp₀ := U.P₀.isTorsor.framePoint_comp η₀ hη₀ T.P₀.isTorsor _ h.map₀ h.map_algebraMap₀ hη₀'
  have hfp₁ := U.P₁.isTorsor.framePoint_comp η₁ hη₁ T.P₁.isTorsor _ h.map₁ h.map_algebraMap₁ hη₁'
  have hgS' : (g.restrictScalars k).comp gB = gS := AlgHom.ext g.commutes
  have e₀ : h.map₀.comp η₀ = θ₀ := by
    refine HopfAlgebra.FrameRing.ext_of_frameMatrix (Matrix.ext fun i l ↦ ?_) fun r s ↦ ?_
    · refine Eq.trans ?_ (congrFun (congrFun hW₀ i) l).symm
      show h.map₀ (frameMatrix η₀ i l) = ((w i).1 : Fin n → T.P₀) l
      rw [hV₀, ← hh i]
      rfl
    · show (h.map₀.comp η₀) (invariantProjection hc r s) = θ₀ (invariantProjection hc r s)
      rw [← T.P₀.isTorsor.algebraMap_framePoint _ hη₀', ← T.P₀.isTorsor.algebraMap_framePoint _ hθ₀,
        hfp₀, hpt₀, AlgHom.comp_apply, hglue.proj₀, hφ.proj₀, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, hgS', AlgHom.comp_id]
  have e₁ : h.map₁.comp η₁ = θ₁ := by
    refine HopfAlgebra.FrameRing.ext_of_frameMatrix (Matrix.ext fun i l ↦ ?_) fun r s ↦ ?_
    · refine Eq.trans ?_ (congrFun (congrFun hW₁ i) l).symm
      show h.map₁ (frameMatrix η₁ i l) = ((w i).2 : Fin n → T.P₁) l
      rw [hV₁, ← hh i]
      rfl
    · show (h.map₁.comp η₁) (invariantProjection hc r s) = θ₁ (invariantProjection hc r s)
      rw [← T.P₁.isTorsor.algebraMap_framePoint _ hη₁', ← T.P₁.isTorsor.algebraMap_framePoint _ hθ₁,
        hfp₁, hpt₁, AlgHom.comp_apply, hglue.proj₁, hφ.proj₁, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, hgS', AlgHom.comp_id]
  subst e₀ e₁
  refine AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective R J) |>.1 ((hf'uniq
    (g.comp (Ideal.Quotient.mkₐ R J)) ⟨?_, ?_⟩).trans (AlgHom.ext fun _ ↦ rfl))
  · rw [show (g.comp (Ideal.Quotient.mkₐ R J)).restrictScalars k =
        (g.restrictScalars k).comp mk from rfl, hfp₀, hpt₀, ← AlgHom.comp_assoc,
      ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  · rw [show (g.comp (Ideal.Quotient.mkₐ R J)).restrictScalars k =
        (g.restrictScalars k).comp mk from rfl, hfp₁, hpt₁, ← AlgHom.comp_assoc,
      ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

end ClassicalLanglands.BunG
