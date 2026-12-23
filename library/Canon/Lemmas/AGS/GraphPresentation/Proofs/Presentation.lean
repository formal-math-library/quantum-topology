import Canon.Lemmas.AGS.GraphPresentation.Coend
import Canon.Lemmas.AGS.GraphPresentation.Ordered
import Canon.Lemmas.AGS.GraphPresentation.Proofs.Hom
import Canon.Lemmas.HandleCalculus.TripletDichromatic.RepRibbon

/-!
# The graph algebra by generators and relations

Alekseev and Schomerus define the graph algebra of a semisimple ribbon Hopf algebra by generators
and relations.  The presented algebra maps to the algebra of the gluing pattern.  The map is
surjective, because the entries of the monodromies span the coend algebra.  It is injective, because
the ordered products of the generators span the presented algebra, so that its dimension is at most
that of the algebra of the gluing pattern.

## Main results

* `AGS.graphAlgebra_presentation`: the graph algebra has the generators and the relations of the
  source.
* `AGS.GraphPresentation.exists_algEquiv_graphAlgebra`: it is isomorphic to the algebra that they
  present.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory BraidedCategory
open scoped Kronecker Matrix

noncomputable section

namespace AGS

open GraphPresentation

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
  [∀ X : FDRep ℂ H, (tensorLeft X).IsLeftAdjoint]
  {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
  {D : GaugeData (fun _ : Unit => H) n} {v κ : H} [BraidedCategory (FDRep ℂ H)]
  {θ : 𝟭 (FDRep ℂ H) ≅ 𝟭 (FDRep ℂ H)}

omit [FiniteDimensional ℂ H] [IsSemisimpleRing H] in
/-- The values of the matrices of the coend are those of the matrices of the loops. -/
theorem GraphPresentation.factorIncl_mem_range {N : ℕ} (P : GluingPattern N)
    (F : CoendAlgebra (FDRep ℂ H)) {B : Type*} [Ring B] [Algebra ℂ B]
    (f : B →ₐ[ℂ] Carrier (P.algebra F).X) (p : Fin N) (I : ι)
    (hf : ∀ a b, ((loopMonodromy θ P F p (object D I)).1
      ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)) :
        Carrier (P.algebra F).X) ∈ f.range) (x) :
    ((F.ι (object D I) ≫ factorIncl F.one N p).1 x : Carrier (P.algebra F).X) ∈ f.range := by
  obtain ⟨c, hc⟩ := exists_loopMonodromy_eq θ
  let V := object D I
  let a : V ≅ V := c.app V
  let M : Vᘁ ⊗ V ⟶ GluingPattern.tensorPow F.X N := loopMonodromy θ P F p V
  have hM : Vᘁ ◁ a.hom ≫ M = F.ι V ≫ factorIncl F.one N p := by
    have h : M = Vᘁ ◁ a.inv ≫ F.ι V ≫ factorIncl F.one N p := hc P F p V
    rw [h, ← whiskerLeft_comp_assoc, a.hom_inv_id, whiskerLeft_id, Category.id_comp]
  let T : Module.Dual ℂ (n I → ℂ) ⊗[ℂ] (n I → ℂ) →ₗ[ℂ] Carrier (P.algebra F).X := M.1
  have key : ∀ y, T y ∈ f.range := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact (map_zero T).symm ▸ f.range.zero_mem
    | add s t hs ht => exact (map_add T s t).symm ▸ f.range.add_mem hs ht
    | tmul φ v =>
      have hφ : φ = ∑ i, φ (Pi.single i 1) • LinearMap.proj i := by
        ext i
        simp [Pi.single_apply]
      rw [hφ, pi_eq_sum_univ' v, TensorProduct.sum_tmul, map_sum]
      refine sum_mem fun i _ => ?_
      rw [TensorProduct.tmul_sum, map_sum]
      refine sum_mem fun j _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul]
      exact f.range.smul_mem (f.range.smul_mem (hf i j) _) _
  exact (congrArg Subtype.val hM) ▸ key _

/-- The algebra with the generators and relations of the graph algebra is isomorphic to it. -/
theorem GraphPresentation.exists_algEquiv_graphAlgebra (hD : IsSymmetry D v κ)
    (hβ : ∀ V W : FDRep ℂ H, (β_ V W).hom.1 =
      (TensorProduct.comm ℂ V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W (D.rMatrix ()))
    (hθ : ∀ V : FDRep ℂ H, (θ.hom.app V).1 = V.ρ κ) (F : CoendAlgebra (FDRep ℂ H)) (g m : ℕ) :
    ∃ e : Presented D g m ≃ₐ[ℂ] Carrier (graphAlgebra F g m).X, ∀ p I a b,
      e (generator D p I a b) =
        (loopMonodromy θ (graphPattern g m) F p.position (object D I)).1
          ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)) := by
  obtain ⟨φ, hφ⟩ := hD.exists_algHom hβ hθ F g m
  have := HandleCalculus.isFusion_fdRep (k := ℂ) (H := H)
  have := finite_labels hD
  let _ := Fintype.ofFinite ι
  have hs : Function.Surjective φ :=
    surjective_of_legs (graphPattern g m) F φ (object D) (iSup_range_coend hD F) fun p I =>
      factorIncl_mem_range (θ := θ) (graphPattern g m) F φ p I fun a b => by
        obtain ⟨q, rfl⟩ := Loop.bijective_position.2 p
        exact ⟨_, hφ q I a b⟩
  obtain ⟨hfin, hle⟩ := finrank_presented_le (D := D) (g := g) (m := m) hD.exists_trivial
  have hd : Module.finrank ℂ (Carrier (graphAlgebra F g m).X) =
      (∑ I, Fintype.card (n I) ^ 2) ^ (2 * g + m) :=
    (finrank_algebra (graphPattern g m) F).trans (by rw [finrank_coend hD F])
  have hfin' : Module.Finite ℂ (Carrier (graphAlgebra F g m).X) :=
    Module.Finite.of_surjective φ.toLinearMap hs
  have heq : Module.finrank ℂ (Presented D g m) =
      Module.finrank ℂ (Carrier (graphAlgebra F g m).X) :=
    (hle.trans_eq hd.symm).antisymm (LinearMap.finrank_le_finrank_of_surjective
      (f := φ.toLinearMap) hs)
  have hb : Function.Bijective φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) heq).2 hs, hs⟩
  exact ⟨AlgEquiv.ofBijective φ hb, hφ⟩

/-- **The graph algebra by generators and relations.**  Let `H` be a semisimple ribbon Hopf algebra
with the R-matrix `R`, with representations `τ^I`, one in each class of irreducible ones, and with
Clebsch–Gordan maps `C^a[IJ|K]` in the normalisation of Alekseev and Schomerus, for the square root
`κ` of the ribbon element.  Let `M p I` be the matrix at `τ^I` of the monodromy of a loop `p` of the
graph, with entries in the graph algebra.  These entries generate the graph algebra, and they are
subject to the relations of the source alone: matrices `X p I` with entries in an algebra are the
images of the `M p I` under a homomorphism if and only if they obey the following relations, where
the indices `1` and `2` stand for the factors of `τ^I ⊗ τ^J`.

* `X₁^I R^{IJ} X₂^J = ∑ C^a[IJ|K]^* X^K C^a[IJ|K]` for every loop;
* `(R⁻¹)^{IJ} A₁^I R^{IJ} B₂^J = B₂^J (R')^{IJ} A₁^I R^{IJ}` for the two loops of a handle;
* `(R⁻¹)^{IJ} X₁^I R^{IJ} Y₂^J = Y₂^J (R⁻¹)^{IJ} X₁^I R^{IJ}` for a loop `X` before a loop `Y`; the
  order is that of `M_1, …, M_m` and then of the handles;
* the matrix of the trivial representation is the unit matrix.

Here `Carrier L` is the underlying algebra of an algebra `L` in the category of representations,
`pair D A I J u` is the matrix `u^{IJ} = (τ^I ⊗ τ^J)(u)`, and `p.position` is the place of the loop
`p` in the pattern of the graph. -/
theorem graphAlgebra_presentation (hD : IsSymmetry D v κ)
    (hβ : ∀ V W : FDRep ℂ H, (β_ V W).hom.1 =
      (TensorProduct.comm ℂ V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W (D.rMatrix ()))
    (hθ : ∀ V : FDRep ℂ H, (θ.hom.app V).1 = V.ρ κ) (F : CoendAlgebra (FDRep ℂ H)) (g m : ℕ)
    {M : Loop g m → ∀ I, Matrix (n I) (n I) (Carrier (graphAlgebra F g m).X)}
    (hM : ∀ p I a b, M p I a b =
      (loopMonodromy θ (graphPattern g m) F p.position (object D I)).1
        ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)))
    {A : Type*} [Ring A] [Algebra ℂ A] (X : Loop g m → ∀ I, Matrix (n I) (n I) A) :
    Algebra.adjoin ℂ {x | ∃ p I a b, M p I a b = x} = ⊤ ∧
    ((∃ f : Carrier (graphAlgebra F g m).X →ₐ[ℂ] A, ∀ p I, (M p I).map f = X p I) ↔
      (∀ p I J, (X p I ⊗ₖ 1) * pair D A I J (D.rMatrix ()) * (1 ⊗ₖ X p J) =
        ∑ K ∈ (D.mult I J).support, ∑ a, (D.cg () I J K a)ᴴ.map (algebraMap ℂ A) * X p K *
          (D.cg () I J K a).map (algebraMap ℂ A)) ∧
      (∀ i I J, pair D A I J (Ring.inverse (D.rMatrix ())) * (X (.A i) I ⊗ₖ 1) *
          pair D A I J (D.rMatrix ()) * (1 ⊗ₖ X (.B i) J) =
        (1 ⊗ₖ X (.B i) J) * pair D A I J (TensorProduct.comm ℂ H H (D.rMatrix ())) *
          (X (.A i) I ⊗ₖ 1) * pair D A I J (D.rMatrix ())) ∧
      (∀ p q, p.Before q → ∀ I J, pair D A I J (Ring.inverse (D.rMatrix ())) * (X p I ⊗ₖ 1) *
          pair D A I J (D.rMatrix ()) * (1 ⊗ₖ X q J) =
        (1 ⊗ₖ X q J) * pair D A I J (Ring.inverse (D.rMatrix ())) * (X p I ⊗ₖ 1) *
          pair D A I J (D.rMatrix ())) ∧
      ∀ p I, (∀ ξ, D.rep () I ξ = algebraMap ℂ _ (Coalgebra.counit ξ : ℂ)) → X p I = 1) := by
  obtain ⟨e, he⟩ := exists_algEquiv_graphAlgebra hD hβ hθ F g m
  have he' : ∀ p I, (GraphPresentation.generator D p I).map e = M p I := fun p I =>
    Matrix.ext fun a b => (he p I a b).trans (hM p I a b).symm
  refine ⟨?_, (exists_algHom_iff e he').trans
    ⟨fun h => ⟨fun p I J => h.1 _ _ _ _ (.fusion p), fun i I J => h.1 _ _ _ _ (.handle i),
      fun p q hpq I J => h.1 _ _ _ _ (.exchange hpq), h.2⟩,
      fun h => ⟨fun I J S T hST => ?_, h.2.2.2⟩⟩⟩
  · rw [eq_top_iff, ← (AlgHom.range_eq_top (e.toAlgHom.comp (RingQuot.mkAlgHom ℂ (Rel D)))).2
      (e.surjective.comp (RingQuot.mkAlgHom_surjective ℂ _)), ← Algebra.map_top,
      ← FreeAlgebra.adjoin_range_ι, AlgHom.map_adjoin]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨_, ⟨⟨p, I, a, b⟩, rfl⟩, rfl⟩
    exact ⟨p, I, a, b, (congrFun (congrFun (he' p I) a) b).symm⟩
  · cases hST with
    | fusion p => exact h.1 p I J
    | handle i => exact h.2.1 i I J
    | exchange hpq => exact h.2.2.1 _ _ hpq I J

end AGS

end
