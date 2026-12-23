/-
Transforms of composite kernels.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleTransforms
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.EvaluationRelation
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelsCoherent

/-!
# The transform of the kernel of a diagram

When the transform of the diagonal is the identity and that of a convolution the composite, both on
bounded coherent objects, the transform of the composite kernel of a diagram agrees there with the
composite of the transforms of its pieces.

## Main results

* `CautisKamnitzer.nonempty_transform_composedKernel_iso`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram Pretriangulated Limits

noncomputable section

namespace CautisKamnitzer

variable {w : Fin 2 → ℤ} {N b : ℕ}

/-- The diagonal is bounded coherent. -/
theorem isBoundedCoherent_diagonal (hb : b ≤ N) :
    isBoundedCoherent _ ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hb 2 w)) :=
  isBoundedCoherent_singleFunctor (isCoherent_diagonalSheaf hb 2 w) 0

variable (w) {u v : List Bool}

/-- Every line of a diagram has at most as many points as its width. -/
theorem TangleDiagram.length_cod_le_width (D : TangleDiagram u v) :
    ∀ l ∈ D.1, (l.cod Bool.not PEmpty.elim).length ≤ D.width := fun _ hl =>
  (show _ ≤ (D.1.map fun l => (l.cod Bool.not PEmpty.elim).length).foldr max 0 from
    List.le_max_of_le (List.mem_map_of_mem hl) le_rfl).trans (le_max_right _ _)

open GradedRingDiagram in
/-- **The transform of the composite kernel of a diagram is the composite of the transforms of its
pieces** on bounded coherent objects, when diagonals act by identities and convolutions by
composites. -/
theorem nonempty_transform_composedKernel_iso
    (hunit : ∀ (n : ℕ) (hn : n ≤ N), letI := wordOrder n
      Nonempty ((isBoundedCoherent (chartDiagram hn 2 w)).ι ⋙
        (fourierMukai (chartDiagram hn 2 w) (chartDiagram hn 2 w)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)) ≅
        (isBoundedCoherent (chartDiagram hn 2 w)).ι))
    (hcomp : ∀ (k m n : ℕ) (hk : k ≤ N) (hm : m ≤ N) (hn : n ≤ N),
      letI := wordOrder k
      letI := wordOrder m
      ∀ (P : DerivedCategory ((chartDiagram hk 2 w).prod (chartDiagram hm 2 w)).Modules)
        (Q : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules),
      isBoundedCoherent _ P → isBoundedCoherent _ Q →
      Nonempty ((isBoundedCoherent (chartDiagram hk 2 w)).ι ⋙
          (fourierMukai (chartDiagram hk 2 w) (chartDiagram hn 2 w)).obj
            (((convolution (chartDiagram hk 2 w) (chartDiagram hm 2 w)
              (chartDiagram hn 2 w)).obj Q).obj P) ≅
        (isBoundedCoherent (chartDiagram hk 2 w)).ι ⋙
          (fourierMukai (chartDiagram hk 2 w) (chartDiagram hm 2 w)).obj P ⋙
            (fourierMukai (chartDiagram hm 2 w) (chartDiagram hn 2 w)).obj Q))
    {T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules}
    (hT : ∀ l a ha₂ i, isBoundedCoherent _ (T l a ha₂ i)) (D : TangleDiagram u v)
    (hv : v.length ≤ N) (hu : u.length ≤ N) (hD : D.width ≤ N) :
    letI := wordOrder v.length
    Nonempty ((isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙
        (fourierMukai (chartDiagram hv 2 w) (chartDiagram hu 2 w)).obj
          (composedKernel w T D hv hu) ≅
      (isBoundedCoherent (chartDiagram hv 2 w)).ι ⋙ composedTransform w T D hv hu) := by
  refine (D.evaluate_rel
    (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    (K' := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory (chartDiagram ha 2 w).Modules ⥤
        DerivedCategory (chartDiagram hb 2 w).Modules)
    (fun a b x f => ∀ (ha : a ≤ N) (hb : b ≤ N),
      letI := wordOrder a
      isBoundedCoherent _ (x ha hb) ∧
      Nonempty ((isBoundedCoherent (chartDiagram ha 2 w)).ι ⋙
          (fourierMukai (chartDiagram ha 2 w) (chartDiagram hb 2 w)).obj (x ha hb) ≅
        (isBoundedCoherent (chartDiagram ha 2 w)).ι ⋙ f ha hb))
    (fun n => n ≤ N) ?_ ?_ ?_ ?_ ?_
    (fun l hl => (D.length_cod_le_width l hl).trans hD) hv hu).2
  · exact fun k ha _ => ⟨isBoundedCoherent_diagonal ha,
      (hunit k ha).map fun e => e ≪≫ (Functor.rightUnitor _).symm⟩
  · intro k m n hm y G x F hy hx hk hn
    let := wordOrder k
    let := wordOrder m
    obtain ⟨hPbc, ⟨eP⟩⟩ := hx hk hm
    obtain ⟨hQbc, ⟨eQ⟩⟩ := hy hm hn
    simp only [dif_pos hm]
    refine ⟨isBoundedCoherent_convolution hm 2 w (isPolynomialLocalization_chartDiagram hk 2 w)
      (isPolynomialLocalization_chartDiagram hn 2 w) hQbc hPbc, ?_⟩
    obtain ⟨e⟩ := hcomp k m n hk hm hn _ _ hPbc hQbc
    let L := (isBoundedCoherent (chartDiagram hm 2 w)).lift
      ((isBoundedCoherent (chartDiagram hk 2 w)).ι ⋙
        (fourierMukai (chartDiagram hk 2 w) (chartDiagram hm 2 w)).obj (x hk hm))
      fun A => isBoundedCoherent_fourierMukai hk 2 w (isPolynomialLocalization_chartDiagram hm 2 w)
        hPbc A.property
    let eL := (isBoundedCoherent (chartDiagram hm 2 w)).liftCompιIso
      ((isBoundedCoherent (chartDiagram hk 2 w)).ι ⋙
        (fourierMukai (chartDiagram hk 2 w) (chartDiagram hm 2 w)).obj (x hk hm))
      fun A => isBoundedCoherent_fourierMukai hk 2 w (isPolynomialLocalization_chartDiagram hm 2 w)
        hPbc A.property
    exact ⟨e ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eL.symm _ ≪≫ Functor.associator L _ _ ≪≫
      Functor.isoWhiskerLeft L eQ ≪≫ (Functor.associator L _ _).symm ≪≫
      Functor.isoWhiskerRight (eL ≪≫ eP) _ ≪≫ Functor.associator _ _ _⟩
  · exact fun k i ha ha₂ => ⟨isBoundedCoherent_capKernel w ha ha₂ i, ⟨Iso.refl _⟩⟩
  · exact fun k i ha₂ ha => ⟨isBoundedCoherent_cupKernel w ha₂ ha i, ⟨Iso.refl _⟩⟩
  · exact fun l k i ha₂ _ => ⟨hT l k ha₂ i, ⟨Iso.refl _⟩⟩

end CautisKamnitzer

end
