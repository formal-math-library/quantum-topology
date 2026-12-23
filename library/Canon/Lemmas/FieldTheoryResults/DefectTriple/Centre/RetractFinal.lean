/-
Strongly final vertices of retracts.
-/
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.SSet.EdgeExtension.Prism
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian

/-!
# Strongly final vertices of retracts

Let a quasicategory `X` be a retract of `Y` and let `t` be strongly final in `Y`.  The image of
`t` in `X` is strongly final as soon as the edge from its image in `Y` to `t` goes to an
invertible edge of `X`: a boundary in `X` ending there is the start of a cylinder in `Y` to the
constant at `t`, whose image in `X` extends backwards along the invertible edge (Lurie, *Higher
topos theory*, Proposition 1.2.12.4 and Proposition 1.2.4.3).

## Main results

* `FieldTheoryResults.DefectTriple.isStronglyFinal_of_retract`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X Y : SSet.{u}}

/-- **A retract of a simplicial set with a strongly final vertex** has one at its image, when the
edge to that vertex goes to an invertible edge. -/
theorem isStronglyFinal_of_retract [Quasicategory X] (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X)
    {t : Y _⦋0⦌} (ht : IsStronglyFinal t) (e : Edge (i.app _ (r.app _ t)) t)
    (he : IsInvertibleEdge (e.map r)) : IsStronglyFinal (r.app _ t) := by
  intro m σ hσ
  obtain ⟨I⟩ := he.nonempty_invStruct
  let y : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex m (Fin.last (m + 1))
  let S : (∂Δ[m + 1] : SSet.{u}).Subcomplex := Subcomplex.ofSimplex y
  let G : (S : SSet.{u}) ⊗ Δ[1] ⟶ Y := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  have hσi : (σ ≫ i).app _ y = i.app _ (r.app _ t) := congrArg (i.app _) hσ
  have hS : S.ι = SSet.const y := by
    ext d x
    exact eq_of_mem_ofSimplex_vertex y x.2 (S.map _ (Subcomplex.mem_ofSimplex_obj y))
  have hend : ∀ (j : Fin 2), lift (𝟙 (S : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      G = SSet.const ((SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm j)) :=
    fun j => by rw [lift_snd_assoc, const_comp]
  have hedge := SSet.yonedaEquiv.apply_symm_apply e.edge
  have h₀ : ι₀ ≫ G = S.ι ≫ σ ≫ i := by
    rw [hS, const_comp, hσi]
    refine (hend 0).trans (congrArg SSet.const ?_)
    exact (δ_one_yonedaEquiv _).symm.trans ((congrArg (Y.δ 1) hedge).trans e.src_eq)
  have h₁ : ι₁ ≫ G = S.ι ≫ SSet.const t := by
    rw [comp_const]
    refine (hend 1).trans (congrArg SSet.const ?_)
    exact (δ_zero_yonedaEquiv _).symm.trans ((congrArg (Y.δ 0) hedge).trans e.tgt_eq)
  obtain ⟨H, hH₀, hH₁, hHS⟩ :=
    ht.exists_extension_ends G (σ ≫ i) (SSet.const t) h₀ h₁ fun n b _ => const_app_zero _ _
  let A : (Δ[m + 1] : SSet.{u}).Subcomplex := ∂Δ[m + 1]
  let g : (EdgeExtension.start (m + 1) : SSet.{u}) ⟶ X :=
    (Subcomplex.unionProd.isPushout Λ[1, 1] A).desc ((β_ _ _).hom ≫ H ≫ r)
      (SSet.const (r.app _ t)) (by
        rw [comp_const]
        refine Eq.trans ?_ ((congrArg (· ≫ r) (comp_const (snd (Λ[1, 1] : SSet.{u})
          (A : SSet.{u})) t)).trans (SSet.const_comp _ _))
        rw [← hH₁]
        simp only [← Category.assoc]
        congr 2
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp
        · simp only [Category.assoc, braiding_hom_snd, whiskerRight_fst, horn_one_one_ι,
            comp_const]
          simp)
  obtain ⟨φ, hφ⟩ := EdgeExtension.exists_extension_prism g fun x hx₀ hx₁ hx₂ => by
    have hid : x.1.1 = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := stdSimplex.ext _ _ fun l => by
      fin_cases l
      exacts [hx₀, hx₁]
    have hx : x = (Subcomplex.unionProd.ι₁ Λ[1, 1] A).app _
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), (∂Δ[m + 1] : SSet.{u}).σ 0 y) :=
      Subtype.ext (Prod.ext hid (stdSimplex.ext _ _ fun l => hx₂ l))
    have hval : g.app _ x = (e.map r).edge := by
      rw [hx]
      refine (congrArg (fun ψ : Δ[1] ⊗ (A : SSet.{u}) ⟶ X => ψ.app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), (∂Δ[m + 1] : SSet.{u}).σ 0 y))
          ((Subcomplex.unionProd.isPushout Λ[1, 1] A).inl_desc _ _ _)).trans ?_
      have hy : (∂Δ[m + 1] : SSet.{u}).σ 0 y ∈ S.obj (op ⦋1⦌) :=
        S.map _ (Subcomplex.mem_ofSimplex_obj y)
      refine congrArg (r.app _) ((congrArg (fun ψ => ψ.app (op ⦋1⦌)
        (⟨_, hy⟩, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hHS).trans ?_)
      exact Equiv.apply_symm_apply SSet.yonedaEquiv e.edge
    rw [hval]
    exact ⟨I.ofEq rfl⟩
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ, ?_⟩
  have hz : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      Subcomplex.unionProd.ι₁ Λ[1, 1] A ≫ g = σ := by
    rw [(Subcomplex.unionProd.isPushout Λ[1, 1] A).inl_desc]
    refine Eq.trans ?_ ((hH₀ =≫ r).trans ((Category.assoc _ _ _).trans
      ((σ ≫= hir).trans (Category.comp_id _))))
    simp only [← Category.assoc]
    congr 2
  rw [← hz, ← hφ]
  rfl

end FieldTheoryResults.DefectTriple

end
