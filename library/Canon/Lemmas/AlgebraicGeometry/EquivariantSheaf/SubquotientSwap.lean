/-
The order of a product of subquotients.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientOperations

/-!
# The order of a product of subquotients

Renumbering the basis of the ambient free module gives an isomorphic sheaf, so the product of two
subquotients restricted to a closed subscheme does not depend on their order.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.Subquotient.nonempty_tensor_swap_iso`
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {ι κ : Type}

/-- The map renumbering the basis. -/
def reindexHom (S : X.Subquotient ι) (T : X.Subquotient κ) (e : κ → ι)
    (hexp : ∀ q, T.exp q = S.exp (e q)) (hnum : ∀ U, ∀ v ∈ S.num U, v ∘ e ∈ T.num U)
    (hden : ∀ U, ∀ v ∈ S.den U, v ∘ e ∈ T.den U) : S.LinearHom T 0 where
  lin U := LinearMap.funLeft (X.ring U) (X.ring U) e
  mem_num := hnum
  mem_den U v _ hv := hden U v hv
  piece U v k _ hv q := by
    rw [add_zero, hexp]
    exact hv (e q)
  natural h v _ := by
    show X.res h ∘ (v ∘ e) - (X.res h ∘ v) ∘ e ∈ _
    rw [Function.comp_assoc, sub_self]
    exact zero_mem _

/-- Renumbering there and back is the identity. -/
theorem toHom_reindexHom_comp (S : X.Subquotient ι) (T : X.Subquotient κ) (e : κ → ι) (f : ι → κ)
    (he : ∀ i, e (f i) = i) (hexp hnum hden) (hexp' hnum' hden') :
    (reindexHom S T e hexp hnum hden).toHom ≫ (reindexHom T S f hexp' hnum' hden').toHom =
      𝟙 S.toModule := by
  ext A y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  show (reindexHom T S f hexp' hnum' hden').toHom.hom.app A
    ((reindexHom S T e hexp hnum hden).toHom.hom.app A (Submodule.Quotient.mk v)) = _
  rw [LinearHom.toHom_app_mk, LinearHom.toHom_app_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i => congrArg v.1 (he i)))

/-- **The product of two subquotients on a closed subscheme in either order** is the same sheaf. -/
theorem nonempty_tensor_swap_iso (S : X.Subquotient ι) (T : X.Subquotient κ)
    {I J : ∀ U, Ideal (X.ring U)} (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V)
    (hJ : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ J U, X.res h x ∈ J V) (hIJ : ∀ U, I U = J U) :
    Nonempty (((S.tensorSpan T).restrictTo I hI).toModule ≅
      ((T.tensorSpan S).restrictTo J hJ).toModule) := by
  obtain rfl : I = J := funext hIJ
  have hp {U : P} {σ τ : Type} (M : Submodule (X.ring U) (σ → X.ring U))
      (N : Submodule (X.ring U) (τ → X.ring U)) :
      ∀ v ∈ productSubmodule M N, v ∘ Prod.swap ∈ productSubmodule N M :=
    Submodule.span_le (p := (productSubmodule N M).comap (LinearMap.funLeft _ _ Prod.swap)).2 <| by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.subset_span ⟨b, hb, a, ha, funext fun p => mul_comm _ _⟩
  have hd {σ τ : Type} (S : X.Subquotient σ) (T : X.Subquotient τ) (U : P) :
      ∀ v ∈ ((S.tensorSpan T).restrictTo I hI).den U,
        v ∘ Prod.swap ∈ ((T.tensorSpan S).restrictTo I hI).den U := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    refine add_mem (a := a ∘ Prod.swap) (b := b ∘ Prod.swap) (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right ?_)
    · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
      exact add_mem (a := x ∘ Prod.swap) (b := y ∘ Prod.swap)
        (Submodule.mem_sup_right (hp _ _ x hx)) (Submodule.mem_sup_left (hp _ _ y hy))
    · refine Submodule.smul_induction_on hb (fun r hr x hx => ?_) fun x y hx hy => ?_
      · exact Submodule.smul_mem_smul hr (hp _ _ x hx)
      · exact add_mem hx hy
  exact ⟨{
    hom := (reindexHom ((S.tensorSpan T).restrictTo I hI) ((T.tensorSpan S).restrictTo I hI)
      Prod.swap (fun q => add_comm _ _) (fun U => hp _ _) (hd S T)).toHom
    inv := (reindexHom ((T.tensorSpan S).restrictTo I hI) ((S.tensorSpan T).restrictTo I hI)
      Prod.swap (fun q => add_comm _ _) (fun U => hp _ _) (hd T S)).toHom
    hom_inv_id := toHom_reindexHom_comp _ _ _ _ Prod.swap_swap _ _ _ _ _ _
    inv_hom_id := toHom_reindexHom_comp _ _ _ _ Prod.swap_swap _ _ _ _ _ _ }⟩

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
