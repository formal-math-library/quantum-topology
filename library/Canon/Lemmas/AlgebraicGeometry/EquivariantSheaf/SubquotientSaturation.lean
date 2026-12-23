/-
Maps of subquotients defined modulo an ideal.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardCyclic
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclicHom
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistInverse

/-!
# Maps of subquotients defined modulo an ideal

Enlarging both submodules of a subquotient by the vectors with coordinates in an ideal does not
change its restriction to that ideal when it is cyclic.  So a natural linear map that carries
sections into sections only modulo the ideal still compares it with cyclic data.

## Main definitions and results

* `GradedRingDiagram.Subquotient.saturate`
* `GradedRingDiagram.Subquotient.nonempty_twist_iso_restrictTo_of_mod`
-/

open CategoryTheory Matrix

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {P : Type} [Preorder P] {Z : GradedRingDiagram P} {σ κ : Type} [Fintype σ] [Fintype κ]
  (W : Z.Subquotient κ) (K : ∀ U, Ideal (Z.ring U))
  (hK : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ K U, Z.res h x ∈ K V)

omit [Fintype κ] in
include hK in
/-- Restriction keeps a submodule enlarged by the vectors with coordinates in an ideal. -/
theorem res_mem_sup_pi {S : ∀ U, Submodule (Z.ring U) (κ → Z.ring U)}
    (hS : ∀ {U V : P} (h : U ≤ V) v, v ∈ S U → Z.res h ∘ v ∈ S V) {U V : P} (h : U ≤ V)
    (v : κ → Z.ring U) (hv : v ∈ S U ⊔ Submodule.pi Set.univ fun _ => K U) :
    Z.res h ∘ v ∈ S V ⊔ Submodule.pi Set.univ fun _ => K V := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [show Z.res h ∘ (a + b) = Z.res h ∘ a + Z.res h ∘ b from funext fun i => map_add _ _ _]
  exact Submodule.add_mem_sup (hS h a ha) fun i _ => hK h _ (hb i trivial)

/-- The data enlarged by the vectors with coordinates in the ideal. -/
def saturate : Z.Subquotient κ :=
  (W.exp, ⟨(fun U => W.num U ⊔ Submodule.pi Set.univ fun _ => K U,
    fun U => W.den U ⊔ Submodule.pi Set.univ fun _ => K U), fun h v =>
      ⟨res_mem_sup_pi K hK W.res_num h v, res_mem_sup_pi K hK W.res_den h v⟩⟩)

variable {W K hK}

omit [Fintype σ] [Fintype κ] in
/-- A vector that is in a span modulo the ideal is in the saturation of the span. -/
theorem mem_sup_pi_of_mk_comp_mem {U : P} {S : Submodule (Z.ring U) (κ → Z.ring U)}
    {x : κ → Z.ring U} (hx : Ideal.Quotient.mk (K U) ∘ x ∈
      Submodule.span (Z.ring U ⧸ K U) ((Ideal.Quotient.mk (K U) ∘ ·) '' (S : Set (κ → Z.ring U)))) :
    x ∈ S ⊔ Submodule.pi Set.univ fun _ => K U := by
  suffices ∀ y, y ∈ Submodule.span (Z.ring U ⧸ K U) ((Ideal.Quotient.mk (K U) ∘ ·) ''
      (S : Set (κ → Z.ring U))) → ∃ s ∈ S, Ideal.Quotient.mk (K U) ∘ s = y by
    obtain ⟨s, hs, hsx⟩ := this _ hx
    rw [show x = s + (x - s) from (add_sub_cancel s x).symm]
    exact Submodule.add_mem_sup hs fun i _ => Ideal.Quotient.eq.1 (congrFun hsx i).symm
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact ⟨0, zero_mem S, funext fun _ => map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨t, ht, rfl⟩ := hz
    exact ⟨s + t, add_mem hs ht, funext fun _ => map_add _ _ _⟩
  | smul r y _ hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨r • s, S.smul_mem r hs, funext fun _ => map_mul _ _ _⟩

omit [Fintype σ] in
/-- The saturation of cyclic data with a smaller ideal is cyclic with the ideal. -/
theorem IsCyclicBy.saturate {U : P} {g φ : κ → Z.ring U} {η : ℤ} {I : Ideal (Z.ring U)}
    (h : W.IsCyclicBy U g φ η I) (hle : I ≤ K U) (hc : HasComponents (K U)) :
    (W.saturate K hK).IsCyclicBy U g φ η (K U) where
  mem_num := Submodule.mem_sup_left h.mem_num
  isHomogeneous := h.isHomogeneous
  isHomogeneous_form := h.isHomogeneous_form
  dot_eq_one := h.dot_eq_one
  hasComponents := hc
  dot_den v hv := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [dotProduct_add]
    exact add_mem (hle (h.dot_den a ha))
      (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hb i trivial))
  smul_mem a ha := Submodule.mem_sup_right fun i _ => Ideal.mul_mem_right _ _ ha
  sub_mem v hv := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [show a + b - (φ ⬝ᵥ (a + b)) • g = (a - (φ ⬝ᵥ a) • g) + (b - (φ ⬝ᵥ b) • g) by
      rw [dotProduct_add, add_smul]; abel]
    exact Submodule.add_mem_sup (h.sub_mem a ha) fun i _ => (K U).sub_mem (hb i trivial)
      (Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hb j trivial)))

/-- **A natural map into cyclic data modulo the ideal** gives an isomorphism with their
restriction, when it carries generators to units. -/
theorem nonempty_twist_iso_restrictTo_of_mod (A : Z.Subquotient σ) {m : ℤ}
    (f : ∀ U, (σ → Z.ring U) →ₗ[Z.ring U] (κ → Z.ring U))
    (hnat : ∀ {U V : P} (h : U ≤ V) (v : σ → Z.ring U), Z.res h ∘ f U v = f V (Z.res h ∘ v))
    (hpiece : ∀ U (v : σ → Z.ring U) (k : ℤ), (∀ i, v i ∈ Z.piece U (k - A.exp i)) →
      ∀ j, f U v j ∈ Z.piece U (k + m - W.exp j))
    (hnum : ∀ U, ∀ a ∈ A.num U, f U a ∈ W.num U ⊔ Submodule.pi Set.univ fun _ => K U)
    (hden : ∀ U, ∀ a ∈ A.den U, f U a ∈ W.den U ⊔ Submodule.pi Set.univ fun _ => K U)
    (h : ∀ U : P, ∃ (g φ : σ → Z.ring U) (η : ℤ) (g' φ' : κ → Z.ring U) (η' : ℤ)
      (I : Ideal (Z.ring U)), A.IsCyclicBy U g φ η (K U) ∧ W.IsCyclicBy U g' φ' η' I ∧ I ≤ K U ∧
        IsUnit (Ideal.Quotient.mk (K U) (φ' ⬝ᵥ f U g))) :
    Nonempty ((Z.twist m).obj A.toModule ≅ (W.restrictTo K hK).toModule) := by
  let L : A.LinearHom (W.saturate K hK) m :=
    { lin := f
      mem_num := fun U v hv => hnum U v hv
      mem_den := fun U v _ hv => hden U v hv
      piece := fun U v k _ hv => hpiece U v k hv
      natural := fun {U V} hUV v _ => by rw [hnat hUV, sub_self]; exact zero_mem _ }
  let L₀ : (W.restrictTo K hK).LinearHom (W.saturate K hK) 0 :=
    { lin := fun U => LinearMap.id
      mem_num := fun U v hv => Submodule.mem_sup_left hv
      mem_den := fun U v _ hv => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
        refine Submodule.add_mem_sup ha (Submodule.smul_induction_on hb
          (fun r hr x _ i _ => Ideal.mul_mem_right _ _ hr) fun x y hx hy => add_mem hx hy)
      piece := fun U v k _ hv j => by rw [add_zero]; exact hv j
      natural := fun {U V} hUV v _ => by
        simp only [LinearMap.id_apply, sub_self]
        exact zero_mem _ }
  obtain ⟨e⟩ := L.nonempty_twist_iso_of_isCyclicBy fun U => by
    obtain ⟨g, φ, η, g', φ', η', I, hA, hW, hle, hu⟩ := h U
    exact ⟨g, φ, η, g', φ', η', K U, hA, hW.saturate hle hA.hasComponents, hu⟩
  obtain ⟨e₀⟩ := L₀.nonempty_twist_iso_of_isCyclicBy fun U => by
    obtain ⟨g, φ, η, g', φ', η', I, hA, hW, hle, -⟩ := h U
    have hW' := hW.restrictTo K hK hA.hasComponents
    rw [sup_eq_right.2 hle] at hW'
    refine ⟨g', φ', η', g', φ', η', K U, hW', hW.saturate hle hA.hasComponents, ?_⟩
    rw [LinearMap.id_apply, hW.dot_eq_one, map_one]
    exact isUnit_one
  exact ⟨e ≪≫ e₀.symm ≪≫ twistZeroIso _⟩

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
