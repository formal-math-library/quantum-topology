/-
The exchange of handles is a Lagrangian cobordism.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.ExchangeClass
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumHandlebody

/-!
# Exchanges of handles are Lagrangian

A slide which ends with the handles of `F_n` in a row again extends over the handlebody `V_n`.  So
it carries the curves that bound in `V_n` to such curves, and its mapping cylinder is a Lagrangian
cobordism.

## Main results

* `ComplementaryLemmas.isLagrangian_mappingCylinder_of_slidesAlong`: the mapping cylinder of a slide of the
  handles and that of its inverse are Lagrangian.
* `ComplementaryLemmas.exists_isLagrangian_of_isHandleExchange`: the exchange of the handles of two surfaces
  and its inverse are Lagrangian.
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations FurtherTheory Function Set StatementNotions
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- A map which moves the handles to standard places maps the handlebody into itself. -/
theorem mapsTo_standardHandlebody_onSurface {f : ℝ × ℝ → ℝ × ℝ}
    (hf : MovesHandles (rowPlaces π) f) :
    MapsTo (onSurface f) (standardHandlebody n) (standardHandlebody n) := by
  rintro q ⟨h0, h1, h⟩
  have hsq : ‖f (q 0, q 1)‖ ≤ 1 := by
    by_contra h'
    have e := hf.1.1 (hf.2.1 _ (not_le.1 h').le)
    exact h' (e.symm ▸ max_le h0 h1)
  exact ⟨(le_max_left _ _).trans hsq, (le_max_right _ _).trans hsq, h.imp id fun ⟨h2, i, hi⟩ =>
    ⟨h2, π i, (hf.coreDistSq_onSurface (mem_footRegion hi)).trans_le hi⟩⟩

/-- A homeomorphism of the surface which moves the handles to standard places keeps the
Lagrangian. -/
theorem map_surfaceLagrangian_le_of_movesHandles {f : C(ℝ × ℝ, ℝ × ℝ)}
    (hf : MovesHandles (rowPlaces π) f) (φ : C(standardSurface n, standardSurface n))
    (h : ∀ q : standardSurface n, (φ q : Space) = onSurface f q) :
    (surfaceLagrangian n).map (firstHomologyMap φ) ≤ surfaceLagrangian n :=
  map_surfaceLagrangian_le φ (onSurface f) (by unfold onSurface; fun_prop)
    (mapsTo_standardHandlebody_onSurface hf) h

/-- **The mapping cylinders of a slide of the handles** which leaves them in a row, and of its
inverse, are Lagrangian cobordisms. -/
theorem isLagrangian_mappingCylinder_of_slidesAlong {P : I → Fin n → ℝ × ℝ}
    {φ : standardSurface n ≃ₜ standardSurface n} (h : SlidesAlong P φ) (hP : P 1 = rowPlaces π) :
    (Cobordism.mappingCylinder φ h.fixesRim).IsLagrangian ∧
      (Cobordism.mappingCylinder φ.symm h.fixesRim.symm).IsLagrangian := by
  obtain ⟨Φ, hΦ, -, h1⟩ := h
  obtain ⟨Ψ, hΨ⟩ := exists_inverseFamily Φ (fun τ => (hΦ τ).1) fun τ => (hΦ τ).2.1
  have hf : MovesHandles (rowPlaces π) fun p => Φ (1, p) := hP ▸ hΦ 1
  refine ⟨(Cobordism.isLagrangian_mappingCylinder_iff _).2
    (map_surfaceLagrangian_le_of_movesHandles (f := ⟨fun p => Φ (1, p), by fun_prop⟩) hf _ h1),
    (Cobordism.isLagrangian_mappingCylinder_iff _).2
      (map_surfaceLagrangian_le_of_movesHandles (f := ⟨fun p => Ψ (1, p), by fun_prop⟩) (π := π.symm)
        ?_ _ fun q => ?_)⟩
  · have e : (fun p => Ψ (1, p)) = surjInv hf.1.2 := funext fun p => by
      obtain ⟨q, rfl⟩ := hf.1.2 p
      exact (hΨ 1 q).trans (leftInverse_surjInv hf.1 q).symm
    show MovesHandles _ fun p => Ψ (1, p)
    rw [e]
    exact hf.surjInv
  · obtain ⟨x, rfl⟩ := φ.surjective q
    show ((φ.symm (φ x) : standardSurface n) : Space) = _
    rw [φ.symm_apply_apply, h1]
    exact (onSurface_eq_self (f := fun p => Ψ (1, Φ (1, p))) (hΨ 1 _)).symm

open RelativeCobordismCat

/-- Exchanges of handles are Lagrangian, and so are their inverses. -/
theorem exists_isLagrangian_of_isExchange {a s t : ℕ} (hn : a + s + t ≤ n) {c : of n ⟶ of n}
    (hc : IsExchange n a s t c) :
    (∃ M : Cobordism n n, CobordismClass.mk M = c ∧ M.IsLagrangian) ∧
      ∃ d : of n ⟶ of n, c ≫ d = 𝟙 (of n) ∧
        ∃ M : Cobordism n n, CobordismClass.mk M = d ∧ M.IsLagrangian := by
  obtain ⟨φ, h, rfl⟩ := hc
  obtain ⟨h1, h2⟩ := isLagrangian_mappingCylinder_of_slidesAlong h (exchangePlaces_one hn)
  refine ⟨⟨_, rfl, h2⟩, CobordismClass.mk (Cobordism.mappingCylinder φ h.fixesRim), ?_, _, rfl, h1⟩
  refine (CobordismClass.comp_mk
    (Cobordism.isComposite_mappingCylinder h.fixesRim h.fixesRim.symm)).trans ?_
  have e : φ.trans φ.symm = Homeomorph.refl _ := φ.self_trans_symm
  simp only [e]
  exact Quot.sound Cobordism.equivalent_mappingCylinder_refl

variable {A B C : RelativeCobordismCat}

theorem exists_isLagrangian_eqToHom (h : A = B) :
    ∃ M : Cobordism B A, CobordismClass.mk M = (eqToHom h : A ⟶ B) ∧ M.IsLagrangian := by
  subst h
  exact ⟨Cobordism.identity A, rfl, Cobordism.isLagrangian_identity A⟩

theorem exists_isLagrangian_comp {f : A ⟶ B} {g : B ⟶ C}
    (hf : ∃ M : Cobordism B A, CobordismClass.mk M = f ∧ M.IsLagrangian)
    (hg : ∃ M : Cobordism C B, CobordismClass.mk M = g ∧ M.IsLagrangian) :
    ∃ M : Cobordism C A, CobordismClass.mk M = f ≫ g ∧ M.IsLagrangian :=
  (LagrangianClass.comp ⟨g, hg⟩ ⟨f, hf⟩).2

/-- **The exchange of the handles of two surfaces is Lagrangian**, and so is its inverse. -/
theorem exists_isLagrangian_of_isHandleExchange (β : A ⊗ B ≅ B ⊗ A)
    (hβ : IsHandleExchange A B β.hom) :
    (∃ M, CobordismClass.mk M = β.hom ∧ M.IsLagrangian) ∧
      ∃ M, CobordismClass.mk M = β.inv ∧ M.IsLagrangian := by
  obtain ⟨c, hc, e⟩ := hβ
  have hn : ∀ x y : ℕ, 0 + x + y ≤ x + y := fun x y => by omega
  obtain ⟨h1, d, h, h2⟩ : (∃ M, CobordismClass.mk M = c ∧ M.IsLagrangian) ∧
      ∃ d : A ⊗ B ⟶ A ⊗ B, c ≫ d = 𝟙 (A ⊗ B) ∧ ∃ M, CobordismClass.mk M = d ∧ M.IsLagrangian :=
    exists_isLagrangian_of_isExchange (hn A B) hc
  have k : β.inv = eqToHom (tensor_comm A B).symm ≫ d := by
    rw [← cancel_epi β.hom, β.hom_inv_id, ← e, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    exact h.symm
  rw [← e, k]
  exact ⟨exists_isLagrangian_comp h1 (exists_isLagrangian_eqToHom _),
    exists_isLagrangian_comp (exists_isLagrangian_eqToHom _) h2⟩

end ComplementaryLemmas

end
