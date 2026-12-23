/-
Products of line bundles of the middle factor on a composite.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositeIdeal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardCyclic
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientContraction
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclicHom

/-!
# Products of line bundles of the middle factor on a composite

Two trivialised subquotients of the middle factor, pulled back to two correspondences and then to
their composite, multiply to the structure sheaf of the composite up to twist when a natural map of
coordinates pairs them to zero on the sections set to zero and to a unit on generators.

## Main results

* `GradedRingDiagram.Subquotient.isTrivialisedBy_unit`
* `GradedRingDiagram.Subquotient.nonempty_twist_pairing_iso`
-/

open CategoryTheory Matrix

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

/-- The pairing of a submodule through a linear map with another vanishes when it does on
generators. -/
theorem dotProduct_eq_zero_of_mem_span {C κ κ' : Type} [CommRing C] [Fintype κ']
    (f : (κ → C) →ₗ[C] (κ' → C)) {s : Set (κ → C)} {t : Set (κ' → C)}
    (h : ∀ a ∈ s, ∀ b ∈ t, f a ⬝ᵥ b = 0) {a : κ → C} (ha : a ∈ Submodule.span C s) {b : κ' → C}
    (hb : b ∈ Submodule.span C t) : f a ⬝ᵥ b = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb => exact h a ha b hb
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul r x _ hx => rw [dotProduct_smul, hx, smul_zero]
  | zero => rw [map_zero, zero_dotProduct]
  | add x y _ _ hx hy => rw [map_add, add_dotProduct, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, smul_dotProduct, hx, smul_zero]

/-- The structure sheaf is trivialised by one on every open. -/
theorem isTrivialisedBy_unit {P : Type} [Preorder P] {X : GradedRingDiagram P} (U : P) :
    (unit X).IsTrivialisedBy U (fun _ => 1) (fun _ => 1) 0 where
  mem_num := Submodule.mem_top
  isHomogeneous := fun _ => one_mem_piece _
  isHomogeneous_form := fun _ => by
    show (1 : X.ring U) ∈ X.piece U (-0 - -0)
    rw [sub_self]
    exact one_mem_piece _
  dot_eq_one := by simp [dotProduct]
  dot_den := fun v hv => by rw [(Submodule.mem_bot _).1 hv, dotProduct_zero]
  sub_mem := fun v _ => (Submodule.mem_bot _).2 (funext fun _ => by simp [dotProduct])

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  {X : GradedRingDiagram P} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Z : GradedRingDiagram R} {κ κ' : Type} [Fintype κ] [Fintype κ']
  (T : Y.Subquotient κ) (T' : Y.Subquotient κ')
  {I : ∀ U, Ideal ((X.prod Y).ring U)} {J : ∀ U, Ideal ((Y.prod Z).ring U)}
  {L : ∀ V, Ideal ((X.prod Z).ring V)}
  (hI : ∀ {U V} (h : U ≤ V), ∀ x ∈ I U, (X.prod Y).res h x ∈ I V)
  (hJ : ∀ {U V} (h : U ≤ V), ∀ x ∈ J U, (Y.prod Z).res h x ∈ J V)
  (hL : ∀ {U V} (h : U ≤ V), ∀ x ∈ L U, (X.prod Z).res h x ∈ L V)

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- **A pairing of the middle factor on a composite** makes the product of two subquotients a twist
of the structure sheaf pulled back from the outer factors. -/
theorem nonempty_twist_pairing_iso (m : ℤ)
    (f : ∀ (A : Type) [CommRing A], (κ → A) →ₗ[A] (κ' → A))
    (hf : ∀ (A B : Type) [CommRing A] [CommRing B] (g : A →+* B) (v : κ → A),
      g ∘ f A v = f B (g ∘ v))
    (hweight : ∀ (U : {s : Finset ι // s.Nonempty} × P × R)
      (v : κ → (Y.prod (X.prod Z)).ring U) (k : ℤ),
      (∀ x, v x ∈ (Y.prod (X.prod Z)).piece U (k - T.exp x)) →
      ∀ x, f _ v x ∈ (Y.prod (X.prod Z)).piece U (k + m + T'.exp x))
    (hIc : ∀ U, HasComponents (I U)) (hJc : ∀ U, HasComponents (J U))
    (hLc : ∀ V, HasComponents (L V))
    (hLK : ∀ U : {s : Finset ι // s.Nonempty} × P × R, ∀ r ∈ L ((Map.snd Y (X.prod Z)).base U),
      (Map.snd Y (X.prod Z)).app U r ∈ compositeIdeal X Y Z I J U)
    (hpair : ∀ (U : {s : Finset ι // s.Nonempty} × P × R),
      let χ := (Ideal.Quotient.mk (compositeIdeal X Y Z I J U)).comp
        ((Map.fst Y (X.prod Z)).app U).toRingHom
      (∀ a b, (a ∈ T.den U.1 ∧ b ∈ T'.num U.1) ∨ (a ∈ T.num U.1 ∧ b ∈ T'.den U.1) →
          f _ (χ ∘ a) ⬝ᵥ (χ ∘ b) = 0) ∧
        ∃ (g φ : κ → Y.ring U.1) (η : ℤ) (g' φ' : κ' → Y.ring U.1) (η' : ℤ),
          T.IsTrivialisedBy U.1 g φ η ∧ T'.IsTrivialisedBy U.1 g' φ' η' ∧
            IsUnit (f _ (χ ∘ g) ⬝ᵥ (χ ∘ g'))) :
    Nonempty (((Y.prod (X.prod Z)).twist m).obj
      ((((T.pullbackSpan (Map.snd X Y)).restrictTo I hI).pullbackSpan (Map.proj₁₂ X Y Z)).tensorSpan
        (((T'.pullbackSpan (Map.fst Y Z)).restrictTo J hJ).pullbackSpan
          (Map.proj₂₃ X Y Z))).toModule ≅
      ((((unit (X.prod Z)).restrictTo L hL).pullbackSpan (Map.snd Y (X.prod Z))).restrictTo
        (compositeIdeal X Y Z I J)
          fun h x hx => res_mem_compositeIdeal hI hJ h x hx).toModule) := by
  let W₀ := ((unit (X.prod Z)).restrictTo L hL).pullbackSpan (Map.snd Y (X.prod Z))
  have hone : ∀ U, (fun _ : PUnit => (1 : (Y.prod (X.prod Z)).ring U)) ∈ W₀.num U := fun U =>
    Submodule.subset_span ⟨fun _ => 1, Submodule.mem_top, funext fun _ => map_one _⟩
  have hsmul : ∀ U (v : PUnit → (Y.prod (X.prod Z)).ring U),
      v = v PUnit.unit • fun _ : PUnit => (1 : (Y.prod (X.prod Z)).ring U) :=
    fun U v => funext fun _ => by simp
  refine (contraction (A := ((T.pullbackSpan (Map.snd X Y)).restrictTo I hI).pullbackSpan
      (Map.proj₁₂ X Y Z)) (B := ((T'.pullbackSpan (Map.fst Y Z)).restrictTo J hJ).pullbackSpan
      (Map.proj₂₃ X Y Z)) (W := W₀.restrictTo (compositeIdeal X Y Z I J)
        fun h x hx => res_mem_compositeIdeal hI hJ h x hx) (m := m)
    (fun U => f ((Y.prod (X.prod Z)).ring U)) (compositeIdeal X Y Z I J) rfl
    (fun U => top_le_iff.1 fun v _ => (hsmul U v).symm ▸ Submodule.smul_mem _ _ (hone U))
    (fun U r hr => (hsmul U fun _ => r).symm ▸
      Submodule.mem_sup_right (Submodule.smul_mem_smul hr (hone U)))
    (fun h v => hf _ _ ((Y.prod (X.prod Z)).res h).toRingHom v) hweight ?_
    ).nonempty_twist_iso_of_isCyclicBy fun U => ?_
  · intro U a b h
    let θ := Ideal.Quotient.mk (compositeIdeal X Y Z I J U)
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_dotProduct, hf _ _ θ]
    have e₁ : θ.comp (((Map.proj₁₂ X Y Z).app U).comp ((Map.snd X Y).app _)).toRingHom =
        θ.comp ((Map.fst Y (X.prod Z)).app U).toRingHom :=
      congrArg (fun g => θ.comp g.toRingHom) (Map.proj₁₂_app_comp_snd U)
    have e₂ : θ.comp (((Map.proj₂₃ X Y Z).app U).comp ((Map.fst Y Z).app _)).toRingHom =
        θ.comp ((Map.fst Y (X.prod Z)).app U).toRingHom :=
      congrArg (fun g => θ.comp g.toRingHom) (Map.proj₂₃_app_comp_fst U)
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine dotProduct_eq_zero_of_mem_span _ ?_
        (comp_mem_span_of_mem_den _ _ θ (fun r hr => Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr))) ha)
        (comp_mem_span_of_mem_num _ _ θ hb)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact e₁.symm ▸ e₂.symm ▸ (hpair U).1 x y (.inl ⟨hx, hy⟩)
    · refine dotProduct_eq_zero_of_mem_span _ ?_
        (comp_mem_span_of_mem_num _ _ θ ha)
        (comp_mem_span_of_mem_den _ _ θ (fun r hr => Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))) hb)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact e₁.symm ▸ e₂.symm ▸ (hpair U).1 x y (.inr ⟨hx, hy⟩)
  · obtain ⟨-, g, φ, η, g', φ', η', hg, hg', hu⟩ := hpair U
    let K := compositeIdeal X Y Z I J U
    let θ := Ideal.Quotient.mk K
    have hS := ((hg.pullback (Map.snd X Y) (V := (U.2.1, U.1))).isCyclicBy_restrictTo I hI
      (hIc _)).pullback (Map.proj₁₂ X Y Z) (V := U)
    have hT := ((hg'.pullback (Map.fst Y Z) (V := (U.1, U.2.2))).isCyclicBy_restrictTo J hJ
      (hJc _)).pullback (Map.proj₂₃ X Y Z) (V := U)
    have hW := (((isTrivialisedBy_unit ((Map.snd Y (X.prod Z)).base U)).isCyclicBy_restrictTo L hL
      (hLc _)).pullback (Map.snd Y (X.prod Z)) (V := U)).restrictTo (compositeIdeal X Y Z I J)
        (fun h x hx => res_mem_compositeIdeal hI hJ h x hx) (hasComponents_compositeIdeal hIc hJc U)
    rw [sup_eq_right.2 (Ideal.map_le_iff_le_comap.2 (hLK U))] at hW
    refine ⟨_, _, _, _, _, _, _, hS.tensor hT, hW, ?_⟩
    refine (congrArg IsUnit ?_).mpr hu
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Function.comp_apply, map_one,
      one_mul]
    refine (congrArg θ (pairSum_mul (f ((Y.prod (X.prod Z)).ring U)) _ _)).trans ?_
    refine (θ.map_dotProduct _ _).trans ?_
    rw [hf _ _ θ]
    exact congrArg₂ (fun u v => f _ u ⬝ᵥ v)
      (funext fun x => congrArg θ (DFunLike.congr_fun (Map.proj₁₂_app_comp_snd U) (g x)))
      (funext fun x => congrArg θ (DFunLike.congr_fun (Map.proj₂₃_app_comp_fst U) (g' x)))

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
