/-
Products of cyclic data of two correspondences on their composite.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositeIdeal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientContraction
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientSaturation

/-!
# Products of cyclic data of two correspondences on their composite

The product of trivialised subquotients on two correspondences, pulled back to their composite, is
a twist of one on the outer factors there, as soon as a natural map of coordinates carries products
of sections at points of the composite to sections of the latter and generators to units.

## Main results

* `GradedRingDiagram.Subquotient.nonempty_twist_transfer_iso`
-/

open CategoryTheory Matrix

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.Subquotient

/-- The products of the coordinates of two vectors. -/
def mulVec₂ {C σ τ : Type} [CommRing C] : (σ → C) →ₗ[C] (τ → C) →ₗ[C] (σ × τ → C) :=
  LinearMap.mk₂ C (fun a b p => a p.1 * b p.2)
    (fun a a' b => funext fun p => add_mul (a p.1) (a' p.1) (b p.2))
    (fun r a b => funext fun p => mul_assoc r (a p.1) (b p.2))
    (fun a b b' => funext fun p => mul_add (a p.1) (b p.2) (b' p.2))
    fun r a b => funext fun p => mul_left_comm (a p.1) r (b p.2)

/-- A bilinear map sends two spans into a submodule when it does so with their generators. -/
theorem apply₂_mem_of_mem_span {C M N O : Type*} [CommRing C] [AddCommGroup M] [Module C M]
    [AddCommGroup N] [Module C N] [AddCommGroup O] [Module C O] (β : M →ₗ[C] N →ₗ[C] O)
    {s : Set M} {t : Set N} {S : Submodule C O} (h : ∀ x ∈ s, ∀ y ∈ t, β x y ∈ S) {x : M}
    (hx : x ∈ Submodule.span C s) {y : N} (hy : y ∈ Submodule.span C t) : β x y ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact Submodule.mem_comap.1 ((Submodule.span_le (p := S.comap (β x))).2 (h x hx) hy)
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem S
  | add x x' _ _ hx hx' => rw [map_add, LinearMap.add_apply]; exact add_mem hx hx'
  | smul r x _ hx => rw [map_smul, LinearMap.smul_apply]; exact S.smul_mem r hx

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S] {Z : GradedRingDiagram P}
  {D : GradedRingDiagram Q} {σ : Type} {T : D.Subquotient σ} (φ : Map Z D)
  {I : ∀ U, Ideal (D.ring U)} {hI : ∀ {U V : Q} (h : U ≤ V), ∀ x ∈ I U, D.res h x ∈ I V} {U : P}
  {C : Type} [CommRing C] (θ : Z.ring U →+* C)

/-- A point of the subscheme sees the sections set to zero as those of the unrestricted data. -/
theorem comp_mem_span_den_of_mem_pullback (hθ : ∀ r ∈ I (φ.base U), θ (φ.app U r) = 0)
    {a : σ → Z.ring U} (ha : a ∈ ((T.restrictTo I hI).pullbackSpan φ).den U) :
    θ ∘ a ∈ Submodule.span C ((θ.comp (φ.app U).toRingHom ∘ ·) ''
      (T.den (φ.base U) : Set (σ → D.ring (φ.base U)))) := by
  refine comp_mem_of_mem_span θ ?_ ha
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hy
  have ht' : θ ∘ (φ.app U ∘ t) = 0 := by
    refine Submodule.smul_induction_on ht (fun r hr x _ => funext fun i => ?_) fun x y hx hy => ?_
    · simp [hθ r hr]
    · exact funext fun i => by simpa using congrArg₂ (· + ·) (congrFun hx i) (congrFun hy i)
  rw [show θ ∘ (φ.app U ∘ (s + t)) = θ ∘ (φ.app U ∘ s) + θ ∘ (φ.app U ∘ t) from
    funext fun i => by simp, ht', add_zero]
  exact Submodule.subset_span ⟨s, hs, rfl⟩

/-- A point sees the sections as those of the unrestricted data. -/
theorem comp_mem_span_num_of_mem_pullback {a : σ → Z.ring U}
    (ha : a ∈ ((T.restrictTo I hI).pullbackSpan φ).num U) :
    θ ∘ a ∈ Submodule.span C ((θ.comp (φ.app U).toRingHom ∘ ·) ''
      (T.num (φ.base U) : Set (σ → D.ring (φ.base U)))) := by
  refine comp_mem_of_mem_span θ ?_ ha
  rintro _ ⟨y, hy, rfl⟩
  exact Submodule.subset_span ⟨y, hy, rfl⟩

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {R : Type} [Preorder R]
  {X : GradedRingDiagram Q} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {V : GradedRingDiagram R} {τ κ : Type} [Fintype σ] [Fintype τ] [Fintype κ]
  (A : (X.prod Y).Subquotient σ) (B : (Y.prod V).Subquotient τ) (W : (X.prod V).Subquotient κ)
  {J : ∀ U, Ideal ((X.prod Y).ring U)} {J' : ∀ U, Ideal ((Y.prod V).ring U)}
  {L : ∀ U, Ideal ((X.prod V).ring U)}
  (hJ : ∀ {U U'} (h : U ≤ U'), ∀ x ∈ J U, (X.prod Y).res h x ∈ J U')
  (hJ' : ∀ {U U'} (h : U ≤ U'), ∀ x ∈ J' U, (Y.prod V).res h x ∈ J' U')
  (hL : ∀ {U U'} (h : U ≤ U'), ∀ x ∈ L U, (X.prod V).res h x ∈ L U')

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- **A natural map of coordinates on a composite** makes the product of trivialised data of two
correspondences a twist of data of the outer factors. -/
theorem nonempty_twist_transfer_iso (m : ℤ)
    (f : ∀ (C : Type) [CommRing C], (σ × τ → C) →ₗ[C] (κ → C))
    (hf : ∀ (C C' : Type) [CommRing C] [CommRing C'] (g : C →+* C') (v : σ × τ → C),
      g ∘ f C v = f C' (g ∘ v))
    (hweight : ∀ (U : {s : Finset ι // s.Nonempty} × Q × R)
      (v : σ × τ → (Y.prod (X.prod V)).ring U) (k : ℤ),
      (∀ p, v p ∈ (Y.prod (X.prod V)).piece U (k - (A.exp p.1 + B.exp p.2))) →
      ∀ j, f _ v j ∈ (Y.prod (X.prod V)).piece U (k + m - W.exp j))
    (hJc : ∀ U, HasComponents (J U)) (hJc' : ∀ U, HasComponents (J' U))
    (hLc : ∀ U, HasComponents (L U))
    (hLK : ∀ U : {s : Finset ι // s.Nonempty} × Q × R, ∀ r ∈ L ((Map.snd Y (X.prod V)).base U),
      (Map.snd Y (X.prod V)).app U r ∈ compositeIdeal X Y V J J' U)
    (hpts : ∀ (U : {s : Finset ι // s.Nonempty} × Q × R),
      let C := (Y.prod (X.prod V)).ring U ⧸ compositeIdeal X Y V J J' U
      let θ := Ideal.Quotient.mk (compositeIdeal X Y V J J' U)
      let χ₁ := θ.comp ((Map.proj₁₂ X Y V).app U).toRingHom
      let χ₂ := θ.comp ((Map.proj₂₃ X Y V).app U).toRingHom
      let χ₃ := θ.comp ((Map.snd Y (X.prod V)).app U).toRingHom
      (∀ a ∈ A.num _, ∀ b ∈ B.num _, f _ (fun p => χ₁ (a p.1) * χ₂ (b p.2)) ∈
          Submodule.span C ((χ₃ ∘ ·) '' (W.num ((Map.snd Y (X.prod V)).base U) : Set _))) ∧
        (∀ a b, (a ∈ A.den _ ∧ b ∈ B.num _) ∨ (a ∈ A.num _ ∧ b ∈ B.den _) →
          f _ (fun p => χ₁ (a p.1) * χ₂ (b p.2)) ∈
            Submodule.span C ((χ₃ ∘ ·) '' (W.den ((Map.snd Y (X.prod V)).base U) : Set _))) ∧
        ∃ g φ η g' φ' η' g'' φ'' η'', A.IsTrivialisedBy _ g φ η ∧
          B.IsTrivialisedBy _ g' φ' η' ∧ W.IsTrivialisedBy _ g'' φ'' η'' ∧
            IsUnit ((χ₃ ∘ φ'') ⬝ᵥ f _ (fun p => χ₁ (g p.1) * χ₂ (g' p.2)))) :
    Nonempty (((Y.prod (X.prod V)).twist m).obj
      (((A.restrictTo J hJ).pullbackSpan (Map.proj₁₂ X Y V)).tensorSpan
        ((B.restrictTo J' hJ').pullbackSpan (Map.proj₂₃ X Y V))).toModule ≅
      (((W.restrictTo L hL).pullbackSpan (Map.snd Y (X.prod V))).restrictTo
        (compositeIdeal X Y V J J')
          fun h x hx => res_mem_compositeIdeal hJ hJ' h x hx).toModule) := by
  refine nonempty_twist_iso_restrictTo_of_mod _ (fun U => f ((Y.prod (X.prod V)).ring U))
    (fun h v => hf _ _ ((Y.prod (X.prod V)).res h).toRingHom v) hweight (fun U a ha => ?_)
    (fun U a ha => ?_) fun U => ?_
  · let θ := Ideal.Quotient.mk (compositeIdeal X Y V J J' U)
    refine mem_sup_pi_of_mk_comp_mem ?_
    rw [hf _ _ θ, ← Submodule.mem_comap]
    refine comp_mem_of_mem_span θ ?_ ha
    rintro _ ⟨v, hv, w, hw, rfl⟩
    rw [show θ ∘ (fun p : σ × τ => v p.1 * w p.2) = mulVec₂ (θ ∘ v) (θ ∘ w) from
      funext fun p => map_mul θ _ _]
    refine apply₂_mem_of_mem_span mulVec₂ ?_
      (comp_mem_span_num_of_mem_pullback (Map.proj₁₂ X Y V) θ hv)
      (comp_mem_span_num_of_mem_pullback (Map.proj₂₃ X Y V) θ hw)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.span_le.2 ?_ ((hpts U).1 x hx y hy))
    rintro _ ⟨z, hz, rfl⟩
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩, rfl⟩
  · let θ := Ideal.Quotient.mk (compositeIdeal X Y V J J' U)
    refine mem_sup_pi_of_mk_comp_mem ?_
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
    rw [hf _ _ θ, ← Submodule.mem_comap,
      show θ ∘ (a₁ + a₂) = θ ∘ a₁ + θ ∘ a₂ from funext fun _ => map_add θ _ _]
    refine add_mem (comp_mem_of_mem_span θ ?_ ha₁) (comp_mem_of_mem_span θ ?_ ha₂)
    all_goals rintro _ ⟨v, hv, w, hw, rfl⟩
    all_goals
      rw [show θ ∘ (fun p : σ × τ => v p.1 * w p.2) = mulVec₂ (θ ∘ v) (θ ∘ w) from
        funext fun p => map_mul θ _ _]
    · refine apply₂_mem_of_mem_span mulVec₂ ?_
        (comp_mem_span_den_of_mem_pullback (Map.proj₁₂ X Y V) θ (fun r hr =>
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr))) hv)
        (comp_mem_span_num_of_mem_pullback (Map.proj₂₃ X Y V) θ hw)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine Submodule.mem_comap.2 (Submodule.span_le.2 ?_ ((hpts U).2.1 x y (.inl ⟨hx, hy⟩)))
      rintro _ ⟨z, hz, rfl⟩
      exact Submodule.subset_span
        ⟨_, Submodule.subset_span ⟨z, Submodule.mem_sup_left hz, rfl⟩, rfl⟩
    · refine apply₂_mem_of_mem_span mulVec₂ ?_
        (comp_mem_span_num_of_mem_pullback (Map.proj₁₂ X Y V) θ hv)
        (comp_mem_span_den_of_mem_pullback (Map.proj₂₃ X Y V) θ (fun r hr =>
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))) hw)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine Submodule.mem_comap.2 (Submodule.span_le.2 ?_ ((hpts U).2.1 x y (.inr ⟨hx, hy⟩)))
      rintro _ ⟨z, hz, rfl⟩
      exact Submodule.subset_span
        ⟨_, Submodule.subset_span ⟨z, Submodule.mem_sup_left hz, rfl⟩, rfl⟩
  · obtain ⟨-, -, g, φ, η, g', φ', η', g'', φ'', η'', hA, hB, hW, hu⟩ := hpts U
    refine ⟨_, _, _, _, _, _, _, ((hA.isCyclicBy_restrictTo J hJ (hJc _)).pullback
        (Map.proj₁₂ X Y V)).tensor ((hB.isCyclicBy_restrictTo J' hJ' (hJc' _)).pullback
          (Map.proj₂₃ X Y V)),
      (hW.isCyclicBy_restrictTo L hL (hLc _)).pullback (Map.snd Y (X.prod V)),
      Ideal.map_le_iff_le_comap.2 (hLK U), ?_⟩
    refine (congrArg IsUnit ?_).mpr hu
    rw [RingHom.map_dotProduct, hf _ _ (Ideal.Quotient.mk _)]
    exact congrArg₂ (fun u v => u ⬝ᵥ f _ v) rfl (funext fun p => map_mul _ _ _)

end AlgebraicGeometry.GradedRingDiagram.Subquotient

end
