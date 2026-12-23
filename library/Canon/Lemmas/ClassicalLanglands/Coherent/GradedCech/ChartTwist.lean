import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartSystem

/-!
# Twists of systems with chart ratios

A twist of degree `m` of a system with chart ratios is a system identified with it at each index
of each set, the identifications changing by the `m`-th power of the ratios. One presentation of
the graded module of a system computes all its twists, so over a Noetherian ring they have
finitely generated cohomology, vanishing in positive degrees for large `m`.

## Main definitions and results

* `GradedCech.ChartRatios.Twist`: the identifications.
* `GradedCech.ChartRatios.exists_forall_twist`: finiteness and vanishing.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace GradedCech

namespace ChartRatios

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type u} [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Finset ι ⥤ ModuleCat.{u} B} (C : ChartRatios G)

/-- A twist of degree `m` of a system with chart ratios. -/
structure Twist (m : ℕ) (G' : Finset ι ⥤ ModuleCat.{u} B) where
  /-- The identification at an index of a set. -/
  equiv (S : Finset ι) (j : ι) : j ∈ S → (↑(G.obj S) ≃ₗ[B] ↑(G'.obj S))
  /-- The identifications change by the ratios. -/
  equiv_change {S : Finset ι} {j l : ι} (hj : j ∈ S) (hl : l ∈ S) (x : G.obj S) :
    equiv S l hl x = equiv S j hj (C.ratio S j l ^ m • x)
  /-- The identifications commute with the transition maps. -/
  res_equiv {S T : Finset ι} (h : S ⊆ T) {j : ι} (hj : j ∈ S) (x : G.obj S) :
    res G' h (equiv S j hj x) = equiv T j (h hj) (res G h x)

variable {C}

/-- Twisted sections through generators of a chart generate in every degree. -/
theorem exists_eval_eq_of_degree {J : Type} {x : J → ∀ k, ↑(G.obj {k})} {e : J → ℕ}
    {S : Finset ι} {j : ι} (hj : j ∈ S) {n : ℕ} (i₀ : Fin n → J)
    (hy : ∀ p : Submodule B (G.obj {j}),
      (∀ i, x (i₀ i) j ∈ p) → (∀ k, ∀ z ∈ p, C.ratio {j} j k • z ∈ p) → p = ⊤)
    (m : ℤ) (w : G.obj S) :
    ∃ z ∈ terms B (fun i ↦ (e i : ℤ)) S m, C.eval x S hj z = w := by
  obtain ⟨z, hz, hzw⟩ := exists_eval_eq (e := e) hj i₀ hy w
  have hu : ∀ i ∉ S, 0 ≤ (Pi.single j m : ι → ℤ) i := fun i hi ↦
    (Pi.single_eq_of_ne (M := fun _ ↦ ℤ) (fun hij : i = j ↦ hi (hij ▸ hj)) _).ge
  refine ⟨shift (Pi.single j m) z, shift_mem_terms subset_rfl hu (by simp) hz, ?_⟩
  rw [eval_shift hj hu hz, hzw, mon_single, pw_self hj, one_smul]

variable (C)

/-- One finitely presented graded module computes every twist, on non-empty sets. -/
theorem exists_presentation_twists [IsNoetherianRing B] :
    ∃ (J J' : Type) (_ : Finite J) (_ : Finite J') (d : J → ℤ) (d' : J' → ℤ)
      (g : J' → (J × (ι → ℤ)) →₀ B),
      (∀ i, g i ∈ terms B d ∅ (d' i)) ∧
        ∀ (m : ℕ) (G' : Finset ι ⥤ ModuleCat.{u} B), C.Twist m G' →
          ∃ α : ∀ S : Finset ι, S.Nonempty → ((system B d d' g m).obj S ≅ G'.obj S),
            ∀ {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T),
              (system B d d' g m).map (homOfLE h) ≫ (α T (hS.mono h)).hom =
                (α S hS).hom ≫ G'.map (homOfLE h) := by
  choose n y hy using C.exists_generators
  choose e x hx hxy using fun p : Σ j, Fin (n j) ↦ exists_isSection (C := C) p.1 (y p.1 p.2)
  let d : (Σ j, Fin (n j)) → ℤ := fun i ↦ (e i : ℤ)
  obtain ⟨s, d', g, hg, hgen⟩ := GradedCech.exists_generators d (C.relations x e)
    (fun _ ↦ inf_le_left) fun m k z hz ↦ by
      simpa using shift_mem_relations x (u := Pi.single k 1)
        (fun i ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num) hz
  refine ⟨_, _, inferInstance, inferInstance, d, d', g, hg, fun m G' τ ↦ ?_⟩
  let φ (S : Finset ι) (hS : S.Nonempty) : (system B d d' g m).obj S ⟶ G'.obj S :=
    subquotientDesc (ModuleCat.ofHom
      ((τ.equiv S _ hS.choose_spec).toLinearMap ∘ₗ
        (C.eval x S hS.choose_spec).comp (terms B d S m).subtype))
      fun z hz ↦ by
        show τ.equiv S _ hS.choose_spec (C.eval x S hS.choose_spec z.1) = 0
        rw [eval_eq_zero hg (fun m ↦ (hgen m).le) hS.choose_spec hz, map_zero]
  have hφ {S : Finset ι} {j : ι} (hj : j ∈ S) (hS : S.Nonempty) (z : terms B d S m) :
      φ S hS (subquotientMk (terms B d S m) _ z) = τ.equiv S j hj (C.eval x S hj z) := by
    show τ.equiv S _ hS.choose_spec (C.eval x S hS.choose_spec z) = _
    rw [eval_change hx hj hS.choose_spec z.2, pw_natCast,
      ← τ.equiv_change hj hS.choose_spec]
  have hiso (S : Finset ι) (hS : S.Nonempty) : IsIso (φ S hS) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    obtain ⟨j, hj⟩ := id hS
    refine ⟨(injective_iff_map_eq_zero (φ S hS).hom).2 fun q hq ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨⟨z, hz⟩, rfl⟩ := subquotientMk_surjective _ _ q
      have h0 : C.eval x S hj z = 0 :=
        (τ.equiv S j hj).map_eq_zero_iff.mp ((hφ hj hS ⟨z, hz⟩).symm.trans hq)
      obtain ⟨N, hN⟩ := exists_shift_mem_relations hx hj hz h0
      exact (subquotientMk_eq_zero_iff _).2 ((mem_map_terms_iff hg).2 ⟨hz, N, hgen _ ▸ hN⟩)
    · obtain ⟨z, hz, hzw⟩ := exists_eval_eq_of_degree (e := e) hj (fun i ↦ ⟨j, i⟩)
        (fun p h ↦ hy j p fun i ↦ hxy ⟨j, i⟩ ▸ h i) m ((τ.equiv S j hj).symm w)
      exact ⟨subquotientMk (terms B d S m) _ ⟨z, hz⟩,
        (hφ hj hS ⟨z, hz⟩).trans (by rw [hzw, LinearEquiv.apply_symm_apply])⟩
  refine ⟨fun S hS ↦ @asIso _ _ _ _ (φ S hS) (hiso S hS), fun {S T} hS h ↦ ?_⟩
  refine subquotient_hom_ext fun z ↦ ?_
  show φ T (hS.mono h) (subquotientMk (terms B d T m) _
      (Submodule.inclusion (terms_mono d h m) z)) =
    res G' h (φ S hS (subquotientMk (terms B d S m) _ z))
  obtain ⟨j, hj⟩ := id hS
  rw [hφ (h hj), hφ hj, τ.res_equiv h hj, eval_res hj h z.2]
  rfl

/-- Over a Noetherian ring the twists of a system with chart ratios have finitely generated
cohomology, vanishing in positive degrees for large degrees of the twist. -/
theorem exists_forall_twist [IsNoetherianRing B] [LinearOrder ι] {G : Finset ι ⥤ ModuleCat.{u} B}
    (C : ChartRatios G) :
    ∃ m₀ : ℕ, ∀ (m : ℕ) (G' : Finset ι ⥤ ModuleCat.{u} B), C.Twist m G' →
      (∀ q, Module.Finite B ((FinsetComplex.complex G').homology q)) ∧
        (m₀ ≤ m → ∀ q, 0 < q → IsZero ((FinsetComplex.complex G').homology q)) := by
  obtain ⟨J, J', _, _, d, d', g, hg, h⟩ := C.exists_presentation_twists
  obtain ⟨m₀, hm₀⟩ := exists_forall_isZero_homology d d' g hg
  refine ⟨m₀.toNat, fun m G' τ ↦ ?_⟩
  obtain ⟨α, hα⟩ := h m G' τ
  let e (q : ℕ) := (HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (.up ℕ) q).mapIso
    (complexIso α fun hs h ↦ hα hs h)
  refine ⟨fun q ↦ ?_, fun hm q hq ↦ ?_⟩
  · have : Module.Finite B ((HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (.up ℕ) q).obj
        (FinsetComplex.complex (system B d d' g (m : ℤ)))) :=
      GradedCech.finite_homology d d' g hg m q
    exact Module.Finite.equiv (e q).toLinearEquiv
  · exact (hm₀ m (by omega) q hq).of_iso (e q).symm

end ChartRatios

end GradedCech
