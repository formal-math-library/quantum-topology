import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor

/-!
# Tuples under a right adjoint

Let `F` be a functor of categories of operators with a right adjoint over pointed finite sets.  The
right adjoint sends tuples to tuples, so it keeps the universal arrows over inert maps
(compare Lurie, *Higher algebra*, Corollary 7.3.2.7).

## Main results

* `AdditionalLemmas.isOperatorTuple_map_rightAdjoint`: tuples.
* `AdditionalLemmas.isUniversalArrow_map_of_isInert`: inert maps.
-/

universe w v u v' u'

open CategoryTheory InfinityCat InfinityCat.Operators

namespace AdditionalLemmas

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E'] {P : E ⥤ FinPtd.{w}}
  {P' : E' ⥤ FinPtd.{w}} (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P')
  {F : E ⥤ E'} (hF : F ⋙ P' = P) {G : E' ⥤ E} (hG : G ⋙ P = P') (a : F ⊣ G)
  (ha : ∀ y, P'.IsHomLift (𝟙 (P'.obj y)) (a.counit.app y))

include hP hP' hF hG ha in
/-- **The right adjoint sends tuples to tuples.** -/
theorem isOperatorTuple_map_rightAdjoint {n : ℕ} {y : E'} {x : Fin n → E'} {π : ∀ i, y ⟶ x i}
    (hy : P'.obj y = FinPtd.of n) (hπ : IsOperatorTuple P' π) :
    IsOperatorTuple P fun i => G.map (π i) := by
  have hG' (y : E') : P.obj (G.obj y) = P'.obj y := Functor.congr_obj hG y
  have hF' (y : E) : P'.obj (F.obj y) = P.obj y := Functor.congr_obj hF y
  obtain ⟨b, ρ, hb, hρ⟩ := hP.exists_tuple (fun i => G.obj (x i)) fun i =>
    (hG' _).trans (hπ.obj_member i)
  have hGm {y z : E'} (f : y ⟶ z) : P.map (G.map f) =
      eqToHom (hG' y) ≫ P'.map f ≫ eqToHom (hG' z).symm := Functor.congr_hom hG f
  have hFm {y z : E} (f : y ⟶ z) : P'.map (F.map f) =
      eqToHom (hF' y) ≫ P.map f ≫ eqToHom (hF' z).symm := Functor.congr_hom hF f
  have lift (i : Fin n) : P.IsHomLift (FinPtd.rho.{w} n i) (G.map (π i)) := by
    have := (hπ i).toIsHomLift
    refine IsHomLift.of_fac' P _ _ ((hG' y).trans hy) ((hG' _).trans (hπ.obj_member i)) ?_
    rw [hGm, IsHomLift.fac' P' (FinPtd.rho.{w} n i) (π i)]
    simp
  obtain ⟨h, ⟨-, hh⟩, -⟩ := hP.existsUnique_components ρ hb hρ (G.obj y)
    (eqToHom ((hG' y).trans hy)) (fun i => G.map (π i)) fun i => by
      have := lift i
      refine IsHomLift.of_fac' P _ _ rfl ((hG' _).trans (hπ.obj_member i)) ?_
      rw [IsHomLift.fac' P (FinPtd.rho.{w} n i) (G.map (π i))]
      simp
  obtain ⟨k, ⟨-, hk⟩, -⟩ := hP'.existsUnique_components π hy hπ (F.obj b)
    (eqToHom ((hF' b).trans hb)) (fun i => F.map (ρ i) ≫ a.counit.app (x i)) fun i => by
      have := (hρ i).toIsHomLift
      have := ha (x i)
      refine IsHomLift.of_fac' P' _ _ rfl (hπ.obj_member i) ?_
      rw [P'.map_comp, hFm, IsHomLift.fac' P (FinPtd.rho.{w} n i) (ρ i),
        IsHomLift.fac' P' (𝟙 (P'.obj (x i))) (a.counit.app (x i))]
      simp
  have h₁ : h ≫ a.homEquiv b y k = 𝟙 _ := by
    refine (a.homEquiv _ _).symm.injective (hπ.hom_ext hP' hy fun i => ?_)
    rw [a.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Category.assoc, hk,
      ← F.map_comp_assoc, hh, a.homEquiv_counit, F.map_id, Category.id_comp]
    exact a.counit.naturality (π i)
  have h₂ : a.homEquiv b y k ≫ h = 𝟙 _ := by
    refine hρ.hom_ext hP hb fun i => (a.homEquiv _ _).symm.injective ?_
    rw [Category.assoc, hh, ← a.homEquiv_naturality_right, Equiv.symm_apply_apply, hk,
      a.homEquiv_counit, Category.id_comp]
  have : IsIso h := ⟨_, h₁, h₂⟩
  exact fun i => (hh i ▸ (isUniversalArrow_of_isIso h).comp
    (hρ.isUniversalArrow i)).isStronglyCocartesian (lift i)

/-- An inert map followed by a projection is a projection. -/
theorem exists_comp_rho_eq {m n : ℕ} {φ : FinPtd.of.{w} m ⟶ FinPtd.of n} (hφ : FinPtd.IsInert φ)
    (j : Fin n) : ∃ i, φ ≫ FinPtd.rho.{w} n j = FinPtd.rho m i := by
  obtain ⟨i, hi, hu⟩ := hφ j
  refine ⟨i, funext fun i' => ?_⟩
  change (φ i').bind (FinPtd.rho.{w} n j) = if i' = i then some (0 : Fin 1) else none
  split_ifs with h
  · rw [h, hi]
    exact if_pos rfl
  · rcases h' : φ i' with _ | j'
    · rfl
    · exact if_neg fun e => h (hu i' (h'.trans (congrArg some e)))

/-- Each object is a tuple. -/
theorem exists_isOperatorTuple (hP' : IsOperatorCategory P') {n : ℕ} {y : E'}
    (hy : P'.obj y = FinPtd.of n) :
    ∃ (x : Fin n → E') (π : ∀ i, y ⟶ x i), IsOperatorTuple P' π := by
  choose x π hπ using fun i => hP'.exists_lift y (eqToHom hy ≫ FinPtd.rho.{w} n i)
  refine ⟨x, π, fun i => ?_⟩
  have h := (isUniversalArrow_of_isStronglyCocartesian (hπ i))
  have := (hπ i).toIsHomLift
  refine h.isStronglyCocartesian (IsHomLift.of_fac' P' _ _ hy
    (IsHomLift.codomain_eq P' (eqToHom hy ≫ FinPtd.rho.{w} n i) (π i)) ?_)
  rw [IsHomLift.fac' P' (eqToHom hy ≫ FinPtd.rho.{w} n i) (π i)]
  simp

include hP hP' hF hG ha in
/-- **The right adjoint keeps universal arrows over inert maps.** -/
theorem isUniversalArrow_map_of_isInert {m n : ℕ} {y z : E'} {e : y ⟶ z}
    (he : IsUniversalArrow P' e) (hy : P'.obj y = FinPtd.of m) (hz : P'.obj z = FinPtd.of n)
    {φ : FinPtd.of.{w} m ⟶ FinPtd.of n} (hφ : FinPtd.IsInert φ) (hφe : P'.IsHomLift φ e) :
    IsUniversalArrow P (G.map e) := by
  obtain ⟨x, π, hπ⟩ := exists_isOperatorTuple hP' hy
  obtain ⟨x', π', hπ'⟩ := exists_isOperatorTuple hP' hz
  refine (isOperatorTuple_map_rightAdjoint hP hP' hF hG a ha hz hπ').isUniversalArrow_of_components
    hP ((Functor.congr_obj hG z).trans hz) _ fun j => ?_
  obtain ⟨i, hi⟩ := exists_comp_rho_eq hφ j
  have h₁ : P'.IsStronglyCocartesian (FinPtd.rho.{w} m i) (e ≫ π' j) :=
    hi ▸ (he.comp (hπ'.isUniversalArrow j)).isStronglyCocartesian (by
      have := (hπ' j).toIsHomLift
      infer_instance)
  have := hπ i
  let θ := Functor.IsCocartesian.codomainUniqueUpToIso P' (FinPtd.rho.{w} m i) (π i) (e ≫ π' j)
  have h : π i ≫ θ.hom = e ≫ π' j := Functor.IsCocartesian.fac P' (FinPtd.rho.{w} m i) (π i) _
  rw [← G.map_comp, ← h, G.map_comp]
  exact ((isOperatorTuple_map_rightAdjoint hP hP' hF hG a ha hy hπ).isUniversalArrow i).comp
    (isUniversalArrow_of_isIso _)

end AdditionalLemmas
