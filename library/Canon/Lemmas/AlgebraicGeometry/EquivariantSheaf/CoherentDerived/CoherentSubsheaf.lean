import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.OpenProjective

/-!
# Coherent covers

A section of a quasi-coherent module on a finite cover lies in a coherent submodule, which is found
by making the sections finite on one open after the other.  So a coherent quotient of a
quasi-coherent module is a quotient of a coherent one.

## Main results

* `FurtherTheory.exists_isCoherent_section`
* `FurtherTheory.exists_isCoherent_cover`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Linear.RightModule

noncomputable section

namespace FurtherTheory

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Maps from a free module on one generator agree if they do on the generator. -/
theorem corep_hom_ext {M : X.Modules} {A : X.Site} {f g : corep ℂ A ⟶ M}
    (h : f.hom.app A (𝟙 A) = g.hom.app A (𝟙 A)) : f = g := by
  rw [← corepDesc_section f, h, corepDesc_section]

variable [HasIntersections P] [IsNoetherianFlat X] [HasCuts X]

/-- On the intersection with `u` a section of a quasi-coherent module comes from finitely many
sections on `u`. -/
theorem exists_isFreeOn_section {F : X.Modules} (hF : isQuasiCoherent X F) (u : P) {A : X.Site}
    (x : F.obj.obj A) :
    ∃ (B : X.Modules) (π : B ⟶ F) (b : ((interFunctor X u).obj B).obj.obj A), isFreeOn X u B ∧
      ((interFunctor X u).map π).hom.app A b = ((interUnit X u).app F).hom.app A x := by
  classical
  have h := le_inter_right A.pos u
  obtain ⟨g, hg⟩ := HasCuts.exists_isCutOut (X := X) h
  let y : Tot F (inter A.pos u) := totOf F _ A.wt (((interUnit X u).app F).hom.app A x)
  obtain ⟨n, z, hz⟩ := (hF h g hg).exists_totRes_eq y
  obtain ⟨c, hc⟩ : ∃ c, c * X.res h g ^ n = 1 :=
    ((@IsLocalization.Away.algebraMap_isUnit _ _ (X.ring (inter A.pos u)) _
      ((X.res h).toRingHom.toAlgebra) g (hg.isLocalization h)).pow n).exists_left_inv
  let z' : Tot F u := z
  obtain ⟨B, π, b, hB, hb⟩ := exists_isFreeOn (F := F) (u := u) (J := DFinsupp.support z')
    (fun j => j.1) fun j => z' j.1
  refine ⟨B, π, ∑ j, B.obj.map (homComponent h j.1 A.wt c) (b j), hB, ?_⟩
  have hy : y = ∑ j : DFinsupp.support z', c • totRes F h (totOf F u j.1 (z' j.1)) := by
    rw [← Finset.smul_sum, ← map_sum, Finset.sum_coe_sort (DFinsupp.support z')
      fun d => totOf F u d (z' d), show ∑ d ∈ DFinsupp.support z', totOf F u d (z' d) = z from
      DirectSum.sum_support_of z', hz, smul_smul, hc, one_smul]
  have hx : ((interUnit X u).app F).hom.app A x = y A.wt :=
    (DirectSum.lof_apply (R := ℂ) (M := fun d : ℤ => F.obj.obj (⟨inter A.pos u, d⟩ : X.Site))
      A.wt _).symm
  rw [hx, hy, DFinsupp.finsetSum_apply]
  refine (map_sum (π.hom.app (⟨inter A.pos u, A.wt⟩ : X.Site)).hom _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  rw [smul_totRes_totOf_apply, ← hb j]
  exact app_map π _ (b j)

/-- A section of a quasi-coherent module lies in a quasi-coherent submodule finite on `u`. -/
theorem exists_finite_section {F : X.Modules} (hF : isQuasiCoherent X F) (u : P) {A : X.Site}
    (x : F.obj.obj A) :
    ∃ (F' : X.Modules) (i : F' ⟶ F) (x' : F'.obj.obj A), isQuasiCoherent X F' ∧ Mono i ∧
      Module.Finite (X.ring u) (Tot F' u) ∧ i.hom.app A x' = x := by
  obtain ⟨B, π, b, ⟨-, hB, hfin⟩, hb⟩ := exists_isFreeOn_section hF u x
  let η := (interUnit X u).app F
  let θ := (interFunctor X u).map π
  have hTF := isQuasiCoherent_interFunctor hF u
  let φ : corep ℂ A ⟶ pullback η (Abelian.image.ι θ) :=
    pullback.lift (corepDesc F x) (corepDesc ((interFunctor X u).obj B) b ≫
      Abelian.factorThruImage θ) <| by
        rw [Category.assoc, Abelian.image.fac]
        exact corep_hom_ext ((congrArg (η.hom.app A) (corepDesc_one F x)).trans
          (hb.symm.trans (congrArg (θ.hom.app A) (corepDesc_one _ b).symm)))
  refine ⟨pullback η (Abelian.image.ι θ), pullback.fst _ _, φ.hom.app A (𝟙 A),
    isQuasiCoherent_pullback hF (isQuasiCoherent_image hB hTF θ) hTF _ _, inferInstance, ?_, ?_⟩
  · have := IsNoetherianFlat.isNoetherianRing (X := X) u
    have : Module.Finite (X.ring u) (Tot ((interFunctor X u).obj B) u) := hfin
    have : Module.Finite (X.ring u) (Tot (Abelian.image θ) u) :=
      Module.Finite.of_surjective (totMap u (Abelian.factorThruImage θ)) (totMap_surjective _ u)
    refine Module.Finite.of_injective (totMap u (pullback.snd η (Abelian.image.ι θ)))
      ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    refine totMap_injective (pullback.fst η (Abelian.image.ι θ)) u
      ((bijective_totMap_interUnit F (le_refl u)).1 ?_)
    rw [← totMap_comp_apply, pullback.condition, totMap_comp_apply, hz]
    simp only [map_zero]
  · exact (congrArg (fun f : corep ℂ A ⟶ F => f.hom.app A (𝟙 A))
      (pullback.lift_fst _ _ _)).trans (corepDesc_one F x)

variable [Finite P]

/-- **A section of a quasi-coherent module lies in a coherent submodule.** -/
theorem exists_isCoherent_section {E : X.Modules} (hE : isQuasiCoherent X E) {A : X.Site}
    (x : E.obj.obj A) :
    ∃ (L : X.Modules) (i : L ⟶ E) (x' : L.obj.obj A), IsCoherent L ∧ i.hom.app A x' = x := by
  classical
  cases nonempty_fintype P
  have key (s : Finset P) : ∃ (F : X.Modules) (i : F ⟶ E) (x' : F.obj.obj A),
      isQuasiCoherent X F ∧ (∀ u ∈ s, Module.Finite (X.ring u) (Tot F u)) ∧
        i.hom.app A x' = x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨E, 𝟙 E, x, hE, by simp, rfl⟩
    | insert u s _ ih =>
      obtain ⟨F, i, x', hF, hs, rfl⟩ := ih
      obtain ⟨F', i', x'', hF', _, hu, rfl⟩ := exists_finite_section hF u x'
      refine ⟨F', i' ≫ i, x'', hF', fun w hw => ?_, rfl⟩
      obtain rfl | hw := Finset.mem_insert.1 hw
      · exact hu
      · have := IsNoetherianFlat.isNoetherianRing (X := X) w
        have := hs w hw
        exact Module.Finite.of_injective (totMap w i') (totMap_injective i' w)
  obtain ⟨F, i, x', hF, hfin, hx⟩ := key Finset.univ
  exact ⟨F, i, x', isCoherent_of_finite hF fun U => hfin U (Finset.mem_univ U), hx⟩

omit [HasIntersections P] [IsNoetherianFlat X] [HasCuts X] [Finite P] in
/-- A map of modules that is surjective on the sections of every open is an epimorphism. -/
theorem epi_of_totMap_surjective {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ U, Function.Surjective (totMap U f)) : Epi f := by
  refine Preadditive.epi_of_cokernel_zero (IsZero.eq_of_tgt ?_ _ _)
  refine isZero_of_totFunctor fun U => ?_
  have : Epi ((totFunctor U).map f) := (ModuleCat.epi_iff_surjective _).2 (h U)
  exact (IsZero.iff_id_eq_zero _).2 <| by
    rw [← cancel_epi ((totFunctor U).map (cokernel.π f)), ← cancel_epi ((totFunctor U).map f),
      Category.comp_id, comp_zero, comp_zero, ← Functor.map_comp, cokernel.condition,
      Functor.map_zero]

/-- **Coherent covers.**  If a quasi-coherent module `E` maps onto a coherent one, then so does a
coherent module through `E`. -/
theorem exists_isCoherent_cover {E M : X.Modules} (hE : isQuasiCoherent X E) (hM : IsCoherent M)
    (p : E ⟶ M) [Epi p] : ∃ (L : X.Modules) (f : L ⟶ E), IsCoherent L ∧ Epi (f ≫ p) := by
  have := Abelian.hasFiniteBiproducts (C := X.Modules)
  choose a b w rel x c hp using hM
  choose y hy using fun U i => app_surjective p (⟨U, w U i⟩ : X.Site) (x U i)
  choose L i z hL hz using fun j : Σ U, Fin (a U) => exists_isCoherent_section hE (y j.1 j.2)
  refine ⟨biproduct L, biproduct.desc i,
    (isCoherent X).prop_of_isLimit_fan (biproduct.isLimit L) hL, epi_of_totMap_surjective _
      fun U => LinearMap.range_eq_top.1 (Submodule.eq_top_iff'.2 fun s => ?_)⟩
  induction s using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add s s' hs hs' => exact add_mem hs hs'
  | of d s =>
    obtain ⟨ψ, rfl⟩ := (hp U ⟨U, d⟩ le_rfl).1 s
    show totOf M U d _ ∈ LinearMap.range (totMap U _)
    rw [map_sum]
    refine sum_mem fun j _ => ?_
    rw [← smul_totRes_totOf le_rfl (ψ j), totRes_self]
    refine Submodule.smul_mem _ _ ⟨totMap U (biproduct.ι L ⟨U, j⟩) (totOf _ U _ (z ⟨U, j⟩)), ?_⟩
    rw [← totMap_comp_apply, biproduct.ι_desc_assoc, totMap_comp_apply]
    refine (congrArg (totMap U p) (totMapLin_totOf (i ⟨U, j⟩) _ _)).trans
      ((totMapLin_totOf p _ _).trans (congrArg (totOf M U (w U j)) ?_))
    rw [hz ⟨U, j⟩, hy]

end FurtherTheory

end
