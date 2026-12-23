import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartGeneration
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExactCoherent
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulBasis

/-!
# Koszul duals are coherent with support where the module lies

On a Koszul chart let a finitely generated graded module over the polynomial algebra be killed,
element by element, by powers of the forms whose functions on the singularities vanish on a conic
closed set `N`.  Then what resolves the restriction of its Koszul dual is coherent
with singular support in `N`.  A graded module with operators indexed by a module with a basis is
such a module, so the same holds of its Koszul dual over the paired exterior algebra.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.

## Main results

* `DerivedGeometry.SupportConditions.isCoherent_and_mapSupport_subset_of_koszulDual`.
* `DerivedGeometry.SupportConditions.GradedAction.isCoherent_and_mapSupport_subset`.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
  {R : CommDGAlgCat.{u} k}

/-- **On a chart the Koszul dual of a finitely generated graded module supported in `N` is
coherent with singular support in `N`.** -/
theorem isCoherent_and_mapSupport_subset_of_koszulDual [Fact (IsSemifree R)]
    [IsNoetherianRing C] (ρ : R ⟶ exteriorDG k C (Fin n → C))
    (e : CommDGAlgCat.zeroHomology R ≃ₐ[k] C)
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R, ρ.hom.toAlgHom a.1 =
      algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
    (ξ : Fin n → homCycles (DG.differentials R) (DGModule.self R.obj) (-1))
    (hξ : ∀ j a, ρ.hom.toAlgHom ((DG.derivationOfCycle (ξ j)).1 a) =
      (contractionDerivation k (LinearMap.proj j : (Fin n → C) →ₗ[C] C)).1 (ρ.hom.toAlgHom a))
    (hspan : Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤)
    {N : Set (PrimeSpectrum (DG.SingularityRing R))} (hN : DG.IsConicClosed N)
    {V : Type u} [AddCommGroup V] [Module C V] [Module (MvPolynomial (Fin n) C) V]
    [IsScalarTower C (MvPolynomial (Fin n) C) V] [Module.Finite (MvPolynomial (Fin n) C) V]
    (G : PolyGrading C n V) {X : SemifreeModule R.obj}
    (q : X.toDGModule ⟶ (G.koszulDual k).restrictScalars ρ.hom)
    (hq : quasiIsomorphisms R.obj q)
    (hkill : ∀ (p : ℕ) (g : MvPolynomial (Fin n) C), g.IsHomogeneous p →
      chartForm e ξ g ∈ PrimeSpectrum.vanishingIdeal N → ∀ v : V, ∃ m : ℕ, g ^ m • v = 0) :
    X.toDGModule.IsCoherent ∧ DG.mapSupport X ⊆ N := by
  classical
  have hX : X.toDGModule.IsCoherent := DGModule.IsCoherent.of_quasiIso q hq
    (G.isCoherent_restrictScalars_koszulDual ρ.hom fun c => by
      obtain ⟨a, ha⟩ := DG.toZeroHomology_surjective (R := R) (e.symm c)
      exact ⟨a.1, a.2.1, a.2.2, by rw [hρ a, ha, e.apply_symm_apply]⟩)
  refine ⟨hX, (DG.mapSupport_subset_iff hN hX).2 fun p f hf hfN => ?_⟩
  obtain ⟨g, hg, rfl⟩ := exists_chartForm_eq e ξ hspan hf
  have hreal : IsRealisedOnDuals ρ.hom (chartForm e ξ g) p g :=
    isRealisedOnDuals_chartForm ρ e ξ hρ hξ hg
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin n) C) (M := V)
  choose m hm using hkill p g hg hfN
  refine ⟨s.sup m + 1, IsKoszulResolved.pow_smul_id_eq_zero (hg.pow (s.sup m + 1))
    (hreal.pow hg _) (Set.mem_singleton _) ?_⟩
  refine ⟨V, _, _, _, inferInstance, G, q, inferInstance, fun h hh v => ?_, hq⟩
  rw [Set.mem_singleton_iff] at hh
  subst hh
  have hv : v ∈ Submodule.span (MvPolynomial (Fin n) C) (s : Set V) := hs ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
      ((Finset.le_sup (f := m) (Finset.mem_coe.1 hw)).trans (Nat.le_succ _))
    rw [show s.sup m + 1 = d + m w by omega, pow_add, mul_smul, hm, smul_zero]
  | zero => exact smul_zero _
  | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
  | smul r a _ ha => rw [smul_comm, ha, smul_zero]

namespace GradedAction

variable {E W : Type u} [AddCommGroup E] [Module C E] [AddCommGroup W] [Module C W] [Module k W]
  [IsScalarTower k C W]

/-- **The Koszul dual of a graded module with operators on a chart.**  When the coordinates of a
basis carry a map to the paired exterior algebra to a chart, what resolves the restricted Koszul
dual of a finitely generated module supported in `N` is coherent with singular support in `N`. -/
theorem isCoherent_and_mapSupport_subset [Fact (IsSemifree R)] [IsNoetherianRing C]
    (F : GradedAction C E) (b : Module.Basis (Fin n) C E) (pair : W →ₗ[C] Module.Dual C E)
    (ρ : R ⟶ exteriorDG k C W) (e : CommDGAlgCat.zeroHomology R ≃ₐ[k] C)
    (hρ : ∀ a : CommDGAlgCat.zeroCycles R,
      coordinatesAlgHom (k := k) b pair (ρ.hom.toAlgHom a.1) =
        algebraMap C (ExteriorAlgebra C (Fin n → C)) (e (CommDGAlgCat.toZeroHomology R a)))
    (ξ : Fin n → homCycles (DG.differentials R) (DGModule.self R.obj) (-1))
    (hξ : ∀ j a, coordinatesAlgHom (k := k) b pair (ρ.hom.toAlgHom ((DG.derivationOfCycle (ξ j)).1 a)) =
      (contractionDerivation k (LinearMap.proj j : (Fin n → C) →ₗ[C] C)).1
        (coordinatesAlgHom (k := k) b pair (ρ.hom.toAlgHom a)))
    (hspan : Submodule.span R.zeroHomology (Set.range fun j => homClass (ξ j)) = ⊤)
    {N : Set (PrimeSpectrum (DG.SingularityRing R))} (hN : DG.IsConicClosed N)
    [Module.Finite (MvPolynomial (Fin n) C) (F.toFamily b).Total] {X : SemifreeModule R.obj}
    (q : X.toDGModule ⟶ (F.koszulDual pair k).restrictScalars ρ.hom)
    (hq : quasiIsomorphisms R.obj q)
    (hkill : ∀ (p : ℕ) (g : MvPolynomial (Fin n) C), g.IsHomogeneous p →
      chartForm e ξ g ∈ PrimeSpectrum.vanishingIdeal N →
        ∀ v : (F.toFamily b).Total, ∃ m : ℕ, g ^ m • v = 0) :
    X.toDGModule.IsCoherent ∧ DG.mapSupport X ⊆ N := by
  let π := exteriorMap (AlgHom.id k C) (coordinates b pair).toAddMonoidHom (coordinates_smul b pair)
  let h : ((F.toFamily b).grading.koszulDual k).restrictScalars (ρ ≫ π).hom ⟶
      (F.koszulDual pair k).restrictScalars ρ.hom :=
    DGModule.homOfAddHom (F.fromFamilies b).toAddMonoidHom
      (fun a η => F.fromFamilies_act b pair (ρ.hom.toAlgHom a) η) (fun hη => F.fromFamilies_mem b hη)
      (fun η => F.fromFamilies_differential b η)
  have hh : quasiIsomorphisms R.obj h :=
    quasiIsomorphisms_of_bijective (F.bijective_fromFamilies b) fun d y hy => by
      obtain ⟨η, rfl⟩ := (F.bijective_fromFamilies b).2 y
      let M := ((F.toFamily b).grading.koszulDual k).restrictScalars (ρ ≫ π).hom
      let L := (F.koszulDual pair k).restrictScalars ρ.hom
      refine ⟨M.component d η, M.component_mem d η, ?_⟩
      have key : ∀ x : M.carrier, h.toLinearMap (M.component d x) =
          L.component d (h.toLinearMap x) := fun x => by
        induction x using DGModule.induction_on with
        | h₀ => simp only [map_zero]
        | hmem m x hx =>
          rcases eq_or_ne m d with rfl | hm
          · rw [M.component_of_mem hx, L.component_of_mem (h.map_mem hx)]
          · rw [M.component_of_mem_ne hx hm, L.component_of_mem_ne (h.map_mem hx) hm, map_zero]
        | hadd x y hx hy => simp only [map_add, hx, hy]
      exact (key η).trans (L.component_of_mem hy)
  obtain ⟨Y, a, ha⟩ := DGModule.exists_semifree_resolution
    (((F.toFamily b).grading.koszulDual k).restrictScalars (ρ ≫ π).hom)
  obtain ⟨hc, hs⟩ := isCoherent_and_mapSupport_subset_of_koszulDual (ρ ≫ π) e hρ ξ hξ hspan
    hN (F.toFamily b).grading a ha.quasiIsomorphisms hkill
  have hah := (quasiIsomorphisms R.obj).comp_mem _ _ ha.quasiIsomorphisms hh
  have hres : ∀ {Z : SemifreeModule R.obj}
      (r : Z.toDGModule ⟶ (F.koszulDual pair k).restrictScalars ρ.hom),
      quasiIsomorphisms R.obj r →
        DGModule.IsSemifreeResolution Z ((F.koszulDual pair k).restrictScalars ρ.hom) :=
    fun r hr => ⟨(homCycleOfHom r).1, (homCycleOfHom r).2, fun l =>
      ⟨fun y hy => let ⟨x, hx, h'⟩ := (hr l).1 y hy
        ⟨x, hx, QuotientAddGroup.eq_iff_sub_mem.2 h'⟩, (hr l).2⟩⟩
  obtain ⟨u, v, huv, -⟩ := SemifreeModule.exists_homComp_eq_homId (hres _ hq) (hres _ hah)
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
  refine ⟨hc.of_retract (add_zero 0) _ _ huv, ?_⟩
  exact (DG.mapSupport_subset_of_retract (add_zero 0) v u huv).trans hs

end GradedAction

end DerivedGeometry.SupportConditions
