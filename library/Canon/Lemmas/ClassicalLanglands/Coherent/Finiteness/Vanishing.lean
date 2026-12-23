import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.TestModule
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Exact invariants of coherent modules that vanish at finite points vanish

Let `X` be a Noetherian scheme over a field `k` and let `F` be a family of `k`-linear functors to
vector spaces, finite-dimensional on coherent modules and exact in the sense that a map of
coherent modules becomes bijective when the other term of its short exact sequence goes to zero.
If every point with finite residue algebra has a test module that `F` kills, then `F` kills every
coherent module.

The induction step uses no ampleness: if the functions near a point `η` are infinite-dimensional
modulo its prime, a coherent module `G` at `η` receives, for every `N`, an `N`-dimensional space
of maps from one coherent module all of whose nonzero members are bijective at `η`, so become
bijective under `F`; for `N` above `dim F G` this forces `F G = 0`.

Applied to the cone of a natural map between two finite exact invariants, this shows that the map
is bijective as soon as it is at the closed points. This gives Serre duality, and with it Poincaré
duality in de Rham cohomology, for proper smooth schemes without projective embeddings or traces.

## Main results

* `AlgebraicGeometry.Scheme.Modules.subsingleton_of_forall_finite_point`.
-/

universe v w u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- At every point there is a coherent test module whose sections over each affine open around
the point are cyclic. -/
theorem exists_cyclic_testModule [IsLocallyNoetherian X] (η : X) :
    ∃ G : X.Modules, IsTestModule ⊤ G η ∧ ∀ (V : X.Opens) (hV : IsAffineOpen V) (hη : η ∈ V),
      (∀ g ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal, ∀ n : Γ(G, V), g • n = 0) ∧
        ∃ m : Γ(G, V), ∀ n : Γ(G, V), ∃ c : Γ(X, V), c • m = n := by
  obtain ⟨Z, i, hi, hZ, hrange⟩ := exists_isClosedImmersion_range_eq_closure η
  let L : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  have hL : L.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso
      (coproductUniqueIso fun _ : PUnit.{u + 1} => SheafOfModules.unit Z.ringCatSheaf)
      (inferInstanceAs (SheafOfModules.free (R := Z.ringCatSheaf) PUnit.{u + 1}).IsQuasicoherent)
  have hcyclic (V : X.Opens) (hV : IsAffineOpen V) (n : Γ((pushforward i).obj L, V)) :
      ∃ c : Γ(X, V), c • (show Γ((pushforward i).obj L, V) from (1 : Γ(Z, i ⁻¹ᵁ V))) = n := by
    obtain ⟨c, hc⟩ := i.app_surjective V hV (show Γ(Z, i ⁻¹ᵁ V) from n)
    exact ⟨c, (mul_one (i.app V c : Γ(Z, i ⁻¹ᵁ V))).trans hc⟩
  have hη : η ∈ Set.range i := hrange ▸ subset_closure rfl
  refine ⟨(pushforward i).obj L, isTestModule_pushforward i L ⊤ hrange.le hη ?_ trivial
      (V := ⊤) trivial (W := ⊤) le_top
      (show Γ(L, ⊤) from (1 : Γ(Z, ⊤))) (fun W' h hW' h0 => ?_),
    fun V hV hηV => ⟨fun g hg => smul_pushforward_eq_zero i L hrange.le hV hηV hg, _, hcyclic V hV⟩⟩
  · exact fun V hV => Module.Finite.of_surjective (LinearMap.toSpanSingleton _ _ _) (hcyclic V hV)
  · have : Nonempty W' := ((Opens.ne_bot_iff_nonempty W').mp hW').to_subtype
    exact one_ne_zero (α := Γ(Z, W')) ((map_one (Z.presheaf.map (homOfLE h).op).hom).symm.trans h0)

/-- Sums of maps act on sections termwise. -/
theorem Hom.app_sum {M N : X.Modules} {σ : Type*} (s : Finset σ) (φ : σ → (M ⟶ N)) (U : X.Opens)
    (x : Γ(M, U)) : (∑ i ∈ s, φ i).app U x = ∑ i ∈ s, (φ i).app U x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

variable {k : Type w} [Field k] [Linear k X.Modules] [∀ U : X.Opens, Algebra k Γ(X, U)]
  {ι : Type*} (F : ι → X.Modules ⥤ ModuleCat.{v} k)
  [∀ j, (F j).Additive] [∀ j, (F j).Linear k]

omit [Linear k X.Modules] [∀ U : X.Opens, Algebra k Γ(X, U)] [∀ j, (F j).Additive]
  [∀ j, (F j).Linear k] in
/-- An exact invariant makes a map bijective if it kills its kernel and cokernel. -/
theorem bijective_map_of_subsingleton [IsLocallyNoetherian X]
    (hleft : ∀ {S : ShortComplex X.Modules}, CoherentShortExact S →
      (∀ j, Subsingleton ((F j).obj S.X₁)) → ∀ j, Function.Bijective ((F j).map S.g))
    (hright : ∀ {S : ShortComplex X.Modules}, CoherentShortExact S →
      (∀ j, Subsingleton ((F j).obj S.X₃)) → ∀ j, Function.Bijective ((F j).map S.f))
    {A B : X.Modules} (a : A ⟶ B) (hA : coherent A) (hB : coherent B)
    (hK : ∀ j, Subsingleton ((F j).obj (kernel a)))
    (hC : ∀ j, Subsingleton ((F j).obj (cokernel a))) (j : ι) :
    Function.Bijective ((F j).map a) := by
  obtain ⟨c₁, c₂⟩ := coherentShortExact_image a hA hB
  have h := (hright c₂ hC j).comp (hleft c₁ hK j)
  rw [← Abelian.image.fac a, Functor.map_comp]
  exact h

/-- A family of linear exact invariants of coherent modules with finite-dimensional values is zero
if at each point with finite residue algebra it kills a test module. -/
theorem subsingleton_of_forall_finite_point [IsNoetherian X]
    (hlin : ∀ {M N : X.Modules} (c : k) (φ : M ⟶ N) (U : X.Opens) (x : Γ(M, U)),
      (c • φ).app U x = algebraMap k Γ(X, U) c • φ.app U x)
    (hleft : ∀ {S : ShortComplex X.Modules}, CoherentShortExact S →
      (∀ j, Subsingleton ((F j).obj S.X₁)) → ∀ j, Function.Bijective ((F j).map S.g))
    (hright : ∀ {S : ShortComplex X.Modules}, CoherentShortExact S →
      (∀ j, Subsingleton ((F j).obj S.X₃)) → ∀ j, Function.Bijective ((F j).map S.f))
    (hfin : ∀ j M, coherent M → Module.Finite k ((F j).obj M))
    (hpt : ∀ (η : X) (V : X.Opens) (hV : IsAffineOpen V) (hη : η ∈ V),
      Module.Finite k (Γ(X, V) ⧸ (hV.primeIdealOf ⟨η, hη⟩).asIdeal) →
        ∃ G, IsTestModule (fun M => ∀ j, Subsingleton ((F j).obj M)) G η)
    {M : X.Modules} (hM : coherent M) (j : ι) : Subsingleton ((F j).obj M) := by
  let P : ObjectProperty X.Modules := fun M => ∀ j, Subsingleton ((F j).obj M)
  have hP : IsExactClass P :=
    { of_isZero := fun M hM j => ModuleCat.subsingleton_of_isZero ((F j).map_isZero hM)
      of_retract := fun i r h _ _ hM j => by
        have := hM j
        refine Function.Injective.subsingleton (f := (F j).map i) ?_
        intro x y hxy
        have := congrArg ((F j).map r) hxy
        simpa [← ModuleCat.comp_apply, ← Functor.map_comp, h] using this
      middle := fun hS h₁ h₃ j => have := h₃ j; (hleft hS h₁ j).injective.subsingleton
      right := fun hS h₁ h₂ j => have := h₂ j; (hleft hS h₁ j).surjective.subsingleton
      left := fun hS h₂ h₃ j => have := h₂ j; (hright hS h₃ j).injective.subsingleton }
  refine hP.of_coherent_of_induction (fun η IH => ?_) hM j
  obtain ⟨V, hV, hη⟩ := exists_isAffineOpen_mem η
  set p := (hV.primeIdealOf ⟨η, hη⟩).asIdeal with hp
  by_cases hfinite : Module.Finite k (Γ(X, V) ⧸ p)
  · exact hpt η V hV hη hfinite
  obtain ⟨G, hG, hGV⟩ := exists_cyclic_testModule η
  obtain ⟨hkill, m, hm⟩ := hGV V hV hη
  have hGc := hG.coherent
  have := hGc.1
  refine ⟨G, hGc, fun j => ?_, hG.supported, hG.not_isZeroAt, hG.exists_killed⟩
  have := hfin j G hGc
  -- more functions independent modulo the prime than the dimension of the invariant
  let N := Module.finrank k ((F j).obj G) + 1
  obtain ⟨f, hf⟩ : ∃ f : Fin N → Γ(X, V) ⧸ p, LinearIndependent k f := by
    refine exists_linearIndependent_of_le_rank ((Cardinal.natCast_lt_aleph0 (n := N)).le.trans ?_)
    exact not_lt.mp fun h => hfinite (Module.rank_lt_aleph0_iff.mp h)
  choose a ha using fun i => Ideal.Quotient.mk_surjective (f i)
  let Gs : ULift.{u} (Option (Fin N)) → X.Modules := fun _ => G
  have hGs := coherent_pi Gs fun _ => hGc
  have := hGs.1
  let col : ULift.{u} (Option (Fin N)) → Γ(X, V) := fun o => o.down.elim 1 a
  let inj (o : ULift.{u} (Option (Fin N))) : G ⟶ ∏ᶜ Gs :=
    Pi.lift fun o' => if o' = o then 𝟙 G else 0
  let w : Γ(∏ᶜ Gs, V) := ∑ o, (inj o).app V (col o • m)
  have hw (o : ULift.{u} (Option (Fin N))) : (Pi.π Gs o).app V w = col o • m := by
    rw [map_sum, Finset.sum_eq_single o]
    · rw [← ConcreteCategory.comp_apply, ← Hom.comp_app]
      simp [inj]
    · intro o' _ h
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app]
      simp [inj, Ne.symm h]
    · simp
  obtain ⟨I, e, he, hI, hIS⟩ := exists_coherent_subobject hGs hV (Γ(X, V) ∙ w)
  obtain ⟨z, hz⟩ := (hIS w).mp (Submodule.mem_span_singleton_self w)
  have := hI.1
  have hzgen (x : Γ(I, V)) : ∃ c : Γ(X, V), c • z = x := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((hIS (e.app V x)).mpr ⟨x, rfl⟩)
    exact ⟨c, app_injective_of_mono e V (by rw [Hom.app_smul, hz, hc])⟩
  let φ (i : Fin N) : I ⟶ G := e ≫ Pi.π Gs ⟨some i⟩
  let a₀ (c : Fin N → k) : Γ(X, V) := ∑ i, algebraMap k Γ(X, V) (c i) * a i
  have hφ (c : Fin N → k) (d : Γ(X, V)) :
      (∑ i, c i • φ i).app V (d • z) = (d * a₀ c) • m := by
    rw [Hom.app_smul, Hom.app_sum, mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlin, mul_smul]
    congr 1
    change (Pi.π Gs ⟨some i⟩).app V (e.app V z) = a i • m
    rw [hz, hw]
    rfl
  have ha₀ (c : Fin N → k) (hc : c ≠ 0) : a₀ c ∉ p := by
    intro h
    refine hc (funext (Fintype.linearIndependent_iff.mp hf c ?_))
    rw [← Ideal.Quotient.eq_zero_iff_mem.mpr h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ha]
    rfl
  have hann (d : Γ(X, V)) (hd : d • m = 0) : d ∈ p := by
    by_contra hdp
    refine hG.not_isZeroAt ?_
    rw [isZeroAt_iff_notMem_support hV hη, Module.notMem_support_iff']
    intro n
    obtain ⟨c, rfl⟩ := hm n
    exact ⟨d, hdp, by rw [smul_comm, hd, smul_zero]⟩
  have hbij (c : Fin N → k) (hc : c ≠ 0) :
      Function.Bijective ((F j).map (∑ i, c i • φ i)) := by
    set ψ := ∑ i, c i • φ i with hψ
    have hone : (1 : Γ(X, V)) ∉ p := (hV.primeIdealOf ⟨η, hη⟩).isPrime.one_notMem
    have := isQuasicoherent_kernel ψ
    have := isQuasicoherent_cokernel ψ
    have hIW : SupportedIn I (closure {η}) :=
      SupportedIn.of_mono e fun x hx => isZeroAt_pi Gs fun _ => hG.supported x hx
    have hker : IsZeroAt (kernel ψ) η := by
      rw [isZeroAt_iff_notMem_support hV hη, Module.notMem_support_iff']
      intro x
      obtain ⟨d, hd⟩ := hzgen ((kernel.ι ψ).app V x)
      have h0 : ψ.app V (d • z) = 0 := by
        rw [hd, ← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition]
        rfl
      rw [hφ] at h0
      have hdp : d ∈ p :=
        ((hV.primeIdealOf ⟨η, hη⟩).isPrime.mem_or_mem (hann _ h0)).resolve_right (ha₀ c hc)
      refine ⟨1, hone, ?_⟩
      rw [one_smul]
      apply app_injective_of_mono (kernel.ι ψ) V
      rw [map_zero, ← hd]
      apply app_injective_of_mono e V
      rw [Hom.app_smul, hz, map_zero]
      refine pi_ext Gs V fun o => ?_
      rw [Hom.app_smul, hw, map_zero, hkill d hdp]
    have hcok : IsZeroAt (cokernel ψ) η := by
      rw [isZeroAt_iff_notMem_support hV hη, Module.notMem_support_iff']
      intro y
      obtain ⟨n, rfl⟩ := app_surjective_of_epi hV (cokernel.π ψ) y
      obtain ⟨d, rfl⟩ := hm n
      refine ⟨a₀ c, ha₀ c hc, ?_⟩
      rw [← Hom.app_smul, ← mul_smul, mul_comm, ← hφ, ← hψ, ← ConcreteCategory.comp_apply,
        ← Hom.comp_app, cokernel.condition]
      rfl
    have hηW : η ∈ Closeds.closure {η} := subset_closure rfl
    exact bijective_map_of_subsingleton F hleft hright ψ hI hGc
      (of_isZeroAt IH hηW (coherent_kernel ψ hI) (hIW.of_mono (kernel.ι ψ)) hker)
      (of_isZeroAt IH hηW (coherent_cokernel ψ hGc)
        ((show SupportedIn G (closure {η}) from hG.supported).of_epi (cokernel.π ψ)) hcok) j
  by_contra hne
  have hone : (fun _ : Fin N => (1 : k)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h ⟨0, Nat.succ_pos _⟩)
  obtain ⟨v, hv⟩ : ∃ v : (F j).obj I, v ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := subsingleton_of_forall_eq 0 h
    exact hne (hbij _ hone).surjective.subsingleton
  let T : (Fin N → k) →ₗ[k] (F j).obj G :=
    { toFun := fun c => (F j).map (∑ i, c i • φ i) v
      map_add' := fun c c' => by
        simp [add_smul, Finset.sum_add_distrib, Functor.map_add]
      map_smul' := fun r c => by
        simp [mul_smul, ← Finset.smul_sum, Functor.map_smul] }
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun c hc => ?_
    by_contra h
    exact hv ((hbij c h).injective (hc.trans (map_zero _).symm))
  have := LinearMap.finrank_le_finrank_of_injective hT
  simp [N] at this

end AlgebraicGeometry.Scheme.Modules
