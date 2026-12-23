import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.CoherentExtension
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsChart
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.Topology.Sheaves.FlasqueLocal

/-!
# The sheaves of forms on a smooth scheme

On a smooth scheme over a field of characteristic zero forms with values in a module are locally
families of sections, so the sheaf of forms is an exact functor of the values, preserves flasque,
quasi-coherent and coherent modules.

## Main results

* `ClassicalLanglands.isFlasque_relativeForms`
* `ClassicalLanglands.preservesHomology_relativeForms_id`
* `ClassicalLanglands.isQuasicoherent_relativeForms_id`
* `ClassicalLanglands.coherent_relativeForms`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {i : ℕ} {N : X.left.Modules}

attribute [local instance] sectionsAlgebra

/-- Forms with values in a flasque module are flasque. -/
theorem isFlasque_relativeForms (hN : N.IsFlasque) :
    ((relativeForms (𝟙 X) i).obj N).IsFlasque := by
  refine Scheme.Modules.IsFlasque.of_toAbSheaf (TopCat.Sheaf.isFlasque_of_locally _ fun x => ?_)
  obtain ⟨m, V, -, hxV, hV, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  refine ⟨V, hxV, fun U W hWU hUV η => ?_⟩
  choose t ht using fun s => hN hWU (RelativeForm.chartEquiv hV c (hWU.trans hUV) η s)
  refine ⟨(RelativeForm.chartEquiv hV c hUV).symm t,
    (RelativeForm.chartEquiv hV c (hWU.trans hUV)).injective (funext fun s => ?_)⟩
  refine (RelativeForm.chartEquiv_restrict hV c hUV hWU _ s).trans ?_
  rw [AddEquiv.apply_symm_apply]
  exact ht s

/-- Forms are exact in the values. -/
theorem exact_map_relativeForms_id {S : ShortComplex X.left.Modules} (hS : S.Exact) :
    (S.map (relativeForms (𝟙 X) i)).Exact := by
  refine exact_of_locally_exact _ fun U (η : RelativeForm (𝟙 X) S.X₂ i U) hη x hx => ?_
  obtain ⟨m, V, hVU, hxV, hV, ⟨c⟩⟩ := exists_coordinateChart (X := X) hx
  have hVU : V ≤ U := hVU.trans inf_le_left
  classical
  have hv (s : Set.powersetCard (Fin m) i) : S.g.val.app (op V)
      (RelativeForm.chartEquiv hV c le_rfl (RelativeForm.restrict hVU η) s) = 0 := by
    refine (RelativeForm.chartEquiv_mapValues hV c le_rfl S.g _ s).symm.trans ?_
    have e : RelativeForm.mapValues S.g (RelativeForm.restrict hVU η) = 0 :=
      (congrArg (RelativeForm.restrict hVU) hη).trans (map_zero _)
    rw [e, map_zero]
    rfl
  choose W hW hxW t ht using fun s => exists_local_preimage_of_exact hS V _ (hv s) x hxV
  let W₀ : X.left.Opens := V ⊓ Finset.univ.inf W
  have hW₀ (s : Set.powersetCard (Fin m) i) : W₀ ≤ W s :=
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ s))
  have hi : ∀ A : Finset (Set.powersetCard (Fin m) i), x ∈ A.inf W := fun A => by
    induction A using Finset.cons_induction with
    | empty => trivial
    | cons s A hs ih => rw [Finset.inf_cons]; exact ⟨hxW s, ih⟩
  refine ⟨W₀, inf_le_left.trans hVU, ⟨hxV, hi _⟩, (RelativeForm.chartEquiv hV c inf_le_left).symm
    fun s => restrictModuleSection S.X₁ (hW₀ s) (t s), ?_⟩
  apply (RelativeForm.chartEquiv hV c (inf_le_left : W₀ ≤ V)).injective
  funext s
  change RelativeForm.chartEquiv hV c inf_le_left (RelativeForm.mapValues S.f _) s =
    RelativeForm.chartEquiv hV c inf_le_left (RelativeForm.restrict (inf_le_left.trans hVU) η) s
  rw [RelativeForm.chartEquiv_mapValues, AddEquiv.apply_symm_apply,
    show RelativeForm.restrict (inf_le_left.trans hVU) η =
      RelativeForm.restrict (inf_le_left : W₀ ≤ V) (RelativeForm.restrict hVU η) from rfl,
    RelativeForm.chartEquiv_restrict hV c le_rfl]
  refine (PresheafOfModules.naturality_apply S.f.val (homOfLE (hW₀ s)).op (t s)).trans ?_
  refine (congrArg (S.X₂.val.map (homOfLE (hW₀ s)).op) (ht s)).trans ?_
  exact Scheme.Modules.res_res (hW s) (hW₀ s) _

/-- Taking forms preserves homology. -/
theorem preservesHomology_relativeForms_id :
    (relativeForms (𝟙 X) i).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS => exact_map_relativeForms_id hS

section Chart

variable {V : X.left.Opens} (hV : IsAffineOpen V) {m : ℕ}
  (c : CoordinateSystem k Γ(X.left, V) (Fin m))

omit [Smooth X.hom] in
include hV c in
/-- Forms with values in a module localizing on a chart localize on it. -/
theorem isLocalizingOn_relativeForms (hN : N.IsLocalizingOn V) :
    ((relativeForms (𝟙 X) i).obj N).IsLocalizingOn V where
  exists_lift f η := by
    classical
    choose n t ht using fun s =>
      hN.exists_lift f (RelativeForm.chartEquiv hV c (X.left.basicOpen_le f) η s)
    refine ⟨Finset.univ.sup n, (RelativeForm.chartEquiv hV c le_rfl).symm
      fun s => f ^ (Finset.univ.sup n - n s) • t s, ?_⟩
    apply (RelativeForm.chartEquiv hV c (X.left.basicOpen_le f)).injective
    funext s
    refine (RelativeForm.chartEquiv_restrict hV c le_rfl (X.left.basicOpen_le f) _ s).trans ?_
    rw [AddEquiv.apply_symm_apply]
    refine Eq.trans ?_ (RelativeForm.chartEquiv_smul hV c (X.left.basicOpen_le f) _ η s).symm
    refine (Scheme.Modules.res_smul (M := N) _ _ _).trans ?_
    rw [ht s, ← mul_smul, map_pow, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ s))]
  exists_torsion f η hη := by
    classical
    have h0 (s : Set.powersetCard (Fin m) i) : N.res (X.left.basicOpen_le f)
        (RelativeForm.chartEquiv hV c le_rfl η s) = 0 := by
      refine (RelativeForm.chartEquiv_restrict hV c le_rfl (X.left.basicOpen_le f) η s).symm.trans ?_
      rw [show RelativeForm.restrict (X.left.basicOpen_le f) η = 0 from hη, map_zero]
      rfl
    choose n hn using fun s => hN.exists_torsion f _ (h0 s)
    refine ⟨Finset.univ.sup n, (RelativeForm.chartEquiv hV c le_rfl).injective (funext fun s => ?_)⟩
    refine (RelativeForm.chartEquiv_smul hV c le_rfl _ η s).trans ?_
    refine Eq.trans ?_
      (congrFun (map_zero (RelativeForm.chartEquiv (N := N) (i := i) hV c le_rfl)) s).symm
    rw [← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ s) (f := n)), pow_add, mul_smul, hn s,
      smul_zero]
    rfl

omit [Smooth X.hom] in
include hV c in
/-- Forms with values in a module with finitely generated sections on a chart have them. -/
theorem finite_relativeForms [Module.Finite Γ(X.left, V) Γ(N, V)] :
    Module.Finite Γ(X.left, V) Γ((relativeForms (𝟙 X) i).obj N, V) :=
  Module.Finite.equiv (LinearEquiv.symm
    ({ RelativeForm.chartEquiv hV c le_rfl with
      map_smul' := fun a η => funext (RelativeForm.chartEquiv_smul hV c le_rfl a η) } :
      Γ((relativeForms (𝟙 X) i).obj N, V) ≃ₗ[Γ(X.left, V)]
        (Set.powersetCard (Fin m) i → Γ(N, V))))

end Chart

/-- Forms with values in a quasi-coherent module are quasi-coherent. -/
theorem isQuasicoherent_relativeForms_id [N.IsQuasicoherent] :
    ((relativeForms (𝟙 X) i).obj N).IsQuasicoherent := by
  choose m V _ hxV hV c using fun x : X.left =>
    exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  exact Scheme.Modules.isQuasicoherent_of_isLocalizingOn _ V hV
    (top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩) fun x =>
      isLocalizingOn_relativeForms (i := i) (hV x) (c x).some
        (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := N) (hV x))

/-- Forms with values in a coherent module are coherent. -/
theorem coherent_relativeForms (hN : Scheme.Modules.coherent N) :
    Scheme.Modules.coherent ((relativeForms (𝟙 X) i).obj N) := by
  choose m V _ hxV hV c using fun x : X.left =>
    exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  have := hN.1
  have := isQuasicoherent_relativeForms_id (N := N) (i := i)
  refine ⟨this, Scheme.Modules.hasFiniteSections_of_iSup_eq_top V hV
    (top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩) fun x => ?_⟩
  have := hN.2 (V x) (hV x)
  exact finite_relativeForms (hV x) (c x).some

end ClassicalLanglands

end
