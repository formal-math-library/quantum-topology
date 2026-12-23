/-
Complexes with the homology of the Hochschild complex.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.ChainFactorization.ClosedSector.WordsQuasiIso

/-!
# Complexes with the Hochschild homology

The Hochschild chains of all degrees are the tensors of closed paths of all lengths.  So a complex
that receives the cyclic bar complex of the values at cyclic words by a quasi-isomorphism has the
homology of the Hochschild complex, in every degree.

* `ClosedSector.HasHomology.of_totalMap`: a quasi-isomorphism from the total of a chain complex
  gives its homology.
* `UnitalExtendedCalabiYau.hasHomology_hochschild`: the criterion.
-/

universe u u₁

open CategoryTheory GradedLinearQuiver Quiver
open scoped DirectSum

namespace ChainFactorization

noncomputable section

namespace ClosedSector

open DirectSum

variable {K : Type u} [Field K] {ι : Type u₁} {M : ComplexFamily.{u, u} K ι} {a : ι}

/-- The differential on the sum of all degrees of a chain complex. -/
def totalDiff (Y : ChainComplex (ModuleCat.{u} K) ℤ) : Module.End K (⨁ n, (Y.X n : Type u)) :=
  toModule K ℤ _ fun n => lof K ℤ (fun n => (Y.X n : Type u)) (n - 1) ∘ₗ (Y.d n (n - 1)).hom

theorem totalDiff_lof (Y : ChainComplex (ModuleCat.{u} K) ℤ) (n : ℤ) (y : Y.X n) :
    totalDiff Y (lof K ℤ (fun n => (Y.X n : Type u)) n y) =
      lof K ℤ (fun n => (Y.X n : Type u)) (n - 1) ((Y.d n (n - 1)).hom y) :=
  toModule_lof ..

/-- A quasi-isomorphism of degree zero from the total of a chain complex gives its homology. -/
theorem HasHomology.of_totalMap {Y : ChainComplex (ModuleCat.{u} K) ℤ}
    (g : ∀ n, Y.X n →ₗ[K] M.obj a) (hg : ∀ n y, g n y ∈ M.deg a n)
    (hq : IsHomologyIso (totalDiff Y) (M.d a) (toModule K ℤ (M.obj a) g)) :
    HasHomology M a (homologyComplex Y).X := by
  classical
  obtain ⟨e⟩ := nonempty_homotopyEquiv_homologyComplex Y
  let H (n : ℤ) : Type u := (homologyComplex Y).X n
  let L (n : ℤ) : Y.X n →ₗ[K] ⨁ n, (Y.X n : Type u) :=
    lof K ℤ (fun n => (Y.X n : Type u)) n
  let I : (⨁ n, H n) →ₗ[K] ⨁ n, (Y.X n : Type u) :=
    DirectSum.lmap fun n => (e.hom.f n).hom
  let P : (⨁ n, (Y.X n : Type u)) →ₗ[K] ⨁ n, H n := DirectSum.lmap fun n => (e.inv.f n).hom
  let S : Module.End K (⨁ n, (Y.X n : Type u)) :=
    toModule K ℤ _ fun n => L (n + 1) ∘ₗ (e.homotopyInvHomId.hom n (n + 1)).hom
  have hPI : ∀ x, P (I x) = x := LinearMap.congr_fun (f := P ∘ₗ I) (g := LinearMap.id)
    (DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by
      have h := congrArg (fun φ => φ.hom y) (e.homotopyHomInvId.comm n)
      rw [dNext_eq e.homotopyHomInvId.hom (show (ComplexShape.down ℤ).Rel n (n - 1) from
          sub_add_cancel n 1),
        prevD_eq e.homotopyHomInvId.hom (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl),
        homologyComplex_d, homologyComplex_d] at h
      simp only [Limits.zero_comp, Limits.comp_zero, zero_add] at h
      simp only [I, P, LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.id_apply]
      exact congrArg (lof K ℤ H n) h)
  have hPD : P ∘ₗ totalDiff Y = 0 := DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by
    have h := congrArg (fun φ => φ.hom y) (e.inv.comm n (n - 1))
    rw [homologyComplex_d, Limits.comp_zero] at h
    simp only [LinearMap.comp_apply, totalDiff_lof, P, DirectSum.lmap_lof]
    exact (congrArg (lof K ℤ H (n - 1)) h.symm).trans (map_zero _)
  have hDI : totalDiff Y ∘ₗ I = 0 := DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by
    have h := congrArg (fun φ => φ.hom y) (e.hom.comm n (n - 1))
    rw [homologyComplex_d, Limits.zero_comp] at h
    simp only [LinearMap.comp_apply, I, DirectSum.lmap_lof, totalDiff_lof]
    exact (congrArg (lof K ℤ (fun n => (Y.X n : Type u)) (n - 1)) h).trans (map_zero _)
  have hS : I ∘ₗ P = S ∘ₗ totalDiff Y + totalDiff Y ∘ₗ S + LinearMap.id :=
    DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by
      have h := congrArg (fun φ => φ.hom y) (e.homotopyInvHomId.comm n)
      rw [dNext_eq e.homotopyInvHomId.hom (show (ComplexShape.down ℤ).Rel n (n - 1) from
          sub_add_cancel n 1),
        prevD_eq e.homotopyInvHomId.hom (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl)] at h
      have hl : ∀ {q q' : ℤ} (hqq : q = q') (x : Y.X (n - 1)),
          L q ((e.homotopyInvHomId.hom (n - 1) q).hom x) =
            L q' ((e.homotopyInvHomId.hom (n - 1) q').hom x) := by
        rintro q _ rfl x
        rfl
      have hr : ∀ {q q' : ℤ} (hqq : q = q') (x : Y.X (n + 1)),
          L q ((Y.d (n + 1) q).hom x) = L q' ((Y.d (n + 1) q').hom x) := by
        rintro q _ rfl x
        rfl
      simp only [I, P, S, LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.add_apply,
        LinearMap.id_apply, totalDiff_lof, toModule_lof]
      rw [hl (sub_add_cancel n 1), totalDiff_lof, hr (add_sub_cancel_right n 1)]
      refine (congrArg (L n) h).trans ?_
      simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, map_add]
      rfl
  refine ⟨fun n => g n ∘ₗ (e.hom.f n).hom, fun n y => hg n _, ?_⟩
  have hI : IsHomologyIso (0 : (⨁ n, H n) →ₗ[K] ⨁ n, H n) (totalDiff Y) I := by
    refine ⟨by rw [hDI, LinearMap.comp_zero], fun x _ hx => ?_, fun z hz => ?_⟩
    · obtain ⟨w, hw⟩ := hx
      refine ⟨0, ?_⟩
      rw [map_zero, ← hPI x, ← hw, ← LinearMap.comp_apply, hPD, LinearMap.zero_apply]
    · refine ⟨P z, rfl, -S z, ?_⟩
      have h := LinearMap.congr_fun hS z
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hz, map_zero,
        zero_add] at h
      rw [h, map_neg]
      abel
  convert hI.comp hq using 1
  exact DirectSum.linearMap_ext K fun n => LinearMap.ext fun y => by
    simp only [LinearMap.comp_apply, toModule_lof, I]
    erw [DirectSum.lmap_lof, toModule_lof]

end ClosedSector

namespace UnitalExtendedCalabiYau

variable {K : Type u} [Field K] {Λ : Type u} {dim : ℤ}
  {Φ : UnitalExtendedCalabiYau.{u, u, u} K Λ dim}

variable (Φ) in
/-- The part of degree `m` of a chain. -/
def chainPart (m : ℤ) : Module.End K (TensorAlgebra K (Arrows Φ.intervalQuiver)) :=
  ofPaths (fun _ _ t => if (t.length : ℤ) - 1 - pathDeg t = m then pathWord t else 0)
    fun X Y Z W n p c f g s => by
      beta_reduce
      simp only [Path.length_comp, Path.length_cons, pathDeg_comp, pathDeg]
      split_ifs
      · exact isArrowLinear_pathWord.map_combination p c f g s
      · simp

theorem chainPart_mem {m : ℤ} {x : TensorAlgebra K (Arrows Φ.intervalQuiver)}
    (hx : x ∈ hochschildChains Φ.intervalQuiver m) (m' : ℤ) :
    Φ.chainPart m' x = if m = m' then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, t, ht, hm, rfl⟩ := hx
    exact (ofPaths_pathWord _ _ t ht).trans (by rw [hm])
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul c x _ hx => rw [map_smul, hx]; split_ifs <;> simp

theorem hochschildChains_le_closedChains (m : ℤ) :
    hochschildChains Φ.intervalQuiver m ≤ Φ.closedChains :=
  Submodule.span_le.2 fun _ ⟨_, t, ht, _, h⟩ =>
    h ▸ le_iSup Φ.lengthChains t.length (pathWord_mem_lengthChains t ht)

variable (Φ) in
/-- The chains of all degrees as tensors of closed paths. -/
def gatherChains :
    (⨁ m, ((hochschildChainComplex Φ.toAInfinityCategory).X m : Type u)) →ₗ[K] Φ.closedChains :=
  DirectSum.toModule K ℤ Φ.closedChains fun m =>
    Submodule.inclusion (hochschildChains_le_closedChains m)

theorem coe_gatherChains_lof (m : ℤ) (y : (hochschildChainComplex Φ.toAInfinityCategory).X m) :
    (Φ.gatherChains (DirectSum.lof K ℤ
      (fun m => ((hochschildChainComplex Φ.toAInfinityCategory).X m : Type u)) m y) :
        TensorAlgebra K (Arrows Φ.intervalQuiver)) = Subtype.val y := by
  exact congrArg Subtype.val (DirectSum.toModule_lof (R := K)
    (M := fun m => ((hochschildChainComplex Φ.toAInfinityCategory).X m : Type u))
    (φ := fun m => Submodule.inclusion (hochschildChains_le_closedChains m)) m y)

theorem bijective_gatherChains : Function.Bijective Φ.gatherChains := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun m => Subtype.ext ?_,
    fun ⟨x, hx⟩ => ?_⟩
  · have key : Φ.chainPart m ∘ₗ Φ.closedChains.subtype ∘ₗ Φ.gatherChains =
        (hochschildChains Φ.intervalQuiver m).subtype ∘ₗ DirectSum.component K ℤ
          (fun m => ((hochschildChainComplex Φ.toAInfinityCategory).X m : Type u)) m :=
      DirectSum.linearMap_ext K fun m' => LinearMap.ext fun y => by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_gatherChains_lof]
        rw [chainPart_mem (Subtype.prop y) m]
        by_cases h : m' = m
        · subst h
          rw [if_pos rfl]
          exact (congrArg Subtype.val (DirectSum.component.lof_self (R := K)
            (M := fun m => ((hochschildChainComplex Φ.toAInfinityCategory).X m : Type u))
            m' y)).symm
        · rw [if_neg h]
          exact (congrArg Subtype.val ((DirectSum.component.of (R := K)
            (M := fun m => ((hochschildChainComplex Φ.toAInfinityCategory).X m : Type u))
            m m' y).trans (dif_neg h))).symm
    have h := LinearMap.congr_fun key x
    simp only [LinearMap.comp_apply, hx, map_zero] at h
    exact h.symm
  · have hle : Φ.closedChains ≤ (LinearMap.range (Φ.closedChains.subtype ∘ₗ Φ.gatherChains)) :=
      iSup_le fun n => Submodule.span_le.2 fun _ ⟨_, t, ht, _, h⟩ =>
        ⟨DirectSum.lof K ℤ
            (fun m => ((hochschildChainComplex Φ.toAInfinityCategory).X m : Type u))
            ((t.length : ℤ) - 1 - pathDeg t) ⟨_, Submodule.subset_span ⟨_, t, ht, rfl, rfl⟩⟩,
          (coe_gatherChains_lof _ _).trans h.symm⟩
    obtain ⟨y, hy⟩ := hle hx
    exact ⟨y, Subtype.ext hy⟩

theorem closedBoundary_gatherChains :
    Φ.gatherChains ∘ₗ ClosedSector.totalDiff (hochschildChainComplex Φ.toAInfinityCategory) =
      Φ.closedBoundary ∘ₗ Φ.gatherChains := by
  refine DirectSum.linearMap_ext K fun m => LinearMap.ext fun y => Subtype.ext ?_
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by ring⟩
  simp only [LinearMap.comp_apply, ClosedSector.totalDiff_lof, coe_gatherChains_lof]
  generalize hj : k + 1 - 1 = j
  obtain rfl : k = j := by omega
  show _ = boundaryMap Φ.toAInfinityCategory
    (Φ.gatherChains _ : TensorAlgebra K (Arrows Φ.intervalQuiver))
  rw [coe_gatherChains_lof]
  exact congrArg (fun φ : (hochschildChainComplex Φ.toAInfinityCategory).X (k + 1) ⟶
      (hochschildChainComplex Φ.toAInfinityCategory).X k => Subtype.val (φ.hom y))
    (ChainComplex.of_d _ _ k)

/-- A complex that receives the cyclic bar complex of the values at cyclic words by a
quasi-isomorphism, a value of degree `p` at a word of `n` intervals going to degree `p + n - 1`,
has the homology of the Hochschild complex. -/
theorem hasHomology_hochschild {ι : Type*} {M : ComplexFamily.{u, u} K ι} {a : ι}
    (g : Φ.WordValues →ₗ[K] M.obj a)
    (hg : ∀ (W : ClosedWord Λ) {p : ℤ} {x : Φ.obj (arcs W.1)}, x ∈ Φ.deg (arcs W.1) p →
      g (Φ.wordIncl W x) ∈ M.deg a (p + W.size - 1))
    (hq : IsHomologyIso Φ.wordCyclicBar.boundary (M.d a) g) :
    ClosedSector.HasHomology M a
      (homologyComplex (hochschildChainComplex Φ.toAInfinityCategory)).X := by
  refine .of_totalMap
    (fun m => g ∘ₗ Φ.wordsMap ∘ₗ (hochschildChains Φ.intervalQuiver m).subtype)
    (fun m y => (Submodule.span_le.2 fun _ ⟨X, t, ht, hm, h⟩ => ?_ :
      hochschildChains Φ.intervalQuiver m ≤ (M.deg a m).comap (g ∘ₗ Φ.wordsMap)) (Subtype.prop y))
    ?_
  · subst h
    obtain ⟨x, hx, hxe⟩ := exists_pathValue t ht (L := (loopWord t ht).1) rfl
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, wordsMap_pathWord t ht,
      wordValue, map_zsmul, hxe, toWords_incl (loopWord t ht) rfl]
    refine zsmul_mem ?_ _
    have h' := hg (loopWord t ht) (Φ.perm_mem (IntervalPerm.ofEq rfl) hx)
    rwa [size_loopWord, show -pathDeg t + (t.length : ℤ) - 1 = m by omega] at h'
  · convert ((IsHomologyIso.of_bijective closedBoundary_gatherChains bijective_gatherChains).comp
      Φ.isHomologyIso_closedWordsMap).comp hq using 1
    refine DirectSum.linearMap_ext K fun m => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, closedWordsMap,
      Submodule.subtype_apply, coe_gatherChains_lof]
    rfl

end UnitalExtendedCalabiYau

end

end ChainFactorization
