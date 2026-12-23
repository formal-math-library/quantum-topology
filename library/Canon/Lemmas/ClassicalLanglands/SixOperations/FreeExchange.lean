import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.SheafExchange
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The projection formula for bimodules free from the right

If the bimodule `T` is free from the right below an open `W` and its pullback is free on the same
family below `f⁻¹W`, the exchange map `T ⊗ f_* M ⟶ f_* (T' ⊗ M)` is bijective over opens inside
`W`, for every presheaf of modules `M`. If `M` is a sheaf, the sections of the tensor product over
quasi-compact opens inside `W` do not change under sheafification, so if all opens inside `W` are
quasi-compact the exchange map of sheaves is bijective there as well.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsFreeBelow.bijective_exchangeApp`
* `ClassicalLanglands.RelativeBimodule.IsFreeBelow.bijective_sheafify`
* `ClassicalLanglands.RelativeBimodule.IsFreeBelow.bijective_sheafExchange`
* `ClassicalLanglands.RelativeBimodule.isIso_sheafExchange_of_isFreeBelow`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {Y : TopCat.{u}} {W : Opens Y} {ι : Type u}

section Restriction

variable {S R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule (𝟙 Y) S R)
  (e : ι → T.carrier.obj (op W)) (M : PresheafOfModules.{u} R)

/-- Restriction, as an additive map. -/
def restrictHom {U U' : Opens Y} (j : U' ⟶ U) : M.obj (op U) →+ M.obj (op U') :=
  AddMonoidHom.mk' (fun m => M.map j.op m) fun _ _ => map_add _ _ _

lemma restrict_scatter {U U' : Opens Y} (j : U' ⟶ U) (i : U ⟶ W) (c : ι →₀ M.obj (op U)) :
    T.restrict j (T.scatter e M i c) =
      T.scatter e M (j ≫ i) (Finsupp.mapRange.addMonoidHom (restrictHom M j) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single a m =>
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, scatter_single,
      scatter_single, restrict_tmul, res_comp]
    exact (T.tmul_map (nhdsMap j (selfNhds U)) (V' := selfNhds U') j
      (T.res j (T.res i (e a))) m).symm

end Restriction

section Sheafify

variable {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {T : RelativeBimodule (𝟙 Y) S.obj R}
  {e : ι → T.carrier.obj (op W)} {M : PresheafOfModules.{u} R}

/-- If `T` is free from the right below `W` and `M` is a sheaf, sheafification of `T ⊗ M` is
injective on sections over opens inside `W`. -/
theorem IsFreeBelow.injective_sheafify (he : T.IsFreeBelow e)
    (hM : TopCat.Presheaf.IsSheaf M.presheaf) {V : Opens Y} (l : V ⟶ W) :
    Function.Injective ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
      (T.tensor.obj M).presheaf).app (op V)) := by
  let J := Opens.grothendieckTopology Y
  let P := (T.tensor.obj M).presheaf
  let F : TopCat.Sheaf AddCommGrpCat Y := ⟨M.presheaf, hM⟩
  intro x y h
  obtain ⟨c, rfl⟩ := (he.bijective_scatter M l).2 x
  obtain ⟨d, rfl⟩ := (he.bijective_scatter M l).2 y
  have hloc := Presheaf.equalizerSieve_mem J (CategoryTheory.toSheafify J P) (X := op V) _ _ h
  choose V' j hj hx using hloc
  refine congrArg _ (Finsupp.ext fun a => F.eq_of_locally_eq'
    (fun x : {x // x ∈ V} => V' x.1 x.2) V (fun x => j x.1 x.2)
    (fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx x hxV⟩) _ _ fun x => ?_)
  have h' : T.restrict (j x.1 x.2) (T.scatter e M l c) =
      T.restrict (j x.1 x.2) (T.scatter e M l d) := hj x.1 x.2
  rw [T.restrict_scatter, T.restrict_scatter] at h'
  exact DFunLike.congr_fun ((he.bijective_scatter M _).1 h') a

/-- If `T` is free from the right below `W` and `M` is a sheaf, sheafification does not change the
sections of `T ⊗ M` over quasi-compact opens inside `W`. -/
theorem IsFreeBelow.bijective_sheafify (he : T.IsFreeBelow e)
    (hM : TopCat.Presheaf.IsSheaf M.presheaf) {U : Opens Y} (hU : IsCompact (U : Set Y))
    (i : U ⟶ W) :
    Function.Bijective ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
      (T.tensor.obj M).presheaf).app (op U)) := by
  let J := Opens.grothendieckTopology Y
  let P := (T.tensor.obj M).presheaf
  let F : TopCat.Sheaf AddCommGrpCat Y := ⟨M.presheaf, hM⟩
  have inj : ∀ {V : Opens Y} (l : V ⟶ W), Function.Injective
      ((CategoryTheory.toSheafify J P).app (op V)) := fun l => he.injective_sheafify hM l
  refine ⟨inj i, fun s => ?_⟩
  have hloc := Presheaf.imageSieve_mem J (CategoryTheory.toSheafify J P) (U := op U) s
  choose V j hj hx using hloc
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover
    (fun x : {x // x ∈ U} => (V x.1 x.2 : Set Y)) (fun x => (V x.1 x.2).isOpen)
    (fun x hxU => Set.mem_iUnion.2 ⟨⟨x, hxU⟩, hx x hxU⟩)
  choose z hz using fun x : t => hj x.1.1 x.1.2
  choose c hc using fun x : t => (he.bijective_scatter M (j x.1.1 x.1.2 ≫ i)).2 (z x)
  let Vt : t → Opens Y := fun x => V x.1.1 x.1.2
  have hcover : U ≤ iSup Vt := fun x hxU => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hxU)
    exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩
  have compat : ∀ (a : ι), TopCat.Presheaf.IsCompatible F.1 Vt fun x => c x a := by
    intro a x y
    let p : Vt x ⊓ Vt y ⟶ Vt x := Opens.infLELeft _ _
    let q : Vt x ⊓ Vt y ⟶ Vt y := Opens.infLERight _ _
    have key : T.restrict p (T.scatter e M (j x.1.1 x.1.2 ≫ i) (c x)) =
        T.restrict q (T.scatter e M (j y.1.1 y.1.2 ≫ i) (c y)) := by
      rw [hc, hc]
      refine inj (p ≫ j x.1.1 x.1.2 ≫ i) ?_
      refine (NatTrans.naturality_apply (CategoryTheory.toSheafify J P) p.op (z x)).trans
        (Eq.trans ?_ (NatTrans.naturality_apply (CategoryTheory.toSheafify J P) q.op (z y)).symm)
      erw [hz x, hz y, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
      rfl
    rw [T.restrict_scatter, T.restrict_scatter] at key
    exact DFunLike.congr_fun ((he.bijective_scatter M _).1 key) a
  choose m hm using fun a => (F.existsUnique_gluing' Vt U (fun x => j x.1.1 x.1.2) hcover
    (fun x => c x a) (compat a)).exists
  classical
  let C : ι →₀ M.obj (op U) := Finsupp.onFinset (t.attach.biUnion fun x => (c x).support) m
    fun a ha => by
      by_contra hcon
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, not_exists,
        Finsupp.notMem_support_iff] at hcon
      refine ha (F.eq_of_locally_eq' Vt U (fun x => j x.1.1 x.1.2) hcover _ _ fun x => ?_)
      exact (hm a x).trans ((hcon x).trans (map_zero _).symm)
  refine ⟨T.scatter e M i C, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ((presheafToSheaf J AddCommGrpCat).obj P) Vt U
    (fun x => j x.1.1 x.1.2) hcover _ _ fun x => ?_
  refine (NatTrans.naturality_apply (CategoryTheory.toSheafify J P) (j x.1.1 x.1.2).op
    (T.scatter e M i C)).symm.trans ?_
  have : T.restrict (j x.1.1 x.1.2) (T.scatter e M i C) = z x := by
    rw [T.restrict_scatter, ← hc]
    exact congrArg _ (Finsupp.ext fun a => hm a x)
  exact (congrArg _ this).trans (hz x)

end Sheafify

section Exchange

variable {X : TopCat.{u}} {f : X ⟶ Y}
  {S : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  {S' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {φ : R ⟶ (Opens.map f).op ⋙ R'} {ψ : S ⟶ (Opens.map f).op ⋙ S'}
  {w : f ≫ 𝟙 Y = 𝟙 X ≫ f} {T : RelativeBimodule (𝟙 Y) S R} {T' : RelativeBimodule (𝟙 X) S' R'}
  (θ : SquareHom φ ψ w T T') {e : ι → T.carrier.obj (op W)} (M : PresheafOfModules.{u} R')

/-- The image of a family of sections of `T` over `W`. -/
def SquareHom.family (e : ι → T.carrier.obj (op W)) :
    ι → T'.carrier.obj (op ((Opens.map f).obj W)) :=
  fun a => θ.app W (e a)

lemma exchangeApp_selfTmul {U : Opens Y} (i : U ⟶ W) (a : ι)
    (m : M.obj (op ((Opens.map f).obj U))) :
    exchangeApp θ M U (T.tmul (M := (PresheafOfModules.pushforward φ).obj M) (selfNhds U)
        (T.res i (e a)) m) =
      T'.tmul (selfNhds ((Opens.map f).obj U))
        (T'.res ((Opens.map f).map i) (θ.family e a)) m := by
  refine (exchangeApp_tmul θ M (selfNhds U) (T.res i (e a)) m).trans ?_
  rw [θ.app_res]
  rfl

lemma exchangeApp_scatter {U : Opens Y} (i : U ⟶ W)
    (c : ι →₀ M.obj (op ((Opens.map f).obj U))) :
    exchangeApp θ M U (T.scatter e ((PresheafOfModules.pushforward φ).obj M) i c) =
      T'.scatter (θ.family e) M ((Opens.map f).map i) c := by
  induction c using Finsupp.induction_linear with
  | zero =>
    refine Eq.trans ?_ (map_zero (T'.scatter (θ.family e) M ((Opens.map f).map i))).symm
    exact map_zero ((exchangeApp θ M U).toAddMonoidHom.comp
      (T.scatter e ((PresheafOfModules.pushforward φ).obj M) i))
  | add c d hc hd =>
    exact (map_add ((exchangeApp θ M U).toAddMonoidHom.comp
      (T.scatter e ((PresheafOfModules.pushforward φ).obj M) i)) c d).trans
      ((congrArg₂ (· + ·) hc hd).trans
        (map_add (T'.scatter (θ.family e) M ((Opens.map f).map i)) c d).symm)
  | single a m =>
    exact (congrArg (exchangeApp θ M U)
      (T.scatter_single e ((PresheafOfModules.pushforward φ).obj M) i a m)).trans
      ((exchangeApp_selfTmul θ M i a m).trans
        (T'.scatter_single (θ.family e) M ((Opens.map f).map i) a m).symm)

/-- The projection formula on sections over an open inside `W`. -/
theorem IsFreeBelow.bijective_exchangeApp (he : T.IsFreeBelow e)
    (he' : T'.IsFreeBelow (θ.family e)) {U : Opens Y} (i : U ⟶ W) :
    Function.Bijective (exchangeApp θ M U) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := (he.bijective_scatter ((PresheafOfModules.pushforward φ).obj M) i).2 x
    obtain ⟨d, rfl⟩ := (he.bijective_scatter ((PresheafOfModules.pushforward φ).obj M) i).2 y
    exact congrArg _ ((he'.bijective_scatter M ((Opens.map f).map i)).1
      ((exchangeApp_scatter θ M i c).symm.trans (h.trans (exchangeApp_scatter θ M i d))))
  · obtain ⟨c, hc⟩ := (he'.bijective_scatter M ((Opens.map f).map i)).2 y
    exact ⟨_, (exchangeApp_scatter θ M i c).trans hc⟩

end Exchange

/-- A map of sheaves of modules bijective on all small enough opens is an isomorphism. -/
theorem isIso_of_bijective_below {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {M N : SheafOfModules.{u} S} (a : M ⟶ N)
    (h : ∀ y : Y, ∃ W : Opens Y, y ∈ W ∧
      ∀ (U : Opens Y), (U ⟶ W) → Function.Bijective (a.val.app (op U))) : IsIso a := by
  let J := Opens.grothendieckTopology Y
  have hinj : Presheaf.IsLocallyInjective J ((SheafOfModules.toSheaf S).map a).hom := by
    refine ⟨fun {U} x y hxy p hp => ?_⟩
    obtain ⟨W, hpW, hW⟩ := h p
    refine ⟨U.unop ⊓ W, Opens.infLELeft _ _, ?_, ⟨hp, hpW⟩⟩
    refine (hW _ (Opens.infLERight _ _)).1 ?_
    exact (PresheafOfModules.naturality_apply a.val (Opens.infLELeft U.unop W).op x).trans
      ((congrArg _ hxy).trans
        (PresheafOfModules.naturality_apply a.val (Opens.infLELeft U.unop W).op y).symm)
  have hsurj : Presheaf.IsLocallySurjective J ((SheafOfModules.toSheaf S).map a).hom := by
    refine ⟨fun {U} s p hp => ?_⟩
    obtain ⟨W, hpW, hW⟩ := h p
    exact ⟨U ⊓ W, Opens.infLELeft _ _, (hW _ (Opens.infLERight _ _)).2 _, ⟨hp, hpW⟩⟩
  have : IsIso ((SheafOfModules.toSheaf S).map a) :=
    (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨hinj, hsurj⟩
  exact isIso_of_reflects_iso a (SheafOfModules.toSheaf S)

section SheafExchange

variable {X : TopCat.{u}} {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
  {S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {R' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {φ : R ⟶ (Opens.map f).op ⋙ R'}
  {ψ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj S'}
  {w : f ≫ 𝟙 Y = 𝟙 X ≫ f} {T : RelativeBimodule (𝟙 Y) S.obj R}
  {T' : RelativeBimodule (𝟙 X) S'.obj R'} (θ : SquareHom φ ψ.hom w T T')
  {e : ι → T.carrier.obj (op W)} {M : PresheafOfModules.{u} R'}

/-- The projection formula for sheaves, on sections over an open inside `W`: it needs neither
quasi-coherence nor acyclicity. -/
theorem IsFreeBelow.bijective_sheafExchange (he : T.IsFreeBelow e)
    (he' : T'.IsFreeBelow (θ.family e)) (hM : TopCat.Presheaf.IsSheaf M.presheaf)
    (hW : ∀ U : Opens Y, U ≤ W → IsCompact (U : Set Y))
    (hW' : ∀ U : Opens X, U ≤ (Opens.map f).obj W → IsCompact (U : Set X))
    {U : Opens Y} (i : U ⟶ W) :
    Function.Bijective (((sheafExchange θ).app M).val.app (op U)) := by
  have h1 := he.bijective_sheafify (M := (PresheafOfModules.pushforward φ).obj M)
    (TopCat.Sheaf.pushforward_sheaf_of_sheaf f hM) (hW U i.le) i
  have h2 := he'.bijective_sheafify hM (hW' _ ((Opens.map f).map i).le)
    ((Opens.map f).map i)
  have h3 := he.bijective_exchangeApp θ M he' i
  have key : ∀ x : T.TensorObj ((PresheafOfModules.pushforward φ).obj M) U,
      ((sheafExchange θ).app M).val.app (op U)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          (T.tensor.obj ((PresheafOfModules.pushforward φ).obj M)).presheaf).app (op U) x) =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          (T'.tensor.obj M).presheaf).app (op ((Opens.map f).obj U)) (exchangeApp θ M U x) :=
    fun x => by
      let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)
      let Z := (SheafOfModules.pushforward ψ).obj
        ((PresheafOfModules.sheafification (𝟙 S'.obj)).obj (T'.tensor.obj M))
      have h := (adj.homEquiv_unit _ _ _).symm.trans
        ((adj.homEquiv _ Z).apply_symm_apply
          ((exchange θ).app M ≫ pushforwardUnit (ψ := ψ) (T' := T') M))
      exact congr(($h).app (op U) x)
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := h1.2 a
    obtain ⟨y, rfl⟩ := h1.2 b
    exact congrArg _ (h3.1 (h2.1 ((key x).symm.trans (h.trans (key y)))))
  · obtain ⟨y, hy⟩ := h2.2 b
    obtain ⟨x, hx⟩ := h3.2 y
    exact ⟨_, (key x).trans ((congrArg _ hx).trans hy)⟩

/-- The projection formula for sheaves is an isomorphism if the space is covered by opens below
which the bimodules are free from the right on corresponding families and all opens are
quasi-compact. -/
theorem isIso_sheafExchange_of_isFreeBelow (hM : TopCat.Presheaf.IsSheaf M.presheaf)
    (hcover : ∀ y : Y, ∃ (W : Opens Y) (ι : Type u) (e : ι → T.carrier.obj (op W)), y ∈ W ∧
      T.IsFreeBelow e ∧ T'.IsFreeBelow (θ.family e) ∧
      (∀ U : Opens Y, U ≤ W → IsCompact (U : Set Y)) ∧
      ∀ U : Opens X, U ≤ (Opens.map f).obj W → IsCompact (U : Set X)) :
    IsIso ((sheafExchange θ).app M) :=
  isIso_of_bijective_below _ fun y => by
    obtain ⟨W, ι, e, hy, he, he', hW, hW'⟩ := hcover y
    exact ⟨W, hy, fun U i => he.bijective_sheafExchange θ he' hM hW hW' i⟩

end SheafExchange

end ClassicalLanglands.RelativeBimodule
