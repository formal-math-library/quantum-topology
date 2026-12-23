import Canon.AlgebraicGeometry.EtaleCohomology.Constructible
import Canon.AlgebraicGeometry.EtaleCohomology.Cycle.Sanity
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.GroupTheory.FiniteAbelian.Basic

universe u w v₁ u₁

open CategoryTheory Limits Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency.types false

namespace AddCommGroup.ConstructibleSanity

/-- An element of the prime-to-`p` part killed by `p` is zero (Bézout). -/
theorem eq_zero_of_mem_primeToPart {p : ℕ} {M : Type*} [AddCommGroup M] {x : M}
    (hx : x ∈ primeToPart p M) (hp : p • x = 0) : x = 0 := by
  obtain ⟨m, -, hmp, hmx⟩ := hx
  have h := Nat.gcd_eq_gcd_ab m p
  rw [Nat.Coprime.gcd_eq_one hmp, Nat.cast_one] at h
  calc x = (1 : ℤ) • x := (one_smul ℤ x).symm
    _ = ((m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p) • x := by rw [h]
    _ = Nat.gcdA m p • ((m : ℤ) • x) + Nat.gcdB m p • ((p : ℤ) • x) := by
        rw [add_smul, mul_comm (m : ℤ), mul_smul, mul_comm (p : ℤ), mul_smul]
    _ = 0 := by rw [natCast_zsmul, natCast_zsmul, hmx, hp, smul_zero, smul_zero, add_zero]

/-- Characterisation: for `p = 1` the prime-to-`p` part is the torsion subgroup. -/
theorem primeToPart_one (M : Type*) [AddCommGroup M] : primeToPart 1 M = torsion M := by
  ext x
  rw [mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨fun ⟨m, hm, _, hx⟩ => ⟨m, hm, hx⟩, fun ⟨m, hm, hx⟩ => ⟨m, hm, Nat.coprime_one_right m, hx⟩⟩

/-- `(ℤ/2)(non-2) = 0`. -/
theorem primeToPart_two_zmodTwo : primeToPart 2 (ZMod 2) = ⊥ :=
  eq_bot_iff.2 fun x hx => eq_zero_of_mem_primeToPart hx (by
    rw [nsmul_eq_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul])

/-- `(ℤ/3)(non-2) = ℤ/3`. -/
theorem primeToPart_two_zmodThree : primeToPart 2 (ZMod 3) = ⊤ :=
  eq_top_iff.2 fun x _ => ⟨3, by norm_num, by norm_num, by
    rw [nsmul_eq_mul, Nat.cast_ofNat, show (3 : ZMod 3) = 0 from rfl, zero_mul]⟩

end AddCommGroup.ConstructibleSanity

namespace CategoryTheory.Sheaf.ConstructibleSanity

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}]

omit [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- `(n • 𝟙 F)` acts on sections as `n •`. -/
theorem nsmul_id_app (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) (U : Cᵒᵖ) (x : F.obj.obj U) :
    ((sheafToPresheaf J _).map (n • 𝟙 F)).app U x = n • x := by
  rw [Functor.map_nsmul]
  simp

/-- Degenerate case: a sheaf killed by a prime `p` has zero prime-to-`p` part. -/
theorem isZero_primeToPart_of_isTorsionBy (p : ℕ) (F : Sheaf J AddCommGrpCat.{w})
    (hF : F.IsTorsionBy p) : IsZero (F.primeToPart p) :=
  (presheafToSheaf J _).map_isZero <| Functor.isZero _ fun U =>
    @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => by
      have h (c : AddCommGroup.primeToPart p (F.obj.obj U)) : c = 0 := by
        refine Subtype.ext (AddCommGroup.ConstructibleSanity.eq_zero_of_mem_primeToPart c.2 ?_)
        rw [← nsmul_id_app F p U c.1]
        change ((sheafToPresheaf J _).map (p • 𝟙 F)).app U c.1 = 0
        rw [hF, Functor.map_zero]
        rfl
      rw [h a, h b]⟩

omit [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The sections of `P(non-p)` over `U` are the prime-to-`p` part of `P(U)`. -/
theorem primeToPartPresheaf_obj (p : ℕ) (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (U : Cᵒᵖ) :
    (primeToPartPresheaf p P).obj U = AddCommGrpCat.of (AddCommGroup.primeToPart p (P.obj U)) :=
  rfl

omit [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- Characterisation: the inclusion `P(non-p) ⟶ P` is a monomorphism of presheaves. -/
theorem mono_primeToPartPresheaf_ι (p : ℕ) (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    Mono (primeToPartPresheaf.ι p P) := by
  have (U : Cᵒᵖ) : Mono ((primeToPartPresheaf.ι p P).app U) :=
    (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
  exact NatTrans.mono_of_mono_app _

omit [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- If every section of `P` is killed by one `m > 0` prime to `p`, then `P(non-p) ⟶ P`
is an isomorphism. -/
theorem isIso_primeToPartPresheaf_ι (p m : ℕ) (hm : 0 < m) (hmp : m.Coprime p)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (hP : ∀ (U : Cᵒᵖ) (x : P.obj U), m • x = 0) :
    IsIso (primeToPartPresheaf.ι p P) := by
  have (U : Cᵒᵖ) : IsIso ((primeToPartPresheaf.ι p P).app U) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨Subtype.val_injective, fun y => ⟨⟨y, m, hm, hmp, hP U y⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- A sheaf killed by some `m > 0` prime to `p` is its own prime-to-`p` part: the
inclusion `F(non-p) ⟶ F` is an isomorphism. -/
theorem isIso_primeToPart_ι_of_isTorsionBy (p m : ℕ) (hm : 0 < m) (hmp : m.Coprime p)
    (F : Sheaf J AddCommGrpCat.{w}) (hF : F.IsTorsionBy m) :
    IsIso (Sheaf.primeToPart.ι p F) := by
  have := isIso_primeToPartPresheaf_ι p m hm hmp F.obj fun U x => by
    rw [← nsmul_id_app F m U x]
    change ((sheafToPresheaf J _).map (m • 𝟙 F)).app U x = 0
    rw [hF, Functor.map_zero]
    rfl
  have := (presheafToSheaf J AddCommGrpCat.{w}).map_isIso (primeToPartPresheaf.ι p F.obj)
  rw [Sheaf.primeToPart.ι, Adjunction.homEquiv_counit]
  exact IsIso.comp_isIso' this inferInstance

end CategoryTheory.Sheaf.ConstructibleSanity

namespace CategoryTheory.Sheaf.ConstructibleSanity

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]

/-- Characterisation: the inclusion `F(non-p) ⟶ F` is a monomorphism of sheaves. -/
theorem mono_primeToPart_ι (p : ℕ) (F : Sheaf J AddCommGrpCat.{w}) :
    Mono (Sheaf.primeToPart.ι p F) := by
  have := mono_primeToPartPresheaf_ι p F.obj
  rw [Sheaf.primeToPart.ι, Adjunction.homEquiv_counit]
  exact @mono_comp _ _ _ _ _ _ (Functor.map_mono (presheafToSheaf J AddCommGrpCat.{w}) _) _
    inferInstance

end CategoryTheory.Sheaf.ConstructibleSanity

namespace AlgebraicGeometry.Scheme.ConstructibleSanity

variable {X : Scheme.{u}}

/-- A geometric point over a point of a scheme (`Spec κ(y)^alg → Y`). -/
noncomputable def geometricPointAt {Y : Scheme.{u}} (y : Y) : Y.GeometricPoint where
  field := AlgebraicClosure (Y.residueField y)
  hom := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) _)) ≫ Y.fromSpecResidueField y

/-- If `F = A_X` restricts on `U' → U` (surjective, `U` dense in a nonempty `X`) to the
constant sheaf `M`, then `A ≅ M`, by comparing stalks at a geometric point of `U'`. -/
theorem nonempty_iso_of_restrict [Nonempty X] (A M : AddCommGrpCat.{u}) (U : X.Opens)
    (hU : Dense (U : Set X)) (U' : Scheme.{u}) (π : U' ⟶ U.toScheme) [Etale π] [Surjective π]
    (e : (π ≫ U.ι).etaleCompose.op ⋙ ((constantSheaf (smallEtaleTopology X) _).obj A).obj ≅
      ((constantSheaf (smallEtaleTopology U') AddCommGrpCat.{u}).obj M).obj) :
    Nonempty (A ≅ M) := by
  obtain ⟨x, hx⟩ := hU.nonempty
  obtain ⟨u', -⟩ := Surjective.surj (f := π) ⟨x, hx⟩
  let y := geometricPointAt u'
  let e' := (fullyFaithfulSheafToPresheaf _ _).preimageIso
    ((etaleComposeConstantSheafIso (π ≫ U.ι) A).symm ≪≫ e)
  exact ⟨(sheafFiberConstantSheafIso y A).symm ≪≫
    ((pointSmallEtale y.hom).sheafFiber (A := AddCommGrpCat.{u})).mapIso e' ≪≫
      sheafFiberConstantSheafIso y M⟩

/-- The constant sheaf `M` restricted to `⊤ ⊆ X` is the constant sheaf `M`. -/
noncomputable def restrictTopIso (M : AddCommGrpCat.{u}) :
    (𝟙 (⊤ : X.Opens).toScheme ≫ (⊤ : X.Opens).ι).etaleCompose.op ⋙
      ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj M).obj ≅
      ((constantSheaf (smallEtaleTopology (⊤ : X.Opens).toScheme) AddCommGrpCat.{u}).obj M).obj :=
  etaleComposeConstantSheafIso _ M

/-- Sections of a sheaf on `Y_et` over an empty étale `Y`-scheme are zero. -/
theorem isZero_obj_of_isEmpty {Y : Scheme.{u}} (G : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})
    (V : Y.Etale) [IsEmpty V.left] : IsZero (G.obj.obj (op V)) :=
  (Sheaf.isTerminalOfBotCover G V (bot_mem_smallEtaleTopology V)).isZero

/-- Degenerate case: on the empty scheme every sheaf is constructible (`U = ∅` is dense). -/
theorem isConstructibleEtaleCurve_of_isEmpty [IsEmpty X]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) : X.IsConstructibleEtaleCurve F := by
  refine ⟨⊤, fun x => isEmptyElim x, ⟨_, 𝟙 _, inferInstance, inferInstance, inferInstance,
    AddCommGrpCat.of PUnit, inferInstance, ⟨IsZero.iso ?_ ?_⟩⟩, fun x hx => (hx trivial).elim⟩
  · refine Functor.isZero _ fun V => ?_
    have : IsEmpty ((𝟙 _ ≫ (⊤ : X.Opens).ι).etaleCompose.obj V.unop).left :=
      ⟨fun v => isEmptyElim (V.unop.hom v).1⟩
    exact isZero_obj_of_isEmpty F _
  · refine Functor.isZero _ fun V => ?_
    have : IsEmpty V.unop.left := ⟨fun v => isEmptyElim (V.unop.hom v).1⟩
    exact isZero_obj_of_isEmpty _ _

/-- The constant sheaf of a finite abelian group is constructible (any `X`). -/
theorem isConstructibleEtaleCurve_constantSheaf (M : AddCommGrpCat.{u}) [Finite M] :
    X.IsConstructibleEtaleCurve ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj M) :=
  ⟨⊤, by simp, ⟨_, 𝟙 _, inferInstance, inferInstance, inferInstance, M, inferInstance,
    ⟨restrictTopIso M⟩⟩, fun _ hx => (hx trivial).elim⟩

/-- Non-instance: on a nonempty scheme the constant sheaf `ℤ` is not constructible. -/
theorem not_isConstructibleEtaleCurve_constantSheaf_int [Nonempty X] :
    ¬ X.IsConstructibleEtaleCurve ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  rintro ⟨U, hU, ⟨U', π, _, _, _, M, _, ⟨e⟩⟩, -⟩
  obtain ⟨i⟩ := nonempty_iso_of_restrict _ M U hU U' π e
  have : Finite (ULift.{u} ℤ) := Finite.of_equiv M i.addCommGroupIsoToAddEquiv.toEquiv.symm
  exact not_finite (ULift.{u} ℤ)

/-- Characterisation (Milne): a constructible sheaf is `ℤ`-constructible. -/
theorem IsConstructibleEtaleCurve.isZConstructibleEtaleCurve
    {F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}} (hF : X.IsConstructibleEtaleCurve F) :
    X.IsZConstructibleEtaleCurve F := by
  obtain ⟨U, hU, ⟨U', π, h₁, h₂, h₃, M, hM, e⟩, hx⟩ := hF
  exact ⟨U, hU, ⟨U', π, h₁, h₂, h₃, M, inferInstance, e⟩, fun x h => have := hx x h; inferInstance⟩

/-- Degenerate case: on the empty scheme every sheaf is `ℤ`-constructible (`U = ∅` is dense). -/
theorem isZConstructibleEtaleCurve_of_isEmpty [IsEmpty X]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) : X.IsZConstructibleEtaleCurve F :=
  IsConstructibleEtaleCurve.isZConstructibleEtaleCurve (isConstructibleEtaleCurve_of_isEmpty F)

/-- The constant sheaf `ℤ` is `ℤ`-constructible (any `X`). -/
theorem isZConstructibleEtaleCurve_constantSheaf_int :
    X.IsZConstructibleEtaleCurve ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))) :=
  ⟨⊤, by simp, ⟨_, 𝟙 _, inferInstance, inferInstance, inferInstance, _,
    have : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.1 inferInstance
    AddGroup.fg_of_surjective (f := (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).symm.toAddMonoidHom)
      (AddEquiv.surjective _),
    ⟨restrictTopIso _⟩⟩, fun _ hx => (hx trivial).elim⟩

/-- Non-instance: on a nonempty scheme the constant sheaf `(ℤ/2)^ℕ` (infinite, torsion) is not
`ℤ`-constructible. -/
theorem not_isZConstructibleEtaleCurve_constantSheaf_pi [Nonempty X] :
    ¬ X.IsZConstructibleEtaleCurve ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ℕ → ZMod 2)))) := by
  rintro ⟨U, hU, ⟨U', π, _, _, _, M, _, ⟨e⟩⟩, -⟩
  obtain ⟨i⟩ := nonempty_iso_of_restrict _ M U hU U' π e
  have : AddGroup.FG (ℕ → ZMod 2) := AddGroup.fg_of_surjective
    (f := (AddEquiv.ulift.toAddMonoidHom.comp i.inv.hom)) (AddEquiv.ulift.surjective.comp
      (AddEquiv.surjective i.symm.addCommGroupIsoToAddEquiv))
  have : Finite (ℕ → ZMod 2) := AddCommGroup.finite_of_fg_isAddTorsion _ fun g =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, funext fun n => by
      rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul,
        Pi.zero_apply]⟩
  exact not_finite (ℕ → ZMod 2)

/-- Locally constant maps on a noetherian space to a countable type form a countable
set (they are constant on each of the finitely many irreducible components). -/
theorem countable_locallyConstant (T : Type*) [TopologicalSpace T] [NoetherianSpace T]
    (A : Type*) [Countable A] : Countable (LocallyConstant T A) := by
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := T)
  have : Finite (irreducibleComponents T) := hfin.to_subtype
  let pt (Z : irreducibleComponents T) : T := (show IsIrreducible Z.1 from Z.2.prop).nonempty.some
  refine Function.Injective.countable (f := fun f : LocallyConstant T A => fun Z => f (pt Z)) ?_
  intro f g h
  ext v
  obtain ⟨Z, hZ, hv⟩ := Set.mem_sUnion.1 (sUnion_irreducibleComponents (X := T) ▸ Set.mem_univ v)
  have hirr : IsIrreducible Z := hZ.prop
  have hpre := IsIrreducible.isConnected hirr |>.isPreconnected
  have hpt : pt ⟨Z, hZ⟩ ∈ Z := hirr.nonempty.some_mem
  rw [f.apply_eq_of_isPreconnected hpre hv hpt, g.apply_eq_of_isPreconnected hpre hv hpt]
  exact congrFun h ⟨Z, hZ⟩

/-- On a locally noetherian scheme the constant sheaf of a countable group is countable:
sections over a quasi-compact étale `V` are locally constant maps on a noetherian space. -/
theorem isCountableEtale_lcSheaf [IsLocallyNoetherian X] (A : Type u) [AddCommGroup A]
    [Countable A] : X.IsCountableEtale (CycleSanity.lcSheaf A) := fun V hV => by
  have : IsLocallyNoetherian ((Functor.fromPUnit X).obj V.right) :=
    inferInstanceAs (IsLocallyNoetherian X)
  have hln : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  have : IsNoetherian V.left := { toIsLocallyNoetherian := hln, toCompactSpace := hV }
  exact countable_locallyConstant V.left A

/-- The same for the constant sheaf `A` itself. -/
theorem isCountableEtale_constantSheaf [IsLocallyNoetherian X] (A : Type u) [AddCommGroup A]
    [Countable A] : X.IsCountableEtale
      ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj (AddCommGrpCat.of A)) :=
  fun V hV => by
    exact @Countable.of_equiv _ _ (isCountableEtale_lcSheaf A V hV) (((sheafToPresheaf _ _).mapIso
      (CycleSanity.lcSheafIsoConstant A)).app (op V)).addCommGroupIsoToAddEquiv.toEquiv

/-- Non-instance: on a nonempty quasi-compact scheme the constant sheaf of an uncountable group is
not countable (its global sections contain the constants). -/
theorem not_isCountableEtale_lcSheaf [Nonempty X] [CompactSpace X] (A : Type u) [AddCommGroup A]
    [Uncountable A] : ¬ X.IsCountableEtale (CycleSanity.lcSheaf A) := fun h => by
  have hc : Countable (LocallyConstant (Etale.mk (𝟙 X)).left A) :=
    h (Etale.mk (𝟙 X)) (inferInstanceAs (CompactSpace X))
  have : Countable A := @Function.Injective.countable _ _ hc (LocallyConstant.const X)
    fun a b hab => by
      simpa using congrArg (fun f : LocallyConstant X A => f (Classical.arbitrary X)) hab
  exact not_countable this

/-- Degenerate case: the zero section has empty support. -/
theorem etaleSupport_zero (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (V : X.Etale) :
    etaleSupport F (0 : F.obj.obj (op V)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun v hv => hv (𝟙 V) ⟨v, rfl⟩ (map_zero _)

/-- The constant section `1` of the constant sheaf `ℤ/2` is supported everywhere. -/
theorem etaleSupport_lcSheaf_one (V : X.Etale) :
    etaleSupport (CycleSanity.lcSheaf (ULift.{u} (ZMod 2)))
      (show LocallyConstant V.left (ULift.{u} (ZMod 2)) from LocallyConstant.const _ 1) =
      Set.univ := by
  refine Set.eq_univ_of_forall fun v W g ⟨w, _⟩ h => ?_
  have := congrArg (fun t : LocallyConstant W.left (ULift.{u} (ZMod 2)) => (t w).down) h
  have h1 : (1 : ZMod 2) = 0 := this
  exact absurd h1 (by decide)

/-- Over an étale `V` with finitely many points, the section `1` of `ℤ/2` (supported
everywhere) has finite support. -/
theorem hasFiniteSupport_lcSheaf_one (V : X.Etale) [Finite V.left] :
    HasFiniteSupport (CycleSanity.lcSheaf (ULift.{u} (ZMod 2)))
      (show LocallyConstant V.left (ULift.{u} (ZMod 2)) from LocallyConstant.const _ 1) := by
  unfold HasFiniteSupport
  rw [etaleSupport_lcSheaf_one]
  exact Set.finite_univ

/-- Non-instance: over an étale `V` with infinitely many points, the section `1` of `ℤ/2` does not
have finite support. -/
theorem not_hasFiniteSupport_lcSheaf_one (V : X.Etale) [Infinite V.left] :
    ¬ HasFiniteSupport (CycleSanity.lcSheaf (ULift.{u} (ZMod 2)))
      (show LocallyConstant V.left (ULift.{u} (ZMod 2)) from LocallyConstant.const _ 1) := by
  rw [HasFiniteSupport, etaleSupport_lcSheaf_one]
  exact Set.infinite_univ

end AlgebraicGeometry.Scheme.ConstructibleSanity
