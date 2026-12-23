import Canon.AlgebraicTopology.Spectrum.Equivariant.Localization.Family

universe u

open CategoryTheory Limits HomotopicalAlgebra ContAction

noncomputable section

namespace LocalizationFamilySanity

/-- On `Fin 2` (the arrow `0 ⟶ 1`) every map is a weak equivalence. -/
instance : CategoryWithWeakEquivalences (Fin 2) := ⟨⊤⟩

/-- On `Type` the weak equivalences are the isomorphisms (bijections). -/
instance : CategoryWithWeakEquivalences Type := ⟨MorphismProperty.isomorphisms _⟩

/-- Pointed types: the test category tensored over based `G`-spaces. -/
abbrev PtType := Under (PUnit.{1} : Type)

/-- On pointed types the weak equivalences are the isomorphisms. -/
instance : CategoryWithWeakEquivalences PtType := ⟨MorphismProperty.isomorphisms _⟩

/-- Maps of pointed types are determined by their underlying functions. -/
theorem ptType_hom_ext {X Y : PtType} {f g : X ⟶ Y} (h : ∀ x, f.right x = g.right x) : f = g :=
  Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ h)

/-- A map of pointed types preserves the basepoint. -/
theorem ptType_map_pt {X Y : PtType} (f : X ⟶ Y) : f.right (X.hom PUnit.unit) = Y.hom PUnit.unit :=
  congrArg (fun φ : (PUnit.{1} : Type) ⟶ Y.right => φ PUnit.unit) (Under.w f)

/-- A based `G`-map preserves the basepoint. -/
theorem based_map_pt {G : Type} [Group G] [TopologicalSpace G] {A B : Based G} (k : A ⟶ B) :
    k.right.hom.hom (Based.pt A) = Based.pt B :=
  congrArg (fun φ : point G ⟶ B.right => φ.hom.hom PUnit.unit) (Under.w k)

/-- The empty `G`-space. -/
def emptyGSpace (G : Type) [Group G] [TopologicalSpace G] : ContAction TopCat.{0} G :=
  ⟨Action.trivial G (TopCat.of PEmpty),
    ⟨⟨fun s _ => by convert isOpen_empty; ext ⟨_, x⟩; exact PEmpty.elim x⟩⟩⟩

/-- `E∅ = ∅`: the empty `G`-space is a universal space for the empty family. -/
theorem isUniversalSpace_emptyGSpace (G : Type) [Group G] [TopologicalSpace G]
    [CategoryWithWeakEquivalences TopCat.{0}] [CategoryWithFibrations TopCat.{0}] :
    IsUniversalSpace TopCat.{0} G ∅ (emptyGSpace G) :=
  ⟨fun _ _ _ _ _ => ⟨ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun x => PEmpty.elim x,
      continuous_of_discreteTopology⟩, fun _ => TopCat.ext fun x => PEmpty.elim x⟩,
    ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun x => PEmpty.elim x))⟩,
    fun _ h => h.elim⟩

/-- The cone over the `K`-fixed-point diagram of `X` at a `K`-fixed point `x` (apex a point). -/
def fixedPointCone {G : Type} [Group G] (K : Subgroup G) (X : Action TopCat.{0} G) (x : X.V)
    (hx : ∀ k : K, (X.ρ (k : G)).hom x = x) :
    Cone ((Action.fixedPointDiagram TopCat.{0} K).obj X) where
  pt := TopCat.of PUnit
  π :=
    { app _ := TopCat.ofHom (ContinuousMap.const _ x)
      naturality _ _ k := TopCat.ext fun _ => (hx k).symm }

/-- A point of `X^K` projects to a `K`-fixed point of `X`. -/
theorem fixedPoint_pi_fixed {G : Type} [Group G] (K : Subgroup G) (X : Action TopCat.{0} G)
    (s : (Action.fixedPointsFunctor TopCat.{0} K).obj X) (k : K) :
    (X.ρ (k : G)).hom
        (limit.π ((Action.fixedPointDiagram TopCat.{0} K).obj X) (SingleObj.star K) s) =
      limit.π ((Action.fixedPointDiagram TopCat.{0} K).obj X) (SingleObj.star K) s :=
  ConcreteCategory.congr_hom (limit.w ((Action.fixedPointDiagram TopCat.{0} K).obj X) k) s

/-- `X^K` is nonempty exactly when `X` has a `K`-fixed point. -/
theorem nonempty_fixedPoints_iff {G : Type} [Group G] (K : Subgroup G)
    (X : Action TopCat.{0} G) :
    Nonempty ((Action.fixedPointsFunctor TopCat.{0} K).obj X) ↔
      ∃ x : X.V, ∀ k : K, (X.ρ (k : G)).hom x = x :=
  ⟨fun ⟨s⟩ => ⟨_, fixedPoint_pi_fixed K X s⟩,
    fun ⟨x, hx⟩ => ⟨limit.lift _ (fixedPointCone K X x hx) PUnit.unit⟩⟩

/-- The trivial subgroup, closed in a `T₁` group. -/
def botClosed (G : Type) [Group G] [TopologicalSpace G] [T1Space G] : ClosedSubgroup G :=
  ⟨⊥, show IsClosed ((⊥ : Subgroup G) : Set G) by
    rw [Subgroup.coe_bot]; exact isClosed_singleton⟩

/-- Weak equivalences of spaces the homeomorphisms (a local instance below). -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences TopCat.{0} :=
  ⟨MorphismProperty.isomorphisms _⟩

/-- Every map of spaces a fibration (a local instance below). -/
abbrev topFibrations : CategoryWithFibrations TopCat.{0} := ⟨⊤⟩

/-- A toy class of weak equivalences of orthogonal `K`-spectra depending on the group only: every
map when `K` is trivial, none otherwise (a local instance below). -/
abbrev trivialGroupWeakEquivalences (K : Type) [Group K] [TopologicalSpace K] :
    CategoryWithWeakEquivalences (OrthogonalGSpectrum.{0} K) :=
  ⟨fun _ _ _ => Subsingleton K⟩

attribute [local instance] isoWeakEquivalences topFibrations in
/-- `E(univ) = ∗`: with the homeomorphisms as weak equivalences and every map a fibration, the
point is a universal space for the family of all closed subgroups (a `G`-fixed point lifts along
`p` since `p^G` is a homeomorphism, and `∗^H = ∗`). -/
theorem isUniversalSpace_point_univ (G : Type) [Group G] [TopologicalSpace G] :
    IsUniversalSpace TopCat.{0} G Set.univ (point G) := by
  refine ⟨fun X Y p hp y => ?_, fun H _ => ?_⟩
  · have hT : IsIso ((Action.fixedPointsFunctor TopCat.{0} (⊤ : Subgroup G)).map p.hom) :=
      hp.2 ⟨⊤, isClosed_univ⟩ trivial
    have hy : ∀ k : (⊤ : Subgroup G), (Y.obj.ρ (k : G)).hom (y.hom.hom PUnit.unit) =
        y.hom.hom PUnit.unit := fun k =>
      (ConcreteCategory.congr_hom (y.hom.comm (k : G)) PUnit.unit).symm
    obtain ⟨t, ht⟩ := ((TopCat.isIso_iff_isHomeomorph _).1 hT).surjective
      (limit.lift _ (fixedPointCone _ Y.obj _ hy) PUnit.unit)
    refine ⟨ObjectProperty.homMk ⟨TopCat.ofHom (ContinuousMap.const _
      (limit.π ((Action.fixedPointDiagram TopCat.{0} ⊤).obj X.obj) (SingleObj.star _) t)),
        fun g => TopCat.ext fun _ => (fixedPoint_pi_fixed ⊤ X.obj t ⟨g, trivial⟩).symm⟩, ?_⟩
    refine ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun u => ?_))
    have h1 := ConcreteCategory.congr_hom (limMap_π ((Action.fixedPointDiagram TopCat.{0} ⊤).map
      p.hom) (SingleObj.star _)) t
    have h2 := ConcreteCategory.congr_hom (limit.lift_π (fixedPointCone _ Y.obj _ hy)
      (SingleObj.star _)) PUnit.unit
    exact h1.symm.trans ((congrArg _ ht).trans h2)
  · have hT : IsTerminal ((Action.fixedPointsFunctor TopCat.{0} H.toSubgroup).obj
        (point G).obj) :=
      IsTerminal.ofUniqueHom (fun Z => limit.lift _
        { pt := Z
          π := { app _ := TopCat.ofHom (ContinuousMap.const _ PUnit.unit) } })
        fun _ _ => limit.hom_ext fun _ => TopCat.ext fun _ => rfl
    show IsIso _
    rw [show terminal.from _ = (hT.uniqueUpToIso terminalIsTerminal).hom from
      terminal.hom_ext _ _]
    infer_instance

/-- The height `t` of a point of the unreduced suspension `X × [0, 1] ⊔ {0, 1} / ~` (the pole `b`
at height `0` or `1`). -/
def suspensionHeight (X : TopCat.{0}) : TopCat.unreducedSuspension.obj X → ℝ :=
  Quot.lift (Sum.elim (fun p => (p.2 : ℝ)) fun b => if b then 1 else 0)
    fun _ _ ⟨_, e, ha, hb⟩ => by subst ha hb; cases e <;> simp

/-- The product bifunctor `(E, X) ↦ E × X` on types. -/
def prodBifunctor : Type ⥤ Type ⥤ Type where
  obj E := { obj X := E × X, map f := TypeCat.ofHom (Prod.map id f) }
  map e := { app X := TypeCat.ofHom (Prod.map e id) }

/-- In `Ho(Fin 2)` with `0 ⟶ 1` inverted there is a map `1 ⟶ 0`, though `Fin 2` has none: `[X, Y]`
is a hom-set of the localization, not of the category.
Catalogue: ht-not-notation-x-y-g-for-maps-in-the-stable-homotopy-category. -/
theorem nonempty_hoHom_one_zero : Nonempty (HoHom (1 : Fin 2) 0) :=
  ⟨(Localization.isoOfHom (weakEquivalences (Fin 2)).Q (weakEquivalences (Fin 2))
    (homOfLE (by decide) : (0 : Fin 2) ⟶ 1) trivial).inv⟩

/-- With the isomorphisms as weak equivalences `Ho(Type) ≃ Type`, so `[∗, ∅] = ∅` (the identity of
`Type` factors through the localization): `[X, Y]` runs from `X` to `Y`.
Catalogue: ht-not-notation-x-y-g-for-maps-in-the-stable-homotopy-category. -/
theorem isEmpty_hoHom_pUnit_pEmpty : IsEmpty (HoHom (C := Type) PUnit PEmpty) := by
  refine ⟨fun g => ?_⟩
  have hG : (weakEquivalences Type).IsInvertedBy (𝟭 Type) := fun _ _ f (hf : IsIso f) => hf
  have h := Localization.Construction.fac (𝟭 Type) hG
  exact PEmpty.elim ((eqToHom (Functor.congr_obj h PUnit).symm ≫
    (Localization.Construction.lift (𝟭 Type) hG).map g ≫ eqToHom (Functor.congr_obj h PEmpty))
      PUnit.unit)

/-- For `E = ∅` every map is an `E`-equivalence (`∅ × X = ∅`), here `Bool → ∗`, which is not a
weak equivalence: the `E`-equivalences are not the weak equivalences.
Catalogue: ht-def-f-local-equivalence-bousfield-localization. -/
theorem smashEquivalences_pEmpty :
    smashEquivalences prodBifunctor PEmpty (TypeCat.ofHom fun _ : Bool => PUnit.unit) :=
  (isIso_iff_bijective _).2 ⟨fun a => a.1.elim, fun b => b.1.elim⟩

/-- For `E = ∗` the `E`-equivalences are the weak equivalences: `Bool → ∗` is not one.
Catalogue: ht-def-f-local-equivalence-bousfield-localization. -/
theorem not_smashEquivalences_pUnit :
    ¬ smashEquivalences prodBifunctor PUnit (TypeCat.ofHom fun _ : Bool => PUnit.unit) := by
  intro h
  have := ((isIso_iff_bijective _).1 h).1
    (a₁ := (PUnit.unit, true)) (a₂ := (PUnit.unit, false)) rfl
  exact Bool.noConfusion (congrArg Prod.snd this)

/-- For `E = ∗` the `E`-equivalences are the isomorphisms, so `∅` is `E`-local.
Catalogue: ht-def-local-object-bousfield-localization. -/
theorem isSmashLocal_pUnit_pEmpty : IsSmashLocal prodBifunctor PUnit PEmpty := by
  intro X Y f hf
  have hb := (isIso_iff_bijective _).1 hf
  have : IsIso f := (isIso_iff_bijective f).2
    ⟨fun a b h => congrArg Prod.snd (hb.1 (a₁ := (PUnit.unit, a)) (a₂ := (PUnit.unit, b))
      (congrArg (Prod.mk PUnit.unit) h)),
    fun y => by
      obtain ⟨⟨_, x⟩, hx⟩ := hb.2 (PUnit.unit, y)
      exact ⟨x, congrArg Prod.snd hx⟩⟩
  have hQ : IsIso ((weakEquivalences Type).Q.map f) :=
    Localization.inverts _ (weakEquivalences Type) f this
  exact ⟨fun g₁ g₂ h => (cancel_epi _).1 h,
    fun g => ⟨inv ((weakEquivalences Type).Q.map f) ≫ g, by simp⟩⟩

/-- For `E = ∅` every map is an `E`-equivalence, `∅ ⟶ ∗` among them, and `[∗, ∅] → [∅, ∅]` misses
the identity: `∅` is not `∅`-local.
Catalogue: ht-def-local-object-bousfield-localization. -/
theorem not_isSmashLocal_pEmpty : ¬ IsSmashLocal prodBifunctor PEmpty PEmpty := by
  intro h
  obtain ⟨g, -⟩ := (h (TypeCat.ofHom fun x : PEmpty => x.elim : PEmpty ⟶ PUnit)
    ((isIso_iff_bijective _).2 ⟨fun a => a.1.elim, fun b => b.1.elim⟩)).2 (𝟙 _)
  exact isEmpty_hoHom_pUnit_pEmpty.false g

/-- For `E = ∗`, `𝟙 : ∅ → ∅` is an `E`-localization.
Catalogue: ht-def-bousfield-localization-5. -/
theorem isSmashLocalization_pUnit_id : IsSmashLocalization prodBifunctor PUnit (𝟙 PEmpty) :=
  ⟨(isIso_iff_bijective _).2 ⟨fun a => a.2.elim, fun b => b.2.elim⟩, isSmashLocal_pUnit_pEmpty⟩

/-- For `E = ∅`, `𝟙 : ∅ → ∅` is an `E`-equivalence but not an `E`-localization: its target is
not `E`-local.
Catalogue: ht-def-bousfield-localization-5. -/
theorem not_isSmashLocalization_pEmpty_id : ¬ IsSmashLocalization prodBifunctor PEmpty (𝟙 PEmpty) :=
  fun h => not_isSmashLocal_pEmpty h.2

section Subgroup

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The condition at `K = H` is not vacuous: if no map of spaces is a weak equivalence, not even
the identity of the point is a `G`-equivalence (`H = G`).
Catalogue: ht-def-h-equivalence. -/
theorem not_subgroupEquivalences_id_point :
    letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨⊥⟩
    ¬ subgroupEquivalences (G := G) ⟨⊤, isClosed_univ⟩ (𝟙 (point G)) :=
  fun h => h ⟨⊤, isClosed_univ⟩ trivial

/-- If the weak equivalences of spaces are the homeomorphisms, a `G`-homeomorphism is an
`H`-equivalence for every closed `H`.
Catalogue: ht-def-h-equivalence. -/
theorem subgroupEquivalences_of_iso (H : ClosedSubgroup G) {X Y : ContAction TopCat.{0} G}
    (e : X ≅ Y) :
    letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨MorphismProperty.isomorphisms _⟩
    subgroupEquivalences H e.hom :=
  fun K _ => ((Action.fixedPointsFunctor TopCat.{0} K.toSubgroup).mapIso
    ((ObjectProperty.ι _).mapIso ((res TopCat.{0} ⟨H.toSubgroup.subtype,
      continuous_subtype_val⟩).mapIso e))).isIso_hom

/-- The map `G/e → ∗`. -/
def freeOrbitToPoint (G : Type) [Group G] [TopologicalSpace G] [ContinuousMul G] [T1Space G] :
    orbit G (botClosed G) ⟶ point G :=
  ObjectProperty.homMk ⟨TopCat.ofHom (ContinuousMap.const _ PUnit.unit), fun _ => rfl⟩

/-- Restriction to `H` matters: with weak equivalences of spaces `Nonempty A ↔ Nonempty B`,
`G/e → ∗` is an `e`-equivalence (every fixed-point space of the free orbit under a subgroup of `e`
is nonempty) but not a `G`-equivalence for `G` nontrivial (`(G/e)^G = ∅`, `∗^G = ∗`).
Catalogue: ht-def-h-equivalence. -/
theorem subgroupEquivalences_bot_not_top [ContinuousMul G] [T1Space G] [Nontrivial G] :
    letI : CategoryWithWeakEquivalences TopCat.{0} := ⟨fun A B _ => Nonempty A ↔ Nonempty B⟩
    subgroupEquivalences (botClosed G) (freeOrbitToPoint G) ∧
      ¬ subgroupEquivalences ⟨⊤, isClosed_univ⟩ (freeOrbitToPoint G) := by
  let _ : CategoryWithWeakEquivalences TopCat.{0} := ⟨fun A B _ => Nonempty A ↔ Nonempty B⟩
  refine ⟨fun K _ => ?_, fun h => ?_⟩
  · show Nonempty _ ↔ Nonempty _
    rw [nonempty_fixedPoints_iff, nonempty_fixedPoints_iff]
    refine iff_of_true ⟨(QuotientGroup.mk 1, PUnit.unit), fun k => ?_⟩
      ⟨PUnit.unit, fun _ => rfl⟩
    show (((k : botClosed G) : G) • (QuotientGroup.mk 1 : G ⧸ (⊥ : Subgroup G)), PUnit.unit) = _
    rw [Subgroup.mem_bot.1 (k : botClosed G).2, one_smul]
    rfl
  · obtain ⟨⟨q, u⟩, hq⟩ := (nonempty_fixedPoints_iff _ _).1
      ((h ⟨⊤, isClosed_univ⟩ trivial).2 ((nonempty_fixedPoints_iff _ _).2
        ⟨PUnit.unit, fun _ => rfl⟩))
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have h1 : g • q = q := congrArg Prod.fst (hq ⟨⟨g, trivial⟩, trivial⟩)
    induction q using QuotientGroup.induction_on with | H a => ?_
    change (QuotientGroup.mk (g * a) : G ⧸ (⊥ : Subgroup G)) = QuotientGroup.mk a at h1
    rw [QuotientGroup.eq, Subgroup.mem_bot] at h1
    exact hg (by simpa [mul_assoc] using congrArg (a * · * a⁻¹) h1)

/-- Spectra: if the weak equivalences of orthogonal `H`-spectra are the isomorphisms, an
isomorphism of orthogonal `G`-spectra is an `H`-equivalence (`res^G_H` preserves isomorphisms).
Catalogue: ht-def-h-equivalence. -/
theorem orthogonalGSpectrum_subgroupEquivalences_of_iso (H : ClosedSubgroup G)
    {X Y : OrthogonalGSpectrum.{0} G} (e : X ≅ Y) :
    letI : CategoryWithWeakEquivalences (OrthogonalGSpectrum.{0} H.toSubgroup) :=
      ⟨MorphismProperty.isomorphisms _⟩
    OrthogonalGSpectrum.subgroupEquivalences H e.hom :=
  ((OrthogonalGSpectrum.restrict H.toSubgroup).mapIso e).isIso_hom

attribute [local instance] trivialGroupWeakEquivalences in
/-- Spectra: restriction to `H` matters. With weak equivalences of `K`-spectra every map for `K`
trivial and none otherwise, `𝟙 X` is an `e`-equivalence but not a `G`-equivalence for `G`
nontrivial, so the class is read on `H`-spectra, not on `G`-spectra.
Catalogue: ht-def-h-equivalence. -/
theorem orthogonalGSpectrum_subgroupEquivalences_bot_not_top [T1Space G] [Nontrivial G]
    (X : OrthogonalGSpectrum.{0} G) :
    OrthogonalGSpectrum.subgroupEquivalences (botClosed G) (𝟙 X) ∧
      ¬ OrthogonalGSpectrum.subgroupEquivalences ⟨⊤, isClosed_univ⟩ (𝟙 X) := by
  refine ⟨show Subsingleton (⊥ : Subgroup G) from inferInstance, fun h => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (congrArg Subtype.val ((h : Subsingleton (⊤ : Subgroup G)).elim ⟨g, trivial⟩ 1))

end Subgroup

section Cofiber

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [CategoryWithWeakEquivalences TopCat.{0}] [CategoryWithFibrations TopCat.{0}]

/-- `Ẽ∅` has the two points of `S⁰`: the classes of the two poles. -/
def cofiberEmptyEquiv :
    (familyCofiber ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G)).right.obj.V ≃ Bool where
  toFun := Quot.lift (Sum.elim (fun p => PEmpty.elim p.1) id) fun _ _ ⟨x, _⟩ => PEmpty.elim x
  invFun b := Quot.mk _ (.inr b)
  left_inv := Quot.ind fun a => by
    rcases a with ⟨x, _⟩ | b
    · exact PEmpty.elim x
    · rfl
  right_inv _ := rfl

/-- `Ẽ∅ = S⁰`: it has exactly two points.
Catalogue: ht-con-the-cofibre-of-e-s. -/
theorem card_familyCofiber_empty :
    Nat.card (familyCofiber ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G)).right.obj.V = 2 :=
  (Nat.card_congr cofiberEmptyEquiv).trans (by simp)

/-- `(Ẽ∅)^H = S⁰` for every `H` (no `H` lies in `∅`): `G` fixes every point of `Ẽ∅`.
Catalogue: ht-con-the-cofibre-of-e-s. -/
theorem familyCofiber_empty_act (g : G)
    (x : (familyCofiber ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G)).right.obj.V) :
    Based.act _ g x = x :=
  cofiberEmptyEquiv.injective <| by
    revert x
    refine Quot.ind fun a => ?_
    rcases a with ⟨x, _⟩ | b
    · exact PEmpty.elim x
    · rfl

/-- `η : S⁰ → Ẽ∅` is not the zero map: it sends the non-basepoint off the basepoint.
Catalogue: ht-con-the-cofibre-of-e-s. -/
theorem familyCofiber_unit_ne_zero :
    familyCofiber.unit ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G) ≠
      (Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom (ContinuousMap.const _
        (Based.pt (familyCofiber ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G)))),
          fun _ => rfl⟩) rfl : addBasepoint.obj (point G) ⟶
            familyCofiber ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G)) := by
  intro h
  exact Bool.false_ne_true (congrArg (fun φ : addBasepoint.obj (point G) ⟶ _ =>
    cofiberEmptyEquiv (φ.right.hom.hom (Sum.inl PUnit.unit))) h)

/-- `Ẽ∅`, for the universal space `E∅ = ∅`. -/
abbrev cofiberEmpty : Based G := familyCofiber ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G)

/-- The relation collapsing `X ∨ A = X × {∗} ∪ {∗} × A` to a point. -/
def smashRel (X : PtType) (A : Based G) (p q : X.right × A.right.obj.V) : Prop :=
  (p.1 = X.hom PUnit.unit ∨ p.2 = Based.pt A) ∧ (q.1 = X.hom PUnit.unit ∨ q.2 = Based.pt A)

/-- `X ∧ A`, based at the collapsed point. -/
def toySmashObj (X : PtType) (A : Based G) : PtType :=
  Under.mk (TypeCat.ofHom fun _ : PUnit.{1} =>
    Quot.mk (smashRel X A) (X.hom PUnit.unit, Based.pt A))

/-- `X ∧ k`. -/
def toySmashMapRight (X : PtType) {A B : Based G} (k : A ⟶ B) :
    toySmashObj X A ⟶ toySmashObj X B :=
  Under.homMk (TypeCat.ofHom (Quot.map (Prod.map id fun a => k.right.hom.hom a)
    fun (p q : X.right × A.right.obj.V) (h : smashRel X A p q) => show smashRel X B _ _ from
    ⟨h.1.imp id fun e => (congrArg (fun a => k.right.hom.hom a) e).trans (based_map_pt k),
      h.2.imp id fun e => (congrArg (fun a => k.right.hom.hom a) e).trans (based_map_pt k)⟩))
    (ConcreteCategory.hom_ext _ _ fun _ =>
      congrArg (fun b => Quot.mk _ (X.hom PUnit.unit, b)) (based_map_pt k))

/-- `f ∧ A`. -/
def toySmashMapLeft {X Y : PtType} (f : X ⟶ Y) (A : Based G) :
    toySmashObj X A ⟶ toySmashObj Y A :=
  Under.homMk (TypeCat.ofHom (Quot.map (Prod.map (fun x => f.right x) id)
    fun (p q : X.right × A.right.obj.V) (h : smashRel X A p q) => show smashRel Y A _ _ from
    ⟨h.1.imp (fun e => (congrArg (fun x => f.right x) e).trans (ptType_map_pt f)) id,
      h.2.imp (fun e => (congrArg (fun x => f.right x) e).trans (ptType_map_pt f)) id⟩))
    (ConcreteCategory.hom_ext _ _ fun _ =>
      congrArg (fun x => Quot.mk _ (x, Based.pt A)) (ptType_map_pt f))

variable (G) in
/-- The smash `X ∧ A` of a pointed type with a based `G`-space, functorial in both. -/
def toySmash : PtType ⥤ Based G ⥤ PtType where
  obj X :=
    { obj A := toySmashObj X A
      map k := toySmashMapRight X k
      map_id _ := ptType_hom_ext fun q => Quot.inductionOn q fun _ => rfl
      map_comp _ _ := ptType_hom_ext fun q => Quot.inductionOn q fun _ => rfl }
  map f :=
    { app A := toySmashMapLeft f A
      naturality _ _ _ := ptType_hom_ext fun q => Quot.inductionOn q fun _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => ptType_hom_ext fun q => Quot.inductionOn q fun _ => rfl)
  map_comp _ _ :=
    NatTrans.ext (funext fun _ => ptType_hom_ext fun q => Quot.inductionOn q fun _ => rfl)

omit [LocallyCompactSpace G] [CategoryWithWeakEquivalences TopCat.{0}]
  [CategoryWithFibrations TopCat.{0}] in
/-- Both sides of a collapsed pair lie in `X ∨ S⁰`, which `X ∧ S⁰ → X` sends to the basepoint. -/
theorem toyUnit_collapse (X : PtType) (p : X.right × (addBasepoint.obj (point G)).right.obj.V)
    (hp : p.1 = X.hom PUnit.unit ∨ p.2 = Based.pt (addBasepoint.obj (point G))) :
    Sum.elim (fun _ => p.1) (fun _ => X.hom PUnit.unit) p.2 = X.hom PUnit.unit := by
  rcases p with ⟨x, _ | _⟩
  · rcases hp with hp | hp
    · exact hp
    · cases hp
  · rfl

/-- The unit `ε : X ∧ S⁰ ≅ X`. -/
def toySmashUnit : (toySmash G).flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 PtType :=
  NatIso.ofComponents (fun X =>
    { hom := Under.homMk (TypeCat.ofHom (Quot.lift
          (fun p => Sum.elim (fun _ => p.1) (fun _ => X.hom PUnit.unit) p.2)
          fun a b h => (toyUnit_collapse X a h.1).trans (toyUnit_collapse X b h.2).symm)) rfl
      inv := Under.homMk (TypeCat.ofHom fun x => Quot.mk _ (x, .inl PUnit.unit))
        (ConcreteCategory.hom_ext _ _ fun _ => Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩)
      hom_inv_id := ptType_hom_ext fun q => Quot.inductionOn q fun p => by
        rcases p with ⟨x, _ | _⟩
        · rfl
        · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
      inv_hom_id := ptType_hom_ext fun _ => rfl })
    fun f => ptType_hom_ext fun q => Quot.inductionOn q fun p => by
      rcases p with ⟨x, _ | _⟩
      · rfl
      · exact (ptType_map_pt f).symm

/-- The pointed type `Bool`, based at `false`. -/
def boolPt : PtType := Under.mk (TypeCat.ofHom fun _ : PUnit.{1} => false)

/-- The one-point pointed type. -/
def unitPt : PtType := Under.mk (TypeCat.ofHom fun _ : PUnit.{1} => PUnit.unit)

/-- The map `Bool → ∗`. -/
def boolToUnit : boolPt ⟶ unitPt := Under.homMk (TypeCat.ofHom fun _ => PUnit.unit) rfl

/-- The basepoint of `Ẽ∅` is the pole `true`. -/
theorem cofiberEmptyEquiv_pt :
    cofiberEmptyEquiv (Based.pt (familyCofiber ∅ (emptyGSpace G)
      (isUniversalSpace_emptyGSpace G))) = true := rfl

/-- The test `Bool ∧ Ẽ∅ → Bool`: `true` on `(true, pole 0)`, `false` on `Bool ∨ Ẽ∅`. -/
def boolSmashTest :
    (toySmashObj boolPt (familyCofiber ∅ (emptyGSpace G)
      (isUniversalSpace_emptyGSpace G))).right → Bool :=
  Quot.lift (fun p => p.1 && !cofiberEmptyEquiv p.2) fun a b h => by
    have key : ∀ p : boolPt.right × (cofiberEmpty (G := G)).right.obj.V,
        smashRel boolPt (cofiberEmpty (G := G)) p p → (p.1 && !cofiberEmptyEquiv p.2) = false := by
      rintro ⟨x, s⟩ ⟨hp | hp, -⟩
      · rw [show x = false from hp]; rfl
      · rw [show s = _ from hp, cofiberEmptyEquiv_pt]; exact Bool.and_false x
    exact (key a ⟨h.1, h.1⟩).trans (key b ⟨h.2, h.2⟩).symm

/-- For `F = ∅` (`F'` all subgroups, `Ẽ∅ = S⁰`) the `F'`-equivalences are the `G`-equivalences:
`Bool → ∗` is not one (`Bool ∧ S⁰ ≅ Bool`), though `Bool ∧ E∅₊ = ∗`.
Catalogue: ht-def-f-equivalence-2. -/
theorem not_cofamilyEquivalences_boolToUnit :
    ¬ Based.cofamilyEquivalences ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G) (toySmash G)
      boolToUnit := by
  intro hf
  have : IsIso (((toySmash G).flip.obj _).map boolToUnit) := hf
  have hb := (isIso_iff_bijective ((Under.forget _).map
    (((toySmash G).flip.obj (familyCofiber ∅ (emptyGSpace G)
      (isUniversalSpace_emptyGSpace G))).map boolToUnit))).1 inferInstance
  have h := hb.1 (a₁ := Quot.mk _ (true, Quot.mk _ (.inr false)))
    (a₂ := Quot.mk _ (false, Quot.mk _ (.inr false))) rfl
  exact Bool.false_ne_true (congrArg boolSmashTest h).symm

/-- `X ∧ Ẽ∅ ≅ X`, natural in the pointed type `X`: `(x, pole 0) ↦ x`, `X ∨ Ẽ∅ ↦ ∗`. -/
def cofiberEmptySmashIso : (toySmash G).flip.obj cofiberEmpty ≅ 𝟭 PtType :=
  NatIso.ofComponents (fun X =>
    { hom := Under.homMk (TypeCat.ofHom (Quot.lift
          (fun p => cond (cofiberEmptyEquiv p.2) (X.hom PUnit.unit) p.1) fun a b h => by
            have key : ∀ p : X.right × (cofiberEmpty (G := G)).right.obj.V,
                smashRel X (cofiberEmpty (G := G)) p p →
                  cond (cofiberEmptyEquiv p.2) (X.hom PUnit.unit) p.1 = X.hom PUnit.unit := by
              rintro ⟨x, s⟩ ⟨hp | hp, -⟩
              · rw [show x = _ from hp]; cases cofiberEmptyEquiv s <;> rfl
              · rw [show s = _ from hp]; rfl
            exact (key a ⟨h.1, h.1⟩).trans (key b ⟨h.2, h.2⟩).symm)) rfl
      inv := Under.homMk (TypeCat.ofHom fun x => Quot.mk _ (x, Quot.mk _ (.inr false)))
        (ConcreteCategory.hom_ext _ _ fun _ => Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩)
      hom_inv_id := ptType_hom_ext fun q => Quot.inductionOn q fun ⟨x, s⟩ => by
        obtain ⟨b, rfl⟩ := cofiberEmptyEquiv.symm.surjective s
        cases b
        · rfl
        · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
      inv_hom_id := ptType_hom_ext fun _ => rfl })
    fun f => ptType_hom_ext fun q => Quot.inductionOn q fun ⟨x, s⟩ => by
      obtain ⟨b, rfl⟩ := cofiberEmptyEquiv.symm.surjective s
      cases b
      · rfl
      · exact (ptType_map_pt f).symm

/-- For `F = ∅` (`F'` all closed subgroups) the `F'`-equivalences are exactly the
`G`-equivalences (here the isomorphisms), for every map `f`.
Catalogue: ht-def-f-equivalence-2. -/
theorem cofamilyEquivalences_empty_iff {X Y : PtType} (f : X ⟶ Y) :
    Based.cofamilyEquivalences ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G) (toySmash G)
      f ↔ IsIso f :=
  NatIso.isIso_map_iff cofiberEmptySmashIso f

/-- The test `Bool ∧ Ẽ∅ → Bool`, `(x, pole 0) ↦ x`, `Bool ∨ Ẽ∅ ↦ false`. -/
def boolSmashFst :
    (toySmashObj boolPt (familyCofiber ∅ (emptyGSpace G)
      (isUniversalSpace_emptyGSpace G))).right → Bool :=
  Quot.lift (fun p => cond (cofiberEmptyEquiv p.2) false p.1) fun a b h => by
    have key : ∀ p : boolPt.right × (cofiberEmpty (G := G)).right.obj.V,
        smashRel boolPt (cofiberEmpty (G := G)) p p →
          cond (cofiberEmptyEquiv p.2) false p.1 = false := by
      rintro ⟨x, s⟩ ⟨hp | hp, -⟩
      · rw [show x = false from hp]; cases cofiberEmptyEquiv s <;> rfl
      · rw [show s = _ from hp, cofiberEmptyEquiv_pt]; rfl
    exact (key a ⟨h.1, h.1⟩).trans (key b ⟨h.2, h.2⟩).symm

/-- For `F = ∅` every object is an `F'`-object: `λ : Bool → Bool ∧ S⁰` is an isomorphism (the
projection `E∅₊ ∧ Bool → Bool`, the `F`-object condition, is not).
Catalogue: ht-def-f-object-2. -/
theorem isCofamilyObject_boolPt :
    Based.IsCofamilyObject ∅ (emptyGSpace G) (isUniversalSpace_emptyGSpace G) (toySmash G)
      toySmashUnit boolPt := by
  show IsIso _
  suffices h : Function.Bijective ((Under.forget _).map (toySmashUnit.inv.app boolPt ≫
      ((toySmash G).obj boolPt).map (familyCofiber.unit ∅ (emptyGSpace G)
        (isUniversalSpace_emptyGSpace G)))) by
    have : IsIso ((Under.forget _).map (toySmashUnit.inv.app boolPt ≫
      ((toySmash G).obj boolPt).map (familyCofiber.unit ∅ (emptyGSpace G)
        (isUniversalSpace_emptyGSpace G)))) := (isIso_iff_bijective _).2 h
    exact isIso_of_reflects_iso _ (Under.forget _)
  refine ⟨fun x y h => congrArg boolSmashFst h, fun q => ?_⟩
  · revert q
    refine Quot.ind fun ⟨x, s⟩ => ?_
    obtain ⟨b, rfl⟩ := cofiberEmptyEquiv.symm.surjective s
    cases b
    · exact ⟨x, rfl⟩
    · exact ⟨false, Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩⟩

end Cofiber

section CofiberUniv

attribute [local instance] isoWeakEquivalences topFibrations

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- `Ẽ(univ)`, for the universal space `E(univ) = ∗`: an interval, every point `G`-fixed. -/
abbrev cofiberUniv : Based G := familyCofiber Set.univ (point G) (isUniversalSpace_point_univ G)

/-- The midpoint of `Ẽ(univ) = ∗ × [0, 1] / (ends ~ poles)`. -/
def cofiberUnivMid : (cofiberUniv (G := G)).right.obj.V :=
  Quot.mk _ (.inl (PUnit.unit, ⟨1 / 2, by constructor <;> norm_num⟩))

/-- For `H ∈ F` (here `F = univ`) `(ẼF)^H` is not `S⁰`: `η : S⁰ → Ẽ(univ)` hits only the poles
and misses the midpoint (contrast `Ẽ∅ = S⁰`).
Catalogue: ht-con-the-cofibre-of-e-s. -/
theorem familyCofiber_univ_unit_not_surjective :
    ¬ Function.Surjective
      (familyCofiber.unit Set.univ (point G) (isUniversalSpace_point_univ G)).right.hom.hom := by
  intro hs
  obtain ⟨a, ha⟩ := hs cofiberUnivMid
  have h := congrArg (suspensionHeight (point G).obj.V) ha
  rcases a with _ | _
  · change (if false = true then (1 : ℝ) else 0) = 1 / 2 at h
    norm_num at h
  · change (if true = true then (1 : ℝ) else 0) = 1 / 2 at h
    norm_num at h

/-- The test `Bool ∧ Ẽ(univ) → ℝ`: the height on `{true} × Ẽ(univ)`, `1` on `Bool ∨ Ẽ(univ)`. -/
def boolSmashHeight : (toySmashObj boolPt (cofiberUniv (G := G))).right → ℝ :=
  Quot.lift (fun p => cond p.1 (suspensionHeight (point G).obj.V p.2) 1) fun a b h => by
    have key : ∀ p : boolPt.right × (cofiberUniv (G := G)).right.obj.V,
        smashRel boolPt (cofiberUniv (G := G)) p p →
          cond p.1 (suspensionHeight (point G).obj.V p.2) 1 = 1 := by
      rintro ⟨x, s⟩ ⟨hp | hp, -⟩
      · rw [show x = false from hp]; rfl
      · rw [show s = _ from hp]; cases x <;> rfl
    exact (key a ⟨h.1, h.1⟩).trans (key b ⟨h.2, h.2⟩).symm

/-- For `F = univ` (`F' = ∅`) not every object is an `F'`-object: `λ : Bool → Bool ∧ Ẽ(univ)`
misses `(true, midpoint)`, so it is not an isomorphism.
Catalogue: ht-def-f-object-2. -/
theorem not_isCofamilyObject_boolPt_univ :
    ¬ Based.IsCofamilyObject Set.univ (point G) (isUniversalSpace_point_univ G) (toySmash G)
      toySmashUnit boolPt := by
  intro h
  have : IsIso _ := h
  obtain ⟨b, hb⟩ := ((isIso_iff_bijective ((Under.forget _).map (toySmashUnit.inv.app boolPt ≫
      ((toySmash G).obj boolPt).map (familyCofiber.unit Set.univ (point G)
        (isUniversalSpace_point_univ G))))).1 inferInstance).2
    (Quot.mk _ (true, cofiberUnivMid))
  have h' := congrArg boolSmashHeight hb
  cases b
  · change (1 : ℝ) = 1 / 2 at h'
    norm_num at h'
  · change (if false = true then (1 : ℝ) else 0) = 1 / 2 at h'
    norm_num at h'

end CofiberUniv

section Cofibrations

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [∀ (n : ℕ) (ρ : OrthogonalGSpectrum.OrthRep G n),
    (OrthogonalGSpectrum.evaluation ρ.ρ ρ.continuous).IsRightAdjoint]
  (P : Set (Σ n, OrthogonalGSpectrum.OrthRep G n))

/-- For the family of all closed subgroups the generating `F`-cofibrations are the generating
q-cofibrations `F_V I`.
Catalogue: ht-def-f-cofibration. -/
theorem familyGeneratingCofibrations_univ :
    OrthogonalGSpectrum.familyGeneratingCofibrations P (Set.univ : Set (ClosedSubgroup G)) =
      OrthogonalGSpectrum.generatingOn P (generatingCofibrations G) := by
  show OrthogonalGSpectrum.generatingOn P _ = _
  congr 1
  ext X Y f
  constructor
  · intro hf
    cases hf with | map hf => cases hf with | mk p => exact MorphismProperty.ofHoms.mk (p.1, p.2.1)
  · intro hf
    cases hf with | mk p =>
    exact MorphismProperty.strictMap.map
      (MorphismProperty.ofHoms.mk (f := fun q : ℕ × (Set.univ : Set (ClosedSubgroup G)) =>
        (orbitProd q.2.1.toSubgroup).map (TopCat.diskBoundaryInclusion.{0} q.1))
        ((p.1, ⟨p.2, trivial⟩) : ℕ × (Set.univ : Set (ClosedSubgroup G))))

/-- For `F = ∅` there are no generating `F`-cofibrations.
Catalogue: ht-def-f-cofibration. -/
theorem familyGeneratingCofibrations_empty :
    OrthogonalGSpectrum.familyGeneratingCofibrations P (∅ : Set (ClosedSubgroup G)) = ⊥ := by
  refine le_antisymm (fun X Y f hf => ?_) bot_le
  obtain ⟨c, -, hf⟩ := hf
  cases hf with | map hf => cases hf with | map hf => cases hf with | mk p => exact p.2.2.elim

/-- Identities are `F`-cofibrations (relative cell complexes of length zero), for every `F`.
Catalogue: ht-def-f-cofibration. -/
theorem familyCofibrations_id (F : Set (ClosedSubgroup G)) (X : OrthogonalGSpectrum.{0} G) :
    OrthogonalGSpectrum.familyCofibrations P F (𝟙 X) :=
  MorphismProperty.le_retracts _ (𝟙 X) ⟨Fin 1, inferInstance, inferInstance, inferInstance,
    inferInstance,
      ⟨{ toTransfiniteCompositionOfShape :=
          (MorphismProperty.TransfiniteCompositionOfShape.id ⊤ X).toTransfiniteCompositionOfShape
         attachCells := fun j hj => (hj fun b _ => (Subsingleton.elim b j).le).elim }⟩⟩

/-- The `F`-cofibrations are closed under retracts.
Catalogue: ht-def-f-cofibration. -/
theorem retracts_familyCofibrations (F : Set (ClosedSubgroup G)) :
    (OrthogonalGSpectrum.familyCofibrations P F).retracts =
      OrthogonalGSpectrum.familyCofibrations P F :=
  le_antisymm (fun _ _ _ ⟨_, _, _, r, _, _, _, r', hg⟩ => ⟨_, _, _, r.trans r', hg⟩)
    (MorphismProperty.le_retracts _)

end Cofibrations

end LocalizationFamilySanity

end
