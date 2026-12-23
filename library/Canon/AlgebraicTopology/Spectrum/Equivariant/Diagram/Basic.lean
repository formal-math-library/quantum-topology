import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe
import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.AlgebraicTopology.ModelCategory.TopCat.Cofibration

universe v v'

open CategoryTheory ContAction ContAction.Based CoordinateFree Topology OnePoint

open scoped Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

noncomputable section

namespace ComplementaryLemmas

section GFixed
variable {G : Type v} [Group G] [TopologicalSpace G] (𝒱 : Set (GInnerProductSpace.{v, v'} G))

/-- The arrows of `I_G^𝒱` fixed by the conjugation action of `G`: the `G`-linear isometric
isomorphisms (`gFixedArrows_iff`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1. -/
def gFixedArrows : MorphismProperty (GIsoCat 𝒱) := fun _ _ f => ∀ g : G, g • f = f

variable {𝒱}

/-- An arrow of `I_G^𝒱` is fixed by the conjugation action exactly when it commutes with the actions
of `G` on its source and target. -/
theorem gFixedArrows_iff {V W : GIsoCat 𝒱} (f : V ⟶ W) : gFixedArrows 𝒱 f ↔
    GInnerProductSpace.IsEquivariant V.obj W.obj (show V.obj ≃ₗᵢ[ℝ] W.obj from f) := by
  have hV (g h : G) (x : V.obj) : V.obj.act g (V.obj.act h x) = V.obj.act (g * h) x := by
    rw [map_mul]; rfl
  refine ⟨fun h g x => ?_, fun h g => LinearIsometryEquiv.ext fun x => ?_⟩
  · refine (DFunLike.congr_fun (F := V.obj ≃ₗᵢ[ℝ] W.obj) (h g) (V.obj.act g x)).symm.trans ?_
    change W.obj.act g ((show V.obj ≃ₗᵢ[ℝ] W.obj from f) (V.obj.act g⁻¹ (V.obj.act g x))) = _
    rw [hV, inv_mul_cancel, map_one]; rfl
  · change W.obj.act g ((show V.obj ≃ₗᵢ[ℝ] W.obj from f) (V.obj.act g⁻¹ x)) = _
    rw [← h, hV, mul_inv_cancel, map_one]; rfl

instance : (gFixedArrows 𝒱).IsMultiplicative where
  id_mem _ := (gFixedArrows_iff _).2 fun _ _ => rfl
  comp_mem f h hf hh := (gFixedArrows_iff _).2 fun g x =>
    (congrArg _ ((gFixedArrows_iff f).1 hf g x)).trans ((gFixedArrows_iff h).1 hh g _)

variable (𝒱) in
/-- The category `GI^𝒱`: its objects are those of `I_G^𝒱`, its arrows the `G`-linear isometric
isomorphisms.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1. -/
abbrev GFixedIsoCat := WideSubcategory (gFixedArrows 𝒱)

/-- A `G`-linear isometric isomorphism, as an isomorphism of `GI^𝒱`. -/
def GFixedIsoCat.isoMk {V W : GFixedIsoCat 𝒱} (e : V.obj.obj ≃ₗᵢ[ℝ] W.obj.obj)
    (he : GInnerProductSpace.IsEquivariant V.obj.obj W.obj.obj e) : V ≅ W where
  hom := ⟨e, (gFixedArrows_iff _).2 he⟩
  inv := ⟨e.symm, (gFixedArrows_iff _).2 fun g x => e.injective <| by
    change e (e.symm _) = e (V.obj.obj.act g (e.symm x))
    rw [he, e.apply_symm_apply, e.apply_symm_apply]⟩
  hom_inv_id := WideSubcategory.hom_ext _ (LinearIsometryEquiv.ext e.symm_apply_apply)
  inv_hom_id := WideSubcategory.hom_ext _ (LinearIsometryEquiv.ext e.apply_symm_apply)

/-- The isomorphism classes of `GI^𝒱` form a small set: each contains the coordinate space `ℝⁿ` with
an action of `G`. -/
instance : Small.{v} (Skeleton (GFixedIsoCat 𝒱)) := by
  let E (n : ℕ) := EuclideanSpace ℝ (Fin n)
  let T := Σ n : ℕ, G → (E n ≃ₗᵢ[ℝ] E n)
  have hex (V : GFixedIsoCat 𝒱) : ∃ (p : T) (e : V.obj.obj ≃ₗᵢ[ℝ] E p.1),
      ∀ g x, e (V.obj.obj.act g x) = p.2 g (e x) :=
    let b := (stdOrthonormalBasis ℝ V.obj.obj).repr
    ⟨⟨_, fun g => b.symm.trans ((V.obj.obj.act g).trans b)⟩, b, fun g x => by
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]⟩
  choose p hp using hex
  refine small_of_injective (β := T) (f := fun s => p ((fromSkeleton _).obj s)) fun s t h => ?_
  have ht := hp ((fromSkeleton _).obj t)
  rw [← show p ((fromSkeleton _).obj s) = p ((fromSkeleton _).obj t) from h] at ht
  obtain ⟨e, he⟩ := hp ((fromSkeleton _).obj s)
  obtain ⟨f, hf⟩ := ht
  exact skeleton_skeletal _ ⟨(fromSkeleton _).preimageIso (GFixedIsoCat.isoMk (e.trans f.symm)
    fun g x => f.injective <| by
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, he, hf])⟩

variable (𝒱) in
/-- The objects of the skeleton `skI_G^𝒱` of the `G`-category `I_G^𝒱`, one for each class of
`G`-isomorphic objects: those of Mathlib's `Skeleton` of `GI^𝒱`, indexed by a small type.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3. -/
abbrev SkIsoCat : Type v := Shrink.{v} (Skeleton (GFixedIsoCat 𝒱))

/-- An object of the skeleton `skI_G^𝒱`, as an object of `I_G^𝒱`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3. -/
abbrev SkIsoCat.obj (i : SkIsoCat 𝒱) : GIsoCat 𝒱 :=
  ((fromSkeleton _).obj ((equivShrink _).symm i)).obj

end GFixed

end ComplementaryLemmas

section IGSpace
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- `I_GT(X, Y)` topologized as a subspace of `∏_V F(X V, Y V)`, for functors into `T_G`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
instance NatTrans.instTopologicalSpaceArrows {C : Type*} [Category C] (X Y : C ⥤ Arrows G) :
    TopologicalSpace (X ⟶ Y) :=
  .induced (fun α V => α.app V) inferInstance

/-- The based `G`-space `(X, x₀)` of a continuous action `a` by maps fixing `x₀`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6 (Chapter II, §4).
Catalogue: ht-def-represented-orthogonal-g-spectrum-shift-desuspension-and-eva. -/
def ContAction.Based.ofAct (X : Type v) [TopologicalSpace X] (x₀ : X) (a : G → X → X)
    (ha : Continuous fun p : G × X => a p.1 p.2) (one : ∀ x, a 1 x = x)
    (mul : ∀ g h x, a (g * h) x = a g (a h x)) (base : ∀ g, a g x₀ = x₀) : Based G :=
  Under.mk (Y := ⟨⟨TopCat.of X,
      { toFun g := TopCat.ofHom ⟨a g, ha.comp (continuous_const.prodMk continuous_id)⟩
        map_one' := TopCat.ext one
        map_mul' g h := TopCat.ext (mul g h) }⟩, (Action.isContinuous_def _).2 ha⟩)
    (ObjectProperty.homMk ⟨TopCat.ofHom (ContinuousMap.const _ x₀),
      fun g => TopCat.ext fun _ => (base g).symm⟩)

variable (G) in
/-- An `I_G`-space: a continuous `G`-functor `X : I_G → T_G`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
abbrev IGSpace (𝒱 : Set (GInnerProductSpace.{v, v'} G)) : Type _ :=
  ContinuousGFunctor G (GIsoCat 𝒱) (Arrows G)

variable {𝒱 𝒱'' : Set (GInnerProductSpace.{v, v'} G)}

/-- `I_GT`: `I_G`-spaces and all natural transformations (`GI T`: the `NaturalGMap`s).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
instance IGSpace.instCategory : Category (IGSpace G 𝒱) :=
  inferInstanceAs
    (Category (InducedCategory (GIsoCat 𝒱 ⥤ Arrows G) ContinuousGFunctor.toFunctor))

/-- The topology of `I_GT(X, Y)`, that of the underlying natural transformations.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
instance IGSpace.instTopologicalSpaceHom (X Y : IGSpace G 𝒱) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f => InducedCategory.Hom.hom f) inferInstance

/-- A based `G`-map fixes the basepoint: `g x₀ = x₀`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-i-g-space. -/
theorem ContAction.Based.act_pt_eq (X : Based G) (g : G) : act X g (pt X) = pt X :=
  (ConcreteCategory.congr_hom (X.hom.hom.comm g) PUnit.unit).symm

/-- `1 x = x` in a based `G`-space.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-i-g-space. -/
theorem ContAction.Based.act_one_apply (X : Based G) (x : X.right.obj.V) : act X 1 x = x := by
  simp only [act, Action.ρ_one, TopCat.hom_id, ContinuousMap.id_apply]

/-- `(g h) x = g (h x)` in a based `G`-space.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-i-g-space. -/
theorem ContAction.Based.act_mul_apply (X : Based G) (g h : G) (x : X.right.obj.V) :
    act X (g * h) x = act X g (act X h x) := by
  simp only [act, map_mul, End.mul_def, TopCat.hom_comp, ContinuousMap.comp_apply]

/-- The conjugation action on `T_G` is compatible with composition: `g(f ≫ h) = gf ≫ gh`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-i-g-space. -/
theorem ContAction.Based.Arrows.smul_comp {X Y Z : Arrows G} (g : G) (f : X ⟶ Y) (h : Y ⟶ Z) :
    g • (f ≫ h) = (g • f) ≫ (g • h) :=
  Arrows.hom_ext fun x => by
    change act Z.obj g (h.1 (f.1 (act X.obj g⁻¹ x))) =
      act Z.obj g (h.1 (act Y.obj g⁻¹ (act Y.obj g (f.1 (act X.obj g⁻¹ x)))))
    rw [← act_mul_apply, inv_mul_cancel, act_one_apply]

/-- `h ↦ g h` is continuous on `T_G(A, B)` (compact-open topology).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-i-g-space. -/
theorem ContAction.Based.Arrows.continuous_const_smul (X Y : Arrows G) (g : G) :
    Continuous fun h : X ⟶ Y => g • h :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp _).comp
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val)) _

/-- The conjugation action `(g α)_V = g α_V` on `I_GT(X, Y)` (natural since `X`, `Y` are
`G`-functors); its fixed points are the natural `G`-maps, `GI T(X, Y) = I_GT(X, Y)^G`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
instance IGSpace.instMulActionHom (X Y : IGSpace G 𝒱) : MulAction G (X ⟶ Y) where
  smul g α := InducedCategory.homMk
    { app V := g • α.hom.app V
      naturality V W f := by
        rw [← smul_inv_smul g f, X.map_smul, Y.map_smul, ← Arrows.smul_comp,
          ← Arrows.smul_comp]
        exact congrArg (g • ·) (α.hom.naturality (g⁻¹ • f)) }
  one_smul α := InducedCategory.Hom.ext (NatTrans.ext (funext fun V => one_smul G (α.hom.app V)))
  mul_smul g h α :=
    InducedCategory.Hom.ext (NatTrans.ext (funext fun V => mul_smul g h (α.hom.app V)))

/-- Each `α ↦ g α` is continuous on `I_GT(X, Y)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
instance IGSpace.instContinuousConstSMulHom (X Y : IGSpace G 𝒱) :
    ContinuousConstSMul G (X ⟶ Y) where
  continuous_const_smul g := continuous_induced_rng.2 (continuous_induced_rng.2
    (continuous_pi fun V => (Arrows.continuous_const_smul _ _ g).comp
      ((continuous_apply V).comp (continuous_induced_dom.comp continuous_induced_dom))))

/-- `∗ ⊔ Σ_V X(V)` over the objects `V` of the skeleton `skI_G^𝒱`, before the basepoints are
identified.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
abbrev IGSpace.WedgeSum (X : IGSpace G 𝒱) : Type v :=
  PUnit.{v + 1} ⊕ Σ i : ComplementaryLemmas.SkIsoCat 𝒱, (X.obj i.obj).obj.right.obj.V

/-- A point of the wedge `∗ ⊔ Σ_V X(V)` is at the base: the added point or a basepoint.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
def IGSpace.IsWedgeBase (X : IGSpace G 𝒱) : X.WedgeSum → Prop :=
  Sum.elim (fun _ => True) fun p => p.2 = pt _

/-- `SX = ⋁_V X(V)`, the wedge over the objects `V` of the skeleton `skI_G^𝒱`, `G` acting on each
`X(V)`: the quotient of `∗ ⊔ Σ_V X(V)` identifying the added point with all basepoints. There is one
summand for each class of `G`-isomorphic objects; objects between which there are only isometries
that do not commute with `G`, such as the trivial line and the sign line, have different summands.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
def IGSpace.underlyingSpace [LocallyCompactSpace G] (X : IGSpace G 𝒱) : Based G :=
  ofAct (Quot fun p q : X.WedgeSum => X.IsWedgeBase p ∧ X.IsWedgeBase q)
    (Quot.mk _ (.inl PUnit.unit))
    (fun g => Quot.map (Sum.map id (Sigma.map id fun _ => act _ g)) fun p q h => by
      rcases p with _ | ⟨i, x⟩ <;> rcases q with _ | ⟨j, y⟩ <;>
        exact ⟨by first | trivial | exact (congrArg _ h.1).trans (act_pt_eq _ g),
          by first | trivial | exact (congrArg _ h.2).trans (act_pt_eq _ g)⟩)
    (by
      have hs : Continuous fun p :
          G × (Σ i : ComplementaryLemmas.SkIsoCat 𝒱, (X.obj i.obj).obj.right.obj.V) =>
          (⟨p.2.1, act _ p.1 p.2.2⟩ :
            Σ i : ComplementaryLemmas.SkIsoCat 𝒱, (X.obj i.obj).obj.right.obj.V) :=
        (continuous_sigma (f := fun q :
            Σ i : ComplementaryLemmas.SkIsoCat 𝒱, (X.obj i.obj).obj.right.obj.V × G =>
          (⟨q.1, act _ q.2.2 q.2.1⟩ :
            Σ i : ComplementaryLemmas.SkIsoCat 𝒱, (X.obj i.obj).obj.right.obj.V)) fun i =>
            continuous_sigmaMk.comp (((X.obj i.obj).obj.right.property.1).comp
              continuous_swap)).comp
          (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
      have h : Continuous fun p : G × X.WedgeSum =>
          (Sum.map id (Sigma.map id fun _ => act _ p.1) p.2 : X.WedgeSum) :=
        ((continuous_snd.sumMap hs).comp Homeomorph.prodSumDistrib.continuous).congr
          (by rintro ⟨g, _ | _⟩ <;> rfl)
      exact isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp h))
    (fun x => by
      rcases x with ⟨_ | ⟨i, x⟩⟩
      · rfl
      · exact congrArg (fun y => (Quot.mk _ (Sum.inr (Sigma.mk i y)) :
            Quot fun p q : X.WedgeSum => X.IsWedgeBase p ∧ X.IsWedgeBase q))
          (act_one_apply _ x))
    (fun g h x => by
      rcases x with ⟨_ | ⟨i, x⟩⟩
      · rfl
      · exact congrArg (fun y => (Quot.mk _ (Sum.inr (Sigma.mk i y)) :
            Quot fun p q : X.WedgeSum => X.IsWedgeBase p ∧ X.IsWedgeBase q))
          (act_mul_apply _ g h x))
    (fun _ => rfl)

/-- `Sα = ⋁_V α_V : SX → SY` (`V` in the skeleton `skI_G^𝒱`) for a natural transformation `α`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
def IGSpace.underlyingSpaceMap [LocallyCompactSpace G] {X Y : IGSpace G 𝒱} (α : X ⟶ Y) :
    (⟨X.underlyingSpace⟩ : Arrows G) ⟶ ⟨Y.underlyingSpace⟩ :=
  ⟨⟨(Quot.map (Sum.map id (Sigma.map id fun i => (α.hom.app i.obj).1))
      (fun p q h => by
        rcases p with _ | ⟨i, x⟩ <;> rcases q with _ | ⟨j, y⟩ <;>
          exact ⟨by first | trivial | exact (congrArg _ h.1).trans (α.hom.app _).2,
            by first | trivial | exact (congrArg _ h.2).trans (α.hom.app _).2⟩) :
        Quot (fun p q : X.WedgeSum => X.IsWedgeBase p ∧ X.IsWedgeBase q) →
          Quot (fun p q : Y.WedgeSum => Y.IsWedgeBase p ∧ Y.IsWedgeBase q)),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.sumMap (continuous_sigma
      (f := fun q : Σ i : ComplementaryLemmas.SkIsoCat 𝒱, (X.obj i.obj).obj.right.obj.V =>
        (⟨q.1, (α.hom.app q.1.obj).1 q.2⟩ :
          Σ i : ComplementaryLemmas.SkIsoCat 𝒱, (Y.obj i.obj).obj.right.obj.V))
      fun i => continuous_sigmaMk.comp (α.hom.app i.obj).1.continuous)))⟩,
    rfl⟩

/-- `S : I_GT → T_G`, `X ↦ ⋁_V X(V)` (`V` in the skeleton `skI_G^𝒱`), on all natural
transformations.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.3.
Catalogue: ht-def-i-g-space. -/
def IGSpace.underlyingSpaceFunctor [LocallyCompactSpace G] : IGSpace G 𝒱 ⥤ Arrows G where
  obj X := ⟨X.underlyingSpace⟩
  map α := IGSpace.underlyingSpaceMap α
  map_id _ := Arrows.hom_ext fun x => by rcases x with ⟨_ | ⟨i, x⟩⟩ <;> rfl
  map_comp _ _ := Arrows.hom_ext fun x => by rcases x with ⟨_ | ⟨i, x⟩⟩ <;> rfl

/-- Hom-spaces of `C × D`: products of hom-spaces.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4.
Catalogue: ht-def-external-smash-product-and-external-function-i-g-space. -/
instance Prod.instTopologicalSpaceHom {C D : Type*} [Category C] [Category D]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)] (X Y : C × D) :
    TopologicalSpace (X ⟶ Y) := inferInstanceAs (TopologicalSpace ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))

/-- The diagonal conjugation action on hom-spaces of `C × D`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4.
Catalogue: ht-def-external-smash-product-and-external-function-i-g-space. -/
instance Prod.instMulActionHom {C D : Type*} [Category C] [Category D]
    [∀ X Y : C, MulAction G (X ⟶ Y)] [∀ X Y : D, MulAction G (X ⟶ Y)] (X Y : C × D) :
    MulAction G (X ⟶ Y) := inferInstanceAs (MulAction G ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))

variable (G) in
/-- An `(I_G^𝒱 × I_G^𝒱'')`-space: a continuous `G`-functor `I_G^𝒱 × I_G^𝒱'' → T_G` (`𝒱'' = 𝒱`
unless given).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4.
Catalogue: ht-def-external-smash-product-and-external-function-i-g-space. -/
abbrev IGBiSpace (𝒱 : Set (GInnerProductSpace.{v, v'} G))
    (𝒱'' : Set (GInnerProductSpace.{v, v'} G) := 𝒱) : Type _ :=
  ContinuousGFunctor G (GIsoCat 𝒱 × GIsoCat 𝒱'') (Arrows G)

/-- `(I_G × I_G)T`: `(I_G × I_G)`-spaces and all natural transformations.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4.
Catalogue: ht-def-external-smash-product-and-external-function-i-g-space. -/
instance IGBiSpace.instCategory : Category (IGBiSpace G 𝒱 𝒱'') :=
  inferInstanceAs (Category
    (InducedCategory (GIsoCat 𝒱 × GIsoCat 𝒱'' ⥤ Arrows G) ContinuousGFunctor.toFunctor))

/-- The topology of `(I_G × I_G)T(Z, Z')`, that of the underlying natural transformations.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4.
Catalogue: ht-def-external-smash-product-and-external-function-i-g-space. -/
instance IGBiSpace.instTopologicalSpaceHom (Z Z' : IGBiSpace G 𝒱 𝒱'') :
    TopologicalSpace (Z ⟶ Z') :=
  .induced (fun f => InducedCategory.Hom.hom f) inferInstance

/-- The external smash product `X □ Y`, `(V, W) ↦ X(V) ∧ Y(W)`: an `(I_G^𝒱 × I_G^𝒱'')`-space with
homeomorphisms `(X □ Y)(V, W) ≅ X(V) ∧ Y(W)` carrying basepoint, action and `(f, f')` to
`x₀ ∧ y₀`, `g x ∧ g y` and `X f ∧ Y f'`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4.
Catalogue: ht-def-external-smash-product-and-external-function-i-g-space. -/
structure IGSpace.ExternalSmash (X : IGSpace G 𝒱) (Y : IGSpace G 𝒱'') where
  toBiSpace : IGBiSpace G 𝒱 𝒱''
  e : ∀ V W, (toBiSpace.obj (V, W)).obj.right.obj.V ≃ₜ
    SmashProduct (pt (X.obj V).obj) (pt (Y.obj W).obj)
  e_pt : ∀ V W, e V W (pt (toBiSpace.obj (V, W)).obj) = SmashProduct.base _ _
  e_act : ∀ V W g x y, e V W (act (toBiSpace.obj (V, W)).obj g ((e V W).symm
    (SmashProduct.mk _ _ x y))) =
      SmashProduct.mk _ _ (act (X.obj V).obj g x) (act (Y.obj W).obj g y)
  e_map : ∀ {V W V' W'} (f : V ⟶ V') (f' : W ⟶ W') x y,
    e V' W' ((toBiSpace.map (f, f')).1 ((e V W).symm (SmashProduct.mk _ _ x y))) =
      SmashProduct.mk _ _ ((X.map f).1 x) ((Y.map f').1 y)

/-- `Z⟨V⟩ : W ↦ Z(V, W)`, the underlying functor.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4.
Catalogue: ht-def-external-smash-product-and-external-function-i-g-space. -/
abbrev IGBiSpace.slice (Z : IGBiSpace G 𝒱 𝒱'') (V : GIsoCat 𝒱) : GIsoCat 𝒱'' ⥤ Arrows G :=
  Functor.prod' ((Functor.const _).obj V) (𝟭 _) ⋙ Z.toFunctor

/-- The external function `I_G^𝒱`-space `F̄(Y, Z)`, `V ↦ I_GT(Y, Z⟨V⟩)`: an `I_G`-space with
homeomorphisms `F̄(Y, Z)(V) ≅ I_GT(Y, Z⟨V⟩)` carrying basepoint, action and `f` to the constant
transformation, componentwise conjugation and postcomposition with `Z(f, 1)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4.
Catalogue: ht-def-external-smash-product-and-external-function-i-g-space. -/
structure IGSpace.ExternalFunction (Y : IGSpace G 𝒱'') (Z : IGBiSpace G 𝒱 𝒱'') where
  toIGSpace : IGSpace G 𝒱
  e : ∀ V, (toIGSpace.obj V).obj.right.obj.V ≃ₜ (Y.toFunctor ⟶ Z.slice V)
  e_pt : ∀ V W, ((e V (pt (toIGSpace.obj V).obj)).app W).1 =
    ContinuousMap.const _ (pt (Z.obj (V, W)).obj)
  e_act : ∀ V g x W, (e V (act (toIGSpace.obj V).obj g x)).app W = g • (e V x).app W
  e_map : ∀ {V V'} (f : V ⟶ V') x W, (e V' ((toIGSpace.map f).1 x)).app W =
    (e V x).app W ≫ (Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W) : _)

end IGSpace

section FSP
variable {G : Type v} [Group G] [TopologicalSpace G] {U : Type v'} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} (𝒲 : 𝒰.CofinalSubcollection.{v, v', v})

/-- An `I_G`-FSP: an `I_G`-space `X`, a unit `G`-map `η : S → X` and a natural product `G`-map
`µ : X V ∧ X W → X (V ⊕ W)` (a map of `X V × X W` killing the wedge), unital (`µ(η ∧ η) = η`,
`µ(−, η₀(0)) = id`), associative, with central unit.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.8.
Catalogue: ht-def-functor-with-smash-product-fsp. -/
structure IGSpace.FSP where
  toIGSpace : IGSpace G 𝒲.carrier
  unit : NaturalGMap (GIsoCat.sphereFunctor 𝒲.carrier) toIGSpace
  mul : ∀ V W, (toIGSpace.obj V).obj.right.obj.V → (toIGSpace.obj W).obj.right.obj.V →
    (toIGSpace.obj (𝒲.sum V W)).obj.right.obj.V
  continuous_mul : ∀ V W, Continuous fun p : _ × _ => mul V W p.1 p.2
  mul_pt_left : ∀ V W y, mul V W (pt (toIGSpace.obj V).obj) y = pt _
  mul_pt_right : ∀ V W x, mul V W x (pt (toIGSpace.obj W).obj) = pt _
  mul_act : ∀ V W g x y, mul V W (act _ g x) (act _ g y) = act _ g (mul V W x y)
  mul_natural : ∀ {V V' W W'} (f : V ⟶ V') (f' : W ⟶ W') x y,
    mul V' W' ((toIGSpace.map f).1 x) ((toIGSpace.map f').1 y) =
      (toIGSpace.map (GIsoCat.tensorEquiv f f' : 𝒲.sum V W ⟶ 𝒲.sum V' W')).1 (mul V W x y)
  unit_mul : ∀ V W (a : V.obj) (b : W.obj), mul V W ((unit.app V).1 (OnePoint.some a))
    ((unit.app W).1 (OnePoint.some b)) =
      (unit.app (𝒲.sum V W)).1 (OnePoint.some (𝒲.inl V W a + 𝒲.inr V W b))
  mul_unit_zero : ∀ V x, (toIGSpace.map (GIsoCat.rightUnitorEquiv V : 𝒲.sum V 𝒲.zero ⟶ V)).1
    (mul V 𝒲.zero x ((unit.app 𝒲.zero).1 (OnePoint.some 0))) = x
  mul_assoc : ∀ V W Z x y z, (toIGSpace.map (GIsoCat.assocIso V W Z).hom).1
    (mul _ Z (mul V W x y) z) = mul V _ x (mul W Z y z)
  unit_central : ∀ V W (a : V.obj) x,
    (toIGSpace.map (GIsoCat.braidingEquiv W V : 𝒲.sum W V ⟶ 𝒲.sum V W)).1
      (mul W V x ((unit.app V).1 (OnePoint.some a))) = mul V W ((unit.app V).1 (OnePoint.some a)) x

/-- An `I_G`-FSP is commutative: `X(τ) ∘ µ = µ ∘ τ` for the symmetry `τ` of `⊕` and of `∧`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.8.
Catalogue: ht-def-functor-with-smash-product-fsp. -/
def IGSpace.FSP.IsCommutative {𝒲 : 𝒰.CofinalSubcollection.{v, v', v}} (X : IGSpace.FSP 𝒲) :
    Prop :=
  ∀ V W x y, (X.toIGSpace.map (GIsoCat.braidingEquiv V W : 𝒲.sum V W ⟶ 𝒲.sum W V)).1
    (X.mul V W x y) = X.mul W V y x

variable {𝒲}

/-- A map of `I_G`-FSPs `X → Y`: a natural transformation `α : X → Y` of the `I_G`-spaces (an arrow
of `I_GT`, not necessarily a `G`-map) with `α ∘ η = η` and `α_{V ⊕ W} ∘ µ = µ ∘ (α_V ∧ α_W)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.8.
Catalogue: ht-def-functor-with-smash-product-fsp. -/
@[ext]
structure IGSpace.FSP.Hom (X Y : IGSpace.FSP 𝒲) where
  hom : X.toIGSpace ⟶ Y.toIGSpace
  unit_comp : ∀ V, X.unit.app V ≫ hom.hom.app V = Y.unit.app V
  map_mul : ∀ V W x y, (hom.hom.app (𝒲.sum V W)).1 (X.mul V W x y) =
    Y.mul V W ((hom.hom.app V).1 x) ((hom.hom.app W).1 y)

/-- The category of `I_G`-FSPs and their maps; composition is that of `I_GT`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.8.
Catalogue: ht-def-functor-with-smash-product-fsp. -/
instance IGSpace.FSP.instCategory : Category (IGSpace.FSP 𝒲) where
  Hom := IGSpace.FSP.Hom
  id X := ⟨𝟙 X.toIGSpace, fun V => Category.comp_id (X.unit.app V), fun _ _ _ _ => rfl⟩
  comp f h := ⟨f.hom ≫ h.hom,
    fun V => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h.hom.hom.app V) (f.unit_comp V)).trans (h.unit_comp V)),
    fun V W x y => (congrArg (h.hom.hom.app (𝒲.sum V W)).1 (f.map_mul V W x y)).trans
      (h.map_mul V W _ _)⟩
  id_comp f := IGSpace.FSP.Hom.ext (Category.id_comp f.hom)
  comp_id f := IGSpace.FSP.Hom.ext (Category.comp_id f.hom)
  assoc f h k := IGSpace.FSP.Hom.ext (Category.assoc f.hom h.hom k.hom)

/-- The topology of the hom-spaces of FSPs, that of `I_GT(X, Y)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.8.
Catalogue: ht-def-functor-with-smash-product-fsp. -/
instance IGSpace.FSP.instTopologicalSpaceHom (X Y : IGSpace.FSP 𝒲) : TopologicalSpace (X ⟶ Y) :=
  .induced (fun f => IGSpace.FSP.Hom.hom f) inferInstance

/-- The conjugation action `(g α)_V = g α_V` on maps of FSPs (it preserves `α ∘ η = η` and
`α ∘ µ = µ ∘ (α ∧ α)` since `η` and `µ` are `G`-maps); its fixed points are the maps of the
`G`-fixed category of FSPs and `G`-maps.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.8.
Catalogue: ht-def-functor-with-smash-product-fsp. -/
instance IGSpace.FSP.instMulActionHom (X Y : IGSpace.FSP 𝒲) : MulAction G (X ⟶ Y) where
  smul g f := (⟨g • f.hom,
    fun V => calc X.unit.app V ≫ (g • f.hom.hom.app V)
        = (g • X.unit.app V) ≫ (g • f.hom.hom.app V) := by rw [X.unit.smul_app]
      _ = g • (X.unit.app V ≫ f.hom.hom.app V) := (Arrows.smul_comp _ _ _).symm
      _ = Y.unit.app V := by rw [f.unit_comp, Y.unit.smul_app],
    fun V W x y => by
      change act _ g ((f.hom.hom.app _).1 (act _ g⁻¹ (X.mul V W x y))) =
        Y.mul V W (act _ g ((f.hom.hom.app V).1 (act _ g⁻¹ x)))
          (act _ g ((f.hom.hom.app W).1 (act _ g⁻¹ y)))
      rw [← X.mul_act, f.map_mul, Y.mul_act]⟩ : IGSpace.FSP.Hom X Y)
  one_smul f := IGSpace.FSP.Hom.ext (one_smul G (show IGSpace.FSP.Hom X Y from f).hom)
  mul_smul g h f := IGSpace.FSP.Hom.ext (mul_smul g h (show IGSpace.FSP.Hom X Y from f).hom)

end FSP

section KG
variable {G U : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

/-- The objects of the `G`-category `K_G`, the indexing `G`-spaces `V ⊂ U`. Its arrows
`K_G(V, V') = S^{V'-V}`, their composition, topology and `G`-action are `GSphereIndexCat.Hom`,
`GSphereIndexCat.comp` and the instances that follow.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
structure GSphereIndexCat where
  obj : 𝒰.indexingSet

variable {𝒰}

/-- `K_G(V, V') = S^{V'-V}` (`∞` the basepoint) if `V ⊆ V'`, the point `{∞}` otherwise.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
def GSphereIndexCat.Hom (V W : GSphereIndexCat 𝒰) : Type :=
  {p : OnePoint ↥(W.obj.1 ⊓ V.obj.1ᗮ) // V.obj.1 ≤ W.obj.1 ∨ p = ∞}

/-- Composition in `K_G`: `S^{V₂-V₁} ∧ S^{V₃-V₂} → S^{V₃-V₁}`, `a ∧ b ↦ a + b`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
def GSphereIndexCat.comp {V W Z : GSphereIndexCat 𝒰} : Hom V W → Hom W Z → Hom V Z
  | ⟨Option.some a, hf⟩, ⟨Option.some b, hh⟩ =>
    have h₁ := hf.resolve_right (OnePoint.coe_ne_infty a)
    have h₂ := hh.resolve_right (OnePoint.coe_ne_infty b)
    ⟨OnePoint.some ⟨a + b, add_mem (h₂ a.2.1) b.2.1,
        add_mem a.2.2 (Submodule.orthogonal_le h₁ b.2.2)⟩, Or.inl (h₁.trans h₂)⟩
  | _, _ => ⟨∞, Or.inr rfl⟩

/-- The category `K_G`, identities `0 ∈ S⁰`; `K_G`-spaces are `G`-prespectra on `U`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
instance : Category (GSphereIndexCat 𝒰) where
  Hom := GSphereIndexCat.Hom
  id V := ⟨OnePoint.some 0, Or.inl le_rfl⟩
  comp := GSphereIndexCat.comp
  id_comp := by
    rintro V W ⟨p, hp⟩
    induction p using OnePoint.rec
    · rfl
    · exact Subtype.ext (congrArg OnePoint.some (Subtype.ext (zero_add _)))
  comp_id := by
    rintro V W ⟨p, hp⟩
    induction p using OnePoint.rec
    · rfl
    · exact Subtype.ext (congrArg OnePoint.some (Subtype.ext (add_zero _)))
  assoc := by
    rintro V W Z Y ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩
    induction p using OnePoint.rec <;> induction q using OnePoint.rec <;>
      induction r using OnePoint.rec
    case coe.coe.coe => exact Subtype.ext (congrArg OnePoint.some (Subtype.ext (add_assoc _ _ _)))
    all_goals rfl

/-- The topology of `K_G(V, V')`, that of `S^{V'-V}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
instance (V W : GSphereIndexCat 𝒰) : TopologicalSpace (V ⟶ W) :=
  instTopologicalSpaceSubtype

/-- `g` on `W - V = W ⊓ Vᗮ`, invariant since `V`, `W` are and `g` is isometric.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
def GSphereIndexCat.complAct {V W : GSphereIndexCat 𝒰} (g : G) (u : ↥(W.obj.1 ⊓ V.obj.1ᗮ)) :
    ↥(W.obj.1 ⊓ V.obj.1ᗮ) :=
  ⟨𝒰.act g u, W.obj.2.2 g u u.2.1, (Submodule.mem_orthogonal _ _).2 fun v hv => by
    have h : 𝒰.act g (𝒰.act g⁻¹ v) = v :=
      show (𝒰.act g * 𝒰.act g⁻¹) v = v by rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← h, LinearIsometryEquiv.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 u.2.2 _ (V.obj.2.2 g⁻¹ v hv)⟩

/-- The `G`-action on `K_G(V, W) = S^{W-V}` through that of `U`, fixing `∞`: `K_G` is a
`G`-category.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
instance GSphereIndexCat.instMulActionHom (V W : GSphereIndexCat 𝒰) : MulAction G (V ⟶ W) where
  smul g p := (⟨OnePoint.map (complAct g) (show Hom V W from p).1,
    (show Hom V W from p).2.imp id fun h => by rw [h]; rfl⟩ : Hom V W)
  one_smul := by
    rintro ⟨p, hp⟩
    induction p using OnePoint.rec
    · rfl
    · exact Subtype.ext (congrArg OnePoint.some (Subtype.ext
        (show 𝒰.act 1 _ = _ by rw [map_one]; rfl)))
  mul_smul g h := by
    rintro ⟨p, hp⟩
    induction p using OnePoint.rec
    · rfl
    · exact Subtype.ext (congrArg OnePoint.some (Subtype.ext
        (show 𝒰.act (g * h) _ = 𝒰.act g (𝒰.act h _) by rw [map_mul]; rfl)))

/-- Each `p ↦ g p` is continuous on `K_G(V, W)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
instance GSphereIndexCat.instContinuousConstSMulHom (V W : GSphereIndexCat 𝒰) :
    ContinuousConstSMul G (V ⟶ W) where
  continuous_const_smul g := by
    have := W.obj.2.1
    have h := OnePoint.continuous_map_uncurry_of_norm_eq
      (fun (_ : Unit) (u : ↥(W.obj.1 ⊓ V.obj.1ᗮ)) => complAct g u)
      (continuous_induced_rng.2 ((𝒰.act g).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))
      fun _ u => (𝒰.act g).norm_map u
    exact continuous_induced_rng.2 ((h.comp (Continuous.prodMk (f := fun _ => ())
      continuous_const continuous_id)).comp continuous_subtype_val)

/-- `V ↦ V` as a member of `V(U)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
abbrev GSphereIndexCat.toGThomCatObj (V : GSphereIndexCat 𝒰) : GThomCat 𝒰.repsCofinal.carrier :=
  ⟨𝒰.subRep V.obj.1 V.obj.2, V.obj.1, V.obj.2, LinearIsometryEquiv.refl ℝ _, fun _ _ => rfl⟩

/-- The inclusion `ι : K_G → J_G` (`J_G` over `V(U)`): `V ↦ V`, `(V ⊆ W, a) ↦ (V ↪ W, a)`,
`∞ ↦ ∞`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-def-g-prespectrum-as-a-diagram-space. -/
def GSphereIndexCat.toGThomCat : GSphereIndexCat 𝒰 ⥤ GThomCat 𝒰.repsCofinal.carrier where
  obj := toGThomCatObj
  map {V W} p := match (show Hom V W from p) with
    | ⟨Option.some a, h⟩ =>
      have := V.obj.2.1
      OnePoint.some ⟨(LinearMap.toContinuousLinearMap
          (Submodule.inclusion (h.resolve_right (OnePoint.coe_ne_infty a))), ⟨a, a.2.1⟩),
        fun _ => rfl, fun v => (Submodule.mem_orthogonal _ _).1 a.2.2 _ v.2⟩
    | _ => ∞
  map_id V := congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl)
    rfl))
  map_comp := by
    rintro V W Z ⟨p, hp⟩ ⟨q, hq⟩
    induction p using OnePoint.rec <;> induction q using OnePoint.rec
    case coe.coe => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext fun _ => rfl) rfl))
    all_goals rfl

end KG

section Spectra
variable {G : Type} [Group G] [TopologicalSpace G]

namespace OrthogonalGSpectrum

/-- The tensor `X ∧ A`, `(X ∧ A)(V) = X(V) ∧ A`: a spectrum with levelwise homeomorphisms to
`X n ∧ A` carrying basepoint, `O(n)`, `G` (diagonally) and `σ` to those of `X n` (and `A`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose.
See more: Schwede, Global homotopy theory, Construction 3.1.19.
Catalogue: ht-def-tensor-and-cotensor-of-orthogonal-g-spectra-over-based-g-spa. -/
structure Tensor (X : OrthogonalGSpectrum.{0} G) (A : Based G) where
  obj : OrthogonalGSpectrum.{0} G
  e : ∀ n, obj.obj.V.X n ≃ₜ SmashProduct (X.obj.V.base n) (pt A)
  e_base : ∀ n, e n (obj.obj.V.base n) = SmashProduct.base _ _
  e_act : ∀ n B x a, e n (obj.obj.V.act n B ((e n).symm (SmashProduct.mk _ _ x a))) =
    SmashProduct.mk _ _ (X.obj.V.act n B x) a
  e_ext : ∀ n g x a, e n ((obj.obj.ρ g).f n ((e n).symm (SmashProduct.mk _ _ x a))) =
    SmashProduct.mk _ _ ((X.obj.ρ g).f n x) (act A g a)
  e_σ : ∀ n m k h x a v, e k (obj.obj.V.σ n m k h ((e n).symm (SmashProduct.mk _ _ x a)) v) =
    SmashProduct.mk _ _ (X.obj.V.σ n m k h x v) a

/-- The cotensor `F(A, X)`, `F(A, X)(V) = F(A, X(V))`: a spectrum with levelwise homeomorphisms to
the based maps `A → X n` carrying `O(n)`, `G` (by conjugation) and `σ` to pointwise ones.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose.
See more: Schwede, Global homotopy theory, Construction 3.1.19.
Catalogue: ht-def-tensor-and-cotensor-of-orthogonal-g-spectra-over-based-g-spa. -/
structure Cotensor (A : Based G) (X : OrthogonalGSpectrum.{0} G) where
  obj : OrthogonalGSpectrum.{0} G
  e : ∀ n, obj.obj.V.X n ≃ₜ {f : C(A.right.obj.V, X.obj.V.X n) // f (pt A) = X.obj.V.base n}
  e_base : ∀ n, (e n (obj.obj.V.base n)).1 = ContinuousMap.const _ (X.obj.V.base n)
  e_act : ∀ n B y a, (e n (obj.obj.V.act n B y)).1 a = X.obj.V.act n B ((e n y).1 a)
  e_ext : ∀ n g y a, (e n ((obj.obj.ρ g).f n y)).1 a = (X.obj.ρ g).f n ((e n y).1 (act A g⁻¹ a))
  e_σ : ∀ n m k h y v a, (e k (obj.obj.V.σ n m k h y v)).1 a = X.obj.V.σ n m k h ((e n y).1 a) v

/-- `Ev_V X = X(V)`: level `n` with the diagonal action `g x = ρ(g)(g x)`, `ρ : G →* O(n)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6 (Chapter II, §4).
Catalogue: ht-def-represented-orthogonal-g-spectrum-shift-desuspension-and-eva. -/
def evaluation {n : ℕ} (ρ : G →* O(n)) (hρ : Continuous ρ) :
    OrthogonalGSpectrum.{0} G ⥤ Based G where
  obj X := ofAct (X.obj.V.X n) (X.obj.V.base n) (X.diagonalAct ρ)
    ((X.obj.V.continuous_act n).comp ((hρ.comp continuous_fst).prodMk (X.property n)))
    (fun x => by simp only [diagonalAct, map_one]; exact X.obj.V.act_one n x)
    (fun g h x => by
      simp only [diagonalAct, map_mul, X.obj.V.act_mul]
      rw [(X.obj.ρ g).f_act]; rfl)
    (fun g => by simp only [diagonalAct, (X.obj.ρ g).f_base, X.obj.V.act_base])
  map {X Y} φ := Under.homMk (ObjectProperty.homMk
    ⟨TopCat.ofHom ⟨φ.hom.hom.f n, φ.hom.hom.continuous_f n⟩, fun g => TopCat.ext fun x => by
      change φ.hom.hom.f n (X.diagonalAct ρ g x) = Y.diagonalAct ρ g (φ.hom.hom.f n x)
      simp only [diagonalAct, φ.hom.hom.f_act]
      exact congrArg _ (congrArg (fun ψ : X.obj.V ⟶ Y.obj.V => ψ.f n x) (φ.hom.comm g))⟩)
    (by ext; exact φ.hom.hom.f_base n)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- A nondegenerately based orthogonal `G`-spectrum: every `G`-space `X(V)`, i.e. `Ev_ρ X` for
every continuous `ρ : G →* O(n)`, is nondegenerately based: its basepoint inclusion `∗ → X(V)` is
a `G`-h-cofibration (`Action.IsHCofibration`, the `G`-homotopy extension property).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1.
Catalogue: ht-def-nondegenerately-based-spectrum. -/
def IsNondegeneratelyBased (X : OrthogonalGSpectrum.{0} G) : Prop :=
  ∀ (n : ℕ) (ρ : G →* O(n)) (hρ : Continuous ρ),
    Action.IsHCofibration ((evaluation ρ hρ).obj X).hom.hom

/-- The shift desuspension `F_V : T_G → I_GS`, the left adjoint of `Ev_V` (`F_V A = V* ∧ A`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6 (Chapter II, §4).
Catalogue: ht-def-represented-orthogonal-g-spectrum-shift-desuspension-and-eva. -/
def shiftDesuspension {n : ℕ} (ρ : G →* O(n)) (hρ : Continuous ρ)
    [(evaluation ρ hρ).IsRightAdjoint] : Based G ⥤ OrthogonalGSpectrum.{0} G :=
  (evaluation ρ hρ).leftAdjoint

/-- The represented spectrum `V* = F_V S⁰`, `S⁰ = ∗₊` with trivial action (`V*(W) ≅ J_G(V, W)`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.6 (Chapter II, §4).
Catalogue: ht-def-represented-orthogonal-g-spectrum-shift-desuspension-and-eva. -/
def represented {n : ℕ} (ρ : G →* O(n)) (hρ : Continuous ρ) [(evaluation ρ hρ).IsRightAdjoint] :
    OrthogonalGSpectrum.{0} G :=
  (shiftDesuspension ρ hρ).obj (addBasepoint.obj (point G))

/-- The trivial representation `0` (of dimension `0`) is continuous.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Notations 4.7 (Chapter II, §4).
Catalogue: ht-not-suspension-orthogonal-g-spectrum-zeroth-space-functor-and-ca. -/
theorem continuous_one_zero : Continuous (1 : G →* O(0)) := continuous_of_const fun _ _ => rfl

/-- The zeroth space functor `Ω^∞ = Ev_0`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Notations 4.7 (Chapter II, §4).
Catalogue: ht-not-suspension-orthogonal-g-spectrum-zeroth-space-functor-and-ca. -/
abbrev zerothSpace : OrthogonalGSpectrum.{0} G ⥤ Based G := evaluation 1 continuous_one_zero

/-- The suspension spectrum functor `Σ^∞ = F_0`; `Σ^∞_V = F_V`, `Ω^∞_V = Ev_V`, `S^{-V} = V*`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Notations 4.7 (Chapter II, §4).
Catalogue: ht-not-suspension-orthogonal-g-spectrum-zeroth-space-functor-and-ca. -/
abbrev suspensionSpectrum [(evaluation (1 : G →* O(0)) continuous_one_zero).IsRightAdjoint] :
    Based G ⥤ OrthogonalGSpectrum.{0} G := shiftDesuspension 1 continuous_one_zero

variable (G) in
/-- Continuous representations `ρ : G →* O(n)`, the objects of `I_G` (and of its `G`-fixed
category `GI_G`) of dimension `n`, in coordinates.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose.
Catalogue: ht-con-the-contravariant-functor-d-of-represented-orthogonal-g-spec. -/
structure OrthRep (n : ℕ) where
  ρ : G →* O(n)
  continuous : Continuous ρ

/-- Arrows `ρ → ρ'` of `GI_G`: the `G`-fixed isometries, i.e. the `A ∈ O(n)` intertwining,
`A ρ(g) = ρ'(g) A` (the arrows of `I_G` are all isometries, `G` acting by conjugation).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose.
Catalogue: ht-con-the-contravariant-functor-d-of-represented-orthogonal-g-spec. -/
instance (n : ℕ) : Category (OrthRep G n) where
  Hom ρ ρ' := {A : O(n) // ∀ g, A * ρ.ρ g = ρ'.ρ g * A}
  id ρ := ⟨1, fun g => by rw [one_mul, mul_one]⟩
  comp f h := ⟨h.1 * f.1, fun g => by rw [mul_assoc, f.2, ← mul_assoc, h.2, mul_assoc]⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm

/-- `ρ ↦ Ev_ρ`, an intertwiner `A` acting on `X n` by `X(A)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose.
Catalogue: ht-con-the-contravariant-functor-d-of-represented-orthogonal-g-spec. -/
def evaluationFunctor (n : ℕ) : OrthRep G n ⥤ (OrthogonalGSpectrum.{0} G ⥤ Based G) where
  obj ρ := evaluation ρ.ρ ρ.continuous
  map {ρ ρ'} A :=
    { app X := Under.homMk (ObjectProperty.homMk ⟨TopCat.ofHom ⟨X.obj.V.act n A.1,
          (X.obj.V.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩,
        fun g => TopCat.ext fun x => by
          change X.obj.V.act n A.1 (X.diagonalAct ρ.ρ g x) =
            X.diagonalAct ρ'.ρ g (X.obj.V.act n A.1 x)
          have h := (X.obj.ρ g).f_act n A.1 x
          simp only [diagonalAct, h, ← X.obj.V.act_mul, A.2 g]⟩)
        (by ext; exact X.obj.V.act_base n _)
      naturality _ _ φ := by ext x; exact (φ.hom.hom.f_act n _ x).symm }
  map_id ρ := by ext X x; exact X.obj.V.act_one n x
  map_comp _ _ := by ext X x; exact X.obj.V.act_mul n _ _ x

/-- `D : GI_G^op → I_GS` on dimension `n` (not on all of `J_G`), `ρ ↦ ρ* = F_ρ S⁰`, `D(A)` the mate
of `Ev_A : Ev_ρ → Ev_ρ'`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose.
Catalogue: ht-con-the-contravariant-functor-d-of-represented-orthogonal-g-spec. -/
def representedFunctor (n : ℕ) [∀ ρ : OrthRep G n, (evaluation ρ.ρ ρ.continuous).IsRightAdjoint] :
    (OrthRep G n)ᵒᵖ ⥤ OrthogonalGSpectrum.{0} G where
  obj ρ := represented ρ.unop.ρ ρ.unop.continuous
  map {ρ ρ'} A := ((conjugateEquiv
    (Adjunction.ofIsRightAdjoint (evaluation ρ'.unop.ρ ρ'.unop.continuous))
    (Adjunction.ofIsRightAdjoint (evaluation ρ.unop.ρ ρ.unop.continuous))).symm
      ((evaluationFunctor n).map A.unop)).app _
  map_id _ := by
    simp only [unop_id]; erw [(evaluationFunctor n).map_id, conjugateEquiv_symm_id]; rfl
  map_comp _ _ := by
    simp only [unop_comp]; erw [(evaluationFunctor n).map_comp, ← conjugateEquiv_symm_comp]; rfl

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

/-- The forgetful functor `U : GI S → GP` to `G`-prespectra on `U`, with `U X (V) = X(V)`: for
frames `b_V` of the indexing spaces (`ρ_V` the action in `b_V`), `(U X)_V ≅ X n` with the diagonal
action, and `σ_{V,W}(x, a) = X(C)(σ(x, a))` in coordinates `b_V`, `c` (a frame of `W - V`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.7.
Catalogue: ht-def-forgetful-functor-from-orthogonal-g-spectra-to-g-prespectra. -/
structure PrespectrumForget where
  functor : OrthogonalGSpectrum.{0} G ⥤ GPrespectrum.{0, 0, 0} 𝒰
  b : ∀ V : 𝒰.indexingSet, OrthonormalBasis (Fin (Module.finrank ℝ V.1)) ℝ V.1
  ρ : ∀ V : 𝒰.indexingSet, G →* O(Module.finrank ℝ V.1)
  ρ_spec : ∀ V g (y : Fin _ → ℝ), ∑ i, ((ρ V g : Matrix (Fin _) (Fin _) ℝ) *ᵥ y) i • (b V i : U) =
    𝒰.act g (∑ i, y i • (b V i : U))
  level : ∀ X V, (functor.obj X).space V ≃ₜ X.obj.V.X (Module.finrank ℝ V.1)
  level_base : ∀ X V, level X V ((functor.obj X).base V) = X.obj.V.base _
  level_act : ∀ X V g x,
    level X V ((functor.obj X).act V g x) = X.diagonalAct (ρ V) g (level X V x)
  level_map : ∀ {X Y} (φ : X ⟶ Y) V x,
    level Y V ((functor.map φ).toHom.map V x) = φ.hom.hom.f _ (level X V x)
  level_structureMap : ∀ X (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) (m : ℕ)
    (hm : Module.finrank ℝ V.1 + m = Module.finrank ℝ W.1)
    (c : OrthonormalBasis (Fin m) ℝ ↥(W.1 ⊓ V.1ᗮ)) (C : O(Module.finrank ℝ W.1)),
    (∀ y z, ∑ i, ((C : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Fin.append y z ∘ Fin.cast hm.symm)) i •
      (b W i : U) = ∑ i, y i • (b V i : U) + ∑ j, z j • (c j : U)) → ∀ x a,
    level X W ((functor.obj X).structureMap V W h (x, OnePoint.some a)) = X.obj.V.act _ C
      (X.obj.V.σ _ m _ hm (level X V x) (OnePoint.some fun j => inner ℝ (c j : U) (a : U)))

/-- The prolongation `P : GP → GI S`, the left adjoint of `U` (`PX = D ∘ ι ⊗_{K_G} X`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10.
Catalogue: ht-con-prolongation-functor. -/
def PrespectrumForget.prolongation {𝒰 : GUniverse G U} (F : PrespectrumForget 𝒰)
    [F.functor.IsRightAdjoint] : GPrespectrum.{0, 0, 0} 𝒰 ⥤ OrthogonalGSpectrum.{0} G :=
  F.functor.leftAdjoint

end OrthogonalGSpectrum

namespace GPrespectrum
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The indexing space `0 ⊂ U`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-the-underlying-g-space-functor-s-on-prespectra. -/
def zeroIndex (𝒰 : GUniverse G U) : 𝒰.indexingSet :=
  ⟨⊥, inferInstance, fun g v hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]⟩

/-- The wedge relation on `Σ_V X(V)`: all basepoints are identified.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-the-underlying-g-space-functor-s-on-prespectra. -/
def WedgeRel (X : Prespectrum.{0, 0} 𝒰.indexingSet) (p q : Σ V, X.space V) : Prop :=
  p.2 = X.base p.1 ∧ q.2 = X.base q.1

/-- `SX = ⋁_V X(V)`, the coproduct in `T_G` of the spaces of `X`, `G` acting on each.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-the-underlying-g-space-functor-s-on-prespectra. -/
def underlyingSpace [LocallyCompactSpace G] (X : GPrespectrum.{0, 0, 0} 𝒰) : Based G :=
  ofAct (Quot (WedgeRel X.toPrespectrum)) (Quot.mk _ ⟨zeroIndex 𝒰, X.base _⟩)
    (fun g => Quot.map (Sigma.map id fun V => X.act V g) fun p q h =>
      ⟨(congrArg _ h.1).trans (X.act_base _ g), (congrArg _ h.2).trans (X.act_base _ g)⟩)
    (by
      have h : Continuous fun p : G × (Σ V, X.space V) =>
          (⟨p.2.1, X.act p.2.1 p.1 p.2.2⟩ : Σ V, X.space V) :=
        (continuous_sigma (f := fun q : Σ V, X.space V × G =>
          (⟨q.1, X.act q.1 q.2.2 q.2.1⟩ : Σ V, X.space V)) fun V =>
            continuous_sigmaMk.comp ((X.continuous_act V).comp continuous_swap)).comp
          (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
      exact isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp h))
    (fun x => by
      rcases x with ⟨p⟩
      exact congrArg (fun y => Quot.mk (WedgeRel X.toPrespectrum) (⟨p.1, y⟩ : Σ V, X.space V))
        (X.act_one p.1 p.2))
    (fun g h x => by
      rcases x with ⟨p⟩
      exact congrArg (fun y => Quot.mk (WedgeRel X.toPrespectrum) (⟨p.1, y⟩ : Σ V, X.space V))
        (X.act_mul p.1 g h p.2))
    (fun g => congrArg (fun y => Quot.mk (WedgeRel X.toPrespectrum)
      (⟨zeroIndex 𝒰, y⟩ : Σ V, X.space V)) (X.act_base _ g))

/-- `Sf = ⋁_V f_V : SX → SY` for a (nonequivariant) map `f` of `G`-prespectra.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-the-underlying-g-space-functor-s-on-prespectra. -/
def underlyingSpaceMap [LocallyCompactSpace G] {X Y : GPrespectrum.{0, 0, 0} 𝒰}
    (f : X.toPrespectrum ⟶ Y.toPrespectrum) :
    (⟨underlyingSpace X⟩ : Arrows G) ⟶ ⟨underlyingSpace Y⟩ :=
  ⟨⟨(Quot.map (Sigma.map id fun V => f.map V) fun _ _ h =>
      ⟨(congrArg _ h.1).trans (f.map_base _), (congrArg _ h.2).trans (f.map_base _)⟩ :
        Quot (WedgeRel X.toPrespectrum) → Quot (WedgeRel Y.toPrespectrum)),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma
      (f := fun q : Σ V, X.space V => (⟨q.1, f.map q.1 q.2⟩ : Σ V, Y.space V)) fun V =>
        continuous_sigmaMk.comp (f.map V).continuous))⟩,
    congrArg (Quot.mk (WedgeRel Y.toPrespectrum))
      (Sigma.ext rfl (heq_of_eq (f.map_base (zeroIndex 𝒰))))⟩

/-- `S : P_G → T_G`, `X ↦ SX`, on all (nonequivariant) maps of `G`-prespectra.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-the-underlying-g-space-functor-s-on-prespectra. -/
def underlyingSpaceFunctor [LocallyCompactSpace G] :
    InducedCategory (Prespectrum.{0, 0} 𝒰.indexingSet) (GPrespectrum.toPrespectrum (𝒰 := 𝒰)) ⥤
      Arrows G where
  obj X := ⟨underlyingSpace X⟩
  map f := underlyingSpaceMap f.hom
  map_id _ := Arrows.hom_ext fun x => by rcases x with ⟨p⟩; rfl
  map_comp _ _ := Arrows.hom_ext fun x => by rcases x with ⟨p⟩; rfl

end GPrespectrum

end Spectra
