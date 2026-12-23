import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Canon.AlgebraicTopology.EquivariantCohomology.OrbitHomotopyCategory
import Canon.CategoryTheory.Enriched.Basic
import Canon.Topology.Category.GSpace.Basic
import Canon.Lemmas.Topology.CompactlyGeneratedMapping
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.ContinuousMap.Compact

universe u

open CategoryTheory Limits HomotopicalAlgebra unitInterval ContAction

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `g⁻¹ · (g · z) = z` in a based `G`-space. -/
private lemma act_inv_act (Z : Based G) (g : G) (z : Z.right.obj.V) :
    Based.act Z g⁻¹ (Based.act Z g z) = z := by
  change (Z.right.obj.ρ g ≫ Z.right.obj.ρ g⁻¹).hom z = z
  rw [← End.mul_def, ← map_mul, inv_mul_cancel, map_one]
  rfl

/-- The basepoint of a based `G`-space is `G`-fixed. -/
lemma act_pt (X : Based G) (g : G) : Based.act X g (Based.pt X) = Based.pt X :=
  (ConcreteCategory.congr_hom (X.hom.hom.comm g) PUnit.unit).symm

/-- The action of `G` on the carrier of a based `G`-space, as a `MulAction`. -/
abbrev carrierAction (X : Based G) : MulAction G X.right.obj.V where
  smul g x := Based.act X g x
  one_smul x := by
    change (X.right.obj.ρ 1).hom x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    change (X.right.obj.ρ (g * h)).hom x = (X.right.obj.ρ h ≫ X.right.obj.ρ g).hom x
    rw [map_mul, End.mul_def]

/-- The identity arrow of `T_G` is fixed by the conjugation action. -/
lemma arrows_smul_id {X : Based.Arrows G} (g : G) : g • 𝟙 X = 𝟙 X := by
  apply Subtype.ext
  ext x
  change Based.act X.obj g (Based.act X.obj g⁻¹ x) = x
  have := act_inv_act X.obj g⁻¹ x
  rwa [inv_inv] at this

/-- The closed subgroup `G` of `G`. -/
def topClosed : ClosedSubgroup G := ⟨⊤, isClosed_univ⟩

/-- `∂D^0 = S^{-1}` is empty. -/
private lemma isEmpty_diskBoundary_zero : IsEmpty (TopCat.diskBoundary.{u} 0) :=
  ⟨fun p => by
    have q : ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := p
    obtain ⟨⟨x, hx⟩⟩ := q
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at hx
    simp only [Finset.univ_eq_empty, Real.norm_eq_abs, sq_abs, Finset.sum_empty, Real.sqrt_zero,
      zero_ne_one] at hx⟩

/-- An arrow of `T_G` is fixed by the conjugation action iff it commutes with the
actions. -/
lemma arrows_smul_eq_self_iff_apply {X Y : Based.Arrows G} (f : X ⟶ Y) :
    (∀ g : G, g • f = f) ↔
      ∀ (g : G) (x : X.obj.right.obj.V), f.1 (Based.act X.obj g x) = Based.act Y.obj g (f.1 x) := by
  constructor
  · intro h g x
    have := congrArg (fun k : X ⟶ Y => k.1 (Based.act X.obj g x)) (h g)
    change Based.act Y.obj g (f.1 (Based.act X.obj g⁻¹ (Based.act X.obj g x))) = _ at this
    rw [act_inv_act] at this
    exact this.symm
  · intro h g
    apply Subtype.ext
    ext x
    change Based.act Y.obj g (f.1 (Based.act X.obj g⁻¹ x)) = f.1 x
    rw [h]
    have := act_inv_act Y.obj g⁻¹ (f.1 x)
    rwa [inv_inv] at this

/-- In `T_G` an arrow is fixed by the conjugation action iff it is the image of a based `G`-map
under the identity-on-objects functor `GT ⥤ T_G`: `GT = (T_G)^G`.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem arrows_smul_eq_self_iff {X Y : Based.Arrows G} (f : X ⟶ Y) :
    (∀ g : G, g • f = f) ↔ ∃ φ : X.obj ⟶ Y.obj, (Based.Arrows.ofBased G).map φ = f := by
  rw [arrows_smul_eq_self_iff_apply]
  constructor
  · intro h
    refine ⟨Under.homMk (ObjectProperty.homMk
      ⟨TopCat.ofHom (Based.Arrows.Hom.toContinuousMap f), fun g => ?_⟩) ?_, ?_⟩
    · ext x
      exact h g x
    · ext
      exact f.2
    · ext
      rfl
  · rintro ⟨φ, rfl⟩ g x
    exact ConcreteCategory.congr_hom (φ.right.hom.comm g) x

/-- Composition in `T_G` is a `G`-map (the enrichment over `GT`): `g·(f ≫ f') = (g·f) ≫ (g·f')`.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem arrows_smul_comp {X Y Z : Based.Arrows G} (g : G) (f : X ⟶ Y) (f' : Y ⟶ Z) :
    g • (f ≫ f') = (g • f) ≫ (g • f') := by
  apply Subtype.ext
  ext x
  change Based.act Z.obj g (f'.1 (f.1 (Based.act X.obj g⁻¹ x))) = Based.act Z.obj g
    (f'.1 (Based.act Y.obj g⁻¹ (Based.act Y.obj g (f.1 (Based.act X.obj g⁻¹ x)))))
  rw [act_inv_act]

/-- The conjugation action on `T_G(X, Y)` is `ContinuousMap.basedConjAction`, the conjugation action
on based maps `F(X, Y)` of `Canon.CategoryTheory.Enriched.Basic`, for the actions on the carriers.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem arrows_smul_eq_basedConjAction {X Y : Based.Arrows G} (g : G) (f : X ⟶ Y) :
    letI := carrierAction X.obj
    letI := carrierAction Y.obj
    letI : ContinuousConstSMul G X.obj.right.obj.V := ⟨fun g => (Based.act X.obj g).continuous⟩
    letI : ContinuousConstSMul G Y.obj.right.obj.V := ⟨fun g => (Based.act Y.obj g).continuous⟩
    (g • f).1 = ((ContinuousMap.basedConjAction (act_pt X.obj) (act_pt Y.obj)).toSMul.smul g
      (f : ContinuousMap.BasedMap (Based.pt X.obj) (Based.pt Y.obj))).1 :=
  rfl

/-- The identity functor of `T_G` is a continuous `G`-functor.
Catalogue: ht-def-continuous-g-functor. -/
theorem exists_continuousGFunctor_id :
    ∃ F : ContinuousGFunctor G (Based.Arrows G) (Based.Arrows G), F.toFunctor = 𝟭 _ :=
  ⟨{ toFunctor := 𝟭 _, continuous_map := fun _ _ => continuous_id, map_smul := fun _ _ => rfl },
    rfl⟩

omit [TopologicalSpace G] in
/-- A continuous `G`-functor takes `G`-maps (arrows fixed by `G`) to `G`-maps.
Catalogue: ht-def-continuous-g-functor. -/
theorem continuousGFunctor_map_fixed {C D : Type*} [Category C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, MulAction G (X ⟶ Y)] [Category D]
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, MulAction G (X ⟶ Y)]
    (F : ContinuousGFunctor G C D) {X Y : C} (f : X ⟶ Y) (hf : ∀ g : G, g • f = f) (g : G) :
    g • F.toFunctor.map f = F.toFunctor.map f := by
  rw [← F.map_smul, hf]

/-- The components of a natural `G`-map of `G`-functors `T_G → T_G` are equivariant maps.
Catalogue: ht-def-natural-g-map. -/
theorem naturalGMap_app_equivariant {F F' : ContinuousGFunctor G (Based.Arrows G) (Based.Arrows G)}
    (α : NaturalGMap F F') (X : Based.Arrows G) (g : G)
    (x : (F.toFunctor.obj X).obj.right.obj.V) :
    (α.toNatTrans.app X).1 (Based.act (F.toFunctor.obj X).obj g x) =
      Based.act (F'.toFunctor.obj X).obj g ((α.toNatTrans.app X).1 x) :=
  (arrows_smul_eq_self_iff_apply _).1 (fun g => α.smul_app X g) g x

/-- Natural `G`-maps of `G`-functors `T_G → T_G` contain the identities and are closed under
vertical composition (the components stay `G`-fixed).
Catalogue: ht-def-natural-g-map. -/
theorem naturalGMap_id_comp :
    (∀ F : ContinuousGFunctor G (Based.Arrows G) (Based.Arrows G),
      ∃ ι : NaturalGMap F F, ι.toNatTrans = 𝟙 F.toFunctor) ∧
    ∀ {F F' F'' : ContinuousGFunctor G (Based.Arrows G) (Based.Arrows G)} (α : NaturalGMap F F')
      (β : NaturalGMap F' F''),
      ∃ γ : NaturalGMap F F'', γ.toNatTrans = NatTrans.vcomp α.toNatTrans β.toNatTrans :=
  ⟨fun F => ⟨{ toNatTrans := 𝟙 F.toFunctor, smul_app := fun _ g => arrows_smul_id g }, rfl⟩,
    fun α β => ⟨{ toNatTrans := NatTrans.vcomp α.toNatTrans β.toNatTrans
                  smul_app := fun X g => by
                    change g • (α.app X ≫ β.app X) = α.app X ≫ β.app X
                    rw [arrows_smul_comp, α.smul_app, β.smul_app] }, rfl⟩⟩

/-- `Φ(A)(G/G) ≅ A^G`: a point `a` of `A` is the value at `eG` of a point of `Φ(A)(G/G)` iff `a`
is `G`-fixed.
Catalogue: ht-con-fixed-point-diagram-functor-for-g-spaces. -/
theorem fixedPointDiagram_top_iff [ContinuousMul G] (A : Based G) (a : A.right.obj.V) :
    (∃ f : (((Based.fixedPointDiagram G).obj A).obj.obj
        (Opposite.op (topClosed : ClosedSubgroup G))).right,
      f.1 (QuotientGroup.mk 1, PUnit.unit) = a) ↔ ∀ g : G, Based.act A g a = a := by
  constructor
  · rintro ⟨⟨f, φ, rfl⟩, rfl⟩ g
    have h := ConcreteCategory.congr_hom (φ.hom.comm g) (QuotientGroup.mk 1, PUnit.unit)
    have e : (QuotientGroup.mk (g * 1) : G ⧸ (⊤ : Subgroup G)) = QuotientGroup.mk 1 :=
      QuotientGroup.eq.2 (Subgroup.mem_top _)
    change φ.hom.hom.hom ((QuotientGroup.mk (g * 1) : G ⧸ (⊤ : Subgroup G)), PUnit.unit) = _ at h
    rw [e] at h
    exact h.symm
  · intro h
    refine ⟨⟨ContinuousMap.const _ a, ObjectProperty.homMk
      ⟨TopCat.ofHom (ContinuousMap.const _ a), fun g => ?_⟩, rfl⟩, rfl⟩
    ext
    exact (h g).symm

/-- `1 · x = x` in a based `G`-space. -/
lemma act_one (X : Based G) (x : X.right.obj.V) : Based.act X 1 x = x := by
  change (X.right.obj.ρ 1).hom x = x
  rw [map_one]
  rfl

/-- `(g h) · x = g · (h · x)` in a based `G`-space. -/
lemma act_mul (X : Based G) (g h : G) (x : X.right.obj.V) :
    Based.act X (g * h) x = Based.act X g (Based.act X h x) := by
  change (X.right.obj.ρ (g * h)).hom x = (X.right.obj.ρ h ≫ X.right.obj.ρ g).hom x
  rw [map_mul, End.mul_def]

section Orbit

variable [ContinuousMul G]

/-- A `G`-map out of an orbit is determined by its value at `eH`: `φ(aH) = a · φ(eH)`. -/
lemma orbit_hom_apply {H : ClosedSubgroup G} {B : ContAction TopCat.{u} G} (φ : orbit G H ⟶ B)
    (a : G) (u : PUnit.{u + 1}) :
    φ.hom.hom.hom ((QuotientGroup.mk a : G ⧸ H.toSubgroup), u) =
      (B.obj.ρ a).hom (φ.hom.hom.hom ((QuotientGroup.mk 1 : G ⧸ H.toSubgroup), u)) := by
  have h := ConcreteCategory.congr_hom (φ.hom.comm a) ((QuotientGroup.mk 1 : G ⧸ H.toSubgroup), u)
  change φ.hom.hom.hom ((QuotientGroup.mk (a * 1) : G ⧸ H.toSubgroup), u) = _ at h
  rw [mul_one] at h
  exact h

/-- `G/H` is a transitive `G`-space: any two of its points are translates of one another. -/
theorem orbit_transitive (H : ClosedSubgroup G) (p q : (orbit G H).obj.V) :
    ∃ g : G, ((orbit G H).obj.ρ g).hom p = q := by
  obtain ⟨x, u⟩ := p
  obtain ⟨y, v⟩ := q
  induction x using QuotientGroup.induction_on with | H a => ?_
  induction y using QuotientGroup.induction_on with | H b => ?_
  refine ⟨b * a⁻¹, ?_⟩
  change ((QuotientGroup.mk (b * a⁻¹ * a) : G ⧸ H.toSubgroup), u) = (QuotientGroup.mk b, v)
  rw [inv_mul_cancel_right]

/-- The isotropy group of the base coset is `H`: the orbit `G/H` has a point that an element of
`G` fixes exactly when it lies in `H`. With transitivity this determines the `G`-set `G/H`; it
fails for `G/e` when `H` is not trivial, for the orbit of `H` under conjugation, `G/N(H)`, when
`H` is not its own normaliser, and for the trivial action on `G/H` when `H` is not `G`. -/
theorem orbit_exists_isotropy_eq (H : ClosedSubgroup G) :
    ∃ p : (ContAction.orbit G H).obj.V,
      ∀ g : G, ((ContAction.orbit G H).obj.ρ g).hom p = p ↔ g ∈ H.toSubgroup := by
  refine ⟨(QuotientGroup.mk 1, PUnit.unit), fun g => ?_⟩
  change ((QuotientGroup.mk (g * 1) : G ⧸ H.toSubgroup), PUnit.unit) =
    (QuotientGroup.mk 1, PUnit.unit) ↔ _
  rw [Prod.mk.injEq, QuotientGroup.eq, mul_one, mul_one, inv_mem_iff]
  exact and_iff_left rfl

/-- In `(G/H)₊` the element `g` carries the coset `aH` to the coset `(ga)H`: the map of `g` is the
left translation by `g` itself, not by its inverse. -/
theorem act_addBasepoint_orbit_mk (H : ClosedSubgroup G) (g a : G) :
    Based.act (addBasepoint.obj (orbit G H)) g
        (Sum.inl ((QuotientGroup.mk a : G ⧸ H.toSubgroup), PUnit.unit)) =
      Sum.inl (QuotientGroup.mk (g * a), PUnit.unit) :=
  rfl

/-- The inclusion `G/H → G/H₊` as a `G`-map. -/
noncomputable def orbitInl (H : ClosedSubgroup G) :
    orbit G H ⟶ (addBasepoint.obj (orbit G H)).right :=
  ObjectProperty.homMk ⟨TopCat.ofHom ⟨Sum.inl, continuous_inl⟩, fun _ => rfl⟩

/-- `Option (GO(G/K, G/H)) → Φ(G/H₊)(G/K)`, `none ↦ ∗`, `φ ↦ inl ∘ φ`. -/
noncomputable def orbitPlusPoint (H K : ClosedSubgroup G) :
    Option ((show OrbitCat G from K) ⟶ H) →
      (((Based.fixedPointDiagram G).obj (addBasepoint.obj (orbit G H))).obj.obj
        (Opposite.op (show OrbitCat G from K))).right
  | none => ⟨_, Based.orbitPt _ K, rfl⟩
  | some φ => ⟨_, φ.hom ≫ orbitInl H, rfl⟩

/-- `Φ(G/H₊)(G/K) ≅ GO(G/K, G/H)₊` (as sets), so `Φ(G/H₊)` is a represented diagram: a
`G`-map `G/K → G/H₊` is the basepoint or lands in `G/H`.
Catalogue: ht-con-fixed-point-diagram-functor-for-g-spaces. -/
theorem fixedPointDiagram_orbitPlus_equiv (H K : ClosedSubgroup G) :
    Nonempty ((((Based.fixedPointDiagram G).obj (addBasepoint.obj (orbit G H))).obj.obj
      (Opposite.op (show OrbitCat G from K))).right ≃ Option ((show OrbitCat G from K) ⟶ H)) := by
  refine ⟨(Equiv.ofBijective (orbitPlusPoint H K) ⟨?_, ?_⟩).symm⟩
  · rintro (_ | φ) (_ | ψ) h
    · rfl
    · exact absurd (congrArg (fun f => f.1 ((QuotientGroup.mk 1 : G ⧸ K.toSubgroup), PUnit.unit)) h)
        Sum.inr_ne_inl
    · exact absurd (congrArg (fun f => f.1 ((QuotientGroup.mk 1 : G ⧸ K.toSubgroup), PUnit.unit)) h)
        Sum.inl_ne_inr
    · congr 1
      apply InducedCategory.hom_ext; apply ObjectProperty.hom_ext; apply Action.Hom.ext
      ext p
      exact Sum.inl_injective (congrArg (fun f => f.1 p) h)
  · rintro ⟨f, φ, rfl⟩
    have hφ : ∀ (a : G) u, φ.hom.hom.hom ((QuotientGroup.mk a : G ⧸ K.toSubgroup), u) =
        ((addBasepoint.obj (orbit G H)).right.obj.ρ a).hom
          (φ.hom.hom.hom ((QuotientGroup.mk 1 : G ⧸ K.toSubgroup), PUnit.unit)) := fun a u => by
      cases u; exact orbit_hom_apply φ a PUnit.unit
    rcases hp : φ.hom.hom.hom ((QuotientGroup.mk 1 : G ⧸ K.toSubgroup), PUnit.unit) with y | u
    · have hin : ∀ p, φ.hom.hom.hom p = Sum.inl (Sum.elim id (fun _ => y) (φ.hom.hom.hom p)) := by
        rintro ⟨x, u⟩
        induction x using QuotientGroup.induction_on
        rw [hφ, hp]
        rfl
      refine ⟨some (InducedCategory.homMk (ObjectProperty.homMk ⟨TopCat.ofHom
        ((⟨Sum.elim id fun _ => y, continuous_id.sumElim continuous_const⟩ :
          C((orbit G H).obj.V ⊕ PUnit.{u + 1}, (orbit G H).obj.V)).comp φ.hom.hom.hom), ?_⟩)), ?_⟩
      · intro g
        ext p
        have h := ConcreteCategory.congr_hom (φ.hom.comm g) p
        change φ.hom.hom.hom (((orbit G K).obj.ρ g).hom p) =
          ((addBasepoint.obj (orbit G H)).right.obj.ρ g).hom (φ.hom.hom.hom p) at h
        change Sum.elim id (fun _ => y) (φ.hom.hom.hom (((orbit G K).obj.ρ g).hom p)) =
          ((orbit G H).obj.ρ g).hom (Sum.elim id (fun _ => y) (φ.hom.hom.hom p))
        rw [h, hin p]
        rfl
      · exact Subtype.ext (ContinuousMap.ext fun p => (hin p).symm)
    · refine ⟨none, Subtype.ext (ContinuousMap.ext fun ⟨x, u'⟩ => ?_)⟩
      induction x using QuotientGroup.induction_on
      change Sum.inr PUnit.unit = _
      rw [hφ, hp]
      rfl

variable [T1Space G]

/-- `G/e → G`, inverse to `G → G/e`. -/
def freeOrbitLift : G ⧸ (⊥ : Subgroup G) → G :=
  Quotient.lift id fun _ _ h =>
    inv_mul_eq_one.1 (Subgroup.mem_bot.1 (QuotientGroup.leftRel_apply.1 h))

/-- Evaluation at `e`, `Φ(A)(G/e) ≅ A`, a homeomorphism. -/
noncomputable def freeOrbitEvalHomeo (A : Based G) :
    Based.orbitMaps A freeOrbit ≃ₜ A.right.obj.V where
  toFun f := f.1 ((QuotientGroup.mk 1 : G ⧸ (⊥ : Subgroup G)), PUnit.unit)
  invFun a := ⟨⟨fun p => Based.act A (freeOrbitLift p.1) a,
      A.right.property.1.comp (((continuous_id.quotient_lift _).comp
        (continuous_fst.comp continuous_snd)).prodMk continuous_fst |>.comp
          (continuous_const.prodMk continuous_id))⟩,
    ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun p => Based.act A (freeOrbitLift p.1) a,
      A.right.property.1.comp (((continuous_id.quotient_lift _).comp continuous_fst).prodMk
        continuous_const)⟩, fun g => by
      ext ⟨x, u⟩
      induction x using QuotientGroup.induction_on
      exact act_mul A _ _ a⟩, rfl⟩
  left_inv := by
    rintro ⟨f, φ, rfl⟩
    refine Subtype.ext (ContinuousMap.ext fun ⟨x, u⟩ => ?_)
    induction x using QuotientGroup.induction_on
    cases u
    exact (orbit_hom_apply φ _ PUnit.unit).symm
  right_inv a := act_one A a
  continuous_toFun := (continuous_eval_const _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact A.right.property.1.comp (((continuous_id.quotient_lift _).comp
      (continuous_fst.comp continuous_snd)).prodMk continuous_fst)

/-- `Λ ∘ Φ ≅ 𝟭`: `Λ(Φ(A)) = Φ(A)(G/e)` is `A` (evaluation at `e`), naturally, as based
`G`-spaces. -/
theorem fixedPointDiagram_comp_freeOrbitEval :
    Nonempty (Based.fixedPointDiagram G ⋙ Based.freeOrbitEval G ≅ 𝟭 (Based G)) :=
  ⟨NatIso.ofComponents (fun A => Under.isoMk (ObjectProperty.isoMk _ (Action.mkIso
      (TopCat.isoOfHomeo (freeOrbitEvalHomeo A)) fun g => by
        ext ⟨f, φ, rfl⟩
        change φ.hom.hom.hom ((QuotientGroup.mk (1 * g) : G ⧸ (⊥ : Subgroup G)), PUnit.unit) = _
        rw [one_mul]
        exact orbit_hom_apply φ g PUnit.unit)) (by ext; rfl))
    fun ψ => by ext; rfl⟩

omit [T1Space G] in
/-- `Φ(A)(G/H)` is the subspace of the points of `A` fixed by `H`, by evaluation at `eH`. -/
theorem fixedPointDiagram_homeo_fixedPoints (A : Based G) (H : ClosedSubgroup G) :
    ∃ e : (((Based.fixedPointDiagram G).obj A).obj.obj (Opposite.op (show OrbitCat G from H))).right
        ≃ₜ {a : A.right.obj.V // ∀ h ∈ H.toSubgroup, Based.act A h a = a},
      ∀ f, (e f).1 = f.1 ((QuotientGroup.mk 1 : G ⧸ H.toSubgroup), PUnit.unit) := by
  let q : {a : A.right.obj.V // ∀ h ∈ H.toSubgroup, Based.act A h a = a} ×
      (G ⧸ H.toSubgroup) → A.right.obj.V :=
    fun p => Quotient.liftOn' p.2 (fun g => Based.act A g p.1.1) fun g g' h => by
      rw [QuotientGroup.leftRel_apply] at h
      change Based.act A g p.1.1 = Based.act A g' p.1.1
      conv_rhs => rw [← mul_inv_cancel_left g g', act_mul, p.1.2 _ h]
  have hq : Continuous q := by
    let S := {a : A.right.obj.V // ∀ h ∈ H.toSubgroup, Based.act A h a = a}
    have hπ : IsOpenQuotientMap
        (Prod.map id QuotientGroup.mk : S × G → S × (G ⧸ H.toSubgroup)) :=
      IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
    refine hπ.continuous_comp_iff.1 ?_
    have hv : Continuous fun p : S × G => (p.1.1 : A.right.obj.V) :=
      continuous_subtype_val.comp continuous_fst
    exact A.right.property.1.comp (continuous_snd.prodMk hv)
  refine ⟨
    { toFun f := ⟨f.1 ((QuotientGroup.mk 1 : G ⧸ H.toSubgroup), PUnit.unit), fun h hh => ?_⟩
      invFun a := ⟨⟨fun x => q (a, x.1), hq.comp (continuous_const.prodMk continuous_fst)⟩,
        ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun x => q (a, x.1),
          hq.comp (continuous_const.prodMk continuous_fst)⟩, fun g => by
            ext ⟨x, u⟩
            induction x using QuotientGroup.induction_on
            exact act_mul A _ _ a.1⟩, rfl⟩
      left_inv := ?_
      right_inv := fun a => Subtype.ext (act_one A a.1)
      continuous_toFun := ((continuous_eval_const _).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ?_ }, fun f => rfl⟩
  · obtain ⟨f, φ, rfl⟩ := f
    have h' := orbit_hom_apply φ h PUnit.unit
    have e : (QuotientGroup.mk h : G ⧸ H.toSubgroup) = QuotientGroup.mk 1 :=
      QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem hh)
    rw [e] at h'
    exact h'.symm
  · rintro ⟨f, φ, rfl⟩
    refine Subtype.ext (ContinuousMap.ext fun ⟨x, u⟩ => ?_)
    induction x using QuotientGroup.induction_on
    cases u
    exact (orbit_hom_apply φ _ PUnit.unit).symm
  · refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact hq.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- `GO(G/e, G/e)` is `G` with its own topology: `g` is `x ↦ x g`. -/
theorem freeOrbit_end_homeo :
    ∃ e : G ≃ₜ ((freeOrbit : OrbitCat G) ⟶ freeOrbit), ∀ g, e g = orbitRightTranslate g := by
  let val : ((freeOrbit : OrbitCat G) ⟶ freeOrbit) → G := fun φ =>
    freeOrbitLift (φ.hom.hom.hom.hom ((QuotientGroup.mk 1 : G ⧸ (⊥ : Subgroup G)), PUnit.unit)).1
  refine ⟨
    { toFun := orbitRightTranslate
      invFun := val
      left_inv := fun g => one_mul g
      right_inv := fun φ => ?_
      continuous_toFun := continuous_orbitRightTranslate
      continuous_invFun := (continuous_id.quotient_lift _).comp (continuous_fst.comp
        ((continuous_eval_const _).comp continuous_induced_dom)) }, fun _ => rfl⟩
  apply InducedCategory.hom_ext; apply ObjectProperty.hom_ext; apply Action.Hom.ext
  ext ⟨x, u⟩
  induction x using QuotientGroup.induction_on with | H a => ?_
  cases u
  have key : ∀ p : (G ⧸ (⊥ : Subgroup G)) × PUnit.{u + 1},
      (((QuotientGroup.mk (a * freeOrbitLift p.1) : G ⧸ (⊥ : Subgroup G)), PUnit.unit) :
          (G ⧸ (⊥ : Subgroup G)) × PUnit.{u + 1}) =
        ((orbit G freeOrbit).obj.ρ a).hom p := by
    rintro ⟨y, v⟩
    induction y using QuotientGroup.induction_on
    rfl
  exact (key _).trans (orbit_hom_apply φ.hom a PUnit.unit).symm

/-- The topology that the orbit category carries on `GO(G/e, G/e)` makes it `G`. -/
theorem orbitCat_end_homeo :
    ∃ e : @Homeomorph G ((freeOrbit : OrbitCat G) ⟶ freeOrbit) _
        ((OrbitCat G).str.2.1 freeOrbit freeOrbit),
      ∀ g, e g = orbitRightTranslate g :=
  freeOrbit_end_homeo

/-- The set of orbit maps into `G/e`, discrete, with a base point added. -/
def DiscreteMapsPlus (H : OrbitCat G) : Type u :=
  (H ⟶ (freeOrbit : OrbitCat G)) ⊕ PUnit.{u + 1}

instance (H : OrbitCat G) : TopologicalSpace (DiscreteMapsPlus H) := ⊥

instance (H : OrbitCat G) : DiscreteTopology (DiscreteMapsPlus H) := ⟨rfl⟩

/-- An orbit map as a point of `DiscreteMapsPlus`. -/
noncomputable def DiscreteMapsPlus.of {H : OrbitCat G} (χ : H ⟶ (freeOrbit : OrbitCat G)) :
    DiscreteMapsPlus H :=
  Sum.inl χ

/-- The added base point. -/
noncomputable def DiscreteMapsPlus.base (H : OrbitCat G) : DiscreteMapsPlus H :=
  Sum.inr PUnit.unit

/-- Precomposition with a map of orbits. -/
noncomputable def DiscreteMapsPlus.precomp {H K : OrbitCat G} (φ : H ⟶ K) :
    DiscreteMapsPlus K → DiscreteMapsPlus H :=
  Sum.map (fun χ => φ ≫ χ) id

/-- The maps of orbits into `G/e` with the discrete topology and a base point added: a functor on
`GO^op`, which is a `GO^op`-space only if `G` is discrete. -/
noncomputable def discreteRepresented : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{u + 1}) where
  obj H := Under.mk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1}
    (DiscreteMapsPlus.base H.unop)))
  map {H K} φ := Under.homMk (TopCat.ofHom
    ⟨DiscreteMapsPlus.precomp φ.unop,
      continuous_of_discreteTopology⟩) (by ext; rfl)
  map_id H := by
    ext (χ | _)
    · exact congrArg Sum.inl (Category.id_comp χ)
    · rfl
  map_comp φ ψ := by
    ext (χ | _)
    · exact congrArg Sum.inl (Category.assoc ψ.unop φ.unop χ)
    · rfl

/-- A functor on the orbits need not be a `GO^op`-space: if one point of `G` is not open, composing
into a discrete space of maps is not continuous. -/
theorem not_isContinuousDiagram_discreteRepresented (h : ¬ IsOpen ({1} : Set G)) :
    ¬ IsContinuousDiagram G (discreteRepresented (G := G)) := by
  intro hD
  let c : G → DiscreteMapsPlus (freeOrbit : OrbitCat G) := fun g =>
    DiscreteMapsPlus.precomp (orbitRightTranslate g) (DiscreteMapsPlus.of (𝟙 freeOrbit))
  have hD' : Continuous fun p : ((freeOrbit : OrbitCat G) ⟶ freeOrbit) ×
      DiscreteMapsPlus (freeOrbit : OrbitCat G) => DiscreteMapsPlus.precomp p.1 p.2 :=
    hD freeOrbit freeOrbit
  have hc : Continuous c := hD'.comp (continuous_orbitRightTranslate.prodMk
    (continuous_const (y := DiscreteMapsPlus.of (𝟙 (freeOrbit : OrbitCat G)))))
  obtain ⟨e, he⟩ := freeOrbit_end_homeo (G := G)
  have hinj : Function.Injective c := fun g g' hg => e.injective <| by
    have := Sum.inl_injective (show (Sum.inl _ : _ ⊕ PUnit.{u + 1}) = Sum.inl _ from hg)
    beta_reduce at this
    rwa [Category.comp_id, Category.comp_id, ← he, ← he] at this
  apply h
  convert (isOpen_discrete ({c 1} : Set (DiscreteMapsPlus (freeOrbit : OrbitCat G)))).preimage hc
  exact (hinj.preimage_image {1}).symm.trans (by rw [Set.image_singleton])

end Orbit

/-- Over the group of real numbers the discrete diagram is no `GO^op`-space. -/
theorem not_isContinuousDiagram_discreteRepresented_real :
    ¬ IsContinuousDiagram (Multiplicative ℝ) (discreteRepresented (G := Multiplicative ℝ)) :=
  not_isContinuousDiagram_discreteRepresented fun h =>
    not_isOpen_singleton (0 : ℝ) (h : IsOpen ({0} : Set ℝ))

/-- The normal form of a point of the unreduced suspension (the ends go to `0`, `1`). -/
noncomputable def suspNormal (X : TopCat.{u}) :
    TopCat.unreducedSuspension.obj X → (X × I) ⊕ Bool :=
  Quot.lift (Sum.elim (fun p => if p.2 = 0 then .inr false else if p.2 = 1 then .inr true
      else .inl p) .inr) (by
    rintro _ _ ⟨x, (_ | _), rfl, rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
    · simp only [↓reduceIte, Sum.elim_inl, one_ne_zero, Sum.elim_inr])

/-- Test, first half: if `E^N = ∅`, then `(ẼE)^N` has exactly the two points `0` and `1`
(`(ẼF)^N = S⁰` for `E = EF[N]`, `N ∉ F[N]`).
Catalogue: ht-con-universal-space-for-a-family-of-subgroups-2. -/
theorem collapseCofiber_fixedPoints_bijective [LocallyCompactSpace G] (E : ContAction TopCat.{u} G)
    (N : Subgroup G) (hE : ∀ x : E.obj.V, ∃ n ∈ N, (E.obj.ρ n).hom x ≠ x) :
    Function.Bijective (fun b : Bool =>
      (⟨Quot.mk _ (Sum.inr b), fun _ _ => rfl⟩ :
        {z : (collapseCofiber G E).right.obj.V // ∀ n ∈ N, Based.act _ n z = z})) := by
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    exact Sum.inr_injective (congrArg (suspNormal E.obj.V) h')
  · rintro ⟨q, hq⟩
    induction q using Quot.ind with
    | mk a =>
    rcases a with ⟨x, t⟩ | b
    · by_cases h0 : t = 0
      · exact ⟨false, Subtype.ext (Quot.sound ⟨x, false,
          by simp only [h0, Bool.false_eq_true, ↓reduceIte], rfl⟩).symm⟩
      by_cases h1 : t = 1
      · exact ⟨true, Subtype.ext (Quot.sound ⟨x, true, by simp only [h1, ↓reduceIte], rfl⟩).symm⟩
      obtain ⟨n, hn, hx⟩ := hE x
      have h := congrArg (suspNormal E.obj.V) (hq n hn)
      change suspNormal E.obj.V (Quot.mk _ (Sum.inl ((E.obj.ρ n).hom x, t))) =
        suspNormal E.obj.V (Quot.mk _ (Sum.inl (x, t))) at h
      simp only [suspNormal, Sum.elim_inl, h0, h1, if_false, Sum.inl.injEq, Prod.mk.injEq,
        and_true] at h
      exact absurd h hx
    · exact ⟨b, rfl⟩

/-- `F[G]` is the family of proper closed subgroups.
Catalogue: ht-def-family-of-subgroups-2. -/
theorem familyNotContaining_top (H : ClosedSubgroup G) :
    H ∈ ClosedSubgroup.familyNotContaining (⊤ : Subgroup G) ↔ H.toSubgroup ≠ ⊤ := by
  change ¬ (⊤ ≤ H.toSubgroup) ↔ _
  rw [top_le_iff]

/-- `F[1]` is empty: every subgroup contains the trivial subgroup.
Catalogue: ht-def-family-of-subgroups-2. -/
theorem familyNotContaining_bot : ClosedSubgroup.familyNotContaining (⊥ : Subgroup G) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => h bot_le

/-- `Ẽ∅ = S⁰`: for `E` empty, `ẼF` has exactly the two points `0` and `1`.
Catalogue: ht-con-universal-space-for-a-family-of-subgroups-2. -/
theorem collapseCofiber_bijective_of_isEmpty [LocallyCompactSpace G] (E : ContAction TopCat.{u} G)
    [IsEmpty E.obj.V] : Function.Bijective
      (fun b : Bool => (Quot.mk _ (Sum.inr b) : (collapseCofiber G E).right.obj.V)) := by
  constructor
  · intro a b h
    exact congrArg (Quot.lift (Sum.elim (fun p => isEmptyElim p.1) id)
      fun _ _ ⟨x, _⟩ => isEmptyElim x) h
  · rintro ⟨⟨x, _⟩ | b⟩
    · exact isEmptyElim x
    · exact ⟨b, rfl⟩

/-- For `E = ∗`, the two ends `0` and `1` of `ẼF` are joined by a path (`ẼF` is an interval).
Catalogue: ht-con-universal-space-for-a-family-of-subgroups-2. -/
theorem collapseCofiber_point_joined [LocallyCompactSpace G] :
    Joined (Quot.mk _ (Sum.inr false) : (collapseCofiber G (point G)).right.obj.V)
      (Quot.mk _ (Sum.inr true)) :=
  ⟨{ toFun := fun t => Quot.mk _ (Sum.inl (PUnit.unit, t))
     continuous_toFun :=
       continuous_quot_mk.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
     source' := Quot.sound ⟨PUnit.unit, false, rfl, rfl⟩
     target' := Quot.sound ⟨PUnit.unit, true, rfl, rfl⟩ }⟩

/-- The `0`-cell `(G/H × ∅)₊ → (G/H × D⁰)₊` lies in `I`, and its source is the single point `∗`.
Catalogue: ht-def-generating-cofibrations-for-the-quillen-model-structure-on-g-2. -/
theorem generatingCofibrations_zero [ContinuousMul G] (H : ClosedSubgroup G) :
    generatingCofibrations G
        (addBasepoint.map ((orbitProd H.toSubgroup).map (TopCat.diskBoundaryInclusion.{u} 0))) ∧
      Subsingleton
        (addBasepoint.obj
          ((orbitProd H.toSubgroup).obj (TopCat.diskBoundary.{u} 0))).right.obj.V := by
  refine ⟨⟨(0, H)⟩, ⟨?_⟩⟩
  rintro (⟨_, s⟩ | ⟨⟩) (⟨_, t⟩ | ⟨⟩)
  · exact (isEmpty_diskBoundary_zero.false s).elim
  · exact (isEmpty_diskBoundary_zero.false s).elim
  · exact (isEmpty_diskBoundary_zero.false t).elim
  · rfl

/-- Every member of `I` is injective and not surjective on underlying spaces (it misses the point
`(eH, 0)`, the centre of the disk); in particular no member of `I` is an isomorphism.
Catalogue: ht-def-generating-cofibrations-for-the-quillen-model-structure-on-g-2. -/
theorem generatingCofibrations_injective_not_surjective [ContinuousMul G] {X Y : Based G}
    (i : X ⟶ Y) (hi : generatingCofibrations G i) :
    Function.Injective i.right.hom.hom ∧ ¬ Function.Surjective i.right.hom.hom := by
  obtain ⟨⟨n, H⟩⟩ := hi
  change Function.Injective (Sum.map (Prod.map id (TopCat.diskBoundaryInclusion.{u} n)) id) ∧
    ¬ Function.Surjective (Sum.map (Prod.map id (TopCat.diskBoundaryInclusion.{u} n)) id)
  refine ⟨Function.Injective.sumMap (Function.injective_id.prodMap ?_) Function.injective_id,
    fun hs => ?_⟩
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    exact congrArg ULift.up (Subtype.ext (congrArg (fun z : TopCat.disk.{u} n => z.down.1) h))
  · obtain ⟨(⟨a, ⟨s, hs1⟩⟩ | u), h⟩ :=
      hs (.inl ((QuotientGroup.mk 1 : G ⧸ H.toSubgroup),
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩))
    · have h0 : s = 0 := congrArg (fun z : TopCat.disk.{u} n => z.down.1)
        (congrArg Prod.snd (Sum.inl_injective h))
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hs1
      exact zero_ne_one hs1
    · exact Sum.inr_ne_inl h

/-- Every member of `J` is the inclusion of a retract (indeed of a `G`-deformation retract).
Catalogue: ht-def-generating-cofibrations-for-the-quillen-model-structure-on-g-2. -/
theorem exists_retraction_of_generatingAcyclicCofibrations [ContinuousMul G] {X Y : Based G}
    (j : X ⟶ Y) (hj : generatingAcyclicCofibrations G j) : ∃ r : Y ⟶ X, j ≫ r = 𝟙 X := by
  obtain ⟨⟨n, H⟩⟩ := hj
  dsimp only
  let r : TopCat.of (TopCat.disk.{u} n × I) ⟶ TopCat.disk.{u} n :=
    TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(TopCat.disk.{u} n × I, TopCat.disk.{u} n))
  have e : TopCat.diskCylinderInclusion.{u} n ≫ r = 𝟙 _ := TopCat.ext fun _ => rfl
  refine ⟨addBasepoint.map ((orbitProd H.toSubgroup).map r), ?_⟩
  rw [← Functor.map_comp, ← Functor.map_comp, e, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]

section HomotopyPullback

variable {V : Type*} [Category V] {FV : V → V → Type*} {CV : V → Type*}
  [∀ X Y, FunLike (FV X Y) (CV X) (CV Y)] [ConcreteCategory V FV] [HasForget₂ V TopCat]
  [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) V] [HasPullbacks V]
  [CategoryWithWeakEquivalences V] [CategoryWithFibrations V]
  {D E A B : ContAction V G} (g : D ⟶ E) (p : D ⟶ A) (q : E ⟶ B) (f : A ⟶ B)

/-- If `V` has no fibrations, no square is a homotopy pullback: `p`, `q` must be fibrations.
Catalogue: ht-def-homotopy-pullback-2. -/
theorem not_isHomotopyPullback_of_no_fibrations (h : ∀ {X Y : V} (k : X ⟶ Y), ¬ fibrations V k) :
    ¬ IsHomotopyPullback g p q f :=
  fun hp => h _ (hp.1 topClosed (Set.mem_univ _))

/-- If `V` has no weak equivalences, no square is a homotopy pullback (the `G`-fixed points are
tested).
Catalogue: ht-def-homotopy-pullback-2. -/
theorem not_isHomotopyPullback_of_no_weakEquivalences
    (h : ∀ {X Y : V} (k : X ⟶ Y), ¬ weakEquivalences V k) : ¬ IsHomotopyPullback g p q f :=
  fun ⟨_, _, _, hw⟩ => h _ (hw topClosed)

/-- If every map of `V` is a fibration and a weak equivalence, every commutative square is a
homotopy pullback.
Catalogue: ht-def-homotopy-pullback-2. -/
theorem isHomotopyPullback_of_all (hF : ∀ {X Y : V} (k : X ⟶ Y), fibrations V k)
    (hW : ∀ {X Y : V} (k : X ⟶ Y), weakEquivalences V k) (w : p ≫ f = g ≫ q) :
    IsHomotopyPullback g p q f :=
  ⟨fun _ _ => hF _, fun _ _ => hF _, congrArg (·.hom) w, fun _ => hW _⟩

omit [TopologicalSpace G] [HasPullbacks V] [CategoryWithWeakEquivalences V]
  [CategoryWithFibrations V] in
/-- A map of `G`-objects is an isomorphism if its fixed points for the trivial subgroup
are (`X^e = X`). -/
lemma isIso_of_isIso_fixedPoints_bot {X Y : Action V G} (φ : X ⟶ Y)
    (h : IsIso ((Action.fixedPointsFunctor V (⊥ : Subgroup G)).map φ)) : IsIso φ := by
  let hI : IsInitial (SingleObj.star (⊥ : Subgroup G)) :=
    IsInitial.ofUniqueHom (fun _ => (1 : (⊥ : Subgroup G)))
      fun _ m => Subsingleton.elim (α := (⊥ : Subgroup G)) m 1
  have := isIso_π_of_isInitial hI ((Action.fixedPointDiagram V ⊥).obj X)
  have := isIso_π_of_isInitial hI ((Action.fixedPointDiagram V ⊥).obj Y)
  have : IsIso (limMap ((Action.fixedPointDiagram V ⊥).map φ)) := h
  have e := (IsIso.eq_inv_comp _).2
    (limMap_π ((Action.fixedPointDiagram V ⊥).map φ) (SingleObj.star _)).symm
  have : IsIso φ.hom := by
    change IsIso (((Action.fixedPointDiagram V ⊥).map φ).app (SingleObj.star _))
    rw [e]
    infer_instance
  exact Action.isIso_of_hom_isIso φ

/-- With the isomorphisms as weak equivalences and every map a fibration, a square of `G`-objects
is a homotopy pullback iff it commutes and `D → A ×_B E` is an isomorphism (`G` is `T₁`, so that the
trivial subgroup is closed and its fixed points, the underlying objects, are tested).
Catalogue: ht-def-homotopy-pullback-2. -/
theorem isHomotopyPullback_iff_isIso [T1Space G]
    (hW : ∀ {X Y : V} (k : X ⟶ Y), weakEquivalences V k ↔ IsIso k)
    (hF : ∀ {X Y : V} (k : X ⟶ Y), fibrations V k) :
    IsHomotopyPullback g p q f ↔
      ∃ h : p.hom ≫ f.hom = g.hom ≫ q.hom, IsIso (pullback.lift _ _ h) := by
  constructor
  · rintro ⟨-, -, h, hw⟩
    let e : ClosedSubgroup G := ⟨⊥, by
      change IsClosed ((⊥ : Subgroup G) : Set G); rw [Subgroup.coe_bot]; exact isClosed_singleton⟩
    exact ⟨h, isIso_of_isIso_fixedPoints_bot _ ((hW _).1 (hw e))⟩
  · rintro ⟨h, hi⟩
    exact ⟨fun _ _ => hF _, fun _ _ => hF _, h, fun _ => (hW _).2 inferInstance⟩

end HomotopyPullback

end GSpaceSanity

namespace GSpaceSanity.Smash

open GSpaceSanity

/-- The cyclic group of order two, `C₂`, with the discrete topology. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

section General

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Based `G`-maps preserve the basepoint. -/
lemma hom_pt {X Y : Based G} (f : X ⟶ Y) : f.right.hom.hom (Based.pt X) = Based.pt Y :=
  ConcreteCategory.congr_hom (Under.w f) PUnit.unit

/-- Based `G`-maps are `G`-maps. -/
lemma hom_act {X Y : Based G} (f : X ⟶ Y) (g : G) (x : X.right.obj.V) :
    f.right.hom.hom (Based.act X g x) = Based.act Y g (f.right.hom.hom x) :=
  ConcreteCategory.congr_hom (f.right.hom.comm g) x

/-- Based `G`-maps are determined by their underlying functions. -/
lemma based_hom_ext {X Y : Based G} {f f' : X ⟶ Y}
    (h : ∀ x, f.right.hom.hom x = f'.right.hom.hom x) : f = f' := by
  ext x
  exact h x

end General

section Smash

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The relation collapsing the wedge `X ∨ K = X × {∗} ∪ {∗} × K` of `X × K` to a point. -/
def smashRel (X K : Based G) (p q : X.right.obj.V × K.right.obj.V) : Prop :=
  (p.1 = Based.pt X ∨ p.2 = Based.pt K) ∧ (q.1 = Based.pt X ∨ q.2 = Based.pt K)

/-- The underlying space `X ∧ K = X × K / X ∨ K` (quotient topology). -/
abbrev SmashCarrier (X K : Based G) : Type := Quot (smashRel X K)

/-- `f ∧ k : X ∧ K → X' ∧ K'` for based continuous maps `f`, `k`. -/
def smashFun {X X' K K' : Based G} (f : C(X.right.obj.V, X'.right.obj.V))
    (k : C(K.right.obj.V, K'.right.obj.V)) (hf : f (Based.pt X) = Based.pt X')
    (hk : k (Based.pt K) = Based.pt K') : C(SmashCarrier X K, SmashCarrier X' K') :=
  ⟨Quot.map (Prod.map f k) fun p q ⟨hp, hq⟩ =>
      ⟨by rcases hp with h | h <;>
          simp only [Prod.map_fst, Prod.map_snd, h, hf, hk, true_or, or_true],
        by rcases hq with h | h <;>
          simp only [Prod.map_fst, Prod.map_snd, h, hf, hk, true_or, or_true]⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (f.continuous.prodMap k.continuous))⟩

variable [DiscreteTopology G]

/-- `X ∧ K` as a `G`-space, diagonal action. -/
def smashAction (X K : Based G) : ContAction TopCat.{0} G :=
  ⟨{ V := TopCat.of (SmashCarrier X K)
     ρ := { toFun g := TopCat.ofHom (smashFun (Based.act X g) (Based.act K g) (act_pt X g)
              (act_pt K g))
            map_one' := TopCat.ext fun q => by
              rcases q with ⟨x, k⟩
              change Quot.mk _ (Based.act X 1 x, Based.act K 1 k) = Quot.mk _ (x, k)
              rw [act_one, act_one]
            map_mul' g h := TopCat.ext fun q => by
              rcases q with ⟨x, k⟩
              change Quot.mk _ (Based.act X (g * h) x, Based.act K (g * h) k) =
                Quot.mk _ (Based.act X g (Based.act X h x), Based.act K g (Based.act K h k))
              rw [act_mul, act_mul] } },
    ⟨continuous_prod_of_discrete_left.2 fun g =>
      (smashFun (Based.act X g) (Based.act K g) (act_pt X g) (act_pt K g)).continuous⟩⟩

/-- `X ∧ K`, based at the class of the wedge. -/
def smashObj (X K : Based G) : Based G :=
  Under.mk (ObjectProperty.homMk
    ⟨TopCat.ofHom (ContinuousMap.const _ (Quot.mk _ (Based.pt X, Based.pt K) :
      SmashCarrier X K)), fun g => by
        ext u
        change Quot.mk _ (Based.pt X, Based.pt K) =
          (Quot.mk _ (Based.act X g (Based.pt X), Based.act K g (Based.pt K)) : SmashCarrier X K)
        rw [act_pt, act_pt]⟩ : point G ⟶ smashAction X K)

/-- `φ ∧ ψ : X ∧ K → X' ∧ K'` for based `G`-maps. -/
def smashMap {X X' K K' : Based G} (φ : X ⟶ X') (ψ : K ⟶ K') : smashObj X K ⟶ smashObj X' K' :=
  Under.homMk (ObjectProperty.homMk
    ⟨TopCat.ofHom (smashFun φ.right.hom.hom.hom ψ.right.hom.hom.hom (hom_pt φ) (hom_pt ψ)),
      fun g => by
        ext ⟨x, k⟩
        change (Quot.mk _ (φ.right.hom.hom (Based.act X g x), ψ.right.hom.hom (Based.act K g k)) :
          SmashCarrier X' K') = Quot.mk _ (Based.act X' g (φ.right.hom.hom x),
            Based.act K' g (ψ.right.hom.hom k))
        rw [hom_act, hom_act]⟩) (by
    ext u
    change (Quot.mk _ (φ.right.hom.hom (Based.pt X), ψ.right.hom.hom (Based.pt K)) :
      SmashCarrier X' K') = Quot.mk _ (Based.pt X', Based.pt K')
    rw [hom_pt, hom_pt])

lemma smashMap_apply {X X' K K' : Based G} (φ : X ⟶ X') (ψ : K ⟶ K') x k :
    (smashMap φ ψ).right.hom.hom (Quot.mk _ (x, k) : SmashCarrier X K) =
      Quot.mk _ (φ.right.hom.hom x, ψ.right.hom.hom k) := rfl

lemma smash_hom_ext {X K Y : Based G} {f f' : smashObj X K ⟶ Y}
    (h : ∀ x k, f.right.hom.hom (Quot.mk _ (x, k) : SmashCarrier X K) =
      f'.right.hom.hom (Quot.mk _ (x, k) : SmashCarrier X K)) : f = f' :=
  based_hom_ext fun q =>
    Quot.ind (β := fun q : SmashCarrier X K => f.right.hom.hom q = f'.right.hom.hom q)
      (fun p => h p.1 p.2) q

/-- The smash product `(X, K) ↦ X ∧ K`, the tensor of `GT` over itself. -/
def smash : Based G ⥤ Based G ⥤ Based G where
  obj X :=
    { obj K := smashObj X K
      map ψ := smashMap (𝟙 X) ψ
      map_id _ := smash_hom_ext fun _ _ => rfl
      map_comp _ _ := smash_hom_ext fun _ _ => rfl }
  map φ :=
    { app K := smashMap φ (𝟙 K)
      naturality _ _ _ := smash_hom_ext fun _ _ => rfl }
  map_id _ := NatTrans.ext <| funext fun _ => smash_hom_ext fun _ _ => rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ => smash_hom_ext fun _ _ => rfl

/-- The unit `S⁰ = ∗₊` of the smash product. -/
abbrev S0 : Based G := addBasepoint.obj (point G)

end Smash

end GSpaceSanity.Smash

namespace GSpaceSanity.Prep

/-- `f ↦ f ⊔ id_Z` is continuous for the compact-open topologies. -/
theorem continuous_sumMapLeft {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] :
    Continuous (fun f : C(A, B) =>
      (⟨Sum.map f id, f.continuous.sumMap continuous_id⟩ : C(A ⊕ Z, B ⊕ Z))) := by
  refine ContinuousMap.continuous_compactOpen.2 fun K hK U hU => ?_
  have e : {f : C(A, B) | Set.MapsTo (Sum.map f id) K U} =
      {f : C(A, B) | Set.MapsTo f (Sum.inl ⁻¹' K) (Sum.inl ⁻¹' U)} ∩
        {_f : C(A, B) | Set.MapsTo id (Sum.inr ⁻¹' K : Set Z) (Sum.inr ⁻¹' U)} := by
    ext f
    constructor
    · intro h
      exact ⟨fun a ha => h ha, fun z hz => h hz⟩
    · rintro ⟨h1, h2⟩ (a | z) h
      · exact h1 h
      · exact h2 h
  change IsOpen {f : C(A, B) | Set.MapsTo (Sum.map f id) K U}
  rw [e]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo
      (Topology.IsClosedEmbedding.inl.isCompact_preimage hK) (hU.preimage continuous_inl)).inter
    isOpen_const

end GSpaceSanity.Prep

namespace GSpaceSanity.Prep

open GSpaceSanity.Smash

/-- `g · (g⁻¹ · x) = x` in a based `G`-space. -/
lemma act_act_inv {G : Type u} [Group G] [TopologicalSpace G] (X : Based G) (g : G)
    (x : X.right.obj.V) : Based.act X g (Based.act X g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- The trivial subgroup of `C₂`, closed (the topology is discrete). -/
def botC2 : ClosedSubgroup C2 := ⟨⊥, isClosed_discrete _⟩

/-- `(C₂)₊ = (C₂/e × ∗)₊`: the free `C₂`-orbit with a disjoint, fixed basepoint, an object of
`T_{C₂}` (based `C₂`-spaces and all based continuous maps); the action is not trivial.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
noncomputable def freeOrbitPlus_prepWitness : Based.Arrows C2 :=
  ⟨addBasepoint.obj (orbit C2 botC2)⟩

/-- In `(C₂)₊` the generator moves the point `[e]` of the free orbit.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem freeOrbitPlus_prepWitness_act_ne :
    Based.act freeOrbitPlus_prepWitness.obj (Multiplicative.ofAdd 1)
      (Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit)) ≠
      Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit) := by
  intro h
  have h1 := congrArg (fun z => Sum.elim (fun q => q.1) (fun _ => QuotientGroup.mk 1) z) h
  simp only at h1
  change (QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 2) * 1) : C2 ⧸ (⊥ : Subgroup C2)) =
    QuotientGroup.mk 1 at h1
  rw [QuotientGroup.eq] at h1
  simp at h1

/-- The arrow `f ⊔ id : X₊ → Y₊` of `T_G`. -/
def plusMap {G : Type} [Group G] [TopologicalSpace G] {X Y : Based.Arrows G} (f : X ⟶ Y) :
    (⟨addBasepoint.obj X.obj.right⟩ : Based.Arrows G) ⟶ ⟨addBasepoint.obj Y.obj.right⟩ :=
  ⟨⟨Sum.map f.1 id, f.1.continuous.sumMap continuous_id⟩, rfl⟩

/-- `X ↦ X₊` (forget the basepoint, adjoin a disjoint fixed one), `f ↦ f ⊔ id`: a continuous
`C₂`-functor `T_{C₂} → T_{C₂}`, not the identity (it adds a point to every object).
Catalogue: ht-def-continuous-g-functor. -/
noncomputable def plusFunctor_prepWitness :
    ContinuousGFunctor C2 (Based.Arrows C2) (Based.Arrows C2) where
  obj X := ⟨addBasepoint.obj X.obj.right⟩
  map f := plusMap f
  map_id _ := Subtype.ext <| ContinuousMap.ext fun x => by rcases x with _ | _ <;> rfl
  map_comp _ _ := Subtype.ext <| ContinuousMap.ext fun x => by rcases x with _ | _ <;> rfl
  continuous_map _ _ :=
    ((continuous_sumMapLeft (Z := PUnit)).comp continuous_subtype_val).subtype_mk _
  map_smul _ _ := Subtype.ext <| ContinuousMap.ext fun x => by rcases x with _ | _ <;> rfl

/-- The identity `C₂`-functor of `T_{C₂}`. -/
def idFunctor : ContinuousGFunctor C2 (Based.Arrows C2) (Based.Arrows C2) where
  toFunctor := 𝟭 _
  continuous_map _ _ := continuous_id
  map_smul _ _ := rfl

/-- The collapse `X₊ → X`, `x ↦ x`, new point `↦` basepoint: a natural `C₂`-map from `X ↦ X₊` to
the identity, natural for all arrows (based maps), its components `C₂`-maps (not isomorphisms).
Catalogue: ht-def-natural-g-map. -/
noncomputable def collapse_prepWitness : NaturalGMap plusFunctor_prepWitness idFunctor where
  app X := ⟨⟨Sum.elim id fun _ => Based.pt X.obj, continuous_id.sumElim continuous_const⟩, rfl⟩
  naturality _ _ f := Subtype.ext <| ContinuousMap.ext fun x => by
    rcases x with _ | _
    · rfl
    · exact f.2.symm
  smul_app X g := Subtype.ext <| ContinuousMap.ext fun x => by
    rcases x with x | _
    · exact act_act_inv X.obj g x
    · exact act_pt X.obj g

/-- `Φ((C₂)₊)(C₂/C₂) ≅ ((C₂)₊)^{C₂}`: no point of it takes the value `[e]` (of the free orbit) at
`eC₂`, since the generator moves `[e]`. Catches `G/H` replaced by `G/e` in `orbit` (then
`Φ(A)(G/H) ≅ A` for every `H`, and the `G`-map `g ↦ g · [e]` is such a point).
Catalogue: ht-con-fixed-point-diagram-functor-for-g-spaces. -/
theorem fixedPointDiagram_freeOrbitPlus_top :
    ¬ ∃ f : (((Based.fixedPointDiagram C2).obj freeOrbitPlus_prepWitness.obj).obj.obj
        (Opposite.op (topClosed : ClosedSubgroup C2))).right,
      f.1 (QuotientGroup.mk 1, PUnit.unit) =
        Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit) :=
  fun h => freeOrbitPlus_prepWitness_act_ne ((fixedPointDiagram_top_iff _ _).1 h _)

end GSpaceSanity.Prep

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `i □ j` is `(PushoutObjObj.ofHasPushout T i j).ι`: for a tensor `T : GT ⥤ C ⥤ C` (`A ∧ X`),
`i : A ⟶ B`, `j : X ⟶ Y`, it is the map `(A ∧ Y) ∪_{A ∧ X} (B ∧ X) → B ∧ Y` out of the pushout
restricting to `B ∧ j` on `B ∧ X` and to `i ∧ Y` on `A ∧ Y`.
Catalogue: ht-con-pushout-product-map-box-product-2. -/
theorem pushoutObjObj_ofHasPushout_agreement {C : Type*} [Category C] (T : Based G ⥤ C ⥤ C)
    {A B : Based G} {X Y : C} (i : A ⟶ B) (j : X ⟶ Y)
    [HasPushout ((T.map i).app X) ((T.obj A).map j)]
    (h : pushout ((T.map i).app X) ((T.obj A).map j) ⟶ (T.obj B).obj Y) :
    h = (Functor.PushoutObjObj.ofHasPushout T i j).ι ↔
      pushout.inl _ _ ≫ h = (T.obj B).map j ∧ pushout.inr _ _ ≫ h = (T.map i).app Y := by
  constructor
  · rintro rfl
    exact ⟨(Functor.PushoutObjObj.ofHasPushout T i j).inl_ι,
      (Functor.PushoutObjObj.ofHasPushout T i j).inr_ι⟩
  · rintro ⟨h1, h2⟩
    apply pushout.hom_ext
    · rw [h1]
      exact (Functor.PushoutObjObj.ofHasPushout T i j).inl_ι.symm
    · rw [h2]
      exact (Functor.PushoutObjObj.ofHasPushout T i j).inr_ι.symm

/-- `F(i, j)` is `(PullbackObjObj.ofHasPullback F i j).π`: for a cotensor `F : GTᵒᵖ ⥤ C ⥤ C`,
it is the map `F(B, X) → F(A, X) ×_{F(A, Y)} F(B, Y)` into the pullback with components
`F(i, X)` and `F(B, j)`.
Catalogue: ht-con-pushout-product-map-box-product-2. -/
theorem pullbackObjObj_ofHasPullback_agreement {C : Type*} [Category C]
    (F : (Based G)ᵒᵖ ⥤ C ⥤ C) {A B : Based G} {X Y : C} (i : A ⟶ B) (j : X ⟶ Y)
    [HasPullback ((F.obj (Opposite.op A)).map j) ((F.map i.op).app Y)]
    (h : (F.obj (Opposite.op B)).obj X ⟶
      pullback ((F.obj (Opposite.op A)).map j) ((F.map i.op).app Y)) :
    h = (Functor.PullbackObjObj.ofHasPullback F i j).π ↔
      h ≫ pullback.fst _ _ = (F.map i.op).app X ∧
        h ≫ pullback.snd _ _ = (F.obj (Opposite.op B)).map j := by
  constructor
  · rintro rfl
    exact ⟨(Functor.PullbackObjObj.ofHasPullback F i j).π_fst,
      (Functor.PullbackObjObj.ofHasPullback F i j).π_snd⟩
  · rintro ⟨h1, h2⟩
    apply pullback.hom_ext
    · rw [h1]
      exact (Functor.PullbackObjObj.ofHasPullback F i j).π_fst.symm
    · rw [h2]
      exact (Functor.PullbackObjObj.ofHasPullback F i j).π_snd.symm

/-- The cofamily `F'` of a family `F` of closed subgroups is Mathlib's complement
`Compl.compl F` on `Set (ClosedSubgroup G)`: the closed subgroups not
in `F`.
Catalogue: ht-def-cofamily-complement-of-a-family-of-subgroups. -/
theorem compl_family_agreement (F : Set (ClosedSubgroup G)) (H : ClosedSubgroup G) :
    H ∈ Compl.compl F ↔ H ∉ F :=
  Iff.rfl

/-- The cofamily of `F[N]` is the family of closed subgroups containing `N`.
Catalogue: ht-def-cofamily-complement-of-a-family-of-subgroups. -/
theorem compl_familyNotContaining (N : Subgroup G) :
    Compl.compl (ClosedSubgroup.familyNotContaining N) =
      {H : ClosedSubgroup G | N ≤ H.toSubgroup} :=
  Set.ext fun _ => not_not

end GSpaceSanity

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A based `G`-space is not empty: it contains its base point, the image of the one-point
`G`-space. The empty `G`-space is a `G`-space and underlies no based `G`-space. -/
theorem nonempty_carrier (X : Based G) : Nonempty X.right.obj.V :=
  ⟨Based.pt X⟩

/-- The one-point `G`-space with its identity map is a based `G`-space, the point, and it is a
zero object of the category of based `G`-spaces: every based `G`-space has exactly one based
`G`-map from the point, the inclusion of the base point, and exactly one to it. -/
theorem isZero_point : IsZero (Under.mk (𝟙 (point G)) : Based G) := by
  refine ⟨fun Y => ⟨⟨⟨Under.homMk Y.hom (Category.id_comp _)⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨Under.homMk (ObjectProperty.homMk
      ⟨TopCat.ofHom (ContinuousMap.const _ PUnit.unit), fun _ => rfl⟩) rfl⟩, fun f => ?_⟩⟩⟩
  · ext1
    have h := Under.w f
    simpa using h
  · ext1
    rfl

end GSpaceSanity

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The sets of the subbasis of the compact-open topology are open in the arrow spaces of `T_G`:
for a compact set `K` of `X` and an open set `U` of `Y`, the arrows that carry `K` into `U` form
an open set of `F(X, Y)`. This fails for the topology of pointwise convergence. -/
theorem arrows_isOpen_setOf_mapsTo {X Y : Based.Arrows G} {K : Set X.obj.right.obj.V}
    (hK : IsCompact K) {U : Set Y.obj.right.obj.V} (hU : IsOpen U) :
    IsOpen {f : X ⟶ Y | Set.MapsTo (Based.Arrows.Hom.toContinuousMap f) K U} :=
  (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).preimage continuous_subtype_val

/-- The arrow space `F(X, Y)` is a subspace of the space of all continuous maps from `X` to `Y`
with Mathlib's compact-open topology `ContinuousMap.compactOpen`. -/
theorem arrows_isEmbedding_toContinuousMap (X Y : Based.Arrows G) :
    @Topology.IsEmbedding (X ⟶ Y) C(X.obj.right.obj.V, Y.obj.right.obj.V) _
      ContinuousMap.compactOpen Based.Arrows.Hom.toContinuousMap :=
  Topology.IsEmbedding.subtypeVal

/-- For a locally compact `X` the evaluation `F(X, Y) × X → Y` is continuous. -/
theorem arrows_continuous_eval (X Y : Based.Arrows G) [LocallyCompactSpace X.obj.right.obj.V] :
    Continuous fun p : (X ⟶ Y) × X.obj.right.obj.V => Based.Arrows.Hom.toContinuousMap p.1 p.2 :=
  continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)

/-- Composition in `T_G` is continuous in the second arrow: composing with a fixed arrow `f` on
the left is a continuous map of arrow spaces `F(Y, Z) → F(X, Z)`. -/
theorem arrows_continuous_comp_left {X Y : Based.Arrows G} (f : X ⟶ Y) (Z : Based.Arrows G) :
    Continuous fun f' : Y ⟶ Z => f ≫ f' :=
  Continuous.subtype_mk
    ((ContinuousMap.continuous_precomp f.1).comp continuous_subtype_val) _

/-- Composition in `T_G` is continuous in the first arrow: composing with a fixed arrow `f'` on
the right is a continuous map of arrow spaces `F(X, Y) → F(X, Z)`. -/
theorem arrows_continuous_comp_right (X : Based.Arrows G) {Y Z : Based.Arrows G} (f' : Y ⟶ Z) :
    Continuous fun f : X ⟶ Y => f ≫ f' :=
  Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp f'.1).comp continuous_subtype_val) _

/-- When the middle object is locally compact, composition `F(X, Y) × F(Y, Z) → F(X, Z)` is
continuous in both arrows together. -/
theorem arrows_continuous_comp (X Y Z : Based.Arrows G) [LocallyCompactSpace Y.obj.right.obj.V] :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  Continuous.subtype_mk (ContinuousMap.continuous_comp'.comp
    (continuous_subtype_val.prodMap continuous_subtype_val)) _

/-- Each element of `G` acts on the arrow space `F(X, Y)` by a continuous map. -/
theorem arrows_continuous_smul {X Y : Based.Arrows G} (g : G) :
    Continuous fun f : X ⟶ Y => g • f :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp (Based.act Y.obj g)).comp
    ((ContinuousMap.continuous_precomp (Based.act X.obj g⁻¹)).comp continuous_subtype_val)) _

/-- `F(S⁰, Y) ≅ Y`: the evaluation at the point of `S⁰` that is not the base point is a
homeomorphism from the space of arrows `S⁰ ⟶ Y` onto `Y`. Here `S⁰` is the one-point `G`-space
with a base point added. -/
theorem exists_homeomorph_arrows_zeroSphere (Y : Based.Arrows G) :
    ∃ e : ((⟨addBasepoint.obj (point G)⟩ : Based.Arrows G) ⟶ Y) ≃ₜ Y.obj.right.obj.V,
      ∀ f, e f = Based.Arrows.Hom.toContinuousMap f (Sum.inl PUnit.unit) := by
  let S : Based.Arrows G := ⟨addBasepoint.obj (point G)⟩
  have hd : DiscreteTopology S.obj.right.obj.V :=
    inferInstanceAs (DiscreteTopology (PUnit.{u + 1} ⊕ PUnit.{u + 1}))
  let inv : Y.obj.right.obj.V → (S ⟶ Y) := fun y =>
    ⟨⟨fun s : PUnit.{u + 1} ⊕ PUnit.{u + 1} => Sum.elim (fun _ => y) (fun _ => Based.pt Y.obj) s,
      continuous_of_discreteTopology⟩, rfl⟩
  refine ⟨⟨⟨fun f => f.1 (Sum.inl PUnit.unit), inv, fun f => ?_, fun y => rfl⟩, ?_, ?_⟩,
    fun f => rfl⟩
  · apply Subtype.ext
    ext (s | s)
    · rfl
    · exact f.2.symm
  · exact (continuous_eval_const (Sum.inl PUnit.unit)).comp continuous_subtype_val
  · refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    rw [continuous_prod_of_discrete_right]
    rintro (s | s)
    · exact continuous_id
    · exact continuous_const

/-- The functor from `T_G` to based spaces that forgets the actions is full and faithful: the
arrows from `X` to `Y` are exactly the based maps of the underlying based spaces. -/
theorem forgetAction_map_bijective (X Y : Based.Arrows G) :
    Function.Bijective ((Based.Arrows.forgetAction G).map :
      (X ⟶ Y) → ((Based.Arrows.forgetAction G).obj X ⟶ (Based.Arrows.forgetAction G).obj Y)) := by
  constructor
  · intro f f' h
    apply Subtype.ext
    ext x
    exact ConcreteCategory.congr_hom (congrArg CommaMorphism.right h) x
  · intro φ
    refine ⟨⟨φ.right.hom, ConcreteCategory.congr_hom (Under.w φ) PUnit.unit⟩, ?_⟩
    ext x
    rfl

/-- The arrows from `S⁰` to the real line with a base point added do not form a discrete space:
the space is a copy of `ℝ ⊔ {*}`. So the arrow spaces are not bare sets of maps. -/
theorem not_discreteTopology_arrows_zeroSphere_real {G : Type} [Group G] [TopologicalSpace G] :
    ¬ DiscreteTopology ((⟨addBasepoint.obj (point G)⟩ : Based.Arrows G) ⟶
      ⟨addBasepoint.obj (trivial G (TopCat.of ℝ))⟩) := by
  intro h
  obtain ⟨e, -⟩ := exists_homeomorph_arrows_zeroSphere
    (⟨addBasepoint.obj (trivial G (TopCat.of ℝ))⟩ : Based.Arrows G)
  have hd : DiscreteTopology (ℝ ⊕ PUnit.{1}) := e.symm.isEmbedding.discreteTopology
  have h0 : IsOpen ({0} : Set ℝ) := by
    have := (isOpen_discrete ({Sum.inl 0} : Set (ℝ ⊕ PUnit.{1}))).preimage continuous_inl
    convert this using 1
    ext x
    simp
  exact not_isOpen_singleton (0 : ℝ) h0

end GSpaceSanity

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Composition of continuous maps is continuous along every compact space of parameters, when
the middle and the last space are Hausdorff: for continuous families `φ k : A → B` and
`ψ k : B → C` over a compact space `K`, the family `ψ k ∘ φ k` is continuous for the compact-open
topologies. No local compactness of `B` is needed. -/
theorem continuous_comp_of_compactSpace {K A B C : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace A] [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [T2Space C]
    {φ : K → C(A, B)} {ψ : K → C(B, C)} (hφ : Continuous φ) (hψ : Continuous ψ) :
    Continuous fun k => (ψ k).comp (φ k) := by
  rw [ContinuousMap.continuous_compactOpen]
  intro L hL U hU
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hΦ : Continuous fun p : K × L => φ p.1 p.2 :=
    continuous_eval.comp (((ContinuousMap.continuous_restrict L).comp hφ).prodMap continuous_id)
  let M : Set B := Set.range fun p : K × L => φ p.1 p.2
  have hM : IsCompact M := isCompact_range hΦ
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM
  have hΨ : Continuous fun p : K × M => ψ p.1 p.2 :=
    continuous_eval.comp (((ContinuousMap.continuous_restrict M).comp hψ).prodMap continuous_id)
  have hg : Continuous fun p : K × L => ψ p.1 (φ p.1 p.2) :=
    hΨ.comp (continuous_fst.prodMk (hΦ.subtype_mk fun p => ⟨p, rfl⟩))
  let g : C(K, C(L, C)) := ContinuousMap.curry ⟨_, hg⟩
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := L) isCompact_univ hU).preimage
    g.continuous
  convert h using 1
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.MapsTo, Set.mem_univ, forall_true_left,
    Subtype.forall]
  rfl

/-- The source gives `F(X, Y)` the compactly generated topology, the k-ification of the
compact-open topology: Mathlib's `TopologicalSpace.compactlyGenerated` of the topology of the
arrow space. It is finer than the compact-open topology. -/
theorem arrows_compactlyGenerated_le_compactOpen (X Y : Based.Arrows G) :
    TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y) ≤
      (inferInstance : TopologicalSpace (X ⟶ Y)) := by
  simp only [TopologicalSpace.compactlyGenerated, ← continuous_iff_coinduced_le,
    continuous_sigma_iff, Sigma.forall]
  exact fun S f => f.2

/-- The k-ified topology and the compact-open topology of `F(X, Y)` have the same continuous maps
from compact Hausdorff spaces. -/
theorem arrows_continuous_compactlyGenerated_iff_of_compactSpace (X Y : Based.Arrows G)
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] (φ : K → (X ⟶ Y)) :
    @Continuous _ _ _ (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y)) φ ↔ Continuous φ := by
  constructor
  · intro h
    exact continuous_le_rng (arrows_compactlyGenerated_le_compactOpen X Y) h
  · intro h
    let f : (Σ (i : (T : CompHaus.{u}) × C(T, (X ⟶ Y))), i.fst) → (X ⟶ Y) :=
      fun ⟨⟨_, i⟩, s⟩ ↦ i s
    have hf : @Continuous _ _ _ (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y)) f :=
      continuous_coinduced_rng
    let i : (T : CompHaus.{u}) × C(T, (X ⟶ Y)) := ⟨CompHaus.of K, ⟨φ, h⟩⟩
    exact @Continuous.comp _ _ _ _ _ (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y))
      (Sigma.mk i) f hf continuous_sigmaMk

/-- For a compact `X` and a metrizable `Y` (two spheres, for instance) the compact-open topology
of `F(X, Y)` is compactly generated: the arrow space carries the source's topology. -/
theorem arrows_compactlyGenerated_eq_of_compactSpace_of_metrizableSpace (X Y : Based.Arrows G)
    [CompactSpace X.obj.right.obj.V] [TopologicalSpace.MetrizableSpace Y.obj.right.obj.V] :
    TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y) =
      (inferInstance : TopologicalSpace (X ⟶ Y)) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Y.obj.right.obj.V
  have : FirstCountableTopology (X ⟶ Y) :=
    inferInstanceAs (FirstCountableTopology
      {f : C(X.obj.right.obj.V, Y.obj.right.obj.V) // f (Based.pt X.obj) = Based.pt Y.obj})
  exact eq_compactlyGenerated.symm

/-- Composition in `T_G` is continuous along every compact space of parameters, for Hausdorff
spaces and with no local compactness: continuous families of arrows `φ k : X ⟶ Y` and
`ψ k : Y ⟶ Z` over a compact space `K` have a continuous composite family. -/
theorem arrows_continuous_comp_of_compactSpace {X Y Z : Based.Arrows G}
    [T2Space Y.obj.right.obj.V] [T2Space Z.obj.right.obj.V] {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {φ : K → (X ⟶ Y)} {ψ : K → (Y ⟶ Z)} (hφ : Continuous φ)
    (hψ : Continuous ψ) : Continuous fun k => φ k ≫ ψ k :=
  Continuous.subtype_mk (continuous_comp_of_compactSpace (continuous_subtype_val.comp hφ)
    (continuous_subtype_val.comp hψ)) _

/-- The composition map of the source is continuous: on the product of two arrow spaces in the
category of compactly generated spaces (the k-ification of the product) composition is continuous
into the arrow space with its k-ified topology, for Hausdorff spaces and with no local
compactness. -/
theorem arrows_continuous_comp_compactlyGenerated (X Y Z : Based.Arrows G)
    [T2Space Y.obj.right.obj.V] [T2Space Z.obj.right.obj.V] :
    @Continuous _ _ (TopologicalSpace.compactlyGenerated.{u} ((X ⟶ Y) × (Y ⟶ Z)))
      (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Z))
      fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  refine @continuous_from_compactlyGenerated _ _ _ (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Z))
    _ fun S g => ?_
  exact (arrows_continuous_compactlyGenerated_iff_of_compactSpace X Z _).mpr
    (arrows_continuous_comp_of_compactSpace (continuous_fst.comp g.continuous)
      (continuous_snd.comp g.continuous))

/-- The action map `G → C(X, X)`, `g ↦ (x ↦ g x)`, of a based `G`-space is continuous for the
compact-open topology. -/
theorem continuous_act (X : Based G) : Continuous fun g : G => Based.act X g := by
  let F : C(G × X.right.obj.V, X.right.obj.V) :=
    ⟨fun p => Based.act X p.1 p.2, X.right.property.1⟩
  exact F.curry.continuous

/-- The conjugation action on the arrow space is continuous along every compact space of
parameters, for Hausdorff spaces: continuous families `γ k` in `G` and `φ k : X ⟶ Y` over a
compact space `K` have a continuous family `γ k • φ k`. So `F(X, Y)` is a `G`-space for the
compactly generated topologies, as in the source. -/
theorem arrows_continuous_smul_of_compactSpace [ContinuousInv G] {X Y : Based.Arrows G}
    [T2Space X.obj.right.obj.V] [T2Space Y.obj.right.obj.V] {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {γ : K → G} {φ : K → (X ⟶ Y)} (hγ : Continuous γ) (hφ : Continuous φ) :
    Continuous fun k => γ k • φ k :=
  Continuous.subtype_mk (continuous_comp_of_compactSpace
    (continuous_comp_of_compactSpace ((continuous_act X.obj).comp hγ.inv)
      (continuous_subtype_val.comp hφ)) ((continuous_act Y.obj).comp hγ)) _

end GSpaceSanity

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `GT = (𝒯_G)^G` on the images of based `G`-spaces `A`, `B`: an arrow of `𝒯_G` from the image
of `A` to the image of `B` is fixed by the conjugation action iff it is the image of a based
`G`-map `A ⟶ B`.  So the functor is the identity on objects: the image of `A` carries the action
of `A`, and a based map that does not commute with the actions is not fixed. -/
theorem ofBased_map_exists_iff {A B : Based G}
    (f : (Based.Arrows.ofBased G).obj A ⟶ (Based.Arrows.ofBased G).obj B) :
    (∀ g : G, g • f = f) ↔ ∃ φ : A ⟶ B, (Based.Arrows.ofBased G).map φ = f :=
  arrows_smul_eq_self_iff f

/-- The functor from based `G`-spaces to `𝒯_G` is faithful: a based `G`-map is determined by its
map of spaces. -/
theorem ofBased_map_injective {A B : Based G} :
    Function.Injective ((Based.Arrows.ofBased G).map :
      (A ⟶ B) → ((Based.Arrows.ofBased G).obj A ⟶ (Based.Arrows.ofBased G).obj B)) := by
  intro φ ψ h
  ext x
  exact congrArg (fun k => Based.Arrows.Hom.toContinuousMap k x) h

end GSpaceSanity

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For a compactly generated `X` and a `Y` with closed points, the k-ification of the arrow
space, the source's `F(X, Y)`, is the space of based maps as a subspace of the mapping space
`map(X, Y)` of compactly generated spaces (`TopCat.mappingSpace`: the maps with the topology of
compact Hausdorff probes, k-ified). No compactness, metrizability or Hausdorff hypothesis. -/
theorem arrows_compactlyGenerated_eq_induced_mappingSpace (X Y : Based.Arrows G)
    [CompactlyGeneratedSpace X.obj.right.obj.V] [T1Space Y.obj.right.obj.V] :
    TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y) =
      .induced Subtype.val
        (TopCat.mappingSpace.{u, u} X.obj.right.obj.V Y.obj.right.obj.V).toTop.str := by
  have hcl : IsClosed {f : C(X.obj.right.obj.V, Y.obj.right.obj.V) |
      f (Based.pt X.obj) = Based.pt Y.obj} :=
    isClosed_singleton.preimage (continuous_eval_const _)
  refine (TopologicalSpace.compactlyGenerated_subtype_of_isClosed hcl).trans ?_
  exact congrArg (TopologicalSpace.induced Subtype.val)
    ContinuousMap.compactlyGenerated_compHausOpen.{u}.symm

/-- The source's `F(A, B)` given back, for all compactly generated weak Hausdorff based
`G`-spaces `A`, `B` (the objects of `PointedGSpace.Arrows`), with no compactness or metrizability:
the k-ification of the arrow space of `𝒯_G`, which is the source's `F(A, B)`, is the arrow space
of `PointedGSpace.Arrows`, the based maps as a subspace of the mapping space that is formed among
compactly generated spaces. -/
theorem arrows_compactlyGenerated_eq_homTopology (A B : PointedGSpace.Arrows G) :
    TopologicalSpace.compactlyGenerated.{u} ((⟨A.obj.obj⟩ : Based.Arrows G) ⟶ ⟨B.obj.obj⟩) =
      PointedGSpace.Arrows.homTopology A B := by
  have hA : CompactlyGeneratedSpace A.obj.obj.right.obj.V := A.obj.property.1
  have hB : WeakHausdorffSpace.{u} B.obj.obj.right.obj.V := B.obj.property.2
  have : T1Space B.obj.obj.right.obj.V := ⟨fun y => by
    have h := hB.isClosed_range (CompHaus.of PUnit.{u + 1}) (ContinuousMap.const _ y)
    rwa [show Set.range (ContinuousMap.const (CompHaus.of PUnit.{u + 1}) y) = {y} from
      Set.range_const] at h⟩
  exact arrows_compactlyGenerated_eq_induced_mappingSpace ⟨A.obj.obj⟩ ⟨B.obj.obj⟩

/-- Composition in `𝒯_G` is continuous along every compact Hausdorff space of parameters when the
first two objects are compactly generated, as all spaces of the source are: continuous families
of arrows `φ k : X ⟶ Y` and `ψ k : Y ⟶ Z` have a continuous composite family. No Hausdorff
hypothesis and no local compactness is needed. -/
theorem arrows_continuous_comp_of_compactlyGeneratedSpace {X Y Z : Based.Arrows G}
    [CompactlyGeneratedSpace X.obj.right.obj.V] [CompactlyGeneratedSpace Y.obj.right.obj.V]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] {φ : K → (X ⟶ Y)}
    {ψ : K → (Y ⟶ Z)} (hφ : Continuous φ) (hψ : Continuous ψ) :
    Continuous fun k => φ k ≫ ψ k := by
  have hΦ : Continuous fun p : K × X.obj.right.obj.V => (φ p.1).1 p.2 :=
    ContinuousMap.continuous_uncurry_of_compactSpace (continuous_subtype_val.comp hφ)
  have hΨ : Continuous fun p : K × Y.obj.right.obj.V => (ψ p.1).1 p.2 :=
    ContinuousMap.continuous_uncurry_of_compactSpace (continuous_subtype_val.comp hψ)
  have h : Continuous fun p : K × X.obj.right.obj.V => (ψ p.1).1 ((φ p.1).1 p.2) :=
    hΨ.comp (continuous_fst.prodMk hΦ)
  exact Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ h) _

/-- The enrichment of the source, for all its spaces: for compactly generated `X` and `Y`,
composition is continuous from the product of the arrow spaces formed among compactly generated
spaces (the k-ification of the product) to the arrow space with its k-ified topology, the
source's `F(X, Z)`. With `arrows_smul_comp` it is a `G`-map. -/
theorem arrows_continuous_comp_compactlyGenerated_of_compactlyGeneratedSpace
    (X Y Z : Based.Arrows G) [CompactlyGeneratedSpace X.obj.right.obj.V]
    [CompactlyGeneratedSpace Y.obj.right.obj.V] :
    @Continuous _ _ (TopologicalSpace.compactlyGenerated.{u} ((X ⟶ Y) × (Y ⟶ Z)))
      (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Z))
      fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  refine @continuous_from_compactlyGenerated _ _ _ (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Z))
    _ fun S g => ?_
  exact (arrows_continuous_compactlyGenerated_iff_of_compactSpace X Z _).mpr
    (arrows_continuous_comp_of_compactlyGeneratedSpace (continuous_fst.comp g.continuous)
      (continuous_snd.comp g.continuous))

/-- The source's `F(X, Y)` is a `G`-space under conjugation: for a compactly generated `X` the
action map `G × F(X, Y) → F(X, Y)` is continuous from the product formed among compactly
generated spaces to the arrow space with its k-ified topology. -/
theorem arrows_continuous_smul_compactlyGenerated [ContinuousInv G] (X Y : Based.Arrows G)
    [CompactlyGeneratedSpace X.obj.right.obj.V] :
    @Continuous _ _ (TopologicalSpace.compactlyGenerated.{u} (G × (X ⟶ Y)))
      (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y)) fun p : G × (X ⟶ Y) => p.1 • p.2 := by
  refine @continuous_from_compactlyGenerated _ _ _ (TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y))
    _ fun S g => ?_
  refine (arrows_continuous_compactlyGenerated_iff_of_compactSpace X Y _).mpr ?_
  have hγ : Continuous fun p : S × X.obj.right.obj.V => (g p.1).1 :=
    continuous_fst.comp (g.continuous.comp continuous_fst)
  have hΦ : Continuous fun p : S × X.obj.right.obj.V => (g p.1).2.1 p.2 :=
    ContinuousMap.continuous_uncurry_of_compactSpace
      (continuous_subtype_val.comp (continuous_snd.comp g.continuous))
  have hX : Continuous fun p : G × X.obj.right.obj.V => Based.act X.obj p.1 p.2 :=
    X.obj.right.property.1
  have hY : Continuous fun p : G × Y.obj.right.obj.V => Based.act Y.obj p.1 p.2 :=
    Y.obj.right.property.1
  have h₁ : Continuous fun p : S × X.obj.right.obj.V => Based.act X.obj (g p.1).1⁻¹ p.2 :=
    hX.comp (hγ.inv.prodMk continuous_snd)
  have h₂ : Continuous fun p : S × X.obj.right.obj.V =>
      (g p.1).2.1 (Based.act X.obj (g p.1).1⁻¹ p.2) :=
    hΦ.comp (continuous_fst.prodMk h₁)
  have h₃ : Continuous fun p : S × X.obj.right.obj.V =>
      Based.act Y.obj (g p.1).1 ((g p.1).2.1 (Based.act X.obj (g p.1).1⁻¹ p.2)) :=
    hY.comp (hγ.prodMk h₂)
  exact Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ h₃) _

end GSpaceSanity

namespace GSpaceSanity

variable {G : Type u} [Group G]

/-- Continuity on morphisms is part of the notion of a continuous `G`-functor: some functor that
commutes with the actions of `G` on morphisms underlies no continuous `G`-functor. On the
category with one object and the real numbers under multiplication as its morphisms, with `G`
acting trivially, the identity functor from the usual topology to the discrete topology of the
morphisms commutes with the actions and is not continuous on morphisms. -/
theorem exists_functor_map_smul_not_continuousGFunctor :
    ∃ (C : Type) (_ : Category.{0} C) (_ : ∀ X Y : C, TopologicalSpace (X ⟶ Y))
      (_ : ∀ X Y : C, MulAction G (X ⟶ Y)) (D : Type) (_ : Category.{0} D)
      (_ : ∀ X Y : D, TopologicalSpace (X ⟶ Y)) (_ : ∀ X Y : D, MulAction G (X ⟶ Y))
      (Φ : C ⥤ D), (∀ (X Y : C) (g : G) (f : X ⟶ Y), Φ.map (g • f) = g • Φ.map f) ∧
        ¬ ∃ F : ContinuousGFunctor G C D, F.toFunctor = Φ := by
  refine ⟨SingleObj ℝ, inferInstance, fun _ _ => (inferInstance : TopologicalSpace ℝ),
    fun _ _ => MulAction.compHom ℝ (1 : G →* ℝ), SingleObj ℝ, inferInstance,
    fun _ _ => (⊥ : TopologicalSpace ℝ), fun _ _ => MulAction.compHom ℝ (1 : G →* ℝ), 𝟭 _,
    fun _ _ _ _ => rfl, ?_⟩
  rintro ⟨⟨Φ, hc, -⟩, rfl⟩
  have hid : @Continuous ℝ ℝ _ ⊥ id := hc (SingleObj.star ℝ) (SingleObj.star ℝ)
  have h0 : @IsOpen ℝ ⊥ {0} := @isOpen_discrete ℝ ⊥ (@DiscreteTopology.mk ℝ ⊥ rfl) {0}
  exact not_isOpen_singleton (0 : ℝ) ((@continuous_def ℝ ℝ _ ⊥ id).1 hid {0} h0)

end GSpaceSanity

namespace GSpaceSanity.Prep

open GSpaceSanity.Smash

/-- The base point of `F(X, Y)`: there is an arrow that is constant at the base point of `Y`, and
it is fixed by the conjugation action, so that the arrows from `X` to `Y` are a based `G`-space.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem exists_arrows_const_smul_eq {G : Type u} [Group G] [TopologicalSpace G]
    (X Y : Based.Arrows G) :
    ∃ c : X ⟶ Y, (∀ x, Based.Arrows.Hom.toContinuousMap c x = Based.pt Y.obj) ∧
      ∀ g : G, g • c = c :=
  ⟨⟨ContinuousMap.const _ (Based.pt Y.obj), rfl⟩, fun _ => rfl,
    fun g => Subtype.ext <| ContinuousMap.ext fun _ => act_pt Y.obj g⟩

/-- Composition is based in each variable: a composite with a constant arrow on either side is
the constant arrow, so that composition factors through the smash product of the arrow spaces.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem arrows_comp_const {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z : Based.Arrows G} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    ((∀ x, Based.Arrows.Hom.toContinuousMap f x = Based.pt Y.obj) →
        ∀ x, Based.Arrows.Hom.toContinuousMap (f ≫ f') x = Based.pt Z.obj) ∧
      ((∀ y, Based.Arrows.Hom.toContinuousMap f' y = Based.pt Z.obj) →
        ∀ x, Based.Arrows.Hom.toContinuousMap (f ≫ f') x = Based.pt Z.obj) :=
  ⟨fun h x => (congrArg f'.1 (h x)).trans f'.2, fun h x => h (f.1 x)⟩

/-- An arrow of `T_{C₂}` that is no `C₂`-map: the generator moves the arrow `S⁰ → (C₂)₊` that
sends the point off the base point to the coset `[e]` of the free orbit (to the arrow that picks
the other coset), and no based `C₂`-map has it as its image, so that the functor
`C₂T ⥤ T_{C₂}` is not full.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem exists_arrow_smul_ne_and_not_ofBased_map :
    ∃ f : (Based.Arrows.ofBased C2).obj S0 ⟶
        (Based.Arrows.ofBased C2).obj (addBasepoint.obj (orbit C2 botC2)),
      Multiplicative.ofAdd (1 : ZMod 2) • f ≠ f ∧
        ¬ ∃ φ : S0 ⟶ addBasepoint.obj (orbit C2 botC2), (Based.Arrows.ofBased C2).map φ = f := by
  refine ⟨⟨⟨Sum.map (fun _ => ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit)) id,
    continuous_const.sumMap continuous_id⟩, rfl⟩, ?_, ?_⟩
  · exact fun h => freeOrbitPlus_prepWitness_act_ne (congrArg
      (fun k : (Based.Arrows.ofBased C2).obj S0 ⟶
          (Based.Arrows.ofBased C2).obj (addBasepoint.obj (orbit C2 botC2)) =>
        Based.Arrows.Hom.toContinuousMap k (Sum.inl PUnit.unit)) h)
  · exact fun hφ => freeOrbitPlus_prepWitness_act_ne (congrArg
      (fun k : (Based.Arrows.ofBased C2).obj S0 ⟶
          (Based.Arrows.ofBased C2).obj (addBasepoint.obj (orbit C2 botC2)) =>
        Based.Arrows.Hom.toContinuousMap k (Sum.inl PUnit.unit))
      ((ofBased_map_exists_iff _).2 hφ (Multiplicative.ofAdd (1 : ZMod 2))))

/-- A natural transformation of continuous `C₂`-functors that is no natural `C₂`-map: on the
constant functor at `(C₂)₊` every arrow `a` of `(C₂)₊` is a natural transformation, and the one
that sends the orbit to `[e]` is not fixed by the generator.
Catalogue: ht-def-natural-g-map. -/
theorem exists_natTrans_not_naturalGMap :
    ∃ (F : ContinuousGFunctor C2 (Based.Arrows C2) (Based.Arrows C2))
      (α : F.toFunctor ⟶ F.toFunctor), ¬ ∃ β : NaturalGMap F F, β.toNatTrans = α := by
  let K : ContinuousGFunctor C2 (Based.Arrows C2) (Based.Arrows C2) :=
    { toFunctor := (Functor.const _).obj freeOrbitPlus_prepWitness
      continuous_map := fun _ _ => continuous_const
      map_smul := fun g _ => (arrows_smul_id g).symm }
  let a : freeOrbitPlus_prepWitness ⟶ freeOrbitPlus_prepWitness :=
    ⟨⟨Sum.map (fun _ => ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit)) id,
      continuous_const.sumMap continuous_id⟩, rfl⟩
  refine ⟨K, { app := fun _ => a
               naturality := fun _ _ _ => (Category.id_comp a).trans (Category.comp_id a).symm },
    ?_⟩
  rintro ⟨β, hβ⟩
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) • a = a := by
    have := β.smul_app freeOrbitPlus_prepWitness (Multiplicative.ofAdd (1 : ZMod 2))
    rw [hβ] at this
    exact this
  have h2 := congrArg (fun k : freeOrbitPlus_prepWitness ⟶ freeOrbitPlus_prepWitness =>
    Based.Arrows.Hom.toContinuousMap k
      (Sum.inl ((QuotientGroup.mk 1 : C2 ⧸ (⊥ : Subgroup C2)), PUnit.unit))) h1
  exact freeOrbitPlus_prepWitness_act_ne h2

end GSpaceSanity.Prep

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- `G`-maps out of the orbit `G/H` are the `H`-fixed points: a point `b` of a `G`-space `B` is
the value at the coset `eH` of a `G`-map `G/H → B` iff every element of `H` fixes `b`. The map
is `aH ↦ a · b`, continuous for the quotient topology of `G/H`; it is the only one
(`orbit_hom_apply`). -/
theorem exists_orbit_hom_apply_one_iff (H : ClosedSubgroup G) (B : ContAction TopCat.{u} G)
    (b : B.obj.V) :
    (∃ φ : orbit G H ⟶ B,
        φ.hom.hom.hom ((QuotientGroup.mk 1 : G ⧸ H.toSubgroup), PUnit.unit) = b) ↔
      ∀ h ∈ H.toSubgroup, (B.obj.ρ h).hom b = b := by
  constructor
  · rintro ⟨φ, rfl⟩ h hh
    rw [← orbit_hom_apply φ h PUnit.unit]
    have e : (QuotientGroup.mk h : G ⧸ H.toSubgroup) = QuotientGroup.mk 1 :=
      QuotientGroup.eq.2 (by simpa using H.toSubgroup.inv_mem hh)
    rw [e]
  · intro hb
    have hwd : ∀ a a' : G, QuotientGroup.leftRel H.toSubgroup a a' →
        (B.obj.ρ a).hom b = (B.obj.ρ a').hom b := fun a a' haa' => by
      have h1 := hb _ (QuotientGroup.leftRel_apply.1 haa')
      have h2 : (B.obj.ρ a').hom b = (B.obj.ρ a).hom ((B.obj.ρ (a⁻¹ * a')).hom b) := by
        change _ = (B.obj.ρ (a⁻¹ * a') ≫ B.obj.ρ a).hom b
        rw [← End.mul_def, ← map_mul, mul_inv_cancel_left]
      rw [h2, h1]
    have hc : Continuous fun a : G => (B.obj.ρ a).hom b :=
      B.property.1.comp (continuous_id.prodMk continuous_const)
    refine ⟨ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun p => Quotient.lift _ hwd p.1,
      (hc.quotient_lift hwd).comp continuous_fst⟩, fun g => ?_⟩, ?_⟩
    · ext ⟨x, v⟩
      induction x using QuotientGroup.induction_on with | H a => ?_
      change (B.obj.ρ (g * a)).hom b = (B.obj.ρ a ≫ B.obj.ρ g).hom b
      rw [← End.mul_def, ← map_mul]
    · change (B.obj.ρ 1).hom b = b
      rw [map_one]
      rfl

end GSpaceSanity

namespace GSpaceSanity.Prep

open GSpaceSanity.Smash

/-- A continuous `C₂`-functor `T_{C₂} → T_{C₂}` that is not the identity: the continuous
`C₂`-functor `plusFunctor_prepWitness` sends every based `C₂`-space `X` to `X₊`, its underlying
`C₂`-space with a new disjoint base point, and every arrow `f` to `f ⊔ id`, the map that is `f`
on `X` and keeps the new point.
Catalogue: ht-def-continuous-g-functor. -/
theorem plusFunctor_prepWitness_obj_map :
    (∀ X : Based.Arrows C2,
        (plusFunctor_prepWitness.toFunctor.obj X).obj = addBasepoint.obj X.obj.right) ∧
      ∀ (X Y : Based.Arrows C2) (f : X ⟶ Y),
        (∀ x : X.obj.right.obj.V,
          Based.Arrows.Hom.toContinuousMap (plusFunctor_prepWitness.toFunctor.map f) (Sum.inl x) =
            Sum.inl (Based.Arrows.Hom.toContinuousMap f x)) ∧
        Based.Arrows.Hom.toContinuousMap (plusFunctor_prepWitness.toFunctor.map f)
          (Sum.inr PUnit.unit) = Sum.inr PUnit.unit :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨fun _ => rfl, rfl⟩⟩

/-- A natural `C₂`-map between two different continuous `C₂`-functors: from `X ↦ X₊` to the
identity functor of `T_{C₂}`, with the collapse `X₊ → X` as components (the identity on `X`, the
new point to the base point of `X`); on the free orbit with a base point added its component is
not injective, so it is no isomorphism.
Catalogue: ht-def-natural-g-map. -/
theorem exists_naturalGMap_addBasepoint_id :
    ∃ α : NaturalGMap plusFunctor_prepWitness idFunctor,
      (∀ (X : Based.Arrows C2) (x : X.obj.right.obj.V),
        Based.Arrows.Hom.toContinuousMap (α.toNatTrans.app X) (Sum.inl x) = x) ∧
      ∀ X : Based.Arrows C2,
        Based.Arrows.Hom.toContinuousMap (α.toNatTrans.app X) (Sum.inr PUnit.unit) =
          Based.pt X.obj :=
  ⟨collapse_prepWitness, fun _ _ => rfl, fun _ => rfl⟩

end GSpaceSanity.Prep

namespace GSpaceSanity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The orbit category has the maps of the orbit category without topology of equivariant
cohomology: forgetting the one-point factor is a bijection on `G`-maps of orbits, and it carries
composition to composition, as the two formulas show. -/
theorem orbitCat_hom_equiv_topOrbitCategory (H K : OrbitCat G) :
    ∃ e : (H ⟶ K) ≃ @Quiver.Hom (TopOrbitCategory G) _ H K,
      ∀ (φ : H ⟶ K) (x : G ⧸ (ClosedSubgroup.toSubgroup H)),
        (e φ).hom.hom.hom x = (φ.hom.hom.hom.hom (x, PUnit.unit)).1 := by
  refine ⟨
    { toFun := fun φ => InducedCategory.homMk
        { hom := TopCat.ofHom ⟨fun x => (φ.hom.hom.hom.hom (x, PUnit.unit)).1,
            continuous_fst.comp (φ.hom.hom.hom.hom.continuous.comp (by fun_prop))⟩
          comm := fun g => by
            ext x
            exact congrArg Prod.fst
              (ConcreteCategory.congr_hom (φ.hom.hom.comm g) (x, PUnit.unit)) }
      invFun := fun ψ => InducedCategory.homMk (ObjectProperty.homMk (X := orbit G H)
        (Y := orbit G K)
        { hom := TopCat.ofHom ⟨fun p => (ψ.hom.hom.hom p.1, PUnit.unit),
            (ψ.hom.hom.hom.continuous.comp continuous_fst).prodMk continuous_const⟩
          comm := fun g => by
            ext ⟨x, u⟩
            exact Prod.ext (ConcreteCategory.congr_hom (ψ.hom.comm g) x :) rfl })
      left_inv := fun φ => ?_
      right_inv := fun ψ => ?_ }, fun φ x => rfl⟩
  · apply InducedCategory.hom_ext; apply ObjectProperty.hom_ext; apply Action.Hom.ext
    ext ⟨x, u⟩
    cases u
    rfl
  · apply InducedCategory.hom_ext; apply Action.Hom.ext
    ext x
    rfl

end GSpaceSanity
