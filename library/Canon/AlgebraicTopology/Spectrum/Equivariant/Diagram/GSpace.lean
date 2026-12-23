import Canon.Topology.Category.CompactlyGenerated.Equivariant
import Canon.AlgebraicTopology.ModelCategory.Equivariant.Family
import Canon.AlgebraicTopology.ModelCategory.Equivariant.Topological


universe u

open CategoryTheory Limits HomotopicalAlgebra unitInterval

namespace TopCat
def addPoint : TopCat.{u} ⥤ TopCat.{u} where
  obj X := of (X ⊕ PUnit.{u + 1})
  map f := ofHom ⟨Sum.map f id, f.hom.continuous.sumMap continuous_id⟩
  map_id _ := by ext (_ | _) <;> rfl
  map_comp _ _ := by ext (_ | _) <;> rfl

def unreducedSuspension : TopCat.{u} ⥤ TopCat.{u} where
  obj X := of (Quot fun a b : (X × I) ⊕ Bool =>
    ∃ (x : X) (e : Bool), a = .inl (x, if e then 1 else 0) ∧ b = .inr e)
  map f := ofHom ⟨Quot.lift (fun a => Quot.mk _ (Sum.map (Prod.map f id) id a))
      (fun _ _ ⟨x, e, ha, hb⟩ => Quot.sound ⟨f x, e, by rw [ha]; rfl, by rw [hb]; rfl⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((f.hom.continuous.prodMap continuous_id).sumMap continuous_id))⟩
  map_id _ := by ext ⟨(⟨_, _⟩ | _)⟩ <;> rfl
  map_comp _ _ := by ext ⟨(⟨_, _⟩ | _)⟩ <;> rfl
end TopCat

namespace ContAction
variable (G : Type u) [Group G] [TopologicalSpace G]

def trivial (X : TopCat.{u}) : ContAction TopCat.{u} G :=
  ⟨Action.trivial G X, ⟨continuous_snd⟩⟩

abbrev point : ContAction TopCat.{u} G := trivial G (TopCat.of PUnit)

abbrev Based := Under (point G)

variable {G}

def addBasepoint : ContAction TopCat.{u} G ⥤ Based G :=
  (TopCat.addPoint.mapContAction G fun X => ⟨by
      have h := X.property.1
      refine ((h.sumMap continuous_snd).comp Homeomorph.prodSumDistrib.continuous).congr ?_
      rintro ⟨g, _ | _⟩ <;> rfl⟩).toUnder _
    (fun _ => ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun _ => .inr PUnit.unit, continuous_const⟩,
      fun _ => rfl⟩)
    fun _ => rfl

namespace Based
def act (X : Based G) (g : G) : C(X.right.obj.V, X.right.obj.V) := (X.right.obj.ρ g).hom

def pt (X : Based G) : X.right.obj.V := X.hom.hom.hom PUnit.unit

variable (G) in
/-- An object of the category `𝒯_G` of based `G`-spaces and arrows: a based `G`-space `obj`. The
type is a copy of `Based G`, so that it can carry the other morphisms: an arrow `X ⟶ Y` is a based
continuous map of the underlying spaces, which need not commute with the actions; the arrows from
`X` to `Y` carry the compact-open topology and the action of `G` by conjugation,
`(g • f) x = g (f (g⁻¹ x))`.

See more: mandell-may-equivariant-orthogonal p.33
Convention: the objects of `𝒯_G`; the arrows with their composition, the topology of `F(A, B)` (compact-open, not k-ified) and the conjugation action are the instances `Category`, `TopologicalSpace (X ⟶ Y)`, `MulAction G (X ⟶ Y)` on this type. `G` is any topological group, the spaces any spaces. -/
structure Arrows where
  obj : Based G

instance : Category (Arrows G) where
  Hom X Y := {f : C(X.obj.right.obj.V, Y.obj.right.obj.V) // f (pt X.obj) = pt Y.obj}
  id _ := ⟨.id _, rfl⟩
  comp f g := ⟨g.1.comp f.1, by rw [ContinuousMap.comp_apply, f.2, g.2]⟩

instance (X Y : Arrows G) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace {f : C(_, _) // f (pt X.obj) = pt Y.obj})

instance (X Y : Arrows G) : MulAction G (X ⟶ Y) where
  smul g f := ⟨(act Y.obj g).comp (f.1.comp (act X.obj g⁻¹)), by
    have hX := ConcreteCategory.congr_hom (X.obj.hom.hom.comm g⁻¹) PUnit.unit
    have hY := ConcreteCategory.congr_hom (Y.obj.hom.hom.comm g) PUnit.unit
    change act Y.obj g (f.1 (act X.obj g⁻¹ (pt X.obj))) = pt Y.obj
    erw [← hX]
    change act Y.obj g (f.1 (pt X.obj)) = pt Y.obj
    rw [f.2]
    exact hY.symm⟩
  one_smul f := Subtype.ext <| ContinuousMap.ext fun x => by
    change act Y.obj 1 (f.1 (act X.obj 1⁻¹ x)) = f.1 x
    simp only [act, inv_one, Action.ρ_one, TopCat.hom_id, ContinuousMap.id_apply]
  mul_smul g h f := Subtype.ext <| ContinuousMap.ext fun x => by
    change act Y.obj (g * h) (f.1 (act X.obj (g * h)⁻¹ x)) =
      act Y.obj g (act Y.obj h (f.1 (act X.obj h⁻¹ (act X.obj g⁻¹ x))))
    simp only [act, map_mul, mul_inv_rev, End.mul_def, TopCat.hom_comp, ContinuousMap.comp_apply]

namespace Arrows

def Hom.toContinuousMap {X Y : Arrows G} (f : X ⟶ Y) : C(X.obj.right.obj.V, Y.obj.right.obj.V) :=
  f.1

variable (G) in
def ofBased : Based G ⥤ Arrows G where
  obj X := ⟨X⟩
  map f := ⟨f.right.hom.hom.hom, ConcreteCategory.congr_hom (Under.w f) PUnit.unit⟩

variable (G) in
def forgetAction : Arrows G ⥤ Under (TopCat.of PUnit.{u + 1}) where
  obj X := Under.mk (TopCat.ofHom (ContinuousMap.const _ (pt X.obj)))
  map f := Under.homMk (TopCat.ofHom (Hom.toContinuousMap f)) (by ext; exact f.2)


@[ext]
theorem hom_ext {X Y : Arrows G} {f f' : X ⟶ Y}
    (h : ∀ x, Hom.toContinuousMap f x = Hom.toContinuousMap f' x) : f = f' :=
  Subtype.ext (ContinuousMap.ext h)

end Arrows
end Based

end ContAction

namespace CategoryTheory
variable (G : Type u) [Group G] [TopologicalSpace G]

structure ContinuousGFunctor (C : Type*) [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    [∀ X Y : C, MulAction G (X ⟶ Y)] (D : Type*) [Category D]
    [∀ X Y : D, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, MulAction G (X ⟶ Y)] extends C ⥤ D where
  continuous_map (X Y : C) : Continuous (toFunctor.map : (X ⟶ Y) → _)
  map_smul {X Y : C} (g : G) (f : X ⟶ Y) : toFunctor.map (g • f) = g • toFunctor.map f

variable {G} {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  [∀ X Y : C, MulAction G (X ⟶ Y)] {D : Type*} [Category D]
  [∀ X Y : D, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, MulAction G (X ⟶ Y)]

structure NaturalGMap (F F' : ContinuousGFunctor G C D) extends
    NatTrans F.toFunctor F'.toFunctor where
  smul_app (X : C) (g : G) : g • app X = app X
end CategoryTheory

def ClosedSubgroup.familyNotContaining {G : Type u} [Group G] [TopologicalSpace G]
    (N : Subgroup G) : Set (ClosedSubgroup G) :=
  {H | ¬ N ≤ H.toSubgroup}

namespace ContAction
variable (G : Type u) [Group G] [TopologicalSpace G]

def collapseCofiber [LocallyCompactSpace G] (E : ContAction TopCat.{u} G) : Based G :=
  Under.mk (Y := ⟨(TopCat.unreducedSuspension.mapAction G).obj E.obj, ⟨by
      have key (X : TopCat.{u}) (ρ : G → (X ⟶ X)) (hρ : Continuous fun p : G × X => ρ p.1 p.2) :
          Continuous fun p : G × TopCat.unreducedSuspension.obj X =>
            TopCat.unreducedSuspension.map (ρ p.1) p.2 := by
        refine Topology.IsQuotientMap.continuous_lift_prod_right isQuotientMap_quot_mk ?_
        refine (continuous_quot_mk.comp (((hρ.comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)).sumMap
            continuous_snd |>.comp Homeomorph.prodSumDistrib.continuous)).congr ?_
        rintro ⟨g, ⟨x, t⟩ | b⟩ <;> rfl
      exact key _ _ E.property.1⟩⟩)
    (ObjectProperty.homMk
      ⟨TopCat.ofHom (ContinuousMap.const _ (Quot.mk _ (.inr true))), fun _ => rfl⟩)

def cylinderEnd (t : I) : point G ⟶ trivial G (TopCat.of (ULift.{u} I)) :=
  ObjectProperty.homMk ⟨TopCat.ofHom (ContinuousMap.const _ (ULift.up t)), fun _ => rfl⟩

variable {G}







variable {V : Type*} [Category V] {FV : V → V → Type*} {CV : V → Type*}
  [∀ X Y, FunLike (FV X Y) (CV X) (CV Y)] [ConcreteCategory V FV] [HasForget₂ V TopCat]
  [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) V] [HasPullbacks V]
  [CategoryWithWeakEquivalences V] [CategoryWithFibrations V]

def IsHomotopyPullback {D E A B : ContAction V G} (g : D ⟶ E) (p : D ⟶ A) (q : E ⟶ B)
    (f : A ⟶ B) : Prop :=
  familyFibrations V G Set.univ p ∧ familyFibrations V G Set.univ q ∧
    ∃ h : p.hom ≫ f.hom = g.hom ≫ q.hom, ∀ H : ClosedSubgroup G,
      weakEquivalences V ((Action.fixedPointsFunctor V H.toSubgroup).map (pullback.lift _ _ h))

variable (G) [ContinuousMul G]

/-- The orbit `G/H` of a closed subgroup `H`: the coset space with the quotient topology, on which
`G` acts by left translation, as a `G`-space.

See more: mandell-may-equivariant-orthogonal p.43 -/
noncomputable def orbit (H : ClosedSubgroup G) : ContAction TopCat.{u} G :=
  (orbitProd H.toSubgroup).obj (TopCat.of PUnit)

/-- The category of orbits without its topology: one object for each closed subgroup `H`, standing
for `G/H`, and as morphisms the `G`-maps of orbits. -/
abbrev Orbits := InducedCategory (ContAction TopCat.{u} G) (orbit G)

variable {G}

/-- The topology on `G`-maps of orbits of the space of all continuous maps. -/
noncomputable instance Orbits.instTopologicalSpaceHom (H K : Orbits G) :
    TopologicalSpace (H ⟶ K) :=
  .induced (fun φ : H ⟶ K => φ.hom.hom.hom.hom) inferInstance

/-- A `G`-map out of `G/H` is `gH ↦ g · φ(eH)`, so evaluation of such maps is jointly continuous,
`G → G/H` being open. -/
theorem continuous_orbit_eval (H : ClosedSubgroup G) (Z : ContAction TopCat.{u} G) :
    Continuous fun p : {f : C((orbit G H).obj.V, Z.obj.V) //
      ∃ φ : orbit G H ⟶ Z, φ.hom.hom.hom = f} × (orbit G H).obj.V => p.1.1 p.2 := by
  let S := {f : C((orbit G H).obj.V, Z.obj.V) // ∃ φ : orbit G H ⟶ Z, φ.hom.hom.hom = f}
  let q : S × G → S × ((G ⧸ H.toSubgroup) × PUnit.{u + 1}) :=
    Prod.map id fun g => (QuotientGroup.mk g, PUnit.unit)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.id.prodMap ((Homeomorph.prodPUnit _).symm.isOpenQuotientMap.comp
      QuotientGroup.isOpenQuotientMap_mk)
  refine hq.continuous_comp_iff.1 ?_
  refine Continuous.congr (f := fun p : S × G => (Z.obj.ρ p.2).hom
    (p.1.1 ((QuotientGroup.mk 1 : G ⧸ H.toSubgroup), PUnit.unit))) ?_ ?_
  · exact Z.property.1.comp (continuous_snd.prodMk ((continuous_eval_const _).comp
      (continuous_subtype_val.comp continuous_fst)))
  · rintro ⟨⟨f, φ, rfl⟩, g⟩
    have h := ConcreteCategory.congr_hom (φ.hom.comm g)
      ((QuotientGroup.mk 1 : G ⧸ H.toSubgroup), PUnit.unit)
    change φ.hom.hom.hom ((QuotientGroup.mk (g * 1) : G ⧸ H.toSubgroup), PUnit.unit) = _ at h
    rw [mul_one] at h
    exact h.symm

theorem Orbits.continuous_eval (H K : Orbits G) :
    Continuous fun p : (H ⟶ K) × (orbit G H).obj.V => p.1.hom.hom.hom.hom p.2 :=
  (continuous_orbit_eval H (orbit G K)).comp
    (((continuous_induced_dom (f := fun φ : H ⟶ K => φ.hom.hom.hom.hom)).subtype_mk
      fun φ => ⟨φ.hom, rfl⟩).prodMap continuous_id)

/-- Composition of `G`-maps of orbits is continuous. -/
theorem Orbits.continuous_comp (H K L : Orbits G) :
    Continuous fun p : (H ⟶ K) × (K ⟶ L) => p.1 ≫ p.2 :=
  continuous_induced_rng.2 <| ContinuousMap.continuous_of_continuous_uncurry _ <|
    (Orbits.continuous_eval K L).comp ((continuous_snd.comp continuous_fst).prodMk
      ((Orbits.continuous_eval H K).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

/-- The structure of a topological category on a type of objects: a category, a topology on each
set of morphisms and the continuity of composition. -/
abbrev TopologicalCatStr (α : Type u) :=
  Σ' (_ : Category.{u} α), { _t : ∀ X Y : α, TopologicalSpace (X ⟶ Y) //
    ∀ X Y Z : α, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 }

variable (G) in
/-- The orbit category `GO`, a topological category: one object for each closed subgroup `H`,
standing for the orbit `G/H`, as morphisms the `G`-maps of orbits with the subspace topology of
the space of all continuous maps, and composition continuous.

See more: mandell-may-equivariant-orthogonal p.43
Convention: `GO(G/H, G/K)` has the compact-open topology, not k-ified; it is that of `(G/K)^H`. -/
noncomputable abbrev OrbitCat : Bundled.{u} TopologicalCatStr.{u} :=
  ⟨Orbits G, inferInstance, fun _ _ => inferInstance, Orbits.continuous_comp⟩

variable (G) in
/-- A diagram of based spaces on the orbits is continuous when each
`GO(G/H, G/K) × D(G/K) → D(G/H)` is. -/
def IsContinuousDiagram : ObjectProperty ((OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{u + 1})) :=
  fun D => ∀ H K : OrbitCat G,
    Continuous fun p : (H ⟶ K) × (D.obj (Opposite.op K)).right => (D.map p.1.op).right p.2

variable (G) in
/-- The category `GO^op 𝒯` of `GO^op`-spaces: the continuous diagrams. -/
abbrev OrbitSpace := (IsContinuousDiagram G).FullSubcategory

noncomputable def Based.orbitPt (A : Based G) (H : ClosedSubgroup G) : orbit G H ⟶ A.right :=
  ObjectProperty.homMk ⟨TopCat.ofHom (ContinuousMap.const _ PUnit.unit), fun _ => rfl⟩ ≫ A.hom

noncomputable def Based.orbitMaps (A : Based G) (H : ClosedSubgroup G) : TopCat.{u} :=
  TopCat.of {f : C((orbit G H).obj.V, A.right.obj.V) //
    ∃ φ : orbit G H ⟶ A.right, φ.hom.hom.hom = f}

variable (G) in
/-- The diagram functor before its continuity is recorded. -/
noncomputable def Based.orbitMapsFunctor :
    Based G ⥤ (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{u + 1}) where
  obj A :=
    { obj H := Under.mk (TopCat.ofHom (ContinuousMap.const _
        (⟨_, orbitPt A H.unop, rfl⟩ : orbitMaps A H.unop)))
      map φ := Under.homMk (TopCat.ofHom ⟨Subtype.map (·.comp φ.unop.hom.hom.hom.hom)
          fun _ ⟨χ, hχ⟩ => ⟨φ.unop.hom ≫ χ, by rw [← hχ]; rfl⟩,
        (ContinuousMap.continuous_precomp _).subtype_map _⟩) rfl
      map_id _ := rfl
      map_comp _ _ := rfl }
  map ψ :=
    { app _ := Under.homMk (TopCat.ofHom ⟨Subtype.map (ψ.right.hom.hom.hom.comp ·)
          fun _ ⟨χ, hχ⟩ => ⟨χ ≫ ψ.right, by rw [← hχ]; rfl⟩,
        (ContinuousMap.continuous_postcomp _).subtype_map _⟩)
        (TopCat.ext fun _ => Subtype.ext <| ContinuousMap.ext fun _ =>
          ConcreteCategory.congr_hom (Under.w ψ) PUnit.unit) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem Based.isContinuousDiagram_orbitMaps (A : Based G) :
    IsContinuousDiagram G ((Based.orbitMapsFunctor G).obj A) := fun H K =>
  Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry
    (fun p : (H ⟶ K) × orbitMaps A K => p.2.1.comp p.1.hom.hom.hom.hom)
    ((continuous_orbit_eval K A.right).comp ((continuous_snd.comp continuous_fst).prodMk
      ((Orbits.continuous_eval H K).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))) _

variable (G) in
/-- The fixed-point diagram functor `Φ` from based `G`-spaces to `GO^op`-spaces: at `G/H` it takes
the space of `G`-maps from `G/H` to the based `G`-space, based at the constant map, which is the
fixed-point space of `H` by evaluation at the coset of `e`; a map of orbits acts by precomposition.

See more: mandell-may-equivariant-orthogonal p.43
Convention: a `GO^op`-space is a functor `D` for which every `GO(G/H, G/K) × D(G/K) → D(G/H)` is continuous; spaces are any spaces, products and mapping spaces are not k-ified. `A^H` is taken as the space of `G`-maps `G/H → A`, to which it is homeomorphic. -/
noncomputable def Based.fixedPointDiagram : Based G ⥤ OrbitSpace G :=
  (IsContinuousDiagram G).lift (Based.orbitMapsFunctor G) Based.isContinuousDiagram_orbitMaps

variable [T1Space G]

def freeOrbit : OrbitCat G :=
  (⟨⊥, by
    change IsClosed ((⊥ : Subgroup G) : Set G); rw [Subgroup.coe_bot]; exact isClosed_singleton⟩ :
    ClosedSubgroup G)

def rightTranslate (g : G) : G ⧸ (⊥ : Subgroup G) → G ⧸ (⊥ : Subgroup G) :=
  Quotient.map' (· * g) fun a b h => by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_bot, inv_mul_eq_one] at h ⊢
    rw [h]

noncomputable def orbitRightTranslate (g : G) : (freeOrbit : OrbitCat G) ⟶ freeOrbit :=
  InducedCategory.homMk (ObjectProperty.homMk (X := orbit G freeOrbit)
    (Y := orbit G freeOrbit) ⟨TopCat.ofHom
    ⟨Prod.map (rightTranslate g) id, ((continuous_mul_const g).quotient_map' _).prodMap
      continuous_id⟩, fun h => by
    ext ⟨x, _⟩
    induction x using QuotientGroup.induction_on
    exact Prod.ext (congrArg QuotientGroup.mk (mul_assoc h _ g)) rfl⟩)

theorem continuous_orbitRightTranslate :
    Continuous fun g : G => orbitRightTranslate g := by
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
  refine Continuous.comp (g := fun p : G × (G ⧸ (⊥ : Subgroup G)) => rightTranslate p.1 p.2) ?_
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  refine (IsOpenQuotientMap.id.prodMap
    QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff.1 ?_
  exact QuotientGroup.continuous_mk.comp (continuous_snd.mul continuous_fst)

noncomputable def Based.freeOrbitEvalAction
    (D : (OrbitCat G)ᵒᵖ ⥤ Under (TopCat.of PUnit.{u + 1})) : Action TopCat.{u} G :=
  ⟨(D.obj (.op freeOrbit)).right,
    { toFun g := (D.map (orbitRightTranslate g).op).right
      map_one' := by
        have : orbitRightTranslate (1 : G) = 𝟙 _ := by
          apply InducedCategory.hom_ext; apply ObjectProperty.hom_ext; apply Action.Hom.ext
          ext ⟨x, _⟩
          induction x using QuotientGroup.induction_on
          exact Prod.ext (congrArg QuotientGroup.mk (mul_one _)) rfl
        rw [this, op_id, D.map_id]
        rfl
      map_mul' g h := by
        have : orbitRightTranslate (g * h) = orbitRightTranslate g ≫ orbitRightTranslate h := by
          apply InducedCategory.hom_ext; apply ObjectProperty.hom_ext; apply Action.Hom.ext
          ext ⟨x, _⟩
          induction x using QuotientGroup.induction_on
          exact Prod.ext (congrArg QuotientGroup.mk (mul_assoc _ g h).symm) rfl
        rw [this, op_comp, D.map_comp, Under.comp_right, End.mul_def] }⟩

noncomputable def Based.freeOrbitEvalObj (D : OrbitSpace G) : Based G :=
  Under.mk (Y := ⟨freeOrbitEvalAction D.obj, ⟨(D.property freeOrbit freeOrbit).comp
      (continuous_orbitRightTranslate.prodMap continuous_id)⟩⟩)
    (ObjectProperty.homMk ⟨(D.obj.obj (.op freeOrbit)).hom, fun g => by
      change (D.obj.obj (.op freeOrbit)).hom = _
      exact (Under.w (D.obj.map (orbitRightTranslate g).op)).symm⟩)

variable (G) in
/-- The functor `Λ` from `GO^op`-spaces to based `G`-spaces: the value at the free orbit `G/e`, on
which `g` acts by the right translation `x ↦ x g` of `G/e`; the action is jointly continuous.

See more: mandell-may-equivariant-orthogonal p.43
Convention: `GO^op`-spaces are as for `ContAction.Based.fixedPointDiagram`; `g` is sent to the map induced by `x ↦ x g`, so that this is a left action. -/
noncomputable def Based.freeOrbitEval : OrbitSpace G ⥤ Based G where
  obj := freeOrbitEvalObj
  map η := Under.homMk (ObjectProperty.homMk ⟨(η.hom.app _).right, fun g =>
      congrArg (·.right) (η.hom.naturality (orbitRightTranslate g).op)⟩)
    (by apply ObjectProperty.hom_ext; ext1; exact Under.w (η.hom.app _))

variable (G)

noncomputable def generatingCofibrations : MorphismProperty (Based G) :=
  MorphismProperty.ofHoms fun p : ℕ × ClosedSubgroup G =>
    addBasepoint.map ((orbitProd p.2.toSubgroup).map (TopCat.diskBoundaryInclusion.{u} p.1))

noncomputable def generatingAcyclicCofibrations : MorphismProperty (Based G) :=
  MorphismProperty.ofHoms fun p : ℕ × ClosedSubgroup G =>
    addBasepoint.map ((orbitProd p.2.toSubgroup).map (TopCat.diskCylinderInclusion.{u} p.1))
end ContAction
