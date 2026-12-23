import Canon.AlgebraicTopology.TQFT.Extended.MultiplicativeCohomology
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Sanity
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMod

open CategoryTheory Limits Opposite Simplicial unitInterval DeltaGenerated
open CategoryTheory.NFoldSimplicialObject

noncomputable section

/-- Segal's `Γ^op`, as in the module. -/
local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

namespace MultiplicativeCohomologySanity

/-- The one-point space. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The two-point discrete space. -/
abbrev two : DeltaGenerated.{0} := DeltaGenerated.of (PUnit.{1} ⊕ PUnit.{1})

/-- The line `Fin 1 → ℝ`. -/
abbrev line : DeltaGenerated.{0} := DeltaGenerated.of (Fin 1 → ℝ)

/-- The empty space. -/
abbrev emp : DeltaGenerated.{0} := TopCat.toDeltaGenerated.obj (TopCat.of PEmpty.{1})

/-- The map from the point picking `v`. -/
def pick {V : DeltaGenerated.{0}} (v : V) : pt ⟶ V :=
  ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => v, continuous_const⟩)

/-- The map to the point. -/
def toPt (V : DeltaGenerated.{0}) : V ⟶ pt :=
  ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩)

/-- Picking a point and then mapping to the point is the identity of the point. -/
theorem pick_toPt {V : DeltaGenerated.{0}} (v : V) : pick v ≫ toPt V = 𝟙 pt :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))

/-- The section of the constant diagram `V → pt` with value `v`. -/
def constSection {J : Type} [Category J] {V : DeltaGenerated.{0}} (v : V) :
    SectionSpace ((Functor.const J).map (toPt V)) :=
  ⟨(Functor.const J).map (pick v), by
    rw [← CategoryTheory.Functor.map_comp, pick_toPt, CategoryTheory.Functor.map_id]⟩

/-- The constant Γ-object of n-fold simplicial spaces with value `V`. -/
abbrev gammaConst (n : ℕ) (V : DeltaGenerated.{0}) :
    Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{0} :=
  (Functor.const _).obj ((Functor.const _).obj V)

/-- A map of constant Γ-objects. -/
abbrev gammaMap (n : ℕ) {V W : DeltaGenerated.{0}} (φ : V ⟶ W) :
    gammaConst n V ⟶ gammaConst n W :=
  (Functor.const _).map ((Functor.const _).map φ)

/-- A space with at most one point has trivial homotopy groups. -/
theorem homotopyGroup_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X] (N : Type*)
    (x : X) : Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => congrArg _ (Subtype.ext
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- If every map from a cube is constant, the homotopy groups are trivial. -/
theorem homotopyGroup_subsingleton_of_const {X : Type*} [TopologicalSpace X] (x : X) (N : Type*)
    [Nonempty N] (h : ∀ p : C(N → I, X), ∀ a b, p a = p b) :
    Subsingleton (HomotopyGroup N X x) := by
  have hb : (fun _ => 0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => congrArg _ (Subtype.ext
    (ContinuousMap.ext fun y => by rw [h p.1 y _, h q.1 y _, p.2 _ hb, q.2 _ hb]))⟩

/-- A discrete space has trivial homotopy groups in positive degree. -/
theorem homotopyGroup_subsingleton_of_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (x : X) (i : ℕ) (hi : 0 < i) : Subsingleton (HomotopyGroup.Pi i X x) :=
  haveI : Nonempty (Fin i) := ⟨⟨0, hi⟩⟩
  homotopyGroup_subsingleton_of_const x _ fun p _ _ => PreconnectedSpace.constant inferInstance
    p.continuous

/-- A discrete space is Delta-generated. -/
instance (priority := 100) deltaGeneratedSpace_of_discrete {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] : DeltaGeneratedSpace Y :=
  ⟨continuous_of_discreteTopology⟩

/-- The pushforward `A^l → A^{l'}` along a pointed map: sum over fibres. -/
def gammaPush {A : Type} [AddCommMonoid A] {l l' : ℕ} (f : Option (Fin l) → Option (Fin l'))
    (a : Fin l → A) : Fin l' → A :=
  fun j => ∑ i with f (some i) = some j, a i

theorem gammaPush_id {A : Type} [AddCommMonoid A] {l : ℕ} (a : Fin l → A) :
    gammaPush id a = a := by
  funext j
  simp [gammaPush, Finset.sum_filter]

theorem gammaPush_comp {A : Type} [AddCommMonoid A] {l l' l'' : ℕ}
    (f : Option (Fin l) → Option (Fin l')) (g : Option (Fin l') → Option (Fin l''))
    (hg : g none = none) (a : Fin l → A) :
    gammaPush (g ∘ f) a = gammaPush g (gammaPush f a) := by
  funext k
  simp only [gammaPush, Finset.sum_filter, Function.comp_apply]
  have e : ∀ j : Fin l', (if g (some j) = some k then
      ∑ i, (if f (some i) = some j then a i else 0) else 0) =
      ∑ i, if g (some j) = some k then (if f (some i) = some j then a i else 0) else 0 :=
    fun j => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h : f (some i) with _ | j0
  · simp [hg]
  · simp only [Option.some.injEq, eq_comm (a := j0)]
    rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (by simp)]
    simp

/-- The Γ-object of a discrete commutative monoid `A`: `⟨l⟩ ↦ A^l` (levelwise constant). -/
def gammaObj (n : ℕ) (A : Type) [AddCommMonoid A] [TopologicalSpace A] [DiscreteTopology A] :
    Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{0} where
  obj l := (Functor.const _).obj (DeltaGenerated.of (Fin l → A))
  map f := (Functor.const _).map (ObjectProperty.homMk (TopCat.ofHom
    ⟨gammaPush f.hom.toFun, continuous_of_discreteTopology⟩))
  map_id _ := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun a => gammaPush_id a)))
  map_comp f g := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun a => gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point a)))

/-- The map of Γ-objects induced by an additive map. -/
def gammaHom (n : ℕ) {A B : Type} [AddCommMonoid A] [TopologicalSpace A] [DiscreteTopology A]
    [AddCommMonoid B] [TopologicalSpace B] [DiscreteTopology B] (φ : A →+ B) :
    gammaObj n A ⟶ gammaObj n B where
  app _ := (Functor.const _).map (ObjectProperty.homMk (TopCat.ofHom
    ⟨fun a => φ ∘ a, continuous_of_discreteTopology⟩))
  naturality _ _ f := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun a => funext fun j => by
      change φ (gammaPush f.hom.toFun a j) = gammaPush f.hom.toFun (φ ∘ a) j
      exact map_sum φ _ _)))

/-- The collapse map `δ_i : ⟨l⟩ → ⟨1⟩` acts on `A^l` as the `i`-th coordinate. -/
theorem gammaPush_collapse {A : Type} [AddCommMonoid A] {l : ℕ} (i : Fin l) (a : Fin l → A) :
    gammaPush (l' := 1) (fun x => x.bind fun j => if j = i then some 0 else none) a =
      fun _ => a i := by
  funext j
  rw [Subsingleton.elim j 0]
  simp [gammaPush, Finset.sum_filter]

/-- A map of Delta-generated spaces with a continuous two-sided inverse is a weak homotopy
equivalence. -/
theorem weakHomotopyEquivalences_of_inverse {X Y : DeltaGenerated.{0}} (f : X ⟶ Y)
    (g : C(Y, X)) (hgf : ∀ x, g (f.hom.hom x) = x) (hfg : ∀ y, f.hom.hom (g y) = y) :
    weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun N x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨γ⟩ := (Quotient.exact h : Joined (f.hom.hom a) (f.hom.hom b)).map g.continuous
    exact ZerothHomotopy.sound ((hgf a ▸ hgf b ▸ γ))
  · obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
  · induction a using Quotient.inductionOn with | _ p => ?_
    induction b using Quotient.inductionOn with | _ q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hp : g.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun _ => hgf _
    have hq : g.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun _ => hgf _
    exact Quotient.sound ⟨hp ▸ hq ▸ H.compContinuousMap g⟩
  · induction b using Quotient.inductionOn with | _ p => ?_
    refine ⟨Quotient.mk _ ⟨g.comp p.1, fun t ht => by
      rw [ContinuousMap.comp_apply, p.2 t ht, hgf]⟩, congrArg _ (Subtype.ext
        (ContinuousMap.ext fun _ => hfg _))⟩

/-- The Delta-generated coreflection of a discrete space is discrete. -/
instance discreteTopology_withGeneratedByTopology {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] :
    DiscreteTopology (Topology.WithGeneratedByTopology X Y) :=
  ⟨eq_bot_of_singletons_open fun _ => Topology.WithGeneratedByTopology.isOpen_iff.2
    fun _ f => (isOpen_discrete _).preimage f.continuous⟩

/-- A map out of a discrete space (given by an explicit witness) is continuous. -/
theorem continuous_of_discrete {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (h : DiscreteTopology A) (f : A → B) : Continuous f :=
  continuous_of_discreteTopology

/-- The Delta-generated coreflection of a map with a continuous two-sided inverse is a weak
homotopy equivalence. -/
theorem weakHomotopyEquivalences_toDeltaGenerated {A B : TopCat.{0}} (f : A ⟶ B) (g : C(B, A))
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) :
    weakHomotopyEquivalences (TopCat.toDeltaGenerated.map f) :=
  weakHomotopyEquivalences_of_inverse _ (TopCat.toDeltaGenerated.map (TopCat.ofHom g)).hom.hom
    hgf hfg

/-- The constant n-fold simplicial space at a discrete space is a complete n-fold Segal space
(an (∞,n)-category with only identity morphisms). -/
theorem isCompleteSegalSpace_const {n : ℕ} (V : DeltaGenerated.{0}) (hV : DiscreteTopology V.obj) :
    NFoldSimplicialObject.IsCompleteSegalSpace
      ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj V) := by
  refine ⟨⟨fun p k m => ?_, fun p k k' => ?_⟩,
    fun p k => ⟨fun x => NFoldSegalSanity.isInvertible_σ _ x, ?_⟩⟩
  · refine weakHomotopyEquivalences_toDeltaGenerated _
      ⟨fun e => e.1.1 0, (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)⟩
      (fun _ => rfl) (fun e => ?_)
    obtain ⟨⟨e, γ⟩, he⟩ := e
    have hγ : ∀ i t, γ i t = γ i 0 := fun i t =>
      @PreconnectedSpace.constant _ _ _ _ hV inferInstance _ (γ i).continuous _ _
    have he' : ∀ j, e j = e 0 := fun j => by
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih => exact ((he i).2.symm.trans ((hγ i 1).trans (he i).1)).trans ih
    exact Subtype.ext (Prod.ext (funext fun i => (he' i).symm) (funext fun i =>
      ContinuousMap.ext fun t => ((hγ i t).trans ((he i).1.trans (he' _))).symm))
  · exact weakHomotopyEquivalences_of_inverse _ (ContinuousMap.id _) (fun _ => rfl) (fun _ => rfl)
  · exact weakHomotopyEquivalences_toDeltaGenerated _ ⟨Subtype.val, continuous_subtype_val⟩
      (fun _ => rfl) (fun _ => rfl)

/-- The zero coefficient system `K = C`, of every degree `m` (its fibres are points). -/
def idSystem {n : ℕ} (C : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{0}) (m : ℕ) :
    MultiplicativeCoefficients C m where
  total := C
  proj := 𝟙 C
  zero := 𝟙 C
  zero_proj := Category.comp_id _
  fibration _ _ _ _ H hH := ⟨H, fun c => hH c, ContinuousMap.ext fun _ => rfl⟩
  fibre_homotopyGroup l k x _ _ _ _ :=
    haveI : Subsingleton {y : (C.obj l).obj k // (((𝟙 C : C ⟶ C).app l).app k).hom.hom y = x} :=
      ⟨fun a b => Subtype.ext (show a.1 = b.1 from a.2.trans b.2.symm)⟩
    homotopyGroup_subsingleton _ _
  fibre_pathConnected _ l k x :=
    haveI : Subsingleton {y : (C.obj l).obj k // (((𝟙 C : C ⟶ C).app l).app k).hom.hom y = x} :=
      ⟨fun a b => Subtype.ext (show a.1 = b.1 from a.2.trans b.2.symm)⟩
    ⟨⟨⟨x, rfl⟩⟩, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩
  fibre_comm _ l k x y _ _ :=
    haveI : Subsingleton {y : (C.obj l).obj k // (((𝟙 C : C ⟶ C).app l).app k).hom.hom y = x} :=
      ⟨fun a b => Subtype.ext (show a.1 = b.1 from a.2.trans b.2.symm)⟩
    (homotopyGroup_subsingleton (Fin 1) y).elim _ _
  special _ _ x := weakHomotopyEquivalences_of_inverse _
    ⟨fun _ => ⟨x, rfl⟩, continuous_const⟩ (fun y => Subtype.ext (show x = y.1 from y.2.symm))
    (fun z => funext fun i => Subtype.ext (z i).2.symm)
  complete _ h := h

/-- A discrete-topology witness for the two-point space. -/
instance : DiscreteTopology two.obj := inferInstanceAs (DiscreteTopology (PUnit.{1} ⊕ PUnit.{1}))

/-- The first projection `ℤ/2 × ℤ/2 → ℤ/2` on Γ-objects, with zero section `a ↦ (a, 0)`:
`K(ℤ/2, 0)` over the discrete Γ-object of `ℤ/2`. -/
def z2System (n : ℕ) : MultiplicativeCoefficients (gammaObj n (ZMod 2)) 0 where
  total := gammaObj n (ZMod 2 × ZMod 2)
  proj := gammaHom n (AddMonoidHom.fst _ _)
  zero := gammaHom n (AddMonoidHom.inl _ _)
  zero_proj := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))))
  fibration l k _ g H hH := by
    have : DiscreteTopology (((gammaObj n (ZMod 2)).obj l).obj k).obj :=
      inferInstanceAs (DiscreteTopology (Fin l → ZMod 2))
    exact ⟨g.comp ContinuousMap.fst, fun _ => rfl, ContinuousMap.ext fun c =>
      (hH c.1).symm.trans (PreconnectedSpace.constant inferInstance
        (H.continuous.comp (Continuous.prodMk_right c.1)) (x := 0) (y := c.2))⟩
  fibre_homotopyGroup l k _ i hi _ y :=
    haveI : DiscreteTopology (((gammaObj n (ZMod 2 × ZMod 2)).obj l).obj k).obj :=
      inferInstanceAs (DiscreteTopology (Fin l → ZMod 2 × ZMod 2))
    homotopyGroup_subsingleton_of_discrete y i hi
  fibre_pathConnected h := absurd h (by omega)
  fibre_comm h := absurd h (by omega)
  special l k x := by
    have hd : DiscreteTopology (Topology.WithGeneratedByTopology (fun n : ℕ => Fin n → ℝ)
        ((i : Fin l) → {y : Fin 1 → ZMod 2 × ZMod 2 // Prod.fst ∘ y =
          gammaPush (fun x => x.bind fun j => if j = i then some 0 else none) x})) :=
      inferInstance
    refine weakHomotopyEquivalences_of_inverse _ ⟨fun z => ⟨fun i => (z i).1 0, funext fun i =>
      (congrFun (z i).2 0).trans (congrFun (gammaPush_collapse i x) 0)⟩,
        ⟨fun _ _ => @isOpen_discrete _ _ hd _⟩⟩ (fun y => ?_) (fun z => ?_)
    · exact Subtype.ext (funext fun i => congrFun (gammaPush_collapse i y.1) 0)
    · exact funext fun i => Subtype.ext (funext fun t => by
        rw [Subsingleton.elim t 0]
        exact congrFun (gammaPush_collapse i _) 0)
  complete l _ := isCompleteSegalSpace_const _
    (inferInstanceAs (DiscreteTopology (Fin l → ZMod 2 × ZMod 2)))

/-- The section `a ↦ (a, a)` of the `ℤ/2` coefficients, distinct from the zero section. -/
def diagSection (n : ℕ) : SectionSpace (Functor.uncurry.map (z2System n).proj) :=
  ⟨Functor.uncurry.map (gammaHom n ((AddMonoidHom.id _).prod (AddMonoidHom.id _))), by
    exact (Functor.uncurry.map_comp (gammaHom n ((AddMonoidHom.id _).prod (AddMonoidHom.id _)))
      (gammaHom n (AddMonoidHom.fst (ZMod 2) (ZMod 2)))).symm.trans <|
      (congrArg _ (NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
      ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)))))).trans
      (CategoryTheory.Functor.map_id _ _)⟩

/-- The levels of the `ℤ/2` coefficients are discrete. -/
theorem z2System_discrete (n : ℕ) (j : Γᵒᵖ × (Fin n → SimplexCategoryᵒᵖ)) :
    DiscreteTopology ((Functor.uncurry.obj (z2System n).total).obj j).obj :=
  inferInstanceAs (DiscreteTopology (Fin j.1 → ZMod 2 × ZMod 2))

/-- The map from the empty Γ-object to the discrete Γ-object of `ℤ/2`. -/
def fromEmp (n : ℕ) : gammaConst n emp ⟶ gammaObj n (ZMod 2) where
  app _ :=
    { app _ := ObjectProperty.homMk (TopCat.ofHom ⟨fun x => PEmpty.elim x,
        ⟨fun _ _ => by
          convert isOpen_empty
          exact Set.eq_empty_of_forall_notMem fun x => PEmpty.elim x⟩⟩)
      naturality _ _ _ := ObjectProperty.hom_ext _ (TopCat.hom_ext
        (ContinuousMap.ext fun x => PEmpty.elim x)) }
  naturality _ _ _ := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun x => PEmpty.elim x)))

/-- Paths of lifts into levelwise discrete diagrams are constant. -/
theorem liftSpace_eq_of_continuous {J : Type} [Category J] {C D K : J ⥤ DeltaGenerated.{0}}
    {q : K ⟶ C} {f : D ⟶ C} (hK : ∀ j, DiscreteTopology (K.obj j).obj) {X : Type}
    [TopologicalSpace X] [PreconnectedSpace X] {γ : X → LiftSpace q f} (hγ : Continuous γ)
    (a b : X) : γ a = γ b :=
  Subtype.ext (NatTrans.ext (funext fun j => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun x => by
      have := hK j
      exact PreconnectedSpace.constant ‹_› (f := fun t => ((γ t).1.app j).hom.hom x)
        ((continuous_eval_const x).comp
          ((continuous_apply j).comp (continuous_induced_dom.comp hγ)))))))

/-- The homotopy pullback of maps into a discrete diagram with distinct values is empty. -/
theorem homotopyPullback_isEmpty {J : Type} [Category J] {X Y Z : J ⥤ DeltaGenerated.{0}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (j : J) (hZ : DiscreteTopology (Z.obj j).obj)
    (hfg : ∀ x y, (f.app j).hom.hom x ≠ (g.app j).hom.hom y) :
    IsEmpty ((homotopyPullback f g).obj j) :=
  ⟨fun p => by
    obtain ⟨⟨γ, x, y⟩, h0, h1⟩ := p
    exact hfg x y
      (h0.symm.trans ((PreconnectedSpace.constant inferInstance γ.continuous).trans h1))⟩

/-- The homotopy pullback of a map with itself has the constant-path points. -/
theorem homotopyPullback_self_nonempty {J : Type} [Category J] {X Z : J ⥤ DeltaGenerated.{0}}
    (f : X ⟶ Z) (j : J) (x : X.obj j) : Nonempty ((homotopyPullback f f).obj j) :=
  ⟨(⟨(ContinuousMap.const I ((f.app j).hom.hom x), x, x), rfl, rfl⟩ :
    ContinuousMap.HomotopyPullback (f.app j).hom.hom (f.app j).hom.hom)⟩

/-- The index `[0]^n` of an n-fold simplicial space. -/
abbrev idx0 (n : ℕ) : Fin n → SimplexCategoryᵒᵖ := fun _ => op (SimplexCategory.mk 0)

/-- A section of a constant diagram over the point is constant, with its value at `[0]^n`. -/
theorem constSection_app {n : ℕ} {V : DeltaGenerated.{0}}
    (s : SectionSpace ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).map (toPt V)))
    (j : Fin n → SimplexCategoryᵒᵖ) :
    s.1.app j = pick ((s.1.app (idx0 n)).hom.hom PUnit.unit) := by
  have e : s.1.app j = s.1.app (idx0 n) := by
    simpa using s.1.naturality (X := idx0 n) (Y := j) (fun i => (SimplexCategory.const _ _ 0).op)
  rw [e]
  exact ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))

/-- Sections of a constant diagram `V → pt` over `(Δᵒᵖ)ⁿ` are the points of `V`. -/
def sectionSpaceHomeomorph (n : ℕ) (V : DeltaGenerated.{0}) :
    SectionSpace ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).map (toPt V)) ≃ₜ V where
  toFun s := (s.1.app (idx0 n)).hom.hom PUnit.unit
  invFun v := constSection v
  left_inv s := Subtype.ext (NatTrans.ext (funext fun j => (constSection_app s j).symm))
  right_inv _ := rfl
  continuous_toFun := by
    have h : Continuous fun s : SectionSpace ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).map
        (toPt V)) => fun j => (s.1.app j).hom.hom := continuous_induced_dom
    exact (continuous_eval_const PUnit.unit).comp ((continuous_apply (idx0 n)).comp h)
  continuous_invFun := continuous_induced_rng.2 (continuous_pi fun _ =>
    ContinuousMap.continuous_const')

/-- A homeomorphism `h : X ≃ₜ Y` induces a bijection `πₙ(X, x) ≃ πₙ(Y, h x)`. -/
def homotopyGroupEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    (N : Type*) (x : X) : HomotopyGroup N X x ≃ HomotopyGroup N Y (h x) where
  toFun := Quotient.map (fun p => ⟨ContinuousMap.comp ⟨h, h.continuous⟩ p.1, fun y hy => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, p.2 y hy]⟩)
    fun _ _ ⟨H⟩ => ⟨H.compContinuousMap _⟩
  invFun := Quotient.map (fun p => ⟨ContinuousMap.comp ⟨h.symm, h.symm.continuous⟩ p.1,
      fun y hy => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, p.2 y hy,
          Homeomorph.symm_apply_apply]⟩)
    fun _ _ ⟨H⟩ => ⟨H.compContinuousMap _⟩
  left_inv := Quotient.ind fun p => congrArg _ (Subtype.ext (ContinuousMap.ext fun _ =>
    h.symm_apply_apply _))
  right_inv := Quotient.ind fun p => congrArg _ (Subtype.ext (ContinuousMap.ext fun _ =>
    h.apply_symm_apply _))

/-- The Γ-object of a commutative topological monoid `A`: `⟨l⟩ ↦ A^l` (levelwise constant), each
level the Delta-generated coreflection of `A^l`. -/
def gammaObjTop (n : ℕ) (A : Type) [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A] :
    Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{0} where
  obj l := (Functor.const _).obj (TopCat.toDeltaGenerated.obj (TopCat.of (Fin l → A)))
  map f := (Functor.const _).map (TopCat.toDeltaGenerated.map (TopCat.ofHom
    ⟨gammaPush f.hom.toFun, continuous_pi fun _ =>
      continuous_finsetSum _ fun i _ => continuous_apply i⟩))
  map_id _ := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun a => gammaPush_id a)))
  map_comp f g := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun a => gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point a)))

/-- The map of Γ-objects induced by a continuous additive map. -/
def gammaHomTop (n : ℕ) {A B : Type} [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A]
    [AddCommMonoid B] [TopologicalSpace B] [ContinuousAdd B] (φ : A →+ B) (hφ : Continuous φ) :
    gammaObjTop n A ⟶ gammaObjTop n B where
  app _ := (Functor.const _).map (TopCat.toDeltaGenerated.map (TopCat.ofHom
    ⟨fun a => φ ∘ a, continuous_pi fun j => hφ.comp (continuous_apply j)⟩))
  naturality _ _ f := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun a => funext fun j => by
      change φ (gammaPush f.hom.toFun a j) = gammaPush f.hom.toFun (φ ∘ a) j
      exact map_sum φ _ _)))

/-- The submonoid `X₀ = {(r, a) ∈ [0,∞) × ℤ/2 : r > 0 ∨ a = 0}`: its first projection to
`[0,∞)` has fibre `ℤ/2` over `r > 0` and a point over `0`. -/
def jumpMonoid : AddSubmonoid (NNReal × ZMod 2) where
  carrier := {p | 0 < p.1 ∨ p.2 = 0}
  add_mem' {a b} ha hb := by
    rcases ha with ha | ha
    · exact Or.inl (add_pos_of_pos_of_nonneg ha zero_le)
    · rcases hb with hb | hb
      · exact Or.inl (add_pos_of_nonneg_of_pos zero_le hb)
      · exact Or.inr (by rw [Prod.snd_add, ha, hb, add_zero])
  zero_mem' := Or.inr rfl

/-- The first projection `X₀ → [0,∞)`, `(r, a) ↦ r`. -/
def jumpProj : jumpMonoid →+ NNReal := (AddMonoidHom.fst _ _).comp jumpMonoid.subtype

theorem continuous_jumpProj : Continuous jumpProj :=
  continuous_fst.comp continuous_subtype_val

/-- The circle `S¹ = ℝ/ℤ`. -/
abbrev circle : Type := AddCircle (1 : ℝ)

/-- The standard loop of `S¹ = ℝ/ℤ` is not homotopic, relative to the boundary of the cube
`I¹`, to the constant loop (monodromy of the covering `ℝ → ℝ/ℤ`). -/
theorem circle_not_homotopicRel (P Q : C(Fin 1 → I, circle))
    (hP : ∀ c, P c = ((c 0 : ℝ) : circle)) (hQ : ∀ c, Q c = 0)
    (H : P.HomotopyRel Q (Cube.boundary (Fin 1))) : False := by
  let e : C(I, Fin 1 → I) := ⟨fun s _ => s, continuous_pi fun _ => continuous_id⟩
  let γ : (P.comp e).HomotopyRel (Q.comp e) {0, 1} :=
    { toFun := fun ts => H (ts.1, e ts.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (e.continuous.comp
        continuous_snd))
      map_zero_left := fun s => H.apply_zero _
      map_one_left := fun s => H.apply_one _
      prop' := fun t s hs => H.prop t (e s) ⟨0, hs⟩ }
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h0 : ∀ t, γ (t, 0) = ((0 : ℝ) : circle) := fun t => by
    have := γ.eq_fst t (Set.mem_insert 0 _)
    rw [this]
    change P (e 0) = _
    rw [hP]
    rfl
  let Γ : I → C(I, ℝ) := fun t => cov.liftPath (γ.curry t) 0 (h0 t)
  have key := cov.isLocalHomeomorph.monodromy_theorem cov.isSeparatedMap γ Γ
    (fun t s => congrFun (cov.liftPath_lifts (γ.curry t) 0 (h0 t)) s)
    (fun t => (cov.liftPath_zero _ _ (h0 t)).trans (cov.liftPath_zero _ _ (h0 0)).symm) 1
  have hΓ0 : Γ 0 = ⟨fun s => (s : ℝ), continuous_subtype_val⟩ := by
    refine ((cov.eq_liftPath_iff' (γ := γ.curry 0) (e := 0) (h0 0)).2
      ⟨funext fun s => ?_, rfl⟩).symm
    change ((s : ℝ) : circle) = γ (0, s)
    rw [γ.apply_zero]
    change _ = P (e s)
    rw [hP]
    rfl
  have hΓ1 : Γ 1 = ContinuousMap.const I 0 := by
    refine ((cov.eq_liftPath_iff' (γ := γ.curry 1) (e := 0) (h0 1)).2
      ⟨funext fun s => ?_, rfl⟩).symm
    change ((0 : ℝ) : circle) = γ (1, s)
    rw [γ.apply_one]
    change _ = Q (e s)
    rw [hQ]
    rfl
  rw [hΓ0, hΓ1] at key
  exact zero_ne_one (key.trans (by simp))

/-- An edge `v : x → y` with 2-simplices `s`, `s'` whose faces `(δ₂, δ₀, δ₁)` are
`(v, w, s₀ x)` and `(w, v, s₀ y)` is invertible. -/
theorem isInvertible_of_simplices (Y : SimplicialObject TopCat.{0}) (v w : Y _⦋1⦌)
    (s s' : Y _⦋2⦌) (h2 : Y.δ 2 s = v) (h0 : Y.δ 0 s = w) (h1 : Y.δ 1 s = Y.σ 0 (Y.δ 1 v))
    (h2' : Y.δ 2 s' = w) (h0' : Y.δ 0 s' = v) (h1' : Y.δ 1 s' = Y.σ 0 (Y.δ 0 v))
    (hw1 : Y.δ 1 w = Y.δ 0 v) (hw0 : Y.δ 0 w = Y.δ 1 v) : Y.IsInvertible v := by
  have hσ : ∀ x : Y _⦋0⦌, (Y.δ 1 (Y.σ 0 x), Y.δ 0 (Y.σ 0 x)) = (x, x) := fun x => by
    have e₀ := ConcreteCategory.congr_hom (Y.δ_comp_σ_self (n := 0) (i := 0)) x
    have e₁ := ConcreteCategory.congr_hom (Y.δ_comp_σ_succ (n := 0) (i := 0)) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at e₀ e₁
    exact Prod.ext e₁ e₀
  have hv : (Y.δ 1 v, Y.δ 0 v) = (Y.δ 1 v, Y.δ 0 v) := rfl
  have hw : (Y.δ 1 w, Y.δ 0 w) = (Y.δ 0 v, Y.δ 1 v) := Prod.ext hw1 hw0
  refine ⟨Y.δ 1 v, Y.δ 0 v, NFoldSegalSanity.cls Y v hv, NFoldSegalSanity.cls Y w hw,
    NFoldSegalSanity.cls Y _ (hσ _), NFoldSegalSanity.cls Y _ (hσ _), ⟨hv, rfl⟩, ⟨hσ _, rfl⟩,
    ⟨hσ _, rfl⟩, ?_, ?_⟩
  · exact NFoldSegalSanity.composes_of_faces Y s (by rw [h2]; exact ⟨hv, rfl⟩)
      (by rw [h0]; exact ⟨hw, rfl⟩) (by rw [h1]; exact ⟨hσ _, rfl⟩)
  · exact NFoldSegalSanity.composes_of_faces Y s' (by rw [h2']; exact ⟨hw, rfl⟩)
      (by rw [h0']; exact ⟨hv, rfl⟩) (by rw [h1']; exact ⟨hσ _, rfl⟩)

/-- The codiscrete nerve `[k] ↦ T^{k+1}` of a space `T`, a simplicial object in `TopCat`. -/
def codiscreteNerve (T : TopCat.{0}) : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj k := TopCat.of (Fin (k.unop.len + 1) → T)
  map f := TopCat.ofHom ⟨fun v => v ∘ f.unop.toOrderHom, continuous_pi fun _ => continuous_apply _⟩

/-- The Γ-object of the codiscrete nerve of a commutative topological monoid `A` (`n = 1`):
`⟨l⟩ ↦ ([k] ↦ (A^l)^{k+1})`, each level the Delta-generated coreflection. -/
def codiscreteGamma (A : Type) [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A] :
    Γᵒᵖ ⥤ NFoldSimplicialObject 1 DeltaGenerated.{0} where
  obj l := Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ codiscreteNerve (TopCat.of (Fin l → A)) ⋙
    TopCat.toDeltaGenerated
  map f :=
    { app _ := TopCat.toDeltaGenerated.map (TopCat.ofHom
        ⟨fun v i => gammaPush f.hom.toFun (v i), continuous_pi fun i => continuous_pi fun _ =>
          continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i)⟩)
      naturality _ _ _ := rfl }
  map_id _ := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun v => funext fun i => gammaPush_id (v i))))
  map_comp f g := NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
    (ContinuousMap.ext fun v => funext fun i =>
      gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point (v i))))

end MultiplicativeCohomologySanity

open MultiplicativeCohomologySanity

namespace CategoryTheory.NFoldSimplicialObject

/-- Zero coefficients (`K(0, n) = C`, `q = 𝟙`): `H^m(C; 0)` is trivial for every `m < n`. -/
theorem lowDegreeCohomology_id_subsingleton {n : ℕ}
    (C : NFoldSimplicialObject n DeltaGenerated.{0})
    (s₀ : SectionSpace (𝟙 C)) (m : ℕ) (hm : m < n) :
    Subsingleton (LowDegreeCohomology (𝟙 C) s₀ m hm) := by
  have : Subsingleton (SectionSpace (𝟙 C)) := ⟨fun s t => Subtype.ext
    ((Category.comp_id s.1).symm.trans (s.2.trans (t.2.symm.trans (Category.comp_id t.1))))⟩
  exact homotopyGroup_subsingleton _ _

/-- Over the point with two-point discrete fibre (`n = 1`, `m = 0`): `H^0 = π_1` of the discrete
section space is trivial, although the section space has two components. -/
theorem lowDegreeCohomology_two_subsingleton :
    Subsingleton (LowDegreeCohomology (n := 1) ((Functor.const _).map (toPt two))
      (constSection (Sum.inl PUnit.unit)) 0 Nat.one_pos) := by
  have : Nonempty (Fin (1 - 0)) := ⟨⟨0, Nat.one_pos⟩⟩
  exact homotopyGroup_subsingleton_of_const _ _ fun p a b =>
    liftSpace_eq_of_continuous (fun _ => inferInstanceAs (DiscreteTopology two.obj)) p.continuous
      a b

/-- Over the point, `H^m(*; A)` with coefficient space `E` (`q : const E → const *`, base point the
constant section at `e`) is `π_{n-m}(E, e)`: sections over the point are the points of `E`. -/
theorem lowDegreeCohomology_pt_equiv (n : ℕ) (E : DeltaGenerated.{0}) (e : E) (m : ℕ)
    (hm : m < n) :
    Nonempty (LowDegreeCohomology ((Functor.const _).map (toPt E)) (constSection e) m hm ≃
      HomotopyGroup.Pi (n - m) E e) :=
  ⟨by unfold LowDegreeCohomology
      exact homotopyGroupEquiv (sectionSpaceHomeomorph n E) (Fin (n - m)) (constSection e)⟩

/-- The two constant sections of the two-point fibre over the point lie in different path
components of the section space. -/
theorem sectionSpace_two_not_joined (n : ℕ) :
    ¬ Joined (constSection (J := Fin n → SimplexCategoryᵒᵖ) (V := two) (Sum.inl PUnit.unit))
      (constSection (V := two) (Sum.inr PUnit.unit)) := fun ⟨γ⟩ => by
  have h := congrArg (fun s : SectionSpace ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).map
      (toPt two)) => (s.1.app (idx0 n)).hom.hom PUnit.unit)
    ((γ.source.symm.trans (liftSpace_eq_of_continuous
      (fun _ => inferInstanceAs (DiscreteTopology two.obj)) γ.continuous 0 1)).trans γ.target)
  exact Sum.inl_ne_inr h

/-- Over the point with fibre the line, any two sections are joined by a path (the section
space carries the compact-open topology, not the discrete one). -/
theorem sectionSpace_line_joined (n : ℕ)
    (a b : SectionSpace ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).map (toPt line))) :
    Joined a b := by
  have hc := constSection_app (n := n) (V := line)
  obtain ⟨va, hva⟩ : ∃ v : Fin 1 → ℝ, (a.1.app (idx0 n)).hom.hom PUnit.unit = v := ⟨_, rfl⟩
  obtain ⟨vb, hvb⟩ : ∃ v : Fin 1 → ℝ, (b.1.app (idx0 n)).hom.hom PUnit.unit = v := ⟨_, rfl⟩
  refine ⟨⟨⟨fun t => constSection (V := line) ((1 - (t : ℝ)) • va + (t : ℝ) • vb),
    continuous_induced_rng.2 (continuous_pi fun j =>
      (ContinuousMap.continuous_const'.comp (f := fun t : I => (1 - (t : ℝ)) • va + (t : ℝ) • vb)
        (by fun_prop) : _))⟩, ?_, ?_⟩⟩
  · exact Subtype.ext (NatTrans.ext (funext fun j => by
      rw [hc a j, hva]
      exact ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => by
        simp only [Functor.const_obj_obj, constSection, pick, Set.Icc.coe_zero, sub_zero,
          one_smul, zero_smul, add_zero, Functor.const_map_app, ObjectProperty.homMk_hom,
          ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]))))
  · exact Subtype.ext (NatTrans.ext (funext fun j => by
      rw [hc b j, hvb]
      exact ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => by
        simp only [Functor.const_obj_obj, constSection, pick, Set.Icc.coe_one, sub_self,
          zero_smul, one_smul, zero_add, Functor.const_map_app, ObjectProperty.homMk_hom,
          ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]))))

/-- Sections of the constant system `C × E → C` are exactly the maps `C → E`. -/
theorem constantCoefficients_sections_equiv {n : ℕ}
    (C : NFoldSimplicialObject n DeltaGenerated.{0})
    (E : DeltaGenerated.{0}) :
    Nonempty (SectionSpace (constantCoefficients C E).hom ≃ (C ⟶ (Functor.const _).obj E)) :=
  ⟨{ toFun := fun s => s.1 ≫ prod.snd
     invFun := fun t => ⟨prod.lift (𝟙 C) t, prod.lift_fst _ _⟩
     left_inv := fun s => Subtype.ext (prod.hom_ext (by rw [prod.lift_fst]; exact s.2.symm)
       (by rw [prod.lift_snd]; rfl))
     right_inv := fun t => prod.lift_snd _ _ }⟩

/-- With a one-point coefficient space the constant system has a single section. -/
theorem constantCoefficients_pt_subsingleton {n : ℕ}
    (C : NFoldSimplicialObject n DeltaGenerated.{0}) :
    Subsingleton (SectionSpace (constantCoefficients C pt).hom) := by
  obtain ⟨e⟩ := constantCoefficients_sections_equiv C pt
  exact e.subsingleton_congr.2 ⟨fun s t => NatTrans.ext (funext fun _ =>
    ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)))⟩

/-- Over the point, the constant system with two-point coefficients has two distinct sections. -/
theorem constantCoefficients_two_nontrivial (n : ℕ) :
    Nontrivial (SectionSpace (constantCoefficients
      ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj pt) two).hom) := by
  obtain ⟨e⟩ := constantCoefficients_sections_equiv ((Functor.const _).obj pt) two
  have : Nontrivial ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj pt ⟶
      (Functor.const _).obj two) :=
    ⟨⟨(Functor.const _).map (pick (Sum.inl PUnit.unit)),
      (Functor.const _).map (pick (Sum.inr PUnit.unit)), fun h =>
        Sum.inl_ne_inr (congrArg (fun φ : (Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj pt ⟶
          (Functor.const _).obj two => (φ.app (idx0 n)).hom.hom PUnit.unit) h)⟩⟩
  exact e.nontrivial

/-- The zero local system (`K = C`) is multiplicative on every Γ-object, in every degree. -/
theorem multiplicativeCoefficients_nonempty {n : ℕ}
    (C : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{0}) (m : ℕ) :
    Nonempty (MultiplicativeCoefficients C m) :=
  ⟨idSystem C m⟩

/-- The `ℤ/2` coefficients (first projection `(ℤ/2 × ℤ/2)^l → (ℤ/2)^l`, zero section
`a ↦ (a, 0)`) form a multiplicative coefficient system of degree `0` although
`proj ≫ zero ≠ 𝟙` (the zero section is a section, not an inverse). -/
theorem multiplicativeCoefficients_two (n : ℕ) :
    ∃ M : MultiplicativeCoefficients (gammaObj n (ZMod 2)) 0,
      M.total = gammaObj n (ZMod 2 × ZMod 2) ∧ M.proj ≫ M.zero ≠ 𝟙 _ :=
  ⟨z2System n, rfl, fun h => (by decide : (0 : ZMod 2) ≠ 1)
    (congrArg (fun φ : gammaObj n (ZMod 2 × ZMod 2) ⟶
      gammaObj n (ZMod 2 × ZMod 2) =>
      (((φ.app (1 : ℕ)).app (idx0 n)).hom.hom (fun _ => ((0 : ZMod 2), (1 : ZMod 2))) 0).2) h)⟩

/-- Exclusion: in degree `m ≥ 1` the fibres are path-connected, so no multiplicative coefficient
system of degree `m ≥ 1` over the point has the two-point discrete space as total space. -/
theorem not_exists_multiplicativeCoefficients_two (n m : ℕ) (hm : 1 ≤ m) :
    ¬ ∃ M : MultiplicativeCoefficients (gammaConst n pt) m, M.total = gammaConst n two := by
  rintro ⟨⟨total, proj, zero, -, -, -, hpc, -, -, -⟩, rfl⟩
  obtain ⟨γ⟩ := (hpc hm (0 : ℕ) (idx0 n) PUnit.unit).joined ⟨Sum.inl PUnit.unit, rfl⟩
    ⟨Sum.inr PUnit.unit, rfl⟩
  have h := PreconnectedSpace.constant (Y := two.obj) inferInstance
    (continuous_subtype_val.comp γ.continuous) (x := 0) (y := 1)
  simp only [Function.comp_apply, Path.source, Path.target] at h
  exact Sum.inl_ne_inr h

/-- Exclusion: the constant two-point Γ-object over the point is not a multiplicative coefficient
system of degree `0`, since it is not special: its Segal map `⟨2⟩ ↦ ⟨1⟩²` is the diagonal of the
two-point space, which misses `(inl, inr)` on `π₀`. -/
theorem not_exists_multiplicativeCoefficients_const_two (n : ℕ) :
    ¬ ∃ M : MultiplicativeCoefficients (gammaConst n pt) 0, M.total = gammaConst n two := by
  rintro ⟨⟨total, proj, zero, -, -, -, -, -, hs, -⟩, rfl⟩
  have hsp := (hs 2 (idx0 n) PUnit.unit).1.2
  let b : Fin 2 → {y : two.obj // ((proj.app (1 : ℕ)).app (idx0 n)).hom.hom y = PUnit.unit} :=
    fun i => if i = 0 then ⟨Sum.inl PUnit.unit, rfl⟩ else ⟨Sum.inr PUnit.unit, rfl⟩
  obtain ⟨a, ha⟩ := hsp (ZerothHomotopy.mk
    ((Topology.WithGeneratedByTopology.equiv (X := fun m : ℕ => Fin m → ℝ)).symm b))
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨γ⟩ := (Quotient.exact ha : Joined _ _)
  have hev : ∀ i : Fin 2, Continuous fun q : Fin 2 →
      {y : two.obj // ((proj.app (1 : ℕ)).app (idx0 n)).hom.hom y = PUnit.unit} => (q i).1 :=
    fun i => continuous_subtype_val.comp (continuous_apply i)
  have hc : ∀ i : Fin 2, (Topology.WithGeneratedByTopology.equiv (X := fun m : ℕ => Fin m → ℝ)
      (Y := {y : two.obj // ((proj.app (2 : ℕ)).app (idx0 n)).hom.hom y = PUnit.unit}) y).1 =
        (b i).1 := fun i => by
    have γi := γ.map ((hev i).comp (Topology.WithGeneratedByTopology.continuous_equiv
      (X := fun m : ℕ => Fin m → ℝ)
      (Y := Fin 2 → {y : two.obj // ((proj.app (1 : ℕ)).app (idx0 n)).hom.hom y = PUnit.unit})))
    exact γi.source.symm.trans ((PreconnectedSpace.constant (Y := two.obj) inferInstance
      γi.continuous (x := 0) (y := 1)).trans γi.target)
  exact Sum.inl_ne_inr ((hc 0).symm.trans (hc 1))

/-- Exclusion (a retraction with jumping strict fibres): over the Γ-object of `([0,∞), +)`, the
first projection of the Γ-object of `X₀ = {(r, a) ∈ [0,∞) × ℤ/2 : r > 0 ∨ a = 0}` is not a
multiplicative coefficient system of degree `0`. Its fibres are discrete and its zero section
`r ↦ (r, 0)` is additive, but it is not a Serre fibration: the path `t ↦ 1 - t` in `[0,∞)` does not
lift from `(1, 1)`, since the `ℤ/2` coordinate of a lift is constant and the fibre over `0` is
`{(0, 0)}`. -/
theorem not_exists_multiplicativeCoefficients_jump (n : ℕ) :
    ¬ ∃ M : MultiplicativeCoefficients (gammaObjTop n NNReal) 0,
      ∃ e : M.total = gammaObjTop n jumpMonoid,
        M.proj = eqToHom e ≫ gammaHomTop n jumpProj continuous_jumpProj := by
  rintro ⟨⟨total, proj, zero, _, hfib, _, _, _, _, _⟩, e, hp⟩
  dsimp only at e hp
  subst hp
  subst e
  let eqv := Topology.WithGeneratedByTopology.equiv (X := fun m : ℕ => Fin m → ℝ)
    (Y := Fin 1 → jumpMonoid)
  let eqvB := Topology.WithGeneratedByTopology.equiv (X := fun m : ℕ => Fin m → ℝ)
    (Y := Fin 1 → NNReal)
  have hφ : Continuous fun v : Fin 1 → ℝ => eqvB.symm fun _ => Real.toNNReal (1 - v 0) :=
    (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff (fun m : ℕ => Fin m → ℝ)
      (fun v : Fin 1 → ℝ => fun _ : Fin 1 => Real.toNNReal (1 - v 0))).2
      (continuous_pi fun _ => continuous_real_toNNReal.comp
        (continuous_const.sub (continuous_apply 0)))
  let H : C((Fin 0 → I) × I, ((gammaObjTop n NNReal).obj (1 : ℕ)).obj (idx0 n)) :=
    ⟨fun c => eqvB.symm fun _ => Real.toNNReal (1 - (c.2 : ℝ)),
      hφ.comp (continuous_pi fun _ => continuous_subtype_val.comp continuous_snd)⟩
  let g : C(Fin 0 → I, ((gammaObjTop n jumpMonoid).obj (1 : ℕ)).obj (idx0 n)) :=
    ContinuousMap.const _ (eqv.symm fun _ => ⟨(1, 1), Or.inl one_pos⟩)
  obtain ⟨G, hG0, hG⟩ := hfib (1 : ℕ) (idx0 n) 0 g H fun _ => funext fun _ => by
    change Real.toNNReal (1 - 0) = 1
    rw [sub_zero, Real.toNNReal_one]
  let c₀ : Fin 0 → I := fun i => i.elim0
  have hc : Continuous fun t : I => ((eqv (G (c₀, t)) 0).1.2 : ZMod 2) :=
    continuous_snd.comp (continuous_subtype_val.comp ((continuous_apply 0).comp
      (Topology.WithGeneratedByTopology.continuous_equiv.comp
        (G.continuous.comp (Continuous.prodMk_right c₀)))))
  have h0 : ((eqv (G (c₀, 0)) 0).1.2 : ZMod 2) = 1 := by rw [hG0]; rfl
  have hr : (eqv (G (c₀, 1)) 0).1.1 = 0 := by
    have := congrFun (congrArg (fun φ : C(_, _) => eqvB (φ (c₀, 1))) hG) 0
    change (eqv (G (c₀, 1)) 0).1.1 = Real.toNNReal (1 - ((1 : I) : ℝ)) at this
    rw [this, Set.Icc.coe_one, sub_self, Real.toNNReal_zero]
  have h1 : ((eqv (G (c₀, 1)) 0).1.2 : ZMod 2) = 0 :=
    (eqv (G (c₀, 1)) 0).2.resolve_left (by rw [hr]; exact lt_irrefl 0)
  exact (by decide : (1 : ZMod 2) ≠ 0)
    (h0.symm.trans ((PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)).trans h1))

/-- Exclusion recording the narrowing (fibres of degree `m` at every multi-index): Lurie's
`K(A, 1) → [1]` (`n = 1`, Definition 3.5.11 with `A_{0,1} = ℤ` and `A_{0,0} = A_{1,1} = 0`) has
over the arrow `f : 0 → 1` of `[1]` the discrete level-1 fibre `ℤ`, so it is not a multiplicative
coefficient system of degree `1`, whatever the Γ-object `C` with `C⟨1⟩ = [1]`: every level-1 fibre
of `q⟨1⟩` over `f` is path-connected, hence not homeomorphic to `ℤ`. -/
theorem not_exists_multiplicativeCoefficients_interval
    (C : Γᵒᵖ ⥤ NFoldSimplicialObject 1 DeltaGenerated.{0})
    (f : (C.obj (1 : ℕ)).obj (fun _ => op (SimplexCategory.mk 1))) :
    ¬ ∃ M : MultiplicativeCoefficients C 1,
      Nonempty ({y : (M.total.obj (1 : ℕ)).obj (fun _ => op (SimplexCategory.mk 1)) //
        ((M.proj.app (1 : ℕ)).app _).hom.hom y = f} ≃ₜ ℤ) := by
  rintro ⟨M, ⟨e⟩⟩
  obtain ⟨γ⟩ := (M.fibre_pathConnected le_rfl (1 : ℕ) _ f).joined (e.symm 0) (e.symm 1)
  have h := PreconnectedSpace.constant (Y := ℤ) inferInstance (e.continuous.comp γ.continuous)
    (x := 0) (y := 1)
  simp only [Function.comp_apply, Path.source, Path.target, Homeomorph.apply_symm_apply] at h
  exact absurd h (by decide)

/-- Exclusion (an `(∞,1)`-category must be complete): over the point (`n = 1`), the Γ-object of
the codiscrete nerve of `S¹`, `⟨l⟩ ↦ ([k] ↦ ((S¹)^l)^{k+1})`, is not a multiplicative coefficient
system of degree `1`. Its fibres are tori and it is special, but `K⟨1⟩` is not complete although
the point is: every edge is invertible, and `s₀ : S¹ → S¹ × S¹` misses the loop `(γ, const)` on
`π₁` (`γ` the standard loop, not null-homotopic). -/
theorem not_exists_multiplicativeCoefficients_codiscrete :
    ¬ ∃ M : MultiplicativeCoefficients (gammaConst 1 pt) 1, M.total = codiscreteGamma circle := by
  rintro ⟨⟨total, proj, zero, -, -, -, -, -, -, hc⟩, rfl⟩
  obtain ⟨hinv, hweq⟩ := (hc (1 : ℕ) (isCompleteSegalSpace_const pt
    (inferInstanceAs (DiscreteTopology PUnit)))).2 0 (idx0 1)
  let X : SimplicialObject TopCat.{0} := Functor.pi' (fun j : Fin 1 => if j = 0 then 𝟭 _ else
    (Functor.const _).obj (if j < 0 then idx0 1 j else op (SimplexCategory.mk 0))) ⋙
      (codiscreteGamma circle).obj (1 : ℕ) ⋙ deltaGeneratedToTop
  have hall : ∀ v : X _⦋1⦌, X.IsInvertible v := fun v =>
    isInvertible_of_simplices X v (![v 1, v 0] : Fin 2 → Fin 1 → circle)
      (![v 0, v 1, v 0] : Fin 3 → Fin 1 → circle) (![v 1, v 0, v 1] : Fin 3 → Fin 1 → circle)
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
      (by funext i; fin_cases i; rfl) (by funext i; fin_cases i; rfl)
  let eqv := Topology.WithGeneratedByTopology.equiv (X := fun m : ℕ => Fin m → ℝ)
    (Y := X.invertibles)
  let eqv₁ := Topology.WithGeneratedByTopology.equiv (X := fun m : ℕ => Fin m → ℝ)
    (Y := Fin 2 → Fin 1 → circle)
  let edge : (Fin 1 → ℝ) → X _⦋1⦌ := fun v =>
    eqv₁.symm fun i _ => if i = 0 then (v 0 : circle) else 0
  have hedge : Continuous edge :=
    (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff (fun m : ℕ => Fin m → ℝ)
      (fun v : Fin 1 → ℝ => fun (i : Fin 2) (_ : Fin 1) => if i = 0 then (v 0 : circle) else 0)).2
      (continuous_pi fun i => continuous_pi fun _ => by
        by_cases h : i = 0
        · simp only [h, if_true]
          exact (AddCircle.continuous_mk' 1).comp (continuous_apply 0)
        · simp only [h, if_false]
          exact continuous_const)
  have hφ : Continuous fun v : Fin 1 → ℝ => eqv.symm ⟨edge v, hall _⟩ :=
    (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff (fun m : ℕ => Fin m → ℝ)
      (fun v : Fin 1 → ℝ => (⟨edge v, hall _⟩ : X.invertibles))).2 (hedge.subtype_mk _)
  let x₀ : TopCat.toDeltaGenerated.obj (X _⦋0⦌) :=
    (Topology.WithGeneratedByTopology.equiv (X := fun m : ℕ => Fin m → ℝ)
      (Y := Fin 1 → Fin 1 → circle)).symm fun _ _ => 0
  let z : Fin 2 → Fin 1 → circle := fun _ _ => 0
  let L : GenLoop (Fin 1) (TopCat.toDeltaGenerated.obj (TopCat.of X.invertibles))
      (eqv.symm ⟨eqv₁.symm z, hall _⟩) :=
    ⟨⟨fun c => eqv.symm ⟨edge fun _ => (c 0 : ℝ), hall _⟩,
      hφ.comp (f := fun (c : Fin 1 → I) (_ : Fin 1) => ((c 0 : I) : ℝ)) (by fun_prop)⟩,
      fun c ⟨i, hi⟩ => by
        have hc : (c 0 : ℝ) = 0 ∨ (c 0 : ℝ) = 1 := by
          rw [Subsingleton.elim i 0] at hi
          rcases hi with h | h <;> simp [h]
        change eqv.symm ⟨eqv₁.symm _, _⟩ = eqv.symm ⟨eqv₁.symm z, _⟩
        congr 2
        funext j _
        rcases hc with h | h <;> simp [h, z, AddCircle.coe_period]⟩
  obtain ⟨δ, hδ⟩ := (hweq.2 1 x₀).2 (_root_.Quotient.mk _ L)
  induction δ using _root_.Quotient.inductionOn' with | h δ => ?_
  obtain ⟨H⟩ := _root_.Quotient.exact' hδ
  have ce : Continuous fun y : TopCat.toDeltaGenerated.obj (TopCat.of X.invertibles) =>
      eqv₁ (eqv y).1 :=
    Topology.WithGeneratedByTopology.continuous_equiv.comp
      ((continuous_subtype_val (p := (· ∈ X.invertibles))).comp
        Topology.WithGeneratedByTopology.continuous_equiv)
  let a := (⟨fun v => v 0 0, by fun_prop⟩ : C(Fin 2 → Fin 1 → circle, circle)).comp ⟨_, ce⟩
  let b := (⟨fun v => v 1 0, by fun_prop⟩ : C(Fin 2 → Fin 1 → circle, circle)).comp ⟨_, ce⟩
  exact circle_not_homotopicRel (a.comp L.1) (b.comp L.1) (fun _ => rfl) (fun _ => rfl)
    ((H.compContinuousMap a).symm.trans (H.compContinuousMap b))

/-- Zero coefficients: `H_⊗(C; 0)` has exactly one class. -/
theorem multiplicativeCohomology_id_subsingleton {n : ℕ}
    (C : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{0}) (m : ℕ) :
    Subsingleton (idSystem C m).MultiplicativeCohomology := by
  have : Subsingleton (SectionSpace (Functor.uncurry.map (idSystem C m).proj)) :=
    ⟨fun s t => Subtype.ext (by
      have hs := s.2; have ht := t.2
      simp only [idSystem, CategoryTheory.Functor.map_id, Category.comp_id] at hs ht
      rw [hs, ht])⟩
  exact ⟨fun a b => by
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    rw [Subsingleton.elim x y]⟩

/-- `ℤ/2` coefficients: `H⁰_⊗` has two distinct classes, those of the zero section `a ↦ (a, 0)`
and of the diagonal section `a ↦ (a, a)` (the Γ-sections are the additive maps `ℤ/2 → ℤ/2`). -/
theorem multiplicativeCohomology_two_nontrivial (n : ℕ) :
    Nontrivial (z2System n).MultiplicativeCohomology := by
  refine ⟨⟨ZerothHomotopy.mk (z2System n).zeroSection, ZerothHomotopy.mk (diagSection n),
    fun h => ?_⟩⟩
  obtain ⟨γ⟩ := (Quotient.exact h : Joined _ _)
  have h' := congrArg (fun s : SectionSpace (Functor.uncurry.map (z2System n).proj) =>
      ((s.1.app ((1 : ℕ), idx0 n)).hom.hom (fun _ => (1 : ZMod 2)) 0).2)
    ((γ.source.symm.trans (liftSpace_eq_of_continuous (z2System_discrete n) γ.continuous 0 1)).trans
      γ.target)
  exact (by decide : (0 : ZMod 2) ≠ 1) h'

/-- Zero coefficients: every relative group `H^{m-k}_⊗(C, D; 0)` is trivial. -/
theorem relativeMultiplicativeCohomology_id_subsingleton {n : ℕ}
    {C D : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{0}} (f : D ⟶ C) (m k : ℕ) :
    Subsingleton ((idSystem C m).RelativeMultiplicativeCohomology f k) := by
  have hL : ∀ s t : LiftSpace (Functor.uncurry.map (idSystem C m).proj) (Functor.uncurry.map f),
      s = t := fun s t => Subtype.ext (by
    have hs := s.2; have ht := t.2
    simp only [idSystem, CategoryTheory.Functor.map_id, Category.comp_id] at hs ht
    rw [hs, ht])
  have : Subsingleton (RelativeSectionSpace (Functor.uncurry.map (idSystem C m).proj)
      (Functor.uncurry.map f) (idSystem C m).zeroSection) :=
    ⟨fun p p' => Subtype.ext (Prod.ext (Subtype.ext (by
      have hs := p.1.1.2; have ht := p'.1.1.2
      simp only [idSystem, CategoryTheory.Functor.map_id, Category.comp_id] at hs ht
      rw [hs, ht])) (ContinuousMap.ext fun _ => hL _ _))⟩
  exact homotopyGroup_subsingleton _ _

/-- `ℤ/2` coefficients, `f = 𝟙`: the relative `π₀` is a single class (the identification of
`s ∘ f` with the zero section must end at the zero section). -/
theorem relativeMultiplicativeCohomology_two_subsingleton (n : ℕ) :
    Subsingleton ((z2System n).RelativeMultiplicativeCohomology
      (𝟙 (gammaObj n (ZMod 2))) 0) := by
  have hd := z2System_discrete n
  have : Subsingleton (RelativeSectionSpace (Functor.uncurry.map (z2System n).proj)
      (Functor.uncurry.map (𝟙 (gammaObj n (ZMod 2)))) (z2System n).zeroSection) :=
    ⟨fun p p' => by
      have key : ∀ r : RelativeSectionSpace (Functor.uncurry.map (z2System n).proj)
          (Functor.uncurry.map (𝟙 (gammaObj n (ZMod 2)))) (z2System n).zeroSection,
          r.1.1 = (z2System n).zeroSection ∧ ∀ t, r.1.2 t = r.1.2 1 := fun r => by
        have hc := fun t => liftSpace_eq_of_continuous hd r.1.2.continuous t 1
        refine ⟨Subtype.ext ?_, hc⟩
        have e := (congrArg Subtype.val (hc 0)).symm.trans r.2.1 |>.symm.trans r.2.2
        simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using e
      obtain ⟨h1, h2⟩ := key p
      obtain ⟨h1', h2'⟩ := key p'
      refine Subtype.ext (Prod.ext (h1.trans h1'.symm) (ContinuousMap.ext fun t => ?_))
      rw [h2, h2']
      exact Subtype.ext (p.2.2.trans p'.2.2.symm)⟩
  exact homotopyGroup_subsingleton _ _

/-- Relative to the empty Γ-object (`f : ∅ → C`), `ℤ/2` coefficients: `H_⊗(C, ∅) = H_⊗(C)` has
two distinct classes, those of the zero section and of the diagonal section (each with the
unique, constant, identification on the empty restriction). -/
theorem relativeMultiplicativeCohomology_empty_two_nontrivial (n : ℕ) :
    Nontrivial ((z2System n).RelativeMultiplicativeCohomology (fromEmp n) 0) := by
  have hE : ∀ a b : Functor.uncurry.obj (gammaConst n emp) ⟶
      Functor.uncurry.obj (gammaObj n (ZMod 2 × ZMod 2)), a = b := fun a b =>
    NatTrans.ext (funext fun _ => ObjectProperty.hom_ext _ (TopCat.hom_ext
      (ContinuousMap.ext fun x => PEmpty.elim x)))
  let r : RelativeSectionSpace (Functor.uncurry.map (z2System n).proj)
      (Functor.uncurry.map (fromEmp n)) (z2System n).zeroSection :=
    ⟨(diagSection n, ContinuousMap.const I ⟨Functor.uncurry.map (fromEmp n) ≫
      (diagSection n).1, by rw [Category.assoc, (diagSection n).2, Category.comp_id]⟩),
      rfl, hE _ _⟩
  have : Nontrivial (ZerothHomotopy (RelativeSectionSpace (Functor.uncurry.map (z2System n).proj)
      (Functor.uncurry.map (fromEmp n)) (z2System n).zeroSection)) := by
    refine ⟨⟨ZerothHomotopy.mk (RelativeSectionSpace.base _ _ _), ZerothHomotopy.mk r,
      fun h => ?_⟩⟩
    obtain ⟨γ⟩ := (Quotient.exact h : Joined _ _).map
      (continuous_fst.comp continuous_subtype_val)
    have h' := congrArg (fun s : SectionSpace (Functor.uncurry.map (z2System n).proj) =>
        ((s.1.app ((1 : ℕ), idx0 n)).hom.hom (fun _ => (1 : ZMod 2)) 0).2)
      ((γ.source.symm.trans (liftSpace_eq_of_continuous (z2System_discrete n) γ.continuous 0
        1)).trans γ.target)
    exact (by decide : (0 : ZMod 2) ≠ 1) h'
  exact HomotopyGroup.pi0EquivZerothHomotopy.nontrivial

/-- The homotopy (not strict) pullback: over the point with fibre the line, the small extension
by the sections `0` and `1` is inhabited at every level, though their images are disjoint. -/
theorem smallExtension_line_nonempty (n : ℕ) (j : Fin n → SimplexCategoryᵒᵖ) :
    Nonempty ((smallExtension (constSection (J := Fin n → SimplexCategoryᵒᵖ) (0 : Fin 1 → ℝ) :
      SectionSpace ((Functor.const _).map (toPt line)))
      (constSection (1 : Fin 1 → ℝ))).obj j) :=
  ⟨(⟨(⟨fun t _ => (t : ℝ), by fun_prop⟩, PUnit.unit, PUnit.unit),
      funext fun _ => rfl, funext fun _ => rfl⟩ :
    {p : C(I, line) × pt × pt // p.1 0 = (0 : Fin 1 → ℝ) ∧ p.1 1 = (1 : Fin 1 → ℝ)})⟩

/-- Over the point with two-point discrete fibre, the small extension by the distinct sections
`inl`, `inr` is empty at every level (no path joins them). -/
theorem smallExtension_two_isEmpty (n : ℕ) (j : Fin n → SimplexCategoryᵒᵖ) :
    IsEmpty ((smallExtension (constSection (J := Fin n → SimplexCategoryᵒᵖ) (V := two)
      (Sum.inl PUnit.unit)) (constSection (V := two) (Sum.inr PUnit.unit))).obj j) :=
  homotopyPullback_isEmpty _ _ j (inferInstanceAs (DiscreteTopology two.obj))
    fun _ _ => Sum.inl_ne_inr

/-- The zero class (`s = s'`): the small extension has a point over every point of `C` (the
zero section of `K(A, m)`, Example 3.5.16). -/
theorem smallExtension_self_nonempty {n : ℕ} {C K : NFoldSimplicialObject n DeltaGenerated.{0}}
    {q : K ⟶ C} (s : SectionSpace q) (j : Fin n → SimplexCategoryᵒᵖ) (x : C.obj j) :
    Nonempty ((smallExtension s s).obj j) :=
  homotopyPullback_self_nonempty s.1 j x

/-- Example 3.5.16 at `C = *`: the small extension of the point by the zero class (`s = s'`, the
constant section at `e` of `E = K(A, m + 1)`) is, at every level, the loop space
`Ω(E, e) ≃ K(A, m)`. -/
theorem smallExtension_pt_iso (n : ℕ) (E : DeltaGenerated.{0}) (e : E)
    (j : Fin n → SimplexCategoryᵒᵖ) :
    Nonempty ((smallExtension (constSection (J := Fin n → SimplexCategoryᵒᵖ) e :
        SectionSpace ((Functor.const _).map (toPt E))) (constSection e)).obj j ≅
      TopCat.toDeltaGenerated.obj (TopCat.of (Path e e))) :=
  ⟨TopCat.toDeltaGenerated.mapIso (TopCat.isoOfHomeo (X := TopCat.of
    (ContinuousMap.HomotopyPullback (pick e).hom.hom (pick e).hom.hom))
    { toFun := fun p => ⟨p.1.1, p.2.1, p.2.2⟩
      invFun := fun γ => ⟨(γ.toContinuousMap, PUnit.unit, PUnit.unit), γ.source, γ.target⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_induced_rng.2 (continuous_fst.comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk (continuous_induced_dom.prodMk
        continuous_const) _ })⟩

/-- `ℤ/2` coefficients: the symmetric monoidal small extension by the zero section and the
diagonal section has no point over the object `1 ∈ C⟨1⟩ = ℤ/2`, where the two sections differ
(over `0` they agree, so the extension is not empty at every level). -/
theorem smallExtensionGamma_two_isEmpty (n : ℕ) (k : Fin n → SimplexCategoryᵒᵖ) :
    IsEmpty {p : (((z2System n).smallExtensionGamma (z2System n).zeroSection
      (diagSection n)).obj (1 : ℕ)).obj k //
        ((homotopyPullback.fst (z2System n).zeroSection.1 (diagSection n).1).app
          ((1 : ℕ), k)).hom.hom p = fun _ => (1 : ZMod 2)} :=
  ⟨fun ⟨p, hp⟩ => by
    have hd := z2System_discrete n ((1 : ℕ), k)
    obtain ⟨⟨γ, x, y⟩, h0, h1⟩ := p
    have e := h0.symm.trans ((PreconnectedSpace.constant inferInstance γ.continuous).trans h1)
    have hx : x = fun _ => (1 : ZMod 2) := hp
    subst hx
    have e' := congrArg (fun v : Fin 1 → ZMod 2 × ZMod 2 => v 0) e
    simp only [Prod.ext_iff] at e'
    exact (by decide : (1 : ZMod 2) ≠ 0) (e'.1.trans e'.2.symm)⟩

/-- The zero class: the symmetric monoidal small extension by the zero section with itself is
inhabited at every level. -/
theorem smallExtensionGamma_zero_nonempty (n : ℕ) (l : Γᵒᵖ) (k : Fin n → SimplexCategoryᵒᵖ) :
    Nonempty ((((z2System n).smallExtensionGamma (z2System n).zeroSection
      (z2System n).zeroSection).obj l).obj k) :=
  homotopyPullback_self_nonempty _ (l, k) (fun _ => (0 : ZMod 2))

end CategoryTheory.NFoldSimplicialObject

namespace MultiplicativeCohomologySanity

/-- `K(ℤ/2, 0)` over the discrete Γ-object of `ℤ/2` at `n = 1`: the first projection
`(ℤ/2 × ℤ/2)^l → (ℤ/2)^l` with zero section `a ↦ (a, 0)` (`z2System 1`), a closed term. -/
def z2SystemOne : MultiplicativeCoefficients (gammaObj 1 (ZMod 2)) 0 := z2System 1

/-- The zero coefficient system on the same Γ-object in degree `0`: total `C`, projection and
zero section the identity, point fibres (the degenerate witness). -/
def idSystemOne : MultiplicativeCoefficients (gammaObj 1 (ZMod 2)) 0 :=
  idSystem (gammaObj 1 (ZMod 2)) 0

/-- `proj ≫ zero ≠ 𝟙` for the `ℤ/2` coefficients at `n = 1`
(`multiplicativeCoefficients_two` restated on the closed term): the zero section is a section,
not an inverse, so the fibres are not points. -/
theorem z2SystemOne_proj_zero_ne : z2SystemOne.proj ≫ z2SystemOne.zero ≠ 𝟙 _ :=
  fun h => (by decide : (0 : ZMod 2) ≠ 1)
    (congrArg (fun φ : gammaObj 1 (ZMod 2 × ZMod 2) ⟶ gammaObj 1 (ZMod 2 × ZMod 2) =>
      (((φ.app (1 : ℕ)).app (idx0 1)).hom.hom (fun _ => ((0 : ZMod 2), (1 : ZMod 2))) 0).2) h)

/-- The fibre of `q⟨1⟩` over the base point `0 ∈ ℤ/2` has the two distinct points
`(0, 0)` and `(0, 1)`. -/
theorem z2SystemOne_fibre_nontrivial :
    Nontrivial {y : (z2SystemOne.total.obj (1 : ℕ)).obj (idx0 1) //
      ((z2SystemOne.proj.app (1 : ℕ)).app (idx0 1)).hom.hom y = fun _ => (0 : ZMod 2)} :=
  ⟨⟨⟨fun _ => ((0 : ZMod 2), (0 : ZMod 2)), rfl⟩, ⟨fun _ => ((0 : ZMod 2), (1 : ZMod 2)), rfl⟩,
    fun h => (by decide : (0 : ZMod 2) ≠ 1)
      (congrArg (fun y : {y : Fin 1 → ZMod 2 × ZMod 2 // Prod.fst ∘ y = fun _ => (0 : ZMod 2)} =>
        (y.1 0).2) h)⟩⟩

/-- The fibre of `q⟨1⟩` over the base point `0 ∈ ℤ/2` is `ℤ/2` (exactly two elements),
by the second coordinate. -/
def z2SystemOneFibreEquiv :
    {y : (z2SystemOne.total.obj (1 : ℕ)).obj (idx0 1) //
      ((z2SystemOne.proj.app (1 : ℕ)).app (idx0 1)).hom.hom y = fun _ => (0 : ZMod 2)} ≃
      ZMod 2 where
  toFun := fun y : {y : Fin 1 → ZMod 2 × ZMod 2 // Prod.fst ∘ y = fun _ => (0 : ZMod 2)} =>
    (y.1 0).2
  invFun b := ⟨fun _ => ((0 : ZMod 2), b), rfl⟩
  left_inv := fun y : {y : Fin 1 → ZMod 2 × ZMod 2 // Prod.fst ∘ y = fun _ => (0 : ZMod 2)} =>
    Subtype.ext (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact Prod.ext (congrFun y.2 0).symm rfl)
  right_inv _ := rfl

end MultiplicativeCohomologySanity

namespace MultiplicativeCohomologySanity

/-- The zero coefficients `K = C` of every degree `d` (projection and zero section the identity,
point fibres). -/
def idCoefficients {n : ℕ} (C : NFoldSimplicialObject n DeltaGenerated.{0}) (d : ℕ) :
    Coefficients C d where
  total := C
  proj := 𝟙 C
  zero := 𝟙 C
  zero_proj := Category.comp_id _
  fibration _ _ _ H hH := ⟨H, fun c => hH c, ContinuousMap.ext fun _ => rfl⟩
  fibre_homotopyGroup k x _ _ _ _ :=
    haveI : Subsingleton {y : C.obj k // ((𝟙 C : C ⟶ C).app k).hom.hom y = x} :=
      ⟨fun a b => Subtype.ext (show a.1 = b.1 from a.2.trans b.2.symm)⟩
    homotopyGroup_subsingleton _ _
  fibre_pathConnected _ k x :=
    haveI : Subsingleton {y : C.obj k // ((𝟙 C : C ⟶ C).app k).hom.hom y = x} :=
      ⟨fun a b => Subtype.ext (show a.1 = b.1 from a.2.trans b.2.symm)⟩
    ⟨⟨⟨x, rfl⟩⟩, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩

/-- `K(ℤ/2, 0)` over the point: the projection of the constant two-point discrete space onto the
point, with zero section the constant section at the first point; coefficients of degree `0`. -/
def twoCoefficients (n : ℕ) :
    Coefficients ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj pt) 0 where
  total := (Functor.const _).obj two
  proj := (Functor.const _).map (toPt two)
  zero := (Functor.const _).map (pick (Sum.inl PUnit.unit))
  zero_proj := by rw [← CategoryTheory.Functor.map_comp, pick_toPt, CategoryTheory.Functor.map_id]
  fibration _ _ g _ _ := ⟨g.comp ContinuousMap.fst, fun _ => rfl, ContinuousMap.ext fun _ => rfl⟩
  fibre_homotopyGroup _ _ i hi _ y :=
    homotopyGroup_subsingleton_of_discrete (X := {y : two.obj // (toPt two).hom.hom y = PUnit.unit})
      y i hi
  fibre_pathConnected h := absurd h (by omega)

/-- The `ℤ/2` coefficients of degree `0` over the point at `n = 1`, a closed term. It lies
outside the page (`d = 0 < n = 1`), so it is no nondegenerate inhabitant at `d = n`. -/
def twoCoefficientsOne : Coefficients ((Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj pt) 0 :=
  twoCoefficients 1

/-- The zero coefficients of degree `1` over the point at `n = 1` (the degenerate witness). -/
def idCoefficientsOne : Coefficients ((Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj pt) 1 :=
  idCoefficients _ 1

/-- Separating example: in degree `d ≥ 1` the fibres are path-connected, so no coefficients of degree
`d ≥ 1` over the point have the two-point discrete space as total space; the parametric
`LowDegreeCohomology` takes that projection, with either constant section, in degree `n = 1`. -/
theorem not_exists_coefficients_two (n d : ℕ) (hd : 1 ≤ d) :
    ¬ ∃ E : Coefficients ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj pt) d,
      E.total = (Functor.const _).obj two := by
  rintro ⟨⟨total, proj, zero, -, -, -, hpc⟩, rfl⟩
  obtain ⟨γ⟩ := (hpc hd (idx0 n) PUnit.unit).joined ⟨Sum.inl PUnit.unit, rfl⟩
    ⟨Sum.inr PUnit.unit, rfl⟩
  have h := PreconnectedSpace.constant (Y := two.obj) inferInstance
    (continuous_subtype_val.comp γ.continuous) (x := 0) (y := 1)
  simp only [Function.comp_apply, Path.source, Path.target] at h
  exact Sum.inl_ne_inr h

/-- The same two-point projection is a sound coefficient system of degree `0` (`K(ℤ/2, 0)` over
the point), with a fibre of two distinct points. -/
theorem exists_coefficients_two (n : ℕ) :
    ∃ E : Coefficients ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj pt) 0,
      E.total = (Functor.const _).obj two ∧
        Nontrivial {y : E.total.obj (idx0 n) // (E.proj.app (idx0 n)).hom.hom y = PUnit.unit} :=
  ⟨twoCoefficients n, rfl, ⟨⟨⟨Sum.inl PUnit.unit, rfl⟩, ⟨Sum.inr PUnit.unit, rfl⟩,
    fun h => Sum.inl_ne_inr (congrArg Subtype.val h)⟩⟩⟩

/-- Zero coefficients of degree `n`: `H^m(C; 0)` is trivial for every `m < n`. -/
theorem coefficients_lowDegreeCohomology_id_subsingleton {n : ℕ}
    (C : NFoldSimplicialObject n DeltaGenerated.{0}) (m : ℕ) (hm : m < n) :
    Subsingleton ((idCoefficients C n).LowDegreeCohomology m hm) := by
  have : Subsingleton (SectionSpace (idCoefficients C n).proj) := ⟨fun s t => Subtype.ext
    ((Category.comp_id s.1).symm.trans (s.2.trans (t.2.symm.trans (Category.comp_id t.1))))⟩
  exact homotopyGroup_subsingleton _ _

/-- The cohomology of coefficients `E` is the parametric form at the projection of `E` and the
base point given by the zero section of `E`. -/
theorem coefficients_lowDegreeCohomology_eq {n : ℕ}
    {C : NFoldSimplicialObject n DeltaGenerated.{0}} (E : Coefficients C n) (m : ℕ)
    (hm : m < n) :
    E.LowDegreeCohomology m hm = LowDegreeCohomology E.proj ⟨E.zero, E.zero_proj⟩ m hm :=
  rfl

end MultiplicativeCohomologySanity

namespace MultiplicativeCohomologySanity

/-- The circle `S¹ = ℝ/ℤ` is Delta-generated: it is a quotient of `ℝ ≅ (Fin 1 → ℝ)`.

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
theorem deltaGeneratedSpace_circle : DeltaGeneratedSpace circle :=
  haveI : DeltaGeneratedSpace ℝ :=
    (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap.isGeneratedBy
  (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).isGeneratedBy

/-- The circle `S¹ = ℝ/ℤ`, a model of `K(ℤ, 1)`, as a Delta-generated space.

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
abbrev circleSpace : DeltaGenerated.{0} :=
  @DeltaGenerated.of circle _ deltaGeneratedSpace_circle

/-- Every based map `(Iⁱ, ∂Iⁱ) → (S¹, x)`, `i ≥ 2`, is homotopic relative to `∂Iⁱ` to the constant
map: it lifts through the covering `ℝ → S¹` (by homotopy lifting in the first coordinate), the lift
is constant on the boundary (connected for `i ≥ 2`), and the straight-line homotopy in `ℝ` descends.

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
theorem circle_genLoop_homotopic_const (k : ℕ) (x : circle) (P : GenLoop (Fin (k + 2)) circle x) :
    GenLoop.Homotopic P GenLoop.const := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let j₀ : Fin (k + 2) := 0
  let H : C(I × ({ j // j ≠ j₀ } → I), circle) :=
    P.1.comp ⟨Cube.insertAt j₀, (Cube.insertAt j₀).continuous⟩
  have H0 : ∀ a, H (0, a) = ((ContinuousMap.const _ e : C({ j // j ≠ j₀ } → I, ℝ)) a : circle) :=
    fun a => P.2 _ (Cube.insertAt_boundary j₀ (Or.inl (Or.inl rfl)))
  let L := cov.liftHomotopy H (ContinuousMap.const _ e) H0
  have hL : ∀ ta, ((L ta : ℝ) : circle) = H ta := fun ta =>
    congrFun (cov.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) ta
  have hface : ∀ a, a ∈ Cube.boundary { j // j ≠ j₀ } → ∀ t, L (t, a) = e := fun a ha t => by
    have := cov.const_of_comp (g := fun s : I => L (s, a))
      (L.continuous.comp (Continuous.prodMk_left a)) (fun s s' => by
        simp only [hL]
        exact (P.2 _ (Cube.insertAt_boundary j₀ (Or.inr ha))).trans
          (P.2 _ (Cube.insertAt_boundary j₀ (Or.inr ha))).symm) t 0
    exact this.trans (cov.liftHomotopy_zero H (ContinuousMap.const _ e) H0 a)
  have hone : ∀ a, L (1, a) = e := fun a => by
    have := cov.const_of_comp (g := fun b : { j // j ≠ j₀ } → I => L (1, b))
      (L.continuous.comp (Continuous.prodMk_right 1)) (fun b b' => by
        simp only [hL]
        exact (P.2 _ (Cube.insertAt_boundary j₀ (Or.inl (Or.inr rfl)))).trans
          (P.2 _ (Cube.insertAt_boundary j₀ (Or.inl (Or.inr rfl)))).symm) a (fun _ => 0)
    have h1 : (1 : Fin (k + 2)) ≠ j₀ := by simp [j₀]
    exact this.trans (hface _ ⟨⟨1, h1⟩, Or.inl rfl⟩ 1)
  have hbd : ∀ c ∈ Cube.boundary (Fin (k + 2)), L (Cube.splitAt j₀ c) = e := by
    rintro c ⟨j, hj⟩
    by_cases h : j = j₀
    · subst h
      rcases hj with hj | hj
      · change L (c j₀, _) = e
        rw [hj]
        exact cov.liftHomotopy_zero H (ContinuousMap.const _ e) H0 _
      · change L (c j₀, _) = e
        rw [hj]
        exact hone _
    · exact hface _ ⟨⟨j, h⟩, hj⟩ _
  refine ⟨
    { toFun := fun sc => (((1 - (sc.1 : ℝ)) * L (Cube.splitAt j₀ sc.2) + (sc.1 : ℝ) * e : ℝ) :
        circle)
      continuous_toFun := (AddCircle.continuous_mk' 1).comp (by fun_prop)
      map_zero_left := fun c => by
        simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        rw [hL]
        change P ((Cube.insertAt j₀) ((Cube.splitAt j₀) c)) = P c
        rw [Homeomorph.symm_apply_apply]
      map_one_left := fun c => by
        simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
        rfl
      prop' := fun s c hc => by
        change (((1 - (s : ℝ)) * L (Cube.splitAt j₀ c) + (s : ℝ) * e : ℝ) : circle) = P c
        rw [hbd c hc, show (1 - (s : ℝ)) * e + (s : ℝ) * e = e by ring]
        exact (P.2 c hc).symm }⟩

/-- The circle has trivial `π_i` at every base point for `i ≥ 2`.

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
theorem circle_homotopyGroup_subsingleton (i : ℕ) (hi : 2 ≤ i) (x : circle) :
    Subsingleton (HomotopyGroup.Pi i circle x) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound
    ((circle_genLoop_homotopic_const k x p).trans (circle_genLoop_homotopic_const k x q).symm)⟩

/-- The fibre of `S¹ → *` over the point is the whole circle.

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def circleFibreHomeomorph (x : pt) :
    {y : circleSpace // (toPt circleSpace).hom.hom y = x} ≃ₜ circle where
  toFun y := y.1
  invFun y := ⟨y, Subsingleton.elim _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_id _

/-- `K(ℤ, 1)` over the point: the projection of the constant n-fold simplicial space at the circle
`S¹ = ℝ/ℤ` onto the point, with zero section the constant section at `0`; coefficients of degree
`1`. The fibre `S¹` is path-connected with `π_i(S¹) = 0` for `i ≥ 2` (and `π₁(S¹) ≠ 0`).

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def circleCoefficients (n : ℕ) :
    Coefficients ((Functor.const (Fin n → SimplexCategoryᵒᵖ)).obj pt) 1 where
  total := (Functor.const _).obj circleSpace
  proj := (Functor.const _).map (toPt circleSpace)
  zero := (Functor.const _).map (pick (0 : circle))
  zero_proj := by rw [← CategoryTheory.Functor.map_comp, pick_toPt, CategoryTheory.Functor.map_id]
  fibration _ _ g _ _ := ⟨g.comp ContinuousMap.fst, fun _ => rfl, ContinuousMap.ext fun _ => rfl⟩
  fibre_homotopyGroup _ x i hi hid y :=
    haveI := circle_homotopyGroup_subsingleton i (by omega) (circleFibreHomeomorph x y)
    (homotopyGroupEquiv (circleFibreHomeomorph x) (Fin i) y).subsingleton
  fibre_pathConnected _ _ x :=
    (circleFibreHomeomorph x).symm.surjective.pathConnectedSpace
      (circleFibreHomeomorph x).symm.continuous

/-- The circle coefficients `K(ℤ, 1) → *` at `d = n = 1`, a closed term: the source's case
`d = n`, with the non-trivial fibre `S¹`.

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def circleCoefficientsOne :
    Coefficients ((Functor.const (Fin 1 → SimplexCategoryᵒᵖ)).obj pt) 1 :=
  circleCoefficients 1

/-- The standard loop `t ↦ [t]` of `S¹ = ℝ/ℤ`, as a map `(I¹, ∂I¹) → (S¹, 0)`.

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
def circleLoop : GenLoop (Fin 1) circle 0 :=
  ⟨⟨fun c => ((c 0 : ℝ) : circle), (AddCircle.continuous_mk' 1).comp (by fun_prop)⟩,
    fun c ⟨i, hi⟩ => by
      rw [Subsingleton.elim i 0] at hi
      change (((c 0 : I) : ℝ) : circle) = 0
      rcases hi with h | h
      · rw [h, Set.Icc.coe_zero, QuotientAddGroup.mk_zero]
      · rw [h, Set.Icc.coe_one, AddCircle.coe_period]⟩

/-- `π₁(S¹, 0)` is non-trivial: the class of the standard loop is not that of the constant loop.

See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
theorem circle_pi_one_nontrivial : Nontrivial (HomotopyGroup.Pi 1 circle 0) :=
  ⟨⟨⟦circleLoop⟧, ⟦GenLoop.const⟧, fun h => by
    obtain ⟨H⟩ := Quotient.exact h
    exact circle_not_homotopicRel circleLoop.1 (GenLoop.const (x := (0 : circle))).1
      (fun _ => rfl) (fun _ => rfl) H⟩⟩

/-- Under the source's hypotheses at `C = *`, `A = ℤ` (constant), `n = 1`, with `K(ℤ, 1) = S¹`
(`circleCoefficientsOne`, `d = n = 1`), `Coefficients.LowDegreeCohomology` in degree `m = 0` is
non-trivial, as the source's `H⁰(*; ℤ) = π₁(S¹) = ℤ` is: it is
`π₁` of the sections of `S¹ → *` at the zero section, and the standard loop is not null. A reading
with `π_m` in place of `π_{n-m}` (here `π₀` of the connected `S¹`) gives a single class here.
Strict sections only: agreement with the derived form
`EilenbergMacLane.DerivedLowDegreeCohomology` is not shown here.
See more: Lurie, On the classification of topological field theories, Remark 3.5.12.
Catalogue: qt-def-cohomology-of-an-n-category-in-degrees-below-n. -/
theorem circleCoefficientsOne_lowDegreeCohomology_nontrivial :
    Nontrivial (circleCoefficientsOne.LowDegreeCohomology 0 Nat.one_pos) := by
  obtain ⟨eqv⟩ := lowDegreeCohomology_pt_equiv 1 circleSpace (0 : circle) 0 Nat.one_pos
  have := circle_pi_one_nontrivial
  exact eqv.nontrivial

end MultiplicativeCohomologySanity
