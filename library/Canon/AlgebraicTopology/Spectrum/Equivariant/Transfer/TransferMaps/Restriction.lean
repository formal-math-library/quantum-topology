import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.ModelStructure
import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer
import Canon.Lemmas.ComplementaryLemmas.UnderlyingPrespectrum
import Canon.Lemmas.Spectrum.LineSum

/-!
# Homotopy groups of orthogonal spectra and their restriction to a subgroup

The equivariant homotopy groups `π_k^G` as functors on orthogonal `G`-spectra, and the restriction
homomorphism from `π_k^G(X)` to `π_k^H(X)` for a subgroup `H` of `G`.
-/

open CategoryTheory OnePoint
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

open CoordinateFree CoordinateFree.GPrespectrum OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The sum in `π_k^H(X)` is the pinch sum along every fixed line. -/
theorem stableGroup_add_eq_lineSum {X : GPrespectrum.{0, 0, 0} 𝒰} {H : Subgroup G} {k : ℤ}
    {T T' : 𝒰.indexingSet} {hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t}
    {hk : Module.finrank ℝ T.1 = (-k).toNat} (L : LineData T T')
    (x y : X.stableHomotopyGroup H k T hT hk) :
    x + y = lineSum (B := {y : Fin k.toNat → OnePoint ℝ | ∃ i, y i = ∞}) (a := fun _ y => y)
      L x y := by
  have key (n : ℕ) (x y : X.homotopyGroup H T n) :
      (Nat.casesOn (motive := fun k => AddCommGroup (X.homotopyGroup H T k)) n
        instAddCommGroupHomotopyGroupZero fun k =>
          { instAddGroupHomotopyGroup with
            add_comm := Nat.casesOn (motive := fun k => ∀ a b : X.homotopyGroup H T (k + 1),
                a + b = b + a) k
              instAddCommGroupHomotopyGroupOne.add_comm
              fun n => (instAddCommGroupHomotopyGroup (n := n)).add_comm }).add x y =
        lineSum L x y := by
    cases n with
    | zero => exact StableClasses.add_eq_lineSum L x y
    | succ n => exact homotopyGroup_add_eq_lineSum L x y
  exact key _ x y

/-- The homotopy group `π_k^G` as a functor on orthogonal `G`-spectra. It is written with the
underlying `G`-prespectra and an indexing space `T` with trivial action, of dimension `-k` for
negative `k` and zero otherwise. -/
def homotopyFunctor (k : ℤ) (T : 𝒰.indexingSet) (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t)
    (hk : Module.finrank ℝ T.1 = (-k).toNat) : OrthogonalGSpectrum.{0} G ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of
    (((underlyingPrespectrum 𝒰).functor.obj X).stableHomotopyGroup ⊤ k T hT hk)
  map f := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (StableClasses.map ((underlyingPrespectrum 𝒰).functor.map f)) fun x y =>
      let L := (someLine T).2
      (congrArg _ (stableGroup_add_eq_lineSum L x y)).trans
        ((StableClasses.map_lineSum _ L x y).trans (stableGroup_add_eq_lineSum L _ _).symm))
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Quot.inductionOn x fun _ => rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Quot.inductionOn x fun _ => rfl)

variable (𝒰) in
/-- A universe has subspaces with trivial action of every finite dimension. -/
theorem exists_fixedIndex (n : ℕ) : ∃ T : 𝒰.indexingSet, (∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) ∧
    Module.finrank ℝ T.1 = n := by
  induction n with
  | zero => exact ⟨⟨⊥, inferInstance, fun g v hv => by
      rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]⟩, fun g t ht => by
        rw [(Submodule.mem_bot ℝ).1 ht, map_zero], finrank_bot ℝ U⟩
  | succ n ih =>
    obtain ⟨T, hT, hn⟩ := ih
    obtain ⟨u, hu, hfix⟩ := 𝒰.exists_fixed
    have := T.2.1
    have hline (w : U) (hw : ∀ g, 𝒰.act g w = w) : ∀ g, ∀ v ∈ ℝ ∙ w, 𝒰.act g v = v :=
      fun g v hv => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
        rw [map_smul, hw]
    obtain ⟨f, hf, hfT⟩ := 𝒰.exists_copy (ℝ ∙ u) T.1 inferInstance T.2.1 fun g v hv =>
      (hline u hfix g v hv).symm ▸ hv
    let w := f ⟨u, Submodule.mem_span_singleton_self u⟩
    have hw : w ≠ 0 := fun h => hu (congrArg Subtype.val (f.injective (h.trans f.map_zero.symm)))
    have hw' : ∀ g, 𝒰.act g w = w := fun g => (hf g _ _ (hfix g).symm).symm
    have hT' : ∀ g, ∀ t ∈ T.1 ⊔ ℝ ∙ w, 𝒰.act g t = t := fun g t ht => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ht
      rw [map_add, hT g a ha, hline w hw' g b hb]
    refine ⟨⟨T.1 ⊔ ℝ ∙ w, inferInstance, fun g v hv => (hT' g v hv).symm ▸ hv⟩, hT', ?_⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq T.1 (ℝ ∙ w)
    have h' : T.1 ⊓ ℝ ∙ w = ⊥ := (Submodule.isOrtho_iff_le.2
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hfT _))).symm.disjoint.eq_bot
    rwa [h', finrank_bot, add_zero, finrank_span_singleton hw, hn] at h

variable (H : Subgroup G)

/-- A universe of `G` as a universe of a subgroup `H`. -/
def restrictUniverse (𝒰 : GUniverse G U) : GUniverse H U where
  act := 𝒰.act.comp H.subtype
  continuous_act u := (𝒰.continuous_act u).comp continuous_subtype_val
  isUniverse := 𝒰.isUniverse
  exists_invariant_le W hW :=
    let ⟨V, h₁, h₂, h₃⟩ := 𝒰.exists_invariant_le W hW
    ⟨V, h₁, fun h => h₂ h, h₃⟩
  exists_fixed :=
    let ⟨u, hu, h⟩ := 𝒰.exists_fixed
    ⟨u, hu, fun g => h g⟩
  exists_copy V W hV hW _ := by
    obtain ⟨V', h₁, h₂, h₃⟩ := 𝒰.exists_invariant_le V hV
    obtain ⟨f, hf, hfW⟩ := 𝒰.exists_copy V' W h₁ hW h₂
    exact ⟨f.comp ⟨Submodule.inclusion h₃, fun _ => rfl⟩, fun g v v' h => hf g _ _ h,
      fun v => hfW _⟩

/-- An indexing space of `G` as an indexing space of a subgroup `H`. -/
def restrictIndex (W : 𝒰.indexingSet) : (restrictUniverse H 𝒰).indexingSet :=
  ⟨W.1, W.2.1, fun h => W.2.2 h⟩

variable {H} in
theorem restrictIndex_fixed {T : 𝒰.indexingSet} (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t) :
    ∀ h, ∀ t ∈ (restrictIndex H T).1, (restrictUniverse H 𝒰).act h t = t :=
  fun h => hT h

variable {H} in
theorem finrank_restrictIndex {T : 𝒰.indexingSet} {n : ℕ} (hn : Module.finrank ℝ T.1 = n) :
    Module.finrank ℝ (restrictIndex H T).1 = n :=
  hn

section ClassMap

variable {H} {X : GPrespectrum.{0, 0, 0} 𝒰} {Y : GPrespectrum.{0, 0, 0} (restrictUniverse H 𝒰)}
  {T T' : 𝒰.indexingSet} {A : Type} [TopologicalSpace A] {B : Set A} {a : G → A → A}

/-- Continuous maps `e_W` from the spaces of a `G`-prespectrum `X` to those of an `H`-prespectrum
`Y` form a *restriction map* when they keep the base points and commute with the actions of `H` and
with the structure maps. -/
def IsRestrictionMap (e : ∀ W : 𝒰.indexingSet, C(X.space W, Y.space (restrictIndex H W))) : Prop :=
  (∀ W, e W (X.base W) = Y.base _) ∧ (∀ W (h : H) x, e W (X.act W h x) = Y.act _ h (e W x)) ∧
    ∀ V W (hVW : V.1 ≤ W.1) x r, e W (X.structureMap V W hVW (x, r)) =
      Y.structureMap (restrictIndex H V) (restrictIndex H W) hVW (e V x, r)

variable {e : ∀ W : 𝒰.indexingSet, C(X.space W, Y.space (restrictIndex H W))}
  (he : IsRestrictionMap e)

/-- The representative `e ∘ f`, which is only asked to be `H`-equivariant. -/
def restrictRep {W : 𝒰.indexingSet} (f : X.StableRep ⊤ T B a W) :
    Y.StableRep ⊤ (restrictIndex H T) B (fun h => a h) (restrictIndex H W) where
  le := f.le
  toFun := (e W).comp f.toFun
  map_infty y := (congrArg (e W) (f.map_infty y)).trans (he.1 W)
  map_base p y hy := (congrArg (e W) (f.map_base p y hy)).trans (he.1 W)
  map_act h _ p q y hq :=
    (congrArg (e W) (f.map_act h (Subgroup.mem_top _) p q y hq)).trans (he.2.1 W h _)

/-- The map of stable classes given by a restriction map. -/
def restrictClass : X.StableClasses ⊤ T B a →
    Y.StableClasses ⊤ (restrictIndex H T) B fun h => a h :=
  Quot.map (fun f => ⟨restrictIndex H f.1, restrictRep he f.2⟩)
    fun _ f' ⟨h, F, h0, h1, hi, hb, ha⟩ =>
      ⟨h, (e f'.1).comp F, fun x => congrArg (e f'.1) (h0 x),
        fun p y q r hpqr => (congrArg (e f'.1) (h1 p y q r hpqr)).trans (he.2.2 _ _ h _ _),
        fun t y => (congrArg (e f'.1) (hi t y)).trans (he.1 _),
        fun t p y hy => (congrArg (e f'.1) (hb t p y hy)).trans (he.1 _),
        fun t g _ p q y hq => (congrArg (e f'.1) (ha t g (Subgroup.mem_top _) p q y hq)).trans
          (he.2.1 _ g _)⟩

/-- A fixed line of `G` as a fixed line of `H`. -/
def restrictLine (L : LineData T T') : LineData (restrictIndex H T) (restrictIndex H T') where
  V := restrictIndex H L.V
  hT := L.hT
  hTV := L.hTV
  e := L.e
  fix h := L.fix h

/-- The map of stable classes respects the pinch sums in each circle coordinate. -/
theorem restrictClass_addAtCls {m : ℕ} (i : Fin m) (x y : X.cubeClasses ⊤ T B a m) :
    (restrictClass he (addAtCls i x y) :
        Y.cubeClasses ⊤ (restrictIndex H T) B (fun h => a h) m) =
      addAtCls i (restrictClass he x) (restrictClass he y) := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  have key : ∀ {W : 𝒰.indexingSet} (f g : X.CRep ⊤ T B a m W),
      (restrictRep he (pinchAt i f g) : Y.CRep ⊤ (restrictIndex H T) B (fun h => a h) m _) =
        pinchAt i (restrictRep he f) (restrictRep he g) := fun f g =>
    StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
      obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
      refine (congrArg (e _) (pinchAt_apply f g p c y t ht)).trans (Eq.trans ?_
        (pinchAt_apply (X := Y) (restrictRep he f) (restrictRep he g) p c y t ht).symm)
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> rfl)
  have hl : V.1 ≤ (indexSup V V').1 := le_sup_left
  have hr : V'.1 ≤ (indexSup V V').1 := le_sup_right
  show (restrictClass he (addAtCls i f.cls g.cls) :
      Y.cubeClasses ⊤ (restrictIndex H T) B (fun h => a h) m) =
    addAtCls i (restrictClass he f.cls) (restrictClass he g.cls)
  rw [← StableRep.cls_stab hl f, ← StableRep.cls_stab hr g, addAtCls_cls]
  exact (congrArg StableRep.cls (key _ _)).trans (addAtCls_cls _ _).symm

/-- The map of stable classes is additive for the sum along a fixed line. -/
theorem restrictClass_lineSum (L : LineData T T') (x y : X.StableClasses ⊤ T B a) :
    restrictClass he (lineSum L x y) =
      lineSum (restrictLine L) (restrictClass he x) (restrictClass he y) := by
  obtain ⟨x, rfl⟩ := (lineEquiv L (consOne B a)).surjective x
  obtain ⟨y, rfl⟩ := (lineEquiv L (consOne B a)).surjective y
  have key : ∀ z : X.cubeClasses ⊤ T' B a 1,
      restrictClass he (StableClasses.lineJoin L (consOne B a) z) =
        StableClasses.lineJoin (restrictLine L) (consOne B fun h : H => a h)
          (restrictClass he z) := fun z => by
    induction z using Quot.ind with | mk g => ?_
    refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => ?_))
    induction p using OnePoint.rec with
    | infty => exact he.1 _
    | coe p => rfl
  exact (congrArg (restrictClass he) (lineSum_lineJoin L x y)).trans ((key _).trans
    ((congrArg (StableClasses.lineJoin (restrictLine L) _) (restrictClass_addAtCls he 0 x y)).trans
      ((lineSum_lineJoin (restrictLine L) _ _).symm.trans
        (congrArg₂ (lineSum (restrictLine L)) (key x).symm (key y).symm))))

end ClassMap

variable {H} in
/-- On the levels of an orthogonal `G`-spectrum the identity is a restriction map. -/
theorem isRestrictionMap_id (X : OrthogonalGSpectrum.{0} G) :
    IsRestrictionMap (X := (underlyingPrespectrum 𝒰).functor.obj X)
      (Y := (underlyingPrespectrum (restrictUniverse H 𝒰)).functor.obj ((restrict H).obj X))
      fun W => ContinuousMap.id (X.obj.V.X (Module.finrank ℝ W.1)) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

variable (𝒰)

/-- An indexing space with trivial action, of dimension `-k` for negative `k` and zero otherwise. -/
def fixedIndex (k : ℤ) : 𝒰.indexingSet := (exists_fixedIndex 𝒰 (-k).toNat).choose

theorem fixedIndex_fixed (k : ℤ) : ∀ g, ∀ t ∈ (fixedIndex 𝒰 k).1, 𝒰.act g t = t :=
  (exists_fixedIndex 𝒰 (-k).toNat).choose_spec.1

theorem finrank_fixedIndex (k : ℤ) : Module.finrank ℝ (fixedIndex 𝒰 k).1 = (-k).toNat :=
  (exists_fixedIndex 𝒰 (-k).toNat).choose_spec.2

/-- The homotopy group `π_k^G` as a functor on orthogonal `G`-spectra. -/
abbrev homotopyGroup (k : ℤ) : OrthogonalGSpectrum.{0} G ⥤ AddCommGrpCat.{0} :=
  homotopyFunctor k (fixedIndex 𝒰 k) (fixedIndex_fixed 𝒰 k) (finrank_fixedIndex 𝒰 k)

/-- The homotopy group `π_k^H` as a functor on orthogonal `H`-spectra, for a subgroup `H` of `G`,
in a universe of `G`. -/
abbrev subgroupHomotopyGroup (k : ℤ) : OrthogonalGSpectrum.{0} H ⥤ AddCommGrpCat.{0} :=
  homotopyFunctor k (restrictIndex H (fixedIndex 𝒰 k)) (restrictIndex_fixed (fixedIndex_fixed 𝒰 k))
    (finrank_restrictIndex (finrank_fixedIndex 𝒰 k))

/-- The restriction homomorphism from `π_k^G(X)` to `π_k^H(X)`, natural in the orthogonal
`G`-spectrum `X`: the class of a `G`-map goes to the class of the same map as an `H`-map. -/
def restriction (k : ℤ) : homotopyGroup 𝒰 k ⟶ restrict H ⋙ subgroupHomotopyGroup 𝒰 H k where
  app X := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (restrictClass (isRestrictionMap_id X)) fun x y =>
      let L := (someLine (fixedIndex 𝒰 k)).2
      (congrArg (restrictClass _) (stableGroup_add_eq_lineSum L x y)).trans
        ((restrictClass_lineSum _ L x y).trans
          (stableGroup_add_eq_lineSum (restrictLine L) _ _).symm))
  naturality _ _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    Quot.inductionOn x fun _ => rfl)

end ComplementaryLemmas
