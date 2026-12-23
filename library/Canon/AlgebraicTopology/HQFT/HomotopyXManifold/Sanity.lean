import Canon.AlgebraicTopology.HQFT.HomotopyXManifold

open scoped Manifold ContDiff
open Set

noncomputable section

namespace HQFT.Sanity

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type} [CommRing K]

/-- The empty type as an `n`-manifold. -/
instance instChartedSpaceEmpty : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty :=
  ChartedSpace.empty _ _

/-- The empty type as an `(n+1)`-manifold with boundary. -/
instance instChartedSpaceEmptyHalf : ChartedSpace (EuclideanHalfSpace (n + 1)) PEmpty :=
  ChartedSpace.empty _ _

/-- A map out of an empty space is a closed embedding. -/
theorem hxm_isClosedEmbedding_of_isEmpty {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [IsEmpty α] (f : α → β) : Topology.IsClosedEmbedding f :=
  .of_continuous_injective_isClosedMap (continuous_iff_continuousAt.2 isEmptyElim)
    (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, image_empty]
      exact isClosed_empty

/-- All representatives of a class of maps out of an empty space coincide. -/
theorem rep_eq_of_isEmpty {M : Type} [TopologicalSpace M] {S : Set M}
    {G : BasedMap.HomotopyClass X x M S}
    (hM : IsEmpty M) (g g' : G.Rep) : g = g' :=
  Subtype.ext (Subtype.ext (ContinuousMap.ext fun m => (hM.false m).elim))

/-- The empty pointed closed `n`-manifold. -/
def hxmEmptyPointed (n : ℕ) : PointedClosedManifold.{0} n where
  M := PEmpty
  orientation := ⟨fun p => p.elim, fun p => p.elim⟩
  basepoints := ∅
  existsUnique_basepoint m := m.elim

/-- `hxmEmptyPointed` is empty. -/
instance (n : ℕ) : IsEmpty (hxmEmptyPointed n).M := inferInstanceAs (IsEmpty PEmpty)

variable (X x n) in
/-- The unique map of pairs out of the empty manifold. -/
def emptyMap : BasedMap X x (hxmEmptyPointed n).M (hxmEmptyPointed n).basepoints :=
  ⟨⟨fun p => p.elim, continuous_of_const fun a => a.elim⟩, fun _ hp => hp.elim⟩

variable (X x n) in
/-- The empty homotopy X-manifold. -/
def emptyHXM : HomotopyXManifold.{0} X x n :=
  { hxmEmptyPointed n with charClass := BasedMap.HomotopyClass.mk (emptyMap X x n) }

variable (X x n) in
/-- The unique representative of the class of the empty homotopy X-manifold. -/
def emptyRep : (emptyHXM X x n).charClass.Rep := ⟨emptyMap X x n, rfl⟩

/-- The empty cobordism `(∅, ∅, ∅)`. -/
def hxmEmptyCobordism (n : ℕ) : Cobordism.{0} n where
  W := PEmpty
  orientation := ⟨fun p => p.elim, fun p => p.elim⟩
  base₀ := hxmEmptyPointed n
  base₁ := hxmEmptyPointed n
  incl₀ := fun p => PEmpty.elim p
  incl₁ := fun p => PEmpty.elim p
  isClosedEmbedding₀ := hxm_isClosedEmbedding_of_isEmpty _
  isClosedEmbedding₁ := hxm_isClosedEmbedding_of_isEmpty _
  contMDiff₀ := fun p => PEmpty.elim p
  contMDiff₁ := fun p => PEmpty.elim p
  disjoint_range := Set.disjoint_left.2 fun p => PEmpty.elim p
  range_union := Set.ext fun p => PEmpty.elim p
  orientation₀ := fun p => PEmpty.elim p
  orientation₁ := fun p => PEmpty.elim p

variable (X x n) in
/-- The empty X-cobordism. -/
def emptyXCobHX : XCobordism.{0} X x n :=
  { hxmEmptyCobordism n with
    charMap := ContinuousMap.const _ x
    charMap_basepoint₀ := fun p => PEmpty.elim p
    charMap_basepoint₁ := fun p => PEmpty.elim p }

variable (X x n) in
/-- The empty homotopy X-cobordism. -/
def emptyHXC : HomotopyXCobordism.{0} X x n :=
  { hxmEmptyCobordism n with
    charClass := BasedMap.HomotopyClass.mk ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩ }

variable (X x n) in
/-- The representative `const x` of the class of the empty homotopy X-cobordism. -/
def emptyHXCRep : (emptyHXC X x n).charClass.Rep :=
  ⟨⟨ContinuousMap.const _ x, fun _ _ => rfl⟩, rfl⟩

/-- The X-homeomorphism between two empty X-manifolds. -/
def hxmXHomeomorphOfIsEmpty (M N : XManifold.{0} X x n) (hM : IsEmpty M.M) (hN : IsEmpty N.M) :
    M.XHomeomorph N where
  toDiffeomorph :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun m => isEmptyElim m
      contMDiff_invFun := fun m => isEmptyElim m }
  isPreserving m := isEmptyElim m
  image_basepoints := Set.ext fun m => isEmptyElim m
  charMap_comp m := isEmptyElim m

variable (X x n) in
/-- The cylinder `∅ × [0, 1] = ∅` from the unique representative to itself. -/
def emptyCylinderHX : (emptyHXM X x n).Cylinder (emptyRep X x n) (emptyRep X x n) (emptyXCobHX X x n) :=
  haveI : IsEmpty (emptyHXM X x n).M := ⟨fun p => PEmpty.elim p⟩
  haveI : IsEmpty (emptyXCobHX X x n).W := ⟨fun p => PEmpty.elim p⟩
  { toDiffeomorph :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun p => isEmptyElim p
        contMDiff_invFun := fun p => isEmptyElim p }
    base₀ := hxmXHomeomorphOfIsEmpty _ _ ⟨fun p => PEmpty.elim p⟩ ⟨fun p => PEmpty.elim p⟩
    base₁ := hxmXHomeomorphOfIsEmpty _ _ ⟨fun p => PEmpty.elim p⟩ ⟨fun p => PEmpty.elim p⟩
    zero := fun m => isEmptyElim m
    one := fun m => isEmptyElim m
    charMap_basepoint := fun p _ => isEmptyElim p }

/-- The identity X-homeomorphism of a homotopy X-manifold. -/
def hRefl (M : HomotopyXManifold.{0} X x n) : M.XHomeomorph M where
  toDiffeomorph := Diffeomorph.refl _ _ _
  isPreserving m := by
    simp only [Diffeomorph.coe_refl, mfderiv_id, id,
      Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
    rw [ContinuousLinearMap.coe_id]
    change (0 : ℝ) < LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
    rw [LinearMap.det_id]
    exact one_pos
  image_basepoints := by simp only [Diffeomorph.coe_refl, id_eq, image_id_eq]
  charClass_comp := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep M.charClass
    rw [← hg]
    rfl

variable (X x n K) in
/-- HQFT data with `A_M = K`, every `f_#` the identity and `τ(W) = c • id`. -/
def scalarData (c : K) : Data.{0} X x n K where
  space _ := ModuleCat.of K K
  act _ := LinearEquiv.refl K K
  τ _ := c • LinearMap.id

/-- Two maps of pairs have the same class iff they are homotopic rel the base points. -/
theorem homotopyClass_mk_eq_iff {M : Type} [TopologicalSpace M] {S : Set M}
    (g g' : BasedMap X x M S) :
    BasedMap.HomotopyClass.mk g = BasedMap.HomotopyClass.mk g' ↔ g.1.HomotopicRel g'.1 S :=
  ⟨fun h => Quotient.exact (s := BasedMap.setoid X x M S) h,
    fun h => Quotient.sound (s := BasedMap.setoid X x M S) h⟩

/-- On `(ℝ, {0}) → (ℝ, 0)` the identity and the zero map are different maps with the same
class: the class forgets the map up to homotopy rel `{0}`. -/
theorem homotopyClass_id_eq_zero :
    BasedMap.HomotopyClass.mk (X := ℝ) (x := 0) (M := ℝ) (S := {0})
        ⟨ContinuousMap.id ℝ, fun _ hp => hp⟩ =
      BasedMap.HomotopyClass.mk ⟨ContinuousMap.const ℝ 0, fun _ _ => rfl⟩ :=
  Quotient.sound ⟨{ toFun := fun p => (1 - (p.1 : ℝ)) * p.2
                    continuous_toFun := by fun_prop
                    map_zero_left := fun y => by simp
                    map_one_left := fun y => by simp
                    prop' := fun t y hy => by rw [Set.mem_singleton_iff.1 hy]; exact mul_zero _ }⟩

/-- Degenerate: over a one-point target there is exactly one class of maps of pairs, so a
homotopy X-manifold over a point is just its pointed closed manifold. -/
theorem homotopyClass_point_subsingleton {M : Type} [TopologicalSpace M] {S : Set M} :
    Subsingleton (BasedMap.HomotopyClass PUnit.{1} PUnit.unit M S) :=
  ⟨fun G G' => Quotient.inductionOn₂ G G' fun g g' => by
    have : g = g' := Subtype.ext (ContinuousMap.ext fun _ => rfl)
    subst this; rfl⟩

/-- Non-instance: for nonempty `M`, the two constant maps `M → Bool` (no base points) are not
in one class, so the quotient does not collapse every map. -/
theorem homotopyClass_bool_const_ne {M : Type} [TopologicalSpace M] [Nonempty M] :
    BasedMap.HomotopyClass.mk
        (⟨ContinuousMap.const M true, by simp⟩ : BasedMap Bool true M ∅) ≠
      BasedMap.HomotopyClass.mk ⟨ContinuousMap.const M false, by simp⟩ := by
  intro h
  obtain ⟨F⟩ := (homotopyClass_mk_eq_iff _ _).1 h
  obtain ⟨m⟩ := ‹Nonempty M›
  have hc : Continuous fun t : unitInterval => F.toHomotopy (t, m) :=
    F.toHomotopy.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp at this

/-- An X-homeomorphism of X-manifolds is one of the underlying homotopy X-manifolds. -/
theorem nonempty_xHomeomorph_toHomotopy {M N : XManifold.{0} X x n} (f : M.XHomeomorph N) :
    Nonempty (M.toHomotopy.XHomeomorph N.toHomotopy) :=
  ⟨{ toDiffeomorph := f.toDiffeomorph
     isPreserving := f.isPreserving
     image_basepoints := f.image_basepoints
     charClass_comp :=
       congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext f.charMap_comp)) }⟩

/-- An X-homeomorphism `f : (M, G) → (N, G')` pulls representatives of `G'` back to
representatives of `G`. -/
theorem mk_comap_eq_of_xHomeomorph {M N : HomotopyXManifold.{0} X x n} (f : M.XHomeomorph N)
    (g : BasedMap X x N.M N.basepoints) (hg : BasedMap.HomotopyClass.mk g = N.charClass) :
    BasedMap.HomotopyClass.mk (g.comap ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩
      ((mapsTo_image _ _).mono_right f.image_basepoints.subset)) = M.charClass :=
  (congrArg (BasedMap.HomotopyClass.comap _ _) hg).trans f.charClass_comp

/-- The identity is not an X-homeomorphism from a nonempty `(M, G)` to `M` with the reversed
orientation. -/
theorem hxm_isEmpty_of_xHomeomorph_reverse (M : HomotopyXManifold.{0} X x n)
    (h : M.XHomeomorph { M with orientation := M.orientation.reverse })
    (hid : ∀ m, h.toDiffeomorph m = m) : IsEmpty M.M := by
  refine ⟨fun m => ?_⟩
  have hf : ⇑h.toDiffeomorph = id := funext hid
  have := h.isPreserving m
  rw [hf] at this
  simp only [mfderiv_id, id, ManifoldOrientation.reverse, mul_neg, Int.units_mul_self,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at this
  rw [ContinuousLinearMap.coe_id] at this
  change (0 : ℝ) < -LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)
    at this
  rw [LinearMap.det_id] at this
  linarith

/-- With `A = ℚ` and `τ = 0`, the state module of the empty homotopy X-manifold is `0`: the
identification along the cylinder `∅ × [0, 1]` forces every component to vanish. -/
theorem stateModule_scalarData_zero :
    (scalarData X x n ℚ 0).stateModule (emptyHXM X x n) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => (Submodule.mem_bot ℚ).2 (funext fun g => ?_)
  obtain rfl := rep_eq_of_isEmpty ⟨fun p => PEmpty.elim p⟩ g (emptyRep X x n)
  simp only [Data.stateModule, Submodule.mem_iInf, LinearMap.mem_eqLocus] at ha
  have h := ha _ _ _ (emptyCylinderHX X x n)
  exact h.symm.trans (zero_smul ℚ (a (emptyRep X x n)))

/-- With `A = K` and all maps the identity, every family over the (unique) representative of the
empty homotopy X-manifold is a state: the state module is `A(∅) = K`. -/
theorem stateModule_scalarData_one :
    (scalarData X x n K 1).stateModule (emptyHXM X x n) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  simp only [Data.stateModule, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  intro g g' W C
  obtain rfl := rep_eq_of_isEmpty ⟨fun p => PEmpty.elim p⟩ g g'
  exact one_smul K (a g)

/-- A map homotopic rel the base points of `∂W` to a representative of `G` is a representative
of `G`. -/
theorem mk_eq_charClass_of_homotopicRel (W : HomotopyXCobordism.{0} X x n) (g : W.charClass.Rep)
    (g' : C(W.W, X))
    (h' : ∀ p ∈ W.incl₀ '' W.base₀.basepoints ∪ W.incl₁ '' W.base₁.basepoints,
      g' p = x)
    (h : g.1.1.HomotopicRel g'
      (W.incl₀ '' W.base₀.basepoints ∪ W.incl₁ '' W.base₁.basepoints)) :
    BasedMap.HomotopyClass.mk ⟨g', h'⟩ = W.charClass :=
  ((homotopyClass_mk_eq_iff g.1 ⟨g', h'⟩).2 h).symm.trans g.2

/-- The bases of the X-cobordism `(W, g)` are the X-manifolds of the restrictions `g|M₀ ∈ G₀`,
`g|M₁ ∈ G₁`. -/
theorem rep_xBase_eq (W : HomotopyXCobordism.{0} X x n) (g : W.charClass.Rep) :
    (W.rep g).xBase₀ = W.hBase₀.rep (W.res₀ g) ∧
      (W.rep g).xBase₁ = W.hBase₁.rep (W.res₁ g) :=
  ⟨rfl, rfl⟩

/-- Degenerate: over a one-point target a homotopy X-cobordism is just its cobordism (two with
the same underlying cobordism are equal). -/
theorem homotopyXCobordism_point_ext (W W' : HomotopyXCobordism.{0} PUnit.{1} PUnit.unit n)
    (h : W.toCobordism = W'.toCobordism) : W = W' := by
  cases W with
  | mk C G =>
  cases W' with
  | mk C' G' =>
  cases h
  exact congrArg (HomotopyXCobordism.mk C)
    (@Subsingleton.elim _ homotopyClass_point_subsingleton G G')

/-- On the empty homotopy X-cobordism, `τ(W, G)` is unique for any HQFT data. -/
theorem subsingleton_homotopyTau (D : Data.{0} X x n K) :
    Subsingleton (D.HomotopyTau (emptyHXC X x n)) := by
  refine ⟨fun T T' => ?_⟩
  have key : T.toLinearMap = T'.toLinearMap := LinearMap.ext fun a => Subtype.ext (funext
    fun g₁ => by
      obtain rfl := rep_eq_of_isEmpty ⟨fun p => PEmpty.elim p⟩ g₁
        ((emptyHXC X x n).res₁ (emptyHXCRep X x n))
      exact (LinearMap.congr_fun (T.proj_comp _) a).trans
        (LinearMap.congr_fun (T'.proj_comp _) a).symm)
  cases T
  cases T'
  cases key
  rfl

/-- For `A = ℚ`, identity maps, every `τ(W, G)` of the empty homotopy X-cobordism is injective
(it is the identity of `A(∅) = ℚ`). -/
theorem injective_homotopyTau (T : (scalarData X x n ℚ 1).HomotopyTau (emptyHXC X x n)) :
    Function.Injective T.toLinearMap := by
  intro a b hab
  refine Subtype.ext (funext fun g₀ => ?_)
  obtain rfl := rep_eq_of_isEmpty ⟨fun p => PEmpty.elim p⟩ g₀
    ((emptyHXC X x n).res₀ (emptyHXCRep X x n))
  have ha := LinearMap.congr_fun (T.proj_comp (emptyHXCRep X x n)) a
  have hb := LinearMap.congr_fun (T.proj_comp (emptyHXCRep X x n)) b
  have h1 : (1 : ℚ) • a.1 ((emptyHXC X x n).res₀ (emptyHXCRep X x n)) =
      (1 : ℚ) • b.1 ((emptyHXC X x n).res₀ (emptyHXCRep X x n)) :=
    ha.symm.trans (Eq.trans (congrArg (fun v => (scalarData X x n ℚ 1).stateProj
      (emptyHXC X x n).hBase₁ ((emptyHXC X x n).res₁ (emptyHXCRep X x n)) v) hab) hb)
  simpa using h1

/-- For `A = K`, identity maps, the empty homotopy X-cobordism has a `τ(W, G)` (the identity). -/
theorem nonempty_homotopyTau : Nonempty ((scalarData X x n K 1).HomotopyTau (emptyHXC X x n)) :=
  ⟨{ toLinearMap := LinearMap.id
     proj_comp := fun _ => LinearMap.ext fun _ => (one_smul K _).symm }⟩

/-- The identity X-homeomorphism acts as the identity on `A(M, G)`, for every HQFT. -/
theorem homotopyAct_refl (H : HQFT.{0} X x n K) (M : HomotopyXManifold.{0} X x n) :
    H.homotopyAct (hRefl M) = LinearMap.id := by
  refine LinearMap.ext fun a => Subtype.ext (funext fun g => ?_)
  have e := H.act_comp ((hRefl M).atRep g) ((hRefl M).atRep g) ((hRefl M).atRep g) fun _ => rfl
  have hv : H.act ((hRefl M).atRep g) (a.1 g) =
      H.act ((hRefl M).atRep g) (H.act ((hRefl M).atRep g) (a.1 g)) :=
    congrArg (fun φ => φ (a.1 g)) e
  exact ((H.act ((hRefl M).atRep g)).injective hv).symm

/-- On the component of a representative `g ∈ G'`, `f_#` is `f_# : A(M, g ∘ f) → A(N, g)`. -/
theorem stateProj_comp_homotopyAct (H : HQFT.{0} X x n K) {M N : HomotopyXManifold.{0} X x n}
    (f : M.XHomeomorph N) (g : N.charClass.Rep) :
    H.toData.stateProj N g ∘ₗ H.homotopyAct f =
      (H.act (f.atRep g)).toLinearMap ∘ₗ H.toData.stateProj M (f.pullRep g) :=
  rfl

/-- Under the canonical projections, `f_#` is the X-manifold action at `g` and `g ∘ f`. -/
theorem stateProj_homotopyAct (H : HQFT.{0} X x n K) {M N : HomotopyXManifold.{0} X x n}
    (f : M.XHomeomorph N) (g : N.charClass.Rep) (a : H.toData.stateModule M) :
    H.toData.stateProj N g (homotopyAct H f a) = H.act (f.atRep g) (H.toData.stateProj M (f.pullRep g) a) :=
  rfl

/-- Transport of a component along an equality of representatives, for two
X-homeomorphisms with the same underlying map. -/
theorem act_rep_congr (H : HQFT.{0} X x n K) {M : HomotopyXManifold.{0} X x n}
    (a : H.toData.stateModule M) {P : XManifold.{0} X x n} {r r' : M.charClass.Rep} (hr : r = r')
    (e : (M.rep r).XHomeomorph P) (e' : (M.rep r').XHomeomorph P)
    (he : ∀ m, e.toDiffeomorph m = e'.toDiffeomorph m) :
    H.act e (a.1 r) = H.act e' (a.1 r') := by
  subst hr
  have : e = e' := by
    cases e
    cases e'
    congr
    ext m
    exact he m
  rw [this]

/-- Functoriality: `(g ∘ f)_# = g_# ∘ f_#`, for any X-homeomorphism `h` that is pointwise
`g ∘ f`. -/
theorem homotopyAct_comp (H : HQFT.{0} X x n K) {M N L : HomotopyXManifold.{0} X x n}
    (f : M.XHomeomorph N) (g : N.XHomeomorph L) (h : M.XHomeomorph L)
    (hh : ∀ m, h.toDiffeomorph m = g.toDiffeomorph (f.toDiffeomorph m)) :
    homotopyAct H h = homotopyAct H g ∘ₗ homotopyAct H f := by
  ext a : 1
  apply Subtype.ext
  funext l
  show H.toData.stateProj L l (homotopyAct H h a) =
    H.toData.stateProj L l (homotopyAct H g (homotopyAct H f a))
  rw [stateProj_homotopyAct, stateProj_homotopyAct, stateProj_homotopyAct]
  have hr : h.pullRep l = f.pullRep (g.pullRep l) := by
    apply Subtype.ext
    apply Subtype.ext
    ext m
    show l.1.1 (h.toDiffeomorph m) = l.1.1 (g.toDiffeomorph (f.toDiffeomorph m))
    rw [hh]
  let F := f.atRep (g.pullRep l)
  let G := g.atRep l
  calc H.act (h.atRep l) (H.toData.stateProj M (h.pullRep l) a)
      = H.act (F.trans G) (a.1 (f.pullRep (g.pullRep l))) :=
        act_rep_congr H a hr _ _ (fun m => hh m)
    _ = _ := by
        rw [H.act_comp F G (F.trans G) (fun m => rfl)]
        rfl

/-- Degenerate witness: the empty cylinder `∅ × [0, 1] = ∅` over the empty homotopy
`(ℝ, 1)`-manifold of dimension `1`, from its unique representative to itself. -/
def emptyCylinderRealHX :
    (emptyHXM ℝ 1 1).Cylinder (emptyRep ℝ 1 1) (emptyRep ℝ 1 1) (emptyXCobHX ℝ 1 1) :=
  emptyCylinderHX ℝ 1 1

/-- Degenerate witness: the empty homotopy `(ℝ, 1)`-cobordism of dimension `1 + 1`. -/
def emptyHXCReal : HomotopyXCobordism.{0} ℝ 1 1 := emptyHXC ℝ 1 1

/-- Degenerate witness: `τ(∅, G) = id` for the data `A = ℚ`, identity actions, `τ = id`, on the
empty homotopy `(ℝ, 1)`-cobordism. -/
def emptyHomotopyTauReal : (scalarData ℝ 1 1 ℚ 1).HomotopyTau (emptyHXC ℝ 1 1) where
  toLinearMap := LinearMap.id
  proj_comp _ := LinearMap.ext fun _ => (one_smul ℚ _).symm

end HQFT.Sanity

end
