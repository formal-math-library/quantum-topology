import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Mathlib.Topology.UnitInterval

/-!
# Stable homotopy classes of equivariant maps

For a `G`-prespectrum `X` on a `G`-universe, a subgroup `H`, an indexing space
`T` and a space `A` with a subspace `B`, this file defines the colimit over the indexing spaces
`W ⊇ T` of the based `H`-homotopy classes of maps `S^{W-T} ∧ A/B → X W`, together with its
functoriality in `X` and in `(A, B)`.

Main definitions:

* `CoordinateFree.GPrespectrum.StableRep`: a representative at one level `W`;
* `CoordinateFree.GPrespectrum.StableClasses`: the colimit of the homotopy classes;
* `CoordinateFree.GPrespectrum.homotopyGroup`: the case `A/B = S^n`, of degree `n - dim T`;
* `CoordinateFree.GPrespectrum.IsStablyContractible`: all these groups are trivial.
-/

universe w u v v'

open CategoryTheory OnePoint Topology unitInterval

noncomputable section

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {A : Type v'} [TopologicalSpace A]

/-- A representative at the level `W ⊇ T` of a stable class: a based, `H`-equivariant map
`S^{W-T} ∧ A/B → X W`, given by a map on `S^{W-T} × A` sending `∞ × A` and `S^{W-T} × B` to the
base point.

See more: schwede-global-homotopy-theory p.257
See more: schwede-global-homotopy-theory p.257
Convention: `A/B` is the based space; `H = ⊤`, `T = ⊥` and `B = {a₀}` is the case of a based `G`-space `(A, a₀)`. -/
@[ext]
structure StableRep (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G) (T : 𝒰.indexingSet)
    (B : Set A) (a : G → A → A) (W : 𝒰.indexingSet) where
  /-- `W` contains `T`. -/
  le : T.1 ≤ W.1
  /-- The map on `S^{W-T} × A`. -/
  toFun : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × A, X.space W)
  /-- `∞ × A` goes to the base point. -/
  map_infty : ∀ y, toFun (∞, y) = X.base W
  /-- `S^{W-T} × B` goes to the base point. -/
  map_base : ∀ p, ∀ y ∈ B, toFun (p, y) = X.base W
  /-- The map is `H`-equivariant. -/
  map_act : ∀ g ∈ H, ∀ (p q : ↥(W.1 ⊓ T.1ᗮ)) y, (q : U) = 𝒰.act g p →
    toFun (.some q, a g y) = X.act W g (toFun (.some p, y))

variable {X : GPrespectrum.{w, u, v} 𝒰} {H : Subgroup G} {T : 𝒰.indexingSet} {B : Set A}
  {a : G → A → A}

/-- A representative is homotopic, through based `H`-equivariant maps vanishing on `B`, to a map
whose values at the finite points satisfy `R`.

See more: schwede-global-homotopy-theory p.257
See more: schwede-global-homotopy-theory p.257 -/
def StableRep.HomotopicTo {W : 𝒰.indexingSet} (f : X.StableRep H T B a W)
    (R : ↥(W.1 ⊓ T.1ᗮ) → A → X.space W → Prop) : Prop :=
  ∃ F : C(I × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × A), X.space W), (∀ x, F (0, x) = f.toFun x) ∧
    (∀ p y, R p y (F (1, (.some p, y)))) ∧ (∀ t y, F (t, (∞, y)) = X.base W) ∧
    (∀ t p, ∀ y ∈ B, F (t, (p, y)) = X.base W) ∧ ∀ t, ∀ g ∈ H, ∀ (p q : ↥(W.1 ⊓ T.1ᗮ)) y,
      (q : U) = 𝒰.act g p → F (t, (.some q, a g y)) = X.act W g (F (t, (.some p, y)))

/-- `f'` at the level `W ⊇ V` is homotopic to the stabilisation of `f` at `V`, which takes
`(q + r, y)`, with `q ∈ V - T` and `r ∈ W - V`, to the structure map at `(f (q, y), r)`.

See more: schwede-global-homotopy-theory p.257
See more: schwede-global-homotopy-theory p.257
Convention: the sphere of `W - V` is smashed on the right, as in the structure maps of a prespectrum. -/
def StableRep.Stabilizes {V W : 𝒰.indexingSet} (f : X.StableRep H T B a V)
    (f' : X.StableRep H T B a W) : Prop :=
  ∃ h : V.1 ≤ W.1, f'.HomotopicTo fun p y z => ∀ (q : ↥(V.1 ⊓ T.1ᗮ)) (r : ↥(W.1 ⊓ V.1ᗮ)),
    (p : U) = q + r → z = X.structureMap V W h (f.toFun (.some q, y), .some r)

variable (X H T B a) in
/-- The colimit over the indexing spaces `W ⊇ T` of the homotopy classes of representatives:
representatives modulo homotopy and stabilisation.

See more: schwede-global-homotopy-theory p.257
See more: schwede-global-homotopy-theory p.257 -/
def StableClasses : Type _ :=
  Quot fun f f' : Σ W, X.StableRep H T B a W => f.2.Stabilizes f'.2

/-- The stable class of a representative. -/
def StableRep.cls {W : 𝒰.indexingSet} (f : X.StableRep H T B a W) : X.StableClasses H T B a :=
  Quot.mk _ ⟨W, f⟩

/-- The zero indexing space. -/
def botIndex : 𝒰.indexingSet :=
  ⟨⊥, inferInstance, fun g v hv => by
    rw [(Submodule.mem_bot ℝ).1 hv, map_zero]; exact Submodule.zero_mem _⟩

variable (X) in
/-- `π^G(A; X)` for a based `G`-space `(A, a₀)`: the classes with `H = G` and `T = 0`. -/
abbrev indexedClasses (a₀ : A) (a : G → A → A) : Type _ :=
  X.StableClasses ⊤ botIndex {a₀} a

/-- A map of `G`-prespectra pushes representatives forward levelwise.

See more: schwede-global-homotopy-theory p.257
See more: schwede-global-homotopy-theory p.257 -/
def StableRep.map {X Y : GPrespectrum.{w, u, v} 𝒰} (f : X ⟶ Y) {W : 𝒰.indexingSet}
    (g : X.StableRep H T B a W) : Y.StableRep H T B a W where
  le := g.le
  toFun := (f.toHom.map W).comp g.toFun
  map_infty y := by rw [ContinuousMap.comp_apply, g.map_infty, f.toHom.map_base]
  map_base p y hy := by rw [ContinuousMap.comp_apply, g.map_base p y hy, f.toHom.map_base]
  map_act k hk p q y hq := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, g.map_act k hk p q y hq, f.map_act]

/-- Pushing forward along a map of `G`-prespectra respects stabilisation. -/
theorem StableRep.Stabilizes.map {X Y : GPrespectrum.{w, u, v} 𝒰} (f : X ⟶ Y)
    {g g' : Σ W, X.StableRep H T B a W} (hs : g.2.Stabilizes g'.2) :
    (g.2.map f).Stabilizes (g'.2.map f) :=
  match hs with
  | ⟨h, F, h0, h1, hi, hb, ha⟩ =>
    ⟨h, (f.toHom.map g'.1).comp F, fun x => by rw [ContinuousMap.comp_apply, h0]; rfl,
      fun p y q r hpqr => by
        rw [ContinuousMap.comp_apply, h1 p y q r hpqr, f.toHom.map_structureMap]; rfl,
      fun t y => by rw [ContinuousMap.comp_apply, hi, f.toHom.map_base],
      fun t p y hy => by rw [ContinuousMap.comp_apply, hb t p y hy, f.toHom.map_base],
      fun t k hk p q y hq => by
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ha t k hk p q y hq, f.map_act]⟩

/-- A map of `G`-prespectra induces a map of stable classes.

See more: schwede-global-homotopy-theory p.257
See more: schwede-global-homotopy-theory p.257 -/
def StableClasses.map {X Y : GPrespectrum.{w, u, v} 𝒰} (f : X ⟶ Y) :
    X.StableClasses H T B a → Y.StableClasses H T B a :=
  Quot.map (fun g => ⟨g.1, g.2.map f⟩) fun _ _ hs => StableRep.Stabilizes.map f hs

variable (X H T) in
/-- The stable classes with `A/B = S^n`, written as a cube of one-point compactifications of `ℝ`
with trivial action: the homotopy group at `H` of degree `n - dim T`. -/
abbrev homotopyGroup (n : ℕ) : Type _ :=
  X.StableClasses H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} fun _ y => y

/-- A `G`-prespectrum is stably contractible when, at every closed subgroup `H`, its homotopy
groups of all integer degrees are trivial.

See more: schwede-global-homotopy-theory p.355
See more: schwede-global-homotopy-theory p.355
Convention: stated for `G`-prespectra on any `G`-universe; degree `n - dim T` runs over the indexing spaces `T` fixed by `H`, so over every integer. -/
def IsStablyContractible (C : GPrespectrum.{w, u, v} 𝒰) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ T : 𝒰.indexingSet,
    (∀ g ∈ H, ∀ t ∈ T.1, 𝒰.act g t = t) → ∀ n, Subsingleton (C.homotopyGroup H T n)

/-- A map on `S^Q × A' × S^R` based in both spheres gives a map on `S^S × A'`, for a closed
embedding of `S` in `Q × R`. -/
def onePointSplitExt {S Q R A' Y : Type*} [TopologicalSpace S] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace A'] [TopologicalSpace Y]
    (e : C(S, Q × R)) (he : IsClosedEmbedding e) (b : Y)
    (g : C(OnePoint Q × A' × OnePoint R, Y)) (hq : ∀ y r, g (∞, y, r) = b)
    (hr : ∀ q y, g (q, y, ∞) = b) : C(OnePoint S × A', Y) where
  toFun x := x.1.elim b fun s => g (.some (e s).1, x.2, .some (e s).2)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, y₀⟩
    induction x using OnePoint.rec with
    | coe s =>
      have ho : IsOpenEmbedding (Prod.map ((↑) : S → OnePoint S) (id : A' → A')) :=
        OnePoint.isOpenEmbedding_coe.prodMap .id
      refine (ho.continuousAt_iff (x := (s, y₀))).1 ?_
      have he : Continuous fun x : S × A' => e x.1 := e.continuous.comp continuous_fst
      exact (g.continuous.comp (((OnePoint.continuous_coe (X := Q)).comp
        (continuous_fst.comp he)).prodMk (continuous_snd.prodMk ((OnePoint.continuous_coe
          (X := R)).comp (continuous_snd.comp he))))).continuousAt
    | infty =>
      show Filter.Tendsto _ _ (𝓝 b)
      rw [(nhds_basis_opens b).tendsto_right_iff]
      rintro N ⟨hbN, hN⟩
      let g' : (OnePoint Q × OnePoint R) × A' → Y := fun x => g (x.1.1, x.2, x.1.2)
      have hg' : Continuous g' := g.continuous.comp (by fun_prop)
      have hD : IsCompact {x : OnePoint Q × OnePoint R | x.1 = ∞ ∨ x.2 = ∞} :=
        ((OnePoint.isClosed_infty.preimage continuous_fst).union
          (OnePoint.isClosed_infty.preimage continuous_snd)).isCompact
      obtain ⟨u, v, hu, hv, hDu, hyv, huv⟩ := generalized_tube_lemma hD
        (isCompact_singleton (x := y₀)) (hN.preimage hg') (by
          rintro ⟨⟨q, r⟩, y⟩ ⟨hx | hx, -⟩
          · show g (q, y, r) ∈ N
            rw [show q = ∞ from hx, hq]; exact hbN
          · show g (q, y, r) ∈ N
            rw [show r = ∞ from hx, hr]; exact hbN)
      have hK : IsCompact (Prod.map ((↑) : Q → OnePoint Q) ((↑) : R → OnePoint R) ⁻¹' uᶜ) := by
        rw [(OnePoint.isOpenEmbedding_coe.prodMap
          OnePoint.isOpenEmbedding_coe).isEmbedding.isCompact_iff,
          Set.image_preimage_eq_of_subset]
        · exact hu.isClosed_compl.isCompact
        · rintro ⟨q, r⟩ hx
          have hq' : q ≠ ∞ := fun e => hx (hDu (Or.inl e))
          have hr' : r ≠ ∞ := fun e => hx (hDu (Or.inr e))
          obtain ⟨q, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq'
          obtain ⟨r, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hr'
          exact ⟨(q, r), rfl⟩
      have hM : IsCompact (e ⁻¹' _) := he.isCompact_preimage hK
      refine Filter.mem_of_superset (prod_mem_nhds
        ((OnePoint.isOpen_compl_image_coe.2 ⟨?_, hM⟩).mem_nhds ?_)
        (hv.mem_nhds (hyv rfl))) ?_
      · refine IsClosed.preimage e.continuous (IsClosed.preimage ?_ hu.isClosed_compl)
        exact OnePoint.continuous_coe.prodMap OnePoint.continuous_coe
      · rintro ⟨s, -, hs⟩; exact OnePoint.coe_ne_infty s hs
      · rintro ⟨x, y⟩ ⟨hx, hy⟩
        induction x using OnePoint.rec with
        | infty => exact hbN
        | coe s =>
          by_cases hsu : ((↑(e s).1 : OnePoint Q), (↑(e s).2 : OnePoint R)) ∈ u
          · exact huv (Set.mk_mem_prod hsu hy)
          · exact (hx ⟨s, hsu, rfl⟩).elim

/-- The orthogonal complement of an indexing space is invariant. -/
theorem act_mem_orthogonal {T : 𝒰.indexingSet} (g : G) {x : U} (hx : x ∈ T.1ᗮ) :
    𝒰.act g x ∈ T.1ᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro t ht
  have e : t = 𝒰.act g (𝒰.act g⁻¹ t) := by
    show t = (𝒰.act g * 𝒰.act g⁻¹) t
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [e, LinearIsometryEquiv.inner_map_map]
  exact hx _ (T.2.2 _ _ ht)

/-- The sum of two indexing spaces. -/
def indexSup (V W : 𝒰.indexingSet) : 𝒰.indexingSet :=
  ⟨V.1 ⊔ W.1, by
    have := V.2.1; have := W.2.1
    exact Submodule.finiteDimensional_sup _ _, fun g x hx => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]; exact Submodule.add_mem_sup (V.2.2 g y hy) (W.2.2 g z hz)⟩

/-- For `T ≤ V ≤ W`, the orthogonal decomposition `W - T → (V - T) × (W - V)`. -/
def stabSplit {V W : 𝒰.indexingSet} (hT : T.1 ≤ V.1) (h : V.1 ≤ W.1) :
    C(↥(W.1 ⊓ T.1ᗮ), ↥(V.1 ⊓ T.1ᗮ) × ↥(W.1 ⊓ V.1ᗮ)) :=
  haveI := V.2.1
  ⟨fun p => (⟨V.1.starProjection p, V.1.starProjection_apply_mem _, by
      have e : V.1.starProjection (p : U) = p - (p - V.1.starProjection p) := by abel
      rw [e]
      exact T.1ᗮ.sub_mem p.2.2
        (Submodule.orthogonal_le hT (V.1.sub_starProjection_mem_orthogonal _))⟩,
     ⟨(p : U) - V.1.starProjection p, W.1.sub_mem p.2.1 (h (V.1.starProjection_apply_mem _)),
      V.1.sub_starProjection_mem_orthogonal _⟩),
   ((V.1.starProjection.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_subtype_val.sub (V.1.starProjection.continuous.comp
      continuous_subtype_val)).subtype_mk _)⟩

/-- For `T ≤ V ≤ W`, addition `(V - T) × (W - V) → W - T`. -/
def stabJoin {V W : 𝒰.indexingSet} (hT : T.1 ≤ V.1) (h : V.1 ≤ W.1) :
    C(↥(V.1 ⊓ T.1ᗮ) × ↥(W.1 ⊓ V.1ᗮ), ↥(W.1 ⊓ T.1ᗮ)) :=
  ⟨fun x => ⟨(x.1 : U) + x.2, W.1.add_mem (h x.1.2.1) x.2.2.1,
    T.1ᗮ.add_mem x.1.2.2 (Submodule.orthogonal_le hT x.2.2.2)⟩,
   ((continuous_subtype_val.comp continuous_fst).add
     (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- Addition undoes the orthogonal decomposition. -/
theorem stabJoin_split {V W : 𝒰.indexingSet} (hT : T.1 ≤ V.1) (h : V.1 ≤ W.1)
    (p : ↥(W.1 ⊓ T.1ᗮ)) : stabJoin hT h (stabSplit hT h p) = p :=
  Subtype.ext (add_sub_cancel _ _)

/-- The orthogonal decomposition is unique. -/
theorem stabSplit_eq {V W : 𝒰.indexingSet} (hT : T.1 ≤ V.1) (h : V.1 ≤ W.1)
    (p : ↥(W.1 ⊓ T.1ᗮ)) (q : ↥(V.1 ⊓ T.1ᗮ)) (r : ↥(W.1 ⊓ V.1ᗮ)) (hp : (p : U) = q + r) :
    stabSplit hT h p = (q, r) := by
  have := V.2.1
  have hq : (q : U) = V.1.starProjection p :=
    (Submodule.eq_starProjection_of_mem_orthogonal' q.2.1 r.2.2 hp).symm
  refine Prod.ext (Subtype.ext hq.symm) (Subtype.ext ?_)
  show (p : U) - V.1.starProjection p = r
  rw [← hq, hp, add_sub_cancel_left]

/-- The orthogonal decomposition is equivariant. -/
theorem stabSplit_act {V W : 𝒰.indexingSet} (hT : T.1 ≤ V.1) (h : V.1 ≤ W.1) (g : G)
    (p q : ↥(W.1 ⊓ T.1ᗮ)) (hq : (q : U) = 𝒰.act g p) :
    ((stabSplit hT h q).1 : U) = 𝒰.act g (stabSplit hT h p).1 ∧
      ((stabSplit hT h q).2 : U) = 𝒰.act g (stabSplit hT h p).2 := by
  set x := stabSplit hT h p
  have e := stabSplit_eq hT h q
    ⟨𝒰.act g x.1, V.2.2 g _ x.1.2.1, act_mem_orthogonal (T := T) g x.1.2.2⟩
    ⟨𝒰.act g x.2, W.2.2 g _ x.2.2.1, act_mem_orthogonal (T := V) g x.2.2.2⟩ (by
      rw [hq, ← congrArg Subtype.val (stabJoin_split hT h p)]
      exact map_add (𝒰.act g) _ _)
  rw [e]; exact ⟨rfl, rfl⟩

/-- The stabilisation of a representative at `V` to a level `W ⊇ V`: the structure map applied
to `f` smashed with the sphere of `W - V`.

See more: schwede-global-homotopy-theory p.257
See more: schwede-global-homotopy-theory p.257 -/
def StableRep.stab {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1)
    (f : X.StableRep H T B a V) : X.StableRep H T B a W where
  le := f.le.trans h
  toFun := onePointSplitExt (stabSplit f.le h)
      (Function.LeftInverse.isClosedEmbedding (stabJoin_split f.le h)
        (stabJoin f.le h).continuous (stabSplit f.le h).continuous) (X.base W)
    ((X.structureMap V W h).comp ⟨fun x => (f.toFun (x.1, x.2.1), x.2.2), by fun_prop⟩)
    (fun y r => by
      show X.structureMap V W h (f.toFun (∞, y), r) = _
      rw [f.map_infty, X.structureMap_base])
    (fun _ _ => X.structureMap_infty _ _ _ _)
  map_infty _ := rfl
  map_base p y hy := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      show X.structureMap V W h (f.toFun (_, y), _) = _
      rw [f.map_base _ y hy, X.structureMap_base]
  map_act g hg p q y hq := by
    obtain ⟨h₁, h₂⟩ := stabSplit_act f.le h g p q hq
    show X.structureMap V W h (f.toFun (_, a g y), _) =
      X.act W g (X.structureMap V W h (f.toFun (_, y), _))
    rw [f.map_act g hg _ _ y h₁, ← X.structureMap_act V W h g _ _ _ h₂]

/-- The value of a stabilisation at `q + r`. -/
theorem StableRep.stab_apply {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1)
    (f : X.StableRep H T B a V) (p : ↥(W.1 ⊓ T.1ᗮ)) (q : ↥(V.1 ⊓ T.1ᗮ))
    (r : ↥(W.1 ⊓ V.1ᗮ)) (hp : (p : U) = q + r) (y : A) :
    (f.stab h).toFun (.some p, y) = X.structureMap V W h (f.toFun (.some q, y), .some r) := by
  show X.structureMap V W h (f.toFun (_, y), _) = _
  rw [stabSplit_eq f.le h p q r hp]

/-- A representative stabilises to its stabilisation. -/
theorem StableRep.stabilizes_stab {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1)
    (f : X.StableRep H T B a V) : f.Stabilizes (f.stab h) :=
  ⟨h, (f.stab h).toFun.comp ⟨Prod.snd, continuous_snd⟩, fun _ => rfl,
    fun p y q r hp => f.stab_apply h p q r hp y, fun _ y => (f.stab h).map_infty y,
    fun _ p y hy => (f.stab h).map_base p y hy,
    fun _ g hg p q y hq => (f.stab h).map_act g hg p q y hq⟩

/-- Stabilisation does not change the class. -/
theorem StableRep.cls_stab {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1)
    (f : X.StableRep H T B a V) : (f.stab h).cls = f.cls :=
  (Quot.sound (f.stabilizes_stab h)).symm

/-- Two representatives at one level are homotopic through representatives. -/
def StableRep.Homot {W : 𝒰.indexingSet} (f₁ f₂ : X.StableRep H T B a W) : Prop :=
  f₁.HomotopicTo fun p y z => z = f₂.toFun (.some p, y)

/-- A representative is homotopic to itself. -/
theorem StableRep.Homot.refl {W : 𝒰.indexingSet} (f : X.StableRep H T B a W) : f.Homot f :=
  ⟨f.toFun.comp ⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ _ => rfl,
    fun _ y => f.map_infty y, fun _ p y hy => f.map_base p y hy,
    fun _ g hg p q y hq => f.map_act g hg p q y hq⟩

/-- Homotopic representatives have the same class. -/
theorem StableRep.Homot.cls_eq {W : 𝒰.indexingSet} {f₁ f₂ : X.StableRep H T B a W}
    (h : f₁.Homot f₂) : f₁.cls = f₂.cls := by
  obtain ⟨F, h0, h1, hi, hb, ha⟩ := h
  refine (Quot.sound ⟨le_rfl, F, h0, fun p y q r hp => ?_, hi, hb, ha⟩).symm
  have hr : (r : U) = 0 :=
    inner_self_eq_zero (𝕜 := ℝ).1 (Submodule.inner_right_of_mem_orthogonal r.2.1 r.2.2)
  obtain rfl : r = 0 := Subtype.ext hr
  obtain rfl : q = p := Subtype.ext (by rw [hp, Submodule.coe_zero, add_zero])
  rw [h1 q y]; exact (X.structureMap_self W _).symm

/-- Stabilising to `f'` is being homotopic to the stabilisation. -/
theorem StableRep.Stabilizes.homot {V W : 𝒰.indexingSet}
    {f : X.StableRep H T B a V} {f' : X.StableRep H T B a W} (hs : f.Stabilizes f') :
    ∃ h : V.1 ≤ W.1, f'.Homot (f.stab h) := by
  obtain ⟨h, F, h0, h1, hi, hb, ha⟩ := hs
  refine ⟨h, F, h0, fun p y => ?_, hi, hb, ha⟩
  have hp := (congrArg Subtype.val (stabJoin_split f.le h p)).symm
  show F (1, (.some p, y)) = _
  rw [f.stab_apply h p _ _ hp]
  exact h1 p y _ _ hp

/-- Stabilisation respects homotopy. -/
theorem StableRep.stab_homot {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1)
    {f₁ f₂ : X.StableRep H T B a V} (hf : f₁.Homot f₂) : (f₁.stab h).Homot (f₂.stab h) := by
  obtain ⟨F, h0, h1, hi, hb, ha⟩ := hf
  refine ⟨(onePointSplitExt (stabSplit f₁.le h)
      (Function.LeftInverse.isClosedEmbedding (stabJoin_split f₁.le h)
        (stabJoin f₁.le h).continuous (stabSplit f₁.le h).continuous) (X.base W)
    ((X.structureMap V W h).comp ⟨fun x => (F (x.2.1.1, (x.1, x.2.1.2)), x.2.2), by fun_prop⟩)
    (fun y r => by
      show X.structureMap V W h (F (y.1, (∞, y.2)), r) = _
      rw [hi, X.structureMap_base])
    (fun _ _ => X.structureMap_infty _ _ _ _)).comp
      ⟨fun x => (x.2.1, (x.1, x.2.2)), by fun_prop⟩, ?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · rintro ⟨p, y⟩
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      show X.structureMap V W h (F (0, (_, y)), _) = X.structureMap V W h (f₁.toFun (_, y), _)
      rw [h0]
  · intro p y
    show X.structureMap V W h (F (1, (.some _, y)), _) =
      X.structureMap V W h (f₂.toFun (.some _, y), _)
    rw [h1]
  · intro t p y hy
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      show X.structureMap V W h (F (t, (_, y)), _) = _
      rw [hb t _ y hy, X.structureMap_base]
  · intro t g hg p q y hq
    obtain ⟨h₁, h₂⟩ := stabSplit_act f₁.le h g p q hq
    show X.structureMap V W h (F (t, (_, a g y)), _) =
      X.act W g (X.structureMap V W h (F (t, (_, y)), _))
    rw [ha t g hg _ _ y h₁, ← X.structureMap_act V W h g _ _ _ h₂]

/-- Stabilisation to the same level changes nothing. -/
theorem StableRep.stab_self {W : 𝒰.indexingSet} (f : X.StableRep H T B a W) :
    f.stab le_rfl = f :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    induction p using OnePoint.rec with
    | infty => exact ((f.stab le_rfl).map_infty y).trans (f.map_infty y).symm
    | coe p =>
      rw [f.stab_apply le_rfl p p 0 (add_zero _).symm]
      exact X.structureMap_self W _)

/-- Stabilisation is transitive. -/
theorem StableRep.stab_stab {V W W' : 𝒰.indexingSet} (h : V.1 ≤ W.1)
    (h' : W.1 ≤ W'.1) (f : X.StableRep H T B a V) :
    (f.stab h).stab h' = f.stab (h.trans h') :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ y).trans (StableRep.map_infty _ y).symm
    | coe p =>
      set x := stabSplit (f.le.trans h) h' p
      set z := stabSplit f.le h x.1
      have hp : (p : U) = x.1 + x.2 :=
        (congrArg Subtype.val (stabJoin_split (f.le.trans h) h' p)).symm
      have hx : (x.1 : U) = z.1 + z.2 := (congrArg Subtype.val (stabJoin_split f.le h x.1)).symm
      rw [StableRep.stab_apply h' _ p x.1 x.2 hp, f.stab_apply h x.1 z.1 z.2 hx,
        X.structureMap_trans]
      exact (f.stab_apply (h.trans h') p z.1 ⟨(z.2 : U) + x.2, W'.1.add_mem (h' z.2.2.1) x.2.2.1,
        V.1ᗮ.add_mem z.2.2.2 (Submodule.orthogonal_le h x.2.2.2)⟩ (by
        show (p : U) = z.1 + ((z.2 : U) + x.2)
        rw [hp, hx, add_assoc]) y).symm)

/-- Precomposition of a representative with an equivariant map of pairs `(A', B') → (A, B)`. -/
def StableRep.comap {A' : Type*} [TopologicalSpace A'] {B' : Set A'} {a' : G → A' → A'}
    (φ : C(A', A)) (hB : ∀ y ∈ B', φ y ∈ B) (ha : ∀ g ∈ H, ∀ y, φ (a' g y) = a g (φ y))
    {W : 𝒰.indexingSet} (f : X.StableRep H T B a W) : X.StableRep H T B' a' W where
  le := f.le
  toFun := f.toFun.comp ((ContinuousMap.id _).prodMap φ)
  map_infty y := f.map_infty (φ y)
  map_base p y hy := f.map_base p _ (hB y hy)
  map_act g hg p q y hq := by
    show f.toFun (_, φ (a' g y)) = _
    rw [ha g hg]; exact f.map_act g hg p q _ hq

/-- Precomposition with an equivariant map of pairs respects stabilisation. -/
theorem StableRep.Stabilizes.comap {A' : Type*} [TopologicalSpace A'] {B' : Set A'}
    {a' : G → A' → A'} (φ : C(A', A)) (hB : ∀ y ∈ B', φ y ∈ B)
    (ha : ∀ g ∈ H, ∀ y, φ (a' g y) = a g (φ y)) {f f' : Σ W, X.StableRep H T B a W}
    (hs : f.2.Stabilizes f'.2) : (f.2.comap φ hB ha).Stabilizes (f'.2.comap φ hB ha) :=
  match hs with
  | ⟨h, F, h0, h1, hi, hb, hF⟩ =>
    ⟨h, F.comp ((ContinuousMap.id _).prodMap ((ContinuousMap.id _).prodMap φ)),
      fun _ => h0 _, fun p _ q r hp => h1 p _ q r hp, fun t _ => hi t _,
      fun t p y hy => hb t p _ (hB y hy), fun t g hg p q y hq => by
        show F (t, (_, φ (a' g y))) = _
        rw [ha g hg]; exact hF t g hg p q _ hq⟩

/-- An equivariant map of pairs `(A', B') → (A, B)` induces a map of stable classes by
precomposition.

See more: schwede-global-homotopy-theory p.257
See more: schwede-global-homotopy-theory p.257 -/
def StableClasses.comap {A' : Type*} [TopologicalSpace A'] {B' : Set A'} {a' : G → A' → A'}
    (φ : C(A', A)) (hB : ∀ y ∈ B', φ y ∈ B) (ha : ∀ g ∈ H, ∀ y, φ (a' g y) = a g (φ y)) :
    X.StableClasses H T B a → X.StableClasses H T B' a' :=
  Quot.map (fun f => ⟨f.1, f.2.comap φ hB ha⟩) fun _ _ hs =>
    StableRep.Stabilizes.comap φ hB ha hs

end CoordinateFree.GPrespectrum

end
