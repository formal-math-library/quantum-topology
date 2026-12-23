import Canon.LanglandsStatement.Satake.Fusion.Product.Sanity
import Canon.Lemmas.LanglandsSatake.Torus.FusionSheaf

/-!
# Tests for the sheaf of a fusion product

A section of the fusion product of `A` and `B` is determined by its values over the pairs of
different points of the curve, where the stalk is `A_a ⊗ B_b`; over two equal points the stalk is
that of the convolution.  The exchange of the factors takes `v ⊗ w` to `w ⊗ v`, twice it is the
identity, and it is the only morphism of sheaves which does so over different points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite TopologicalSpace

namespace LanglandsStatement.Satake.FusionSheafTests

open scoped Classical
open ClassicalLanglands AlgebraicGeometry.BeilinsonDrinfeld
open LanglandsSatake LanglandsSatake.Torus FusionTests DirectSum Limits

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [ConnectedSpace X.left] {A B : TorusSatakeCat k M} {V W : Opens (PairPoint M X)}

/-! ### The sheaf -/

/-- A section is given by its values. -/
theorem eq_of_fusionValue_eq {s t : (fusionProduct X A B).obj.obj (op V)}
    (h : ∀ y, fusionValue s y = fusionValue t y) : s = t :=
  Subtype.ext (funext h)

/-- The values of a restricted section. -/
theorem fusionValue_map (h : V ≤ W) (s : (fusionProduct X A B).obj.obj (op W)) (y : V) :
    fusionValue ((fusionProduct X A B).obj.map (homOfLE h).op s) y = fusionValue s ⟨y, h y.2⟩ :=
  rfl

/-- **The sections of the sheaf** are the families of vectors that are sections of the fusion
product. -/
theorem exists_fusionValue_eq_iff {f : PairPoint M X → pairCohomology A B} :
    (∃ s : (fusionProduct X A B).obj.obj (op V), ∀ y, fusionValue s y = f y) ↔
      IsFusionProductSection A B f V := by
  have key (s : V → pairCohomology A B) (h : ∀ y, s y = f y) :
      Set.EqOn (Function.extend Subtype.val s 0) f V := fun y hy =>
    (Subtype.val_injective.extend_apply s 0 ⟨y, hy⟩).trans (h ⟨y, hy⟩)
  refine ⟨fun ⟨s, h⟩ => (isFusionProductSection_congr V.isOpen (key _ h)).1 s.2, fun h => ?_⟩
  exact ⟨⟨fun y => f y,
    (isFusionProductSection_congr V.isOpen (key (fun y => f y) fun _ => rfl)).2 h⟩, fun _ => rfl⟩

/-- **A section is determined by its values over the pairs of different points.** -/
theorem eq_of_fusionValue_eq_of_ne {s t : (fusionProduct X A B).obj.obj (op V)}
    (h : ∀ y : V, y.1.coordinate false ≠ y.1.coordinate true → fusionValue s y = fusionValue t y) :
    s = t := by
  have key (s : (fusionProduct X A B).obj.obj (op V)) (y : V) :
      Function.extend Subtype.val (fusionValue s) 0 y.1 = fusionValue s y :=
    Subtype.val_injective.extend_apply _ _ y
  refine eq_of_fusionValue_eq fun y => ?_
  rw [← key s, ← key t]
  refine eqOn_of_eqOn_ne V.isOpen s.2 t.2 (fun y hy hne => ?_) y.2
  exact (key s ⟨y, hy⟩).trans ((h ⟨y, hy⟩ hne).trans (key t ⟨y, hy⟩).symm)

/-- **An example**: the fusion product of the delta modules at `a` and `b` has a global section that
is not zero exactly on the closure of the points with `a` first and `b` second. -/
theorem exists_fusionValue_delta (a b : TorusGrassmannianPoints k M) :
    ∃ s : (fusionProduct X (TorusSatakeCat.delta a) (TorusSatakeCat.delta b)).obj.obj (op ⊤),
      ∀ y, fusionValue s y ≠ 0 ↔ y.1 ∈ closure (pairStratum a b) := by
  obtain ⟨f, hf, hf'⟩ := exists_isFusionProductSection_delta (X := X) a b
  obtain ⟨s, hs⟩ := (exists_fusionValue_eq_iff (V := ⊤)).2 hf
  exact ⟨s, fun y => by rw [hs, hf']⟩

/-- No section continues a vector by zero over the diagonal. -/
theorem exists_fusionValue_ne_extendByZero [Module.Free ℤ M] [Module.Finite ℤ M]
    {v : pairCohomology A B} (hv : v ≠ 0) (s : (fusionProduct X A B).obj.obj (op ⊤)) :
    ∃ y, fusionValue s y ≠ if y.1.coordinate false = y.1.coordinate true then 0
      else v.filter fun p => y.1 ∈ closure (pairStratum p.1 p.2) := by
  by_contra! h
  exact not_isFusionProductSection_extendByZero (X := X) hv
    ((exists_fusionValue_eq_iff (V := ⊤)).1 ⟨s, h⟩)

/-- **Near each point a section is the restriction of a global one**: the sheaf is constant on the
closure of each stratum. -/
theorem exists_map_eq_map_top (s : (fusionProduct X A B).obj.obj (op V)) (y : V) :
    ∃ (W : Opens (PairPoint M X)) (h : W ≤ V) (t : (fusionProduct X A B).obj.obj (op ⊤)), y.1 ∈ W ∧
      (fusionProduct X A B).obj.map (homOfLE h).op s =
        (fusionProduct X A B).obj.map (homOfLE le_top).op t := by
  obtain ⟨v, hv⟩ := s.2 y y.2
  obtain ⟨W, hW, hWo, hy⟩ := eventually_nhds_iff.1 (hv.and (V.isOpen.mem_nhds y.2))
  refine ⟨⟨W, hWo⟩, fun z hz => (hW z hz).2, ⟨_, filter_mem_fusionSections v ⊤⟩, hy,
    eq_of_fusionValue_eq fun z => ?_⟩
  exact (Subtype.val_injective.extend_apply s.1 0 ⟨z.1, (hW z z.2).2⟩).symm.trans (hW z z.2).1

/-- The values at a point of sections over an open set are those of global sections. -/
theorem exists_fusionValue_iff (y : V) (v : pairCohomology A B) :
    (∃ s : (fusionProduct X A B).obj.obj (op V), fusionValue s y = v) ↔
      ∃ f, IsFusionProductSection A B f Set.univ ∧ f y.1 = v := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨W, h, t, hy, ht⟩ := exists_map_eq_map_top s y
    refine ⟨_, t.2, ?_⟩
    exact (Subtype.val_injective.extend_apply t.1 0 ⟨y.1, trivial⟩).trans
      (congrArg (fun s => fusionValue s ⟨y.1, hy⟩) ht).symm
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨s, hs⟩ := exists_fusionValue_eq_iff.2 fun y hy => hf y trivial
    exact ⟨s, hs y⟩

section Stalks

variable [Module.Free ℤ M] [Module.Finite ℤ M] [CharZero k] [QuasiCompact X.hom]

/-- **Over two different points** with `a` at the first and `b` at the second the values are those
of the exterior product: the stalk is `A_a ⊗ B_b`. -/
theorem exists_fusionValue_iff_of_ne {a b : TorusGrassmannianPoints k M} {y : V}
    (hy : y.1 ∈ pairStratum a b) (v : pairCohomology A B) :
    (∃ s : (fusionProduct X A B).obj.obj (op V), fusionValue s y = v) ↔
      ∃ w, lof k _ _ (a, b) w = v := by
  rw [exists_fusionValue_iff, exists_isFusionProductSection_iff_of_ne hy]

/-- **Over two equal points** with `g` there the values are those of the convolution: the stalk is
that of `A ⋆ B` at `g`. -/
theorem exists_fusionValue_iff_of_eq {y : V} (hy : y.1.coordinate false = y.1.coordinate true) {r}
    (hr : TrivialisedTorsor.toClass r = fibreClass (Point.cls y.1) (algebraPoint k))
    {g : TorusGrassmannianPoints k M} (hg : HasLoopClassAt r (y.1.coordinate false) g)
    (v : pairCohomology A B) :
    (∃ s : (fusionProduct X A B).obj.obj (op V), fusionValue s y = v) ↔
      ∃ w, (Sigma.ι
        ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k) g).hom w =
          pairToConvolution A B v := by
  rw [exists_fusionValue_iff, exists_isFusionProductSection_iff_of_eq hy hr hg]

end Stalks

/-! ### The exchange of the factors -/

/-- **The exchange takes `v ⊗ w` to `w ⊗ v`**, with no sign. -/
theorem fusionValue_exchange_tmul
    {s : (fusionProduct X A B).obj.obj (op ((Opens.map (exchangePoints M X)).obj V))}
    {y : (Opens.map (exchangePoints M X)).obj V} {a b : TorusGrassmannianPoints k M}
    {v : (stalks k M).obj A a} {w : (stalks k M).obj B b}
    (h : fusionValue s y = lof k _ _ (a, b) (v ⊗ₜ[k] w)) :
    fusionValue ((fusionProductExchange X A B).hom.hom.app (op V) s) ⟨y.1.exchange, y.2⟩ =
      lof k _ _ (b, a) (w ⊗ₜ[k] v) := by
  rw [fusionValue_exchange, h, exchangeFactors_tmul]

/-- Exchanging twice gives the section back. -/
theorem fusionValue_exchange_exchange
    (s : (fusionProduct X A B).obj.obj
      (op ((Opens.map (exchangePoints M X)).obj ((Opens.map (exchangePoints M X)).obj V))))
    (y : (Opens.map (exchangePoints M X)).obj ((Opens.map (exchangePoints M X)).obj V)) :
    fusionValue ((fusionProductExchange X B A).hom.hom.app (op V)
        ((fusionProductExchange X A B).hom.hom.app (op _) s)) ⟨y.1.exchange.exchange, y.2⟩ =
      fusionValue s y := by
  refine (fusionValue_exchange _ ⟨y.1.exchange, y.2⟩).trans ?_
  rw [fusionValue_exchange, exchangeFactors_exchangeFactors]

/-- **It is the only morphism of sheaves** that is the exchange over the pairs of different points:
the isomorphism of the exterior products extends in one way. -/
theorem eq_fusionProductExchange {φ : (TopCat.Sheaf.pushforward _ (exchangePoints M X)).obj
      (fusionProduct X A B) ⟶ fusionProduct X B A}
    (h : ∀ (V : Opens (PairPoint M X))
      (s : (fusionProduct X A B).obj.obj (op ((Opens.map (exchangePoints M X)).obj V)))
      (y : (Opens.map (exchangePoints M X)).obj V), y.1.coordinate false ≠ y.1.coordinate true →
        fusionValue (φ.hom.app (op V) s) ⟨y.1.exchange, y.2⟩ =
          exchangeFactors A B (fusionValue s y)) :
    φ = (fusionProductExchange X A B).hom := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V => ModuleCat.hom_ext
    (LinearMap.ext fun s => eq_of_fusionValue_eq_of_ne fun y hy => ?_)))
  have hy' : y.1.exchange.exchange ∈ V.unop := by simp
  obtain ⟨z, hz⟩ : ∃ z : (Opens.map (exchangePoints M X)).obj V.unop, z.1.exchange = y.1 :=
    ⟨⟨y.1.exchange, hy'⟩, y.1.exchange_exchange⟩
  obtain rfl : ⟨z.1.exchange, z.2⟩ = y := Subtype.ext hz
  refine (h _ s z fun h => hy ?_).trans (fusionValue_exchange s z).symm
  rw [(coordinate_exchange z.1).1, (coordinate_exchange z.1).2, h]

end LanglandsStatement.Satake.FusionSheafTests

end
