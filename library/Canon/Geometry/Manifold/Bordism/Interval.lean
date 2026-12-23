import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Hybrid

open CategoryTheory Opposite Set
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace Bordism

/-- `Int^c_k`: ordered `(k+1)`-tuples of closed intervals `[a_j, b_j]` with `a_j < b_j`,
`a_{j-1} ≤ a_j` and `b_{j-1} ≤ b_j`, a subspace of `(ℝ × ℝ)^{k+1}`.
Coded as Monotone, the page's a_j ≤ a_{j′}, b_j ≤ b_{j′} for j ≤ j′; printed ℝ^{2k} miscounts
ℝ^{2k+2}.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.2, equation (5).
Catalogue: qt-con-levels-intck-of-the-segal-space-intc. -/
abbrev OrderedIntervals (k : ℕ) : Type :=
  {x : Fin (k + 1) → ℝ × ℝ //
    (∀ j, (x j).1 < (x j).2) ∧ Monotone (fun j => (x j).1) ∧ Monotone (fun j => (x j).2)}

namespace OrderedIntervals

variable {k m : ℕ}

/-- Reindexing `(I₀ ≤ ⋯ ≤ I_k) ↦ (I_{g(0)} ≤ ⋯ ≤ I_{g(m)})` along a monotone `g : [m] → [k]`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.2, prose after
Lemma 4.5.
Catalogue: qt-con-simplicial-structure-of-the-segal-space-intc. -/
def reindex (g : Fin (m + 1) →o Fin (k + 1)) : C(OrderedIntervals k, OrderedIntervals m) where
  toFun x := ⟨x.1 ∘ g, fun _ => x.2.1 _, x.2.2.1.comp g.monotone, x.2.2.2.comp g.monotone⟩
  continuous_toFun := Continuous.subtype_mk (f := fun x : OrderedIntervals k => x.1 ∘ g)
    (continuous_pi fun j => (continuous_apply (g j)).comp continuous_subtype_val) _

/-- The boxing map `B : Int_k → Int_0`, `I ↦ (a₀, b_k)`, the smallest open interval containing
every `Ĩ_j` (read in `Int_0` as an open interval), as a continuous map of the topological
levels. On smooth `l`-simplices it induces `boxBundles`, the composition of a family with the
linear projection `s ↦ (a₀(s), b_k(s))`, which is this map at every point
(`IntervalSanity.boxBundles_app`); every `I_j` lies in its closure.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.10.
Catalogue: qt-def-boxing-map. -/
def box : C(OrderedIntervals k, OrderedIntervals 0) where
  toFun x := ⟨fun _ => ((x.1 0).1, (x.1 (Fin.last k)).2),
    fun _ => (x.2.2.1 (Fin.zero_le _)).trans_lt (x.2.1 _), monotone_const, monotone_const⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun _ =>
    .prodMk (continuous_fst.comp ((continuous_apply 0).comp continuous_subtype_val))
      (continuous_snd.comp ((continuous_apply (Fin.last k)).comp continuous_subtype_val))) _

end OrderedIntervals

/-- The topological levels of `Int^c` with their reindexing maps: the simplicial topological
space whose level `k` is `OrderedIntervals k` with its subspace topology, on which
`g : [m] → [k]` acts by `reindex g`. -/
def intervalLevels : SimplicialObject TopCat.{0} where
  obj k := TopCat.of (OrderedIntervals k.unop.len)
  map g := TopCat.ofHom (OrderedIntervals.reindex g.unop.toOrderHom)
  map_id _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)
  map_comp _ _ := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)

/-- The conditions of equation (5) on a tuple of pairs of real numbers `(a_j, b_j)`:
`a_j < b_j` for every `j`, and both the left and the right end points are weakly increasing in
`j`. The tuples that satisfy them are the points of `OrderedIntervals k`. -/
abbrev IsOrderedTuple {k : ℕ} (x : Fin (k + 1) → ℝ × ℝ) : Prop :=
  (∀ j, (x j).1 < (x j).2) ∧ Monotone (fun j => (x j).1) ∧ Monotone (fun j => (x j).2)

/-- Closed interval bundles with `k + 1` subintervals: over a cartesian space `U`, the smooth
maps `s ↦ (a_j(s), b_j(s))_j` with value in `Int^c_k` at every `s`; `g` reindexes pointwise.
The source defines these bundles only over |Δ^l|_e (§4.2, Spatial structure of the levels,
p. 31); the smooth set over every cartesian U is the library's extension; `intervalBundles`
restores the printed regime.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.2, equation (5).
Catalogue: qt-con-levels-intck-of-the-segal-space-intc. -/
def intervalBundleSets : SimplicialObject SmoothSet.{0} where
  obj k :=
    { obj U := {f : C^∞⟮𝓡 U.unop.dim, U.unop.carrier; 𝓘(ℝ, Fin (k.unop.len + 1) → ℝ × ℝ),
          Fin (k.unop.len + 1) → ℝ × ℝ⟯ // ∀ s, IsOrderedTuple (f s)}
      map φ := TypeCat.ofHom fun f => ⟨f.1.comp φ.unop, fun s => f.2 _⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  map {k m} g :=
    { app U := TypeCat.ofHom fun f => ⟨⟨fun s => f.1 s ∘ g.unop.toOrderHom, by
        have h : ContDiff ℝ ∞ fun y : Fin (k.unop.len + 1) → ℝ × ℝ => y ∘ g.unop.toOrderHom :=
          contDiff_pi.2 fun j => contDiff_apply ℝ (ℝ × ℝ) _
        exact h.contMDiff.comp f.1.contMDiff⟩, fun s => ⟨fun j => (f.2 s).1 _,
          (f.2 s).2.1.comp g.unop.toOrderHom.monotone,
          (f.2 s).2.2.comp g.unop.toOrderHom.monotone⟩⟩
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The levels `Int^c_k` as simplicial sets of smooth singular simplices: an `l`-simplex is a
closed interval bundle over the extended simplex `|Δ^l|_e`; the spatial maps precompose with
`|f|`, and `g : [m] → [k]` reindexes the intervals of a bundle.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.2, equation (5).
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.2, prose after
Lemma 4.5.
Catalogue: qt-con-levels-intck-of-the-segal-space-intc. -/
def intervalBundles : SimplicialObject SSet.{0} :=
  intervalBundleSets ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ) ⋙
    SmoothSSet.singular

/-- The simplicial space `Int^c_•`, the nerve of `Int^c`: the functor from `Δ^op` to spaces whose
value at `[k]` is the level `Int^c_k`, the simplicial set whose `l`-simplices are the smooth
families `(I_0(s) ≤ ⋯ ≤ I_k(s))` of ordered tuples of closed intervals over the extended simplex
`|Δ^l|_e`, and whose value at `g : [m] → [k]` is the map `g^*` that reindexes the intervals of
every `l`-simplex along `g`: it sends the family `(I_0(s) ≤ ⋯ ≤ I_k(s))` to the family
`(I_{g(0)}(s) ≤ ⋯ ≤ I_{g(m)}(s))`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, §4.2, prose after
Lemma 4.5.
Catalogue: qt-con-simplicial-structure-of-the-segal-space-intc. -/
def intervalSpaces : SimplicialObject SSet.{0} where
  obj k := intervalBundles.obj k
  map {k m} g :=
    { app l := TypeCat.ofHom fun f => ⟨⟨fun s => f.1 s ∘ g.unop.toOrderHom, by
        have h : ContDiff ℝ ∞ fun y : Fin (k.unop.len + 1) → ℝ × ℝ => y ∘ g.unop.toOrderHom :=
          contDiff_pi.2 fun j => contDiff_apply ℝ (ℝ × ℝ) _
        exact h.contMDiff.comp f.1.contMDiff⟩, fun s => ⟨fun j => (f.2 s).1 _,
          (f.2 s).2.1.comp g.unop.toOrderHom.monotone,
          (f.2 s).2.2.comp g.unop.toOrderHom.monotone⟩⟩
      naturality _ _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The boxing map `B : Int_k → Int_0` on smooth singular `l`-simplices: an interval bundle
`s ↦ (a_j(s), b_j(s))_j` over `|Δ^l|_e` goes to `s ↦ (a₀(s), b_k(s))`, the linear projection
composed after the bundle; it is the smooth singular complex of that map of presheaves. At every
point `s` it is `OrderedIntervals.box`.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.10, p. 32.
Catalogue: qt-def-boxing-map. -/
def boxBundles (k : ℕ) : intervalBundles.obj (op ⦋k⦌) ⟶ intervalBundles.obj (op ⦋0⦌) :=
  ((Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ) ⋙
    SmoothSSet.singular).map
    ({ app U := TypeCat.ofHom fun f =>
          ⟨⟨fun s _ => ((f.1 s 0).1, (f.1 s (Fin.last k)).2), by
            have h : ContDiff ℝ ∞ fun y : Fin (k + 1) → ℝ × ℝ =>
                fun _ : Fin 1 => ((y 0).1, (y (Fin.last k)).2) :=
              contDiff_pi.2 fun _ => (contDiff_fst.comp (contDiff_apply ℝ (ℝ × ℝ) 0)).prodMk
                (contDiff_snd.comp (contDiff_apply ℝ (ℝ × ℝ) (Fin.last k)))
            exact h.contMDiff.comp f.1.contMDiff⟩,
          fun s => ⟨fun _ => ((f.2 s).2.1 (Fin.zero_le _)).trans_lt ((f.2 s).1 _),
            monotone_const, monotone_const⟩⟩
       naturality _ _ _ := rfl } :
      intervalBundleSets.obj (op ⦋k⦌) ⟶ intervalBundleSets.obj (op ⦋0⦌))

/-- `Int^n_{k_1,…,k_n} = Int_{k_1} × ⋯ × Int_{k_n}`, with the product of the structure maps.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.8.
Catalogue: qt-def-the-n-fold-simplicial-space-int-n. -/
def intervalSpacesTop (n : ℕ) : (Fin n → SimplexCategoryᵒᵖ) ⥤ TopCat.{0} where
  obj k := TopCat.of (∀ i, intervalLevels.obj (k i))
  map f := TopCat.ofHom ⟨fun x i => intervalLevels.map (f i) (x i),
    continuous_pi fun i => (intervalLevels.map (f i)).hom.continuous.comp (continuous_apply i)⟩
  map_id k := by
    ext x i
    simp only [Pi.id_apply, CategoryTheory.Functor.map_id, TopCat.hom_id, ContinuousMap.id_apply,
      ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]
  map_comp f g := by
    ext x i
    simp only [Pi.comp_apply, Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply,
      ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk]

/-- The n-fold simplicial space `Int^n`, as Delta-generated spaces.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.8.
Catalogue: qt-def-the-n-fold-simplicial-space-int-n. -/
def intervalSpacesN (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{0} :=
  intervalSpacesTop n ⋙ TopCat.toDeltaGenerated

/-- The n-fold product of the simplicial sets `Int^c_•` of closed interval bundles, as Definition
4.10 uses it: at `(k_1, …, k_n)` the simplicial set whose `l`-simplices are the `n`-tuples of
`l`-simplices of `Int^c_{k_1}, …, Int^c_{k_n}`; every structure map acts in every factor.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.10, p. 32.
Catalogue: qt-def-boxing-map. -/
def intervalBundlesN (n : ℕ) : (Fin n → SimplexCategoryᵒᵖ) ⥤ SSet.{0} where
  obj k :=
    { obj l := ∀ i, (intervalBundles.obj (k i)).obj l
      map θ := TypeCat.ofHom fun x i => (intervalBundles.obj (k i)).map θ (x i)
      map_id l := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        funext i
        change (intervalBundles.obj (k i)).map (𝟙 l) (x i) = x i
        rw [CategoryTheory.Functor.map_id]
        rfl
      map_comp θ θ' := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        funext i
        change (intervalBundles.obj (k i)).map (θ ≫ θ') (x i) =
          (intervalBundles.obj (k i)).map θ' ((intervalBundles.obj (k i)).map θ (x i))
        rw [CategoryTheory.Functor.map_comp]
        rfl }
  map {k k'} f :=
    { app l := TypeCat.ofHom fun x i => (intervalBundles.map (f i)).app l (x i)
      naturality l l' θ := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        funext i
        exact NatTrans.naturality_apply (intervalBundles.map (f i)) θ (x i) }
  map_id k := by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    change (intervalBundles.map (𝟙 (k i))).app l (x i) = x i
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {k k' k''} f g := by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    change (intervalBundles.map (f i ≫ g i)).app l (x i) =
      (intervalBundles.map (g i)).app l ((intervalBundles.map (f i)).app l (x i))
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- The n-fold boxing map `B : Int^n_{k_1,…,k_n} → Int^n_{0,…,0}` on smooth singular
`l`-simplices: an `n`-tuple of interval bundles over `|Δ^l|_e` goes to its family of boxes,
`boxBundles` in every factor.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.10, p. 32.
Catalogue: qt-def-boxing-map. -/
def boxingBundles {n : ℕ} (k : Fin n → ℕ) :
    (intervalBundlesN n).obj (fun i => op ⦋k i⦌) ⟶ (intervalBundlesN n).obj fun _ => op ⦋0⦌ where
  app l := TypeCat.ofHom fun x i => (boxBundles (k i)).app l (x i)
  naturality l l' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    exact NatTrans.naturality_apply (boxBundles (k i)) θ (x i)

/-- The open box `B(I) = (a^1_0, b^1_{k_1}) × ⋯ × (a^n_0, b^n_{k_n}) ⊆ ℝ^n` of a tuple of
intervals in every direction, the fibre `B(I(s))` over a point `s` of the family of boxes of a
family of intervals. Its sides are the boxes `OrderedIntervals.box` of the tuples in the
several directions (`IntervalSanity.boxSet_eq_box`).
Convention: n = 0 is allowed, where the source has n ≥ 1; this is the box B(I(s)) of one tuple of intervals, the fibre over a point s of the source's family of boxes.
See more: Calaque–Scheimbauer, A note on the (∞, n)-category of cobordisms, Definition 4.10.
Catalogue: qt-def-boxing-map. -/
def boxSet {n : ℕ} {k : Fin n → ℕ} (x : ∀ i, OrderedIntervals (k i)) : Set (Fin n → ℝ) :=
  univ.pi fun i => Ioo (((x i).box.1 0).1) (((x i).box.1 0).2)

end Bordism
