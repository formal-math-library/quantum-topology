/-
Maps of hypercoverings whose cones degenerate give the same weight filtration.
-/
import Canon.Lemmas.DeligneWeight.Comparison.LowWeights
import Canon.Lemmas.DeligneWeight.Descent.Contraction
import Canon.Lemmas.DeligneWeight.Total.AcyclicBelow
import Canon.Lemmas.DeligneWeight.Total.Cochain
import Canon.Lemmas.DeligneWeight.Total.Rational

/-!
# Strict maps of hypercoverings

A map `E → H` of compactified hypercoverings of a variety pulls back cochains.  On cohomology this
is bijective, as both compute the cohomology of the variety.  If the weight spectral sequence of its
cone degenerates, the map is strict, and so both hypercoverings give the same weight filtration.

## Main definitions

* `FurtherNotions.DeligneWeight.toPairLevels F H`, `FurtherNotions.DeligneWeight.fromPairLevels F H`: the
  complexes of the inclusions `U_p → X_p` are those of the log pairs of the levels.

## Main results

* `FurtherNotions.DeligneWeight.exists_coboundary_eq_of_pullBack`: the pull-back is injective on
  cohomology.
* `FurtherNotions.DeligneWeight.weightLE_eq_of_isDegenerate`: the weight filtrations agree.
-/

open AlgebraicTopology CategoryTheory Module Topology

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

namespace FurtherNotions.DeligneWeight

universe u v

/-- **Strict maps that are injective on cohomology**: a cocycle has weight at most `m` up to a
differential if its image has. -/
theorem FilteredComplex.Hom.exists_weight_of_injective {K : FilteredComplex.{u}}
    {L : FilteredComplex.{v}} {f : Hom K L} {n m k k' : ℤ} (hf : (cone f).IsDegenerate)
    (h : (cone f).IsAcyclicBelow)
    (hinj : ∀ k, ∀ x ∈ K.weight n k, K.d x = 0 → ∀ z, f x = L.d z → ∃ y, K.d y = x)
    {x : K} (hx : x ∈ K.weight n k) (hdx : K.d x = 0) {z : L} (hz : z ∈ L.weight (n - 1) k')
    (hxz : f x - L.d z ∈ L.weight n m) : ∃ y ∈ K.weight n m, ∃ u, y + K.d u = x := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [add_sub_cancel_right] at hz
  obtain ⟨y, hy, hdy, z', hz'⟩ := exists_weight_of_isDegenerate hf h hx hdx hz hxz
  obtain ⟨u, hu⟩ := hinj (max k m) (x - y) (sub_mem (weight_le (le_max_left _ _) hx)
    (weight_le (le_max_right _ _) hy)) (by rw [map_sub, hdx, hdy, sub_zero]) z' (by
      rw [map_sub, hz'])
  exact ⟨y, hy, u, by rw [hu, add_sub_cancel]⟩

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  {E H : CompactifiedHypercovering X r}

/-- **The pull-back along a map of hypercoverings is injective on cohomology** in the degrees below
the number of levels. -/
theorem exists_coboundary_eq_of_pullBack (f : HypercoveringHom E H) {i : ℕ} (hi : i < r)
    {v : H.Cochain} (hv : H.coboundary v = 0) (hvi : degreePart H i v = v) {z : E.Cochain}
    (h : f.pullBack v = E.coboundary z) : ∃ u, H.coboundary u = v := by
  obtain ⟨a, ha, u, hu⟩ := H.exists_sub_pullback_eq hi hv fun p b q y hn =>
    degreePart_eq_self_iff.1 hvi p b q y (by omega)
  have h0 : v = H.coboundary u + H.pullback i a := sub_eq_iff_eq_add.1 hu
  have h1 : E.coboundary z = E.coboundary (f.pullBack u) + E.pullback i a :=
    (h.symm.trans (congrArg f.pullBack h0)).trans ((f.pullBack.map_add _ _).trans
      (congrArg₂ (· + ·) (f.coboundary_pullBack u).symm (f.pullBack_pullback i a)))
  have h2 : E.pullback i a = E.coboundary (z - f.pullBack u) :=
    (eq_sub_of_add_eq' h1.symm).trans (E.coboundary.map_sub z _).symm
  obtain ⟨u', hu'⟩ := pullback_mem_range_coboundary (H := H)
    (E.mem_coboundaries_of_pullback_eq hi ha h2)
  exact ⟨u + u', (H.coboundary.map_add u u').trans ((congrArg _ hu').trans h0.symm)⟩

section

theorem openLevelsIso_inv_comp_face (p : ℕ) (hp : p + 1 < r + 1) (i : Fin (p + 2)) :
    (openLevelsIso H ⟨p + 1, hp⟩).inv ≫ (openLevels H).face p hp i =
      (levelFace H p hp i).inclusion ≫ (openLevelsIso H ⟨p, Nat.lt_of_succ_lt hp⟩).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  rfl

variable (F : MapFunctor.{v}) (H)

/-- The complexes of the inclusions `U_p → X_p`, as those of the log pairs of the levels. -/
def toPairLevels : (F.levels (openLevels H)).cech.Hom (F.pairFunctor.levels H) where
  app p := (F.map (openLevelsIso H p).inv).cechHom continuous_id
  app_face p hp i w := funext fun b => funext fun x => by
    refine (F.map_comp _ _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _ _))
    rw [openLevelsIso_inv_comp_face]
    rfl

/-- The complexes of the log pairs of the levels, as those of the inclusions `U_p → X_p`. -/
def fromPairLevels : (F.pairFunctor.levels H).Hom (F.levels (openLevels H)).cech where
  app p := (F.map (openLevelsIso H p).hom).cechHom continuous_id
  app_face p hp i _ := funext fun _ => funext fun _ =>
    (F.map_comp (openLevelsIso H ⟨p + 1, hp⟩).hom (levelFace H p hp i).inclusion _).symm.trans
      (F.map_comp ((openLevels H).face p hp i) (openLevelsIso H ⟨p, Nat.lt_of_succ_lt hp⟩).hom _)

theorem fromPairLevels_toPairLevels (x : (rationalLevels H).total) :
    (fromPairLevels H (singularFunctor ℚ)).total ((toPairLevels H (singularFunctor ℚ)).total x) =
      x := by
  funext p b y q σ
  exact congrArg (x p b y q) (SingularSimplex.ext_toMap fun t =>
    (openPartHomeomorph H p).symm_apply_apply _)

theorem toPairLevels_fromPairLevels (x : ((singularFunctor ℚ).pairFunctor.levels H).total) :
    (toPairLevels H (singularFunctor ℚ)).total ((fromPairLevels H (singularFunctor ℚ)).total x) =
      x := by
  funext p b y q σ
  exact congrArg (x p b y q) (SingularSimplex.ext_toMap fun t =>
    (openPartHomeomorph H p).apply_symm_apply _)

variable {H}

/-- The isomorphism is natural: it takes the pull-backs along a map of hypercoverings to those of
cochains. -/
theorem fromPairLevels_levelsMap (f : HypercoveringHom E H) {v : H.Cochain}
    {x : ((singularFunctor ℚ).pairFunctor.levels H).total}
    (h : (fromPairLevels H (singularFunctor ℚ)).total x = cochainEquiv H v) :
    (fromPairLevels E (singularFunctor ℚ)).total
      (((singularFunctor ℚ).pairFunctor.levelsMap f).total x) = cochainEquiv E (f.pullBack v) := by
  funext p b y q σ
  exact congrFun (congrFun (congrFun (congrFun (congrFun h p) b) (f.toFun p p.2 ∘ y)) q)
    ((TopCat.toSSet.map (TopCat.ofHom (f.openPartMap p))).app (.op (.mk q)) σ)

/-- The map of the total complexes that a map of hypercoverings gives is injective on cohomology in
the degrees below the number of levels. -/
theorem exists_d_eq_of_levelsMap (f : HypercoveringHom E H) {i : ℕ} (hi : i < r) {k : ℤ}
    {x : ((singularFunctor ℚ).pairFunctor.levels H).total}
    (hx : x ∈ ((singularFunctor ℚ).pairFunctor.levels H).total.weight i k)
    (hdx : ((singularFunctor ℚ).pairFunctor.levels H).total.d x = 0)
    {z : ((singularFunctor ℚ).pairFunctor.levels E).total}
    (h : ((singularFunctor ℚ).pairFunctor.levelsMap f).total x =
      ((singularFunctor ℚ).pairFunctor.levels E).total.d z) :
    ∃ y, ((singularFunctor ℚ).pairFunctor.levels H).total.d y = x := by
  obtain ⟨v, hv⟩ := (cochainEquiv H).surjective ((fromPairLevels H (singularFunctor ℚ)).total x)
  obtain ⟨w, hw⟩ := (cochainEquiv E).surjective ((fromPairLevels E (singularFunctor ℚ)).total z)
  have hvi : cochainEquiv H v ∈ (rationalLevels H).total.weight i k := by
    rw [hv]
    exact (fromPairLevels H (singularFunctor ℚ)).total.map_mem hx
  have hdv : H.coboundary v = 0 := by
    refine (cochainEquiv H).injective ?_
    rw [cochainEquiv_coboundary, hv, map_zero]
    exact ((fromPairLevels H (singularFunctor ℚ)).total.map_d x).symm.trans (by rw [hdx, map_zero])
  have hvw : f.pullBack v = E.coboundary w := by
    refine (cochainEquiv E).injective ?_
    rw [cochainEquiv_coboundary, hw, ← fromPairLevels_levelsMap f hv.symm, h]
    exact (fromPairLevels E (singularFunctor ℚ)).total.map_d z
  obtain ⟨u, hu⟩ :=
    exists_coboundary_eq_of_pullBack f hi hdv (cochainEquiv_mem_weight_iff.1 hvi).2 hvw
  refine ⟨(toPairLevels H (singularFunctor ℚ)).total (cochainEquiv H u), ?_⟩
  rw [← FilteredComplex.Hom.map_d]
  change (toPairLevels H (singularFunctor ℚ)).total ((rationalLevels H).totalD _) = _
  rw [← cochainEquiv_coboundary, hu, hv, toPairLevels_fromPairLevels]

end

/-- **If the weight spectral sequence of the cone of a map of hypercoverings degenerates, both
hypercoverings give the same classes of weight at most `k`.** -/
theorem weightLE_eq_of_isDegenerate {i : ℕ} {E H : CompactifiedHypercovering X (i + 1)}
    (f : HypercoveringHom E H) (h : ((singularFunctor ℂ).pairFunctor.cone f).IsDegenerate) (k : ℕ) :
    E.weightLE k = H.weightLE k := by
  refine le_antisymm (fun c hc => ?_) (f.weightLE_le k)
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨z, hz, haz⟩ := exists_sub_mem_of_mem_weightLE hc
  let x := (toPairLevels H (singularFunctor ℚ)).total (cochainEquiv H (H.pullback i a))
  have hx := fromPairLevels_toPairLevels H (cochainEquiv H (H.pullback i a))
  have hfx : ((singularFunctor ℚ).pairFunctor.levelsMap f).total x =
      (toPairLevels E (singularFunctor ℚ)).total (cochainEquiv E (E.pullback i a)) := by
    rw [← f.pullBack_pullback, ← fromPairLevels_levelsMap f hx, toPairLevels_fromPairLevels]
  have hxi : cochainEquiv H (H.pullback i a) ∈ (rationalLevels H).total.weight i (i + 1) := by
    rw [cochainEquiv_mem_weight_iff, ← degreePart_pullback]
    exact ⟨degreePart_mem_truncation_of_lt (by omega) _, degreePart_degreePart _⟩
  have hdx : ((singularFunctor ℚ).pairFunctor.levels H).total.d x = 0 := by
    have hda : singularCoboundary ℚ M ℚ i a = 0 := a.2
    rw [← FilteredComplex.Hom.map_d]
    change (toPairLevels H (singularFunctor ℚ)).total ((rationalLevels H).totalD _) = 0
    rw [← cochainEquiv_coboundary, H.coboundary_pullback, hda]
    simp
  obtain ⟨y, hy, u, hu⟩ := FilteredComplex.Hom.exists_weight_of_injective (m := k - i) (x := x)
    (isDegenerate_cone_rational f h) (PairFunctor.isAcyclicBelow_cone
      (fun P => LocalComplex.isAcyclicBelow_singular continuous_subtype_val) f)
    (fun _ _ hx hdx _ h => exists_d_eq_of_levelsMap f i.lt_succ_self hx hdx h)
    ((toPairLevels H (singularFunctor ℚ)).total.map_mem hxi) hdx
    ((toPairLevels E (singularFunctor ℚ)).total.map_mem hz) (by
      rw [hfx, ← FilteredComplex.Hom.map_d, ← map_sub]
      exact (toPairLevels E (singularFunctor ℚ)).total.map_mem haz)
  refine mem_weightLE_of_sub_mem (z := (fromPairLevels H (singularFunctor ℚ)).total u) ?_
  rw [← hx, ← FilteredComplex.Hom.map_d, ← map_sub]
  have h1 := (fromPairLevels H (singularFunctor ℚ)).total.map_mem hy
  rwa [eq_sub_of_add_eq hu] at h1

end FurtherNotions.DeligneWeight

end
