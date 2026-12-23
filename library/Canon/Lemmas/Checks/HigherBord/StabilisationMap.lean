import Canon.Lemmas.Bordism.Higher.StabilisationMap
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# The stabilisation of framed bordisms lies over the product with an interval

Calaque and Scheimbauer send a bordism `M` with intervals `I` to `M × (0, 1)` with the intervals
`I` and the interval `(0, 1)` in the new last direction, and describe the image for framed
bordisms: the framings that are stabilisations.  Here both are proved for the stabilisation of
framed bordisms, `HigherBord.PBordFrGamma.IsStabilisation`, one dimension at a time.

## Main definitions

* `Checks.BordismProduct.map n d`: the product with the open unit interval, as a map of
  `Γ`-objects of bordisms without a structure.

## Main results

* `Checks.BordismProduct.comp_forget`: on the bordisms under the framed ones the stabilisation is
  the product with the open unit interval.
* `Checks.BordismProduct.exists_app_eq_iff`: a framed bordism over such a product comes from a
  framed bordism of dimension one less exactly when its framing is the sum of a function on the
  vectors tangent to the factor and the identity of the new direction.
-/

open CategoryTheory Opposite Bundle HigherCat HigherBord
open scoped Simplicial

namespace Checks.BordismProduct

variable {r n d l m m' : ℕ} {k k' : Fin (d + 1) → ℕ}

/-- The product with the open unit interval, in a new last box coordinate, of a subset of
`ℝ^∞ × ℝ^d × |Δ^l|_e`. -/
def times (M : Set (TotalInf d l)) : Set (TotalInf (d + 1) l) :=
  {y | (y.1, fun i => y.2.1 i.castSucc, y.2.2) ∈ M ∧ y.2.1 (Fin.last d) ∈ Set.Ioo (0 : ℝ) 1}

/-- In `ℝ^r` and in `ℝ^∞` the product with the open unit interval is the same. -/
theorem toInf_image_prodInterval (M : Set (Total r d l)) :
    Total.toInf '' Total.prodInterval M = times (Total.toInf '' M) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨_, hx.1, rfl⟩, hx.2⟩
  · rintro ⟨⟨x, hx, hxy⟩, hy⟩
    have h1 : extendZero r x.1 = y.1 := congrArg Prod.fst hxy
    have h2 : x.2 = (fun i => y.2.1 i.castSucc, y.2.2) := congrArg Prod.snd hxy
    refine ⟨(x.1, y.2), ⟨?_, hy⟩, Prod.ext h1 rfl⟩
    change (x.1, fun i => y.2.1 i.castSucc, y.2.2) ∈ M
    rwa [← h2]

/-- The product with the open unit interval of a tuple of disjoint `n`-dimensional bordisms: a
tuple of disjoint `(n + 1)`-dimensional bordisms, with unit intervals in the new direction. -/
def tuple (p : StablePBordTuple n d m (fun i => k i.castSucc) l) :
    StablePBordTuple (n + 1) (d + 1) m k l :=
  ⟨(prodIntervals p.1.1, fun β => times (p.1.2 β)), by
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
    · obtain ⟨σ, hI, hM⟩ := h β
      refine ⟨σ.prodInterval (k := k), by rw [PBordSimplex.prodInterval_I, hI], ?_⟩
      rw [PBordSimplex.prodInterval_M, toInf_image_prodInterval, hM]
    · exact Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (hdisj hββ') hy.1 hy'.1⟩

/-- The product with the open unit interval commutes with the selection of intervals. -/
theorem tuple_reindex (g : ∀ i : Fin (d + 1), Fin (k' i + 1) →o Fin (k i + 1))
    (p : StablePBordTuple n d m (fun i => k i.castSucc) l) :
    tuple (k := k') (p.reindex fun i => g i.castSucc) = (tuple p).reindex g := by
  refine Subtype.ext (Prod.ext (prodIntervals_reindex g p.1.1) (funext fun β => ?_))
  ext y
  have h := mem_boxFamily_prodIntervals (k := k') (fun i => (p.1.1 i).reindex (g i.castSucc)) y.2
  rw [prodIntervals_reindex g p.1.1] at h
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, h.2 ⟨h2, h3⟩⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨⟨h1, (h.1 h2).1⟩, h3⟩

/-- The product with the open unit interval commutes with unions. -/
theorem mem_times_iUnion₂ {ι : Sort*} {κ : ι → Sort*} (M : ∀ i, κ i → Set (TotalInf d l))
    (y : TotalInf (d + 1) l) : y ∈ times (⋃ i, ⋃ j, M i j) ↔ y ∈ ⋃ i, ⋃ j, times (M i j) := by
  simp only [times, Set.mem_ofPred_eq, Set.mem_iUnion, exists_and_right]

/-- **The product with the open unit interval**, a map of `Γ`-objects from the `n`-dimensional
bordisms, extended by a constant last direction, to the `(n + 1)`-dimensional bordisms. -/
noncomputable def map (n d : ℕ) :
    PBordGamma n d ⋙ NUpleSimplicialSpace.extensionFunctor d ⟶ PBordGamma (n + 1) (d + 1) where
  app m :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (tuple (k := fun i => (K.unop i).len))
          naturality := fun L L' f => by
            ext p : 3
            exact Subtype.ext (Prod.ext (prodIntervals_spatial
              (k := fun i => (K.unop i).len) f.unop.toOrderHom p.1.1) rfl) }
      naturality := fun K K' g => by
        ext L p : 4
        exact tuple_reindex (fun i => (g.unop i).toOrderHom) p }
  naturality m m' f := by
    ext K L p : 6
    refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun y => ?_))
    exact mem_times_iUnion₂ _ y

/-- The manifold under the product of a framed bordism is the product of its manifold. -/
theorem support_prodInterval (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l)) :
    GraphInf.support _ _ (GraphInf.prodInterval G) = times (GraphInf.support _ _ G) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [GraphInf.mem_prodInterval_iff] at hz
    exact ⟨⟨_, hz.1, rfl⟩, hz.2.1, hz.2.2.1⟩
  · rintro ⟨⟨z, hz, hzy⟩, hy⟩
    refine ⟨_, ⟨z, hz, y.2.1 (Fin.last n), hy, 0, rfl⟩, ?_⟩
    have h1 : z.1.1.1 = y.1 := congrArg Prod.fst hzy
    have h2 : z.1.1.2 = (fun i => y.2.1 i.castSucc, y.2.2) := congrArg Prod.snd hzy
    have h3 : z.1.1.2.2 = y.2.2 := congrArg Prod.snd h2
    refine Prod.ext h1 (Prod.ext ?_ h3)
    change Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 (y.2.1 (Fin.last n)) = y.2.1
    rw [h2]
    exact Fin.snoc_init_self (α := fun _ => ℝ) y.2.1

variable {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
  PBordFrGamma (n + 1) (n + 1)}

/-- **The stabilisation lies over the product with the open unit interval.** -/
theorem comp_forget (h : PBordFrGamma.IsStabilisation ι) :
    ι ≫ PBordFrGamma.forget (n + 1) (n + 1) =
      Functor.whiskerRight (PBordFrGamma.forget n n) (NUpleSimplicialSpace.extensionFunctor n) ≫
        map n n := by
  ext m K L p
  obtain ⟨h1, h2, h3⟩ := h m K.unop L.unop.len p
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · induction i using Fin.lastCases with
    | last =>
      refine Eq.trans ?_ (prodIntervals_last (k := fun i => (K.unop i).len) p.1.1).symm
      exact IntSimplex.ext (funext fun j => funext fun s => (h2 j s).1)
        (funext fun j => funext fun s => (h2 j s).2)
    | cast i =>
      exact (h1 i).trans (prodIntervals_castSucc (k := fun i => (K.unop i).len) p.1.1 i).symm
  · change GraphInf.support _ _ _ = times (GraphInf.support _ _ (p.1.2 β))
    rw [← support_prodInterval]
    exact congrArg _ (h3 β)

/-! ### Framings that are stabilisations -/

section Framing

variable {k : Fin (n + 1) → ℕ}
  (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) r (n + 1) (n + 1) k l)
  (σ₀ : PBordSimplex r n n (fun i => k i.castSucc) l)

/-- The point of the product with the interval in the middle over a point of the factor. -/
noncomputable def up (x : Total r n l) : Total r (n + 1) l :=
  (x.1, Fin.snoc (α := fun _ => ℝ) x.2.1 (1 / 2), x.2.2)

/-- The middle point lies over the given point. -/
theorem dropBox_up (x : Total r n l) : Total.dropBox (up x) = x :=
  Prod.ext rfl (Prod.ext (funext fun i => by simp [up, Total.dropBox]) rfl)

variable {σ σ₀}

/-- A framing of the product of a bordism with the open unit interval that is the sum of a function
on the vectors tangent to the factor and the identity of the new direction comes from a framing of
the factor: that function is linear and bijective at every point, and continuous. -/
theorem exists_framing (hM : σ.M = Total.prodInterval σ₀.M)
    (φ : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) → EuclideanSpace ℝ (Fin n))
    (hφ : ∀ z ∈ σ.graphInf, z.2.2 =
      euclideanSnoc n (φ (GraphInf.dropLast z).1, z.1.2.2 (Fin.last n))) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n n (fun i => k i.castSucc) l,
      τ.toPBordSimplex = σ₀ ∧ GraphInf.prodInterval τ.graphInf = σ.graphInf := by
  have hup : ∀ x ∈ σ₀.M, up x ∈ Total.prodInterval σ₀.M := fun x hx => by
    refine ⟨(dropBox_up x).symm ▸ hx, ?_⟩
    norm_num [up]
  -- a vertical vector in the middle of the product
  have hvec : ∀ x ∈ σ₀.M, ∀ w : (Fin r → ℝ) × (Fin (n + 1) → ℝ), w ∈ verticalSpace σ.M (up x) ↔
      ((w.1, fun i => w.2 i.castSucc) : (Fin r → ℝ) × (Fin n → ℝ)) ∈ verticalSpace σ₀.M x := by
    intro x hx w
    rw [hM, σ₀.mem_verticalSpace_prodInterval (hup x hx), dropBox_up]
  have hup' : ∀ x ∈ σ₀.M, up x ∈ σ.M := fun x hx => hM ▸ hup x hx
  let lift (x : σ₀.M) : verticalSpace σ₀.M (x : Total r n l) →ₗ[ℝ] verticalSpace σ.M (up x) :=
    { toFun := fun v => ⟨(v.1.1, Fin.snoc (α := fun _ => ℝ) v.1.2 0),
        (hvec x x.2 _).2 (by simp)⟩
      map_add' := fun v w => by
        refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp
      map_smul' := fun c v => by
        refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp }
  have key : ∀ q : verticalBundle σ.M, (σ.total q).2 =
      euclideanSnoc n (φ ((Total.dropBox q.1.1).toInf,
        (extendZero r q.1.2.1, fun i => q.1.2.2 i.castSucc)), q.1.2.2 (Fin.last n)) := fun q =>
    hφ _ ⟨q, rfl⟩
  -- the framing in the middle of the product, on the vectors tangent to the factor
  let L (x : σ₀.M) : verticalSpace σ₀.M (x : Total r n l) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.fst ℝ _ _ ∘ₗ (euclideanSnoc n).symm.toLinearMap ∘ₗ
      (σ.triv ⟨up x, hup' x x.2⟩).toLinearMap ∘ₗ lift x
  have hL : ∀ (x : σ₀.M) (v : verticalSpace σ₀.M (x : Total r n l)),
      L x v = φ ((x : Total r n l).toInf, (extendZero r v.1.1, v.1.2)) := by
    intro x v
    have h := key ⟨(up x, (lift x v).1), hup' x x.2, (lift x v).2⟩
    change ((euclideanSnoc n).symm (σ.total ⟨(up x, (lift x v).1), hup' x x.2, (lift x v).2⟩).2).1
      = _
    rw [h, LinearEquiv.symm_apply_apply, dropBox_up]
    have hs : (fun i : Fin n => Fin.snoc (α := fun _ => ℝ) v.1.2 (0 : ℝ) i.castSucc) = v.1.2 :=
      funext fun i => by simp
    exact congrArg (fun w => φ ((x : Total r n l).toInf, (extendZero r v.1.1, w))) hs
  have hbij : ∀ x : σ₀.M, Function.Bijective (L x) := by
    intro x
    constructor
    · rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : ((euclideanSnoc n).symm (σ.triv ⟨up x, hup' x x.2⟩ (lift x v))).2 = 0 := by
        have h := key ⟨(up x, (lift x v).1), hup' x x.2, (lift x v).2⟩
        refine (congrArg (fun y => ((euclideanSnoc n).symm y).2) h).trans ?_
        rw [LinearEquiv.symm_apply_apply]
        simp [lift]
      have h2 : (euclideanSnoc n).symm (σ.triv ⟨up x, hup' x x.2⟩ (lift x v)) = 0 :=
        Prod.ext hv h1
      have h3 : lift x v = 0 := by
        rwa [LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h2
      have h4 := congrArg Subtype.val h3
      have h5 : v.1.1 = 0 := congrArg Prod.fst h4
      refine Subtype.ext (Prod.ext h5 (funext fun i => ?_))
      have h6 := congrFun (congrArg Prod.snd h4) i.castSucc
      simpa [lift] using h6
    · intro e
      let w := (σ.triv ⟨up x, hup' x x.2⟩).symm (euclideanSnoc n (e, 0))
      have h : euclideanSnoc n (e, 0) = _ :=
        ((σ.triv ⟨up x, hup' x x.2⟩).apply_symm_apply _).symm.trans
          (key ⟨(up x, w.1), hup' x x.2, w.2⟩)
      have h1 := congrArg Prod.fst ((euclideanSnoc n).injective h)
      refine ⟨⟨(w.1.1, fun i => w.1.2 i.castSucc), (hvec x x.2 w.1).1 w.2⟩, (hL x _).trans ?_⟩
      rw [dropBox_up] at h1
      exact h1.symm
  let liftB (q : verticalBundle σ₀.M) : verticalBundle σ.M :=
    ⟨(up q.1.1, (lift ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).1), hup' _ q.2.1,
      (lift ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩).2⟩
  have hsnoc : ∀ {Y : Type} [TopologicalSpace Y] {f : Y → Fin n → ℝ} (t : ℝ), Continuous f →
      Continuous fun y => (Fin.snoc (α := fun _ => ℝ) (f y) t : Fin (n + 1) → ℝ) := by
    intro Y _ f t hf
    refine continuous_pi fun i => ?_
    induction i using Fin.lastCases with
    | last => simpa using continuous_const
    | cast i => simpa using (continuous_apply i).comp' hf
  have hliftB : Continuous liftB := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
      (Continuous.prodMk ?_ ?_)) _
    · fun_prop
    · exact hsnoc _ (by fun_prop)
    · fun_prop
    · fun_prop
    · exact hsnoc _ (by fun_prop)
  have hcont : Continuous fun q : verticalBundle σ₀.M =>
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) PUnit.unit
        (LinearEquiv.ofBijective (L ⟨q.1.1, q.2.1⟩) (hbij _) ⟨q.1.2, q.2.2⟩) :
          TotalSpace (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) := by
    have h1 : Continuous fun q : verticalBundle σ₀.M =>
        (TotalSpace.toProd PUnit (EuclideanSpace ℝ (Fin (n + 1))) (σ.total (liftB q))).2 :=
      continuous_snd.comp ((Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin (n + 1)))).continuous.comp (σ.continuous_total.comp hliftB))
    have h2 : Continuous (euclideanSnoc n).symm :=
      (euclideanSnoc n).symm.toLinearMap.continuous_of_finiteDimensional
    exact (Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff.2
      (continuous_const.prodMk (continuous_fst.comp (h2.comp h1)))
  refine ⟨StrSimplex.ofContinuous σ₀ (fun _ => PUnit.unit) continuous_const
    (fun x => LinearEquiv.ofBijective (L x) (hbij x)) hcont, rfl, ?_⟩
  have hvec' : ∀ x ∈ σ.M, ∀ w : (Fin r → ℝ) × (Fin (n + 1) → ℝ), w ∈ verticalSpace σ.M x ↔
      ((w.1, fun i => w.2 i.castSucc) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
        verticalSpace σ₀.M (Total.dropBox x) := by
    intro x hx w
    rw [hM] at hx ⊢
    exact σ₀.mem_verticalSpace_prodInterval hx w
  have hext : ∀ {m : ℕ} (a b : TotalSpace (EuclideanSpace ℝ (Fin m))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin m)))), a.2 = b.2 → a = b := by
    rintro m ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ h
    exact congrArg _ h
  ext z
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, t, ht, τ, rfl⟩
    let x : Total r (n + 1) l := (q.1.1.1, Fin.snoc (α := fun _ => ℝ) q.1.1.2.1 t, q.1.1.2.2)
    let v : (Fin r → ℝ) × (Fin (n + 1) → ℝ) := (q.1.2.1, Fin.snoc (α := fun _ => ℝ) q.1.2.2 τ)
    have hd : Total.dropBox x = q.1.1 :=
      Prod.ext rfl (Prod.ext (funext fun i => by simp [x, Total.dropBox]) rfl)
    have hdv : ((v.1, fun i => v.2 i.castSucc) : (Fin r → ℝ) × (Fin n → ℝ)) = q.1.2 :=
      Prod.ext rfl (funext fun i => by simp [v])
    have hx : x ∈ σ.M := by
      rw [hM]
      exact ⟨hd.symm ▸ q.2.1, by simpa [x] using ht⟩
    have hv : v ∈ verticalSpace σ.M x := (hvec' x hx v).2 (by rw [hd, hdv]; exact q.2.2)
    have h1 : φ ((Total.dropBox x).toInf, (extendZero r v.1, fun i => v.2 i.castSucc)) =
        L ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ := by
      rw [hL, hd]
      exact congrArg (fun w => φ (q.1.1.toInf, (extendZero r w.1, w.2))) hdv
    have h2 : v.2 (Fin.last n) = τ := by simp [v]
    refine ⟨⟨(x, v), hx, hv⟩, Prod.ext rfl (hext _ _ ((key ⟨(x, v), hx, hv⟩).trans ?_))⟩
    rw [h1, h2]
    rfl
  · rintro ⟨q, rfl⟩
    have hq : q.1.1 ∈ Total.prodInterval σ₀.M := hM ▸ q.2.1
    refine (GraphInf.mem_prodInterval_iff _ _).2 ⟨⟨⟨(Total.dropBox q.1.1,
      (q.1.2.1, fun i => q.1.2.2 i.castSucc)), hq.1, (hvec' _ q.2.1 _).1 q.2.2⟩, ?_⟩,
        hq.2.1, hq.2.2, ?_⟩
    · refine Prod.ext rfl (hext _ _ ?_)
      refine (hL _ _).trans ?_
      have h := congrArg (fun y => ((euclideanSnoc n).symm y).1) (key q)
      simp only [LinearEquiv.symm_apply_apply] at h
      exact h.symm
    · have h := congrArg (fun y => ((euclideanSnoc n).symm y).2) (key q)
      simp only [LinearEquiv.symm_apply_apply] at h
      exact h

end Framing

/-- **The image of the stabilisation.**  Let `q` be a tuple of framed bordisms of dimension `n + 1`
over the product with the open unit interval of a tuple `p₀` of bordisms of dimension `n`.  Then `q`
is the stabilisation of a tuple of framed bordisms exactly when its framings are stabilisations: the
value at a vector `(w, τ)` at a point `(x, t)` is `(φ (x, w), τ)` for some function `φ`. -/
theorem exists_app_eq_iff (h : PBordFrGamma.IsStabilisation ι) {m : ℕ}
    {L : Fin (n + 1) → SimplexCategory} {l : ℕ}
    {q : (((PBordFrGamma (n + 1) (n + 1)).obj m).obj (op L)) _⦋l⦌}
    {p₀ : (((PBordGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj (op L)) _⦋l⦌}
    (hq : (((PBordFrGamma.forget (n + 1) (n + 1)).app m).app (op L)).app (op ⦋l⦌) q =
      (((map n n).app m).app (op L)).app (op ⦋l⦌) p₀) :
    (∃ p, ((ι.app m).app (op L)).app (op ⦋l⦌) p = q) ↔
      ∀ β, ∃ φ : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ)) → EuclideanSpace ℝ (Fin n),
        ∀ z ∈ q.1.2 β, z.2.2 =
          euclideanSnoc n (φ (GraphInf.dropLast z).1, z.1.2.2 (Fin.last n)) := by
  have hI : q.1.1 = prodIntervals (k := fun i => (L i).len) p₀.1.1 :=
    congrArg (fun y => y.1.1) hq
  have hM : ∀ β, GraphInf.support _ _ (q.1.2 β) = times (p₀.1.2 β) := fun β =>
    congrArg (fun y => y.1.2 β) hq
  constructor
  · rintro ⟨p, rfl⟩ β
    obtain ⟨r, hr⟩ := p.2.1
    obtain ⟨σ, -, hσ⟩ := hr β
    have hfun : ∀ z ∈ p.1.2 β, ∀ z' ∈ p.1.2 β, z.1 = z'.1 → z = z' := by
      rw [← hσ]
      rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
      have h1 : y.1.1 = y'.1.1 := Total.toInf_injective (congrArg Prod.fst h)
      have h2 : (extendZero r y.1.2.1, y.1.2.2) = (extendZero r y'.1.2.1, y'.1.2.2) :=
        congrArg Prod.snd h
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
      have h4 : y = y' := Subtype.ext (Prod.ext h1 (Prod.ext (extendZero_injective r h2) h3))
      rw [h4]
    classical
    let φ (y : TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))) : EuclideanSpace ℝ (Fin n) :=
      if hy : ∃ z ∈ p.1.2 β, z.1 = y then hy.choose.2.2 else 0
    have hφ : ∀ z ∈ p.1.2 β, φ z.1 = z.2.2 := by
      intro z hz
      have hy : ∃ z' ∈ p.1.2 β, z'.1 = z.1 := ⟨z, hz, rfl⟩
      refine (dif_pos hy).trans ?_
      rw [hfun _ hy.choose_spec.1 z hz hy.choose_spec.2]
    refine ⟨φ, fun z hz => ?_⟩
    rw [(h m L l p).2.2 β] at hz
    obtain ⟨z, hz, t, -, τ, rfl⟩ := hz
    rw [GraphInf.dropLast_graphPoint, hφ z hz]
    simp [PBordFrGamma.IsStabilisation.graphPoint]
  · intro hφ
    obtain ⟨r, hr⟩ := q.2.1
    obtain ⟨r₀, hr₀⟩ := p₀.2.1
    have hτ : ∀ β, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (max r r₀) n n
          (fun i => (L i.castSucc).len) l, τ.I = p₀.1.1 ∧ Total.toInf '' τ.M = p₀.1.2 β ∧
            GraphInf.prodInterval τ.graphInf = q.1.2 β := by
      intro β
      obtain ⟨σ, hσI, hσ⟩ := hr β
      obtain ⟨σ₀, hσ₀I, hσ₀⟩ := hr₀ β
      obtain ⟨σ', hσI', hσ'⟩ := σ.exists_graphInf_eq (le_max_left r r₀)
      obtain ⟨σ₀', hσ₀I', hσ₀'⟩ := σ₀.exists_toInf_image_eq (le_max_right r r₀)
      have hM' : σ'.M = Total.prodInterval σ₀'.M := by
        refine Set.image_injective.2 Total.toInf_injective ?_
        rw [toInf_image_prodInterval, hσ₀', hσ₀, ← hM β, ← hσ, ← hσ']
        exact σ'.image_graphInf.symm
      obtain ⟨φ, hφ⟩ := hφ β
      obtain ⟨τ, rfl, hτ⟩ := exists_framing (k := fun i => (L i).len) hM' φ
        (by rwa [hσ', hσ])
      exact ⟨τ, hσ₀I'.trans hσ₀I, hσ₀'.trans hσ₀, hτ.trans (hσ'.trans hσ)⟩
    choose τ hτI hτM hτG using hτ
    have hdisj : Pairwise (Function.onFun Disjoint fun β => GraphInf.support _ _
        (τ β).graphInf) := fun β β' hββ' => by
      change Disjoint (GraphInf.support _ _ _) (GraphInf.support _ _ _)
      rw [GraphInf.support, GraphInf.support, (τ β).image_graphInf, (τ β').image_graphInf, hτM, hτM]
      exact p₀.2.2 hββ'
    let p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj (op L))
        _⦋l⦌ :=
      ⟨(p₀.1.1, fun β => (τ β).graphInf), ⟨_, fun β => ⟨τ β, hτI β, rfl⟩⟩, hdisj⟩
    obtain ⟨h1, h2, h3⟩ := h m L l p
    refine ⟨p, Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))⟩
    · refine Eq.trans ?_ (congrFun hI i).symm
      induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (prodIntervals_last (k := fun i => (L i).len) p₀.1.1).symm
        exact IntSimplex.ext (funext fun j => funext fun s => (h2 j s).1)
          (funext fun j => funext fun s => (h2 j s).2)
      | cast i =>
        exact (h1 i).trans (prodIntervals_castSucc (k := fun i => (L i).len) p₀.1.1 i).symm
    · exact (h3 β).trans (hτG β)

end Checks.BordismProduct
