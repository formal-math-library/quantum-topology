import Canon.CobordismSingularities.Datum
import Canon.Lemmas.Bordism.Higher.StrProductInterval

/-!
# Stabilisation of framed singularity data

Lurie's Remark 4.3.15 turns a singularity datum of dimension `n` into one of dimension `n + 1`
with the same length and labels, by adding a trivial line to every bundle, and regards every
manifold of the first as one of the second.  For framed data in the embedded model the new line
is a new last box direction: every stratum is multiplied with the open unit interval there, and
its frame gets the component of that direction as last one.

## Main definitions

* `CobordismSingularities.dropLastGraph z`: a triple without the new direction.
* `CobordismSingularities.stabGraph G`: the triples over `G` with the new direction.
* `CobordismSingularities.SingularityShape.stabilise X`: the labels with the stabilised links.

## Main results

* `CobordismSingularities.SingularityShape.IsTuple.stabilise`: a tuple gives a tuple of the
  stabilised shape.
* `CobordismSingularities.SingularityShape.IsLink.stabilise`: a link gives a link.
-/

open CategoryTheory Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n j c l m r : ℕ} {L : Type}

/-- A triple in `n + 1` directions without the last direction and the last component of its
value. -/
def dropLastGraph (z : StratumGraph (n + 1) j L l) : StratumGraph n j L l :=
  (((z.1.1.1, fun d => z.1.1.2.1 d.castSucc, z.1.1.2.2),
      (z.1.2.1, fun d => z.1.2.2 d.castSucc)),
    ⟨z.2.proj, WithLp.toLp 2 fun e : Fin (n - j) => z.2.snd ⟨e, by have := e.is_lt; omega⟩⟩)

/-- The triples over `G` in one more direction: the new time lies strictly between `0` and `1`,
and the last component of the value is that of the vector in the new direction. -/
def stabGraph (G : Set (StratumGraph n j L l)) : Set (StratumGraph (n + 1) j L l) :=
  {z | dropLastGraph z ∈ G ∧ z.1.1.2.1 (Fin.last n) ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ e : Fin (n + 1 - j), (e : ℕ) = n - j → z.2.snd e = z.1.2.2 (Fin.last n)}

/-- A triple with a time and a component of vector and value in a new last direction. -/
noncomputable def liftLastGraph (z : StratumGraph n j L l) (t τ : ℝ) :
    StratumGraph (n + 1) j L l :=
  (((z.1.1.1, Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 t, z.1.1.2.2),
      (z.1.2.1, Fin.snoc (α := fun _ => ℝ) z.1.2.2 τ)),
    ⟨z.2.proj, WithLp.toLp 2 fun e : Fin (n + 1 - j) =>
      if h : (e : ℕ) < n - j then z.2.snd ⟨e, h⟩ else τ⟩)

/-- Dropping the coordinates that a lift adds gives the graph back. -/
@[simp]
theorem dropLastGraph_liftLastGraph (z : StratumGraph n j L l) (t τ : ℝ) :
    dropLastGraph (liftLastGraph z t τ) = z := by
  obtain ⟨⟨⟨v, a, s⟩, w, u⟩, p, e⟩ := z
  refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext rfl ?_)) ?_
  · exact funext fun d => Fin.snoc_castSucc (α := fun _ => ℝ) ..
  · exact funext fun d => Fin.snoc_castSucc (α := fun _ => ℝ) ..
  · refine congrArg (TotalSpace.mk p) ?_
    ext d
    simp [liftLastGraph]

/-- A lift lies over the graph. -/
theorem liftLastGraph_mem {G : Set (StratumGraph n j L l)} {z : StratumGraph n j L l} (hz : z ∈ G)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (τ : ℝ) : liftLastGraph z t τ ∈ stabGraph G := by
  refine ⟨(dropLastGraph_liftLastGraph z t τ).symm ▸ hz, ?_, fun e he => ?_⟩
  · simpa [liftLastGraph] using ht
  · simp [liftLastGraph, show ¬(e : ℕ) < n - j by omega]

/-- The vector space of one more dimension by its components. -/
noncomputable def snocEquiv (n j : ℕ) (hj : j ≤ n) :
    (EuclideanSpace ℝ (Fin (n - j)) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1 - j)) where
  toFun p := WithLp.toLp 2 fun e => if h : (e : ℕ) < n - j then p.1 ⟨e, h⟩ else p.2
  map_add' p q := by
    ext e
    by_cases h : (e : ℕ) < n - j <;> simp [h]
  map_smul' a p := by
    ext e
    by_cases h : (e : ℕ) < n - j <;> simp [h]
  invFun w := (WithLp.toLp 2 fun e : Fin (n - j) => w ⟨e, by have := e.is_lt; omega⟩,
    w ⟨n - j, by omega⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext e
      simp
    · simp
  right_inv w := by
    ext e
    by_cases h : (e : ℕ) < n - j
    · simp [h]
    · simp [h]
      exact congrArg w (Fin.ext (by have := e.is_lt; simp; omega))

/-- A family has the same set and intervals when its dimension is written differently. -/
theorem exists_dim_eq {a b d : ℕ} {K : Fin d → ℕ} (h : a = b) (σ : PBordSimplex r a d K l) :
    ∃ τ : PBordSimplex r b d K l, τ.I = σ.I ∧ τ.M = σ.M := by
  subst h
  exact ⟨σ, rfl, rfl⟩

/-- The product of a stratum with the open unit interval in a new direction is a stratum, with
the frame continued by the new direction. -/
theorem IsStratum.stabilise (hj : j ≤ n) {K : Fin (n + 1) → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d.castSucc) l} {G : Fin m → Set (StratumGraph n j L l)}
    (h : IsStratum c I G) :
    IsStratum c (prodIntervals (k := K) I) fun β => stabGraph (G β) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  choose τ hτI hτM using fun β =>
    exists_dim_eq (show n - j + 1 = n + 1 - j by omega) ((σ β).prodInterval (k := K))
  refine ⟨r, τ, fun β β' hne => ?_, fun β => ?_⟩
  · change Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdisj hne) hx.1 hx'.1
  obtain ⟨hI, hsym, F, hF, hlin, hG⟩ := hσ β
  refine ⟨?_, ?_, ?_⟩
  · rw [hτI]
    show prodIntervals (σ β).I = _
    rw [hI]
  · rw [hτM]
    exact fun x hx p hp => ⟨hsym _ hx.1 p hp, hx.2⟩
  have hM : (τ β).M = Total.prodInterval (σ β).M := hτM β
  let φ : cornerBundle (τ β).M c → cornerBundle (σ β).M c := fun q =>
    ⟨(Total.dropBox q.1.1, (q.1.2.1, fun i => q.1.2.2 i.castSucc)),
      ⟨(hM ▸ q.2.1.1 : q.1.1 ∈ Total.prodInterval (σ β).M).1,
        ((σ β).mem_verticalSpace_prodInterval (hM ▸ q.2.1.1) q.1.2).1 (hM ▸ q.2.1.2)⟩, q.2.2⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    ((Total.continuous_dropBox.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_pi fun i => (continuous_apply i.castSucc).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _
  refine ⟨fun q => ⟨(F (φ q)).proj, snocEquiv n j hj ((F (φ q)).snd, q.1.2.2 (Fin.last n))⟩,
    ?_, fun x hx hpos => ?_, ?_⟩
  · have h0 := (Bundle.Trivial.isInducing_toProd (WithDiscreteTopology L)
      (EuclideanSpace ℝ (Fin (n - j)))).continuous.comp (hF.comp hφ)
    have h2 : Continuous fun q : cornerBundle (τ β).M c =>
        snocEquiv n j hj ((F (φ q)).snd, q.1.2.2 (Fin.last n)) :=
      (snocEquiv n j hj).toLinearMap.continuous_of_finiteDimensional.comp
        ((continuous_snd.comp h0).prodMk ((continuous_apply (Fin.last n)).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    exact (Bundle.Trivial.isInducing_toProd (WithDiscreteTopology L)
      (EuclideanSpace ℝ (Fin (n + 1 - j)))).continuous_iff.2
        ((continuous_fst.comp h0).prodMk h2)
  · obtain ⟨a, e, he⟩ := hlin (Total.dropBox x) (hM ▸ hx : x ∈ Total.prodInterval (σ β).M).1 hpos
    refine ⟨a, (LinearEquiv.ofEq _ _ (congrArg (verticalSpace · x) hM)).trans
      (((σ β).verticalSpaceProdInterval ⟨x, hM ▸ hx⟩).trans
        ((e.prodCongr (LinearEquiv.refl ℝ ℝ)).trans (snocEquiv n j hj))), fun q hq => ?_⟩
    subst hq
    exact (congrArg (fun w : TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
        (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) =>
      (⟨w.proj, snocEquiv n j hj (w.snd, q.1.2.2 (Fin.last n))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (n + 1 - j)))
          (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n + 1 - j))))))
      (he (φ q) rfl) :)
  · ext z
    constructor
    · intro hz
      obtain ⟨hz₀, ht, hlast⟩ := hz
      rw [hG] at hz₀
      obtain ⟨q, hq⟩ := hz₀
      have hqx : extendZero r q.1.1.1 = z.1.1.1 := congrArg (fun w => w.1.1.1) hq
      have hqt : q.1.1.2 = ((fun d => z.1.1.2.1 d.castSucc), z.1.1.2.2) :=
        congrArg (fun w => w.1.1.2) hq
      have hqv : extendZero r q.1.2.1 = z.1.2.1 := congrArg (fun w => w.1.2.1) hq
      have hqu : q.1.2.2 = fun d => z.1.2.2 d.castSucc := congrArg (fun w => w.1.2.2) hq
      have hd : Total.dropBox ((q.1.1.1, z.1.1.2) : Total r (n + 1) l) = q.1.1 :=
        Prod.ext rfl hqt.symm
      have hx : ((q.1.1.1, z.1.1.2) : Total r (n + 1) l) ∈ Total.prodInterval (σ β).M :=
        ⟨hd.symm ▸ q.2.1.1, ht⟩
      have hv : ((q.1.2.1, z.1.2.2) : (Fin r → ℝ) × (Fin (n + 1) → ℝ)) ∈
          verticalSpace (Total.prodInterval (σ β).M) (q.1.1.1, z.1.1.2) := by
        refine ((σ β).mem_verticalSpace_prodInterval hx _).2 ?_
        rw [hd]
        have := q.2.1.2
        rwa [show q.1.2 = (q.1.2.1, fun d => z.1.2.2 d.castSucc) from Prod.ext rfl hqu] at this
      let q' : cornerBundle (τ β).M c :=
        ⟨((q.1.1.1, z.1.1.2), (q.1.2.1, z.1.2.2)), ⟨hM.symm ▸ hx, hM.symm ▸ hv⟩, q.2.2⟩
      have hφq : φ q' = q := Subtype.ext (Prod.ext hd (Prod.ext rfl hqu.symm))
      refine ⟨q', Prod.ext (Prod.ext (Prod.ext hqx rfl) (Prod.ext hqv rfl)) ?_⟩
      have hF2 : F q = (dropLastGraph z).2 := congrArg Prod.snd hq
      show (⟨(F (φ q')).proj, snocEquiv n j hj ((F (φ q')).snd, q'.1.2.2 (Fin.last n))⟩ :
        TotalSpace _ _) = z.2
      rw [hφq, hF2]
      refine congrArg (TotalSpace.mk z.2.proj) ?_
      ext e
      by_cases he : (e : ℕ) < n - j
      · simp [snocEquiv, he, dropLastGraph]
      · simp [snocEquiv, he, q']
        exact (hlast e (by have := e.is_lt; omega)).symm
    · rintro ⟨q, rfl⟩
      refine ⟨?_, (hM ▸ q.2.1.1 : q.1.1 ∈ Total.prodInterval (σ β).M).2, fun e he => ?_⟩
      · rw [hG]
        refine ⟨φ q, Prod.ext rfl ?_⟩
        refine congrArg (TotalSpace.mk (F (φ q)).proj) ?_
        ext e
        simp [snocEquiv]
      · simp [snocEquiv, show ¬(e : ℕ) < n - j by omega]

/-- The intervals of a link in one more direction are those of the link and the unit one. -/
theorem prodIntervals_linkIntervals {i : ℕ} (hi : i < n) :
    prodIntervals (k := fun d => (morphismIndex (n + 1) i d).len)
      (fun d : Fin n => linkIntervals n i d) = linkIntervals (n + 1) i := by
  funext d
  induction d using Fin.lastCases with
  | last =>
    refine (prodIntervals_last _).trans (Eq.symm ?_)
    rw [linkIntervals, if_neg (by simp; omega), if_neg (by simp; omega)]
    rfl
  | cast d => exact prodIntervals_castSucc _ d

namespace SingularityShape

variable {k : ℕ} {X : SingularityShape n k}

/-- The same labels, with the links multiplied with the open unit interval in a new direction. -/
def stabilise (X : SingularityShape n k) : SingularityShape (n + 1) k :=
  ⟨X.Label, fun i x j => stabGraph (X.link i x j)⟩

/-- A direction of a link read in one more direction. -/
theorem linkDirection_castSucc (i : ℕ) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1 - (i + 1))))
    (d : Fin n) :
    linkDirection (n + 1) i b v d.castSucc =
      linkDirection n i b
        (WithLp.toLp 2 fun e : Fin (n - (i + 1)) => v ⟨e, by have := e.is_lt; omega⟩) d := by
  unfold linkDirection
  simp only [Fin.val_castSucc]

/-- The component of a direction of a link in the new direction is the last one of the vector of
the stratum. -/
theorem linkDirection_last {i : ℕ} (hi : i < n) (b : ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1 - (i + 1)))) :
    linkDirection (n + 1) i b v (Fin.last n) = v ⟨n - (i + 1), by omega⟩ := by
  simp [linkDirection, hi]

/-- Graphs that are products with the cones stay so in one more direction. -/
theorem HasCones.stabilise (hk : k ≤ n) {K : Fin (n + 1) → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d.castSucc) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)} (h : X.HasCones I G) :
    X.stabilise.HasCones (prodIntervals (k := K) I) fun j β => stabGraph (G j β) := by
  refine ⟨fun j β z hz => h.1 j β _ hz.1, fun i j β => ?_⟩
  obtain ⟨ε, hc, hpos, hε⟩ := h.2 i j β
  have hi : (i : ℕ) < n := lt_of_lt_of_le i.is_lt hk
  have hj : (j : ℕ) < (i : ℕ) + 1 := j.is_lt
  refine ⟨fun q => ε ((fun d => q.1 d.castSucc), q.2), hc.comp
    ((continuous_pi fun d => (continuous_apply d.castSucc).comp continuous_fst).prodMk
      continuous_snd).continuousOn fun q hq => ((mem_boxFamily_prodIntervals I q).1 hq).1,
    fun q hq => hpos _ ((mem_boxFamily_prodIntervals I q).1 hq).1, fun z hz => ?_⟩
  have hdrop := hε (dropLastGraph z) hz
  constructor
  · rintro ⟨hz₀, ht, hlast⟩
    obtain ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩ := hdrop.1 hz₀
    refine ⟨liftLastGraph zS (z.1.1.2.1 (Fin.last n)) (z.1.2.2 (Fin.last n)),
      liftLastGraph_mem hS ht _, liftLastGraph zE (1 / 2) (z.1.2.2 (Fin.last n)),
      liftLastGraph_mem hE ⟨by norm_num, by norm_num⟩ _, a, b, ha, ?_, ?_, ?_, ?_⟩
    · refine Prod.ext (congrArg Prod.fst h1 :) (Prod.ext ?_ (congrArg (fun w => w.2.2) h1 :))
      show z.1.1.2.1 = Fin.snoc (α := fun _ => ℝ) zS.1.1.2.1 _
      rw [← show (fun d : Fin n => z.1.1.2.1 d.castSucc) = zS.1.1.2.1 from
        congrArg (fun w => w.2.1) h1]
      exact (Fin.snoc_init_self (α := fun _ => ℝ) _).symm
    · refine Prod.ext (congrArg Prod.fst h2 :) ?_
      show z.1.2.2 = Fin.snoc (α := fun _ => ℝ) zS.1.2.2 _
      rw [← show (fun d : Fin n => z.1.2.2 d.castSucc) = zS.1.2.2 from congrArg Prod.snd h2]
      exact (Fin.snoc_init_self (α := fun _ => ℝ) _).symm
    · funext d
      induction d using Fin.lastCases with
      | last =>
        rw [linkDirection_last hi]
        simp [liftLastGraph]
      | cast d =>
        rw [linkDirection_castSucc]
        simp only [liftLastGraph, Fin.snoc_castSucc]
        rw [h3]
        congr 1
        ext e
        simp
    · have h5 : (dropLastGraph z).2.proj = zE.2.proj := congrArg TotalSpace.proj h4
      obtain ⟨⟨zx, zv⟩, p, w⟩ := z
      refine Eq.trans ?_ (congrArg (fun a => (TotalSpace.mk a _ : TotalSpace _ _)) h5)
      refine congrArg (TotalSpace.mk p) ?_
      ext e
      by_cases he : (e : ℕ) < n - (j : ℕ)
      · have h6 : (dropLastGraph ((zx, zv), ⟨p, w⟩)).2.snd ⟨e, he⟩ = zE.2.snd ⟨e, he⟩ :=
          congrArg (fun u : TotalSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ))))
            (Bundle.Trivial (WithDiscreteTopology (X.Label _))
              (EuclideanSpace ℝ (Fin (n - (j : ℕ))))) => u.snd ⟨e, he⟩) h4
        simp [he]
        exact h6
      · simp [he]
        exact hlast e (show (e : ℕ) = n - (j : ℕ) by
          have : (e : ℕ) < n + 1 - (j : ℕ) := e.is_lt; omega)
  · rintro ⟨zS, ⟨hS, htS, hlS⟩, zE, ⟨hE, -, hlE⟩, a, b, ha, h1, h2, h3, h4⟩
    have ht : z.1.1.2 = zS.1.1.2 := (congrArg Prod.snd h1 :)
    have hu : z.1.2.2 = zS.1.2.2 := (congrArg Prod.snd h2 :)
    refine ⟨hdrop.2 ⟨dropLastGraph zS, hS, dropLastGraph zE, hE, a, b, ha, ?_, ?_, ?_, ?_⟩,
      by rw [ht]; exact htS, fun e he => ?_⟩
    · refine Prod.ext (congrArg Prod.fst h1 :) ?_
      show ((fun d : Fin n => z.1.1.2.1 d.castSucc), z.1.1.2.2) = (_, zS.1.1.2.2)
      rw [ht]
    · refine Prod.ext (congrArg Prod.fst h2 :) ?_
      show (fun d : Fin n => z.1.2.2 d.castSucc) = fun d => zS.1.2.2 d.castSucc
      rw [hu]
    · funext d
      show zE.1.2.2 d.castSucc = _
      rw [h3, linkDirection_castSucc]
      rfl
    · show (⟨z.2.proj, _⟩ : TotalSpace _ _) = ⟨zE.2.proj, _⟩
      rw [h4]
      rfl
    · rw [h4, hlE e he, h3, linkDirection_last hi,
        hlS ⟨n - ((i : ℕ) + 1), show n - ((i : ℕ) + 1) < n + 1 - ((i : ℕ) + 1) by omega⟩ rfl, hu]

/-- The stabilised link of a link is a link. -/
theorem IsLink.stabilise (hk : k ≤ n) {i : Fin k} {x : X.Label i.succ} (h : X.IsLink i x) :
    X.stabilise.IsLink i x := by
  have hi : (i : ℕ) < n := lt_of_lt_of_le i.is_lt hk
  refine ⟨?_, fun j z hz => ⟨fun d hd => ?_, fun t ht hbox => ?_⟩⟩
  · have h' := HasCones.stabilise (K := fun d => (morphismIndex (n + 1) i d).len) hi.le
      (I := fun d : Fin n => linkIntervals n i d) h.1.2
    rw [prodIntervals_linkIntervals hi] at h'
    refine ⟨fun j => ?_, h'⟩
    have hs := IsStratum.stabilise (K := fun d => (morphismIndex (n + 1) i d).len)
      (show (j : ℕ) ≤ n by have := j.is_lt; omega)
      (I := fun d : Fin n => linkIntervals n i d) (h.1.1 j)
    rw [prodIntervals_linkIntervals hi] at hs
    exact hs
  · obtain ⟨h0, h1⟩ := (h.2 j _ hz.1).1 ⟨d, by omega⟩ hd
    exact ⟨h0, h1⟩
  · rw [← prodIntervals_linkIntervals hi] at hbox
    have hbox := (mem_boxFamily_prodIntervals _ _).1 hbox
    refine ⟨(h.2 j _ hz.1).2 (fun d => t d.castSucc) (fun d hd => ?_) hbox.1, hbox.2, hz.2.2⟩
    exact ht d.castSucc hd

/-- Every bordism of a shape gives one of the stabilised shape, with one more direction. -/
theorem IsTuple.stabilise (hk : k ≤ n) {K : Fin (n + 1) → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d.castSucc) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)} (h : X.IsTuple I G) :
    X.stabilise.IsTuple (prodIntervals (k := K) I) fun j β => stabGraph (G j β) :=
  ⟨fun j => (h.strata j).stabilise (by have := j.is_lt; omega), h.cones.stabilise hk,
    fun i x => (h.links i x).stabilise hk, hk.trans (Nat.le_succ n)⟩

end SingularityShape

end CobordismSingularities
