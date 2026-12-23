import Canon.CobordismSingularities.Collar.Proofs.PointBord

/-!
# The bordisms of the point datum without singular stratum

The datum that the datum of the point of codimension `c + 1` extends has one label in
codimension `c`, and its bordisms are the framed bordisms of dimension `m + 1` in `n` directions,
`m = n - (c + 1)`, with the coordinates moved.  With the bordisms of the point datum this makes
the inclusion of the shorter datum the inclusion of the framed bordisms among those with free
boundary.

## Main definitions

* `CobordismSingularities.Collar.pointBelowHom`: the map of diagrams.

## Main results

* `CobordismSingularities.Collar.toSource_pointBordHom`: the two inclusions agree.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Collar

open CobordismProgram.Fold (FrGraph frameCoord)

variable {n c l l' μ : ℕ} {K : Fin n → ℕ}

/-- The triple of the stratum of codimension `c`, in length `c`, of a triple of a framed
bordism. -/
def belowTriple (z : FrGraph (n - (c + 1)) n l) : StratumGraph n c (PLift (c ≤ c)) l :=
  posTriple (push (bulkBody c)) (relabel (pointLabel c c le_rfl) (reframe (n - c)) z)

/-- Nothing is lost. -/
theorem belowTriple_injective (hc : c + 1 ≤ n) :
    Function.Injective (belowTriple (n := n) (c := c) (l := l)) := fun z z' h => by
  refine bulkTriple_injective hc ?_
  have hpush : ∀ v v' : ℕ → ℝ, push (bulkBody c) v = push (bulkBody c) v' →
      push (bulkCoord c) v = push (bulkCoord c) v' := fun v v' e => by
    refine congrArg (push (bulkCoord c)) (funext fun p => ?_)
    have := congrFun e (bulkBody c p)
    rwa [push_apply (bulkBody_injective c), push_apply (bulkBody_injective c)] at this
  exact Prod.ext (Prod.ext (Prod.ext
    (hpush _ _ (congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.1.1.1) h))
    (congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.1.1.2) h :)) (Prod.ext
    (hpush _ _ (congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.1.2.1) h))
    (congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.1.2.2) h :)))
    (congrArg Prod.snd h :)

variable (n c) in
/-- The strata of the bordism of the shorter datum of a framed bordism: the product with the
point, and nothing below. -/
def pointBelowGraphs (GW : Set (FrGraph (n - (c + 1)) n l)) :
    ∀ j : Fin (c + 1), Set (((pointShape n c).truncate c (Nat.le_succ c)).Graph j l) :=
  Fin.lastCases (linkProduct (bulkBody c) (linkCoord c c) c GW (pointEnd n c c)) fun _ => ∅

/-- The stratum of codimension `c`. -/
theorem pointBelowGraphs_last (GW : Set (FrGraph (n - (c + 1)) n l)) :
    pointBelowGraphs n c GW (Fin.last c) =
      linkProduct (bulkBody c) (linkCoord c c) c GW (pointEnd n c c) :=
  Fin.lastCases_last

/-- There is nothing below it. -/
theorem pointBelowGraphs_castSucc (GW : Set (FrGraph (n - (c + 1)) n l)) (j : Fin c) :
    pointBelowGraphs n c GW j.castSucc = ∅ :=
  Fin.lastCases_castSucc j

/-- The strata commute with changes of the parameter. -/
theorem pointBelowGraphs_preimage (f : Fin (l' + 1) → Fin (l + 1))
    (GW : Set (FrGraph (n - (c + 1)) n l)) (j : Fin (c + 1)) :
    pointBelowGraphs n c (GraphInf.map f ⁻¹' GW) j =
      GraphInf.map f ⁻¹' pointBelowGraphs n c GW j := by
  induction j using Fin.lastCases with
  | last =>
    rw [pointBelowGraphs_last, pointBelowGraphs_last]
    exact linkProduct_preimage f GW _
  | cast j => rw [pointBelowGraphs_castSucc, pointBelowGraphs_castSucc, Set.preimage_empty]

/-- The strata commute with cutting down in the times and the parameter. -/
theorem pointBelowGraphs_inter (B : Set ((Fin n → ℝ) × ExtSimplex l))
    (GW : Set (FrGraph (n - (c + 1)) n l)) (j : Fin (c + 1)) :
    pointBelowGraphs n c (GW ∩ {z | z.1.1.2 ∈ B}) j =
      pointBelowGraphs n c GW j ∩ {z | z.1.1.2 ∈ B} := by
  induction j using Fin.lastCases with
  | last =>
    rw [pointBelowGraphs_last, pointBelowGraphs_last]
    exact linkProduct_inter _ _ _ _ _ B
  | cast j => rw [pointBelowGraphs_castSucc, pointBelowGraphs_castSucc, Set.empty_inter]

/-- The strata commute with unions. -/
theorem pointBelowGraphs_iUnion {κ : Sort*} (GW : κ → Set (FrGraph (n - (c + 1)) n l))
    (j : Fin (c + 1)) :
    pointBelowGraphs n c (⋃ β, GW β) j = ⋃ β, pointBelowGraphs n c (GW β) j := by
  induction j using Fin.lastCases with
  | last =>
    simp only [pointBelowGraphs_last]
    exact linkProduct_iUnion _ _ _ _ GW
  | cast j => simp only [pointBelowGraphs_castSucc, Set.iUnion_empty]

/-- The strata of a moved framed bordism with free boundary are the moved strata with nothing in
codimension `c + 1`. -/
theorem pointGraphs_shift (G : Fin μ → Set (FrGraph (n - (c + 1)) n l)) :
    (fun j β => pointGraphs n c (GraphInf.shift 1 '' G β) j) =
      (pointShape n c).shiftGraphs fun j β => pointBelowGraphs n c (G β) j := by
  funext j β
  induction j using Fin.lastCases with
  | last =>
    simp only [pointGraphs_last, SingularityShape.shiftGraphs, Fin.lastCases_last]
    exact wallPart_shift _ _ _
  | cast j =>
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    induction j using Fin.lastCases with
    | last =>
      rw [pointGraphs_bulk, pointBelowGraphs_last]
      exact linkProduct_shift (bulkCoord_injective c) (bulkBody_injective c)
        (linkCoord_injective le_rfl) rfl (bulkCoord_succ c) (linkCoord_succ le_rfl) 1
    | cast j =>
      rw [pointGraphs_eq_empty _ (show ((j.castSucc.castSucc : Fin (c + 2)) : ℕ) < c from j.isLt),
        pointBelowGraphs_castSucc]
      exact (Set.image_empty _).symm

/-- **A framed bordism is a bordism of the shorter datum.** -/
theorem isTuple_pointBelowGraphs (hc : c + 1 ≤ n)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n - (c + 1) + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - (c + 1) + 1))))
      (n - (c + 1) + 1) n μ K l) :
    ((pointShape n c).truncate c (Nat.le_succ c)).IsTuple p.1.1
      fun j β => pointBelowGraphs n c (p.1.2 β) j := by
  have hN : n - (c + 1) + 1 = n - c := by omega
  refine ⟨fun j => ?_, ⟨fun j β z hz q hq => ?_, fun i j β => ?_⟩,
    fun i x => isLink_pointShape hc (i.castLE (Nat.le_succ c)) x, (Nat.le_succ c).trans hc⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [pointBelowGraphs_last, Fin.val_last]
      rw [Nat.sub_self]
      obtain ⟨⟨r, hσ⟩, hdisj⟩ := p.2
      choose σ hσI hσG using hσ
      obtain ⟨r', τ, hdisj', hτ⟩ := exists_pushed_doubles (h := 0) (bulkBody_injective c)
        (fun q hq => absurd hq (Nat.not_lt_zero q)) (fun β => (σ β).toPBordSimplex)
        (fun β β' hne => by
          refine Disjoint.of_image (f := Total.toInf) ?_
          rw [← (σ β).image_graphInf, ← (σ β').image_graphInf, hσG, hσG]
          exact hdisj hne)
        (fun β _ _ q hq => absurd hq (Nat.not_lt_zero _))
        fun β => (isFramedPart_zero (σ β)).relabel (pointLabel c c le_rfl) (reframeEquiv hN)
      choose τ' hτ'I hτ'M using fun β => exists_eq_dim hN (τ β)
      refine isStratum_of_doubles τ' (fun β β' hne => ?_) fun β =>
        ⟨(hτ'I β).trans ((hτ β).1.trans (hσI β)), fun _ _ q hq => absurd hq (Nat.not_lt_zero _),
          ?_⟩
      · show Disjoint (τ' β).M (τ' β').M
        rw [hτ'M, hτ'M]
        exact hdisj' hne
      · rw [linkProduct_pointEnd hc, ← hσG β]
        exact (hτ β).2.2.congr (hτ'M β)
    | cast j =>
      simp only [pointBelowGraphs_castSucc]
      exact isStratum_empty _
  · change z ∈ pointBelowGraphs n c (p.1.2 β) j at hz
    induction j using Fin.lastCases with
    | last =>
      rw [pointBelowGraphs_last, linkProduct_pointEnd hc] at hz
      obtain ⟨w, -, rfl⟩ := hz
      have hq' : q ∉ Set.range (bulkBody c) := by
        rw [range_bulkBody]
        exact hq
      exact ⟨push_apply_of_notMem hq' _, push_apply_of_notMem hq' _⟩
    | cast j =>
      rw [pointBelowGraphs_castSucc] at hz
      exact hz.elim
  · refine ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun z _ => iff_of_false ?_ ?_⟩
    · have hj : (j : ℕ) < c := lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) i.isLt
      show z ∉ pointBelowGraphs n c (p.1.2 β) (j.castLE (Nat.succ_le_succ i.isLt.le))
      rw [show pointBelowGraphs n c (p.1.2 β) (j.castLE (Nat.succ_le_succ i.isLt.le)) = _ from
        pointBelowGraphs_castSucc (p.1.2 β) ⟨j, hj⟩]
      exact Set.notMem_empty z
    · rintro ⟨zS, -, zE, hE, -⟩
      have hE' : zE ∈ pointEnd n c j := hE
      rw [pointEnd_eq_empty (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) i.isLt)] at hE'
      exact hE'

/-- A framed part with no reflected coordinate and one label is a framed family. -/
theorem exists_strSimplex_of_isFramedPart {r m : ℕ} (σ : PBordSimplex r (m + 1) n K l)
    {G : Set (FrGraph m n l)} (h : IsFramedPart σ 0 G) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) r (m + 1) n K l,
      τ.toPBordSimplex = σ ∧ τ.graphInf = G := by
  obtain ⟨Φ, hΦ, hlin, rfl⟩ := h
  let ψ : verticalBundle σ.M → orthantBundle σ.M 0 := fun q =>
    ⟨q.1, q.2, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  choose a e he using fun x : σ.M => hlin x.1 x.2 fun p hp => absurd hp (Nat.not_lt_zero _)
  have hψ : Continuous ψ := Continuous.subtype_mk continuous_subtype_val _
  have hval : ∀ q : verticalBundle σ.M, TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1)))
      PUnit.unit (e ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) = Φ (ψ q) := fun q =>
    (TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq rfl)).trans
      (he ⟨q.1.1, q.2.1⟩ (ψ q) rfl).symm
  refine ⟨StrSimplex.ofContinuous σ (fun _ => PUnit.unit) continuous_const (fun x => e x)
    ((hΦ.comp hψ).congr fun q => (hval q).symm), rfl, ?_⟩
  ext w
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨ψ q, Prod.ext rfl (hval q).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.1, q.2.1⟩, Prod.ext rfl (hval ⟨q.1, q.2.1⟩)⟩

/-- **Every bordism of the shorter datum is the strata of a framed bordism.** -/
theorem exists_eq_pointBelowGraphs (hc : c + 1 ≤ n) {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (c + 1), Fin μ → Set (((pointShape n c).truncate c (Nat.le_succ c)).Graph j l)}
    (hG : ((pointShape n c).truncate c (Nat.le_succ c)).IsTuple I G) :
    ∃ p : StableStrTuple (EuclideanSpace ℝ (Fin (n - (c + 1) + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - (c + 1) + 1))))
        (n - (c + 1) + 1) n μ K l,
      p.1.1 = I ∧ ∀ j β, pointBelowGraphs n c (p.1.2 β) j = G j β := by
  have hN : n - c = n - (c + 1) + 1 := by omega
  have hι := bulkBody_injective c
  obtain ⟨r, σ, hdisj, hσ⟩ := hG.1 (Fin.last c)
  have hh : c - ((Fin.last c : Fin (c + 1)) : ℕ) = 0 := Nat.sub_self c
  rw [hh] at hσ
  obtain ⟨e, he, hback⟩ := exists_back hι (le_bulkBody c) r
  obtain ⟨r', τ, hτd, hτ⟩ := exists_pushed_doubles (h := 0) he
    (fun q hq => absurd hq (Nat.not_lt_zero q)) σ hdisj (fun β => (hσ β).2.1)
    fun β => (hσ β).2.2
  choose τ' hτ'I hτ'M using fun β => exists_eq_dim (show _ = n - (c + 1) + 1 from hN) (τ β)
  choose s hs hsG using fun β => exists_strSimplex_of_isFramedPart (τ' β)
    (((hτ β).2.2.relabel PUnit.unit (reframeEquiv hN)).congr (hτ'M β))
  refine ⟨⟨(I, fun β => (s β).graphInf), ⟨r' + 1, fun β => ⟨s β, ?_, rfl⟩⟩, fun β β' hne => ?_⟩,
    rfl, fun j β => ?_⟩
  · exact (congrArg PBordSimplex.I (hs β)).trans ((hτ'I β).trans ((hτ β).1.trans (hσ β).1))
  · show Disjoint (GraphInf.support _ _ (s β).graphInf) (GraphInf.support _ _ (s β').graphInf)
    simp only [GraphInf.support, StrSimplex.image_graphInf]
    rw [Set.disjoint_image_iff Total.toInf_injective, hs β, hs β', hτ'M, hτ'M]
    exact hτd hne
  induction j using Fin.lastCases with
  | cast j =>
    rw [pointBelowGraphs_castSucc]
    exact (Set.eq_empty_of_forall_notMem fun z _ =>
      absurd (z.2.proj.ofTopology : PLift (c ≤ (j : ℕ))).down (not_le.2 j.isLt)).symm
  | last =>
    rw [pointBelowGraphs_last, linkProduct_pointEnd hc]
    show posTriple (push (bulkBody c)) '' (relabel (pointLabel c c le_rfl) (reframe (n - c)) ''
      (s β).graphInf) = G (Fin.last c) β
    rw [hsG β]
    simp only [Set.image_image]
    refine (Set.image_congr fun z hz => ?_).trans (Set.image_id' _)
    obtain ⟨Φ, -, -, hGΦ⟩ := (hσ β).2.2
    obtain ⟨q, hq⟩ : z ∈ Set.range _ := hGΦ ▸ hz
    have hsupp := hG.2.1 (Fin.last c) β z hz
    have key : ∀ v : ℕ → ℝ, (∀ i, r ≤ i → v i = 0) →
        (∀ i ∉ stratumCoords c c, v i = 0) → push (bulkBody c) (push e v) = v :=
      fun v hvr hvS => by
        rw [push_push hι he]
        refine push_eq_self (hι.comp he) fun i hi => ?_
        have hir : i < r := by
          by_contra h
          exact hi (hvr i (not_lt.1 h))
        obtain ⟨p, rfl⟩ : i ∈ Set.range (bulkBody c) := by
          rw [range_bulkBody]
          by_contra h
          exact hi (hvS i h)
        exact congrArg (bulkBody c) (hback p hir)
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
      (TotalSpace.ext (eq_pointLabel le_rfl _).symm (heq_of_eq ?_))
    · refine key _ (fun i hi => ?_) fun i hi => (hsupp i hi).1
      rw [← hq]
      exact dif_neg (not_lt.2 hi)
    · refine key _ (fun i hi => ?_) fun i hi => (hsupp i hi).2
      rw [← hq]
      exact dif_neg (not_lt.2 hi)
    · exact reframe_reframe hN.le z.2.snd

/-- The strata, from the framed bordisms to the bordisms of the shorter datum. -/
def pointBelowHom (hc : c + 1 ≤ n) :
    Functor.uncurry.obj (PBordFrGamma (n - (c + 1) + 1) n) ⟶
      Functor.uncurry.obj (pointDatum n c hc).below.bord where
  app U :=
    { app := fun L => ↾fun p =>
        ⟨(p.1.1, fun j β => pointBelowGraphs n c (p.1.2 β) j), isTuple_pointBelowGraphs hc p⟩
      naturality := fun L L' f => by
        ext p : 3
        refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
        exact pointBelowGraphs_preimage _ _ j }
  naturality U U' a := by
    ext L p : 4
    refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
    refine (pointBelowGraphs_inter _ _ j).trans (congrArg (· ∩ _) ?_)
    exact (pointBelowGraphs_iUnion _ j).trans
      (Set.iUnion_congr fun β' => pointBelowGraphs_iUnion _ j)

/-- The strata are an isomorphism. -/
theorem isIso_pointBelowHom (hc : c + 1 ≤ n) : IsIso (pointBelowHom hc) := by
  have : ∀ U, IsIso ((pointBelowHom hc).app U) := fun U => by
    have : ∀ L, IsIso (((pointBelowHom hc).app U).app L) := fun L => by
      refine (isIso_iff_bijective _).2 ⟨fun p p' h => ?_, fun t => ?_⟩
      · have hI : p.1.1 = p'.1.1 := congrArg (fun t => t.1.1) h
        have hG : p.1.2 = p'.1.2 := funext fun β => by
          have e := congrFun (congrFun (congrArg (fun t => t.1.2) h) (Fin.last c)) β
          change pointBelowGraphs n c (p.1.2 β) (Fin.last c) =
            pointBelowGraphs n c (p'.1.2 β) (Fin.last c) at e
          rw [pointBelowGraphs_last, pointBelowGraphs_last, linkProduct_pointEnd hc,
            linkProduct_pointEnd hc, Set.image_image, Set.image_image] at e
          exact Set.image_injective.2 (belowTriple_injective hc) e
        exact Subtype.ext (Prod.ext hI hG)
      · obtain ⟨p, hI, hp⟩ := exists_eq_pointBelowGraphs hc t.2
        exact ⟨p, Subtype.ext (Prod.ext hI (funext fun j => funext (hp j)))⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- **The square**: the inclusion of the framed bordisms among those with free boundary is the
inclusion of the shorter datum. -/
theorem toSource_pointBordHom (hc : c + 1 ≤ n) :
    toSource (n - (c + 1)) n ≫ pointBordHom hc =
      pointBelowHom hc ≫ Functor.uncurry.map (pointDatum n c hc).inclusion := by
  ext U L p
  exact Subtype.ext (Prod.ext rfl (pointGraphs_shift p.1.2))

end CobordismSingularities.Collar
