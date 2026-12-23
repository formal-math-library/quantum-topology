import Canon.Lemmas.CobordismSingularities.Test.Double
import Canon.Lemmas.CobordismSingularities.Test.PointCone
import Canon.Lemmas.Bordism.Higher.FramedVertex

/-!
# Forgetting the stratum of a point link

A bordism with singularities of length one, with one label in each codimension and the point as
link, becomes a framed bordism with free boundary when only its open stratum is kept and the
label forgotten: the open stratum is half of a symmetric double with an exact collar, so its
framing extends to the double, which crosses the hyperplane transversally. The result has an
exact collar and boundary on the even positions, and it determines the bordism, whose stratum of
codimension one is its wall.

## Main definitions

* `CobordismSingularities.Test.forgetTuple`: the tuple with free boundary of a tuple with
  singularities.
* `CobordismSingularities.Test.forgetStratum`: the natural map of `Γ`-objects.

## Main results

* `CobordismSingularities.Test.isCollared_forgetTuple`,
  `CobordismSingularities.Test.isWallSupported_forgetTuple`: where it lands.
* `CobordismSingularities.Test.forgetTuple_injective`: it is injective.
-/

open CategoryTheory Bundle HigherBord CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n m l l' m' : ℕ} {K K' : Fin (n + 1) → ℕ}

section Stratum

variable {r : ℕ} {L : Type} {G : Set (StratumGraph (n + 1) 0 L l)}

/-- The open stratum, its labels forgotten, is the graph of a framed half of its double. -/
theorem exists_halfFraming {σ : PBordSimplex (r + 1) (n + 1) (n + 1) K l}
    (h : IsFramedGraph (n := n + 1) (j := 0) σ 1 G) :
    ∃ F : halfBundle σ.M → EuclideanSpace ℝ (Fin (n + 1)),
      Continuous F ∧ IsLinearHalf F ∧ halfGraph F = unlabel '' G := by
  obtain ⟨F, hF, hlin, rfl⟩ := h
  have hfirst : ∀ (x : Total (r + 1) (n + 1) l), 0 ≤ x.1 0 →
      ∀ p : Fin (r + 1), (p : ℕ) < 1 → 0 ≤ x.1 p := fun x hx p hp => by
    obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
    exact hx
  let φ : halfBundle σ.M → cornerBundle σ.M 1 := fun q => ⟨q.1, q.2.1, hfirst _ q.2.2⟩
  let ψ : cornerBundle σ.M 1 → halfBundle σ.M := fun q => ⟨q.1, q.2.1, q.2.2 0 Nat.one_pos⟩
  refine ⟨fun q => (F (φ q)).2,
    (continuous_snd.comp (Bundle.Trivial.isInducing_toProd _ _).continuous).comp
      (hF.comp (Continuous.subtype_mk continuous_subtype_val _)), fun x hx h0 => ?_, ?_⟩
  · obtain ⟨a, e, he⟩ := hlin x hx (hfirst x h0)
    refine ⟨e, fun q hq => ?_⟩
    show (F (φ q)).2 = _
    rw [he (φ q) hq]
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨φ q, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨ψ q, rfl⟩

/-- With no position at all there is no inward framed bordism with a point on the hyperplane, so
the open stratum is empty. -/
theorem eq_empty_of_isInwardFramed {σ : PBordSimplex 0 (n + 1) (n + 1) K l}
    (h : IsFramedGraph (n := n + 1) (j := 0) σ 1 G)
    (hin : GraphInf.IsInwardFramed (unlabel '' G)) : G = ∅ := by
  obtain ⟨F, -, hlin, rfl⟩ := h
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨a, e, he⟩ := hlin q.1.1 q.2.1.1 fun p => p.elim0
  let u := e.symm (EuclideanSpace.single (Fin.last n) 1)
  let q' : cornerBundle σ.M 1 := ⟨(q.1.1, u.1), ⟨q.2.1.1, u.2⟩, fun p => p.elim0⟩
  have hs := hin _ ⟨_, ⟨q', rfl⟩, rfl⟩ (by simp [unlabel, Total.toInf, extendZero])
  have hv : (F q').2 = EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
    rw [he q' rfl]
    exact e.apply_symm_apply _
  simp [unlabel, GraphInf.lastCoord, extendZero, hv] at hs

end Stratum

variable {X : SingularityShape (n + 1) 1} (hX : IsPointLink X) [Unique (X.Label 0)]
  [Unique (X.Label (0 : Fin 1).succ)] {I : ∀ d : Fin (n + 1), IntSimplex (K d) l}
  {G : ∀ j : Fin 2, Fin m → Set (X.Graph j l)}

include hX in
/-- The open stratum of a tuple with singularities is inward framed and exactly collared, with
boundary on the even positions, and the stratum of codimension one is its wall. -/
theorem bulk_spec (hG : X.IsTuple I G) (β : Fin m) :
    GraphInf.IsInwardFramed (unlabel '' G 0 β) ∧ IsCollared I (unlabel '' G 0 β) ∧
      IsWallSupported (unlabel '' G 0 β) ∧
        G (0 : Fin 1).succ β = wallStratum _ (unlabel '' G 0 β) := by
  obtain ⟨ε, hε, hpos, hcone⟩ := hG.2.2 0 0 β
  have hsupp := hG.2.1 (0 : Fin 1).succ β
  have hbox₀ : ∀ z ∈ G 0 β, z.1.1.2 ∈ boxFamily I := fun z hz => (hG.1 0).subset_box β hz
  have hbox₁ : ∀ w ∈ G (0 : Fin 1).succ β, w.1.1.2 ∈ boxFamily I := fun w hw =>
    (hG.1 (0 : Fin 1).succ).subset_box β hw
  exact ⟨isInwardFramed_bulk hX hsupp hpos hbox₀ hcone,
    isCollared_bulk hX hsupp hpos hbox₁ hbox₀ hcone hε,
    isWallSupported_bulk hX hsupp hpos hbox₁ hbox₀ hcone,
    eq_wallStratum_of_cone hX hsupp hpos hbox₁ hbox₀ hcone⟩

include hX in
/-- The open strata of a tuple with singularities are the parts over the half-space of a tuple
of framed bordisms that cross the hyperplane transversally. -/
theorem exists_bulk_tuple (hG : X.IsTuple I G) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) m K l,
      q.1.1 = I ∧ (∀ β, GraphInf.IsTransverse I (q.1.2 β)) ∧
        ∀ β, unlabel '' G 0 β = q.1.2 β ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) l := by
  obtain ⟨r, σ, hdisj, hσ⟩ := hG.1 0
  cases r with
  | zero =>
    refine ⟨⟨(I, fun _ => ∅), ⟨0, fun _ => StrSimplex.exists_graphInf_eq_empty _ _ 0 (n + 1) I⟩,
      fun β β' _ => by simp [Function.onFun, GraphInf.support]⟩, rfl,
      fun β => GraphInf.isTransverse_of_disjoint_wall I (Set.empty_disjoint _), fun β => ?_⟩
    rw [eq_empty_of_isInwardFramed (hσ β).2.2 (bulk_spec hX hG β).1]
    simp
  | succ r =>
    have hsym : ∀ β, ∀ x ∈ (σ β).M, reflPoint x ∈ (σ β).M := fun β x hx =>
      (hσ β).2.1 x hx 0 Nat.one_pos
    choose F hF hlin hFG using fun β => exists_halfFraming (hσ β).2.2
    choose τ hτ hhalf htr _hin using fun β => exists_strSimplex_reflect (σ β) (hsym β) (F β)
      (hF β) (hlin β) (wall_of_isCollared (hlin β)
        (show IsCollared (σ β).I (halfGraph (F β)) by
          rw [hFG β, (hσ β).1]
          exact (bulk_spec hX hG β).2.1))
    refine ⟨⟨(I, fun β => (τ β).graphInf), ⟨r + 1, fun β => ⟨τ β, ?_, rfl⟩⟩, fun β β' hne => ?_⟩,
      rfl, fun β => ?_, fun β => ((hhalf β).trans (hFG β)).symm⟩
    · exact (congrArg PBordSimplex.I (hτ β)).trans (hσ β).1
    · show Disjoint (GraphInf.support _ _ (τ β).graphInf) (GraphInf.support _ _ (τ β').graphInf)
      simp only [GraphInf.support, StrSimplex.image_graphInf]
      rw [Set.disjoint_image_iff Total.toInf_injective, hτ β, hτ β']
      exact hdisj hne
    · exact (hσ β).1 ▸ htr β

/-- The framed bordisms with free boundary of a tuple with singularities: the open strata with
the labels forgotten. -/
def forgetTuple (p : X.Tuple m K l) : StableFrBdryTuple n (n + 1) m K l :=
  ⟨⟨(p.1.1, fun β => unlabel '' p.1.2 0 β), exists_bulk_tuple hX p.2⟩,
    fun β => (bulk_spec hX p.2 β).1⟩

/-- The forgotten tuple has exact collars. -/
theorem isCollared_forgetTuple (p : X.Tuple m K l) (β : Fin m) :
    IsCollared (forgetTuple hX p).1.1.1 ((forgetTuple hX p).1.1.2 β) :=
  (bulk_spec hX p.2 β).2.1

/-- The boundary of the forgotten tuple is supported on the even positions. -/
theorem isWallSupported_forgetTuple (p : X.Tuple m K l) (β : Fin m) :
    IsWallSupported ((forgetTuple hX p).1.1.2 β) :=
  (bulk_spec hX p.2 β).2.2.1

/-- The forgotten tuple determines the tuple. -/
theorem forgetTuple_injective :
    Function.Injective (forgetTuple hX (m := m) (K := K) (l := l)) := by
  intro p p' h
  have hI : p.1.1 = p'.1.1 := congrArg (fun q => q.1.1.1) h
  have h0 : ∀ β, unlabel '' p.1.2 0 β = unlabel '' p'.1.2 0 β := fun β =>
    congrFun (congrArg (fun q => q.1.1.2) h) β
  have hinj : Function.Injective (unlabel (n := n) (l := l) (L := X.Label 0)) := fun z z' hz =>
    Prod.ext (congrArg (fun y : FrGraph n (n + 1) l => y.1) hz) (TotalSpace.ext
      (Subsingleton.elim _ _) (heq_of_eq (congrArg frameCoord hz)))
  refine Subtype.ext (Prod.ext hI (funext fun j => funext fun β => ?_))
  refine Fin.cases ?_ (fun i => ?_) j
  · exact Set.image_injective.2 hinj (h0 β)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [(bulk_spec hX p.2 β).2.2.2, (bulk_spec hX p'.2 β).2.2.2, h0 β]

/-- Forgetting commutes with the spatial structure maps. -/
theorem forgetTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    forgetTuple hX (p.spatial f) = (forgetTuple hX p).spatial f := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨GraphInf.map f w, hw, rfl⟩
  · rintro ⟨w, hw, e⟩
    refine ⟨(z.1, w.2), ?_, Prod.ext rfl (congrArg Prod.snd e :)⟩
    have e1 : w.1 = (GraphInf.map f z).1 := congrArg Prod.fst e
    show GraphInf.map f (z.1, w.2) ∈ p.1.2 0 β
    rwa [show GraphInf.map f (z.1, w.2) = w from Prod.ext e1.symm rfl]

/-- Forgetting commutes with the simplicial structure maps. -/
theorem forgetTuple_reindex (g : ∀ d : Fin (n + 1), Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.Tuple m K l) : forgetTuple hX (p.reindex g) = (forgetTuple hX p).reindex g :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β =>
    Set.image_inter_preimage unlabel (p.1.2 0 β)
      {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g d)})))

/-- Forgetting commutes with pointed maps. -/
theorem forgetTuple_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) :
    forgetTuple hX (p.gamma f) = (forgetTuple hX p).gamma f :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ => Set.image_iUnion₂ _ _)))

/-- **Forgetting the stratum**: the natural map from the bordisms with singularities of a point
link to the framed bordisms with free boundary. -/
def forgetStratum : X.bord ⟶ PBordFrBdryGamma n (n + 1) where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom (forgetTuple hX)
          naturality := fun _ _ f => by
            ext p : 3
            exact forgetTuple_spatial hX f.unop.toOrderHom p }
      naturality := fun _ _ g => by
        ext L p : 4
        exact forgetTuple_reindex hX (fun d => (g.unop d).toOrderHom) p }
  naturality _ _ f := by
    ext K L p : 6
    exact forgetTuple_gamma hX f.hom.toFun p

end CobordismSingularities.Test
