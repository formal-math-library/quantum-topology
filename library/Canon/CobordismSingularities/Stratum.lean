import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Mathlib.Topology.Order

/-!
# Framed bordisms with corners along coordinate hyperplanes

A stratum of a bordism with singularities, the cone neighbourhoods taken out, is a framed
manifold with corners, embedded in `ℝ^∞ × ℝ^n` in the part where the first `c` coordinates of
`ℝ^∞` are not negative, and meeting their hyperplanes in products with the half-lines.  Such a
manifold is the part in that orthant of its double: an embedded bordism in the sense of Calaque
and Scheimbauer that is symmetric under the reflections in the `c` hyperplanes.  The framing
lives on the part in the orthant alone, as it need not extend to the double.

## Main definitions

* `CobordismSingularities.StratumGraph n j L l`: the graphs of strata of codimension `j` with
  labels in `L`.
* `CobordismSingularities.IsFramedGraph σ c G`: `G` is the graph of a framing with labels of the
  part of `σ` in the orthant.
* `CobordismSingularities.IsStratum c I G`: the graphs `G β` are disjoint framed bordisms with
  corners along the first `c` hyperplanes.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

/-- The space of the graphs of a stratum of codimension `j` with labels in `L`: a point, a
vector, and a label with the image of the vector in `ℝ^(n-j)` under the framing. -/
abbrev StratumGraph (n j : ℕ) (L : Type) (l : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin (n - j)))
    (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) n l

/-- The vertical tangent vectors of a family at its points where the first `c` coordinates of
`ℝ^r` are not negative. -/
def cornerBundle {r n l : ℕ} (M : Set (Total r n l)) (c : ℕ) :
    Set (Total r n l × ((Fin r → ℝ) × (Fin n → ℝ))) :=
  {q | q ∈ verticalBundle M ∧ ∀ p : Fin r, (p : ℕ) < c → 0 ≤ q.1.1 p}

/-- The family is symmetric under the reflections in the hyperplanes of the first `c`
coordinates of `ℝ^r`. -/
def IsWallSymmetric {r n l : ℕ} (M : Set (Total r n l)) (c : ℕ) : Prop :=
  ∀ x ∈ M, ∀ p : Fin r, (p : ℕ) < c → (Function.update x.1 p (-(x.1 p)), x.2) ∈ M

variable {r n j c l l' m m' : ℕ} {L : Type} {K K' : Fin n → ℕ}

/-- `G` is the graph of a framing with labels in `L` of the part of the family `σ` in the orthant
of the first `c` coordinates: a continuous map on the vertical tangent vectors there which, at
every point, is a linear isomorphism onto `ℝ^(n-j)` with one label. -/
def IsFramedGraph (σ : PBordSimplex r (n - j) n K l) (c : ℕ) (G : Set (StratumGraph n j L l)) :
    Prop :=
  ∃ F : cornerBundle σ.M c → TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
      (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))),
    Continuous F ∧
    (∀ x ∈ σ.M, (∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) →
      ∃ (a : WithDiscreteTopology L) (e : verticalSpace σ.M x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - j))),
        ∀ q : cornerBundle σ.M c, ∀ hq : q.1.1 = x,
          F q = ⟨a, e ⟨q.1.2, hq ▸ q.2.1.2⟩⟩) ∧
    G = Set.range fun q : cornerBundle σ.M c =>
      ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q)

/-- The graphs `G β` are those of pairwise disjoint framed bordisms with corners, of dimension
`n - j`, with the intervals `I` and labels in `L`: each is the graph of a framing of the part in
the orthant of the first `c` coordinates of a bordism that is symmetric in those coordinates, the
double; the doubles are disjoint and lie in a common `ℝ^r`. -/
def IsStratum (c : ℕ) (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : Fin m → Set (StratumGraph n j L l)) : Prop :=
  ∃ (r : ℕ) (σ : Fin m → PBordSimplex r (n - j) n K l),
    Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
    ∀ β, (σ β).I = I ∧ IsWallSymmetric (σ β).M c ∧ IsFramedGraph (σ β) c (G β)

/-- The graph of a framing lies over the family. -/
theorem IsFramedGraph.exists_mem {σ : PBordSimplex r (n - j) n K l}
    {G : Set (StratumGraph n j L l)} (h : IsFramedGraph σ c G) {z : StratumGraph n j L l}
    (hz : z ∈ G) : ∃ x ∈ σ.M, z.1.1 = x.toInf := by
  obtain ⟨F, -, -, rfl⟩ := h
  obtain ⟨q, rfl⟩ := hz
  exact ⟨q.1.1, q.2.1.1, rfl⟩

/-- The graphs of a stratum lie over the box of its intervals. -/
theorem IsStratum.subset_box {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) (β : Fin m) :
    G β ⊆ {z | z.1.1.2 ∈ boxFamily I} := by
  obtain ⟨r, σ, -, hσ⟩ := h
  intro z hz
  obtain ⟨x, hx, hzx⟩ := (hσ β).2.2.exists_mem hz
  show z.1.1.2 ∈ boxFamily I
  rw [hzx, ← (hσ β).1]
  exact (σ β).subset_box x hx

/-- The preimages of the graphs of a stratum under a map of extended simplices form a stratum. -/
theorem IsStratum.spatial {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    IsStratum c (fun d => (I d).spatial f) fun β => GraphInf.map f ⁻¹' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  refine ⟨r, fun β => (σ β).spatial f, fun β β' hne => (hdisj hne).preimage _, fun β => ?_⟩
  obtain ⟨hI, hsym, F, hF, hlin, hG⟩ := hσ β
  refine ⟨?_, fun x hx p hp => hsym _ hx p hp, ?_⟩
  · show (fun d => ((σ β).I d).spatial f) = _
    rw [hI]
  let φ : cornerBundle ((σ β).spatial f).M c → cornerBundle (σ β).M c := fun q =>
    ⟨(Total.map f q.1.1, q.1.2), ⟨q.2.1.1,
      ((σ β).verticalSpace_spatial f q.1.1 q.2.1.1) ▸ q.2.1.2⟩, q.2.2⟩
  have hφ : Continuous φ := Continuous.subtype_mk
    (((Total.continuous_map f).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  refine ⟨F ∘ φ, hF.comp hφ, fun x hx hpos => ?_, ?_⟩
  · obtain ⟨a, e, he⟩ := hlin (Total.map f x) hx hpos
    refine ⟨a, (LinearEquiv.ofEq _ _ ((σ β).verticalSpace_spatial f x hx)).trans e,
      fun q hq => ?_⟩
    exact he (φ q) (congrArg (Total.map f) hq)
  · show GraphInf.map f ⁻¹' G β = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨q, hq⟩
      have h1 : q.1.1.toInf = TotalInf.map f z.1.1 := congrArg (fun y => y.1.1) hq
      have hx : Total.map f (q.1.1.1, z.1.1.2) = q.1.1 :=
        Prod.ext rfl (congrArg Prod.snd h1).symm
      have hxM : Total.map f (q.1.1.1, z.1.1.2) ∈ (σ β).M := hx.symm ▸ q.2.1.1
      have hv : q.1.2 ∈ verticalSpace ((σ β).spatial f).M (q.1.1.1, z.1.1.2) := by
        show q.1.2 ∈ verticalSpace (Total.map f ⁻¹' (σ β).M) _
        rw [(σ β).verticalSpace_spatial f _ hxM, hx]
        exact q.2.1.2
      refine ⟨⟨((q.1.1.1, z.1.1.2), q.1.2), ⟨hxM, hv⟩, q.2.2⟩, ?_⟩
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_
      · exact congrArg (fun y : TotalInf n l => y.1) h1
      · exact congrArg (fun y => y.1.2) hq
      · rw [← show F q = z.2 from congrArg Prod.snd hq]
        exact congrArg F (Subtype.ext (Prod.ext hx rfl))
    · rintro ⟨q, rfl⟩
      exact ⟨φ q, rfl⟩

/-- The parts of the graphs of a stratum over selected intervals form a stratum. -/
theorem IsStratum.reindex {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G)
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) :
    IsStratum c (fun d => (I d).reindex (g d)) fun β =>
      G β ∩ {z | z.1.1.2 ∈ boxFamily fun d => (I d).reindex (g d)} := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  refine ⟨r, fun β => (σ β).reindex g,
    fun β β' hne => (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left, fun β => ?_⟩
  obtain ⟨hI, hsym, F, hF, hlin, hG⟩ := hσ β
  refine ⟨?_, fun x hx p hp => ⟨hsym x hx.1 p hp, hx.2⟩, ?_⟩
  · show (fun d => ((σ β).I d).reindex (g d)) = _
    rw [hI]
  let φ : cornerBundle ((σ β).reindex g).M c → cornerBundle (σ β).M c := fun q =>
    ⟨q.1, ⟨q.2.1.1.1,
      (verticalSpace_inter_box (σ β).M _ q.2.1.1.2) ▸ q.2.1.2⟩, q.2.2⟩
  refine ⟨F ∘ φ, hF.comp (Continuous.subtype_mk continuous_subtype_val _),
    fun x hx hpos => ?_, ?_⟩
  · obtain ⟨a, e, he⟩ := hlin x hx.1 hpos
    exact ⟨a, (LinearEquiv.ofEq _ _ (verticalSpace_inter_box (σ β).M _ hx.2)).trans e,
      fun q hq => he (φ q) hq⟩
  · show G β ∩ _ = _
    rw [hG, ← hI]
    ext z
    constructor
    · rintro ⟨⟨q, rfl⟩, hbox⟩
      have hbox' : q.1.1.2 ∈ boxFamily fun d => ((σ β).I d).reindex (g d) := hbox
      exact ⟨⟨q.1, ⟨⟨q.2.1.1, hbox'⟩,
        (verticalSpace_inter_box (σ β).M _ hbox').symm ▸ q.2.1.2⟩, q.2.2⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨φ q, rfl⟩, q.2.1.1.2⟩

/-- The graph of a framing is that of a union when it is given on each of finitely many disjoint
families. -/
theorem IsFramedGraph.iUnion {ι : Type*} [Finite ι] {I : ∀ d : Fin n, IntSimplex (K d) l}
    (σ : ι → PBordSimplex r (n - j) n K l) (hI : ∀ β, (σ β).I = I)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (τ : PBordSimplex r (n - j) n K l) (hτ : τ.M = ⋃ β, (σ β).M)
    (G : ι → Set (StratumGraph n j L l)) (hG : ∀ β, IsFramedGraph (σ β) c (G β)) :
    IsFramedGraph τ c (⋃ β, G β) := by
  choose F hF hlin hGF using hG
  have hvert : ∀ β x, x ∈ (σ β).M → verticalSpace τ.M x = verticalSpace (σ β).M x :=
    fun β x hx => by
      rw [hτ]
      exact PBordSimplex.verticalSpace_iUnion I σ hI hdisj β x hx
  have hex : ∀ q : cornerBundle τ.M c, ∃ β, q.1.1 ∈ (σ β).M := fun q =>
    Set.mem_iUnion.1 (by rw [← hτ]; exact q.2.1.1)
  choose idx hidx using hex
  let T : cornerBundle τ.M c → _ := fun q =>
    F (idx q) ⟨q.1, ⟨hidx q, (hvert _ _ (hidx q)) ▸ q.2.1.2⟩, q.2.2⟩
  have hagree : ∀ β (q : cornerBundle τ.M c) (hq : q.1 ∈ cornerBundle (σ β).M c),
      T q = F β ⟨q.1, hq⟩ := by
    intro β q hq
    have key : ∀ γ (_ : γ = β) (hq' : q.1 ∈ cornerBundle (σ γ).M c),
        F γ ⟨q.1, hq'⟩ = F β ⟨q.1, hq⟩ := by
      rintro γ rfl hq'
      rfl
    refine key _ ?_ _
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (hidx q) hq.1.1
  refine ⟨T, ?_, fun x hx hpos => ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨W, hW, hxW, hWeq⟩ :=
      PBordSimplex.exists_isOpen_iUnion_inter I σ hI hdisj (idx q) q.1.1 (hidx q)
    let U : Set (cornerBundle τ.M c) := {q' | q'.1.1.toAmbient ∈ W}
    have hU : IsOpen U :=
      hW.preimage (Total.continuous_toAmbient.comp (continuous_fst.comp continuous_subtype_val))
    have hmem : ∀ q' ∈ U, q'.1 ∈ cornerBundle (σ (idx q)).M c := by
      intro q' hq'
      have hin : q'.1.1.toAmbient ∈ Total.toAmbient '' (σ (idx q)).M ∩ W := by
        rw [hWeq]
        exact ⟨⟨_, hτ ▸ q'.2.1.1, rfl⟩, hq'⟩
      obtain ⟨⟨y, hy, hyx⟩, -⟩ := hin
      have hM : q'.1.1 ∈ (σ (idx q)).M := Total.toAmbient_injective hyx ▸ hy
      exact ⟨⟨hM, hvert _ _ hM ▸ q'.2.1.2⟩, q'.2.2⟩
    have hon : ContinuousOn T U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.domRestrict T = fun q' : U => F (idx q) ⟨q'.1.1, hmem q'.1 q'.2⟩ :=
        funext fun q' => hagree _ q'.1 (hmem q'.1 q'.2)
      rw [heq]
      exact (hF (idx q)).comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    exact hon.continuousAt (hU.mem_nhds hxW)
  · have hx' : x ∈ ⋃ β, (σ β).M := hτ ▸ hx
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx'
    obtain ⟨a, e, he⟩ := hlin β x hβ hpos
    refine ⟨a, (LinearEquiv.ofEq _ _ (hvert β x hβ)).trans e, fun q hq => ?_⟩
    have hqβ : q.1.1 ∈ (σ β).M := hq ▸ hβ
    rw [hagree β q ⟨⟨hqβ, hvert β _ hqβ ▸ q.2.1.2⟩, q.2.2⟩]
    exact he ⟨q.1, ⟨hqβ, hvert β _ hqβ ▸ q.2.1.2⟩, q.2.2⟩ hq
  · ext z
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨β, hz⟩
      rw [hGF β] at hz
      obtain ⟨q, rfl⟩ := hz
      have hq : q.1 ∈ cornerBundle τ.M c :=
        ⟨⟨hτ ▸ Set.mem_iUnion.2 ⟨β, q.2.1.1⟩, (hvert β _ q.2.1.1).symm ▸ q.2.1.2⟩, q.2.2⟩
      exact ⟨⟨q.1, hq⟩, Prod.ext rfl (hagree β ⟨q.1, hq⟩ q.2)⟩
    · rintro ⟨q, rfl⟩
      refine ⟨idx q, ?_⟩
      rw [hGF (idx q)]
      exact ⟨⟨q.1, ⟨hidx q, (hvert _ _ (hidx q)) ▸ q.2.1.2⟩, q.2.2⟩, rfl⟩

/-- The unions of the graphs of a stratum over the fibres of a pointed map form a stratum. -/
theorem IsStratum.gamma {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G)
    (f : Fin (m + 1) → Fin (m' + 1)) :
    IsStratum c I fun b : Fin m' => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  have hex : ∀ b : Fin m', ∃ τ : PBordSimplex r (n - j) n K l, τ.I = I ∧
      τ.M = ⋃ β : {β : Fin m // f β.succ = b.succ}, (σ β.1).M := fun b =>
    PBordSimplex.exists_iUnion I (fun β : {β : Fin m // f β.succ = b.succ} => σ β.1)
      (fun β => (hσ β.1).1) fun β β' hne => hdisj fun h => hne (Subtype.ext h)
  choose τ hτI hτM using hex
  refine ⟨r, τ, fun b b' hne => ?_, fun b => ⟨hτI b, fun x hx p hp => ?_, ?_⟩⟩
  · change Disjoint (τ b).M (τ b').M
    rw [hτM, hτM]
    refine Set.disjoint_iUnion_left.2 fun β => Set.disjoint_iUnion_right.2 fun β' => ?_
    refine hdisj fun h => hne ?_
    exact Fin.succ_injective _ (β.2.symm.trans ((congrArg (fun e => f e.succ) h).trans β'.2))
  · rw [hτM] at hx ⊢
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨β, (hσ β.1).2.1 x hβ p hp⟩
  · have := IsFramedGraph.iUnion (fun β : {β : Fin m // f β.succ = b.succ} => σ β.1)
      (fun β => (hσ β.1).1) (fun β β' hne => hdisj fun h => hne (Subtype.ext h)) (τ b) (hτM b)
      (fun β => G β.1) fun β => (hσ β.1).2.2
    rwa [Set.iUnion_subtype] at this

end CobordismSingularities
