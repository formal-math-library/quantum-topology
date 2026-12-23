import Canon.CobordismSingularities.Stratum

/-!
# Bordisms with corners and a structure in a vector bundle

The strata of a bordism with structured singularities: as framed strata
(`Canon.CobordismSingularities.Stratum`), with a map of the vertical tangent bundle to a bundle
`E` of rank `n - j` over any space in place of a framing with labels.

## Main definitions

* `CobordismSingularities.IsBundleGraph σ c G`: `G` is the graph of a structure in `E` on the
  part of `σ` in the orthant.
* `CobordismSingularities.IsBundleStratum c I G`: the graphs `G β` are disjoint bordisms with
  corners along the first `c` hyperplanes and structures in `E`.

## Main results

* `CobordismSingularities.IsBundleStratum.spatial`, `.reindex`, `.gamma`: strata are kept by the
  structure maps of bordisms.
* `CobordismSingularities.isBundleStratum_iff`: for labels with the discrete topology and the
  trivial bundle these are the framed strata.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

variable {r n j c l l' m m' : ℕ} {K K' : Fin n → ℕ} {B : Type} {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]

/-- `G` is the graph of a structure in `E` of the part of the family `σ` in the orthant of the
first `c` coordinates: a continuous map on the vertical tangent vectors there to the total space
of `E` which, at every point, is a linear isomorphism onto one fibre. -/
def IsBundleGraph (σ : PBordSimplex r (n - j) n K l) (c : ℕ)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) : Prop :=
  ∃ F : cornerBundle σ.M c → TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E,
    Continuous F ∧
    (∀ x ∈ σ.M, (∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) →
      ∃ (a : B) (e : verticalSpace σ.M x ≃ₗ[ℝ] E a),
        ∀ q : cornerBundle σ.M c, ∀ hq : q.1.1 = x,
          F q = ⟨a, e ⟨q.1.2, hq ▸ q.2.1.2⟩⟩) ∧
    G = Set.range fun q : cornerBundle σ.M c =>
      ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q)

/-- The graphs `G β` are those of pairwise disjoint bordisms with corners and a structure in `E`,
of dimension `n - j`, with the intervals `I`: each is the graph of a structure on the part in the
orthant of the first `c` coordinates of a bordism that is symmetric in those coordinates, the
double; the doubles are disjoint and lie in a common `ℝ^r`. -/
def IsBundleStratum (c : ℕ) (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) : Prop :=
  ∃ (r : ℕ) (σ : Fin m → PBordSimplex r (n - j) n K l),
    Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
    ∀ β, (σ β).I = I ∧ IsWallSymmetric (σ β).M c ∧ IsBundleGraph (σ β) c (G β)

/-- The graph of a structure lies over the family. -/
theorem IsBundleGraph.exists_mem {σ : PBordSimplex r (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (h : IsBundleGraph σ c G) {z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l}
    (hz : z ∈ G) : ∃ x ∈ σ.M, z.1.1 = x.toInf := by
  obtain ⟨F, -, -, rfl⟩ := h
  obtain ⟨q, rfl⟩ := hz
  exact ⟨q.1.1, q.2.1.1, rfl⟩

/-- The graphs of a stratum lie over the box of its intervals. -/
theorem IsBundleStratum.subset_box {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (h : IsBundleStratum c I G) (β : Fin m) :
    G β ⊆ {z | z.1.1.2 ∈ boxFamily I} := by
  obtain ⟨r, σ, -, hσ⟩ := h
  intro z hz
  obtain ⟨x, hx, hzx⟩ := (hσ β).2.2.exists_mem hz
  show z.1.1.2 ∈ boxFamily I
  rw [hzx, ← (hσ β).1]
  exact (σ β).subset_box x hx

/-- The preimages of the graphs of a stratum under a map of extended simplices form a stratum. -/
theorem IsBundleStratum.spatial {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (h : IsBundleStratum c I G)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    IsBundleStratum c (fun d => (I d).spatial f) fun β => GraphInf.map f ⁻¹' G β := by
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
theorem IsBundleStratum.reindex {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (h : IsBundleStratum c I G)
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) :
    IsBundleStratum c (fun d => (I d).reindex (g d)) fun β =>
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

/-- The graph of a structure is that of a union when it is given on each of finitely many disjoint
families. -/
theorem IsBundleGraph.iUnion {ι : Type*} [Finite ι] {I : ∀ d : Fin n, IntSimplex (K d) l}
    (σ : ι → PBordSimplex r (n - j) n K l) (hI : ∀ β, (σ β).I = I)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (τ : PBordSimplex r (n - j) n K l) (hτ : τ.M = ⋃ β, (σ β).M)
    (G : ι → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) (hG : ∀ β, IsBundleGraph (σ β) c (G β)) :
    IsBundleGraph τ c (⋃ β, G β) := by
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
theorem IsBundleStratum.gamma {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (h : IsBundleStratum c I G)
    (f : Fin (m + 1) → Fin (m' + 1)) :
    IsBundleStratum c I fun b : Fin m' => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), G β := by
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
  · have := IsBundleGraph.iUnion (fun β : {β : Fin m // f β.succ = b.succ} => σ β.1)
      (fun β => (hσ β.1).1) (fun β β' hne => hdisj fun h => hne (Subtype.ext h)) (τ b) (hτM b)
      (fun β => G β.1) fun β => (hσ β.1).2.2
    rwa [Set.iUnion_subtype] at this

/-- For the trivial bundle over labels with the discrete topology the strata with structure are
the framed strata. -/
theorem isBundleStratum_iff {L : Type} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} : IsBundleStratum c I G ↔ IsStratum c I G :=
  Iff.rfl

end CobordismSingularities
