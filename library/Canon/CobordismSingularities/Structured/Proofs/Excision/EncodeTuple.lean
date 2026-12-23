import Canon.CobordismSingularities.Proofs.Excision.EncodeTuple
import Canon.CobordismSingularities.Structured.Proofs.Excision.BundleFrames
import Canon.CobordismSingularities.Structured.Proofs.Excision.Config

/-!
# The strata of a structured bordism as one tuple of manifolds with values

The doubles of the strata times their stand-ins form a tuple of manifolds as in the framed case.
At the folded point of each of its points the graphs give, up to the orthogonal group, one frame
with its preimages, and the identifications of the walls read through these give the offsets.

## Main definitions

* `CobordismSingularities.Structured.Excision.tupleWalls W j q v`: the walls over a point.
* `CobordismSingularities.Structured.Excision.IsEncodedValue G W x v`: the value at a point.
* `CobordismSingularities.Structured.Excision.encodeTuple hk p`: the tuple of manifolds.
* `CobordismSingularities.Structured.Excision.encodeValue hk p`: the values on it.

## Main results

* `CobordismSingularities.Structured.Excision.IsEncodedValue.unique`: a point has one value.
* `CobordismSingularities.Structured.Excision.continuous_of_isEncodedValue`: the values are
  continuous.
-/

open Bundle Set HigherBord Canon Canon.Bordism
open CobordismSingularities.Excision (fold coordPart IsStandIn encSet mem_encSet encSet_inter
  encSet_iUnion encSet_preimage_map isPBordTuple_encSet_of_doubles foldPoint toInf_foldPoint
  graphPoints)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l l' m m' : ℕ} {K K' : Fin n → ℕ} {X : StructuredShape n k}

/-- Two frames at one point differ by a rotation. -/
theorem exists_smul_eq_frame {r : ℕ} {B : Type} {E : B → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] {α α' : OrthonormalFrameB r E} (h : α.proj = α'.proj) :
    ∃ g : Matrix.orthogonalGroup (Fin r) ℝ, g • α = α' := by
  obtain ⟨a, b⟩ := α
  obtain ⟨a', b'⟩ := α'
  obtain rfl : a = a' := h
  exact ⟨Bundle.frameMatrix b b',
    congrArg (OrthonormalFrameB.mk a) (Bundle.rotateBasis_frameMatrix b b')⟩

/-! ### The tuple of manifolds -/

/-- The tuple of manifolds of a tuple of bordisms with structured singularities. -/
def encodeTuple (hk : k ≤ n) (p : X.Tuple m K l) : StablePBordTuple n n m K l :=
  ⟨(p.intervals, fun β ↦ encSet fun j ↦ p.strata j β),
    isPBordTuple_encSet_of_doubles hk fun j ↦
      let ⟨r, σ, _, hσ⟩ := p.2.1 j
      ⟨r, σ, fun β ↦ ⟨(hσ β).1, toInf_image_eq_foldPre (hσ β).2.1 (hσ β).2.2⟩,
        disjoint_graphPoints (p.2.1 j)⟩⟩

/-- The tuple of manifolds follows the change of parameters. -/
theorem encodeTuple_spatial (hk : k ≤ n) (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    encodeTuple hk (p.spatial f) = (encodeTuple hk p).spatial f :=
  Subtype.ext (Prod.ext rfl (funext fun β ↦ encSet_preimage_map (fun j ↦ p.strata j β) f))

/-- The tuple of manifolds follows the selection of intervals. -/
theorem encodeTuple_reindex (hk : k ≤ n) (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.Tuple m K l) : encodeTuple hk (p.reindex g) = (encodeTuple hk p).reindex g :=
  Subtype.ext (Prod.ext rfl (funext fun β ↦ encSet_inter (fun j ↦ p.strata j β) _))

/-- The tuple of manifolds follows the unions along maps of pointed sets. -/
theorem encodeTuple_gamma (hk : k ≤ n) (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) :
    encodeTuple hk (p.gamma f) = (encodeTuple hk p).gamma f :=
  Subtype.ext (Prod.ext rfl (funext fun b ↦
    (encSet_iUnion (fun β ↦ f β.succ = b.succ) fun j β ↦ p.strata j β :)))

/-! ### The values -/

/-- The walls over the point `q` of the stratum `j` with preimages `v` of a frame: for a positive
codimension the identifications of its walls read through `v`. -/
def tupleWalls (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Set (WallGraph n l)) (j : Fin (k + 1))
    (q : TotalInf n l) (v : Fin n → Canon.Bordism.Ambient n) : Walls n :=
  fun j' ↦ {w | ∃ (i : Fin k) (jj : Fin ((i : ℕ) + 1)), i.succ = j ∧ (jj : ℕ) = j' ∧
    w ∈ readWalls (j : ℕ) v q.1 {x | (((q, x.1.1), x.1.2), x.2) ∈ W i jj}}

/-- The walls read through rotated preimages are the rotated walls. -/
theorem tupleWalls_padSMul (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Set (WallGraph n l))
    (j : Fin (k + 1)) (q : TotalInf n l) (g : Matrix.orthogonalGroup (Fin (n - (j : ℕ))) ℝ)
    (v : Fin n → Canon.Bordism.Ambient n) :
    tupleWalls W j q (padSMul g v) = rotWalls g (tupleWalls W j q v) := by
  funext j'
  ext w
  exact exists_congr fun i ↦ exists_congr fun jj ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ readWalls_padSMul g v q.1 _ w

/-- Over a point of a part the walls of all parts are those of the part. -/
theorem tupleWalls_iUnion_eq (p : X.Tuple m K l) {j : Fin (k + 1)} {β : Fin m} {z : X.Graph j l}
    (hz : z ∈ p.strata j β) (v : Fin n → Canon.Bordism.Ambient n) :
    tupleWalls (fun i jj ↦ ⋃ γ, p.walls i jj γ) j z.1.1 v =
      tupleWalls (fun i jj ↦ p.walls i jj β) j z.1.1 v := by
  funext j'
  ext w
  refine exists_congr fun i ↦ exists_congr fun jj ↦ and_congr_right fun hij ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_ofPred_eq, mem_iUnion]
  subst hij
  exact ⟨fun ⟨γ, hγ⟩ ↦ p.eq_of_mem_walls hz hγ rfl ▸ hγ, fun h ↦ ⟨β, h⟩⟩

/-- The value at a point over strata with the graphs `G` and walls `W`: at the folded point a
frame of the bundle of the stratum of its stand-in, the preimages and the walls read through
them. -/
def IsEncodedValue (G : ∀ j : Fin (k + 1), Set (X.Graph j l))
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Set (WallGraph n l)) (x : TotalInf n l)
    (v : ConfigValue (ofShape X)) : Prop :=
  ∃ (j : Fin (k + 1)) (α : OrthonormalFrameB (n - (j : ℕ)) (X.bundle j).Fiber)
    (u : Fin n → Canon.Bordism.Ambient n),
    IsStandIn n j x.1 ∧ IsVecAt (G j) (fold (k - j) (coordPart n x.1), x.2) α u ∧
    v = mkValue (X := ofShape X) j
      ⟨α, u, tupleWalls W j (fold (k - j) (coordPart n x.1), x.2) u⟩

/-- A value for graphs over one point is one for graphs over another with the same coordinates
which contain the same vectors there and have the same walls over it. -/
theorem IsEncodedValue.congr {G' : ∀ j : Fin (k + 1), Set (X.Graph j l')}
    {W' : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Set (WallGraph n l')}
    {G : ∀ j : Fin (k + 1), Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Set (WallGraph n l)} {x' : TotalInf n l'}
    {x : TotalInf n l} {v : ConfigValue (ofShape X)} (h : IsEncodedValue G' W' x' v)
    (hy : x'.1 = x.1)
    (hG : ∀ (j : Fin (k + 1)) (u : ℕ → ℝ) (e : Canon.Bordism.Ambient n)
      (b : (X.bundle j).Total),
      ((((u, x'.2) : TotalInf n l'), e), b) ∈ G' j → ((((u, x.2) : TotalInf n l), e), b) ∈ G j)
    (hW : ∀ (i : Fin k) (jj : Fin ((i : ℕ) + 1)) (u : ℕ → ℝ),
      (∃ z ∈ G' i.succ, z.1.1 = (u, x'.2)) → ∀ e y y',
        (((((u, x'.2) : TotalInf n l'), e), y), y') ∈ W' i jj ↔
          (((((u, x.2) : TotalInf n l), e), y), y') ∈ W i jj) :
    IsEncodedValue G W x v := by
  obtain ⟨j, α, u, hst, ⟨⟨z, hz, hzq, hzp⟩, hd⟩, rfl⟩ := h
  rw [hy] at hst hzq hd
  refine ⟨j, α, u, hst, ⟨⟨(((fold (k - j) (coordPart n x.1), x.2), z.1.2), z.2), hG j _ _ _ ?_,
    rfl, hzp⟩, fun d ↦ ?_⟩, congrArg (mkValue j) (Rep.ext rfl rfl ?_)⟩
  · rw [← hzq]
    exact hz
  · have hd' := hd d
    split_ifs with hdn
    · rw [dif_pos hdn] at hd'
      exact hG j _ _ _ hd'
    · rwa [dif_neg hdn] at hd'
  · funext j'
    ext w
    rw [hy]
    refine exists_congr fun i ↦ exists_congr fun jj ↦ and_congr_right fun hij ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    subst hij
    exact hW i jj _ ⟨z, hz, hzq⟩ _ _ _

/-- A point over the strata has a value. -/
theorem exists_isEncodedValue {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Set (WallGraph n l))
    (h : ∀ j : Fin (k + 1), IsBundleStratum (k - (j : ℕ)) I (G j)) {x : TotalInf n l} {β : Fin m}
    (hx : x ∈ encSet fun j ↦ G j β) : ∃ v, IsEncodedValue (fun j ↦ ⋃ β, G j β) W x v := by
  obtain ⟨j, hj, z, hz, hzx⟩ := mem_encSet.1 hx
  obtain ⟨r, τ, -, -, hG⟩ := exists_bundleDouble (h j)
  obtain ⟨b⟩ := OrthonormalFrameB.nonempty_orthonormalBasis (n := n - (j : ℕ))
    (E := (X.bundle j).Fiber) z.2.proj
  obtain ⟨u, hu⟩ := exists_isVecAt hG (mem_iUnion.2 ⟨β, hz⟩) ⟨z.2.proj, b⟩ rfl
  rw [hzx] at hu
  exact ⟨_, j, _, u, hj, hu, rfl⟩

/-- A point has one value. -/
theorem IsEncodedValue.unique {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Set (WallGraph n l)}
    (hS : ∀ j : Fin (k + 1), IsBundleStratum (k - (j : ℕ)) I (G j)) {x : TotalInf n l}
    {v v' : ConfigValue (ofShape X)} (h : IsEncodedValue (fun j ↦ ⋃ β, G j β) W x v)
    (h' : IsEncodedValue (fun j ↦ ⋃ β, G j β) W x v') : v = v' := by
  obtain ⟨j, α, u, hst, hu, rfl⟩ := h
  obtain ⟨j', α', u', hst', hu', rfl⟩ := h'
  obtain rfl := hst.fin_eq hst'
  obtain ⟨r, τ, -, -, hG⟩ := exists_bundleDouble (hS j)
  obtain ⟨z, hz, hzq, hzp⟩ := hu'.1
  obtain ⟨w, hw, -⟩ := (hu.mem_iff hG z.1.2 z.2).1 (by rw [← hzq]; exact hz)
  have hproj : α'.proj = α.proj := by rw [← hzp, hw]
  obtain ⟨g, rfl⟩ := exists_smul_eq_frame hproj
  obtain rfl : u = padSMul g u' := hu.unique hG (hu'.smul hG g)
  exact mkValue_eq_iff.2 ⟨g, Rep.ext rfl rfl (tupleWalls_padSMul W j _ g u').symm⟩

/-- **The values are continuous.** -/
theorem continuous_of_isEncodedValue {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Set (WallGraph n l)}
    (h : ∀ j : Fin (k + 1), IsBundleStratum (k - (j : ℕ)) I (G j))
    {T : Set (Canon.Bordism.Ambient n × ExtSimplex l)} {w : T → ConfigValue (ofShape X)}
    (hw : ∀ q : T, IsEncodedValue (fun j ↦ ⋃ β, G j β) W (q.1.1.1, q.1.1.2, q.1.2) (w q)) :
    Continuous w := by
  refine (locallyFinite_of_finite fun j : Fin (k + 1) ↦
    {q : T | q.1.1.1 0 = ((j : ℕ) : ℝ)}).continuous
    (iUnion_eq_univ_iff.2 fun q ↦ ?_) (fun j ↦ isClosed_eq ((continuous_apply 0).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))) continuous_const)
    fun j ↦ continuousOn_iff_continuous_domRestrict.2 ?_
  · obtain ⟨j, -, -, hst, -⟩ := hw q
    exact ⟨j, hst.tag⟩
  obtain ⟨r, τ, -, hsym, hG⟩ := exists_bundleDouble (h j)
  obtain ⟨a, hac, ha⟩ := exists_label hsym hG
  let ξ₀ : T → Total r n l := fun q ↦ (fun i : Fin r ↦ q.1.1.1 (n + 2 + i), q.1.1.2, q.1.2)
  have hξ : ∀ q : {q : T | q.1.1.1 0 = ((j : ℕ) : ℝ)}, IsStandIn n j q.1.1.1.1 ∧ ξ₀ q.1 ∈ τ.M ∧
      (ξ₀ q.1).toInf = (coordPart n q.1.1.1.1, q.1.1.1.2, q.1.1.2) := by
    intro q
    obtain ⟨j', -, -, hst, ⟨⟨z, hz, hzq, -⟩, -⟩, -⟩ := hw q.1
    obtain rfl : j' = j := Fin.ext (Nat.cast_injective (hst.tag.symm.trans q.2))
    obtain ⟨y, hy, hyx⟩ : (coordPart n q.1.1.1.1, q.1.1.1.2, q.1.1.2) ∈ Total.toInf '' τ.M := by
      rw [toInf_image_eq_foldPre hsym hG]
      exact ⟨z, hz, hzq⟩
    have e : ξ₀ q.1 = y := Prod.ext (funext fun i ↦
      ((congrFun (congrArg Prod.fst hyx) (i : ℕ)).symm.trans (dif_pos i.2) :))
        ((congrArg Prod.snd hyx).symm :)
    exact ⟨hst, e ▸ hy, e ▸ hyx⟩
  let ξ : {q : T | q.1.1.1 0 = ((j : ℕ) : ℝ)} → τ.M := fun q ↦ ⟨ξ₀ q.1, (hξ q).2.1⟩
  have hξc : Continuous ξ := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_pi fun i : Fin r ↦ (continuous_apply (n + 2 + (i : ℕ))).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val))).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  obtain ⟨U, hU, hq₀U, S, hS⟩ := OrthonormalFrameB.exists_continuousOn_frames
    (n := n - (j : ℕ)) (E := (X.bundle j).Fiber) (a (ξ q₀))
  have hopen : IsOpen ((a ∘ ξ) ⁻¹' U) := hU.preimage (hac.comp hξc)
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hopen.mem_nhds hq₀U)
  let α : ((a ∘ ξ) ⁻¹' U) → OrthonormalFrameB (n - (j : ℕ)) (X.bundle j).Fiber :=
    fun q ↦ ⟨a (ξ q.1), S (a (ξ q.1))⟩
  have hc : Continuous fun q : ((a ∘ ξ) ⁻¹' U) ↦ a (ξ q.1) :=
    (hac.comp hξc).comp continuous_subtype_val
  have hα : Continuous α := OrthonormalFrameB.isInducing_toProd.continuous_iff.2
    (hc.prodMk (continuous_pi fun i ↦ (hS i).comp_continuous hc fun q ↦ q.2))
  have hex : ∀ q : ((a ∘ ξ) ⁻¹' U), ∃ u,
      IsVecAt (⋃ β, G j β) (foldPoint (k - j) (ξ q.1).1).toInf (α q) u := fun q ↦ by
    obtain ⟨z, hz, hzq, hzp⟩ := ha (ξ q.1)
    obtain ⟨u, hu⟩ := exists_isVecAt hG hz (α q) hzp.symm
    exact ⟨u, hzq ▸ hu⟩
  choose u hu using hex
  have huc : Continuous u := continuous_vec hsym hG (hξc.comp continuous_subtype_val) hα hu
  have hrep : Continuous fun q : ((a ∘ ξ) ⁻¹' U) ↦ (⟨α q, u q,
      tupleWalls W j (foldPoint (k - j) (ξ q.1).1).toInf (u q)⟩ : StratumRep (ofShape X) j) :=
    Rep.continuous_iff.2 ⟨hα, huc⟩
  show Continuous fun q : ((a ∘ ξ) ⁻¹' U) ↦ w q.1.1
  have hmk : Continuous (mkValue (X := ofShape X) j) :=
    continuous_sigmaMk.comp continuous_quotient_mk'
  refine (hmk.comp hrep).congr fun q ↦ ?_
  have hfold : (foldPoint (k - j) (ξ q.1).1).toInf =
      (fold (k - j) (coordPart n q.1.1.1.1.1), q.1.1.1.1.2, q.1.1.1.2) :=
    (toInf_foldPoint (k - j) (ξ₀ q.1.1)).trans (congrArg
      (fun y : TotalInf n l ↦ (fold (k - j) y.1, y.2)) (hξ q.1).2.2)
  refine IsEncodedValue.unique h ⟨j, α q, u q, (hξ q.1).1, hfold ▸ hu q, ?_⟩ (hw q.1.1)
  show mkValue (X := ofShape X) j
    ⟨α q, u q, tupleWalls W j (foldPoint (k - j) (ξ q.1).1).toInf (u q)⟩ = _
  rw [hfold]

/-- The value at a point of the tuple of manifolds. -/
def encodeValue (hk : k ≤ n) (p : X.Tuple m K l) (q : (encodeTuple hk p).toFamily.total) :
    ConfigValue (ofShape X) :=
  (exists_isEncodedValue (fun i jj ↦ ⋃ β, p.walls i jj β) p.2.1
    (mem_iUnion.1 q.2).choose_spec).choose

/-- The value is that which the graphs and walls give. -/
theorem isEncodedValue_encodeValue (hk : k ≤ n) (p : X.Tuple m K l)
    (q : (encodeTuple hk p).toFamily.total) :
    IsEncodedValue (fun j ↦ ⋃ β, p.strata j β) (fun i jj ↦ ⋃ β, p.walls i jj β)
      (q.1.1.1, q.1.1.2, q.1.2) (encodeValue hk p q) :=
  (exists_isEncodedValue (fun i jj ↦ ⋃ β, p.walls i jj β) p.2.1
    (mem_iUnion.1 q.2).choose_spec).choose_spec

/-- A value given by the graphs and walls is the value of the tuple. -/
theorem encodeValue_eq (hk : k ≤ n) (p : X.Tuple m K l) (q : (encodeTuple hk p).toFamily.total)
    {v : ConfigValue (ofShape X)}
    (hv : IsEncodedValue (fun j ↦ ⋃ β, p.strata j β) (fun i jj ↦ ⋃ β, p.walls i jj β)
      (q.1.1.1, q.1.1.2, q.1.2) v) :
    encodeValue hk p q = v :=
  (isEncodedValue_encodeValue hk p q).unique p.2.1 hv

/-- The values of a tuple are continuous. -/
theorem continuous_encodeValue (hk : k ≤ n) (p : X.Tuple m K l) :
    Continuous (encodeValue hk p) :=
  continuous_of_isEncodedValue p.2.1 (isEncodedValue_encodeValue hk p)

/-- Tuples whose graphs over corresponding points lie in each other's and whose walls over them
agree have the same values there. -/
theorem encodeValue_congr (hk : k ≤ n) {p : X.Tuple m K l} {p' : X.Tuple m' K' l'}
    (q : (encodeTuple hk p).toFamily.total) (q' : (encodeTuple hk p').toFamily.total)
    (hy : q'.1.1.1 = q.1.1.1)
    (h : ∀ (j : Fin (k + 1)) (u : ℕ → ℝ) (e : Canon.Bordism.Ambient n) (b : (X.bundle j).Total)
      (γ : Fin m'), ((((u, q'.1.1.2, q'.1.2) : TotalInf n l'), e), b) ∈ p'.strata j γ →
        ∃ β, ((((u, q.1.1.2, q.1.2) : TotalInf n l), e), b) ∈ p.strata j β)
    (hW : ∀ (i : Fin k) (jj : Fin ((i : ℕ) + 1)) (u : ℕ → ℝ) (γ : Fin m'),
      (∃ z ∈ p'.strata i.succ γ, z.1.1 = (u, q'.1.1.2, q'.1.2)) → ∀ e y y',
        (∃ γ, (((((u, q'.1.1.2, q'.1.2) : TotalInf n l'), e), y), y') ∈ p'.walls i jj γ) ↔
          ∃ β, (((((u, q.1.1.2, q.1.2) : TotalInf n l), e), y), y') ∈ p.walls i jj β) :
    encodeValue hk p q = encodeValue hk p' q' :=
  encodeValue_eq hk p q ((isEncodedValue_encodeValue hk p' q').congr hy
    (fun j u e b hz ↦ by
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 (h j u e b γ hγ))
    fun i jj u ⟨z, hz, hzq⟩ e y y' ↦ by
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hz
      simp only [mem_iUnion]
      exact hW i jj u γ ⟨z, hγ, hzq⟩ e y y')

end CobordismSingularities.Structured.Excision
