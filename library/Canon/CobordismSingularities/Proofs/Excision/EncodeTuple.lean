import Canon.Bridge.Proofs.HigherBord.Families.Smooth
import Canon.CobordismSingularities.Proofs.Excision.StandIn
import Canon.CobordismSingularities.Proofs.Excision.StratumFrames

/-!
# The strata of a bordism as one tuple of manifolds with values

The doubles of the strata times their stand-ins form a tuple of `n`-manifolds.  At each of its
points the graphs give exactly one label with a frame at the folded point, continuously in the
point.

## Main definitions

* `CobordismSingularities.Excision.encSet G`: the points of all strata with their stand-ins.
* `CobordismSingularities.Excision.encodeTuple hk p`: the tuple of manifolds of a tuple.
* `CobordismSingularities.Excision.encodeValue hk p`: the values on it.

## Main results

* `CobordismSingularities.Excision.IsEncodedValue.unique`: a point has one value.
* `CobordismSingularities.Excision.continuous_of_isEncodedValue`: the values are continuous.
-/

open Bundle Set HigherBord
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l l' m m' : ℕ} {K K' : Fin n → ℕ} {X : SingularityShape n k}

section

variable {A : Type*} {W : Fin (k + 1) → Type*}

/-- The points of the doubles of the strata with their stand-ins. -/
def encSet (G : ∀ j : Fin (k + 1), Set ((TotalInf n l × A) × W j)) : Set (TotalInf n l) :=
  ⋃ j : Fin (k + 1), standInSet n j (foldPre (k - j) (graphPoints (G j)))

/-- A point lies over the strata when it has the stand-in of one of them and folds to one of
its points. -/
theorem mem_encSet {G : ∀ j : Fin (k + 1), Set ((TotalInf n l × A) × W j)} {x : TotalInf n l} :
    x ∈ encSet G ↔ ∃ j : Fin (k + 1), IsStandIn n j x.1 ∧
      ∃ z ∈ G j, z.1.1 = (fold (k - j) (coordPart n x.1), x.2) := by
  simp [encSet, standInSet, foldPre, graphPoints]

/-- A point has the stand-in of one stratum only. -/
theorem IsStandIn.fin_eq {j j' : Fin (k + 1)} {y : ℕ → ℝ} (h : IsStandIn n j y)
    (h' : IsStandIn n j' y) : j = j' :=
  Fin.ext (Nat.cast_injective (h.tag.symm.trans h'.tag))

/-- Doubles read from graphs, times the stand-ins, form a tuple of manifolds. -/
theorem isPBordTuple_encSet_of_doubles (hk : k ≤ n) {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set ((TotalInf n l × A) × W j)}
    (h : ∀ j : Fin (k + 1), ∃ (r : ℕ) (σ : Fin m → PBordSimplex r (n - (j : ℕ)) n K l),
      (∀ β, (σ β).I = I ∧
        Total.toInf '' (σ β).M = foldPre (k - j) (graphPoints (G j β))) ∧
      Pairwise (Function.onFun Disjoint fun β ↦ graphPoints (G j β))) :
    IsPBordTuple n I fun β ↦ encSet fun j ↦ G j β := by
  choose r σ hσ hd using h
  have hex : ∀ (j : Fin (k + 1)) (β : Fin m),
      ∃ τ : PBordSimplex (n + 2 + Finset.univ.sup r + 1) n n K l, τ.I = I ∧
        Total.toInf '' τ.M = standInSet n j (foldPre (k - j) (graphPoints (G j β))) := by
    intro j β
    obtain ⟨τ, hI, hM, -⟩ :=
      exists_pBordSimplex_standIn (n := n) (show (j : ℕ) ≤ n by omega) (σ j β)
    obtain ⟨τ', hI', hM'⟩ := τ.exists_toInf_image_eq
      (show n + 2 + r j + 1 ≤ n + 2 + Finset.univ.sup r + 1 by
        have := Finset.le_sup (f := r) (Finset.mem_univ j)
        omega)
    exact ⟨τ', (hI'.trans hI).trans (hσ j β).1, hM'.trans (hM.trans
      (congrArg (standInSet n j) (hσ j β).2))⟩
  choose τ hτI hτM using hex
  refine ⟨⟨n + 2 + Finset.univ.sup r + 1, fun β ↦ ?_⟩,
    fun β γ hne ↦ Set.disjoint_left.2 fun x hx hx' ↦ ?_⟩
  · obtain ⟨ρ, hρI, hρM⟩ := PBordSimplex.exists_iUnion I (fun j ↦ τ j β) (fun j ↦ hτI j β)
      fun j j' hjj' ↦ Disjoint.of_image (f := Total.toInf) (by
        rw [hτM, hτM]
        exact disjoint_standInSet (fun e ↦ hjj' (Fin.ext e)) _ _)
    exact ⟨ρ, hρI, by rw [hρM, image_iUnion]; exact iUnion_congr fun j ↦ hτM j β⟩
  · obtain ⟨j, hj, z, hz, hzx⟩ := mem_encSet.1 hx
    obtain ⟨j', hj', z', hz', hzx'⟩ := mem_encSet.1 hx'
    obtain rfl := hj.fin_eq hj'
    exact Set.disjoint_left.1 (hd j hne) ⟨z, hz, hzx⟩ ⟨z', hz', hzx'⟩

/-- The points over preimages of graphs are the preimage of the points. -/
theorem encSet_preimage_map (G : ∀ j : Fin (k + 1), Set ((TotalInf n l × A) × W j))
    (f : Fin (l' + 1) → Fin (l + 1)) :
    encSet (fun j ↦ {z : (TotalInf n l' × A) × W j |
        ((TotalInf.map f z.1.1, z.1.2), z.2) ∈ G j}) = TotalInf.map f ⁻¹' encSet G := by
  refine Set.ext fun x ↦ ?_
  simp only [Set.mem_preimage, mem_encSet]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦
    ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨_, hz, congrArg (TotalInf.map f) hzx⟩, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
  refine ⟨((((fold (k - j) (coordPart n x.1), x.2) : TotalInf n l'), z.1.2), z.2), ?_, rfl⟩
  show ((_, z.1.2), z.2) ∈ G j
  convert hz using 3
  exact hzx.symm

/-- The points over graphs cut down in times and parameters are the cut points. -/
theorem encSet_inter (G : ∀ j : Fin (k + 1), Set ((TotalInf n l × A) × W j))
    (B : Set ((Fin n → ℝ) × ExtSimplex l)) :
    encSet (fun j ↦ G j ∩ {z | z.1.1.2 ∈ B}) = encSet G ∩ {x | x.2 ∈ B} := by
  refine Set.ext fun x ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_encSet]
  constructor
  · rintro ⟨j, hj, z, ⟨hz, hbox⟩, hzx⟩
    have e : z.1.1.2 = x.2 := by rw [hzx]
    exact ⟨⟨j, hj, z, hz, hzx⟩, e ▸ hbox⟩
  · rintro ⟨⟨j, hj, z, hz, hzx⟩, hbox⟩
    have e : z.1.1.2 = x.2 := by rw [hzx]
    exact ⟨j, hj, z, ⟨hz, (congrArg (· ∈ B) e).mpr hbox⟩, hzx⟩

/-- The points over unions of graphs are the unions of the points. -/
theorem encSet_iUnion {ι : Type*} (P : ι → Prop)
    (G : ∀ j : Fin (k + 1), ι → Set ((TotalInf n l × A) × W j)) :
    encSet (fun j ↦ ⋃ β, ⋃ (_ : P β), G j β) = ⋃ β, ⋃ (_ : P β), encSet fun j ↦ G j β := by
  refine Set.ext fun x ↦ ?_
  simp only [mem_encSet, mem_iUnion, exists_prop]
  exact ⟨fun ⟨j, hj, z, ⟨β, hβ, hz⟩, hzx⟩ ↦ ⟨β, hβ, j, hj, z, hz, hzx⟩,
    fun ⟨β, hβ, j, hj, z, hz, hzx⟩ ↦ ⟨j, hj, z, ⟨β, hβ, hz⟩, hzx⟩⟩

end

/-- The doubles times the stand-ins form a tuple of manifolds. -/
theorem isPBordTuple_encSet (hk : k ≤ n) {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    (h : ∀ j : Fin (k + 1), IsStratum (k - (j : ℕ)) I (G j)) :
    IsPBordTuple n I fun β ↦ encSet fun j ↦ G j β :=
  isPBordTuple_encSet_of_doubles hk fun j ↦
    let ⟨r, σ, _, hσ⟩ := h j
    ⟨r, σ, fun β ↦ ⟨(hσ β).1, toInf_image_eq_foldPre (hσ β).2.1 (hσ β).2.2⟩,
      disjoint_graphPoints (h j)⟩

/-- The tuple of manifolds of a tuple of bordisms with singularities. -/
def encodeTuple (hk : k ≤ n) (p : X.Tuple m K l) : StablePBordTuple n n m K l :=
  ⟨(p.1.1, fun β ↦ encSet fun j ↦ p.1.2 j β), isPBordTuple_encSet hk p.2.1⟩

/-- The tuple of manifolds follows the change of parameters. -/
theorem encodeTuple_spatial (hk : k ≤ n) (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    encodeTuple hk (p.spatial f) = (encodeTuple hk p).spatial f :=
  Subtype.ext (Prod.ext rfl (funext fun β ↦ encSet_preimage_map (fun j ↦ p.1.2 j β) f))

/-- The tuple of manifolds follows the selection of intervals. -/
theorem encodeTuple_reindex (hk : k ≤ n) (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.Tuple m K l) : encodeTuple hk (p.reindex g) = (encodeTuple hk p).reindex g :=
  Subtype.ext (Prod.ext rfl (funext fun β ↦ encSet_inter (fun j ↦ p.1.2 j β) _))

/-- The tuple of manifolds follows the unions along maps of pointed sets. -/
theorem encodeTuple_gamma (hk : k ≤ n) (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) :
    encodeTuple hk (p.gamma f) = (encodeTuple hk p).gamma f :=
  Subtype.ext (Prod.ext rfl (funext fun b ↦
    (encSet_iUnion (W := fun j ↦ TotalSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ))))
        (Bundle.Trivial (WithDiscreteTopology (X.Label j))
          (EuclideanSpace ℝ (Fin (n - (j : ℕ))))))
      (fun β ↦ f β.succ = b.succ) fun j β ↦ p.1.2 j β :)))

/-! ### The values -/

/-- The value at a point over strata with the graphs `G`: the codimension of its stand-in, and
the label and the frame at the folded point. -/
def IsEncodedValue (G : ∀ j : Fin (k + 1), Set (X.Graph j l)) (x : TotalInf n l)
    (v : ConfigValue X) : Prop :=
  ∃ (j : Fin (k + 1)) (a : X.Label j), v.1.ofTopology = ⟨j, a⟩ ∧ IsStandIn n j x.1 ∧
    IsFrameAt (G j) (fold (k - j) (coordPart n x.1), x.2) (WithTopology.toTopology ⊥ a, v.2)

/-- A value for graphs over one point is one for graphs over another with the same coordinates
which contain the same vectors there. -/
theorem IsEncodedValue.congr {G' : ∀ j : Fin (k + 1), Set (X.Graph j l')}
    {G : ∀ j : Fin (k + 1), Set (X.Graph j l)} {x' : TotalInf n l'} {x : TotalInf n l}
    {v : ConfigValue X} (h : IsEncodedValue G' x' v) (hy : x'.1 = x.1)
    (hG : ∀ (j : Fin (k + 1)) (u : ℕ → ℝ) (e : Canon.Bordism.Ambient n)
      (b : TotalSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ))))
        (Bundle.Trivial (WithDiscreteTopology (X.Label j))
          (EuclideanSpace ℝ (Fin (n - (j : ℕ)))))),
      ((((u, x'.2) : TotalInf n l'), e), b) ∈ G' j →
        ((((u, x.2) : TotalInf n l), e), b) ∈ G j) :
    IsEncodedValue G x v := by
  obtain ⟨j, a, hv, hst, ⟨z, hz, hzq, hza⟩, hd⟩ := h
  refine ⟨j, a, hv, hy ▸ hst, ⟨((((fold (k - j) (coordPart n x.1), x.2) : TotalInf n l), z.1.2),
    z.2), hG j _ _ _ ?_, rfl, hza⟩, fun d ↦ ?_⟩
  · rw [← hy, ← hzq]
    exact hz
  · have hd' := hd d
    rw [← hy]
    split_ifs with hdn
    · rw [dif_pos hdn] at hd'
      exact hG j _ _ _ hd'
    · rwa [dif_neg hdn] at hd'

/-- A point over the strata has a value. -/
theorem exists_isEncodedValue {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    (h : ∀ j : Fin (k + 1), IsStratum (k - (j : ℕ)) I (G j)) {x : TotalInf n l} {β : Fin m}
    (hx : x ∈ encSet fun j ↦ G j β) : ∃ v, IsEncodedValue (fun j ↦ ⋃ β, G j β) x v := by
  obtain ⟨j, hj, z, hz, hzx⟩ := mem_encSet.1 hx
  obtain ⟨r, τ, -, hsym, hG⟩ := exists_double (h j)
  obtain ⟨y, hy, hyx⟩ : (coordPart n x.1, x.2) ∈ Total.toInf '' τ.M := by
    rw [toInf_image_eq_foldPre hsym hG]
    exact ⟨z, mem_iUnion.2 ⟨β, hz⟩, hzx⟩
  obtain ⟨v, -, hv, -⟩ := exists_frames hsym hG
  refine ⟨(WithTopology.toTopology ⊥ ⟨j, (v ⟨y, hy⟩).1.ofTopology⟩, (v ⟨y, hy⟩).2),
    j, _, rfl, hj, ?_⟩
  have h := hv ⟨y, hy⟩
  rw [toInf_foldPoint, hyx] at h
  exact h

/-- A point has one value. -/
theorem IsEncodedValue.unique {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    (hS : ∀ j : Fin (k + 1), IsStratum (k - (j : ℕ)) I (G j)) {x : TotalInf n l}
    {v v' : ConfigValue X} (h : IsEncodedValue (fun j ↦ ⋃ β, G j β) x v)
    (h' : IsEncodedValue (fun j ↦ ⋃ β, G j β) x v') : v = v' := by
  obtain ⟨j, a, hv, hst, hfr⟩ := h
  obtain ⟨j', a', hv', hst', hfr'⟩ := h'
  obtain rfl := hst.fin_eq hst'
  obtain ⟨r, τ, -, -, hG⟩ := exists_double (hS j)
  have he := IsFrameAt.unique hG hfr hfr'
  obtain ⟨ha, h2⟩ := Prod.ext_iff.1 he
  refine Prod.ext ?_ h2
  have hs : v.1.ofTopology = v'.1.ofTopology := by
    rw [hv, hv', show a = a' from congrArg WithTopology.ofTopology ha]
  exact congrArg (WithTopology.toTopology ⊥) hs

/-- **The values are continuous.** -/
theorem continuous_of_isEncodedValue {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    (h : ∀ j : Fin (k + 1), IsStratum (k - (j : ℕ)) I (G j))
    {T : Set (Canon.Bordism.Ambient n × ExtSimplex l)} {w : T → ConfigValue X}
    (hw : ∀ q : T, IsEncodedValue (fun j ↦ ⋃ β, G j β) (q.1.1.1, q.1.1.2, q.1.2) (w q)) :
    Continuous w := by
  refine (locallyFinite_of_finite fun j : Fin (k + 1) ↦
    {q : T | q.1.1.1 0 = ((j : ℕ) : ℝ)}).continuous
    (iUnion_eq_univ_iff.2 fun q ↦ ?_) (fun j ↦ isClosed_eq ((continuous_apply 0).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))) continuous_const)
    fun j ↦ continuousOn_iff_continuous_domRestrict.2 ?_
  · obtain ⟨j, -, -, hst, -⟩ := hw q
    exact ⟨j, hst.tag⟩
  obtain ⟨r, τ, -, hsym, hG⟩ := exists_double (h j)
  obtain ⟨v, hvc, hv, -⟩ := exists_frames hsym hG
  let ξ₀ : T → Total r n l := fun q ↦ (fun i : Fin r ↦ q.1.1.1 (n + 2 + i), q.1.1.2, q.1.2)
  have hξ : ∀ q : {q : T | q.1.1.1 0 = ((j : ℕ) : ℝ)}, IsStandIn n j q.1.1.1.1 ∧ ξ₀ q.1 ∈ τ.M ∧
      (ξ₀ q.1).toInf = (coordPart n q.1.1.1.1, q.1.1.1.2, q.1.1.2) := by
    intro q
    obtain ⟨j', -, -, hst, ⟨z, hz, hzq, -⟩, -⟩ := hw q.1
    obtain rfl : j' = j := Fin.ext (Nat.cast_injective (hst.tag.symm.trans q.2))
    obtain ⟨y, hy, hyx⟩ : (coordPart n q.1.1.1.1, q.1.1.1.2, q.1.1.2) ∈ Total.toInf '' τ.M := by
      rw [toInf_image_eq_foldPre hsym hG]
      exact ⟨z, hz, hzq⟩
    have e : ξ₀ q.1 = y := Prod.ext (funext fun i ↦
      ((congrFun (congrArg Prod.fst hyx) (i : ℕ)).symm.trans (dif_pos i.2) :))
        ((congrArg Prod.snd hyx).symm :)
    exact ⟨hst, e ▸ hy, e ▸ hyx⟩
  have hξc : Continuous fun q : {q : T | q.1.1.1 0 = ((j : ℕ) : ℝ)} ↦
      (⟨ξ₀ q.1, (hξ q).2.1⟩ : τ.M) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_pi fun i : Fin r ↦ (continuous_apply (n + 2 + (i : ℕ))).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val))).comp continuous_subtype_val
  let ψ : WithDiscreteTopology (X.Label j) × (Fin n → Canon.Bordism.Ambient n) → ConfigValue X :=
    fun v ↦ (WithTopology.toTopology ⊥ ⟨j, v.1.ofTopology⟩, v.2)
  have hψ : Continuous ψ :=
    ((continuous_of_discreteTopology (f := fun b : WithDiscreteTopology (X.Label j) ↦
      (WithTopology.toTopology ⊥ ⟨j, b.ofTopology⟩ :
        WithDiscreteTopology (Σ j, X.Label j)))).comp continuous_fst).prodMk continuous_snd
  refine (hψ.comp (hvc.comp hξc)).congr fun q ↦ ?_
  refine IsEncodedValue.unique h ⟨j, _, rfl, (hξ q).1, ?_⟩ (hw q.1)
  have hfr := hv ⟨ξ₀ q.1, (hξ q).2.1⟩
  rw [toInf_foldPoint] at hfr
  exact (congrArg (fun y : TotalInf n l ↦
    IsFrameAt (⋃ β, G j β) (fold (k - j) y.1, y.2) (v ⟨ξ₀ q.1, (hξ q).2.1⟩)) (hξ q).2.2).mp hfr

/-- The value at a point of the tuple of manifolds. -/
def encodeValue (hk : k ≤ n) (p : X.Tuple m K l) (q : (encodeTuple hk p).toFamily.total) :
    ConfigValue X :=
  (exists_isEncodedValue p.2.1 (mem_iUnion.1 q.2).choose_spec).choose

/-- The value is that which the graphs give. -/
theorem isEncodedValue_encodeValue (hk : k ≤ n) (p : X.Tuple m K l)
    (q : (encodeTuple hk p).toFamily.total) :
    IsEncodedValue (fun j ↦ ⋃ β, p.1.2 j β) (q.1.1.1, q.1.1.2, q.1.2) (encodeValue hk p q) :=
  (exists_isEncodedValue p.2.1 (mem_iUnion.1 q.2).choose_spec).choose_spec

/-- A value given by the graphs is the value of the tuple. -/
theorem encodeValue_eq (hk : k ≤ n) (p : X.Tuple m K l) (q : (encodeTuple hk p).toFamily.total)
    {v : ConfigValue X}
    (hv : IsEncodedValue (fun j ↦ ⋃ β, p.1.2 j β) (q.1.1.1, q.1.1.2, q.1.2) v) :
    encodeValue hk p q = v :=
  (isEncodedValue_encodeValue hk p q).unique p.2.1 hv

/-- The values of a tuple are continuous. -/
theorem continuous_encodeValue (hk : k ≤ n) (p : X.Tuple m K l) :
    Continuous (encodeValue hk p) :=
  continuous_of_isEncodedValue p.2.1 (isEncodedValue_encodeValue hk p)

/-- Tuples whose graphs over corresponding points lie in each other's have the same values
there. -/
theorem encodeValue_congr (hk : k ≤ n) {p : X.Tuple m K l} {p' : X.Tuple m' K' l'}
    (q : (encodeTuple hk p).toFamily.total) (q' : (encodeTuple hk p').toFamily.total)
    (hy : q'.1.1.1 = q.1.1.1)
    (h : ∀ (j : Fin (k + 1)) (u : ℕ → ℝ) (e : Canon.Bordism.Ambient n)
      (b : TotalSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ))))
        (Bundle.Trivial (WithDiscreteTopology (X.Label j))
          (EuclideanSpace ℝ (Fin (n - (j : ℕ)))))) (γ : Fin m'),
      ((((u, q'.1.1.2, q'.1.2) : TotalInf n l'), e), b) ∈ p'.1.2 j γ →
        ∃ β, ((((u, q.1.1.2, q.1.2) : TotalInf n l), e), b) ∈ p.1.2 j β) :
    encodeValue hk p q = encodeValue hk p' q' :=
  encodeValue_eq hk p q ((isEncodedValue_encodeValue hk p' q').congr hy fun j u e b hz ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 (h j u e b γ hγ))

end CobordismSingularities.Excision
