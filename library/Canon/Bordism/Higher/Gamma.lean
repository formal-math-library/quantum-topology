import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.HigherCat.Gamma

/-!
# Disjoint union of embedded bordisms as a `Γ`-object

Tuples of pairwise disjoint bordisms embedded in `ℝ^∞ × ℝ^d` with common intervals form a
functor from Segal's category `Γ` to `d`-uple simplicial spaces: a pointed map sends a tuple to
the tuple of the unions over its fibres.  This is the `Γ`-object of Calaque and Scheimbauer that
encodes disjoint union of bordisms.

## Main definitions

* `HigherBord.IsPBordTuple n I M`: intervals `I` and sets `M_1, …, M_m` form an `m`-tuple of
  disjoint bordisms.
* `HigherBord.StablePBordTuple n d m k l`: the simplices of the value at `⟨m⟩`.
* `HigherBord.StablePBordTuple.gamma f`: the action of a pointed map `f` by unions.
* `HigherBord.PBordGamma n d`: the functor from `Γ` to `d`-uple simplicial spaces.
* `HigherBord.PBordGamma.intervals p`, `HigherBord.PBordGamma.total p β`: the intervals and the
  total spaces of the entries of a simplex `p` of a value.
-/

open CategoryTheory Opposite

namespace HigherBord

variable {n d l m m' : ℕ} {k k' : Fin d → ℕ}

/-- Intervals `I` and subsets `M_1, …, M_m` of `ℝ^∞ × ℝ^d × |Δ^l|_e` form an `m`-tuple of
disjoint bordisms when the `M_β` are pairwise disjoint and, for some `r` independent of `β`, every
`M_β` is the image under extension by zero of the manifold of an `l`-simplex of the level `k` of
the space of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d` with the intervals `I`. -/
def IsPBordTuple (n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) (M : Fin m → Set (TotalInf d l)) :
    Prop :=
  (∃ r : ℕ, ∀ β : Fin m, ∃ σ : PBordSimplex r n d k l, σ.I = I ∧ Total.toInf '' σ.M = M β) ∧
    Pairwise (Function.onFun Disjoint M)

/-- The preimages of the entries of a tuple of disjoint bordisms under the map of extended
simplices induced by `f` form a tuple of disjoint bordisms with the intervals restricted
along it. -/
theorem IsPBordTuple.spatial {I : ∀ i : Fin d, IntSimplex (k i) l}
    {M : Fin m → Set (TotalInf d l)} (h : IsPBordTuple n I M) (f : Fin (m' + 1) → Fin (l + 1)) :
    IsPBordTuple n (fun i => (I i).spatial f) fun β => TotalInf.map f ⁻¹' M β := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := h
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => (hdisj hββ').preimage _⟩
  obtain ⟨σ, hI, hM⟩ := h β
  refine ⟨σ.spatial f, ?_, ?_⟩
  · rw [← hI]
    rfl
  · change Total.toInf '' (σ.spatial f).M = TotalInf.map f ⁻¹' M β
    rw [← hM]
    exact Total.toInf_image_preimage_map f σ.M

/-- The parts of the entries of a tuple of disjoint bordisms over the box spanned by selected
intervals form a tuple of disjoint bordisms with the selected intervals. -/
theorem IsPBordTuple.reindex {I : ∀ i : Fin d, IntSimplex (k i) l}
    {M : Fin m → Set (TotalInf d l)} (h : IsPBordTuple n I M)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    IsPBordTuple n (fun i => (I i).reindex (g i))
      fun β => M β ∩ Prod.snd ⁻¹' boxFamily fun i => (I i).reindex (g i) := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := h
  refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' =>
    (hdisj hββ').mono Set.inter_subset_left Set.inter_subset_left⟩
  obtain ⟨σ, hI, hM⟩ := h β
  refine ⟨σ.reindex g, ?_, ?_⟩
  · rw [← hI]
    rfl
  · change Total.toInf '' (σ.reindex g).M =
      M β ∩ Prod.snd ⁻¹' boxFamily fun i => (I i).reindex (g i)
    rw [← hM, ← hI]
    exact Total.toInf_image_inter σ.M _

/-- The unions of the entries of a tuple of disjoint bordisms over the fibres of a map
`f : ⟨m⟩ → ⟨m'⟩` form a tuple of disjoint bordisms with the same intervals. -/
theorem IsPBordTuple.gamma {I : ∀ i : Fin d, IntSimplex (k i) l}
    {M : Fin m → Set (TotalInf d l)} (h : IsPBordTuple n I M) (f : Fin (m + 1) → Fin (m' + 1)) :
    IsPBordTuple n I fun j => ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), M β := by
  obtain ⟨⟨r, h⟩, hdisj⟩ := h
  choose σ hσI hσM using h
  refine ⟨⟨r, fun j => ?_⟩, fun j j' hjj' => ?_⟩
  · obtain ⟨τ, hτI, hτM⟩ := PBordSimplex.exists_iUnion I
      (fun β : {β : Fin m // f β.succ = j.succ} => σ β.1) (fun β => hσI β.1)
      (fun β β' hββ' => Disjoint.of_image (f := Total.toInf) (by
        rw [hσM, hσM]
        exact hdisj fun h => hββ' (Subtype.ext h)))
    refine ⟨τ, hτI, ?_⟩
    rw [hτM, Set.image_iUnion, Set.iUnion_subtype]
    exact Set.iUnion₂_congr fun β _ => hσM β
  · refine Set.disjoint_iUnion₂_left.2 fun β hβ => Set.disjoint_iUnion₂_right.2 fun β' hβ' => ?_
    refine hdisj fun h => hjj' ?_
    subst h
    exact Fin.succ_injective _ (hβ.symm.trans hβ')

/-- An `l`-simplex of the level `k` of the space of `m`-tuples of disjoint bordisms: intervals `I`
and subsets `M_1, …, M_m` of `ℝ^∞ × ℝ^d × |Δ^l|_e` that form an `m`-tuple of disjoint
`n`-dimensional bordisms. -/
def StablePBordTuple (n d m : ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  {p : (∀ i : Fin d, IntSimplex (k i) l) × (Fin m → Set (TotalInf d l)) //
    IsPBordTuple n p.1 p.2}

namespace StablePBordTuple

/-- The spatial structure map: the intervals are restricted along the map of extended simplices
induced by `f`, and each manifold is replaced by its preimage. -/
def spatial (f : Fin (m' + 1) → Fin (l + 1)) (p : StablePBordTuple n d m k l) :
    StablePBordTuple n d m k m' :=
  ⟨(fun i => (p.1.1 i).spatial f, fun β => TotalInf.map f ⁻¹' p.1.2 β), p.2.spatial f⟩

/-- The simplicial structure map: intervals are selected along the monotone maps `g i`, and each
manifold is cut down to its part over the box spanned by the selected intervals. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StablePBordTuple n d m k l) :
    StablePBordTuple n d m k' l :=
  ⟨(fun i => (p.1.1 i).reindex (g i),
      fun β => p.1.2 β ∩ Prod.snd ⁻¹' boxFamily fun i => (p.1.1 i).reindex (g i)), p.2.reindex g⟩

/-- The action of a map `f : ⟨m⟩ → ⟨m'⟩` of pointed sets on tuples of disjoint bordisms: the
intervals are kept, and the `j`-th entry of the new tuple is the union of the entries `M_β` with
`f β = j`, for `1 ≤ j ≤ m'`.  Entries sent to the base point are dropped.  The entry index
`β : Fin m` stands for the element `β + 1` of `⟨m⟩`. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : StablePBordTuple n d m k l) :
    StablePBordTuple n d m' k l :=
  ⟨(p.1.1, fun j => ⋃ β : Fin m, ⋃ (_ : f β.succ = j.succ), p.1.2 β), p.2.gamma f⟩

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (p : StablePBordTuple n d m k l) : p.spatial id = p := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_id (p.1.1 i)) ?_)
  funext β
  ext x
  change TotalInf.map id x ∈ p.1.2 β ↔ x ∈ p.1.2 β
  have : TotalInf.map (id : Fin (l + 1) → Fin (l + 1)) x = x := by
    obtain ⟨v, t, s⟩ := x
    simp [TotalInf.map, ExtSimplex.map_id]
  rw [this]

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l' l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l'' + 1)) (p : StablePBordTuple n d m k l'') :
    p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_comp f g (p.1.1 i)) ?_)
  funext β
  ext x
  change TotalInf.map (g ∘ f) x ∈ p.1.2 β ↔ TotalInf.map g (TotalInf.map f x) ∈ p.1.2 β
  have : TotalInf.map (g ∘ f) x = TotalInf.map g (TotalInf.map f x) := by
    obtain ⟨v, t, s⟩ := x
    simp [TotalInf.map, ExtSimplex.map_comp]
  rw [this]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : StablePBordTuple n d m k l) : p.reindex (fun _ => OrderHom.id) = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext x
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr β
  rw [← hM] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact hI ▸ σ.subset_box y hy

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin d, Fin (k'' i + 1) →o Fin (k' i + 1)) (p : StablePBordTuple n d m k l) :
    (p.reindex g).reindex h = p.reindex fun i => (g i).comp (h i) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext β
  ext x
  constructor
  · rintro ⟨⟨hx, -⟩, hbox⟩
    exact ⟨hx, hbox⟩
  · rintro ⟨hx, hbox⟩
    exact ⟨⟨hx, boxFamily_reindex_subset (fun i => (p.1.1 i).reindex (g i)) h hbox⟩, hbox⟩

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (m' + 1) → Fin (l + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StablePBordTuple n d m k l) :
    (p.reindex g).spatial f = (p.spatial f).reindex g :=
  Subtype.ext (Prod.ext rfl rfl)

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id (p : StablePBordTuple n d m k l) : p.gamma id = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext x
  simp only [gamma, id, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β, hβ, hx⟩
    exact Fin.succ_injective _ hβ ▸ hx
  · intro hx
    exact ⟨j, rfl, hx⟩

/-- The action of pointed maps is compatible with composition. -/
theorem gamma_comp {m'' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (g : Fin (m' + 1) → Fin (m'' + 1))
    (hg : g 0 = 0) (p : StablePBordTuple n d m k l) :
    p.gamma (g ∘ f) = (p.gamma f).gamma g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext x
  simp only [gamma, Function.comp_apply, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β, hβ, hx⟩
    have hne : f β.succ ≠ 0 := by
      intro h0
      rw [h0, hg] at hβ
      exact (Fin.succ_ne_zero j).symm hβ
    obtain ⟨β', hβ'⟩ := Fin.exists_succ_eq.2 hne
    exact ⟨β', by rw [hβ']; exact hβ, β, hβ'.symm, hx⟩
  · rintro ⟨β', hβ', β, hβ, hx⟩
    exact ⟨β, by rw [hβ]; exact hβ', hx⟩

/-- The action of pointed maps commutes with the spatial structure maps. -/
theorem gamma_spatial (f : Fin (m + 1) → Fin (m' + 1)) {l' : ℕ} (e : Fin (l' + 1) → Fin (l + 1))
    (p : StablePBordTuple n d m k l) : (p.spatial e).gamma f = (p.gamma f).spatial e := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext x
  simp only [gamma, spatial, Set.mem_iUnion, Set.mem_preimage]

/-- The action of pointed maps commutes with the simplicial structure maps. -/
theorem gamma_reindex (f : Fin (m + 1) → Fin (m' + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StablePBordTuple n d m k l) :
    (p.reindex g).gamma f = (p.gamma f).reindex g := by
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j
  ext x
  simp only [gamma, reindex, Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]

end StablePBordTuple

/-- The `d`-uple simplicial space of `m`-tuples of pairwise disjoint `n`-dimensional bordisms
embedded in `ℝ^∞ × ℝ^d` with common intervals; its structure maps act on each entry as those of
the space of bordisms. -/
def PBordTuples (n d m : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StablePBordTuple n d m (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (StablePBordTuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact StablePBordTuple.spatial_id p
      map_comp := fun f g => by
        ext p : 3
        exact StablePBordTuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p }
  map g :=
    { app := fun L => TypeCat.ofHom (StablePBordTuple.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact (StablePBordTuple.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p).symm }
  map_id K := by
    ext L p : 4
    exact StablePBordTuple.reindex_id p
  map_comp g h := by
    ext L p : 4
    exact (StablePBordTuple.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p).symm

/-- The `Γ`-object of `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`, which encodes their
disjoint union.  Its value at `⟨m⟩` is the `d`-uple simplicial space of `m`-tuples
`(M_1, …, M_m, I)` of pairwise disjoint bordisms with common intervals, and a map
`f : ⟨m⟩ → ⟨m'⟩` of pointed sets sends such a tuple to the tuple whose `j`-th entry is the union
of the `M_β` with `f β = j`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.51 ; calaque-scheimbauer-infinity-n-cobordisms p.52
Convention: as for PBord, the homotopy colimit over V is formed as the union over the chain V = ℝ^r inside ℝ^∞; the entries of a tuple lie in a common ℝ^r. -/
def PBordGamma (n d : ℕ) : HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := PBordTuples n d m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (StablePBordTuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext p : 3
            exact StablePBordTuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact StablePBordTuple.gamma_reindex f.hom.toFun (fun i => (g.unop i).toOrderHom) p }
  map_id m := by
    ext K L p : 6
    exact StablePBordTuple.gamma_id p
  map_comp f g := by
    ext K L p : 6
    exact StablePBordTuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p

namespace PBordGamma

variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The common intervals of a simplex of the space of `m`-tuples of disjoint bordisms: in each
box direction `i`, a family over the extended simplex of ordered closed intervals. -/
def intervals (p : (((PBordGamma n d).obj m).obj K).obj L) (i : Fin d) :
    IntSimplex (K.unop i).len L.unop.len :=
  p.1.1 i

/-- The total space of the entry `β` of a simplex of the space of `m`-tuples of disjoint
bordisms, a subset of `ℝ^∞ × ℝ^d × |Δ^l|_e`.  The index `β : Fin m` stands for the element
`β + 1` of `⟨m⟩`. -/
def total (p : (((PBordGamma n d).obj m).obj K).obj L) (β : Fin m) :
    Set (TotalInf d L.unop.len) :=
  p.1.2 β

/-- A tuple of disjoint bordisms is determined by its intervals and the total spaces of its
entries. -/
theorem ext {p q : (((PBordGamma n d).obj m).obj K).obj L} (hI : intervals p = intervals q)
    (hM : total p = total q) : p = q :=
  Subtype.ext (Prod.ext hI hM)

end PBordGamma

end HigherBord
