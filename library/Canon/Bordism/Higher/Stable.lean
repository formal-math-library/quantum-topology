import Canon.Bordism.Higher.PBord

/-!
# Bordisms embedded in `ℝ^∞`

The spaces of bordisms embedded in `ℝ^r × ℝ^d` form an increasing chain as `r` grows, along the
inclusions `ℝ^r ⊂ ℝ^(r+1) ⊂ ⋯ ⊂ ℝ^∞` that extend a vector by zero.  This file defines the
union `HigherBord.PBord n d` of the chain: the `d`-uple simplicial space of `n`-dimensional
bordisms embedded in `ℝ^∞ × ℝ^d`, each contained in some `ℝ^r × ℝ^d`.

## Main definitions

* `HigherBord.extendZero r`: the inclusion `ℝ^r → ℝ^∞` extending a vector by zero.
* `HigherBord.StablePBordSimplex n d k l`: the simplices of the union.
* `HigherBord.PBord n d`: the `d`-uple simplicial space of bordisms embedded in `ℝ^∞ × ℝ^d`.
* `HigherBord.PBord.intervals p`, `HigherBord.PBord.total p`: the intervals and the total space
  of a simplex `p`.
-/

open CategoryTheory Opposite

namespace HigherBord

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-- The space `ℝ^∞ × ℝ^d × |Δ^l|_e`, with `ℝ^∞` written as the space of all real sequences. -/
abbrev TotalInf (d l : ℕ) : Type := (ℕ → ℝ) × (Fin d → ℝ) × ExtSimplex l

/-- The inclusion of `ℝ^r` into the space of sequences: a vector is extended by zero. -/
def extendZero (r : ℕ) (v : Fin r → ℝ) : ℕ → ℝ := fun i => if h : i < r then v ⟨i, h⟩ else 0

/-- The inclusion of `ℝ^r × ℝ^d × |Δ^l|_e` into `ℝ^∞ × ℝ^d × |Δ^l|_e`. -/
def Total.toInf (x : Total r d l) : TotalInf d l := (extendZero r x.1, x.2)

/-- The map `ℝ^∞ × ℝ^d × |Δ^m|_e → ℝ^∞ × ℝ^d × |Δ^l|_e` induced by a map `f` of vertex sets. -/
def TotalInf.map (f : Fin (m + 1) → Fin (l + 1)) (x : TotalInf d m) : TotalInf d l :=
  (x.1, x.2.1, ExtSimplex.map f x.2.2)

/-- Extension by zero is injective. -/
theorem extendZero_injective (r : ℕ) : Function.Injective (extendZero r) := by
  intro v w h
  funext i
  have := congrFun h i
  simpa [extendZero] using this

/-- The inclusion of `ℝ^r × ℝ^d × |Δ^l|_e` into `ℝ^∞ × ℝ^d × |Δ^l|_e` is injective. -/
theorem Total.toInf_injective : Function.Injective (Total.toInf (r := r) (d := d) (l := l)) :=
  fun x y h => Prod.ext (extendZero_injective r (congrArg Prod.fst h))
    (show x.toInf.2 = y.toInf.2 from congrArg Prod.snd h)

/-- For `r = 0` the image of a set in `ℝ^∞ × ℝ^d × |Δ^l|_e` lies over the origin of `ℝ^∞`. -/
theorem Total.toInf_image_zero (M : Set (Total 0 d l)) :
    Total.toInf '' M = {x | x.1 = 0 ∧ ((0 : Fin 0 → ℝ), x.2) ∈ M} := by
  have hz : ∀ v : Fin 0 → ℝ, extendZero 0 v = 0 := fun v => funext fun i => by simp [extendZero]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hz y.1, (Prod.ext (Subsingleton.elim _ _) rfl : ((0 : Fin 0 → ℝ), y.2) = y) ▸ hy⟩
  · rintro ⟨h0, hx⟩
    exact ⟨(0, x.2), hx, Prod.ext ((hz 0).trans h0.symm) rfl⟩

/-- The image in `ℝ^∞ × ℝ^d × |Δ^m|_e` of a preimage under the map induced by `f` is the
preimage of the image. -/
theorem Total.toInf_image_preimage_map (f : Fin (m + 1) → Fin (l + 1)) (M : Set (Total r d l)) :
    Total.toInf '' (Total.map f ⁻¹' M) = TotalInf.map f ⁻¹' (Total.toInf '' M) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Total.map f x, hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨(x.1, y.2), ?_, ?_⟩
    · have : Total.map f (x.1, y.2) = x := by
        have h2 : x.2 = (TotalInf.map f y).2 := congrArg Prod.snd hxy
        exact Prod.ext rfl h2.symm
      exact this ▸ hx
    · have h1 : extendZero r x.1 = y.1 := congrArg Prod.fst hxy
      exact Prod.ext h1 rfl

/-- The image in `ℝ^∞ × ℝ^d × |Δ^l|_e` of the part of a set over a subset of `ℝ^d × |Δ^l|_e`
is the part of the image over that subset. -/
theorem Total.toInf_image_inter (M : Set (Total r d l)) (J : Set ((Fin d → ℝ) × ExtSimplex l)) :
    Total.toInf '' (M ∩ Prod.snd ⁻¹' J) = Total.toInf '' M ∩ Prod.snd ⁻¹' J := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxJ⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hxJ⟩
  · rintro ⟨⟨x, hx, rfl⟩, hxJ⟩
    exact ⟨x, ⟨hx, hxJ⟩, rfl⟩

/-- Extension by zero of a vector of `ℝ^(r+1)` with vanishing last coordinate is the extension
by zero of the vector of its first `r` coordinates. -/
theorem extendZero_succ (v : Fin (r + 1) → ℝ) (hv : v (Fin.last r) = 0) :
    extendZero (r + 1) v = extendZero r fun i => v i.castSucc := by
  funext i
  unfold extendZero
  by_cases h : i < r
  · rw [dif_pos h, dif_pos (Nat.lt_succ_of_lt h)]
    rfl
  · rw [dif_neg h]
    by_cases h' : i < r + 1
    · have hi : (⟨i, h'⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [dif_pos h', hi, hv]
    · rw [dif_neg h']

/-- Regarding a family of bordisms embedded in `ℝ^r × ℝ^d` as embedded in `ℝ^(r+1) × ℝ^d` does
not change its image in `ℝ^∞ × ℝ^d × |Δ^l|_e`. -/
theorem PBordSimplex.toInf_image_stabilize (σ : PBordSimplex r n d k l) :
    Total.toInf '' σ.stabilize.M = Total.toInf '' σ.M := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨x.dropLast, hx, Prod.ext (extendZero_succ x.1 hx0).symm rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hd : Total.dropLast ((Fin.snoc x.1 0 : Fin (r + 1) → ℝ), x.2) = x :=
      Prod.ext (funext fun i => by simp [Total.dropLast]) rfl
    refine ⟨(Fin.snoc x.1 0, x.2), ⟨hd.symm ▸ hx, by simp⟩, Prod.ext ?_ rfl⟩
    change extendZero (r + 1) (Fin.snoc x.1 0) = extendZero r x.1
    rw [extendZero_succ _ (by simp)]
    congr 1
    funext i
    simp

/-- The spaces of bordisms embedded in `ℝ^r × ℝ^d` increase with `r`: a family embedded in
`ℝ^r × ℝ^d` is, as a subset of `ℝ^∞ × ℝ^d × |Δ^l|_e`, also a family embedded in `ℝ^r' × ℝ^d`
for every `r' ≥ r`. -/
theorem PBordSimplex.exists_toInf_image_eq {r' : ℕ} (h : r ≤ r') (σ : PBordSimplex r n d k l) :
    ∃ τ : PBordSimplex r' n d k l, τ.I = σ.I ∧ Total.toInf '' τ.M = Total.toInf '' σ.M := by
  induction r', h using Nat.le_induction with
  | base => exact ⟨σ, rfl, rfl⟩
  | succ r' _ ih =>
    obtain ⟨τ, hI, hM⟩ := ih
    exact ⟨τ.stabilize, hI, τ.toInf_image_stabilize.trans hM⟩

/-- An `l`-simplex of the level `k` of the space of `n`-dimensional bordisms embedded in
`ℝ^∞ × ℝ^d`: intervals `I` and a subset `M` of `ℝ^∞ × ℝ^d × |Δ^l|_e` which, for some `r`, is the
image under extension by zero of the manifold of an `l`-simplex of the level `k` of the space of
bordisms embedded in `ℝ^r × ℝ^d` with the intervals `I`. -/
def StablePBordSimplex (n d : ℕ) (k : Fin d → ℕ) (l : ℕ) : Type :=
  {p : (∀ i : Fin d, IntSimplex (k i) l) × Set (TotalInf d l) //
    ∃ (r : ℕ) (σ : PBordSimplex r n d k l), σ.I = p.1 ∧ Total.toInf '' σ.M = p.2}

namespace StablePBordSimplex

/-- The spatial structure map: the intervals are restricted along the map of extended simplices
induced by `f`, and the manifold is replaced by its preimage. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (p : StablePBordSimplex n d k l) :
    StablePBordSimplex n d k m :=
  ⟨(fun i => (p.1.1 i).spatial f, TotalInf.map f ⁻¹' p.1.2), by
    obtain ⟨r, σ, hI, hM⟩ := p.2
    refine ⟨r, σ.spatial f, ?_, ?_⟩
    · rw [← hI]
      rfl
    · rw [← hM]
      exact Total.toInf_image_preimage_map f σ.M⟩

/-- The simplicial structure map: intervals are selected along the monotone maps `g i`, and the
manifold is cut down to its part over the box spanned by the selected intervals. -/
def reindex (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StablePBordSimplex n d k l) :
    StablePBordSimplex n d k' l :=
  ⟨(fun i => (p.1.1 i).reindex (g i),
      p.1.2 ∩ Prod.snd ⁻¹' boxFamily fun i => (p.1.1 i).reindex (g i)), by
    obtain ⟨r, σ, hI, hM⟩ := p.2
    refine ⟨r, σ.reindex g, ?_, ?_⟩
    · rw [← hI]
      rfl
    · rw [← hM, ← hI]
      exact Total.toInf_image_inter σ.M _⟩

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (p : StablePBordSimplex n d k l) : p.spatial id = p := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_id (p.1.1 i)) ?_)
  ext x
  change TotalInf.map id x ∈ p.1.2 ↔ x ∈ p.1.2
  have : TotalInf.map (id : Fin (l + 1) → Fin (l + 1)) x = x := by
    obtain ⟨v, t, s⟩ := x
    simp [TotalInf.map, ExtSimplex.map_id]
  rw [this]

/-- The spatial structure map of a composite is the composite of the spatial structure maps. -/
theorem spatial_comp {l' : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (l' + 1))
    (p : StablePBordSimplex n d k l') : p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.spatial_comp f g (p.1.1 i)) ?_)
  ext x
  change TotalInf.map (g ∘ f) x ∈ p.1.2 ↔ TotalInf.map g (TotalInf.map f x) ∈ p.1.2
  have : TotalInf.map (g ∘ f) x = TotalInf.map g (TotalInf.map f x) := by
    obtain ⟨v, t, s⟩ := x
    simp [TotalInf.map, ExtSimplex.map_comp]
  rw [this]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : StablePBordSimplex n d k l) : p.reindex (fun _ => OrderHom.id) = p := by
  obtain ⟨r, σ, hI, hM⟩ := p.2
  refine Subtype.ext (Prod.ext rfl ?_)
  ext x
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [← hM] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact hI ▸ σ.subset_box y hy

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {k'' : Fin d → ℕ} (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i : Fin d, Fin (k'' i + 1) →o Fin (k' i + 1)) (p : StablePBordSimplex n d k l) :
    (p.reindex g).reindex h = p.reindex fun i => (g i).comp (h i) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  ext x
  constructor
  · rintro ⟨⟨hx, -⟩, hbox⟩
    exact ⟨hx, hbox⟩
  · rintro ⟨hx, hbox⟩
    exact ⟨⟨hx, boxFamily_reindex_subset (fun i => (p.1.1 i).reindex (g i)) h hbox⟩, hbox⟩

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (m + 1) → Fin (l + 1))
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) (p : StablePBordSimplex n d k l) :
    (p.reindex g).spatial f = (p.spatial f).reindex g :=
  Subtype.ext (Prod.ext rfl rfl)

end StablePBordSimplex

/-- The `d`-uple simplicial space of `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`; for
`d = n` this is the `n`-fold simplicial space `PBord_n` of Calaque and Scheimbauer.  An
`l`-simplex of its level `(k_1, …, k_d)` is a family of bordisms over `|Δ^l|_e` embedded in
`ℝ^r × ℝ^d` for some `r`, regarded as a family in `ℝ^∞ × ℝ^d` by extending vectors by zero.
The structure maps are those of the spaces of bordisms embedded in `ℝ^r × ℝ^d`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.45 ; calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: the homotopy colimit over the finite-dimensional subspaces V of ℝ^∞ is formed as the union, inside ℝ^∞, of the increasing chain of the spaces for V = ℝ^r, which is cofinal. -/
def PBord (n d : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => StablePBordSimplex n d (fun i => (K.unop i).len) L.unop.len
      map := fun f => TypeCat.ofHom (StablePBordSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact StablePBordSimplex.spatial_id p
      map_comp := fun f g => by
        ext p : 3
        exact StablePBordSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p }
  map g :=
    { app := fun L => TypeCat.ofHom (StablePBordSimplex.reindex fun i => (g.unop i).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact (StablePBordSimplex.spatial_reindex f.unop.toOrderHom
          (fun i => (g.unop i).toOrderHom) p).symm }
  map_id K := by
    ext L p : 4
    exact StablePBordSimplex.reindex_id p
  map_comp g h := by
    ext L p : 4
    exact (StablePBordSimplex.reindex_comp (fun i => (g.unop i).toOrderHom)
      (fun i => (h.unop i).toOrderHom) p).symm

namespace PBord

variable {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The intervals of a simplex of the space of bordisms: in each box direction `i`, a family
over the extended simplex of ordered closed intervals. -/
def intervals (p : ((PBord n d).obj K).obj L) (i : Fin d) :
    IntSimplex (K.unop i).len L.unop.len :=
  p.1.1 i

/-- The total space of a simplex of the space of bordisms: the subset of `ℝ^∞ × ℝ^d × |Δ^l|_e`
formed by the manifolds of the family. -/
def total (p : ((PBord n d).obj K).obj L) : Set (TotalInf d L.unop.len) :=
  p.1.2

/-- A simplex of the space of bordisms is determined by its intervals and its total space. -/
theorem ext {p q : ((PBord n d).obj K).obj L} (hI : intervals p = intervals q)
    (hM : total p = total q) : p = q :=
  Subtype.ext (Prod.ext hI hM)

end PBord

end HigherBord
