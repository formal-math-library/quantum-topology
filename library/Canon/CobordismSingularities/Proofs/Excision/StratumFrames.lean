import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.CobordismSingularities.Proofs.Excision.FrameVectors

/-!
# The double and the frames of a stratum, read from its graph

The double of a stratum is the set of the points whose folded point is a point of the graph.  At a
folded point the graph gives one label and, for each basis vector, one tangent vector which the
framing takes to it; all of these move continuously with the point of the double.

## Main definitions

* `CobordismSingularities.Excision.graphPoints G`, `foldPre c A`: the points of a graph, and the
  points folded into a set.
* `CobordismSingularities.Excision.IsFrameAt G q v`: the label and the frame at a point.

## Main results

* `CobordismSingularities.Excision.exists_double`: the union of the parts of a stratum is the
  orthant of one symmetric double.
* `CobordismSingularities.Excision.exists_frames`: continuous frames on the double.
-/

open Bundle Filter Set HigherBord
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {r n j c l m : ℕ} {L : Type} {K : Fin n → ℕ}

/-- The points of a graph. -/
def graphPoints {A W : Type*} (G : Set ((TotalInf n l × A) × W)) : Set (TotalInf n l) :=
  (fun z ↦ z.1.1) '' G

/-- The points which fold into a set. -/
def foldPre (c : ℕ) (A : Set (TotalInf n l)) : Set (TotalInf n l) :=
  {x | (fold c x.1, x.2) ∈ A}

/-- The points of a union of graphs. -/
theorem graphPoints_iUnion {A W : Type*} {ι : Sort*} (G : ι → Set ((TotalInf n l × A) × W)) :
    graphPoints (⋃ β, G β) = ⋃ β, graphPoints (G β) :=
  image_iUnion

/-- A symmetric family contains the points with the same absolute values. -/
theorem mem_of_abs_eq {M : Set (Total r n l)} (h : IsWallSymmetric M c)
    {x : Total r n l} (hx : x ∈ M) (y : Fin r → ℝ) (hle : ∀ p : Fin r, c ≤ (p : ℕ) → y p = x.1 p)
    (habs : ∀ p : Fin r, |y p| = |x.1 p|) : (y, x.2) ∈ M := by
  classical
  suffices key : ∀ T : Finset (Fin r),
      ((fun p ↦ if p ∈ T then y p else x.1 p), x.2) ∈ M by
    simpa using key Finset.univ
  intro T
  induction T using Finset.induction with
  | empty => simpa using hx
  | insert p T hp ih =>
    rcases abs_eq_abs.1 (habs p) with e | e
    · convert ih using 2
      funext q
      rcases eq_or_ne q p with rfl | hq <;> simp [*]
    · by_cases hpc : (p : ℕ) < c
      · convert h _ ih p hpc using 2
        funext q
        rcases eq_or_ne q p with rfl | hq <;> simp [*]
      · convert ih using 2
        funext q
        rcases eq_or_ne q p with rfl | hq
        · simp [hp, hle q (not_lt.1 hpc)]
        · simp [*]

variable {σ : PBordSimplex r (n - j) n K l} {G : Set (StratumGraph n j L l)}

/-- Over a point of the orthant the graph has a vector for each vertical one. -/
theorem graphPoints_eq (hG : IsFramedGraph σ c G) :
    graphPoints G = Total.toInf '' {x ∈ σ.M | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p} := by
  obtain ⟨F, -, -, rfl⟩ := hG
  ext q
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p.1.1, ⟨p.2.1.1, p.2.2⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hpos⟩, rfl⟩
    exact ⟨_, ⟨⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hpos⟩, rfl⟩, rfl⟩

/-- A symmetric family is the preimage of its part in the orthant under folding. -/
theorem toInf_image_eq_foldPre_orthant {M : Set (Total r n l)} (hsym : IsWallSymmetric M c) :
    Total.toInf '' M =
      foldPre c (Total.toInf '' {x ∈ M | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p}) := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(fun p ↦ if (p : ℕ) < c then |x.1 p| else x.1 p, x.2),
      ⟨mem_of_abs_eq hsym hx _ (fun p hp ↦ if_neg (not_lt.2 hp)) fun p ↦ ?_,
        fun p hp ↦ by simp [hp]⟩, Prod.ext (funext fun p ↦ ?_) rfl⟩
    · split_ifs <;> simp
    · show extendZero r _ p = fold c (extendZero r x.1) p
      simp only [fold, extendZero]
      split_ifs <;> simp
  · rintro ⟨a, ⟨ha, -⟩, haq⟩
    have hcoord : ∀ p, extendZero r a.1 p = fold c q.1 p :=
      fun p ↦ congrFun (congrArg Prod.fst haq) p
    have h2 : a.2 = q.2 := congrArg Prod.snd haq
    refine ⟨(fun p : Fin r ↦ q.1 p, a.2), mem_of_abs_eq hsym ha _ (fun p hp ↦ ?_) (fun p ↦ ?_),
      Prod.ext (funext fun p ↦ ?_) h2⟩
    · have := hcoord p
      simp only [fold, if_neg (not_lt.2 hp), extendZero, dif_pos p.2] at this
      exact this.symm
    · have := hcoord p
      simp only [fold, extendZero, dif_pos p.2] at this
      simp only [Fin.eta] at this
      rw [this]
      split_ifs <;> simp
    · show extendZero r _ p = q.1 p
      by_cases hp : p < r
      · exact dif_pos hp
      · have := hcoord p
        simp only [fold, extendZero, dif_neg hp] at this ⊢
        split_ifs at this
        · exact (abs_eq_zero.1 this.symm).symm
        · exact this

/-- **The double is read from the graph**: its points are those that fold to points of the
graph. -/
theorem toInf_image_eq_foldPre (hsym : IsWallSymmetric σ.M c) (hG : IsFramedGraph σ c G) :
    Total.toInf '' σ.M = foldPre c (graphPoints G) := by
  rw [graphPoints_eq hG]
  exact toInf_image_eq_foldPre_orthant hsym

/-- The parts of a stratum are together the orthant of one double. -/
theorem exists_double {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) :
    ∃ (r : ℕ) (τ : PBordSimplex r (n - j) n K l), τ.I = I ∧ IsWallSymmetric τ.M c ∧
      IsFramedGraph τ c (⋃ β, G β) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  obtain ⟨τ, hI, hM⟩ := PBordSimplex.exists_iUnion I σ (fun β ↦ (hσ β).1) hdisj
  refine ⟨r, τ, hI, fun x hx p hp ↦ ?_,
    IsFramedGraph.iUnion σ (fun β ↦ (hσ β).1) hdisj τ hM G fun β ↦ (hσ β).2.2⟩
  rw [hM] at hx ⊢
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨β, (hσ β).2.1 x hβ p hp⟩

/-- Different parts of a stratum have different points. -/
theorem disjoint_graphPoints {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) :
    Pairwise (Function.onFun Disjoint fun β ↦ graphPoints (G β)) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  intro β γ hne
  show Disjoint (graphPoints (G β)) (graphPoints (G γ))
  rw [graphPoints_eq (hσ β).2.2, graphPoints_eq (hσ γ).2.2,
    Set.disjoint_image_iff Total.toInf_injective]
  exact (hdisj hne).mono (sep_subset _ _) (sep_subset _ _)

/-- At the point `q` the graph has the label `v.1` and takes, for `d < n - j`, the vector `v.2 d`
to the basis vector `d`; the other vectors are zero. -/
def IsFrameAt (G : Set (StratumGraph n j L l)) (q : TotalInf n l)
    (v : WithDiscreteTopology L × (Fin n → Canon.Bordism.Ambient n)) : Prop :=
  (∃ z ∈ G, z.1.1 = q ∧ z.2.proj = v.1) ∧
    ∀ d : Fin n, if hd : (d : ℕ) < n - j then
        ((q, v.2 d), ⟨v.1, EuclideanSpace.single (⟨d, hd⟩ : Fin (n - j)) (1 : ℝ)⟩) ∈ G
      else v.2 d = 0

/-- A frame in a larger graph. -/
theorem IsFrameAt.mono {G' : Set (StratumGraph n j L l)} {q : TotalInf n l}
    {v : WithDiscreteTopology L × (Fin n → Canon.Bordism.Ambient n)} (h : IsFrameAt G q v)
    (hG : G ⊆ G') : IsFrameAt G' q v := by
  obtain ⟨⟨z, hz, hzq⟩, hd⟩ := h
  refine ⟨⟨z, hG hz, hzq⟩, fun d ↦ ?_⟩
  have := hd d
  split_ifs with hd'
  · rw [dif_pos hd'] at this
    exact hG this
  · rwa [dif_neg hd'] at this

/-- A point of the orthant with the frame at it. -/
theorem IsFrameAt.unique (hG : IsFramedGraph σ c G) {q : TotalInf n l}
    {v v' : WithDiscreteTopology L × (Fin n → Canon.Bordism.Ambient n)} (h : IsFrameAt G q v)
    (h' : IsFrameAt G q v') : v = v' := by
  obtain ⟨F, -, hlin, rfl⟩ := hG
  have key : ∀ p p' : cornerBundle σ.M c, p.1.1.toInf = q → p'.1.1.toInf = q →
      (F p).proj = (F p').proj ∧ ((F p).snd = (F p').snd → p = p') := by
    intro p p' hp hp'
    have e : p'.1.1 = p.1.1 := Total.toInf_injective (hp'.trans hp.symm)
    obtain ⟨a, f, hf⟩ := hlin p.1.1 p.2.1.1 p.2.2
    rw [hf p rfl, hf p' e]
    refine ⟨rfl, fun hsnd ↦ Subtype.ext (Prod.ext e.symm ?_)⟩
    exact congrArg Subtype.val (f.injective hsnd)
  obtain ⟨⟨_, ⟨p, rfl⟩, hp, hpa⟩, hd⟩ := h
  obtain ⟨⟨_, ⟨p', rfl⟩, hp', hpa'⟩, hd'⟩ := h'
  refine Prod.ext (hpa.symm.trans ((key p p' hp hp').1.trans hpa')) (funext fun d ↦ ?_)
  have h1 := hd d
  have h2 := hd' d
  split_ifs at h1 h2 with hdn
  · obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have hab : a = b := (key a b (congrArg (fun z : StratumGraph n j L l ↦ z.1.1) ha :)
        (congrArg (fun z : StratumGraph n j L l ↦ z.1.1) hb :)).2
      ((congrArg (fun z : StratumGraph n j L l ↦ z.2.snd) ha).trans
        (congrArg (fun z : StratumGraph n j L l ↦ z.2.snd) hb).symm :)
    subst hab
    exact (congrArg (fun z : StratumGraph n j L l ↦ z.1.2) (ha.symm.trans hb) :)
  · rw [h1, h2]

/-- The folded point, in `ℝ^r`. -/
def foldPoint (c : ℕ) (x : Total r n l) : Total r n l :=
  (fun p ↦ if (p : ℕ) < c then |x.1 p| else x.1 p, x.2)

/-- Folding is continuous. -/
theorem continuous_foldPoint (c : ℕ) : Continuous (foldPoint (r := r) (n := n) (l := l) c) := by
  refine (continuous_pi fun p ↦ ?_).prodMk continuous_snd
  split_ifs
  · exact ((continuous_apply p).comp continuous_fst).abs
  · exact (continuous_apply p).comp continuous_fst

/-- Folding in `ℝ^r` is folding in `ℝ^∞`. -/
theorem toInf_foldPoint (c : ℕ) (x : Total r n l) :
    (foldPoint c x).toInf = (fold c x.toInf.1, x.toInf.2) :=
  Prod.ext (funext fun p ↦ by
    show extendZero r _ p = fold c (extendZero r x.1) p
    simp only [fold, extendZero]
    split_ifs with h₁ h₂ <;> simp [foldPoint, *]) rfl

/-- The folded point of a point of a symmetric family is in its orthant. -/
theorem foldPoint_mem (hsym : IsWallSymmetric σ.M c) {x : Total r n l} (hx : x ∈ σ.M) :
    foldPoint c x ∈ σ.M ∧ ∀ p : Fin r, (p : ℕ) < c → 0 ≤ (foldPoint c x).1 p :=
  ⟨mem_of_abs_eq hsym hx _ (fun p hp ↦ if_neg (not_lt.2 hp)) fun p ↦ by
    split_ifs <;> simp, fun p hp ↦ by simp [foldPoint, hp]⟩

/-- **Frames on the double.**  Every point of the double has a frame at its folded point, which
moves continuously; at points of the orthant its vectors are independent and vertical. -/
theorem exists_frames (hsym : IsWallSymmetric σ.M c) (hG : IsFramedGraph σ c G) :
    ∃ v : σ.M → WithDiscreteTopology L × (Fin n → Canon.Bordism.Ambient n),
      Continuous v ∧ (∀ x, IsFrameAt G (foldPoint c x.1).toInf (v x)) ∧
      ∀ x : σ.M, ∃ w : Fin (n - j) → verticalSpace σ.M (foldPoint c x.1),
        LinearIndependent ℝ w ∧ ∀ (d : Fin (n - j)) (hd : (d : ℕ) < n),
          (v x).2 ⟨d, hd⟩ = (extendZero r (w d).1.1, (w d).1.2) := by
  obtain ⟨F, hF, hlin, rfl⟩ := hG
  choose a e he using fun x : σ.M ↦
    hlin (foldPoint c x.1) (foldPoint_mem hsym x.2).1 (foldPoint_mem hsym x.2).2
  let w : σ.M → ∀ d : Fin n, (Fin r → ℝ) × (Fin n → ℝ) := fun x d ↦
    if hd : (d : ℕ) < n - j then ((e x).symm (EuclideanSpace.single ⟨d, hd⟩ (1 : ℝ))).1 else 0
  let q : ∀ (x : σ.M) (d : Fin n), cornerBundle σ.M c := fun x d ↦
    ⟨(foldPoint c x.1, w x d), ⟨(foldPoint_mem hsym x.2).1, by
      simp only [w]
      split_ifs
      · exact Subtype.mem _
      · exact Submodule.zero_mem _⟩, (foldPoint_mem hsym x.2).2⟩
  let q₀ : σ.M → cornerBundle σ.M c := fun x ↦
    ⟨(foldPoint c x.1, 0), ⟨(foldPoint_mem hsym x.2).1, Submodule.zero_mem _⟩,
      (foldPoint_mem hsym x.2).2⟩
  have hproj : ∀ x p, p.1.1 = foldPoint c x.1 → (F p).proj = a x := fun x p hp ↦ by
    rw [he x p hp]
  have hfold : Continuous fun x : σ.M ↦ foldPoint c x.1 :=
    (continuous_foldPoint c).comp continuous_subtype_val
  have hcoe : Continuous fun z : TotalSpace (EuclideanSpace ℝ (Fin (n - j)))
      (Bundle.Trivial (WithDiscreteTopology L) (EuclideanSpace ℝ (Fin (n - j)))) ↦
        (z.proj, z.snd) :=
    (Bundle.Trivial.isInducing_toProd _ _).continuous
  have ha : Continuous a :=
    ((continuous_fst.comp hcoe).comp (hF.comp
      ((hfold.prodMk continuous_const).subtype_mk _))).congr fun x ↦ hproj x (q₀ x) rfl
  have hw : ∀ d, Continuous fun x ↦ w x d := fun d ↦ by
    by_cases hd : (d : ℕ) < n - j
    · refine continuous_preimage_framing σ (fun p ↦ (F p).snd)
        ((continuous_snd.comp hcoe).comp hF) (fun x hx hpos ↦ ?_) _ hfold _
        (fun x ↦ (q x d).2) (EuclideanSpace.single (⟨d, hd⟩ : Fin (n - j)) (1 : ℝ)) fun x ↦ ?_
      · obtain ⟨a', e', he'⟩ := hlin x hx hpos
        exact ⟨e'.toLinearMap, e'.injective, fun p hp ↦ by rw [he' p hp]; rfl⟩
      · rw [he x ⟨_, (q x d).2⟩ rfl]
        show e x ⟨w x d, _⟩ = _
        simp only [w, dif_pos hd, Subtype.coe_eta, LinearEquiv.apply_symm_apply]
    · simp only [w, dif_neg hd]
      exact continuous_const
  let v : σ.M → WithDiscreteTopology L × (Fin n → Canon.Bordism.Ambient n) := fun x ↦
    (a x, fun d ↦ (extendZero r (w x d).1, (w x d).2))
  refine ⟨v, ha.prodMk (continuous_pi fun d ↦ ?_), fun x ↦ ⟨⟨_, ⟨q₀ x, rfl⟩, rfl,
    hproj x (q₀ x) rfl⟩, fun d ↦ ?_⟩, fun x ↦ ?_⟩
  · refine Continuous.prodMk (continuous_pi fun p ↦ ?_) (continuous_snd.comp (hw d))
    simp only [extendZero]
    split_ifs with hp
    · exact (continuous_apply _).comp (continuous_fst.comp (hw d))
    · exact continuous_const
  · split_ifs with hd
    · refine ⟨q x d, Prod.ext rfl ((he x (q x d) rfl).trans ?_)⟩
      refine TotalSpace.mk_inj.2 ?_
      show e x ⟨w x d, _⟩ = _
      simp only [w, dif_pos hd, Subtype.coe_eta, LinearEquiv.apply_symm_apply]
    · simp only [v, w, dif_neg hd]
      exact Prod.ext (funext fun p ↦ by simp [extendZero]) rfl
  · refine ⟨fun d ↦ (e x).symm (EuclideanSpace.single d (1 : ℝ)), ?_, fun d hd ↦ ?_⟩
    · convert ((EuclideanSpace.basisFun (Fin (n - j)) ℝ).toBasis.map (e x).symm).linearIndependent
        using 1
      funext d
      simp
      rfl
    · have : w x ⟨d, hd⟩ = ((e x).symm (EuclideanSpace.single d (1 : ℝ))).1 := dif_pos d.2
      simp only [v, this]

end CobordismSingularities.Excision
