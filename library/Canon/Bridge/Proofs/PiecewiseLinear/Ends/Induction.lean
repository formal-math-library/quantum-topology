import Canon.Bridge.Proofs.PiecewiseLinear.Ends.DerivedLink
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Split
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Mathlib.Data.Prod.Lex

/-!
# Levels in a cone over a surface

A connected level which separates the vertex of a cone from the base has Euler characteristic at
most that of the base, and when it has that one the side of the vertex is a cone over it; a
connected level which separates nothing and is a sphere bounds a ball.  This is an induction on
the weight from the level in normal form, from a base which is a sphere, from the moves which
lower the weight and from the discarding of a ball at a saddle.

* `Canon.Ends.NormalCase`, `SphereBase`, `HasStep`, `SaddleDiscard`: what the induction uses.
* `Canon.Ends.conclusion_of_levelSurface`: the induction.
-/

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]

/-- What is to be shown of a connected level. -/
def Conclusion (K₀ K : SimplicialComplex ℝ E) (v : E) (P : E → ℝ) (pos : Prop)
    (hK₀ : K₀.faces.Finite) (hK : K.faces.Finite) : Prop :=
  (pos → eulerChar (levelSurface K P hK) ≤ eulerChar (baseTriangles K₀ v hK₀) ∧
    (eulerChar (levelSurface K P hK) = eulerChar (baseTriangles K₀ v hK₀) → IsConeLike K v P)) ∧
  (¬ pos → eulerChar (levelSurface K P hK) = 2 →
    IsPLCell 2 (nonnegSet K P) (levelSet K P))

/-- The conclusion holds for connected levels in normal form. -/
def NormalCase (K₀ : SimplicialComplex ℝ E) (v : E) : Prop :=
  ∀ (hK₀ : IsConeOnSurface K₀ v) (K : SimplicialComplex ℝ E) (P : E → ℝ) (pos : Prop)
    (h : IsSignedSubdivision K₀ K v P pos), eulerChar (baseTriangles K₀ v hK₀.finite) ≠ 2 →
    IsNormal K₀ K v P → TriangleSurface.IsConnected (levelSurface K P h.finite) →
      Conclusion K₀ K v P pos hK₀.finite h.finite

/-- Over a sphere connected sphere levels bound balls, or cones at the vertex. -/
def SphereBase (K₀ : SimplicialComplex ℝ E) (v : E) : Prop :=
  ∀ (hK₀ : IsConeOnSurface K₀ v) (K : SimplicialComplex ℝ E) (P : E → ℝ) (pos : Prop)
    (h : IsSignedSubdivision K₀ K v P pos), eulerChar (baseTriangles K₀ v hK₀.finite) = 2 →
    TriangleSurface.IsConnected (levelSurface K P h.finite) →
    eulerChar (levelSurface K P h.finite) = 2 →
      (pos → IsConeLike K v P) ∧ (¬ pos → IsPLCell 2 (nonnegSet K P) (levelSet K P))

/-- A level not in normal form has the regions of one with smaller weight or a saddle away from
one. -/
def HasStep (K₀ : SimplicialComplex ℝ E) (v : E) : Prop :=
  ∀ (hK₀ : IsConeOnSurface K₀ v) (K : SimplicialComplex ℝ E) (P : E → ℝ) (pos : Prop)
    (h : IsSignedSubdivision K₀ K v P pos),
    TriangleSurface.IsConnected (levelSurface K P h.finite) → ¬ IsNormal K₀ K v P →
    ∃ (K' : SimplicialComplex ℝ E) (P' : E → ℝ) (h' : IsSignedSubdivision K₀ K' v P' pos),
      SameRegions K₀ K v P K' P' ∧
      eulerChar (levelSurface K' P' h'.finite) = eulerChar (levelSurface K P h.finite) ∧
      TriangleSurface.IsConnected (levelSurface K' P' h'.finite) ∧
      (weight K₀ K' v P' hK₀.finite h'.finite < weight K₀ K v P hK₀.finite h.finite ∨
        ∃ u, IsSaddle K₀ K' v P' h'.finite u ∧
          weight K₀ K' v (changedSign P' u) hK₀.finite h'.finite <
            weight K₀ K v P hK₀.finite h.finite)

/-- A ball cut off by a saddle can be thrown away. -/
def SaddleDiscard (K₀ : SimplicialComplex ℝ E) (v : E) : Prop :=
  ∀ (_ : IsConeOnSurface K₀ v) (K : SimplicialComplex ℝ E) (P : E → ℝ) (pos : Prop) (u : E)
    (h : IsSignedSubdivision K₀ K v P pos) (r₁ r₂ : Finset E) (B₁ B₂ : E → Prop),
    IsSaddle K₀ K v P h.finite u →
    TriangleSurface.IsConnected (levelSurface K P h.finite) →
    r₁ ∈ starTets h.finite u → r₂ ∈ starTets h.finite u →
    IsTwoSided K v (changedSign P u) h.finite r₁ r₂ B₁ B₂ →
    (∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, B₂ a → B₂ b →
      (0 < changedSign P u a ↔ 0 < changedSign P u b)) →
    IsSignedSubdivision K₀ K v (signedBy (changedSign P u) B₂) False →
    TriangleSurface.IsConnected (levelSurface K (signedBy (changedSign P u) B₂) h.finite) →
    eulerChar (levelSurface K (signedBy (changedSign P u) B₂) h.finite) = 2 →
    IsPLCell 2 (nonnegSet K (signedBy (changedSign P u) B₂))
      (levelSet K (signedBy (changedSign P u) B₂)) →
      SameRegions K₀ K v P K (signedBy (changedSign P u) B₁)

variable [FiniteDimensional ℝ E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop}

omit [LinearOrder E] [FiniteDimensional ℝ E] in
/-- The sign of the base may be put in other words. -/
theorem IsSignedSubdivision.congr (h : IsSignedSubdivision K₀ K v P pos) {pos' : Prop}
    (hp : pos ↔ pos') : IsSignedSubdivision K₀ K v P pos' where
  finite := h.finite
  subdivision := h.subdivision
  ne_zero := h.ne_zero
  vertex_neg := h.vertex_neg
  base_sign s hs w hw hwB := (h.base_sign s hs w hw hwB).trans hp

omit [FiniteDimensional ℝ E] in
/-- The base has Euler characteristic at most two. -/
theorem IsConeOnSurface.eulerChar_baseTriangles_le (hK₀ : IsConeOnSurface K₀ v) :
    eulerChar (baseTriangles K₀ v hK₀.finite) ≤ 2 := by
  simpa [hK₀.boundary_eq] using
    eulerChar_le hK₀.isSurface.card_eq hK₀.isSurface.degree_le hK₀.isConnected

omit [FiniteDimensional ℝ E] in
/-- A vertex of the subdivision in the base. -/
theorem exists_base_vertex (hK₀ : IsConeOnSurface K₀ v) (hsub : IsSubdivision K K₀) :
    ∃ b, ({b} : Finset E) ∈ K.faces ∧ b ∈ baseSet K₀ v := by
  classical
  obtain ⟨t, ht⟩ := hK₀.isConnected.1
  simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset] at ht
  obtain ⟨b, hb⟩ := K₀.nonempty_of_mem_faces ht.1
  exact ⟨b, singleton_mem_of_isSubdivision hsub
    (K₀.down_closed ht.1 (Finset.singleton_subset_iff.2 hb) (Finset.singleton_nonempty b)),
    mem_biUnion (show t ∈ {s ∈ K₀.faces | v ∉ s} from ⟨ht.1, ht.2.1⟩) (subset_convexHull ℝ _ hb)⟩

/-- The two new levels at a saddle give the conclusion, the second being cut off. -/
theorem conclusion_of_split (hK₀ : IsConeOnSurface K₀ v) (hdiscard : SaddleDiscard K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos) {u : E} (hs : IsSaddle K₀ K v P h.finite u)
    (hconn : TriangleSurface.IsConnected (levelSurface K P h.finite)) {r₁ r₂ : Finset E}
    {B₁ B₂ : E → Prop} (hr₁ : r₁ ∈ starTets h.finite u) (hr₂ : r₂ ∈ starTets h.finite u)
    (hT : IsTwoSided K v (changedSign P u) h.finite r₁ r₂ B₁ B₂)
    (hout : ∀ q ∈ topFaces h.finite 3, Relation.ReflTransGen
      (Linked (topFaces h.finite 3) (posVertices K (changedSign P u) h.finite)) q r₁ →
        ∀ w ∈ q, ¬ B₂ w)
    {b₀ : E} (hb₀ : {b₀} ∈ K.faces) (hb₀B : b₀ ∈ baseSet K₀ v)
    (hp₁ : B₁ b₀ ↔ pos) (hp₂ : ¬ B₂ b₀)
    (hc₁ : Conclusion K₀ K v (signedBy (changedSign P u) B₁) pos hK₀.finite h.finite)
    (hc₂ : eulerChar (levelSurface K (signedBy (changedSign P u) B₂) h.finite) = 2 →
      IsPLCell 2 (nonnegSet K (signedBy (changedSign P u) B₂))
        (levelSet K (signedBy (changedSign P u) B₂))) :
    Conclusion K₀ K v P pos hK₀.finite h.finite := by
  have h' := h.changedSign hs.ne_vertex hs.notMem_baseSet
  have h₁ := (hT.signed h' hK₀ hb₀ hb₀B).congr hp₁
  have h₂ := ((hT.symm h').signed h' hK₀ hb₀ hb₀B).congr (iff_false_intro hp₂)
  have hl₁ := hT.isConnected_levelSurface h'
  have hl₂ := (hT.symm h').isConnected_levelSurface h'
  have hsum := (hs.eulerChar_eq hK₀ h).symm.trans (hT.eulerChar_eq h')
  have hle₁ := h₁.eulerChar_levelSurface_le hK₀ hl₁
  have hle₂ := h₂.eulerChar_levelSurface_le hK₀ hl₂
  have hR : eulerChar (levelSurface K (signedBy (changedSign P u) B₂) h.finite) = 2 →
      SameRegions K₀ K v P K (signedBy (changedSign P u) B₁) := fun he ↦
    hdiscard hK₀ K P pos u h r₁ r₂ B₁ B₂ hs hconn hr₁ hr₂ hT
      (fun s hs' a ha b hb hBa hBb ↦
        hT.sameSign_of_forall_not h' hK₀ hout hs' ha hb hBa hBb) h₂ hl₂ he (hc₂ he)
  refine ⟨fun hp ↦ ?_, fun hp he ↦ ?_⟩
  · obtain ⟨hχ₁, hcone⟩ := hc₁.1 hp
    refine ⟨by linarith, fun he ↦ ?_⟩
    exact IsConeLike.of_sameRegions hK₀ h₁ (hR (by linarith))
      ((isConnected_levelSurface_iff hK₀ h₁).1 hl₁).nonempty (hcone (by linarith))
  · exact IsPLCell.of_sameRegions (hR (by linarith)) (hc₁.2 hp (by linarith))

/-- Every connected level gives the conclusion, by induction on the weight. -/
theorem conclusion_of_levelSurface (hK₀ : IsConeOnSurface K₀ v) (hnormal : NormalCase K₀ v)
    (hsphere : SphereBase K₀ v) (hstep : HasStep K₀ v) (hdiscard : SaddleDiscard K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos)
    (hconn : TriangleSurface.IsConnected (levelSurface K P h.finite)) :
    Conclusion K₀ K v P pos hK₀.finite h.finite := by
  generalize hw : weight K₀ K v P hK₀.finite h.finite = n
  induction n using WellFoundedLT.induction generalizing K P pos with
  | _ n ih =>
  subst hw
  by_cases hL : eulerChar (baseTriangles K₀ v hK₀.finite) = 2
  · exact ⟨fun hp ↦ ⟨hL ▸ h.eulerChar_levelSurface_le hK₀ hconn,
      fun he ↦ (hsphere hK₀ K P pos h hL hconn (he.trans hL)).1 hp⟩,
      fun hp he ↦ (hsphere hK₀ K P pos h hL hconn he).2 hp⟩
  by_cases hn : IsNormal K₀ K v P
  · exact hnormal hK₀ K P pos h hL hn hconn
  have hLlt := lt_of_le_of_ne hK₀.eulerChar_baseTriangles_le hL
  obtain ⟨K', P', h', hR, hχ, hconn', hdown⟩ := hstep hK₀ K P pos h hconn hn
  have hne' := ((isConnected_levelSurface_iff hK₀ h').1 hconn').nonempty
  suffices hc : Conclusion K₀ K' v P' pos hK₀.finite h'.finite by
    refine ⟨fun hp ↦ ⟨hχ ▸ (hc.1 hp).1, fun he ↦ ?_⟩, fun hp he ↦ ?_⟩
    · exact IsConeLike.of_sameRegions hK₀ h' hR hne' ((hc.1 hp).2 (hχ.trans he))
    · exact IsPLCell.of_sameRegions hR (hc.2 hp (hχ.trans he))
  rcases hdown with hlt | ⟨u, hs, hlt⟩
  · exact ih _ hlt h' hconn' rfl
  have h'' := h'.changedSign hs.ne_vertex hs.notMem_baseSet
  have hχ' := hs.eulerChar_eq hK₀ h'
  rcases hs.isConnected_or hK₀ h' hconn' with hc | ⟨r₁, hr₁, r₂, hr₂, hm₁, hm₂, hne, hall⟩
  · have hle := h''.eulerChar_levelSurface_le hK₀ hc
    have hc' := ih _ hlt h'' hc rfl
    refine ⟨fun hp ↦ ?_, fun _ he ↦ ?_⟩
    · have := (hc'.1 hp).1
      exact ⟨by linarith, fun he ↦ by linarith⟩
    · exfalso
      linarith
  have hm : ∀ r ∈ starTets h'.finite u, r ∈ topFaces h'.finite 3 := fun r hr ↦
    (Finset.mem_filter.1 hr).1
  obtain ⟨B₁, B₂, hT⟩ := exists_twoSided hK₀ h'' (hm r₁ hr₁) (hm r₂ hr₂) hm₁ hm₂ hne hall
  obtain ⟨b₀, hb₀, hb₀B⟩ := exists_base_vertex hK₀ h'.subdivision
  have hpos : pos ↔ ¬ (B₁ b₀ ↔ B₂ b₀) :=
    ((h''.base_sign {b₀} hb₀ b₀ (Finset.mem_singleton_self _) hb₀B).symm).trans
      (hT.pos_iff {b₀} hb₀ b₀ (Finset.mem_singleton_self _))
  -- each of the two new levels
  have hnew : ∀ {r r' : Finset E} {B B' : E → Prop},
      IsTwoSided K' v (changedSign P' u) h'.finite r r' B B' →
      ∀ {p : Prop}, (B b₀ ↔ p) →
        Conclusion K₀ K' v (signedBy (changedSign P' u) B) p hK₀.finite h'.finite :=
    fun {r r' B B'} hT' {p} hp ↦
      ih _ ((hT'.weight_le h'' hK₀).trans_lt hlt) ((hT'.signed h'' hK₀ hb₀ hb₀B).congr hp)
        (hT'.isConnected_levelSurface h'') rfl
  have hball : ∀ {r r' : Finset E} {B B' : E → Prop},
      IsTwoSided K' v (changedSign P' u) h'.finite r r' B B' → ¬ B b₀ →
      eulerChar (levelSurface K' (signedBy (changedSign P' u) B) h'.finite) = 2 →
      IsPLCell 2 (nonnegSet K' (signedBy (changedSign P' u) B))
        (levelSet K' (signedBy (changedSign P' u) B)) :=
    fun hT' hB ↦ (hnew hT' (iff_false_intro hB)).2 not_false
  have hT' := hT.symm h''
  by_cases h1 : B₁ b₀ <;> by_cases h2 : B₂ b₀
  · -- both separate the vertex from the base
    have hp : ¬ pos := fun hp ↦ hpos.1 hp (iff_of_true h1 h2)
    refine ⟨fun hp' ↦ absurd hp' hp, fun _ he ↦ ?_⟩
    have := (hnew hT (iff_true_intro h1)).1 trivial
    have := (hnew hT' (iff_true_intro h2)).1 trivial
    have hsum := hχ'.symm.trans (hT.eulerChar_eq h'')
    exfalso
    linarith
  · have hp : pos := hpos.2 fun he ↦ h2 (he.1 h1)
    exact conclusion_of_split hK₀ hdiscard h' hs hconn' hr₁ hr₂ hT
      (hT.forall_not_of_base h'' hK₀ hb₀ h1 h2) hb₀ hb₀B (iff_of_true h1 hp) h2
      (hnew hT (iff_of_true h1 hp)) (hball hT' h2)
  · have hp : pos := hpos.2 fun he ↦ h1 (he.2 h2)
    exact conclusion_of_split hK₀ hdiscard h' hs hconn' hr₂ hr₁ hT'
      (hT'.forall_not_of_base h'' hK₀ hb₀ h2 h1) hb₀ hb₀B (iff_of_true h2 hp) h1
      (hnew hT' (iff_of_true h2 hp)) (hball hT h1)
  · have hp : ¬ pos := fun hp ↦ hpos.1 hp (iff_of_false h1 h2)
    rcases hT.forall_not_or h'' hK₀ with hout | hout
    · exact conclusion_of_split hK₀ hdiscard h' hs hconn' hr₁ hr₂ hT hout hb₀ hb₀B
        (iff_of_false h1 hp) h2 (hnew hT (iff_of_false h1 hp)) (hball hT' h2)
    · exact conclusion_of_split hK₀ hdiscard h' hs hconn' hr₂ hr₁ hT' hout hb₀ hb₀B
        (iff_of_false h2 hp) h1 (hnew hT' (iff_of_false h2 hp)) (hball hT h1)

end Canon.Ends
