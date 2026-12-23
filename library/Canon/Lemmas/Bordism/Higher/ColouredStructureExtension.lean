import Canon.Lemmas.Bordism.Higher.FaceRetraction
import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.Bordism.Higher.StructureExtension

/-!
# Structures over a half-space extend from the boundary of a simplex

Structures for the tautological bundles are a contractible choice: structures on the parts over the
closed half-space of `ℝ^∞` that are given over the boundary of a simplex of bordisms extend to the
simplex, once the Euclidean space of the Grassmannian is enlarged.

The structures over the boundary of the simplex are pulled back from the faces along the monotone
retractions of the vertices; where two faces meet they agree.

## Main results

* `HigherBord.StructureExtension.exists_extend_boundary`: the extension.
-/

open Bundle

namespace HigherBord.StructureExtension

section Map

variable {d l : ℕ} {k : Fin d → ℕ} {X F : Type} {E : X → Type}

/-- A map of graph spaces fixes a triple as soon as the map of extended simplices fixes its
parameter. -/
theorem map_eq_self {f : Fin (l + 1) → Fin (l + 1)} {z : GraphInf F E d l}
    (h : ExtSimplex.map f z.1.1.2.2 = z.1.1.2.2) : GraphInf.map f z = z :=
  Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl h)) rfl) rfl

/-- The points and the tangent vectors under the part of a graph over the half-space. -/
theorem image_fst_inter_halfSpace (G : Set (GraphInf F E d l)) :
    Prod.fst '' (G ∩ {z | 0 ≤ z.1.1.1 0}) = Prod.fst '' G ∩ {p | 0 ≤ p.1.1 0} :=
  Set.image_inter_preimage Prod.fst G {p | 0 ≤ p.1.1 0}

/-- The points and the tangent vectors under the preimage of a graph under a map of graph
spaces. -/
theorem image_fst_preimage_map {a : ℕ} (f : Fin (a + 1) → Fin (l + 1))
    (G : Set (GraphInf F E d l)) :
    Prod.fst '' (GraphInf.map f ⁻¹' G) =
      (fun p => (TotalInf.map f p.1, p.2)) ⁻¹' (Prod.fst '' G) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨⟨w, e⟩, hz, hw⟩
    refine ⟨(p, e), ?_, rfl⟩
    change ((TotalInf.map f p.1, p.2), e) ∈ G
    have hw' : w = (TotalInf.map f p.1, p.2) := hw
    rwa [← hw']

/-- The manifold under a graph, read off its points and tangent vectors. -/
theorem support_eq_image_fst (G : Set (GraphInf F E d l)) :
    GraphInf.support F E G = Prod.fst '' (Prod.fst '' G) := by
  rw [Set.image_image]
  rfl

end Map

section Graph

variable {r n d l : ℕ} {k : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- A triple with a given point and vector of `ℝ^r × ℝ^d` lies on the graph of a structured simplex
if and only if the vector is a vertical tangent vector at the point and the structure sends it to
the third entry. -/
theorem mem_graphInf_iff (σ : StrSimplex F E r n d k l)
    (q : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) (e : TotalSpace F E) :
    ((q.1.toInf, (extendZero r q.2.1, q.2.2)), e) ∈ σ.graphInf ↔
      ∃ hq : q ∈ verticalBundle σ.M, σ.total ⟨q, hq⟩ = e := by
  constructor
  · rintro ⟨q', h⟩
    have h1 : q'.1.1 = q.1 := Total.toInf_injective (congrArg (fun z => z.1.1) h)
    have h2 : extendZero r q'.1.2.1 = extendZero r q.2.1 := congrArg (fun z => z.1.2.1) h
    have h3 : q'.1.2.2 = q.2.2 := congrArg (fun z => z.1.2.2) h
    have h4 : q'.1 = q := Prod.ext h1 (Prod.ext (extendZero_injective r h2) h3)
    obtain ⟨q'', hq''⟩ := q'
    subst h4
    exact ⟨hq'', congrArg Prod.snd h⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨⟨q, hq⟩, rfl⟩

/-- The points and the tangent vectors under the graph of a structured simplex form the vertical
tangent bundle of its manifold. -/
theorem image_fst_graphInf (σ : StrSimplex F E r n d k l) :
    Prod.fst '' σ.graphInf =
      (fun q => (q.1.toInf, (extendZero r q.2.1, q.2.2))) '' verticalBundle σ.M := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, q.2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨⟨q, hq⟩, rfl⟩, rfl⟩

/-- A point over the half-space and a vector lie under the part of the graph of a structured simplex
over the half-space if and only if they lie in the vertical tangent bundle. -/
theorem mem_fst_graphInf_iff (σ : StrSimplex F E r n d k l)
    (q : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) (hq : 0 ≤ extendZero r q.1.1 0) :
    (q.1.toInf, (extendZero r q.2.1, q.2.2)) ∈
        Prod.fst '' (σ.graphInf ∩ {z | 0 ≤ z.1.1.1 0}) ↔ q ∈ verticalBundle σ.M := by
  constructor
  · rintro ⟨⟨p, e⟩, ⟨he, -⟩, rfl⟩
    exact ((mem_graphInf_iff σ q e).1 he).1
  · exact fun h => ⟨_, ⟨(mem_graphInf_iff σ q _).2 ⟨h, rfl⟩, hq⟩, rfl⟩

end Graph

section Extend

variable {n d l m : ℕ} {k : Fin d → ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]

/-- **Structures extend from the boundary of a simplex.**  Let `b` be an `l`-simplex of tuples of
disjoint bordisms with a structure for the tautological bundle over the Grassmannian of `n`-planes
of `V₀`.  Let `u` be structures for the Grassmannian of `n`-planes of `V` on the parts over the
half-space of the members over the boundary of the simplex, one for every monotone map to
`{0, …, l}` that is not onto, compatible with composition.  Then the members of `b` have a structure
for the Grassmannian of `n`-planes of `V ⊕ V₀` that sends, in the half-space over the boundary of
the simplex, every tangent vector to the vector of `V` given by `u`. -/
theorem exists_extend_boundary
    (b : StableStrTuple (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V₀) n d m k l)
    (u : ∀ (a : ℕ) (f : Fin (a + 1) →o Fin (l + 1)), ¬ Function.Surjective f → Fin m →
      Set (GraphInf (EuclideanSpace ℝ (Fin n)) (RealGrassmannian.Tautological n V) d a))
    (hq : ∀ (f : Fin (l + 1) →o Fin (l + 1)) hf, ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n V) n d m k l, ∀ β,
        u l f hf β = q.1.2 β ∩ {z | 0 ≤ z.1.1.1 0})
    (hu : ∀ (a : ℕ) (f : Fin (l + 1) →o Fin (l + 1)) (g : Fin (a + 1) →o Fin (l + 1)) hf hfg β,
      GraphInf.map g ⁻¹' u l f hf β = u a (f.comp g) hfg β)
    (hb : ∀ (f : Fin (l + 1) →o Fin (l + 1)) hf β, Prod.fst '' u l f hf β =
      Prod.fst '' (GraphInf.map f ⁻¹' (b.1.2 β ∩ {z | 0 ≤ z.1.1.1 0}))) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (WithLp 2 (V × V₀))) n d m k l,
      q.1.1 = b.1.1 ∧ (∀ β, Prod.fst '' q.1.2 β = Prod.fst '' b.1.2 β) ∧
        ∀ (a : ℕ) (f : Fin (a + 1) →o Fin (l + 1)) hf β z, GraphInf.map f z ∈ q.1.2 β →
          0 ≤ z.1.1.1 0 → ∃ e, (z.1, e) ∈ u a f hf β ∧
            z.2.snd.val = WithLp.toLp 2 (e.snd.val, 0) := by
  classical
  -- the retractions onto the faces
  let ι : Type := {i : Fin (l + 1) // ∃ j, j ≠ i}
  have hret : ∀ i : ι, ∃ ρ : Fin (l + 1) →o Fin (l + 1),
      (∀ j, ρ j ∈ Finset.univ.erase i.1) ∧ ∀ j ∈ Finset.univ.erase i.1, ρ j = j := fun i =>
    ExtSimplex.exists_retraction (i.2.imp fun j hj => Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  choose ρ hρ hρf using hret
  have hρs : ∀ i, ¬ Function.Surjective (ρ i) := fun i h => by
    obtain ⟨j, hj⟩ := h i.1
    exact (Finset.mem_erase.1 (hρ i j)).1 hj
  have hρc : ∀ (i : ι) (a : ℕ) (g : Fin (a + 1) →o Fin (l + 1)), (∀ j, g j ≠ i.1) →
      (ρ i).comp g = g := fun i a g hg => OrderHom.ext _ _ (funext fun j =>
      hρf i (g j) (Finset.mem_erase.2 ⟨hg j, Finset.mem_univ _⟩))
  -- everything lies in a common `ℝ^R`
  obtain ⟨⟨r₀, h₀⟩, hdisj⟩ := b.2
  have hr : ∀ i : ι, ∃ r, ∀ β, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n V) r n d k l,
        u l (ρ i) (hρs i) β = τ.graphInf ∩ {z | 0 ≤ z.1.1.1 0} := by
    intro i
    obtain ⟨q, hq⟩ := hq (ρ i) (hρs i)
    obtain ⟨⟨r, h⟩, -⟩ := q.2
    exact ⟨r, fun β => (h β).imp fun τ hτ => by rw [hq β, hτ.2]⟩
  choose r' hr' using hr
  obtain ⟨R', hR'⟩ := (Set.finite_range r').bddAbove
  obtain ⟨R, h0R, hR⟩ : ∃ R, r₀ ≤ R ∧ ∀ i, r' i ≤ R :=
    ⟨max r₀ R', le_max_left _ _, fun i => (hR' ⟨i, rfl⟩).trans (le_max_right _ _)⟩
  have hσ : ∀ β, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n V₀) R n d k l, σ.I = b.1.1 ∧ σ.graphInf = b.1.2 β := by
    intro β
    obtain ⟨σ, hσI, hσG⟩ := h₀ β
    obtain ⟨σ', hI', hG'⟩ := σ.exists_graphInf_eq h0R
    exact ⟨σ', hI'.trans hσI, hG'.trans hσG⟩
  have hτ : ∀ (i : ι) β, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n V) R n d k l,
        u l (ρ i) (hρs i) β = τ.graphInf ∩ {z | 0 ≤ z.1.1.1 0} := by
    intro i β
    obtain ⟨τ, hτG⟩ := hr' i β
    obtain ⟨τ', -, hG'⟩ := τ.exists_graphInf_eq (hR i)
    exact ⟨τ', by rw [hτG, hG']⟩
  choose σ hσI hσG using hσ
  choose τ hτG using hτ
  -- the faces of the half-space
  let D : ι → Set (Total R d l) := fun i => {x | x.2.2.1 i.1 = 0 ∧ 0 ≤ extendZero R x.1 0}
  have hD : ∀ i, IsClosed (D i) := by
    intro i
    have h1 : Continuous fun x : Total R d l => x.2.2.1 i.1 := (continuous_apply i.1).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have h2 : Continuous fun x : Total R d l => extendZero R x.1 0 := by
      unfold extendZero
      split_ifs with h
      · exact (continuous_apply _).comp continuous_fst
      · exact continuous_const
    exact (isClosed_eq h1 continuous_const).inter (isClosed_le continuous_const h2)
  have hmap : ∀ (i : ι) (s : ExtSimplex l), s.1 i.1 = 0 → ExtSimplex.map (ρ i) s = s :=
    fun i s hs => ExtSimplex.map_retraction (hρ i) (hρf i) fun j hj => by
      rw [Finset.mem_erase, not_and_or, not_not] at hj
      rcases hj with rfl | hj
      · exact hs
      · exact absurd (Finset.mem_univ _) hj
  have hM : ∀ β i q, q.1 ∈ D i → (q ∈ verticalBundle (τ i β).M ↔ q ∈ verticalBundle (σ β).M) := by
    intro β i q hq
    rw [← mem_fst_graphInf_iff (τ i β) q hq.2, ← mem_fst_graphInf_iff (σ β) q hq.2, ← hτG,
      hb (ρ i) (hρs i) β, hσG]
    constructor
    · rintro ⟨⟨p, e⟩, he, rfl⟩
      rw [Set.mem_preimage, map_eq_self (hmap i q.1.2.2 hq.1)] at he
      exact ⟨_, he, rfl⟩
    · rintro ⟨⟨p, e⟩, he, rfl⟩
      refine ⟨((q.1.toInf, (extendZero R q.2.1, q.2.2)), e), ?_, rfl⟩
      rwa [Set.mem_preimage, map_eq_self (hmap i q.1.2.2 hq.1)]
  have hspatial : ∀ (a : ℕ) (f : Fin (l + 1) →o Fin (l + 1)) (g h : Fin (a + 1) →o Fin (l + 1))
      hf hh β, f.comp g = h → GraphInf.map g ⁻¹' u l f hf β = u a h hh β := by
    rintro a f g _ hf hh β rfl
    exact hu a f g hf hh β
  have hagree : ∀ β i j q (hi : q ∈ verticalBundle (τ i β).M) (hj : q ∈ verticalBundle (τ j β).M),
      q.1 ∈ D i → q.1 ∈ D j →
        ((τ i β).total ⟨q, hi⟩).snd.val = ((τ j β).total ⟨q, hj⟩).snd.val := by
    intro β i j q hi hj hqi hqj
    -- the retraction onto the face spanned by the vertices that matter
    have hne : (Finset.univ.filter fun a => q.1.2.2.1 a ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have h1 : ∑ a, q.1.2.2.1 a = 0 := Finset.sum_eq_zero fun a ha => not_not.1 (h ha)
      exact one_ne_zero (q.1.2.2.2.symm.trans h1)
    obtain ⟨g, hg, hgf⟩ := ExtSimplex.exists_retraction hne
    have hgq : ExtSimplex.map g q.1.2.2 = q.1.2.2 := ExtSimplex.map_retraction hg hgf
      fun a ha => by simpa using ha
    have hgne : ∀ (i : ι), q.1 ∈ D i → ∀ a, g a ≠ i.1 := fun i hi a h =>
      (Finset.mem_filter.1 (hg a)).2 (h ▸ hi.1)
    have hgs : ¬ Function.Surjective g := fun h => by
      obtain ⟨a, ha⟩ := h i.1
      exact hgne i hqi a ha
    have h1 : ∀ (i : ι), q.1 ∈ D i → ∀ e, ((q.1.toInf, (extendZero R q.2.1, q.2.2)), e) ∈
        u l (ρ i) (hρs i) β ↔
          ((q.1.toInf, (extendZero R q.2.1, q.2.2)), e) ∈ u l g hgs β := by
      intro i hi e
      have h3 := map_eq_self (z := ((q.1.toInf, (extendZero R q.2.1, q.2.2)), e)) hgq
      rw [← hspatial l (ρ i) g g (hρs i) hgs β (hρc i l g (hgne i hi)), Set.mem_preimage, h3]
    have h2 : ((q.1.toInf, (extendZero R q.2.1, q.2.2)), (τ i β).total ⟨q, hi⟩) ∈
        u l (ρ i) (hρs i) β := by
      rw [hτG]
      exact ⟨(mem_graphInf_iff (τ i β) q _).2 ⟨hi, rfl⟩, hqi.2⟩
    rw [h1 i hqi, ← h1 j hqj, hτG] at h2
    obtain ⟨_, h3⟩ := (mem_graphInf_iff (τ j β) q _).1 h2.1
    rw [h3]
  choose p hpσ hpD using fun β => exists_extend (σ β) (fun i => τ i β) D hD (hM β) (hagree β)
  have hfst : ∀ β, Prod.fst '' (p β).graphInf = Prod.fst '' (σ β).graphInf := fun β => by
    rw [image_fst_graphInf (p β), image_fst_graphInf (σ β), hpσ β]
  refine ⟨⟨(b.1.1, fun β => (p β).graphInf), ⟨R, fun β => ⟨p β, ?_, rfl⟩⟩, ?_⟩, rfl,
    fun β => (hfst β).trans (by rw [hσG]), ?_⟩
  · exact (congrArg PBordSimplex.I (hpσ β)).trans (hσI β)
  · intro β β' hβ
    have h := hdisj hβ
    simp only [Function.onFun, support_eq_image_fst, hfst, hσG] at h ⊢
    exact h
  · rintro a f hf β z ⟨q, hq⟩ hz
    obtain ⟨i, hi⟩ : ∃ i, ∀ a, f a ≠ i := by simpa [Function.Surjective] using hf
    have h1 : (q.1.1.toInf, (extendZero R q.1.2.1, q.1.2.2)) = (GraphInf.map f z).1 :=
      congrArg Prod.fst hq
    have h2 : q.1.1 ∈ D ⟨i, f 0, hi 0⟩ := by
      have h3 : q.1.1.2.2 = ExtSimplex.map f z.1.1.2.2 := congrArg (fun p => p.1.2.2) h1
      refine ⟨?_, ?_⟩
      · rw [h3]
        exact ExtSimplex.map_apply_eq_zero hi _
      · have h4 : extendZero R q.1.1.1 = (GraphInf.map f z).1.1.1 := congrArg (fun p => p.1.1) h1
        rw [h4]
        exact hz
    have h3 : q.1 ∈ verticalBundle (τ ⟨i, f 0, hi 0⟩ β).M :=
      (hM β _ q.1 h2).2 (by rw [← hpσ β]; exact q.2)
    refine ⟨(τ ⟨i, f 0, hi 0⟩ β).total ⟨q.1, h3⟩, ?_, ?_⟩
    · rw [← hspatial a (ρ ⟨i, f 0, hi 0⟩) f f (hρs _) hf β (hρc _ a f hi), hτG, Set.mem_preimage]
      have h4 : GraphInf.map f (z.1, (τ ⟨i, f 0, hi 0⟩ β).total ⟨q.1, h3⟩) =
          ((q.1.1.toInf, (extendZero R q.1.2.1, q.1.2.2)), (τ ⟨i, f 0, hi 0⟩ β).total ⟨q.1, h3⟩) :=
        Prod.ext h1.symm rfl
      rw [h4]
      exact ⟨(mem_graphInf_iff (τ _ β) q.1 _).2 ⟨h3, rfl⟩, h2.2⟩
    · have h4 : z.2 = (p β).total q := (congrArg Prod.snd hq).symm
      rw [h4]
      exact hpD β _ q.1 q.2 h3 h2

end Extend

end HigherBord.StructureExtension
