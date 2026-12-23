import Canon.CobordismProgram.StructuredFamily
import Canon.CobordismProgram.TangentialStructure
import Canon.Lemmas.CobordismProgram.StrictLifts.Contractible
import Canon.Lemmas.CobordismProgram.StrictLifts.Serre
import Canon.Lemmas.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.FibrePreimage
import Canon.CobordismProgram.TangentialStructure.Sanity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests for structured families

Families with bundle maps to `θ^*γ_d` and families with lifts of their Gauss maps through a fibration
`θ` form weakly equivalent spaces; the lift through the identity is unique, and the bundle maps of
a manifold to the universal bundle form a contractible space.

The euclidean space itself with a constant linear structure is a family; the rank of the bundle
is forced to be the dimension; half a line, a structure with a jump and a non-linear map on the
tangent vectors are no families. Parabolas moving with the parameter form a family; a closed
hyperbola, a line that exists at one parameter only and a point that is born are none. A family is a submanifold, proper over its base, that submerses onto the parameters.
The
manifold under a bordism of a level is a family over its box, and so is the graph of a structured
one; the Gauss map gives a structure for the tautological bundle. Families pull back. Finitely
many framed points form a family, and every coordinate of `ℝ^∞` occurs.
-/

namespace CobordismProgram.StructuredFamilySanity

open Bundle HigherBord
open scoped ContDiff

noncomputable section

variable {k l : ℕ}

section Lifts

open CategoryTheory Simplicial StrictLifts
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {r d : ℕ} {θ : C(X, TopCat.infiniteGrassmannian d)}
  {Ω : Set ((Fin k → ℝ) × ExtSimplex l)} {M : Set (Total r k l)}

/-- The simplices of `A` are the structured families for `θ^*γ_d` over the extended simplices, with
pullback of families, and `B` consists of those whose bundle map sends each vertical vector to
itself, as a vector of `ℝ^∞` with the coordinates of `ℝ^k` first: the families with a lift of their
Gauss map through `θ`. -/
def IsFamiliesAndLifts (θ : C(X, TopCat.infiniteGrassmannian d)) (k : ℕ) (A : SSet.{0})
    (B : A.Subcomplex) : Prop :=
  ∃ e : ∀ l, A _⦋l⦌ ≃ {G : Set (GraphInf _ (TangentialFibre θ) k l) //
      IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Set.univ G},
    (∀ (l m : ℕ) (f : ⦋l⦌ ⟶ ⦋m⦌) (G : A _⦋m⦌),
      (e l (A.map f.op G)).1 = GraphInf.map f.toOrderHom ⁻¹' (e m G).1) ∧
    ∀ l G, G ∈ B.obj (.op ⦋l⦌) ↔ ∀ z ∈ (e l G).1, ∀ n, TangentialFibre.vec z.2.snd n =
      if h : n < k then z.1.2.2 ⟨n, h⟩ else z.1.2.1 (n - k)

/-- The simplicial sets of the structured families and of the lifts. -/
theorem isFamiliesAndLifts (θ : C(X, TopCat.infiniteGrassmannian d)) (k : ℕ) :
    IsFamiliesAndLifts θ k (families _ (TangentialFibre θ) d k) (lifts θ k) :=
  ⟨fun _ ↦ .refl _, fun _ _ _ _ ↦ rfl,
    fun _ _ ↦ ⟨fun h z hz ↦ congrFun (h z hz), fun h z hz ↦ funext (h z hz)⟩⟩

/-- **Bundle maps and lifts of the Gauss map form weakly equivalent spaces.** Let `θ : X → BO(d)` be
a Serre fibration. The inclusion of the families with lifts of their Gauss maps through `θ` into the
families with bundle maps to `θ^*γ_d` is a weak homotopy equivalence. -/
theorem exists_isWeakEquivalence_lifts (hθ : θ.IsSerreFibration) :
    ∃ (A : SSet.{0}) (B : A.Subcomplex),
      IsFamiliesAndLifts θ k A B ∧ HigherCat.IsWeakEquivalence B.ι :=
  ⟨_, _, isFamiliesAndLifts θ k, isWeakEquivalence_ι hθ k⟩

/-- **Bundle maps and lifts of the Gauss map form homotopy equivalent spaces** for a Hurewicz
fibration `θ : X → BO(d)`: the inclusion of the lifts into the bundle maps has a homotopy inverse. -/
theorem exists_homotopyInverse_lifts (hθ : ∀ (Y : Type) [TopologicalSpace Y] (f : C(Y, X))
    (H : C(Y × I, TopCat.infiniteGrassmannian d)), (∀ y, H (y, 0) = θ (f y)) →
      ∃ K : C(Y × I, X), (∀ y, K (y, 0) = f y) ∧ ∀ p, θ (K p) = H p) :
    ∃ (A : SSet.{0}) (B : A.Subcomplex), IsFamiliesAndLifts θ k A B ∧ ∃ ρ : A ⟶ B,
      Nonempty (SSet.Homotopy (B.ι ≫ ρ) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (𝟙 A) (ρ ≫ B.ι)) :=
  ⟨_, _, isFamiliesAndLifts θ k, exists_homotopyInverse k hθ⟩

/-- **Lifts of the Gauss map are bundle maps that send each vertical vector to itself.** A map `g`
from a family to the source of `θ` is continuous and lifts the Gauss map, so that the plane of
`θ` at `g x` is the vertical tangent space at `x` as a subspace of `ℝ^∞`, with the coordinates of
`ℝ^k` first, exactly if it is under one such bundle map to `θ^*γ_d`, and then under only one. -/
theorem isLift_iff_existsUnique (hM : IsFamily d Ω M) (g : M → X) :
    (Continuous g ∧ ∀ x, ((θ (g x)).1 : Set (ℕ →₀ ℝ)) = {w | ∃ v ∈ verticalSpace M x.1, ∀ n,
        w n = if h : n < k then v.2 ⟨n, h⟩ else extendZero r v.1 (n - k)}) ↔
      ∃! f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
        IsBundleMap (EuclideanSpace ℝ (Fin d)) M f ∧ ∀ q, (f q).proj = g ⟨q.1.1, q.2.1⟩ ∧
          ∀ n, TangentialFibre.vec (f q).snd n =
            if h : n < k then q.1.2.2 ⟨n, h⟩ else extendZero r q.1.2.1 (n - k) := by
  have hp (x : M) : ((hM.gaussMap x).1 : Set (ℕ →₀ ℝ)) = {w | ∃ v ∈ verticalSpace M x.1, ∀ n,
      w n = if h : n < k then v.2 ⟨n, h⟩ else extendZero r v.1 (n - k)} :=
    Set.ext fun w ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
      ⟨fun h n ↦ h ▸ rfl, fun h ↦ Finsupp.ext fun n ↦ (h n).symm⟩
  constructor
  · rintro ⟨hg, h⟩
    obtain ⟨f, hf, e⟩ := hM.exists_isBundleMap ⟨g, hg⟩ fun x ↦
      Subtype.ext (SetLike.coe_injective ((h x).trans (hp x).symm))
    refine ⟨f, ⟨hf, fun q ↦ ⟨(e q).1, DFunLike.congr_fun (e q).2⟩⟩, fun f' h' ↦ funext fun q ↦ ?_⟩
    exact ext_total ((h'.2 q).1.trans (e q).1.symm)
      (Finsupp.ext fun n ↦ ((h'.2 q).2 n).trans (DFunLike.congr_fun (e q).2 n).symm)
  · rintro ⟨f, ⟨hf, h⟩, -⟩
    obtain ⟨b, L, hb, -⟩ := hM.exists_equiv hf
    have hg : g = b := funext fun x ↦
      (h ⟨(x.1, 0), x.2, zero_mem _⟩).1.symm.trans (hb x 0 (zero_mem _)).1
    refine ⟨hg ▸ b.continuous, fun x ↦ ?_⟩
    rw [← hp, ← hM.apply_proj_eq_gaussMap hf (fun q ↦ Finsupp.ext (h q).2)
      ⟨(x.1, 0), x.2, zero_mem _⟩, (h _).1]

/-- **Without further structure the lift is unique.** For `θ` the identity of `BO(d)` each family has
exactly one structure that is a lift of its Gauss map: the one that sends each vertical vector to
itself. -/
theorem existsUnique_isStructuredFamily_lift (hM : IsFamily d Ω M) :
    ∃! G : Set (GraphInf (EuclideanSpace ℝ (Fin d))
        (TangentialFibre (.id (TopCat.infiniteGrassmannian d))) k l),
      IsStructuredFamily _ _ d Ω G ∧ (fun z ↦ z.1.1) '' G = Total.toInf '' M ∧
        ∀ z ∈ G, ∀ n, TangentialFibre.vec z.2.snd n =
          if h : n < k then z.1.2.2 ⟨n, h⟩ else z.1.2.1 (n - k) := by
  obtain ⟨f, ⟨hf, hl⟩, -⟩ := hM.existsUnique_isLift
  have h : IsStructuredFamily _ _ d Ω (bundleGraph f) := .of_isFamily hM hf rfl
  have e : (fun z ↦ z.1.1) '' bundleGraph f = Total.toInf '' M := image_bundleGraph f
  refine ⟨_, ⟨h, e, fun z hz ↦ congrFun (hl z hz)⟩, fun G ⟨hG, e', hl'⟩ ↦ ?_⟩
  have hl' : IsLift G := fun z hz ↦ funext (hl' z hz)
  exact (hl'.subset hl hG h (e'.trans e.symm)).antisymm (hl.subset hl' h hG (e.trans e'.symm))

/-- **The bundle maps from the tangent bundle of a manifold to the universal bundle form a
contractible space.** For a submanifold `M` of `ℝ^r × ℝ^k`, proper over `ℝ^k`, the structured
families with the constant underlying family `M` are the simplices of a simplicial set, with
pullback of families. Its identity is homotopic to a constant map. -/
theorem contractible_bundleMaps {M : Set (Total r k 0)} (hM : IsFamily d Set.univ M) :
    ∃ (A : SSet.{0}) (x₀ : A _⦋0⦌) (e : ∀ l, A _⦋l⦌ ≃ {G : Set (GraphInf _
        (TangentialFibre (.id (TopCat.infiniteGrassmannian d))) k l) //
        IsStructuredFamily (EuclideanSpace ℝ (Fin d)) _ d Set.univ G ∧
        ∀ x, x ∈ (fun z ↦ z.1.1) '' G ↔ (x.1, x.2.1, ExtSimplex.vertex 0) ∈ Total.toInf '' M}),
      (∀ (l m : ℕ) (f : ⦋l⦌ ⟶ ⦋m⦌) (G : A _⦋m⦌),
        (e l (A.map f.op G)).1 = GraphInf.map f.toOrderHom ⁻¹' (e m G).1) ∧
      Nonempty (SSet.Homotopy (𝟙 A) (SSet.const x₀)) := by
  obtain ⟨x₀, h⟩ := exists_homotopy_const hM
  exact ⟨_, x₀, fun l ↦ ⟨fun G ↦ ⟨G.1.1, G.1.2, G.2⟩, fun G ↦ ⟨⟨G.1, G.2.1⟩, G.2.2⟩, fun _ ↦ rfl,
    fun _ ↦ rfl⟩, fun l m f G ↦ rfl, h⟩

end Lifts

/-- The graph in `ℝ^∞` of a structured simplex of bordisms is a structured family over its box. -/
theorem isStructuredFamily_graphInf {X : Type} [TopologicalSpace X] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] {r n d : ℕ} {k : Fin d → ℕ}
    (σ : StrSimplex F E r n d k l) :
    IsStructuredFamily F E n (boxFamily σ.I) σ.graphInf :=
  .of_isFamily (f := σ.total) ⟨σ.subset_box, σ.proper, σ.submersion⟩
    ⟨σ.continuous_triv, fun x => ⟨σ.base x, σ.triv x, fun _ => rfl⟩⟩ rfl

/-- The Gauss map gives every family of bordisms a structure for the tautological bundle. -/
theorem exists_isStructuredFamily_gauss {r n d : ℕ} {k : Fin d → ℕ}
    (σ : PBordSimplex r n d k l) :
    ∃ G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) d l),
      IsStructuredFamily (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) n (boxFamily σ.I) G ∧
      (fun z : GraphInf _ _ d l => z.1.1) '' G = Total.toInf '' σ.M :=
  ⟨_, isStructuredFamily_graphInf σ.gaussStr, image_bundleGraph σ.gaussStr.total⟩

/-- For `E = θ^*γ_d` a lift of the Gauss map is a structure: if the plane of `θ` at `g x` is
the vertical tangent space at `x`, put into `ℝ^∞` by a linear injection of the background space,
then `g` and that injection make the family a structured one. -/
theorem exists_isStructuredFamily_of_lift {X : Type} [TopologicalSpace X] {r d : ℕ}
    (θ : C(X, TopCat.infiniteGrassmannian d)) {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    {M : Set (Total r k l)} (hM : IsFamily d Ω M)
    (e : ((Fin r → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ℕ →₀ ℝ) (he : Function.Injective e)
    (g : M → X) (hg : Continuous g)
    (hlift : ∀ x : M, (θ (g x)).1 = (verticalSpace M x.1).map e) :
    ∃ f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
      IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω (bundleGraph f) ∧
      ∀ q : verticalBundle M,
        (f q).proj = g ⟨q.1.1, q.2.1⟩ ∧ TangentialFibre.vec (f q).snd = e q.1.2 := by
  have hmem : ∀ (x : M) (v : verticalSpace M x.1), e v.1 ∈ (θ (g x)).1 := fun x v => by
    rw [hlift x]; exact Submodule.mem_map_of_mem v.2
  let f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
    fun q => ⟨g ⟨q.1.1, q.2.1⟩, (⟨e q.1.2, hmem ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩⟩ :
      ↥(θ (g ⟨q.1.1, q.2.1⟩)).1)⟩
  have hf : Continuous f := continuous_induced_rng.2
    ((hg.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)).prodMk
      (continuous_pi fun m => (LinearMap.continuous_of_finiteDimensional
        ((Finsupp.lapply m).comp e)).comp (continuous_snd.comp continuous_subtype_val)))
  refine ⟨f, .of_isFamily hM ⟨hf, fun x => ?_⟩ rfl, fun q => ⟨rfl, rfl⟩⟩
  let L : verticalSpace M x.1 →ₗ[ℝ] TangentialFibre θ (g x) :=
    { toFun := fun v => (⟨e v.1, hmem x v⟩ : ↥(θ (g x)).1)
      map_add' := fun v w => TangentialFibre.vec_injective (map_add e v.1 w.1)
      map_smul' := fun c v => TangentialFibre.vec_injective (map_smul e c v.1) }
  refine ⟨g x, LinearEquiv.ofBijective L ⟨fun v w h => Subtype.ext (he
    (congrArg TangentialFibre.vec h)), fun w => ?_⟩, fun v => rfl⟩
  have hw : TangentialFibre.vec w ∈ (verticalSpace M x.1).map e :=
    hlift x ▸ TangentialFibre.vec_mem w
  obtain ⟨v, hv, hvw⟩ := hw
  exact ⟨⟨v, hv⟩, TangentialFibre.vec_injective hvw⟩

/-- Families pull back along maps of extended simplices, member by member. -/
theorem isStructuredFamily_pullback {X : Type} {F : Type} {E : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {d m : ℕ}
    {Ω : Set ((Fin k → ℝ) × ExtSimplex l)} {G : Set (GraphInf F E k l)}
    (h : IsStructuredFamily F E d Ω G) (f : Fin (m + 1) → Fin (l + 1)) :
    IsStructuredFamily F E d {q | (q.1, ExtSimplex.map f q.2) ∈ Ω} (GraphInf.map f ⁻¹' G) :=
  h.pullback f

/-- The bundle with fibre `ℝ^k` over a point. -/
abbrev R (k : ℕ) : PUnit → Type := Bundle.Trivial PUnit (Fin k → ℝ)

/-- The point of the total space of the bundle over a point with a given value. -/
def pt (v : Fin k → ℝ) : TotalSpace (Fin k → ℝ) (R k) := ⟨PUnit.unit, v⟩

/-- The manifold under a bordism of a level is a family over its box. -/
theorem isFamily_of_pBordSimplex {r n d : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l) :
    IsFamily n (boxFamily σ.I) σ.M :=
  ⟨σ.subset_box, σ.proper, σ.submersion⟩

/-- The whole of `ℝ^0 × ℝ^k × |Δ^l|_e` is cut out of the ambient space by the sum of the
barycentric coordinates. -/
theorem isLocalEquation_univ (x : Total 0 k l) :
    IsLocalEquation (Total.toAmbient '' (Set.univ : Set (Total 0 k l))) x.toAmbient
      (fun e => Ambient.simplexSum 0 k l e - fun _ => 1) :=
  isLocalEquation_affine _ _ (Ambient.simplexSum_surjective 0 k l) isOpen_univ (Set.mem_univ _)
    (by rw [Set.image_univ, Total.range_toAmbient])

/-- Every vector is vertical for the whole space. -/
theorem verticalSpace_univ (x : Total 0 k l) :
    verticalSpace (Set.univ : Set (Total 0 k l)) x = ⊤ := by
  rw [eq_top_iff]
  intro v _
  change _ ∈ tangentSpace _ _
  rw [tangentSpace_eq_ker (isLocalEquation_univ x) ⟨x, trivial, rfl⟩, fderiv_simplexSum_sub]
  exact (Ambient.simplexSum_eq_zero_iff _).2 (by rw [mem_simplexDirection]; simp)

/-- The whole space is a family of `k`-manifolds over everything. -/
theorem isFamily_univ :
    IsFamily k Set.univ (Set.univ : Set (Total 0 k l)) := by
  refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x _ => ?_⟩
  · rw [Set.univ_inter]
    have : (Prod.snd ⁻¹' K : Set (Total 0 k l)) = Set.univ ×ˢ K := by ext; simp
    rw [this]
    exact isCompact_univ.prod hK
  · refine isSubmersiveOnAt_affine (Ambient.simplexSum 0 k l) (fun _ => 1)
      (Ambient.simplexSum_surjective 0 k l) ?_ isOpen_univ (Set.mem_univ _)
      (by rw [Set.image_univ, Total.range_toAmbient]) _ _ ?_ ?_ ?_
    · rw [finrank_ambient]; omega
    · funext j; rw [Ambient.simplexSum_apply]; exact x.2.2.2
    · exact fun e he => (Ambient.simplexSum_eq_zero_iff e).1 he
    · exact fun w hw => ⟨(0, 0, w), (Ambient.simplexSum_eq_zero_iff _).2 hw, rfl⟩

/-- The structure on `ℝ^k` given by a linear automorphism `L`: the graph. -/
def euclideanGraph (l : ℕ) (L : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) :
    Set (GraphInf (Fin k → ℝ) (R k) k l) :=
  {z | z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧ z.2 = pt (L z.1.2.2)}

theorem extendZero_zero (v : Fin 0 → ℝ) : extendZero 0 v = 0 :=
  funext fun i => by simp [extendZero]

/-- Euclidean space with a constant linear structure is a structured family. -/
theorem isStructuredFamily_euclidean (L : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) :
    IsStructuredFamily (Fin k → ℝ) (R k) k Set.univ (euclideanGraph l L) := by
  refine .of_isFamily (f := fun q => pt (L q.1.2.2)) isFamily_univ ⟨?_, fun x => ?_⟩ ?_
  · have hL : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
    exact (Bundle.Trivial.homeomorphProd PUnit (Fin k → ℝ)).symm.continuous.comp
      (continuous_const.prodMk (hL.comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))))
  · let U : ((Fin 0 → ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun v => L v.2
        map_add' := fun a b => map_add L a.2 b.2
        map_smul' := fun c a => map_smul L c a.2
        invFun := fun w => (0, L.symm w)
        left_inv := fun v => Prod.ext (Subsingleton.elim _ _) (L.symm_apply_apply v.2)
        right_inv := fun w => L.apply_symm_apply w }
    exact ⟨PUnit.unit, (LinearEquiv.ofTop _ (verticalSpace_univ x.1)).trans U, fun v => rfl⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨extendZero_zero q.1.1.1, extendZero_zero q.1.2.1, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨((0, z.1.1.2), (0, z.1.2.2)), trivial, by rw [verticalSpace_univ]; trivial⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext ((extendZero_zero (0 : Fin 0 → ℝ)).trans h1.symm) rfl)
        (Prod.ext ((extendZero_zero (0 : Fin 0 → ℝ)).trans h2.symm) rfl)) h3.symm

/-- A bundle map is continuous: on the line, scaling the tangent vectors by one before the origin
and by two from there is none, though it is an isomorphism on every tangent space. -/
theorem not_isBundleMap_jump :
    ¬ IsBundleMap (Fin 1 → ℝ) (Set.univ : Set (Total 0 1 0))
      fun q => pt ((if q.1.1.2.1 0 < 0 then (1 : ℝ) else 2) • q.1.2.2) := by
  rintro ⟨hf, -⟩
  have hex : ∀ t : ℝ, (((0, fun _ => t, ExtSimplex.vertex 0), (0, fun _ => 1)) :
      Total 0 1 0 × ((Fin 0 → ℝ) × (Fin 1 → ℝ))) ∈
        verticalBundle (Set.univ : Set (Total 0 1 0)) := fun t =>
    ⟨trivial, by rw [verticalSpace_univ]; trivial⟩
  have hg : Continuous fun t : ℝ =>
      ((if t < 0 then (1 : ℝ) else 2) • (fun _ => 1 : Fin 1 → ℝ)) 0 :=
    (continuous_apply 0).comp (continuous_snd.comp ((Bundle.Trivial.homeomorphProd PUnit
      (Fin 1 → ℝ)).continuous.comp (hf.comp (Continuous.subtype_mk
        ((continuous_const.prodMk ((continuous_pi fun _ => continuous_id).prodMk
          continuous_const)).prodMk continuous_const) hex))))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hg.continuousOn
    (show (3 / 2 : ℝ) ∈ _ by norm_num)
  simp only [Pi.smul_apply, smul_eq_mul, mul_one] at ht
  split_ifs at ht <;> norm_num at ht

/-- A bundle map is an isomorphism on each tangent space: collapsing those of the line is none. -/
theorem not_isBundleMap_collapse :
    ¬ IsBundleMap (Fin 0 → ℝ) (Set.univ : Set (Total 0 1 0)) fun _ => pt 0 := by
  rintro ⟨-, hL⟩
  obtain ⟨b, L, -⟩ := hL ⟨(0, 0, ExtSimplex.vertex 0), trivial⟩
  have h1 := L.finrank_eq
  rw [verticalSpace_univ, finrank_top] at h1
  simp at h1

/-- The equations of a point of `ℝ^r`, times the line and the simplex: the coordinates in `ℝ^r`
and the sum of the barycentric coordinates. -/
def pointEquation (r k l : ℕ) : Ambient r k l →L[ℝ] (Fin (r + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.lastCases
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp (Ambient.simplexSum r k l))
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _))

theorem pointEquation_eq_snoc {r : ℕ} (e : Ambient r k l) (v : Fin r → ℝ) (c : ℝ) :
    pointEquation r k l e = Fin.snoc v c ↔ e.1 = v ∧ ∑ i, e.2.2 i = c := by
  simp [funext_iff, Fin.forall_fin_succ', pointEquation, Ambient.simplexSum_apply]

theorem pointEquation_surjective (r k l : ℕ) : Function.Surjective (pointEquation r k l) :=
  fun w => ⟨(Fin.init w, 0, Pi.single 0 (w (Fin.last r))), by
    rw [← Fin.snoc_init_self w, pointEquation_eq_snoc]
    simp⟩

/-- Finitely many points of `ℝ^r`, each times `ℝ^k` and the simplex. -/
def pointsSet {r : ℕ} (S : Finset (Fin r → ℝ)) : Set (Total r k l) :=
  {x | x.1 ∈ S}

/-- Near one of the finitely many points the set is cut out by the equations of that point. -/
theorem exists_cut_pointsSet {r : ℕ} {S : Finset (Fin r → ℝ)} {x : Total r k l}
    (hx : x ∈ pointsSet S) :
    ∃ U : Set (Ambient r k l), IsOpen U ∧ x.toAmbient ∈ U ∧
      Total.toAmbient '' pointsSet S ∩ U =
        {e | pointEquation r k l e = Fin.snoc x.1 1} ∩ U := by
  have hclosed : IsClosed (↑(S.erase x.1) : Set (Fin r → ℝ)) := Finset.finite_toSet _ |>.isClosed
  refine ⟨Prod.fst ⁻¹' (↑(S.erase x.1) : Set (Fin r → ℝ))ᶜ,
    hclosed.isOpen_compl.preimage continuous_fst, by simp [Total.toAmbient], ?_⟩
  ext e
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hyU⟩
    refine ⟨(pointEquation_eq_snoc _ _ _).2 ⟨?_, y.2.2.2⟩, hyU⟩
    by_contra h
    exact hyU (Finset.mem_erase.2 ⟨h, hy⟩)
  · rintro ⟨he, heU⟩
    obtain ⟨h1, h2⟩ := (pointEquation_eq_snoc _ _ _).1 he
    exact ⟨⟨(e.1, e.2.1, ⟨e.2.2, h2⟩), show e.1 ∈ S from h1 ▸ hx, rfl⟩, heU⟩

/-- Finitely many points of `ℝ^r`, each times `ℝ^k`, form a family of `k`-manifolds. -/
theorem isFamily_pointsSet {r : ℕ} (S : Finset (Fin r → ℝ)) :
    IsFamily k Set.univ (pointsSet S : Set (Total r k l)) := by
  refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x hx => ?_⟩
  · have : (pointsSet S ∩ Prod.snd ⁻¹' K : Set (Total r k l)) = (↑S : Set (Fin r → ℝ)) ×ˢ K := rfl
    rw [this]
    exact S.finite_toSet.isCompact.prod hK
  · obtain ⟨U, hU, hxU, hM⟩ := exists_cut_pointsSet hx
    refine isSubmersiveOnAt_affine _ _ (pointEquation_surjective r k l) ?_ hU hxU hM _ _
      ((pointEquation_eq_snoc _ _ _).2 ⟨rfl, x.2.2.2⟩) (fun e he => ?_) fun w hw => ?_
    · rw [finrank_ambient]; omega
    · have h0 : (0 : Fin (r + 1) → ℝ) = Fin.snoc (0 : Fin r → ℝ) 0 := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [h0, pointEquation_eq_snoc] at he
      exact (mem_simplexDirection _).2 he.2
    · refine ⟨(0, 0, w), ?_, rfl⟩
      have h0 : (0 : Fin (r + 1) → ℝ) = Fin.snoc (0 : Fin r → ℝ) 0 := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [h0, pointEquation_eq_snoc]
      exact ⟨rfl, (mem_simplexDirection _).1 hw⟩

/-- The vertical vectors along fixed points do not move in `ℝ^r`. -/
theorem mem_verticalSpace_pointsSet {r : ℕ} {S : Finset (Fin r → ℝ)} {x : Total r k l}
    (hx : x ∈ pointsSet S) (v : (Fin r → ℝ) × (Fin k → ℝ)) :
    v ∈ verticalSpace (pointsSet S) x ↔ v.1 = 0 := by
  obtain ⟨U, hU, hxU, hM⟩ := exists_cut_pointsSet hx
  change _ ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_affine _ _ (pointEquation_surjective r k l) hU hxU hM)
    ⟨x, hx, rfl⟩, fderiv_clm_sub_const, LinearMap.mem_ker]
  have h0 : (0 : Fin (r + 1) → ℝ) = Fin.snoc (0 : Fin r → ℝ) 0 := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  change pointEquation r k l ((v.1, v.2, 0) : Ambient r k l) = 0 ↔ _
  rw [h0, pointEquation_eq_snoc]
  simp

/-- The graph of the constant framing of finitely many points times `ℝ^k`. -/
def pointsGraph (l : ℕ) {r : ℕ} (S : Finset (Fin r → ℝ)) :
    Set (GraphInf (Fin k → ℝ) (R k) k l) :=
  {z | (∃ p ∈ S, z.1.1.1 = extendZero r p) ∧ z.1.2.1 = 0 ∧ z.2 = pt z.1.2.2}

/-- Finitely many framed points, each times `ℝ^k`, form a structured family. -/
theorem isStructuredFamily_points {r : ℕ} (S : Finset (Fin r → ℝ)) :
    IsStructuredFamily (Fin k → ℝ) (R k) k Set.univ (pointsGraph l S) := by
  have h0 : extendZero r 0 = 0 := funext fun i => by simp [extendZero]
  refine .of_isFamily (f := fun q => pt q.1.2.2) (isFamily_pointsSet S)
    ⟨(Bundle.Trivial.homeomorphProd PUnit (Fin k → ℝ)).symm.continuous.comp
      (continuous_const.prodMk (continuous_snd.comp (continuous_snd.comp
        continuous_subtype_val))), fun x => ?_⟩ ?_
  · let U : verticalSpace (pointsSet S) x.1 ≃ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun v => v.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨(0, w), (mem_verticalSpace_pointsSet x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext
          (Prod.ext ((mem_verticalSpace_pointsSet x.2 _).1 v.2).symm rfl)
        right_inv := fun _ => rfl }
    exact ⟨PUnit.unit, U, fun v => rfl⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨q.1.1.1, q.2.1, rfl⟩, ?_, rfl⟩
      change extendZero r q.1.2.1 = 0
      rw [(mem_verticalSpace_pointsSet q.2.1 _).1 q.2.2, h0]
    · rintro ⟨⟨p, hp, h1⟩, h2, h3⟩
      refine ⟨⟨((p, z.1.1.2), (0, z.1.2.2)), hp,
        (mem_verticalSpace_pointsSet (show (p, z.1.1.2) ∈ pointsSet S from hp) _).2 rfl⟩, ?_⟩
      exact Prod.ext (Prod.ext (Prod.ext h1.symm rfl) (Prod.ext (h0.trans h2.symm) rfl)) h3.symm

/-- Families lie in `ℝ^∞`: every coordinate occurs. -/
theorem exists_isStructuredFamily_coordinate (n : ℕ) :
    ∃ G : Set (GraphInf (Fin 1 → ℝ) (R 1) 1 0),
      IsStructuredFamily (Fin 1 → ℝ) (R 1) 1 Set.univ G ∧ ∃ z ∈ G, z.1.1.1 n ≠ 0 := by
  refine ⟨_, isStructuredFamily_points (r := n + 1) {Pi.single (Fin.last n) 1},
    (((extendZero (n + 1) (Pi.single (Fin.last n) 1), 0, ExtSimplex.vertex 0), (0, 0)), pt 0),
    ⟨⟨_, Finset.mem_singleton_self _, rfl⟩, rfl, rfl⟩, ?_⟩
  have : (⟨n, n.lt_succ_self⟩ : Fin (n + 1)) = Fin.last n := rfl
  simp [extendZero, this]

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {r d : ℕ} {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}

/-- The vertical tangent spaces of a family of `d`-manifolds have dimension `d`. -/
theorem finrank_verticalSpace {M : Set (Total r k l)} (h : IsFamily d Ω M) {x : Total r k l}
    (hx : x ∈ M) : Module.finrank ℝ (verticalSpace M x) = d := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' M := ⟨x, hx, rfl⟩
  obtain ⟨⟨c, f, hc, hF⟩, hrange⟩ :=
    (isSubmersiveOnAt_iff_map_tangentSpace hx').1 (h.submersion x hx)
  have hfin : Module.finrank ℝ (tangentSpace (Total.toAmbient '' M) x.toAmbient) = d + l := by
    rw [tangentSpace_eq_ker hF hx']
    have h1 := hF.finrank_ker_add
    rw [finrank_ambient] at h1 hc
    omega
  let j : (Fin r → ℝ) × (Fin k → ℝ) →ₗ[ℝ] Ambient r k l :=
    LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin k → ℝ) (Fin (l + 1) → ℝ))
  have hj : Function.Injective j := fun a b hab =>
    Prod.ext (Prod.ext_iff.1 hab).1 (Prod.ext_iff.1 (Prod.ext_iff.1 hab).2).1
  have hrg : LinearMap.range j = LinearMap.ker (simplexProj r k l) := by
    ext e
    constructor
    · rintro ⟨a, rfl⟩; rfl
    · intro (he : e.2.2 = 0)
      exact ⟨(e.1, e.2.1), Prod.ext rfl (Prod.ext rfl he.symm)⟩
  have hker : Module.finrank ℝ (verticalSpace M x) =
      Module.finrank ℝ ((LinearMap.ker (simplexProj r k l) ⊓
        tangentSpace (Total.toAmbient '' M) x.toAmbient : Submodule ℝ (Ambient r k l))) := by
    rw [← hrg, ← Submodule.map_comap_eq]
    exact (Submodule.equivMapOfInjective _ hj _).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((simplexProj r k l).domRestrict (tangentSpace (Total.toAmbient '' M) x.toAmbient))
  have hr' : Module.finrank ℝ (LinearMap.range ((simplexProj r k l).domRestrict
      (tangentSpace (Total.toAmbient '' M) x.toAmbient))) = l := by
    rw [LinearMap.range_domRestrict, hrange]
    exact finrank_simplexDirection_eq l
  have hk' : Module.finrank ℝ (LinearMap.ker ((simplexProj r k l).domRestrict
      (tangentSpace (Total.toAmbient '' M) x.toAmbient))) =
      Module.finrank ℝ ((LinearMap.ker (simplexProj r k l) ⊓
        tangentSpace (Total.toAmbient '' M) x.toAmbient : Submodule ℝ (Ambient r k l))) := by
    rw [LinearMap.ker_domRestrict, inf_comm, ← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  rw [hker, ← hk']
  omega

/-- The bundle has rank `d` wherever a family of `d`-manifolds with a structure meets it. -/
theorem finrank_fibre {G : Set (GraphInf F E k l)} (h : IsStructuredFamily F E d Ω G)
    {z : GraphInf F E k l} (hz : z ∈ G) : Module.finrank ℝ (E z.2.proj) = d := by
  obtain ⟨U, -, hs, r, M, f, hM, ⟨-, hL⟩, hG⟩ := h.exists_local z.1.1.2.2
  obtain ⟨q, rfl⟩ := (Set.ext_iff.1 hG z).2 ⟨hz, hs⟩
  obtain ⟨b, L, hLb⟩ := hL ⟨q.1.1, q.2.1⟩
  have : f q = TotalSpace.mk' F b (L ⟨q.1.2, q.2.2⟩) := hLb ⟨q.1.2, q.2.2⟩
  change Module.finrank ℝ (E (f q).proj) = d
  rw [this, ← L.finrank_eq]
  exact finrank_verticalSpace hM q.2.1

/-- The values of the structure are linear in the tangent vector: the image of the zero vector
is zero and, at one point, that of twice a vector is twice that of the vector. -/
theorem map_smul_vector {G : Set (GraphInf F E k l)} (h : IsStructuredFamily F E d Ω G)
    {z : GraphInf F E k l} (hz : z ∈ G) (c : ℝ) :
    ((z.1.1, c • z.1.2), TotalSpace.mk' F z.2.proj (c • z.2.snd)) ∈ G := by
  obtain ⟨U, -, hs, r, M, f, hM, ⟨-, hL⟩, hG⟩ := h.exists_local z.1.1.2.2
  obtain ⟨q, rfl⟩ := (Set.ext_iff.1 hG z).2 ⟨hz, hs⟩
  obtain ⟨b, L, hLb⟩ := hL ⟨q.1.1, q.2.1⟩
  refine ((Set.ext_iff.1 hG _).1
    ⟨⟨(q.1.1, c • q.1.2), q.2.1, Submodule.smul_mem _ c q.2.2⟩, ?_⟩).1
  refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)) ?_
  · simp only [extendZero, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · have h1 : f q = TotalSpace.mk' F b (L ⟨q.1.2, q.2.2⟩) := hLb ⟨q.1.2, q.2.2⟩
    refine (hLb (c • ⟨q.1.2, q.2.2⟩)).trans ?_
    change _ = TotalSpace.mk' F (f q).proj (c • (f q).snd)
    rw [h1]
    exact congrArg (TotalSpace.mk' F b) (L.map_smul c _)

/-- A bundle map covers a continuous map of base spaces, as soon as the projection of the
bundle is continuous. -/
theorem exists_continuous_base [TopologicalSpace X]
    (hproj : Continuous (TotalSpace.proj : TotalSpace F E → X)) {M : Set (Total r k l)}
    {f : verticalBundle M → TotalSpace F E} (hf : IsBundleMap F M f) :
    ∃ g : M → X, Continuous g ∧ ∀ q : verticalBundle M, (f q).proj = g ⟨q.1.1, q.2.1⟩ := by
  obtain ⟨hfc, hL⟩ := hf
  refine ⟨fun x => (f ⟨(x.1, 0), x.2, Submodule.zero_mem _⟩).proj, hproj.comp (hfc.comp
    (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _)), fun q => ?_⟩
  obtain ⟨b, L, hLb⟩ := hL ⟨q.1.1, q.2.1⟩
  have h1 : f q = TotalSpace.mk' F b (L ⟨q.1.2, q.2.2⟩) := hLb ⟨q.1.2, q.2.2⟩
  have h0 : f ⟨(q.1.1, 0), q.2.1, Submodule.zero_mem _⟩ = TotalSpace.mk' F b (L 0) := hLb 0
  rw [h1]
  exact (congrArg TotalSpace.proj h0).symm

/-- A family over everything is closed: it has no end in the interior. Half a line is none. -/
theorem not_isStructuredFamily_half :
    ¬ IsStructuredFamily (Fin 1 → ℝ) (R 1) 1 Set.univ
      (euclideanGraph 0 (LinearEquiv.refl ℝ (Fin 1 → ℝ)) ∩ {z | 0 < z.1.1.2.1 0}) := by
  intro h
  obtain ⟨r, M, f, hM, -, hG⟩ := h.exists_isFamily_zero
  let K : Set ((Fin 1 → ℝ) × ExtSimplex 0) := Set.Icc 0 1 ×ˢ {ExtSimplex.vertex 0}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hmem : ∀ x : Total r 1 0, x ∈ M ↔ x.1 = 0 ∧ 0 < x.2.1 0 := by
    intro x
    rw [← Total.toInf_injective.mem_set_image (s := M), ← image_bundleGraph f, hG]
    constructor
    · rintro ⟨z, ⟨⟨h1, -, -⟩, ht⟩, hzx⟩
      have e1 : z.1.1.1 = extendZero r x.1 := congrArg Prod.fst hzx
      have e2 : z.1.1.2 = x.2 := congrArg Prod.snd hzx
      refine ⟨extendZero_injective r (e1.symm.trans (h1.trans ?_)), e2 ▸ ht⟩
      exact (funext fun i => by simp [extendZero]).symm
    · rintro ⟨h1, ht⟩
      refine ⟨((x.toInf, (0, 0)), pt 0), ⟨⟨?_, rfl, by simp [pt]⟩, ht⟩, rfl⟩
      change extendZero r x.1 = 0
      rw [h1]
      exact funext fun i => by simp [extendZero]
  have hc := (hM.isCompact_inter K (Set.subset_univ _) hK).isClosed
  have hlim : Filter.Tendsto
      (fun n : ℕ => ((0, fun _ => 1 / ((n : ℝ) + 1), ExtSimplex.vertex 0) : Total r 1 0))
      Filter.atTop (nhds (0, 0, ExtSimplex.vertex 0)) := by
    refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds
      (Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
    exact tendsto_pi_nhds.2 fun _ => tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 := hc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    refine ⟨(hmem _).2 ⟨rfl, hn⟩, ⟨fun _ => hn.le, fun _ => ?_⟩, rfl⟩
    rw [Pi.one_apply, div_le_one (by positivity)]
    simp)
  exact lt_irrefl _ ((hmem _).1 h0.1).2

/-- A family does not begin at a parameter: the point over the parameters with a positive first
coordinate is none, though it is a family over these and the empty one over the others. -/
theorem not_isStructuredFamily_born :
    ¬ IsStructuredFamily (Fin 0 → ℝ) (R 0) 0 Set.univ
      (euclideanGraph 1 (LinearEquiv.refl ℝ (Fin 0 → ℝ)) ∩ {z | 0 < z.1.1.2.2.1 0}) := by
  intro h
  let γ : ℝ → ExtSimplex 1 := fun t => ⟨![t, 1 - t], by simp [Fin.sum_univ_two]⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    exacts [continuous_id, continuous_const.sub continuous_id]
  obtain ⟨U, hU, h0, r, M, f, hM, -, hG⟩ := h (γ 0)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hU.preimage hγ) 0 h0
  let K : Set ((Fin 0 → ℝ) × ExtSimplex 1) := (fun t => (0, γ t)) '' Set.Icc 0 (ε / 2)
  have hKU : K ⊆ Set.univ ∩ Prod.snd ⁻¹' U := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨trivial, hεU ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hK : IsCompact K := isCompact_Icc.image (continuous_const.prodMk hγ)
  have hc := ((hM.isCompact_inter K hKU hK).image
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).isClosed
  have hmem : ∀ x ∈ M, 0 < x.2.2.1 0 := fun x hx => by
    have : (((x.toInf, (extendZero r 0, 0)), f ⟨(x, 0), hx, zero_mem _⟩) :
      GraphInf (Fin 0 → ℝ) (R 0) 0 1) ∈ bundleGraph f := ⟨⟨(x, 0), hx, zero_mem _⟩, rfl⟩
    rw [hG] at this
    exact this.1.2
  have hlim : Filter.Tendsto (fun t : ℝ => (γ t).1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (γ 0).1) :=
    ((continuous_subtype_val.comp hγ).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨x, hx, hx0⟩ := hc.mem_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (half_pos hε)] with t ht
    obtain ⟨q, hq⟩ := (Set.ext_iff.1 hG (((0, 0, γ t), (0, 0)), pt 0)).2
      ⟨⟨⟨rfl, rfl, by simp⟩, ht.1⟩, (hKU ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩).2⟩
    have e : q.1.1.2 = (0, γ t) := congrArg (fun y => y.1.1.2) hq
    exact ⟨q.1.1, ⟨q.2.1, t, ⟨ht.1.le, ht.2⟩, e.symm⟩, congrArg (fun y => y.2.1) e⟩)
  have := hmem x hx.1
  rw [show x.2.2.1 = (γ 0).1 from hx0] at this
  exact lt_irrefl _ this

/-- The line with a structure that jumps at the origin is no structured family: the bundle map
must be continuous. -/
theorem not_isStructuredFamily_jump :
    ¬ IsStructuredFamily (Fin 1 → ℝ) (R 1) 1 Set.univ
      {z : GraphInf (Fin 1 → ℝ) (R 1) 1 0 | z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧
        z.2 = pt ((if z.1.1.2.1 0 < 0 then (1 : ℝ) else 2) • z.1.2.2)} := by
  intro h
  obtain ⟨r, M, f, hM, ⟨hf, -⟩, hG⟩ := h.exists_isFamily_zero
  have hex : ∀ t : ℝ, (((0, fun _ => t, ExtSimplex.vertex 0), (0, fun _ => 1)) :
      Total r 1 0 × ((Fin r → ℝ) × (Fin 1 → ℝ))) ∈ verticalBundle M := by
    intro t
    obtain ⟨q, hq⟩ := (Set.ext_iff.1 hG (((0, fun _ => t, ExtSimplex.vertex 0), (0, fun _ => 1)),
      pt ((if t < 0 then (1 : ℝ) else 2) • fun _ => 1))).2 ⟨rfl, rfl, rfl⟩
    have e1 : extendZero r q.1.1.1 = 0 := congrArg (fun y => y.1.1.1) hq
    have e2 : q.1.1.2 = (fun _ => t, ExtSimplex.vertex 0) := congrArg (fun y => y.1.1.2) hq
    have e3 : extendZero r q.1.2.1 = 0 := congrArg (fun y => y.1.2.1) hq
    have e4 : q.1.2.2 = fun _ => 1 := congrArg (fun y => y.1.2.2) hq
    have hz : ∀ v : Fin r → ℝ, extendZero r v = 0 → v = 0 := fun v hv =>
      extendZero_injective r (hv.trans (funext fun i => by simp [extendZero]).symm)
    have : q.1 = ((0, fun _ => t, ExtSimplex.vertex 0), (0, fun _ => 1)) :=
      Prod.ext (Prod.ext (hz _ e1) e2) (Prod.ext (hz _ e3) e4)
    exact this ▸ q.2
  let g : ℝ → ℝ := fun t => (Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ) (f ⟨_, hex t⟩)).2 0
  have hg : Continuous g := by
    refine (continuous_apply 0).comp (continuous_snd.comp
      ((Homeomorph.continuous _).comp (hf.comp (Continuous.subtype_mk ?_ _))))
    exact ((continuous_const.prodMk ((continuous_pi fun _ => continuous_id).prodMk
      continuous_const)).prodMk continuous_const)
  have hval : ∀ t, g t = if t < 0 then 1 else 2 := by
    intro t
    have hmem : (((Total.toInf ((0, fun _ => t, ExtSimplex.vertex 0) : Total r 1 0),
        (extendZero r 0, fun _ => 1)), f ⟨_, hex t⟩) : GraphInf (Fin 1 → ℝ) (R 1) 1 0) ∈
        bundleGraph f := ⟨⟨_, hex t⟩, rfl⟩
    rw [hG] at hmem
    obtain ⟨-, -, he⟩ := hmem
    change (Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ) (f ⟨_, hex t⟩)).2 0 = _
    have he' : f ⟨_, hex t⟩ = pt ((if t < 0 then (1 : ℝ) else 2) • fun _ => 1) := he
    rw [he']
    simp only [pt, Bundle.Trivial.homeomorphProd_apply]
    split_ifs <;> simp
  have hclosed : IsClosed {t : ℝ | g t ≤ 1} := isClosed_le hg continuous_const
  have hset' : {t : ℝ | g t ≤ 1} = Set.Iio 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, hval, Set.mem_Iio]
    split_ifs with h <;> simp [h]
  rw [hset'] at hclosed
  exact absurd ((isClopen_iff.1 ⟨hclosed, isOpen_Iio⟩).resolve_left
    (Set.nonempty_Iio (a := (0 : ℝ))).ne_empty)
    ((Set.ne_univ_iff_exists_notMem _).2 ⟨0, lt_irrefl (0 : ℝ)⟩)

/-- Over the point a family is a submanifold of dimension `d`. -/
theorem isSubmanifold_of_point {r k d : ℕ} {Ω : Set ((Fin k → ℝ) × ExtSimplex 0)}
    {M : Set (Total r k 0)} (h : IsFamily d Ω M) : IsSubmanifold d (Total.toAmbient '' M) := by
  rintro e ⟨x, hx, rfl⟩
  obtain ⟨-, c, Φ, hc, hΦ, -⟩ := h.submersion x hx
  exact ⟨c, Φ, by omega, hΦ⟩

/-- A family lies over its base: the whole line is no family over a half line. -/
theorem not_isFamily_outside :
    ¬ IsFamily 1 {q : (Fin 1 → ℝ) × ExtSimplex 0 | q.1 0 < 1} (Set.univ : Set (Total 0 1 0)) :=
  fun h => lt_irrefl (1 : ℝ) (h.mem_domain (0, fun _ => 1, ExtSimplex.vertex 0) trivial)

/-- A family is proper over its base: an open half line is no family over the whole line. -/
theorem not_isFamily_half_line :
    ¬ IsFamily 1 Set.univ {x : Total 0 1 0 | 0 < x.2.1 0} := by
  intro h
  have hK : IsCompact (Set.Icc (0 : Fin 1 → ℝ) 1 ×ˢ {ExtSimplex.vertex (l := 0) 0}) :=
    isCompact_Icc.prod isCompact_singleton
  have hc := (h.isCompact_inter _ (Set.subset_univ _) hK).isClosed
  have hlim : Filter.Tendsto
      (fun n : ℕ => ((0, fun _ => 1 / ((n : ℝ) + 1), ExtSimplex.vertex 0) : Total 0 1 0))
      Filter.atTop (nhds (0, 0, ExtSimplex.vertex 0)) :=
    Filter.Tendsto.prodMk_nhds tendsto_const_nhds (Filter.Tendsto.prodMk_nhds
      (tendsto_pi_nhds.2 fun _ => tendsto_one_div_add_atTop_nhds_zero_nat) tendsto_const_nhds)
  have h0 := hc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => by
    refine ⟨(Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / ((n : ℝ) + 1)),
      ⟨fun _ => (Nat.one_div_pos_of_nat : (0 : ℝ) < 1 / ((n : ℝ) + 1)).le, fun _ => ?_⟩, rfl⟩
    rw [Pi.one_apply, div_le_one (by positivity)]
    simp)
  exact lt_irrefl (0 : ℝ) h0.1

/-- A structure is an isomorphism on each tangent space: collapsing the tangent vectors of the
line to the zero bundle gives none. -/
theorem not_isStructuredFamily_collapse :
    ¬ IsStructuredFamily (Fin 0 → ℝ) (R 0) 1 Set.univ
      {z : GraphInf (Fin 0 → ℝ) (R 0) 1 0 | z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧ z.2 = pt 0} := by
  intro h
  have h1 : Module.finrank ℝ (Fin 0 → ℝ) = 1 :=
    finrank_fibre h (z := (((0, (fun _ => 0), ExtSimplex.vertex 0), (0, 0)), pt 0)) ⟨rfl, rfl, rfl⟩
  simp at h1

/-- The first coordinate of the background space. -/
def coordU : Ambient 1 1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 2 → ℝ)))

/-- The coordinate of the line. -/
def coordT : Ambient 1 1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 2 → ℝ))))

/-- The barycentric coordinate of the second vertex. -/
def coordS : Ambient 1 1 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 2 → ℝ))))

/-- The equations of the zero set of a function in a family over the extended interval. -/
def levelEquation (h : Ambient 1 1 1 → ℝ) : Ambient 1 1 1 → Fin 2 → ℝ :=
  fun e => ![∑ i, e.2.2 i - 1, h e]

/-- The zero set of a function in the total space over the extended interval. -/
def levelSet (h : Ambient 1 1 1 → ℝ) : Set (Total 1 1 1) := {x | h x.toAmbient = 0}

theorem fderiv_levelEquation {h : Ambient 1 1 1 → ℝ} (hh : ContDiff ℝ ∞ h) (x w : Ambient 1 1 1) :
    fderiv ℝ (levelEquation h) x w = ![∑ i, w.2.2 i, fderiv ℝ h x w] := by
  have hs : HasFDerivAt (fun e : Ambient 1 1 1 => ∑ i, e.2.2 i - 1)
      ((ContinuousLinearMap.proj 0).comp (Ambient.simplexSum 1 1 1)) x := by
    have := (((ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
      (Ambient.simplexSum 1 1 1)).hasFDerivAt (x := x)).sub_const (1 : ℝ)
    simpa [Ambient.simplexSum_apply] using this
  have hd : HasFDerivAt (levelEquation h) (ContinuousLinearMap.pi
      ![(ContinuousLinearMap.proj 0).comp (Ambient.simplexSum 1 1 1), fderiv ℝ h x]) x := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa [levelEquation] using hs
    · simpa [levelEquation] using (hh.differentiable (by simp) x).hasFDerivAt
  rw [hd.fderiv]
  funext i
  fin_cases i <;> simp [Ambient.simplexSum_apply]

theorem isLocalEquation_levelSet {h : Ambient 1 1 1 → ℝ} (hh : ContDiff ℝ ∞ h)
    (x : Ambient 1 1 1) (hw : ∃ w : Ambient 1 1 1, ∑ i, w.2.2 i = 0 ∧ fderiv ℝ h x w = 1) :
    IsLocalEquation (Total.toAmbient '' levelSet h) x (levelEquation h) := by
  refine ⟨contDiff_pi.2 fun i => ?_, fun y => ?_, Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
  · fin_cases i
    · change ContDiff ℝ ∞ fun e : Ambient 1 1 1 => ∑ i, e.2.2 i - 1
      fun_prop
    · exact hh
  · obtain ⟨w, hw0, hw1⟩ := hw
    let v : Ambient 1 1 1 := (0, 0, ![y 0, 0])
    refine ⟨v + (y 1 - fderiv ℝ h x v) • w, ?_⟩
    rw [fderiv_levelEquation hh]
    have hw' : w.2.2 0 + w.2.2 1 = 0 := by simpa [Fin.sum_univ_two] using hw0
    funext i
    fin_cases i
    · simp [v, Fin.sum_univ_two]
      linear_combination (y 1 - fderiv ℝ h x v) * hw'
    · simp [hw1]
  · ext e
    simp only [Set.inter_univ, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      funext i
      fin_cases i
      · exact sub_eq_zero.2 z.2.2.2
      · exact hz
    · intro he
      exact ⟨(e.1, e.2.1, ⟨e.2.2, sub_eq_zero.1 (congrFun he 0)⟩), congrFun he 1, rfl⟩

/-- The function cutting out a point that is born: `u^2 = s`. -/
def fold (e : Ambient 1 1 1) : ℝ := coordU e ^ 2 - coordS e

/-- The function cutting out a moving parabola: `u = s t^2`. -/
def parabola (e : Ambient 1 1 1) : ℝ := coordU e - coordS e * coordT e ^ 2

theorem contDiff_fold : ContDiff ℝ ∞ fold := by unfold fold; fun_prop

theorem contDiff_parabola : ContDiff ℝ ∞ parabola := by unfold parabola; fun_prop

theorem fderiv_fold (x w : Ambient 1 1 1) :
    fderiv ℝ fold x w = 2 * coordU x * coordU w - coordS w := by
  have h : HasFDerivAt fold ((2 * coordU x) • coordU - coordS) x := by
    have := ((coordU.hasFDerivAt (x := x)).pow 2).sub coordS.hasFDerivAt
    exact this.congr_fderiv (by simp [two_mul, add_smul])
  rw [h.fderiv]
  simp

theorem fderiv_parabola (x w : Ambient 1 1 1) :
    fderiv ℝ parabola x w =
      coordU w - (coordS w * coordT x ^ 2 + coordS x * (2 * coordT x * coordT w)) := by
  have h : HasFDerivAt parabola _ x :=
    (coordU.hasFDerivAt (x := x)).sub
      ((coordS.hasFDerivAt (x := x)).mul ((coordT.hasFDerivAt (x := x)).pow 2))
  rw [h.fderiv]
  simp
  ring

theorem isLocalEquation_fold (x : Ambient 1 1 1) :
    IsLocalEquation (Total.toAmbient '' levelSet fold) x (levelEquation fold) :=
  isLocalEquation_levelSet contDiff_fold x
    ⟨(0, 0, ![1, -1]), by simp [Fin.sum_univ_two], by
      rw [fderiv_fold]; simp [coordU, coordS]⟩

/-- A point that is born at the parameter `0` is no family: the total space is a smooth closed
surface, but it does not submerse onto the parameters. -/
theorem not_isFamily_fold : ¬ IsFamily 1 Set.univ (levelSet fold) := by
  intro h
  let x : Total 1 1 1 := (0, 0, ExtSimplex.vertex 0)
  have hx : x ∈ levelSet fold := by
    simp [x, levelSet, fold, coordU, coordS, Total.toAmbient, ExtSimplex.vertex]
  obtain ⟨-, c, Φ, -, hΦ, -, hT⟩ := h.submersion x hx
  obtain ⟨e, he, hpe⟩ := hT ![1, -1] (by rw [mem_simplexDirection]; simp [Fin.sum_univ_two])
  have hker := hΦ.ker_fderiv_eq (isLocalEquation_fold x.toAmbient) ⟨x, hx, rfl⟩
  have he' : fderiv ℝ (levelEquation fold) x.toAmbient e = 0 := (SetLike.ext_iff.1 hker e).1 he
  rw [fderiv_levelEquation contDiff_fold, fderiv_fold] at he'
  have h1 := congrFun he' 1
  have h2 : e.2.2 1 = -1 := congrFun hpe 1
  simp [x, coordU, coordS, Total.toAmbient] at h1
  rw [h2] at h1
  norm_num at h1

theorem isLocalEquation_parabola (x : Ambient 1 1 1) :
    IsLocalEquation (Total.toAmbient '' levelSet parabola) x (levelEquation parabola) :=
  isLocalEquation_levelSet contDiff_parabola x
    ⟨((fun _ => 1), 0, 0), by simp, by rw [fderiv_parabola]; simp [coordU, coordT, coordS]⟩

/-- The parabolas `u = s t^2`, moving with the parameter `s`, form a family of curves. -/
theorem isFamily_parabola : IsFamily 1 Set.univ (levelSet parabola) := by
  refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x hx => ?_⟩
  · have hσ : levelSet parabola ∩ Prod.snd ⁻¹' K =
        (fun q : (Fin 1 → ℝ) × ExtSimplex 1 =>
          ((fun _ => q.2.1 1 * q.1 0 ^ 2, q) : Total 1 1 1)) '' K := by
      ext z
      constructor
      · rintro ⟨hz, hzK⟩
        refine ⟨z.2, hzK, Prod.ext (funext fun i => ?_) rfl⟩
        rw [Subsingleton.elim i 0]
        exact (sub_eq_zero.1 hz).symm
      · rintro ⟨q, hq, rfl⟩
        exact ⟨sub_self _, hq⟩
    rw [hσ]
    refine hK.image ((continuous_pi fun _ => ?_).prodMk continuous_id)
    exact ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)).mul
      (((continuous_apply 0).comp continuous_fst).pow 2)
  · refine ⟨⟨x, hx, rfl⟩, 2, levelEquation parabola, by rw [finrank_ambient],
      isLocalEquation_parabola _, fun e he => ?_, fun w hw => ?_⟩
    · rw [fderiv_levelEquation contDiff_parabola] at he
      change e.2.2 ∈ simplexDirection 1
      rw [mem_simplexDirection]
      exact congrFun he 0
    · rw [mem_simplexDirection] at hw
      refine ⟨((fun _ => w 1 * coordT x.toAmbient ^ 2), 0, w), ?_, rfl⟩
      rw [fderiv_levelEquation contDiff_parabola, fderiv_parabola]
      funext i
      fin_cases i
      · simpa using hw
      · simp [coordU, coordT, coordS]

theorem mem_verticalSpace_parabola {x : Total 1 1 1} (hx : x ∈ levelSet parabola)
    (v : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    v ∈ verticalSpace (levelSet parabola) x ↔ v.1 0 = 2 * x.2.2.1 1 * x.2.1 0 * v.2 0 := by
  change _ ∈ tangentSpace _ _ ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_parabola _) ⟨x, hx, rfl⟩, LinearMap.mem_ker]
  change fderiv ℝ (levelEquation parabola) x.toAmbient ((v.1, v.2, 0) : Ambient 1 1 1) = 0 ↔ _
  rw [fderiv_levelEquation contDiff_parabola, fderiv_parabola]
  constructor
  · intro h
    have := congrFun h 1
    simp [coordU, coordT, coordS, Total.toAmbient] at this
    linarith
  · intro h
    funext i
    fin_cases i <;> simp [coordU, coordT, coordS, Total.toAmbient, h]; ring

/-- The family of parabolas with the trivialisation of the tangent lines by projection to the
line is a structured family. -/
theorem exists_isStructuredFamily_parabola :
    ∃ f : verticalBundle (levelSet parabola) → TotalSpace (Fin 1 → ℝ) (R 1),
      IsBundleMap (Fin 1 → ℝ) (levelSet parabola) f ∧
        IsStructuredFamily (Fin 1 → ℝ) (R 1) 1 Set.univ (bundleGraph f) := by
  let f : verticalBundle (levelSet parabola) → TotalSpace (Fin 1 → ℝ) (R 1) := fun q => pt q.1.2.2
  have hf : IsBundleMap (Fin 1 → ℝ) (levelSet parabola) f := by
    refine ⟨(Bundle.Trivial.homeomorphProd PUnit (Fin 1 → ℝ)).symm.continuous.comp
      (continuous_const.prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))),
      fun x => ?_⟩
    let U : verticalSpace (levelSet parabola) x.1 ≃ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun v => v.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨((fun _ => 2 * x.1.2.2.1 1 * x.1.2.1 0 * w 0), w),
          (mem_verticalSpace_parabola x.2 _).2 rfl⟩
        left_inv := fun v => Subtype.ext (Prod.ext (funext fun i => Subsingleton.elim 0 i ▸
          ((mem_verticalSpace_parabola x.2 _).1 v.2).symm) rfl)
        right_inv := fun _ => rfl }
    exact ⟨PUnit.unit, U, fun v => rfl⟩
  exact ⟨f, hf, .of_isFamily isFamily_parabola hf rfl⟩

/-- A closed set need not be a family: the hyperbola `u t = 1` is not proper over the line. -/
theorem not_isFamily_hyperbola :
    ¬ IsFamily 1 Set.univ {x : Total 1 1 0 | x.1 0 * x.2.1 0 = 1} := by
  intro h
  have hK : IsCompact (Set.Icc (0 : Fin 1 → ℝ) 1 ×ˢ {ExtSimplex.vertex (l := 0) 0}) :=
    isCompact_Icc.prod isCompact_singleton
  have hb := ((h.isCompact_inter _ (Set.subset_univ _) hK).image
    (((continuous_apply (0 : Fin 1)).comp continuous_fst :
      Continuous fun x : Total 1 1 0 => x.1 0))).bddAbove
  obtain ⟨C, hC⟩ := hb
  have hpos : (0 : ℝ) < |C| + 1 := by positivity
  have := hC ⟨((fun _ => |C| + 1), (fun _ => (|C| + 1)⁻¹), ExtSimplex.vertex 0),
    ⟨mul_inv_cancel₀ hpos.ne', ⟨fun _ => (inv_pos.2 hpos).le, fun _ => ?_⟩, rfl⟩, rfl⟩
  · change |C| + 1 ≤ C at this
    linarith [le_abs_self C]
  · exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])

/-- Over the point the manifolds of a family are compact: the line of the background space is
closed and smooth, and no family of curves. -/
theorem not_isFamily_background_line :
    ¬ IsFamily 1 Set.univ (Set.univ : Set (Total 1 0 0)) := by
  intro h
  obtain ⟨C, hC⟩ := ((h.isCompact_inter _ (Set.subset_univ _)
    (isCompact_singleton (x := ((0 : Fin 0 → ℝ), ExtSimplex.vertex (l := 0) 0)))).image
      (((continuous_apply (0 : Fin 1)).comp continuous_fst :
        Continuous fun x : Total 1 0 0 => x.1 0))).bddAbove
  have := hC ⟨((fun _ => C + 1), 0, ExtSimplex.vertex 0), ⟨trivial, rfl⟩, rfl⟩
  change C + 1 ≤ C at this
  linarith

/-- The linear equations of the first vertex of the extended interval. -/
def vertexEquation : Ambient 0 1 1 →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) ((Fin 1 → ℝ) × (Fin 2 → ℝ)))

/-- A line that exists at one parameter only is no family of points: it does not submerse onto
the parameters. -/
theorem not_isFamily_one_parameter :
    ¬ IsFamily 0 Set.univ {x : Total 0 1 1 | x.2.2.1 1 = 0} := by
  intro h
  let x : Total 0 1 1 := (0, 0, ExtSimplex.vertex 0)
  have hx : x ∈ {x : Total 0 1 1 | x.2.2.1 1 = 0} := by simp [x, ExtSimplex.vertex]
  have hM : IsLocalEquation (Total.toAmbient '' {x : Total 0 1 1 | x.2.2.1 1 = 0}) x.toAmbient
      (fun e => vertexEquation e - ![1, 0]) := by
    refine isLocalEquation_affine _ _ (fun w => ⟨(0, 0, w), rfl⟩) isOpen_univ (Set.mem_univ _) ?_
    congr 1
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      funext i
      have hsum : z.2.2.1 0 + z.2.2.1 1 = 1 := by simpa [Fin.sum_univ_two] using z.2.2.2
      have hz' : z.2.2.1 1 = 0 := hz
      fin_cases i
      · change z.2.2.1 0 = 1
        linarith
      · exact hz'
    · intro (he : e.2.2 = ![1, 0])
      exact ⟨(e.1, e.2.1, ⟨e.2.2, by simp [he, Fin.sum_univ_two]⟩), congrFun he 1, rfl⟩
  obtain ⟨-, c, Φ, -, hΦ, -, hT⟩ := h.submersion x hx
  obtain ⟨e, he, hpe⟩ := hT ![1, -1] (by rw [mem_simplexDirection]; simp [Fin.sum_univ_two])
  have he' := (SetLike.ext_iff.1 (hΦ.ker_fderiv_eq hM ⟨x, hx, rfl⟩) e).1 he
  rw [fderiv_clm_sub_const, LinearMap.mem_ker] at he'
  have h1 : e.2.2 0 = 0 := congrFun he' 0
  have h2 : e.2.2 0 = 1 := congrFun hpe 0
  linarith

/-- The height `t` of a parabola in the plane as a function of its position `u`. -/
def turning (e : Ambient 1 1 1) : ℝ := coordT e - coordU e ^ 2

theorem contDiff_turning : ContDiff ℝ ∞ turning := by unfold turning; fun_prop

theorem fderiv_turning (x w : Ambient 1 1 1) :
    fderiv ℝ turning x w = coordT w - 2 * coordU x * coordU w := by
  have h : HasFDerivAt turning (coordT - (2 * coordU x) • coordU) x := by
    have := (coordT.hasFDerivAt (x := x)).sub ((coordU.hasFDerivAt (x := x)).pow 2)
    exact this.congr_fderiv (by simp [two_mul, add_smul])
  rw [h.fderiv]
  simp

/-- A family need not submerse onto the line: the parabola `t = u^2` turns at the height `0`. -/
theorem isFamily_turning :
    IsFamily 1 Set.univ {x : Total 1 1 1 | x.2.1 0 = x.1 0 ^ 2} := by
  have hset : {x : Total 1 1 1 | x.2.1 0 = x.1 0 ^ 2} = levelSet turning := by
    ext x
    exact sub_eq_zero.symm
  rw [hset]
  refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x hx => ?_⟩
  · have hcl : IsClosed (levelSet turning) :=
      isClosed_eq (contDiff_turning.continuous.comp Total.isInducing_toAmbient.continuous)
        continuous_const
    obtain ⟨C, hC⟩ := (hK.image
      ((continuous_apply (0 : Fin 1)).comp continuous_fst)).bddAbove
    refine (isCompact_Icc (a := fun _ : Fin 1 => -(|C| + 1)) (b := fun _ => |C| + 1)).prod hK
      |>.of_isClosed_subset (hcl.inter (hK.isClosed.preimage continuous_snd))
      fun z ⟨hz, hzK⟩ => ⟨?_, hzK⟩
    have h1 : z.1 0 ^ 2 ≤ |C| := by
      have h2 : z.2.1 0 ≤ C := hC ⟨z.2, hzK, rfl⟩
      have h3 : z.2.1 0 = z.1 0 ^ 2 := sub_eq_zero.1 hz
      linarith [le_abs_self C]
    constructor <;> intro i <;> rw [Subsingleton.elim i 0] <;>
      nlinarith [sq_nonneg (z.1 0 - 1), sq_nonneg (z.1 0 + 1), abs_nonneg C]
  · refine ⟨⟨x, hx, rfl⟩, 2, levelEquation turning, by rw [finrank_ambient],
      isLocalEquation_levelSet contDiff_turning _
        ⟨(0, (fun _ => 1), 0), by simp, by rw [fderiv_turning]; simp [coordU, coordT]⟩,
      fun e he => ?_, fun w hw => ⟨(0, 0, w), ?_, rfl⟩⟩
    · rw [fderiv_levelEquation contDiff_turning] at he
      change e.2.2 ∈ simplexDirection 1
      rw [mem_simplexDirection]
      exact congrFun he 0
    · rw [mem_simplexDirection] at hw
      rw [fderiv_levelEquation contDiff_turning, fderiv_turning]
      funext i
      fin_cases i
      · simpa using hw
      · simp [coordU, coordT]

/-- A bundle map may move along the base: over the line, to the trivial line bundle on `ℝ`. -/
theorem exists_isBundleMap_moving_base :
    ∃ f : verticalBundle (Set.univ : Set (Total 0 1 0)) →
        TotalSpace (Fin 1 → ℝ) (Bundle.Trivial ℝ (Fin 1 → ℝ)),
      IsBundleMap (Fin 1 → ℝ) Set.univ f ∧ ∀ q, (f q).proj = q.1.1.2.1 0 := by
  refine ⟨fun q => ⟨q.1.1.2.1 0, q.1.2.2⟩, ⟨?_, fun x => ?_⟩, fun q => rfl⟩
  · have hc : Continuous fun q : verticalBundle (Set.univ : Set (Total 0 1 0)) =>
        ((q.1.1.2.1 0, q.1.2.2) : ℝ × (Fin 1 → ℝ)) := by fun_prop
    exact (Bundle.Trivial.homeomorphProd ℝ (Fin 1 → ℝ)).symm.continuous.comp hc
  · let U : ((Fin 0 → ℝ) × (Fin 1 → ℝ)) ≃ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun v => v.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => (0, w)
        left_inv := fun v => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl }
    exact ⟨x.1.2.1 0, (LinearEquiv.ofTop _ (verticalSpace_univ x.1)).trans U, fun v => rfl⟩

/-- The graph records the tangent vectors in the background space. -/
theorem exists_velocity :
    ∃ G : Set (GraphInf (Fin 1 → ℝ) (R 1) 1 1),
      IsStructuredFamily (Fin 1 → ℝ) (R 1) 1 Set.univ G ∧ ∃ z ∈ G, z.1.2.1 0 ≠ 0 := by
  obtain ⟨f, -, hG⟩ := exists_isStructuredFamily_parabola
  let x : Total 1 1 1 := ((fun _ => 1), (fun _ => 1), ExtSimplex.vertex 1)
  have hx : x ∈ levelSet parabola := by
    simp [x, levelSet, parabola, coordU, coordS, coordT, Total.toAmbient, ExtSimplex.vertex]
  refine ⟨_, hG, _, ⟨⟨(x, ((fun _ => 2), fun _ => 1)), hx,
    (mem_verticalSpace_parabola hx _).2 (by simp [x, ExtSimplex.vertex])⟩, rfl⟩, ?_⟩
  simp [extendZero]


/-- A corner is no family of curves: families are smooth. -/
theorem not_isFamily_corner :
    ¬ IsFamily 1 Set.univ {x : Total 1 1 0 | x.1 0 = |x.2.1 0|} := by
  intro h
  let x : Total 1 1 0 := (0, 0, ExtSimplex.vertex 0)
  obtain ⟨hx, c, Φ, hc, hΦ, hker, -⟩ := h.submersion x (by simp [x])
  obtain ⟨v, hv, hne⟩ : ∃ v, fderiv ℝ Φ x.toAmbient v = 0 ∧ v ≠ 0 := by
    have h1 := hΦ.finrank_ker_add
    rw [finrank_ambient] at hc h1
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker
        (fderiv ℝ Φ x.toAmbient : Ambient 1 1 0 →ₗ[ℝ] Fin c → ℝ)) := by omega
    obtain ⟨⟨v, hv⟩, hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).1 hpos
    exact ⟨v, hv, fun e => hne (Subtype.ext e)⟩
  obtain ⟨γ, hγ, hγ0, hM⟩ := hΦ.exists_curve hx hv
  let u : ℝ → ℝ := fun s => (γ s).1 0
  let t : ℝ → ℝ := fun s => (γ s).2.1 0
  let cu : Ambient 1 1 0 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
  let ct : Ambient 1 1 0 →L[ℝ] ℝ := (ContinuousLinearMap.proj (0 : Fin 1)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hu : HasDerivAt u (v.1 0) 0 := cu.hasFDerivAt.comp_hasDerivAt 0 hγ
  have ht : HasDerivAt t (v.2.1 0) 0 := ct.hasFDerivAt.comp_hasDerivAt 0 hγ
  have h0 : u 0 = 0 ∧ t 0 = 0 := by
    simp [u, t, hγ0, x, Total.toAmbient]
  have habs : ∀ᶠ s in nhds (0 : ℝ), u s = |t s| := by
    filter_upwards [hM] with s hs
    obtain ⟨z, hz, hzs⟩ := hs
    simp only [u, t, ← hzs]
    exact hz
  have hu0 : v.1 0 = 0 := IsLocalMin.hasDerivAt_eq_zero
    (habs.mono fun s hs => by rw [h0.1, hs]; exact abs_nonneg _) hu
  have ht0 : v.2.1 0 = 0 := by
    refine ht.unique ?_
    rw [hu0, hasDerivAt_iff_isLittleO_nhds_zero] at hu
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, smul_zero, sub_zero, h0.1, h0.2] at hu ⊢
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO hu
    filter_upwards [habs] with s hs
    simp [hs]
  refine hne (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · rw [Subsingleton.elim i 0]; exact hu0
  · rw [Subsingleton.elim i 0]; exact ht0
  · rw [Subsingleton.elim (α := Fin 1) i 0]
    simpa [mem_simplexDirection, simplexProj, Fin.sum_univ_one] using hker v hv

/-- A homogeneous bijection of the plane that is not additive: each direction is stretched by
its own factor. -/
def stretch (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 + v 0 ^ 2 / (v 0 ^ 2 + v 1 ^ 2)) • v

/-- A bundle map is additive on each tangent plane: the stretching of the plane is none. -/
theorem not_isBundleMap_stretch :
    ¬ IsBundleMap (Fin 2 → ℝ) (Set.univ : Set (Total 0 2 0))
      fun q => pt (stretch q.1.2.2) := by
  rintro ⟨-, hL⟩
  obtain ⟨b, L, hLb⟩ := hL ⟨(0, 0, ExtSimplex.vertex 0), trivial⟩
  have hv : ∀ w : Fin 2 → ℝ, ((0, w) : (Fin 0 → ℝ) × (Fin 2 → ℝ)) ∈
      verticalSpace (Set.univ : Set (Total 0 2 0)) (0, 0, ExtSimplex.vertex 0) := fun w => by
    rw [verticalSpace_univ]; trivial
  have key : ∀ w, L ⟨(0, w), hv w⟩ = stretch w := fun w =>
    (congrArg (fun e : TotalSpace (Fin 2 → ℝ) (R 2) => e.2) (hLb ⟨(0, w), hv w⟩)).symm
  have h : L ⟨(0, ![1, 1]), hv _⟩ = L ⟨(0, ![1, 0]), hv _⟩ + L ⟨(0, ![0, 1]), hv _⟩ := by
    rw [← map_add]
    exact congrArg L (Subtype.ext (Prod.ext (Subsingleton.elim _ _) (by
      ext i; fin_cases i <;> simp)))
  rw [key, key, key] at h
  have h0 := congrFun h 0
  norm_num [stretch] at h0

end

noncomputable section

variable {k l : ℕ}

/-- The conditions of the sheaf model: over any base, a family is a submanifold of dimension
`d + l` lying over the base, whose projection to the base is a proper map and whose projection
to the parameters is a submersion. -/
theorem isFamily_iff_isProperMap {r d : ℕ} (Ω : Set ((Fin k → ℝ) × ExtSimplex l))
    (M : Set (Total r k l)) :
    IsFamily d Ω M ↔ ∃ h : ∀ x ∈ M, x.2 ∈ Ω,
      IsProperMap (fun x : M => (⟨x.1.2, h x.1 x.2⟩ : Ω)) ∧
        IsSubmanifold (d + l) (Total.toAmbient '' M) ∧
        ∀ x ∈ M, (tangentSpace (Total.toAmbient '' M) x.toAmbient).map (simplexProj r k l) =
          simplexDirection l := by
  constructor
  · intro h
    refine ⟨h.mem_domain, isProperMap_iff_isCompact_preimage.2
      ⟨Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _, fun K hK => ?_⟩,
      ?_, fun x hx => ((isSubmersiveOnAt_iff_map_tangentSpace (M := Total.toAmbient '' M) (x := x.toAmbient) ⟨x, hx, rfl⟩).1
        (h.submersion x hx)).2⟩
    · rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      convert h.isCompact_inter (Subtype.val '' K) (fun _ ⟨y, _, hy⟩ => hy ▸ y.2)
        (hK.image continuous_subtype_val) using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, _, hy, rfl⟩
      · rintro ⟨hx, y, hy, hxy⟩
        exact ⟨⟨x, hx⟩, by
          have hy' : (⟨x.2, h.mem_domain x hx⟩ : Ω) = y := Subtype.ext hxy.symm
          exact (Set.mem_preimage).2 (hy' ▸ hy), rfl⟩
    · rintro e ⟨x, hx, rfl⟩
      exact ((isSubmersiveOnAt_iff_map_tangentSpace (M := Total.toAmbient '' M) (x := x.toAmbient) ⟨x, hx, rfl⟩).1 (h.submersion x hx)).1
  · rintro ⟨h, hp, hsub, hT⟩
    refine ⟨h, fun K hK hKc => ?_, fun x hx => (isSubmersiveOnAt_iff_map_tangentSpace (M := Total.toAmbient '' M) (x := x.toAmbient)
      ⟨x, hx, rfl⟩).2 ⟨hsub _ ⟨x, hx, rfl⟩, hT x hx⟩⟩
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set Ω) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        Set.inter_eq_right.2 hK]
      exact hKc
    convert (hp.isCompact_preimage hK').image continuous_subtype_val using 1
    ext x
    exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun ⟨y, hy, he⟩ => he ▸ ⟨y.2, hy⟩⟩

/-- The definition of the sheaf `D_d(-; n)` at an extended simplex: with one height and all
heights allowed, properness is properness over the heights and the parameters. -/
theorem isFamily_univ_iff_isProperMap {r d : ℕ} (M : Set (Total r 1 l)) :
    IsFamily d Set.univ M ↔ IsProperMap (fun x : M => x.1.2) ∧
      IsSubmanifold (d + l) (Total.toAmbient '' M) ∧
        ∀ x ∈ M, (tangentSpace (Total.toAmbient '' M) x.toAmbient).map (simplexProj r 1 l) =
          simplexDirection l := by
  rw [isFamily_iff_isProperMap]
  constructor
  · rintro ⟨h, hp, h'⟩
    exact ⟨(Homeomorph.Set.univ _).isProperMap.comp hp, h'⟩
  · rintro ⟨hp, h'⟩
    exact ⟨fun _ _ => trivial, (Homeomorph.Set.univ _).symm.isProperMap.comp hp, h'⟩

/-- The dimension is that of the members: the line is no family of surfaces. -/
theorem not_isFamily_surfaces : ¬ IsFamily 2 Set.univ (Set.univ : Set (Total 0 1 0)) := fun h => by
  have h1 := finrank_verticalSpace h (x := (0, 0, ExtSimplex.vertex 0)) trivial
  rw [verticalSpace_univ, finrank_top] at h1
  simp at h1

/-- A bundle map is onto each fibre: the line included in the plane is none. -/
theorem not_isBundleMap_line_plane :
    ¬ IsBundleMap (Fin 2 → ℝ) (Set.univ : Set (Total 0 1 0))
      fun q => pt ![q.1.2.2 0, 0] := by
  rintro ⟨-, hL⟩
  obtain ⟨b, L, -⟩ := hL ⟨(0, 0, ExtSimplex.vertex 0), trivial⟩
  have h1 := L.finrank_eq
  rw [verticalSpace_univ, finrank_top] at h1
  simp at h1

/-- The Gauss map of a family of bordisms, covered by the identity of its vertical planes, is a
bundle map to the tautological bundle. -/
theorem isBundleMap_gauss {r n d : ℕ} {k : Fin d → ℕ} (σ : PBordSimplex r n d k l) :
    IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M σ.gaussStr.total ∧
      ∀ x : σ.M, (σ.gauss x).toSubmodule = verticalPlane σ.M x :=
  ⟨⟨σ.gaussStr.continuous_triv,
    fun x => ⟨σ.gaussStr.base x, σ.gaussStr.triv x, fun _ => rfl⟩⟩, σ.toSubmodule_gauss⟩

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A bundle map followed by a continuous fibrewise linear isomorphism of the target is a bundle
map, as for the change of a tangential structure. -/
theorem isBundleMap_comp {Y : Type} {F' : Type} {E' : Y → Type} [∀ y, AddCommGroup (E' y)]
    [∀ y, Module ℝ (E' y)] [TopologicalSpace (TotalSpace F' E')] {r : ℕ}
    {M : Set (Total r k l)} {f : verticalBundle M → TotalSpace F E} (hf : IsBundleMap F M f)
    (Φ : TotalSpace F E → TotalSpace F' E') (hΦ : Continuous Φ)
    (hlin : ∀ b, ∃ (b' : Y) (L : E b ≃ₗ[ℝ] E' b'), ∀ v, Φ ⟨b, v⟩ = ⟨b', L v⟩) :
    IsBundleMap F' M (Φ ∘ f) := by
  refine ⟨hΦ.comp hf.1, fun x => ?_⟩
  obtain ⟨b, L, hLb⟩ := hf.2 x
  obtain ⟨b', L', hL'⟩ := hlin b
  exact ⟨b', L.trans L', fun v => (congrArg Φ (hLb v)).trans (hL' (L v))⟩

/-- The line is a `θ`-manifold for the first axis `θ`: the lift of its Gauss map, covered by the
inclusion of the tangent line, is a structure, and its graph is not empty. -/
theorem exists_isStructuredFamily_axis :
    ∃ G : Set (GraphInf (EuclideanSpace ℝ (Fin 1))
        (TangentialFibre TangentialStructureSanity.axis) 1 l),
      IsStructuredFamily (EuclideanSpace ℝ (Fin 1))
        (TangentialFibre TangentialStructureSanity.axis) 1 Set.univ G ∧ G.Nonempty := by
  let e : ((Fin 0 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] ℕ →₀ ℝ :=
    (Finsupp.lsingle 0).comp ((LinearMap.proj (0 : Fin 1)).comp (LinearMap.snd ℝ _ _))
  have he : Function.Injective e := fun a b h => by
    have h0 : a.2 0 = b.2 0 := Finsupp.single_injective 0 h
    exact Prod.ext (Subsingleton.elim _ _) (funext fun i => Subsingleton.elim 0 i ▸ h0)
  obtain ⟨f, hf, -⟩ := exists_isStructuredFamily_of_lift TangentialStructureSanity.axis
    (isFamily_univ (k := 1) (l := l)) e he (fun _ => ()) continuous_const fun x => by
      rw [verticalSpace_univ, Submodule.map_top]
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨i, rfl⟩
        refine ⟨(0, fun _ => 1), ?_⟩
        ext m
        simp [e, TopCat.finiteCoordinates_apply, Finsupp.single_apply]
        split_ifs <;> simp_all
      · rintro _ ⟨v, rfl⟩
        have h1 : e v = v.2 0 • TopCat.finiteCoordinates 1 (EuclideanSpace.single 0 1) := by
          ext m
          simp [e, TopCat.finiteCoordinates_apply, Finsupp.single_apply]
          split_ifs <;> simp_all
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  exact ⟨_, hf, _, ⟨((0, 0, ExtSimplex.vertex 0), 0), trivial, Submodule.zero_mem _⟩, rfl⟩

/-- Among the bundle maps into `θ^*γ_d`, the strict lifts of the Gauss map are those which send
a tangent vector to itself in `ℝ^∞`: such a map exists exactly when the Gauss map lifts through
`θ` continuously. -/
theorem exists_lift_iff_exists_isBundleMap {X : Type} [TopologicalSpace X] {r d : ℕ}
    (θ : C(X, TopCat.infiniteGrassmannian d)) {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    {M : Set (Total r k l)} (hM : IsFamily d Ω M)
    (e : ((Fin r → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ℕ →₀ ℝ) (he : Function.Injective e) :
    (∃ g : M → X, Continuous g ∧ ∀ x : M, (θ (g x)).1 = (verticalSpace M x.1).map e) ↔
      ∃ f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
        IsBundleMap (EuclideanSpace ℝ (Fin d)) M f ∧
          ∀ q : verticalBundle M, TangentialFibre.vec (f q).snd = e q.1.2 := by
  constructor
  · rintro ⟨g, hg, hlift⟩
    obtain ⟨f, -, hval⟩ :=
      exists_isStructuredFamily_of_lift θ hM e he g hg hlift
    refine ⟨f, ⟨?_, fun x => ?_⟩, fun q => (hval q).2⟩
    · exact continuous_induced_rng.2 (((hg.comp (Continuous.subtype_mk
        (continuous_fst.comp continuous_subtype_val) _)).prodMk (continuous_pi fun m =>
          (LinearMap.continuous_of_finiteDimensional ((Finsupp.lapply m).comp e)).comp
            (continuous_snd.comp continuous_subtype_val))).congr fun q =>
              Prod.ext (hval q).1.symm (congrArg (fun w : ℕ →₀ ℝ => (⇑w : ℕ → ℝ)) (hval q).2.symm))
    · let L : verticalSpace M x.1 →ₗ[ℝ] TangentialFibre θ (g x) :=
        { toFun := fun v => (⟨e v.1, (hlift x).symm ▸ Submodule.mem_map_of_mem v.2⟩ :
            ↥(θ (g x)).1)
          map_add' := fun v w => TangentialFibre.vec_injective (map_add e v.1 w.1)
          map_smul' := fun c v => TangentialFibre.vec_injective (map_smul e c v.1) }
      refine ⟨g x, LinearEquiv.ofBijective L ⟨fun v w h => Subtype.ext (he
        (congrArg TangentialFibre.vec h)), fun w => ?_⟩, fun v => ?_⟩
      · obtain ⟨v, hv, hvw⟩ : TangentialFibre.vec w ∈ (verticalSpace M x.1).map e :=
          hlift x ▸ TangentialFibre.vec_mem w
        exact ⟨⟨v, hv⟩, TangentialFibre.vec_injective hvw⟩
      · exact TangentialStructureSanity.eq_of_proj_eq_of_vec_eq θ _ _ (hval _).1 (hval _).2
  · rintro ⟨f, hf, hval⟩
    obtain ⟨g, hg, hbase⟩ := exists_continuous_base
      (continuous_fst.comp (continuous_induced_dom (f := TangentialFibre.incl))) hf
    refine ⟨g, hg, fun x => ?_⟩
    obtain ⟨b, L, hL⟩ := hf.2 x
    have hb : g x = b := by
      rw [← hbase ⟨(x.1, ((0 : verticalSpace M x.1) : _)), x.2, Submodule.zero_mem _⟩]
      exact congrArg TotalSpace.proj (hL 0)
    rw [hb]
    ext w
    constructor
    · intro hw
      obtain ⟨v, hv⟩ := L.surjective (⟨w, hw⟩ : ↥(θ b).1)
      refine ⟨v.1, v.2, ?_⟩
      rw [← hval ⟨(x.1, v.1), x.2, v.2⟩, hL v]
      exact congrArg TangentialFibre.vec hv
    · rintro ⟨v, hv, rfl⟩
      rw [← hval ⟨(x.1, v), x.2, hv⟩, hL ⟨v, hv⟩]
      exact TangentialFibre.vec_mem _

/-- The point whose coordinate `i` is the smooth step of `s₀ - i`, for `s` in the extended
interval: near each parameter finitely many coordinates suffice, and no finite number for all. -/
def climbingGraph : Set (GraphInf (Fin 0 → ℝ) (R 0) 0 1) :=
  {z | (∀ i : ℕ, z.1.1.1 i = Real.smoothTransition (z.1.1.2.2.1 0 - i)) ∧ z.1.2.1 = 0}

/-- The smooth section of `N` coordinates cutting the climbing point out. -/
def climbingEquation (N : ℕ) (e : Ambient N 0 1) : Fin N → ℝ :=
  fun i => e.1 i - Real.smoothTransition (e.2.2 0 - i)

theorem contDiff_climbingEquation (N : ℕ) : ContDiff ℝ ∞ (climbingEquation N) :=
  contDiff_pi.2 fun i => ((contDiff_apply ℝ ℝ i).comp contDiff_fst).sub
    (Real.smoothTransition.contDiff.comp
      (((contDiff_apply ℝ ℝ (0 : Fin 2)).comp (contDiff_snd.comp contDiff_snd)).sub contDiff_const))

theorem isFamily_climbing (N : ℕ) :
    IsFamily 0 Set.univ
      (Total.fibreMap (climbingEquation N) ⁻¹' pointsSet {(0 : Fin N → ℝ)}) := by
  have hs : ∀ (x : Ambient N 0 1) u, ∃ v, fderiv ℝ (climbingEquation N) x (v, 0) = u := by
    intro x u
    refine ⟨u, ?_⟩
    have hd := (contDiff_climbingEquation N).differentiable (by simp) x
    have hline : HasDerivAt (fun t : ℝ => climbingEquation N (x + t • (u, 0)))
        (fderiv ℝ (climbingEquation N) x (u, 0)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • ((u, 0) : Ambient N 0 1)) (u, 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((u, 0) : Ambient N 0 1)).const_add x
      have hF : HasFDerivAt (climbingEquation N) (fderiv ℝ (climbingEquation N) x)
          (x + (0 : ℝ) • ((u, 0) : Ambient N 0 1)) := by simpa using hd.hasFDerivAt
      exact hF.comp_hasDerivAt 0 hl
    have heq : (fun t : ℝ => climbingEquation N (x + t • (u, 0))) =
        fun t => climbingEquation N x + t • u := by
      funext t i
      simp [climbingEquation]
      ring
    rw [heq] at hline
    exact hline.unique (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (climbingEquation N x))
  refine ⟨fun _ _ => trivial, fun K _ hK => ?_, fun x hx => ?_⟩
  · let σ : (Fin 0 → ℝ) × ExtSimplex 1 → Total N 0 1 :=
      fun q => (fun i => Real.smoothTransition (q.2.1 0 - i), q)
    have hσ : Continuous σ := (continuous_pi fun i => Real.smoothTransition.continuous.comp
      (((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const)).prodMk continuous_id
    convert hK.image hσ using 1
    ext z
    constructor
    · rintro ⟨hz, hzK⟩
      refine ⟨z.2, hzK, Prod.ext (funext fun i => ?_) rfl⟩
      exact (sub_eq_zero.1 (congrFun (Finset.mem_singleton.1 hz) i)).symm
    · rintro ⟨q, hq, rfl⟩
      exact ⟨Finset.mem_singleton.2 (funext fun i => sub_self _), hq⟩
  · rw [Total.image_preimage_fibreMap]
    refine IsSubmersiveOnAt.preimage_of_lift ((contDiff_climbingEquation N).prodMk contDiff_snd)
      (fun e => ?_) (fun e => congrArg Prod.snd
        (snd_fderiv_fibreMap (contDiff_climbingEquation N) x.toAmbient e))
      ((isFamily_pointsSet {(0 : Fin N → ℝ)}).submersion _ hx)
    obtain ⟨e', he', h2⟩ := exists_fderiv_fibreMap_eq (contDiff_climbingEquation N)
      (hs x.toAmbient) e
    exact ⟨e', he', congrArg Prod.snd h2⟩

/-- The climbing point is a structured family. -/
theorem isStructuredFamily_climbing :
    IsStructuredFamily (Fin 0 → ℝ) (R 0) 0 Set.univ climbingGraph := by
  intro s
  obtain ⟨N, hN⟩ := exists_nat_gt (s.1 0)
  let U : Set (ExtSimplex 1) := {t | t.1 0 < N}
  have hU : IsOpen U := isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const
  let M : Set (Total N 0 1) :=
    Total.fibreMap (climbingEquation N) ⁻¹' pointsSet {(0 : Fin N → ℝ)} ∩
      Prod.snd ⁻¹' (Prod.snd ⁻¹' U)
  have hM : IsFamily 0 (Set.univ ∩ Prod.snd ⁻¹' U) M :=
    (isFamily_climbing N).inter (hU.preimage continuous_snd)
  have hsub : ∀ x ∈ M, Subsingleton (verticalSpace M x) := fun x hx =>
    Module.finrank_zero_iff.1 (finrank_verticalSpace hM hx)
  refine ⟨U, hU, hN, N, M, fun _ => pt 0, hM, ⟨continuous_const, fun x => ?_⟩, ?_⟩
  · exact ⟨PUnit.unit, LinearEquiv.ofFinrankEq _ _
      ((finrank_verticalSpace hM x.2).trans (Module.finrank_fin_fun ℝ).symm),
      fun v => congrArg (TotalSpace.mk _) (funext fun i => i.elim0)⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨fun i => ?_, ?_⟩, q.2.1.2⟩
    · have hq : ∀ j : Fin N, q.1.1.1 j = Real.smoothTransition (q.1.1.2.2.1 0 - j) := fun j =>
        sub_eq_zero.1 (congrFun (Finset.mem_singleton.1 q.2.1.1) j)
      change extendZero N q.1.1.1 i = Real.smoothTransition (q.1.1.2.2.1 0 - i)
      by_cases h : i < N
      · simpa [extendZero, h] using hq ⟨i, h⟩
      · have h1 : q.1.1.2.2.1 0 < N := q.2.1.2
        have h2 : (N : ℝ) ≤ i := by exact_mod_cast not_lt.1 h
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        simp [extendZero, h]
    · have := hsub q.1.1 q.2.1
      have h0 : q.1.2 = 0 :=
        congrArg Subtype.val (Subsingleton.elim (⟨q.1.2, q.2.2⟩ : verticalSpace M q.1.1) 0)
      change extendZero N q.1.2.1 = 0
      rw [h0]
      exact funext fun i => by simp [extendZero]
  · rintro ⟨⟨hz, hv⟩, hzU⟩
    have hzU' : z.1.1.2.2.1 0 < N := hzU
    let x : Total N 0 1 := (fun i => z.1.1.1 i, z.1.1.2)
    have hx : x ∈ M := ⟨Finset.mem_singleton.2 (funext fun i => sub_eq_zero.2 (hz i)), hzU⟩
    refine ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_⟩
    · funext i
      by_cases h : i < N
      · simp [Total.toInf, extendZero, h, x]
      · have h2 : (N : ℝ) ≤ i := by exact_mod_cast not_lt.1 h
        rw [hz i, Real.smoothTransition.zero_of_nonpos (by linarith)]
        simp [Total.toInf, extendZero, h]
    · refine Prod.ext ?_ (Subsingleton.elim _ _)
      rw [hv]
      exact funext fun i => by simp [extendZero]
    · exact congrArg (TotalSpace.mk _) (Subsingleton.elim _ _)

/-- No number of coordinates serves the whole climbing point. -/
theorem not_exists_isFamily_climbing :
    ¬ ∃ (r : ℕ) (M : Set (Total r 0 1)) (f : verticalBundle M → TotalSpace (Fin 0 → ℝ) (R 0)),
      bundleGraph f = climbingGraph := by
  rintro ⟨r, M, f, hG⟩
  let s : ExtSimplex 1 := ⟨![r + 1, -r], by simp [Fin.sum_univ_two]⟩
  obtain ⟨q, hq⟩ := (Set.ext_iff.1 hG
    (((fun i => Real.smoothTransition ((r : ℝ) + 1 - i), 0, s), (0, 0)), pt 0)).2
      ⟨fun i => rfl, rfl⟩
  have h := congrFun (congrArg (fun y => y.1.1.1) hq : extendZero r q.1.1.1 = _) r
  simp [extendZero] at h

/-- The source's structure of a trivial action on a background space `Y`: a bundle map to the
trivial bundle over `Y` is a framing together with a continuous map from the family to `Y`. -/
theorem isBundleMap_background_iff {Y : Type} [TopologicalSpace Y] {r : ℕ}
    {M : Set (Total r k l)} {m : ℕ}
    (f : verticalBundle M → TotalSpace (Fin m → ℝ) (Bundle.Trivial Y (Fin m → ℝ))) :
    IsBundleMap (Fin m → ℝ) M f ↔ IsBundleMap (Fin m → ℝ) M (fun q => pt (f q).2) ∧
      ∃ g : M → Y, Continuous g ∧ ∀ q : verticalBundle M, (f q).proj = g ⟨q.1.1, q.2.1⟩ := by
  have hY := (Bundle.Trivial.homeomorphProd Y (Fin m → ℝ)).continuous
  constructor
  · rintro ⟨hf, hL⟩
    refine ⟨⟨(Bundle.Trivial.homeomorphProd PUnit (Fin m → ℝ)).symm.continuous.comp
      (continuous_const.prodMk (continuous_snd.comp (hY.comp hf))), fun x => ?_⟩,
      exists_continuous_base (continuous_fst.comp hY) ⟨hf, hL⟩⟩
    obtain ⟨b, L, hLb⟩ := hL x
    exact ⟨PUnit.unit, L, fun v => congrArg (fun e : TotalSpace (Fin m → ℝ) _ => pt e.2) (hLb v)⟩
  · rintro ⟨⟨hf, hL⟩, g, hg, hgf⟩
    refine ⟨((Bundle.Trivial.homeomorphProd Y (Fin m → ℝ)).symm.continuous.comp
      ((hg.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
        fun q => q.2.1)).prodMk (continuous_snd.comp
          ((Bundle.Trivial.homeomorphProd PUnit (Fin m → ℝ)).continuous.comp hf)))).congr
      fun q => ?_, fun x => ?_⟩
    · exact TotalSpace.ext (hgf q).symm HEq.rfl
    · obtain ⟨b, L, hLb⟩ := hL x
      exact ⟨g x, L, fun v => TotalSpace.ext (hgf _) (heq_of_eq
        (congrArg (fun e : TotalSpace (Fin m → ℝ) (R m) => e.2) (hLb v)))⟩

/-- A structured family over an open base is the same as a set which over a neighbourhood of
each compact set of parameters is the graph of a family in finitely many coordinates: the bound
of the source's `D_d(X)`. -/
theorem isStructuredFamily_iff_isCompact {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {d : ℕ}
    {Ω : Set ((Fin k → ℝ) × ExtSimplex l)} {G : Set (GraphInf F E k l)} (hΩ : IsOpen Ω) :
    IsStructuredFamily F E d Ω G ↔ ∀ K : Set (ExtSimplex l), IsCompact K →
      ∃ U : Set (ExtSimplex l), IsOpen U ∧ K ⊆ U ∧
        ∃ (r : ℕ) (M : Set (Total r k l)) (f : verticalBundle M → TotalSpace F E),
          IsFamily d (Ω ∩ Prod.snd ⁻¹' U) M ∧ IsBundleMap F M f ∧
            bundleGraph f = G ∩ {z | z.1.1.2.2 ∈ U} := by
  refine ⟨fun h K hK => h.exists_of_isCompact hΩ hK, fun h s => ?_⟩
  obtain ⟨U, hU, hs, data⟩ := h {s} isCompact_singleton
  exact ⟨U, hU, hs rfl, data⟩

end

end CobordismProgram.StructuredFamilySanity
