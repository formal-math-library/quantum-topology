import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEdges
import Canon.Lemmas.InfinityCat.PathPointInitial
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# The atlas of a base change from the charts

Let the charts `w i` of `U` receive smooth maps from one smooth point `w₀` through which every
map from `w₀` to a point over a field factors, as for the point over the product of their
algebras, and let them cover `U` with members over which `Y ⟶ U` is empty.  Then dg points with
strongly initial arrows from `w₀` and from the charts are affines smooth over `Y`, both cover it,
and edges between them over those from `w₀` are smooth and see every prime of the first.

## Main results

* `DerivedGeometry.DiscretePoint.exists_factor_of_bijective`: fields see one factor of a product.
* `DerivedGeometry.Prestack.exists_chartCover`: the atlas with its maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map from a finite product of algebras to a field factors through one of them. -/
private theorem exists_factor_pi {ι : Type*} [Finite ι] {R K : Type u} [CommRing R] [Algebra k R]
    [Field K] [Algebra k K] {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)]
    (π : ∀ i, R →ₐ[k] S i) (h : Function.Bijective fun a i ↦ π i a) (ε : R →ₐ[k] K) :
    ∃ (i : ι) (φ : S i →ₐ[k] K), φ.comp (π i) = ε := by
  classical
  have := Fintype.ofFinite ι
  let E : R ≃ₐ[k] ∀ i, S i := AlgEquiv.ofBijective (AlgHom.pi π) h
  let ε' : (∀ i, S i) →ₐ[k] K := ε.comp E.symm.toAlgHom
  obtain ⟨i, hi⟩ : ∃ i, ε' (Pi.single i 1) ≠ 0 := by
    by_contra h'
    push Not at h'
    have h₁ : (1 : K) = ∑ i, ε' (Pi.single i 1) := by
      rw [← map_sum, Finset.univ_sum_single (fun _ ↦ (1 : _))]
      exact (map_one ε').symm
    exact one_ne_zero (h₁.trans (Finset.sum_eq_zero fun i _ ↦ h' i))
  have hone : ε' (Pi.single i 1) = 1 := mul_left_cancel₀ hi (by
    rw [mul_one, ← map_mul, ← Pi.single_mul, one_mul])
  have hmul : ∀ a : ∀ j, S j, ε' (Pi.single i (a i)) = ε' a := fun a ↦ by
    have e : Pi.single i (a i) = a * Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [e, map_mul, hone, mul_one]
  let φ : S i →ₐ[k] K :=
    { toFun := fun b ↦ ε' (Pi.single i b)
      map_one' := hone
      map_mul' := fun b b' ↦ by rw [Pi.single_mul, map_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun b b' ↦ by rw [Pi.single_add, map_add]
      commutes' := fun c ↦ (hmul (algebraMap k _ c)).trans (ε'.commutes c) }
  exact ⟨i, φ, AlgHom.ext fun a ↦ (hmul (E a)).trans (congrArg ε (E.symm_apply_apply a))⟩

/-- Every prime of an algebra is the kernel of a map to a field. -/
private theorem exists_field_kernel (R : CommAlgCat.{u} k) (p : PrimeSpectrum R) :
    ∃ (K : CommAlgCat.{u} k) (φ : R ⟶ K), IsField K ∧ ∀ a, φ.hom a = 0 ↔ a ∈ p.asIdeal :=
  ⟨CommAlgCat.of k p.asIdeal.ResidueField,
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R p.asIdeal.ResidueField),
    Field.toIsField p.asIdeal.ResidueField, fun _ ↦ Ideal.algebraMap_residueField_eq_zero⟩

/-- A prime that is the kernel of a composite into a field is seen along the first map. -/
private theorem mem_range_comap {R S K : CommAlgCat.{u} k} (hK : IsField K) (f : R ⟶ S)
    (g : S ⟶ K) {p : PrimeSpectrum R} (h : ∀ a, (f ≫ g).hom a = 0 ↔ a ∈ p.asIdeal) :
    p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) := by
  let _ : Field K := hK.toField
  refine ⟨PrimeSpectrum.comap g.hom.toRingHom ⟨⊥, Ideal.isPrime_bot⟩,
    PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)⟩
  show g.hom (f.hom a) ∈ (⊥ : Ideal K) ↔ _
  rw [Ideal.mem_bot]
  exact h a

/-- **Fields see one factor.**  An edge to a point over a field factors through one of finitely
many edges that make the algebra at their source the product of those at their ends. -/
theorem DiscretePoint.exists_factor_of_bijective {P : SSet.{u + 1}}
    {p : P ⟶ animatedAlgebras k} (hp : leftFibrations p) {ι : Type*} [Finite ι]
    {x₀ : DiscretePoint p} {x : ι → DiscretePoint p} (r : ∀ i, Edge x₀.pt (x i).pt)
    (hr : Function.Bijective fun (a : x₀.R) i ↦ (DiscretePoint.hom (r i)).hom a)
    {z : DiscretePoint p} (hz : IsField z.R) (e : Edge x₀.pt z.pt) :
    ∃ (i : ι) (d : Edge (x i).pt z.pt), Nonempty (Edge.CompStruct (r i) d e) := by
  let _ : Field z.R := hz.toField
  obtain ⟨i, φ, hφ⟩ := exists_factor_pi (S := fun i ↦ ((x i).R : Type u))
    (fun i ↦ (DiscretePoint.hom (r i)).hom) hr (DiscretePoint.hom e).hom
  obtain ⟨d, -, hd⟩ := DiscretePoint.exists_factor hp (r i) e (φ := CommAlgCat.ofHom φ)
    (CommAlgCat.hom_ext hφ)
  exact ⟨i, d, hd⟩

namespace Prestack

variable [Algebra ℚ k] {Y U : Prestack k} [Quasicategory U.points] [Quasicategory Y.points]
  (G : Y.points ⟶ U.points)

omit [Algebra ℚ k] [Quasicategory U.points] [Quasicategory Y.points] in
/-- An edge whose vertex is strongly initial is the edge of a strongly initial point over its
source. -/
private theorem exists_chartPoint_of_isStronglyInitial {w : U.points _⦋0⦌} {y : Y.points _⦋0⦌}
    {b : Edge w (G.app _ y)} (hb : IsStronglyInitial (underObjects.ofEdge (G := G) b)) :
    ∃ c : (pointFibreProduct G w : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c ∧ c.1.1 = y ∧
      (slicePointEdge c.1.2).edge = b.edge :=
  underObjects.exists_isStronglyInitial_pointFibreProduct hb

/-- An edge between the points of two charts over a smooth edge is smooth, and the edges out of
the first point whose images factor through that edge have the maps on `π₀` of composites with
it. -/
private theorem isSmooth_and_exists_factor (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hG : G ≫ U.proj = Y.proj) {w₀ w : U.points _⦋0⦌} (r : Edge w₀ w)
    (hr : animatedAlgebras.IsSmooth (U.proj.app _ r.edge)) {y₀ y : Y.points _⦋0⦌}
    {b₀ : Edge w₀ (G.app _ y₀)} (hb₀ : IsStronglyInitial (underObjects.ofEdge (G := G) b₀))
    {b : Edge w (G.app _ y)} (hb : IsStronglyInitial (underObjects.ofEdge (G := G) b))
    (e : Edge y₀ y)
    (he : homMk (V := (truncation 2).obj U.points) b₀.toTruncated ≫ homMk (e.map G).toTruncated =
      homMk r.toTruncated ≫ homMk b.toTruncated) :
    animatedAlgebras.IsSmooth (Y.proj.app _ e.edge) ∧
      ∀ (z : Y.points _⦋0⦌) (a : Edge y₀ z) (d : Edge w (G.app _ z)),
        homMk (V := (truncation 2).obj U.points) r.toTruncated ≫ homMk d.toTruncated =
            homMk b₀.toTruncated ≫ homMk (a.map G).toTruncated →
          ∃ g : Edge y z, pointMap (animatedAlgebras.piZero k) Y.proj e ≫
            pointMap (animatedAlgebras.piZero k) Y.proj g =
              pointMap (animatedAlgebras.piZero k) Y.proj a := by
  obtain ⟨c₀, hc₀, rfl, hc₀e⟩ := exists_chartPoint_of_isStronglyInitial G hb₀
  obtain ⟨c, hc, rfl, hce⟩ := exists_chartPoint_of_isStronglyInitial G hb
  obtain rfl : b₀ = (slicePointEdge c₀.1.2).ofEq rfl c₀.2.symm := Edge.ext hc₀e.symm
  obtain rfl : b = (slicePointEdge c.1.2).ofEq rfl c.2.symm := Edge.ext hce.symm
  obtain ⟨f, hf, hfG, hfac⟩ := exists_chartEdge G hT hG r hr hc₀ hc
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj U.points) r.toTruncated ≫
      homMk ((slicePointEdge c.1.2).ofEq rfl c.2.symm).toTruncated)
  have h := (underObjects.isUniversalArrow_of_isStronglyInitial hb₀).homotopic
    ((TwoCells.nonempty_compStruct_iff _ _ _).2 (he.trans ht.symm))
    ((TwoCells.nonempty_compStruct_iff _ _ _).2 (hfG.trans ht.symm))
  refine ⟨isSmooth_of_homMk_eq h hf, fun z a d hd ↦ ?_⟩
  obtain ⟨g, hg⟩ := hfac z a d hd
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id c.1.1) f).2
    (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans
      h)
  have hπ : pointMap (animatedAlgebras.piZero k) Y.proj e =
      pointMap (animatedAlgebras.piZero k) Y.proj f := by
    have hid : pointMap (animatedAlgebras.piZero k) Y.proj (Edge.id c.1.1) = 𝟙 _ :=
      (congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _)
    have hτ : pointMap (animatedAlgebras.piZero k) Y.proj e ≫
        pointMap (animatedAlgebras.piZero k) Y.proj (Edge.id c.1.1) =
          pointMap (animatedAlgebras.piZero k) Y.proj f :=
      nerve.homEquiv_comp (τ.map (Y.proj ≫ animatedAlgebras.piZero k))
    rwa [hid, Category.comp_id] at hτ
  exact ⟨g, (congrArg (· ≫ _) hπ).trans hg⟩

omit [Algebra ℚ k] [Quasicategory Y.points] in
/-- Every prime of the point over `w₀` is seen along the map to the point of one of the charts. -/
private theorem exists_seen_chartEdge (hG : G ≫ U.proj = Y.proj) {w₀ : U.points _⦋0⦌} {ι : Type*}
    {w : ι → U.points _⦋0⦌} {r : ∀ i, Edge w₀ (w i)}
    (hr : ∀ z : DiscretePoint U.proj, IsField z.R → ∀ e : Edge w₀ z.pt,
      ∃ (i : ι) (d : Edge (w i) z.pt), Nonempty (Edge.CompStruct (r i) d e))
    {y₀ : Y.points _⦋0⦌} {b₀ : Edge w₀ (G.app _ y₀)} {y : ι → Y.points _⦋0⦌}
    {f : ∀ i, Edge y₀ (y i)}
    (hf : ∀ i (z : Y.points _⦋0⦌) (e : Edge y₀ z) (d : Edge (w i) (G.app _ z)),
      homMk (V := (truncation 2).obj U.points) (r i).toTruncated ≫ homMk d.toTruncated =
          homMk b₀.toTruncated ≫ homMk (e.map G).toTruncated →
        ∃ g : Edge (y i) z, pointMap (animatedAlgebras.piZero k) Y.proj (f i) ≫
          pointMap (animatedAlgebras.piZero k) Y.proj g =
            pointMap (animatedAlgebras.piZero k) Y.proj e)
    (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj y₀)) :
    ∃ i, p ∈ Set.range
      (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) Y.proj (f i)).hom.toRingHom) := by
  let π := animatedAlgebras.piZero k
  obtain ⟨K, ψ, hK, hψ⟩ := exists_field_kernel (pointRing π Y.proj y₀) p
  obtain ⟨z, hz, e, he⟩ := exists_edge_discretePoint Y.2 y₀ ψ
  let z' : DiscretePoint U.proj := (⟨z, K, hz⟩ : DiscretePoint Y.proj).map G hG
  obtain ⟨e₁, he₁⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj U.points) b₀.toTruncated ≫ homMk (e.map G).toTruncated)
  obtain ⟨i, d, ⟨t⟩⟩ := hr z' hK e₁
  obtain ⟨g, hg⟩ := hf i z e d (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩).trans he₁)
  let ρ := (DiscretePoint.ringIso (p := Y.proj) ⟨z, K, hz⟩).hom
  have h : pointMap π Y.proj (f i) ≫ pointMap π Y.proj g ≫ ρ = ψ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ) hg).trans he)
  exact ⟨i, mem_range_comap hK (pointMap π Y.proj (f i)) (pointMap π Y.proj g ≫ ρ)
    (fun a ↦ h.symm ▸ hψ a)⟩

omit [Algebra ℚ k] in
/-- Covering is inherited by a family with edges to the members of a covering one. -/
theorem isJointlySurjective_of_edges_to {κ ι : Type (u + 1)} {v : κ → Y.points _⦋0⦌}
    (hv : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj v) {y : ι → Y.points _⦋0⦌}
    (h : ∀ j, ∃ i, Nonempty (Edge (y i) (v j))) :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.proj y := by
  intro x p
  obtain ⟨j, z, e, e', hp⟩ := hv x p
  obtain ⟨i, ⟨a⟩⟩ := h j
  obtain ⟨b, -⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj Y.points) a.toTruncated ≫ homMk e'.toTruncated)
  exact ⟨i, z, e, b, hp⟩

/-- **The atlas of a base change from charts.**  Let dg points carry strongly initial arrows
from `w₀` and from the charts, and let edges between them lie over the edges between `w₀` and the
charts.  Then they are smooth points of `Y`, the edges are edges of smooth points, each family
covers `Y`, and the edges together see every prime of the point over `w₀`. -/
theorem exists_chartCover (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hG : G ≫ U.proj = Y.proj) {κ : Type (u + 1)} {v : κ → U.points _⦋0⦌}
    (hv : IsJointlySurjective (animatedAlgebras.piZero k) U.proj v)
    {ι : Type (u + 1)} {w : ι → U.points _⦋0⦌}
    (hrest : ∀ j, (∃ i, w i = v j) ∨ ∀ d : (pointFibreProduct G (v j) : SSet.{u + 1}) _⦋0⦌,
      Subsingleton (pointRing (animatedAlgebras.piZero k) Y.proj d.1.1))
    {w₀ : U.points _⦋0⦌} (hw₀ : IsSmoothPoint U w₀) (r : ∀ i, Edge w₀ (w i))
    (hrs : ∀ i, animatedAlgebras.IsSmooth (U.proj.app _ (r i).edge))
    (hr : ∀ z : DiscretePoint U.proj, IsField z.R → ∀ e : Edge w₀ z.pt,
      ∃ (i : ι) (d : Edge (w i) z.pt), Nonempty (Edge.CompStruct (r i) d e))
    {x₀ : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {x : ι → (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {b₀ : Edge w₀ (G.app _ ((dgPoints.point Y).app _ x₀))}
    (hb₀ : IsStronglyInitial (underObjects.ofEdge (G := G) b₀))
    {b : ∀ i, Edge (w i) (G.app _ ((dgPoints.point Y).app _ (x i)))}
    (hb : ∀ i, IsStronglyInitial (underObjects.ofEdge (G := G) (b i)))
    (e : ∀ i, Edge x₀ (x i))
    (he : ∀ i, homMk (V := (truncation 2).obj U.points) b₀.toTruncated ≫
        homMk (((e i).map (dgPoints.point Y)).map G).toTruncated =
      homMk (r i).toTruncated ≫ homMk (b i).toTruncated) :
    ∃ (h₀ : x₀ ∈ (smoothPoints Y).obj (op ⦋0⦌)) (h : ∀ i, x i ∈ (smoothPoints Y).obj (op ⦋0⦌))
      (E : ∀ i, Edge (X := (smoothPoints Y : SSet.{u + 1})) ⟨x₀, h₀⟩ ⟨x i, h i⟩)
      (φ : ∀ i, (algebraOf ((smoothPoints.algebra Y).app _ ⟨x₀, h₀⟩)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ ⟨x i, h i⟩)).1),
      (∀ i, (E i).edge.1 = (e i).edge) ∧
      (∀ i, (algebraEdge (φ i)).edge = (smoothPoints.algebra Y).app _ (E i).edge) ∧
      (∀ p, ∃ i,
        p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom)) ∧
      (IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
        fun i ↦ (dgPoints.point Y).app _ (x i)) ∧
      IsSmoothAtlas Y (fun _ : PUnit.{u + 2} ↦ (dgPoints.point Y).app _ x₀) := by
  let π := animatedAlgebras.piZero k
  let F := dgPoints.point Y
  have hw : ∀ i, IsSmoothPoint U (w i) := fun i ↦
    IsSmoothPoint.of_isSmooth_edge hT hw₀ (r i) (hrs i)
  obtain ⟨c₀, hc₀, hc₀x, -⟩ := exists_chartPoint_of_isStronglyInitial G hb₀
  choose c hc hcx _ using fun i ↦ exists_chartPoint_of_isStronglyInitial G (hb i)
  have hy₀ : IsSmoothPoint Y (F.app _ x₀) := hc₀x ▸ isSmoothPoint_chartPoint G hG hw₀ hc₀
  have hy : ∀ i, IsSmoothPoint Y (F.app _ (x i)) := fun i ↦
    hcx i ▸ isSmoothPoint_chartPoint G hG (hw i) (hc i)
  have hsurj : IsJointlySurjective π Y.proj fun i ↦ F.app _ (x i) :=
    (funext hcx : (fun i ↦ (c i).1.1) = fun i ↦ F.app _ (x i)) ▸
      isJointlySurjective_chartPoints G hG hv hc hrest
  have he' := fun i ↦
    isSmooth_and_exists_factor G hT hG (r i) (hrs i) hb₀ (hb i) ((e i).map F) (he i)
  let u₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨x₀, mem_smoothPoints_of_isSmoothPoint hy₀⟩
  let us : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ := fun i ↦
    ⟨x i, mem_smoothPoints_of_isSmoothPoint (hy i)⟩
  choose E hEe using fun i ↦ exists_smoothPoints_edge (y := u₀) (z := us i) (e i) (he' i).1
  choose φ hφ using fun i ↦ exists_algebraEdge_eq
    (R := algebraOf ((smoothPoints.algebra Y).app _ u₀))
    (S := algebraOf ((smoothPoints.algebra Y).app _ (us i)))
    (SSet.Edge.mk ((E i).map (smoothPoints.algebra Y)).edge
      (((E i).map (smoothPoints.algebra Y)).src_eq.trans (algebraVertex_algebraOf _).symm)
      (((E i).map (smoothPoints.algebra Y)).tgt_eq.trans (algebraVertex_algebraOf _).symm))
  refine ⟨mem_smoothPoints_of_isSmoothPoint hy₀, fun i ↦ mem_smoothPoints_of_isSmoothPoint (hy i),
    E, φ, hEe, hφ, fun p ↦ ?_, hsurj, ⟨fun _ ↦ hy₀, ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_primeMap (R := algebraOf ((smoothPoints.algebra Y).app _ u₀))
      (x₀.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm))
    obtain ⟨i, hi⟩ := exists_seen_chartEdge G hG hr (fun i ↦ (he' i).2) (m p)
    refine ⟨i, hm _ (φ i) _ ((((E i).map (smoothPoints Y).ι).map F).map Y.proj)
      (((E i).edge.1.2 : _ = _).trans (congrArg ((toAnimated k).app _) (hφ i).symm)) p ?_⟩
    exact (seenPrimes_congr π (((e i).map F).map Y.proj)
      ((((E i).map (smoothPoints Y).ι).map F).map Y.proj)
      (congrArg (fun t ↦ Y.proj.app _ (F.app _ t)) (hEe i).symm)).subset hi
  · exact isJointlySurjective_of_edges_to hsurj fun i ↦ ⟨PUnit.unit, ⟨(e i).map F⟩⟩

end Prestack

end DerivedGeometry

end
