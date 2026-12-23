import Canon.DerivedGeometry.MappingPrestack.Proofs.AnimatedDescent
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductConormal
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductInitial
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionPairs
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Mathlib.RingTheory.Smooth.Pi

/-!
# The product of finitely many charts

The points of finitely many charts of a section `s` of `f` have products over the products of
their algebras.  The edges of the charts give edges of these points that form a pair of a section,
the products are smooth points and the base change of `s` stays corepresented.

## Main results

* `DerivedGeometry.DiscretePoint.exists_productEdge`: an edge between products.
* `DerivedGeometry.Prestack.exists_productDatum`: the product of the charts.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MapEdge (component)
open InfinityCat.LeftLocalization
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

section

variable {k : Type u} [CommRing k]

/-- **An edge between products.**  Edges between the factors that lie over a map of the products
give an edge over that map, commuting with the projections. -/
theorem DiscretePoint.exists_productEdge {P : SSet.{u + 1}} [Quasicategory P]
    {p : P ⟶ animatedAlgebras k} (hp : leftFibrations p)
    (hP : PreservesFiniteProductsOfPoints (Over.mk p)) {n : ℕ} {z y : DiscretePoint p}
    {zs ys : Fin n → DiscretePoint p} (l : ∀ i, Edge y.pt (ys i).pt) {β : ∀ i, y.R ⟶ (ys i).R}
    (hl : ∀ i, p.app _ (l i).edge = (discreteEdge (β i)).edge)
    (hβ : Function.Bijective fun (b : y.R) i ↦ (β i).hom b) (r : ∀ i, Edge z.pt (zs i).pt)
    {α : ∀ i, z.R ⟶ (zs i).R} (hr : ∀ i, p.app _ (r i).edge = (discreteEdge (α i)).edge)
    (as : ∀ i, Edge (zs i).pt (ys i).pt) {φs : ∀ i, (zs i).R ⟶ (ys i).R}
    (has : ∀ i, p.app _ (as i).edge = (discreteEdge (φs i)).edge) {φ : z.R ⟶ y.R}
    (hφ : ∀ i, φ ≫ β i = α i ≫ φs i) :
    ∃ a : Edge z.pt y.pt, p.app _ a.edge = (discreteEdge φ).edge ∧ ∀ i,
      homMk (V := (truncation 2).obj P) a.toTruncated ≫ homMk (l i).toTruncated =
        homMk (r i).toTruncated ≫ homMk (as i).toTruncated := by
  choose g hg using fun i ↦ TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj P) (r i).toTruncated ≫ homMk (as i).toTruncated)
  have hy : Function.Bijective fun (b : y.R) i ↦ (DiscretePoint.hom (l i)).hom b := by
    simpa only [fun i ↦ DiscretePoint.hom_eq_of_edge (hl i)] using hβ
  obtain ⟨a₀, ha₀⟩ := DiscretePoint.exists_edge_comp hp hP l hy z g
  obtain ⟨a, ha, haa⟩ := DiscretePoint.exists_edge_over_homMk hp a₀
  have hm : DiscretePoint.hom a₀ = φ := hom_ext_of_bijective β hβ fun i ↦ by
    rw [← DiscretePoint.hom_eq_of_edge (hl i), DiscretePoint.hom_eq_of_comp_eq (ha₀ i),
      ← DiscretePoint.hom_eq_of_comp_eq (hg i).symm, DiscretePoint.hom_eq_of_edge (hr i),
      DiscretePoint.hom_eq_of_edge (has i), DiscretePoint.hom_eq_of_edge (hl i), hφ i]
  refine ⟨a, hm ▸ ha, fun i ↦ ?_⟩
  rw [haa, ha₀ i, hg i]

namespace Prestack

variable {X V U : Prestack k}

/-- The edge of a map of prestacks has the image of the edge in animated algebras. -/
private theorem proj_app_image (φ : X ⟶ V) {n : SimplexCategoryᵒᵖ} (e : X.points.obj n) :
    V.proj.app n ((Hom.points φ).app n e) = X.proj.app n e :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj φ) n) e

/-- Basic descent of a derived stack. -/
theorem hasBasicDescent_proj [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : IsDerivedStack X.obj) : HasBasicDescent (animatedAlgebras.piZero k) X.proj :=
  fun a n r hr ↦ restricts_unitArrows_of_isDerivedStack hT hX a n r hr

variable [Quasicategory X.points] [Quasicategory V.points] {f : V ⟶ X} {s : X ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ}

omit [Quasicategory V.points] in
/-- Edges at products form a pair of a section when they do at the factors. -/
theorem isSectionPair_of_projections (hX : PreservesFiniteProductsOfPoints (Over.mk X.proj))
    {x : DiscretePoint X.proj} {v : V.points _⦋0⦌} {xs : Fin m → DiscretePoint X.proj}
    {vs : Fin m → V.points _⦋0⦌} (eX : ∀ i, Edge x.pt (xs i).pt) (eV : ∀ i, Edge v (vs i))
    (hbij : Function.Bijective fun (a : x.R) i ↦ (DiscretePoint.hom (eX i)).hom a)
    (a : Edge x.pt ((Hom.points f).app _ v)) (e : Edge v ((Hom.points s).app _ x.pt))
    (as : ∀ i, Edge (xs i).pt ((Hom.points f).app _ (vs i)))
    (es : ∀ i, Edge (vs i) ((Hom.points s).app _ (xs i).pt))
    (ha : ∀ i, homMk a.toTruncated ≫ homMk ((eV i).map (Hom.points f)).toTruncated =
      homMk (eX i).toTruncated ≫ homMk (as i).toTruncated)
    (he : ∀ i, homMk e.toTruncated ≫ homMk ((eX i).map (Hom.points s)).toTruncated =
      homMk (eV i).toTruncated ≫ homMk (es i).toTruncated)
    (hs : ∀ i, IsSectionPair s f h₀ h₁ (as i) (es i)) : IsSectionPair s f h₀ h₁ a e := by
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (homMk a.toTruncated ≫
    homMk (e.map (Hom.points f)).toTruncated ≫ homMk (component h h₀ h₁ x.pt).toTruncated)
  have hXp : leftFibrations X.proj := X.2
  have key : homMk (V := (truncation 2).obj X.points) (d : Edge x.pt x.pt).toTruncated =
      homMk (Edge.id x.pt).toTruncated := by
    refine DiscretePoint.homMk_eq_of_comp_eq (p := X.proj) hXp hX (x := xs) (y := x) (z := x) eX
      hbij (g := d) (g' := Edge.id x.pt) fun i ↦ ?_
    let M := SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map (Hom.points f))
    have sq : homMk (component h h₀ h₁ x.pt).toTruncated ≫ homMk (eX i).toTruncated =
        homMk (((eX i).map (Hom.points s)).map (Hom.points f)).toTruncated ≫
          homMk (component h h₀ h₁ (xs i).pt).toTruncated :=
      homMk_component_square h h₀ h₁ (eX i)
    have hef : homMk (e.map (Hom.points f)).toTruncated ≫
        homMk (((eX i).map (Hom.points s)).map (Hom.points f)).toTruncated =
          homMk ((eV i).map (Hom.points f)).toTruncated ≫
            homMk ((es i).map (Hom.points f)).toTruncated :=
      (M.map_comp _ _).symm.trans ((congrArg M.map (he i)).trans (M.map_comp _ _))
    refine ((congrArg (· ≫ _) hd).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) sq))))).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hef).trans (Category.assoc _ _ _)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ha i)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hs i)).trans ?_)
    exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _).symm))
  exact hd.symm.trans (key.trans (SSet.Truncated.HomotopyCategory.homMk_id _))

end Prestack

end

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {X V U : Prestack k} [Quasicategory X.points]
  [Quasicategory V.points] [Quasicategory U.points] {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ}

/-- **The product of finitely many charts.** -/
theorem exists_productDatum (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : IsArtinStack X) (hV : IsArtinStack V) (hU : IsArtinStack U)
    (K : Fin m → KoszulChart f s g) (hK : ∀ i, IsSectionPair s f h₀ h₁ (K i).a (K i).e) :
    Nonempty (ProductDatum h₀ h₁ K) := by
  classical
  let A : CommAlgCat.{u} k := CommAlgCat.of k (∀ i, (K i).A)
  let B : CommAlgCat.{u} k := CommAlgCat.of k (∀ i, (K i).B)
  let C : CommAlgCat.{u} k := CommAlgCat.of k (∀ i, (K i).C)
  let pA : ∀ i, A ⟶ (K i).A := fun i ↦ CommAlgCat.ofHom (Pi.evalAlgHom k (fun j ↦ (K j).A) i)
  let pB : ∀ i, B ⟶ (K i).B := fun i ↦ CommAlgCat.ofHom (Pi.evalAlgHom k (fun j ↦ (K j).B) i)
  let pC : ∀ i, C ⟶ (K i).C := fun i ↦ CommAlgCat.ofHom (Pi.evalAlgHom k (fun j ↦ (K j).C) i)
  have bA : Function.Bijective fun (a : A) i ↦ (pA i).hom a := Function.bijective_id
  have bB : Function.Bijective fun (b : B) i ↦ (pB i).hom b := Function.bijective_id
  have bC : Function.Bijective fun (c : C) i ↦ (pC i).hom c := Function.bijective_id
  obtain ⟨sigma, hsigma⟩ := exists_comp_eq_of_bijective pB bB fun i ↦ pA i ≫ (K i).sigma
  obtain ⟨eps, heps⟩ := exists_comp_eq_of_bijective pA bA fun i ↦ pB i ≫ (K i).eps
  obtain ⟨gamma, hgamma⟩ := exists_comp_eq_of_bijective pC bC fun i ↦ pB i ≫ (K i).gamma
  have hse : sigma ≫ eps = 𝟙 A := hom_ext_of_bijective pA bA fun i ↦ by
    rw [Category.assoc, heps i, ← Category.assoc, hsigma i, Category.assoc,
      (K i).retraction.section_eps, Category.comp_id, Category.id_comp]
  have hXp : leftFibrations X.proj := X.2
  have hVp : leftFibrations V.proj := V.2
  -- the points
  let xs : Fin m → DiscretePoint X.proj := fun i ↦ ⟨(K i).x, (K i).A, (K i).x_proj⟩
  let vs : Fin m → DiscretePoint V.proj := fun i ↦ ⟨(K i).v, (K i).B, (K i).v_proj⟩
  let ws : Fin m → DiscretePoint U.proj := fun i ↦ ⟨(K i).w, (K i).C, (K i).w_proj⟩
  obtain ⟨x, hx, eX, heX⟩ := DiscretePoint.exists_product X.2 hX.1.2.1 xs pA bA
  obtain ⟨v, hv, eV, heV⟩ := DiscretePoint.exists_product V.2 hV.1.2.1 vs pB bB
  obtain ⟨w, hw, eW, heW⟩ := DiscretePoint.exists_product U.2 hU.1.2.1 ws pC bC
  let xP : DiscretePoint X.proj := ⟨x, A, hx⟩
  let vP : DiscretePoint V.proj := ⟨v, B, hv⟩
  let wP : DiscretePoint U.proj := ⟨w, C, hw⟩
  -- the edges
  obtain ⟨a, ha, hac⟩ := DiscretePoint.exists_productEdge hXp hX.1.2.1
    (z := xP) (y := imageDiscretePoint f vP) (zs := xs) (ys := fun i ↦ imageDiscretePoint f (vs i))
    (fun i ↦ (eV i).map (Hom.points f)) (β := pB)
    (fun i ↦ (proj_app_image f (eV i).edge).trans (heV i).1) bB eX (fun i ↦ (heX i).1)
    (fun i ↦ (K i).a) (fun i ↦ (K i).a_over) hsigma
  obtain ⟨e, he, hec⟩ := DiscretePoint.exists_productEdge hVp hV.1.2.1
    (z := vP) (y := imageDiscretePoint s xP) (zs := vs) (ys := fun i ↦ imageDiscretePoint s (xs i))
    (fun i ↦ (eX i).map (Hom.points s)) (β := pA)
    (fun i ↦ (proj_app_image s (eX i).edge).trans (heX i).1) bA eV (fun i ↦ (heV i).1)
    (fun i ↦ (K i).e) (fun i ↦ (K i).e_over) heps
  obtain ⟨c, hc, hcc⟩ := DiscretePoint.exists_productEdge hVp hV.1.2.1
    (z := vP) (y := imageDiscretePoint g wP) (zs := vs) (ys := fun i ↦ imageDiscretePoint g (ws i))
    (fun i ↦ (eW i).map (Hom.points g)) (β := pC)
    (fun i ↦ (proj_app_image g (eW i).edge).trans (heW i).1) bC eV (fun i ↦ (heV i).1)
    (fun i ↦ (K i).c) (fun i ↦ (K i).c_over) hgamma
  -- the kernel of the retraction
  have hker : ∀ b : B, b ∈ RingHom.ker eps.hom ↔
      ∀ i, (K i).eps.hom.toRingHom ((b : ∀ i, (K i).B) i) = 0 := fun b ↦ by
    have key : ∀ i, (pA i).hom (eps.hom b) = (K i).eps.hom ((pB i).hom b) := fun i ↦
      congrArg (fun F : B ⟶ (K i).A ↦ F.hom b) (heps i)
    rw [RingHom.mem_ker]
    exact ⟨fun hb i ↦ (key i).symm.trans (by rw [hb, map_zero]),
      fun hb ↦ funext fun i ↦ (key i).trans (hb i)⟩
  have hder : ∀ i, ∃ D : Fin (K i).retraction.n → (K i).B → (K i).B,
      (∀ j y z, D j (y + z) = D j y + D j z) ∧ (∀ j y z, D j (y * z) = y * D j z + z * D j y) ∧
        ∀ j l, D j ((K i).retraction.b l) = if j = l then 1 else 0 := fun i ↦ by
    let := (K i).sigma.hom.toRingHom.toAlgebra
    obtain ⟨D, hD⟩ := (K i).retraction.dual
    exact ⟨fun j ↦ D j, fun j y z ↦ map_add (D j) y z, fun j y z ↦ (D j).leibniz y z, hD⟩
  choose D hadd hmul hdual using hder
  -- the base change of the section
  have hsX : leftFibrations (Hom.points s ≫ V.proj) := (Hom.points_proj s).symm ▸ hXp
  have hsd : HasBasicDescent (animatedAlgebras.piZero k) (Hom.points s ≫ V.proj) :=
    (Hom.points_proj s).symm ▸ hasBasicDescent_proj hT hX.1
  let xs' : Fin m → DiscretePoint (Hom.points s ≫ V.proj) :=
    fun i ↦ ⟨(K i).x, (K i).A, (proj_app_image s (K i).x).trans (K i).x_proj⟩
  let xP' : DiscretePoint (Hom.points s ≫ V.proj) := ⟨x, A, (proj_app_image s x).trans hx⟩
  have hover : ∀ i, (Hom.points s ≫ V.proj).app _ (eX i).edge = (discreteEdge (pA i)).edge :=
    fun i ↦ (proj_app_image s (eX i).edge).trans (heX i).1
  have hKi : ∀ i, ∃ c : (pointFibreProduct (Hom.points s) (vs i).pt : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial c ∧ c.1.1 = (xs' i).pt ∧
        (slicePointEdge c.1.2).edge = (K i).e.edge := fun i ↦ (K i).exists_initial
  obtain ⟨q, hq, hqx, hqe⟩ := pointFibreProduct.exists_isStronglyInitial_of_projections
    (f := Hom.points s) (q := V.proj) hT (fun t a n r hr ↦ restricts_unitArrows_slice hT t a n r hr)
    hVp (hasBasicDescent_proj hT hV.1) hsX hsd (v := vP) (vs := vs) eV (β := pB)
    (fun i ↦ (heV i).1) bB (x := xP') (xs := xs') eX (α := pA) hover bA e (fun i ↦ (K i).e)
    hec hKi
  have := fun i ↦ (K i).smooth_A
  have := fun i ↦ (K i).smooth_B
  have := fun i ↦ (K i).smooth_C
  have hxm : Function.Bijective fun (r : A) i ↦
      (DiscretePoint.hom (x := xP) (y := xs i) (eX i)).hom r := by
    simpa only [fun i ↦ (heX i).2] using bA
  have hvm : Function.Bijective fun (r : B) i ↦
      (DiscretePoint.hom (x := vP) (y := vs i) (eV i)).hom r := by
    simpa only [fun i ↦ (heV i).2] using bB
  have hwm : Function.Bijective fun (r : C) i ↦
      (DiscretePoint.hom (x := wP) (y := ws i) (eW i)).hom r := by
    simpa only [fun i ↦ (heW i).2] using bC
  exact ⟨{
    A := A
    B := B
    C := C
    smooth_A := show Algebra.Smooth k (∀ i, (K i).A) from ⟨inferInstance, inferInstance⟩
    smooth_B := show Algebra.Smooth k (∀ i, (K i).B) from ⟨inferInstance, inferInstance⟩
    smooth_C := show Algebra.Smooth k (∀ i, (K i).C) from ⟨inferInstance, inferInstance⟩
    sigma := sigma
    eps := eps
    gamma := gamma
    section_eps := hse
    ker_fg := fg_ker_of_factors (ε := fun i ↦ (K i).eps.hom.toRingHom) hker
      fun i ↦ (K i).retraction.ker_eps
    projective_conormal := projective_cotangent_of_factors
      (ε := fun i ↦ (K i).eps.hom.toRingHom) hker (fun i ↦ (K i).retraction.ker_eps)
      D hadd hmul hdual
    x := x
    v := v
    w := w
    x_proj := hx
    v_proj := hv
    w_proj := hw
    a := a
    e := e
    c := c
    a_over := ha
    e_over := he
    c_over := hc
    isSectionPair := isSectionPair_of_projections hX.1.2.1 (x := xP) (xs := xs) eX eV hxm a e
      (fun i ↦ (K i).a) (fun i ↦ (K i).e) hac hec hK
    smooth_x := DiscretePoint.isSmoothPoint_product (y := xP) (x := xs) eX hxm hT hX.2.1
      fun i ↦ (K i).smooth_x
    smooth_v := DiscretePoint.isSmoothPoint_product (y := vP) (x := vs) eV hvm hT hV.2.1
      fun i ↦ (K i).smooth_v
    smooth_w := DiscretePoint.isSmoothPoint_product (y := wP) (x := ws) eW hwm hT hU.2.1
      fun i ↦ (K i).smooth_w
    exists_initial := ⟨q, hq, hqx, hqe⟩
    projA := pA
    projB := pB
    projC := pC
    bijective_A := bA
    bijective_B := bB
    bijective_C := bC
    sigma_proj := hsigma
    eps_proj := heps
    gamma_proj := hgamma
    edgeX := eX
    edgeV := eV
    edgeW := eW
    edgeX_over := fun i ↦ (heX i).1
    edgeV_over := fun i ↦ (heV i).1
    edgeW_over := fun i ↦ (heW i).1
    a_comm := hac
    e_comm := hec
    c_comm := hcc }⟩

end Prestack

end DerivedGeometry
