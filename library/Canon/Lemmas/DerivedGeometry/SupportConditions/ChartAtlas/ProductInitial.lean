import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.PointLocus
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductIdempotents
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ProductPoints

/-!
# Base changes over finite products of discrete algebras

A point over a product of discrete algebras is cut into its factors by idempotents.  So the point
of a base change at a product is initial when those at the factors are.

## Main results

* `DerivedGeometry.InvertsUniversally.of_idempotent`: projections are localisations.
* `DerivedGeometry.pointFibreProduct.exists_isStronglyInitial_of_projections`: initiality.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {n : ℕ} {R : CommAlgCat.{u} k} {S : Fin n → CommAlgCat.{u} k}

/-- An element that is one in one factor and zero in the others is inverted universally by the
projection to that factor. -/
theorem InvertsUniversally.of_idempotent (π : ∀ i, R ⟶ S i)
    (hπ : Function.Bijective fun (a : R) i ↦ (π i).hom a) {i : Fin n} {r : R}
    (h₁ : (π i).hom r = 1) (h₀ : ∀ j, i ≠ j → (π j).hom r = 0) :
    InvertsUniversally (π i) r := by
  obtain ⟨e, he, hinv⟩ := exists_idempotents_of_bijective π hπ
  have hone : ∀ j, (π j).hom (e j) = 1 := fun j ↦
    (IsIdempotentElem.iff_eq_one_of_isUnit (hinv j).1).1 ((he.idem j).map _)
  obtain rfl : r = e i := hπ.1 (funext fun j ↦ by
    by_cases hj : i = j
    · subst hj
      exact h₁.trans (hone i).symm
    · show (π j).hom r = (π j).hom (e i)
      rw [h₀ j hj, ← one_mul ((π j).hom (e i)), ← hone j, ← map_mul, he.ortho (Ne.symm hj),
        map_zero])
  exact hinv i

/-- Equal composites of maps of algebras agree on elements. -/
theorem algHom_apply_eq_of_comp_eq {A B C D : CommAlgCat.{u} k} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ D} {g' : D ⟶ C}
    (h : f ≫ g = f' ≫ g') (x : A) : g.hom (f.hom x) = g'.hom (f'.hom x) :=
  congrArg (fun F : A ⟶ C ↦ F.hom x) h

/-- The map of an edge between points over discrete algebras, read on the rings of the points. -/
theorem DiscretePoint.ringIso_inv_hom_apply {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    {x y : DiscretePoint p} (d : Edge x.pt y.pt) (e : x.R) :
    y.ringIso.inv.hom ((DiscretePoint.hom d).hom e) =
      (pointMap (animatedAlgebras.piZero k) p d).hom (x.ringIso.inv.hom e) := by
  refine algHom_apply_eq_of_comp_eq (A := x.R) (B := y.R)
    (C := pointRing (animatedAlgebras.piZero k) p y.pt)
    (D := pointRing (animatedAlgebras.piZero k) p x.pt) (f := DiscretePoint.hom d)
    (g := y.ringIso.inv) (f' := x.ringIso.inv) (g' := pointMap (animatedAlgebras.piZero k) p d)
    ?_ e
  rw [Iso.comp_inv_eq, DiscretePoint.hom, Category.assoc]

/-- Composites of one class act equally on the elements of the algebra of their source. -/
theorem DiscretePoint.hom_apply_eq_of_comp_eq {P : SSet.{u + 1}} [Quasicategory P]
    {p : P ⟶ animatedAlgebras k} {x y y' z : DiscretePoint p} {a : Edge x.pt y.pt}
    {b : Edge y.pt z.pt} {a' : Edge x.pt y'.pt} {b' : Edge y'.pt z.pt}
    (h : homMk (V := (truncation 2).obj P) a.toTruncated ≫ homMk b.toTruncated =
      homMk a'.toTruncated ≫ homMk b'.toTruncated) (r : x.R) :
    (DiscretePoint.hom b).hom ((DiscretePoint.hom a).hom r) =
      (DiscretePoint.hom b').hom ((DiscretePoint.hom a').hom r) := by
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj P) a.toTruncated ≫ homMk b.toTruncated)
  have e := (DiscretePoint.hom_eq_of_comp_eq (c := d) hd.symm).trans
    (DiscretePoint.hom_eq_of_comp_eq (c := d) (h.symm.trans hd.symm)).symm
  exact algHom_apply_eq_of_comp_eq e r

variable [Algebra ℚ k]

/-- An edge over a projection of a product is a localisation at the idempotent. -/
theorem DiscretePoint.isLocalisationAt {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {x : DiscretePoint p}
    {y : Fin n → DiscretePoint p} (e : ∀ i, Edge x.pt (y i).pt)
    {φ : ∀ i, x.R ⟶ (y i).R} (he : ∀ i, p.app _ (e i).edge = (discreteEdge (φ i)).edge)
    (hφ : Function.Bijective fun (a : x.R) i ↦ (φ i).hom a) {i : Fin n} {r : x.R}
    (h₁ : (φ i).hom r = 1) (h₀ : ∀ j, i ≠ j → (φ j).hom r = 0) :
    IsLocalisationAt (animatedAlgebras.piZero k) ((e i).map p) (x.ringIso.inv.hom r) := by
  have h := InvertsUniversally.of_idempotent φ hφ h₁ h₀
  obtain ⟨hu, huniv⟩ := DiscretePoint.invertsUniversally_pointMap (e i)
    ((DiscretePoint.hom_eq_of_edge (he i)).symm ▸ h)
  exact ⟨DiscretePoint.isCoCartesianEdge_piZero hT (he i) h, hu, huniv⟩

/-- Pushing an idempotent along an edge gives the localisations of the projections after it. -/
theorem DiscretePoint.isLocalisationAt_pushed {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {v x : DiscretePoint p}
    {y : Fin n → DiscretePoint p} (a : Edge v.pt x.pt) (e : ∀ i, Edge x.pt (y i).pt)
    {φ : ∀ i, x.R ⟶ (y i).R} (he : ∀ i, p.app _ (e i).edge = (discreteEdge (φ i)).edge)
    (hφ : Function.Bijective fun (b : x.R) i ↦ (φ i).hom b) {i : Fin n} {r : v.R}
    (h₁ : (φ i).hom ((DiscretePoint.hom a).hom r) = 1)
    (h₀ : ∀ j, i ≠ j → (φ j).hom ((DiscretePoint.hom a).hom r) = 0) {w w' : P _⦋0⦌}
    {d : Edge v.pt w} {G : Edge w w'} (hd : d.edge = a.edge) (hG : G.edge = (e i).edge) :
    IsLocalisationAt (animatedAlgebras.piZero k) (G.map p)
      ((pointMap (animatedAlgebras.piZero k) p d).hom (v.ringIso.inv.hom r)) := by
  obtain rfl : w = x.pt := d.tgt_eq.symm.trans ((congrArg _ hd).trans a.tgt_eq)
  obtain rfl : w' = (y i).pt := G.tgt_eq.symm.trans ((congrArg _ hG).trans (e i).tgt_eq)
  obtain rfl : d = a := Edge.ext hd
  obtain rfl : G = e i := Edge.ext hG
  rw [← DiscretePoint.ringIso_inv_hom_apply d r]
  exact DiscretePoint.isLocalisationAt hT e he hφ h₁ h₀

namespace pointFibreProduct

variable {X Y : SSet.{u + 1}} {f : X ⟶ Y} {q : Y ⟶ animatedAlgebras k}

/-- **Initiality at a product.**  Over a product of discrete algebras a point of a base change
with initial points at the factors is initial. -/
theorem exists_isStronglyInitial_of_projections [Quasicategory X]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hrep : ∀ s, HasBasicDescent (animatedAlgebras.piZero k) (sliceEnd s))
    (hq : leftFibrations q) (hqd : HasBasicDescent (animatedAlgebras.piZero k) q)
    (hf : leftFibrations (f ≫ q)) (hfd : HasBasicDescent (animatedAlgebras.piZero k) (f ≫ q))
    {v : DiscretePoint q} {vs : Fin n → DiscretePoint q} (l : ∀ i, Edge v.pt (vs i).pt)
    {β : ∀ i, v.R ⟶ (vs i).R} (hl : ∀ i, q.app _ (l i).edge = (discreteEdge (β i)).edge)
    (hβ : Function.Bijective fun (b : v.R) i ↦ (β i).hom b)
    {x : DiscretePoint (f ≫ q)} {xs : Fin n → DiscretePoint (f ≫ q)}
    (p : ∀ i, Edge x.pt (xs i).pt) {α : ∀ i, x.R ⟶ (xs i).R}
    (hp : ∀ i, (f ≫ q).app _ (p i).edge = (discreteEdge (α i)).edge)
    (hα : Function.Bijective fun (a : x.R) i ↦ (α i).hom a)
    (a : Edge v.pt (f.app _ x.pt)) (as : ∀ i, Edge (vs i).pt (f.app _ (xs i).pt))
    (hcomm : ∀ i, homMk a.toTruncated ≫ homMk ((p i).map f).toTruncated =
      homMk (l i).toTruncated ≫ homMk (as i).toTruncated)
    (hs : ∀ i, ∃ c : (pointFibreProduct f (vs i).pt : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial c ∧ c.1.1 = (xs i).pt ∧ (slicePointEdge c.1.2).edge = (as i).edge) :
    ∃ c : (pointFibreProduct f v.pt : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial c ∧ c.1.1 = x.pt ∧ (slicePointEdge c.1.2).edge = a.edge := by
  have := animatedAlgebras.quasicategory k
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  obtain ⟨e, he, hinv⟩ := exists_idempotents_of_bijective β hβ
  have he₁ : ∀ i, (β i).hom (e i) = 1 := fun i ↦
    (IsIdempotentElem.iff_eq_one_of_isUnit (hinv i).1).1 ((he.idem i).map _)
  have he₀ : ∀ i j, i ≠ j → (β j).hom (e i) = 0 := fun i j hij ↦ by
    rw [← one_mul ((β j).hom (e i)), ← he₁ j, ← map_mul, he.ortho (Ne.symm hij), map_zero]
  let r : Fin n → pointRing (animatedAlgebras.piZero k) q v.pt := fun i ↦ v.ringIso.inv.hom (e i)
  -- the images of the idempotents at `x`
  let x' : DiscretePoint q := ⟨f.app _ x.pt, x.R, x.over⟩
  let xs' : Fin n → DiscretePoint q := fun i ↦ ⟨f.app _ (xs i).pt, (xs i).R, (xs i).over⟩
  have hp' : ∀ i, q.app _ ((p i).map f).edge = (discreteEdge (α i)).edge := hp
  let s : Fin n → x.R := fun i ↦ (DiscretePoint.hom (x := v) (y := x') a).hom (e i)
  have hsq : ∀ i j, (α j).hom (s i) =
      (DiscretePoint.hom (x := vs j) (y := xs' j) (as j)).hom
        ((β j).hom (e i)) := fun i j ↦ by
    have h := DiscretePoint.hom_apply_eq_of_comp_eq (x := v) (y := x') (y' := vs j) (z := xs' j)
      (a := a) (b := (p j).map f) (a' := l j) (b' := as j) (hcomm j) (e i)
    rw [DiscretePoint.hom_eq_of_edge (x := x') (y := xs' j) (φ := α j) (hp' j),
      DiscretePoint.hom_eq_of_edge (hl j)] at h
    with_reducible exact h
  have hs₁ : ∀ i, (α i).hom (s i) = 1 := fun i ↦ by rw [hsq, he₁, map_one]
  have hs₀ : ∀ i j, i ≠ j → (α j).hom (s i) = 0 := fun i j hij ↦ by
    rw [hsq, he₀ i j hij, map_zero]
  obtain ⟨D, hD, hDa⟩ := exists_slicePointEdge_eq a
  let c : (pointFibreProduct f v.pt : SSet.{u + 1}) _⦋0⦌ := ⟨(x.pt, D), hD.symm⟩
  refine ⟨c, ?_, rfl, hDa⟩
  refine isStronglyInitial_of_loci hrep (leftFibrations_toBase hf) (hasBasicDescent hrep hq hqd hfd)
    (fun i ↦ pointValue f v.pt q (r i)) (fun i ↦ isNaturalElement_pointValue (r i)) (fun z ↦ ?_)
    fun i ↦ ?_
  · refine Ideal.eq_top_iff_one _ |>.2 ?_
    have h1 : ∑ i, pointValue f v.pt q (r i) z = 1 := by
      show ∑ i, (pointMap (animatedAlgebras.piZero k) q (slicePointEdge z.1.2)).hom
        (v.ringIso.inv.hom (e i)) = 1
      rw [← map_sum, ← map_sum, he.complete, map_one, map_one]
    rw [← h1]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨c', hc', hcx, hca⟩ := hs i
  obtain ⟨ci, hmem, hx, hci, harr⟩ := exists_isStronglyInitial_locus hq (l i)
    (DiscretePoint.isLocalisationAt hT l hl hβ (he₁ i) (he₀ i)) hc'
  have hend : f.app _ ci.1.1 = f.app _ (xs i).pt := congrArg _ (hx.trans hcx)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 harr
  have hD' := (TwoCells.nonempty_compStruct_iff (l i) (as i) ((pointArrow ci).ofEq rfl hend)).1
    ⟨t.ofEq rfl hca rfl⟩
  obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 ((hcomm i).trans hD')
  obtain ⟨E, hE⟩ := exists_edge_over (c := c) (c' := ci) ((p i).ofEq rfl (hx.trans hcx).symm)
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t'.ofEq hDa.symm rfl rfl⟩)
  refine ⟨ci, E, hmem, ?_, hci⟩
  refine DiscretePoint.isLocalisationAt_pushed hT (x := x') (y := xs') a
    (fun i ↦ (p i).map f) hp' hα (hs₁ i) (hs₀ i) (d := slicePointEdge D)
    (G := forgetEdge (E.map ((pointFibreProduct f v.pt).ι ≫ snd _ _))) hDa ?_
  show (altSlice.forget (SSet.const v.pt : Δ[0] ⟶ Y)).app _ E.edge.1.2 = f.app _ (p i).edge
  exact (E.edge.2).symm.trans (congrArg (f.app _) hE)

end pointFibreProduct

end DerivedGeometry
