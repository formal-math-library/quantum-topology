import Canon.CobordismSingularities.Collar.Proofs.CoordinateMove
import Canon.CobordismSingularities.Collar.Proofs.PointPush
import Canon.CobordismSingularities.Collar.Proofs.ProductCollar
import Canon.CobordismSingularities.Collar.Proofs.ProductFramed
import Canon.Lemmas.CobordismSingularities.Test.WallSlice
import Canon.Lemmas.CobordismSingularities.Stratum

/-!
# The strata of a product with a link

Each stratum of a link is the cylinder on a compact double with a framed orthant.  So the products
of disjoint doubles of framed bordisms with it are the disjoint doubles of framed bordisms with
corners, as a stratum of a bordism with singularities asks, and so is the wall of a tuple of
framed bordisms with free boundary, labelled and placed in the coordinates of the greatest
codimension.

## Main results

* `CobordismSingularities.Collar.isStratum_linkProduct`: the products form a stratum.
* `CobordismSingularities.Collar.isStratum_wallPart`: the walls form a stratum without corners.
-/

open CategoryTheory Bundle HigherBord CobordismProgram

noncomputable section

namespace CobordismSingularities.Collar

variable {n k l : ℕ}

/-- The product only uses the points and vectors of a cylinder: the times of its points may be
restricted to any set that contains a time. -/
theorem linkProduct_graph_inter {d c r h e m : ℕ} {Z X F : Type} {E : X → Type}
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] (ι L : ℕ → ℕ)
    (GW : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial Z (EuclideanSpace ℝ (Fin (m + 1)))) d l))
    (P : LinkPiece F E r h e m) {S : Set ((Fin d → ℝ) × ExtSimplex 0)} {t : Fin d → ℝ}
    (ht : ∀ s, (t, s) ∈ S) :
    linkProduct ι L c GW (P.graph c ∩ {z | z.1.1.2 ∈ S}) = linkProduct ι L c GW (P.graph c) := by
  refine Set.Subset.antisymm (linkProduct_mono subset_rfl Set.inter_subset_left) ?_
  rintro z ⟨zW, hW, zE, ⟨q, u, h1, h2, h3, h4⟩, e1, e2, e3, e4⟩
  exact ⟨zW, hW, (((zE.1.1.1, (t, zE.1.1.2.2)), zE.1.2), zE.2),
    ⟨⟨q, u, h1, h2, h3, h4⟩, ht _⟩, e1, e2, e3, e4⟩

/-- Products of disjoint doubles, symmetric in their first `g` coordinates, with a stratum of a
link form a stratum with the walls of both. -/
theorem isStratum_linkProduct {X : SingularityShape n (k + 1)}
    {x : X.Label (Fin.last (k + 1))} (hx : X.IsLink (Fin.last k) x) (j : Fin (k + 1))
    {m g r₁ N : ℕ} (hm : k + (m + 1) = n) {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {GW : Fin N → Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) n l)}
    (D : Fin N → PBordSimplex r₁ (m + 1) n K l)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (D β).M))
    (hD : ∀ β, (D β).I = I ∧ IsSymmetric (D β).M g ∧ IsFramedPart (D β) g (GW β))
    {ι L : ℕ → ℕ} (hι : ι.Injective) (hL : L.Injective)
    (hd : Disjoint (Set.range ι) (Set.range L)) (hιg : ∀ q, q < g → ι q = q)
    (hLh : ∀ q, q < k → L q = g + q) :
    IsStratum (g + (k - (j : ℕ))) I
      fun β => linkProduct ι L k (GW β) (X.link (Fin.last k) x j) := by
  obtain rfl : m = n - (k + 1) := by omega
  obtain ⟨r₂, P, hP⟩ := exists_linkPiece_link X (Fin.last k) x hx (show k < n by omega) j
  let B := ((Finset.range r₁).sup ι) + ((Finset.range r₂).sup L) + 1
  have hB : ∀ q, q < r₁ → ι q < B := fun q hq => by
    have := Finset.le_sup (f := ι) (Finset.mem_range.2 hq)
    omega
  have hB' : ∀ q, q < r₂ → L q < B := fun q hq => by
    have := Finset.le_sup (f := L) (Finset.mem_range.2 hq)
    omega
  have hj := j.isLt
  choose τ hτI hτM hτs hτG using fun β => exists_linkProduct (c := k) (D β) (hD β).2.1 (hD β).2.2 P
    hι hL hd hιg (fun q hq => hLh q (by omega)) hB hB' hm.le
    (show (k - (j : ℕ)) + (n - (k + 1) + 1) = n - (j : ℕ) by omega)
  refine ⟨B + 1, τ, fun β β' hne => ?_, fun β => ⟨(hτI β).trans (hD β).1, hτs β, ?_⟩⟩
  · change Disjoint (τ β).M (τ β').M
    refine Disjoint.of_image (f := Total.toInf) ?_
    rw [hτM, hτM, toInf_image_sumSet hι hL hB hB', toInf_image_sumSet hι hL hB hB']
    refine Set.disjoint_left.2 ?_
    rintro z ⟨a, ha, b, -, rfl⟩ ⟨a', ha', b', -, he⟩
    have hsum := (push_add_push_inj hι hL hd).1 (congrArg Prod.fst he :)
    have haa : a = a' := Prod.ext (extendZero_injective r₁ hsum.1) (congrArg Prod.snd he :)
    exact Set.disjoint_left.1 (hdisj hne) ha (haa.symm ▸ ha')
  · have hS : linkProduct ι L k (GW β) (X.link (Fin.last k) x j) =
        linkProduct ι L k (GW β) (P.graph k) := by
      rw [hP]
      exact linkProduct_graph_inter ι L (GW β) P
        (S := {q | (∀ i : Fin n, (i : ℕ) < k → q.1 i = 1 / 2) ∧
          q ∈ boxFamily (linkIntervals n k)})
        fun s => ⟨fun i hi => if_neg hi.ne, sliceTime_mem_box k s⟩
    show IsFramedPart (τ β) _ (linkProduct ι L k (GW β) (X.link (Fin.last k) x j))
    rw [hS]
    exact hτG β

/-- Over an inward framed graph, the wall is the boundary with the coordinates moved and a
label. -/
theorem wallPart_eq_image {m : ℕ} {Z : Type} {GW : Set (Fold.FrGraph m n l)} (ι : ℕ → ℕ) (a : Z)
    (hin : GraphInf.IsInwardFramed GW) :
    wallPart ι a GW = posTriple (push ι) '' (relabel a LinearMap.id '' Test.wallGraph GW) := by
  rw [Set.image_image]
  ext z
  constructor
  · rintro ⟨zW, hW, h0, hv, h1, h2, h3, h4⟩
    have hlast : Fold.frameCoord zW (Fin.last m) = 0 :=
      sign_eq_zero_iff.1 ((hin zW hW h0).trans (sign_eq_zero_iff.2 hv))
    let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun q => Fold.frameCoord zW q.castSucc
    refine ⟨(zW.1, ⟨PUnit.unit, w⟩), ⟨h0, ?_⟩, Prod.ext (Prod.ext h1.symm h2.symm) ?_⟩
    · have e : Test.padValue w = Fold.frameCoord zW := PiLp.ext fun i => by
        refine Fin.lastCases ?_ (fun q => ?_) i
        · simp [Test.padValue, hlast]
        · simp [Test.padValue, w]
      show (zW.1, TotalSpace.mk' _ PUnit.unit (Test.padValue w)) ∈ GW
      rw [e]
      exact hW
    · exact TotalSpace.ext h3.symm (heq_of_eq (PiLp.ext fun q => (h4 q).symm))
  · rintro ⟨w, ⟨h0, hW⟩, rfl⟩
    refine ⟨_, hW, h0, ?_, rfl, rfl, rfl, fun q => by simp [Fold.frameCoord, Test.padValue, relabel,
      posTriple]⟩
    refine sign_eq_zero_iff.1 ((hin _ hW h0).symm.trans (sign_eq_zero_iff.2 ?_))
    simp [GraphInf.lastCoord, Test.padValue]

variable {m N : ℕ} {K : Fin n → ℕ}

/-- The walls of a tuple with free boundary, labelled and placed in other coordinates, form a
stratum without corners. -/
theorem isStratum_wallPart {L : Type} (a : L) (j : ℕ) {ι : ℕ → ℕ} (hι : ι.Injective)
    (p : StableFrBdryTuple (n - j) n N K l) :
    IsStratum 0 p.1.1.1 fun β =>
      (wallPart ι (WithTopology.toTopology ⊥ a : WithDiscreteTopology L) (p.1.1.2 β) :
        Set (StratumGraph n j L l)) := by
  obtain ⟨q, hqI, hqG⟩ := Test.exists_stableStrTuple_wall p
  obtain ⟨q', hq'I, hq'G⟩ := exists_stableStrTuple_push hι q
  have key := isStratum_label (n := n) (j := j) a q'
  rw [hq'I, hqI] at key
  convert key using 1
  funext β
  rw [hq'G β, hqG β, Set.image_image, wallPart_eq_image ι _ (p.2 β), Set.image_image]
  rfl

end CobordismSingularities.Collar
