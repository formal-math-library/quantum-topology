/-
The multilinear maps of Homfly skeins given by families of embeddings with disjoint images.
-/
import Canon.Lemmas.Homfly.SkeinPush
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The maps of skeins given by disjoint embeddings

Orientation-preserving embeddings of several thickened surfaces with disjoint images in another one
carry isotopic links to isotopic links and each local relation to a local relation. So they give a
multilinear map of skeins, with one argument from each surface: the union of the images, extended
linearly in each argument.

## Main definitions

* `Homfly.IsEmbeddingFamily.push hE D`: the framed link made of the images of the links `D i`.
* `Homfly.ClosedSkein.pushMap hE`: the multilinear map of skeins.
-/

noncomputable section

namespace Homfly

open Set Manifold

variable {k : ℕ} {F : Fin k → Set ℂ} {F' : Set ℂ}
  {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {R : Type*} [CommRing R]

/-- The projection of the formal combinations of isotopy classes onto the skein. -/
def ClosedSkein.proj (F : Set ℂ) (x v : Rˣ) (z : R) :
    (Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) →₀ R) →ₗ[R] ClosedSkein F x v z :=
  Submodule.mkQ _

/-- Every element of the skein is the image of a formal combination. -/
theorem ClosedSkein.proj_surjective (F : Set ℂ) (x v : Rˣ) (z : R) :
    Function.Surjective (ClosedSkein.proj F x v z) :=
  Submodule.mkQ_surjective _

/-- The kernel of the projection onto the skein is spanned by the relators. -/
theorem ClosedSkein.proj_eq_proj_iff {G : Set ℂ} {x v : Rˣ} {z : R}
    {f g : Quot (FramedCurves.Isotopic (IsSurfaceTangle G ∅ ∅)) →₀ R} :
    ClosedSkein.proj G x v z f = ClosedSkein.proj G x v z g ↔ f - g ∈ Submodule.span R
      (skeinRelators (thickening G) (IsSurfaceTangle G ∅ ∅) x v z ∪ circleRelators G v z) :=
  Submodule.Quotient.eq _

namespace IsEmbeddingFamily

variable (hE : IsEmbeddingFamily F F' E)

/-- The framed link over `F'` made of the images of the framed links `D i` under the maps
`E i`. -/
def push (D : ∀ i, ClosedLink (F i)) : ClosedLink F' :=
  ⟨pushUnion E fun i => (D i).1, hE.isSurfaceTangle_pushUnion fun i => (D i).2⟩

/-- The class of the union of the images, as a function of the isotopy classes of the links. -/
def pushClass (q : ∀ i, Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅))) :
    Quot (FramedCurves.Isotopic (IsSurfaceTangle F' ∅ ∅)) :=
  Quot.mk _ (hE.push fun i => (q i).out)

/-- The class of the union of the images does not depend on the chosen representatives. -/
theorem pushClass_mk (D : ∀ i, ClosedLink (F i)) :
    hE.pushClass (fun i => Quot.mk _ (D i)) = Quot.mk _ (hE.push D) :=
  hE.mk_pushUnion_eq fun _ => Quot.out_eq _

/-- The multilinear extension of the union of images to formal combinations of classes. -/
def pushFinsupp (x v : Rˣ) (z : R) :
    MultilinearMap R
      (fun i : Fin k => Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →₀ R)
      (ClosedSkein F' x v z) :=
  ((Basis.piTensorProduct fun _ : Fin k => Finsupp.basisSingleOne).constr R
    fun q => ClosedSkein.proj F' x v z (Finsupp.single (hE.pushClass q) 1)).compMultilinearMap
      (PiTensorProduct.tprod R)

/-- The value of the extension on classes. -/
theorem pushFinsupp_single (x v : Rˣ) (z : R)
    (q : ∀ i, Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅))) (a : Fin k → R) :
    hE.pushFinsupp x v z (fun i => Finsupp.single (q i) (a i)) =
      (∏ i, a i) • ClosedSkein.proj F' x v z (Finsupp.single (hE.pushClass q) 1) := by
  have h : (fun i => Finsupp.single (q i) (a i)) =
      fun i => a i • (Finsupp.single (q i) 1 :
        Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →₀ R) := by
    funext i
    simp
  rw [h, MultilinearMap.map_smul_univ]
  congr 1
  have hb : ((Basis.piTensorProduct fun _ : Fin k => Finsupp.basisSingleOne) q :
      PiTensorProduct R fun i : Fin k =>
        Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →₀ R) =
      PiTensorProduct.tprod R fun i => Finsupp.single (q i) 1 := by
    simp
  simp only [pushFinsupp, LinearMap.compMultilinearMap_apply, ← hb, Module.Basis.constr_basis]

/-- The extension vanishes when one argument is a combination of relators. -/
theorem pushFinsupp_eq_zero (x v : Rˣ) (z : R)
    (f : ∀ i, Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →₀ R) (i : Fin k)
    {w : Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →₀ R}
    (hw : w ∈ Submodule.span R
      (skeinRelators (thickening (F i)) (IsSurfaceTangle (F i) ∅ ∅) x v z ∪
        circleRelators (F i) v z)) :
    hE.pushFinsupp x v z (Function.update f i w) = 0 := by
  classical
  -- one slot varies, the others hold single classes
  have hone : ∀ (q : ∀ i, Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅))),
      hE.pushFinsupp x v z (Function.update (fun j => Finsupp.single (q j) 1) i w) = 0 := by
    intro q
    let g := fun T => hE.pushClass (Function.update q i T)
    have hg : ∀ T : ClosedLink (F i), g (Quot.mk _ T) =
        Quot.mk _ ⟨_, hE.isSurfaceTangle_pushUnion fun j =>
          (Function.update (fun j => (q j).out) i T j).2⟩ := by
      intro T
      have e : (fun j => Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle (F j) ∅ ∅))
          (Function.update (fun j => (q j).out) i T j)) = Function.update q i (Quot.mk _ T) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [Function.update_of_ne hj, Quot.out_eq]
      have h := hE.pushClass_mk (Function.update (fun j => (q j).out) i T)
      rw [e] at h
      exact h
    have hlin : (hE.pushFinsupp x v z).toLinearMap (fun j => Finsupp.single (q j) 1) i =
        (ClosedSkein.proj F' x v z).comp (Finsupp.lmapDomain R R g) := by
      refine Finsupp.lhom_ext fun T a => ?_
      have e : Function.update (fun j => Finsupp.single (q j) (1 : R)) i (Finsupp.single T a) =
          fun j => Finsupp.single (Function.update q i T j)
            (Function.update (fun _ => (1 : R)) i a j) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [Function.update_of_ne hj]
      rw [MultilinearMap.toLinearMap_apply, e, hE.pushFinsupp_single]
      rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const_one, mul_one]
      simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, g]
      rw [← map_smul, Finsupp.smul_single', mul_one]
    have hmem : Finsupp.lmapDomain R R g w ∈ Submodule.span R
        (skeinRelators (thickening F') (IsSurfaceTangle F' ∅ ∅) x v z ∪
          circleRelators F' v z) := by
      have := Submodule.apply_mem_span_image_of_mem_span (Finsupp.lmapDomain R R g) hw
      refine Submodule.span_mono ?_ this
      rintro _ ⟨r, hr, rfl⟩
      exact hE.mapDomain_mem x v z (fun j => (q j).out) i hg hr
    have := congrArg (fun l => l w) hlin
    simp only [MultilinearMap.toLinearMap_apply] at this
    rw [this, LinearMap.comp_apply, ← map_zero (ClosedSkein.proj F' x v z),
      ClosedSkein.proj_eq_proj_iff, sub_zero]
    exact hmem
  -- decompose the other slots
  let A : ∀ i, Finset (Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅))) :=
    Function.update (fun j => (f j).support) i {Quot.mk _ (ClosedLink.empty (F i))}
  let g : ∀ i, Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →
      Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →₀ R :=
    Function.update (fun j a => Finsupp.single a (f j a)) i fun _ => w
  have hf : Function.update f i w = fun j => ∑ a ∈ A j, g j a := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [A, g]
    · simp only [A, g, Function.update_of_ne hj]
      exact (Finsupp.sum_single (f j)).symm
  rw [hf, MultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun r _ => ?_
  have e : (fun j => g j (r j)) = fun j => (if j = i then (1 : R) else f j (r j)) •
      Function.update (fun j => Finsupp.single (r j) (1 : R)) i w j := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [g]
    · simp [g, if_neg hj, Function.update_of_ne hj]
  rw [e, MultilinearMap.map_smul_univ, hone, smul_zero]

/-- Arguments that differ by relators give the same value. -/
theorem pushFinsupp_congr (x v : Rˣ) (z : R)
    {f f' : ∀ i, Quot (FramedCurves.Isotopic (IsSurfaceTangle (F i) ∅ ∅)) →₀ R}
    (h : ∀ i, f i - f' i ∈ Submodule.span R
      (skeinRelators (thickening (F i)) (IsSurfaceTangle (F i) ∅ ∅) x v z ∪
        circleRelators (F i) v z)) :
    hE.pushFinsupp x v z f = hE.pushFinsupp x v z f' := by
  classical
  suffices ∀ s : Finset (Fin k),
      hE.pushFinsupp x v z (s.piecewise f' f) = hE.pushFinsupp x v z f by
    have hu := this Finset.univ
    rw [Finset.piecewise_univ] at hu
    exact hu.symm
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.piecewise_insert, ← ih]
    have e : Function.update (s.piecewise f' f) i (f i) = s.piecewise f' f := by
      rw [Function.update_eq_self_iff, Finset.piecewise_eq_of_notMem _ _ _ hi]
    conv_rhs => rw [← e]
    rw [← sub_eq_zero, ← MultilinearMap.map_update_sub]
    exact hE.pushFinsupp_eq_zero x v z _ i (neg_sub (f i) (f' i) ▸ Submodule.neg_mem _ (h i))

end IsEmbeddingFamily

namespace ClosedSkein

/-- The multilinear map of skeins given by the embeddings `E i`, with one argument from the skein
of each surface `F i`: on framed links it is the union of their images, with the framings carried
along, and it is extended linearly in each argument. It is the only multilinear map that takes
framed links to the union of their images (`Homfly.ClosedSkein.eq_pushMap_iff`). The disjoint sum of
the thickened surfaces has the tensor product of the skeins as its skein, and this is the map that
the embedding of the sum induces (`Homfly.ClosedSkein.exists_disjointSum`). For one annulus placed
outside another it is the product of the annulus skein, for tubular neighbourhoods of the components
of a link it forms satellites, and with a fixed diagram in one argument it is the map of a wiring
without arcs.

See more: przytycki-skein-modules-handbook p.22
See more: morton-manchon-geometrical-relations-plethysms p.13
See more: morton-manchon-geometrical-relations-plethysms p.15
See more: aiston-morton-idempotents-hecke p.5
See more: aiston-morton-idempotents-hecke p.6
Convention: M is the disjoint sum of the thickened F i, its skein read as a tensor product, so multilinearly; framings carried by differentials; values are skein classes; a wiring enters with closed fixed diagram, as an argument from a thickened part of F' − F. -/
def pushMap (hE : IsEmbeddingFamily F F' E) (x v : Rˣ) (z : R) :
    MultilinearMap R (fun i : Fin k => ClosedSkein (F i) x v z) (ClosedSkein F' x v z) where
  toFun P := hE.pushFinsupp x v z fun i => (proj_surjective (F i) x v z (P i)).choose
  map_update_add' {inst} P i a b := by
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    let σ := fun j (c : ClosedSkein (F j) x v z) => (proj_surjective (F j) x v z c).choose
    have hσ : ∀ j c, proj (F j) x v z (σ j c) = c := fun j c =>
      (proj_surjective (F j) x v z c).choose_spec
    have e : ∀ c : ClosedSkein (F i) x v z,
        hE.pushFinsupp x v z (fun j => σ j (Function.update P i c j)) =
          hE.pushFinsupp x v z (Function.update (fun j => σ j (P j)) i (σ i c)) := fun c =>
      congrArg _ (funext fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [*])
    show hE.pushFinsupp x v z (fun j => σ j (Function.update P i (a + b) j)) =
      hE.pushFinsupp x v z (fun j => σ j (Function.update P i a j)) +
        hE.pushFinsupp x v z (fun j => σ j (Function.update P i b j))
    rw [e, e, e, ← MultilinearMap.map_update_add]
    refine hE.pushFinsupp_congr x v z fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self, ← proj_eq_proj_iff, map_add, hσ, hσ, hσ]
    · simp [Function.update_of_ne hj]
  map_update_smul' {inst} P i c a := by
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    let σ := fun j (c : ClosedSkein (F j) x v z) => (proj_surjective (F j) x v z c).choose
    have hσ : ∀ j c, proj (F j) x v z (σ j c) = c := fun j c =>
      (proj_surjective (F j) x v z c).choose_spec
    have e : ∀ d : ClosedSkein (F i) x v z,
        hE.pushFinsupp x v z (fun j => σ j (Function.update P i d j)) =
          hE.pushFinsupp x v z (Function.update (fun j => σ j (P j)) i (σ i d)) := fun d =>
      congrArg _ (funext fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [*])
    show hE.pushFinsupp x v z (fun j => σ j (Function.update P i (c • a) j)) =
      c • hE.pushFinsupp x v z (fun j => σ j (Function.update P i a j))
    rw [e, e, ← MultilinearMap.map_update_smul]
    refine hE.pushFinsupp_congr x v z fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self, ← proj_eq_proj_iff, map_smul, hσ, hσ]
    · simp [Function.update_of_ne hj]

/-- On classes of links the map gives the class of the union of the images. -/
theorem pushMap_mk (hE : IsEmbeddingFamily F F' E) (x v : Rˣ) (z : R)
    (D : ∀ i, ClosedLink (F i)) :
    pushMap hE x v z (fun i => mk x v z (D i)) = mk x v z (hE.push D) := by
  show hE.pushFinsupp x v z (fun i => (proj_surjective (F i) x v z (mk x v z (D i))).choose) =
    proj F' x v z (Finsupp.single (Quot.mk _ (hE.push D)) 1)
  rw [hE.pushFinsupp_congr x v z (f' := fun i => Finsupp.single (Quot.mk _ (D i)) 1) fun i =>
      proj_eq_proj_iff.1 (proj_surjective (F i) x v z (mk x v z (D i))).choose_spec,
    hE.pushFinsupp_single, Finset.prod_const_one, one_smul, hE.pushClass_mk]

end ClosedSkein

end Homfly
