import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre

/-!
# Affine maps between affines

Let `S` be a set of maps of algebras that is closed under composition and contains the invertible
ones.  If the affine of a point `y` has base changes in `S` over a prestack that is itself the
affine of a point `a`, then every map from `a` to `y` lies over a map in `S`: it is the base change
to `a`.

## Main results

* `DerivedGeometry.IsAffineMorphismWith.edge_mem`: the map to an affine.
* `DerivedGeometry.exists_edge_slice_of_pointFibreProduct`: the two forms of a fibre product.
* `DerivedGeometry.slice_edge_mem_iff`: in the slice under an object the map to the object of an
  edge lies over that edge up to homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace DerivedGeometry

open InfinityCat

variable {B Y : SSet.{u}} {S : Set (B _⦋1⦌)}

/-- The map to an affine whose base changes lie in `S`, from the affine that is the whole prestack,
lies over a map in `S`. -/
theorem IsAffineMorphismWith.edge_mem [Quasicategory B] {q : Y ⟶ B} (hq : leftFibrations q)
    (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S) {a y : Y _⦋0⦌}
    (ha : IsStronglyInitial a)
    (hy : IsAffineMorphismWith q S (altSlice.forget (SSet.const y : Δ[0] ⟶ Y))) (e : Edge a y) :
    q.app _ e.edge ∈ S := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  let f := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hl : leftFibrations f := InfinityCat.altSlice.leftFibrations_forget _
  have := hl.innerFibration
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ Y)) := quasicategory_of_innerFibration f
  have hid : leftFibrations (𝟙 Y) := MorphismProperty.rlp_of_isIso _ (𝟙 _)
  obtain ⟨v, r, hv, hr⟩ := hy.exists_edge_pullback hcomp hinv hq hid ha
  let w := (pullback.snd (𝟙 Y) f).app _ v
  have hw : IsStronglyInitial w := (InfinityCat.isStronglyInitial_app_iff_of_isIso _ v).2 hv
  have hi := InfinityCat.HomInitial.isStronglyInitial_identity y
  have hfw : (pullback.fst (𝟙 Y) f).app _ v = f.app _ w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := 𝟙 Y) (g := f)) (op ⦋0⦌)) v
  obtain ⟨m⟩ := hw.nonempty_edge (sliceIdentity y)
  let r' : Edge a (f.app _ w) := r.ofEq rfl hfw
  let m' : Edge (f.app _ w) y := (m.map f).ofEq rfl (SSet.yonedaEquiv_const y)
  obtain ⟨s⟩ := ha.nonempty_compStruct r' m' e
  have hm : IsInvertibleEdge (m'.map q) := ((InfinityCat.isInvertibleEdge_iff_edge m').2
    ((InfinityCat.isInvertibleEdge_iff_edge (m.map f)).1 ((hw.isInvertibleEdge hi m).map f))).map q
  have h := hcomp (s.map q).simplex (by rw [(s.map q).d₂]; exact hr)
    (by rw [(s.map q).d₀]; exact hinv _ hm)
  rwa [(s.map q).d₁] at h

/-- A strongly initial vertex of the fibre product with the affine of `y`, with its edge over a map
in `S`, gives one of the pullback to the slice under `y`. -/
theorem exists_edge_slice_of_pointFibreProduct [Quasicategory B] {X : SSet.{u}} {q : Y ⟶ B}
    (hq : leftFibrations q) (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
    (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S) {f : X ⟶ Y}
    {y : Y _⦋0⦌} {c : (pointFibreProduct f y : SSet.{u}) _⦋0⦌} (hc : IsStronglyInitial c)
    (hS : q.app _ (pointFibreProduct.edge c) ∈ S) :
    ∃ (v : (pullback (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) f : SSet.{u}) _⦋0⦌)
      (e : Edge (sliceIdentity y) ((pullback.fst (altSlice.forget _) f).app _ v)),
      IsStronglyInitial v ∧ q.app _ ((altSlice.forget _).app _ e.edge) ∈ S := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  let i := (isPullback_fibreProduct f τ).flip.isoPullback
  have hx : (pullback.fst τ f).app _ (i.hom.app _ c) = c.1.2 := by
    rw [show (pullback.fst τ f).app _ (i.hom.app _ c) = (i.hom ≫ pullback.fst τ f).app _ c from rfl,
      IsPullback.isoPullback_hom_fst]
    rfl
  obtain ⟨σ⟩ := (HomInitial.isStronglyInitial_identity y).nonempty_edge
    ((pullback.fst τ f).app _ (i.hom.app _ c))
  refine ⟨i.hom.app _ c, σ, (isStronglyInitial_app_iff_of_isIso i.hom c).2 hc, ?_⟩
  refine mem_of_homMk_eq q hcomp hinv (homMk_slicePointEdge σ
    ((σ.map τ).ofEq (SSet.yonedaEquiv_const _) rfl) rfl) ?_
  rw [hx]
  exact hS

/-- In the slice under the source of an edge, the map from the identity to the object of that edge
lies over a map in `S` exactly when the edge is in `S`. -/
theorem slice_edge_mem_iff {X : SSet.{u + 1}} [Quasicategory X] {S : Set (X _⦋1⦌)}
    (hcomp : ∀ t : X _⦋2⦌, X.δ 2 t ∈ S → X.δ 0 t ∈ S → X.δ 1 t ∈ S)
    (hinv : ∀ {a b : X _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S) (e : X _⦋1⦌)
    (m : Edge (sliceIdentity (X.δ 1 e)) (edgePoint e)) :
    (altSlice.forget (SSet.const (X.δ 1 e) : Δ[0] ⟶ X)).app _ m.edge ∈ S ↔ e ∈ S := by
  let m' : Edge (X.δ 1 e) ((altSlice.forget (SSet.const (X.δ 1 e) : Δ[0] ⟶ X)).app _
    (edgePoint e)) := (m.map (altSlice.forget _)).ofEq (SSet.yonedaEquiv_const _) rfl
  have h := homMk_slicePointEdge m m' rfl
  have he := slicePointEdge_edgePoint e
  constructor
  · intro hm
    rw [← he]
    exact mem_of_homMk_eq (𝟙 X) hcomp hinv h.symm hm
  · intro hm
    rw [← he] at hm
    exact mem_of_homMk_eq (𝟙 X) hcomp hinv h hm

end DerivedGeometry
