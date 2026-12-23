/-
Surfaces with a base point and a connecting path for each component.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Transport
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Pinned subsets

A pinning of a subset chooses a base point in each component and a path to it in the whole space.
It sends the free product of the fundamental groups of the components, with a free group of
letters, to the fundamental group of the space.

## Main definitions

* `CyclicSurgery.Compress.Pinned`: base points and connecting paths.
* `CyclicSurgery.Compress.Pinned.toM`: the map of the free product.

## Main results

* `CyclicSurgery.Compress.exists_map_compl_eq`: paths off finitely many interior points.
-/

open Set Topology Function Canon
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk mk_trans mk_map refl_trans trans_refl trans_assoc symm_trans
  trans_symm)

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] {T : Set M} {x₀ : M}

/-- The loops at the end of a path are carried to the loops at its start. -/
def pull {y : M} (p : Quotient x₀ y) : FundamentalGroup M y →* FundamentalGroup M x₀ where
  toFun g := FundamentalGroup.fromPath ((p.trans (FundamentalGroup.toPath g)).trans p.symm)
  map_one' := by
    show (p.trans (Quotient.refl y)).trans p.symm = Quotient.refl x₀
    rw [trans_refl, trans_symm]
  map_mul' g g' := by
    show (p.trans ((FundamentalGroup.toPath g').trans (FundamentalGroup.toPath g))).trans p.symm =
      ((p.trans (FundamentalGroup.toPath g')).trans p.symm).trans
        ((p.trans (FundamentalGroup.toPath g)).trans p.symm)
    simp only [trans_assoc]
    rw [← trans_assoc p.symm p, symm_trans, refl_trans]

/-- The classes of paths go along with maps: they compose. -/
theorem map_trans' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {a b c : X} (p : Quotient a b) (q : Quotient b c) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← mk_trans, ← mk_map, Path.map_trans, mk_trans, mk_map, mk_map]

/-- The classes of paths go along with maps: they turn round. -/
theorem map_symm' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {a b : X} (p : Quotient a b) : p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, ← mk_map, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_symm, mk_map]

/-- The reverse of a composite class. -/
theorem symm_trans' {a b c : M} (p : Quotient a b) (q : Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]

/-- The reverse of the reverse. -/
theorem symm_symm' {a b : M} (p : Quotient a b) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

variable (T x₀) in
/-- A base point in each component and a path to it. -/
structure Pinned where
  /-- The base point of a component. -/
  base : ConnectedComponents T → T
  /-- It lies in its component. -/
  mk_base : ∀ D, ConnectedComponents.mk (base D) = D
  /-- The connecting path. -/
  out : ∀ D, Quotient x₀ (base D : M)

namespace Pinned

variable (P : Pinned T x₀)

/-- The free product of the groups of the components. -/
def Factors : Type _ := Monoid.CoprodI fun D => FundamentalGroup T (P.base D)

instance : _root_.Group P.Factors :=
  inferInstanceAs (_root_.Group (Monoid.CoprodI fun D => FundamentalGroup T (P.base D)))

/-- A factor. -/
def factor (D : ConnectedComponents T) : FundamentalGroup T (P.base D) →* P.Factors :=
  Monoid.CoprodI.of (M := fun D => FundamentalGroup T (P.base D))

/-- The free product of the groups of the components and a free group of letters. -/
abbrev Group (L : Type) : Type _ := Monoid.Coprod P.Factors (FreeGroup L)

/-- The inclusion, on the factors. -/
def factorsToM : P.Factors →* FundamentalGroup M x₀ :=
  Monoid.CoprodI.lift fun D => (pull (P.out D)).comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(T, M)) (P.base D))

/-- The inclusion on the factors and given values of the letters. -/
def toM {L : Type} (letter : L → FundamentalGroup M x₀) : P.Group L →* FundamentalGroup M x₀ :=
  Monoid.Coprod.lift P.factorsToM (FreeGroup.lift letter)

/-- On the factors the map is the inclusion. -/
theorem toM_inl {L : Type} (letter : L → FundamentalGroup M x₀) (x : P.Factors) :
    P.toM letter (Monoid.Coprod.inl x) = P.factorsToM x :=
  Monoid.Coprod.lift_apply_inl _ _ x

/-- On the letters the map has the given values. -/
theorem toM_inr_of {L : Type} (letter : L → FundamentalGroup M x₀) (l : L) :
    P.toM letter (Monoid.Coprod.inr (FreeGroup.of l)) = letter l := by
  rw [toM, Monoid.Coprod.lift_apply_inr, FreeGroup.lift_apply_of]

variable [LocallyPathConnectedSpace T]

/-- A point is joined to the base point of its component. -/
theorem joined_base (y : T) : Joined (P.base (ConnectedComponents.mk y)) y := by
  have h := ConnectedComponents.coe_eq_coe'.1 (P.mk_base (ConnectedComponents.mk y)).symm
  rw [← pathComponent_eq_connectedComponent] at h
  exact h

/-- A path from the base point of the component to a point. -/
def toPoint (y : T) : Quotient (P.base (ConnectedComponents.mk y)) y :=
  Path.Homotopic.Quotient.mk (P.joined_base y).somePath

omit [LocallyPathConnectedSpace T] in
/-- The two ends of a path lie in one component. -/
theorem mk_eq_of_path {a b : T} (γ : Quotient a b) :
    (ConnectedComponents.mk b : ConnectedComponents T) = ConnectedComponents.mk a := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  refine ConnectedComponents.coe_eq_coe'.2 ?_
  exact pathComponent_subset_component a ⟨γ⟩

/-- The value of a path in the free product: closed up in the factor of its component. -/
def value ⦃a b : T⦄ (γ : Quotient a b) : P.Factors :=
  pinValue P.base (P.toPoint a) γ (P.toPoint b)

/-- The value is multiplicative. -/
theorem isTransport_value : IsTransport P.value := fun a b c p q =>
  pinValue_trans P.base (mk_eq_of_path p) (mk_eq_of_path q) (P.toPoint a) p (P.toPoint b) q
    (P.toPoint c)

/-- The connecting path to any point. -/
def outTo (y : T) : Quotient x₀ (y : M) :=
  (P.out (ConnectedComponents.mk y)).trans
    ((P.toPoint y).map ⟨Subtype.val, continuous_subtype_val⟩)

/-- The value goes to the path closed up by the connecting paths. -/
theorem factorsToM_value {a b : T} (γ : Quotient a b) :
    P.factorsToM (P.value γ) =
      conjLoop (P.outTo a) (γ.map ⟨Subtype.val, continuous_subtype_val⟩) (P.outTo b) := by
  have key : ∀ {i j : ConnectedComponents T}, j = i → ∀ (p : Quotient (P.base i) a)
      (q : Quotient (P.base j) b), P.factorsToM (pinValue P.base p γ q) =
        conjLoop ((P.out i).trans (p.map ⟨Subtype.val, continuous_subtype_val⟩))
          (γ.map ⟨Subtype.val, continuous_subtype_val⟩)
          ((P.out j).trans (q.map ⟨Subtype.val, continuous_subtype_val⟩)) := by
    rintro i j rfl p q
    rw [pinValue_self]
    show Monoid.CoprodI.lift (M := fun D => FundamentalGroup T (P.base D)) _
      (Monoid.CoprodI.of _) = _
    rw [Monoid.CoprodI.lift_of, MonoidHom.comp_apply, conjLoop,
      conjLoop, map_inv, map_inv]
    congr 1
    show FundamentalGroup.fromPath (((P.out j).trans (((p.trans γ).trans q.symm).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(T, M)))).trans (P.out j).symm) = _
    rw [map_trans', map_trans', map_symm']
    simp only [trans_assoc]
    congr 3
    induction P.out j using Path.Homotopic.Quotient.ind with | mk u => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [← mk_map, ← mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, ← mk_trans,
      Path.trans_symm]
  exact key (mk_eq_of_path γ) _ _

/-- A factor is reached by the values of the loops at any of the points of its component. -/
theorem range_of_le {y : T} {K : Subgroup P.Factors}
    (h : ∀ ℓ : Quotient y y, P.value ℓ ∈ K) :
    (P.factor (ConnectedComponents.mk y)).range ≤ K := by
  rintro _ ⟨g, rfl⟩
  have hv := h (((P.toPoint y).symm.trans (FundamentalGroup.toPath g⁻¹)).trans (P.toPoint y))
  rw [value, pinValue_self, conjLoop] at hv
  have e : ((P.toPoint y).trans (((P.toPoint y).symm.trans (FundamentalGroup.toPath g⁻¹)).trans
      (P.toPoint y))).trans (P.toPoint y).symm = FundamentalGroup.toPath g⁻¹ := by
    simp only [trans_assoc, trans_symm, trans_refl]
    rw [← trans_assoc, trans_symm, refl_trans]
  rw [e] at hv
  simp at hv
  exact hv

/-- The value of a path lies in the factor of its start. -/
theorem value_mem_range {a b : T} (γ : Quotient a b) :
    P.value γ ∈ (P.factor (ConnectedComponents.mk a)).range := by
  have key : ∀ {i j : ConnectedComponents T}, j = i → ∀ (p : Quotient (P.base i) a)
      (q : Quotient (P.base j) b), pinValue P.base p γ q ∈
        (P.factor i).range := by
    rintro i j rfl p q
    exact ⟨_, (pinValue_self P.base p γ q).symm⟩
  exact key (mk_eq_of_path γ) _ _

end Pinned

/-- Off finitely many interior points of a surface every class of paths between two points is
that of a path. -/
theorem exists_map_compl_eq {X : Type*} [TopologicalSpace X]
    (h : IsTopologicalManifoldWithBoundary 2 X) {P : Set X} (hP : P.Finite)
    (hint : P ⊆ manifoldInterior 2 X) (a b : (Pᶜ : Set X)) (q : Quotient (a : X) (b : X)) :
    ∃ δ : Quotient a b, δ.map ⟨Subtype.val, continuous_subtype_val⟩ = q := by
  have := h.t2Space
  have := h.locallyPathConnectedSpace
  set C : Set X := pathComponent (a : X)
  have hCo : IsOpen C := IsOpen.pathComponent _
  have hbC : (b : X) ∈ C := by
    induction q using Path.Homotopic.Quotient.ind with | mk q => exact ⟨q⟩
  have : PathConnectedSpace C :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  set P' : Set C := Subtype.val ⁻¹' P
  have hint' : P' ⊆ manifoldInterior 2 C := fun y hy => by
    by_contra hb
    exact (mem_manifoldBoundary_subtype_iff hCo y).1 hb (hint hy)
  obtain ⟨hpc, hsurj⟩ := isPathConnected_compl_finite_and_surjective
    (h.of_isOpenEmbedding hCo.isOpenEmbedding_subtypeVal) (hP.preimage Subtype.val_injective.injOn)
    hint'
  let a' : (P'ᶜ : Set C) := ⟨⟨a, mem_pathComponent_self _⟩, a.2⟩
  let b' : (P'ᶜ : Set C) := ⟨⟨b, hbC⟩, b.2⟩
  let k : C((P'ᶜ : Set C), (Pᶜ : Set X)) := ⟨fun y => ⟨y.1.1, y.2⟩, by fun_prop⟩
  let incl : C(C, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hpc
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  let qC : Path (a'.1) (b'.1) :=
    { toFun := fun t => ⟨q t, ⟨(Path.mk ⟨fun s => q.extend (t * (s : ℝ)), by fun_prop⟩
        (by simp) (by simp) : Path (a : X) (q t))⟩⟩
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  let δ₁ := PathConnectedSpace.somePath a' b'
  obtain ⟨l, hl⟩ := hsurj a' (FundamentalGroup.fromPath
    ((mk qC).trans (mk (δ₁.map continuous_subtype_val)).symm))
  refine ⟨((FundamentalGroup.toPath l).trans (mk δ₁)).map k, ?_⟩
  have hl' : (FundamentalGroup.toPath l).map ⟨Subtype.val, continuous_subtype_val⟩ =
      (mk qC).trans (mk (δ₁.map continuous_subtype_val)).symm := hl
  have hk : ∀ {u v : (P'ᶜ : Set C)} (p : Quotient u v),
      (p.map k).map (⟨Subtype.val, continuous_subtype_val⟩ : C((Pᶜ : Set X), X)) =
        (p.map (⟨Subtype.val, continuous_subtype_val⟩ : C((P'ᶜ : Set C), C))).map incl := by
    intro u v p
    induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
    rw [← mk_map, ← mk_map, ← mk_map, ← mk_map]
    rfl
  refine (hk _).trans ?_
  rw [map_trans' (⟨Subtype.val, continuous_subtype_val⟩ : C((P'ᶜ : Set C), C)), hl', ← mk_map,
    trans_assoc, symm_trans, trans_refl, ← mk_map]
  rfl

end CyclicSurgery.Compress

end
