/-
Coset labellings from connecting paths, and labellings carried back along homotopies.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Transport
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Labels by cosets

Paths from the base point to the points of a set label the set by the cosets of a subgroup, once
short paths in the set, closed up by them, lie in the subgroup.  A labelling is carried back to
any set that a homotopy deforms into the labelled one, so the labels of a spine are those of
everything that retracts to it.

## Main definitions

* `CyclicSurgery.Compress.loopsIn`: the classes of the loops in a set.
* `CyclicSurgery.Compress.cosetLabelling`: the labelling by cosets.
* `CyclicSurgery.Compress.pullbackLabelling`: the labelling carried back along a homotopy.
* `CyclicSurgery.Compress.closedUnionLabelling`: labellings of disjoint closed sets together.
-/

open Set Topology
open scoped unitInterval
open Canon
open Path.Homotopic.Quotient (mk mk_trans mk_symm trans_assoc refl_trans trans_refl)

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- The classes of the loops at the base point that stay in a set. -/
def loopsIn {A : Set M} (hx : x₀ ∈ A) : Subgroup (FundamentalGroup M x₀) :=
  (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) ⟨x₀, hx⟩).range

/-- A loop in a set has its class among those of the set. -/
theorem fromPath_mem_loopsIn {A : Set M} (hx : x₀ ∈ A) (γ : Path x₀ x₀) (h : ∀ t, γ t ∈ A) :
    FundamentalGroup.fromPath (mk γ) ∈ loopsIn hx := by
  let γ' : Path (⟨x₀, hx⟩ : A) ⟨x₀, hx⟩ :=
    ⟨⟨fun t => ⟨γ t, h t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  exact ⟨FundamentalGroup.fromPath (mk γ'), rfl⟩

/-- A path inside a set, closed up by two paths inside it, is a class of a loop in the set. -/
theorem conjLoop_mem_loopsIn {A : Set M} (hx : x₀ ∈ A) {a b : M} {p : Path x₀ a} {γ : Path a b}
    {q : Path x₀ b} (hp : ∀ t, p t ∈ A) (hγ : ∀ t, γ t ∈ A) (hq : ∀ t, q t ∈ A) :
    conjLoop (mk p) (mk γ) (mk q) ∈ loopsIn hx := by
  rw [conjLoop, ← mk_trans, ← mk_symm, ← mk_trans]
  refine inv_mem (fromPath_mem_loopsIn hx _ fun t => range_subset_iff.1 ?_ t)
  rw [Path.trans_range, Path.trans_range, Path.symm_range]
  exact union_subset (union_subset (range_subset_iff.2 hp) (range_subset_iff.2 hγ))
    (range_subset_iff.2 hq)

/-- A loop in front of a path multiplies the closed up path by its inverse. -/
theorem conjLoop_toPath_trans {a b : M} (g : FundamentalGroup M x₀)
    (p : Path.Homotopic.Quotient x₀ a) (γ : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient x₀ b) :
    conjLoop (g.toPath.trans p) γ q = g⁻¹ * conjLoop p γ q := by
  rw [conjLoop, conjLoop, ← mul_inv_rev, FundamentalGroup.mul_def]
  congr 1
  simp only [trans_assoc]

variable {W W' : Set M}

/-- **Labels by cosets.**  Paths to the points of a set, along which short paths in the set close
up into a subgroup, label the set by the cosets of the subgroup. -/
def cosetLabelling (K : Subgroup (FundamentalGroup M x₀))
    (k : ∀ x ∈ W, Path.Homotopic.Quotient x₀ x)
    (hloc : ∀ z ∈ W, ∃ O ∈ 𝓝 z, ∀ (x y : M) (hx : x ∈ W) (hy : y ∈ W) (η : Path x y),
      (∀ t, η t ∈ O ∩ W) → conjLoop (k x hx) (mk η) (k y hy) ∈ K) :
    Labelling (fun (g : FundamentalGroup M x₀) (v : FundamentalGroup M x₀ ⧸ K) => g • v) W :=
  .ofLocal (fun x hx p => (conjLoop p (.refl x) (k x hx) : FundamentalGroup M x₀))
    (fun x hx g p => by rw [conjLoop_toPath_trans]; rfl)
    fun z hz => by
      obtain ⟨O, hO, h⟩ := hloc z hz
      refine ⟨O, hO, fun x y hx hy p η hη => ?_⟩
      have e : conjLoop (p.trans (mk η)) (.refl y) (k y hy) =
          conjLoop p (.refl x) (k x hx) * conjLoop (k x hx) (mk η) (k y hy) := by
        rw [← conjLoop_trans, refl_trans]
        simp [conjLoop, trans_refl]
      rw [e]
      exact QuotientGroup.mk_mul_of_mem _ (h x y hx hy η hη)

/-- A path connected set is labelled by the cosets of its own loops. -/
theorem exists_loopsInLabelling {A : Set M} (hA : IsPathConnected A) (hx : x₀ ∈ A) :
    Nonempty (Labelling
      (fun (g : FundamentalGroup M x₀) (v : FundamentalGroup M x₀ ⧸ loopsIn hx) => g • v) A) := by
  choose γ hγ using fun y (hy : y ∈ A) => hA.joinedIn x₀ hx y hy
  exact ⟨cosetLabelling (loopsIn hx) (fun y hy => mk (γ y hy)) fun z _ =>
    ⟨univ, Filter.univ_mem, fun a b ha hb η hη =>
      conjLoop_mem_loopsIn hx (hγ a ha) (fun t => (hη t).2) (hγ b hb)⟩⟩

variable {V V' : Type*} {act : FundamentalGroup M x₀ → V → V}
  {act' : FundamentalGroup M x₀ → V' → V'}

/-- **Labels carried back.**  A set that is deformed into a labelled one is labelled along the
tracks of the deformation. -/
def pullbackLabelling (L : Labelling act W) {g : C(W', M)}
    (F : (⟨Subtype.val, continuous_subtype_val⟩ : C(W', M)).Homotopy g) (hg : ∀ x, g x ∈ W) :
    Labelling act W' where
  toFun x hx p := L.toFun (g ⟨x, hx⟩) (hg _) (p.trans (mk (F.evalAt ⟨x, hx⟩)))
  map_loop x hx a p := by
    rw [trans_assoc]
    exact L.map_loop _ _ _ _
  map_path x y hx hy p η hη := by
    let η' : Path (⟨x, hx⟩ : W') ⟨y, hy⟩ :=
      ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
        Subtype.ext η.target⟩
    have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F η')
    rw [mk_trans, mk_trans] at e
    rw [trans_assoc]
    refine (congrArg (fun q => L.toFun _ (hg _) (p.trans q)) ?_).trans
      ((congrArg (L.toFun _ (hg _)) (trans_assoc p _ _).symm).trans
        (L.map_path _ _ _ _ _ (η'.map g.continuous) fun t => hg _))
    exact Eq.trans (congrArg (fun a => (mk a).trans _) (Path.ext rfl)) e

/-- Where the deformation stays at the base point the constant path keeps its label. -/
theorem pullbackLabelling_refl (L : Labelling act W) {g : C(W', M)}
    (F : (⟨Subtype.val, continuous_subtype_val⟩ : C(W', M)).Homotopy g) (hg : ∀ x, g x ∈ W)
    (hx' : x₀ ∈ W') (hx : x₀ ∈ W) (hfix : ∀ s, F (s, ⟨x₀, hx'⟩) = x₀) :
    (pullbackLabelling L F hg).toFun x₀ hx' (.refl x₀) = L.toFun x₀ hx (.refl x₀) := by
  show L.toFun _ _ _ = _
  rw [refl_trans]
  have : ∀ (y : M) (hy : y ∈ W) (q : Path x₀ y), (∀ s, q s = x₀) →
      L.toFun y hy (mk q) = L.toFun x₀ hx (.refl x₀) := by
    intro y hy q hq
    obtain rfl : y = x₀ := by rw [← q.target, hq]
    obtain rfl : q = Path.refl _ := Path.ext (funext hq)
    rfl
  exact this _ _ _ hfix

/-- An equivariant map of values carries a labelling. -/
def mapLabelling (L : Labelling act W) (f : V → V') (hf : ∀ a v, f (act a v) = act' a (f v)) :
    Labelling act' W where
  toFun x hx p := f (L.toFun x hx p)
  map_loop x hx a p := by rw [L.map_loop, hf]
  map_path x y hx hy p η hη := by rw [L.map_path x y hx hy p η hη]

open Classical in
/-- Labellings of two disjoint closed sets label their union. -/
def closedUnionLabelling {W₁ W₂ : Set M} (L₁ : Labelling act W₁) (L₂ : Labelling act W₂)
    (h₁ : IsClosed W₁) (h₂ : IsClosed W₂) (hd : Disjoint W₁ W₂) : Labelling act (W₁ ∪ W₂) :=
  .ofLocal
    (fun x hx p => if hx₁ : x ∈ W₁ then L₁.toFun x hx₁ p
      else L₂.toFun x (hx.resolve_left hx₁) p)
    (fun x hx g p => by
      split_ifs with hx₁
      · exact L₁.map_loop x hx₁ g p
      · exact L₂.map_loop x _ g p)
    fun z hz => by
      rcases hz with hz | hz
      · refine ⟨W₂ᶜ, h₂.isOpen_compl.mem_nhds (disjoint_left.1 hd hz), fun x y hx hy p η hη => ?_⟩
        have hη' : ∀ t, η t ∈ W₁ := fun t => (hη t).2.resolve_right (hη t).1
        rw [dif_pos (η.target ▸ hη' 1), dif_pos (η.source ▸ hη' 0)]
        exact L₁.map_path x y _ _ p η hη'
      · refine ⟨W₁ᶜ, h₁.isOpen_compl.mem_nhds (disjoint_right.1 hd hz),
          fun x y hx hy p η hη => ?_⟩
        have hη' : ∀ t, η t ∈ W₂ := fun t => (hη t).2.resolve_left (hη t).1
        rw [dif_neg (disjoint_right.1 hd (η.target ▸ hη' 1)),
          dif_neg (disjoint_right.1 hd (η.source ▸ hη' 0))]
        exact L₂.map_path x y _ _ p η hη'

end CyclicSurgery.Compress

end
