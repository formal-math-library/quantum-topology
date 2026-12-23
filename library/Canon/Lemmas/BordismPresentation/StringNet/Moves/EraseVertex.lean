import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Moves.DualStrand
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.VertexLoopForm
import Canon.Lemmas.StringNet.VertexPassing

/-!
# Erasing a vertex commutes with reading normal forms as string nets

For a drawn erasure of a vertex the map that colours dual graphs followed by filling in all the
vertices does not change when a graph is first read for the decomposition without the vertex,
provided that it forgets what filling in that vertex forgets.

## Main results

* `BordismPresentation.StringNets.eraseVertexNetOfCompatible_unbundleNet`: unbundling is a
  section.
* `BordismPresentation.StringNets.inclusion_comp_eraseVertexNet`.
* `BordismPresentation.StringNets.inclusion_comp_eraseVertexNet_of_closed`: for a fusion category
  and a comparison with the space of the closed surface.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory BordismPresentation.StringNet
open Set hiding inclusion
open scoped Manifold

universe w s v u t

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}

/-- Unbundling a strand and bundling it again is the identity. -/
theorem eraseVertexNetOfCompatible_unbundleNet {base : F → D} {base' : F' → D'}
    (hM : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (hb' : ∀ f, M'.face (base' f) = f)
    (X : E' → C) (ψ : ∀ f : F', 𝟙_ C ⟶ _root_.StringNet.boundaryWord M' o' base' X f) :
    _root_.StringNet.eraseVertexNetOfCompatible k hM ho hb hb'
        (_root_.StringNet.unbundleNet k hM ho hb hb'
          (_root_.StringNet.mk k M' o' base' X ψ)) =
      _root_.StringNet.mk k M' o' base' X ψ := by
  rw [_root_.StringNet.unbundleNet_mk, _root_.StringNet.eraseVertexNetOfCompatible_mk,
    _root_.StringNet.mk_comp_signedHom (k := k) (C := C) o' base'
      (fun e => (_root_.StringNet.unbundleIso hM o' X e).symm) ψ]
  refine congrArg (_root_.StringNet.mk k M' o' base' _) (funext fun f => ?_)
  rw [_root_.StringNet.unbundleVertex_apply, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  refine congrArg (ψ f ≫ ·) (congrArg (fun a => Autonomous.listMap a _) (funext fun x => ?_))
  exact (_root_.StringNet.signedHom_eq_signedMap (C := C) _
    (_root_.StringNet.unbundleIso hM o' X (M'.edge x)).symm).symm

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'}

/-- **Drawn erasures of vertices commute with the string-net classes.** -/
theorem inclusion_comp_eraseVertexNet (hM : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (hE : Extends Δ' Δ ι)
    (Φ : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
    (hΦ : ∀ X ψ G, IsDualGraph Δ o X ψ G →
      netClass k σ (Finsupp.single G 1) = Φ (_root_.StringNet.mk k M o base.1 X ψ))
    (Φ' : _root_.StringNet.space k C M' o' base'.1 →ₗ[k] NetSpace k C σ (range Δ'.point)ᶜ)
    (hΦ' : ∀ X ψ G, IsDualGraph Δ' o' X ψ G →
      netClass k σ (Finsupp.single G 1) = Φ' (_root_.StringNet.mk k M' o' base'.1 X ψ))
    (hker : LinearMap.ker
        (_root_.StringNet.eraseVertexNetOfCompatible (C := C) k hM ho hb base'.2) ≤
      LinearMap.ker (inclusion k σ (subset_univ _) ∘ₗ Φ)) :
    inclusion k σ (subset_univ _) ∘ₗ Φ' ∘ₗ
        _root_.StringNet.eraseVertexNet k hM base.2 base'.2 =
      inclusion k σ (subset_univ _) ∘ₗ Φ := by
  rw [_root_.StringNet.eraseVertexNet_eq_ofCompatible k hM ho hb base.2 base'.2]
  have hincl : ∀ {U : Set S} (G : ColouredGraph C σ U),
      inclusion k σ (subset_univ U) (netClass k σ (Finsupp.single G 1)) = netClass k σ
          (Finsupp.single (G.ofSubset (subset_univ U)) 1) :=
    fun G => inclusion_netClass _ G
  have hU : (range Δ.point)ᶜ ⊆ (range Δ'.point)ᶜ := by
    rw [range_point_of_vertexErasure hM hE]
    exact compl_subset_compl.2 sdiff_subset
  set r := _root_.StringNet.eraseVertexNetOfCompatible (C := C) k hM ho hb base'.2
  set u := _root_.StringNet.unbundleNet (C := C) k hM ho hb base'.2
  have hu : inclusion k σ (subset_univ _) ∘ₗ Φ' =
      inclusion k σ (subset_univ _) ∘ₗ Φ ∘ₗ u := by
    refine _root_.StringNet.hom_ext fun X ψ => ?_
    obtain ⟨G, H, hG, hH, he⟩ := exists_isDualGraph_eraseVertex k hM ho hb hE hU X ψ
    simp only [LinearMap.comp_apply, u, _root_.StringNet.unbundleNet_mk]
    rw [← hΦ' X ψ _ hH, ← hΦ _ _ G hG, he, hincl, hincl]
    rfl
  refine _root_.StringNet.hom_ext fun X ψ => ?_
  have hmem : _root_.StringNet.mk k M o base.1 X ψ -
      u (r (_root_.StringNet.mk k M o base.1 X ψ)) ∈ LinearMap.ker r := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [r, u, _root_.StringNet.eraseVertexNetOfCompatible_mk,
      eraseVertexNetOfCompatible_unbundleNet]
  have h := hker hmem
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact (LinearMap.congr_fun hu (r (_root_.StringNet.mk k M o base.1 X ψ))).trans h.symm

end General

section Closed

open TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'}

/-- **Drawn erasures of vertices commute with the string-net classes of the closed surface.** -/
theorem inclusion_comp_eraseVertexNet_of_closed (hM : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) (hE : Extends Δ' Δ ι)
    (Φ : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
    (hΦ : ∀ X ψ G, IsDualGraph Δ o X ψ G →
      netClass k σ (Finsupp.single G 1) = Φ (_root_.StringNet.mk k M o base.1 X ψ))
    (Φ' : _root_.StringNet.space k C M' o' base'.1 →ₗ[k] NetSpace k C σ (range Δ'.point)ᶜ)
    (hΦ' : ∀ X ψ G, IsDualGraph Δ' o' X ψ G →
      netClass k σ (Finsupp.single G 1) = Φ' (_root_.StringNet.mk k M' o' base'.1 X ψ))
    (Φc : _root_.StringNet.closedSpace k C M o base.1 →ₗ[k] NetSpace k C σ univ)
    (hc : inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ Φ =
      Φc ∘ₗ _root_.StringNet.toClosed k C M o base.1) :
    inclusion k σ (subset_univ _) ∘ₗ Φ' ∘ₗ
        _root_.StringNet.eraseVertexNet k hM base.2 base'.2 =
      inclusion k σ (subset_univ _) ∘ₗ Φ := by
  refine inclusion_comp_eraseVertexNet hM ho hb hE Φ hΦ Φ' hΦ' fun x hx => ?_
  have hp := _root_.StringNet.ker_eraseVertexNetOfCompatible_le_ker_plaquette k hM ho hb base'.2 hx
  rw [LinearMap.mem_ker] at hp ⊢
  have h0 : _root_.StringNet.toClosed k C M o base.1 x = 0 := by
    rw [← LinearMap.congr_fun
      (_root_.StringNet.toClosed_comp_plaquette k C M o base.1 base.2 (M.vert d)) x,
      LinearMap.comp_apply, hp, map_zero]
  rw [hc, LinearMap.comp_apply, h0, map_zero]

end Closed

end BordismPresentation.StringNets
