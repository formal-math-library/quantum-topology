/-
The group of a toral piece, the stabilisers of its planes, and change of model.
-/
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree
import Canon.Lemmas.TorusTheorem.Transport
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map

/-!
# The group of a toral piece and its planes

The fundamental group of a toral piece has no torsion, the planes over the boundary have free
abelian stabilisers of rank two, and a homeomorphism with a path between base points carries the
planes equivariantly.

## Main results

* `TorusTheorem.not_isOfFinOrder`
* `TorusTheorem.nonempty_stabilizer_equiv`
* `TorusTheorem.isPlaneSystem_of_homeomorph`
-/

open Set Function Topology Canon
open scoped Manifold Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace TorusTheorem

/-- A plane over the boundary of a toral piece has free abelian stabiliser of rank two. -/
theorem nonempty_stabilizer_equiv {X : Type} [TopologicalSpace X] (hX : IsToralPiece X) {x₀ : X}
    (w : Piece x₀ (manifoldBoundary 3 X)) :
    Nonempty (MulAction.stabilizer (FundamentalGroup X x₀) w ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨x, hx, q, rfl⟩ := w.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨e⟩ := hX.nonempty_mulEquiv ⟨x, hx⟩
  let ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X))
      ⟨x, hx⟩)
  have hψ : Injective ψ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp
      (hX.isPi1Injective ⟨x, hx⟩)
  have heq : MulAction.stabilizer (FundamentalGroup X x₀) (Piece.of hx (qmk γ)) = ψ.range :=
    Subgroup.ext fun g => MulAction.mem_stabilizer_iff.trans (Piece.smul_mk_eq_iff g hx γ)
  exact ⟨((MulEquiv.subgroupCongr heq).trans (MonoidHom.ofInjective hψ).symm).trans e⟩

/-- The fundamental group of a toral piece is infinite. -/
theorem infinite_fundamentalGroup {X : Type} [TopologicalSpace X] (hX : IsToralPiece X) (x₀ : X) :
    Infinite (FundamentalGroup X x₀) := by
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x, hx⟩ := hX.boundary_nonempty
  obtain ⟨e⟩ := nonempty_stabilizer_equiv hX
    (Piece.of hx (qmk (PathConnectedSpace.somePath x₀ x)))
  exact Infinite.of_injective (fun z : Multiplicative (ℤ × ℤ) => (e.symm z).1)
    (Subtype.val_injective.comp e.symm.injective)

/-- The fundamental group of a toral piece has no torsion. -/
theorem not_isOfFinOrder {X : Type} [TopologicalSpace X] (hX : IsToralPiece X) {x₀ : X}
    {g : FundamentalGroup X x₀} (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  intro hfin
  have := hX.compactSpace
  have := hX.connectedSpace
  have := infinite_fundamentalGroup hX x₀
  have hor := hX.isOrientableManifold
  have := hor.1.1
  have hπ : ∀ y : X, Subsingleton (π_ 2 X y) := fun y =>
    hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hor hX.boundary_nonempty y
  obtain ⟨C⟩ := hor.1.nonempty_collarPush
  obtain ⟨ψ, -, -, hψ⟩ := NormalSurfaces.TorusFamily.exists_pushIn C
    (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl
  have hinj : Injective (FundamentalGroup.map ψ x₀) :=
    (injective_iff_map_eq_one _).2 fun a ha => by
      have h := fundamentalGroup_map_eq_one_of_homotopic hψ (a := a) (by
        induction a using Path.Homotopic.Quotient.ind with | mk γ =>
        have h' := congrArg (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior 3 X, X)) (ψ x₀)) ha
        rw [map_one] at h'
        exact h')
      induction a using Path.Homotopic.Quotient.ind with | mk γ =>
      exact h
  obtain ⟨cs⟩ := NormalSurfaces.TorusFamily.nonempty_chartedSpace_manifoldInterior (P := X)
  let _ := cs
  have : ConnectedSpace (manifoldInterior 3 X) :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, (ψ x₀).2⟩, hor.1.isPreconnected_manifoldInterior⟩
  have : Infinite (FundamentalGroup (manifoldInterior 3 X) (ψ x₀)) := Infinite.of_injective _ hinj
  exact hg (hinj ((Geometrisation.eq_one_of_isOfFinOrder_of_piTwo
    (fun y => NormalSurfaces.TorusFamily.subsingleton_piTwo_manifoldInterior hπ C y)
    ((FundamentalGroup.map ψ x₀).isOfFinOrder hfin)).trans (map_one _).symm))

section Transport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A path between base points moves the pieces over a set equivariantly. -/
theorem exists_piece_equiv_of_path {x y : X} (q : Path x y) (W : Set X) :
    ∃ f : Piece x W ≃ Piece y W, ∀ g w,
      f (g • w) = FundamentalGroup.fundamentalGroupMulEquivOfPath q g • f w := by
  let L : ∀ {a b : X}, Path a b → Piece a W → Piece b W := fun {a b} r =>
    _root_.Quotient.map (fun z => ⟨z.1, (qmk r).symm.trans z.2⟩)
      fun z z' ⟨η, hη⟩ => ⟨η, by rw [hη, Path.Homotopic.Quotient.trans_assoc]⟩
  have hL : ∀ {a b : X} (r : Path a b) {z : X} (hz : z ∈ W) (p : Path.Homotopic.Quotient a z),
      L r (Piece.of hz p) = Piece.of hz ((qmk r).symm.trans p) := by
    intros
    rfl
  have hinv : ∀ {a b : X} (r : Path a b) (v : Piece a W), L r.symm (L r v) = v := fun r v => by
    obtain ⟨z, hz, p, rfl⟩ := v.exists_of
    rw [hL, hL, ← Path.Homotopic.Quotient.mk_symm r.symm, Path.symm_symm,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  refine ⟨⟨L q, L q.symm, hinv q, fun v => by simpa using hinv q.symm v⟩, fun g w => ?_⟩
  obtain ⟨z, hz, p, rfl⟩ := w.exists_of
  simp only [Equiv.coe_fn_mk]
  rw [Piece.smul_of, hL, hL, Piece.smul_of, ← map_inv]
  refine congrArg (Piece.of hz) ?_
  show _ = ((qmk q).symm.trans (g⁻¹.toPath.trans (qmk q))).trans ((qmk q).symm.trans p)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (qmk q) (qmk q).symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- A homeomorphism moves the pieces over the boundary equivariantly. -/
theorem exists_piece_equiv_of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (hAB : e '' A = B)
    (x₀ : X) : ∃ f : Piece x₀ A ≃ Piece (e x₀) B, ∀ g w,
      f (g • w) = FundamentalGroup.map (e : C(X, Y)) x₀ g • f w := by
  have hmaps : MapsTo e A B := hAB ▸ mapsTo_image e A
  have hback : MapsTo e.symm B A := by
    rintro _ hy
    obtain ⟨a, ha, rfl⟩ := hAB.superset hy
    rwa [e.symm_apply_apply]
  have hbij : Bijective (Piece.map (x₀ := x₀) (e : C(X, Y)) hmaps) := by
    refine ⟨fun v v' hvv => ?_, fun w => ?_⟩
    · obtain ⟨z, hz, p, rfl⟩ := v.exists_of
      obtain ⟨z', hz', p', rfl⟩ := v'.exists_of
      rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff] at hvv
      obtain ⟨η, hη, h⟩ := hvv
      refine Piece.of_eq_of_iff.2 ⟨(η.map e.symm.continuous).cast
        (e.symm_apply_apply z).symm (e.symm_apply_apply z').symm, fun t => hback (hη t), ?_⟩
      induction p using Path.Homotopic.Quotient.ind with | mk l =>
      induction p' using Path.Homotopic.Quotient.ind with | mk l' =>
      have h2 : Path.Homotopic (l'.map e.continuous) ((l.map e.continuous).trans η) :=
        Path.Homotopic.Quotient.eq.1 h
      rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
      convert (h2.map (e.symm : C(Y, X))).pathCast (e.symm_apply_apply x₀).symm
        (e.symm_apply_apply z').symm using 1
      · ext t
        simp
      · ext t
        simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
        split_ifs <;> simp
    · obtain ⟨y, hy, p, rfl⟩ := w.exists_of
      induction p using Path.Homotopic.Quotient.ind with | mk l =>
      refine ⟨Piece.of (hback hy) (qmk ((l.map e.symm.continuous).cast
        (e.symm_apply_apply x₀).symm rfl)), ?_⟩
      rw [Piece.map_of]
      refine Piece.of_eq_of_iff.2 ⟨(Path.refl y).cast (e.apply_symm_apply y) rfl, fun t => hy, ?_⟩
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans]
      refine Path.Homotopic.Quotient.eq.2 ?_
      convert (show l.Homotopic (l.trans (Path.refl y)) from
        ⟨(Path.Homotopy.transRefl l).symm⟩) using 1
      ext t
      simp only [Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply]
      split_ifs <;> simp
  refine ⟨Equiv.ofBijective _ hbij, fun g w => ?_⟩
  obtain ⟨z, hz, p, rfl⟩ := w.exists_of
  simp only [Equiv.ofBijective_apply]
  rw [Piece.smul_of, Piece.map_of, Piece.map_of, Piece.smul_of, quotient_map_trans, ← map_inv]
  rfl

/-- Plane systems over the boundary do not depend on the model and the base point. -/
theorem isPlaneSystem_of_homeomorph [PathConnectedSpace Y] (e : X ≃ₜ Y) (x₀ : X) (y₀ : Y)
    (h : IsPlaneSystem (FundamentalGroup Y y₀) (Piece y₀ (manifoldBoundary 3 Y))) :
    IsPlaneSystem (FundamentalGroup X x₀) (Piece x₀ (manifoldBoundary 3 X)) := by
  obtain ⟨f₁, h₁⟩ := exists_piece_equiv_of_path (PathConnectedSpace.somePath y₀ (e x₀))
    (manifoldBoundary 3 Y)
  obtain ⟨f₂, h₂⟩ := exists_piece_equiv_of_homeomorph e (image_manifoldBoundary e) x₀
  let φ₂ := MulEquiv.ofBijective _ (bijective_fundamentalGroup_map_homeomorph e x₀)
  refine (h.of_equiv _ f₁ h₁).of_equiv φ₂.symm f₂.symm fun g w => f₂.injective ?_
  rw [h₂, f₂.apply_symm_apply, f₂.apply_symm_apply]
  exact congrArg (· • w) (φ₂.apply_symm_apply g).symm

end Transport

end TorusTheorem

end
