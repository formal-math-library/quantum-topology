/-
Atoroidality from the stabilisers of the boundary planes.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.TorusTheorem.TorusHomotopy
import Canon.Manifold3.Atoroidal
import Canon.Manifold3.TorusDecomposition.Proofs.Slope

/-!
# Atoroidality from the stabilisers of the boundary planes

If every free abelian subgroup of rank two of the fundamental group of a toral piece fixes a piece
over the boundary, a torus injective on fundamental groups has both axes homotopic, along one
path, to loops of a boundary torus.  These loops are the axes of a map into that torus, which is
homotopic to the given one as the piece has trivial second homotopy.

## Main results

* `TorusTheorem.exists_homotopic_into_boundary`
* `TorusTheorem.isAtoroidal_of_forall_stabilizer`
-/

open Set Function Canon NormalSurfaces.TorusUniqueness
open Path.Homotopic.Quotient renaming mk → qmk
open scoped unitInterval

noncomputable section

namespace TorusTheorem

variable {X : Type} [TopologicalSpace X]

/-- In a space with trivial second homotopy, a map of the torus whose axes correspond along a
path to loops in a boundary torus is homotopic to a map into the boundary. -/
theorem exists_homotopic_into_boundary
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x)) {B : Set X} {b : X}
    (e : connectedComponentIn B b ≃ₜ Circle × Circle) {f : C(Circle × Circle, X)}
    (η : Path (f (1, 1)) b) (la lb : Path b b) (hla : ∀ t, la t ∈ B) (hlb : ∀ t, lb t ∈ B)
    (ha : ((Circle.firstAxis.map f.continuous).trans η).Homotopic (η.trans la))
    (hb : ((Circle.secondAxis.map f.continuous).trans η).Homotopic (η.trans lb)) :
    ∃ g : C(Circle × Circle, X), f.Homotopic g ∧ ∀ z, g z ∈ B := by
  have hbB : b ∈ B := la.source ▸ hla 0
  have hmem : ∀ (l : Path b b), (∀ t, l t ∈ B) → ∀ t, l t ∈ connectedComponentIn B b :=
    fun l hl t => (isPreconnected_range l.continuous).subset_connectedComponentIn ⟨0, l.source⟩
      (range_subset_iff.2 hl) ⟨t, rfl⟩
  let b' : connectedComponentIn B b := ⟨b, mem_connectedComponentIn hbB⟩
  let ψ : connectedComponentIn B b ≃ₜ Circle × Circle :=
    e.trans (Homeomorph.mulRight (e b')⁻¹)
  have hψ : ψ b' = 1 := mul_inv_cancel (e b')
  let lift : ∀ (l : Path b b), (∀ t, l t ∈ B) → Path (1 : Circle × Circle) 1 := fun l hl =>
    { toFun := fun t => ψ ⟨l t, hmem l hl t⟩
      continuous_toFun := ψ.continuous.comp (l.continuous.subtype_mk _)
      source' := by simpa [l.source] using hψ
      target' := by simpa [l.target] using hψ }
  obtain ⟨g, hg1, hga, hgb⟩ := ContinuousMap.exists_torus_of_loops (lift la hla) (lift lb hlb)
  let G : C(Circle × Circle, X) := ⟨fun z => (ψ.symm (g z) : X), by fun_prop⟩
  have hG1 : G (1, 1) = b := by
    show (ψ.symm (g (1, 1)) : X) = b
    rw [hg1, ← hψ, ψ.symm_apply_apply]
  have hGa : ∀ t, G (Circle.firstAxis t) = la t := fun t => by
    show (ψ.symm (g (Circle.firstAxis t)) : X) = la t
    rw [hga]
    exact congrArg Subtype.val (ψ.symm_apply_apply _)
  have hGb : ∀ t, G (Circle.secondAxis t) = lb t := fun t => by
    show (ψ.symm (g (Circle.secondAxis t)) : X) = lb t
    rw [hgb]
    exact congrArg Subtype.val (ψ.symm_apply_apply _)
  suffices key : ∀ G : C(Circle × Circle, X), G (1, 1) = b →
      (∀ t, G (Circle.firstAxis t) = la t) → (∀ t, G (Circle.secondAxis t) = lb t) →
      f.Homotopic G from
    ⟨G, key G hG1 hGa hGb, fun z => connectedComponentIn_subset _ _ (ψ.symm (g z)).2⟩
  intro G hG hGa hGb
  clear * - hπ η la lb ha hb hG hGa hGb
  subst hG
  refine ContinuousMap.homotopic_of_torus hπ η ?_ ?_
  · rwa [show Circle.firstAxis.map G.continuous = la from Path.ext (funext hGa)]
  · rwa [show Circle.secondAxis.map G.continuous = lb from Path.ext (funext hGb)]

/-- A class that fixes a piece over `W`, transported from another base point, is that of a loop
of `W` along one path. -/
theorem exists_loop_of_smul_eq {x₀ y x : X} {W : Set X} (hx : x ∈ W) (δ : Path x₀ y)
    (γ : Path x₀ x) (p : Path y y)
    (h : (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm
      (FundamentalGroup.fromPath (qmk p)) • Piece.of hx (qmk γ) = Piece.of hx (qmk γ)) :
    ∃ l : Path x x, (∀ t, l t ∈ W) ∧
      (p.trans (δ.symm.trans γ)).Homotopic ((δ.symm.trans γ).trans l) := by
  rw [Piece.smul_mk_eq_iff] at h
  obtain ⟨l, hl⟩ := h
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  refine ⟨l.map continuous_subtype_val, fun t => (l t).2, Path.Homotopic.Quotient.exact ?_⟩
  have hl' : (qmk γ).trans ((qmk (l.map continuous_subtype_val)).trans (qmk γ).symm) =
      (qmk δ).trans ((qmk p).trans (qmk δ).symm) := hl
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have := congrArg (fun c => (qmk δ).symm.trans (c.trans (qmk γ))) hl'
  simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (qmk δ).symm
    (qmk δ)] using this.symm

/-- A toral piece is atoroidal when each free abelian subgroup of rank two of its fundamental
group fixes a piece over the boundary. -/
theorem isAtoroidal_of_forall_stabilizer (hX : IsToralPiece X) (x₀ : X)
    (h : ∀ A : Subgroup (FundamentalGroup X x₀), Nonempty (A ≃* Multiplicative (ℤ × ℤ)) →
      ∃ w : Piece x₀ (manifoldBoundary 3 X), ∀ a ∈ A, a • w = w) :
    Manifold3.IsAtoroidal X := by
  intro f hf
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hbd : TopManifold.boundary 3 X = manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  let δ : Path x₀ (f (1, 1)) := PathConnectedSpace.somePath _ _
  let φ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom.comp
    (FundamentalGroup.map f (1, 1))
  have hφ : Injective φ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm.injective.comp (hf (1, 1))
  obtain ⟨e⟩ := nonempty_mulEquiv_torus ((1 : Circle), (1 : Circle))
  obtain ⟨w, hw⟩ := h φ.range ⟨(MonoidHom.ofInjective hφ).symm.trans e⟩
  obtain ⟨x, hx, c, rfl⟩ := w.exists_of
  induction c using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨la, hla, ha⟩ := exists_loop_of_smul_eq hx δ γ (Circle.firstAxis.map f.continuous)
    (hw _ ⟨FundamentalGroup.fromPath (qmk Circle.firstAxis), rfl⟩)
  obtain ⟨lb, hlb, hb⟩ := exists_loop_of_smul_eq hx δ γ (Circle.secondAxis.map f.continuous)
    (hw _ ⟨FundamentalGroup.fromPath (qmk Circle.secondAxis), rfl⟩)
  obtain ⟨t⟩ := hX.nonempty_torus x hx
  obtain ⟨g, hg, hgB⟩ := exists_homotopic_into_boundary
    (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
      hX.boundary_nonempty) t (δ.symm.trans γ) la lb hla hlb ha hb
  exact ⟨g, hg, fun z => hbd ▸ hgB z⟩

end TorusTheorem

end
