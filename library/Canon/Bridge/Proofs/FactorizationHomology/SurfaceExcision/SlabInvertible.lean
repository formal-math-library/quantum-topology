/-
A symmetric monoidal functor with descent along discs inverts the inclusion of an open subset
in one that extends it by strips over interval-like subsets.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContractiblePlane
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.PieceInvertible
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.SlabCover
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Extensions of open subsets by strips

Let a symmetric monoidal functor `G` on surfaces have descent along discs and invert the
embeddings of the plane in contractible surfaces.  Then it inverts every embedding of one
contractible surface in another.  If an open subset `W` is covered by an open part `W'` and by
the image of `k : Y × ℝ → W` with `k ⁻¹' W' = Y × (-∞, 0)`, then its value at `W` is the colimit
of those at the slab subsets, and the trace of `W'` on a slab subset differs from it by
contractible strips only: so `G` inverts the inclusion of `W'` in `W`.

## Main results

* `FactorizationHomology.Mfld2Op.isInvertibleEdge_map_of_contractibleSpace`
* `FactorizationHomology.Bridge.isInvertibleEdge_map_of_slab`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat TopologicalSpace

noncomputable section

namespace FactorizationHomology

namespace Mfld2Op

open InfinityCat.OperadicNerve (edge exists_triangle_comp)

variable {s : Bool} {V : SSet.{u + 1}} [Quasicategory V] (G : (Mfld2Op.{u} s).1 ⟶ V)

/-- Two embeddings and their composite: when the first is inverted, the composite is inverted
exactly when the second is. -/
theorem isInvertibleEdge_map_comp_iff {A B C : Surface.{u} s} (g : A ⟶ B) (k : B ⟶ C)
    (hg : IsInvertibleEdge (Edge.mk' (G.app _ (edge (singleHom g))))) :
    IsInvertibleEdge (Edge.mk' (G.app _ (edge (singleHom (g ≫ k))))) ↔
      IsInvertibleEdge (Edge.mk' (G.app _ (edge (singleHom k)))) := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle_comp (singleHom g) (singleHom k)
  rw [singleHom_comp] at h₁
  have e₂ : V.δ 2 (G.app _ t) = G.app _ (edge (singleHom g)) :=
    (δ_naturality_apply G 2 t).symm.trans (congrArg _ h₂)
  have e₀ : V.δ 0 (G.app _ t) = G.app _ (edge (singleHom k)) :=
    (δ_naturality_apply G 0 t).symm.trans (congrArg _ h₀)
  have e₁ : V.δ 1 (G.app _ t) = G.app _ (edge (singleHom (g ≫ k))) :=
    (δ_naturality_apply G 1 t).symm.trans (congrArg _ h₁)
  simp only [isInvertibleEdge_iff_isEquivalenceEdge] at hg ⊢
  rw [← e₂] at hg
  rw [← e₁, ← e₀]
  exact (Canon.isEquivalenceEdge_triangle_left (G.app _ t) hg).symm

/-- A functor that inverts the embeddings of the plane in contractible surfaces inverts every
embedding of one contractible surface in another. -/
theorem isInvertibleEdge_map_of_contractibleSpace
    (hplane : ∀ U : Surface.{u} s, ContractibleSpace U → ∀ g : Surface.plane.{u} s ⟶ U,
      IsInvertibleEdge (Edge.mk' (G.app _ (edge (singleHom g)))))
    {A B : Surface.{u} s} [ContractibleSpace A] [ContractibleSpace B] (j : A ⟶ B) :
    IsInvertibleEdge (Edge.mk' (G.app _ (edge (singleHom j)))) := by
  obtain ⟨f, -⟩ := Surface.exists_hom_plane_range_eq_interior A
  exact (isInvertibleEdge_map_comp_iff G f j (hplane A inferInstance f)).1
    (hplane B inferInstance (f ≫ j))

omit [Quasicategory V] in
/-- A functor inverts identities. -/
theorem isInvertibleEdge_map_id (A : Surface.{u} s) :
    IsInvertibleEdge (Edge.mk' (G.app _ (edge (singleHom (𝟙 A))))) := by
  have h : Surface.IsIsotopyEquivalence (𝟙 A) :=
    ⟨𝟙 A, by rw [Category.comp_id], by rw [Category.comp_id]⟩
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk (edge (singleHom (𝟙 A)))
    (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _)).map G) rfl
    ((isInvertibleEdge_edge_singleHom h).map G)

end Mfld2Op

namespace Bridge

open Mfld2Op

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {G : (Mfld2Op.{u} s).1 ⟶ V}

variable [hq : IsSymmetricMonoidal q]

variable {M : Surface.{u} s} {P : Opens M → Prop} {pts : Set M} {Y : Type u} [TopologicalSpace Y]
  {W W' : Opens M} {k : Y × ℝ → M}

/-- The trace of `W'` on a slab subset is inverted: it differs from it by contractible strips. -/
theorem isInvertibleEdge_map_slabSubset (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (hplane : ∀ U : Surface.{u} s, ContractibleSpace U → ∀ g : Surface.plane.{u} s ⟶ U,
      IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge (singleHom g)))))
    (hk : Topology.IsOpenEmbedding k) (hW'k : k ⁻¹' (W' : Set M) = univ ×ˢ Iio 0) {O : Opens M}
    (hO : Topology.IsSlabSubset (W' : Set M) k O) :
    IsInvertibleEdge (Edge.mk' (G.app _
      (OperadicNerve.edge (singleHom (M.homOfLE (inf_le_left : O ⊓ W' ≤ O)))))) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨n, a, v, Z, ha, hZ, hZW', hd, hZd, hOe⟩ := hO
  let box : Fin n → Set ℝ → Set M := fun i S => k '' (a i ×ˢ S)
  have hbox : ∀ i (S : Set ℝ), IsOpen S → IsOpen (box i S) := fun i S hS =>
    hk.isOpenMap _ ((ha i).1.prod hS)
  let A : Fin (n + 1) → Opens M :=
    Fin.cons ⟨Z, hZ⟩ fun i => ⟨box i (Ioo (v i) 0), hbox i _ isOpen_Ioo⟩
  let B : Fin (n + 1) → Opens M :=
    Fin.cons ⟨Z, hZ⟩ fun i => ⟨box i (Ioi (v i)), hbox i _ isOpen_Ioi⟩
  have hAB : ∀ i, A i ≤ B i := Fin.cases le_rfl fun i => image_mono
    (prod_mono_right Ioo_subset_Ioi_self)
  have hBd : Pairwise fun i j => Disjoint (B i : Set M) (B j : Set M) := by
    intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact absurd rfl hij
    · exact hZd _
    · exact (hZd _).symm
    · exact hd fun h => hij (congrArg Fin.succ h)
  have hinterbox : ∀ i, box i (Ioo (v i) 0) = box i (Ioi (v i)) ∩ W' := fun i => by
    rw [← image_inter_preimage, hW'k, prod_inter_prod, inter_univ, Ioi_inter_Iio]
  have hBO : ∀ i, B i ≤ O := fun i => by
    refine fun x hx => hOe.ge ?_
    induction i using Fin.cases
    · exact Or.inl hx
    · exact Or.inr (mem_iUnion.2 ⟨_, hx⟩)
  have hAW : ∀ i, A i ≤ O ⊓ W' := fun i => le_inf ((hAB i).trans (hBO i)) <| by
    induction i using Fin.cases
    · exact hZW'
    · exact fun x hx => ((hinterbox _).le hx).2
  refine isInvertibleEdge_map_of_isDisjointUnion hG
    (Surface.isDisjointUnion_homOfLE M A (O ⊓ W') hAW
      (fun i j hij => (hBd hij).mono (hAB i) (hAB j)) fun x hx => ?_)
    (Surface.isDisjointUnion_homOfLE M B O hBO hBd fun x hx => ?_)
    (fun i => M.homOfLE (hAB i)) _
    (fun i => (M.homOfLE_comp _ _).trans (M.homOfLE_comp _ _).symm) fun i => ?_
  · rcases hOe.le hx.1 with h | h
    · exact mem_iUnion.2 ⟨0, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i.succ, (hinterbox i).ge ⟨hi, hx.2⟩⟩
  · rcases hOe.le hx with h | h
    · exact mem_iUnion.2 ⟨0, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i.succ, hi⟩
  · induction i using Fin.cases with
    | zero =>
      refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_
        (isInvertibleEdge_map_id G (M.restrict ⟨Z, hZ⟩))
      rw [← M.homOfLE_refl]
      rfl
    | succ i =>
      have hc : ∀ S : Set ℝ, S.Nonempty → S.OrdConnected → ContractibleSpace ↥(box i S) :=
        fun S hne hS => by
          have := (ha i).2.1.contractibleSpace
          have := (hS.convex (𝕜 := ℝ)).contractibleSpace hne
          exact ((hk.isEmbedding.homeomorphImage _).symm.trans
            (Homeomorph.Set.prod (a i) S)).contractibleSpace
      have : ContractibleSpace (M.restrict (A i.succ)) :=
        hc _ (nonempty_Ioo.2 (ha i).2.2) ordConnected_Ioo
      have : ContractibleSpace (M.restrict (B i.succ)) := hc _ nonempty_Ioi ordConnected_Ioi
      exact isInvertibleEdge_map_of_contractibleSpace G hplane _

/-- **Extension by strips.** A symmetric monoidal functor with descent along discs that inverts
the embeddings of the plane in contractible surfaces inverts the inclusion of `W'` in `W` when
`W` is `W'` together with strips over interval-like subsets. -/
theorem isInvertibleEdge_map_of_slab (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (hdesc : HasDiscDescent (underlyingMap G hG.1) M P pts)
    (hplane : ∀ U : Surface.{u} s, ContractibleSpace U → ∀ g : Surface.plane.{u} s ⟶ U,
      IsInvertibleEdge (Edge.mk' (G.app _ (OperadicNerve.edge (singleHom g)))))
    [T2Space Y] [RegularSpace Y] (hk : Topology.IsOpenEmbedding k) (hle : W' ≤ W)
    (hkW : range k ⊆ W) (hcover : (W : Set M) ⊆ W' ∪ range k)
    (hW'k : k ⁻¹' (W' : Set M) = univ ×ˢ Iio 0)
    (hclosed : ∀ K : Set Y, IsClosed K → ∀ v : ℝ, v < 0 →
      ∃ C : Set M, IsClosed C ∧ C ∩ W = k '' (K ×ˢ Ici v))
    (hY : ∀ (y : Y) (U : Set Y), IsOpen U → y ∈ U →
      ∃ a : Set Y, IsOpen a ∧ y ∈ a ∧ a ⊆ U ∧ Topology.IsIntervalLike a) :
    IsInvertibleEdge (Edge.mk' (G.app _
      (OperadicNerve.edge (singleHom (M.homOfLE hle))))) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  let T := ULift.{u + 1} {O : Set M // Topology.IsSlabSubset (W' : Set M) k O ∧ O ⊆ W}
  let Wt : T → Opens M := fun t => ⟨t.down.1, t.down.2.1.isOpen hk⟩
  refine (isEquivalenceEdge_opensValues_iff hG.1 M hle).1
    (hdesc.isEquivalenceEdge_of_cover (T := T) Wt (fun f _ hx => (leOfHom f) hx) _
      (fun t => WithTop.coe_le_coe.2 t.down.2.2) (fun S hS _ hmem => ?_) (fun U _ hU => ?_) W'
      _ fun t => ?_)
  · obtain ⟨O, hO, hSO, hOW⟩ := Topology.exists_isSlabSubset hk hkW hcover W'.2 hle hW'k hclosed
      hY hS fun x hx => hmem x hx W rfl
    exact ⟨⟨O, hO, hOW⟩, hSO⟩
  · obtain ⟨t₀, ht₀⟩ := hU
    have : Quiver.IsThin (ObjectProperty.FullSubcategory fun t : T => U ≤ Wt t) := fun _ _ =>
      ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
    refine isWeakEquivalence_terminalFrom_nerve_of_choice
      (fun t => ⟨⟨⟨t.obj.down.1 ∩ t₀.down.1, t.obj.down.2.1.inter hk t₀.down.2.1,
        inter_subset_left.trans t.obj.down.2.2⟩⟩, fun x hx => ⟨t.property hx, ht₀ hx⟩⟩)
      ⟨t₀, ht₀⟩ (fun t => ?_) (fun t => ?_) fun {t t'} f => ?_
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx => hx.1)⟩
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx => hx.2)⟩
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx => ⟨(leOfHom f.hom) hx.1, hx.2⟩)⟩
  · exact (isEquivalenceEdge_opensValues_iff hG.1 M inf_le_left).2
      (isInvertibleEdge_map_slabSubset hG hplane hk hW'k (O := Wt t) t.down.2.1)

end Bridge

end FactorizationHomology

end
