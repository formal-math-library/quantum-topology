/-
Invertibility in a fibre of a symmetric monoidal infinity-category is checked on the factors.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Products
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.Quasicategory.NerveArrows
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Invertible edges in the fibres of a symmetric monoidal infinity-category

An edge of the fibre over the pointed set with `n` points is invertible as soon as, for each of
the `n` projections to one point, its composite with a coCartesian edge over the projection is
coCartesian: then its image under each associated functor is coCartesian over a degenerate
edge, hence invertible, and the product of the associated functors is an equivalence.

## Main results

* `InfinityCat.IsCoCartesianEdge.exists_triangle_of_other_edge`
* `InfinityCat.IsAssociatedFunctor.isInvertibleEdge_map_of_triangle`
* `InfinityCat.isInvertibleEdge_of_forall_rho`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Triangles

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {q : X ⟶ nerve D}

/-- All composites of two edges are coCartesian as soon as one is. -/
theorem IsCoCartesianEdge.of_same_legs (hq : InnerFibration q) {t t' : X _⦋2⦌}
    (h₂ : X.δ 2 t = X.δ 2 t') (h₀ : X.δ 0 t = X.δ 0 t')
    (ht : IsCoCartesianEdge q (X.δ 1 t)) : IsCoCartesianEdge q (X.δ 1 t') := by
  have := hq
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨x, y, z, a, b, c, h, rfl⟩ := Edge.CompStruct.exists_of_simplex t
  let c' : Edge x z := Edge.mk (X.δ 1 t')
    (by rw [← a.src_eq, ← h.d₂, h₂]
        exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t').symm)
    (by rw [← b.tgt_eq, ← h.d₀, h₀]
        exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) t').symm)
  let h' : Edge.CompStruct a b c' := Edge.CompStruct.mk t' (h₂.symm.trans h.d₂)
    (h₀.symm.trans h.d₀) rfl
  have hc : Truncated.HomotopyCategory₂.homMk c.toTruncated =
      Truncated.HomotopyCategory₂.homMk c'.toTruncated :=
    h.toTruncated.homotopyCategory₂_fac.symm.trans h'.toTruncated.homotopyCategory₂_fac
  let k : Edge.CompStruct c (Edge.id z) c' := .ofTruncated (.ofHomotopyCategory₂Fac
    ((Category.comp_id _).trans hc))
  have := IsCoCartesianEdge.comp_triangle hq k.simplex
    (by rw [k.d₂, ← h.d₁]; exact ht)
    (by rw [k.d₀, Edge.id_edge]; exact isCoCartesianEdge_σ_zero hq z)
  rw [k.d₁] at this
  exact this

/-- If a composite of an edge with a coCartesian edge is coCartesian, so is one with every
other coCartesian edge with the same source over the same edge of the base. -/
theorem IsCoCartesianEdge.exists_triangle_of_other_edge (hq : InnerFibration q) {t : X _⦋2⦌}
    (hr : IsCoCartesianEdge q (X.δ 0 t)) (ht : IsCoCartesianEdge q (X.δ 1 t)) {r : X _⦋1⦌}
    (hr' : IsCoCartesianEdge q r) (hs : X.δ 1 r = X.δ 1 (X.δ 0 t))
    (hb : q.app _ r = q.app _ (X.δ 0 t)) :
    ∃ u : X _⦋2⦌, X.δ 2 u = X.δ 2 t ∧ X.δ 0 u = r ∧ IsCoCartesianEdge q (X.δ 1 u) := by
  have := hq
  have : Quasicategory X := quasicategory_of_innerFibration q
  obtain ⟨s, hs₂, hs₁, -⟩ := hr.exists_two_simplex r hs
    ((nerve D).σ 1 (q.app _ (X.δ 0 t))) (δ_comp_σ_succ_apply 1 _)
    ((δ_comp_σ_self_apply 1 _).trans hb.symm)
  have hv : IsCoCartesianEdge q (X.δ 0 s) :=
    IsCoCartesianEdge.of_triangle hq s (hs₂.symm ▸ hr) (hs₁.symm ▸ hr')
  obtain ⟨x, y, z, a, b, c, h, rfl⟩ := Edge.CompStruct.exists_of_simplex t
  let b' : Edge y (X.δ 0 r) := Edge.mk r
    (hs.trans ((congrArg (X.δ 1) h.d₀).trans b.src_eq)) rfl
  let v : Edge z (X.δ 0 r) := Edge.mk (X.δ 0 s)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) s).symm.trans
      ((congrArg (X.δ 0) (hs₂.trans h.d₀)).trans b.tgt_eq))
    (by rw [← hs₁]; exact δ_comp_δ_self_apply (i := (0 : Fin 2)) s)
  let hsv : Edge.CompStruct b v b' := Edge.CompStruct.mk s (hs₂.trans h.d₀) rfl hs₁
  obtain ⟨g₀, hg⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (Truncated.HomotopyCategory₂.homMk c.toTruncated ≫
      Truncated.HomotopyCategory₂.homMk v.toTruncated)
  let g : Edge x (X.δ 0 r) := .ofTruncated g₀
  let k : Edge.CompStruct c v g := .ofTruncated (.ofHomotopyCategory₂Fac hg.symm)
  let w : Edge.CompStruct a b' g := .ofTruncated (.ofHomotopyCategory₂Fac (by
    rw [← hsv.toTruncated.homotopyCategory₂_fac, ← Category.assoc,
      h.toTruncated.homotopyCategory₂_fac]
    exact hg.symm))
  refine ⟨w.simplex, w.d₂.trans h.d₂.symm, w.d₀, ?_⟩
  have := IsCoCartesianEdge.comp_triangle hq k.simplex
    (by rw [k.d₂, ← h.d₁]; exact ht) (by rw [k.d₀]; exact hv)
  rw [k.d₁] at this
  rw [w.d₁]
  exact this

end Triangles

section Transformations

variable {K X : SSet.{u}}

/-- A map from a product with `Δ[1]` sends each edge of the factor to two triangles with a
common long edge: the composite of the edge with a component, and the reverse. -/
theorem exists_triangles_of_edge (h : K ⊗ Δ[1] ⟶ X) (e : K _⦋1⦌) :
    ∃ T T' : X _⦋2⦌, X.δ 2 T = (ι₀ ≫ h).app _ e ∧
      X.δ 0 T = yonedaEquiv (lift (const (K.δ 0 e)) (𝟙 Δ[1]) ≫ h) ∧
      X.δ 2 T' = yonedaEquiv (lift (const (K.δ 1 e)) (𝟙 Δ[1]) ≫ h) ∧
      X.δ 0 T' = (ι₁ ≫ h).app _ e ∧ X.δ 1 T = X.δ 1 T' := by
  let id₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let v (c : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm c
  let P := (K ⊗ Δ[1] : SSet.{u})
  have hv₁ : (Δ[1] : SSet.{u}).δ 1 id₁ = v 0 :=
    stdSimplex.obj₀Equiv.injective (by simp [id₁, v]; rfl)
  have hv₀ : (Δ[1] : SSet.{u}).δ 0 id₁ = v 1 :=
    stdSimplex.obj₀Equiv.injective (by simp [id₁, v]; rfl)
  have hι : ∀ c : Fin 2, ((e, (Δ[1] : SSet.{u}).σ 0 (v c)) : P _⦋1⦌) =
      (e, (SSet.const (v c) : K ⟶ Δ[1]).app _ e) := fun c =>
    Prod.ext rfl (const_app_one_eq_σ (v c) e).symm
  let T : P _⦋2⦌ := (K.σ 1 e, (Δ[1] : SSet.{u}).σ 0 id₁)
  let T' : P _⦋2⦌ := (K.σ 0 e, (Δ[1] : SSet.{u}).σ 1 id₁)
  refine ⟨h.app _ T, h.app _ T', ?_, ?_, ?_, ?_, ?_⟩
  · refine (δ_naturality_apply h 2 T).symm.trans (congrArg (h.app _) ?_)
    refine Eq.trans (b := ((e, (Δ[1] : SSet.{u}).σ 0 (v 0)) : P _⦋1⦌))
      (Prod.ext (δ_comp_σ_succ_apply (S := K) (1 : Fin 2) e) ?_) (hι 0)
    exact (δ_comp_σ_of_gt_apply (S := (Δ[1] : SSet.{u})) (i := (1 : Fin 2)) (j := (0 : Fin 1))
      (by decide) id₁).trans (congrArg _ hv₁)
  · rw [component_eq_app_σ]
    refine (δ_naturality_apply h 0 T).symm.trans (congrArg (h.app _) ?_)
    exact Prod.ext (δ_comp_σ_of_le_apply (S := K) (i := (0 : Fin 2)) (j := (0 : Fin 1))
      le_rfl e) (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁)
  · rw [component_eq_app_σ]
    refine (δ_naturality_apply h 2 T').symm.trans (congrArg (h.app _) ?_)
    exact Prod.ext (δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1))
      (by decide) e) (δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁)
  · refine (δ_naturality_apply h 0 T').symm.trans (congrArg (h.app _) ?_)
    refine Eq.trans (b := ((e, (Δ[1] : SSet.{u}).σ 0 (v 1)) : P _⦋1⦌))
      (Prod.ext (δ_comp_σ_self_apply (S := K) (0 : Fin 2) e) ?_) (hι 1)
    exact (δ_comp_σ_of_le_apply (S := (Δ[1] : SSet.{u})) (i := (0 : Fin 2)) (j := (0 : Fin 1))
      le_rfl id₁).trans (congrArg _ hv₀)
  · refine (δ_naturality_apply h 1 T).symm.trans
      (Eq.trans (congrArg (h.app _) ?_) (δ_naturality_apply h 1 T'))
    exact Prod.ext ((δ_comp_σ_self_apply (S := K) (1 : Fin 2) e).trans
        (δ_comp_σ_succ_apply (S := K) (0 : Fin 2) e).symm)
      ((δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u})) (0 : Fin 2) id₁).trans
        (δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u})) (1 : Fin 2) id₁).symm)

end Transformations

/-- An associated functor sends an edge of the fibre to an invertible edge as soon as some
composite of this edge with a coCartesian edge over the edge of the base is coCartesian. -/
theorem IsAssociatedFunctor.isInvertibleEdge_map_of_triangle {D : Type u} [Category.{0} D]
    {X : SSet.{u}} {q : X ⟶ nerve D} (hq : IsCoCartesianFibration q) {a b : (nerve D) _⦋0⦌}
    {f : Edge a b} {F : (fibre q a : SSet.{u}) ⟶ (fibre q b : SSet.{u})}
    (hF : IsAssociatedFunctor q f F) {x y : (fibre q a : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (t : X _⦋2⦌) (ht₂ : X.δ 2 t = e.edge.1) (hr : IsCoCartesianEdge q (X.δ 0 t))
    (htr : q.app _ (X.δ 0 t) = f.edge) (ht : IsCoCartesianEdge q (X.δ 1 t)) :
    IsInvertibleEdge (e.map F) := by
  obtain ⟨h, ⟨hhq, hhc⟩, hh₀, hh₁⟩ := hF
  obtain ⟨T, T', hT₂, hT₀, hT'₂, hT'₀, hTT'⟩ := exists_triangles_of_edge h e.edge
  rw [hh₀] at hT₂
  rw [hh₁] at hT'₀
  have hy : X.δ 1 (X.δ 0 T) = X.δ 1 (X.δ 0 t) := by
    refine ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) T).symm.trans ?_).trans
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t)
    exact congrArg (X.δ 0) (hT₂.trans ht₂.symm)
  have hbase : q.app _ (X.δ 0 T) = f.edge := by
    rw [hT₀, ← SSet.yonedaEquiv_comp, Category.assoc, hhq, ← Category.assoc, lift_snd,
      Category.id_comp, Equiv.apply_symm_apply]
  obtain ⟨v, hv₂, hv₀, hv⟩ := hr.exists_triangle_of_other_edge hq.1 ht (hT₀ ▸ hhc _) hy
    (hbase.trans htr.symm)
  have hd : IsCoCartesianEdge q (X.δ 1 T) :=
    IsCoCartesianEdge.of_same_legs hq.1 (hv₂.trans (ht₂.trans hT₂.symm)) hv₀ hv
  have hFe : IsCoCartesianEdge q (e.map F).edge.1 := by
    have := IsCoCartesianEdge.of_triangle hq.1 T' (hT'₂.symm ▸ hhc _) (hTT' ▸ hd)
    rw [hT'₀] at this
    exact this
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (e.map F).edge) rfl
    (hq.isInvertibleEdge_fibre _ hFe)

/-- In a symmetric monoidal infinity-category an edge of the fibre over `n` points is invertible
as soon as, for every projection to one point, a composite of the edge with a coCartesian edge
over the projection is coCartesian. -/
theorem isInvertibleEdge_of_forall_rho {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [hq : IsSymmetricMonoidal q] {n : ℕ} {x y : (fibre q (NFin.pt n) : SSet.{u}) _⦋0⦌}
    (e : Edge x y)
    (h : ∀ i : Fin n, ∃ t : V _⦋2⦌, V.δ 2 t = e.edge.1 ∧ IsCoCartesianEdge q (V.δ 0 t) ∧
      q.app _ (V.δ 0 t) = (NFin.rho n i).edge ∧ IsCoCartesianEdge q (V.δ 1 t)) :
    IsInvertibleEdge e := by
  obtain ⟨F, hF, hequiv⟩ := hq.segal n
  refine hequiv.isInvertibleEdge_of_map e (isInvertibleEdge_pi _ fun i => ?_)
  obtain ⟨t, h₂, hr, hb, hd⟩ := h i
  refine isInvertibleEdge_of_edge_eq (f := e.map (F i)) ?_
    ((hF i).isInvertibleEdge_map_of_triangle hq.isCoCartesianFibration e t h₂ hr hb hd)
  exact (congrArg (fun φ => φ.app _ e.edge) (Pi.lift_π F i)).symm

end InfinityCat
