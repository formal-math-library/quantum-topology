/-
Truncation of a Kan complex from the truncation of its spaces of loops.
-/
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.HigherCat.PostnikovTower
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Truncated loops give a truncated space

A Kan complex whose spaces of loops at one vertex of each path component are `j`-truncated is
`(j + 1)`-truncated.

* `FusionFieldTheory.Core.exists_boundary_lift`: a Kan fibration solves the lifting problems
  against the boundary of a simplex as soon as the fibres over one vertex of each path component
  fill these boundaries.
* `FusionFieldTheory.Core.isTruncatedSpace_succ_of_loops`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory.Core

open HigherCat

variable {E B K : SSet.{u}}

/-- The end `i` of the cylinder followed by a projection to the second factor is constant. -/
theorem cylinderEnd_snd {D : SSet.{u}} (i : Fin 2) (q : Δ[1] ⟶ B) :
    lift (𝟙 D) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ snd _ _ ≫ q =
      SSet.stdSimplex.isTerminalObj₀.from D ≫ intervalVertex i ≫ q := by
  simp [intervalVertex, SSet.comp_const, SSet.const_comp]

/-- A Kan fibration solves a lifting problem against the boundary of a simplex when, for some
vertex in the path component of the image of the first vertex, every map of the boundary to the
fibre over that vertex extends to the simplex inside the fibre. -/
theorem exists_boundary_lift [SSet.KanComplex B] {p : E ⟶ B} [Fibration p] {m : ℕ}
    (a : (∂Δ[m] : SSet.{u}) ⟶ E) (σ : Δ[m] ⟶ B) (w : a ≫ p = ∂Δ[m].ι ≫ σ)
    {b : B _⦋0⦌}
    (hb : SSet.π₀.mk b =
      SSet.π₀.mk (σ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (hfill : ∀ a' : (∂Δ[m] : SSet.{u}) ⟶ E, a' ≫ p = SSet.const b →
      ∃ l : Δ[m] ⟶ E, ∂Δ[m].ι ≫ l = a' ∧ l ≫ p = SSet.const b) :
    ∃ d : Δ[m] ⟶ E, ∂Δ[m].ι ≫ d = a ∧ d ≫ p = σ := by
  obtain ⟨C, hC₀, hC₁⟩ := exists_simplex_deformation.{u} m
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hb
  let q : Δ[m] ⊗ Δ[1] ⟶ B := snd _ _ ≫ SSet.yonedaEquiv.symm γ.edge
  have hq₀ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ q =
      SSet.const b := by
    rw [cylinderEnd_snd, intervalVertex_zero_comp_edge, SSet.comp_const]
  have hq₁ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ q =
      SSet.const (σ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    rw [cylinderEnd_snd, intervalVertex_one_comp_edge, SSet.comp_const]
  obtain ⟨H, hH, hH₁⟩ := exists_lift_homotopy p 1 a (∂Δ[m].ι ▷ Δ[1] ≫ C ≫ σ)
    (by rw [w, ← Category.assoc (lift _ _) (_ ▷ _), comp_lift_id_const_whiskerRight,
      Category.assoc, reassoc_of% hC₁])
  let a₀ := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H
  have ha₀ : a₀ ≫ p = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
      ∂Δ[m].ι ▷ Δ[1] ≫ q := by
    rw [Category.assoc, hH, ← Category.assoc (lift _ _) (_ ▷ _),
      comp_lift_id_const_whiskerRight, Category.assoc, reassoc_of% hC₀, SSet.const_comp,
      SSet.comp_const, ← Category.assoc (lift _ _) (_ ▷ _),
      comp_lift_id_const_whiskerRight, Category.assoc, hq₁, SSet.comp_const]
  obtain ⟨H', hH', hH'₁⟩ := exists_lift_homotopy p 1 a₀ (∂Δ[m].ι ▷ Δ[1] ≫ q) ha₀
  obtain ⟨l, hl, hlp⟩ := hfill
    (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H') (by
      rw [Category.assoc, hH', ← Category.assoc (lift _ _) (_ ▷ _),
        comp_lift_id_const_whiskerRight, Category.assoc, hq₀, SSet.comp_const])
  obtain ⟨G', hG', hG'₀, hG'S⟩ := exists_lift_cylinder (p := p) ∂Δ[m] 0 l H' q hl
    (hlp.trans hq₀.symm) hH'
  let l₁ := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ G'
  have hl₁ : ∂Δ[m].ι ≫ l₁ = a₀ := by
    rw [← Category.assoc, ← comp_lift_id_const_whiskerRight, Category.assoc, hG'S, hH'₁]
  obtain ⟨G, hG, -, hGS⟩ := exists_lift_cylinder (p := p) ∂Δ[m] 0 l₁ H (C ≫ σ) hl₁
    (by rw [Category.assoc, hG', hq₁, reassoc_of% hC₀, SSet.const_comp]) hH
  refine ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G, ?_, ?_⟩
  · rw [← Category.assoc, ← comp_lift_id_const_whiskerRight, Category.assoc, hGS, hH₁]
  · rw [Category.assoc, hG, reassoc_of% hC₁]

/-- A simplex of the boundary of a simplex lies in the face opposite a vertex or in the horn at
that vertex, and the two meet in the boundary of the face. -/
theorem boundary_bicartSq {m : ℕ} (i : Fin (m + 2)) :
    SSet.Subcomplex.BicartSq.{u} (Λ[m + 1, i] ⊓ SSet.stdSimplex.face {i}ᶜ) Λ[m + 1, i]
      (SSet.stdSimplex.face {i}ᶜ) ∂Δ[m + 1] where
  inf_eq := rfl
  sup_eq := by
    refine le_antisymm (sup_le ?_ (SSet.face_singleton_compl_le_boundary i)) ?_
    · rw [SSet.horn_eq_iSup, iSup_le_iff]
      exact fun j => SSet.face_singleton_compl_le_boundary _
    · rw [SSet.boundary_eq_iSup, iSup_le_iff]
      intro j
      by_cases hj : j = i
      · exact hj ▸ le_sup_right
      · exact le_trans (SSet.face_le_horn j i hj) le_sup_left

/-- A simplex of the face opposite a vertex that lies in the horn at that vertex lies in the
boundary of the face. -/
theorem mem_boundary_of_δ_mem_horn {m : ℕ} (i : Fin (m + 2)) {l : SimplexCategoryᵒᵖ}
    (s : (Δ[m] : SSet.{u}).obj l)
    (h : (SSet.stdSimplex.δ i).app l s ∈ Λ[m + 1, i].obj l) : s ∈ ∂Δ[m].obj l := by
  obtain ⟨⟨d⟩⟩ := l
  obtain ⟨j, hj, hjs⟩ := (SSet.mem_horn_iff_notMem_range _ _).1 h
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
  refine (SSet.mem_boundary_iff_notMem_range _).2 ⟨j', ?_⟩
  rintro ⟨t, ht⟩
  exact hjs ⟨t, by rw [← ht]; rfl⟩

/-- A map on the boundary of a simplex into a Kan complex `K` extends as soon as, for some Kan
fibration with target `K` whose source fills that boundary, some vertex over the component of
the first vertex exists and the fibres over that component fill the boundaries one dimension
below. -/
theorem exists_extension_of_fibration [SSet.KanComplex K] {p : E ⟶ K} [Fibration p] {m : ℕ}
    (f : (∂Δ[m + 1] : SSet.{u}) ⟶ K)
    (hE : ∀ a : (∂Δ[m + 1] : SSet.{u}) ⟶ E, ∃ g, ∂Δ[m + 1].ι ≫ g = a) {b : K _⦋0⦌}
    (hb : ∀ v, SSet.π₀.mk b = SSet.π₀.mk (f.app (op ⦋0⦌) v)) (e₀ : E _⦋0⦌)
    (he₀ : p.app _ e₀ = b)
    (hfill : ∀ a' : (∂Δ[m] : SSet.{u}) ⟶ E, a' ≫ p = SSet.const b →
      ∃ l : Δ[m] ⟶ E, ∂Δ[m].ι ≫ l = a' ∧ l ≫ p = SSet.const b) :
    ∃ g : Δ[m + 1] ⟶ K, ∂Δ[m + 1].ι ≫ g = f := by
  have hsq := boundary_bicartSq.{u} (0 : Fin (m + 2))
  obtain ⟨F, hF⟩ := SSet.KanComplex.hornFilling
    (SSet.Subcomplex.homOfLE hsq.le₂₄ ≫ f)
  obtain ⟨C, hC₀, hC₁⟩ := exists_simplex_deformation.{u} (m + 1)
  let c : K _⦋0⦌ := F.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hc : SSet.π₀.mk b = SSet.π₀.mk c := by
    have hv : SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 2)) ∈
        (Λ[m + 1, (0 : Fin (m + 2))] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
      (SSet.mem_horn_iff_notMem_range _ _).2 ⟨1, by simp, fun ⟨_, ht⟩ => zero_ne_one
          (α := Fin (m + 2)) ht⟩
    exact (hb ⟨_, hsq.le₂₄ _ hv⟩).trans
      (congrArg SSet.π₀.mk (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨_, hv⟩) hF))
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  obtain ⟨G₀, hG₀, -⟩ := exists_lift_homotopy p 0
    (SSet.stdSimplex.isTerminalObj₀.from (Δ[m + 1] : SSet.{u}) ≫ SSet.const e₀)
    (snd _ _ ≫ SSet.yonedaEquiv.symm γ.edge)
    (by rw [cylinderEnd_snd, intervalVertex_zero_comp_edge, Category.assoc, SSet.const_comp,
      he₀])
  obtain ⟨G, hG, -⟩ := exists_lift_homotopy p 0
    (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G₀) (C ≫ F)
    (by rw [Category.assoc, hG₀, cylinderEnd_snd, intervalVertex_one_comp_edge,
      SSet.comp_const, reassoc_of% hC₀, SSet.const_comp])
  generalize hFdef : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G = F' at *
  have hF' : F' ≫ p = F := by rw [← hFdef, Category.assoc, hG, reassoc_of% hC₁]
  let σ : Δ[m] ⟶ K := SSet.boundary.ι 0 ≫ f
  have key : ∂Δ[m].ι ≫ SSet.stdSimplex.δ (0 : Fin (m + 2)) ≫ F = ∂Δ[m].ι ≫ σ := by
    ext l ⟨s, hs⟩
    obtain ⟨⟨d⟩⟩ := l
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 hs
    have hmem : (SSet.stdSimplex.δ (0 : Fin (m + 2))).app _ s ∈
        Λ[m + 1, (0 : Fin (m + 2))].obj _ := by
      refine (SSet.mem_horn_iff_notMem_range _ _).2
        ⟨(0 : Fin (m + 2)).succAbove j, Fin.succAbove_ne _ _, ?_⟩
      rintro ⟨t, ht⟩
      exact hj ⟨t, Fin.succAbove_right_injective (p := (0 : Fin (m + 2))) ht⟩
    exact (congrArg (fun φ => φ.app _ ⟨_, hmem⟩) hF).symm
  have hσb : SSet.π₀.mk b = SSet.π₀.mk (σ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
    hb _
  obtain ⟨S, hS, hSp⟩ := exists_boundary_lift (∂Δ[m].ι ≫ SSet.stdSimplex.δ 0 ≫ F') σ
    (by rw [Category.assoc, Category.assoc, hF', key]) hσb hfill
  let iso := SSet.stdSimplex.faceSingletonComplIso.{u} (0 : Fin (m + 2))
  obtain ⟨g', hg'₁, hg'₂⟩ := hsq.isPushout.exists_desc
    (Λ[m + 1, (0 : Fin (m + 2))].ι ≫ F') (iso.inv ≫ S) (by
      ext l ⟨x, hx₁, hx₂⟩
      let s := iso.inv.app l ⟨x, hx₂⟩
      have hs : (SSet.stdSimplex.δ (0 : Fin (m + 2))).app l s = x :=
        congrArg (fun φ => (φ.app l ⟨x, hx₂⟩)) (Iso.inv_hom_id_assoc iso
          (SSet.stdSimplex.face {(0 : Fin (m + 2))}ᶜ).ι)
      have hb' := mem_boundary_of_δ_mem_horn (0 : Fin (m + 2)) s (hs.symm ▸ hx₁)
      exact (congrArg (F'.app l) hs.symm).trans
        (congrArg (fun φ => φ.app l ⟨s, hb'⟩) hS).symm)
  obtain ⟨g, hg⟩ := hE g'
  refine ⟨g ≫ p, ?_⟩
  rw [← Category.assoc, hg]
  refine hsq.isPushout.hom_ext ?_ ?_
  · rw [reassoc_of% hg'₁, hF', hF]
  · rw [reassoc_of% hg'₂, hSp, SSet.boundary.faceSingletonComplIso_inv_ι_assoc]
    rfl

/-- The vertices of the boundary of a simplex of dimension at least `2` go to one path component
under every map. -/
theorem π₀_mk_boundary_vertex_eq {m : ℕ} (hm : 1 ≤ m) (f : (∂Δ[m + 1] : SSet.{u}) ⟶ K)
    (v v₀ : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌) (h₀ : v₀.1 = SSet.stdSimplex.obj₀Equiv.symm 0) :
    SSet.π₀.mk (f.app _ v₀) = SSet.π₀.mk (f.app _ v) := by
  obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v.1
  let e : (∂Δ[m + 1] : SSet.{u}) _⦋1⦌ := ⟨SSet.stdSimplex.edge (m + 1) 0 i (Fin.zero_le _), by
    simp [SSet.boundary_obj_eq_univ 1 (m + 1) (by omega)]⟩
  have hs : (∂Δ[m + 1] : SSet.{u}).δ 1 e = v₀ := by
    apply Subtype.ext
    rw [h₀]
    ext a
    fin_cases a
    rfl
  have ht : (∂Δ[m + 1] : SSet.{u}).δ 0 e = v := by
    apply Subtype.ext
    rw [← hi]
    ext a
    fin_cases a
    rfl
  rw [← hs, ← ht]
  exact SSet.π₀.sound ((SSet.Edge.mk e rfl rfl).map f)

/-- A Kan complex in which every path component has a vertex whose space of loops is
`j`-truncated is `(j + 1)`-truncated. -/
theorem isTruncatedSpace_succ_of_loops [SSet.KanComplex K] {j : ℕ}
    (h : ∀ x : K _⦋0⦌, ∃ b : K _⦋0⦌, SSet.π₀.mk b = SSet.π₀.mk x ∧
      IsTruncatedSpace j (hoPullback (SSet.const b : Δ[0] ⟶ K) (SSet.const b : Δ[0] ⟶ K))) :
    IsTruncatedSpace (j + 1) K := by
  refine ⟨inferInstance, fun k hk f => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, hb, hT⟩ := h (f.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
    simp [SSet.boundary_obj_eq_univ 0 (m + 1)]⟩)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback (SSet.const b : Δ[0] ⟶ K) (𝟙 K)) :=
    kanComplex_hoPullback _ _
  have : Fibration (hoPullback.snd (SSet.const b : Δ[0] ⟶ K) (𝟙 K)) :=
    fibration_hoPullback_snd _ _
  have hw := isWeakEquivalence_hoPullback_lift_id (SSet.const b : Δ[0] ⟶ K)
  refine exists_extension_of_fibration (p := hoPullback.snd (SSet.const b : Δ[0] ⟶ K) (𝟙 K)) f
    ((hw.exists_comp_eq_iff _).1 fun a => ⟨SSet.stdSimplex.isTerminalObj₀.from _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (b := b) (fun v => hb.trans (π₀_mk_boundary_vertex_eq (by omega) f v _ rfl))
    (SSet.yonedaEquiv (hoPullback.lift (a := 𝟙 Δ[0]) (b := SSet.const b)
      (f := (SSet.const b : Δ[0] ⟶ K)) (g := 𝟙 K) (by simp))) ?_ ?_
  · rw [← SSet.yonedaEquiv_comp, hoPullback.lift_snd, SSet.yonedaEquiv_const]
  · intro a' ha'
    have sq := isPullback_hoPullback_map_snd_of_eq (SSet.const b : Δ[0] ⟶ K)
      (SSet.const b : Δ[0] ⟶ K) (𝟙 K) (g' := (SSet.const b : Δ[0] ⟶ K)) (by simp)
    obtain ⟨l, hl⟩ := hT.2 m (by omega) (sq.lift a'
      (SSet.stdSimplex.isTerminalObj₀.from _) (by rw [ha', SSet.comp_const]))
    refine ⟨l ≫ hoPullback.map (f := (SSet.const b : Δ[0] ⟶ K)) (g := SSet.const b)
      (f' := SSet.const b) (g' := 𝟙 K) (𝟙 _) (SSet.const b) (𝟙 K) (by simp) (by simp), ?_, ?_⟩
    · rw [reassoc_of% hl, sq.lift_fst]
    · rw [Category.assoc, hoPullback.map_snd, ← Category.assoc, SSet.comp_const]

end FusionFieldTheory.Core
