import Canon.FactorizationHomology.Models.ComponentsKan
import Canon.Lemmas.InfinityCat.NerveColimitUnique

/-!
# Left Kan extension from disks with a target whose underlying ∞-category is that of sets

Let `q : V ⟶ NFin` be a map whose underlying ∞-category is isomorphic to the nerve of the
category of types, and let `F` be a map from `MfldOp n` to `V` over the nerve of pointed finite
sets that is, on manifolds and embeddings, the nerve of a functor `L` to types.  Then `F` is a
left Kan extension of its restriction to disks as soon as, for every manifold `M`, the set
`L M` is the colimit of the sets `L D` over the embeddings in `M` of the finite disjoint unions
`D` of Euclidean spaces.

## Main results

* `FactorizationHomology.leftKanExtendedFromDisks_of_existsUnique_desc`: the criterion.
* `FactorizationHomology.isDiskColimit_iff_of_leftKanExtendedFromDisks`: for such a target and
  a left Kan extension `F` of its restriction to disks, the colimits of the diagram of the
  disks over `M` are the sets in bijection with the value of `F` at `M`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

namespace FactorizationHomology

open IsFactorizationHomology LeftKanExtendedFromDisks in
/-- **Left Kan extension from disks, for values in sets.**  Let the underlying ∞-category of
`q : V ⟶ NFin` be isomorphic to the nerve of the category of types, and let `F` be a map from
`MfldOp n` to `V` over the nerve of pointed finite sets that is the nerve of a functor `L` to
types on manifolds and embeddings.  Suppose that for every manifold `M`, every family of
functions `γ D φ : L D → b`, one for every embedding `φ` in `M` of a finite disjoint union `D`
of Euclidean spaces, that is compatible with the embeddings between such `D`, factors through
exactly one function `L M → b`.  Then `F` is a left Kan extension of its restriction to
disks. -/
theorem leftKanExtendedFromDisks_of_existsUnique_desc {n : ℕ} {V : SSet.{1}} (q : V ⟶ NFin.{1})
    [IsSymmetricMonoidal q]
    (e : nerve Type ≅ (underlying q : SSet.{1})) (F : MfldOp.{0} n ⟶ V)
    (hq : F ≫ q = MfldOp.proj n) (L : Mfld.{0} n ⥤ Type)
    (hF : MfldOp.ofNerve n ≫ F = nerveMap L ≫ e.hom ≫ (underlying q).ι)
    (hL : ∀ (M : Mfld.{0} n) (b : Type)
      (γ : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → (D ⟶ M) → L.obj D → b),
      (∀ (D' D : Mfld.{0} n) (j : D' ⟶ D) (φ : D ⟶ M)
        (hD' : MfldOp.pt D' ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
        (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (c : L.obj D'),
        γ D' hD' (j ≫ φ) c = γ D hD φ (L.map j c)) →
      ∃! f : L.obj M → b, ∀ (D : Mfld.{0} n)
        (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (φ : D ⟶ M) (c : L.obj D),
        f (L.map φ c) = γ D hD φ c) :
    LeftKanExtendedFromDisks n q F := by
  refine ⟨hq, fun M => ?_⟩
  have hc : (diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ F) ≫ q =
      SSet.const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, hq, fibre_ι_comp, comp_const]
  let h : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hc)
  have he : h ≫ (underlying q).ι = diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ F :=
    Subcomplex.lift_ι _ _
  -- the cocone in the nerve of the category of types
  let h₀ : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ nerve Type := h ≫ e.inv
  have hh : h = h₀ ≫ e.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let x₀ : (nerve Type) _⦋0⦌ := nerveEquiv.symm (L.obj M)
  have hFapp : ∀ {d : SimplexCategoryᵒᵖ} (w : (nerve (Mfld.{0} n)).obj d),
      F.app d ((MfldOp.ofNerve n).app d w) =
        (underlying q).ι.app d (e.hom.app d ((nerveMap L).app d w)) := fun {d} w =>
    congrArg (fun ψ : nerve (Mfld.{0} n) ⟶ V => ψ.app d w) hF
  have hx : (e.hom.app _ x₀).1 = F.app _ (MfldOp.pt M) := by
    have h1 : (nerveMap L).app (op ⦋0⦌) (nerveEquiv.symm M) = x₀ := ComposableArrows.ext₀ rfl
    have h2 := hFapp (d := op ⦋0⦌) (nerveEquiv.symm M)
    rw [h1] at h2
    exact h2.symm
  refine ⟨h, e.hom.app _ x₀, he, hx, ?_⟩
  rw [hh]
  refine IsColimitCocone.comp_iso e ?_
  -- the values of the cocone
  have hval : ∀ {d : SimplexCategoryᵒᵖ} (y : ((diskOver n M : SSet.{1}) ⊗ Δ[1]).obj d)
      (w : (nerve Type).obj d),
      F.app d ((underlying (MfldOp.proj n)).ι.app d ((diskCocone n M).app d y)) =
        (underlying q).ι.app d (e.hom.app d w) → h₀.app d y = w := by
    intro d y w hy
    have h1 : h.app d y = e.hom.app d w :=
      Subtype.ext ((congrArg (fun ψ : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ V => ψ.app d y)
        he).trans hy)
    exact (congrArg (e.inv.app d) h1).trans
      (congrArg (fun ψ : nerve Type ⟶ nerve Type => ψ.app d w) e.hom_inv_id)
  have hleg : ∀ {D : Mfld.{0} n} (φ : D ⟶ M)
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)),
      h₀.app _ (((diskOver n M : SSet.{1}).σ 0 (diskVertex φ hD), SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((diskOver n M : SSet.{1}) ⊗ Δ[1]) _⦋1⦌) =
        ComposableArrows.mk₁ (L.map φ) := fun φ hD => hval _ _ (by
      rw [diskCocone_app_diskVertex]
      exact (hFapp (d := op ⦋1⦌) (ComposableArrows.mk₁ φ)).trans (congrArg (fun z =>
        (underlying q).ι.app _ (e.hom.app _ z)) (nerveMap_app_mk₁ L φ)))
  have h1 : ι₁ ≫ diskCocone n M = SSet.const (mfldVertex n M) := by
    change ι₁ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have h0 : ι₀ ≫ diskCocone n M = (diskOver n M).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hx₀ : ι₁ ≫ h₀ = SSet.const x₀ := by
    have h2 : ι₁ ≫ h = SSet.const x₀ ≫ e.hom := by
      rw [← cancel_mono (underlying q).ι, Category.assoc, he, ← Category.assoc, h1,
        const_comp, const_comp, const_comp]
      exact congrArg SSet.const hx.symm
    change ι₁ ≫ h ≫ e.inv = _
    rw [← Category.assoc, h2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone h₀ rfl x₀ hx₀
  obtain rfl : L.obj M = a := nerveEquiv.symm.injective ha
  refine (isColimitCocone_nerve_iff_of_legs h₀ rfl hx₀ hα).2 fun b β hβ => ?_
  -- the leg at the disk given by an embedding is the map that `L` gives
  have key1 : ∀ (D : Mfld.{0} n) (φ : D ⟶ M)
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)),
      ∃ hT : nerveEquiv ((ι₀ ≫ h₀).app _ (diskVertex φ hD)) = L.obj D,
        ∀ x, α (diskVertex φ hD) x = L.map φ (cast hT x) := by
    intro D φ hD
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((hα (diskVertex φ hD)).symm.trans (hleg φ hD))
    exact ⟨hA, fun x => hx x⟩
  choose hT hαT using key1
  -- the transition along the edge of a composable pair of embeddings
  have key2 : ∀ {D' D : Mfld.{0} n} (j : D' ⟶ D) (φ : D ⟶ M)
      (hD' : MfldOp.pt D' ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (c : L.obj D'),
      β (diskVertex (j ≫ φ) hD') (cast (hT D' (j ≫ φ) hD').symm c) =
        β (diskVertex φ hD) (cast (hT D φ hD).symm (L.map j c)) := by
    intro D' D j φ hD' hD c
    obtain ⟨E, hE⟩ := exists_edge_diskVertex j φ hD' hD
    have h2 : (ι₀ ≫ h₀).app _ E.edge = ComposableArrows.mk₁ (L.map j) := by
      refine hval _ _ ?_
      have h3 : (diskCocone n M).app _ (ι₀.app _ E.edge) =
          (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ j) :=
        (congrArg (fun ψ : (diskOver n M : SSet.{1}) ⟶ _ => ψ.app _ E.edge) h0).trans hE
      exact (congrArg (fun z => F.app _ ((underlying (MfldOp.proj n)).ι.app _ z)) h3).trans
        ((hFapp (d := op ⦋1⦌) (ComposableArrows.mk₁ j)).trans (congrArg (fun z =>
          (underlying q).ι.app _ (e.hom.app _ z)) (nerveMap_app_mk₁ L j)))
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((mk₁_homEquiv_map (ι₀ ≫ h₀) E).trans h2)
    have h4 := congrArg (fun ψ => ψ (cast (hT D' (j ≫ φ) hD').symm c)) (hβ E)
    have h5 : nerve.homEquiv (E.map (ι₀ ≫ h₀)) (cast (hT D' (j ≫ φ) hD').symm c) =
        cast (hT D φ hD).symm (L.map j c) := by
      have h6 : cast hB (nerve.homEquiv (E.map (ι₀ ≫ h₀))
          (cast (hT D' (j ≫ φ) hD').symm c)) = L.map j c :=
        (hx (cast (hT D' (j ≫ φ) hD').symm c)).trans
          (congrArg (fun z => L.map j z) (cast_cast_self hA _ c))
      exact (cast_cast_self (hT D φ hD).symm hB _).symm.trans
        (congrArg (cast (hT D φ hD).symm) h6)
    rw [← h5]
    exact h4.symm
  -- the family of functions of the cocone
  let γ : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → (D ⟶ M) → L.obj D → b :=
    fun D hD φ c => β (diskVertex φ hD) (cast (hT D φ hD).symm c)
  obtain ⟨f, hf, huniq⟩ := hL M b γ fun D' D j φ hD' hD c => key2 j φ hD' hD c
  have hfα : ∀ k, α k ≫ ↾f = β k := by
    intro k
    obtain ⟨D, φ, hD, rfl⟩ := exists_eq_diskVertex k
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg f (hαT D φ hD x)).trans ((hf D hD φ (cast (hT D φ hD) x)).trans
      (congrArg (fun z => β (diskVertex φ hD) z)
        (cast_cast_self (hT D φ hD).symm (hT D φ hD) x)))
  refine ⟨↾f, hfα, fun f' hf' => ?_⟩
  have h7 : (fun x => f' x) = f := by
    refine huniq _ fun D hD φ c => ?_
    have e1 : α (diskVertex φ hD) (cast (hT D φ hD).symm c) = L.map φ c :=
      (hαT D φ hD _).trans (congrArg (fun z => L.map φ z)
        (cast_cast_self (hT D φ hD) (hT D φ hD).symm c))
    rw [← e1]
    exact congrArg (fun ψ => ψ (cast (hT D φ hD).symm c)) (hf' (diskVertex φ hD))
  exact ConcreteCategory.hom_ext _ _ fun x => congrFun h7 x

open IsFactorizationHomology LeftKanExtendedFromDisks in
/-- **Factorization homology with values in sets.**  Let the underlying ∞-category of
`q : V ⟶ NFin` be isomorphic to the nerve of the category of types, and let `F` be a left Kan
extension of its restriction to disks whose value at the manifold `M` is the set `T₀`.  Then a
vertex of `V` is a colimit of the diagram of the disks over `M`, for the restriction of `F` to
disks, exactly when it is a set in bijection with `T₀`: colimits in the nerve of the category
of types are unique up to bijection. -/
theorem isDiskColimit_iff_of_leftKanExtendedFromDisks {n : ℕ} {V : SSet.{1}} (q : V ⟶ NFin.{1})
    [IsSymmetricMonoidal q]
    (e : nerve Type ≅ (underlying q : SSet.{1})) (F : MfldOp.{0} n ⟶ V)
    (hF : LeftKanExtendedFromDisks n q F) (M : Mfld.{0} n) (T₀ : Type)
    (hT₀ : F.app _ (MfldOp.pt M) = (e.hom.app (op ⦋0⦌) (nerveEquiv.symm T₀)).1) (x : V _⦋0⦌) :
    IsDiskColimit n q ((DiskOp.{0} n).ι ≫ F) M x ↔
      ∃ T : Type, x = (e.hom.app (op ⦋0⦌) (nerveEquiv.symm T)).1 ∧ Nonempty (T ≃ T₀) := by
  obtain ⟨h', x'', he', hx'', hcol'⟩ := hF.2 M
  have h0 : ι₀ ≫ diskCocone n M = (diskOver n M).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hd' : ι₀ ≫ h' ≫ (underlying q).ι =
      (DiskOp n).fromPreimage _ ≫ (DiskOp.{0} n).ι ≫ F := by
    rw [he', ← Category.assoc, h0]
    rfl
  -- the reference colimit cocone in the nerve of the category of types
  have hw : e.inv.app (op ⦋0⦌) x'' = nerveEquiv.symm T₀ := by
    have h1 : x'' = e.hom.app (op ⦋0⦌) (nerveEquiv.symm T₀) := Subtype.ext (hx''.trans hT₀)
    rw [h1]
    exact congrArg (fun φ : nerve Type ⟶ nerve Type => φ.app (op ⦋0⦌) (nerveEquiv.symm T₀))
      e.hom_inv_id
  have hcol₀ : IsColimitCocone (h' ≫ e.inv) (nerveEquiv.symm T₀) := by
    rw [← hw]
    exact hcol'.comp_iso e.symm
  constructor
  · rintro ⟨h, x', hd, rfl, hcol⟩
    obtain ⟨T, hT⟩ := nerveEquiv.symm.surjective (e.inv.app (op ⦋0⦌) x')
    have hcol₁ : IsColimitCocone (h ≫ e.inv) (nerveEquiv.symm T) := by
      rw [hT]
      exact hcol.comp_iso e.symm
    have hp : ι₀ ≫ h ≫ e.inv = ι₀ ≫ h' ≫ e.inv := by
      have : ι₀ ≫ h = ι₀ ≫ h' := by
        rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc, hd, hd']
      rw [← Category.assoc, this, Category.assoc]
    obtain ⟨i⟩ := hcol₀.nonempty_iso_of_nerve hcol₁ hp
    refine ⟨T, ?_, ⟨i.symm.toEquiv⟩⟩
    have h1 : x' = e.hom.app (op ⦋0⦌) (nerveEquiv.symm T) := by
      rw [hT]
      exact (congrArg (fun φ : (underlying q : SSet.{1}) ⟶ _ => φ.app (op ⦋0⦌) x')
        e.inv_hom_id).symm
    rw [h1]
  · rintro ⟨T, rfl, ⟨i⟩⟩
    obtain ⟨h₁, hp₁, hcol₁⟩ := hcol₀.exists_of_iso_nerve i.symm.toIso
    refine ⟨h₁ ≫ e.hom, e.hom.app (op ⦋0⦌) (nerveEquiv.symm T), ?_, rfl, hcol₁.comp_iso e⟩
    rw [← hd', ← Category.assoc, ← Category.assoc, hp₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

end FactorizationHomology
