import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.FactorizationHomology.KanExtension
import Canon.FactorizationHomology.MfldOperad.Sanity
import Canon.FactorizationHomology.Models.DiskEdges
import Canon.Lemmas.InfinityCat.OverSliceCone

/-!
# The disks over a manifold

The vertices of the ∞-category of disks over a finitary manifold `M` are the embeddings in `M`
of the finite disjoint unions of Euclidean spaces, the edge of the tautological cocone at such
a vertex is the edge of the embedding, and a composable pair of embeddings `D' ⟶ D ⟶ M` gives
an edge between two of these vertices.

## Main definitions and results

* `FactorizationHomology.MfldOp.ofNerveUnderlying n`: the map from the nerve of the category
  of finitary manifolds and embeddings to the underlying ∞-category of `MfldOp n`.
* `FactorizationHomology.MfldOp.exists_eq_ofNerve_app_mk₁`: every edge of the underlying
  ∞-category of `MfldOp n` is the edge of an embedding.
* `FactorizationHomology.IsFactorizationHomology.diskVertex φ hD`: the disk over `M` given by
  an embedding `φ` in `M` of a finite disjoint union of Euclidean spaces.
* `FactorizationHomology.IsFactorizationHomology.exists_eq_diskVertex`: every disk over `M` is
  of this form.
* `FactorizationHomology.IsFactorizationHomology.diskCocone_app_diskVertex`: the edge of the
  tautological cocone at the disk given by `φ` is the edge of `φ`.
* `FactorizationHomology.IsFactorizationHomology.exists_edge_diskVertex`: the edge of the disks
  over `M` given by a composable pair of embeddings.
* `FactorizationHomology.IsFactorizationHomology.nonempty_edge_diskVertex_emptyHom`: the disk
  over `M` given by the empty manifold has an edge to every disk over `M`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

namespace MfldOp

/-- The map from the nerve of the category of finitary manifolds and embeddings to the
∞-category of finitary manifolds, the underlying ∞-category of `MfldOp n`. -/
noncomputable def ofNerveUnderlying (n : ℕ) :
    nerve (Mfld.{u} n) ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u+1}) :=
  Subcomplex.lift (MfldOp.ofNerve n) (range_le_fibre _ _ _ (MfldOp.ofNerve_comp_proj n))

/-- Every edge of the ∞-category of finitary manifolds is the edge of an embedding. -/
theorem exists_eq_ofNerve_app_mk₁ (e : (MfldOp.{u} n) _⦋1⦌)
    (he : e ∈ (underlying (MfldOp.proj.{u} n)).obj (op ⦋1⦌)) :
    ∃ (D N : Mfld.{u} n) (g : D ⟶ N),
      e = (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain ⟨X, Y, φ, rfl⟩ : ∃ (X Y : MfldOp.Fam.{u} n) (φ : X ⟶ Y), e =
      (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
  have h1 : (NFin.{u+1}).map ψ.op (NFin.pt 1) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u+1} 1)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hp : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u+1} 1)) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of Y.1)
        (MfldOp.Fam.Hom.index φ) :=
    h1.symm.trans (hψ.trans (MfldOp.proj_app_edge φ))
  obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨k₁, X'⟩ := X
  obtain ⟨k₂, Y'⟩ := Y
  obtain rfl : 1 = k₁ := congrArg ULift.down h₁
  obtain rfl : 1 = k₂ := congrArg ULift.down h₂
  have e1 : eqToHom h₁ = 𝟙 _ := rfl
  have e2 : eqToHom h₂.symm = 𝟙 _ := rfl
  have hf' : MfldOp.Fam.Hom.index φ = some :=
    (hf.trans ((congrArg₂ (fun a b => a ≫ (show FinPtd.of.{u+1} 1 ⟶ FinPtd.of 1 from
      MfldOp.Fam.Hom.index φ) ≫ b) e1 e2).trans
      ((Category.id_comp _).trans (Category.comp_id _)))).symm
  obtain ⟨D, rfl⟩ : ∃ D, X' = fun _ => D :=
    ⟨X' 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨N, rfl⟩ : ∃ N, Y' = fun _ => N :=
    ⟨Y' 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
  obtain ⟨g, hg, -⟩ := MfldOp.Fam.existsUnique_single_map_eq φ (congrFun hf' 0)
  exact ⟨D, N, g, (congrArg (fun ψ => (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ ψ)) hg).symm.trans (MfldOp.ofNerve_app_edge g).symm⟩

end MfldOp

namespace IsFactorizationHomology

/-- The target of the edge of an embedding in `M` is the vertex of `M`. -/
theorem δ_zero_ofNerveUnderlying_app_mk₁ {D M : Mfld.{u} n} (φ : D ⟶ M) :
    (underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 0
      ((MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) = mfldVertex n M :=
  Subtype.ext ((SSet.δ_naturality_apply (MfldOp.ofNerve n) (0 : Fin 2)
    (ComposableArrows.mk₁ φ)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- The source of the edge of an embedding of `D` is the vertex of `D`. -/
theorem δ_one_ofNerveUnderlying_app_mk₁ {D M : Mfld.{u} n} (φ : D ⟶ M) :
    (underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 1
      ((MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) = mfldVertex n D :=
  Subtype.ext ((SSet.δ_naturality_apply (MfldOp.ofNerve n) (1 : Fin 2)
    (ComposableArrows.mk₁ φ)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- The object of the slice of the ∞-category of finitary manifolds over `M` given by an
embedding in `M`. -/
noncomputable def sliceVertex {D M : Mfld.{u} n} (φ : D ⟶ M) :
    (altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M))) _⦋0⦌ :=
  altSliceOver.coneVertex (mfldVertex n M)
    ((MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ))
    (δ_zero_ofNerveUnderlying_app_mk₁ φ)

/-- The projection of the slice sends the object given by an embedding of `D` to `D`. -/
theorem forget_app_sliceVertex {D M : Mfld.{u} n} (φ : D ⟶ M) :
    (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M))).app _ (sliceVertex φ) =
      mfldVertex n D :=
  (altSliceOver.forget_app_coneVertex _ _ _).trans (δ_one_ofNerveUnderlying_app_mk₁ φ)

/-- The disk over `M` given by an embedding in `M` of a finite disjoint union of Euclidean
spaces. -/
noncomputable def diskVertex {D M : Mfld.{u} n} (φ : D ⟶ M)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) : (diskOver n M : SSet.{u+1}) _⦋0⦌ :=
  ⟨sliceVertex φ, by
    change (underlying (MfldOp.proj.{u} n)).ι.app _
      ((altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M))).app _ (sliceVertex φ)) ∈
        (DiskOp.{u} n).obj (op ⦋0⦌)
    rw [forget_app_sliceVertex]
    exact hD⟩

/-- Every disk over `M` is given by an embedding in `M` of a finite disjoint union of
Euclidean spaces. -/
theorem exists_eq_diskVertex {M : Mfld.{u} n} (k : (diskOver n M : SSet.{u+1}) _⦋0⦌) :
    ∃ (D : Mfld.{u} n) (φ : D ⟶ M) (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)),
      k = diskVertex φ hD := by
  obtain ⟨s, hs⟩ := k
  obtain ⟨h, hs'⟩ := altSliceOver.exists_eq_coneVertex (mfldVertex n M) s
  obtain ⟨D, N, g, hg⟩ := MfldOp.exists_eq_ofNerve_app_mk₁ _
    ((altSliceOver.cocone (mfldVertex n M)).app _
      (((altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M))).σ 0 s,
        SSet.yonedaEquiv (𝟙 Δ[1])) :
        (altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M)) ⊗ Δ[1]) _⦋1⦌)).2
  have hg' : (altSliceOver.cocone (mfldVertex n M)).app _
      (((altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M))).σ 0 s,
        SSet.yonedaEquiv (𝟙 Δ[1])) :
        (altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M)) ⊗ Δ[1]) _⦋1⦌) =
      (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := Subtype.ext hg
  have hN : N = M := by
    have h1 := (δ_zero_ofNerveUnderlying_app_mk₁ g).symm.trans ((congrArg _ hg'.symm).trans h)
    have h2 : (MfldOp.ofNerve n).app (op ⦋0⦌) (nerveEquiv.symm N) =
        (MfldOp.ofNerve n).app (op ⦋0⦌) (nerveEquiv.symm M) := congrArg Subtype.val h1
    exact nerveEquiv.symm.injective (MfldOp.ofNerve_app_injective _ h2)
  subst hN
  have hs'' : s = sliceVertex g := hs'.trans (altSliceOver.coneVertex_congr hg' _ _)
  subst hs''
  refine ⟨D, g, ?_, rfl⟩
  have h3 : (underlying (MfldOp.proj.{u} n)).ι.app _
      ((altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n N))).app _ (sliceVertex g)) ∈
        (DiskOp.{u} n).obj (op ⦋0⦌) := hs
  rw [forget_app_sliceVertex] at h3
  exact h3

/-- The edge of the tautological cocone at the disk over `M` given by an embedding is the edge
of the embedding. -/
theorem diskCocone_app_diskVertex {D M : Mfld.{u} n} (φ : D ⟶ M)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    (LeftKanExtendedFromDisks.diskCocone n M).app _
      (((diskOver n M : SSet.{u+1}).σ 0 (diskVertex φ hD), SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((diskOver n M : SSet.{u+1}) ⊗ Δ[1]) _⦋1⦌) =
      (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) := by
  have e : ((diskOver n M).ι ▷ Δ[1]).app _
      (((diskOver n M : SSet.{u+1}).σ 0 (diskVertex φ hD), SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((diskOver n M : SSet.{u+1}) ⊗ Δ[1]) _⦋1⦌) =
      (((altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M))).σ 0 (sliceVertex φ),
        SSet.yonedaEquiv (𝟙 Δ[1])) :
        (altSliceOver (SSet.yonedaEquiv.symm (mfldVertex n M)) ⊗ Δ[1]) _⦋1⦌) :=
    Prod.ext (σ_naturality_apply (diskOver n M).ι (n := 0) 0 (diskVertex φ hD)) rfl
  exact (congrArg ((altSliceOver.cocone (mfldVertex n M)).app _) e).trans
    (altSliceOver.cocone_app_coneVertex _ _ _)

/-- The faces of the `2`-simplex of a composable pair of embeddings. -/
theorem δ_ofNerveUnderlying_app_mk₂ {D' D M : Mfld.{u} n} (j : D' ⟶ D) (φ : D ⟶ M) :
    (underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 0
        ((MfldOp.ofNerveUnderlying n).app (op ⦋2⦌) (ComposableArrows.mk₂ j φ)) =
        (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) ∧
      (underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 1
        ((MfldOp.ofNerveUnderlying n).app (op ⦋2⦌) (ComposableArrows.mk₂ j φ)) =
        (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ (j ≫ φ)) ∧
      (underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 2
        ((MfldOp.ofNerveUnderlying n).app (op ⦋2⦌) (ComposableArrows.mk₂ j φ)) =
        (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ j) :=
  ⟨(SSet.δ_naturality_apply (MfldOp.ofNerveUnderlying n) (0 : Fin 3)
      (ComposableArrows.mk₂ j φ)).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq j φ)),
    (SSet.δ_naturality_apply (MfldOp.ofNerveUnderlying n) (1 : Fin 3)
      (ComposableArrows.mk₂ j φ)).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq j φ)),
    (SSet.δ_naturality_apply (MfldOp.ofNerveUnderlying n) (2 : Fin 3)
      (ComposableArrows.mk₂ j φ)).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq j φ))⟩

/-- A composable pair of embeddings `D' ⟶ D ⟶ M` of finite disjoint unions of Euclidean
spaces in `M` gives an edge of the disks over `M`, from the disk given by the composite to the
disk given by the second embedding, over the edge of the first embedding. -/
theorem exists_edge_diskVertex {D' D M : Mfld.{u} n} (j : D' ⟶ D) (φ : D ⟶ M)
    (hD' : MfldOp.pt D' ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    ∃ E : Edge (diskVertex (j ≫ φ) hD') (diskVertex φ hD),
      (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M))).app _ E.edge.1 =
        (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ j) := by
  obtain ⟨h₀, h₁, h₂⟩ := δ_ofNerveUnderlying_app_mk₂ j φ
  have hθ : (underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 0
      ((underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 0
        ((MfldOp.ofNerveUnderlying n).app (op ⦋2⦌) (ComposableArrows.mk₂ j φ))) =
      mfldVertex n M := by
    rw [h₀]
    exact δ_zero_ofNerveUnderlying_app_mk₁ φ
  have hθ' : (underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 0
      ((underlying (MfldOp.proj.{u} n) : SSet.{u+1}).δ 1
        ((MfldOp.ofNerveUnderlying n).app (op ⦋2⦌) (ComposableArrows.mk₂ j φ))) =
      mfldVertex n M := by
    rw [h₁]
    exact δ_zero_ofNerveUnderlying_app_mk₁ (j ≫ φ)
  let ε := altSliceOver.coneEdge (mfldVertex n M)
    ((MfldOp.ofNerveUnderlying n).app (op ⦋2⦌) (ComposableArrows.mk₂ j φ)) hθ
  have hf : (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M))).app _ ε =
      (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ j) :=
    (altSliceOver.forget_app_coneEdge _ _ _).trans h₂
  have hmem : ε ∈ (diskOver n M).obj (op ⦋1⦌) := by
    have h1 : (MfldOp.{u} n).δ 1 ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ j)) =
        MfldOp.pt D' :=
      (SSet.δ_naturality_apply (MfldOp.ofNerve n) (1 : Fin 2)
        (ComposableArrows.mk₁ j)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
    have h0 : (MfldOp.{u} n).δ 0 ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ j)) =
        MfldOp.pt D :=
      (SSet.δ_naturality_apply (MfldOp.ofNerve n) (0 : Fin 2)
        (ComposableArrows.mk₁ j)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
    have h3 : (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ j) ∈
        (DiskOp.{u} n).obj (op ⦋1⦌) :=
      MfldOp.edge_mem_diskOp _ (by rw [h1]; exact hD') (by rw [h0]; exact hD)
    change (underlying (MfldOp.proj.{u} n)).ι.app _
      ((altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M))).app _ ε) ∈
        (DiskOp.{u} n).obj (op ⦋1⦌)
    rw [hf]
    exact h3
  refine ⟨Edge.mk ⟨ε, hmem⟩ (Subtype.ext ?_) (Subtype.ext ?_), hf⟩
  · exact (altSliceOver.δ_one_coneEdge _ _ hθ hθ').trans
      (altSliceOver.coneVertex_congr h₁ _ (δ_zero_ofNerveUnderlying_app_mk₁ (j ≫ φ)))
  · exact (altSliceOver.δ_zero_coneEdge _ _ hθ).trans
      (altSliceOver.coneVertex_congr h₀ _ (δ_zero_ofNerveUnderlying_app_mk₁ φ))

/-- The embedding of the empty manifold in a manifold. -/
def _root_.FactorizationHomology.Mfld.emptyHom (M : Mfld.{u} n) : Mfld.empty.{u} n ⟶ M :=
  ⟨⟨fun x => PEmpty.elim x, continuous_iff_continuousAt.2 fun x => PEmpty.elim x⟩,
    have : Subsingleton (Mfld.empty.{u} n) := ⟨fun a => PEmpty.elim a⟩
    Topology.IsEmbedding.of_subsingleton _⟩

/-- There is only one embedding of the empty manifold in a manifold. -/
theorem _root_.FactorizationHomology.Mfld.hom_empty_ext {M : Mfld.{u} n}
    (f g : Mfld.empty.{u} n ⟶ M) : f = g :=
  Subtype.ext (ContinuousMap.ext fun x => PEmpty.elim x)

/-- The disk over `M` given by the empty manifold has an edge to every disk over `M` given by
an embedding: the empty manifold embeds in the source of the embedding. -/
theorem nonempty_edge_diskVertex_emptyHom {D M : Mfld.{u} n} (φ : D ⟶ M)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    Nonempty (Edge (diskVertex (Mfld.emptyHom M) pt_empty_mem_diskOp) (diskVertex φ hD)) := by
  obtain ⟨E, -⟩ := exists_edge_diskVertex (Mfld.emptyHom D) φ pt_empty_mem_diskOp hD
  rw [Mfld.hom_empty_ext (Mfld.emptyHom D ≫ φ) (Mfld.emptyHom M)] at E
  exact ⟨E⟩

end IsFactorizationHomology

end FactorizationHomology
