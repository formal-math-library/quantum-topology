/-
Tests for left Kan extension from disks.  The section `Deloop` has values in the symmetric
monoidal groupoid of an abelian group, where every homology theory is a left Kan extension of
its restriction to disks.  The section `CommutativeMonoid` has values in sets with the cartesian
product, a target that is not thin and whose tensor product is not the coproduct: the homology
theory `M ↦ (π₀ M →₀ A)` of a commutative monoid `A` is a left Kan extension of its restriction
to disks.
-/
import Canon.FactorizationHomology.Basic.Sanity
import Canon.FactorizationHomology.KanExtension
import Canon.FactorizationHomology.Models.ComponentsKan
import Canon.FactorizationHomology.Models.ComponentsProductKan
import Canon.FactorizationHomology.Models.JumpDisks

namespace FactorizationHomology

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

section General

variable (n : ℕ) {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1})

/-- The tautological cocone on the disks over `M` starts at the projection from the disks over
`M` to manifolds. -/
theorem LeftKanExtendedFromDisks.ι₀_diskCocone (M : Mfld.{u} n) :
    ι₀ ≫ LeftKanExtendedFromDisks.diskCocone n M ≫ (underlying (MfldOp.proj.{u} n)).ι =
      (DiskOp n).fromPreimage _ ≫ (DiskOp.{u} n).ι := by
  have h1 : ι₀ ≫ LeftKanExtendedFromDisks.diskCocone n M =
      (IsFactorizationHomology.diskOver n M).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((IsFactorizationHomology.diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  rw [← Category.assoc, h1]
  rfl

/-- The tautological cocone on the disks over `M` ends at the constant map at `M`. -/
theorem LeftKanExtendedFromDisks.ι₁_diskCocone (M : Mfld.{u} n) :
    ι₁ ≫ LeftKanExtendedFromDisks.diskCocone n M =
      SSet.const (IsFactorizationHomology.mfldVertex n M) := by
  change ι₁ ≫ ((IsFactorizationHomology.diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
  rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]

/-- The leg of the tautological cocone at a disk over `M` is the edge of the ∞-category of
manifolds that this disk over `M` is, the embedding in `M`: for a vertex `k` of the disks over
`M`, given by a map `G : (Δ[0] ⊗ Δ[0]) ⊗ Δ[1] ⟶ Mfld_n` that ends at `M`, the restriction of
the cocone to `{k} ⊗ Δ[1]` is `G` on the diagonal of `Δ[0] ⊗ Δ[0]`. -/
theorem LeftKanExtendedFromDisks.yonedaEquiv_symm_whiskerRight_diskCocone (M : Mfld.{u} n)
    (k : (IsFactorizationHomology.diskOver n M : SSet.{u+1}) _⦋0⦌) :
    (SSet.yonedaEquiv.symm k ▷ Δ[1]) ≫ LeftKanExtendedFromDisks.diskCocone n M =
      (CartesianMonoidalCategory.lift (𝟙 Δ[0]) (𝟙 Δ[0]) ▷ Δ[1]) ≫ k.1.1.1 := by
  change (SSet.yonedaEquiv.symm k ▷ Δ[1]) ≫
    ((IsFactorizationHomology.diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
  rw [← MonoidalCategory.comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp]
  exact altSliceOver.yonedaEquiv_symm_whiskerRight_cocone _ k.1

/-- The vertex of a colimit cocone that a functor `F` makes on the disks over `M` is the value
of `F` at `M`: in the definition of a left Kan extension from disks the condition on the
vertex follows from the others. -/
theorem LeftKanExtendedFromDisks.vertex_eq {F : MfldOp.{u} n ⟶ V} {M : Mfld.{u} n}
    {h : (IsFactorizationHomology.diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u+1})} {x : (underlying q : SSet.{u+1}) _⦋0⦌}
    (he : h ≫ (underlying q).ι =
      LeftKanExtendedFromDisks.diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ F)
    (hcol : IsColimitCocone h x) : x.1 = F.app _ (MfldOp.pt M) := by
  obtain ⟨hx, -⟩ := hcol
  obtain ⟨k⟩ := IsFactorizationHomology.nonempty_diskOver n M
  have h1 : ι₁ ≫ h ≫ (underlying q).ι = SSet.const (F.app _ (MfldOp.pt M)) := by
    rw [he, ← Category.assoc, LeftKanExtendedFromDisks.ι₁_diskCocone, const_comp]
    rfl
  have h2 : ι₁ ≫ h ≫ (underlying q).ι = SSet.const x.1 := by
    rw [← Category.assoc, hx, const_comp]
    rfl
  have h3 := congrArg (fun φ : (IsFactorizationHomology.diskOver n M : SSet.{u+1}) ⟶ V =>
    φ.app _ k) (h2.symm.trans h1)
  exact (InfinityCat.const_app_vertex _ _).symm.trans (h3.trans (InfinityCat.const_app_vertex _ _))

variable [IsSymmetricMonoidal q]

/-- A functor `F` over the nerve of pointed finite sets is a left Kan extension of its
restriction to disks exactly when, for every manifold `M`, the cocone that `F` makes on the
disks over `M` is a colimit cocone. -/
theorem leftKanExtendedFromDisks_iff {F : MfldOp.{u} n ⟶ V} (hF : F ≫ q = MfldOp.proj n) :
    LeftKanExtendedFromDisks n q F ↔ ∀ M : Mfld.{u} n,
      ∃ (h : (IsFactorizationHomology.diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u+1})) (x : (underlying q : SSet.{u+1}) _⦋0⦌),
        h ≫ (underlying q).ι =
            LeftKanExtendedFromDisks.diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ F ∧
          IsColimitCocone h x :=
  (and_iff_right hF).trans <| forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨he, _, hcol⟩ => ⟨he, hcol⟩,
      fun ⟨he, hcol⟩ => ⟨he, LeftKanExtendedFromDisks.vertex_eq n q he hcol, hcol⟩⟩

/-- A functor that is a left Kan extension of its restriction to disks computes, at every
manifold, a factorization homology with coefficients in its restriction to disks. -/
theorem LeftKanExtendedFromDisks.isFactorizationHomology {F : MfldOp.{u} n ⟶ V}
    (hF : LeftKanExtendedFromDisks n q F) (A : (AlgDisk n q).obj _⦋0⦌)
    (hA : AlgDisk.toHom n q A = (DiskOp.{u} n).ι ≫ F) (M : Mfld.{u} n) :
    IsFactorizationHomology n q A M F := by
  obtain ⟨h, x, he, hx, hcol⟩ := hF.2 M
  refine ⟨h, x, ?_, hx, hcol⟩
  have h1 := congrArg (fun φ => φ ≫ F) (LeftKanExtendedFromDisks.ι₀_diskCocone n M)
  simp only [Category.assoc] at h1
  rw [he, hA]
  exact h1

end General

section TruthValues

open IsFactorizationHomology LeftKanExtendedFromDisks

variable {n : ℕ} (Q : Mfld.{u} n → Prop) (hQ : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → Q M → Q N)

/-- Value at one manifold: with values in truth values, the cocone that the map of a property
`Q` of manifolds inherited along embeddings makes on the disks over `M` is a colimit cocone
exactly when `M` has the property only if it contains an embedded manifold of `DiskOp n` with
the property. -/
theorem exists_isColimitCocone_diskCocone_ofInvariant_iff (M : Mfld.{u} n) :
    (∃ (h : (diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u+1} : SSet.{u+1}))
        (x : (underlying PropFam.proj.{u+1} : SSet.{u+1}) _⦋0⦌),
        h ≫ (underlying PropFam.proj.{u+1}).ι =
            diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.ofInvariant Q hQ ∧
          x.1 = (MfldOp.ofInvariant Q hQ).app _ (MfldOp.pt M) ∧ IsColimitCocone h x) ↔
      (Q M → ∃ D : Mfld.{u} n, Nonempty (D ⟶ M) ∧
        MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌) ∧ Q D) := by
  have hpt : (MfldOp.ofInvariant Q hQ).app _ (MfldOp.pt M) ∈
      (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (MfldOp.proj_app_pt M)
  have hvalpt : PropFam.val ⟨_, hpt⟩ ↔ Q M :=
    (val_ofInvariant_app Q hQ (MfldOp.pt M) hpt).trans
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
  -- the value of a cocone on the disks over `M` at a disk
  have hval : ∀ (h : (diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶
        (underlying PropFam.proj.{u+1} : SSet.{u+1}))
      (_ : h ≫ (underlying PropFam.proj.{u+1}).ι =
        diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.ofInvariant Q hQ)
      (k : (diskOver n M : SSet.{u+1}) _⦋0⦌),
      PropFam.val ((ι₀ ≫ h).app _ k) ↔ ∃ i, Q ((MfldOp.family (((DiskOp n).fromPreimage
        (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
          (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι).app _ k)).2 i) := by
    intro h he k
    have h1 := congrArg (fun φ => φ ≫ MfldOp.ofInvariant Q hQ) (ι₀_diskCocone n M)
    simp only [Category.assoc] at h1
    have h2 : (ι₀ ≫ h) ≫ (underlying PropFam.proj.{u+1}).ι = (DiskOp n).fromPreimage
        (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
          (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant Q hQ := by
      rw [Category.assoc, he]
      exact h1
    have h3 : ((ι₀ ≫ h).app _ k).1 = (MfldOp.ofInvariant Q hQ).app _
        (((DiskOp n).fromPreimage
          (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
            (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι).app _ k) :=
      congrArg (fun φ : (diskOver n M : SSet.{u+1}) ⟶ nerve PropFam.{u+1} => φ.app _ k) h2
    have h4 : (ι₀ ≫ h).app _ k = ⟨_, h3 ▸ ((ι₀ ≫ h).app _ k).2⟩ := Subtype.ext h3
    rw [h4]
    exact val_ofInvariant_app Q hQ _ _
  constructor
  · rintro ⟨h, x, he, hx, hcol⟩ hQM
    obtain ⟨-, hsup⟩ := (PropFam.isColimitCocone_iff h x).1 hcol
    have hxe : x = ⟨_, hpt⟩ := Subtype.ext hx
    obtain ⟨k, hk⟩ := hsup (hxe ▸ hvalpt.2 hQM)
    obtain ⟨i, hi⟩ := (hval h he k).1 hk
    refine ⟨_, ?_, ?_, hi⟩
    · exact of_exists_family_diskOver (fun N => Nonempty ((MfldOp.family
        (((DiskOp n).fromPreimage (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
          (underlying (MfldOp.proj.{u} n)).ι) ≫ (DiskOp.{u} n).ι).app _ k)).2 i ⟶ N))
        (fun _ _ g ⟨f⟩ => ⟨f ≫ g⟩) M k ⟨i, ⟨𝟙 _⟩⟩
    · obtain ⟨m, ⟨e⟩⟩ := (mem_diskOp_vertex_iff _).1
        (((DiskOp n).fromPreimage (altSliceOver.forget (SSet.yonedaEquiv.symm (mfldVertex n M)) ≫
          (underlying (MfldOp.proj.{u} n)).ι)).app _ k).2 i
      exact pt_mem_diskOp e
  · intro hyp
    have hc : (diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.ofInvariant Q hQ) ≫
        PropFam.proj.{u+1} = SSet.const (NFin.pt 1) := by
      rw [Category.assoc, Category.assoc, MfldOp.ofInvariant_comp_proj, fibre_ι_comp, comp_const]
    let h : (diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u+1} : SSet.{u+1}) :=
      Subcomplex.lift _ (range_le_fibre _ _ _ hc)
    have he : h ≫ (underlying PropFam.proj.{u+1}).ι =
        diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.ofInvariant Q hQ :=
      Subcomplex.lift_ι _ _
    refine ⟨h, ⟨_, hpt⟩, he, rfl, (PropFam.isColimitCocone_iff h _).2 ⟨?_, fun hv => ?_⟩⟩
    · rw [← cancel_mono (underlying PropFam.proj.{u + 1}).ι, Category.assoc, he,
        ← Category.assoc, ι₁_diskCocone, const_comp]
      exact (const_comp _ _).symm
    · obtain ⟨D, ⟨g⟩, hD, hQD⟩ := hyp (hvalpt.1 hv)
      obtain ⟨k, hk⟩ := exists_diskOver_of_hom g hD
      refine ⟨k, (hval h he k).2 ?_⟩
      rw [hk]
      exact ⟨(0 : Fin 1), hQD⟩

/-- Value: with values in truth values, the map of a property `Q` of manifolds inherited along
embeddings is a left Kan extension of its restriction to disks exactly when every manifold with
the property contains an embedded manifold of `DiskOp n` with the property. -/
theorem leftKanExtendedFromDisks_ofInvariant_iff :
    LeftKanExtendedFromDisks n PropFam.proj.{u+1} (MfldOp.ofInvariant Q hQ) ↔
      ∀ M : Mfld.{u} n, Q M → ∃ D : Mfld.{u} n, Nonempty (D ⟶ M) ∧
        MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌) ∧ Q D :=
  (and_iff_right (MfldOp.ofInvariant_comp_proj Q hQ)).trans <|
    forall_congr' fun M => exists_isColimitCocone_diskCocone_ofInvariant_iff Q hQ M

/-- Property: with values in truth values, at a manifold `D` of `DiskOp n` the cocone that the
map of any property `Q` makes on the disks over `D` is a colimit cocone.  So being a left Kan
extension from disks is a condition only at the manifolds that are not disks. -/
theorem exists_isColimitCocone_diskCocone_ofInvariant_of_mem_diskOp (D : Mfld.{u} n)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    ∃ (h : (diskOver n D : SSet.{u+1}) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u+1} : SSet.{u+1}))
      (x : (underlying PropFam.proj.{u+1} : SSet.{u+1}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{u+1}).ι =
          diskCocone n D ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.ofInvariant Q hQ ∧
        x.1 = (MfldOp.ofInvariant Q hQ).app _ (MfldOp.pt D) ∧ IsColimitCocone h x :=
  (exists_isColimitCocone_diskCocone_ofInvariant_iff Q hQ D).2 fun h => ⟨D, ⟨𝟙 D⟩, hD, h⟩

/-- Example: with values in truth values, the functor underlying the homology theory of
non-emptiness is a left Kan extension of its restriction to disks: a non-empty manifold
contains a chart. -/
theorem exists_leftKanExtendedFromDisks_nonempty (n : ℕ) :
    ∃ F : (HomologyTheory n PropFam.proj.{u+1}).obj _⦋0⦌,
      HomologyTheory.toHom n PropFam.proj F =
          MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
            (fun _ _ g h => h.map fun x => g.1 x) ∧
        LeftKanExtendedFromDisks n PropFam.proj (HomologyTheory.toHom n PropFam.proj F) := by
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_ofInvariant_nonempty.{u} n
  refine ⟨F, hF, ?_⟩
  rw [hF]
  exact (leftKanExtendedFromDisks_ofInvariant_iff _ _).2 fun M hM =>
    ⟨Mfld.euclidean n, @Mfld.nonempty_hom_euclidean n M hM, pt_euclidean_mem_diskOp, ⟨⟨0⟩⟩⟩

/-- A finite disjoint union of lines has an injective continuous real function. -/
theorem exists_injective_of_pt_mem_diskOp {D : Mfld.{0} 1}
    (hD : MfldOp.pt D ∈ (DiskOp.{0} 1).obj (op ⦋0⦌)) :
    ∃ g : C(D, ℝ), Function.Injective g := by
  obtain ⟨m, ⟨e⟩⟩ := (pt_mem_diskOp_iff D).1 hD
  obtain ⟨g, hg⟩ := exists_injective_sigma (k := m) (fun i : Fin m => i) Function.injective_id
    (X := fun _ => EuclideanSpace ℝ (Fin 1))
    (fun _ => ⟨⟨fun x => x 0, by fun_prop⟩, fun x y hxy => by
      ext i
      fin_cases i
      exact hxy⟩)
  have hc : Continuous fun p : Fin m × EuclideanSpace ℝ (Fin 1) =>
      (⟨p.1, p.2⟩ : Σ _ : Fin m, EuclideanSpace ℝ (Fin 1)) :=
    continuous_prod_of_discrete_left.2 fun a =>
      continuous_sigmaMk (σ := fun _ : Fin m => EuclideanSpace ℝ (Fin 1)) (i := a)
  refine ⟨⟨fun d => g ⟨(e d).1, (e d).2⟩, g.continuous.comp (hc.comp e.continuous)⟩,
    fun d d' h => ?_⟩
  have h1 : (⟨(e d).1, (e d).2⟩ : Σ _ : Fin m, EuclideanSpace ℝ (Fin 1)) =
      ⟨(e d').1, (e d').2⟩ := hg h
  exact e.injective (Prod.ext (congrArg Sigma.fst h1) (eq_of_heq (Sigma.mk.inj h1).2))

/-- Non-example: with values in truth values, the property of a `1`-manifold of admitting no
injective continuous real function is a symmetric monoidal functor that is not a left Kan
extension of its restriction to disks: the circle has the property, and no finite disjoint
union of lines has it. -/
theorem not_leftKanExtendedFromDisks_ofInvariant_noInjection :
    ¬ LeftKanExtendedFromDisks 1 PropFam.proj.{1}
      (MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
        fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) := by
  intro h
  obtain ⟨D, -, hD, hQD⟩ := (leftKanExtendedFromDisks_ofInvariant_iff _ _).1 h
    ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩ not_exists_injective_addCircle
  exact hQD (exists_injective_of_pt_mem_diskOp hD)

end TruthValues

section Components

variable (n : ℕ)

/-- Example with a target that is not a poset: with values in sets, where the tensor product is
the disjoint union, the functor underlying the homology theory of connected components is a
left Kan extension of its restriction to disks.  The set of connected components of a manifold
`M` is the colimit, over the embeddings in `M` of the finite disjoint unions of Euclidean
spaces, of their sets of connected components, by the maps that the embeddings induce
(`leftKanExtendedFromDisks_components`). -/
theorem exists_leftKanExtendedFromDisks_components :
    ∃ F : (HomologyTheory n TypeFam.proj).obj _⦋0⦌,
      HomologyTheory.toHom n TypeFam.proj F = MfldOp.components n ∧
        LeftKanExtendedFromDisks n TypeFam.proj (HomologyTheory.toHom n TypeFam.proj F) := by
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_components n
  refine ⟨F, hF, ?_⟩
  rw [hF]
  exact leftKanExtendedFromDisks_components n

/-- Value with a target that is not a poset: the factorization homology of a manifold `M` with
coefficients in the disk algebra of connected components, with values in sets under disjoint
union, is the set of connected components of `M`. -/
theorem isFactorizationHomology_components (A : (AlgDisk n TypeFam.proj).obj _⦋0⦌)
    (hA : AlgDisk.toHom n TypeFam.proj A = (DiskOp.{0} n).ι ≫ MfldOp.components n)
    (M : Mfld.{0} n) : IsFactorizationHomology n TypeFam.proj A M (MfldOp.components n) :=
  (leftKanExtendedFromDisks_components n).isFactorizationHomology n TypeFam.proj A hA M

end Components

section Jump

open IsFactorizationHomology

variable {n : ℕ} (P : Mfld.{0} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{0} n⦄, (M ⟶ N) → P M → P N)

/-- Value where the maps of the cocone matter: let `P` be a property of manifolds inherited
along embeddings that no finite disjoint union of Euclidean spaces has.  With values in sets,
the map of jumps of `P` sends every manifold to the set of truth values, and an embedding of
`M` in `N` to the identity of this set, or to its constant map at `True` if `N` has the
property and `M` does not.  It is a left Kan extension of its restriction to disks exactly
when no manifold has the property. -/
theorem leftKanExtendedFromDisks_jump_iff
    (hdisk : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → ¬ P D) :
    LeftKanExtendedFromDisks n TypeFam.proj (MfldOp.jump P hP) ↔ ∀ M : Mfld.{0} n, ¬ P M :=
  (and_iff_right (MfldOp.jump_comp_proj P hP)).trans <|
    forall_congr' fun M => exists_isColimitCocone_diskCocone_jump_iff P hP hdisk M

/-- Property: to be a left Kan extension of its restriction to disks is more than to have, at
every manifold `M`, a value that is a colimit of the diagram of the values on the disks over
`M`.  Let `P` be a property of manifolds inherited along embeddings that some manifold has and
no finite disjoint union of Euclidean spaces has.  The value of the map of jumps of `P` at
every manifold `M`, the set of truth values, is a colimit of the diagram of its values on the
disks over `M`, which is constant; but the map of jumps is not a left Kan extension of its
restriction to disks: at a manifold with the property, the maps that it assigns to the disks
over the manifold are constant at `True`, and do not form a colimit cocone. -/
theorem isDiskColimit_jump_and_not_leftKanExtendedFromDisks
    (hdisk : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → ¬ P D)
    {M₀ : Mfld.{0} n} (hM₀ : P M₀) :
    (∀ M : Mfld.{0} n, IsDiskColimit n TypeFam.proj ((DiskOp.{0} n).ι ≫ MfldOp.jump P hP) M
        ((MfldOp.jump P hP).app _ (MfldOp.pt M))) ∧
      ¬ LeftKanExtendedFromDisks n TypeFam.proj (MfldOp.jump P hP) :=
  ⟨isDiskColimit_jump P hP hdisk,
    fun h => (leftKanExtendedFromDisks_jump_iff P hP hdisk).1 h M₀ hM₀⟩

/-- Non-example where the maps of the cocone matter: for `1`-manifolds and the property of
admitting no injective continuous real function, which the circle has and no finite disjoint
union of lines has, the map of jumps is not a left Kan extension of its restriction to disks,
although its value at every manifold is a colimit of its values on the disks over the
manifold. -/
theorem not_leftKanExtendedFromDisks_jump_noInjection :
    ¬ LeftKanExtendedFromDisks 1 TypeFam.proj
      (MfldOp.jump (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
        fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) :=
  (isDiskColimit_jump_and_not_leftKanExtendedFromDisks _ _
    (fun _ hD h => h (exists_injective_of_pt_mem_diskOp hD))
    (M₀ := ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩)
    not_exists_injective_addCircle).2

end Jump

section Deloop

variable (n : ℕ)

/-- Example with a target that is a groupoid: with values in the symmetric monoidal groupoid
of an abelian group, every map from `MfldOp n` over the nerve of pointed finite sets is a left
Kan extension of its restriction to disks.  The empty disk has an edge to every disk over a
manifold, and in the nerve of a groupoid every cocone on a diagram with such a vertex is a
colimit cocone. -/
theorem leftKanExtendedFromDisks_deloop {A : Type} [AddCommGroup A]
    (F : MfldOp.{0} n ⟶ nerve (DeloopFam A)) (hF : F ≫ DeloopFam.proj = MfldOp.proj n) :
    LeftKanExtendedFromDisks n DeloopFam.proj F :=
  leftKanExtendedFromDisks_of_comp_proj_deloop F hF

/-- Example of the conclusion of the theorem of Ayala and Francis: the functor underlying
every homology theory with values in the symmetric monoidal groupoid of an abelian group is a
left Kan extension of its restriction to disks. -/
theorem HomologyTheory.leftKanExtendedFromDisks_toHom_deloop {A : Type} [AddCommGroup A]
    (F : (HomologyTheory n (DeloopFam.proj (A := A))).obj _⦋0⦌) :
    LeftKanExtendedFromDisks n DeloopFam.proj (HomologyTheory.toHom n DeloopFam.proj F) :=
  leftKanExtendedFromDisks_of_comp_proj_deloop _
    (HomologyTheory.toHom_comp_proj n DeloopFam.proj F)

/-- Example: with values in the symmetric monoidal groupoid of the integers, the map of an
integer-valued function `E` on manifolds, which sends an embedding of `M` in `N` to the integer
`E N - E M`, is a left Kan extension of its restriction to disks. -/
theorem leftKanExtendedFromDisks_defect (E : Mfld.{0} n → ℤ) :
    LeftKanExtendedFromDisks n DeloopFam.proj (MfldOp.defect E) :=
  leftKanExtendedFromDisks_of_comp_proj_deloop _ (MfldOp.defect_comp_proj E)

/-- Non-example: with values in the symmetric monoidal groupoid of an abelian group, the
constant map at the family with no members is not a left Kan extension of its restriction to
disks: its values are not objects of the underlying ∞-category. -/
theorem not_leftKanExtendedFromDisks_const_deloop {A : Type} [AddCommGroup A] :
    ¬ LeftKanExtendedFromDisks n (DeloopFam.proj (A := A))
      (SSet.const (nerveEquiv.symm (⟨0⟩ : DeloopFam A))) := by
  intro h
  obtain ⟨-, x, -, hx, -⟩ := h.2 (Mfld.empty n)
  have h1 : (DeloopFam.proj (A := A)).app (op ⦋0⦌) (nerveEquiv.symm (⟨0⟩ : DeloopFam A)) =
      NFin.pt 1 :=
    (congrArg (fun y => (DeloopFam.proj (A := A)).app (op ⦋0⦌) y)
      (hx.trans (InfinityCat.const_app_vertex _ _))).symm.trans
        ((vertex_mem_fibre_iff _ _ _).1 x.2)
  have h2 : (0 : ℕ) = 1 :=
    congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) h1
  exact absurd h2 (by decide)

/-- A left Kan extension from disks lies over the nerve of pointed finite sets, so on the
objects it sends a manifold into the underlying ∞-category of the target. -/
theorem LeftKanExtendedFromDisks.app_pt_mem_underlying {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q] {F : MfldOp.{0} n ⟶ V} (hF : LeftKanExtendedFromDisks n q F)
    (M : Mfld.{0} n) : F.app _ (MfldOp.pt M) ∈ (underlying q).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ (MfldOp.pt M)) hF.1).trans
    (MfldOp.proj_app_pt M))

end Deloop

section CommutativeMonoid

variable (n : ℕ) (A : Type) [AddCommMonoid A]

/-- Example of the conclusion of the theorem of Ayala and Francis with a target that is not
thin and whose tensor product is not the coproduct: the functor underlying the homology theory
`M ↦ (π₀ M →₀ A)` of a commutative monoid `A`, with values in sets with the cartesian product,
is a left Kan extension of its restriction to disks.  The set of finitely supported functions
from the connected components of a manifold `M` to `A` is the colimit, over the embeddings in
`M` of the finite disjoint unions of Euclidean spaces, of the products of copies of `A` indexed
by their components (`leftKanExtendedFromDisks_components_free`). -/
theorem exists_leftKanExtendedFromDisks_components_free :
    ∃ F : (HomologyTheory n TypeProd.proj).obj _⦋0⦌,
      HomologyTheory.toHom n TypeProd.proj F =
          MfldOp.components n ≫ nerveMap (TypeProd.free A) ∧
        LeftKanExtendedFromDisks n TypeProd.proj (HomologyTheory.toHom n TypeProd.proj F) := by
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_components_comp_nerveMap_free n A
  refine ⟨F, hF, ?_⟩
  rw [hF]
  exact leftKanExtendedFromDisks_components_free n A

end CommutativeMonoid

end FactorizationHomology
