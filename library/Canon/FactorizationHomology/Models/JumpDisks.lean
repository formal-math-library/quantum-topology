import Canon.FactorizationHomology.Models.DisksOver
import Canon.FactorizationHomology.Models.Jump
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveGroupoid
import Canon.Lemmas.InfinityCat.NerveTypeEdges

/-!
# The jumps of a property and the disks over a manifold

Let `P` be a property of finitary manifolds inherited along embeddings that no finite disjoint
union of Euclidean spaces has.  The map of jumps of `P` sends every manifold to the set of
truth values, and its restriction to the disks over a manifold `M` is a constant diagram; the
set of truth values is a colimit of this diagram, by identities.  But the cocone that the map
of jumps itself makes on the disks over `M` consists of the jumps of `P` from the disks to `M`:
identities if `M` does not have the property, constant maps at `True` if it has.  So the value
of the map of jumps at every manifold is a colimit of its values on the disks over the
manifold, while the map of jumps is a left Kan extension of its restriction to disks only if
no manifold has the property.

## Main definitions and results

* `FactorizationHomology.jumpCocone P hP M`: the cocone that the map of jumps makes on the
  disks over `M`, in the nerve of the category of types.
* `FactorizationHomology.isColimitCocone_jumpCocone_iff`: it is a colimit cocone exactly when
  `M` does not have the property.
* `FactorizationHomology.exists_isColimitCocone_diskCocone_jump_iff`: the same, for the cocones
  in the underlying ∞-category of the finite families of types.
* `FactorizationHomology.isDiskColimit_jump`: the value of the map of jumps at every manifold
  `M` is a colimit of the diagram of its values on the disks over `M`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FactorizationHomology

open IsFactorizationHomology LeftKanExtendedFromDisks

variable {n : ℕ} (P : Mfld.{0} n → Prop)
  (hP : ∀ ⦃M N : Mfld.{0} n⦄, (M ⟶ N) → P M → P N)

/-- The cocone that the map of jumps makes on the disks over `M` lies over the vertex `⟨1⟩` of
`N(Fin_*)`. -/
theorem diskCocone_comp_jump_comp_proj (M : Mfld.{0} n) :
    (diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.jump P hP) ≫ TypeFam.proj =
      SSet.const (NFin.pt 1) := by
  rw [Category.assoc, Category.assoc, MfldOp.jump_comp_proj, fibre_ι_comp, comp_const]

/-- The cocone that the map of jumps makes on the disks over `M`, as a cocone in the nerve of
the category of types. -/
noncomputable def jumpCocone (M : Mfld.{0} n) :
    (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ nerve Type :=
  Subcomplex.lift _ (range_le_fibre _ _ _ (diskCocone_comp_jump_comp_proj P hP M)) ≫
    TypeFam.underlyingIso.inv

/-- The cocone of jumps on the disks over `M`, viewed in the finite families of types, is the
tautological cocone on the disks over `M` followed by the map of jumps. -/
theorem jumpCocone_comp_hom_comp_ι (M : Mfld.{0} n) :
    (jumpCocone P hP M ≫ TypeFam.underlyingIso.hom) ≫ (underlying TypeFam.proj).ι =
      diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.jump P hP := by
  unfold jumpCocone
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι]

/-- A cocone in the underlying ∞-category of the finite families of types that is the
tautological cocone on the disks over `M` followed by the map of jumps is the cocone of jumps
on the disks over `M`. -/
theorem eq_jumpCocone_comp_hom {M : Mfld.{0} n}
    {h : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ (underlying TypeFam.proj : SSet.{1})}
    (he : h ≫ (underlying TypeFam.proj).ι =
      diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.jump P hP) :
    h = jumpCocone P hP M ≫ TypeFam.underlyingIso.hom := by
  rw [← cancel_mono (underlying TypeFam.proj).ι, he, jumpCocone_comp_hom_comp_ι]

/-- The cocone of jumps on the disks over `M` ends at the constant map at the type of truth
values. -/
theorem ι₁_jumpCocone (M : Mfld.{0} n) :
    ι₁ ≫ jumpCocone P hP M = SSet.const (nerveEquiv.symm (Prop : Type)) := by
  have h1 : ι₁ ≫ diskCocone n M = SSet.const (mfldVertex n M) := by
    change ι₁ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have e1 : ((ι₁ ≫ jumpCocone P hP M) ≫ TypeFam.underlyingIso.hom) ≫
      (underlying TypeFam.proj).ι = ι₁ ≫ ((jumpCocone P hP M ≫ TypeFam.underlyingIso.hom) ≫
        (underlying TypeFam.proj).ι) := by
    simp only [Category.assoc]
  have h2 : (ι₁ ≫ jumpCocone P hP M) ≫ TypeFam.underlyingIso.hom =
      SSet.const (nerveEquiv.symm (Prop : Type)) ≫ TypeFam.underlyingIso.hom := by
    rw [← cancel_mono (underlying TypeFam.proj).ι, e1, jumpCocone_comp_hom_comp_ι,
      ← Category.assoc, h1, const_comp, Category.assoc]
    have e2 : (SSet.const (nerveEquiv.symm (Prop : Type)) :
        (diskOver n M : SSet.{1}) ⟶ nerve Type) ≫
        (TypeFam.underlyingIso.hom ≫ (underlying TypeFam.proj).ι) =
        SSet.const (nerveEquiv.symm (TypeFam.single.obj Prop)) := const_comp _ _
    exact (congrArg SSet.const (MfldOp.jump_app_pt P hP M)).trans e2.symm
  exact (cancel_mono TypeFam.underlyingIso.hom).1 h2

/-- The leg of the cocone of jumps at the disk over `M` given by an embedding of `D` in `M` is
the jump of the property from `D` to `M`. -/
theorem jumpCocone_app_diskVertex {D M : Mfld.{0} n} (φ : D ⟶ M)
    (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) :
    (jumpCocone P hP M).app _
      (((diskOver n M : SSet.{1}).σ 0 (diskVertex φ hD), SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((diskOver n M : SSet.{1}) ⊗ Δ[1]) _⦋1⦌) =
      ComposableArrows.mk₁ ((Mfld.jump P hP).map φ) :=
  TypeFam.underlyingIso_inv_app_eq _ _
    ((congrArg (fun z => (MfldOp.jump P hP).app _ ((underlying (MfldOp.proj n)).ι.app _ z))
      (diskCocone_app_diskVertex φ hD)).trans (MfldOp.jump_app_ofNerve_app_mk₁ P hP φ))

/-- Let no finite disjoint union of Euclidean spaces have the property `P`.  The cocone of
jumps on the disks over `M` is a colimit cocone exactly when `M` does not have the property.
If `M` has it, every leg is the constant map at `True`, and the identity of the set of truth
values and its constant map at `True` agree after every leg.  If `M` does not have it, every
leg is an identity, and every disk over `M` receives an edge from the empty disk. -/
theorem isColimitCocone_jumpCocone_iff
    (hdisk : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → ¬ P D)
    (M : Mfld.{0} n) :
    IsColimitCocone (jumpCocone P hP M) (nerveEquiv.symm (Prop : Type)) ↔ ¬ P M := by
  obtain ⟨a, α, ha, hα, hcompat⟩ :=
    exists_legs_of_cocone (jumpCocone P hP M) rfl _ (ι₁_jumpCocone P hP M)
  obtain rfl : Prop = a := nerveEquiv.symm.injective ha
  have key : ∀ {D : Mfld.{0} n} (φ : D ⟶ M) (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)),
      ∃ hA : nerveEquiv ((ι₀ ≫ jumpCocone P hP M).app _ (diskVertex φ hD)) = Prop,
        ∀ s, α (diskVertex φ hD) s = jumpMap P D M (cast hA s) := by
    intro D φ hD
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq
      ((hα (diskVertex φ hD)).symm.trans (jumpCocone_app_diskVertex P hP φ hD))
    exact ⟨hA, fun s => hx s⟩
  constructor
  · intro hcol hM
    have huniv := (isColimitCocone_nerve_iff_of_legs (jumpCocone P hP M) rfl
      (ι₁_jumpCocone P hP M) hα).1 hcol
    have htrue : ∀ (k : (diskOver n M : SSet.{1}) _⦋0⦌)
        (s : nerveEquiv ((ι₀ ≫ jumpCocone P hP M).app _ k)), α k s = True := by
      intro k s
      obtain ⟨D, φ, hD, rfl⟩ := exists_eq_diskVertex k
      obtain ⟨hA, hs⟩ := key φ hD
      exact (hs s).trans (propext ⟨fun _ => trivial, fun _ => Or.inr ⟨hM, hdisk D hD⟩⟩)
    obtain ⟨f, -, huniq⟩ := huniv Prop (fun k => α k ≫ ↾(fun s : Prop => s))
      (fun e => (Category.assoc _ _ _).symm.trans
        (congrArg (fun ψ => ψ ≫ ↾(fun s : Prop => s)) (hcompat e)))
    have h1 : (↾(fun s : Prop => s) : (Prop : Type) ⟶ Prop) = f := huniq _ fun k => rfl
    have h2 : (↾(fun _ : Prop => True) : (Prop : Type) ⟶ Prop) = f := huniq _ fun k =>
      ConcreteCategory.hom_ext _ _ fun s => (htrue k s).symm
    have h3 := congrArg (fun ψ : (Prop : Type) ⟶ Prop => ψ False) (h1.trans h2.symm)
    exact h3.mpr trivial
  · intro hM
    refine isColimitCocone_nerve_of_isIso_legs (jumpCocone P hP M) rfl (ι₁_jumpCocone P hP M) hα
      (fun k => ?_) (diskVertex (Mfld.emptyHom M) pt_empty_mem_diskOp) (fun k => ?_)
    · obtain ⟨D, φ, hD, rfl⟩ := exists_eq_diskVertex k
      obtain ⟨hA, hs⟩ := key φ hD
      have hs' : ∀ s, α (diskVertex φ hD) s = cast hA s := fun s =>
        (hs s).trans (propext ⟨fun h => h.elim id fun h => absurd h.1 hM, Or.inl⟩)
      refine (isIso_iff_bijective _).2 ⟨fun s t hst => ?_, fun t => ⟨cast hA.symm t, ?_⟩⟩
      · exact (cast_inj hA).1 ((hs' s).symm.trans (hst.trans (hs' t)))
      · exact (hs' _).trans (cast_cast_self hA hA.symm t)
    · obtain ⟨D, φ, hD, rfl⟩ := exists_eq_diskVertex k
      exact nonempty_edge_diskVertex_emptyHom φ hD

/-- Let no finite disjoint union of Euclidean spaces have the property `P`.  The cocone that
the map of jumps makes on the disks over `M` is a colimit cocone of the underlying ∞-category
of the finite families of types, with vertex the value of the map of jumps at `M`, exactly
when `M` does not have the property. -/
theorem exists_isColimitCocone_diskCocone_jump_iff
    (hdisk : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → ¬ P D)
    (M : Mfld.{0} n) :
    (∃ (h : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ (underlying TypeFam.proj : SSet.{1}))
      (x : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌),
      h ≫ (underlying TypeFam.proj).ι =
          diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.jump P hP ∧
        x.1 = (MfldOp.jump P hP).app _ (MfldOp.pt M) ∧ IsColimitCocone h x) ↔ ¬ P M := by
  have hiff := isColimitCocone_comp_iso_iff TypeFam.underlyingIso.hom (jumpCocone P hP M)
    (nerveEquiv.symm (Prop : Type))
  constructor
  · rintro ⟨h, x, he, hx, hcol⟩
    obtain rfl := eq_jumpCocone_comp_hom P hP he
    obtain rfl : x = TypeFam.underlyingIso.hom.app (op ⦋0⦌)
        (show (nerve Type) _⦋0⦌ from nerveEquiv.symm (Prop : Type)) :=
      Subtype.ext (hx.trans (MfldOp.jump_app_pt P hP M))
    exact (isColimitCocone_jumpCocone_iff P hP hdisk M).1 (hiff.1 hcol)
  · intro hM
    exact ⟨_, _, jumpCocone_comp_hom_comp_ι P hP M, (MfldOp.jump_app_pt P hP M).symm,
      hiff.2 ((isColimitCocone_jumpCocone_iff P hP hdisk M).2 hM)⟩

/-- Let no finite disjoint union of Euclidean spaces have the property `P`.  The value of the
map of jumps at every manifold `M`, the set of truth values, is a colimit of the diagram of
the values of the map of jumps on the disks over `M`, whether `M` has the property or not: on
disks the map of jumps is that of the property that never holds, which is a left Kan extension
of its restriction to disks. -/
theorem isDiskColimit_jump
    (hdisk : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → ¬ P D)
    (M : Mfld.{0} n) :
    IsDiskColimit n TypeFam.proj ((DiskOp.{0} n).ι ≫ MfldOp.jump P hP) M
      ((MfldOp.jump P hP).app _ (MfldOp.pt M)) := by
  obtain ⟨h, x, he, hx, hcol⟩ := (exists_isColimitCocone_diskCocone_jump_iff
    (fun _ : Mfld.{0} n => False) (fun _ _ _ h => h) (fun _ _ h => h) M).2 not_false
  refine ⟨h, x, ?_, hx.trans ((MfldOp.jump_app_pt _ _ M).trans (MfldOp.jump_app_pt P hP M).symm),
    hcol⟩
  have h1 : ι₀ ≫ diskCocone n M = (diskOver n M).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  rw [he, ← Category.assoc, h1, MfldOp.ι_comp_jump_eq P hP hdisk]
  rfl

end FactorizationHomology
