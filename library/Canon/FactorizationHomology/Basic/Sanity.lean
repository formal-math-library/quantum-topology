/-
Tests for disk algebras, homology theories, factorization homology and restriction to disks.
-/
import Canon.FactorizationHomology.Basic
import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.FactorizationHomology.Excision.Sanity
import Canon.FactorizationHomology.MfldOperad.Sanity
import Canon.FactorizationHomology.Models.ComponentsMonoidal
import Canon.FactorizationHomology.Models.ComponentsProduct
import Canon.FactorizationHomology.Models.ComponentsProductFold
import Canon.FactorizationHomology.Models.ComponentsProductKan
import Canon.FactorizationHomology.Models.ComponentsTensor
import Canon.FactorizationHomology.Models.ComponentsValue
import Canon.FactorizationHomology.Models.Defect
import Canon.FactorizationHomology.Models.DefectKan
import Canon.FactorizationHomology.Models.DiskEdges
import Canon.FactorizationHomology.Models.DiskValue
import Canon.FactorizationHomology.Models.InvariantDisks
import Canon.FactorizationHomology.Models.RestrictionSets
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.StronglyInitial.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.FactorizationHomology.DimensionZero
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Tests for factorization homology

The restriction functor from homology theories to disk algebras exists in every dimension and
for every symmetric monoidal ∞-category of values (`exists_isDiskRestriction`).

A disk algebra is more than a map over the nerve of pointed finite sets: with values in truth
values the restriction to disks of the property that every manifold has is such a map and
underlies no disk algebra (`AlgDisk.not_exists_toHom_eq_ι_comp_ofInvariant_true`).

* The section `Deloop` has values in the symmetric monoidal groupoid of an abelian group, whose
  tensor product is not the coproduct when the group is that of the integers: there every
  homology theory computes the factorization homology of its restriction to disks.
* The section `Tautological` has the tautological disk algebra: the identity of `n`-disks, with
  values in `n`-disks under disjoint union.
* The section `Commutative` has the disk algebras of commutative algebras, restricted along
  connected components.
* The section `DiskValue` has the value on disks: for a target whose underlying ∞-category is the
  nerve of a category, and every disk algebra `A`, the factorization homology of a finite disjoint
  union `D` of Euclidean spaces is `A(D)`.
* The section `CommutativeMonoid` has values in sets with the cartesian product: a commutative
  monoid `A` is a disk algebra there, whose multiplication is the addition of `A`, and
  `M ↦ (π₀ M →₀ A)` is a homology theory that computes its factorization homology on every
  manifold; every factorization homology of a manifold `M` with these coefficients is
  `π₀ M →₀ A`, which is `A` for the circle and has `q ^ m` elements on `m` copies of `ℝ^n` when
  `A` has `q` elements.  For a collar-gluing the value of this homology theory on the manifold is
  the relative tensor product of its values on the two pieces over its value on the collar
  (`HomologyTheory.toHom_app_pt_eq_and_isFinsuppRelTensorAt`), and not their pushout
  (`HomologyTheory.toHom_app_pt_eq_and_not_isFinsuppPushoutAt`), through the maps that it gives
  on embeddings, the pushforwards (`HomologyTheory.toHom_app_edge_eq_mapDomain`).
-/

namespace FactorizationHomology

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open InfinityCat.SymmetricMonoidalSanity (vertex_mem_funTensor_iff)

section General

variable (n : ℕ) {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1})

/-- A colimit of the diagram of the disks over a manifold is an object of the underlying
∞-category of `V`. -/
theorem IsFactorizationHomology.IsDiskColimit.mem_underlying
    {A : (DiskOp.{u} n : SSet.{u+1}) ⟶ V} {M : Mfld.{u} n} {x : V _⦋0⦌}
    (h : IsFactorizationHomology.IsDiskColimit n q A M x) :
    x ∈ (underlying q).obj (op ⦋0⦌) := by
  obtain ⟨-, x', -, rfl, -⟩ := h
  exact x'.2

/-- There is a disk over every manifold: the empty manifold embeds in it. -/
theorem IsFactorizationHomology.nonempty_diskOver (M : Mfld.{u} n) :
    Nonempty ((IsFactorizationHomology.diskOver n M : SSet.{u+1}) _⦋0⦌) := by
  have hsub : Subsingleton (Mfld.empty.{u} n) := ⟨fun a => PEmpty.elim a⟩
  let g : Mfld.empty.{u} n ⟶ M :=
    ⟨⟨fun x => PEmpty.elim x, continuous_iff_continuousAt.2 fun x => PEmpty.elim x⟩,
      Topology.IsEmbedding.of_subsingleton _⟩
  obtain ⟨k, -⟩ := exists_diskOver_of_hom g pt_empty_mem_diskOp
  exact ⟨k⟩

variable [IsSymmetricMonoidal q]

/-- A factorization homology is an object of the underlying ∞-category of `V`: it lies over
`⟨1⟩`. -/
theorem IsFactorizationHomology.app_comp_eq {A : (AlgDisk n q).obj _⦋0⦌} {M : Mfld.{u} n}
    {F : MfldOp.{u} n ⟶ V} (h : IsFactorizationHomology n q A M F) :
    q.app _ (F.app _ (MfldOp.pt M)) = NFin.pt 1 :=
  (vertex_mem_fibre_iff _ _ _).1 (IsFactorizationHomology.IsDiskColimit.mem_underlying n q h)

/-- Whether a functor computes a factorization homology at `M` depends only on its value at
`M`. -/
theorem isFactorizationHomology_congr (A : (AlgDisk n q).obj _⦋0⦌) (M : Mfld.{u} n)
    {F G : MfldOp.{u} n ⟶ V} (h : F.app _ (MfldOp.pt M) = G.app _ (MfldOp.pt M)) :
    IsFactorizationHomology n q A M F ↔ IsFactorizationHomology n q A M G := by
  unfold IsFactorizationHomology
  rw [h]

/-- Property: factorization homology is unique up to equivalence.  If two functors `F` and `G`
compute a factorization homology of the manifold `M` with coefficients in the disk algebra `A`,
then their values at `M` are joined by an invertible edge of `V`: both are vertices of colimit
cocones on the same diagram, and an edge between two strongly initial vertices is invertible. -/
theorem IsFactorizationHomology.exists_isInvertibleEdge {A : (AlgDisk n q).obj _⦋0⦌}
    {M : Mfld.{u} n} {F G : MfldOp.{u} n ⟶ V} (hF : IsFactorizationHomology n q A M F)
    (hG : IsFactorizationHomology n q A M G) :
    ∃ e : Edge (F.app _ (MfldOp.pt M)) (G.app _ (MfldOp.pt M)), IsInvertibleEdge e := by
  obtain ⟨h, x, hd, hx, hcol⟩ := hF
  obtain ⟨h', y, hd', hy, hcol'⟩ := hG
  have hp : ι₀ ≫ h = ι₀ ≫ h' := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc, hd, hd']
  obtain ⟨e, he⟩ := hcol.exists_isInvertibleEdge hcol' hp
  have he' := he.map (underlying q).ι
  revert he'
  generalize e.map (underlying q).ι = b
  revert b
  change ∀ b : Edge x.1 y.1, IsInvertibleEdge b → _
  rw [hx, hy]
  exact fun b hb => ⟨b, hb⟩

/-- The map underlying a disk algebra is a symmetric monoidal functor from `n`-disks to `V`,
for the structure map of disks restricted from that of manifolds. -/
theorem AlgDisk.isSymMonFunctor_toHom (A : (AlgDisk n q).obj _⦋0⦌) :
    IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q (AlgDisk.toHom n q A) :=
  (vertex_mem_fullSubcomplex_iff _).1 A.2.2

/-- A disk algebra lies over the nerve of pointed finite sets: it sends a family of `k` disks
to an object of `V` over `⟨k⟩`. -/
theorem AlgDisk.toHom_comp_eq (A : (AlgDisk n q).obj _⦋0⦌) :
    AlgDisk.toHom n q A ≫ q = (DiskOp.{u} n).ι ≫ MfldOp.proj n :=
  (AlgDisk.isSymMonFunctor_toHom n q A).1

/-- Every symmetric monoidal functor from `n`-disks to `V` underlies a disk algebra. -/
theorem AlgDisk.exists_toHom_eq {G : (DiskOp.{u} n : SSet.{u+1}) ⟶ V}
    (hG : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q G) :
    ∃ A : (AlgDisk n q).obj _⦋0⦌, AlgDisk.toHom n q A = G :=
  ⟨⟨homVertexEquiv _ _ G, (vertex_mem_funTensor_iff _ _ _).2 hG⟩,
    Equiv.symm_apply_apply _ _⟩

/-- A disk algebra is determined by its underlying map. -/
theorem AlgDisk.toHom_injective : Function.Injective (AlgDisk.toHom n q) :=
  fun _ _ h => Subtype.ext ((homVertexEquiv _ V).symm.injective h)

/-- Non-example: a constant map from `n`-disks to `V` underlies no disk algebra.  A disk
algebra sends the empty family of disks to an object over `⟨0⟩` and Euclidean space to an
object over `⟨1⟩`. -/
theorem AlgDisk.not_exists_toHom_eq_const (v : V _⦋0⦌) :
    ¬ ∃ A : (AlgDisk n q).obj _⦋0⦌, AlgDisk.toHom n q A = SSet.const v := by
  rintro ⟨A, hA⟩
  have h := AlgDisk.toHom_comp_eq n q A
  rw [hA, const_comp] at h
  let e : (MfldOp.{u} n) _⦋0⦌ :=
    (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app _ (nerveEquiv.symm ⟨0, Fin.elim0⟩)
  have he : e ∈ (DiskOp.{u} n).obj (op ⦋0⦌) := mem_diskOp_of_family_eq_zero e rfl
  have h0 : q.app _ v = (MfldOp.proj n).app _ e :=
    (InfinityCat.const_app_vertex _ _).symm.trans (congrArg
      (fun φ : (DiskOp.{u} n : SSet.{u+1}) ⟶ NFin.{u+1} => φ.app (op ⦋0⦌) ⟨e, he⟩) h)
  have h1 : q.app _ v = (MfldOp.proj n).app _ (MfldOp.pt (Mfld.euclidean n)) :=
    (InfinityCat.const_app_vertex _ _).symm.trans (congrArg
      (fun φ : (DiskOp.{u} n : SSet.{u+1}) ⟶ NFin.{u+1} =>
        φ.app (op ⦋0⦌) ⟨MfldOp.pt (Mfld.euclidean n), pt_euclidean_mem_diskOp⟩) h)
  rw [MfldOp.proj_app_vertex] at h0
  rw [MfldOp.proj_app_pt] at h1
  have h01 : (0 : ℕ) = 1 := NFin.pt_injective (h0.symm.trans h1)
  exact absurd h01 (by decide)

/-- The map underlying a homology theory is a symmetric monoidal functor from finitary
`n`-manifolds to `V`. -/
theorem HomologyTheory.isSymMonFunctor_toHom (F : (HomologyTheory n q).obj _⦋0⦌) :
    IsSymMonFunctor (MfldOp.proj n) q (HomologyTheory.toHom n q F) :=
  (vertex_mem_fullSubcomplex_iff _).1 F.1.2.2

/-- The map underlying a homology theory satisfies ⊗-excision. -/
theorem HomologyTheory.isExcisive_toHom (F : (HomologyTheory n q).obj _⦋0⦌) :
    IsExcisive n q (HomologyTheory.toHom n q F) :=
  (vertex_mem_fullSubcomplex_iff _).1 F.2

/-- A homology theory lies over the nerve of pointed finite sets: it sends a family of `k`
manifolds to an object of `V` over `⟨k⟩`. -/
theorem HomologyTheory.toHom_comp_proj (F : (HomologyTheory n q).obj _⦋0⦌) :
    HomologyTheory.toHom n q F ≫ q = MfldOp.proj n :=
  (HomologyTheory.isSymMonFunctor_toHom n q F).1

/-- Every symmetric monoidal functor from finitary `n`-manifolds to `V` that satisfies
⊗-excision underlies a homology theory. -/
theorem HomologyTheory.exists_toHom_eq_of_isExcisive {G : MfldOp.{u} n ⟶ V}
    (hG : IsSymMonFunctor (MfldOp.proj n) q G) (hE : IsExcisive n q G) :
    ∃ F : (HomologyTheory n q).obj _⦋0⦌, HomologyTheory.toHom n q F = G :=
  ⟨⟨⟨homVertexEquiv _ _ G, (vertex_mem_funTensor_iff _ _ _).2 hG⟩,
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsExcisive n q ((homVertexEquiv _ _).symm (homVertexEquiv _ _ G))
      rwa [Equiv.symm_apply_apply])⟩, Equiv.symm_apply_apply _ _⟩

/-- Property, for every target: a homology theory sends an empty manifold to a unit object of
`V`, the target of a coCartesian edge of `V` whose source lies over `⟨0⟩`. -/
theorem HomologyTheory.exists_isCoCartesianEdge_toHom_app_pt_of_isEmpty
    (F : (HomologyTheory n q).obj _⦋0⦌) (M : Mfld.{u} n) [IsEmpty M] :
    ∃ e : V _⦋1⦌, IsCoCartesianEdge q e ∧
      V.δ 0 e = (HomologyTheory.toHom n q F).app _ (MfldOp.pt M) ∧
      q.app _ (V.δ 1 e) = NFin.pt 0 :=
  (HomologyTheory.isExcisive_toHom n q F).exists_isCoCartesianEdge_app_pt_of_isEmpty M

/-- Property, for every target: a homology theory sends a disjoint union to a tensor product.
For two manifolds `M` and `N`, the objects `F(M)` and `F(N)` of `V` have `F(M ⊔ N)` as a tensor
product: there is an object of `V` over `⟨2⟩` with coCartesian edges to `F(M)` over `ρ¹`, to
`F(N)` over `ρ²`, and to `F(M ⊔ N)` over the map `⟨2⟩ → ⟨1⟩` that sends both points to the
point. -/
theorem HomologyTheory.isTensorProductOf_toHom_app_pt_sum
    (F : (HomologyTheory n q).obj _⦋0⦌) (M N : Mfld.{u} n) :
    IsTensorProductOf q ((HomologyTheory.toHom n q F).app _ (MfldOp.pt M))
      ((HomologyTheory.toHom n q F).app _ (MfldOp.pt N))
      ((HomologyTheory.toHom n q F).app _ (MfldOp.pt ⟨TopCat.of (M ⊕ N), M.2.sum N.2⟩)) :=
  (HomologyTheory.isExcisive_toHom n q F).isTensorProductOf_app_pt_sum M N

/-- A homology theory is determined by its underlying map. -/
theorem HomologyTheory.toHom_injective : Function.Injective (HomologyTheory.toHom n q) :=
  fun _ _ h => Subtype.ext (Subtype.ext ((homVertexEquiv _ V).symm.injective h))

/-- There is at most one restriction functor from homology theories to disk algebras. -/
theorem IsDiskRestriction.unique {ev ev' : HomologyTheory n q ⟶ AlgDisk n q}
    (h : IsDiskRestriction n q ev) (h' : IsDiskRestriction n q ev') : ev = ev' := by
  apply InducedCategory.hom_ext
  exact (cancel_mono (Subcomplex.ι _)).1 (h.trans h'.symm)

/-- Precomposition with a map `f` sends the vertex of a map `F` to the vertex of `f ≫ F`. -/
theorem pre_app_homVertexEquiv {X Y W : SSet.{u}} (f : X ⟶ Y) (F : Y ⟶ W) :
    ((MonoidalClosed.pre f).app W).app _ (homVertexEquiv Y W F) = homVertexEquiv X W (f ≫ F) :=
  rfl

/-- A restriction functor sends a homology theory `F` to the disk algebra `F ∘ ι`. -/
theorem IsDiskRestriction.toHom_app {ev : HomologyTheory n q ⟶ AlgDisk n q}
    (h : IsDiskRestriction n q ev) (F : (HomologyTheory n q).obj _⦋0⦌) :
    AlgDisk.toHom n q (ev.hom.app _ F) = (DiskOp.{u} n).ι ≫ HomologyTheory.toHom n q F := by
  have h1 : (ev.hom.app _ F).1 =
      ((MonoidalClosed.pre (DiskOp.{u} n).ι).app V).app _ F.1.1 :=
    congrArg (fun φ => φ.app (op ⦋0⦌) F) h
  obtain ⟨G, hG⟩ := (homVertexEquiv (MfldOp.{u} n) V).surjective F.1.1
  change (homVertexEquiv _ V).symm (ev.hom.app _ F).1 =
    (DiskOp.{u} n).ι ≫ (homVertexEquiv _ V).symm F.1.1
  rw [h1, ← hG, pre_app_homVertexEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A restriction functor from homology theories to disk algebras exists exactly when the
restriction to disks of every homology theory is a symmetric monoidal functor from disks. -/
theorem exists_isDiskRestriction_iff :
    (∃ ev : HomologyTheory n q ⟶ AlgDisk n q, IsDiskRestriction n q ev) ↔
      ∀ F : (HomologyTheory n q).obj _⦋0⦌,
        IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
          ((DiskOp.{u} n).ι ≫ HomologyTheory.toHom n q F) := by
  constructor
  · rintro ⟨ev, h⟩ F
    rw [← IsDiskRestriction.toHom_app n q h F]
    exact AlgDisk.isSymMonFunctor_toHom n q _
  · intro h
    have hle : Subcomplex.range ((InfinityCat.fullSubcomplex
          (FunTensor (MfldOp.proj.{u} n) q : SSet.{u+1})
          {F | IsExcisive n q ((homVertexEquiv (MfldOp.{u} n) V).symm F.1)}).ι ≫
        (FunTensor (MfldOp.proj.{u} n) q).ι ≫
          (MonoidalClosed.pre (DiskOp.{u} n).ι).app V) ≤
        FunTensor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q := by
      refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
      · have h3 : (FunTensor (MfldOp.proj.{u} n) q).ι ≫ (ihom (MfldOp.{u} n)).map q =
            SSet.const (homVertexEquiv _ _ (MfldOp.proj.{u} n)) := by
          change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
          rw [Category.assoc, fibre_ι_comp, comp_const]
          rfl
        rw [Category.assoc, Category.assoc, ← (MonoidalClosed.pre (DiskOp.{u} n).ι).naturality q,
          ← Category.assoc (FunTensor (MfldOp.proj.{u} n) q).ι, h3, const_comp, comp_const]
        rfl
      · obtain ⟨G, hG⟩ := (homVertexEquiv (MfldOp.{u} n) V).surjective y.1.1
        have hy := h y
        change IsSymMonFunctor _ q ((DiskOp.{u} n).ι ≫ (homVertexEquiv _ V).symm y.1.1) at hy
        change IsSymMonFunctor _ q ((homVertexEquiv _ V).symm
          (((MonoidalClosed.pre (DiskOp.{u} n).ι).app V).app _ y.1.1))
        rw [← hG, Equiv.symm_apply_apply] at hy
        rw [← hG, pre_app_homVertexEquiv, Equiv.symm_apply_apply]
        exact hy
    exact ⟨ObjectProperty.homMk (Subcomplex.lift _ hle), Subcomplex.lift_ι _ hle⟩

/-- A restriction functor from homology theories to disk algebras exists, whatever the
symmetric monoidal ∞-category of values, as soon as the inclusion of disks in manifolds is a
symmetric monoidal functor: the restriction to disks of a symmetric monoidal functor is then
symmetric monoidal. -/
theorem exists_isDiskRestriction_of_isSymMonFunctor_ι
    (hι : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) (MfldOp.proj n)
      (DiskOp.{u} n).ι) :
    ∃ ev : HomologyTheory n q ⟶ AlgDisk n q, IsDiskRestriction n q ev :=
  (exists_isDiskRestriction_iff n q).2 fun F =>
    ⟨by rw [Category.assoc, HomologyTheory.toHom_comp_proj], fun e he =>
      (HomologyTheory.isSymMonFunctor_toHom n q F).2 _ (hι.2 e he)⟩

/-- A restriction functor from homology theories to disk algebras exists in every dimension,
whatever the symmetric monoidal ∞-category of values: the inclusion of disks in manifolds is a
symmetric monoidal functor, so the restriction to disks of a symmetric monoidal functor on
manifolds is a symmetric monoidal functor on disks. -/
theorem exists_isDiskRestriction :
    ∃ ev : HomologyTheory n q ⟶ AlgDisk n q, IsDiskRestriction n q ev :=
  exists_isDiskRestriction_of_isSymMonFunctor_ι n q (isSymMonFunctor_diskOp_ι n)

/-- Example: in dimension `0` every finitary manifold is a finite set of points, hence a disk,
and there is a restriction functor from homology theories to disk algebras, whatever the
symmetric monoidal ∞-category of values. -/
theorem exists_isDiskRestriction_zero :
    ∃ ev : HomologyTheory 0 q ⟶ AlgDisk 0 q, IsDiskRestriction 0 q ev := by
  rw [exists_isDiskRestriction_iff]
  intro F
  obtain ⟨h1, h2⟩ := HomologyTheory.isSymMonFunctor_toHom 0 q F
  exact ⟨by rw [Category.assoc, h1], fun e he =>
    h2 _ (isCoCartesianEdge_ι_of_eq_top _ _ diskOp_zero_eq_top e he)⟩

end General

section Trivial

variable (n : ℕ)

/-- Every map over the nerve of pointed finite sets is a symmetric monoidal functor to the
identity of that nerve. -/
theorem isSymMonFunctor_id_right {C : SSet.{u}} (p : C ⟶ NFin.{u}) :
    IsSymMonFunctor p (𝟙 NFin.{u}) p :=
  ⟨Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩

/-- Example: the one-point symmetric monoidal ∞-category, presented by the identity of
`N(Fin_*)`, has a disk algebra. -/
theorem AlgDisk.nonempty_algebra_id : Nonempty ((AlgDisk n (𝟙 NFin.{u+1})).obj _⦋0⦌) :=
  (AlgDisk.exists_toHom_eq n (𝟙 NFin.{u+1}) (isSymMonFunctor_id_right _)).nonempty

/-- The only disk algebra in the one-point symmetric monoidal ∞-category is the structure map
of disks. -/
theorem AlgDisk.toHom_id (A : (AlgDisk n (𝟙 NFin.{u+1})).obj _⦋0⦌) :
    AlgDisk.toHom n (𝟙 NFin.{u+1}) A = (DiskOp.{u} n).ι ≫ MfldOp.proj n :=
  (Category.comp_id _).symm.trans (AlgDisk.toHom_comp_eq n (𝟙 NFin.{u+1}) A)

/-- Example: the one-point symmetric monoidal ∞-category has a homology theory, the zero
theory. -/
theorem HomologyTheory.nonempty_theory_id :
    Nonempty ((HomologyTheory n (𝟙 NFin.{u+1})).obj _⦋0⦌) :=
  (HomologyTheory.exists_toHom_eq_of_isExcisive n (𝟙 NFin.{u+1}) (isSymMonFunctor_id_right _)
    (isExcisive_proj n)).nonempty

/-- The only homology theory with values in the one-point symmetric monoidal ∞-category is
the structure map of manifolds. -/
theorem HomologyTheory.toHom_id (F : (HomologyTheory n (𝟙 NFin.{u+1})).obj _⦋0⦌) :
    HomologyTheory.toHom n (𝟙 NFin.{u+1}) F = MfldOp.proj.{u} n :=
  (Category.comp_id _).symm.trans (HomologyTheory.toHom_comp_proj n (𝟙 NFin.{u+1}) F)

/-- Example: in the one-point symmetric monoidal ∞-category the structure map of manifolds
computes, at every manifold, a factorization homology with coefficients in the one disk
algebra. -/
theorem isFactorizationHomology_id (A : (AlgDisk n (𝟙 NFin.{u+1})).obj _⦋0⦌) (M : Mfld.{u} n) :
    IsFactorizationHomology n (𝟙 NFin.{u+1}) A M (MfldOp.proj.{u} n) := by
  unfold IsFactorizationHomology
  rw [AlgDisk.toHom_id, MfldOp.proj_app_pt]
  have hc : (SSet.const (NFin.pt 1) :
      (IsFactorizationHomology.diskOver n M : SSet.{u+1}) ⊗ Δ[1] ⟶ NFin.{u+1}) ≫
      𝟙 NFin.{u+1} = SSet.const (NFin.pt 1) := Category.comp_id _
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hc),
    ⟨NFin.pt 1, (vertex_mem_fibre_iff _ _ _).2 rfl⟩, ?_, rfl,
    isColimitCocone_of_obj_subsingleton (subsingleton_fibre_id _) _ _⟩
  rw [Subcomplex.lift_ι, comp_const, fromPreimage_comp_proj]
  rfl

/-- Example: for the one-point symmetric monoidal ∞-category there is a restriction functor
from homology theories to disk algebras. -/
theorem exists_isDiskRestriction_id :
    ∃ ev : HomologyTheory n (𝟙 NFin.{u+1}) ⟶ AlgDisk n (𝟙 NFin.{u+1}),
      IsDiskRestriction n (𝟙 NFin.{u+1}) ev := by
  have hι : (FunTensor (MfldOp.proj.{u} n) (𝟙 NFin.{u+1})).ι =
      SSet.const (homVertexEquiv _ _ (MfldOp.proj.{u} n)) := by
    have h2 := fibre_ι_comp ((ihom (MfldOp.{u} n)).map (𝟙 NFin.{u+1}))
      (homVertexEquiv _ _ (MfldOp.proj.{u} n))
    have h3 : (FunTensor (MfldOp.proj.{u} n) (𝟙 NFin.{u+1})).ι ≫
        (ihom (MfldOp.{u} n)).map (𝟙 NFin.{u+1}) =
        SSet.const (homVertexEquiv _ _ (MfldOp.proj.{u} n)) := by
      change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
      rw [Category.assoc, h2, comp_const]
      rfl
    rwa [CategoryTheory.Functor.map_id, Category.comp_id] at h3
  have hr : ∀ {X : SSet.{u+1}}
      (j : X ⟶ (FunTensor (MfldOp.proj.{u} n) (𝟙 NFin.{u+1}) : SSet.{u+1})),
      j ≫ (FunTensor (MfldOp.proj.{u} n) (𝟙 NFin.{u+1})).ι ≫
        (MonoidalClosed.pre (DiskOp.{u} n).ι).app NFin.{u+1} =
      SSet.const (homVertexEquiv _ _ ((DiskOp.{u} n).ι ≫ MfldOp.proj n)) := by
    intro X j
    rw [hι, const_comp, comp_const]
    rfl
  have hle : Subcomplex.range ((InfinityCat.fullSubcomplex
        (FunTensor (MfldOp.proj.{u} n) (𝟙 NFin.{u+1}) : SSet.{u+1})
        {F | IsExcisive n (𝟙 NFin.{u+1})
          ((homVertexEquiv (MfldOp.{u} n) NFin.{u+1}).symm F.1)}).ι ≫
      (FunTensor (MfldOp.proj.{u} n) (𝟙 NFin.{u+1})).ι ≫
        (MonoidalClosed.pre (DiskOp.{u} n).ι).app NFin.{u+1}) ≤
      FunTensor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) (𝟙 NFin.{u+1}) := by
    rw [hr]
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun y => ?_)
    · rw [CategoryTheory.Functor.map_id, Category.comp_id]
    · have hs : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) (𝟙 NFin.{u+1})
          ((homVertexEquiv (DiskOp.{u} n : SSet.{u+1}) NFin.{u+1}).symm
            (homVertexEquiv _ _ ((DiskOp.{u} n).ι ≫ MfldOp.proj n))) := by
        rw [Equiv.symm_apply_apply]
        exact isSymMonFunctor_id_right _
      exact hs
  exact ⟨ObjectProperty.homMk (Subcomplex.lift _ hle), Subcomplex.lift_ι _ hle⟩

end Trivial

section TruthValues

variable (n : ℕ)

/-- Example: with values in truth values, where the tensor product is disjunction, the property
of being non-empty is a homology theory: a disjoint union is non-empty exactly when one of its
members is, and a non-empty manifold glued from two pieces has a non-empty piece. -/
theorem HomologyTheory.exists_toHom_eq_ofInvariant_nonempty :
    ∃ F : (HomologyTheory n PropFam.proj.{u+1}).obj _⦋0⦌,
      HomologyTheory.toHom n PropFam.proj F =
        MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
          fun _ _ g h => h.map fun x => g.1 x :=
  HomologyTheory.exists_toHom_eq_of_isExcisive n PropFam.proj
    (isSymMonFunctor_ofInvariant _ _ fun _ _ _ _ ⟨⟨i, x⟩⟩ => ⟨i.1, i.2, ⟨x⟩⟩)
    (isExcisive_ofInvariant_nonempty n)

/-- Example: the restriction to disks of the property of being non-empty is a disk algebra in
truth values. -/
theorem AlgDisk.exists_toHom_eq_ι_comp_ofInvariant_nonempty :
    ∃ A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌,
      AlgDisk.toHom n PropFam.proj A =
        (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
          fun _ _ g h => h.map fun x => g.1 x :=
  AlgDisk.exists_toHom_eq n PropFam.proj
    (isSymMonFunctor_ι_comp_ofInvariant _ _
      fun _ _ _ _ ⟨⟨i, x⟩⟩ => ⟨i.1, i.2, ⟨x⟩⟩)

/-- Non-example: the restriction to disks of the property that every manifold has is a map to
truth values over the nerve of pointed finite sets that underlies no disk algebra.  A disk
algebra sends the coCartesian edge from the empty family of disks to a one-member family, over
the map `⟨0⟩ → ⟨1⟩`, to a coCartesian edge, whose target is the empty disjunction "false"; the
map of this property sends every one-member family to "true".  So a disk algebra is more than
a map over the nerve of pointed finite sets. -/
theorem AlgDisk.not_exists_toHom_eq_ι_comp_ofInvariant_true :
    ¬ ∃ A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌,
      AlgDisk.toHom n PropFam.proj A =
        (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant (fun _ : Mfld.{u} n => True)
          fun _ _ _ _ => trivial := by
  rintro ⟨A, hA⟩
  have hs := AlgDisk.isSymMonFunctor_toHom n PropFam.proj A
  rw [hA] at hs
  let x₀ : (MfldOp.{u} n) _⦋0⦌ :=
    (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app _ (nerveEquiv.symm ⟨0, Fin.elim0⟩)
  have hx₀ : x₀ ∈ (DiskOp.{u} n).obj (op ⦋0⦌) := mem_diskOp_of_family_eq_zero x₀ rfl
  let α : FinPtd.of.{u+1} 0 ⟶ FinPtd.of 1 := fun i => i.elim0
  obtain ⟨e, he1, he2, he3⟩ := exists_isCoCartesianEdge_diskOp_of_δ_eq ⟨x₀, hx₀⟩
    (ComposableArrows.mk₁ α) (by apply nerveEquiv.injective; rfl)
  let G := MfldOp.ofInvariant (fun _ : Mfld.{u} n => True) fun _ _ _ _ => trivial
  have h4 : IsCoCartesianEdge PropFam.proj.{u+1} (G.app _ e.1) := hs.2 e he3
  have h1 : nerveEquiv ((nerve PropFam.{u+1}).δ 1 (G.app _ e.1)) =
      PropFam.of (fun i : Fin 0 => i.elim0) := by
    have hδ : (MfldOp.{u} n).δ 1 e.1 = x₀ := congrArg Subtype.val he1
    rw [← SSet.δ_naturality_apply G 1 e.1, hδ]
    exact (congrArg nerveEquiv (MfldOp.ofInvariant_app_vertex _ _ _)).trans
      (congrArg PropFam.of (funext fun i => i.elim0))
  have hp : PropFam.proj.{u+1}.app _ (G.app _ e.1) = ComposableArrows.mk₁ α := by
    have := congrArg (fun φ : MfldOp.{u} n ⟶ NFin.{u+1} => φ.app _ e.1)
      (MfldOp.ofInvariant_comp_proj (fun _ : Mfld.{u} n => True) fun _ _ _ _ => trivial)
    exact this.trans he2
  have key := PropFam.δ_zero_eq_of_isCoCartesianEdge α _ _ h1 hp h4
  rw [← SSet.δ_naturality_apply G 0 e.1, ← MfldOp.ofNerve_app_family ((MfldOp.{u} n).δ 0 e.1),
    MfldOp.ofInvariant_app_vertex, Equiv.apply_symm_apply] at key
  have hcard : (MfldOp.family ((MfldOp.{u} n).δ 0 e.1)).1 = 1 :=
    congrArg (fun X : PropFam.{u+1} => X.card) key
  have hany : ((MfldOp.Fam.invariantFunctor (fun _ : Mfld.{u} n => True)
      fun _ _ _ _ => trivial).obj (MfldOp.family ((MfldOp.{u} n).δ 0 e.1))).any :=
    ⟨⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hcard.symm⟩, trivial⟩
  rw [key] at hany
  obtain ⟨b, a, -⟩ := hany
  exact a.elim0

/-- Example: with values in truth values, the property that no manifold has is a homology
theory, the zero theory. -/
theorem HomologyTheory.exists_toHom_eq_ofInvariant_false :
    ∃ F : (HomologyTheory n PropFam.proj.{u+1}).obj _⦋0⦌,
      HomologyTheory.toHom n PropFam.proj F =
        MfldOp.ofInvariant (fun _ : Mfld.{u} n => False) fun _ _ _ h => h :=
  HomologyTheory.exists_toHom_eq_of_isExcisive n PropFam.proj
    (isSymMonFunctor_ofInvariant _ _ fun _ _ _ _ h => h.elim)
    ((isExcisive_ofInvariant_iff _ _
      (isSymMonFunctor_ofInvariant _ _ fun _ _ _ _ h => h.elim)).2 fun _ _ _ _ _ _ h => h.elim)

/-- Non-example: with values in truth values, the property of a `1`-manifold of admitting no
injective continuous real function is a symmetric monoidal functor, but it is not a homology
theory: it does not satisfy ⊗-excision for the circle cut by its height function. -/
theorem HomologyTheory.isSymMonFunctor_and_not_exists_toHom_eq :
    IsSymMonFunctor (MfldOp.proj 1) PropFam.proj.{1}
        (MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
          fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩) ∧
      ¬ ∃ F : (HomologyTheory 1 PropFam.proj.{1}).obj _⦋0⦌,
        HomologyTheory.toHom 1 PropFam.proj F =
          MfldOp.ofInvariant (fun M : Mfld.{0} 1 => ¬ ∃ g : C(M, ℝ), Function.Injective g)
            fun _ _ e h ⟨g, hg⟩ => h ⟨g.comp e.1, hg.comp e.2.injective⟩ :=
  ⟨isSymMonFunctor_ofInvariant_noInjection 1, fun ⟨F, hF⟩ =>
    not_isExcisive_ofInvariant_noInjection (hF ▸ HomologyTheory.isExcisive_toHom 1 _ F)⟩

/-- Value: with values in truth values, a restriction functor sends the homology theory of
non-emptiness and the zero theory to different disk algebras: their restrictions to disks have
different values at Euclidean space. -/
theorem IsDiskRestriction.app_nonempty_ne_app_false
    {ev : HomologyTheory n PropFam.proj.{u+1} ⟶ AlgDisk n PropFam.proj.{u+1}}
    (h : IsDiskRestriction n PropFam.proj ev)
    (F₁ F₂ : (HomologyTheory n PropFam.proj.{u+1}).obj _⦋0⦌)
    (h₁ : HomologyTheory.toHom n PropFam.proj F₁ =
      MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M) fun _ _ g h => h.map fun x => g.1 x)
    (h₂ : HomologyTheory.toHom n PropFam.proj F₂ =
      MfldOp.ofInvariant (fun _ : Mfld.{u} n => False) fun _ _ _ h => h) :
    ev.hom.app _ F₁ ≠ ev.hom.app _ F₂ := by
  intro hne
  have e₁ := IsDiskRestriction.toHom_app n _ h F₁
  have e₂ := IsDiskRestriction.toHom_app n _ h F₂
  rw [h₁] at e₁
  rw [h₂, ← hne] at e₂
  have e := congrArg (fun φ : (DiskOp.{u} n : SSet.{u+1}) ⟶ nerve PropFam.{u+1} =>
    φ.app _ ⟨MfldOp.pt (Mfld.euclidean n), pt_euclidean_mem_diskOp⟩) (e₁.symm.trans e₂)
  have e' : (MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
      fun _ _ g h => h.map fun x => g.1 x).app _ (MfldOp.pt (Mfld.euclidean n)) =
      (MfldOp.ofInvariant (fun _ : Mfld.{u} n => False) fun _ _ _ h => h).app _
        (MfldOp.pt (Mfld.euclidean n)) := e
  rw [MfldOp.ofInvariant_app_pt, MfldOp.ofInvariant_app_pt] at e'
  have h1 := congrArg (fun X : PropFam.{u+1} => X.any) (nerveEquiv.symm.injective e')
  exact (h1.mp ⟨0, ⟨⟨0⟩⟩⟩).elim fun _ h => h

/-- Non-example: with values in truth values, no constant functor from homology theories to
disk algebras is a restriction functor: it sends the homology theory of non-emptiness and the
zero theory to the same disk algebra. -/
theorem not_isDiskRestriction_const (A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌) :
    ¬ IsDiskRestriction n PropFam.proj.{u+1} (ObjectProperty.homMk (SSet.const A)) := by
  intro h
  obtain ⟨F₁, h₁⟩ := HomologyTheory.exists_toHom_eq_ofInvariant_nonempty.{u} n
  obtain ⟨F₂, h₂⟩ := HomologyTheory.exists_toHom_eq_ofInvariant_false.{u} n
  exact IsDiskRestriction.app_nonempty_ne_app_false n h F₁ F₂ h₁ h₂ rfl

/-- Example: in dimension `0`, with values in truth values, there is a restriction functor
from homology theories to disk algebras, and it tells the homology theory of non-emptiness
from the zero theory. -/
theorem exists_isDiskRestriction_zero_app_ne :
    ∃ (ev : HomologyTheory 0 PropFam.proj.{u+1} ⟶ AlgDisk 0 PropFam.proj.{u+1})
      (F₁ F₂ : (HomologyTheory 0 PropFam.proj.{u+1}).obj _⦋0⦌),
      IsDiskRestriction 0 PropFam.proj ev ∧ ev.hom.app _ F₁ ≠ ev.hom.app _ F₂ := by
  obtain ⟨ev, h⟩ := exists_isDiskRestriction_zero PropFam.proj.{u+1}
  obtain ⟨F₁, h₁⟩ := HomologyTheory.exists_toHom_eq_ofInvariant_nonempty.{u} 0
  obtain ⟨F₂, h₂⟩ := HomologyTheory.exists_toHom_eq_ofInvariant_false.{u} 0
  exact ⟨ev, F₁, F₂, h, IsDiskRestriction.app_nonempty_ne_app_false 0 h F₁ F₂ h₁ h₂⟩

/-- Value: with coefficients in the disk algebra of non-emptiness, the factorization homology
of a manifold `M` is the truth value of "`M` is non-empty": the value at `M` of a functor `F`
is a factorization homology exactly when it is the one-member family of this truth value.
A non-empty manifold contains a chart, and a manifold that contains a non-empty disk is
non-empty. -/
theorem isFactorizationHomology_nonempty_iff (A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌)
    (hA : AlgDisk.toHom n PropFam.proj A =
      (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
        fun _ _ g h => h.map fun x => g.1 x)
    (M : Mfld.{u} n) (F : MfldOp.{u} n ⟶ nerve PropFam.{u+1}) :
    IsFactorizationHomology n PropFam.proj A M F ↔
      F.app _ (MfldOp.pt M) = nerveEquiv.symm (PropFam.of fun _ : Fin 1 => Nonempty M) := by
  unfold IsFactorizationHomology
  rw [hA]
  exact isDiskColimit_ofInvariant_iff _ _ M (fun hM =>
    ⟨Mfld.euclidean n, @Mfld.nonempty_hom_euclidean n M hM, pt_euclidean_mem_diskOp,
      ⟨⟨0⟩⟩⟩) _

/-- Value on disks: with coefficients in a disk algebra `A` that is the restriction to disks
of a property `P` of manifolds inherited along embeddings, the factorization homology of a
manifold `D` of `DiskOp n` is the value of `A` at `D`. -/
theorem isFactorizationHomology_iff_of_mem_diskOp
    (P : Mfld.{u} n → Prop) (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N)
    (A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌)
    (hA : AlgDisk.toHom n PropFam.proj A = (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant P hP)
    (D : Mfld.{u} n) (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
    (F : MfldOp.{u} n ⟶ nerve PropFam.{u+1}) :
    IsFactorizationHomology n PropFam.proj A D F ↔
      F.app _ (MfldOp.pt D) = (AlgDisk.toHom n PropFam.proj A).app _ ⟨MfldOp.pt D, hD⟩ := by
  unfold IsFactorizationHomology
  rw [hA]
  exact (isDiskColimit_ofInvariant_iff P hP D (fun h => ⟨D, ⟨𝟙 D⟩, hD, h⟩) _).trans
    (by rw [← MfldOp.ofInvariant_app_pt P hP D]; rfl)

/-- With values in truth values and coefficients in the disk algebra of non-emptiness, the
functor of a property `P` of manifolds computes a factorization homology at `M` exactly when
`M` has the property `P` if and only if it is non-empty. -/
theorem isFactorizationHomology_ofInvariant_iff (A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌)
    (hA : AlgDisk.toHom n PropFam.proj A =
      (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
        fun _ _ g h => h.map fun x => g.1 x)
    (P : Mfld.{u} n → Prop) (hP : ∀ ⦃M N : Mfld.{u} n⦄, (M ⟶ N) → P M → P N) (M : Mfld.{u} n) :
    IsFactorizationHomology n PropFam.proj A M (MfldOp.ofInvariant P hP) ↔
      (P M ↔ Nonempty M) := by
  rw [isFactorizationHomology_nonempty_iff n A hA, MfldOp.ofInvariant_app_pt]
  constructor
  · intro h
    have h1 := congrArg (fun X : PropFam.{u+1} => X.any) (nerveEquiv.symm.injective h)
    exact ⟨fun hM => (h1.mp ⟨0, hM⟩).elim fun _ h => h,
      fun hM => (h1.mpr ⟨0, hM⟩).elim fun _ h => h⟩
  · intro h
    rw [propext h]

/-- Example: with values in truth values, the functor underlying the homology theory of
non-emptiness computes, at every manifold, a factorization homology with coefficients in its
restriction to disks. -/
theorem exists_isFactorizationHomology_nonempty :
    ∃ (A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌)
      (F : (HomologyTheory n PropFam.proj.{u+1}).obj _⦋0⦌),
      AlgDisk.toHom n PropFam.proj A =
          (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
            (fun _ _ g h => h.map fun x => g.1 x) ∧
        HomologyTheory.toHom n PropFam.proj F =
          MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
            (fun _ _ g h => h.map fun x => g.1 x) ∧
        ∀ M : Mfld.{u} n, IsFactorizationHomology n PropFam.proj A M
          (HomologyTheory.toHom n PropFam.proj F) := by
  obtain ⟨A, hA⟩ := AlgDisk.exists_toHom_eq_ι_comp_ofInvariant_nonempty.{u} n
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_ofInvariant_nonempty.{u} n
  refine ⟨A, F, hA, hF, fun M => ?_⟩
  rw [hF]
  exact (isFactorizationHomology_ofInvariant_iff n A hA _ _ M).2 Iff.rfl

/-- Non-example: with values in truth values, the functor underlying the zero theory computes
a factorization homology with coefficients in the disk algebra of non-emptiness at the empty
manifold and at no other manifold; in particular not at Euclidean space. -/
theorem isFactorizationHomology_ofInvariant_false_iff
    (A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌)
    (hA : AlgDisk.toHom n PropFam.proj A =
      (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
        fun _ _ g h => h.map fun x => g.1 x)
    (F : (HomologyTheory n PropFam.proj.{u+1}).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n PropFam.proj F =
      MfldOp.ofInvariant (fun _ : Mfld.{u} n => False) fun _ _ _ h => h) (M : Mfld.{u} n) :
    IsFactorizationHomology n PropFam.proj A M (HomologyTheory.toHom n PropFam.proj F) ↔
      IsEmpty M := by
  rw [hF, isFactorizationHomology_ofInvariant_iff n A hA, false_iff, not_nonempty_iff]

/-- Non-example: the functor underlying the zero theory does not compute a factorization
homology of Euclidean space with coefficients in the disk algebra of non-emptiness. -/
theorem not_isFactorizationHomology_ofInvariant_false
    (A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌)
    (hA : AlgDisk.toHom n PropFam.proj A =
      (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
        fun _ _ g h => h.map fun x => g.1 x)
    (F : (HomologyTheory n PropFam.proj.{u+1}).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n PropFam.proj F =
      MfldOp.ofInvariant (fun _ : Mfld.{u} n => False) fun _ _ _ h => h) :
    ¬ IsFactorizationHomology n PropFam.proj A (Mfld.euclidean n)
      (HomologyTheory.toHom n PropFam.proj F) := fun h =>
  ((isFactorizationHomology_ofInvariant_iff n A hA _ _ (Mfld.euclidean n)).1 (hF ▸ h)).2 ⟨⟨0⟩⟩

/-- Non-example: with values in truth values there are a disk algebra, that of non-emptiness,
and a homology theory, the zero theory, whose underlying functor does not compute a
factorization homology of Euclidean space with coefficients in that disk algebra. -/
theorem exists_not_isFactorizationHomology :
    ∃ (A : (AlgDisk n PropFam.proj.{u+1}).obj _⦋0⦌)
      (F : (HomologyTheory n PropFam.proj.{u+1}).obj _⦋0⦌),
      AlgDisk.toHom n PropFam.proj A =
          (DiskOp.{u} n).ι ≫ MfldOp.ofInvariant (fun M : Mfld.{u} n => Nonempty M)
            (fun _ _ g h => h.map fun x => g.1 x) ∧
        HomologyTheory.toHom n PropFam.proj F =
          MfldOp.ofInvariant (fun _ : Mfld.{u} n => False) (fun _ _ _ h => h) ∧
        ¬ IsFactorizationHomology n PropFam.proj A (Mfld.euclidean n)
          (HomologyTheory.toHom n PropFam.proj F) := by
  obtain ⟨A, hA⟩ := AlgDisk.exists_toHom_eq_ι_comp_ofInvariant_nonempty.{u} n
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_ofInvariant_false.{u} n
  exact ⟨A, F, hA, hF, not_isFactorizationHomology_ofInvariant_false n A hA F hF⟩

end TruthValues

section Components

variable (n : ℕ)

/-- Example with a target that is not a poset: with values in sets, where the tensor product is
the disjoint union, the set of connected components is a homology theory.  It takes disjoint
unions to disjoint unions, and for a collar-gluing the set of components of the manifold is the
pushout of the sets of components of the two pieces along that of the collar
(`isPushout_components_preimageCocone`). -/
theorem HomologyTheory.exists_toHom_eq_components :
    ∃ F : (HomologyTheory n TypeFam.proj).obj _⦋0⦌,
      HomologyTheory.toHom n TypeFam.proj F = MfldOp.components n :=
  HomologyTheory.exists_toHom_eq_of_isExcisive n TypeFam.proj (isSymMonFunctor_components n)
    (isExcisive_components n)

/-- Example with a target that is not a poset: the restriction to disks of the set of connected
components is a disk algebra in sets with disjoint union. -/
theorem AlgDisk.exists_toHom_eq_ι_comp_components :
    ∃ A : (AlgDisk n TypeFam.proj).obj _⦋0⦌,
      AlgDisk.toHom n TypeFam.proj A = (DiskOp.{0} n).ι ≫ MfldOp.components n :=
  AlgDisk.exists_toHom_eq n TypeFam.proj (isSymMonFunctor_ι_comp_components n)

/-- Value: the homology theory of connected components sends a manifold `M` to a family with
as many points as `M` has connected components.  On the circle cut by its height function the
values are `1` on the circle, `1` on each of the two arcs and `2` on the collar
(`card_connectedComponents_circle`): the value on the glued manifold is the pushout over the
value on the collar, a one-point set, and not the disjoint union of the values on the two
pieces, a two-point set. -/
theorem HomologyTheory.card_total_toHom_app_pt (F : (HomologyTheory n TypeFam.proj).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n TypeFam.proj F = MfldOp.components n) (M : Mfld.{0} n) :
    Nat.card (nerveEquiv ((HomologyTheory.toHom n TypeFam.proj F).app _ (MfldOp.pt M))).total =
      Nat.card (ConnectedComponents M) := by
  rw [hF, MfldOp.components_app_pt]
  exact Nat.card_congr (Equiv.uniqueSigma fun _ : Fin 1 => ConnectedComponents M)

/-- Value: a restriction functor sends the homology theory of connected components to the disk
algebra of connected components, whose value at Euclidean space is a one-point set. -/
theorem IsDiskRestriction.card_total_app_components
    {ev : HomologyTheory n TypeFam.proj ⟶ AlgDisk n TypeFam.proj}
    (h : IsDiskRestriction n TypeFam.proj ev) (F : (HomologyTheory n TypeFam.proj).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n TypeFam.proj F = MfldOp.components n) :
    AlgDisk.toHom n TypeFam.proj (ev.hom.app _ F) = (DiskOp.{0} n).ι ≫ MfldOp.components n ∧
      Nat.card (nerveEquiv ((AlgDisk.toHom n TypeFam.proj (ev.hom.app _ F)).app _
        ⟨MfldOp.pt (Mfld.euclidean n), pt_euclidean_mem_diskOp⟩)).total = 1 := by
  have e := IsDiskRestriction.toHom_app n _ h F
  rw [hF] at e
  refine ⟨e, ?_⟩
  rw [e]
  change Nat.card (nerveEquiv ((MfldOp.components n).app _
    (MfldOp.pt (Mfld.euclidean n)))).total = 1
  rw [MfldOp.components_app_pt]
  have : ConnectedSpace (Mfld.euclidean.{0} n) :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  exact (Nat.card_congr (Equiv.uniqueSigma fun _ : Fin 1 =>
    ConnectedComponents (Mfld.euclidean.{0} n))).trans
      (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩)

/-- Value with a target that is not a poset: with coefficients in the disk algebra of connected
components, with values in sets under disjoint union, a functor `F` computes a factorization
homology of a manifold `M` exactly when its value at `M` is a one-member family whose member is
in bijection with the set of connected components of `M`.  The colimit over the disks in `M`
is a quotient of the disjoint union of their sets of components, in which the embeddings
between disks over `M` identify points: two charts through one point of `M` have a smaller
chart in common (`Mfld.existsUnique_connectedComponents_desc`). -/
theorem isFactorizationHomology_components_iff (A : (AlgDisk n TypeFam.proj).obj _⦋0⦌)
    (hA : AlgDisk.toHom n TypeFam.proj A = (DiskOp.{0} n).ι ≫ MfldOp.components n)
    (M : Mfld.{0} n) (F : MfldOp.{0} n ⟶ nerve TypeFam) :
    IsFactorizationHomology n TypeFam.proj A M F ↔
      ∃ T : Type, F.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeFam.single.obj T) ∧
        Nonempty (T ≃ ConnectedComponents M) := by
  unfold IsFactorizationHomology
  rw [hA]
  exact isDiskColimit_components_iff n M _

/-- Value: a factorization homology of a manifold `M` with coefficients in the disk algebra of
connected components has as many points as `M` has connected components: one for Euclidean
space and for the circle, two for the disjoint union of two Euclidean spaces. -/
theorem IsFactorizationHomology.card_total_eq_card_connectedComponents
    (A : (AlgDisk n TypeFam.proj).obj _⦋0⦌)
    (hA : AlgDisk.toHom n TypeFam.proj A = (DiskOp.{0} n).ι ≫ MfldOp.components n)
    (M : Mfld.{0} n) (F : MfldOp.{0} n ⟶ nerve TypeFam)
    (h : IsFactorizationHomology n TypeFam.proj A M F) :
    Nat.card (nerveEquiv (F.app _ (MfldOp.pt M))).total = Nat.card (ConnectedComponents M) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := (isFactorizationHomology_components_iff n A hA M F).1 h
  rw [hT]
  exact Nat.card_congr ((Equiv.uniqueSigma fun _ : Fin 1 => T).trans e)

/-- Example with a target that is not a poset: with values in sets under disjoint union, the
functor underlying the homology theory of connected components computes, at every manifold, a
factorization homology with coefficients in its restriction to disks. -/
theorem exists_isFactorizationHomology_components :
    ∃ (A : (AlgDisk n TypeFam.proj).obj _⦋0⦌) (F : (HomologyTheory n TypeFam.proj).obj _⦋0⦌),
      AlgDisk.toHom n TypeFam.proj A = (DiskOp.{0} n).ι ≫ MfldOp.components n ∧
        HomologyTheory.toHom n TypeFam.proj F = MfldOp.components n ∧
        ∀ M : Mfld.{0} n, IsFactorizationHomology n TypeFam.proj A M
          (HomologyTheory.toHom n TypeFam.proj F) := by
  obtain ⟨A, hA⟩ := AlgDisk.exists_toHom_eq_ι_comp_components n
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_components n
  refine ⟨A, F, hA, hF, fun M => ?_⟩
  rw [hF]
  exact (isFactorizationHomology_components_iff n A hA M _).2
    ⟨_, MfldOp.components_app_pt n M, ⟨Equiv.refl _⟩⟩

/-- Non-example with a target that is not a poset: the constant map at the one-member family
of a two-point set does not compute a factorization homology of Euclidean space with
coefficients in the disk algebra of connected components, which is a one-point set. -/
theorem not_isFactorizationHomology_const_bool (A : (AlgDisk n TypeFam.proj).obj _⦋0⦌)
    (hA : AlgDisk.toHom n TypeFam.proj A = (DiskOp.{0} n).ι ≫ MfldOp.components n) :
    ¬ IsFactorizationHomology n TypeFam.proj A (Mfld.euclidean n)
      (SSet.const (nerveEquiv.symm (TypeFam.single.obj Bool))) := by
  rw [isFactorizationHomology_components_iff n A hA]
  rintro ⟨T, hT, ⟨e⟩⟩
  have h1 : TypeFam.single.obj Bool = TypeFam.single.obj T :=
    nerveEquiv.symm.injective ((InfinityCat.const_app_vertex _ _).symm.trans hT)
  obtain rfl : Bool = T := TypeFam.single_obj_injective h1
  have : ConnectedSpace (Mfld.euclidean.{0} n) :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  exact Bool.false_ne_true (e.injective (Subsingleton.elim _ _))

end Components

section Deloop

variable (n : ℕ)

/-- Example with a target in which every edge is coCartesian: with values in the symmetric
monoidal groupoid of an abelian group, every map from `MfldOp n` over the nerve of pointed
finite sets underlies a homology theory. -/
theorem HomologyTheory.exists_toHom_eq_of_comp_proj_deloop {A : Type} [AddCommGroup A]
    (G : MfldOp.{0} n ⟶ nerve (DeloopFam A)) (hG : G ≫ DeloopFam.proj = MfldOp.proj n) :
    ∃ F : (HomologyTheory n (DeloopFam.proj (A := A))).obj _⦋0⦌,
      HomologyTheory.toHom n DeloopFam.proj F = G :=
  HomologyTheory.exists_toHom_eq_of_isExcisive n DeloopFam.proj
    (DeloopFam.isSymMonFunctor_of_comp_proj _ G hG) (isExcisive_of_comp_proj_deloop G hG)

/-- Example in every dimension, with a target that is not a point: with values in the symmetric
monoidal groupoid of an abelian group there is a restriction functor from homology theories to
disk algebras. -/
theorem exists_isDiskRestriction_deloop {A : Type} [AddCommGroup A] :
    ∃ ev : HomologyTheory n (DeloopFam.proj (A := A)) ⟶ AlgDisk n DeloopFam.proj,
      IsDiskRestriction n DeloopFam.proj ev :=
  (exists_isDiskRestriction_iff n _).2 fun F =>
    DeloopFam.isSymMonFunctor_of_comp_proj _ _
      (by rw [Category.assoc, HomologyTheory.toHom_comp_proj])

/-- Value: with values in the symmetric monoidal groupoid of the integers, a restriction
functor sends the homology theory of an integer-valued function `E` on manifolds to the disk
algebra whose value at the edge of an embedding of `D` in `D'` is the integer `E D' - E D`. -/
theorem IsDiskRestriction.toHom_app_defect
    {ev : HomologyTheory n (DeloopFam.proj (A := ℤ)) ⟶ AlgDisk n DeloopFam.proj}
    (h : IsDiskRestriction n DeloopFam.proj ev) (E : Mfld.{0} n → ℤ)
    (F : (HomologyTheory n (DeloopFam.proj (A := ℤ))).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n DeloopFam.proj F = MfldOp.defect E)
    {D D' : Mfld.{0} n} (g : D ⟶ D') (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
    (hD' : MfldOp.pt D' ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) :
    (AlgDisk.toHom n DeloopFam.proj (ev.hom.app _ F)).app _
        ⟨_, MfldOp.ofNerve_app_mk₁_mem_diskOp g hD hD'⟩ =
      ComposableArrows.mk₁ (X₀ := (⟨1⟩ : DeloopFam ℤ)) (X₁ := ⟨1⟩)
        ((some, fun _ => E D' - E D) : DeloopFam.Hom (⟨1⟩ : DeloopFam ℤ) ⟨1⟩) := by
  rw [IsDiskRestriction.toHom_app n _ h F, hF]
  exact MfldOp.defect_app_ofNerve_app_mk₁ E g

open Classical in
/-- Non-example for a restriction that forgets the theory: with values in the symmetric
monoidal groupoid of the integers, a restriction functor sends the homology theories of the
zero function and of the function that is `1` on non-empty manifolds and `0` on the empty one
to different disk algebras.  They differ at the edge of the embedding of the empty manifold in
Euclidean space, where the values are the integers `0` and `1`. -/
theorem IsDiskRestriction.app_defect_ne
    {ev : HomologyTheory n (DeloopFam.proj (A := ℤ)) ⟶ AlgDisk n DeloopFam.proj}
    (h : IsDiskRestriction n DeloopFam.proj ev)
    (F F' : (HomologyTheory n (DeloopFam.proj (A := ℤ))).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n DeloopFam.proj F = MfldOp.defect fun _ => 0)
    (hF' : HomologyTheory.toHom n DeloopFam.proj F' =
      MfldOp.defect fun M => if Nonempty M then 1 else 0) :
    ev.hom.app _ F ≠ ev.hom.app _ F' := by
  intro he
  have hsub : Subsingleton (Mfld.empty.{0} n) := ⟨fun a => PEmpty.elim a⟩
  let g : Mfld.empty.{0} n ⟶ Mfld.euclidean n :=
    ⟨⟨fun x => PEmpty.elim x, continuous_iff_continuousAt.2 fun x => PEmpty.elim x⟩,
      Topology.IsEmbedding.of_subsingleton _⟩
  have e := IsDiskRestriction.toHom_app_defect n h _ F hF g pt_empty_mem_diskOp
    pt_euclidean_mem_diskOp
  have e' := IsDiskRestriction.toHom_app_defect n h _ F' hF' g pt_empty_mem_diskOp
    pt_euclidean_mem_diskOp
  rw [he, e'] at e
  obtain ⟨_, _, h3⟩ := (mk₁_eq_mk₁_iff _ _).1 e
  have h4 := congrFun (congrArg Prod.snd (h3.trans ((Category.id_comp _).trans
    (Category.comp_id _)))) (0 : Fin 1)
  have hne : Nonempty (Mfld.euclidean.{0} n) := ⟨⟨0⟩⟩
  have hem : ¬ Nonempty (Mfld.empty.{0} n) := fun ⟨a⟩ => PEmpty.elim a
  simp only [if_pos hne, if_neg hem] at h4
  exact absurd h4 (by decide)

open Classical in
/-- Example in every dimension, with a target that is not a point: with values in the symmetric
monoidal groupoid of the integers there are a restriction functor from homology theories to
disk algebras and two homology theories that it sends to different disk algebras. -/
theorem exists_isDiskRestriction_app_ne :
    ∃ (ev : HomologyTheory n (DeloopFam.proj (A := ℤ)) ⟶ AlgDisk n DeloopFam.proj)
      (F F' : (HomologyTheory n (DeloopFam.proj (A := ℤ))).obj _⦋0⦌),
      IsDiskRestriction n DeloopFam.proj ev ∧ ev.hom.app _ F ≠ ev.hom.app _ F' := by
  obtain ⟨ev, h⟩ := exists_isDiskRestriction_deloop n (A := ℤ)
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_of_comp_proj_deloop n
    (MfldOp.defect fun _ => 0) (MfldOp.defect_comp_proj _)
  obtain ⟨F', hF'⟩ := HomologyTheory.exists_toHom_eq_of_comp_proj_deloop n
    (MfldOp.defect fun M => if Nonempty M then 1 else 0) (MfldOp.defect_comp_proj _)
  exact ⟨ev, F, F', h, IsDiskRestriction.app_defect_ne n h F F' hF hF'⟩

/-- Value with a target that is a groupoid: with values in the symmetric monoidal groupoid of
an abelian group, and with coefficients in the restriction to disks of a map `F` from `MfldOp n`
over the nerve of pointed finite sets, a functor `G` computes a factorization homology of a
manifold `M` exactly when its value at `M` lies over `⟨1⟩`.  The groupoid has one object, and
the cocone that `F` makes on the disks over `M` is a colimit cocone: the empty disk has an edge
to every disk over `M`. -/
theorem isFactorizationHomology_deloop_iff {A : Type} [AddCommGroup A]
    (F : MfldOp.{0} n ⟶ nerve (DeloopFam A)) (hF : F ≫ DeloopFam.proj = MfldOp.proj n)
    (B : (AlgDisk n (DeloopFam.proj (A := A))).obj _⦋0⦌)
    (hB : AlgDisk.toHom n DeloopFam.proj B = (DiskOp.{0} n).ι ≫ F) (M : Mfld.{0} n)
    (G : MfldOp.{0} n ⟶ nerve (DeloopFam A)) :
    IsFactorizationHomology n DeloopFam.proj B M G ↔
      (DeloopFam.proj (A := A)).app _ (G.app _ (MfldOp.pt M)) = NFin.pt 1 := by
  unfold IsFactorizationHomology
  rw [hB]
  exact isDiskColimit_deloop_iff F hF M _

/-- Example of the conclusion of the theorem of Ayala and Francis: with values in the symmetric
monoidal groupoid of an abelian group, the functor underlying a homology theory `F` computes,
at every manifold, a factorization homology with coefficients in the disk algebra that a
restriction functor assigns to `F`. -/
theorem IsDiskRestriction.isFactorizationHomology_deloop {A : Type} [AddCommGroup A]
    {ev : HomologyTheory n (DeloopFam.proj (A := A)) ⟶ AlgDisk n DeloopFam.proj}
    (h : IsDiskRestriction n DeloopFam.proj ev)
    (F : (HomologyTheory n (DeloopFam.proj (A := A))).obj _⦋0⦌) (M : Mfld.{0} n) :
    IsFactorizationHomology n DeloopFam.proj (ev.hom.app _ F) M
      (HomologyTheory.toHom n DeloopFam.proj F) := by
  have hF := HomologyTheory.toHom_comp_proj n DeloopFam.proj F
  rw [isFactorizationHomology_deloop_iff n _ hF _ (IsDiskRestriction.toHom_app n _ h F)]
  exact (congrArg (fun φ => φ.app _ (MfldOp.pt M)) hF).trans (MfldOp.proj_app_pt M)

/-- Non-example: with values in the symmetric monoidal groupoid of an abelian group, the
constant map at the family with no members does not compute a factorization homology of any
manifold: its value is not an object of the underlying ∞-category. -/
theorem not_isFactorizationHomology_const_deloop {A : Type} [AddCommGroup A]
    (B : (AlgDisk n (DeloopFam.proj (A := A))).obj _⦋0⦌) (M : Mfld.{0} n) :
    ¬ IsFactorizationHomology n DeloopFam.proj B M
      (SSet.const (nerveEquiv.symm (⟨0⟩ : DeloopFam A))) := by
  intro h
  have h1 : (DeloopFam.proj (A := A)).app (op ⦋0⦌) (nerveEquiv.symm (⟨0⟩ : DeloopFam A)) =
      NFin.pt 1 :=
    (congrArg (fun y => (DeloopFam.proj (A := A)).app (op ⦋0⦌) y)
      (InfinityCat.const_app_vertex _ _)).symm.trans
        (IsFactorizationHomology.app_comp_eq n DeloopFam.proj h)
  have h2 : (0 : ℕ) = 1 :=
    congrArg (fun s : ComposableArrows FinPtd.{1} 0 => (s.obj 0).down) h1
  exact absurd h2 (by decide)

/-- Value that tells the finite disjoint unions of disks from the connected disks: with values
in the symmetric monoidal groupoid of the integers, the restriction to disks of a map `F` over
the nerve of pointed finite sets has a factorization homology of the empty manifold, although
the underlying ∞-category has no initial object, so that an empty diagram has no colimit
there.  The disks over the empty manifold are not an empty diagram: they contain the empty
disk, the disjoint union of no Euclidean space.  In this target the unit is not an initial
object, so the tensor product is not the coproduct. -/
theorem isFactorizationHomology_empty_deloop_and_not_exists_isStronglyInitial
    (F : MfldOp.{0} n ⟶ nerve (DeloopFam ℤ)) (hF : F ≫ DeloopFam.proj = MfldOp.proj n)
    (B : (AlgDisk n (DeloopFam.proj (A := ℤ))).obj _⦋0⦌)
    (hB : AlgDisk.toHom n DeloopFam.proj B = (DiskOp.{0} n).ι ≫ F) :
    IsFactorizationHomology n DeloopFam.proj B (Mfld.empty n) F ∧
      ¬ ∃ x : (underlying (DeloopFam.proj (A := ℤ)) : SSet.{1}) _⦋0⦌, IsStronglyInitial x := by
  refine ⟨(isFactorizationHomology_deloop_iff n F hF B hB _ F).2
    ((congrArg (fun φ => φ.app _ (MfldOp.pt (Mfld.empty n))) hF).trans
      (MfldOp.proj_app_pt _)), ?_⟩
  rintro ⟨x, hx⟩
  have hx' : IsStronglyInitial (DeloopFam.underlyingIso.inv.app _ x) :=
    (isStronglyInitial_app_iff_of_isIso DeloopFam.underlyingIso.inv x).2 hx
  obtain ⟨X, hX⟩ := nerveEquiv.symm.surjective (DeloopFam.underlyingIso.inv.app _ x)
  rw [← hX] at hx'
  obtain ⟨hI⟩ := (StronglyInitialSanity.isStronglyInitial_nerve_iff X).1 hx'
  have h01 : (show X ⟶ X from (0 : ℤ)) = (show X ⟶ X from (1 : ℤ)) := hI.hom_ext _ _
  exact absurd (show (0 : ℤ) = 1 from h01) (by decide)

end Deloop

section Sets

variable (n : ℕ)

/-- Example in every dimension with values in sets with disjoint union, a target that is
neither a poset nor a groupoid: there is a restriction functor from homology theories to disk
algebras.  The restriction to disks of a symmetric monoidal functor is symmetric monoidal
because the disjoint unions of families of disks are coCartesian lifts in `MfldOp n`
(`MfldOp.isCoCartesianEdge_pushHom`). -/
theorem exists_isDiskRestriction_typeFam :
    ∃ ev : HomologyTheory n TypeFam.proj ⟶ AlgDisk n TypeFam.proj,
      IsDiskRestriction n TypeFam.proj ev :=
  (exists_isDiskRestriction_iff n TypeFam.proj).2 fun F =>
    isSymMonFunctor_ι_comp_typeFam _ (HomologyTheory.isSymMonFunctor_toHom n TypeFam.proj F)

/-- Value: with values in sets there are a restriction functor and a homology theory, the set
of connected components, that it sends to the disk algebra of connected components, whose
value at Euclidean space is a one-point set. -/
theorem exists_isDiskRestriction_typeFam_components :
    ∃ (ev : HomologyTheory n TypeFam.proj ⟶ AlgDisk n TypeFam.proj)
      (F : (HomologyTheory n TypeFam.proj).obj _⦋0⦌),
      IsDiskRestriction n TypeFam.proj ev ∧
      AlgDisk.toHom n TypeFam.proj (ev.hom.app _ F) = (DiskOp.{0} n).ι ≫ MfldOp.components n ∧
      Nat.card (nerveEquiv ((AlgDisk.toHom n TypeFam.proj (ev.hom.app _ F)).app _
        ⟨MfldOp.pt (Mfld.euclidean n), pt_euclidean_mem_diskOp⟩)).total = 1 := by
  obtain ⟨ev, h⟩ := exists_isDiskRestriction_typeFam n
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_components n
  exact ⟨ev, F, h, IsDiskRestriction.card_total_app_components n h F hF⟩

end Sets

section Tautological

variable (n : ℕ)

/-- Example with values in manifolds: `n`-disks under disjoint union are themselves a symmetric
monoidal ∞-category, and the identity of `n`-disks underlies a disk algebra with values in
`n`-disks, the tautological disk algebra. -/
theorem AlgDisk.exists_toHom_eq_id :
    ∃ A : (AlgDisk n ((DiskOp.{u} n).ι ≫ MfldOp.proj n)).obj _⦋0⦌,
      AlgDisk.toHom n ((DiskOp.{u} n).ι ≫ MfldOp.proj n) A = 𝟙 (DiskOp.{u} n : SSet.{u+1}) :=
  AlgDisk.exists_toHom_eq n _ (SymmetricMonoidalSanity.isSymMonFunctor_id _)

/-- Value: the tautological disk algebra sends Euclidean space to Euclidean space. -/
theorem AlgDisk.exists_toHom_app_pt_euclidean :
    ∃ A : (AlgDisk n ((DiskOp.{u} n).ι ≫ MfldOp.proj n)).obj _⦋0⦌,
      ((AlgDisk.toHom n ((DiskOp.{u} n).ι ≫ MfldOp.proj n) A).app _
        ⟨MfldOp.pt (Mfld.euclidean n), pt_euclidean_mem_diskOp⟩).1 =
          MfldOp.pt (Mfld.euclidean.{u} n) := by
  obtain ⟨A, hA⟩ := AlgDisk.exists_toHom_eq_id.{u} n
  exact ⟨A, by rw [hA]; rfl⟩

/-- Example with values in manifolds: the inclusion of `n`-disks in finitary `n`-manifolds
underlies a disk algebra with values in finitary `n`-manifolds under disjoint union. -/
theorem AlgDisk.exists_toHom_eq_ι :
    ∃ A : (AlgDisk n (MfldOp.proj.{u} n)).obj _⦋0⦌,
      AlgDisk.toHom n (MfldOp.proj n) A = (DiskOp.{u} n).ι :=
  AlgDisk.exists_toHom_eq n _ (isSymMonFunctor_diskOp_ι n)

/-- Disjoint union, the tensor product of this target, is not a coproduct in the category of
spaces and embeddings: no embedding of `M ⊔ M` in a non-empty space `M` restricts to the
identity on both summands, since an embedding is injective.  Disks embed; they do not fold. -/
theorem Emb.not_exists_sum_eq_id (M : Type u) [TopologicalSpace M] [Nonempty M] :
    ¬ ∃ g : Emb (M ⊕ M) M, ∀ x : M, g.1 (Sum.inl x) = x ∧ g.1 (Sum.inr x) = x := by
  rintro ⟨g, hg⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  exact Sum.inl_ne_inr (g.2.injective ((hg x).1.trans (hg x).2.symm))

end Tautological

section Commutative

variable (n : ℕ) {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

/-- Example of the source, commutative algebras: a symmetric monoidal functor `G` to `V` from
sets under disjoint union restricts, along the functor of connected components from `n`-disks
to sets, to a disk algebra in `V`. -/
theorem AlgDisk.exists_toHom_eq_ι_comp_components_comp {G : nerve TypeFam ⟶ V}
    (hG : IsSymMonFunctor TypeFam.proj q G) :
    ∃ A : (AlgDisk n q).obj _⦋0⦌,
      AlgDisk.toHom n q A = (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ G :=
  AlgDisk.exists_toHom_eq n q
    (by simpa using
      SymmetricMonoidalSanity.isSymMonFunctor_comp (isSymMonFunctor_ι_comp_components n) hG)

/-- Value: the disk algebra of a symmetric monoidal functor `G` from sets under disjoint union
sends Euclidean space to the value of `G` at the one-member family of the set of connected
components of Euclidean space, a one-point set. -/
theorem AlgDisk.exists_toHom_app_pt_euclidean_eq {G : nerve TypeFam ⟶ V}
    (hG : IsSymMonFunctor TypeFam.proj q G) :
    ∃ A : (AlgDisk n q).obj _⦋0⦌,
      (AlgDisk.toHom n q A).app _ ⟨MfldOp.pt (Mfld.euclidean n), pt_euclidean_mem_diskOp⟩ =
        G.app (op ⦋0⦌) (nerveEquiv.symm
          (TypeFam.single.obj (ConnectedComponents (Mfld.euclidean.{0} n)))) ∧
      Nat.card (ConnectedComponents (Mfld.euclidean.{0} n)) = 1 := by
  obtain ⟨A, hA⟩ := AlgDisk.exists_toHom_eq_ι_comp_components_comp n q hG
  refine ⟨A, ?_, ?_⟩
  · rw [hA]
    exact congrArg (G.app _) (MfldOp.components_app_pt n _)
  · have : ConnectedSpace (Mfld.euclidean.{0} n) :=
      Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

end Commutative

section DiskValue

variable (n : ℕ) {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1}) [IsSymmetricMonoidal q]

/-- Value on disks, for every disk algebra: when the underlying ∞-category of the target is the
nerve of a category, a functor whose value at a finite disjoint union `D` of Euclidean spaces
is the value `A(D)` of the disk algebra `A` computes a factorization homology of `D` with
coefficients in `A`.  The identity of `D` is the last of the disks over `D`. -/
theorem isFactorizationHomology_of_app_eq_toHom_app {C : Type (u+1)} [Category.{u} C]
    (e : nerve C ≅ (underlying q : SSet.{u+1})) (A : (AlgDisk n q).obj _⦋0⦌) (D : Mfld.{u} n)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) (F : MfldOp.{u} n ⟶ V)
    (hF : F.app _ (MfldOp.pt D) = (AlgDisk.toHom n q A).app _ ⟨MfldOp.pt D, hD⟩) :
    IsFactorizationHomology n q A D F := by
  unfold IsFactorizationHomology
  rw [hF]
  exact isDiskColimit_of_mem_diskOp q e _ (AlgDisk.toHom_comp_eq n q A) D hD

/-- Converse, up to equivalence: when the underlying ∞-category of the target is the nerve of
a category, a factorization homology of a finite disjoint union `D` of Euclidean spaces with
coefficients in the disk algebra `A` is joined to `A(D)` by an invertible edge. -/
theorem IsFactorizationHomology.exists_isInvertibleEdge_toHom_app {C : Type (u+1)}
    [Category.{u} C] (e : nerve C ≅ (underlying q : SSet.{u+1})) {A : (AlgDisk n q).obj _⦋0⦌}
    {D : Mfld.{u} n} (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) {F : MfldOp.{u} n ⟶ V}
    (h : IsFactorizationHomology n q A D F) :
    ∃ ε : Edge (F.app _ (MfldOp.pt D)) ((AlgDisk.toHom n q A).app _ ⟨MfldOp.pt D, hD⟩),
      IsInvertibleEdge ε := by
  have h2 := IsFactorizationHomology.exists_isInvertibleEdge n q h
    (isFactorizationHomology_of_app_eq_toHom_app n q e A D hD
      (SSet.const ((AlgDisk.toHom n q A).app _ ⟨MfldOp.pt D, hD⟩))
      (InfinityCat.const_app_vertex _ _))
  rwa [InfinityCat.const_app_vertex] at h2

/-- A homology theory computes, on every finite disjoint union `D` of Euclidean spaces, the
factorization homology of its restriction to disks, when the underlying ∞-category of the
target is the nerve of a category. -/
theorem IsDiskRestriction.isFactorizationHomology_of_mem_diskOp {C : Type (u+1)}
    [Category.{u} C] (e : nerve C ≅ (underlying q : SSet.{u+1}))
    {ev : HomologyTheory n q ⟶ AlgDisk n q} (hev : IsDiskRestriction n q ev)
    (F : (HomologyTheory n q).obj _⦋0⦌) (D : Mfld.{u} n)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    IsFactorizationHomology n q (ev.hom.app _ F) D (HomologyTheory.toHom n q F) := by
  refine isFactorizationHomology_of_app_eq_toHom_app n q e _ D hD _ ?_
  rw [hev.toHom_app n q F]
  rfl

/-- Value on Euclidean space, with values in sets under disjoint union and for every disk
algebra `A`: a functor whose value at Euclidean space is `A(ℝ^n)` computes a factorization
homology of Euclidean space with coefficients in `A`. -/
theorem isFactorizationHomology_euclidean_typeFam (A : (AlgDisk n TypeFam.proj).obj _⦋0⦌)
    (F : MfldOp.{0} n ⟶ nerve TypeFam)
    (hF : F.app _ (MfldOp.pt (Mfld.euclidean n)) = (AlgDisk.toHom n TypeFam.proj A).app _
      ⟨MfldOp.pt (Mfld.euclidean n), pt_euclidean_mem_diskOp⟩) :
    IsFactorizationHomology n TypeFam.proj A (Mfld.euclidean n) F :=
  isFactorizationHomology_of_app_eq_toHom_app n TypeFam.proj TypeFam.underlyingIso A _ _ F hF

end DiskValue

section CommutativeMonoid

variable (n : ℕ) (A : Type) [AddCommMonoid A]

/-- Example with a target whose tensor product is not the coproduct and which is not thin: a
commutative monoid `A` gives a homology theory with values in sets with the cartesian product,
`M ↦ (π₀ M →₀ A)`, the finitely supported functions from the connected components of `M` to
`A`.  It takes disjoint unions to products, and for a collar-gluing its value on the manifold
is the colimit of its values on the preimages of the disc-like sets, a quotient of the product
of the values on the two pieces (`isColimit_finsupp_components_preimageCocone`). -/
theorem HomologyTheory.exists_toHom_eq_components_comp_nerveMap_free :
    ∃ F : (HomologyTheory n TypeProd.proj).obj _⦋0⦌,
      HomologyTheory.toHom n TypeProd.proj F =
        MfldOp.components n ≫ nerveMap (TypeProd.free A) :=
  HomologyTheory.exists_toHom_eq_of_isExcisive n TypeProd.proj
    (isSymMonFunctor_components_comp_nerveMap_free n A) (isExcisive_components_free n A)

/-- Example of the source, commutative algebras: a commutative monoid `A` is a commutative
algebra in sets with the cartesian product, and so a disk algebra in every dimension, with
`D ↦ (π₀ D →₀ A)` as underlying map. -/
theorem AlgDisk.exists_toHom_eq_ι_comp_components_comp_nerveMap_free :
    ∃ B : (AlgDisk n TypeProd.proj).obj _⦋0⦌,
      AlgDisk.toHom n TypeProd.proj B =
        (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A) :=
  AlgDisk.exists_toHom_eq_ι_comp_components_comp n TypeProd.proj
    (TypeProd.isSymMonFunctor_nerveMap_free A)

/-- Value: the homology theory of a commutative monoid `A` sends a manifold `M` to the
one-member family of the set of finitely supported functions from the connected components of
`M` to `A`. -/
theorem HomologyTheory.toHom_app_pt_eq_single_finsupp
    (F : (HomologyTheory n TypeProd.proj).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n TypeProd.proj F =
      MfldOp.components n ≫ nerveMap (TypeProd.free A)) (M : Mfld.{0} n) :
    (HomologyTheory.toHom n TypeProd.proj F).app _ (MfldOp.pt M) =
      nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M →₀ A)) := by
  rw [hF]
  exact components_comp_nerveMap_free_app_pt n A M

/-- Value, in numbers: for a commutative monoid `A` with `q` elements, the set of finitely
supported functions from the connected components of a manifold `M` to `A` has `q ^ c`
elements, where `c` is the number of connected components of `M`: `q` for Euclidean space and
for the circle, `q ^ 2` for the disjoint union of two Euclidean spaces, where the value of
connected components with disjoint union as tensor product would have `2` elements. -/
theorem card_finsupp_connectedComponents [Finite A] (M : Mfld.{0} n) :
    Nat.card (ConnectedComponents M →₀ A) = Nat.card A ^ Nat.card (ConnectedComponents M) := by
  have : Finite (ConnectedComponents M) := M.2.finite_connectedComponents
  exact (Nat.card_congr Finsupp.equivFunOnFinite).trans Nat.card_fun

/-- Value: the disk algebra of a commutative monoid `A` sends Euclidean space to the one-member
family of the set of finitely supported functions from the one-point set of its connected
components to `A`, which is `A` with its addition. -/
theorem AlgDisk.toHom_app_pt_euclidean_eq_single_finsupp
    (B : (AlgDisk n TypeProd.proj).obj _⦋0⦌)
    (hB : AlgDisk.toHom n TypeProd.proj B =
      (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A)) :
    (AlgDisk.toHom n TypeProd.proj B).app _
        ⟨MfldOp.pt (Mfld.euclidean n), pt_euclidean_mem_diskOp⟩ =
      nerveEquiv.symm (TypeProd.single.obj
        (ConnectedComponents (Mfld.euclidean.{0} n) →₀ A)) ∧
      Nonempty ((ConnectedComponents (Mfld.euclidean.{0} n) →₀ A) ≃+ A) := by
  refine ⟨?_, ?_⟩
  · rw [hB]
    exact components_comp_nerveMap_free_app_pt n A (Mfld.euclidean n)
  · have : ConnectedSpace (Mfld.euclidean.{0} n) :=
      Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
    exact ⟨Finsupp.uniqueAddEquiv
      (ConnectedComponents.mk (Classical.arbitrary (Mfld.euclidean.{0} n)))⟩

/-- Value that tells disjoint unions of disks from connected disks, with a target whose tensor
product is not the coproduct: every factorization homology of a finite disjoint union `D` of
Euclidean spaces with coefficients in the disk algebra of a commutative monoid `A` is a
one-member family whose member is in bijection with `π₀ D →₀ A`, the product of one copy of
`A` for each component of `D`. -/
theorem IsFactorizationHomology.exists_equiv_finsupp_of_mem_diskOp
    (B : (AlgDisk n TypeProd.proj).obj _⦋0⦌)
    (hB : AlgDisk.toHom n TypeProd.proj B =
      (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A))
    (D : Mfld.{0} n) (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
    (F : MfldOp.{0} n ⟶ nerve TypeProd) (h : IsFactorizationHomology n TypeProd.proj B D F) :
    ∃ T : Type, F.app _ (MfldOp.pt D) = nerveEquiv.symm (TypeProd.single.obj T) ∧
      Nonempty (T ≃ (ConnectedComponents D →₀ A)) := by
  obtain ⟨ε, hε⟩ := IsFactorizationHomology.exists_isInvertibleEdge_toHom_app n TypeProd.proj
    TypeProd.underlyingIso hD h
  have e : (AlgDisk.toHom n TypeProd.proj B).app _ ⟨MfldOp.pt D, hD⟩ =
      nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents D →₀ A)) := by
    rw [hB]
    exact components_comp_nerveMap_free_app_pt n A D
  revert hε
  revert ε
  rw [e]
  exact fun ε hε => TypeProd.exists_eq_single_of_isInvertibleEdge ε hε

/-- The connected components of the disjoint union of `m` copies of `ℝ^n` correspond to the
copies. -/
theorem card_connectedComponents_fin_prod_euclidean (m : ℕ) :
    Nat.card (ConnectedComponents (Fin m × EuclideanSpace ℝ (Fin n))) = m := by
  have hq : Continuous (Prod.fst : Fin m × EuclideanSpace ℝ (Fin n) → Fin m) := continuous_fst
  refine (Nat.card_congr (Equiv.ofBijective hq.connectedComponentsLift
    ⟨?_, fun i => ?_⟩)).trans (Nat.card_fin m)
  · intro a b hab
    obtain ⟨⟨i, t⟩, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨⟨i', t'⟩, rfl⟩ := ConnectedComponents.surjective_coe b
    obtain rfl : i = i' := hab
    have hpre : IsPreconnected (Set.range fun s : EuclideanSpace ℝ (Fin n) => (i, s)) :=
      isPreconnected_range (by fun_prop)
    exact ConnectedComponents.coe_eq_coe'.2
      (hpre.subset_connectedComponent ⟨t', rfl⟩ ⟨t, rfl⟩)
  · exact ⟨ConnectedComponents.mk (i, 0), rfl⟩

/-- Value, in numbers: for a commutative monoid `A` with `q` elements, every factorization
homology of the disjoint union of `m` copies of `ℝ^n` with coefficients in the disk algebra of
`A` has `q ^ m` elements.  For `m = 2` these are the `q ^ 2` elements of `A × A`; a colimit
over the connected disks alone would be the disjoint union of two copies of `A`, with `2 * q`
elements. -/
theorem IsFactorizationHomology.card_eq_pow_of_fin_prod_euclidean [Finite A]
    (B : (AlgDisk n TypeProd.proj).obj _⦋0⦌)
    (hB : AlgDisk.toHom n TypeProd.proj B =
      (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A))
    (m : ℕ) (F : MfldOp.{0} n ⟶ nerve TypeProd)
    (h : IsFactorizationHomology n TypeProd.proj B
      ⟨TopCat.of (Fin m × EuclideanSpace ℝ (Fin n)), isFinitaryManifold_fin_prod_euclidean m n⟩
      F) {T : Type}
    (hT : F.app _ (MfldOp.pt (⟨TopCat.of (Fin m × EuclideanSpace ℝ (Fin n)),
      isFinitaryManifold_fin_prod_euclidean m n⟩ : Mfld.{0} n)) =
        nerveEquiv.symm (TypeProd.single.obj T)) :
    Nat.card T = Nat.card A ^ m := by
  obtain ⟨T', hT', ⟨e⟩⟩ := IsFactorizationHomology.exists_equiv_finsupp_of_mem_diskOp n A B hB _
    (pt_mem_diskOp (m := m) (Homeomorph.refl _)) F h
  obtain rfl : T = T' :=
    TypeProd.single_obj_injective (nerveEquiv.symm.injective (hT.symm.trans hT'))
  exact ((Nat.card_congr e).trans (card_finsupp_connectedComponents n A _)).trans
    (congrArg (Nat.card A ^ ·) (card_connectedComponents_fin_prod_euclidean n m))

/-- Value with a target whose tensor product is not the coproduct: the homology theory
`M ↦ (π₀ M →₀ A)` of a commutative monoid `A` computes, on every finite disjoint union `D` of
Euclidean spaces, the factorization homology with coefficients in the disk algebra of `A`; its
value there is the product of one copy of `A` for each component of `D`. -/
theorem exists_isFactorizationHomology_components_comp_nerveMap_free :
    ∃ (B : (AlgDisk n TypeProd.proj).obj _⦋0⦌) (F : (HomologyTheory n TypeProd.proj).obj _⦋0⦌),
      AlgDisk.toHom n TypeProd.proj B =
        (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A) ∧
      HomologyTheory.toHom n TypeProd.proj F =
        MfldOp.components n ≫ nerveMap (TypeProd.free A) ∧
      ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) →
        IsFactorizationHomology n TypeProd.proj B D (HomologyTheory.toHom n TypeProd.proj F) := by
  obtain ⟨B, hB⟩ := AlgDisk.exists_toHom_eq_ι_comp_components_comp_nerveMap_free n A
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_components_comp_nerveMap_free n A
  refine ⟨B, F, hB, hF, fun D hD => ?_⟩
  refine isFactorizationHomology_of_app_eq_toHom_app n TypeProd.proj TypeProd.underlyingIso B D
    hD _ ?_
  rw [hB, hF]
  rfl

/-- Value on the multiplication: the disk algebra `D ↦ (π₀ D →₀ A)` of a commutative monoid
`A`, with values in sets with the cartesian product, sends every embedding of `k` disjoint
copies of Euclidean space in one copy to the `k`-fold sum of `A`.  The multiplication of the
algebra is the addition of `A` (`k = 2`) and its unit is the zero of `A` (`k = 0`). -/
theorem AlgDisk.exists_toHom_app_edge_fold_eq_sum (B : (AlgDisk n TypeProd.proj).obj _⦋0⦌)
    (hB : AlgDisk.toHom n TypeProd.proj B =
      (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A)) (k : ℕ)
    (f : @Quiver.Hom (MfldOp.Fam.{0} n) _ ⟨k, fun _ => Mfld.euclidean n⟩
      (MfldOp.Fam.singleObj (Mfld.euclidean n)))
    (hf : MfldOp.Fam.Hom.index f = fun _ => some 0) :
    ∃ he : (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
        (DiskOp.{0} n).obj (op ⦋1⦌),
      (AlgDisk.toHom n TypeProd.proj B).app _ ⟨_, he⟩ =
        ComposableArrows.mk₁ (TypeProd.ofTotal
          (X := fun _ : Fin k => ConnectedComponents (Mfld.euclidean.{0} n) →₀ A)
          (Y := fun _ : Fin 1 => ConnectedComponents (Mfld.euclidean.{0} n) →₀ A)
          (fun _ => some 0) fun x _ => ∑ i, x i) := by
  have hmem : ∀ (m : ℕ), (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌)
      (nerveEquiv.symm (⟨m, fun _ => Mfld.euclidean n⟩ : MfldOp.Fam.{0} n)) ∈
        (DiskOp.{0} n).obj (op ⦋0⦌) := fun m =>
    (mem_diskOp_vertex_iff _).2 fun _ =>
      ⟨1, ⟨Homeomorph.ulift.trans (Homeomorph.uniqueProd _ _).symm⟩⟩
  have he : (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (DiskOp.{0} n).obj (op ⦋1⦌) :=
    MfldOp.edge_mem_diskOp _ ((MfldOp.δ_one_ofNerve_app_mk₁ f).symm ▸ hmem k)
      ((MfldOp.δ_zero_ofNerve_app_mk₁ f).symm ▸ hmem 1)
  refine ⟨he, ?_⟩
  rw [hB]
  exact components_comp_nerveMap_free_app_edge_fold n A k f hf

/-- Value on every manifold, as an equivalence: for the disk algebra `D ↦ (π₀ D →₀ A)` of a
commutative monoid `A`, with values in sets with the cartesian product, the value of a functor
`F` at a finitary manifold `M` is a factorization homology of `M` exactly when it is a
one-member family whose member is in bijection with the set of finitely supported functions
from the connected components of `M` to `A`, one copy of `A` for each component of `M`.  The
colimit over the disks in `M` is not formed in a thin target and the tensor product is not the
coproduct: the proof moves labelled points inside the components of `M`
(`Mfld.existsUnique_finsupp_connectedComponents_desc`). -/
theorem isFactorizationHomology_components_free_iff (B : (AlgDisk n TypeProd.proj).obj _⦋0⦌)
    (hB : AlgDisk.toHom n TypeProd.proj B =
      (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A))
    (M : Mfld.{0} n) (F : MfldOp.{0} n ⟶ nerve TypeProd) :
    IsFactorizationHomology n TypeProd.proj B M F ↔
      ∃ T : Type, F.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeProd.single.obj T) ∧
        Nonempty (T ≃ (ConnectedComponents M →₀ A)) := by
  unfold IsFactorizationHomology
  rw [hB]
  exact isDiskColimit_components_free_iff n A M _

/-- Value on a manifold that is not a disk: the factorization homology of the circle with
coefficients in the disk algebra of a commutative monoid `A`, with values in sets with the
cartesian product, is `A`.  The value of a functor at the circle is a factorization homology
exactly when it is a one-member family whose member is in bijection with `A`. -/
theorem isFactorizationHomology_addCircle_components_free_iff
    (B : (AlgDisk 1 TypeProd.proj).obj _⦋0⦌)
    (hB : AlgDisk.toHom 1 TypeProd.proj B =
      (DiskOp.{0} 1).ι ≫ MfldOp.components 1 ≫ nerveMap (TypeProd.free A))
    (F : MfldOp.{0} 1 ⟶ nerve TypeProd) :
    IsFactorizationHomology 1 TypeProd.proj B
        ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩ F ↔
      ∃ T : Type, F.app _ (MfldOp.pt (⟨TopCat.of (AddCircle (1 : ℝ)),
        isFinitaryManifold_addCircle⟩ : Mfld.{0} 1)) =
          nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (T ≃ A) := by
  refine (isFactorizationHomology_components_free_iff 1 A B hB _ F).trans ?_
  have : ConnectedSpace ((⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩ :
      Mfld.{0} 1) : Type) := inferInstanceAs (ConnectedSpace (AddCircle (1 : ℝ)))
  have e₀ : (ConnectedComponents ((⟨TopCat.of (AddCircle (1 : ℝ)),
      isFinitaryManifold_addCircle⟩ : Mfld.{0} 1) : Type) →₀ A) ≃ A :=
    (Finsupp.uniqueAddEquiv (ConnectedComponents.mk (Classical.arbitrary _))).toEquiv
  exact exists_congr fun T => and_congr Iff.rfl
    ⟨fun ⟨e⟩ => ⟨e.trans e₀⟩, fun ⟨e⟩ => ⟨e.trans e₀.symm⟩⟩

/-- Value on every manifold, with a target whose tensor product is not the coproduct: the
homology theory `M ↦ (π₀ M →₀ A)` of a commutative monoid `A` computes, on every finitary
manifold, the factorization homology with coefficients in the disk algebra of `A`, its
restriction to disks. -/
theorem exists_forall_isFactorizationHomology_components_comp_nerveMap_free :
    ∃ (B : (AlgDisk n TypeProd.proj).obj _⦋0⦌) (F : (HomologyTheory n TypeProd.proj).obj _⦋0⦌),
      AlgDisk.toHom n TypeProd.proj B =
        (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A) ∧
      HomologyTheory.toHom n TypeProd.proj F =
        MfldOp.components n ≫ nerveMap (TypeProd.free A) ∧
      ∀ M : Mfld.{0} n,
        IsFactorizationHomology n TypeProd.proj B M (HomologyTheory.toHom n TypeProd.proj F) := by
  obtain ⟨B, hB⟩ := AlgDisk.exists_toHom_eq_ι_comp_components_comp_nerveMap_free n A
  obtain ⟨F, hF⟩ := HomologyTheory.exists_toHom_eq_components_comp_nerveMap_free n A
  refine ⟨B, F, hB, hF, fun M => ?_⟩
  refine (isFactorizationHomology_components_free_iff n A B hB M _).2
    ⟨ConnectedComponents M →₀ A, ?_, ⟨Equiv.refl _⟩⟩
  rw [hF]
  exact components_comp_nerveMap_free_app_pt n A M

/-- Value in numbers, on every manifold: for a commutative monoid `A` with `q` elements, every
factorization homology of a finitary manifold `M` with coefficients in the disk algebra of `A`
has `q ^ c` elements, where `c` is the number of connected components of `M`: `q` elements on
the circle and on every other connected manifold. -/
theorem IsFactorizationHomology.card_eq_pow_card_connectedComponents [Finite A]
    (B : (AlgDisk n TypeProd.proj).obj _⦋0⦌)
    (hB : AlgDisk.toHom n TypeProd.proj B =
      (DiskOp.{0} n).ι ≫ MfldOp.components n ≫ nerveMap (TypeProd.free A))
    (M : Mfld.{0} n) (F : MfldOp.{0} n ⟶ nerve TypeProd)
    (h : IsFactorizationHomology n TypeProd.proj B M F) {T : Type}
    (hT : F.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeProd.single.obj T)) :
    Nat.card T = Nat.card A ^ Nat.card (ConnectedComponents M) := by
  obtain ⟨T', hT', ⟨e⟩⟩ := (isFactorizationHomology_components_free_iff n A B hB M F).1 h
  obtain rfl : T = T' :=
    TypeProd.single_obj_injective (nerveEquiv.symm.injective (hT.symm.trans hT'))
  exact (Nat.card_congr e).trans (card_finsupp_connectedComponents n A M)

/-- The source's formula for excision, in sets with the cartesian product, where the relative
tensor product of two sets with an action of a monoid is the quotient of their product by the
equivalence relation generated by `(a · c, b) ∼ (a, c · b)`.  Let `F` be a homology theory
whose underlying functor is `M ↦ (π₀ M →₀ A)`, let `f` be a collar-gluing of `M`, and let
`X₀`, `X₁`, `X₂` be the objects of the diagram of preimages of `f` at the collar `(-1, 1)` and
at the two pieces `[-1, 1)` and `(-1, 1]`.  The value of `F` on `M` is the set `π₀ M →₀ A`, and
this set is the relative tensor product of the sets `π₀ (f ⁻¹' [-1, 1)) →₀ A` and
`π₀ (f ⁻¹' (-1, 1]) →₀ A` over the commutative monoid `π₀ (f ⁻¹' (-1, 1)) →₀ A`, through the
maps of connected components induced by the inclusions.  These three sets are the values of
`F` on the two pieces and on the collar, by `HomologyTheory.toHom_app_pt_eq_single_finsupp`,
and the pushforwards along these maps are the values of `F` on the inclusions, by
`HomologyTheory.toHom_app_edge_eq_mapDomain`. -/
theorem HomologyTheory.toHom_app_pt_eq_and_isFinsuppRelTensorAt
    (F : (HomologyTheory n TypeProd.proj).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n TypeProd.proj F =
      MfldOp.components n ≫ nerveMap (TypeProd.free A)) {M : Mfld.{0} n} (f : C(M, ℝ))
    (hf : IsCollarGluing n f) {X₀ X₁ X₂ : IsExcisive.DiscLikeIndex n f}
    (h₀ : X₀.down.1 = Set.Ioo (-1 : ℝ) 1) (h₁ : X₁.down.1 = Set.Ico (-1 : ℝ) 1)
    (h₂ : X₂.down.1 = Set.Ioc (-1 : ℝ) 1) (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂) :
    (HomologyTheory.toHom n TypeProd.proj F).app _ (MfldOp.pt M) =
        nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M →₀ A)) ∧
      IsFinsuppRelTensorAt n f A a₁ a₂ :=
  ⟨HomologyTheory.toHom_app_pt_eq_single_finsupp n A F hF M,
    isFinsuppRelTensor_components_preimageCocone f hf A h₀ h₁ h₂ a₁ a₂⟩

/-- In sets with the cartesian product the source's formula for excision is not a pushout.
Let `F` be a homology theory whose underlying functor is `M ↦ (π₀ M →₀ A)`, for a commutative
monoid `A` with more than one element, and let `f` be a real function on `M` with the two
values `-1` and `1` only, both taken: a collar-gluing with empty collar, which cuts `M` into
two disjoint non-empty open pieces.  The value of `F` on `M` is the set `π₀ M →₀ A`, and
whatever object `X₀` of the diagram of preimages is taken as corner, the sets `π₀ (-) →₀ A` of
the preimage of `X₀`, of the two pieces and of `M` do not form a pushout square of sets. -/
theorem HomologyTheory.toHom_app_pt_eq_and_not_isFinsuppPushoutAt [Nontrivial A]
    (F : (HomologyTheory n TypeProd.proj).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n TypeProd.proj F =
      MfldOp.components n ≫ nerveMap (TypeProd.free A)) {M : Mfld.{0} n} (f : C(M, ℝ))
    (h : ∀ z, f z = -1 ∨ f z = 1) {x y : M} (hx : f x = -1) (hy : f y = 1)
    {X₀ X₁ X₂ : IsExcisive.DiscLikeIndex n f} (h₁ : X₁.down.1 = Set.Ico (-1 : ℝ) 1)
    (h₂ : X₂.down.1 = Set.Ioc (-1 : ℝ) 1) (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂) :
    IsCollarGluing n f ∧
      (HomologyTheory.toHom n TypeProd.proj F).app _ (MfldOp.pt M) =
        nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M →₀ A)) ∧
      ¬ IsFinsuppPushoutAt n f A a₁ a₂ :=
  ⟨isCollarGluing_of_forall_eq_or n f M.2.isManifold h,
    HomologyTheory.toHom_app_pt_eq_single_finsupp n A F hF M,
    (isCollarGluing_and_not_isPushout_finsupp_components_preimageCocone f h hx hy A h₁ h₂
      a₁ a₂).2⟩

/-- Value on embeddings: the homology theory `M ↦ (π₀ M →₀ A)` of a commutative monoid `A`
sends an embedding `g` of `N` in `M` to the pushforward of finitely supported functions along
the map of connected components that `g` induces, which adds the values of a function over
the components of `N` that lie in one component of `M`.  For the inclusions of the preimages
under a collar-gluing these are the maps for which the value on the manifold is a relative
tensor product (`HomologyTheory.toHom_app_pt_eq_and_isFinsuppRelTensorAt`). -/
theorem HomologyTheory.toHom_app_edge_eq_mapDomain
    (F : (HomologyTheory n TypeProd.proj).obj _⦋0⦌)
    (hF : HomologyTheory.toHom n TypeProd.proj F =
      MfldOp.components n ≫ nerveMap (TypeProd.free A)) {N M : Mfld.{0} n} (g : N ⟶ M) :
    (HomologyTheory.toHom n TypeProd.proj F).app (op ⦋1⦌)
        ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ (TypeProd.single.map
        (↾(Finsupp.mapDomain (M := A) ((Mfld.components n).map g)))) := by
  rw [hF]
  exact components_comp_nerveMap_free_app_ofNerve_app_mk₁ n A g

end CommutativeMonoid

end FactorizationHomology
