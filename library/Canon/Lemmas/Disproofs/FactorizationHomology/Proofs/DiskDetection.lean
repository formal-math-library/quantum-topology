/-
An adjoint equivalence between disk algebras and homology theories detects on disks whether a
homology theory of sets is a point.
-/
import Canon.FactorizationHomology.KanExtension
import Canon.FactorizationHomology.Models.DisksOver
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.Models.TypeProductsColimits
import Canon.Lemmas.InfinityCat.FunTensorEquivalent

/-!
# Homology theories of sets that are a point on disks

With values in the sets with the cartesian product, suppose that factorization homology and
restriction to disks form an adjoint equivalence between disk algebras and homology theories.
Then a homology theory that has one-point values on the finite disjoint unions of Euclidean
spaces has one-point values on all finitary manifolds: its value at a manifold `M` is the colimit
of its values on the disks over `M`, and the disks over `M` are connected through the empty disk.

## Main results

* `Disproofs.nonempty_unique_of_isColimitCocone`
* `Disproofs.nonempty_unique_of_isDiskColimit`
* `Disproofs.nonempty_unique_of_isAdjointEquivalence`
* `Disproofs.nonempty_unique_of_adjointEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology

namespace Disproofs

/-- A colimit of one-point types over an indexing simplicial set with a vertex that has an edge
to every vertex is a one-point type. -/
theorem nonempty_unique_of_isColimitCocone {K : SSet.{1}} {h : K ⊗ Δ[1] ⟶ nerve Type} {S : Type}
    (hc : IsColimitCocone h (nerveEquiv.symm S))
    (hu : ∀ k : K _⦋0⦌, Nonempty (Unique (nerveEquiv ((ι₀ ≫ h).app _ k) : Type)))
    (k₀ : K _⦋0⦌) (hk₀ : ∀ k : K _⦋0⦌, Nonempty (Edge k₀ k)) : Nonempty (Unique S) := by
  obtain ⟨b, α, hb, hα, hcomp⟩ := exists_legs_of_cocone.{0, 1} h rfl _ hc.1
  obtain rfl : S = b := nerveEquiv.symm.injective hb
  have U := (isColimitCocone_nerve_iff_of_legs.{0, 1} h rfl hc.1 hα).1 hc
  obtain ⟨u₀⟩ := hu k₀
  -- all the legs have the same image point
  have hleg : ∀ (k : K _⦋0⦌) (x : (nerveEquiv ((ι₀ ≫ h).app _ k) : Type)),
      α k x = α k₀ u₀.default := by
    intro k x
    obtain ⟨e⟩ := hk₀ k
    obtain ⟨u⟩ := hu k
    have h1 := ConcreteCategory.congr_hom (hcomp e) u₀.default
    rw [← h1, u.uniq x]
    exact congrArg (α k) (u.uniq _).symm
  have hf := (U Prop (fun _ => ↾fun _ => True) fun _ => rfl).unique
    (y₁ := ↾fun _ => True) (y₂ := ↾fun s => s = α k₀ u₀.default) (fun _ => rfl)
    fun k => by
      ext x
      exact iff_of_true (hleg k x) trivial
  exact ⟨⟨⟨α k₀ u₀.default⟩, fun s => (congrArg (fun g : S ⟶ Prop => g s) hf).mp trivial⟩⟩

/-- A colimit, over the disks over a manifold, of a diagram of one-point sets is a one-point
set. -/
theorem nonempty_unique_of_isDiskColimit {n : ℕ}
    {A : (DiskOp.{0} n : SSet.{1}) ⟶ nerve TypeProd} {M : Mfld.{0} n} {x : (nerve TypeProd) _⦋0⦌}
    (hA : ∀ (D : Mfld.{0} n) (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)), ∃ S : Type,
      A.app _ ⟨MfldOp.pt D, hD⟩ = nerveEquiv.symm (TypeProd.single.obj S) ∧ Nonempty (Unique S))
    (hx : IsFactorizationHomology.IsDiskColimit n TypeProd.proj A M x) :
    ∃ S : Type, x = nerveEquiv.symm (TypeProd.single.obj S) ∧ Nonempty (Unique S) := by
  obtain ⟨h, x', h₀, rfl, hc⟩ := hx
  have hc' := hc.comp_iso TypeProd.underlyingIso.symm
  obtain ⟨S, hS⟩ := nerveEquiv.symm.surjective (TypeProd.underlyingIso.inv.app _ x')
  have hxS : x'.1 = nerveEquiv.symm (TypeProd.single.obj S) := by
    have h1 : TypeProd.underlyingIso.hom.app (op ⦋0⦌) (nerveEquiv.symm S) = x' := by
      rw [hS]
      exact congrArg (fun φ : (underlying TypeProd.proj : SSet.{1}) ⟶ _ => φ.app (op ⦋0⦌) x')
        TypeProd.underlyingIso.inv_hom_id
    rw [← h1]
    exact ComposableArrows.ext₀ rfl
  refine ⟨S, hxS, nonempty_unique_of_isColimitCocone (h := h ≫ TypeProd.underlyingIso.inv)
    (by rw [hS]; exact hc') (fun k => ?_)
    (IsFactorizationHomology.diskVertex (Mfld.emptyHom M) pt_empty_mem_diskOp) fun k => ?_⟩
  · obtain ⟨D, φ, hD, rfl⟩ := IsFactorizationHomology.exists_eq_diskVertex k
    obtain ⟨T, hT, hu⟩ := hA D hD
    have h1 : ((ι₀ ≫ h).app (op ⦋0⦌) (IsFactorizationHomology.diskVertex φ hD)).1 =
        (nerveMap TypeProd.single).app (op ⦋0⦌) (nerveEquiv.symm T) := by
      refine (congrArg (fun ψ : (IsFactorizationHomology.diskOver n M : SSet.{1}) ⟶
        nerve TypeProd => ψ.app (op ⦋0⦌) (IsFactorizationHomology.diskVertex φ hD)) h₀).trans ?_
      have h2 : ((DiskOp.{0} n).fromPreimage (altSliceOver.forget _ ≫
          (underlying (MfldOp.proj.{0} n)).ι)).app (op ⦋0⦌)
            (IsFactorizationHomology.diskVertex φ hD) = ⟨MfldOp.pt D, hD⟩ :=
        Subtype.ext (congrArg Subtype.val (IsFactorizationHomology.forget_app_sliceVertex φ) :)
      exact (congrArg (A.app (op ⦋0⦌)) h2).trans (hT.trans (ComposableArrows.ext₀ rfl))
    have h2 : nerveEquiv ((ι₀ ≫ h ≫ TypeProd.underlyingIso.inv).app (op ⦋0⦌)
        (IsFactorizationHomology.diskVertex φ hD)) = T :=
      (congrArg nerveEquiv (TypeProd.underlyingIso_inv_app_eq _ _ h1)).trans
        (Equiv.apply_symm_apply _ _)
    rw [h2]
    exact hu
  · obtain ⟨D, φ, hD, rfl⟩ := IsFactorizationHomology.exists_eq_diskVertex k
    exact IsFactorizationHomology.nonempty_edge_diskVertex_emptyHom φ hD

/-- Evaluation of homology theories at a finitary manifold. -/
noncomputable def evalManifold {n : ℕ} {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1})
    [IsSymmetricMonoidal q] (M : Mfld.{u} n) : (HomologyTheory n q).obj ⟶ V :=
  (InfinityCat.fullSubcomplex _ _).ι ≫ Subcomplex.ι _ ≫ evalVertex V (MfldOp.pt M)

/-- Evaluation at a manifold sends a homology theory to its value at the manifold. -/
theorem evalManifold_app {n : ℕ} {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1})
    [IsSymmetricMonoidal q] (M : Mfld.{u} n) (F : (HomologyTheory n q).obj _⦋0⦌) :
    (evalManifold q M).app _ F = (HomologyTheory.toHom n q F).app _ (MfldOp.pt M) := by
  refine Eq.trans ?_ (evalVertex_homVertexEquiv (HomologyTheory.toHom n q F) (MfldOp.pt M))
  exact congrArg ((evalVertex V (MfldOp.pt M)).app _)
    ((homVertexEquiv (MfldOp.{u} n) V).apply_symm_apply F.1.1).symm

/-- Every excisive symmetric monoidal functor underlies a homology theory. -/
theorem exists_toHom_eq {n : ℕ} {V : SSet.{u+1}} {q : V ⟶ NFin.{u+1}} [IsSymmetricMonoidal q]
    {F : MfldOp.{u} n ⟶ V} (hF : IsExcisive n q F) :
    ∃ G : (HomologyTheory n q).obj _⦋0⦌, HomologyTheory.toHom n q G = F :=
  ⟨⟨⟨homVertexEquiv _ _ F, homVertexEquiv_mem_funTensor hF.1⟩,
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsExcisive n q ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
      rwa [Equiv.symm_apply_apply])⟩, Equiv.symm_apply_apply _ _⟩

/-- Restriction to disks sends a homology theory to the disk algebra of its values on disks. -/
theorem toHom_restriction {n : ℕ} {V : SSet.{u+1}} {q : V ⟶ NFin.{u+1}} [IsSymmetricMonoidal q]
    {ev : HomologyTheory n q ⟶ AlgDisk n q} (h : IsDiskRestriction n q ev)
    (F : (HomologyTheory n q).obj _⦋0⦌) :
    AlgDisk.toHom n q (ev.hom.app _ F) = (DiskOp.{u} n).ι ≫ HomologyTheory.toHom n q F := by
  have h1 : (ev.hom.app _ F).1 = ((MonoidalClosed.pre (DiskOp.{u} n).ι).app V).app _
      (homVertexEquiv _ _ (HomologyTheory.toHom n q F)) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) F) h).trans (congrArg
      (((MonoidalClosed.pre (DiskOp.{u} n).ι).app V).app _)
        ((homVertexEquiv (MfldOp.{u} n) V).apply_symm_apply F.1.1).symm)
  exact (congrArg (homVertexEquiv _ V).symm h1).trans
    ((homVertexEquiv _ V).symm_apply_apply ((DiskOp.{u} n).ι ≫ HomologyTheory.toHom n q F))

/-- Suppose that factorization homology `int` and restriction to disks `ev` form an adjoint
equivalence between the disk algebras and the homology theories with values in sets.  Then a
homology theory with one-point values on disks has one-point values on all finitary manifolds. -/
theorem nonempty_unique_of_isAdjointEquivalence {n : ℕ}
    {int : AlgDisk.{0} n TypeProd.proj ⟶ HomologyTheory n TypeProd.proj}
    {ev : HomologyTheory.{0} n TypeProd.proj ⟶ AlgDisk n TypeProd.proj}
    (adj : InfinityCat.Adjunction int ev)
    (hint : ∀ A (M : Mfld.{0} n), IsFactorizationHomology n TypeProd.proj A M
      (HomologyTheory.toHom n TypeProd.proj (int.hom.app _ A)))
    (hev : IsDiskRestriction n TypeProd.proj ev) (hadj : adj.IsAdjointEquivalence)
    {F : MfldOp.{0} n ⟶ nerve TypeProd} (hF : IsExcisive n TypeProd.proj F)
    (hdisk : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → ∃ S : Type,
      F.app _ (MfldOp.pt D) = nerveEquiv.symm (TypeProd.single.obj S) ∧ Nonempty (Unique S))
    (M : Mfld.{0} n) : ∃ S : Type,
      F.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeProd.single.obj S) ∧ Nonempty (Unique S) := by
  obtain ⟨G, rfl⟩ := exists_toHom_eq hF
  -- the value at `M` of the factorization homology of the restriction to disks
  obtain ⟨T, hT, ⟨uT⟩⟩ := nonempty_unique_of_isDiskColimit
    (A := AlgDisk.toHom n TypeProd.proj (ev.hom.app _ G)) (fun D hD => by
      rw [toHom_restriction hev G]
      exact hdisk D hD) (hint (ev.hom.app _ G) M)
  obtain ⟨X, hX⟩ := TypeProd.exists_of_mem_fibre_zero (n := 1)
    ((HomologyTheory.toHom n TypeProd.proj G).app _ (MfldOp.pt M))
    ((vertex_mem_fibre_iff _ _ _).2 ((congrArg
      (fun φ : MfldOp.{0} n ⟶ NFin.{1} => φ.app (op ⦋0⦌) (MfldOp.pt M)) hF.1.1).trans
        (MfldOp.proj_app_pt M)))
  have hX' : (HomologyTheory.toHom n TypeProd.proj G).app _ (MfldOp.pt M) =
      nerveEquiv.symm (TypeProd.single.obj (X 0)) :=
    hX.trans (congrArg (fun Y : Fin 1 → Type => nerveEquiv.symm ((TypeProd.fam 1).obj Y))
      (funext fun i => congrArg X (Subsingleton.elim i 0)))
  -- the component of the counit at the homology theory, evaluated at `M`
  let ε := (componentEdge adj.counit adj.ι₀_counit adj.ι₁_counit G).map
    (evalManifold TypeProd.proj M)
  have hε : IsInvertibleEdge ε := by
    refine IsInvertibleEdge.map (isInvertibleEdge_of_edge_eq ?_ (hadj.2 G)) _
    exact component_eq_app_σ adj.counit G
  obtain ⟨S, hS, ⟨e⟩⟩ := TypeProd.exists_eq_single_of_isInvertibleEdge
    (ε.ofEq (evalManifold_app TypeProd.proj M (int.hom.app _ (ev.hom.app _ G)))
      ((evalManifold_app TypeProd.proj M G).trans hX'))
    (isInvertibleEdge_of_edge_eq (f := ε) rfl hε)
  obtain rfl : T = S :=
    TypeProd.single_obj_injective (nerveEquiv.symm.injective (hT.symm.trans hS))
  exact ⟨X 0, hX', ⟨e.symm.unique⟩⟩

/-- If factorization homology and restriction to disks are an adjoint equivalence in dimension
`n` for every symmetric monoidal ∞-category of values that is compatible with sifted colimits,
then a homology theory of sets with one-point values on disks has one-point values on all
finitary `n`-manifolds. -/
theorem nonempty_unique_of_adjointEquivalence {n : ℕ}
    (H : ∀ {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q],
      (∀ K : SSet.{1}, (∀ m, Small.{0} (K.obj m)) → InfinityCat.IsSifted K →
        IsCompatibleWithColimitsOfShape K (𝟙 _) q) →
      ∃ (int : AlgDisk.{0} n q ⟶ HomologyTheory n q) (ev : HomologyTheory n q ⟶ AlgDisk n q)
        (adj : InfinityCat.Adjunction int ev),
        (∀ A (F : MfldOp.{0} n ⟶ V), F = HomologyTheory.toHom n q (int.hom.app _ A) →
          (∀ (M : TopCat.{0}) (hM : IsFinitaryManifold n M),
            IsFactorizationHomology n q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks n q F) ∧
          IsDiskRestriction n q ev ∧ adj.IsAdjointEquivalence)
    {F : MfldOp.{0} n ⟶ nerve TypeProd} (hF : IsExcisive n TypeProd.proj F)
    (hdisk : ∀ D : Mfld.{0} n, MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌) → ∃ S : Type,
      F.app _ (MfldOp.pt D) = nerveEquiv.symm (TypeProd.single.obj S) ∧ Nonempty (Unique S))
    (M : Mfld.{0} n) : ∃ S : Type,
      F.app _ (MfldOp.pt M) = nerveEquiv.symm (TypeProd.single.obj S) ∧ Nonempty (Unique S) := by
  obtain ⟨int, ev, adj, hint, hev, hadj⟩ := H TypeProd.proj fun K hK _ =>
    haveI := hK (op ⦋0⦌)
    TypeProd.isCompatibleWithColimitsOfShape_proj K
  exact nonempty_unique_of_isAdjointEquivalence adj (fun A N => (hint A _ rfl).1 N.1 N.2) hev hadj
    hF hdisk M

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
