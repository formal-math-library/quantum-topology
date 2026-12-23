/-
Finitely many charts of the stack of bundles as one affine chart.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Assembly
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.AffineSchematic
import Mathlib.RingTheory.Smooth.Pi

/-!
# Finite unions of charts

Finitely many smooth affine schemes, each smooth over the stack of bundles, form one smooth
affine scheme with an affine smooth morphism to the stack.

## Main results

* `ClassicalLanglands.BunG.exists_affine_union`
* `ClassicalLanglands.BunG.exists_affine_union_universalFrames`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **A finite union of charts**: finitely many smooth affine schemes smooth over the stack of
bundles are the members of one smooth affine scheme, affine and smooth over the stack. -/
theorem exists_affine_union {ι : Type u} [Finite ι] {B : ι → Type u} [∀ i, CommRing (B i)]
    [∀ i, Algebra k (B i)] [∀ i, Algebra.Smooth k (B i)]
    {T : ∀ i, TwoChartTorsor H C.toTwoChartCurve (B i)} (M : ∀ i, Model (T i))
    (hM : ∀ i, (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      @Smooth (M i).obj) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))),
      let z : Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
        ⟨(Spec (.of R)).asOver (Spec (.of k)), P⟩
      Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z ∧ ∀ i, Nonempty ((M i).obj ⟶ z) := by
  let p := (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _)
  have hp : p.IsStackInGroupoids _ := isStackInGroupoids_spec
  have hJ := Functor.zariskiTopology_over_le_etaleTopology_over (Spec (CommRingCat.of k))
  obtain ⟨a, m, hm⟩ := Functor.exists_isDisjointCover hp hJ fun i => (M i).obj
  let f (i : ι) : Spec (CommRingCat.of (B i)) ⟶ a.base.left := (p.map (m i)).left
  have (i : ι) : IsOpenImmersion (f i) := hm.isOpenImmersion i
  -- the base of the union is the spectrum of the product
  let d : (∐ fun i => Spec (CommRingCat.of (B i))) ⟶ a.base.left :=
    Sigma.desc f
  have : IsOpenImmersion d := isOpenImmersion_sigmaDesc
    (fun i => Spec (CommRingCat.of (B i))) f fun i j hij =>
    Set.disjoint_iff_forall_ne.2 (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
      exact hij (hm.eq_of_mem e))
  have : Surjective d := ⟨fun s => by
    obtain ⟨i, x, hx⟩ := hm.exists_mem s
    refine ⟨Sigma.ι (fun i => Spec (CommRingCat.of (B i))) i x, ?_⟩
    exact ((Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun v => v x) (Sigma.ι_desc f i))).trans hx⟩
  have : IsIso d := (isIso_iff_isOpenImmersion_and_surjective d).2 ⟨inferInstance, inferInstance⟩
  let e : Spec (CommRingCat.of (∀ i, B i)) ⟶ a.base.left :=
    CategoryTheory.inv (sigmaSpec fun i => CommRingCat.of (B i)) ≫ d
  have he (i : ι) :
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom B i)) ≫ e = f i := by
    change _ ≫ CategoryTheory.inv (sigmaSpec fun i => CommRingCat.of (B i)) ≫ d = _
    rw [← ι_sigmaSpec (fun i => CommRingCat.of (B i)) i, Category.assoc,
      IsIso.hom_inv_id_assoc]
    exact Sigma.ι_desc _ _
  have hb : e ≫ a.base.hom = Spec.map (CommRingCat.ofHom (algebraMap k (∀ i, B i))) := by
    refine (cancel_epi (sigmaSpec fun i => CommRingCat.of (B i))).1 (Sigma.hom_ext _ _ fun i => ?_)
    rw [← Category.assoc, ι_sigmaSpec, reassoc_of% he i, ← Category.assoc, ι_sigmaSpec,
      ← Spec.map_comp]
    exact Over.w (p.map (m i))
  let j : (Spec (.of (∀ i, B i))).asOver (Spec (.of k)) ⟶ a.base := Over.homMk e hb
  let z : Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
    ⟨(Spec (.of (∀ i, B i))).asOver (Spec (.of k)), a.torsor.pullback (X ◁ j)⟩
  let u : z ⟶ a := { base := j, map := .ofPullback _ _ }
  have : IsIso (p.map u) := by
    have : IsIso ((Over.forget _).map u.base) := inferInstanceAs (IsIso e)
    exact isIso_of_reflects_iso u.base (Over.forget _)
  have := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := p) u
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have hΔ : p.HasSchematicDiagonal @IsAffineHom := Bun.hasSchematicDiagonal_isAffineHom
  have hz : p.IsSchematicAt @Smooth z :=
    (Functor.isSchematicAt_of_isDisjointCover hp hJ hm hM).of_iso (asIso u)
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    smooth_isStableUnderBaseChange.respectsIso
  have hsm : Algebra.Smooth k (∀ i, B i) := by
    refine RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap k (∀ i, B i)))).1 ?_)
    rw [← hb]
    refine (MorphismProperty.cancel_left_of_respectsIso @Smooth e _).2
      ((IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth)
        (Scheme.Cover.mkOfCovers ι _ (fun i => (p.map (m i)).left) hm.exists_mem
          hm.isOpenImmersion)).2 fun (i : ι) => ?_)
    change Smooth ((p.map (m i)).left ≫ (p.obj a).hom)
    rw [Over.w (p.map (m i))]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap k (B i)))).2 (RingHom.smooth_algebraMap.2 inferInstance)
  have : IsAffineHom (p.obj z).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  exact ⟨∀ i, B i, inferInstance, inferInstance, hsm, z.torsor,
    hz.inf_isAffineHom hΔ, fun i => ⟨m i ≫ CategoryTheory.inv u⟩⟩

/-- Finitely many systems of universal framed families with finitely many members form one smooth
affine chart of the stack of bundles. -/
theorem exists_affine_union_universalFrames [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {m : ℤ} {a : ℕ}
    (F : UniversalFrames C.toTwoChartCurve c m a) [Finite F.ι] :
    ∃ (M : ∀ i, Model (F.U i)) (R : Type u) (_ : CommRing R) (_ : Algebra k R)
      (_ : Algebra.Smooth k R) (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))),
      let z : Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
        ⟨(Spec (.of R)).asOver (Spec (.of k)), P⟩
      Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) z ∧ ∀ i, Nonempty ((M i).obj ⟶ z) := by
  have (i : F.ι) : Algebra.Smooth k (F.B i) :=
    ⟨F.formallySmooth i hc hμ, F.finitePresentation i⟩
  let M := fun i => (nonempty_model (F.U i)).some
  exact ⟨M, exists_affine_union M fun i t => by
    obtain ⟨c, φ, ψ, h, hψ⟩ := F.isSchematicAt hc (M i) t
    exact ⟨c, φ, ψ, h, hψ.smooth⟩⟩

end ClassicalLanglands.BunG
