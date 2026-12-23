/-
Evaluation of homology theories and of disk algebras for manifolds with a structure on their
basics.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.TruthValues

/-!
# Functors into homology theories for `B`-manifolds

A functor from `C` to homology theories for `B`-manifolds is a map of two variables on
`B`-manifolds and `C` over pointed finite sets whose restriction at every vertex of `C` is
⊗-excisive and continuous.  Two such functors are equivalent when their maps of two variables
are.  Restriction to disks is a functor as soon as the inclusion of disks is symmetric monoidal.

## Main definitions and results

* `BManifold.evalHomologyTheory`, `BManifold.evalAlgDisk`: the evaluations.
* `BManifold.exists_toHomologyTheory`: functors into homology theories from maps of two variables.
* `BManifold.areNaturallyEquivalent_of_evalHomologyTheory`: natural equivalences from equivalences
  of the maps of two variables.
* `BManifold.exists_isDiskRestriction`: restriction to disks exists.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)
  {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]
  {C : SSet.{1}}

/-- The evaluation of homology theories: the map of two variables that sends a family of
`B`-manifolds and a homology theory to the value of the theory at the family. -/
def evalHomologyTheory : mfldTensor B P ⊗ (HomologyTheory B q P).obj ⟶ V :=
  MonoidalClosed.uncurry ((fullSubcomplex _ _).ι ≫ (FunTensor (mfldTensor.proj B P) q).ι)

/-- The evaluation of disk algebras: the map of two variables that sends a family of disks and
an algebra to the value of the algebra at the family. -/
def evalAlgDisk : (Disk B P : SSet.{1}) ⊗ (AlgDisk B q P).obj ⟶ V :=
  MonoidalClosed.uncurry (FunTensor (Disk.proj B P) q).ι

/-- The restriction of the evaluation at a homology theory is its underlying functor. -/
theorem lift_const_evalHomologyTheory (F : (HomologyTheory B q P).obj _⦋0⦌) :
    lift (𝟙 _) (SSet.const F) ≫ evalHomologyTheory B P q = HomologyTheory.toHom q F :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((fullSubcomplex _ _).ι ≫ (FunTensor (mfldTensor.proj B P) q).ι) F).symm

/-- The restriction of the evaluation at a disk algebra is its underlying map. -/
theorem lift_const_evalAlgDisk (A : (AlgDisk B q P).obj _⦋0⦌) :
    lift (𝟙 _) (SSet.const A) ≫ evalAlgDisk B P q = AlgDisk.toHom q A :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry (FunTensor (Disk.proj B P) q).ι A).symm

/-- The evaluation of homology theories lies over pointed finite sets. -/
theorem evalHomologyTheory_comp_proj :
    evalHomologyTheory B P q ≫ q = fst _ _ ≫ mfldTensor.proj B P := by
  refine (congrArg (· ≫ q) (MonoidalClosed.uncurry_natural_left _ _)).trans ?_
  refine ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (HomologyTheories.uncurry_funTensor_ι_comp _ q))).trans ?_
  exact whiskerLeft_fst_assoc _ _ _

/-- The evaluation of disk algebras lies over pointed finite sets. -/
theorem evalAlgDisk_comp_proj : evalAlgDisk B P q ≫ q = fst _ _ ≫ Disk.proj B P :=
  HomologyTheories.uncurry_funTensor_ι_comp _ q

/-- A map over pointed finite sets from the product of `B`-manifolds and `C` whose restrictions
at the vertices of `C` are ⊗-excisive and continuous is the map of two variables of a functor
from `C` to homology theories. -/
theorem exists_toHomologyTheory (G : mfldTensor B P ⊗ C ⟶ V)
    (hG : G ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    (hex : ∀ c : C _⦋0⦌, IsExcisive B q (lift (𝟙 _) (SSet.const c) ≫ G) ∧
      IsContinuous B q (lift (𝟙 _) (SSet.const c) ≫ G)) :
    ∃ φ : C ⟶ (HomologyTheory B q P).obj, mfldTensor B P ◁ φ ≫ evalHomologyTheory B P q = G := by
  have hv : ∀ c : C _⦋0⦌, (homVertexEquiv _ V).symm ((MonoidalClosed.curry G).app _ c) =
      lift (𝟙 _) (SSet.const c) ≫ G := fun c => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have h₁ : Subcomplex.range (MonoidalClosed.curry G) ≤ FunTensor (mfldTensor.proj B P) q :=
    le_inf (HomologyTheories.range_curry_le_fibre q _ G hG) (range_le_fullSubcomplex _ fun c =>
      (congrArg (IsSymMonFunctor (mfldTensor.proj B P) q) (hv c)).mpr (hex c).1.1)
  have h₂ : Subcomplex.range (Subcomplex.lift (MonoidalClosed.curry G) h₁) ≤
      fullSubcomplex (FunTensor (mfldTensor.proj B P) q : SSet.{1})
        {F | IsExcisive B q ((homVertexEquiv (mfldTensor B P) V).symm F.1) ∧
          IsContinuous B q ((homVertexEquiv (mfldTensor B P) V).symm F.1)} :=
    range_le_fullSubcomplex _ fun c =>
      (congrArg (fun F => IsExcisive B q F ∧ IsContinuous B q F) (hv c)).mpr (hex c)
  refine ⟨Subcomplex.lift _ h₂, (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_⟩
  refine (congrArg MonoidalClosed.uncurry ?_).trans (MonoidalClosed.uncurry_curry G)
  exact (Category.assoc _ _ _).symm

/-- A functor into homology theories is determined by its map of two variables. -/
theorem eq_of_whiskerLeft_evalHomologyTheory {φ ψ : C ⟶ (HomologyTheory B q P).obj}
    (h : mfldTensor B P ◁ φ ≫ evalHomologyTheory B P q =
      mfldTensor B P ◁ ψ ≫ evalHomologyTheory B P q) :
    φ = ψ :=
  (cancel_mono ((fullSubcomplex _ _).ι ≫ (FunTensor (mfldTensor.proj B P) q).ι)).1
    (MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_natural_left _ _).trans
      (h.trans (MonoidalClosed.uncurry_natural_left _ _).symm)))

/-- The restriction at a vertex of the map of two variables of a functor into homology theories
is the theory that the functor takes there. -/
theorem lift_const_whiskerLeft_evalHomologyTheory (φ : C ⟶ (HomologyTheory B q P).obj)
    (c : C _⦋0⦌) :
    lift (𝟙 _) (SSet.const c) ≫ mfldTensor B P ◁ φ ≫ evalHomologyTheory B P q =
      HomologyTheory.toHom q (φ.app _ c) := by
  rw [lift_whiskerLeft_assoc, const_comp, lift_const_evalHomologyTheory]

/-- Functors into homology theories whose maps of two variables are equivalent over pointed
finite sets are naturally equivalent. -/
theorem areNaturallyEquivalent_of_evalHomologyTheory {φ ψ : C ⟶ (HomologyTheory B q P).obj}
    (h : AreNaturallyEquivalentOver q (mfldTensor B P ◁ φ ≫ evalHomologyTheory B P q)
      (mfldTensor B P ◁ ψ ≫ evalHomologyTheory B P q)) :
    AreNaturallyEquivalent φ ψ := by
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  have hbase : ∀ χ : C ⟶ (HomologyTheory B q P).obj,
      (mfldTensor B P ◁ χ ≫ evalHomologyTheory B P q) ≫ q = fst _ _ ≫ mfldTensor.proj B P :=
    fun χ => by
    rw [Category.assoc, evalHomologyTheory_comp_proj, whiskerLeft_fst_assoc]
  have hA : ∀ (j : C ⟶ C ⊗ Δ[1]) (χ : C ⟶ (HomologyTheory B q P).obj),
      mfldTensor B P ◁ j ≫ (α_ (mfldTensor B P) C Δ[1]).inv ≫ H =
          mfldTensor B P ◁ χ ≫ evalHomologyTheory B P q →
        ∀ c, IsExcisive B q
            (lift (𝟙 _) (SSet.const (j.app _ c)) ≫ (α_ (mfldTensor B P) C Δ[1]).inv ≫ H) ∧
          IsContinuous B q
            (lift (𝟙 _) (SSet.const (j.app _ c)) ≫ (α_ (mfldTensor B P) C Δ[1]).inv ≫ H) := by
    intro j χ hj c
    have e : lift (𝟙 _) (SSet.const (j.app _ c)) ≫ (α_ (mfldTensor B P) C Δ[1]).inv ≫ H =
        HomologyTheory.toHom q (χ.app _ c) := by
      rw [← lift_const_whiskerLeft_evalHomologyTheory B P q χ c, ← hj, lift_whiskerLeft_assoc,
        const_comp]
    rw [e]
    exact (vertex_mem_fullSubcomplex_iff _).1 (χ.app _ c).2
  have e₀ : mfldTensor B P ◁ ι₀ ≫ (α_ (mfldTensor B P) C Δ[1]).inv = ι₀ := by
    ext m x <;> rfl
  have e₁ : mfldTensor B P ◁ ι₁ ≫ (α_ (mfldTensor B P) C Δ[1]).inv = ι₁ := by
    ext m x <;> rfl
  have g₀ : mfldTensor B P ◁ ι₀ ≫ (α_ (mfldTensor B P) C Δ[1]).inv ≫ H =
      mfldTensor B P ◁ φ ≫ evalHomologyTheory B P q := by rw [reassoc_of% e₀, h₀]
  have g₁ : mfldTensor B P ◁ ι₁ ≫ (α_ (mfldTensor B P) C Δ[1]).inv ≫ H =
      mfldTensor B P ◁ ψ ≫ evalHomologyTheory B P q := by rw [reassoc_of% e₁, h₁]
  obtain ⟨T, hT⟩ := exists_toHomologyTheory B P q ((α_ (mfldTensor B P) C Δ[1]).inv ≫ H)
    (by rw [Category.assoc, hq, hbase]; ext m x; rfl)
    (fun z => by
      obtain hz | hz := cylinder_vertex_cases z
      · exact hz ▸ hA _ φ g₀ z.1
      · exact hz ▸ hA _ ψ g₁ z.1)
  refine ⟨T, eq_of_whiskerLeft_evalHomologyTheory B P q ?_,
    eq_of_whiskerLeft_evalHomologyTheory B P q ?_, ?_⟩
  · rw [whiskerLeft_comp, Category.assoc, hT, g₀]
  · rw [whiskerLeft_comp, Category.assoc, hT, g₁]
  have : Quasicategory (NFin.{1}) := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine HomologyTheories.isInvertibleTransformation_fullSubcomplex _ T
    (HomologyTheories.isInvertibleTransformation_funTensor _ ?_)
  have e : (α_ (mfldTensor B P) C Δ[1]).hom ≫ MonoidalClosed.uncurry ((T ≫ (fullSubcomplex _ _).ι) ≫
      (FunTensor (mfldTensor.proj B P) q).ι) = H := by
    rw [← Iso.eq_inv_comp]
    exact (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)).trans
      ((MonoidalClosed.uncurry_natural_left _ _).trans hT)
  exact e.symm ▸ hH

/-- Restriction to disks is a functor from homology theories to disk algebras when the inclusion
of disks is a symmetric monoidal functor. -/
theorem exists_isDiskRestriction
    (hι : IsSymMonFunctor (Disk.proj B P) (mfldTensor.proj B P) (Disk B P).ι) :
    ∃ res : HomologyTheory B q P ⟶ AlgDisk B q P, IsDiskRestriction q res := by
  have hle : Subcomplex.range ((FunTensor (mfldTensor.proj B P) q).ι ≫
      (MonoidalClosed.pre (Disk B P).ι).app V) ≤ FunTensor (Disk.proj B P) q := by
    refine (Subcomplex.range_comp _ _).trans_le ?_
    refine le_trans (Subcomplex.image_monotone _ ?_)
      (HigherCat.image_fibre_inf_fullSubcomplex_pre_le
        (P := IsSymMonFunctor (mfldTensor.proj B P) q) (Disk B P).ι q (mfldTensor.proj B P)
        fun M hM => ⟨(Category.assoc _ _ _).trans (congrArg _ hM.1),
          fun e he => hM.2 _ (hι.2 e he)⟩)
    rintro Δ _ ⟨x, rfl⟩
    exact x.2
  refine ⟨ObjectProperty.homMk ((fullSubcomplex _ _).ι ≫ Subcomplex.lift _ hle),
    ObjectProperty.homMk (Subcomplex.lift _ hle), Subcomplex.lift_ι _ hle, rfl⟩

variable {B P q}

/-- Evaluation of algebras after restriction to disks is evaluation of homology theories on
disks. -/
theorem whiskerLeft_comp_evalAlgDisk {res : HomologyTheory B q P ⟶ AlgDisk B q P}
    (hres : IsDiskRestriction q res) :
    (Disk B P : SSet.{1}) ◁ res.hom ≫ evalAlgDisk B P q =
      (Disk B P).ι ▷ (HomologyTheory B q P).obj ≫ evalHomologyTheory B P q := by
  obtain ⟨R, hR, e⟩ := hres
  have sq : ∀ {X W C D T : SSet.{1}} {i : W ⟶ X} {f : C ⟶ D} {a : D ⟶ (ihom W).obj T}
      {b : C ⟶ (ihom X).obj T}, f ≫ a = b ≫ (MonoidalClosed.pre i).app T →
        W ◁ f ≫ MonoidalClosed.uncurry a = i ▷ C ≫ MonoidalClosed.uncurry b := by
    intro X W C D T i f a b h
    apply MonoidalClosed.curry_injective
    rw [← MonoidalClosed.uncurry_natural_left, MonoidalClosed.curry_uncurry,
      ← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry, h]
  exact sq ((congrArg (· ≫ (FunTensor (Disk.proj B P) q).ι) e).trans ((Category.assoc _ _ _).trans
    ((congrArg _ hR).trans (Category.assoc _ _ _).symm)))

/-- A functor into homology theories followed by restriction to disks is, as a map of two
variables, that functor with the first variable restricted to disks. -/
theorem whiskerLeft_comp_diskRestriction_evalAlgDisk {res : HomologyTheory B q P ⟶ AlgDisk B q P}
    (hres : IsDiskRestriction q res) {φ : C ⟶ (HomologyTheory B q P).obj}
    {G : mfldTensor B P ⊗ C ⟶ V} (hφ : mfldTensor B P ◁ φ ≫ evalHomologyTheory B P q = G) :
    (Disk B P : SSet.{1}) ◁ (φ ≫ res.hom) ≫ evalAlgDisk B P q = (Disk B P).ι ▷ C ≫ G := by
  rw [whiskerLeft_comp, Category.assoc, whiskerLeft_comp_evalAlgDisk hres, whisker_exchange_assoc,
    hφ]

/-- A map of two variables that is evaluation on disks is, with restriction to disks substituted
in its second variable, evaluation of homology theories there. -/
theorem whiskerRight_comp_whiskerLeft_comp {res : HomologyTheory B q P ⟶ AlgDisk B q P}
    (hres : IsDiskRestriction q res) {G : mfldTensor B P ⊗ (AlgDisk B q P).obj ⟶ V}
    (hG : (Disk B P).ι ▷ (AlgDisk B q P).obj ≫ G = evalAlgDisk B P q) :
    (Disk B P).ι ▷ (HomologyTheory B q P).obj ≫ mfldTensor B P ◁ res.hom ≫ G =
      (Disk B P).ι ▷ (HomologyTheory B q P).obj ≫ evalHomologyTheory B P q := by
  rw [← whiskerLeft_comp_evalAlgDisk hres, ← hG, whisker_exchange_assoc]

/-- A map of two variables that is evaluation on disks restricts at each algebra to a map that
extends it. -/
theorem ι_comp_lift_const_comp {G : mfldTensor B P ⊗ (AlgDisk B q P).obj ⟶ V}
    (hG : (Disk B P).ι ▷ (AlgDisk B q P).obj ≫ G = evalAlgDisk B P q)
    (A : (AlgDisk B q P).obj _⦋0⦌) :
    (Disk B P).ι ≫ lift (𝟙 _) (SSet.const A) ≫ G = AlgDisk.toHom q A := by
  rw [← lift_const_evalAlgDisk, ← hG, lift_whiskerRight_assoc, Category.id_comp,
    comp_lift_assoc, Category.comp_id, SSet.comp_const]

end BManifold
