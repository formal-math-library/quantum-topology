import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Bicategory
import Canon.Analysis.VonNeumannAlgebra.Factor
import Canon.Lemmas.FurtherNotions.ConnesFusion.MatrixUnit
import Canon.Lemmas.VonNeumann.ConnesFusion.Composite
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.Lemmas.VonNeumann.DiagonalTensor
import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Tests for the bicategory of bimodules

The choices of fusions and standard forms are harmless, the bimodules of homomorphisms are composed
as the homomorphisms, and the 2-endomorphisms of an identity are the centre.  The associators and
the unitors are unitary.  Over the scalars there are the Hilbert spaces with their tensor product,
over `ℂ ⊕ ℂ` the matrix units with the matrix product, and the factors span a bicategory.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

namespace BimoduleBicategory

open VonNeumannAlgebra

/-- The choice of fusions is harmless: every Connes fusion of two bimodules, over any standard form
of the middle algebra, is isomorphic to their composite. -/
theorem nonempty_comp_iso {P Q R : Obj.{u}} (X : P ⟶ Q) (Y : Q ⟶ R) (S : StandardForm Q.alg)
    (F : RelativeTensorProduct (M := P.alg) (P := R.alg) S X Y) :
    Nonempty (X ≫ Y ≅ (F.toBimodule : P ⟶ R)) :=
  ((nonempty_iso_comp_iff X Y _ S).2 ⟨F, rfl⟩).map Iso.symm

/-- The bimodule of a homomorphism `ρ` from `P` to `Q`: the standard form of `Q`, on which `P` acts
through `ρ`. -/
noncomputable abbrev ofHom {P Q : Obj.{u}} (ρ : NormalStarAlgHom P.alg Q.alg) : P ⟶ Q :=
  Q.std.toBimodule.restrict ρ (.id Q.alg)

/-- Composition with the bimodule of a homomorphism restricts the left action. -/
theorem nonempty_ofHom_comp_iso {P Q R : Obj.{u}} (ρ : NormalStarAlgHom P.alg Q.alg) (Y : Q ⟶ R) :
    Nonempty (ofHom ρ ≫ Y ≅ (Bimodule.restrict Y ρ (.id R.alg) : P ⟶ R)) := by
  let G := fusion Q.std.toBimodule Y
  obtain ⟨i⟩ := nonempty_comp_iso (ofHom ρ) Y Q.std
    { toBimodule := G.toBimodule.restrict ρ (.id R.alg)
      tmul := G.tmul
      inner_tmul := G.inner_tmul
      dense_span := G.dense_span
      left_tmul := fun x => G.left_tmul (ρ x)
      tmul_right := G.tmul_right }
  have h := congrArg (fun f : G.toBimodule ⟶ G.toBimodule => f.toCLM) (leftUnitor Y).hom_inv_id
  have h' := congrArg (fun f : (Y : Bimodule Q.alg R.alg) ⟶ Y => f.toCLM) (leftUnitor Y).inv_hom_id
  exact ⟨i ≪≫ ⟨(leftUnitor Y).hom.restrict ρ (.id R.alg), (leftUnitor Y).inv.restrict ρ (.id R.alg),
    Bimodule.Hom.ext h, Bimodule.Hom.ext h'⟩⟩

/-- The bimodules of homomorphisms are composed as the homomorphisms. -/
theorem nonempty_ofHom_comp_ofHom_iso {P Q R : Obj.{u}} (ρ : NormalStarAlgHom P.alg Q.alg)
    (σ : NormalStarAlgHom Q.alg R.alg) : Nonempty (ofHom ρ ≫ ofHom σ ≅ ofHom (σ.comp ρ)) :=
  nonempty_ofHom_comp_iso ρ (ofHom σ)

/-- Isomorphic algebras are equivalent objects. -/
theorem nonempty_equivalence_of_comp_eq {P Q : Obj.{u}} (ρ : NormalStarAlgHom P.alg Q.alg)
    (σ : NormalStarAlgHom Q.alg P.alg) (h : σ.comp ρ = .id P.alg) (h' : ρ.comp σ = .id Q.alg) :
    Nonempty (Bicategory.Equivalence P Q) := by
  obtain ⟨i⟩ := nonempty_ofHom_comp_ofHom_iso ρ σ
  obtain ⟨j⟩ := nonempty_ofHom_comp_ofHom_iso σ ρ
  rw [h] at i
  rw [h'] at j
  exact ⟨.mkOfAdjointifyCounit (f := ofHom ρ) (g := ofHom σ) i.symm j⟩

/-- The choice of standard forms is harmless: two standard forms of one algebra give equivalent
objects. -/
theorem nonempty_equivalence {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} (S T : StandardForm M) :
    Nonempty (Bicategory.Equivalence (of S) (of T)) :=
  nonempty_equivalence_of_comp_eq (.id M) (.id M) rfl rfl

/-- Every von Neumann algebra on a separable Hilbert space is an object. -/
theorem exists_obj (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H) :
    ∃ P : Obj.{0}, P.toVonNeumannAlgCat = ⟨H, M⟩ := by
  obtain ⟨S⟩ := nonempty_standardForm M
  exact ⟨of S, rfl⟩

/-- The composite of homomorphisms of bimodules side by side is their tensor product. -/
theorem hcomp_tmul {P Q R : Obj.{u}} {X X' : P ⟶ Q} {Y Y' : Q ⟶ R} (f : X ⟶ X') (g : Y ⟶ Y')
    (ξ : Q.std.boundedVectors X) (ξ' : Q.std.boundedVectors X')
    (h : ∀ v, ξ'.1 v = Bimodule.Hom.toCLM f (ξ.1 v)) (η : Bimodule.space Y) :
    Bimodule.Hom.toCLM (Bicategory.whiskerRight f Y ≫ Bicategory.whiskerLeft X' g)
      ((fusion X Y).tmul ξ η) = (fusion X' Y').tmul ξ' (Bimodule.Hom.toCLM g η) := by
  obtain rfl : ξ' = Q.std.boundedVectorsComp (Bimodule.Hom.toCLM f) (Bimodule.Hom.comp_right f) ξ :=
    Subtype.ext (ContinuousLinearMap.ext h)
  show (whiskerLeft X' g).toCLM ((whiskerRight f Y).toCLM _) = _
  rw [whiskerRight_tmul, whiskerLeft_tmul]

/-- The choice of associators is harmless: only one map takes `(ξ ⊠ η) ⊠ ζ` to `ξ ⊠ (η ⊠ ζ)`. -/
theorem eq_associator {P Q R T : Obj.{u}} (X : P ⟶ Q) (Y : Q ⟶ R) (Z : R ⟶ T)
    (i : (X ≫ Y) ≫ Z ≅ X ≫ Y ≫ Z)
    (hi : Bimodule.IsAssociator (fusion X Y) (fusion Y Z) (fusion (fusion X Y).toBimodule Z)
      (fusion X (fusion Y Z).toBimodule) i) : i = Bicategory.associator X Y Z :=
  Iso.ext <| hom_ext_triple fun ξ η ζ => (hi ξ η ζ).trans (associator_tmul X Y Z ξ η ζ).symm

/-- Only one map takes `n ⊠ η` to `n η`. -/
theorem eq_leftUnitor {P Q : Obj.{u}} (Y : P ⟶ Q) (i : 𝟙 P ≫ Y ≅ Y)
    (hi : Bimodule.IsLeftUnitor (fusion P.std.toBimodule Y) i) : i = Bicategory.leftUnitor Y :=
  Iso.ext <| hom_ext fun ξ η => by
    obtain ⟨n, hn⟩ := FieldTheoryResults.ConnesFusion.exists_rep_eq ξ
    obtain rfl : ξ = ⟨P.std.rep n, StandardForm.mem_boundedVectors.2
      (P.std.toBimodule.left_right_comm n)⟩ := Subtype.ext hn.symm
    exact (hi n η).trans (leftUnitor_tmul Y _ n η rfl).symm

/-- Only one map takes `ξ ⊠ v` to `ξ v`. -/
theorem eq_rightUnitor {P Q : Obj.{u}} (X : P ⟶ Q) (i : X ≫ 𝟙 Q ≅ X)
    (hi : Bimodule.IsRightUnitor (fusion X Q.std.toBimodule) i) : i = Bicategory.rightUnitor X :=
  Iso.ext <| hom_ext fun ξ v => (hi ξ v).trans (rightUnitor_tmul X ξ v).symm

/-- The associators are unitary. -/
theorem norm_associator {P Q R T : Obj.{u}} (X : P ⟶ Q) (Y : Q ⟶ R) (Z : R ⟶ T)
    (w : Bimodule.space ((X ≫ Y) ≫ Z)) :
    ‖Bimodule.Hom.toCLM (Bicategory.associator X Y Z).hom w‖ = ‖w‖ := by
  obtain ⟨i, hi, h⟩ := (fusion X Y).exists_associator (fusion (fusion X Y).toBimodule Z)
    (fusion Y Z) (fusion X (fusion Y Z).toBimodule)
  rw [← eq_associator X Y Z i fun ξ η ζ => h ξ η _ ζ fun _ => rfl]
  exact hi w

/-- The left unitors are unitary. -/
theorem norm_leftUnitor {P Q : Obj.{u}} (Y : P ⟶ Q) (w : Bimodule.space (𝟙 P ≫ Y)) :
    ‖Bimodule.Hom.toCLM (Bicategory.leftUnitor Y).hom w‖ = ‖w‖ := by
  obtain ⟨i, hi, h⟩ := (fusion P.std.toBimodule Y).exists_leftUnitor
  rw [← eq_leftUnitor Y i fun n η => h _ n η rfl]
  exact hi w

/-- The right unitors are unitary. -/
theorem norm_rightUnitor {P Q : Obj.{u}} (X : P ⟶ Q) (w : Bimodule.space (X ≫ 𝟙 Q)) :
    ‖Bimodule.Hom.toCLM (Bicategory.rightUnitor X).hom w‖ = ‖w‖ := by
  obtain ⟨i, hi, h⟩ := (fusion X Q.std.toBimodule).exists_rightUnitor
  rw [← eq_rightUnitor X i h]
  exact hi w

/-- Over the scalars bimodules are composed by the tensor product of Hilbert spaces: the vectors
`ξ ⊗ η` span the composite, with `⟪ξ ⊗ η, ξ' ⊗ η'⟫ = ⟪ξ, ξ'⟫ ⟪η, η'⟫`, and the algebras act on
`ξ` from the left and on `η` from the right. -/
theorem exists_comp_tensor {P Q R : Obj.{u}} (hQ : IsScalar Q.alg)
    [Nontrivial Q.toVonNeumannAlgCat.space] (X : P ⟶ Q) (Y : Q ⟶ R) :
    ∃ t : Bimodule.space X → Bimodule.space Y → Bimodule.space (X ≫ Y),
      (∀ ξ ξ' η η', ⟪t ξ η, t ξ' η'⟫_ℂ = ⟪ξ, ξ'⟫_ℂ * ⟪η, η'⟫_ℂ) ∧
      Dense (Submodule.span ℂ {w | ∃ ξ η, t ξ η = w} : Set (Bimodule.space (X ≫ Y))) ∧
      (∀ a ξ η, Bimodule.left (X ≫ Y) a (t ξ η) = t (Bimodule.left X a ξ) η) ∧
      ∀ b ξ η, (Bimodule.right (X ≫ Y) b).unop (t ξ η) = t ξ ((Bimodule.right Y b).unop η) := by
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one Q.std
  have hv' : ∀ ξ, (hQ.vector Q.std X v ξ).1 v = ξ := fun ξ => by simp [hv]
  refine ⟨fun ξ η => (fusion X Y).tmul (hQ.vector Q.std X v ξ) η, fun ξ ξ' η η' => ?_, ?_,
    fun a ξ η => ?_, fun b ξ η => (fusion X Y).tmul_right b _ η⟩
  · exact (hQ.inner_tmul (fusion X Y) hv _ _ η η').trans (by rw [hv', hv'])
  · refine (fusion X Y).dense_span.mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    refine ⟨ξ.1 v, η, congrArg (fun θ => (fusion X Y).tmul θ η) (Subtype.ext ?_)⟩
    refine ContinuousLinearMap.ext fun w => ?_
    conv_rhs => rw [hQ.eq_inner_smul Q.std hv w]
    exact (map_smul ξ.1 _ v).symm
  · exact (fusion X Y).left_tmul a _ _ η (ContinuousLinearMap.ext fun w =>
      (map_smul (Bimodule.left X a) ⟪v, w⟫_ℂ ξ).symm)

/-- The matrix unit in place `(i, j)`: a line on which `ℂ ⊕ ℂ` acts from the left through its `i`-th
entry and from the right through its `j`-th. -/
noncomputable abbrev matrixUnit (i j : Fin 2) : of Plane.diagStandard ⟶ of Plane.diagStandard :=
  FurtherNotions.MatrixUnit.line i j

/-- Over `ℂ ⊕ ℂ` bimodules are composed as matrices: the matrix units in places `(i, j)` and
`(j, k)` give the one in place `(i, k)`. -/
theorem nonempty_matrixUnit_comp_iso (i j k : Fin 2) :
    Nonempty (matrixUnit i j ≫ matrixUnit j k ≅ matrixUnit i k) :=
  nonempty_comp_iso (matrixUnit i j) (matrixUnit j k) Plane.diagStandard
    (FurtherNotions.MatrixUnit.product i j k)

/-- The other composites of matrix units are zero. -/
theorem subsingleton_matrixUnit_comp {i j k l : Fin 2} (h : j ≠ k) :
    Subsingleton (Bimodule.space (matrixUnit i j ≫ matrixUnit k l)) :=
  FurtherNotions.MatrixUnit.subsingleton_fusion h <| fusion (P := of Plane.diagStandard)
    (Q := of Plane.diagStandard) (R := of Plane.diagStandard) (matrixUnit i j) (matrixUnit k l)

/-- The 2-endomorphisms of the identity of `P` are the elements of the centre of `P`, acting on the
standard form. -/
theorem exists_central_eq (P : Obj.{u}) (f : 𝟙 P ⟶ 𝟙 P) :
    ∃ c : P.alg.toStarSubalgebra, (c : P.toVonNeumannAlgCat.space →L[ℂ] _) ∈ P.alg.commutant ∧
      Bimodule.Hom.toCLM f = P.std.rep c := by
  obtain ⟨c, hc⟩ := P.std.exists_rep_eq_of_commute fun y => Bimodule.Hom.comp_right f y
  refine ⟨c, mem_commutant_iff.2 fun g hg => ?_, hc.symm⟩
  have h : P.std.rep (c * ⟨g, hg⟩) = P.std.rep (⟨g, hg⟩ * c) := by
    rw [map_mul, map_mul, hc]
    exact Bimodule.Hom.comp_left f ⟨g, hg⟩
  exact (congrArg Subtype.val (P.std.rep_injective h)).symm

/-- Conversely, a central element of `P` is a 2-endomorphism of the identity. -/
theorem exists_end_eq (P : Obj.{u}) (c : P.alg.toStarSubalgebra)
    (hc : (c : P.toVonNeumannAlgCat.space →L[ℂ] _) ∈ P.alg.commutant) :
    ∃ f : 𝟙 P ⟶ 𝟙 P, Bimodule.Hom.toCLM f = P.std.rep c :=
  ⟨⟨P.std.rep c, fun x => by
    show P.std.rep c * P.std.rep x = P.std.rep x * P.std.rep c
    rw [← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (mem_commutant_iff.1 hc x x.2).symm), fun y =>
      P.std.toBimodule.left_right_comm c y⟩, rfl⟩

/-- The operator `diag (1, 2)` is a 2-endomorphism of the identity of `ℂ ⊕ ℂ`. -/
theorem exists_diagonal : ∃ f : 𝟙 (of Plane.diagStandard) ⟶ 𝟙 (of Plane.diagStandard),
    ∀ v : Plane.Space, Bimodule.Hom.toCLM f v = WithLp.toLp 2 ![v 0, 2 * v 1] := by
  have hc : Plane.op (Matrix.diagonal ![1, 2]) ∈ Plane.diag := Plane.mem_diag_iff.2 (by simp)
  obtain ⟨f, hf⟩ := exists_end_eq (of Plane.diagStandard) ⟨_, hc⟩ <|
    mem_commutant_iff.2 fun g hg => congrArg Subtype.val (Plane.diag_mul_comm ⟨g, hg⟩ ⟨_, hc⟩)
  refine ⟨f, fun v => (DFunLike.congr_fun hf v).trans (PiLp.ext fun i => ?_)⟩
  refine (Plane.diag_apply hc v i).trans ?_
  fin_cases i <;> simp

/-- An object is a factor exactly when its identity has only scalar 2-endomorphisms. -/
theorem isFactor_iff (P : Obj.{u}) :
    P.alg.IsFactor ↔ ∀ f : 𝟙 P ⟶ 𝟙 P, ∃ c : ℂ, Bimodule.Hom.toCLM f = c • 1 := by
  refine ⟨fun h f => ?_, fun h => ⟨Set.Subset.antisymm (fun c hc => ?_) ?_⟩⟩
  · obtain ⟨c, hc, hf⟩ := exists_central_eq P f
    obtain ⟨a, ha⟩ := h.inter_commutant.subset ⟨c.2, hc⟩
    refine ⟨a, ?_⟩
    rw [hf, show c = algebraMap ℂ P.alg.toStarSubalgebra a from Subtype.ext ha.symm,
      AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
    rfl
  · obtain ⟨f, hf⟩ := exists_end_eq P ⟨c, hc.1⟩ hc.2
    obtain ⟨a, ha⟩ := h f
    refine ⟨a, congrArg Subtype.val (P.std.rep_injective (?_ : P.std.rep
      (algebraMap ℂ P.alg.toStarSubalgebra a) = P.std.rep ⟨c, hc.1⟩))⟩
    rw [← hf, ha, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
    rfl
  · rintro _ ⟨a, rfl⟩
    exact ⟨P.alg.toStarSubalgebra.algebraMap_mem a,
      P.alg.commutant.toStarSubalgebra.algebraMap_mem a⟩

/-- Not every 2-morphism is invertible: the first coordinate projection is an idempotent
2-endomorphism of the identity of `ℂ ⊕ ℂ`. -/
theorem exists_idempotent : ∃ (P : Obj.{0}) (f : 𝟙 P ⟶ 𝟙 P), f ≫ f = f ∧ f ≠ 𝟙 (𝟙 P) := by
  obtain ⟨f, hf⟩ := exists_end_eq (of Plane.diagStandard) ⟨Plane.first, Plane.first_mem_diag⟩ <|
    mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (Plane.diag_mul_comm ⟨g, hg⟩ ⟨_, Plane.first_mem_diag⟩)
  change Bimodule.Hom.toCLM f = Plane.first at hf
  refine ⟨of Plane.diagStandard, f, Bimodule.Hom.ext ?_, fun h => ?_⟩
  · have h : Plane.first * Plane.first = Plane.first :=
      Plane.mat_injective (by rw [Plane.mat_mul]; simp [Plane.first])
    show Bimodule.Hom.toCLM f ∘L Bimodule.Hom.toCLM f = Bimodule.Hom.toCLM f
    rw [hf]
    exact h
  · have h1 := hf.symm.trans (congrArg Bimodule.Hom.toCLM h)
    change Plane.first = 1 at h1
    exact Plane.first_mul_lift_ne (by rw [h1, one_mul, mul_one])

/-- The factors with a standard form. -/
abbrev FactorObj : Type (u + 1) := {P : Obj.{u} // P.alg.IsFactor}

/-- The factors span a bicategory, in which identities have only scalar 2-endomorphisms. -/
theorem exists_smul_one_of_factor
    (P : Bicategory.InducedBicategory Obj.{u} (Subtype.val : FactorObj.{u} → Obj.{u}))
    (f : 𝟙 P ⟶ 𝟙 P) : ∃ c : ℂ, Bimodule.Hom.toCLM f.hom = c • 1 :=
  (isFactor_iff P.1).1 P.2 f.hom

/-- The scalars, as an object. -/
noncomputable abbrev scalars : Obj.{0} := of ScalarBimodule.standard

/-- The bicategory deloops the category of Hilbert spaces: these are the bimodules over the scalars,
and all bounded maps are homomorphisms. -/
theorem hom_scalars :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
      ∃ X : scalars ⟶ scalars, Nonempty (Bimodule.space X ≃ₗᵢ[ℂ] E)) ∧
    ∀ X Y : scalars ⟶ scalars, Function.Bijective fun f : X ⟶ Y => Bimodule.Hom.toCLM f := by
  refine ⟨fun E _ _ _ => ⟨ScalarBimodule.ofSpace E, ⟨.refl ℂ E⟩⟩, fun X Y =>
    ⟨fun f g => Bimodule.Hom.ext, fun f => ⟨⟨f, fun x => ?_, fun y => ?_⟩, rfl⟩⟩⟩
  · obtain ⟨c, rfl⟩ := ScalarBimodule.isScalar x
    ext v
    simp
  · exact ScalarBimodule.isScalar.commute_right Y f y

end BimoduleBicategory
