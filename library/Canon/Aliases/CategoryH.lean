import Mathlib.RepresentationTheory.FDRep
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.RepresentationTheory.Invariants
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing


namespace Aliases.CategoryH

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite Simplicial


theorem homotopyCategory_agreement {ι V : Type*} [Category V] [Preadditive V]
    (c : ComplexShape ι) :
    (∀ X : HomotopyCategory V c, ∃ C : HomologicalComplex V c,
        (HomotopyCategory.quotient V c).obj C = X) ∧
    (∀ {C D : HomologicalComplex V c}
        (φ : (HomotopyCategory.quotient V c).obj C ⟶ (HomotopyCategory.quotient V c).obj D),
        ∃ f : C ⟶ D, (HomotopyCategory.quotient V c).map f = φ) ∧
    ∀ {C D : HomologicalComplex V c} (f g : C ⟶ D),
      (HomotopyCategory.quotient V c).map f = (HomotopyCategory.quotient V c).map g ↔
        Nonempty (Homotopy f g) :=
  ⟨HomotopyCategory.quotient_obj_surjective,
    fun φ => (HomotopyCategory.quotient V c).map_surjective φ,
    fun f g => ⟨fun h => ⟨HomotopyCategory.homotopyOfEq f g h⟩,
      fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy f g h⟩⟩


theorem total_agreement {C : Type*} [Category C] [Preadditive C]
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (p q n : ℤ) (h : p + q = n) :
    K.ιTotal (ComplexShape.up ℤ) p q n h ≫ (K.total (ComplexShape.up ℤ)).d n (n + 1) =
      (K.d p (p + 1)).f q ≫ K.ιTotal (ComplexShape.up ℤ) (p + 1) q (n + 1) (by
        simp [ComplexShape.π] at h ⊢; omega) +
      p.negOnePow • ((K.X p).d q (q + 1) ≫ K.ιTotal (ComplexShape.up ℤ) p (q + 1) (n + 1) (by
        simp [ComplexShape.π] at h ⊢; omega)) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq K (ComplexShape.up ℤ) (i₁' := p + 1) rfl q (n + 1)
      (by simp [ComplexShape.π] at h ⊢; omega),
    HomologicalComplex₂.d₂_eq K (ComplexShape.up ℤ) p (i₂' := q + 1) rfl (n + 1)
      (by simp [ComplexShape.π] at h ⊢; omega)]
  congr 1
  exact one_smul _ _

theorem total_diagonal_coproduct {C : Type*} [Category C] [Preadditive C]
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] {A : C} (n : ℤ)
    (f : ∀ (p q : ℤ), p + q = n → ((K.X p).X q ⟶ A)) :
    ∃! φ : (K.total (ComplexShape.up ℤ)).X n ⟶ A,
      ∀ (p q : ℤ) (hpq : p + q = n), K.ιTotal (ComplexShape.up ℤ) p q n hpq ≫ φ = f p q hpq :=
  ⟨K.totalDesc (c₁₂ := ComplexShape.up ℤ) (i₁₂ := n) f,
    fun p q hpq => K.ι_totalDesc (c₁₂ := ComplexShape.up ℤ) (i₁₂ := n) f p q hpq,
    fun φ hφ => HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ) fun p q hpq => by
      rw [hφ p q hpq, K.ι_totalDesc (c₁₂ := ComplexShape.up ℤ) (i₁₂ := n) f p q hpq]⟩


theorem tensorObj_agreement {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M N : HomologicalComplex C (ComplexShape.up ℤ))
    [M.HasTensor N] (j k i : ℤ) (h : j + k = i) :
    M.ιTensorObj N j k i h ≫ (M.tensorObj N).d i (i + 1) =
      (M.d j (j + 1) ▷ N.X k) ≫ M.ιTensorObj N (j + 1) k (i + 1) (by omega) +
      j.negOnePow • (M.X j ◁ N.d k (k + 1)) ≫ M.ιTensorObj N j (k + 1) (i + 1) (by omega) := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq M N _ _ (i₁' := j + 1) rfl k (i + 1)
      (by simp [ComplexShape.π]; omega),
    HomologicalComplex.mapBifunctor.d₂_eq M N _ _ j (i₂' := k + 1) rfl (i + 1)
      (by simp [ComplexShape.π]; omega)]
  congr 1
  exact one_smul _ _


theorem standardResolution_d_agreement {G : Type} [Group G] (n : ℕ) (c : Fin (n + 2) → G) :
    ((Rep.standardResolution ℤ G).complex.d (n + 1) n).hom
        (MonoidAlgebra.single c 1 : MonoidAlgebra ℤ (Fin (n + 2) → G)) =
      (∑ p : Fin (n + 2), MonoidAlgebra.single (c ∘ p.succAbove) ((-1 : ℤ) ^ p.val) :
        MonoidAlgebra ℤ (Fin (n + 1) → G)) :=
  (Rep.standardComplex.d_apply ℤ G _).trans (Rep.standardComplex.d_of c)

theorem standardComplex_X_agreement {G : Type} [Group G] (n : ℕ) (g : G) (c : Fin (n + 1) → G) :
    (Rep.ofMulAction ℤ G (Fin (n + 1) → G)).ρ g
        (MonoidAlgebra.single c 1 : MonoidAlgebra ℤ (Fin (n + 1) → G)) =
        (MonoidAlgebra.single (fun i => g * c i) 1 : MonoidAlgebra ℤ (Fin (n + 1) → G)) ∧
      Nonempty ((Rep.standardComplex ℤ G).X n ≅ Rep.ofMulAction ℤ G (Fin (n + 1) → G)) :=
  ⟨Representation.ofMulAction_single g c 1, ⟨Rep.standardComplex.xIso ℤ G n⟩⟩


theorem invariants_agreement {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W]
    [Module k W] [DistribMulAction G W] [SMulCommClass G k W] (w : W) :
    w ∈ (Representation.ofDistribMulAction k G W).invariants ↔ ∀ g : G, g • w = w := by
  simp [Representation.mem_invariants]

theorem invariants_value (w : ℚ) :
    w ∈ (Representation.ofDistribMulAction ℚ ℤˣ ℚ).invariants ↔ w = 0 := by
  rw [invariants_agreement]
  constructor
  · intro h
    have := h (-1)
    rw [Units.neg_smul, one_smul] at this
    linarith
  · rintro rfl g
    exact smul_zero g


theorem kanComplex_agreement (S : SSet) :
    SSet.KanComplex S ↔ ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄ (σ₀ : (Λ[n + 1, i] : SSet) ⟶ S),
      ∃ σ : Δ[n + 1] ⟶ S, σ₀ = Λ[n + 1, i].ι ≫ σ := by
  refine ⟨fun _ n i σ₀ => SSet.KanComplex.hornFilling σ₀, fun h => ?_⟩
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨σ, hσ⟩ := h (hf.desc)
  exact ⟨σ, fun j hj => by
    rw [← hf.ι_desc j hj, hσ, ← Category.assoc, SSet.horn.ι_ι]⟩


theorem presheaf_agreement {X : TopCat.{u}} (F : TopologicalSpace.Opens X → Type u)
    (res : ∀ U V : TopologicalSpace.Opens X, U ≤ V → F V → F U) :
    (∃ P : TopCat.Presheaf (Type u) X, ∃ e : ∀ U, P.obj (op U) ≃ F U,
      ∀ U V (h : U ≤ V) x, e U (P.map (homOfLE h).op x) = res U V h (e V x)) ↔
    (∀ U x, res U U le_rfl x = x) ∧
      ∀ U V W (h₁ : U ≤ V) (h₂ : V ≤ W) x,
        res U W (h₁.trans h₂) x = res U V h₁ (res V W h₂ x) := by
  constructor
  · rintro ⟨P, e, he⟩
    refine ⟨fun U x => ?_, fun U V W h₁ h₂ x => ?_⟩
    · obtain ⟨y, rfl⟩ := (e U).surjective x
      rw [← he, show (homOfLE (le_refl U)).op = 𝟙 (op U) from Subsingleton.elim _ _,
        Functor.map_id_apply]
    · obtain ⟨y, rfl⟩ := (e W).surjective x
      rw [← he, ← he, ← he, ← Functor.map_comp_apply]
      rfl
  · rintro ⟨hid, hcomp⟩
    refine ⟨{ obj := fun U => F U.unop
              map := fun f => TypeCat.ofHom (res _ _ (leOfHom f.unop))
              map_id := fun U => by ext x; exact hid U.unop x
              map_comp := fun f g => by ext x; exact hcomp _ _ _ _ _ x },
      fun _ => Equiv.refl _, fun _ _ _ _ => rfl⟩

theorem isSheaf_agreement {X : TopCat.{u}} (F : TopCat.Presheaf (Type u) X) :
    F.IsSheaf ↔ ∀ ⦃ι : Type u⦄ (U : ι → TopologicalSpace.Opens X) (a : ∀ i, F.obj (op (U i))),
      (∀ i j, F.map (TopologicalSpace.Opens.infLELeft (U i) (U j)).op (a i) =
        F.map (TopologicalSpace.Opens.infLERight (U i) (U j)).op (a j)) →
      ∃! s : F.obj (op (iSup U)), ∀ i, F.map (TopologicalSpace.Opens.leSupr U i).op s = a i :=
  TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types F

theorem sheaf_agreement {X : TopCat.{u}} (F : TopCat.Sheaf (Type u) X) {ι : Type u}
    (U : ι → TopologicalSpace.Opens X) (a : ∀ i, F.obj.obj (op (U i)))
    (ha : ∀ i j, F.obj.map (TopologicalSpace.Opens.infLELeft (U i) (U j)).op (a i) =
        F.obj.map (TopologicalSpace.Opens.infLERight (U i) (U j)).op (a j)) :
    ∃! s : F.obj.obj (op (iSup U)), ∀ i, F.obj.map (TopologicalSpace.Opens.leSupr U i).op s = a i :=
  (isSheaf_agreement F.obj).1 F.property U a ha


theorem fdRep_agreement {k G : Type u} [Field k] [Group G] (V W : FDRep k G) (v : V) (w : W) :
    (β_ V W).hom.hom.hom.hom (v ⊗ₜ w) = w ⊗ₜ v ∧
      ∀ (f : V ⟶ W) (g : G), f.hom.hom.hom ∘ₗ V.ρ g = W.ρ g ∘ₗ f.hom.hom.hom :=
  ⟨rfl, fun f g => congrArg (fun φ => φ.hom.hom) (f.comm g)⟩

end Aliases.CategoryH
