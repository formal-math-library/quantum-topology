import Canon.Lemmas.Algebra.Homology.BoundedTotal
import Canon.Lemmas.Algebra.Homology.MapTotal
import Canon.Lemmas.Algebra.Homology.Totalisation
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Natural quasi-isomorphisms totalise to quasi-isomorphisms

A natural transformation of complex-valued functors that preserve monomorphisms, if it is a
quasi-isomorphism at every object, is one on the totalisations of every complex, with no bound on
the complex or on the values: an element of the totalisation involves only finitely many degrees,
so it comes from a truncation from above, for which the bounded criterion applies.

## Main results

* `HomologicalComplex₂.quasiIso_totalisationMap_app_of_mono`, for values in modules.
* `HomologicalComplex₂.quasiIso_totalisationMap_app_of_jointlyReflect`: for values in a category
  whose isomorphisms are detected by exact functors to modules that preserve coproducts.
-/

universe v u v' u'

open CategoryTheory Limits ComplexShape

noncomputable section

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Abelian A]

/-- Truncation from above at `N` changes nothing below `N`. -/
lemma isIso_ιTruncLE_f (K : CochainComplex A ℤ) {N p : ℤ} (h : p < N) :
    IsIso ((K.ιTruncLE N).f p) := by
  have hi : (embeddingUpIntLE N).op.f (N - p).natAbs = p := by
    simp only [ComplexShape.Embedding.op_f, ComplexShape.embeddingUpIntLE_f]
    omega
  have : IsIso ((K.op.πTruncGE (embeddingUpIntLE N).op).f p) := by
    refine ((embeddingUpIntLE N).op.isIso_liftExtend_f_iff _ _ hi).2
      (K.op.isIso_restrictionToTruncGE' _ _ ?_)
    rw [ComplexShape.Embedding.op_boundaryGE_iff, boundaryLE_embeddingUpIntLE_iff]
    omega
  exact inferInstanceAs (IsIso ((K.op.πTruncGE (embeddingUpIntLE N).op).f p).unop)

variable {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)]

/-- A map of bicomplexes of modules with injective components is injective on total complexes. -/
lemma totalMap_injective {K L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ)} (φ : K ⟶ L)
    (hφ : ∀ p q, Function.Injective ((φ.f p).f q)) (n : ℤ) :
    Function.Injective ((total.map φ (up ℤ)).f n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ eq_zero_of_components x fun p ↦ ?_
  refine hφ p (n - p) (Eq.trans ?_ (map_zero _).symm)
  have h : component L n p (n - p) ((total.map φ (up ℤ)).f n x) =
      (φ.f p).f (n - p) (component K n p (n - p) x) := congr($(component_map φ n p (n - p)) x)
  rw [← h, hx, map_zero]

variable (Φ : A ⥤ CochainComplex (ModuleCat.{v} R) ℤ) [Φ.PreservesZeroMorphisms]

/-- An element of a totalisation comes from every large enough truncation from above. -/
lemma exists_lift_truncLE (K : CochainComplex A ℤ) {n : ℤ}
    (x : ((totalisation Φ).obj K).X n) :
    ∃ N₀ : ℤ, ∀ N ≥ N₀, ∃ x₀, ((totalisation Φ).map (K.ιTruncLE N)).f n x₀ = x := by
  refine exists_summands_induction (fun x ↦ ∃ N₀ : ℤ, ∀ N ≥ N₀,
    ∃ x₀, ((totalisation Φ).map (K.ιTruncLE N)).f n x₀ = x) ⟨0, fun N _ ↦ ⟨0, map_zero _⟩⟩
      (fun p q h y ↦ ⟨p + 1, fun N hN ↦ ?_⟩) (fun x y ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨max a b, fun N hN ↦ ?_⟩) x
  · have := isIso_ιTruncLE_f K (show p < N by omega)
    let i := Φ.map ((K.ιTruncLE N).f p)
    refine ⟨summandι ((Φ.mapHomologicalComplex (up ℤ)).obj (K.truncLE N)) p q n h
      ((inv i).f q y), ?_⟩
    refine (congr($(ιTotal_map _ _ ((Φ.mapHomologicalComplex (up ℤ)).map (K.ιTruncLE N)) (up ℤ)
      p q n h) ((inv i).f q y))).trans ?_
    refine congrArg (summandι ((Φ.mapHomologicalComplex (up ℤ)).obj K) p q n h) ?_
    exact congr($(congrArg (fun f : _ ⟶ _ ↦ HomologicalComplex.Hom.f f q) (IsIso.inv_hom_id i)) y)
  · obtain ⟨x₀, hx⟩ := ha N (le_trans (le_max_left _ _) hN)
    obtain ⟨y₀, hy⟩ := hb N (le_trans (le_max_right _ _) hN)
    exact ⟨x₀ + y₀, (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)⟩

/-- Truncation from above is injective on totalisations. -/
lemma totalisation_map_ιTruncLE_injective [Φ.PreservesMonomorphisms] (K : CochainComplex A ℤ)
    (N i : ℤ) : Function.Injective (((totalisation Φ).map (K.ιTruncLE N)).f i) := by
  refine totalMap_injective _ (fun p q ↦ ?_) i
  have : HasFiniteLimits (ModuleCat.{v} R) := Abelian.hasFiniteLimits
  have : Mono ((K.ιTruncLE N).f p) :=
    inferInstanceAs (Mono ((HomologicalComplex.ιTruncLE K (embeddingUpIntLE N)).f p))
  exact (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono ((HomologicalComplex.eval _ (up ℤ) q).map
      (Φ.map ((K.ιTruncLE N).f p)))))

variable {Φ} {Φ' : A ⥤ CochainComplex (ModuleCat.{v} R) ℤ} [Φ'.PreservesZeroMorphisms]
  [Φ.PreservesMonomorphisms] [Φ'.PreservesMonomorphisms]

/-- **A natural quasi-isomorphism of functors preserving monomorphisms totalises to a
quasi-isomorphism on every complex.** -/
theorem quasiIso_totalisationMap_app_of_mono (τ : Φ ⟶ Φ') (h : ∀ M, QuasiIso (τ.app M))
    (K : CochainComplex A ℤ) : QuasiIso ((totalisationMap τ).app K) := by
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro k n m o hk hn hm x y hx hxy
  obtain ⟨a, ha⟩ := exists_lift_truncLE Φ K x
  obtain ⟨b, hb⟩ := exists_lift_truncLE Φ' K y
  set N := max a b
  obtain ⟨x₀, hx₀⟩ := ha N (le_max_left _ _)
  obtain ⟨y₀, hy₀⟩ := hb N (le_max_right _ _)
  have hnat (i : ℤ) (z : ((totalisation Φ).obj (K.truncLE N)).X i) :
      ((totalisationMap τ).app K).f i (((totalisation Φ).map (K.ιTruncLE N)).f i z) =
        ((totalisation Φ').map (K.ιTruncLE N)).f i
          (((totalisationMap τ).app (K.truncLE N)).f i z) :=
    congr($(HomologicalComplex.congr_hom ((totalisationMap τ).naturality (K.ιTruncLE N)) i) z)
  have hK : ∀ p, N < p → IsZero ((K.truncLE N).X p) := fun p hp ↦
    (K.truncLE N).isZero_of_isStrictlyLE N p hp
  have hq : QuasiIso ((totalisationMap τ).app (K.truncLE N)) :=
    quasiIso_totalMap_of_bounded _ N (fun p hp ↦ Φ.map_isZero (hK p hp))
      (fun p hp ↦ Φ'.map_isZero (hK p hp)) fun p ↦ h _
  have hx' : ((totalisation Φ).obj (K.truncLE N)).d m o x₀ = 0 :=
    totalisation_map_ιTruncLE_injective Φ K N o (by
    rw [← CochainComplex.f_d_apply, hx₀, hx, map_zero])
  have hxy' : ((totalisationMap τ).app (K.truncLE N)).f m x₀ +
      ((totalisation Φ').obj (K.truncLE N)).d n m y₀ = 0 :=
    totalisation_map_ιTruncLE_injective Φ' K N m (by
    rw [map_add, ← hnat, hx₀, ← CochainComplex.f_d_apply, hy₀, hxy, map_zero])
  obtain ⟨x₁, y₁, hx₁, hy₁⟩ := (CochainComplex.quasiIso_iff_relativeBoundary _).1 hq
    k n m o hk hn hm x₀ y₀ hx' hxy'
  refine ⟨((totalisation Φ).map (K.ιTruncLE N)).f n x₁,
    ((totalisation Φ').map (K.ιTruncLE N)).f k y₁, ?_, ?_⟩
  · rw [CochainComplex.f_d_apply, hx₁, map_neg, hx₀]
  · rw [hnat, CochainComplex.f_d_apply, ← map_add, hy₁, hy₀]

section Reflect

variable {B : Type*} [Category B] [Abelian B]
  [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → B ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]

omit [Abelian A] [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)] in
lemma preservesMonomorphisms_comp_map (Ψ : A ⥤ CochainComplex B ℤ) [Ψ.PreservesMonomorphisms]
    (i : σ) : (Ψ ⋙ (G i).mapHomologicalComplex (up ℤ)).PreservesMonomorphisms := by
  constructor
  intro M N f _
  refine @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun q ↦ ?_
  exact inferInstanceAs (Mono ((G i).map ((HomologicalComplex.eval B (up ℤ) q).map (Ψ.map f))))

/-- A quasi-isomorphism of totals of the entrywise images is one of the images of the totals. -/
lemma quasiIso_map_totalMap (H : B ⥤ ModuleCat.{v} R) [H.Additive]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]
    {X Y : HomologicalComplex₂ B (up ℤ) (up ℤ)} (φ : X ⟶ Y)
    (h : QuasiIso (total.map (((H.mapHomologicalComplex (up ℤ)).mapHomologicalComplex
      (up ℤ)).map φ) (up ℤ))) :
    QuasiIso ((H.mapHomologicalComplex (up ℤ)).map (total.map φ (up ℤ))) := by
  rw [← HomologicalComplex.mem_quasiIso_iff] at h ⊢
  refine ((HomologicalComplex.quasiIso _ (up ℤ)).arrow_mk_iso_iff ?_).1 h
  exact Arrow.isoMk (mapTotalIso H X) (mapTotalIso H Y)
    (totalMapComparison_naturality H X φ).symm

/-- **A natural quasi-isomorphism totalises to a quasi-isomorphism**, for values in a category
whose isomorphisms are detected by exact functors to modules preserving coproducts. -/
theorem quasiIso_totalisationMap_app_of_jointlyReflect (hG : JointlyReflectIsomorphisms G)
    {Ψ Ψ' : A ⥤ CochainComplex B ℤ} [Ψ.PreservesZeroMorphisms] [Ψ'.PreservesZeroMorphisms]
    [Ψ.PreservesMonomorphisms] [Ψ'.PreservesMonomorphisms] (τ : Ψ ⟶ Ψ')
    (h : ∀ M, QuasiIso (τ.app M)) (K : CochainComplex A ℤ) :
    QuasiIso ((totalisationMap τ).app K) := by
  rw [hG.quasiIso_iff]
  intro i
  have := preservesMonomorphisms_comp_map (G := G) Ψ i
  have := preservesMonomorphisms_comp_map (G := G) Ψ' i
  have h' : ∀ M, QuasiIso ((Functor.whiskerRight τ ((G i).mapHomologicalComplex (up ℤ))).app M) :=
    fun M ↦ (hG.quasiIso_iff _).1 (h M) i
  have := quasiIso_totalisationMap_app_of_mono _ h' K
  exact quasiIso_map_totalMap (G i) ((NatTrans.mapHomologicalComplex τ (up ℤ)).app K) this

end Reflect

end HomologicalComplex₂
