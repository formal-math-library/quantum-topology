import Canon.Lemmas.EtaleDuality.Affine.FiniteHom
import Canon.Lemmas.EtaleDuality.BidualityLine
import Canon.Lemmas.EtaleDuality.DualConstant
import Canon.Lemmas.EtaleDuality.DualProjectiveLine
import Canon.Lemmas.EtaleDuality.EtaleSummand
import Canon.Lemmas.EtaleDuality.SmoothChart

/-!
# Biduality on smooth schemes

Let `κ` be a finite field of characteristic `ℓ`, and `k` an algebraically closed field in which `ℓ`
is invertible. On a smooth noetherian scheme over `k` the dual of a constructible complex of étale
sheaves of vector spaces over `κ` is constructible, and the complex is the dual of its dual.

## Main results

* `EtaleDuality.isReflexive_of_smooth`: biduality on smooth schemes.
-/

universe u

open CategoryTheory AlgebraicGeometry Pretriangulated DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

attribute [local instance 2000] CommRing.toRing

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ]

include hℓ

/-- **Biduality on affine spaces**: constructible complexes are reflexive. -/
theorem isReflexive_affineSpace (d : ℕ) {K : EtaleComplex κ (Spec (.of (MvPolynomial (Fin d) k)))}
    (hK : K.IsConstructible) : isReflexive isConstructible (toBidual κ _) (Plus.ι.obj K) := by
  have : Infinite k := IsAlgClosed.instInfinite
  refine EtaleComplex.isConstructible_le_of_projectiveLine (F := k)
    (P := fun {X} _ ↦ (isReflexive isConstructible (toBidual κ X)).inverseImage Plus.ι)
    (fun _ u _ K hK ↦ isReflexive_pull u hK)
    (fun _ u _ _ K hK hUK ↦ isReflexive_of_pull (fun _ : Unit ↦ u)
      (fun x ↦ ⟨⟨⟩, u.surjective x⟩) fun _ ↦ hUK)
    (fun {X} _ _ _ _ M _ ↦ isReflexive_constantSheaf κ X M)
    (fun {Z U T Y} _ s f L i _ _ j _ hij hY K hK hU ↦ ?_) d K hK
  have := L.isNoetherian
  exact isReflexive_of_projectiveLine hij (fun K ↦ exists_push_iso_dual hℓ s L) (fun K hK ↦
    EtaleComplex.isConstructible_push_projectiveLine hℓ s L hK) hY hK hU

/-- **Biduality**: constructible complexes on a smooth noetherian scheme over an algebraically
closed field are reflexive. -/
theorem isReflexive_of_smooth {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ Spec (.of k)) [Smooth s]
    {K : EtaleComplex κ X} (hK : K.IsConstructible) :
    isReflexive isConstructible (toBidual κ X) (Plus.ι.obj K) := by
  choose V d h hx hV _ _ using exists_etale_affineSpace s
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (V x : Set X))
    fun x ↦ (V x).2.mem_nhds (hx x)
  refine isReflexive_of_pull (fun i : t ↦ (V i).ι) (fun x ↦ ?_) fun i ↦ ?_
  · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, (Scheme.Opens.range_ι _).ge hxi⟩
  · have := isNoetherian_of_isOpenImmersion (V i).ι
    have : IsAffine (V i).toScheme := hV i
    let L := (EtaleComplex.pull κ (V i).ι).obj K
    have hL : L.IsConstructible := hK.pull _
    obtain ⟨r, hr⟩ := EtaleComplex.exists_unit_comp_eq_id (h i) L
    exact ObjectProperty.prop_of_retract _ (Retract.map ⟨_, r, hr⟩ Plus.ι)
      (isReflexive_pull (h i) (isReflexive_affineSpace hℓ (d i) (hL.shriek (h i))))

end EtaleDuality
