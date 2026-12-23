import Canon.Lemmas.Checks.Soergel.ComplexEquivalence
import Canon.Lemmas.Soergel.Monoidal
import Mathlib.Algebra.Homology.Homotopy

/-!
# Homotopy equivalences of complexes of graded bimodules

A complex of graded bimodules over a polynomial ring is a cochain complex in the category of graded
bimodules, stored as the direct sum of its terms.  Two such complexes are homotopy equivalent in the
sense of the library if and only if the cochain complexes are homotopy equivalent in the sense of
Mathlib (`Checks.SoergelComplexes.homotopyEquivalent_iff`).
-/

open CategoryTheory Soergel

noncomputable section

namespace Checks.SoergelComplexes

open GradedBimodule

variable {k : Type} [CommRing k] {n : ℕ} {C D : CochainComplex (GradedBimodule k n) ℤ}

section Component

variable {q : ℤ} {h : (total C).carrier →ₗ[k] (total D).carrier}

/-- A homomorphism of degree `q` between the direct sums of the terms sends the term `i` to the term
`i + q`. -/
theorem apply_summand_eq (hh : (total C).IsHom (total D) q h) {i j : ℤ} (hij : i + q = j)
    (m : (C.X i).carrier) :
    h (summand C i m) =
      summand D j (DirectSum.component k ℤ (fun b => (D.X b).carrier) j (h (summand C i m))) := by
  have e : h ∘ₗ summand C i = summand D j ∘ₗ
      DirectSum.component k ℤ (fun b => (D.X b).carrier) j ∘ₗ h ∘ₗ summand C i := by
    refine Internal.ext_of_isInternal _ (C.X i).isInternal fun a v hv => ?_
    obtain ⟨w, -, hw⟩ := hh.2.2 a i _ ⟨v, hv, rfl⟩
    subst hij
    change h (summand C i v) = summand D (i + q)
      (DirectSum.component k ℤ (fun b => (D.X b).carrier) (i + q) (h (summand C i v)))
    rw [← show summand D (i + q) w = h (summand C i v) from hw]
    exact congrArg _ (DirectSum.component.lof_self (R := k) (M := fun b => (D.X b).carrier)
      (i + q) w).symm
  exact LinearMap.congr_fun e m

/-- The component of a homomorphism of the direct sums from one term to another. -/
def component (hh : (total C).IsHom (total D) q h) (i j : ℤ) : C.X i ⟶ D.X j :=
  homMk (DirectSum.component k ℤ (fun b => (D.X b).carrier) j ∘ₗ h ∘ₗ summand C i)
    (fun a m => by
      have h1 := LinearMap.congr_fun (hh.1 a) (summand C i m)
      have h2 : (total C).xl a (summand C i m) = summand C i ((C.X i).mulLeft a m) :=
        DirectSum.lmap_lof (fun b => (C.X b).mulLeft a) i m
      rw [LinearMap.comp_apply, h2] at h1
      exact (congrArg (DirectSum.component k ℤ (fun b => (D.X b).carrier) j) h1).trans
        (DirectSum.lmap_apply (fun b => (D.X b).mulLeft a) (h (summand C i m)) j))
    (fun a m => by
      have h1 := LinearMap.congr_fun (hh.2.1 a) (summand C i m)
      have h2 : (total C).xr a (summand C i m) = summand C i ((C.X i).mulRight a m) :=
        DirectSum.lmap_lof (fun b => (C.X b).mulRight a) i m
      rw [LinearMap.comp_apply, h2] at h1
      exact (congrArg (DirectSum.component k ℤ (fun b => (D.X b).carrier) j) h1).trans
        (DirectSum.lmap_apply (fun b => (D.X b).mulRight a) (h (summand C i m)) j))
    fun a m hm => by
      obtain ⟨w, hw, e⟩ := hh.2.2 a i _ ⟨m, hm, rfl⟩
      change DirectSum.component k ℤ (fun b => (D.X b).carrier) j (h (summand C i m)) ∈ _
      rw [← show DirectSum.lof k ℤ (fun b => (D.X b).carrier) (i + q) w = h (summand C i m) from e,
        DirectSum.component.of]
      split_ifs with hj
      · subst hj
        exact hw
      · exact zero_mem _

/-- The value of a homomorphism on an element of a term. -/
theorem apply_summand (hh : (total C).IsHom (total D) q h) {i j : ℤ} (hij : i + q = j)
    (m : (C.X i).carrier) : h (summand C i m) = summand D j ((component hh i j).1 m) :=
  apply_summand_eq hh hij m

/-- The components that do not raise the degree by `q` are zero. -/
theorem component_eq_zero (hh : (total C).IsHom (total D) q h) {i j : ℤ} (hij : i + q ≠ j) :
    component hh i j = 0 := by
  refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
  change DirectSum.component k ℤ (fun b => (D.X b).carrier) j (h (summand C i m)) = 0
  rw [apply_summand hh rfl]
  exact (DirectSum.component.of (R := k) (M := fun b => (D.X b).carrier) j (i + q) _).trans
    (dif_neg hij)

end Component

/-- The differential of the direct sum on an element of a term. -/
theorem d_summand (C : CochainComplex (GradedBimodule k n) ℤ) {i j : ℤ} (hij : i + 1 = j)
    (m : (C.X i).carrier) : (total C).d (summand C i m) = summand C j ((C.d i j).1 m) := by
  subst hij
  exact totalD_lof C i m

/-- A homotopy to the identity in the direct sum of the terms is one of cochain complexes. -/
def homotopyOfTotal {F : C ⟶ C} {f h : (total C).carrier →ₗ[k] (total C).carrier}
    (hF : ∀ i m, f (summand C i m) = summand C i ((F.f i).1 m))
    (hh : (total C).IsHom (total C) (-1) h)
    (e : f - LinearMap.id = (total C).d ∘ₗ h + h ∘ₗ (total C).d) : Homotopy F (𝟙 C) where
  hom := component hh
  zero i j hij := component_eq_zero hh fun h => hij (by change j + 1 = i; omega)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)]
    refine Subtype.ext (AddMonoidHom.ext fun m =>
      Internal.lof_injective (fun b => (C.X b).carrier) i (k := k) ?_)
    have h1 := LinearMap.congr_fun e (summand C i m)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply] at h1
    rw [hF, d_summand C rfl, apply_summand hh (show i + 1 + -1 = i by ring),
      apply_summand hh (show i + -1 = i - 1 by ring), d_summand C (sub_add_cancel i 1),
      sub_eq_iff_eq_add, ← map_add, ← map_add] at h1
    refine h1.trans (congrArg _ (congrArg (· + m) (add_comm _ _)))

/-- The map of degree `-1` on the direct sum of the terms given by maps between the terms. -/
def homotopyMap (s : ∀ i j, C.X i ⟶ C.X j) : (total C).carrier →ₗ[k] (total C).carrier :=
  DirectSum.toModule k ℤ _ fun i => summand C (i + -1) ∘ₗ linear (s i (i + -1))

/-- The value of this map on an element of a term. -/
theorem homotopyMap_summand (s : ∀ i j, C.X i ⟶ C.X j) {i j : ℤ} (hij : i + -1 = j)
    (m : (C.X i).carrier) : homotopyMap s (summand C i m) = summand C j ((s i j).1 m) := by
  subst hij
  exact DirectSum.toModule_lof k (φ := fun i => summand C (i + -1) ∘ₗ linear (s i (i + -1))) i m

/-- Maps between the terms give a homomorphism of bimodules of degree `-1`. -/
theorem isHom_homotopyMap (s : ∀ i j, C.X i ⟶ C.X j) :
    (total C).IsHom (total C) (-1) (homotopyMap s) := by
  refine ⟨fun a => DirectSum.linearMap_ext _ fun i => LinearMap.ext fun m => ?_,
    fun a => DirectSum.linearMap_ext _ fun i => LinearMap.ext fun m => ?_, ?_⟩
  · have h1 (b : ℤ) (v : (C.X b).carrier) :
        (total C).xl a (summand C b v) = summand C b ((C.X b).mulLeft a v) :=
      DirectSum.lmap_lof (fun b => (C.X b).mulLeft a) b v
    change homotopyMap s ((total C).xl a (summand C i m)) =
      (total C).xl a (homotopyMap s (summand C i m))
    rw [h1, homotopyMap_summand s rfl, homotopyMap_summand s rfl, h1]
    exact congrArg _ (LinearMap.congr_fun (linear_mulLeft (s i (i + -1)) a) m)
  · have h1 (b : ℤ) (v : (C.X b).carrier) :
        (total C).xr a (summand C b v) = summand C b ((C.X b).mulRight a v) :=
      DirectSum.lmap_lof (fun b => (C.X b).mulRight a) b v
    change homotopyMap s ((total C).xr a (summand C i m)) =
      (total C).xr a (homotopyMap s (summand C i m))
    rw [h1, homotopyMap_summand s rfl, homotopyMap_summand s rfl, h1]
    exact congrArg _ (LinearMap.congr_fun (linear_mulRight (s i (i + -1)) a) m)
  · rintro a b _ ⟨v, hv, rfl⟩
    exact ⟨_, (s b (b + -1)).2.2.2 a v hv, (homotopyMap_summand s rfl v).symm⟩

/-- A homotopy of cochain complexes to the identity gives one in the direct sum of the terms. -/
theorem sub_id_eq_of_homotopy {F : C ⟶ C} {f : (total C).carrier →ₗ[k] (total C).carrier}
    (hF : ∀ i m, f (summand C i m) = summand C i ((F.f i).1 m)) (s : Homotopy F (𝟙 C)) :
    f - LinearMap.id = (total C).d ∘ₗ homotopyMap s.hom + homotopyMap s.hom ∘ₗ (total C).d := by
  refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun m => ?_
  have h := s.comm i
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at h
  have h1 := DFunLike.congr_fun (congrArg Subtype.val h) m
  change f (summand C i m) - summand C i m = (total C).d (homotopyMap s.hom (summand C i m)) +
    homotopyMap s.hom ((total C).d (summand C i m))
  rw [hF, d_summand C rfl, homotopyMap_summand _ (show i + 1 + -1 = i by ring),
    homotopyMap_summand _ (show i + -1 = i - 1 by ring), d_summand C (sub_add_cancel i 1),
    sub_eq_iff_eq_add, ← map_add, ← map_add, h1]
  exact congrArg _ (congrArg (· + m) (add_comm _ _))

/-- The map of the direct sums of the terms that a chain map gives. -/
def totalMap (F : C ⟶ D) : (total C).carrier →ₗ[k] (total D).carrier :=
  ((totalFunctor k n).map F).1

/-- The value of this map on an element of a term. -/
theorem totalMap_summand (F : C ⟶ D) (i : ℤ) (m : (C.X i).carrier) :
    totalMap F (summand C i m) = summand D i ((F.f i).1 m) :=
  DirectSum.lmap_lof (fun b => linear (F.f b)) i m

/-- The direct sums of the terms of two complexes are homotopy equivalent in the sense of the
library if and only if the complexes are homotopy equivalent. -/
theorem homotopyEquivalent_total_iff :
    (total C).HomotopyEquivalent (total D) ↔ Nonempty (HomotopyEquiv C D) := by
  constructor
  · rintro ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', hgf, hfg⟩
    let φ : (totalFunctor k n).obj C ⟶ (totalFunctor k n).obj D := ⟨f, hf, hfd⟩
    let ψ : (totalFunctor k n).obj D ⟶ (totalFunctor k n).obj C := ⟨g, hg, hgd⟩
    have hφ : totalMap ((totalFunctor k n).preimage φ) = f :=
      congrArg Subtype.val ((totalFunctor k n).map_preimage φ)
    have hψ : totalMap ((totalFunctor k n).preimage ψ) = g :=
      congrArg Subtype.val ((totalFunctor k n).map_preimage ψ)
    exact ⟨{
      hom := (totalFunctor k n).preimage φ
      inv := (totalFunctor k n).preimage ψ
      homotopyHomInvId := homotopyOfTotal (fun i m => by
        rw [← hφ, ← hψ, LinearMap.comp_apply, totalMap_summand, totalMap_summand]; rfl) hh hgf
      homotopyInvHomId := homotopyOfTotal (fun i m => by
        rw [← hφ, ← hψ, LinearMap.comp_apply, totalMap_summand, totalMap_summand]; rfl) hh' hfg }⟩
  · rintro ⟨e⟩
    refine ⟨totalMap e.hom, totalMap e.inv,
      homotopyMap e.homotopyHomInvId.hom, homotopyMap e.homotopyInvHomId.hom,
      ((totalFunctor k n).map e.hom).2.1, ((totalFunctor k n).map e.hom).2.2,
      ((totalFunctor k n).map e.inv).2.1, ((totalFunctor k n).map e.inv).2.2,
      isHom_homotopyMap _, isHom_homotopyMap _, sub_id_eq_of_homotopy (fun i m => ?_) _,
      sub_id_eq_of_homotopy (fun i m => ?_) _⟩
    · rw [LinearMap.comp_apply, totalMap_summand, totalMap_summand]
      rfl
    · rw [LinearMap.comp_apply, totalMap_summand, totalMap_summand]
      rfl

/-- Isomorphic complexes are homotopy equivalent. -/
theorem homotopyEquivalent_of_iso {M N : BigradedComplex k n} (e : M ≅ N) :
    M.complex.HomotopyEquivalent N.complex := by
  refine ⟨e.hom.1, e.inv.1, 0, 0, e.hom.2.1, e.hom.2.2, e.inv.2.1, e.inv.2.2,
    ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ _ => zero_mem _⟩,
    ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ _ => zero_mem _⟩, ?_, ?_⟩
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero, sub_eq_zero]
    exact congrArg Subtype.val e.hom_inv_id
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, add_zero, sub_eq_zero]
    exact congrArg Subtype.val e.inv_hom_id

/-- **Complexes of graded bimodules are homotopy equivalent in the sense of the library if and only
if they are homotopy equivalent as cochain complexes** in the category of graded bimodules. -/
theorem homotopyEquivalent_iff {M N : BimoduleComplex k n} :
    M.HomotopyEquivalent N ↔ Nonempty (HomotopyEquiv (terms M) (terms N)) := by
  have hM := homotopyEquivalent_of_iso (totalTermsIso M)
  have hN := homotopyEquivalent_of_iso (totalTermsIso N)
  rw [← homotopyEquivalent_total_iff]
  rw [← BimoduleComplex.htpyEquiv_iff_homotopyEquivalent] at hM hN
  simp only [← BimoduleComplex.htpyEquiv_iff_homotopyEquivalent]
  exact ⟨fun h => hM.trans (h.trans hN.symm), fun h => hM.symm.trans (h.trans hN)⟩

end Checks.SoergelComplexes
