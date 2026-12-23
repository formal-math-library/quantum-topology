/-
The slab of a marked bordism is a product.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.ProductUnique
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelCell
import Canon.Other.Proofs.TQFT.Extended.Relabelling

/-!
# Slabs of marked bordisms

The slab of a marked bordism is the product of the interval with the points of its source, so all
isomorphisms onto it have the same class of mapping cylinders.

## Main results

* `Bridge.Bord2.nonempty_slab_product`: the slab is a product.
* `Bridge.Bord2.ofDiffeo_eq_of_marking`, `Bridge.Bord2.ofDiffeo_eq_of_marking_oriented`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold MooreBordism

variable {ε : Type} [InvolutiveNeg ε] {X Y : BordismPoints ε}

/-- The slab of a marked bordism is diffeomorphic to the product of the interval with the points
of the source. -/
theorem nonempty_slab_product (K : MooreBordism X Y) [μ : Marking K] :
    Nonempty ((Icc (0 : ℝ) 1 × X.toSubmanifold.Space) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 0), 𝓡∂ 1⟯
      Slab K) := by
  set φ := μ.toRelabelling
  obtain ⟨E, hE⟩ := exists_isNormaliser (K.length + 1)
  set el := hE.lineMap BordismAmbient
  have hK : (normalise K).toSubmanifold =
      K.toSubmanifold.transport el hE.contDiff_lineMap hE.contDiff_lineMap_symm :=
    normalise_eq K hE le_rfl
  have hmem : ∀ {q}, q ∈ (normalise K).toSubmanifold.carrier →
      el.symm q ∈ K.toSubmanifold.carrier := fun hq => by
    rw [hK, mem_transport] at hq
    exact hq
  have hcyl : ∀ {q : ℝ × BordismAmbient}, q ∈ X.toSubmanifold.cylinder.carrier →
      el.symm q ∈ X.toSubmanifold.cylinder.carrier := fun hq => ⟨trivial, hq.2⟩
  have ha : IsSignedMap (el ∘ φ.toFun ∘ el.symm) X.toSubmanifold.cylinder
      (normalise K).toSubmanifold := by
    have h := φ.isSignedMap_toFun.conj el hE.contDiff_lineMap hE.contDiff_lineMap_symm
    rw [← hK] at h
    have e : (idOfLength X K.length K.length_nonneg).toSubmanifold.transport el
        hE.contDiff_lineMap hE.contDiff_lineMap_symm = X.toSubmanifold.cylinder :=
      hE.transport_cylinder X.toSubmanifold
    rwa [e] at h
  have hb : IsSignedMap (el ∘ φ.invFun ∘ el.symm) (normalise K).toSubmanifold
      X.toSubmanifold.cylinder := by
    have h := φ.isSignedMap_invFun.conj el hE.contDiff_lineMap hE.contDiff_lineMap_symm
    rw [← hK] at h
    have e : (idOfLength X K.length K.length_nonneg).toSubmanifold.transport el
        hE.contDiff_lineMap hE.contDiff_lineMap_symm = X.toSubmanifold.cylinder :=
      hE.transport_cylinder X.toSubmanifold
    rwa [e] at h
  have hfst : ∀ {q : ℝ × BordismAmbient}, q ∈ X.toSubmanifold.cylinder.carrier →
      (el (φ.toFun (el.symm q))).1 = q.1 := fun {q} hq => by
    show hE.homeo (φ.toFun (el.symm q)).1 = q.1
    rw [φ.fst_toFun _ (hcyl hq)]
    exact hE.homeo.apply_symm_apply q.1
  have hfst' : ∀ {q : ℝ × BordismAmbient}, q ∈ (normalise K).toSubmanifold.carrier →
      (el (φ.invFun (el.symm q))).1 = q.1 := fun {q} hq => by
    show hE.homeo (φ.invFun (el.symm q)).1 = q.1
    rw [φ.fst_invFun (hmem hq)]
    exact hE.homeo.apply_symm_apply q.1
  exact ⟨domainDiffeomorph (f := el ∘ φ.toFun ∘ el.symm) (g := el ∘ φ.invFun ∘ el.symm)
    (isSmoothDomain_Icc_prod X.toSubmanifold)
    (A := X.toSubmanifold.cylinder.carrier) (fun p => ⟨trivial, X.toSubmanifold.incl_mem p.2⟩)
    isSmoothDomain_slabVal (fun k => (slabVal_mem k).1) ha.2.1 hb.2.1
    (fun p => ⟨⟨_, ha.1 ⟨trivial, X.toSubmanifold.incl_mem p.2⟩,
      (hfst (q := ((p.1 : ℝ), X.toSubmanifold.incl p.2))
        ⟨trivial, X.toSubmanifold.incl_mem p.2⟩).symm ▸ p.1.2, trivial⟩, rfl⟩)
    (fun k => ⟨(⟨(el (φ.invFun (el.symm (slabVal k)))).1,
      (congrArg (· ∈ Icc (0 : ℝ) 1) (hfst' (slabVal_mem k).1)).mpr (slabVal_mem k).2.1⟩,
      X.toSubmanifold.point _ (hb.1 (slabVal_mem k).1).2), rfl⟩)
    (fun q hq => by
      show el (φ.invFun (el.symm (el (φ.toFun (el.symm q))))) = q
      rw [el.symm_apply_apply, φ.left_inv (hcyl hq)]
      exact el.apply_symm_apply q)
    (fun q hq => by
      show el (φ.toFun (el.symm (el (φ.invFun (el.symm q))))) = q
      rw [el.symm_apply_apply, φ.right_inv (hmem hq)]
      exact el.apply_symm_apply q)⟩

variable {M N : MooreBordism X Y}

/-- All isomorphisms of slabs onto the slab of a marked bordism have the same class of mapping
cylinders. -/
theorem ofDiffeo_eq_of_marking [Marking N] {S : Unoriented.BordismB (pointManifold X)
    (pointManifold Y)} (p p' : Unoriented.BordismB.CollarDiffeo S (slab N)) :
    Unoriented.BordismB.TwoBordism.Class.ofDiffeo p =
      Unoriented.BordismB.TwoBordism.Class.ofDiffeo p' :=
  (nonempty_slab_product N).elim fun c => ofDiffeo_eq_of_product (T := slab N) c p p'

/-- All isomorphisms onto the oriented slab of a marked bordism have the same class of mapping
cylinders. -/
theorem ofDiffeo_eq_of_marking_oriented {X Y : BordismPoints ℤˣ} {N : MooreBordism X Y}
    [Marking N] {S : BordismB (orientedPoints X) (orientedPoints Y)}
    (p p' : BordismB.CollarDiffeo S (orientedSlab N)) :
    BordismB.TwoBordism.Class.ofDiffeo p = BordismB.TwoBordism.Class.ofDiffeo p' :=
  (nonempty_slab_product N).elim fun c =>
    ofDiffeo_eq_of_product_oriented (T := orientedSlab N) c p p'

end Bridge.Bord2
