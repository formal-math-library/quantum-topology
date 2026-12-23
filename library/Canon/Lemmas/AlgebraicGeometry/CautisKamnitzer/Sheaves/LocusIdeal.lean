/-
The ideals of incidence loci over the chart diagram.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Existence

/-!
# The ideals of incidence loci over the chart diagram

Where some ideal cuts out a relation between the chains of two intersections of charts, the ideal of
all functions vanishing at the related pairs cuts it out, and its quotient is the ring of the locus.
This holds for equal chains, for chains related by a crossing, and for these over the correspondence
of the cap, the two components of a crossing.

## Main results

* `CautisKamnitzer.forall_mem_locusIdeal_iff`
* `CautisKamnitzer.exists_ideal_eq`, `CautisKamnitzer.exists_ideal_capCross`
* `CautisKamnitzer.exists_isLocusRing_locusIdeal`
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable {N a b n : ℕ} {ha : a ≤ N} {hb : b ≤ N}

/-- Pairs related by a crossing and over the correspondence of its cap. -/
abbrev capCrossRel (N n i : ℕ) : ChainRelation N n N n :=
  fun A _ K L => CrossRel i K L ∧ (K.member (i + 2)).map (shift A N) ≤ K.member i

/-- **The ideal of a closed locus cuts it out.** -/
theorem forall_mem_locusIdeal_iff {Rel : ChainRelation N a N b}
    (hex : ∀ (A : Type) [CommRing A] (K : Chain A N a) (L : Chain A N b) (s : Frame N a)
      (t : Frame N b), K.IsFramedBy s → L.IsFramedBy t → ∃ I : Ideal A,
        ∀ (B : Type) [CommRing B] (φ : A →+* B),
          (∀ x ∈ I, φ x = 0) ↔ Rel B (K.map φ) (L.map φ))
    (U : ChartSet a × ChartSet b) {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] A) :
    (∀ x ∈ locusIdeal ha hb Rel U, φ x = 0) ↔
      Rel A ((chartChain ha U.1).map (φ.comp Algebra.TensorProduct.includeLeft).toRingHom)
        ((chartChain hb U.2).map (φ.comp Algebra.TensorProduct.includeRight).toRingHom) := by
  refine ⟨fun h => ?_, fun h x hx => hx A φ h⟩
  obtain ⟨s, hs⟩ := U.1.2.image (wordFrame ha)
  obtain ⟨t, ht⟩ := U.2.2.image (wordFrame hb)
  obtain ⟨I, hI⟩ := hex _ _ _ s t
    (((isUniversalFor_chartChain ha U.1).1 s hs).map (Algebra.TensorProduct.includeLeft :
      chartOverlap ha U.1 →ₐ[ℂ] chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2).toRingHom)
    (((isUniversalFor_chartChain hb U.2).1 t ht).map (Algebra.TensorProduct.includeRight :
      chartOverlap hb U.2 →ₐ[ℂ] chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2).toRingHom)
  have hmap : ∀ (B : Type) [CommRing B] [Algebra ℂ B]
      (ψ : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 →ₐ[ℂ] B), (∀ x ∈ I, ψ x = 0) ↔
        Rel B ((chartChain ha U.1).map (ψ.comp Algebra.TensorProduct.includeLeft).toRingHom)
          ((chartChain hb U.2).map (ψ.comp Algebra.TensorProduct.includeRight).toRingHom) := by
    intro B _ _ ψ
    have h := hI B ψ.toRingHom
    rw [Chain.map_map, Chain.map_map] at h
    exact h
  exact (hmap A φ).1 fun x hx => h x fun B _ _ ψ hψ => (hmap B ψ).2 hψ x hx

/-- **The quotient by the ideal is the ring of the locus.** -/
theorem exists_isLocusRing_locusIdeal {Rel : ChainRelation N a N b}
    (hex : ∀ (A : Type) [CommRing A] (K : Chain A N a) (L : Chain A N b) (s : Frame N a)
      (t : Frame N b), K.IsFramedBy s → L.IsFramedBy t → ∃ I : Ideal A,
        ∀ (B : Type) [CommRing B] (φ : A →+* B),
          (∀ x ∈ I, φ x = 0) ↔ Rel B (K.map φ) (L.map φ))
    (U : ChartSet a × ChartSet b) :
    ∃ (K : Chain ((chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2) ⧸ locusIdeal ha hb Rel U) N a)
      (L : Chain ((chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2) ⧸ locusIdeal ha hb Rel U) N b),
      IsLocusRing Rel (chartFrames ha U.1) (chartFrames hb U.2) K L ∧
        K = (chartChain ha U.1).map
          ((Ideal.Quotient.mkₐ ℂ _).comp Algebra.TensorProduct.includeLeft).toRingHom ∧
        L = (chartChain hb U.2).map
          ((Ideal.Quotient.mkₐ ℂ _).comp Algebra.TensorProduct.includeRight).toRingHom :=
  exists_isLocusRing_of_ideal (isUniversalFor_chartChain ha U.1) (isUniversalFor_chartChain hb U.2)
    fun _ _ _ φ => forall_mem_locusIdeal_iff hex U φ

/-- Equal chains are those killing an ideal. -/
theorem exists_ideal_eq (A : Type) [CommRing A] (K L : Chain A N n) (s t : Frame N n)
    (hK : K.IsFramedBy s) (hL : L.IsFramedBy t) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ x ∈ I, φ x = 0) ↔ K.map φ = L.map φ := by
  obtain ⟨I₁, h₁⟩ := exists_ideal_of_le (fun k : {k // k ≤ n} => K.member k)
    (fun k => L.member k) fun k => hL.exists_isFramed_member k
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun k : {k // k ≤ n} => L.member k)
    (fun k => K.member k) fun k => hK.exists_isFramed_member k
  refine ⟨I₁ ⊔ I₂, fun B _ φ => ?_⟩
  have hsup : (∀ x ∈ I₁ ⊔ I₂, φ x = 0) ↔ (∀ x ∈ I₁, φ x = 0) ∧ ∀ x ∈ I₂, φ x = 0 :=
    sup_le_iff (c := RingHom.ker φ)
  rw [hsup, h₁, h₂]
  simp only [← member_map, Subtype.forall]
  exact ⟨fun h => ext_member fun k hk => le_antisymm (h.1 k hk) (h.2 k hk),
    fun h => ⟨fun k _ => (h ▸ le_rfl), fun k _ => (h ▸ le_rfl)⟩⟩

/-- The component of a crossing over the correspondence of the cap is cut out by an ideal. -/
theorem exists_ideal_capCross (i : ℕ) (A : Type) [CommRing A] (K L : Chain A N n) (s t : Frame N n)
    (hK : K.IsFramedBy s) (hL : L.IsFramedBy t) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ x ∈ I, φ x = 0) ↔ capCrossRel N n i B (K.map φ) (L.map φ) := by
  obtain ⟨I₁, h₁⟩ := exists_ideal_crossRel i hK hL
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun _ : Unit => (K.member (i + 2)).map (shift A N))
    (fun _ => K.member i) fun _ => hK.exists_isFramed_member i
  refine ⟨I₁ ⊔ I₂, fun B _ φ => ?_⟩
  have hsup : (∀ x ∈ I₁ ⊔ I₂, φ x = 0) ↔ (∀ x ∈ I₁, φ x = 0) ∧ ∀ x ∈ I₂, φ x = 0 :=
    sup_le_iff (c := RingHom.ker φ)
  rw [hsup, h₁, h₂]
  simp only [coordMap_map_shift, ← member_map]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

end CautisKamnitzer
