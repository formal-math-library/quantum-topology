/-
The incidence loci of caps and crossings are closed.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Basic
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Fibre
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# The incidence loci of caps and crossings are closed

That one framed submodule contains the base change of another one holds at the points killing
finitely many elements.  So for intersections of charts `R` and `P` the pairs related by a cap, or
by a crossing, are those killing an ideal of `R ⊗ P`: the rings of these loci exist.

## Main results

* `CautisKamnitzer.exists_ideal_of_le`: containments are closed conditions.
* `CautisKamnitzer.exists_ideal_capRel`, `CautisKamnitzer.exists_ideal_crossRel`
* `CautisKamnitzer.exists_isLocusRing_capRel`, `CautisKamnitzer.exists_isLocusRing_crossRel`
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Matrix

variable {A B : Type} [CommRing A] [CommRing B] {N n : ℕ}

/-- The base change of a vector lies in that of a framed submodule when the part off the frame
vanishes. -/
theorem comp_mem_coordMap_iff {k : ℕ} {f : Fin k → Fin 2 × Fin N}
    {Y : Submodule A (Fin 2 × Fin N → A)} {M : Matrix (Fin 2 × Fin N) (Fin k) A}
    (hM : Y.IsFrameMatrix f M) (φ : A →+* B) (x : Fin 2 × Fin N → A) :
    φ ∘ x ∈ coordMap φ Y ↔ ∀ p, φ (residual M f x p) = 0 := by
  rw [(hM.coordMap φ).mem_iff]
  have hres (p : Fin 2 × Fin N) :
      φ (residual M f x p) = φ (x p) - (M.map φ *ᵥ ((φ ∘ x) ∘ f)) p := by
    rw [residual, Pi.sub_apply, map_sub, RingHom.map_mulVec]
    rfl
  refine ⟨fun h p => ?_, fun h => funext fun p => ?_⟩
  · rw [hres, h]
    exact sub_self _
  · have := h p
    rw [hres, sub_eq_zero] at this
    exact this.symm

/-- **Containments in framed submodules are closed conditions.** -/
theorem exists_ideal_of_le {ι : Type} (X Y : ι → Submodule A (Fin 2 × Fin N → A))
    (hY : ∀ i, ∃ (k : ℕ) (f : Fin k → Fin 2 × Fin N), (Y i).IsFramed f) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ a ∈ I, φ a = 0) ↔ ∀ i, coordMap φ (X i) ≤ coordMap φ (Y i) := by
  choose k f M hM using hY
  refine ⟨Ideal.span {a | ∃ (i : ι) (x : Fin 2 × Fin N → A) (p : Fin 2 × Fin N),
    x ∈ X i ∧ residual (M i) (f i) x p = a}, fun B _ φ => ⟨fun h i => ?_, fun h a ha => ?_⟩⟩
  · refine span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (comp_mem_coordMap_iff (hM i) φ x).2 fun p =>
      h _ (Ideal.subset_span ⟨i, x, p, hx, rfl⟩)
  · refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ ha)
    rintro _ ⟨i, x, p, hx, rfl⟩
    exact RingHom.mem_ker.2
      ((comp_mem_coordMap_iff (hM i) φ x).1 (h i (comp_mem_coordMap hx)) p)

namespace Chain

/-- Every member of a chain framed by some tuple is framed. -/
theorem IsFramedBy.exists_isFramed_member {L : Chain A N n} {s : Frame N n} (h : L.IsFramedBy s)
    (k : ℕ) : ∃ (m : ℕ) (f : Fin m → Fin 2 × Fin N), (L.member k).IsFramed f :=
  ⟨_, _, h _⟩

/-- The relation of a cap by containments. -/
theorem capRel_iff_le {j : ℕ} (hN : n + 2 ≤ N) {M : Chain A N n} {L : Chain A N (n + 2)} :
    CapRel j M L ↔ (∀ k ≤ j, L.member k ≤ M.member k ∧ M.member k ≤ L.member k) ∧
      ∀ k, j ≤ k → k ≤ n → (L.member (k + 2)).map (shift A N) ≤ M.member k :=
  ⟨fun h => ⟨fun k hk => ⟨(h.1 k hk).le, (h.1 k hk).ge⟩,
    fun k hk hkn => (h.map_shift hN hk hkn).le⟩,
  fun h => ⟨fun k hk => le_antisymm (h.1 k hk).1 (h.1 k hk).2,
    fun k hk hkn => L.member_eq_comap_of_le M (by omega) hkn (by omega) (h.2 k hk hkn)⟩⟩

/-- The relation of a crossing by containments. -/
theorem crossRel_iff_le {a : ℕ} {L L' : Chain A N n} :
    CrossRel a L L' ↔
      ∀ k, k ≤ n → k ≠ a + 1 → L.member k ≤ L'.member k ∧ L'.member k ≤ L.member k :=
  ⟨fun h k hk e => ⟨(h k hk e).le, (h k hk e).ge⟩,
    fun h k hk e => le_antisymm (h k hk e).1 (h k hk e).2⟩

end Chain

open Chain

/-- The pairs related by a cap are those killing an ideal. -/
theorem exists_ideal_capRel (j : ℕ) (hN : n + 2 ≤ N) {M : Chain A N n} {s : Frame N n}
    (hM : M.IsFramedBy s) {L : Chain A N (n + 2)} {t : Frame N (n + 2)} (hL : L.IsFramedBy t) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ a ∈ I, φ a = 0) ↔ CapRel j (M.map φ) (L.map φ) := by
  obtain ⟨I₁, h₁⟩ := exists_ideal_of_le (fun k : {k // k ≤ j} => L.member k)
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun k : {k // k ≤ j} => M.member k)
    (fun k => L.member k) fun k => hL.exists_isFramed_member k
  obtain ⟨I₃, h₃⟩ := exists_ideal_of_le
    (fun k : {k // j ≤ k ∧ k ≤ n} => (L.member (k + 2)).map (shift A N))
    (fun k => M.member k) fun k => hM.exists_isFramed_member k
  refine ⟨I₁ ⊔ I₂ ⊔ I₃, fun B _ φ => ?_⟩
  have hsup : (∀ a ∈ I₁ ⊔ I₂ ⊔ I₃, φ a = 0) ↔
      (∀ a ∈ I₁, φ a = 0) ∧ (∀ a ∈ I₂, φ a = 0) ∧ ∀ a ∈ I₃, φ a = 0 := by
    show I₁ ⊔ I₂ ⊔ I₃ ≤ RingHom.ker φ ↔
      I₁ ≤ RingHom.ker φ ∧ I₂ ≤ RingHom.ker φ ∧ I₃ ≤ RingHom.ker φ
    rw [sup_le_iff, sup_le_iff, and_assoc]
  rw [hsup, h₁, h₂, h₃, capRel_iff_le hN]
  simp only [coordMap_map_shift, member_map, Subtype.forall]
  exact ⟨fun ⟨a, b, c⟩ => ⟨fun k hk => ⟨a k hk, b k hk⟩, fun k hk hkn => c k ⟨hk, hkn⟩⟩,
    fun ⟨a, c⟩ => ⟨fun k hk => (a k hk).1, fun k hk => (a k hk).2, fun k hk => c k hk.1 hk.2⟩⟩

/-- The pairs related by a crossing are those killing an ideal. -/
theorem exists_ideal_crossRel (a : ℕ) {L L' : Chain A N n} {s t : Frame N n}
    (hL : L.IsFramedBy s) (hL' : L'.IsFramedBy t) :
    ∃ I : Ideal A, ∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ x ∈ I, φ x = 0) ↔ CrossRel a (L.map φ) (L'.map φ) := by
  obtain ⟨I₁, h₁⟩ := exists_ideal_of_le (fun k : {k // k ≤ n ∧ k ≠ a + 1} => L.member k)
    (fun k => L'.member k) fun k => hL'.exists_isFramed_member k
  obtain ⟨I₂, h₂⟩ := exists_ideal_of_le (fun k : {k // k ≤ n ∧ k ≠ a + 1} => L'.member k)
    (fun k => L.member k) fun k => hL.exists_isFramed_member k
  refine ⟨I₁ ⊔ I₂, fun B _ φ => ?_⟩
  have hsup : (∀ x ∈ I₁ ⊔ I₂, φ x = 0) ↔ (∀ x ∈ I₁, φ x = 0) ∧ ∀ x ∈ I₂, φ x = 0 := by
    show I₁ ⊔ I₂ ≤ RingHom.ker φ ↔ I₁ ≤ RingHom.ker φ ∧ I₂ ≤ RingHom.ker φ
    exact sup_le_iff
  rw [hsup, h₁, h₂, crossRel_iff_le]
  simp only [member_map, Subtype.forall]
  exact ⟨fun ⟨p, q⟩ k hk e => ⟨p k ⟨hk, e⟩, q k ⟨hk, e⟩⟩,
    fun h => ⟨fun k hk => (h k hk.1 hk.2).1, fun k hk => (h k hk.1 hk.2).2⟩⟩

variable {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P]

/-- **The ring of the correspondence of a cap over intersections of charts exists**, as a quotient
of the tensor product. -/
theorem exists_isLocusRing_capRel (j : ℕ) (hN : n + 2 ≤ N) {S : Finset (Frame N n)}
    {T : Finset (Frame N (n + 2))} (hS : S.Nonempty) (hT : T.Nonempty) {U : Chain R N n}
    {V : Chain P N (n + 2)} (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor T) :
    ∃ (I : Ideal (R ⊗[ℂ] P)) (K : Chain ((R ⊗[ℂ] P) ⧸ I) N n)
      (L : Chain ((R ⊗[ℂ] P) ⧸ I) N (n + 2)),
      IsLocusRing (fun C _ M M' => CapRel j (A := C) M M') S T K L ∧
        K = U.map ((Ideal.Quotient.mkₐ ℂ I).comp Algebra.TensorProduct.includeLeft).toRingHom ∧
        L = V.map ((Ideal.Quotient.mkₐ ℂ I).comp Algebra.TensorProduct.includeRight).toRingHom := by
  obtain ⟨I, hI⟩ := exists_ideal_capRel j hN
    ((hU.1 _ hS.choose_spec).map (Algebra.TensorProduct.includeLeft :
      R →ₐ[ℂ] R ⊗[ℂ] P).toRingHom)
    ((hV.1 _ hT.choose_spec).map (Algebra.TensorProduct.includeRight :
      P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom)
  refine ⟨I, exists_isLocusRing_of_ideal hU hV fun C _ _ φ => ?_⟩
  have h := hI C φ.toRingHom
  rw [Chain.map_map, Chain.map_map] at h
  exact h

/-- **The ring of the correspondence of a crossing over intersections of charts exists**, as a
quotient of the tensor product. -/
theorem exists_isLocusRing_crossRel (a : ℕ) {S T : Finset (Frame N n)} (hS : S.Nonempty)
    (hT : T.Nonempty) {U : Chain R N n} {V : Chain P N n} (hU : U.IsUniversalFor S)
    (hV : V.IsUniversalFor T) :
    ∃ (I : Ideal (R ⊗[ℂ] P)) (K L : Chain ((R ⊗[ℂ] P) ⧸ I) N n),
      IsLocusRing (fun C _ M M' => CrossRel a (A := C) M M') S T K L ∧
        K = U.map ((Ideal.Quotient.mkₐ ℂ I).comp Algebra.TensorProduct.includeLeft).toRingHom ∧
        L = V.map ((Ideal.Quotient.mkₐ ℂ I).comp Algebra.TensorProduct.includeRight).toRingHom := by
  obtain ⟨I, hI⟩ := exists_ideal_crossRel a
    ((hU.1 _ hS.choose_spec).map (Algebra.TensorProduct.includeLeft :
      R →ₐ[ℂ] R ⊗[ℂ] P).toRingHom)
    ((hV.1 _ hT.choose_spec).map (Algebra.TensorProduct.includeRight :
      P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom)
  refine ⟨I, exists_isLocusRing_of_ideal hU hV fun C _ _ φ => ?_⟩
  have h := hI C φ.toRingHom
  rw [Chain.map_map, Chain.map_map] at h
  exact h

end CautisKamnitzer
