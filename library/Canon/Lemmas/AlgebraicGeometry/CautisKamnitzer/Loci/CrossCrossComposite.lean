/-
The composed loci of two distant crossings.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Composite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Containment
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CrossingRing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Exchange

/-!
# The composed loci of two distant crossings

Two distant crossings in either order relate the chains which agree off the two changed members, a
closed locus, and determine the middle chain.  So the rings of the composite over charts of the
middle chains are principal localisations of the ring of that locus, and those of stack charts
cover.  Over charts of the middle chains adapted to both crossings, with a new coordinate for each
outer chain, the two hypersurfaces meet properly.

## Main results

* `CautisKamnitzer.exists_isLocusRing_crossCross`: the outer locus.
* `CautisKamnitzer.exists_isCompositeRing_crossCross`: the composite.
* `CautisKamnitzer.mem_span_of_crossChart_pair`: properness in adapted charts.
-/

noncomputable section

open scoped TensorProduct

namespace CautisKamnitzer

open Submodule Chain
open MvPolynomial (X rename supported IsLinearIn)

variable {N n a b : ℕ} {R P : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P]
  {S S' : Finset (Frame N n)}

/-- **The outer locus of two distant crossings.** -/
theorem exists_isLocusRing_crossCross (ha : a + 2 ≤ n) (hab : a + 2 ≤ b ∨ b + 2 ≤ a)
    {U : Chain R N n} {V : Chain P N n} (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hU : U.IsUniversalFor S) (hV : V.IsUniversalFor S') :
    ∃ (I : Ideal (R ⊗[ℂ] P)) (L L'' : Chain ((R ⊗[ℂ] P) ⧸ I) N n),
      IsLocusRing (fun C _ L L'' => ∃ L' : Chain C N n, CrossRel a L L' ∧ CrossRel b L' L'')
        S S' L L'' :=
  exists_isLocusRing_of_containments {k | k ≤ n ∧ k ≠ a + 1 ∧ k ≠ b + 1} ∅
    (Rel := fun C _ L L'' => ∃ L' : Chain C N n, CrossRel a L L' ∧ CrossRel b L' L'')
    (fun _ _ L L'' =>
      ⟨fun ⟨_, h, h'⟩ => ⟨fun k hk => (h k hk.1 hk.2.1).trans (h' k hk.1 hk.2.2), by simp⟩,
        fun h => ((existsUnique_crossRel_crossRel_iff ha hab).2 fun k hk e e' =>
          h.1 k ⟨hk, e, e'⟩).exists⟩) hS hS' hU hV

variable {W : Type} [CommRing W] [Algebra ℂ W] {L L'' : Chain W N n} {Rel : ChainRelation N n N n}

/-- **Two distant crossings**: principal open pieces of the outer locus, which cover it. -/
theorem exists_isCompositeRing_crossCross (hn : n ≤ N) (ha : a + 2 ≤ n)
    (hab : a + 2 ≤ b ∨ b + 2 ≤ a)
    (hRel : ∀ (A : Type) [CommRing A] (L L'' : Chain A N n),
      Rel A L L'' ↔ ∃ L' : Chain A N n, CrossRel a L L' ∧ CrossRel b L' L'')
    {s t : Frame N n} (hs : s ∈ S) (ht : t ∈ S') (hW : IsLocusRing Rel S S' L L'') :
    ∃ (L' : Chain W N n) (g : Frame N n → W),
      Ideal.span (g '' Set.range fun w => stackFrame w hn) = ⊤ ∧
        ∀ T : Finset (Frame N n),
          IsCompositeRing (fun C _ L L' => CrossRel a (A := C) L L')
            (fun C _ L' L'' => CrossRel b (A := C) L' L'') S T S'
            (L.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (L'.map (algebraMap W (Localization.Away (∏ t ∈ T, g t))))
            (L''.map (algebraMap W (Localization.Away (∏ t ∈ T, g t)))) := by
  obtain ⟨L', h₁, h₂⟩ := (hRel W L L'').1 hW.2.2.1
  have hk (k : Fin (n + 1)) : ∃ f : Fin (k : ℕ) → Fin 2 × Fin N, (L'.space k).IsFramed f := by
    rw [← L'.member_eq_space k.2]
    rcases eq_or_ne (k : ℕ) (a + 1) with hka | hka
    · rw [h₂ k (by omega) (by omega), L''.member_eq_space k.2]
      exact ⟨_, hW.2.1 _ ht k⟩
    · rw [← h₁ k (by omega) hka, L.member_eq_space k.2]
      exact ⟨_, hW.1 _ hs k⟩
  choose s₀ hs₀ using hk
  obtain ⟨g, hg, hT⟩ := exists_isCompositeRing_away
    (Rel₁ := fun C _ L L' => CrossRel a (A := C) L L')
    (Rel₂ := fun C _ L' L'' => CrossRel b (A := C) L' L'') (Rel₃ := Rel)
    (fun _ _ _ _ f _ _ h => h.map f) (fun _ _ _ _ f _ _ h => h.map f)
    (fun A _ _ K _ h h' => (hRel A _ _).2 ⟨K, h, h'⟩)
    (fun _ _ _ K K' _ h h' k k' => CrossRel.eq_of_member_eq (a := a)
      (fun i hi e => (h i hi e).symm.trans (k i hi e))
      (by rw [h' (a + 1) (by omega) (by omega), k' (a + 1) (by omega) (by omega)]))
    hW h₁ h₂ hs₀
  exact ⟨L', g, span_eq_top_of_isFramedBy_iff hn L' hg fun w => ⟨w, rfl⟩, hT⟩

/-- **Two crossings meet properly**: with the coordinates of a middle chain in a chart adapted to
both and one new coordinate for each outer chain, each equation is regular modulo the other. -/
theorem mem_span_of_crossChart_pair {w : ℕ → Fin 2} (hn : n ≤ N) (ha : a + 2 ≤ n)
    (hb : b + 2 ≤ n) (hab : a ≠ b) {K : Chain (MvPolynomial (Fin n) ℂ) N n}
    (hX : ∀ i : Fin n, IsStepCoord w (i.2.trans_le hn) K (X i))
    {Ma : Matrix (Fin 2 × Fin N) (Fin a) (MvPolynomial (Fin n) ℂ)}
    (hMa : (K.member a).IsFrameMatrix (stack w (show a ≤ N by omega)) Ma)
    {Mb : Matrix (Fin 2 × Fin N) (Fin b) (MvPolynomial (Fin n) ℂ)}
    (hMb : (K.member b).IsFrameMatrix (stack w (show b ≤ N by omega)) Mb)
    {l m : MvPolynomial (Fin n ⊕ Unit) ℂ} (hl : IsLinearIn (Sum.inr ()) l)
    (hlk : ∀ k : Fin n, (k : ℕ) ≠ a → l ∈ supported ℂ {i | i ≠ Sum.inl k})
    (hm : IsLinearIn (Sum.inr ()) m)
    (hmk : ∀ k : Fin n, (k : ℕ) ≠ b → m ∈ supported ℂ {i | i ≠ Sum.inl k})
    {q : MvPolynomial (Fin n ⊕ Bool) ℂ}
    (h : rename (Sum.map id fun _ => false) l *
        rename Sum.inl (capEquation w (show a < N by omega) Ma (X ⟨a + 1, by omega⟩)) * q ∈
      Ideal.span {rename (Sum.map id fun _ => true) m *
        rename Sum.inl (capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩))}) :
    q ∈ Ideal.span {rename (Sum.map id fun _ => true) m *
      rename Sum.inl (capEquation w (show b < N by omega) Mb (X ⟨b + 1, by omega⟩))} := by
  have hinj (c : Bool) : Function.Injective
      (Sum.map id (fun _ => c) : Fin n ⊕ Unit → Fin n ⊕ Bool) :=
    Function.injective_id.sumMap (fun x y _ => Subsingleton.elim x y)
  have hne (c c' : Bool) (hc : c ≠ c') (p : MvPolynomial (Fin n ⊕ Unit) ℂ) :
      rename (Sum.map id fun _ => c : Fin n ⊕ Unit → Fin n ⊕ Bool) p ∈
        supported ℂ {i | i ≠ Sum.inr c'} :=
    MvPolynomial.rename_mem_supported_of_forall_ne
      (fun i => by rcases i with _ | _ <;> simp [hc]) p
  have hx {c : Bool} {p : MvPolynomial (Fin n ⊕ Unit) ℂ} {k : Fin n}
      (hp : p ∈ supported ℂ {i | i ≠ Sum.inl k}) :
      rename (Sum.map id fun _ => c : Fin n ⊕ Unit → Fin n ⊕ Bool) p ∈
        supported ℂ {i | i ≠ Sum.inl k} :=
    MvPolynomial.rename_mem_supported_ne (f := Sum.map id fun _ => c) (j := Sum.inl k) (hinj c) hp
  have hl' : IsLinearIn (Sum.inr false : Fin n ⊕ Bool) (rename (Sum.map id fun _ => false) l) :=
    hl.rename (hinj false)
  have hm' : IsLinearIn (Sum.inr true : Fin n ⊕ Bool) (rename (Sum.map id fun _ => true) m) :=
    hm.rename (hinj true)
  have hla : rename (Sum.map id fun _ => false) l ∈
      supported ℂ {i : Fin n ⊕ Bool | i ≠ Sum.inl ⟨b + 1, by omega⟩} ∨ b < a :=
    (eq_or_ne (b + 1) a).elim (fun e => Or.inr (by omega)) fun e => Or.inl (hx (hlk _ e))
  have hmb : rename (Sum.map id fun _ => true) m ∈
      supported ℂ {i : Fin n ⊕ Bool | i ≠ Sum.inl ⟨a + 1, by omega⟩} ∨ a < b :=
    (eq_or_ne (a + 1) b).elim (fun e => Or.inr (by omega)) fun e => Or.inl (hx (hmk _ e))
  exact mem_span_of_crossEquation_pair (κ := Bool) hn hX ha hMa hb hMb hab hl' hm'
    (hne _ _ (by decide) l) (hne _ _ (by decide) m) hla hmb h

end CautisKamnitzer
