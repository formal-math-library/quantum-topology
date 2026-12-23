/-
The labelled sum of closed signed 4-simplices is the same for all bases.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Relabel
import Canon.Bridge.Proofs.DouglasReutter.Pachner.Step
import Canon.Lemmas.DouglasReutter.Locality.Frames

/-!
# The sum does not depend on the bases

On closed signed 4-simplices a tetrahedron lies in two of them, which induce opposite signs on
it, so the one sees the basis vector of its label and the other the dual vector.  The sum over
the labels of one tetrahedron is then that of a bilinear form over a basis and its dual family,
and the frames may be exchanged one tetrahedron at a time.

* `DouglasReutter.Locality.complexSumWith_congr_at`: one tetrahedron.
* `DouglasReutter.Locality.complexSumWith_eq`: all frames give the labelled sum.
-/

open Canon.Pachner DouglasReutter.SingularPachner

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal
open Function (update)
open scoped Classical

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S' : Pivotal P}
  {V : Type*} [LinearOrder V] {R : Choice ω V} {F : Finset (Finset V)} {S : Finset V}
  {σ : Finset V → ℤˣ}

/-- A face with five vertices is one of the 4-simplices. -/
theorem mem_of_mem_facesOf_of_card (hF : ∀ f ∈ F, f.card = 5) {s : Finset V}
    (hs : s ∈ facesOf F S) (h5 : s.card = 5) : s ∈ F := by
  rcases mem_facesOf.1 hs with (rfl | ⟨f, hf, hsf⟩) | ⟨z, -, rfl⟩
  · simp at h5
  · rwa [Finset.eq_of_subset_of_card_le hsf (by rw [hF f hf, h5])]
  · simp at h5

/-- A weight sees the frames only at the tetrahedra of its 4-simplex. -/
theorem weightWith_congr_frames {Φ Ψ : Finset V → Frame h S' ω} {f : Finset V → Label ω k}
    {s : Finset V} (hs : ∀ hc : s.card = 5, ∀ i,
      Φ (s.erase (s.orderEmbOfFin hc i)) = Ψ (s.erase (s.orderEmbOfFin hc i))) :
    weightWith h S' R Φ σ f s = weightWith h S' R Ψ σ f s := by
  unfold weightWith
  split_ifs with h5
  · simp only [hs h5]
  · rfl

/-- A 4-simplex has the dual or the basis vector at a face by the sign that it induces. -/
theorem basis_iff_faceSign {f : Finset V} (hf : f.card = 5) (j : Fin 5) :
    (decide (σ f = 1) = true ↔ Even (j : ℕ)) ↔ faceSign σ f (f.orderEmbOfFin hf j) = 1 := by
  have hp : position f (f.orderEmbOfFin hf j) = j := by
    have := position_image_eq (f.orderEmbOfFin hf).strictMono j
    rwa [Finset.image_orderEmbOfFin_univ] at this
  rw [faceSign, hp, decide_eq_true_iff]
  rcases Int.units_eq_one_or (σ f) with hs | hs <;> rcases Nat.even_or_odd (j : ℕ) with he | ho
  · simp [hs, he.neg_one_pow, he]
  · simp [hs, ho.neg_one_pow, Nat.not_even_iff_odd.2 ho]
  · simp [hs, he.neg_one_pow, he]
  · simp [hs, ho.neg_one_pow, Nat.not_even_iff_odd.2 ho]

/-- On a tetrahedron of closed signed 4-simplices one sees the basis and the other the dual
family. -/
theorem exists_opposite_faces (hF : IsClosedSigned F σ) {s₀ : Finset V} (hs₀ : s₀.card = 4)
    (hex : ∃ f ∈ F, s₀ ⊆ f) :
    ∃ (f₁ f₂ : Finset V) (h₁ : f₁.card = 5) (h₂ : f₂.card = 5) (j₁ j₂ : Fin 5),
      f₁ ∈ F ∧ f₂ ∈ F ∧ f₁ ≠ f₂ ∧ f₁.erase (f₁.orderEmbOfFin h₁ j₁) = s₀ ∧
      f₂.erase (f₂.orderEmbOfFin h₂ j₂) = s₀ ∧ (∀ g ∈ F, s₀ ⊆ g → g = f₁ ∨ g = f₂) ∧
      (decide (σ f₁ = 1) = true ↔ Even (j₁ : ℕ)) ∧
      ¬(decide (σ f₂ = 1) = true ↔ Even (j₂ : ℕ)) := by
  obtain ⟨f, hf, hsf⟩ := hex
  obtain ⟨p, q, hpq, hfil⟩ := Finset.card_eq_two.1 (hF.tetrahedron s₀ hs₀ f hf hsf)
  have hmem : ∀ g, g ∈ F ∧ s₀ ⊆ g ↔ g = p ∨ g = q := fun g => by
    rw [← Finset.mem_filter (p := fun g => s₀ ⊆ g), hfil, Finset.mem_insert, Finset.mem_singleton]
  have opp : ∀ g ∈ F, s₀ ⊆ g → ∃ (hg : g.card = 5) (j : Fin 5),
      g.erase (g.orderEmbOfFin hg j) = s₀ ∧ g.orderEmbOfFin hg j ∉ s₀ ∧
        insert (g.orderEmbOfFin hg j) s₀ = g := by
    intro g hg hsg
    have h5 := hF.card_eq g hg
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1
      (show (g \ s₀).card = 1 by rw [Finset.card_sdiff_of_subset hsg, h5, hs₀])
    obtain ⟨hag, has⟩ := Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)
    have hins : insert a s₀ = g := by
      rw [Finset.insert_eq, ← ha, Finset.sdiff_union_of_subset hsg]
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1
      (show a ∈ Finset.univ.image (g.orderEmbOfFin h5) by rwa [Finset.image_orderEmbOfFin_univ])
    subst hj
    exact ⟨h5, j, (congrArg (Finset.erase · _) hins.symm).trans (Finset.erase_insert has), has, hins⟩
  obtain ⟨hp5, i, hi, hip, hpi⟩ := opp p ((hmem p).2 (Or.inl rfl)).1 ((hmem p).2 (Or.inl rfl)).2
  obtain ⟨hq5, j, hj, hjq, hqj⟩ := opp q ((hmem q).2 (Or.inr rfl)).1 ((hmem q).2 (Or.inr rfl)).2
  have hne : p.orderEmbOfFin hp5 i ≠ q.orderEmbOfFin hq5 j := fun e =>
    hpq (by rw [← hpi, ← hqj, e])
  have hop := hF.coherent s₀ _ _ hip hjq hne (hpi.symm ▸ ((hmem p).2 (Or.inl rfl)).1)
    (hqj.symm ▸ ((hmem q).2 (Or.inr rfl)).1)
  rw [hpi, hqj] at hop
  by_cases hb : decide (σ p = 1) = true ↔ Even (i : ℕ)
  · refine ⟨p, q, hp5, hq5, i, j, ((hmem p).2 (Or.inl rfl)).1, ((hmem q).2 (Or.inr rfl)).1, hpq,
      hi, hj, fun g hg hsg => (hmem g).1 ⟨hg, hsg⟩, hb, fun hb' => ?_⟩
    rw [(basis_iff_faceSign hp5 i).1 hb, (basis_iff_faceSign hq5 j).1 hb'] at hop
    exact absurd hop (by decide)
  · refine ⟨q, p, hq5, hp5, j, i, ((hmem q).2 (Or.inr rfl)).1, ((hmem p).2 (Or.inl rfl)).1,
      hpq.symm, hj, hi, fun g hg hsg => ((hmem g).1 ⟨hg, hsg⟩).symm,
      (basis_iff_faceSign hq5 j).2 ?_, hb⟩
    rcases Int.units_eq_one_or (faceSign σ p (p.orderEmbOfFin hp5 i)) with e | e
    · exact absurd ((basis_iff_faceSign hp5 i).2 e) hb
    · rw [e] at hop
      exact (neg_inj.1 hop).symm

/-- **The frame of one tetrahedron may be changed.** -/
theorem complexSumWith_congr_at (hF : IsClosedSigned F σ) {s₀ : Finset V} (hs₀ : s₀.card = 4)
    {Φ Ψ : Finset V → Frame h S' ω} (heq : ∀ t, t ≠ s₀ → Φ t = Ψ t)
    (f₀ : Finset V → Label ω k) :
    complexSumWith h S' R Φ σ (facesOf F S) f₀ = complexSumWith h S' R Ψ σ (facesOf F S) f₀ := by
  by_cases hex : ∃ f ∈ F, s₀ ⊆ f
  swap
  · refine sumOver_congr fun f _ => Finset.prod_congr rfl fun s hs =>
      weightWith_congr_frames fun hc i => heq _ fun e => hex ⟨s, ?_, e ▸ Finset.erase_subset _ _⟩
    exact mem_of_mem_facesOf_of_card hF.card_eq hs hc
  obtain ⟨f₁, f₂, h₁, h₂, j₁, j₂, hf₁, hf₂, hne, he₁, he₂, honly, hb, hd⟩ :=
    exists_opposite_faces hF hs₀ hex
  set D := facesOf F S
  have hs₀D : s₀ ∈ D := mem_facesOf.2 (Or.inl (Or.inr ⟨f₁, hf₁, he₁ ▸ Finset.erase_subset _ _⟩))
  have hl : s₀ ∈ labelled D := Finset.mem_filter.2 ⟨hs₀D, by omega, by omega⟩
  have hsplit : labelled D = (labelled D).erase s₀ ∪ {s₀} := by
    rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hl]
  have := finite_label (ω := ω) (k := k)
  rw [complexSumWith, complexSumWith, hsplit,
    sumOver_union (Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _)),
    sumOver_union (Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _))]
  refine sumOver_congr fun f _ => ?_
  -- the sum over the labels of `s₀`
  have single : ∀ G : (Finset V → Label ω k) → k,
      sumOver {s₀} G f = ∑ᶠ l : Label ω k, G (update f s₀ l) := fun G => by
    refine (finsum_eq_of_bijective
      (fun (l : Label ω k) (_ : ({s₀} : Finset (Finset V))) => l)
      ⟨fun a b e => congrFun e ⟨s₀, Finset.mem_singleton_self s₀⟩, fun g =>
        ⟨g ⟨s₀, Finset.mem_singleton_self s₀⟩, funext fun ⟨a, ha⟩ => by
          obtain rfl := Finset.mem_singleton.1 ha
          rfl⟩⟩ fun l => congrArg G (funext fun a => ?_)).symm
    rcases eq_or_ne a s₀ with rfl | ha
    · rw [dif_pos (Finset.mem_singleton_self a), Function.update_self]
    · rw [dif_neg (mt Finset.mem_singleton.1 ha), Function.update_of_ne ha]
  rw [single, single]
  have := finite_tetLabel (ω := ω) k
  have := Fintype.ofFinite (TetLabel ω)
  have : Finite (TriLabel ω) := Finite.of_injective (fun t => (.inr (.inl t) : Label ω k))
    fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
  have := Fintype.ofFinite (TriLabel ω)
  have := ω.finite_obj.fintype
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_sigma]
  have zero : ∀ (Ξ : Finset V → Frame h S' ω) (l : Label ω k),
      (∀ τ i, l ≠ .ofTet τ i) → ∏ s ∈ D, weightWith h S' R Ξ σ (update f s₀ l) s = 0 := by
    intro Ξ l hl
    refine Finset.prod_eq_zero hs₀D ?_
    rw [weightWith, dif_neg (by omega), weight, if_neg (by omega), if_neg (by omega),
      dif_neg (by omega), dif_pos hs₀]
    simp only [Function.update_self]
    rcases l with a | t | ⟨τ, i⟩
    · rfl
    · rfl
    · exact absurd rfl (hl τ i)
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_) (Finset.sum_congr rfl fun τ _ => ?_))
  · rw [zero Φ (.inl a) (fun _ _ e => by cases e), zero Ψ (.inl a) (fun _ _ e => by cases e)]
  · rw [zero Φ (.inr (.inl t)) (fun _ _ e => by cases e),
      zero Ψ (.inr (.inl t)) (fun _ _ e => by cases e)]
  -- one state on `s₀`: linear in its two vectors
  rcases isEmpty_or_nonempty (Fin (Module.finrank k (τ.left ⟶ τ.right))) with he | ⟨⟨i₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
  let x (g : Finset V) (hg : g.card = 5) (i : Fin 5) :=
    (Φ (g.erase (g.orderEmbOfFin hg i))).posVec (f (g.erase (g.orderEmbOfFin hg i)))
  let y (g : Finset V) (hg : g.card = 5) (i : Fin 5) :=
    (Φ (g.erase (g.orderEmbOfFin hg i))).negVec (f (g.erase (g.orderEmbOfFin hg i)))
  have hw : ∀ (Ξ : Finset V → Frame h S' ω), (∀ t, t ≠ s₀ → Φ t = Ξ t) →
      ∀ (g : Finset V) (hg : g.card = 5) (j : Fin 5), g.erase (g.orderEmbOfFin hg j) = s₀ →
      ∀ i, weightWith h S' R Ξ σ (update f s₀ (.ofTet τ i)) g =
        pentSum h S' (decide (σ g = 1)) (update (x g hg) j (Pi.single τ ((Ξ s₀).basis τ i)))
          (update (y g hg) j (Pi.single τ ((Ξ s₀).dual τ i))) := by
    intro Ξ hΞ g hg j hj i
    rw [weightWith, dif_pos hg, pentWeightWith]
    have other : ∀ a, a ≠ j → g.erase (g.orderEmbOfFin hg a) ≠ s₀ := fun a ha e =>
      ha ((g.orderEmbOfFin hg).injective (Finset.erase_injOn g (Finset.orderEmbOfFin_mem g hg a)
        (Finset.orderEmbOfFin_mem g hg j) (e.trans hj.symm)))
    congr 1 <;> funext a <;> rcases eq_or_ne a j with rfl | ha
    · rw [Function.update_self, hj, Function.update_self]
      rfl
    · rw [Function.update_of_ne ha, ← hΞ _ (other a ha), Function.update_of_ne (other a ha)]
    · rw [Function.update_self, hj, Function.update_self]
      rfl
    · rw [Function.update_of_ne ha, ← hΞ _ (other a ha), Function.update_of_ne (other a ha)]
  obtain ⟨L₁, hL₁⟩ := exists_linearMap_pentSum h S' (x := x f₁ h₁) (y := y f₁ h₁) hb
  obtain ⟨L₂, hL₂⟩ := exists_linearMap_pentSum_dual h S' (x := x f₂ h₂) (y := y f₂ h₂) hd
  have hm₁ : f₁ ∈ D := mem_facesOf.2 (Or.inl (Or.inr ⟨f₁, hf₁, subset_rfl⟩))
  have hm₂ : f₂ ∈ D.erase f₁ :=
    Finset.mem_erase.2 ⟨hne.symm, mem_facesOf.2 (Or.inl (Or.inr ⟨f₂, hf₂, subset_rfl⟩))⟩
  set K : k := ∏ s ∈ (D.erase f₁).erase f₂, weightWith h S' R Φ σ (update f s₀ (.ofTet τ i₀)) s
  have hprod : ∀ (Ξ : Finset V → Frame h S' ω), (∀ t, t ≠ s₀ → Φ t = Ξ t) → ∀ i,
      ∏ s ∈ D, weightWith h S' R Ξ σ (update f s₀ (.ofTet τ i)) s =
        ((L₁.comp (LinearMap.single k (fun τ : TetLabel ω => τ.left ⟶ τ.right) τ)).smulRight
          (K • L₂.comp (LinearMap.single k (fun τ : TetLabel ω => τ.right ⟶ τ.left) τ)))
          ((Ξ s₀).basis τ i) ((Ξ s₀).dual τ i) := by
    intro Ξ hΞ i
    rw [← Finset.mul_prod_erase D _ hm₁, ← Finset.mul_prod_erase (D.erase f₁) _ hm₂,
      hw Ξ hΞ f₁ h₁ j₁ he₁, hw Ξ hΞ f₂ h₂ j₂ he₂, hL₁, hL₂]
    have hrest : ∏ s ∈ (D.erase f₁).erase f₂, weightWith h S' R Ξ σ
        (update f s₀ (.ofTet τ i)) s = K := by
      refine Finset.prod_congr rfl fun s hs => ?_
      obtain ⟨hs₂, hs₁, hsD⟩ : s ≠ f₂ ∧ s ≠ f₁ ∧ s ∈ D := by simpa using hs
      by_cases h5 : s.card = 5
      · have hns : ∀ a, s.erase (s.orderEmbOfFin h5 a) ≠ s₀ := fun a e => by
          rcases honly s (mem_of_mem_facesOf_of_card hF.card_eq hsD h5)
            (e ▸ Finset.erase_subset _ _) with hh | hh
          exacts [hs₁ hh, hs₂ hh]
        rw [weightWith, dif_pos h5, weightWith, dif_pos h5]
        simp only [Function.update_of_ne (hns _), hΞ _ (hns _)]
      · rw [weightWith, dif_neg h5, weightWith, dif_neg h5]
        rcases eq_or_ne s s₀ with rfl | hss
        · have hn : ∀ a : Fin 4, s.erase (s.orderEmbOfFin hs₀ a) ≠ s := fun a =>
            Finset.erase_ne_self.2 (Finset.orderEmbOfFin_mem s hs₀ a)
          simp only [weight, hs₀, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte,
            Function.update_self, Function.update_of_ne (hn _)]
          rfl
        refine weight_congr h S' R (fun t hts h2 h4 => ?_) fun hc => absurd hc h5
        rcases mem_facesOf.1 hsD with (rfl | ⟨g, hg, hsg⟩) | ⟨z, -, rfl⟩
        · rw [Finset.subset_empty.1 hts] at h2
          simp at h2
        · have hne' : t ≠ s₀ := fun e => hss (by
            have hle := Finset.card_le_card hsg
            have hle' := Finset.card_le_card hts
            rw [hF.card_eq g hg] at hle
            rw [e] at hts hle'
            exact (Finset.eq_of_subset_of_card_le hts (by omega)).symm)
          rw [Function.update_of_ne hne', Function.update_of_ne hne']
        · have := Finset.card_le_card hts
          simp at this
          omega
    rw [hrest]
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.coe_single, smul_eq_mul]
    ring
  simp only [hprod Φ (fun _ _ => rfl), hprod Ψ heq]
  exact (Frame.sum_eq (Φ s₀) (Ψ s₀) τ _)

/-- **All frames give the labelled sum.** -/
theorem complexSumWith_eq (hF : IsClosedSigned F σ) (Φ : Finset V → Frame h S' ω)
    (f₀ : Finset V → Label ω k) :
    complexSumWith h S' R Φ σ (facesOf F S) f₀ = complexSum h S' R σ (facesOf F S) f₀ := by
  let T := (facesOf F S).filter fun s => s.card = 4
  let Ψ (A : Finset (Finset V)) (t : Finset V) := if t ∈ A then stdFrame ω h S' else Φ t
  have key : ∀ A ⊆ T, complexSumWith h S' R (Ψ A) σ (facesOf F S) f₀ =
      complexSumWith h S' R Φ σ (facesOf F S) f₀ := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ => by simp [Ψ]
    | insert a A ha ih =>
      intro hsub
      rw [Finset.insert_subset_iff] at hsub
      rw [← ih hsub.2]
      exact complexSumWith_congr_at hF (Finset.mem_filter.1 hsub.1).2
        (fun t ht => by simp [Ψ, ht]) f₀
  rw [← key T subset_rfl, ← complexSumWith_std]
  refine sumOver_congr fun f _ => Finset.prod_congr rfl fun s hs =>
    weightWith_congr_frames fun hc i => if_pos (Finset.mem_filter.2 ⟨?_, ?_⟩)
  · exact mem_facesOf.2 (Or.inl (Or.inr
      ⟨s, mem_of_mem_facesOf_of_card hF.card_eq hs hc, Finset.erase_subset _ _⟩))
  · rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), hc]

end DouglasReutter.Locality
