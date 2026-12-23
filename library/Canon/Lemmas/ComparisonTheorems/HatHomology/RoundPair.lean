/-
Pairs of round circles around the tubes of a diagram.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.ComparisonTheorems.HatHomology.Rings
import Canon.Lemmas.FloerAnalysis.BP.AddPair

/-!
# Round pairs

A diagram may get a new lower circle, a new upper circle and a new basepoint in a ring that holds
one of its basepoints, so that the two circles run once around the ring and cross twice.  A diagram
with two circles of this kind in each of finitely many rings comes from a smaller diagram by such
round pairs, one after another.

## Main definitions

* `ComparisonTheorems.HatHomology.IsRoundPair`: a round pair.
* `ComparisonTheorems.HatHomology.IsRoundStep`: one more round pair.

## Main results

* `ComparisonTheorems.HatHomology.exists_erase_rings`: the smaller diagram and its round pairs.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP

/-- The index of the one member of an injective family in a set. -/
theorem existsUnique_index {X ι : Type*} {w : ι → X} (hw : Injective w) {C : Set X}
    (h : ∃! x, x ∈ range w ∧ x ∈ C) : ∃! m, w m ∈ C := by
  obtain ⟨_, ⟨⟨m, rfl⟩, hm⟩, hu⟩ := h
  exact ⟨m, hm, fun n hn => hw (hu _ ⟨mem_range_self n, hn⟩)⟩

/-- The pair of circles `P` and its basepoint are *round* in the ring `φ`, which holds nothing else
of the diagram and the points `z` than one basepoint: the two circles of radius one about `-1 / 2`
and `1 / 2` run once around the ring, and of the pieces between them one holds the old basepoint, at
`-1`, and one the new basepoint, at `1`.  On both sides of the new upper circle there is a point of
`z`. -/
structure IsRoundPair {D : PointedDiagram} (z : Set D.Surface) (P : PairData D)
    (φ : ℂ → D.Surface) : Prop where
  isRing : IsRing φ
  a_eq : P.a = discCircle φ (-(1 / 2))
  b_eq : P.b = discCircle φ (1 / 2)
  p_eq : P.p = φ 1
  mem_range_w : φ (-1) ∈ range D.w
  disjoint : Disjoint (φ '' (closedBall 0 2 \ {0}))
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ (range D.w \ {φ (-1)}) ∪ z)
  exists_mem : ∀ ε : ℂ, ε = 1 ∨ ε = -1 →
    ∃ x ∈ z, x ∈ connectedComponentIn (range P.b ∪ ⋃ i, range (D.upper i))ᶜ (φ ε)

/-- One more round pair, in a ring off a set, to which the ring is added. -/
def IsRoundStep (P Q : (D : PointedDiagram) × Set D.Surface × Set D.Surface) : Prop :=
  ∃ (p : PairData P.1) (φ : ℂ → P.1.Surface), IsRoundPair P.2.1 p φ ∧
    Disjoint (φ '' (closedBall 0 2 \ {0})) P.2.2 ∧
    Q = ⟨p.addPair, P.2.1, P.2.2 ∪ φ '' (closedBall 0 2 \ {0})⟩

/-- A ring gives a round pair when the components hold one basepoint each. -/
theorem exists_isRoundPair {D : PointedDiagram} {z : Set D.Surface} {φ : ℂ → D.Surface}
    (hφ : IsRing φ) (hw : φ (-1) ∈ range D.w) (h : Disjoint (φ '' (closedBall 0 2 \ {0}))
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ (range D.w \ {φ (-1)}) ∪ z))
    (hlow : ∀ q ∉ range (discCircle φ (-(1 / 2))) ∪ ⋃ i, range (D.lower i), ∃! w,
      w ∈ insert (φ 1) (range D.w) ∧ w ∈
        connectedComponentIn (range (discCircle φ (-(1 / 2))) ∪ ⋃ i, range (D.lower i))ᶜ q)
    (hupp : ∀ q ∉ range (discCircle φ (1 / 2)) ∪ ⋃ i, range (D.upper i), ∃! w,
      w ∈ insert (φ 1) (range D.w) ∧ w ∈
        connectedComponentIn (range (discCircle φ (1 / 2)) ∪ ⋃ i, range (D.upper i))ᶜ q)
    (hz : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∃ x ∈ z,
      x ∈ connectedComponentIn (range (discCircle φ (1 / 2)) ∪ ⋃ i, range (D.upper i))ᶜ (φ ε)) :
    ∃ P : PairData D, IsRoundPair z P φ := by
  obtain ⟨O, hO, hφ'⟩ := id hφ
  have hsph : ∀ c : ℂ, ‖c‖ = 1 / 2 → sphere c 1 ⊆ O \ {0} := fun c hc =>
    (sphere_subset_ring hc).trans (sdiff_subset_sdiff_left (ball_subset_closedBall.trans hO))
  have ha : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
  have hb : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have hl : ∀ c : ℂ, ‖c‖ = 1 / 2 → ∀ i, Disjoint (range (discCircle φ c)) (range (D.lower i)) :=
    fun c hc i => h.mono (range_discCircle_subset φ hc) fun x hx =>
      Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))
  have hu : ∀ c : ℂ, ‖c‖ = 1 / 2 → ∀ i, Disjoint (range (discCircle φ c)) (range (D.upper i)) :=
    fun c hc i => h.mono (range_discCircle_subset φ hc) fun x hx =>
      Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hx⟩)))
  have h1 : φ 1 ∈ φ '' (closedBall 0 2 \ {0}) := mem_image_of_mem φ (by simp)
  have hwφ : ∀ m, D.w m ∈ φ '' (closedBall 0 2 \ {0}) → D.w m = φ (-1) := fun m hm =>
    by_contra fun hne => disjoint_left.1 h hm (Or.inl (Or.inr ⟨mem_range_self m, hne⟩))
  have hne : ∀ m, φ 1 ≠ D.w m := fun m hm => by
    have := hφ.injOn (by simp) (by simp) (hm.trans (hwφ m (hm ▸ h1)))
    norm_num at this
  have hcons : Injective (Fin.cons (φ 1) D.w : Fin (D.k + 1) → D.Surface) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨m, hm⟩ => hne m hm.symm, D.w_injective⟩
  refine ⟨{
    a := discCircle φ (-(1 / 2))
    b := discCircle φ (1 / 2)
    p := φ 1
    a_isSmoothEmbedding := hφ'.isSmoothEmbedding_discCircle (hsph _ ha)
    b_isSmoothEmbedding := hφ'.isSmoothEmbedding_discCircle (hsph _ hb)
    a_disjoint := hl _ ha
    b_disjoint := hu _ hb
    a_disjoint_upper := hu _ ha
    transverse := fun s t => hφ'.transverse_discCircle (hsph _ ha) (hsph _ hb) (by norm_num)
    lower_transverse := fun i s t he =>
      absurd ⟨s, he⟩ (disjoint_left.1 (hl _ hb i) (mem_range_self t))
    p_notMem := by
      rintro ((hn | hn) | hn)
      · exact hφ.notMem_range_discCircle (Or.inr rfl) (Or.inl rfl) hn
      · exact hφ.notMem_range_discCircle (Or.inl rfl) (Or.inl rfl) hn
      · exact disjoint_left.1 h h1 (Or.inl (Or.inl hn))
    w_notMem := by
      rintro m (hn | hn)
      · exact hφ.notMem_range_discCircle (Or.inr rfl) (Or.inr rfl)
          (hwφ m (range_discCircle_subset φ ha hn) ▸ hn)
      · exact hφ.notMem_range_discCircle (Or.inl rfl) (Or.inr rfl)
          (hwφ m (range_discCircle_subset φ hb hn) ▸ hn)
    p_ne := hne
    lower_component := fun q hq => existsUnique_index hcons
      (by rw [Fin.range_cons]; exact hlow q hq)
    upper_component := fun q hq => existsUnique_index hcons
      (by rw [Fin.range_cons]; exact hupp q hq) }, hφ, rfl, rfl, rfl, hw, h, hz⟩

/-- Components with one basepoint are read back along a homeomorphism. -/
theorem existsUnique_mem_component_of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A W : Set X} {B : Set Y} (hB : B = e '' A) {k : ℕ} {w : Fin k → Y}
    (hw : range w = e '' W) (h : ∀ q ∉ B, ∃! m, w m ∈ connectedComponentIn Bᶜ q) :
    ∀ x ∉ A, ∃! v, v ∈ W ∧ v ∈ connectedComponentIn Aᶜ x := by
  subst hB
  intro x hx
  have he : e '' connectedComponentIn Aᶜ x = connectedComponentIn (e '' A)ᶜ (e x) := by
    rw [e.image_connectedComponentIn (mem_compl hx), e.image_compl]
  obtain ⟨m, hm, hu⟩ := h (e x) fun hn => hx (e.injective.mem_set_image.1 hn)
  obtain ⟨v, hv, hvm⟩ := hw.le (mem_range_self m)
  refine ⟨v, ⟨hv, e.injective.mem_set_image.1 (he ▸ hvm ▸ hm)⟩, fun v' hv' => e.injective ?_⟩
  obtain ⟨n, hn⟩ := hw.ge (mem_image_of_mem e hv'.1)
  rw [hvm, ← hn, hu n (show w n ∈ _ from hn ▸ he ▸ mem_image_of_mem e hv'.2)]

/-- **Rings give round pairs**, one after another: a diagram `Q` whose circles are those of `D` and
two round circles in each of finitely many rings is `D` with round pairs, up to the numbering. -/
theorem exists_roundSteps {m : ℕ} : ∀ {D : PointedDiagram} {z s : Set D.Surface}
    {φ : Fin m → ℂ → D.Surface} (_ : ∀ t, IsRing (φ t))
    (_ : Pairwise fun t t' =>
      Disjoint (φ t '' (closedBall 0 2 \ {0})) (φ t' '' (closedBall 0 2 \ {0})))
    (_ : ∀ t, φ t (-1) ∈ range D.w)
    (_ : ∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) ((⋃ i, range (D.lower i)) ∪
      (⋃ i, range (D.upper i)) ∪ (range D.w \ {φ t (-1)}) ∪ z))
    (_ : ∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) s)
    {Q : PointedDiagram} {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
    (_ : IsOrientationPreservingOn e univ)
    (_ : range (range ∘ Q.lower) = (range fun i => range (e ∘ D.lower i)) ∪
      range fun t => range (e ∘ discCircle (φ t) (-(1 / 2))))
    (_ : range (range ∘ Q.upper) = (range fun i => range (e ∘ D.upper i)) ∪
      range fun t => range (e ∘ discCircle (φ t) (1 / 2)))
    (_ : range Q.w = e '' (range D.w ∪ range fun t => φ t 1))
    (_ : ∀ i, ∃ x ∈ z, e x ∈ connectedComponentIn (⋃ j, range (Q.upper j))ᶜ (Q.w i)),
    ∃ R, Relation.ReflTransGen IsRoundStep ⟨D, z, s⟩ R ∧
      PointedDiagram.AreDiffeomorphic R.1 R.2.1 Q (e '' z) := by
  induction m with
  | zero =>
    intro D z s φ hφ hd hw h hs Q e he hlow hupp hQw hz
    refine ⟨_, .refl, e, ⟨he, ?_, ?_, ?_⟩, rfl⟩
    · simpa using hlow.symm
    · simpa using hupp.symm
    · simpa using hQw.symm
  | succ m ih =>
    intro D z s φ hφ hd hw h hs Q e he hlow hupp hQw hz
    have hB : ∀ (c : ℂ) (γ : Fin D.d → Circle → D.Surface) (γ' : Fin Q.d → Circle → Q.Surface),
        range (range ∘ γ') = (range fun i => range (e ∘ γ i)) ∪
          (range fun t => range (e ∘ discCircle (φ t) c)) →
        ⋃ i, range (γ' i) = e '' ((⋃ i, range (γ i)) ∪ ⋃ t, range (discCircle (φ t) c)) := by
      intro c γ γ' hr
      rw [← sUnion_range, show (range fun i => range (γ' i)) = _ from hr, sUnion_union,
        sUnion_range, sUnion_range, image_union, image_iUnion, image_iUnion]
      simp only [range_comp e]
    have key : ∀ (c : ℂ) (γ : Fin D.d → Circle → D.Surface) (γ' : Fin Q.d → Circle → Q.Surface),
        c = 1 / 2 ∨ c = -(1 / 2) → IsClosed (⋃ i, range (γ i)) →
        (∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) (⋃ i, range (γ i))) →
        range (range ∘ γ') = (range fun i => range (e ∘ γ i)) ∪
          (range fun t => range (e ∘ discCircle (φ t) c)) →
        (∀ q ∉ ⋃ i, range (γ' i), ∃! m, Q.w m ∈ connectedComponentIn (⋃ i, range (γ' i))ᶜ q) →
        ∀ q ∉ range (discCircle (φ 0) c) ∪ ⋃ i, range (γ i), ∃! w,
          w ∈ insert (φ 0 1) (range D.w) ∧ w ∈
            connectedComponentIn (range (discCircle (φ 0) c) ∪ ⋃ i, range (γ i))ᶜ q := by
      intro c γ γ' hc hγ hφγ hr hcomp
      have := existsUnique_mem_component_of_rings hφ hd hγ hφγ hw (fun t => (h t).mono_right
        fun x hx => Or.inl (Or.inr hx)) hc
        (existsUnique_mem_component_of_image e.toHomeomorph (hB c γ γ' hr) hQw hcomp) {0}
      simpa [union_comm] using this
    have hcl : ∀ γ : Fin D.d → Circle → D.Surface,
        (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) → IsClosed (⋃ i, range (γ i)) :=
      fun γ hγ => isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hγ i).isEmbedding.continuous).isClosed
    have hz0 : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∃ x ∈ z, x ∈ connectedComponentIn
        (range (discCircle (φ 0) (1 / 2)) ∪ ⋃ i, range (D.upper i))ᶜ (φ 0 ε) := by
      intro ε hε
      have hA : e '' (range (discCircle (φ 0) (1 / 2)) ∪ ⋃ i, range (D.upper i)) ⊆
          ⋃ i, range (Q.upper i) := by
        rw [hB _ _ _ hupp, union_comm]
        exact image_mono (union_subset_union_right _
          (subset_iUnion (fun t => range (discCircle (φ t) (1 / 2))) 0))
      obtain ⟨i, hi⟩ := hQw.ge (mem_image_of_mem e (show φ 0 ε ∈ _ ∪ range fun t => φ t 1 from by
        rcases hε with rfl | rfl
        exacts [Or.inr ⟨0, rfl⟩, Or.inl (hw 0)]))
      obtain ⟨x, hx, hxi⟩ := hz i
      have hn : φ 0 ε ∉ range (discCircle (φ 0) (1 / 2)) ∪ ⋃ i, range (D.upper i) := fun hn =>
        Q.w_notMem i (Or.inr (hA (hi ▸ mem_image_of_mem e hn)))
      refine ⟨x, hx, e.toHomeomorph.injective.mem_set_image.1 ?_⟩
      rw [e.toHomeomorph.image_connectedComponentIn (mem_compl hn), e.toHomeomorph.image_compl]
      exact connectedComponentIn_mono _ (compl_subset_compl.2 hA) (hi ▸ hxi)
    obtain ⟨P, hP⟩ := exists_isRoundPair (hφ 0) (hw 0) (h 0)
      (key _ D.lower Q.lower (Or.inr rfl) (hcl _ D.lower_isSmoothEmbedding)
        (fun t => (h t).mono_right fun x hx => Or.inl (Or.inl (Or.inl hx))) hlow Q.lower_component)
      (key _ D.upper Q.upper (Or.inl rfl) (hcl _ D.upper_isSmoothEmbedding)
        (fun t => (h t).mono_right fun x hx => Or.inl (Or.inl (Or.inr hx))) hupp Q.upper_component)
      hz0
    have hsplit : ∀ (c : ℂ) (γ : Fin D.d → Circle → D.Surface), (range fun i => range (e ∘ γ i)) ∪
        (range fun t => range (e ∘ discCircle (φ t) c)) =
        (range fun i => range (e ∘ (Fin.cons (discCircle (φ 0) c) γ :
          Fin (D.d + 1) → Circle → D.Surface) i)) ∪
        (range fun t : Fin m => range (e ∘ discCircle (φ t.succ) c)) := fun c γ => by
      ext s
      simp only [mem_union, mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    obtain ⟨R, hR, hRQ⟩ := ih (D := P.addPair) (z := z) (s := s ∪ φ 0 '' (closedBall 0 2 \ {0}))
      (φ := fun t => φ t.succ)
      (fun t => hφ t.succ) (fun t t' ht => hd fun h => ht (Fin.succ_injective _ h))
      (fun t => by
        rw [Fin.range_cons]
        exact Or.inr (hw t.succ))
      (fun t => by
        simp only [PairData.iUnion_range_cons, Fin.range_cons, hP.a_eq, hP.b_eq, hP.p_eq]
        have h0 := hd (Fin.succ_ne_zero t)
        refine disjoint_left.2 fun x hx => ?_
        rintro ((((hn | hn) | hn | hn) | ⟨rfl | hn, hn'⟩) | hn)
        · exact disjoint_left.1 h0 hx (range_discCircle_subset _ (by simp) hn)
        · exact disjoint_left.1 (h t.succ) hx (Or.inl (Or.inl (Or.inl hn)))
        · exact disjoint_left.1 h0 hx (range_discCircle_subset _ (by simp) hn)
        · exact disjoint_left.1 (h t.succ) hx (Or.inl (Or.inl (Or.inr hn)))
        · exact disjoint_left.1 h0 hx (mem_image_of_mem _ (by simp))
        · exact disjoint_left.1 (h t.succ) hx (Or.inl (Or.inr ⟨hn, hn'⟩))
        · exact disjoint_left.1 (h t.succ) hx (Or.inr hn))
      (fun t => disjoint_union_right.2 ⟨hs t.succ, hd (Fin.succ_ne_zero t)⟩) (Q := Q) (e := e) he
      (by rw [hlow, hsplit, ← hP.a_eq])
      (by rw [hupp, hsplit, ← hP.b_eq])
      (by
        rw [hQw, Fin.range_cons, hP.p_eq]
        congr 1
        ext x
        simp only [mem_union, mem_range, Fin.exists_fin_succ, mem_insert_iff]
        tauto) hz
    exact ⟨R, .head ⟨P, φ 0, hP, hs 0, rfl⟩ hR, hRQ⟩

/-- The members of an injective family outside a subfamily, numbered. -/
theorem exists_injective_range_comp_eq {X : Type*} {n m : ℕ} {c : Fin n → X} (hc : Injective c)
    {b : Fin m → X} (hb : Injective b) {L : Set X} (hL : Disjoint L (range b))
    (h : range c = L ∪ range b) :
    m ≤ n ∧ ∃ σ : Fin (n - m) → Fin n, Injective σ ∧ range (c ∘ σ) = L := by
  have hfin : L.Finite := (finite_range c).subset (h ▸ subset_union_left)
  have hn : L.ncard + m = n := by
    have := congrArg ncard h
    rw [ncard_union_eq hL hfin, ncard_range_of_injective hc, ncard_range_of_injective hb,
      Nat.card_fin, Nat.card_fin] at this
    exact this.symm
  have := hfin.to_subtype
  let e : L ≃ Fin (n - m) := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; omega)
  choose σ hσ using fun x : L => h.ge (Or.inl x.2)
  have hσe : ∀ j, c (σ (e.symm j)) = e.symm j := fun j => hσ _
  refine ⟨by omega, σ ∘ e.symm, fun i j hij => e.symm.injective (Subtype.ext ?_), ?_⟩
  · rw [← hσe, ← hσe]
    exact congrArg c hij
  · refine subset_antisymm ?_ fun x hx => ⟨e ⟨x, hx⟩, by simp [hσ]⟩
    rintro _ ⟨j, rfl⟩
    rw [comp_apply, comp_apply, hσe]
    exact (e.symm j).2

/-- Disjoint circles are distinct. -/
theorem injective_range_of_disjoint {S ι : Type*} {γ : ι → Circle → S}
    (h : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) : Injective (range ∘ γ) :=
  fun i j hij => by_contra fun hne => by
    have : Disjoint (range (γ i)) (range (γ j)) := h hne
    rw [show range (γ i) = range (γ j) from hij, disjoint_self] at this
    exact (range_nonempty _).ne_empty this

/-- **Erasing the round circles of rings.**  Let two circles and two basepoints of a diagram be
round in each of finitely many rings.  Without these circles and one of the two basepoints of each
ring it is again a diagram, and it comes from it by round pairs, up to the numbering. -/
theorem exists_erase_rings {Q : PointedDiagram} {Z : Set Q.Surface} {m : ℕ}
    {φ : Fin m → ℂ → Q.Surface} (hφ : ∀ t, IsRing (φ t)) (hd : Pairwise fun t t' =>
      Disjoint (φ t '' (closedBall 0 2 \ {0})) (φ t' '' (closedBall 0 2 \ {0})))
    {L U : Set (Set Q.Surface)} {W : Set Q.Surface} (hL : L.Nonempty)
    (hlow : range (range ∘ Q.lower) = L ∪ range fun t => range (discCircle (φ t) (-(1 / 2))))
    (hupp : range (range ∘ Q.upper) = U ∪ range fun t => range (discCircle (φ t) (1 / 2)))
    (hw : range Q.w = W ∪ range fun t => φ t 1) (hW : ∀ t, φ t (-1) ∈ W)
    (hfree : ∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) (⋃₀ L ∪ ⋃₀ U ∪ (W \ {φ t (-1)}) ∪ Z))
    (hz : ∀ i, ∃ x ∈ Z, x ∈ connectedComponentIn (⋃ j, range (Q.upper j))ᶜ (Q.w i)) :
    ∃ (E : PointedDiagram) (e : Q.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface)
      (R : (D : PointedDiagram) × Set D.Surface × Set D.Surface), IsOrientationPreservingOn e univ ∧
      range (range ∘ E.lower) = image e '' L ∧ range (range ∘ E.upper) = image e '' U ∧
      range E.w = e '' W ∧ Relation.ReflTransGen IsRoundStep ⟨E, e '' Z, ∅⟩ R ∧
      PointedDiagram.AreDiffeomorphic R.1 R.2.1 Q Z := by
  have ha : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
  have hb : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have h1 : ∀ t, φ t 1 ∈ φ t '' (closedBall 0 2 \ {0}) := fun t => mem_image_of_mem _ (by simp)
  have hdis : ∀ c : ℂ, ‖c‖ = 1 / 2 → ∀ V : Set (Set Q.Surface),
      (∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) (⋃₀ V)) →
      Injective (range ∘ fun t => discCircle (φ t) c) ∧
        Disjoint V (range fun t => range (discCircle (φ t) c)) := fun c hc V hV => by
    refine ⟨injective_range_of_disjoint fun t t' ht => (hd ht).mono
      (range_discCircle_subset _ hc) (range_discCircle_subset _ hc), disjoint_left.2 ?_⟩
    rintro _ hs ⟨t, rfl⟩
    exact disjoint_left.1 (hV t) (range_discCircle_subset _ hc (mem_range_self 1))
      ⟨_, hs, mem_range_self 1⟩
  have hLd := hdis _ ha L fun t => (hfree t).mono_right fun x hx => Or.inl (Or.inl (Or.inl hx))
  have hUd := hdis _ hb U fun t => (hfree t).mono_right fun x hx => Or.inl (Or.inl (Or.inr hx))
  obtain ⟨hml, σ, hσ, hσL⟩ := exists_injective_range_comp_eq
    (injective_range_of_disjoint Q.lower_disjoint) hLd.1 hLd.2 hlow
  obtain ⟨-, τ, hτ, hτU⟩ := exists_injective_range_comp_eq
    (injective_range_of_disjoint Q.upper_disjoint) hUd.1 hUd.2 hupp
  obtain ⟨hmk, ρ, hρ, hρW⟩ := exists_injective_range_comp_eq Q.w_injective
    (b := fun t => φ t 1) (fun t t' ht => by_contra fun hne =>
      disjoint_left.1 (hd hne) (h1 t) ((show φ t 1 = φ t' 1 from ht) ▸ h1 t')) (disjoint_left.2 (by
        rintro _ hx ⟨t, rfl⟩
        refine disjoint_left.1 (hfree t) (h1 t) (Or.inl (Or.inr ⟨hx, fun he => ?_⟩))
        have := (hφ t).injOn (by simp) (by simp) (mem_singleton_iff.1 he)
        norm_num at this)) hw
  have hcomp : ∀ (c : ℂ) {n : ℕ} (γ : Fin n → Circle → Q.Surface) (V : Set (Set Q.Surface))
      (υ : Fin (n - m) → Fin n), (c = 1 / 2 ∨ c = -(1 / 2)) →
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) → range ((range ∘ γ) ∘ υ) = V →
      (∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) (⋃₀ V)) →
      range (range ∘ γ) = V ∪ (range fun t => range (discCircle (φ t) c)) →
      (∀ q ∉ ⋃ i, range (γ i), ∃! m, Q.w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ q) →
      ∀ q ∉ ⋃ i, range ((γ ∘ υ) i), ∃! j,
        (Q.w ∘ ρ) j ∈ connectedComponentIn (⋃ i, range ((γ ∘ υ) i))ᶜ q := by
    intro c n γ V υ hc hγ hυ hV hr h
    have hA : ⋃ i, range ((γ ∘ υ) i) = ⋃₀ V := by
      rw [← sUnion_range]
      exact congrArg sUnion hυ
    have hB : ⋃ i, range (γ i) = Homeomorph.refl Q.Surface ''
        (⋃₀ V ∪ ⋃ t, range (discCircle (φ t) c)) := by
      rw [← sUnion_range, show (range fun i => range (γ i)) = _ from hr, sUnion_union, sUnion_range]
      exact (image_id _).symm
    have := existsUnique_mem_component_of_rings hφ hd (hA ▸ isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hγ (υ i)).isEmbedding.continuous).isClosed) hV hW
      (fun t => (hfree t).mono_right fun x hx => Or.inl (Or.inr hx)) hc
      (existsUnique_mem_component_of_image (Homeomorph.refl Q.Surface) hB
        (hw.trans (image_id _).symm) h) ∅
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, Finset.coe_empty,
      image_empty] at this
    rw [hA]
    exact fun q hq => existsUnique_index (Q.w_injective.comp hρ) (hρW.symm ▸ this q hq)
  have hdm : 0 < Q.d - m := by
    obtain ⟨x, hx⟩ := hL
    obtain ⟨j, -⟩ := hσL.ge hx
    exact j.pos
  let E : PointedDiagram :=
    { genus := Q.genus
      k := Q.k - m
      d := Q.d - m
      d_add_one := by have := Q.d_add_one; omega
      d_pos := hdm
      Surface := Q.Surface
      isOfType := Q.isOfType
      lower := Q.lower ∘ σ
      upper := Q.upper ∘ τ
      w := Q.w ∘ ρ
      lower_isSmoothEmbedding := fun i => Q.lower_isSmoothEmbedding (σ i)
      upper_isSmoothEmbedding := fun i => Q.upper_isSmoothEmbedding (τ i)
      lower_disjoint := fun i j hij => Q.lower_disjoint (hσ.ne hij)
      upper_disjoint := fun i j hij => Q.upper_disjoint (hτ.ne hij)
      transverse := fun i j => Q.transverse (σ i) (τ j)
      w_injective := Q.w_injective.comp hρ
      w_notMem := fun n hn => Q.w_notMem (ρ n) (hn.imp
        (fun h => iUnion_subset (fun i => subset_iUnion (fun i => range (Q.lower i)) (σ i)) h)
        fun h => iUnion_subset (fun i => subset_iUnion (fun i => range (Q.upper i)) (τ i)) h)
      lower_component := hcomp (-(1 / 2)) Q.lower L σ (Or.inr rfl) Q.lower_isSmoothEmbedding hσL
        (fun t => (hfree t).mono_right fun x hx => Or.inl (Or.inl (Or.inl hx))) hlow
        Q.lower_component
      upper_component := hcomp (1 / 2) Q.upper U τ (Or.inl rfl) Q.upper_isSmoothEmbedding hτU
        (fun t => (hfree t).mono_right fun x hx => Or.inl (Or.inl (Or.inr hx))) hupp
        Q.upper_component }
  have hE : ∀ t, Disjoint (φ t '' (closedBall 0 2 \ {0})) ((⋃ i, range (E.lower i)) ∪
      (⋃ i, range (E.upper i)) ∪ (range E.w \ {φ t (-1)}) ∪ Z) := fun t => by
    have h2 : (range fun i => range (E.lower i)) = L := hσL
    have h3 : (range fun i => range (E.upper i)) = U := hτU
    have h4 : range E.w = W := hρW
    rw [← sUnion_range, ← sUnion_range, h2, h3, h4]
    exact hfree t
  have he : IsOrientationPreservingOn (Diffeomorph.refl 𝓘(ℝ, ℂ) Q.Surface ∞) univ := fun x _ => by
    rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) Q.Surface ∞) = id from rfl, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  have hid : ∀ {V : Set Q.Surface}, Diffeomorph.refl 𝓘(ℝ, ℂ) Q.Surface ∞ '' V = V := image_id _
  obtain ⟨R, hR, hRQ⟩ := exists_roundSteps (D := E) (z := Z) (s := ∅) (φ := φ) hφ hd
    (fun t => hρW.ge (hW t)) hE (fun t => disjoint_empty _) (Q := Q)
    (e := Diffeomorph.refl 𝓘(ℝ, ℂ) Q.Surface ∞) he
    (by rw [hlow, ← hσL]; rfl) (by rw [hupp, ← hτU]; rfl) (by rw [hw, ← hρW]; exact hid.symm) hz
  rw [hid] at hRQ
  have himg : ∀ V : Set (Set Q.Surface),
      image (Diffeomorph.refl 𝓘(ℝ, ℂ) Q.Surface ∞) '' V = V := fun V =>
    (image_congr fun _ _ => hid).trans (image_id V)
  exact ⟨E, Diffeomorph.refl 𝓘(ℝ, ℂ) Q.Surface ∞, R, he, hσL.trans (himg L).symm,
    hτU.trans (himg U).symm, hρW.trans hid.symm, (hid (V := Z)).symm ▸ hR, hRQ⟩

end ComparisonTheorems.HatHomology
