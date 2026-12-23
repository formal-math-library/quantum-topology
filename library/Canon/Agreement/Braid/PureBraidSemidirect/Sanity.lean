import Canon.Agreement.Braid.ArtinPresentation
import Canon.Agreement.Braid.PureBraidSemidirect
import Canon.Braid.ErasingStrand
import Canon.Braid.Pure
import Canon.Lemmas.ConfigurationSpace.StrandSplitting
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests of split extensions with free kernel and of combed products

The pure braid groups are examples, as combing says; a section with the free
kernel determines the semidirect product; wrong rank, wrong section and a subgroup family with
repeated or missing factors are not examples.
-/

namespace RefAgreement.Braid.PureBraidSemidirectSanity

open Function

open _root_.Braid.ConfigPureBraidGroup

/-- Combing in the library is this split extension for each erased strand. -/
theorem isFreeSplitExtension_eraseStrand (m : ℕ) :
    IsFreeSplitExtension m (eraseStrand m) (adjoinStrand m) (fibreHom m) :=
  ⟨MonoidHom.ext (eraseStrand_adjoinStrand m),
    fun x => ⟨adjoinStrand m x, eraseStrand_adjoinStrand m x⟩, fibreHom_injective m,
    ker_eraseStrand m, nonempty_freeGroup_mulEquiv_ker m, exists_semidirect m⟩

/-- Combing in the library gives the unique descending product. -/
theorem isUniqueDescendingProduct_strandSubgroup (n : ℕ) :
    IsUniqueDescendingProduct (strandSubgroup n) :=
  existsUnique_strand_factors n

/-- Unfolded, the three properties give the library's combing proposition word for word. -/
theorem combing_iff :
    ((∀ n, 1 ≤ n →
      (∃ Φ : _root_.Braid.BraidGroup n ≃* _root_.Braid.ConfigBraidGroup n,
        IsHalfTwistIso Φ ∧ Injective (toBraid n) ∧
          (toBraid n).range = (_root_.Braid.PureBraidGroup n).map Φ.toMonoidHom) ∧
        Group.IsIteratedFreeSemidirect n (_root_.Braid.ConfigPureBraidGroup n) ∧
          IsUniqueDescendingProduct (strandSubgroup n)) ∧
      Subsingleton (_root_.Braid.ConfigPureBraidGroup 1) ∧
        ∀ m, 1 ≤ m → IsFreeSplitExtension m (eraseStrand m) (adjoinStrand m) (fibreHom m)) ↔
      (∀ n, 1 ≤ n →
        (∃ Φ : _root_.Braid.BraidGroup n ≃* _root_.Braid.ConfigBraidGroup n,
          (∀ j : Fin (n - 1), Φ (_root_.Braid.BraidGroup.σ j) = _root_.Braid.halfTwistClass j) ∧
            Injective (toBraid n) ∧
              (toBraid n).range = (_root_.Braid.PureBraidGroup n).map Φ.toMonoidHom) ∧
          Group.IsIteratedFreeSemidirect n (_root_.Braid.ConfigPureBraidGroup n) ∧
            ∀ x : _root_.Braid.ConfigPureBraidGroup n,
              ∃! b : Fin n → _root_.Braid.ConfigPureBraidGroup n,
              (∀ k, b k ∈ strandSubgroup n k) ∧ ((List.ofFn b).reverse).prod = x) ∧
        Subsingleton (_root_.Braid.ConfigPureBraidGroup 1) ∧
          ∀ m, 1 ≤ m →
            (eraseStrand m).comp (adjoinStrand m) = MonoidHom.id _ ∧
              Surjective (eraseStrand m) ∧ Injective (fibreHom m) ∧
                (eraseStrand m).ker = (fibreHom m).range ∧
                  Nonempty (FreeGroup (Fin m) ≃* (eraseStrand m).ker) ∧
                    ∃ (φ : _root_.Braid.ConfigPureBraidGroup m →* MulAut (FreeGroup (Fin m)))
                      (ψ : FreeGroup (Fin m) →* _root_.Braid.ConfigPureBraidGroup (m + 1)),
                      Injective ψ ∧ ψ.range = (eraseStrand m).ker ∧
                        (∀ y x, ψ (φ y x) = adjoinStrand m y * ψ x * (adjoinStrand m y)⁻¹) ∧
                          ∃ e : FreeGroup (Fin m) ⋊[φ] _root_.Braid.ConfigPureBraidGroup m ≃*
                              _root_.Braid.ConfigPureBraidGroup (m + 1),
                            ∀ x y, e ⟨x, y⟩ = ψ x * adjoinStrand m y :=
  Iff.rfl

variable {G Q K : Type*} [Group G] [Group Q] [Group K] {m : ℕ} {p : G →* Q} {s : Q →* G}
  {i : K →* G}

/-- A section and an injection onto a free kernel determine the whole decomposition. -/
theorem isFreeSplitExtension_of_exact (hs : p.comp s = MonoidHom.id Q) (hi : Injective i)
    (hker : p.ker = i.range) (hfree : Nonempty (FreeGroup (Fin m) ≃* p.ker)) :
    IsFreeSplitExtension m p s i := by
  have hps : ∀ y, p (s y) = y := DFunLike.congr_fun hs
  refine ⟨hs, fun y => ⟨s y, hps y⟩, hi, hker, hfree, ?_⟩
  obtain ⟨f⟩ := hfree
  let ψ : FreeGroup (Fin m) →* G := p.ker.subtype.comp f.toMonoidHom
  have hψ : ∀ x, p (ψ x) = 1 := fun x => (f x).2
  let φ : Q →* MulAut (FreeGroup (Fin m)) :=
    (MulAut.congr f.symm).toMonoidHom.comp ((MulAut.conjNormal (H := p.ker)).comp s)
  have hφ : ∀ y x, ψ (φ y x) = s y * ψ x * (s y)⁻¹ := fun y x => by
    show ((f (f.symm (MulAut.conjNormal (H := p.ker) (s y) (f x))) : p.ker) : G) = _
    rw [f.apply_symm_apply]
    rfl
  refine ⟨φ, ψ, Subtype.val_injective.comp f.injective, ?_, hφ, ?_⟩
  · ext g
    exact ⟨fun ⟨x, hx⟩ => hx ▸ hψ x, fun hg => ⟨f.symm ⟨g, hg⟩,
      congrArg Subtype.val (f.apply_symm_apply ⟨g, hg⟩)⟩⟩
  let F : FreeGroup (Fin m) ⋊[φ] Q →* G :=
    SemidirectProduct.lift ψ s fun y => MonoidHom.ext fun x => hφ y x
  have hF : ∀ z, F z = ψ z.left * s z.right := fun _ => rfl
  refine ⟨MulEquiv.ofBijective F ⟨fun a b hab => ?_, fun g => ?_⟩, fun x y => hF ⟨x, y⟩⟩
  · have hr : a.right = b.right := by
      simpa [hF, hψ, hps] using congrArg p hab
    rw [hF, hF, hr, mul_left_inj] at hab
    exact SemidirectProduct.ext (f.injective (Subtype.ext hab)) hr
  · have hg : g * (s (p g))⁻¹ ∈ p.ker := by simp [hps]
    refine ⟨⟨f.symm ⟨_, hg⟩, p g⟩, ?_⟩
    rw [hF]
    show (f (f.symm ⟨_, hg⟩) : G) * s (p g) = g
    simp

/-- The trivial extension, with kernel free of rank `0`. -/
theorem isFreeSplitExtension_id {Q : Type} [Group Q] :
    IsFreeSplitExtension 0 (MonoidHom.id Q) (MonoidHom.id Q) (1 : PUnit.{1} →* Q) := by
  refine isFreeSplitExtension_of_exact rfl (fun _ _ _ => rfl) ?_ ?_
  · ext g; simp
  · let : Unique (MonoidHom.id Q).ker :=
      { default := 1, uniq := fun a => Subtype.ext (MonoidHom.mem_ker.1 a.2) }
    exact ⟨MulEquiv.ofUnique⟩

/-- A non-trivial product with the free group on one letter. -/
theorem isFreeSplitExtension_prod {Q : Type} [Group Q] :
    IsFreeSplitExtension 1 (MonoidHom.snd (FreeGroup (Fin 1)) Q)
      (MonoidHom.inr (FreeGroup (Fin 1)) Q) (MonoidHom.inl (FreeGroup (Fin 1)) Q) := by
  refine isFreeSplitExtension_of_exact rfl (fun a b h => congrArg Prod.fst h) ?_ ?_
  · ext ⟨a, b⟩; simp [Subgroup.mem_prod, MonoidHom.mem_range, eq_comm]
  · exact ⟨{ toFun := fun a => ⟨(a, 1), rfl⟩
             invFun := fun z => z.1.1
             left_inv := fun _ => rfl
             right_inv := fun z => Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.1 z.2).symm)
             map_mul' := fun a b => Subtype.ext (by simp) }⟩

/-- The rank matters: the identity has no kernel free of rank `1`. -/
theorem not_isFreeSplitExtension_id_one {Q : Type} [Group Q] :
    ¬ IsFreeSplitExtension 1 (MonoidHom.id Q) (MonoidHom.id Q) (1 : PUnit.{1} →* Q) := by
  rintro ⟨-, -, -, -, ⟨f⟩, -⟩
  exact FreeGroup.of_ne_one (0 : Fin 1) (f.injective (Subtype.ext
    ((MonoidHom.mem_ker.1 (f (FreeGroup.of 0)).2).trans
      (MonoidHom.mem_ker.1 (f 1).2).symm)))

/-- The section matters: the trivial homomorphism is no section unless `Q` is trivial. -/
theorem not_isFreeSplitExtension_one_section {Q : Type} [Group Q] [Nontrivial Q] :
    ¬ IsFreeSplitExtension 0 (MonoidHom.id Q) (1 : Q →* Q) (1 : PUnit.{1} →* Q) := fun h => by
  obtain ⟨y, hy⟩ := exists_ne (1 : Q)
  exact hy (DFunLike.congr_fun h.1 y).symm

/-- The first map must be injective. -/
theorem not_isFreeSplitExtension_not_injective {Q K : Type} [Group Q] [Group K] [Nontrivial K] :
    ¬ IsFreeSplitExtension 0 (MonoidHom.id Q) (MonoidHom.id Q) (1 : K →* Q) := fun h => by
  obtain ⟨a, ha⟩ := exists_ne (1 : K)
  exact ha (h.2.2.1 rfl)

/-- The first map must not leave the kernel. -/
theorem not_isFreeSplitExtension_large_range {Q : Type} [Group Q] [Nontrivial Q] :
    ¬ IsFreeSplitExtension 0 (MonoidHom.id Q) (MonoidHom.id Q) (MonoidHom.id Q) := fun h => by
  obtain ⟨y, hy⟩ := exists_ne (1 : Q)
  have h4 : y ∈ (MonoidHom.id Q).ker := h.2.2.2.1 ▸ ⟨y, rfl⟩
  exact hy (MonoidHom.mem_ker.1 h4)

/-- The rank is exact: a kernel free of rank one is not free of rank zero. -/
theorem not_isFreeSplitExtension_small_rank {Q : Type} [Group Q] :
    ¬ IsFreeSplitExtension 0 (MonoidHom.snd (FreeGroup (Fin 1)) Q)
      (MonoidHom.inr (FreeGroup (Fin 1)) Q) (MonoidHom.inl (FreeGroup (Fin 1)) Q) := by
  rintro ⟨-, -, -, -, ⟨f⟩, -⟩
  have hs : Subsingleton (MonoidHom.snd (FreeGroup (Fin 1)) Q).ker := f.symm.toEquiv.subsingleton
  exact FreeGroup.of_ne_one (0 : Fin 1) (congrArg (fun z => z.1.1)
    (hs.elim ⟨(FreeGroup.of 0, 1), rfl⟩ 1))

/-- The first map must reach the whole kernel. -/
theorem not_isFreeSplitExtension_small_range {Q : Type} [Group Q] :
    ¬ IsFreeSplitExtension 1 (MonoidHom.snd (FreeGroup (Fin 1)) Q)
      (MonoidHom.inr (FreeGroup (Fin 1)) Q) (1 : PUnit.{1} →* FreeGroup (Fin 1) × Q) := fun h => by
  have h4 : ((FreeGroup.of 0, 1) : FreeGroup (Fin 1) × Q) ∈
      (1 : PUnit.{1} →* FreeGroup (Fin 1) × Q).range := h.2.2.2.1 ▸ MonoidHom.mem_ker.2 rfl
  obtain ⟨_, h5⟩ := h4
  exact FreeGroup.of_ne_one (0 : Fin 1) (congrArg Prod.fst h5).symm

/-- The section must be undone exactly: the identity splits an inner automorphism only up to that
automorphism. -/
theorem not_isFreeSplitExtension_inner :
    ¬ IsFreeSplitExtension 0 (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom
      (MonoidHom.id (Equiv.Perm (Fin 3))) (1 : PUnit.{1} →* Equiv.Perm (Fin 3)) := fun h =>
  absurd (DFunLike.congr_fun h.1 (Equiv.swap 0 2)) (by decide)

/-- The image of the first map must be the kernel itself, not another copy of it. -/
theorem not_isFreeSplitExtension_other_copy :
    ¬ IsFreeSplitExtension 1 (MonoidHom.snd (FreeGroup (Fin 1)) (FreeGroup (Fin 1)))
      (MonoidHom.inr (FreeGroup (Fin 1)) (FreeGroup (Fin 1)))
      (MonoidHom.inr (FreeGroup (Fin 1)) (FreeGroup (Fin 1))) := fun h => by
  have h4 : ((1, FreeGroup.of 0) : FreeGroup (Fin 1) × FreeGroup (Fin 1)) ∈
      (MonoidHom.snd (FreeGroup (Fin 1)) (FreeGroup (Fin 1))).ker := h.2.2.2.1 ▸ ⟨_, rfl⟩
  exact FreeGroup.of_ne_one (0 : Fin 1) (MonoidHom.mem_ker.1 h4)

/-- In a split extension every element is a kernel element times one of the section, in one way
only; the kernel factor stands left, as the later strand does in a combed braid. -/
theorem isUniqueDescendingProduct_of_split (h : IsFreeSplitExtension m p s i) :
    IsUniqueDescendingProduct ![s.range, p.ker] := by
  obtain ⟨hs, -, -, -, -, -⟩ := h
  have hps : ∀ y, p (s y) = y := DFunLike.congr_fun hs
  intro x
  refine ⟨![s (p x), x * (s (p x))⁻¹], ⟨fun k => ?_, by simp⟩, ?_⟩
  · fin_cases k <;> simp [hps]
  · rintro b ⟨hb, hx⟩
    have h1 : p (b 1) = 1 := hb 1
    obtain ⟨y, hy⟩ : b 0 ∈ s.range := hb 0
    have hx' : b 1 * s y = x := by simpa [← hy] using hx
    have hy' : y = p x := by simp [← hx', h1, hps]
    funext k
    fin_cases k <;> simp [← hy, ← hx', hps, h1]

/-- Repeating the whole group as a factor gives many products. -/
theorem not_isUniqueDescendingProduct_top {G : Type} [Group G] [Nontrivial G] :
    ¬ IsUniqueDescendingProduct (fun _ : Fin 2 => (⊤ : Subgroup G)) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨b, -, hu⟩ := h 1
  have h1 := hu ![g, g⁻¹] ⟨fun _ => trivial, by simp⟩
  have h2 := hu ![1, 1] ⟨fun _ => trivial, by simp⟩
  exact hg (congrFun (h1.trans h2.symm) 0)

/-- Trivial factors miss an element. -/
theorem not_isUniqueDescendingProduct_bot {G : Type} [Group G] [Nontrivial G] :
    ¬ IsUniqueDescendingProduct (fun _ : Fin 1 => (⊥ : Subgroup G)) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨b, ⟨hb, hx⟩, -⟩ := h g
  have h0 : b 0 = 1 := Subgroup.mem_bot.1 (hb 0)
  simp [h0] at hx
  exact hg hx.symm

/-- Three factors of order two give each permutation of three points, and some of them twice. -/
theorem not_isUniqueDescendingProduct_swaps :
    ¬ IsUniqueDescendingProduct
      (fun k : Fin 3 => MulAction.stabilizer (Equiv.Perm (Fin 3)) k.rev) := fun h => by
  obtain ⟨b, -, hu⟩ := h (Equiv.swap 1 2 * Equiv.swap 0 2)
  have h1 := hu ![1, Equiv.swap 0 2, Equiv.swap 1 2]
    ⟨fun k => by fin_cases k <;> simp [MulAction.mem_stabilizer_iff] <;> decide, by simp⟩
  have h2 := hu ![Equiv.swap 0 1, Equiv.swap 0 2, 1]
    ⟨fun k => by fin_cases k <;> simp [MulAction.mem_stabilizer_iff] <;> decide, by simp; decide⟩
  exact absurd (congrFun (h1.trans h2.symm) 0) (by decide)

/-- Ambiguity among the trailing factors is ambiguity. -/
theorem not_isUniqueDescendingProduct_trailing {G : Type} [Group G] [Nontrivial G] :
    ¬ IsUniqueDescendingProduct (![⊤, ⊤, ⊥] : Fin 3 → Subgroup G) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨b, -, hu⟩ := h 1
  have h1 := hu ![g, g⁻¹, 1] ⟨fun k => by fin_cases k <;> simp, by simp⟩
  have h2 := hu ![1, 1, 1] ⟨fun k => by fin_cases k <;> simp, by simp⟩
  exact hg (congrFun (h1.trans h2.symm) 0)

/-- Ambiguity among the leading factors is ambiguity. -/
theorem not_isUniqueDescendingProduct_leading {G : Type} [Group G] [Nontrivial G] :
    ¬ IsUniqueDescendingProduct (![⊥, ⊤, ⊤] : Fin 3 → Subgroup G) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨b, -, hu⟩ := h 1
  have h1 := hu ![1, g, g⁻¹] ⟨fun k => by fin_cases k <;> simp, by simp⟩
  have h2 := hu ![1, 1, 1] ⟨fun k => by fin_cases k <;> simp, by simp⟩
  exact hg (congrFun (h1.trans h2.symm) 1)

/-- The order of three factors counts: the permutations fixing the last of four points, then two
groups of order two moving it, give each permutation once. -/
theorem isUniqueDescendingProduct_perm_four :
    IsUniqueDescendingProduct
      (![MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4),
        MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) ⊓
          MulAction.stabilizer (Equiv.Perm (Fin 4)) (2 : Fin 4),
        Subgroup.zpowers (Equiv.swap 0 1 * Equiv.swap 2 3)] :
          Fin 3 → Subgroup (Equiv.Perm (Fin 4))) := by
  intro x
  let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hc : ∀ g ∈ Subgroup.zpowers c, g = 1 ∨ g = c := by
    intro g hg
    rw [Subgroup.zpowers_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem y hy => exact Or.inr hy
    | one => exact Or.inl rfl
    | mul y z _ _ hy hz => rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
    | inv y _ hy => rcases hy with rfl | rfl <;> decide
  have ha : ∀ g : Equiv.Perm (Fin 4), g 0 = 0 → g 2 = 2 → g = 1 ∨ g = Equiv.swap 1 3 := by
    decide
  have hex : ∀ x : Equiv.Perm (Fin 4), ∃ u ∈ [1, c], ∃ v ∈ [1, Equiv.swap (1 : Fin 4) 3],
      ((u * v)⁻¹ * x) 3 = 3 := by decide
  have huniq : ∀ u ∈ [1, c], ∀ v ∈ [1, Equiv.swap (1 : Fin 4) 3], ∀ u' ∈ [1, c],
      ∀ v' ∈ [1, Equiv.swap (1 : Fin 4) 3], (u * v) (3 : Fin 4) = (u' * v') 3 →
        u = u' ∧ v = v' := by
    decide
  obtain ⟨u, hu, v, hv, hw⟩ := hex x
  refine ⟨![(u * v)⁻¹ * x, v, u], ⟨fun k => ?_, by simp [mul_assoc]⟩, ?_⟩
  · fin_cases k
    · simpa [MulAction.mem_stabilizer_iff] using hw
    · rcases List.mem_pair.1 hv with rfl | rfl
      · simp
      · simp [MulAction.mem_stabilizer_iff]; decide
    · rcases List.mem_pair.1 hu with rfl | rfl <;> simp [c]
  · rintro b ⟨hb, hx⟩
    have hb0 : b 0 3 = 3 := hb 0
    have hb1 : b 1 = 1 ∨ b 1 = Equiv.swap 1 3 := ha _ (hb 1).1 (hb 1).2
    have hb2 : b 2 = 1 ∨ b 2 = c := hc _ (hb 2)
    have hx' : b 2 * b 1 * b 0 = x := by simpa [mul_assoc] using hx
    have he : (b 2 * b 1) 3 = (u * v) 3 := by
      have h3 : ((b 2 * b 1) * b 0) 3 = ((u * v) * ((u * v)⁻¹ * x)) 3 := by
        rw [hx', mul_inv_cancel_left]
      simp only [Equiv.Perm.mul_apply] at hw h3 ⊢
      rwa [hb0, hw] at h3
    obtain ⟨rfl, rfl⟩ := huniq (b 2) (by simpa using hb2) (b 1) (by simpa using hb1) u hu v hv he
    funext k
    fin_cases k <;> simp [← hx', mul_assoc]

end RefAgreement.Braid.PureBraidSemidirectSanity
