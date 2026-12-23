import Canon.Bridge.Proofs.CraneYetter.Moves.Oriented
import Canon.Bridge.Proofs.Stellar.ChainsStar
import Canon.Bridge.Proofs.Stellar.TopChain

/-!
# Signed 4-simplices as top cycles

A sign on each 4-simplex gives a chain on all orderings of the 4-simplices: the sign of the
simplex times that of the ordering. Its tuples of value one are the oriented tuples, a cycle has
coherent signs, and starring an edge takes the chain of signs to the chain of the starred signs.

## Main definitions and results

* `Canon.Pachner.IsSignChain`, `Canon.Pachner.positiveTuples`: chains of signs and their tuples.
* `Canon.Pachner.IsSignChain.isCoherent`: the signs of a cycle are coherent.
* `Canon.Pachner.exists_isSignChain`: a cycle of value `±1` on the 4-simplices has signs.
* `Canon.Pachner.IsSignChain.starChain`: starring an edge.
* `Canon.Pachner.positiveTuples_push`: renaming the vertices.
-/

namespace Canon.Pachner

open Function Stellar CraneYetter.Bridge

variable {V : Type*}

/-- The tuples on which a chain has the value one. -/
noncomputable def positiveTuples {n : ℕ} (c : (Fin n → V) →₀ ℤ) : Finset (Fin n → V) :=
  c.support.filter fun t => c t = 1

/-- The positive tuples. -/
theorem mem_positiveTuples {n : ℕ} {c : (Fin n → V) →₀ ℤ} {t : Fin n → V} :
    t ∈ positiveTuples c ↔ c t = 1 := by
  simp only [positiveTuples, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
  intro h
  rw [h]
  exact one_ne_zero

/-- Renaming the vertices of the tuples of a chain takes its positive tuples to those of the
renamed chain. -/
theorem positiveTuples_push [DecidableEq V] {W : Type*} [DecidableEq W] {m : ℕ}
    {A : Set (Finset V)} {c : (Fin (m + 1) → V) →₀ ℤ} (hc : IsCycle A c) {e : V → W}
    (he : Set.InjOn e (Stellar.verts A)) :
    positiveTuples (Stellar.push e c) = (positiveTuples c).image (e ∘ ·) := by
  have hi : Set.InjOn (fun t : Fin (m + 1) → V => e ∘ t) c.support := fun s hs s' hs' h =>
    funext fun a => he ⟨_, hc.image_mem s hs, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
      ⟨_, hc.image_mem s' hs', Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ (congrFun h a)
  have hval : ∀ s ∈ c.support, Stellar.push e c (e ∘ s) = c s := fun s hs =>
    Finsupp.mapDomain_apply' _ c subset_rfl hi hs
  ext t
  rw [mem_positiveTuples, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_push
      (Finsupp.mem_support_iff.2 (h ▸ one_ne_zero : Stellar.push e c t ≠ 0))
    exact ⟨s, mem_positiveTuples.2 (by rw [← hval s hs, h]), rfl⟩
  · rintro ⟨s, hs, rfl⟩
    rw [hval s (Finsupp.mem_support_iff.2 (mem_positiveTuples.1 hs ▸ one_ne_zero)),
      mem_positiveTuples.1 hs]

variable [LinearOrder V] {F : Finset (Finset V)} {σ : Finset V → ℤˣ}
  {c : (Fin 5 → V) →₀ ℤ}

/-- The chain `c` has the signs `σ` on the 4-simplices `F`: its value at an ordering of a simplex
is the sign of the simplex times that of the ordering, and it vanishes elsewhere. -/
def IsSignChain (F : Finset (Finset V)) (σ : Finset V → ℤˣ) (c : (Fin 5 → V) →₀ ℤ) : Prop :=
  ∀ t, (Injective t ∧ Finset.univ.image t ∈ F →
      c t = ((tupleSign t * σ (Finset.univ.image t) : ℤˣ) : ℤ)) ∧
    (¬ (Injective t ∧ Finset.univ.image t ∈ F) → c t = 0)

/-- The positive tuples of a chain of signs are the oriented tuples. -/
theorem IsSignChain.positiveTuples_eq (h : IsSignChain F σ c) :
    positiveTuples c = orientedTuples F σ := by
  ext t
  rw [mem_positiveTuples, mem_orientedTuples]
  by_cases ht : Injective t ∧ Finset.univ.image t ∈ F
  · rw [(h t).1 ht, Units.val_eq_one]
    simp only [ht.1, ht.2, true_and]
    exact (by decide : ∀ a b : ℤˣ, a * b = 1 ↔ a = b) _ _
  · rw [(h t).2 ht]
    exact ⟨fun e => absurd e zero_ne_one, fun e => absurd ⟨e.1, e.2.1⟩ ht⟩

/-- The signs of a cycle on a pseudo-manifold are coherent. -/
theorem IsSignChain.isCoherent {A : Set (Finset V)} (h : IsSignChain F σ c)
    (hF : IsPseudoFacets F) (hc : IsCycle A c) : IsCoherent F σ := by
  intro τ a b ha hb hab haF hbF
  have hτ : τ.card = 4 := by
    have := hF.card_eq _ haF
    rwa [Finset.card_insert_of_notMem ha, Nat.succ_inj] at this
  set r : Fin 4 → V := ⇑(τ.orderEmbOfFin hτ)
  have hr : Finset.univ.image r = τ := Finset.image_orderEmbOfFin_univ _ _
  have hri : Injective r := (τ.orderEmbOfFin hτ).injective
  have himg : ∀ x, Finset.univ.image (Fin.cons x r : Fin 5 → V) = insert x τ := fun x => by
    rw [← hr]
    ext y
    simp [Fin.exists_fin_succ, eq_comm]
  have hval : ∀ x, x ∉ τ → insert x τ ∈ F → c (Fin.cons x r) =
      ((faceSign σ (insert x τ) x * tupleSign r : ℤˣ) : ℤ) := fun x hx hxF => by
    have hxr : x ∉ Finset.univ.image r := by rwa [hr]
    rw [(h _).1 ⟨Fin.cons_injective_iff.2 ⟨fun hy => hxr (by simpa using hy), hri⟩,
        (himg x).symm ▸ hxF⟩, himg, tupleSign_cons hri hxr, hr, faceSign]
    exact congrArg Units.val ((by decide : ∀ p q r : ℤˣ, p * r * q = q * p * r) _ _ _)
  have htwo : ∀ x, c (Fin.cons x r) ≠ 0 → x = a ∨ x = b := by
    intro x hx
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hxi, hxF⟩ := not_not.1 fun hn => hx ((h _).2 hn)
    rw [himg] at hxF
    have hxτ : x ∉ τ := fun hm => by
      have := hF.card_eq _ hxF
      rw [Finset.insert_eq_of_mem hm, hτ] at this
      omega
    have hinj : ∀ {y z}, y ∉ τ → insert y τ = insert z τ → y = z := fun {y z} hy e =>
      (Finset.mem_insert.1 (e ▸ Finset.mem_insert_self y τ)).resolve_right hy
    have h3 : ({insert a τ, insert b τ, insert x τ} : Finset (Finset V)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, fun e => hab (hinj ha e),
        fun e => hne.1 (hinj hxτ e.symm), fun e => hne.2 (hinj hxτ e.symm), rfl⟩
    have hsub : ({insert a τ, insert b τ, insert x τ} : Finset (Finset V)) ⊆
        F.filter fun g => τ ⊆ g := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      refine Finset.mem_filter.2 ?_
      obtain rfl | rfl | rfl := hg
      exacts [⟨haF, Finset.subset_insert _ _⟩, ⟨hbF, Finset.subset_insert _ _⟩,
        ⟨hxF, Finset.subset_insert _ _⟩]
    have := Finset.card_le_card hsub
    rw [hF.tetrahedron τ hτ _ haF (Finset.subset_insert _ _)] at this
    omega
  have hsum := hc.finsum_update (Fin.cons a r) 0
  simp only [Fin.update_cons_zero] at hsum
  rw [finsum_eq_sum_of_support_subset _ (s := {a, b}) (fun x hx => by
    simpa using htwo x (by simpa using hx)), Finset.sum_pair hab, hval a ha haF,
    hval b hb hbF] at hsum
  exact (by decide : ∀ p q s : ℤˣ, ((p * s : ℤˣ) : ℤ) + ((q * s : ℤˣ) : ℤ) = 0 → p = -q)
    _ _ _ hsum

/-- A cycle of value `±1` at some ordering of every 4-simplex is the chain of some signs. -/
theorem exists_isSignChain (hF : ∀ f ∈ F, f.card = 5) (hc : IsCycle (complexOf F) c)
    (h : ∀ f ∈ F, ∃ t, Finset.univ.image t = f ∧ IsUnit (c t)) :
    ∃ σ, IsSignChain F σ c := by
  have key : ∀ f ∈ F, ∃ s : ℤˣ, ∀ t, Injective t → Finset.univ.image t = f →
      c t = ((tupleSign t * s : ℤˣ) : ℤ) := by
    intro f hf
    obtain ⟨t₀, ht₀, hu⟩ := h f hf
    have hi₀ := hc.injective_of_mem_support (Finsupp.mem_support_iff.2 hu.ne_zero)
    refine ⟨tupleSign t₀ * hu.unit, fun t ht himg => ?_⟩
    obtain ⟨e, rfl⟩ := exists_comp_eq (g := t₀) ht (himg.trans ht₀.symm)
    obtain ⟨x, hx⟩ : ∃ x : ℤˣ, hu.unit = x := ⟨_, rfl⟩
    rw [hc.apply_perm, tupleSign_comp hi₀, hx, ← show (x : ℤ) = c t₀ from hx ▸ hu.unit_spec,
      ← Units.val_mul]
    exact congrArg Units.val ((by decide : ∀ s t x : ℤˣ, s * x = s * t * (t * x)) _ _ _)
  choose! σ hσ using key
  refine ⟨σ, fun t => ⟨fun ht => hσ _ ht.2 t ht.1 rfl, fun ht => ?_⟩⟩
  by_contra hne
  have hs := Finsupp.mem_support_iff.2 hne
  have hi := hc.injective_of_mem_support hs
  refine ht ⟨hi, ?_⟩
  obtain he | ⟨f, hf, hsub⟩ := hc.image_mem t hs
  · exact absurd he (Finset.univ_nonempty.image t).ne_empty
  · rwa [Finset.eq_of_subset_of_card_le hsub (by
      rw [hF f hf, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin])]

/-- Exchanging one vertex of a tuple for another changes its sign by the positions of the two. -/
theorem tupleSign_swap {n : ℕ} {t : Fin n → V} (ht : Injective t) {m w : V}
    (hm : m ∉ Finset.univ.image t) (hw : w ∈ Finset.univ.image t) :
    tupleSign (Equiv.swap m w ∘ t) = (-1) ^ position
        (insert m ((Finset.univ.image t).erase w)) m *
      ((-1) ^ position (Finset.univ.image t) w * tupleSign t) := by
  cases n with
  | zero => simp at hw
  | succ n =>
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hw
  set e := Equiv.swap 0 i
  set r : Fin n → V := Fin.tail (t ∘ e)
  have hte : t ∘ e = Fin.cons w r := by
    rw [← Fin.cons_self_tail (t ∘ e)]
    simp [e, hi, r]
  have hri : Injective r := (ht.comp e.injective).comp (Fin.succ_injective _)
  have himg : Finset.univ.image t = insert w (Finset.univ.image r) := by
    rw [← image_comp_perm t e, hte]
    ext y
    simp [Fin.exists_fin_succ, eq_comm]
  have hwr : w ∉ Finset.univ.image r := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    exact Fin.succ_ne_zero j ((ht.comp e.injective) (by
      change (t ∘ e) j.succ = (t ∘ e) 0
      rw [hte, Fin.cons_succ, Fin.cons_zero, hj]))
  have hsr : (Equiv.swap m w ∘ t) ∘ e = Fin.cons m r := by
    rw [Function.comp_assoc, hte]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp only [comp_apply, Fin.cons_succ]
      refine Equiv.swap_apply_of_ne_of_ne (fun e' => hm ?_) fun e' => hwr ?_
      · rw [himg, ← e']
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · rw [← e']
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hmr : m ∉ Finset.univ.image r := fun hx => hm (himg ▸ Finset.mem_insert_of_mem hx)
  have h₁ := tupleSign_comp ht e
  have h₂ := tupleSign_comp ((Equiv.swap m w).injective.comp ht) e
  rw [hte, tupleSign_cons hri hwr] at h₁
  rw [hsr, tupleSign_cons hri hmr] at h₂
  rw [himg, Finset.erase_insert hwr]
  exact (by decide : ∀ s p q r t t' : ℤˣ, p * r = s * t → q * r = s * t' → t' = q * (p * t))
    _ _ _ _ _ _ h₁ h₂

/-- Starring an edge takes the chain of signs to the chain of the starred signs. -/
theorem IsSignChain.starChain {u v w : V} (h : IsSignChain F σ c) (huv : u ≠ v) (hwu : w ≠ u)
    (hwv : w ≠ v) (hw : ∀ f ∈ F, w ∉ f) :
    IsSignChain (starFacets F u v w) (starSign σ u v w) (Stellar.starChain u v w c) := by
  classical
  have hout : ∀ t, w ∈ Finset.univ.image t → c t = 0 := fun t ht =>
    (h t).2 fun hn => hw _ hn.2 ht
  have himgswap : ∀ (x : V) (t : Fin 5 → V) (y : V),
      y ∈ Finset.univ.image (Equiv.swap x w ∘ t) ↔ Equiv.swap x w y ∈ Finset.univ.image t := by
    intro x t y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, comp_apply]
    exact exists_congr fun i => ⟨fun e => by rw [← e]; simp, fun e => by rw [e]; simp⟩
  have hpush : ∀ (x : V) (t : Fin 5 → V), x ≠ w →
      Stellar.push (update id x w) (c.filter fun s => {u, v} ⊆ Finset.univ.image s) t =
        (c.filter fun s => {u, v} ⊆ Finset.univ.image s) (Equiv.swap x w ∘ t) := by
    intro x t hx
    rw [Stellar.push_congr (φ' := Equiv.swap x w) fun s hs => funext fun i => ?_]
    · conv_lhs => rw [← show Equiv.swap x w ∘ (Equiv.swap x w ∘ t) = t from funext fun i => by simp]
      exact Finsupp.mapDomain_apply (Equiv.swap x w).injective.comp_left _ _
    · have hsw : s i ≠ w := fun e => by
        rw [Finsupp.support_filter, Finset.mem_filter, Finsupp.mem_support_iff] at hs
        exact hs.1 (hout s (e ▸ Finset.mem_image_of_mem s (Finset.mem_univ i)))
      rcases eq_or_ne (s i) x with e | e
      · simp [e]
      · simp [update_of_ne e, Equiv.swap_apply_of_ne_of_ne e hsw]
  -- the value and the membership when `w` stands for `x`, opposite `y`
  have hside : ∀ (x y : V) (t : Fin 5 → V), x ≠ w → y ≠ w → x ≠ y →
      ({x, y} : Finset V) = {u, v} → w ∈ Finset.univ.image t → x ∉ Finset.univ.image t →
      y ∈ Finset.univ.image t →
      (Injective t ∧ Finset.univ.image t ∈ starFacets F u v w →
        c (Equiv.swap x w ∘ t) = ((tupleSign t *
          replaceSign σ (Finset.univ.image t) w x : ℤˣ) : ℤ)) ∧
      (¬ (Injective t ∧ Finset.univ.image t ∈ starFacets F u v w) →
        c (Equiv.swap x w ∘ t) = 0) := by
    intro x y t hxw hyw hxy hpair hwt hxt hyt
    set f := insert x ((Finset.univ.image t).erase w)
    have himg : Finset.univ.image (Equiv.swap x w ∘ t) = f := by
      ext z
      rw [himgswap, Finset.mem_insert, Finset.mem_erase]
      rcases eq_or_ne z x with rfl | hzx
      · simp [hwt]
      rcases eq_or_ne z w with rfl | hzw
      · simp [hxt, hxw.symm]
      simp [Equiv.swap_apply_of_ne_of_ne hzx hzw, hzx, hzw]
    have hmem : Finset.univ.image t ∈ starFacets F u v w ↔ f ∈ F := by
      constructor
      · intro hg
        simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hg
        have hne : ∀ z f₀, z ∈ ({u, v} : Finset V) → f₀ ∈ F → {u, v} ⊆ f₀ →
            insert w (f₀.erase z) = Finset.univ.image t → f ∈ F := by
          intro z f₀ hz hf₀ hsub he
          obtain rfl : z = x := by
            by_contra hzx
            refine hxt (he ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨Ne.symm hzx, ?_⟩))
            exact hsub (hpair ▸ Finset.mem_insert_self x _)
          have hwe : w ∉ f₀.erase z := fun hm => hw f₀ hf₀ (Finset.mem_of_mem_erase hm)
          have : f = f₀ := by
            simp only [f, ← he]
            rw [Finset.erase_insert hwe, Finset.insert_erase (hsub hz)]
          exact this ▸ hf₀
        rcases hg with (⟨hg, -⟩ | ⟨f₀, ⟨hf₀, hsub⟩, he⟩) | ⟨f₀, ⟨hf₀, hsub⟩, he⟩
        · exact absurd hwt (hw _ hg)
        · exact hne u f₀ (by simp) hf₀ hsub he
        · exact hne v f₀ (by simp) hf₀ hsub he
      · intro hf
        have hsub : {u, v} ⊆ f := hpair ▸ Finset.insert_subset (Finset.mem_insert_self _ _)
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨hyw, hyt⟩)))
        have he : insert w (f.erase x) = Finset.univ.image t := by
          rw [Finset.erase_insert fun hm => hxt (Finset.mem_of_mem_erase hm),
            Finset.insert_erase hwt]
        simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        obtain rfl | rfl : x = u ∨ x = v := by
          simpa using (hpair ▸ Finset.mem_insert_self x _ : x ∈ ({u, v} : Finset V))
        · exact Or.inl (Or.inr ⟨f, ⟨hf, hsub⟩, he⟩)
        · exact Or.inr ⟨f, ⟨hf, hsub⟩, he⟩
    have hinj : Injective (Equiv.swap x w ∘ t) ↔ Injective t :=
      ⟨fun h => h.of_comp, (Equiv.swap x w).injective.comp⟩
    refine ⟨fun ht => ?_, fun ht => (h _).2 fun hn =>
      ht ⟨hinj.1 hn.1, hmem.2 (himg ▸ hn.2)⟩⟩
    rw [(h _).1 ⟨hinj.2 ht.1, himg.symm ▸ hmem.1 ht.2⟩, himg, tupleSign_swap ht.1 hxt hwt,
      replaceSign, pow_add]
    exact congrArg Units.val ((by decide : ∀ p q t s : ℤˣ, q * (p * t) * s = t * (s * (q * p)))
      _ _ _ _)
  intro t
  set g := Finset.univ.image t with hg
  have hd : Stellar.starChain u v w c t = (if {u, v} ⊆ g then 0 else c t) +
      ((c.filter fun s => {u, v} ⊆ Finset.univ.image s) (Equiv.swap u w ∘ t) +
        (c.filter fun s => {u, v} ⊆ Finset.univ.image s) (Equiv.swap v w ∘ t)) := by
    rw [Stellar.starChain, Finsupp.add_apply, Finsupp.add_apply, hpush u t hwu.symm,
      hpush v t hwv.symm, Finsupp.filter_apply]
    simp only [ite_not, hg]
  have hzero : ∀ x : V, x ∈ ({u, v} : Finset V) → x ≠ w → (w ∉ g ∨ x ∈ g) →
      (c.filter fun s => {u, v} ⊆ Finset.univ.image s) (Equiv.swap x w ∘ t) = 0 := by
    intro x hx hxw hcase
    rw [Finsupp.filter_apply]
    split_ifs with hsub
    · rcases hcase with hw' | hx'
      · exact absurd ((himgswap x t x).1 (hsub hx)) (by simpa [hg] using hw')
      · exact hout _ ((himgswap x t w).2 (by simpa [hg] using hx'))
    · rfl
  by_cases hwg : w ∈ g
  · have hct : (if {u, v} ⊆ g then 0 else c t) = 0 := by simp [hout t hwg]
    rw [hd, hct, zero_add]
    by_cases hug : u ∈ g <;> by_cases hvg : v ∈ g
    · rw [hzero u (by simp) hwu.symm (Or.inr hug), hzero v (by simp) hwv.symm (Or.inr hvg),
        add_zero]
      refine ⟨fun ht => absurd ht.2 ?_, fun _ => rfl⟩
      simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image, hg]
      rintro ((⟨hF', -⟩ | ⟨f₀, -, he⟩) | ⟨f₀, -, he⟩)
      · exact hw _ hF' hwg
      · rw [hg, ← he] at hug; simp [hwu.symm] at hug
      · rw [hg, ← he] at hvg; simp [hwv.symm] at hvg
    · rw [hzero u (by simp) hwu.symm (Or.inr hug), zero_add, Finsupp.filter_apply, if_pos (by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, himgswap]
        simpa [Equiv.swap_apply_of_ne_of_ne huv hwu.symm, ← hg] using And.intro hug hwg)]
      simp only [starSign, if_pos hwg, if_pos hug]
      exact hside v u t hwv.symm hwu.symm huv.symm (Finset.pair_comm v u) hwg hvg hug
    · rw [hzero v (by simp) hwv.symm (Or.inr hvg), add_zero, Finsupp.filter_apply, if_pos (by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, himgswap]
        simpa [Equiv.swap_apply_of_ne_of_ne huv.symm hwv.symm, ← hg] using And.intro hwg hvg)]
      simp only [starSign, if_pos hwg, if_neg hug]
      exact hside u v t hwu.symm hwv.symm huv rfl hwg hug hvg
    · have hz : ∀ x y : V, ({x, y} : Finset V) = {u, v} → y ≠ w → x ≠ y → y ∉ g →
          (c.filter fun s => {u, v} ⊆ Finset.univ.image s) (Equiv.swap x w ∘ t) = 0 := by
        intro x y hpair hyw hxy hy
        rw [Finsupp.filter_apply, if_neg]
        intro hsub
        have hm := (himgswap x t y).1 (hsub (hpair ▸ by simp))
        rw [Equiv.swap_apply_of_ne_of_ne hxy.symm hyw] at hm
        exact hy hm
      rw [hz u v rfl hwv.symm huv hvg, hz v u (Finset.pair_comm v u) hwu.symm huv.symm hug,
        add_zero]
      refine ⟨fun ht => absurd ht.2 ?_, fun _ => rfl⟩
      simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image, hg]
      rintro ((⟨hF', -⟩ | ⟨f₀, ⟨-, hsub⟩, he⟩) | ⟨f₀, ⟨-, hsub⟩, he⟩)
      · exact hw _ hF' hwg
      · rw [hg, ← he] at hvg; simp [huv.symm, hsub (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self v))] at hvg
      · rw [hg, ← he] at hug; simp [huv, hsub (Finset.mem_insert_self u _)] at hug
  · rw [hd, hzero u (by simp) hwu.symm (Or.inl hwg), hzero v (by simp) hwv.symm (Or.inl hwg),
      add_zero, add_zero]
    have hmem : g ∈ starFacets F u v w ↔ g ∈ F ∧ ¬ {u, v} ⊆ g := by
      simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      refine ⟨?_, fun h => Or.inl (Or.inl h)⟩
      rintro ((h | ⟨f₀, -, he⟩) | ⟨f₀, -, he⟩)
      · exact h
      all_goals exact absurd (he ▸ Finset.mem_insert_self w _) hwg
    simp only [starSign, if_neg hwg]
    split_ifs with hsub
    · exact ⟨fun ht => absurd hsub (hmem.1 ht.2).2, fun _ => rfl⟩
    · rw [hmem]
      exact ⟨fun ht => (h t).1 ⟨ht.1, ht.2.1⟩, fun ht => (h t).2 fun hn => ht ⟨hn.1, hn.2, hsub⟩⟩

end Canon.Pachner
