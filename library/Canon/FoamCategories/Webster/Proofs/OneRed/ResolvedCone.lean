/-
The cone over a map of resolved sets of columns.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Resolved

/-!
# Cones of resolved sets of columns

Over a graded algebra the pairs of columns over a homogeneous map of resolved sets whose combined
image vanishes are again resolved, by lifting the map one step at a time. So one cut ideal can be
added to a resolved ideal in one step more.

## Main statements

* `FloerLinks.Webster.OneRed.IsResolved.cone`
* `FloerLinks.Webster.OneRed.IsResolved.add_cut`
-/

noncomputable section

namespace FloerLinks.Webster.OneRed

open Matrix

universe u v w

variable {k : Type u} {T : Type v} [CommRing k] [Ring T] [Algebra k T] {σ : Type w}
  {e : σ → T} {deg : ℤ → Submodule k T}

section Cone

variable [GradedAlgebra deg]

/-- A column in the image of a homogeneous matrix is the image of a homogeneous one. -/
theorem exists_homogeneous_column {ι κ : Type} [Fintype κ] (he0 : ∀ s, e s ∈ deg 0) {t : κ → σ}
    {d : Matrix ι κ T} {b : κ → ℤ} {c : ι → ℤ} (hd : ∀ a x, d a x ∈ deg (b x - c a)) {q : ℤ}
    {y : ι → T} (hy : ∀ a, y a ∈ deg (q - c a)) {v : κ → T} (hv : v ∈ cutColumns e t)
    (hvy : d *ᵥ v = y) :
    ∃ w ∈ cutColumns e t, (∀ x, w x ∈ deg (q - b x)) ∧ d *ᵥ w = y := by
  have hpart : ∀ (i j : ℤ) (a r : T), a ∈ deg j → GradedAlgebra.proj deg i (a * r) =
      a * GradedAlgebra.proj deg (i - j) r := fun i j a r ha => by
    simp only [GradedAlgebra.proj_apply]
    conv_lhs => rw [show i = j + (i - j) by ring]
    exact DirectSum.coe_decompose_mul_add_of_left_mem deg ha
  refine ⟨fun x => GradedAlgebra.proj deg (q - b x) (v x), fun x => ?_, fun x => ?_,
    funext fun a => ?_⟩
  · dsimp only
    conv_rhs => rw [← hv x, hpart _ 0 _ _ (he0 _), sub_zero]
  · dsimp only
    rw [GradedAlgebra.proj_apply]
    exact SetLike.coe_mem _
  · calc ∑ x, d a x * GradedAlgebra.proj deg (q - b x) (v x)
        = ∑ x, GradedAlgebra.proj deg (q - c a) (d a x * v x) :=
          Finset.sum_congr rfl fun x _ => by
            rw [hpart _ _ _ _ (hd a x)]
            congr 3
            ring
      _ = GradedAlgebra.proj deg (q - c a) (y a) := by
          rw [← map_sum, ← hvy]
          rfl
      _ = y a := by
          rw [GradedAlgebra.proj_apply]
          exact DirectSum.decompose_of_mem_same deg (hy a)

/-- **The cone.** The pairs over a map of resolved sets whose combined image vanishes are resolved,
with the bound of the second set shifted by the degree of the map. -/
theorem IsResolved.cone (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0) {n : ℕ} :
    ∀ {S S₁ : ℕ → σ → ℤ → Prop} {ι κ κ₁ : Type} [Fintype κ] [Fintype κ₁]
      {t : κ → σ} {t₁ : κ₁ → σ} {c : ι → ℤ} {b : κ → ℤ} {b₁ : κ₁ → ℤ}
      {δ : ℤ} {d : Matrix ι κ T} {f : Matrix ι κ₁ T} {Z₁ : Set (κ₁ → T)},
      (∀ a x, d a x ∈ deg (b x - c a)) → (∀ a y, f a y ∈ deg (b₁ y + δ - c a)) →
      Z₁ ⊆ cutColumns e t₁ →
      IsResolved e deg n S b {x | x ∈ cutColumns e t ∧ d *ᵥ x = 0} →
      IsResolved e deg n S₁ b₁ Z₁ →
      (∀ y ∈ Z₁, ∃ x ∈ cutColumns e t, d *ᵥ x = f *ᵥ y) →
      IsResolved e deg n (fun p s a => S p s a ∨ S₁ p s (a - δ))
        (Sum.elim b fun y => b₁ y + δ)
        {v | v ∘ Sum.inl ∈ cutColumns e t ∧ v ∘ Sum.inr ∈ Z₁ ∧
          d *ᵥ (v ∘ Sum.inl) + f *ᵥ (v ∘ Sum.inr) = 0} := by
  induction n with
  | zero =>
    intro S S₁ ι κ κ₁ _ _ t t₁ c b b₁ δ d f Z₁ _ _ _ hZ h₁ _
    refine Set.ext fun v => ⟨fun ⟨hv, hv₁, h0⟩ => ?_, ?_⟩
    · have hy : v ∘ Sum.inr = 0 := by rw [h₁] at hv₁; exact hv₁
      rw [hy, mulVec_zero, add_zero] at h0
      have hx : v ∘ Sum.inl = 0 := by
        have hm : v ∘ Sum.inl ∈ {x | x ∈ cutColumns e t ∧ d *ᵥ x = 0} := ⟨hv, h0⟩
        rw [hZ] at hm
        exact hm
      exact funext fun x => x.rec (congrFun hx) (congrFun hy)
    · rintro rfl
      exact ⟨zero_mem_cutColumns, h₁.symm ▸ rfl, by simp⟩
  | succ n ih =>
    intro S S₁ ι κ κ₁ _ _ t t₁ c b b₁ δ d f Z₁ hd hf hZ₁ hZ h₁ hfd
    classical
    obtain ⟨κ', _, t', b', d', hS, hd', hr', hK', hker⟩ := hZ
    obtain ⟨κ₁', _, t₁', b₁', g, hS₁, hg, hgr, hK₁, hker₁⟩ := h₁
    have hd'mem : ∀ u ∈ cutColumns e t', d' *ᵥ u ∈ cutColumns e t ∧ d *ᵥ (d' *ᵥ u) = 0 :=
      fun u hu => hK'.ge ⟨u, hu, rfl⟩
    -- the lift of `f` to the next step
    have hcol : ∀ y : κ₁', ∃ w ∈ cutColumns e t, (∀ x, w x ∈ deg (b₁' y + δ - b x)) ∧
        d *ᵥ w = fun a => (f * g) a y := fun y => by
      obtain ⟨x, hx, hxd⟩ := hfd _ (hK₁.ge ⟨_, single_mem_cutColumns he y, rfl⟩)
      refine exists_homogeneous_column he0 hd (fun a => ?_) hx (hxd.trans ?_)
      · refine sum_mem fun z _ => ?_
        convert SetLike.GradedMul.mul_mem (hf a z) (hg z y) using 2
        omega
      · dsimp only
        rw [mulVec_single_idem hgr]
        rfl
    choose w hw hwdeg hwd using hcol
    let f' : Matrix κ κ₁' T := fun x y => w y x * e (t₁' y)
    have hf'l : ∀ x y, e (t x) * f' x y = f' x y := fun x y => by
      show e (t x) * (w y x * e (t₁' y)) = _
      rw [← mul_assoc, hw y x]
    have hdf : d * f' = f * g := by
      ext a y
      show ∑ x, d a x * (w y x * e (t₁' y)) = (f * g) a y
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, show ∑ x, d a x * w y x = (f * g) a y from congrFun (hwd y) a,
        Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by rw [mul_assoc, hgr]
    have hdeg : ∀ x y, f' x y ∈ deg (b₁' y + δ - b x) := fun x y => by
      simpa using SetLike.GradedMul.mul_mem (hwdeg y x) (he0 (t₁' y))
    refine ⟨κ' ⊕ κ₁', inferInstance, Sum.elim t' t₁', Sum.elim b' fun y => b₁' y + δ,
      fromBlocks d' f' 0 (-g), ?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | y)
      exacts [Or.inl (hS x), Or.inr (by simpa using hS₁ y)]
    · rintro (a | a) (x | y)
      · exact hd' a x
      · exact hdeg a y
      · exact zero_mem _
      · show -g a y ∈ deg (b₁' y + δ - (b₁ a + δ))
        rw [add_sub_add_right_eq_sub]
        exact neg_mem (hg a y)
    · rintro (a | a) (x | y)
      · exact hr' a x
      · show w y a * e (t₁' y) * e (t₁' y) = _
        rw [mul_assoc, he]
        rfl
      · exact zero_mul _
      · show -g a y * e (t₁' y) = -g a y
        rw [neg_mul, hgr]
    · have hmul : ∀ v : κ' ⊕ κ₁' → T, fromBlocks d' f' 0 (-g) *ᵥ v =
          Sum.elim (d' *ᵥ (v ∘ Sum.inl) + f' *ᵥ (v ∘ Sum.inr)) (-(g *ᵥ (v ∘ Sum.inr))) :=
        fun v => by rw [fromBlocks_mulVec, zero_mulVec, zero_add, neg_mulVec]
      refine Set.ext fun v => ⟨fun ⟨hv, hv₁, h0⟩ => ?_, ?_⟩
      · obtain ⟨y, hy, hyv⟩ := hK₁.le hv₁
        have hmem : v ∘ Sum.inl + f' *ᵥ y ∈ {x | x ∈ cutColumns e t ∧ d *ᵥ x = 0} :=
          ⟨cutColumns_add hv (mulVec_mem_cutColumns hf'l _), by
            rw [mulVec_add, mulVec_mulVec, hdf, ← mulVec_mulVec]
            exact (congrArg (fun u => d *ᵥ (v ∘ Sum.inl) + f *ᵥ u) hyv).trans h0⟩
        obtain ⟨x, hx, hxv⟩ := hK'.le hmem
        refine ⟨Sum.elim x (-y), fun z => z.rec hx (cutColumns_neg hy), ?_⟩
        show fromBlocks d' f' 0 (-g) *ᵥ Sum.elim x (-y) = v
        rw [hmul, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, mulVec_neg, neg_neg]
        rw [show d' *ᵥ x = v ∘ Sum.inl + f' *ᵥ y from hxv, show g *ᵥ y = v ∘ Sum.inr from hyv,
          add_neg_cancel_right]
        exact Sum.elim_comp_inl_inr v
      · rintro ⟨u, hu, rfl⟩
        show fromBlocks d' f' 0 (-g) *ᵥ u ∈ {v : κ ⊕ κ₁ → T | _}
        rw [Set.mem_ofPred_eq, hmul, Sum.elim_comp_inl, Sum.elim_comp_inr]
        have hu₁ : u ∘ Sum.inr ∈ cutColumns e t₁' := fun y => hu (Sum.inr y)
        have hu₀ := hd'mem (u ∘ Sum.inl) fun x => hu (Sum.inl x)
        refine ⟨cutColumns_add hu₀.1 (mulVec_mem_cutColumns hf'l _),
          hK₁.ge ⟨-(u ∘ Sum.inr), cutColumns_neg hu₁, mulVec_neg _ _⟩, ?_⟩
        rw [mulVec_add, hu₀.2, zero_add, mulVec_mulVec, hdf, mulVec_neg, ← mulVec_mulVec,
          add_neg_cancel]
    · refine IsResolved.imp ?_ fun _ _ _ _ h => h
      convert ih hd' hdeg (fun v hv => hv.1) hker hker₁ (fun y hy => ?_) using 1
      · refine Set.ext fun v => ?_
        simp only [Set.mem_ofPred_eq]
        rw [fromBlocks_mulVec, zero_mulVec, zero_add, neg_mulVec, ← Sum.elim_zero_zero,
          Sum.elim_eq_iff]
        constructor
        · rintro ⟨hv, h0, h1⟩
          exact ⟨fun x => hv (Sum.inl x), ⟨fun y => hv (Sum.inr y), neg_eq_zero.1 h1⟩, h0⟩
        · rintro ⟨hv, ⟨hv₁, h1⟩, h0⟩
          exact ⟨fun z => z.rec hv hv₁, h0, neg_eq_zero.2 h1⟩
      · have hm : f' *ᵥ y ∈ {x | x ∈ cutColumns e t ∧ d *ᵥ x = 0} :=
          ⟨mulVec_mem_cutColumns hf'l _, by
            rw [mulVec_mulVec, hdf, ← mulVec_mulVec, hy.2, mulVec_zero]⟩
        exact hK'.le hm

/-- **One ideal more.** The sum of a resolved ideal and an injective image of a cut ideal, modulo
a resolved ideal, is resolved in one step more. -/
theorem IsResolved.add_cut (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0) {n : ℕ}
    {S S₁ : ℕ → σ → ℤ → Prop} {z₁ : σ} {K K₁ : Set T} {θ : T} {δ : ℤ}
    (hθr : θ * e z₁ = θ) (hθ : θ ∈ deg δ) (hK₁ : ∀ v ∈ K₁, e z₁ * v = v)
    (hmap : ∀ a ∈ K₁, θ * a ∈ K) (hinj : ∀ v, e z₁ * v = v → θ * v ∈ K → v ∈ K₁)
    (hK : IsResolved e deg (n + 1) S (fun _ : Unit => 0) (asColumn K))
    (h₁ : IsResolved e deg n S₁ (fun _ : Unit => 0) (asColumn K₁)) :
    IsResolved e deg (n + 1)
      (fun p s a => S p s a ∨ (p = 0 ∧ s = z₁ ∧ a = δ) ∨ ∃ q, p = q + 1 ∧ S₁ q s (a - δ))
      (fun _ : Unit => 0)
      (asColumn {r | ∃ a ∈ K, ∃ v, e z₁ * v = v ∧ r = a + θ * v}) := by
  obtain ⟨κ, _, t, b, d, hS, hd, hr, hKd, hker⟩ := hK
  have hm := hker.cone he he0 (t := t) (t₁ := fun _ : Unit => z₁) (c := fun _ : Unit => (0 : ℤ))
    (δ := δ) (d := d) (f := fun _ _ => θ) hd (fun _ _ => by simpa using hθ)
    (fun v hv _ => hK₁ _ hv) h₁ (fun y hy => by
      obtain ⟨x, hx, hxv⟩ := hKd.le (show (fun _ : Unit => θ * y ()) ∈ asColumn K from hmap _ hy)
      exact ⟨x, hx, hxv.trans (funext fun _ => by simp [mulVec, dotProduct])⟩)
  refine ⟨κ ⊕ Unit, inferInstance, Sum.elim t fun _ => z₁, Sum.elim b fun _ => 0 + δ,
    fun a => Sum.elim (d a) fun _ => θ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | y)
    exacts [Or.inl (hS x), Or.inr (Or.inl ⟨rfl, rfl, zero_add δ⟩)]
  · rintro a (x | y)
    · exact hd a x
    · simpa using hθ
  · rintro a (x | y)
    exacts [hr a x, hθr]
  · refine Set.ext fun v => ⟨fun ⟨a, ha, u, hu, hv⟩ => ?_, ?_⟩
    · obtain ⟨x, hx, hxa⟩ := hKd.le (show (fun _ : Unit => a) ∈ asColumn K from ha)
      refine ⟨Sum.elim x fun _ => u, fun y => y.rec hx (fun _ => hu), funext fun i => ?_⟩
      simp [mulVec, dotProduct, hv, ← congrFun hxa i]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hKd.ge ⟨w ∘ Sum.inl, fun x => hw (Sum.inl x), rfl⟩, w (Sum.inr ()),
        hw (Sum.inr ()), by simp [mulVec, dotProduct]⟩
  · convert hm.imp fun p _ s a h => ?_ using 1
    · refine Set.ext fun v => ⟨fun ⟨hv, h0⟩ => ?_, fun ⟨hv, hv₁, h0⟩ => ?_⟩
      · have h0' : d *ᵥ (v ∘ Sum.inl) + (fun (_ : Unit) => θ * v (Sum.inr ())) = 0 :=
          funext fun i => by simpa [mulVec, dotProduct] using congrFun h0 i
        have hm : (fun _ : Unit => θ * v (Sum.inr ())) ∈ asColumn K := hKd.ge ⟨-(v ∘ Sum.inl),
          cutColumns_neg fun x => hv (Sum.inl x),
          (mulVec_neg _ _).trans (neg_eq_of_add_eq_zero_right h0')⟩
        refine ⟨fun x => hv (Sum.inl x), hinj _ (hv (Sum.inr ())) hm, funext fun i => ?_⟩
        simpa [mulVec, dotProduct] using congrFun h0' i
      · exact ⟨fun y => y.rec hv fun _ => hK₁ _ hv₁,
          funext fun i => by simpa [mulVec, dotProduct] using congrFun h0 i⟩
    · exact h.elim Or.inl fun h => Or.inr (Or.inr ⟨p, rfl, h⟩)

end Cone

end FloerLinks.Webster.OneRed

end
