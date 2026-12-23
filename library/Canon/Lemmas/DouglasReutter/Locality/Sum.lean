/-
Sums over labellings of simplices: splitting, renaming, and the exchange of one move.
-/
import Canon.Lemmas.DouglasReutter.Locality.Weights
import Canon.Lemmas.DouglasReutter.StateSumIndependence

/-!
# Sums over labellings

The sum over the labellings of a set of simplices is an iterated sum over those of a part and
those of the rest, and monotone renamings of the vertices keep it.  So it is the same before and
after a bistellar move as soon as the local identity of the move holds.

* `DouglasReutter.Locality.sumOver_union`: iterated sums.
* `DouglasReutter.Locality.complexSum_image`: monotone renamings.
* `DouglasReutter.Locality.complexSum_union_interiorFaces`: one move.
* `DouglasReutter.Locality.ofSkeleton`, `DouglasReutter.Locality.full`: the palette of a skeleton
  and the choice of all of it, which is complete.
-/

namespace DouglasReutter.Locality

section SumOver

variable {α β L R : Type*} [DecidableEq α] [DecidableEq β] [Finite L]

omit [Finite L] in
/-- Sums over labellings of no simplices. -/
theorem sumOver_empty [AddCommMonoid R] (F : (α → L) → R) (f₀ : α → L) :
    sumOver ∅ F f₀ = F f₀ := by
  have : Unique ((∅ : Finset α) → L) := ⟨⟨fun a => isEmptyElim a⟩, fun _ => Subsingleton.elim _ _⟩
  rw [sumOver, finsum_unique]
  exact congrArg F (funext fun a => dif_neg (Finset.notMem_empty a))

omit [Finite L] in
/-- Sums over labellings see the summand only at labellings that keep the other labels. -/
theorem sumOver_congr [AddCommMonoid R] {D : Finset α} {F G : (α → L) → R} {f₀ : α → L}
    (h : ∀ f, (∀ a ∉ D, f a = f₀ a) → F f = G f) : sumOver D F f₀ = sumOver D G f₀ :=
  finsum_congr fun _ => h _ fun _ ha => dif_neg ha

/-- A sum over the labellings of a disjoint union is an iterated sum. -/
theorem sumOver_union [AddCommMonoid R] {C D : Finset α} (hCD : Disjoint C D)
    (F : (α → L) → R) (f₀ : α → L) :
    sumOver (C ∪ D) F f₀ = sumOver C (fun f => sumOver D F f) f₀ := by
  classical
  have := Fintype.ofFinite L
  let e : (C → L) × (D → L) ≃ ((C ∪ D : Finset α) → L) :=
    { toFun := fun p a => if ha : a.1 ∈ C then p.1 ⟨a.1, ha⟩ else
        p.2 ⟨a.1, (Finset.mem_union.1 a.2).resolve_left ha⟩
      invFun := fun g => (fun a => g ⟨a.1, Finset.mem_union_left _ a.2⟩,
        fun a => g ⟨a.1, Finset.mem_union_right _ a.2⟩)
      left_inv := fun p => Prod.ext (funext fun a => dif_pos a.2)
        (funext fun a => dif_neg (Finset.disjoint_right.1 hCD a.2))
      right_inv := fun g => funext fun a => by
        dsimp only
        split_ifs <;> rfl }
  simp only [sumOver, finsum_eq_sum_of_fintype]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    congrArg F (funext fun a => ?_)
  by_cases hC : a ∈ C
  · rw [dif_pos (Finset.mem_union_left _ hC), dif_neg (Finset.disjoint_left.1 hCD hC), dif_pos hC]
    exact dif_pos hC
  · by_cases hD : a ∈ D
    · rw [dif_pos (Finset.mem_union_right _ hD), dif_pos hD]
      exact dif_neg hC
    · rw [dif_neg fun h => (Finset.mem_union.1 h).elim hC hD, dif_neg hD, dif_neg hC]

/-- A factor that does not see the summed labels comes out. -/
theorem sumOver_mul_left [Semiring R] {D : Finset α} {G F : (α → L) → R} {f₀ : α → L}
    (h : ∀ f, (∀ a ∉ D, f a = f₀ a) → G f = G f₀) :
    sumOver D (fun f => G f * F f) f₀ = G f₀ * sumOver D F f₀ := by
  have := Fintype.ofFinite L
  simp only [sumOver, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [h _ fun a ha => dif_neg ha]

omit [Finite L] in
/-- Renamed simplices. -/
theorem sumOver_image [AddCommMonoid R] {φ : α → β} (hφ : Function.Injective φ) (D : Finset α)
    (G : (α → L) → R) (f₀ : β → L) :
    sumOver (D.image φ) (fun f => G (f ∘ φ)) f₀ = sumOver D G (f₀ ∘ φ) := by
  classical
  let e : D ≃ ↥(D.image φ) := Equiv.ofBijective
    (fun a => ⟨φ a.1, Finset.mem_image_of_mem φ a.2⟩)
    ⟨fun a b hab => Subtype.ext (hφ (congrArg Subtype.val hab)), fun b => by
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 b.2
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  refine finsum_eq_of_bijective _ (e.arrowCongr (Equiv.refl L)).symm.bijective fun g => ?_
  refine congrArg G (funext fun a => ?_)
  by_cases ha : a ∈ D
  · rw [Function.comp_apply, dif_pos (Finset.mem_image_of_mem φ ha), dif_pos ha]
    rfl
  · rw [Function.comp_apply, dif_neg (mt (fun h => (hφ.mem_finset_image).1 h) ha), dif_neg ha]
    rfl

end SumOver

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

omit [IsAlgClosed k] in
/-- There are finitely many labels. -/
theorem finite_label : Finite (Label ω k) := by
  have := ω.finite_obj.to_subtype
  have := fun A X Y => (ω.finite_hom A X Y).to_subtype
  have : Finite (TriLabel ω) :=
    Finite.of_injective (β := Σ A X Y : ω.obj, ω.hom A.1 X.1 Y.1)
      (fun t => ⟨⟨t.1, (ω.mem_obj_of_mem_hom t.2.2.2.2).1⟩,
        ⟨t.2.1, (ω.mem_obj_of_mem_hom t.2.2.2.2).2.1⟩,
        ⟨t.2.2.1, (ω.mem_obj_of_mem_hom t.2.2.2.2).2.2⟩, t.2.2.2⟩)
      fun ⟨A, X, Y, f⟩ ⟨A', X', Y', f'⟩ hab =>
        congrArg (fun t : Σ A X Y : ω.obj, ω.hom A.1 X.1 Y.1 =>
          (⟨t.1.1, t.2.1.1, t.2.2.1.1, t.2.2.2⟩ : TriLabel ω)) hab
  have : Finite (TetLabel ω) :=
    Finite.of_injective (β := TriLabel ω × TriLabel ω × TriLabel ω × TriLabel ω)
      (fun τ => (⟨_, _, _, τ.t₀₁₂⟩, ⟨_, _, _, τ.t₀₂₃⟩, ⟨_, _, _, τ.t₁₂₃⟩, ⟨_, _, _, τ.t₀₁₃⟩))
      fun ⟨a, b, c, d, e, g, f₁, f₂, f₃, f₄⟩ ⟨a', b', c', d', e', g', g₁, g₂, g₃, g₄⟩ hab => by
        simp only [Prod.mk.injEq] at hab
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hab
        cases h₁
        cases h₂
        cases h₃
        cases h₄
        rfl
  infer_instance

variable {V W : Type*} [LinearOrder V] [LinearOrder W] {σ τ : Finset V → ℤˣ} (R : Choice ω V)

/-- The weight of a simplex sees only the labels of its faces with two to four vertices and,
for a 4-simplex, its sign. -/
theorem weight_congr {f g : Finset V → Label ω k} {s : Finset V}
    (hf : ∀ t, t ⊆ s → 2 ≤ t.card → t.card ≤ 4 → f t = g t) (hσ : s.card = 5 → σ s = τ s) :
    weight h S R σ f s = weight h S R τ g s := by
  unfold weight
  split_ifs with h1 h2 h3 h4 h5
  · rfl
  · rw [hf s subset_rfl (by omega) (by omega)]
  · have hv : ∀ i, (s.orderEmbOfFin h3 i) ∈ s := fun i => Finset.orderEmbOfFin_mem _ _ i
    have hp : ∀ i j : Fin 3, i ≠ j →
        f {s.orderEmbOfFin h3 i, s.orderEmbOfFin h3 j} =
          g {s.orderEmbOfFin h3 i, s.orderEmbOfFin h3 j} := fun i j hij => by
      have hc := Finset.card_pair ((s.orderEmbOfFin h3).injective.ne hij)
      exact hf _ (by simp [Finset.insert_subset_iff, hv]) hc.ge (by omega)
    simp only
    rw [hp 0 1 (by decide), hp 1 2 (by decide), hp 0 2 (by decide),
      hf s subset_rfl (by omega) (by omega)]
  · have he : ∀ i, f (s.erase (s.orderEmbOfFin h4 i)) = g (s.erase (s.orderEmbOfFin h4 i)) :=
      fun i => by
        have hc := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s h4 i)
        exact hf _ (Finset.erase_subset _ _) (by omega) (by omega)
    simp only [he]
    rw [hf s subset_rfl (by omega) (by omega)]
  · have he : ∀ i, f (s.erase (s.orderEmbOfFin h5 i)) = g (s.erase (s.orderEmbOfFin h5 i)) :=
      fun i => by
        have hc := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s h5 i)
        exact hf _ (Finset.erase_subset _ _) (by omega) (by omega)
    simp only [he, hσ h5]
  · rfl

/-- The listing of the vertices of a renamed set. -/
theorem orderEmbOfFin_image {g : V → W} (hg : StrictMono g) {s : Finset V} {n : ℕ}
    (hs : s.card = n) (hs' : (s.image g).card = n) (i : Fin n) :
    (s.image g).orderEmbOfFin hs' i = g (s.orderEmbOfFin hs i) :=
  (congrFun (Finset.orderEmbOfFin_unique hs'
    (fun j => Finset.mem_image_of_mem g (Finset.orderEmbOfFin_mem s hs j))
    (hg.comp (s.orderEmbOfFin hs).strictMono)) i).symm

/-- Monotone renamings keep the weights. -/
theorem weight_image (R : Choice ω W) {g : V → W} (hg : StrictMono g) (σ : Finset W → ℤˣ)
    (f : Finset W → Label ω k) (s : Finset V) :
    weight h S R σ f (s.image g) =
      weight h S (R.comap g) (fun t => σ (t.image g)) (f ∘ Finset.image g) s := by
  have hc : (s.image g).card = s.card := Finset.card_image_of_injective _ hg.injective
  unfold weight
  simp only [hc, Choice.comap]
  split_ifs with h1 h2 h3 h4 h5
  · rfl
  · rfl
  · simp only [orderEmbOfFin_image hg h3 (hc.trans h3), Function.comp_apply, Finset.image_insert,
      Finset.image_singleton]
  · simp only [orderEmbOfFin_image hg h4 (hc.trans h4), Function.comp_apply,
      Finset.image_erase hg.injective]
  · simp only [orderEmbOfFin_image hg h5 (hc.trans h5), Function.comp_apply,
      Finset.image_erase hg.injective]
  · rfl

/-- Monotone renamings keep the sums. -/
theorem complexSum_image (R : Choice ω W) {g : V → W} (hg : StrictMono g) (σ : Finset W → ℤˣ)
    (D : Finset (Finset V)) (f₀ : Finset W → Label ω k) :
    complexSum h S R σ (D.image (Finset.image g)) f₀ =
      complexSum h S (R.comap g) (fun t => σ (t.image g)) D (f₀ ∘ Finset.image g) := by
  have := finite_label (ω := ω) (k := k)
  have hi := Finset.image_injective hg.injective
  have hl : labelled (D.image (Finset.image g)) = (labelled D).image (Finset.image g) := by
    rw [labelled, labelled, Finset.filter_image]
    simp only [Finset.card_image_of_injective _ hg.injective]
  rw [complexSum, hl]
  refine Eq.trans (sumOver_congr fun f _ => ?_) (sumOver_image hi (labelled D)
    (fun f => ∏ s ∈ D, weight h S (R.comap g) (fun t => σ (t.image g)) f s) f₀)
  rw [Finset.prod_image hi.injOn]
  exact Finset.prod_congr rfl fun s _ => weight_image h S R hg σ f s

omit [IsAlgClosed k] in
/-- The choice on renamed simplices is complete when the one there is. -/
theorem Choice.IsComplete.comap {R : Choice ω W} (hR : R.IsComplete) {g : V → W}
    (hg : StrictMono g) : (R.comap g).IsComplete := by
  refine ⟨fun e he => hR.1 _ (by rw [Finset.card_image_of_injective _ hg.injective, he]),
    fun x y z hxy hyz => ?_⟩
  simpa only [Choice.comap, Finset.image_insert, Finset.image_singleton] using
    hR.2 (g x) (g y) (g z) (hg hxy) (hg hyz)

/-- The sum over a disjoint union in which no face of the first part lies in the second. -/
theorem complexSum_union {C D : Finset (Finset V)} (hCD : Disjoint C D)
    (hC : ∀ s ∈ C, ∀ t ⊆ s, t ∉ D) (f₀ : Finset V → Label ω k) :
    complexSum h S R σ (C ∪ D) f₀ =
      sumOver (labelled C)
        (fun f => (∏ s ∈ C, weight h S R σ f s) * complexSum h S R σ D f) f₀ := by
  have := finite_label (ω := ω) (k := k)
  rw [complexSum, labelled, Finset.filter_union,
    sumOver_union (Finset.disjoint_filter_filter hCD)]
  refine sumOver_congr fun f _ => ?_
  simp only [Finset.prod_union hCD]
  refine sumOver_mul_left fun f' hf' => Finset.prod_congr rfl fun s hs =>
    weight_congr h S R (fun t ht _ _ => hf' t fun hm => hC s hs t ht (Finset.mem_filter.1 hm).1)
      fun _ => rfl

/-- The faces at the move, renamed. -/
theorem interiorFaces_image {g : V → W} (hg : Function.Injective g) (A Q : Finset V) :
    interiorFaces (A.image g) (Q.image g) = (interiorFaces A Q).image (Finset.image g) := by
  ext s
  simp only [interiorFaces, ← Finset.image_union, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_image]
  constructor
  · rintro ⟨hs, hA, hQ⟩
    obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.1 hs
    rw [Finset.image_subset_image_iff hg] at hA hQ
    exact ⟨t, ⟨ht, hA, hQ⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hA, hQ⟩, rfl⟩
    rw [Finset.image_subset_image_iff hg, Finset.image_subset_image_iff hg,
      Finset.image_subset_image_iff hg]
    exact ⟨ht, hA, hQ⟩

/-- **One move keeps the sum.**  The complexes consist of a common part `C` and of the two
halves of the boundary of a 5-simplex, listed in increasing order by `g` and carrying opposite
signs of that boundary. -/
theorem complexSum_union_interiorFaces {A : Finset (Fin 6)} (hA : IsLocalIdentity h S A)
    (hR : R.IsComplete)
    {g : Fin 6 → V} (hg : StrictMono g) {C : Finset (Finset V)}
    (hb : ∀ s ∈ boundaryFaces A Aᶜ, s.image g ∈ C)
    (hC : ∀ s ∈ C, ∀ t ⊆ s, ¬A.image g ⊆ t ∧ ¬Aᶜ.image g ⊆ t)
    (hσ : ∀ s : Finset (Fin 6), A ⊆ s → s.card = 5 →
      σ (s.image g) = ∏ i ∈ sᶜ, (-1 : ℤˣ) ^ (i : ℕ))
    (hτ : ∀ s : Finset (Fin 6), Aᶜ ⊆ s → s.card = 5 →
      τ (s.image g) = -∏ i ∈ sᶜ, (-1 : ℤˣ) ^ (i : ℕ))
    (hστ : ∀ s ∈ C, s.card = 5 → σ s = τ s) (f₀ : Finset V → Label ω k) :
    complexSum h S R σ (C ∪ interiorFaces (A.image g) (Aᶜ.image g)) f₀ =
      complexSum h S R τ (C ∪ interiorFaces (Aᶜ.image g) (A.image g)) f₀ := by
  have := finite_label (ω := ω) (k := k)
  have hd₁ : ∀ s ∈ C, ∀ t ⊆ s, t ∉ interiorFaces (A.image g) (Aᶜ.image g) := fun s hs t ht hm =>
    (hC s hs t ht).1 (Finset.mem_filter.1 hm).2.1
  have hd₂ : ∀ s ∈ C, ∀ t ⊆ s, t ∉ interiorFaces (Aᶜ.image g) (A.image g) := fun s hs t ht hm =>
    (hC s hs t ht).2 (Finset.mem_filter.1 hm).2.1
  rw [complexSum_union h S R (Finset.disjoint_left.2 fun s hs => hd₁ s hs s subset_rfl) hd₁,
    complexSum_union h S R (Finset.disjoint_left.2 fun s hs => hd₂ s hs s subset_rfl) hd₂]
  refine sumOver_congr fun f _ => ?_
  rw [← Finset.prod_congr rfl fun s hs =>
    weight_congr h S R (fun _ _ _ _ => rfl) (hστ s hs) (f := f) (g := f)]
  by_cases hzero : ∀ s ∈ boundaryFaces A Aᶜ, s.card ≤ 4 → weight h S R σ f (s.image g) ≠ 0
  · congr 1
    have key := hA ω (R.comap g) (hR.comap hg) (f ∘ Finset.image g) fun s hs h4 => by
      rw [weight_congr h S (R.comap g) (fun _ _ _ _ => rfl) (fun h5 => absurd h5 (by omega))
        (τ := fun t => σ (t.image g)), ← weight_image h S R hg]
      exact hzero s hs h4
    have conv : ∀ (X Y : Finset (Fin 6)) (ρ : Finset V → ℤˣ) (ρ₀ : Finset (Fin 6) → ℤˣ),
        (∀ s : Finset (Fin 6), X ⊆ s → s.card = 5 → ρ (s.image g) = ρ₀ s) →
        complexSum h S R ρ (interiorFaces (X.image g) (Y.image g)) f =
          complexSum h S (R.comap g) ρ₀ (interiorFaces X Y) (f ∘ Finset.image g) :=
      fun X Y ρ ρ₀ hρ => by
      rw [interiorFaces_image hg.injective, complexSum_image h S R hg]
      exact sumOver_congr fun f' _ => Finset.prod_congr rfl fun s hs =>
        weight_congr h S (R.comap g) (fun _ _ _ _ => rfl) (hρ s (Finset.mem_filter.1 hs).2.1)
    rw [conv A Aᶜ σ _ hσ, conv Aᶜ A τ _ hτ]
    exact key
  · push Not at hzero
    obtain ⟨s, hs, -, hw⟩ := hzero
    rw [Finset.prod_eq_zero (hb s hs) hw, zero_mul, zero_mul]

omit [IsAlgClosed k] in
/-- The palette of a simplicial skeleton. -/
def ofSkeleton (h : M.IsPrefusion k) (Ω : Skeleton M) : Palette M :=
  { obj := Ω.obj, hom := Ω.hom, finite_obj := Ω.finite_obj h, finite_hom := Ω.finite_hom h,
    isSimple_of_mem := Ω.isSimple_of_mem, simple_of_mem := Ω.simple_of_mem,
    mem_obj_of_mem_hom := Ω.mem_obj_of_mem_hom }

/-- The choice of the whole palette for every simplex. -/
def full (ω : Palette M) (V : Type*) : Choice ω V :=
  ⟨fun _ => ω.obj, fun _ => ω.hom, fun _ => subset_rfl, fun _ _ _ _ => subset_rfl⟩

omit [IsAlgClosed k] in
/-- The whole palette of a skeleton is a complete choice. -/
theorem isComplete_full_ofSkeleton (h : M.IsPrefusion k) (Ω : Skeleton M) :
    (full (ofSkeleton h Ω) V).IsComplete :=
  ⟨fun _ _ => Ω.existsUnique_obj, fun _ _ _ _ _ _ hA _ hX _ hY _ hf =>
    Ω.existsUnique_hom _ hA hX hY hf⟩

end DouglasReutter.Locality
