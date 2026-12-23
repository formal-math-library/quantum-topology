/-
Signed complexes under changes of the order of the vertices.
-/
import Canon.Lemmas.DouglasReutter.Locality.Sum
import Canon.Bridge.Proofs.CraneYetter.Moves.Oriented
import Mathlib.GroupTheory.Perm.Basic

/-!
# Changes of the order of the vertices

A renaming of the vertices changes the sign of a 4-simplex by the sign of the permutation that
it makes on it.  Invariance of the sums under exchanges of two consecutive numbers gives
invariance, up to a new choice of representatives, under renamings that take any finitely many
vertices to any others.

* `DouglasReutter.Locality.permSign`, `DouglasReutter.Locality.relabelSign`: the signs.
* `DouglasReutter.Locality.IsClosedSigned`, `DouglasReutter.Locality.facesOf`: closed signed
  4-simplices and the complex with isolated points on them.
* `DouglasReutter.Locality.IsTranspositionInvariant`: the hypothesis on consecutive numbers.
* `DouglasReutter.Locality.exists_isReorderable_eqOn`: general renamings.
-/

open Canon.Pachner

namespace DouglasReutter.Locality

section Signs

variable {V W X : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder X]

/-- The sign of the permutation that the map `ρ` makes on the vertices of `s` in their orders. -/
def permSign (ρ : V → W) (s : Finset V) : ℤˣ :=
  tupleSign (ρ ∘ s.orderEmbOfFin rfl)

/-- The sign on a set of a given size. -/
theorem permSign_eq (ρ : V → W) {s : Finset V} {n : ℕ} (hs : s.card = n) :
    permSign ρ s = tupleSign (ρ ∘ s.orderEmbOfFin hs) := by
  subst hs
  rfl

/-- An increasing tuple has sign one. -/
theorem tupleSign_of_strictMono {n : ℕ} {t : Fin n → V} (ht : StrictMono t) : tupleSign t = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ hj => if_pos (ht (Finset.mem_Ioi.1 hj))

/-- A map that is increasing on a set has sign one there. -/
theorem permSign_of_strictMonoOn {ρ : V → W} {s : Finset V} (h : StrictMonoOn ρ s) :
    permSign ρ s = 1 :=
  tupleSign_of_strictMono fun i j hij => h (Finset.orderEmbOfFin_mem s rfl i)
    (Finset.orderEmbOfFin_mem s rfl j) ((s.orderEmbOfFin rfl).strictMono hij)

/-- The sign of a composite. -/
theorem permSign_comp {g : W → X} {f : V → W} {s : Finset V}
    (hg : Set.InjOn g (s.image f : Finset W)) (hf : Set.InjOn f s) :
    permSign (g ∘ f) s = permSign g (s.image f) * permSign f s := by
  have hc : (s.image f).card = s.card := Finset.card_image_of_injOn hf
  rw [permSign_eq g hc, permSign, permSign]
  set e := s.orderEmbOfFin rfl
  set e' := (s.image f).orderEmbOfFin hc
  have hfe : Function.Injective (f ∘ e) := fun i j hij => e.injective
    (hf (Finset.orderEmbOfFin_mem s rfl i) (Finset.orderEmbOfFin_mem s rfl j) hij)
  obtain ⟨p, hp⟩ := exists_comp_eq hfe (g := e') (by
    rw [← Finset.image_image]
    simp [e, e'])
  have h1 : tupleSign (f ∘ e) = Equiv.Perm.sign p := by
    rw [← hp, tupleSign_comp e'.injective, tupleSign_of_strictMono e'.strictMono, mul_one]
  have hge : Function.Injective (g ∘ e') := fun i j hij => e'.injective
    (hg (Finset.orderEmbOfFin_mem _ hc i) (Finset.orderEmbOfFin_mem _ hc j) hij)
  rw [h1, show (g ∘ f) ∘ ⇑e = (g ∘ ⇑e') ∘ ⇑p by rw [Function.comp_assoc g e' p, hp]; rfl,
    tupleSign_comp hge, mul_comm]

/-- Removing a vertex changes the sign by the two parities of its position. -/
theorem permSign_erase {ρ : V → W} {t : Finset V} (hρ : Set.InjOn ρ t) {a : V} (ha : a ∈ t) :
    permSign ρ (t.erase a) =
      permSign ρ t * (-1) ^ (position t a + position (t.image ρ) (ρ a)) := by
  have hc : t.card = (t.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
  set r := (t.erase a).orderEmbOfFin rfl
  set e := t.orderEmbOfFin hc
  have hr : Finset.univ.image r = t.erase a := Finset.image_orderEmbOfFin_univ _ _
  have hcons : Function.Injective (Fin.cons a r : Fin ((t.erase a).card + 1) → V) :=
    Fin.cons_injective_iff.2 ⟨fun hm => by
      obtain ⟨i, hi⟩ := hm
      exact Finset.ne_of_mem_erase (Finset.orderEmbOfFin_mem (t.erase a) rfl i) hi, r.injective⟩
  obtain ⟨p, hp⟩ := exists_comp_eq hcons (g := e) (by
    rw [Finset.image_orderEmbOfFin_univ]
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.cons_zero,
      Fin.cons_succ]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [ha, Finset.mem_of_mem_erase (Finset.orderEmbOfFin_mem _ rfl i)]
    · intro hv
      rcases eq_or_ne v a with rfl | hva
      · exact Or.inl rfl
      · have : v ∈ Finset.univ.image r := hr.symm ▸ Finset.mem_erase.2 ⟨hva, hv⟩
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
        exact Or.inr ⟨i, hi⟩)
  have hsub : ↑(t.erase a) ⊆ (t : Set V) := Finset.coe_subset.2 (Finset.erase_subset a t)
  have hρr : Function.Injective (ρ ∘ r) := fun i j hij => r.injective
    (hρ (hsub (Finset.orderEmbOfFin_mem _ rfl i)) (hsub (Finset.orderEmbOfFin_mem _ rfl j)) hij)
  have hρa : ρ a ∉ Finset.univ.image (ρ ∘ r) := by
    rw [← Finset.image_image, hr, Finset.mem_image]
    rintro ⟨v, hv, hva⟩
    exact Finset.ne_of_mem_erase hv (hρ (hsub hv) ha hva)
  -- the sign of the listing with `a` in front, computed twice
  have h1 : (Equiv.Perm.sign p : ℤˣ) = (-1) ^ position t a := by
    have := congrArg tupleSign hp
    rwa [tupleSign_comp e.injective, tupleSign_of_strictMono e.strictMono, mul_one,
      tupleSign_cons r.injective (fun hm => Finset.notMem_erase a t (hr ▸ hm)),
      tupleSign_of_strictMono r.strictMono, mul_one, hr, Finset.insert_erase ha] at this
  have h2 : (-1) ^ position (t.image ρ) (ρ a) * permSign ρ (t.erase a) =
      Equiv.Perm.sign p * permSign ρ t := by
    have hρe : Function.Injective (ρ ∘ e) := fun i j hij => e.injective
      (hρ (Finset.orderEmbOfFin_mem t hc i) (Finset.orderEmbOfFin_mem t hc j) hij)
    rw [permSign_eq ρ hc, ← tupleSign_comp hρe, Function.comp_assoc, hp, Fin.comp_cons,
      tupleSign_cons hρr hρa, ← Finset.image_image, hr,
      ← Finset.image_insert, Finset.insert_erase ha]
    rfl
  calc permSign ρ (t.erase a)
      = (-1) ^ position (t.image ρ) (ρ a) *
          ((-1) ^ position (t.image ρ) (ρ a) * permSign ρ (t.erase a)) := by
        rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = _ := by rw [h2, h1, pow_add]; ac_rfl

/-- The signs of the renamed 4-simplices. -/
def relabelSign (π : Equiv.Perm V) (σ : Finset V → ℤˣ) (s : Finset V) : ℤˣ :=
  permSign π (s.image π.symm) * σ (s.image π.symm)

/-- The sign of a renamed simplex. -/
theorem relabelSign_image (π : Equiv.Perm V) (σ : Finset V → ℤˣ) (s : Finset V) :
    relabelSign π σ (s.image π) = permSign π s * σ s := by
  rw [relabelSign, Finset.image_image, Equiv.symm_comp_self, Finset.image_id]

/-- Signs of composites. -/
theorem relabelSign_mul (π₁ π₂ : Equiv.Perm V) (σ : Finset V → ℤˣ) :
    relabelSign π₂ (relabelSign π₁ σ) = relabelSign (π₂ * π₁) σ := by
  funext s
  obtain ⟨s, rfl⟩ : ∃ r : Finset V, r.image (π₂ * π₁) = s :=
    ⟨s.image (π₂ * π₁).symm, by rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]⟩
  rw [relabelSign_image, Equiv.Perm.coe_mul,
    permSign_comp π₂.injective.injOn π₁.injective.injOn, ← Finset.image_image,
    relabelSign_image, relabelSign_image]
  ac_rfl

/-- The identity keeps the signs. -/
theorem relabelSign_one (σ : Finset V → ℤˣ) : relabelSign (1 : Equiv.Perm V) σ = σ := by
  funext s
  have h := relabelSign_image (1 : Equiv.Perm V) σ s
  rwa [Equiv.Perm.coe_one, Finset.image_id, permSign_of_strictMonoOn (strictMono_id.strictMonoOn _),
    one_mul] at h

/-- Closed signed 4-simplices: two on each tetrahedron, inducing opposite signs. -/
structure IsClosedSigned (F : Finset (Finset V)) (σ : Finset V → ℤˣ) : Prop where
  /-- A 4-simplex has five vertices. -/
  card_eq : ∀ f ∈ F, f.card = 5
  /-- A tetrahedron lies in two 4-simplices. -/
  tetrahedron : ∀ τ : Finset V, τ.card = 4 → ∀ f ∈ F, τ ⊆ f →
    (F.filter fun g => τ ⊆ g).card = 2
  /-- The two induce opposite signs on it. -/
  coherent : IsCoherent F σ

/-- Coherent pseudo-manifolds are closed. -/
theorem IsClosedSigned.of_isPseudoFacets {F : Finset (Finset V)} {σ : Finset V → ℤˣ}
    (h : IsPseudoFacets F) (hσ : IsCoherent F σ) : IsClosedSigned F σ :=
  ⟨h.card_eq, h.tetrahedron, hσ⟩

/-- Renamed closed signed 4-simplices are closed. -/
theorem IsClosedSigned.image {F : Finset (Finset V)} {σ : Finset V → ℤˣ}
    (h : IsClosedSigned F σ) (π : Equiv.Perm V) :
    IsClosedSigned (F.image (Finset.image π)) (relabelSign π σ) := by
  have himg := Finset.image_injective π.injective
  have hpre : ∀ s : Finset V, ∃ r : Finset V, r.image π = s := fun s =>
    ⟨s.image π.symm, by rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]⟩
  refine ⟨fun f hf => ?_, fun τ hτ f hf hτf => ?_, fun τ a b ha hb hab haF hbF => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hf
    rw [Finset.card_image_of_injective _ π.injective, h.card_eq r hr]
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨q, rfl⟩ := hpre τ
    rw [Finset.card_image_of_injective _ π.injective] at hτ
    rw [Finset.image_subset_image_iff π.injective] at hτf
    rw [Finset.filter_image, Finset.card_image_of_injective _ himg]
    simp only [Finset.image_subset_image_iff π.injective]
    exact h.tetrahedron q hτ r hr hτf
  · obtain ⟨q, rfl⟩ := hpre τ
    obtain ⟨a, rfl⟩ := π.surjective a
    obtain ⟨b, rfl⟩ := π.surjective b
    rw [← Finset.image_insert, himg.mem_finset_image] at haF hbF
    rw [π.injective.mem_finset_image] at ha hb
    have key : ∀ x, x ∉ q → faceSign (relabelSign π σ) (insert (π x) (q.image π)) (π x) =
        permSign π q * faceSign σ (insert x q) x := fun x hx => by
      have he := permSign_erase (ρ := π) π.injective.injOn (Finset.mem_insert_self x q)
      rw [Finset.erase_insert hx] at he
      rw [faceSign, faceSign, ← Finset.image_insert, relabelSign_image, he, pow_add]
      calc permSign π (insert x q) * σ (insert x q) *
            (-1) ^ position ((insert x q).image π) (π x)
          = permSign π (insert x q) * (((-1) ^ position (insert x q) x) *
              ((-1) ^ position (insert x q) x)) * σ (insert x q) *
              (-1) ^ position ((insert x q).image π) (π x) := by
            rw [Int.units_mul_self, mul_one]
        _ = _ := by ac_rfl
    rw [key a ha, key b hb, h.coherent q a b ha hb (ne_of_apply_ne π hab) haF hbF, mul_neg]

/-- The faces of the 4-simplices `F` and the points `S`, with the empty face. -/
def facesOf (F : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  insert ∅ (F.biUnion Finset.powerset ∪ S.image fun z => {z})

/-- Membership in the faces. -/
theorem mem_facesOf {F : Finset (Finset V)} {S : Finset V} {t : Finset V} :
    t ∈ facesOf F S ↔ (t = ∅ ∨ ∃ f ∈ F, t ⊆ f) ∨ ∃ z ∈ S, {z} = t := by
  simp [facesOf, or_assoc]

/-- Renamed faces. -/
theorem facesOf_image (g : V → W) (F : Finset (Finset V)) (S : Finset V) :
    facesOf (F.image (Finset.image g)) (S.image g) = (facesOf F S).image (Finset.image g) := by
  ext t
  simp only [mem_facesOf, Finset.mem_image]
  constructor
  · rintro ((rfl | ⟨_, ⟨f, hf, rfl⟩, ht⟩) | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    · exact ⟨∅, Or.inl (Or.inl rfl), Finset.image_empty g⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 ht
      exact ⟨r, Or.inl (Or.inr ⟨f, hf, hr⟩), rfl⟩
    · exact ⟨{z}, Or.inr ⟨z, hz, rfl⟩, Finset.image_singleton g z⟩
  · rintro ⟨_, (rfl | ⟨f, hf, ht⟩) | ⟨z, hz, rfl⟩, rfl⟩
    · exact Or.inl (Or.inl (Finset.image_empty g))
    · exact Or.inl (Or.inr ⟨_, ⟨f, hf, rfl⟩, Finset.image_subset_image ht⟩)
    · exact Or.inr ⟨g z, ⟨z, hz, rfl⟩, (Finset.image_singleton g z).symm⟩

end Signs

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {ω : Palette M}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S' : Pivotal P)

section Basic

variable {V : Type*} [LinearOrder V] (R : Choice ω V) {σ τ : Finset V → ℤˣ}

/-- The empty face does not count. -/
theorem complexSum_insert_empty (D : Finset (Finset V)) (f₀ : Finset V → Label ω k) :
    complexSum h S' R σ (insert ∅ D) f₀ = complexSum h S' R σ D f₀ := by
  by_cases hD : (∅ : Finset V) ∈ D
  · rw [Finset.insert_eq_of_mem hD]
  rw [complexSum, labelled, Finset.filter_insert, if_neg (by simp)]
  refine sumOver_congr fun f _ => ?_
  rw [Finset.prod_insert hD]
  exact (congrArg (· * _) (by simp [weight])).trans (one_mul _)

/-- A sum sees the signs of its 4-simplices only. -/
theorem complexSum_congr_sign {D : Finset (Finset V)} (hσ : ∀ s ∈ D, s.card = 5 → σ s = τ s)
    (f₀ : Finset V → Label ω k) : complexSum h S' R σ D f₀ = complexSum h S' R τ D f₀ :=
  sumOver_congr fun _ _ => Finset.prod_congr rfl fun s hs =>
    weight_congr h S' R (fun _ _ _ _ => rfl) (hσ s hs)

/-- In a complex the labels outside do not matter. -/
theorem complexSum_eq_of_lower {D : Finset (Finset V)}
    (hD : ∀ s ∈ D, ∀ t ⊆ s, 2 ≤ t.card → t.card ≤ 4 → t ∈ D) (f₀ f₁ : Finset V → Label ω k) :
    complexSum h S' R σ D f₀ = complexSum h S' R σ D f₁ := by
  refine finsum_congr fun g => Finset.prod_congr rfl fun s hs =>
    weight_congr h S' R (fun t ht h2 h4 => ?_) fun _ => rfl
  have hm : t ∈ labelled D := Finset.mem_filter.2 ⟨hD s hs t ht h2 h4, h2, h4⟩
  simp only [dif_pos hm]

/-- The faces of 4-simplices and points form a complex. -/
theorem complexSum_facesOf_eq (F : Finset (Finset V)) (S : Finset V)
    (f₀ f₁ : Finset V → Label ω k) :
    complexSum h S' R σ (facesOf F S) f₀ = complexSum h S' R σ (facesOf F S) f₁ := by
  refine complexSum_eq_of_lower h S' R (fun s hs t hts h2 _ => mem_facesOf.2 ?_) f₀ f₁
  rcases mem_facesOf.1 hs with (rfl | ⟨f, hf, hsf⟩) | ⟨z, -, rfl⟩
  · simp [Finset.subset_empty.1 hts] at h2
  · exact Or.inl (Or.inr ⟨f, hf, hts.trans hsf⟩)
  · have := Finset.card_le_card hts
    simp at this
    omega

end Basic

/-- Finitely many simplices and points lie below some number. -/
theorem exists_subset_range (F : Finset (Finset ℕ)) (S : Finset ℕ) :
    ∃ N, (∀ f ∈ F, f ⊆ Finset.range N) ∧ S ⊆ Finset.range N :=
  ⟨(F.biUnion id ∪ S).sup id + 1,
    fun _ hf _ hx => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, hf, hx⟩)))),
    fun _ hx => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id)
      (Finset.mem_union_right _ hx)))⟩

/-- Renaming the vertices by `π` keeps the sums over closed signed complexes on the numbers
below any bound, up to a complete choice of representatives that depends on the bound only. -/
def IsReorderable (π : Equiv.Perm ℕ) : Prop :=
  ∀ (N : ℕ) (ρ : Palette M) (R : Choice ρ ℕ), R.IsComplete →
    ∃ (ρ' : Palette M) (R' : Choice ρ' ℕ), R'.IsComplete ∧
      ∀ (F : Finset (Finset ℕ)) (S : Finset ℕ) (σ : Finset ℕ → ℤˣ), IsClosedSigned F σ →
        (∀ f ∈ F, f ⊆ Finset.range N) → S ⊆ Finset.range N → ∀ (f₀ : Finset ℕ → Label ρ k) (f₁ : Finset ℕ → Label ρ' k),
          complexSum h S' R σ (facesOf F S) f₀ =
            complexSum h S' R' (relabelSign π σ)
              (facesOf (F.image (Finset.image π)) (S.image π)) f₁

/-- **Transposition invariance**: exchanging two consecutive numbers is a reordering. -/
def IsTranspositionInvariant : Prop :=
  ∀ a : ℕ, IsReorderable h S' (Equiv.swap a (a + 1))

/-- The identity is a reordering. -/
theorem isReorderable_one : IsReorderable h S' (1 : Equiv.Perm ℕ) := fun _ ρ R hR =>
  ⟨ρ, R, hR, fun F S σ _ _ _ f₀ f₁ => by
    rw [relabelSign_one, Equiv.Perm.coe_one, Finset.image_id,
      show Finset.image (id : ℕ → ℕ) = id from funext fun _ => Finset.image_id, Finset.image_id]
    exact complexSum_facesOf_eq h S' R F S f₀ f₁⟩

omit [IsAlgClosed k] in
/-- Complete choices of two palettes have labels together. -/
theorem nonempty_label_of_isComplete {ρ₀ : Palette M} {R : Choice ω ℕ} (hR : R.IsComplete)
    (l : Label ρ₀ k) : Nonempty (Label ω k) := by
  obtain ⟨A, hA⟩ : ∃ A : B, IsSimple A := by
    rcases l with a | ⟨A, X, Y, f⟩ | ⟨τ, -⟩
    · exact ⟨a.1, ρ₀.isSimple_of_mem a.2⟩
    · exact ⟨A, ρ₀.isSimple_of_mem (ρ₀.mem_obj_of_mem_hom f.2).1⟩
    · exact ⟨τ.o₀₁, ρ₀.isSimple_of_mem (ρ₀.mem_obj_of_mem_hom τ.t₀₁₂.2).1⟩
  obtain ⟨X, ⟨hX, -⟩, -⟩ := hR.1 {0, 1} rfl A hA
  exact ⟨.inl ⟨X, R.obj_subset _ hX⟩⟩

/-- Composites of reorderings are reorderings. -/
theorem IsReorderable.mul {π₁ π₂ : Equiv.Perm ℕ} (h₂ : IsReorderable h S' π₂)
    (h₁ : IsReorderable h S' π₁) :
    IsReorderable h S' (π₂ * π₁) := fun N ρ R hR => by
  obtain ⟨N', -, hN⟩ := exists_subset_range ∅ ((Finset.range N).image π₁)
  obtain ⟨ρ₁, R₁, hR₁, e₁⟩ := h₁ N ρ R hR
  obtain ⟨ρ₂, R₂, hR₂, e₂⟩ := h₂ N' ρ₁ R₁ hR₁
  refine ⟨ρ₂, R₂, hR₂, fun F S σ hF hFN hSN f₀ f₁ => ?_⟩
  obtain ⟨l⟩ := nonempty_label_of_isComplete (k := k) hR₁ (f₀ ∅)
  have hFN' : ∀ g ∈ F.image (Finset.image π₁), g ⊆ Finset.range N' := fun g hg => by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    exact (Finset.image_subset_image (hFN f hf)).trans hN
  rw [e₁ F S σ hF hFN hSN f₀ fun _ => l, e₂ _ _ _ (hF.image π₁) hFN'
    ((Finset.image_subset_image hSN).trans hN) (fun _ => l) f₁, relabelSign_mul]
  have himg : Finset.image π₂ ∘ Finset.image π₁ = Finset.image (⇑π₂ ∘ ⇑π₁) :=
    funext fun _ => Finset.image_image
  rw [Finset.image_image, Finset.image_image, himg, Equiv.Perm.coe_mul]

/-- Exchanges of consecutive numbers generate all exchanges. -/
theorem isReorderable_swap (hT : IsTranspositionInvariant h S') (a b : ℕ) :
    IsReorderable h S' (Equiv.swap a b) := by
  suffices ∀ a n, IsReorderable h S' (Equiv.swap a (a + n)) by
    rcases le_total a b with hab | hba
    · simpa [Nat.add_sub_cancel' hab] using this a (b - a)
    · rw [Equiv.swap_comm]
      simpa [Nat.add_sub_cancel' hba] using this b (a - b)
  intro a n
  induction n with
  | zero =>
    rw [add_zero, Equiv.swap_self]
    exact isReorderable_one h S'
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hT a
    have hconj : Equiv.swap (a + n) (a + (n + 1)) * Equiv.swap a (a + n) *
        Equiv.swap (a + n) (a + (n + 1)) = Equiv.swap a (a + (n + 1)) := by
      rw [Equiv.swap_comm a (a + (n + 1))]
      exact Equiv.swap_mul_swap_mul_swap (by omega) (by omega)
    have hs := hT (a + n)
    rw [← hconj]
    exact (hs.mul h S' ih).mul h S' hs

/-- **Finitely many vertices can be taken anywhere by a reordering.** -/
theorem exists_isReorderable_eqOn (hT : IsTranspositionInvariant h S') {ι : Type*} [DecidableEq ι]
    {T : Finset ι}
    {f g : ι → ℕ} (hf : Set.InjOn f T) (hg : Set.InjOn g T) :
    ∃ π : Equiv.Perm ℕ, IsReorderable h S' π ∧ ∀ x ∈ T, π (f x) = g x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, isReorderable_one h S', by simp⟩
  | insert x T hx ih =>
    rw [Finset.coe_insert, Set.injOn_insert (Finset.mem_coe.not.2 hx)] at hf hg
    obtain ⟨π, hπ, he⟩ := ih hf.1 hg.1
    refine ⟨Equiv.swap (π (f x)) (g x) * π,
      (isReorderable_swap h S' hT _ _).mul h S' hπ, fun y hy => ?_⟩
    rw [Equiv.Perm.mul_apply]
    obtain rfl | hy := Finset.mem_insert.1 hy
    · exact Equiv.swap_apply_left _ _
    · rw [he y hy, Equiv.swap_apply_of_ne_of_ne]
      · intro e
        rw [← he y hy] at e
        exact hf.2 ⟨y, hy, π.injective e⟩
      · intro e
        exact hg.2 ⟨y, hy, e⟩

end DouglasReutter.Locality
