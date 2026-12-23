/-
Caps, cups and new pairs at a place of a list of bands.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Slides
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafMoves

/-!
# Pairs at a place

A morphism from the product of a list of bands may begin with a cap on two neighbours, one to
such a product end with a cup, and one between two products put a new pair at a place.  These
places shift under bands put in front, and they absorb or pass twists.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.HasCapAt`, `HasCupAt`, `PutsPairAt`.

## Main results

* `FiniteTypeFoundations.LinkedRings.HasCapAt.absorbs`, `HasCupAt.absorbs`: twists of a strand
  with both ends of the pair.
* `FiniteTypeFoundations.LinkedRings.PutsPairAt.braidMap_twists`: twists pass a new pair.
* `FiniteTypeFoundations.LinkedRings.hasCapAt_capsList`, `putsPairAt_splitArc`: the legs of rows.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `K` begins with a cap on the bands at `M` and `M + 1`. -/
def HasCapAt {P : List C} {X : C} (K : prodList P ⟶ X) (M : ℕ) : Prop :=
  ∃ (A B : List C) (a b : C) (ψ : prodList [a, b] ⟶ 𝟙_ C) (k : prodList (A ++ 𝟙_ C :: B) ⟶ X)
    (h : P = A ++ ([a, b] ++ B)),
    A.length = M ∧ K = eqToHom (congrArg prodList h) ≫ outOfBlock A [a, b] B ψ ≫ k

/-- `K` ends with a cup on the bands at `M` and `M + 1`. -/
def HasCupAt {P : List C} {X : C} (K : X ⟶ prodList P) (M : ℕ) : Prop :=
  ∃ (A B : List C) (a b : C) (φ : 𝟙_ C ⟶ prodList [a, b]) (k : X ⟶ prodList (A ++ 𝟙_ C :: B))
    (h : P = A ++ ([a, b] ++ B)),
    A.length = M ∧ K = k ≫ intoBlock A [a, b] B φ ≫ eqToHom (congrArg prodList h.symm)

/-- `K` puts a new pair of bands at the places `M` and `M + 1`. -/
def PutsPairAt {P P' : List C} (K : prodList P ⟶ prodList P') (M : ℕ) : Prop :=
  ∃ (A B : List C) (a b : C) (φ : 𝟙_ C ⟶ prodList [a, b]) (h : A ++ ([] ++ B) = P)
    (h' : P' = A ++ ([a, b] ++ B)), A.length = M ∧
      intoBlock A [] B (𝟙 (𝟙_ C)) ≫ eqToHom (congrArg prodList h) ≫ K ≫
        eqToHom (congrArg prodList h') = intoBlock A [a, b] B φ

omit [BraidedCategory C] in
/-- Beside a band in front. -/
theorem intoBlock_cons (c : C) (A P B : List C) {a : C} (φ : a ⟶ prodList P) :
    intoBlock (c :: A) P B φ = c ◁ intoBlock A P B φ := by
  show ((c ◁ (appendIso A (a :: B)).inv) ≫ (α_ c (prodList A) _).inv) ≫
      (c ⊗ prodList A) ◁ (φ ▷ prodList B ≫ (appendIso P B).hom) ≫
      ((α_ c (prodList A) _).hom ≫ c ◁ (appendIso A (P ++ B)).hom) = _
  dsimp only [intoBlock]
  monoidal

omit [BraidedCategory C] in
/-- Beside a band in front. -/
theorem outOfBlock_cons (c : C) (A P B : List C) {a : C} (ψ : prodList P ⟶ a) :
    outOfBlock (c :: A) P B ψ = c ◁ outOfBlock A P B ψ := by
  show ((c ◁ (appendIso A (P ++ B)).inv) ≫ (α_ c (prodList A) _).inv) ≫
      (c ⊗ prodList A) ◁ ((appendIso P B).inv ≫ ψ ▷ prodList B) ≫
      ((α_ c (prodList A) _).hom ≫ c ◁ (appendIso A (a :: B)).hom) = _
  dsimp only [outOfBlock]
  monoidal

omit [BraidedCategory C] in
/-- A cap stays a cap before a further morphism. -/
theorem HasCapAt.comp {P : List C} {X Y : C} {K : prodList P ⟶ X} {M : ℕ} (h : HasCapAt K M)
    (f : X ⟶ Y) : HasCapAt (K ≫ f) M := by
  obtain ⟨A, B, a, b, ψ, k, rfl, hA, rfl⟩ := h
  exact ⟨A, B, a, b, ψ, k ≫ f, rfl, hA, by simp⟩

omit [BraidedCategory C] in
/-- A cap beside a band in front. -/
theorem HasCapAt.cons {P : List C} {X : C} {K : prodList P ⟶ X} {M : ℕ} (h : HasCapAt K M)
    (c : C) : HasCapAt (P := c :: P) (c ◁ K) (M + 1) := by
  obtain ⟨A, B, a, b, ψ, k, rfl, hA, rfl⟩ := h
  refine ⟨c :: A, B, a, b, ψ, c ◁ k, rfl, by simp [hA], ?_⟩
  rw [outOfBlock_cons]
  simp only [eqToHom_refl, Category.id_comp]
  exact MonoidalCategory.whiskerLeft_comp _ _ _

omit [BraidedCategory C] in
/-- A cap beside bands in front. -/
theorem HasCapAt.append {R : List C} {X : C} {K : prodList R ⟶ X} {M : ℕ} (h : HasCapAt K M) :
    ∀ L : List C, HasCapAt ((appendIso L R).inv ≫ prodList L ◁ K) (L.length + M)
  | [] => by
    have h' := h.comp (λ_ X).inv
    rw [List.length_nil, Nat.zero_add]
    refine (congrArg (fun f => HasCapAt f M) ?_).mp h'
    show K ≫ (λ_ X).inv = (λ_ (prodList R)).inv ≫ 𝟙_ C ◁ K
    simp
  | c :: L => by
    have h' := ((h.append L).cons c).comp (α_ c (prodList L) X).inv
    rw [show (c :: L).length + M = L.length + M + 1 by simp only [List.length_cons]; omega]
    refine (congrArg (fun f => HasCapAt (P := c :: (L ++ R)) f _) ?_).mp h'
    show c ◁ ((appendIso L R).inv ≫ prodList L ◁ K) ≫ (α_ c (prodList L) X).inv =
      (c ◁ (appendIso L R).inv ≫ (α_ c (prodList L) (prodList R)).inv) ≫ (c ⊗ prodList L) ◁ K
    monoidal

omit [BraidedCategory C] in
/-- A cup stays a cup after a further morphism. -/
theorem HasCupAt.comp {P : List C} {X Y : C} {K : X ⟶ prodList P} {M : ℕ} (h : HasCupAt K M)
    (f : Y ⟶ X) : HasCupAt (f ≫ K) M := by
  obtain ⟨A, B, a, b, φ, k, rfl, hA, rfl⟩ := h
  exact ⟨A, B, a, b, φ, f ≫ k, rfl, hA, by simp⟩

omit [BraidedCategory C] in
/-- A cup beside a band in front. -/
theorem HasCupAt.cons {P : List C} {X : C} {K : X ⟶ prodList P} {M : ℕ} (h : HasCupAt K M)
    (c : C) : HasCupAt (P := c :: P) (c ◁ K) (M + 1) := by
  obtain ⟨A, B, a, b, φ, k, rfl, hA, rfl⟩ := h
  refine ⟨c :: A, B, a, b, φ, c ◁ k, rfl, by simp [hA], ?_⟩
  erw [intoBlock_cons c A [a, b] B φ]
  simp only [eqToHom_refl, Category.comp_id]
  erw [Category.comp_id]
  exact MonoidalCategory.whiskerLeft_comp c k (intoBlock A [a, b] B φ)

omit [BraidedCategory C] in
/-- A cup beside bands in front. -/
theorem HasCupAt.append {R : List C} {X : C} {K : X ⟶ prodList R} {M : ℕ} (h : HasCupAt K M) :
    ∀ L : List C, HasCupAt (prodList L ◁ K ≫ (appendIso L R).hom) (L.length + M)
  | [] => by
    have h' := h.comp (λ_ X).hom
    rw [List.length_nil, Nat.zero_add]
    refine (congrArg (fun f => HasCupAt f M) ?_).mp h'
    show (λ_ X).hom ≫ K = 𝟙_ C ◁ K ≫ (λ_ (prodList R)).hom
    simp
  | c :: L => by
    have h' := ((h.append L).cons c).comp (α_ c (prodList L) X).hom
    rw [show (c :: L).length + M = L.length + M + 1 by simp only [List.length_cons]; omega]
    refine (congrArg (fun f => HasCupAt (P := c :: (L ++ R)) f _) ?_).mp h'
    show (α_ c (prodList L) X).hom ≫ c ◁ (prodList L ◁ K ≫ (appendIso L R).hom) =
      (c ⊗ prodList L) ◁ K ≫ ((α_ c (prodList L) (prodList R)).hom ≫ c ◁ (appendIso L R).hom)
    monoidal

omit [BraidedCategory C] in
/-- A new pair beside a band in front. -/
theorem PutsPairAt.cons {P P' : List C} {K : prodList P ⟶ prodList P'} {M : ℕ}
    (h : PutsPairAt K M) (c : C) : PutsPairAt (P := c :: P) (P' := c :: P') (c ◁ K) (M + 1) := by
  obtain ⟨A, B, a, b, φ, rfl, rfl, hA, e⟩ := h
  refine ⟨c :: A, B, a, b, φ, rfl, rfl, by simp [hA], ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e ⊢
  erw [intoBlock_cons c A [] B, intoBlock_cons c A [a, b] B φ, ← e, Category.comp_id]
  exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm

omit [BraidedCategory C] in
/-- A new pair beside bands in front. -/
theorem PutsPairAt.append {R R' : List C} {K : prodList R ⟶ prodList R'} {M : ℕ}
    (h : PutsPairAt K M) : ∀ L : List C,
    PutsPairAt ((appendIso L R).inv ≫ prodList L ◁ K ≫ (appendIso L R').hom) (L.length + M)
  | [] => by
    rw [List.length_nil, Nat.zero_add]
    refine (congrArg (fun f => PutsPairAt f M) ?_).mp h
    show K = (λ_ (prodList R)).inv ≫ 𝟙_ C ◁ K ≫ (λ_ (prodList R')).hom
    simp
  | c :: L => by
    rw [show (c :: L).length + M = L.length + M + 1 by simp only [List.length_cons]; omega]
    refine (congrArg (fun f => PutsPairAt (P := c :: (L ++ R)) (P' := c :: (L ++ R')) f _) ?_).mp
      ((h.append L).cons c)
    show c ◁ ((appendIso L R).inv ≫ prodList L ◁ K ≫ (appendIso L R').hom) =
      (c ◁ (appendIso L R).inv ≫ (α_ c (prodList L) (prodList R)).inv) ≫ (c ⊗ prodList L) ◁ K ≫
        ((α_ c (prodList L) (prodList R')).hom ≫ c ◁ (appendIso L R').hom)
    monoidal

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] in
/-- The doubled twist of two neighbours with a third strand. -/
theorem exists_doubleAt_eq_pair {n : ℕ} {u v w : Fin (n + 1)} (huv : v.val = u.val + 1)
    (hu : w ≠ u) (hv : w ≠ v) :
    ∃ (M : Fin n) (x : Fin n), M.val = u.val ∧
      doubleAt M (pureA x M) = pureA u w * pureA v w := by
  have hM : u.val < n := by omega
  have hwu : w.val ≠ u.val := fun e => hu (Fin.ext e)
  have hwv : w.val ≠ u.val + 1 := fun e => hv (Fin.ext (by omega))
  set M : Fin n := ⟨u.val, hM⟩ with hMdef
  have eu : u = M.castSucc := Fin.ext (by simp [M])
  have ev' : v = M.succ := Fin.ext (by simp [M, huv])
  rcases lt_or_gt_of_ne hwu with h | h
  · refine ⟨M, ⟨w.val, by omega⟩, rfl, Subtype.ext ?_⟩
    rw [coe_doubleAt]
    show doubled M (PureBraidGroup.A _ M) = _
    rw [doubled_A_right (p := M) (s := ⟨w.val, by omega⟩) (Fin.lt_def.2 h), show pureA u w = pureA M.castSucc w from
      congrArg (pureA · w) eu, show pureA v w = pureA M.succ w from congrArg (pureA · w) ev']
    simp only [Subgroup.coe_mul]
    rw [show (Fin.castSucc (⟨w.val, by omega⟩ : Fin n)) = w from rfl,
      PureBraidGroup.A_symm w, PureBraidGroup.A_symm w]
    rfl
  · refine ⟨M, ⟨w.val - 1, by omega⟩, rfl, Subtype.ext ?_⟩
    rw [coe_doubleAt]
    show doubled M (PureBraidGroup.A _ M) = _
    rw [PureBraidGroup.A_symm, doubled_A_left (Fin.lt_def.2 (show u.val < w.val - 1 + 0 by omega)),
      show pureA u w = pureA M.castSucc w from congrArg (pureA · w) eu,
      show pureA v w = pureA M.succ w from congrArg (pureA · w) ev']
    simp only [Subgroup.coe_mul]
    rw [show (Fin.succ (⟨w.val - 1, by omega⟩ : Fin n)) = w from Fin.ext (by simp; omega)]
    rfl

/-- A braid that a morphism after it absorbs does so with every exponent. -/
theorem braidMap_zpow_comp {N : ℕ} {P : List C} (hP : P.length = N) {X : C}
    {K : prodList P ⟶ X} {d : ↥(PureBraidGroup N)} (h : braidMap P hP d ≫ K = K) (e : ℤ) :
    braidMap P hP (d ^ e) ≫ K = K := by
  let S : Subgroup ↥(PureBraidGroup N) :=
    { carrier := {z | braidMap P hP z ≫ K = K}
      one_mem' := by simp [braidMap_one]
      mul_mem' := fun {a b} ha hb => by
        show braidMap P hP (a * b) ≫ K = K
        rw [braidMap_mul, Category.assoc, ha, hb]
      inv_mem' := fun {a} ha => by
        show braidMap P hP a⁻¹ ≫ K = K
        conv_lhs => rw [← ha]
        rw [← Category.assoc, ← braidMap_mul, mul_inv_cancel, braidMap_one, Category.id_comp] }
  exact S.zpow_mem (show d ∈ S from h) e

/-- A braid that a morphism before it absorbs does so with every exponent. -/
theorem comp_braidMap_zpow {N : ℕ} {P : List C} (hP : P.length = N) {X : C}
    {K : X ⟶ prodList P} {d : ↥(PureBraidGroup N)} (h : K ≫ braidMap P hP d = K) (e : ℤ) :
    K ≫ braidMap P hP (d ^ e) = K := by
  let S : Subgroup ↥(PureBraidGroup N) :=
    { carrier := {z | K ≫ braidMap P hP z = K}
      one_mem' := by simp [braidMap_one]
      mul_mem' := fun {a b} ha hb => by
        show K ≫ braidMap P hP (a * b) = K
        rw [braidMap_mul, ← Category.assoc, hb, ha]
      inv_mem' := fun {a} ha => by
        show K ≫ braidMap P hP a⁻¹ = K
        conv_lhs => rw [← ha]
        rw [Category.assoc, ← braidMap_mul, inv_mul_cancel, braidMap_one, Category.comp_id] }
  exact S.zpow_mem (show d ∈ S from h) e

/-- **A cap absorbs the twists of a strand with both its ends.** -/
theorem HasCapAt.absorbs {P : List C} {X : C} {K : prodList P ⟶ X} {M N : ℕ} (h : HasCapAt K M)
    (hP : P.length = N) {u v w : Fin N} (hu : u.val = M) (hv : v.val = M + 1) (hwu : w ≠ u)
    (hwv : w ≠ v) (e : ℤ) : braidMap P hP ((pureA u w * pureA v w) ^ e) ≫ K = K := by
  obtain ⟨A, B, a, b, ψ, k, rfl, hA, rfl⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := u.isLt; omega⟩
  obtain ⟨m, x, hm, hd⟩ := exists_doubleAt_eq_pair (by omega : v.val = u.val + 1) hwu hwv
  refine braidMap_zpow_comp hP ?_ e
  have hn : (A ++ 𝟙_ C :: B).length = n := by simp at hP ⊢; omega
  rw [← hd]
  simp only [eqToHom_refl, Category.id_comp, ← Category.assoc]
  rw [doubleAt_pureA_outOfPair ψ hn hP (by omega) x]

/-- **A cup absorbs the twists of a strand with both its ends.** -/
theorem HasCupAt.absorbs {P : List C} {X : C} {K : X ⟶ prodList P} {M N : ℕ} (h : HasCupAt K M)
    (hP : P.length = N) {u v w : Fin N} (hu : u.val = M) (hv : v.val = M + 1) (hwu : w ≠ u)
    (hwv : w ≠ v) (e : ℤ) : K ≫ braidMap P hP ((pureA u w * pureA v w) ^ e) = K := by
  obtain ⟨A, B, a, b, φ, k, rfl, hA, rfl⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := u.isLt; omega⟩
  obtain ⟨m, x, hm, hd⟩ := exists_doubleAt_eq_pair (by omega : v.val = u.val + 1) hwu hwv
  refine comp_braidMap_zpow hP ?_ e
  have hn : (A ++ 𝟙_ C :: B).length = n := by simp at hP ⊢; omega
  rw [← hd]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc]
  rw [intoPair_doubleAt_pureA φ hn hP (by omega) x]

/-- **Twists pass a new pair**, their places moved. -/
theorem PutsPairAt.braidMap_twists {P P' : List C} {K : prodList P ⟶ prodList P'} {M N N' : ℕ}
    (h : PutsPairAt K M) (hP : P.length = N) (hP' : P'.length = N') {f : Fin N → Fin N'}
    (hf : ∀ x, (f x).val = if x.val < M then x.val else x.val + 2)
    (l : List (Fin N × Fin N × Bool)) :
    braidMap P hP (twists l) ≫ K =
      K ≫ braidMap P' hP' (twists (l.map fun z => (f z.1, f z.2.1, z.2.2))) := by
  obtain ⟨A, B, a, b, φ, rfl, rfl, hA, e⟩ := h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  have hK : K = inv (intoBlock A [] B (𝟙 (𝟙_ C))) ≫ intoBlock A [a, b] B φ := by
    rw [← e, IsIso.inv_hom_id_assoc]
  obtain rfl : N' = N + 1 + 1 := by simp at hP hP' ⊢; omega
  have hn₁ : (A ++ 𝟙_ C :: B).length = N + 1 := by simp at hP ⊢; omega
  set m : Fin (N + 1) := ⟨M, by simp at hP; omega⟩ with hm
  have hlet : ∀ x y : Fin N, braidMap _ hP (pureA x y) ≫ K =
      K ≫ braidMap _ hP' (pureA (f x) (f y)) := fun x y => by
    have hfx : ∀ z : Fin N, m.castSucc.succAbove (m.succAbove z) = f z := fun z => Fin.ext (by
      have h₁ : (m.succAbove z : ℕ) = if z.val < M then z.val else z.val + 1 := by
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, m]
        split_ifs <;> simp
      rw [hf]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc] at h₁ ⊢
      split_ifs at h₁ ⊢ <;> simp_all
      all_goals omega)
    rw [hK, ← hfx x, ← hfx y]
    exact braidMap_pureA_insertPair φ hP hn₁ hP' (M := m) (by simp [m, hA]) x y
  induction l with
  | nil => simp [twists, braidMap_one]
  | cons z l ih =>
    obtain ⟨x, y, σ⟩ := z
    simp only [twists, List.map_cons, List.prod_cons] at ih ⊢
    rw [braidMap_mul, braidMap_mul, Category.assoc]
    have hz : braidMap _ hP (if σ then pureA x y else (pureA x y)⁻¹) ≫ K =
        K ≫ braidMap _ hP' (if σ then pureA (f x) (f y) else (pureA (f x) (f y))⁻¹) := by
      cases σ
      · exact braidMap_comm_inv hP hP' (hlet x y)
      · exact hlet x y
    rw [hz, ← Category.assoc, ih, Category.assoc]

variable {s s' : C}

omit [BraidedCategory C] in
/-- **The caps of a row are caps at the legs of each arc.** -/
theorem hasCapAt_capsList : ∀ {n : ℕ} (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)) (i : Fin n),
    HasCapAt ((legsIso s s' n).hom ≫ capsList κ) (2 * i.val)
  | n + 1, κ, ⟨0, _⟩ => by
    refine ⟨[], legsList s s' n, s, s', s ◁ (ρ_ s').hom ≫ κ 0,
      𝟙_ C ◁ ((legsIso s s' n).hom ≫ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom,
      rfl, rfl, ?_⟩
    show (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv) ≫
        ((κ 0 ⊗ₘ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom) =
      𝟙 _ ≫ ((λ_ _).inv ≫ 𝟙_ C ◁ (((s ◁ ((s' ◁ (λ_ _).inv) ≫ (α_ _ _ _).inv)) ≫ (α_ _ _ _).inv) ≫
        (s ◁ (ρ_ s').hom ≫ κ 0) ▷ prodList (legsList s s' n)) ≫ (λ_ _).hom) ≫
        𝟙_ C ◁ ((legsIso s s' n).hom ≫ capsList fun i => κ i.succ) ≫ (λ_ (𝟙_ C)).hom
    simp only [MonoidalCategory.tensorHom_def]
    obtain ⟨K, hK⟩ : ∃ K, K = capsList fun i => κ i.succ := ⟨_, rfl⟩
    rw [← hK]
    calc _ = 𝟙 _ ⊗≫ ((s ⊗ s') ◁ (legsIso s s' n).hom ≫ κ 0 ▷ arcsObj s s' n) ⊗≫
          𝟙_ C ◁ K ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  | n + 1, κ, ⟨i + 1, h⟩ => by
    have ih := ((hasCapAt_capsList (fun j => κ j.succ) ⟨i, by omega⟩).cons s').cons s
    have h' := ih.comp ((α_ s s' (𝟙_ C)).inv ≫ κ 0 ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom)
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    refine (congrArg (fun f => HasCapAt (P := legsList s s' (n + 1)) f _) ?_).mp h'
    show (s ◁ s' ◁ ((legsIso s s' n).hom ≫ capsList fun j => κ j.succ)) ≫ _ =
      (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv) ≫
        ((κ 0 ⊗ₘ capsList fun j => κ j.succ) ≫ (λ_ (𝟙_ C)).hom)
    simp only [MonoidalCategory.tensorHom_def']
    monoidal

omit [BraidedCategory C] in
/-- **A split arc puts a pair between its legs.** -/
theorem putsPairAt_splitArc (η' : 𝟙_ C ⟶ s' ⊗ s) : ∀ {n : ℕ} (i : Fin n),
    PutsPairAt ((legsIso s s' n).hom ≫ splitArc η' i ≫ (legsIso s s' (n + 1)).inv)
      (2 * i.val + 1)
  | n + 1, ⟨0, _⟩ => by
    refine ⟨[s], s' :: legsList s s' n, s', s, η' ≫ s' ◁ (ρ_ s).inv, rfl, rfl, rfl, ?_⟩
    have hI : ∀ {P : List C} (φ : 𝟙_ C ⟶ prodList P) (B : List C),
        intoBlock [s] P B φ = s ◁ (φ ▷ prodList B ≫ (appendIso P B).hom) := fun {P} φ B => by
      rw [intoBlock_cons]
      congr 1
      show (λ_ _).inv ≫ 𝟙_ C ◁ _ ≫ (λ_ _).hom = _
      monoidal
    erw [hI, hI, Category.id_comp, Category.comp_id]
    show (s ◁ (𝟙 (𝟙_ C) ▷ (s' ⊗ prodList (legsList s s' n)) ≫ (λ_ _).hom)) ≫
        ((s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv) ≫
        ((s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ arcsObj s s' n ⊗≫
          𝟙 ((s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' n))) ≫
        ((α_ s s' _).hom ≫ s ◁ s' ◁ ((α_ s s' _).hom ≫ s ◁ s' ◁ (legsIso s s' n).inv))) =
      s ◁ ((η' ≫ s' ◁ (ρ_ s).inv) ▷ (s' ⊗ prodList (legsList s s' n)) ≫
        ((α_ s' (s ⊗ 𝟙_ C) _).hom ≫ s' ◁ ((α_ s (𝟙_ C) _).hom ≫ s ◁ (λ_ _).hom)))
    calc _ = 𝟙 _ ⊗≫ ((s ⊗ s') ◁ (legsIso s s' n).hom ≫
          (s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ arcsObj s s' n) ⊗≫
          (s ⊗ s') ◁ (s ⊗ s') ◁ (legsIso s s' n).inv ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (s ◁ ((λ_ s').inv ≫ η' ▷ s')) ▷ prodList (legsList s s' n) ⊗≫
          (s ⊗ s') ◁ (s ⊗ s') ◁ ((legsIso s s' n).hom ≫ (legsIso s s' n).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  | n + 1, ⟨i + 1, h⟩ => by
    have ih := ((putsPairAt_splitArc η' (⟨i, by omega⟩ : Fin n)).cons s').cons s
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega]
    refine (congrArg (fun f => PutsPairAt (P := legsList s s' (n + 1))
      (P' := legsList s s' (n + 1 + 1)) f _) ?_).mp ih
    show _ = (s ◁ s' ◁ (legsIso s s' n).hom ≫ (α_ s s' _).inv) ≫
      (s ⊗ s') ◁ splitArc η' (⟨i, by omega⟩ : Fin n) ≫
      ((α_ s s' _).hom ≫ s ◁ s' ◁ (legsIso s s' (n + 1)).inv)
    monoidal

omit [BraidedCategory C] in
/-- A cup into a block, bands behind. -/
private theorem hasCupAt_intoBlock_append (R : List C) {a b : C} (φ : 𝟙_ C ⟶ prodList [a, b]) :
    ∀ A B : List C,
    HasCupAt (intoBlock A [a, b] B φ ▷ prodList R ≫ (appendIso (A ++ ([a, b] ++ B)) R).hom)
      A.length
  | [], B => by
    obtain ⟨φ, rfl⟩ : ∃ φ' : 𝟙_ C ⟶ a ⊗ (b ⊗ 𝟙_ C), φ' = φ := ⟨φ, rfl⟩
    refine ⟨[], B ++ R, a, b, φ,
      (α_ (𝟙_ C) (prodList B) (prodList R)).hom ≫ 𝟙_ C ◁ (appendIso B R).hom, rfl, rfl, ?_⟩
    show ((λ_ _).inv ≫ 𝟙_ C ◁ (φ ▷ prodList B ≫ ((α_ a (b ⊗ 𝟙_ C) (prodList B)).hom ≫
        a ◁ ((α_ b (𝟙_ C) (prodList B)).hom ≫ b ◁ (λ_ (prodList B)).hom))) ≫ (λ_ _).hom) ▷
          prodList R ≫ ((α_ a (b ⊗ prodList B) (prodList R)).hom ≫
            a ◁ ((α_ b (prodList B) (prodList R)).hom ≫ b ◁ (appendIso B R).hom)) =
      ((α_ (𝟙_ C) (prodList B) (prodList R)).hom ≫ 𝟙_ C ◁ (appendIso B R).hom) ≫
        ((λ_ _).inv ≫ 𝟙_ C ◁ (φ ▷ prodList (B ++ R) ≫
          ((α_ a (b ⊗ 𝟙_ C) (prodList (B ++ R))).hom ≫
            a ◁ ((α_ b (𝟙_ C) (prodList (B ++ R))).hom ≫ b ◁ (λ_ (prodList (B ++ R))).hom))) ≫
          (λ_ _).hom) ≫ 𝟙 _
    calc _ = 𝟙 _ ⊗≫ φ ▷ (prodList B ⊗ prodList R) ⊗≫ a ◁ b ◁ (appendIso B R).hom ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (φ ▷ (prodList B ⊗ prodList R) ≫
            (a ⊗ (b ⊗ 𝟙_ C)) ◁ (appendIso B R).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  | c :: A, B => by
    have h := ((hasCupAt_intoBlock_append R φ A B).cons c).comp
      (α_ c (prodList (A ++ 𝟙_ C :: B)) (prodList R)).hom
    refine (congrArg (fun f => HasCupAt (P := c :: (A ++ ([a, b] ++ B) ++ R)) f _) ?_).mp h
    show _ = intoBlock (c :: A) [a, b] B φ ▷ prodList R ≫
      ((α_ c (prodList (A ++ ([a, b] ++ B))) (prodList R)).hom ≫
        c ◁ (appendIso (A ++ ([a, b] ++ B)) R).hom)
    erw [intoBlock_cons c A [a, b] B φ]
    monoidal

omit [BraidedCategory C] in
/-- A cup with bands behind. -/
theorem HasCupAt.appendRight {P : List C} {X : C} {K : X ⟶ prodList P} {M : ℕ}
    (h : HasCupAt K M) (R : List C) :
    HasCupAt (K ▷ prodList R ≫ (appendIso P R).hom) M := by
  obtain ⟨A, B, a, b, φ, k, rfl, hA, rfl⟩ := h
  have h := (hasCupAt_intoBlock_append R φ A B).comp (k ▷ prodList R)
  rw [hA] at h
  simpa [Category.assoc] using h

omit [BraidedCategory C] in
/-- A cap out of a block, bands behind. -/
private theorem hasCapAt_outOfBlock_append (R : List C) {a b : C}
    (ψ : prodList [a, b] ⟶ 𝟙_ C) : ∀ A B : List C,
    HasCapAt ((appendIso (A ++ ([a, b] ++ B)) R).inv ≫ outOfBlock A [a, b] B ψ ▷ prodList R)
      A.length
  | [], B => by
    obtain ⟨ψ, rfl⟩ : ∃ ψ' : a ⊗ (b ⊗ 𝟙_ C) ⟶ 𝟙_ C, ψ' = ψ := ⟨ψ, rfl⟩
    refine ⟨[], B ++ R, a, b, ψ,
      𝟙_ C ◁ (appendIso B R).inv ≫ (α_ (𝟙_ C) (prodList B) (prodList R)).inv, rfl, rfl, ?_⟩
    show ((a ◁ (b ◁ (appendIso B R).inv ≫ (α_ b (prodList B) (prodList R)).inv)) ≫
        (α_ a (b ⊗ prodList B) (prodList R)).inv) ≫
      ((λ_ _).inv ≫ 𝟙_ C ◁ (((a ◁ ((b ◁ (λ_ (prodList B)).inv) ≫ (α_ b (𝟙_ C) (prodList B)).inv))
        ≫ (α_ a (b ⊗ 𝟙_ C) (prodList B)).inv) ≫ ψ ▷ prodList B) ≫ (λ_ _).hom) ▷ prodList R =
      𝟙 _ ≫ ((λ_ _).inv ≫ 𝟙_ C ◁ (((a ◁ ((b ◁ (λ_ (prodList (B ++ R))).inv) ≫
          (α_ b (𝟙_ C) (prodList (B ++ R))).inv)) ≫
          (α_ a (b ⊗ 𝟙_ C) (prodList (B ++ R))).inv) ≫ ψ ▷ prodList (B ++ R)) ≫ (λ_ _).hom) ≫
        𝟙_ C ◁ (appendIso B R).inv ≫ (α_ (𝟙_ C) (prodList B) (prodList R)).inv
    calc _ = 𝟙 _ ⊗≫ a ◁ b ◁ (appendIso B R).inv ⊗≫ ψ ▷ (prodList B ⊗ prodList R) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((a ⊗ (b ⊗ 𝟙_ C)) ◁ (appendIso B R).inv ≫
            ψ ▷ (prodList B ⊗ prodList R)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  | c :: A, B => by
    have h := ((hasCapAt_outOfBlock_append R ψ A B).cons c).comp
      (α_ c (prodList (A ++ 𝟙_ C :: B)) (prodList R)).inv
    refine (congrArg (fun f => HasCapAt (P := c :: (A ++ ([a, b] ++ B) ++ R)) f _) ?_).mp h
    show _ = (c ◁ (appendIso (A ++ ([a, b] ++ B)) R).inv ≫
      (α_ c (prodList (A ++ ([a, b] ++ B))) (prodList R)).inv) ≫
        outOfBlock (c :: A) [a, b] B ψ ▷ prodList R
    erw [outOfBlock_cons c A [a, b] B ψ]
    monoidal

omit [BraidedCategory C] in
/-- A cap with bands behind. -/
theorem HasCapAt.appendRight {P : List C} {X : C} {K : prodList P ⟶ X} {M : ℕ}
    (h : HasCapAt K M) (R : List C) :
    HasCapAt ((appendIso P R).inv ≫ K ▷ prodList R) M := by
  obtain ⟨A, B, a, b, ψ, k, rfl, hA, rfl⟩ := h
  have h := (hasCapAt_outOfBlock_append R ψ A B).comp (k ▷ prodList R)
  rw [hA] at h
  simpa [Category.assoc] using h

omit [BraidedCategory C] in
/-- **The cups of a row are cups at the legs of each arc.** -/
theorem hasCupAt_cupsMany (η : 𝟙_ C ⟶ s ⊗ s') : ∀ {n : ℕ} (i : Fin n),
    HasCupAt (cupsMany η n ≫ (legsIso s s' n).inv) (2 * i.val)
  | n + 1, ⟨0, _⟩ => by
    refine ⟨[], legsList s s' n, s, s', η ≫ s ◁ (ρ_ s').inv,
      (cupsMany η n ≫ (legsIso s s' n).inv) ≫ (λ_ _).inv, rfl, rfl, ?_⟩
    show ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η n)) ≫
        ((α_ s s' (arcsObj s s' n)).hom ≫ s ◁ s' ◁ (legsIso s s' n).inv) =
      ((cupsMany η n ≫ (legsIso s s' n).inv) ≫ (λ_ _).inv) ≫
        ((λ_ _).inv ≫ 𝟙_ C ◁ ((η ≫ s ◁ (ρ_ s').inv) ▷ prodList (legsList s s' n) ≫
          ((α_ s (s' ⊗ 𝟙_ C) _).hom ≫ s ◁ ((α_ s' (𝟙_ C) _).hom ≫ s' ◁ (λ_ _).hom))) ≫
            (λ_ _).hom) ≫ 𝟙 _
    obtain ⟨K, hK⟩ : ∃ K, K = cupsMany η n := ⟨_, rfl⟩
    rw [← hK, MonoidalCategory.tensorHom_def']
    calc _ = 𝟙 _ ⊗≫ K ⊗≫ (η ▷ arcsObj s s' n ≫ (s ⊗ s') ◁ (legsIso s s' n).inv) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  | n + 1, ⟨i + 1, h⟩ => by
    have h' := (((hasCupAt_cupsMany η (⟨i, by omega⟩ : Fin n)).cons s').cons s).comp
      (η ≫ s ◁ (ρ_ s').inv)
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    refine (congrArg (fun f => HasCupAt (P := legsList s s' (n + 1)) f _) ?_).mp h'
    show (η ≫ s ◁ (ρ_ s').inv) ≫ s ◁ s' ◁ (cupsMany η n ≫ (legsIso s s' n).inv) =
      ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η n)) ≫
        ((α_ s s' (arcsObj s s' n)).hom ≫ s ◁ s' ◁ (legsIso s s' n).inv)
    rw [MonoidalCategory.tensorHom_def]
    monoidal

end FiniteTypeFoundations.LinkedRings

end
