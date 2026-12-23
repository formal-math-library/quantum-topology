/-
Deep pure braids on bands under transport and further bands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BraidBands
import Canon.Lemmas.Braid.GammaGroup.LowerCentral
import Canon.Lemmas.Braid.Magnus.GradedLieEquiv

/-!
# Deep pure braids on bands

An endomorphism of a product of bands is deep of depth `k` if a pure braid of the term `k` of the
lower central series gives it.  A homomorphism between endomorphisms which takes pure words to
pure words keeps the depth, as the relation it defines is a subgroup onto the pure braids.  So
further bands and crossings that carry the bands elsewhere keep the depth.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.IsDeepMap`, `appendIso`, `carryIso`.

## Main results

* `FiniteTypeFoundations.LinkedRings.IsDeepMap.map`: pure words to pure words keep the depth.
* `FiniteTypeFoundations.LinkedRings.IsDeepMap.exists_comm`: deep endomorphisms commute up to
  the sum of their depths and one.
-/

open CategoryTheory MonoidalCategory Braid
open scoped commutatorElement

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {n k : ℕ}

/-- An endomorphism of a product of bands given by a pure braid of depth `k`. -/
def IsDeepMap (k : ℕ) (L : List C) (f : prodList L ⟶ prodList L) : Prop :=
  ∃ x : ↥(PureBraidGroup L.length), x ∈ pureLCS L.length k ∧
    ((bandsHom L rfl x : (End (prodList L))ˣ) : End (prodList L)) = f

/-- A pure braid of depth `k` on `n` bands. -/
theorem isDeepMap_bandsHom {L : List C} (hL : L.length = n) {x : ↥(PureBraidGroup n)}
    (hx : x ∈ pureLCS n k) :
    IsDeepMap k L ((bandsHom L hL x : (End (prodList L))ˣ) : End (prodList L)) := by
  subst hL
  exact ⟨x, hx, rfl⟩

/-- A word of a pure braid of depth `k`. -/
theorem isDeepMap_wordMap {L : List C} (hL : L.length = n) {v : List (Fin (n - 1) × Bool)}
    (hv : BraidGroup.mk n (FreeGroup.mk v) ∈ PureBraidGroup n)
    (hx : (⟨_, hv⟩ : ↥(PureBraidGroup n)) ∈ pureLCS n k) :
    IsDeepMap k L (wordMap (positions v) L) :=
  bandsHom_mk L hL v hv ▸ isDeepMap_bandsHom hL hx

omit [BraidedCategory C] in
/-- A target replaced by an equal one. -/
theorem sigma_cast {P : C} {M L : List C} (h : M = L) (c : P ⟶ prodList M) :
    (⟨M, c⟩ : Σ N : List C, P ⟶ prodList N) = ⟨L, c ≫ eqToHom (congrArg prodList h)⟩ := by
  subst h
  simp

/-- A word which returns its list. -/
theorem crossTo_eq_wordMap {w : List (ℕ × Bool)} {L : List C} (h : permuteBy w L = L) :
    crossTo w L = ⟨L, wordMap w L⟩ := by
  rw [wordMap, dif_pos h]
  exact sigma_cast h _

omit [BraidedCategory C] in
/-- Nothing before. -/
theorem afterTo_id {L : List C} (x : Σ M : List C, prodList L ⟶ prodList M) :
    afterTo (𝟙 _) x = x :=
  Sigma.ext rfl (heq_of_eq (Category.id_comp _))

/-- The action of a word that returns its list, from an equation. -/
theorem wordMap_eq {w : List (ℕ × Bool)} {L : List C} {f : prodList L ⟶ prodList L}
    (h : crossTo w L = ⟨L, f⟩) : wordMap w L = f := by
  have h' := (crossTo_eq_wordMap (congrArg Sigma.fst h)).symm.trans h
  simpa using h'

/-- One word after another. -/
theorem crossTo_append : ∀ (w w' : List (ℕ × Bool)) (L : List C),
    crossTo (w ++ w') L = afterTo (crossWord w L) (crossTo w' (permuteBy w L))
  | [], _, _ => Sigma.ext rfl (heq_of_eq (Category.id_comp _).symm)
  | c :: w, w', L => by
    show afterTo (crossList c.2 c.1 L) (crossTo (w ++ w') (swapAt c.1 L)) = _
    rw [crossTo_append w w' (swapAt c.1 L)]
    exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)

/-- A word with all crossings on the bands. -/
theorem crossTo_positions_braidWordOf : ∀ (w : List (ℕ × Bool)) (L : List C), L.length = n →
    crossTo (positions (braidWordOf n w)) L = crossTo w L
  | [], _, _ => rfl
  | c :: w, L, hL => by
    have hswap : (swapAt c.1 L).length = n := (length_swapAt _ _).trans hL
    have ih := crossTo_positions_braidWordOf w (swapAt c.1 L) hswap
    show _ = afterTo (crossList c.2 c.1 L) (crossTo w (swapAt c.1 L))
    rw [← ih]
    by_cases h : c.1 < n - 1
    · have e : positions (braidWordOf n (c :: w)) = c :: positions (braidWordOf n w) := by
        simp [positions, braidWordOf, h, List.filterMap_append]
      rw [e]
      rfl
    · have e : positions (braidWordOf n (c :: w)) = positions (braidWordOf n w) := by
        simp [positions, braidWordOf, h, List.filterMap_append]
      have key : ∀ (i : ℕ) (M : List C), M.length ≤ i + 1 →
          (⟨swapAt i M, crossList c.2 i M⟩ : Σ N : List C, prodList M ⟶ prodList N) =
            ⟨M, 𝟙 _⟩ := by
        intro i
        induction i with
        | zero =>
          intro M hM
          match M, hM with
          | [], _ => rfl
          | [_], _ => rfl
          | _ :: _ :: _, hM => simp at hM
        | succ i ih =>
          intro M hM
          match M, hM with
          | [], _ => rfl
          | a :: M, hM =>
            have h' := congrArg (consTo a) (ih M (by simpa using hM))
            exact h'.trans (Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_id a _)))
      have k := congrArg (fun y : Σ N : List C, prodList L ⟶ prodList N =>
        afterTo y.2 (crossTo (positions (braidWordOf n w)) y.1)) (key c.1 L (by omega))
      rw [e]
      exact (afterTo_id _).symm.trans k.symm

/-- A word which returns the numbers is the word of a pure braid. -/
theorem mem_pureBraidGroup_braidWordOf {w : List (ℕ × Bool)}
    (h : permuteBy w (List.range n) = List.range n) :
    BraidGroup.mk n (FreeGroup.mk (braidWordOf n w)) ∈ PureBraidGroup n := by
  have h' := permuteBy_positions_ofFn (braidWordOf n w) (fun i : Fin n => (i : ℕ))
  have hr : List.range n = List.ofFn fun i : Fin n => (i : ℕ) :=
    List.ext_getElem (by simp) (by simp)
  rw [← hr, permuteBy_braidWordOf w (List.length_range), h, hr, List.ofFn_inj] at h'
  refine PureBraidGroup.mem_iff.2 (Equiv.ext fun i => Fin.ext ?_)
  have e := congrFun h' (BraidGroup.toPerm n (BraidGroup.mk n
    (FreeGroup.mk (braidWordOf n w))) i)
  simpa using e

/-- What takes pure words to pure words, the same for all lists of bands, takes the braids of a
depth to braids of that depth. -/
theorem bandsHom_transport {ι : Type*} {n' : ℕ} (L L' : ι → List C) (hL : ∀ a, (L a).length = n)
    (hL' : ∀ a, (L' a).length = n') (φ : ∀ a, End (prodList (L a)) →* End (prodList (L' a)))
    (hgen : ∀ w : List (ℕ × Bool), permuteBy w (List.range n) = List.range n →
      ∃ u, permuteBy u (List.range n') = List.range n' ∧
        ∀ a, φ a (wordMap w (L a)) = wordMap u (L' a))
    {x : ↥(PureBraidGroup n)} (hx : x ∈ pureLCS n k) :
    ∃ y ∈ pureLCS n' k, ∀ a, φ a (bandsHom (L a) (hL a) x : End (prodList (L a))) =
      (bandsHom (L' a) (hL' a) y : End (prodList (L' a))) := by
  let R : Subgroup (↥(PureBraidGroup n) × ↥(PureBraidGroup n')) :=
    MonoidHom.eqLocus
      (MonoidHom.pi fun a => ((Units.map (φ a)).comp (bandsHom (L a) (hL a))).comp
        (MonoidHom.fst _ ↥(PureBraidGroup n')))
      (MonoidHom.pi fun a => (bandsHom (L' a) (hL' a)).comp
        (MonoidHom.snd ↥(PureBraidGroup n) _))
  have hsurj : Function.Surjective ((MonoidHom.fst _ _).comp R.subtype) := by
    rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ : ∃ v, BraidGroup.mk n (FreeGroup.mk v) = x := by
      obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective n x
      exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
    obtain ⟨u, hu, he⟩ := hgen (positions v) (permuteBy_positions_of_mem hx List.length_range)
    refine ⟨⟨(⟨_, hx⟩, ⟨_, mem_pureBraidGroup_braidWordOf hu⟩), funext fun a => Units.ext ?_⟩,
      rfl⟩
    show φ a (bandsHom (L a) (hL a) ⟨_, hx⟩ : End (prodList (L a))) =
      (bandsHom (L' a) (hL' a) ⟨_, mem_pureBraidGroup_braidWordOf hu⟩ : End (prodList (L' a)))
    rw [bandsHom_mk, bandsHom_mk, he a]
    refine (wordMap_eq ?_).symm
    rw [crossTo_positions_braidWordOf u (L' a) (hL' a),
      crossTo_eq_wordMap (permuteBy_eq_self hu (hL' a))]
  have htop : ((⊤ : Subgroup ↥R).lowerCentralSeries k).map ((MonoidHom.fst _ _).comp R.subtype) =
      pureLCS n k := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ hsurj]
  obtain ⟨z, hz, rfl⟩ := htop.ge hx
  exact ⟨(z.1).2, Subgroup.map_mem_lowerCentralSeries
    ((MonoidHom.snd _ _).comp R.subtype) le_top hz,
    fun a => congrArg Units.val (congrFun z.2 a)⟩

/-- **What takes pure words to pure words keeps the depth.** -/
theorem IsDeepMap.map {L L' : List C} {f : prodList L ⟶ prodList L}
    (hf : IsDeepMap k L f) (φ : End (prodList L) →* End (prodList L'))
    (hgen : ∀ w : List (ℕ × Bool), permuteBy w (List.range L.length) = List.range L.length →
      ∃ u, permuteBy u (List.range L'.length) = List.range L'.length ∧
        φ (wordMap w L) = wordMap u L') :
    IsDeepMap k L' (φ f) := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨y, hy, h⟩ := bandsHom_transport (fun _ : Unit => L) (fun _ => L') (fun _ => rfl)
    (fun _ => rfl) (fun _ => φ) (fun w hw => by
      obtain ⟨u, hu, e⟩ := hgen w hw
      exact ⟨u, hu, fun _ => e⟩) hx
  exact ⟨y, hy, (h ()).symm⟩

/-- **Deep endomorphisms commute up to the sum of their depths and one.** -/
theorem IsDeepMap.exists_comm {p q : ℕ} {L : List C} {f g : prodList L ⟶ prodList L}
    (hf : IsDeepMap p L f) (hg : IsDeepMap q L g) :
    ∃ h, IsDeepMap (p + q + 1) L h ∧ f ≫ g = g ≫ f ≫ h := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨y, hy, rfl⟩ := hg
  refine ⟨_, ⟨⁅y, x⁆, ?_, rfl⟩, ?_⟩
  · rw [show p + q + 1 = q + p + 1 by omega]
    exact Subgroup.commutator_lowerCentralSeries_le _ q p
      (Subgroup.commutator_mem_commutator hy hx)
  · show (bandsHom L rfl y : End (prodList L)) * bandsHom L rfl x =
      (bandsHom L rfl ⁅y, x⁆ : End (prodList L)) * bandsHom L rfl x * bandsHom L rfl y
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, ← map_mul,
      commutatorElement_def]
    congr 2
    group

/-- The product of two lists of bands. -/
def appendIso : ∀ L R : List C, prodList L ⊗ prodList R ≅ prodList (L ++ R)
  | [], R => λ_ (prodList R)
  | a :: L, R => α_ a (prodList L) (prodList R) ≪≫ whiskerLeftIso a (appendIso L R)

/-- Bands after a word of crossings. -/
def appendTo (R : List C) {L : List C} (x : Σ M : List C, prodList L ⟶ prodList M) :
    Σ M : List C, prodList (L ++ R) ⟶ prodList M :=
  ⟨x.1 ++ R, (appendIso L R).inv ≫ x.2 ▷ prodList R ≫ (appendIso x.1 R).hom⟩

private theorem crossList_append (R : List C) (p : Bool) : ∀ (i : ℕ) (L : List C),
    i + 1 < L.length →
    (⟨swapAt i (L ++ R), crossList p i (L ++ R)⟩ :
        Σ M : List C, prodList (L ++ R) ⟶ prodList M) =
      appendTo R ⟨swapAt i L, crossList p i L⟩
  | 0, a :: b :: r, _ => Sigma.ext rfl (heq_of_eq (by
      show (α_ a b (prodList (r ++ R))).inv ≫ crossPair p a b ▷ prodList (r ++ R) ≫
          (α_ b a (prodList (r ++ R))).hom =
        ((a ◁ ((b ◁ (appendIso r R).inv) ≫ (α_ b (prodList r) (prodList R)).inv)) ≫
            (α_ a (b ⊗ prodList r) (prodList R)).inv) ≫
          ((α_ a b (prodList r)).inv ≫ crossPair p a b ▷ prodList r ≫
            (α_ b a (prodList r)).hom) ▷ prodList R ≫
          ((α_ b (a ⊗ prodList r) (prodList R)).hom ≫
            b ◁ ((α_ a (prodList r) (prodList R)).hom ≫ a ◁ (appendIso r R).hom))
      calc _ = 𝟙 _ ⊗≫ crossPair p a b ▷ prodList (r ++ R) ⊗≫
            (b ⊗ a) ◁ ((appendIso r R).inv ≫ (appendIso r R).hom) ⊗≫
              𝟙 (b ⊗ (a ⊗ prodList (r ++ R))) := by rw [Iso.inv_hom_id]; monoidal
        _ = 𝟙 _ ⊗≫ (crossPair p a b ▷ prodList (r ++ R) ≫ (b ⊗ a) ◁ (appendIso r R).inv) ⊗≫
            (b ⊗ a) ◁ (appendIso r R).hom ⊗≫ 𝟙 (b ⊗ (a ⊗ prodList (r ++ R))) := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal))
  | i + 1, a :: r, h => (congrArg (consTo a) (crossList_append R p i r (by simpa using h))).trans
      (Sigma.ext rfl (heq_of_eq (by
        show a ◁ ((appendIso r R).inv ≫ crossList p i r ▷ prodList R ≫
            (appendIso (swapAt i r) R).hom) =
          ((a ◁ (appendIso r R).inv) ≫ (α_ a (prodList r) (prodList R)).inv) ≫
            (a ◁ crossList p i r) ▷ prodList R ≫
            ((α_ a (prodList (swapAt i r)) (prodList R)).hom ≫
              a ◁ (appendIso (swapAt i r) R).hom)
        monoidal)))
  | 0, [], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | _ + 1, [], h => absurd h (by simp)

/-- A word on bands with further ones after them. -/
theorem crossTo_appendTo (R : List C) : ∀ (w : List (ℕ × Bool)) (L : List C),
    (∀ c ∈ w, c.1 + 1 < L.length) → crossTo w (L ++ R) = appendTo R (crossTo w L)
  | [], L, _ => Sigma.ext rfl (heq_of_eq (by
      show 𝟙 _ = (appendIso L R).inv ≫ 𝟙 (prodList L) ▷ prodList R ≫ (appendIso L R).hom
      simp))
  | c :: w, L, h => by
    have h₁ := crossList_append R c.2 c.1 L (h c List.mem_cons_self)
    have h₂ := crossTo_appendTo R w (swapAt c.1 L) fun c' hc' => by
      rw [length_swapAt]; exact h c' (List.mem_cons_of_mem _ hc')
    have k := congrArg (fun y : Σ M : List C, prodList (L ++ R) ⟶ prodList M =>
      afterTo y.2 (crossTo w y.1)) h₁
    refine k.trans ?_
    show afterTo _ (crossTo w (swapAt c.1 L ++ R)) = _
    rw [h₂]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show ((appendIso L R).inv ≫ crossList c.2 c.1 L ▷ prodList R ≫
        (appendIso (swapAt c.1 L) R).hom) ≫ (appendIso (swapAt c.1 L) R).inv ≫
        crossWord w (swapAt c.1 L) ▷ prodList R ≫ (appendIso _ R).hom = _
    show _ = (appendIso L R).inv ≫ (crossList c.2 c.1 L ≫ crossWord w (swapAt c.1 L)) ▷
      prodList R ≫ (appendIso (permuteBy w (swapAt c.1 L)) R).hom
    simp

/-- A band before. -/
theorem IsDeepMap.cons {L : List C} {f : prodList L ⟶ prodList L} (hf : IsDeepMap k L f)
    (a : C) : IsDeepMap k (a :: L) (a ◁ f) := by
  refine hf.map (L' := a :: L)
    (show End (prodList L) →* End (prodList (a :: L)) from (tensorLeft a).mapEnd (prodList L))
    fun w hw => ⟨w.map fun c => (c.1 + 1, c.2), ?_, (wordMap_eq ?_).symm⟩
  · rw [List.length_cons, List.range_succ_eq_map]
    exact (permuteBy_shiftBy w [0] _).trans
      (congrArg (0 :: ·) (by rw [← map_permuteBy, hw]; rfl))
  · rw [crossTo_shift, crossTo_eq_wordMap (permuteBy_eq_self hw rfl)]
    rfl

/-- A pure word with bands after those which it crosses. -/
theorem exists_appendWord (R : List C) {w : List (ℕ × Bool)}
    (hw : permuteBy w (List.range n) = List.range n) :
    ∃ u, permuteBy u (List.range (n + R.length)) = List.range (n + R.length) ∧
      ∀ L : List C, L.length = n →
        wordMap u (L ++ R) = (appendIso L R).inv ≫ wordMap w L ▷ prodList R ≫
          (appendIso L R).hom := by
  have hlt : ∀ c ∈ positions (braidWordOf n w), c.1 + 1 < n := fun c hc => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    have := d.1.isLt
    omega
  refine ⟨positions (braidWordOf n w), ?_, fun L hL => wordMap_eq ?_⟩
  · rw [List.range_add]
    have key : ∀ (u : List (ℕ × Bool)) (A B : List ℕ), (∀ c ∈ u, c.1 + 1 < A.length) →
        permuteBy u (A ++ B) = permuteBy u A ++ B := by
      intro u A B
      induction u generalizing A with
      | nil => intro _; rfl
      | cons c u ih =>
        intro h
        have hs : ∀ (i : ℕ) (A : List ℕ), i + 1 < A.length →
            swapAt i (A ++ B) = swapAt i A ++ B := by
          intro i
          induction i with
          | zero =>
            intro A hA
            match A, hA with
            | _ :: _ :: _, _ => rfl
          | succ i ih =>
            intro A hA
            match A, hA with
            | a :: A, hA => exact congrArg (a :: ·) (ih A (by simpa using hA))
        show permuteBy u (swapAt c.1 (A ++ B)) = permuteBy u (swapAt c.1 A) ++ B
        rw [hs c.1 A (h c List.mem_cons_self), ih _ fun c' hc' => by
          rw [length_swapAt]; exact h c' (List.mem_cons_of_mem _ hc')]
    rw [key _ _ _ (by simpa using hlt), permuteBy_braidWordOf w List.length_range, hw]
  · rw [crossTo_appendTo R _ L (by simpa [hL] using hlt),
      crossTo_positions_braidWordOf w L hL, crossTo_eq_wordMap (permuteBy_eq_self hw hL)]
    rfl

/-- Bands after. -/
theorem IsDeepMap.append {L : List C} {f : prodList L ⟶ prodList L} (hf : IsDeepMap k L f)
    (R : List C) :
    IsDeepMap k (L ++ R) ((appendIso L R).inv ≫ f ▷ prodList R ≫ (appendIso L R).hom) := by
  refine hf.map ((appendIso L R).conj.toMonoidHom.comp
    ((tensorRight (prodList R)).mapEnd (prodList L))) fun w hw => ?_
  obtain ⟨u, hu, e⟩ := exists_appendWord R hw
  exact ⟨u, by rwa [List.length_append], (e L rfl).symm⟩

/-- A word of crossings undone. -/
theorem crossTo_undo : ∀ (w : List (ℕ × Bool)) (L : List C),
    crossTo (w ++ w.reverse.map fun c => (c.1, !c.2)) L = ⟨L, 𝟙 _⟩
  | [], _ => rfl
  | c :: w, L => by
    show afterTo (crossList c.2 c.1 L)
      (crossTo (w ++ (c :: w).reverse.map fun c => (c.1, !c.2)) (swapAt c.1 L)) = _
    rw [List.reverse_cons, List.map_append, ← List.append_assoc, crossTo_append]
    have ih := crossTo_undo w (swapAt c.1 L)
    simp only [crossTo] at ih
    have k := congrArg (fun y : Σ M : List C, prodList (swapAt c.1 L) ⟶ prodList M =>
      afterTo (crossList c.2 c.1 L) (afterTo y.2 (crossTo [(c.1, !c.2)] y.1))) ih
    refine k.trans ((congrArg (afterTo (crossList c.2 c.1 L)) (afterTo_id _)).trans ?_)
    exact crossTo_cancel c.2 c.1 L

instance (p : Bool) (a b : C) : IsIso (crossPair p a b) := by
  cases p
  · show IsIso (β_ b a).inv; infer_instance
  · show IsIso (β_ a b).hom; infer_instance

/-- A crossing of bands is invertible. -/
theorem isIso_crossList (p : Bool) : ∀ (i : ℕ) (L : List C), IsIso (crossList p i L)
  | 0, a :: b :: r => by
    show IsIso ((α_ a b (prodList r)).inv ≫ crossPair p a b ▷ prodList r ≫
      (α_ b a (prodList r)).hom)
    infer_instance
  | i + 1, a :: r => by
    have := isIso_crossList p i r
    show IsIso (a ◁ crossList p i r)
    infer_instance
  | 0, [] => inferInstanceAs (IsIso (𝟙 _))
  | 0, [_] => inferInstanceAs (IsIso (𝟙 _))
  | _ + 1, [] => inferInstanceAs (IsIso (𝟙 _))

instance isIso_crossWord : ∀ (w : List (ℕ × Bool)) (L : List C), IsIso (crossWord w L)
  | [], _ => inferInstanceAs (IsIso (𝟙 _))
  | c :: w, L => by
    have := isIso_crossList c.2 c.1 L
    have := isIso_crossWord w (swapAt c.1 L)
    show IsIso (crossList c.2 c.1 L ≫ crossWord w (swapAt c.1 L))
    infer_instance

/-- The crossings of a word as an isomorphism. -/
def carryIso (w : List (ℕ × Bool)) (L : List C) : prodList L ≅ prodList (permuteBy w L) :=
  asIso (crossWord w L)

/-- A permutation by a word after the word undone. -/
theorem permuteBy_undo {β : Type*} : ∀ (w : List (ℕ × Bool)) (L : List β),
    permuteBy w (permuteBy (w.reverse.map fun c => (c.1, !c.2)) L) = L
  | [], _ => rfl
  | c :: w, L => by
    have hinv : ∀ (i : ℕ) (M : List β), swapAt i (swapAt i M) = M := by
      intro i
      induction i with
      | zero => intro M; match M with | [] | [_] | _ :: _ :: _ => rfl
      | succ i ih => intro M; match M with | [] => rfl | a :: M => exact congrArg (a :: ·) (ih M)
    rw [List.reverse_cons, List.map_append, permuteBy_append]
    show permuteBy w (swapAt c.1 (swapAt c.1 _)) = L
    rw [hinv]
    exact permuteBy_undo w L

/-- Crossings which carry the bands elsewhere. -/
theorem IsDeepMap.carry {L : List C} {f : prodList L ⟶ prodList L} (hf : IsDeepMap k L f)
    (v : List (ℕ × Bool)) :
    IsDeepMap k (permuteBy v L) ((carryIso v L).inv ≫ f ≫ (carryIso v L).hom) := by
  refine hf.map (carryIso v L).conj.toMonoidHom fun w hw =>
    ⟨(v.reverse.map fun c => (c.1, !c.2)) ++ w ++ v, ?_, ?_⟩
  · rw [permuteBy_append, permuteBy_append, length_permuteBy,
      permuteBy_eq_self hw (by rw [length_permuteBy, List.length_range])]
    exact permuteBy_undo v _
  · rw [eq_comm]
    show wordMap _ _ = (carryIso v L).inv ≫ wordMap w L ≫ (carryIso v L).hom
    rw [Iso.eq_inv_comp]
    have hu : crossTo (v ++ ((v.reverse.map fun c => (c.1, !c.2)) ++ w ++ v)) L =
        crossTo (w ++ v) L := by
      rw [List.append_assoc, ← List.append_assoc v, crossTo_append _ (w ++ v)]
      have h := crossTo_undo v L
      have k := congrArg (fun y : Σ M : List C, prodList L ⟶ prodList M =>
        afterTo y.2 (crossTo (w ++ v) y.1)) h
      exact k.trans (afterTo_id _)
    have hL : permuteBy w L = L := permuteBy_eq_self hw rfl
    rw [crossTo_append, crossTo_append w v] at hu
    have hp : permuteBy ((v.reverse.map fun c => (c.1, !c.2)) ++ w ++ v) (permuteBy v L) =
        permuteBy v L := (congrArg Sigma.fst hu).trans (congrArg (permuteBy v) hL)
    rw [crossTo_eq_wordMap hp] at hu
    have k := congrArg (fun y : Σ M : List C, prodList L ⟶ prodList M =>
        afterTo y.2 (crossTo v y.1)) (crossTo_eq_wordMap hL)
    have k' := hu.trans k
    simpa [afterTo, crossTo, carryIso] using k'

end FiniteTypeFoundations.LinkedRings

end
