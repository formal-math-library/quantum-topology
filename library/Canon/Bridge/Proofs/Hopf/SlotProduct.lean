import Canon.Bridge.Proofs.Diagram.SlicedTrace
import Canon.Lemmas.Hopf.UniversalInvariant

/-!
# The product of beads as a sum over summands at the crossings

When every crossing of a list of slots has one first leg and one second leg, the product of beads
is multilinear in the two-tensors at the crossings. Written with summands at every crossing it is
the sum of the tensors of the products of the beads along the strands.

## Main definitions

* `Hopf.beadValue`: the element of a bead when every crossing carries a pair of elements.
* `Hopf.slotsValue`: the product of beads with a two-tensor chosen at every crossing.

## Main results

* `Hopf.lift_beadMul_eq_keySum`: the product of beads as a sum over summands at the crossings,
  for any two-tensors and any map on the flagged legs.
* `Hopf.beadProduct_eq_keySum`: the case of a Hopf algebra.
-/

noncomputable section

open TensorProduct Diagram.Sliced

namespace Hopf

section General

/-- A product whose factors are `1` but at one place. -/
theorem prod_ofFn_eq_of_forall_ne {M : Type*} [Monoid M] :
    ∀ {N : ℕ} (f : Fin N → M) (p₀ : Fin N), (∀ p, p ≠ p₀ → f p = 1) → (List.ofFn f).prod = f p₀
  | 0, _, p₀, _ => p₀.elim0
  | N + 1, f, p₀, h => by
    rw [List.ofFn_succ, List.prod_cons]
    cases p₀ using Fin.cases with
    | zero =>
      rw [List.prod_eq_one fun x hx => ?_, mul_one]
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact h _ (Fin.succ_ne_zero i)
    | succ q =>
      rw [h 0 (Fin.succ_ne_zero q).symm, one_mul,
        prod_ofFn_eq_of_forall_ne (fun i => f i.succ) q fun p hp => h _ (by simpa using hp)]

/-- Only one place of a list satisfies a predicate that is satisfied once. -/
theorem eq_of_countP_eq_one {α : Type*} {p : α → Bool} :
    ∀ {l : List α}, l.countP p = 1 → ∀ {i j : ℕ} {a b : α}, l[i]? = some a → l[j]? = some b →
      p a = true → p b = true → i = j
  | [], h, _, _, _, _, _, _, _, _ => by simp at h
  | c :: l, h, i, j, a, b, ha, hb, hpa, hpb => by
    have hpos : ∀ {i : ℕ} {a : α}, l[i]? = some a → p a = true → 0 < l.countP p := fun hi hp =>
      List.countP_pos_iff.2 ⟨_, List.mem_of_getElem? hi, hp⟩
    by_cases hc : p c = true
    · rw [List.countP_cons_of_pos hc] at h
      cases i with
      | succ i => have := hpos (i := i) (by simpa using ha) hpa; omega
      | zero =>
        cases j with
        | succ j => have := hpos (i := j) (by simpa using hb) hpb; omega
        | zero => rfl
    · rw [List.countP_cons_of_neg hc] at h
      cases i with
      | zero => simp at ha; exact absurd (ha ▸ hpa) hc
      | succ i =>
        cases j with
        | zero => simp at hb; exact absurd (hb ▸ hpb) hc
        | succ j => exact congrArg (· + 1) (eq_of_countP_eq_one h (by simpa using ha)
            (by simpa using hb) hpa hpb)

end General

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- Whether a slot holds the leg `second` of the crossing `c`. -/
def isLeg (c : ℕ × ℕ) (second : Bool) : ℕ × Bead → Bool
  | (_, Sum.inl (c', s, _, _)) => decide (c' = c ∧ s = second)
  | _ => false

/-- The crossing of a slot. -/
def slotKey (b : Option (ℕ × Bead)) : ℕ × ℕ :=
  match b with
  | some (_, Sum.inl (c, _, _, _)) => c
  | _ => (0, 0)

/-- The element of a bead when the crossing `c` carries `φ c`, with a linear map `S` on the legs
flagged `anti`. -/
def beadValue (S : A →ₗ[k] A) (g ginv : A) (φ : ℕ × ℕ → A × A) : Bead → A
  | Sum.inl (c, second, _, anti) =>
    (if anti then S else LinearMap.id) (if second then (φ c).2 else (φ c).1)
  | Sum.inr inv => if inv then ginv else g

/-- The contents of the slots when every crossing `c` carries the two-tensor `Z c`. -/
def slotTensor (Z : ℕ × ℕ → A ⊗[k] A) (g ginv : A) (slots : List (ℕ × Bead))
    (p : Fin slots.length) : PiTensorProduct k (fun _ : Fin slots.length => A) :=
  slotElement k (Z (slotKey slots[p.val]?)) (Z (slotKey slots[p.val]?)) g ginv slots.length slots p

/-- The product of beads when every crossing `c` carries the two-tensor `Z c`. -/
def slotsValue (S : A →ₗ[k] A) (n : ℕ) (Z : ℕ × ℕ → A ⊗[k] A) (g ginv : A)
    (slots : List (ℕ × Bead)) : PiTensorProduct k (fun _ : Fin n => A) :=
  PiTensorProduct.lift (beadMul k S n slots.length slots)
    (List.ofFn (slotTensor Z g ginv slots)).prod

variable {S : A →ₗ[k] A} {n : ℕ} {g ginv : A} {slots : List (ℕ × Bead)}

/-- The slot of the second leg of a crossing that has one. -/
theorem secondLegSlot_eq {c : ℕ × ℕ} (h : slots.countP (isLeg c true) = 1) {q : ℕ}
    {b : ℕ × Bead} (hq : slots[q]? = some b) (hb : isLeg c true b = true) :
    secondLegSlot slots c = q := by
  have hex : secondLegSlot slots c =
      slots.findIdx (isLeg c true) := by
    refine congrArg (List.findIdx · slots) (funext fun s => ?_)
    obtain ⟨i, ⟨c', _ | _, x, y⟩ | _⟩ := s <;> simp [isLeg]
  have hlt : slots.findIdx (isLeg c true) < slots.length :=
    List.findIdx_lt_length_of_exists ⟨b, List.mem_of_getElem? hq, hb⟩
  rw [hex]
  exact eq_of_countP_eq_one h (List.getElem?_eq_getElem hlt) hq List.findIdx_getElem hb

/-- The crossings of the slots have one leg of each kind. -/
def HasLegs (slots : List (ℕ × Bead)) (c : ℕ × ℕ) : Prop :=
  ∀ second, slots.countP (isLeg c second) = 1

/-- The place of a leg of a crossing that has it. -/
theorem HasLegs.exists_getElem? {c : ℕ × ℕ} (h : HasLegs slots c) (second : Bool) :
    ∃ (q : Fin slots.length) (i : ℕ) (inv anti : Bool),
      slots[q.val]? = some (i, Sum.inl (c, second, inv, anti)) := by
  obtain ⟨b, hb, hleg⟩ := List.countP_pos_iff.1 (by rw [h second]; exact Nat.one_pos :
    0 < slots.countP (isLeg c second))
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hb
  refine ⟨⟨q, hq⟩, ?_⟩
  rcases hs : slots[q] with ⟨i, ⟨c', s, inv, anti⟩ | x⟩
  · rw [hs] at hleg
    obtain ⟨rfl, rfl⟩ : c' = c ∧ s = second := by simpa [isLeg] using hleg
    exact ⟨i, inv, anti, by rw [List.getElem?_eq_getElem hq, hs]⟩
  · rw [hs] at hleg
    simp [isLeg] at hleg

/-- The product of beads is the product for the crossings carrying `R` or `Rinv`. -/
theorem lift_beadMul_eq_slotsValue (R Rinv : A ⊗[k] A) (code : List (List Bead))
    (Z : ℕ × ℕ → A ⊗[k] A)
    (hZ : ∀ i c second inv anti, (i, Sum.inl (c, second, inv, anti)) ∈ beadSlots code →
      Z c = if inv then Rinv else R) :
    PiTensorProduct.lift (beadMul k S n (beadSlots code).length (beadSlots code))
        (List.ofFn (slotElement k R Rinv g ginv (beadSlots code).length (beadSlots code))).prod =
      slotsValue S n Z g ginv (beadSlots code) := by
  refine congrArg (fun l : List _ => PiTensorProduct.lift _ l.prod)
    (congrArg List.ofFn (funext fun p => ?_))
  simp only [slotTensor, slotElement]
  rcases h : (beadSlots code)[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | x⟩
  · rfl
  · simp only [slotKey, hZ i c false inv anti (List.mem_of_getElem? h), ite_self]
  · rfl
  · rfl

/-- The product is additive in the two-tensor at a crossing. -/
theorem slotsValue_update_sum {ι : Type*} (T : Finset ι) (z : ι → A ⊗[k] A)
    (Z : ℕ × ℕ → A ⊗[k] A) {c : ℕ × ℕ} (hc : HasLegs slots c) :
    slotsValue S n (Function.update Z c (∑ e ∈ T, z e)) g ginv slots =
      ∑ e ∈ T, slotsValue S n (Function.update Z c (z e)) g ginv slots := by
  obtain ⟨p₀, i, inv, anti, hp₀⟩ := hc.exists_getElem? false
  obtain ⟨q, i', inv', anti', hq⟩ := hc.exists_getElem? true
  let L : A ⊗[k] A →ₗ[k] PiTensorProduct k (fun _ : Fin slots.length => A) :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) p₀).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) q).toLinearMap
  have hkey : ∀ w, slotTensor (Function.update Z c w) g ginv slots =
      Function.update (slotTensor Z g ginv slots) p₀ (L w) := by
    intro w
    funext p
    by_cases hp : p = p₀
    · subst hp
      rw [Function.update_self]
      have hs := secondLegSlot_eq (hc true) hq (by simp [isLeg])
      simp only [slotTensor, slotElement, hp₀, slotKey, Function.update_self, ite_self]
      rw [dif_pos (hs ▸ q.isLt)]
      simp only [hs, L, LinearMap.comp_apply]
    · rw [Function.update_of_ne hp]
      simp only [slotTensor, slotElement]
      rcases h : slots[p.val]? with _ | ⟨i₁, ⟨c₁, _ | _, inv₁, anti₁⟩ | x⟩
      · rfl
      · have : c₁ ≠ c := fun e => hp (Fin.ext (eq_of_countP_eq_one (hc false) h hp₀
          (by simp [isLeg, e]) (by simp [isLeg])))
        simp only [slotKey, Function.update_of_ne this]
      · rfl
      · rfl
  simp only [slotsValue, hkey, ← MultilinearMap.mkPiAlgebraFin_apply (R := k), map_sum,
    MultilinearMap.map_update_sum]

/-- With a pair of elements at every crossing the product is the product of the beads in the
order of the slots. -/
theorem slotsValue_tmul (φ : ℕ × ℕ → A × A)
    (hlegs : ∀ i c second inv anti, (i, Sum.inl (c, second, inv, anti)) ∈ slots →
      HasLegs slots c) :
    slotsValue S n (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) g ginv slots =
      (slots.map fun b => slotMap k S n (some b)
        (beadValue (k := k) LinearMap.id g ginv φ b.2)).prod := by
  classical
  -- the content of a slot and of the slot that it fills
  let F : Fin slots.length → Fin slots.length → A := fun p =>
    match slots[p.val]? with
    | some (_, Sum.inl (c, false, _, _)) =>
      if h : secondLegSlot slots c < slots.length then
        Pi.mulSingle p (φ c).1 * Pi.mulSingle ⟨_, h⟩ (φ c).2
      else 1
    | some (_, Sum.inr inv) => Pi.mulSingle p (if inv then ginv else g)
    | _ => 1
  have hF : slotTensor (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) g ginv slots =
      fun p => PiTensorProduct.tprodMonoidHom k (F p) := by
    funext p
    simp only [slotTensor, slotElement, F]
    rcases slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | x⟩
    · rfl
    · simp only [slotKey, ite_self]
      split_ifs
      · simp [PiTensorProduct.tprod_mul_tprod]
      · rfl
    · rfl
    · rfl
  have hprod : (List.ofFn F).prod = fun r : Fin slots.length =>
      beadValue (k := k) LinearMap.id g ginv φ slots[r.val].2 := by
    funext r
    show Pi.evalMonoidHom (fun _ : Fin slots.length => A) r (List.ofFn F).prod = _
    rw [map_list_prod, List.map_ofFn]
    have hr := List.getElem?_eq_getElem r.isLt
    have hmem : slots[r.val] ∈ slots := List.getElem_mem _
    -- a factor that is not `1` at `r` comes from `r` or from the first leg of its crossing
    have hother : ∀ p, p ≠ r → F p r ≠ 1 → ∃ i i' c inv inv' anti anti',
        slots[p.val]? = some (i, Sum.inl (c, false, inv, anti)) ∧
          slots[r.val]? = some (i', Sum.inl (c, true, inv', anti')) := by
      intro p hp hne
      simp only [F] at hne
      rcases h : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | x⟩ <;>
        simp only [h] at hne
      · exact absurd rfl hne
      · obtain ⟨q, i', inv', anti', hq⟩ :=
          (hlegs _ _ _ _ _ (List.mem_of_getElem? h)).exists_getElem? true
        have hs := secondLegSlot_eq ((hlegs _ _ _ _ _ (List.mem_of_getElem? h)) true) hq
          (by simp [isLeg])
        by_cases hqr : q = r
        · exact ⟨i, i', c, inv, inv', anti, anti', rfl, hqr ▸ hq⟩
        · refine absurd ?_ hne
          rw [dif_pos (hs ▸ q.isLt)]
          simp [Pi.mulSingle_eq_of_ne hp.symm, hs, Pi.mulSingle_eq_of_ne (Ne.symm hqr)]
      · exact absurd rfl hne
      · simp [Pi.mulSingle_eq_of_ne hp.symm] at hne
    rcases hb : slots[r.val] with ⟨i, ⟨c, _ | _, inv, anti⟩ | x⟩ <;> rw [hb] at hr hmem
    · rw [prod_ofFn_eq_of_forall_ne _ r fun p hp => by
        by_contra hne
        obtain ⟨_, _, _, _, _, _, _, -, h⟩ := hother p hp hne
        rw [hr] at h
        simp at h]
      obtain ⟨q, i', inv', anti', hq⟩ := (hlegs _ _ _ _ _ hmem).exists_getElem? true
      have hs := secondLegSlot_eq ((hlegs _ _ _ _ _ hmem) true) hq (by simp [isLeg])
      have hqr : q ≠ r := fun e => by rw [e, hr] at hq; simp at hq
      simp only [F, Function.comp_apply, Pi.evalMonoidHom_apply, hr]
      simp [hs, Pi.mulSingle_eq_of_ne hqr.symm, beadValue]
    · obtain ⟨p₀, i', inv', anti', hp₀⟩ := (hlegs _ _ _ _ _ hmem).exists_getElem? false
      have hp₀r : p₀ ≠ r := fun e => by rw [e, hr] at hp₀; simp at hp₀
      rw [prod_ofFn_eq_of_forall_ne _ p₀ fun p hp => by
        by_cases hpr : p = r
        · subst hpr; simp only [F, Function.comp_apply, Pi.evalMonoidHom_apply, hr]; rfl
        by_contra hne
        obtain ⟨_, _, _, _, _, _, _, h₁, h₂⟩ := hother p hpr hne
        rw [hr] at h₂
        obtain ⟨-, rfl, -⟩ : i = _ ∧ c = _ ∧ inv = _ ∧ anti = _ := by simpa using h₂
        exact hp (Fin.ext (eq_of_countP_eq_one ((hlegs _ _ _ _ _ hmem) false) h₁ hp₀
          (by simp [isLeg]) (by simp [isLeg])))]
      have hs := secondLegSlot_eq ((hlegs _ _ _ _ _ hmem) true) hr (by simp [isLeg])
      simp only [F, Function.comp_apply, Pi.evalMonoidHom_apply, hp₀]
      simp [hs, Pi.mulSingle_eq_of_ne hp₀r.symm, beadValue]
    · rw [prod_ofFn_eq_of_forall_ne _ r fun p hp => by
        by_contra hne
        obtain ⟨_, _, _, _, _, _, _, -, h⟩ := hother p hp hne
        rw [hr] at h
        simp at h]
      simp only [F, Function.comp_apply, Pi.evalMonoidHom_apply, hr]
      simp [beadValue]
  rw [slotsValue, hF, show (List.ofFn fun p => PiTensorProduct.tprodMonoidHom k (F p)).prod =
    PiTensorProduct.tprodMonoidHom k (List.ofFn F).prod by rw [map_list_prod, List.map_ofFn]; rfl,
    hprod]
  simp only [PiTensorProduct.tprodMonoidHom_apply, PiTensorProduct.lift.tprod, beadMul,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp

/-- The products of the slots along the strands. -/
theorem prod_map_slotMap (φ : ℕ × ℕ → A × A) (code : Fin n → List Bead) :
    ((beadSlots (List.ofFn code)).map fun b =>
        slotMap k S n (some b) (beadValue (k := k) LinearMap.id g ginv φ b.2)).prod =
      PiTensorProduct.tprod k fun i => ((code i).map (beadValue S g ginv φ)).prod := by
  have hslots : beadSlots (List.ofFn code) =
      (List.ofFn fun i : Fin n => (code i).map fun b => ((i : ℕ), b)).flatten := by
    rw [beadSlots, List.flatMap_def]
    exact congrArg List.flatten (List.ext_getElem (by simp) fun j h₁ h₂ => by simp)
  have hb : ∀ (i : Fin n) (b : Bead),
      slotMap k S n (some ((i : ℕ), b)) (beadValue (k := k) LinearMap.id g ginv φ b) =
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) i (beadValue S g ginv φ b) := by
    rintro i (⟨c, s, inv, _ | _⟩ | x) <;> simp [slotMap, beadValue]
  rw [hslots, List.map_flatten, List.prod_flatten, List.map_map, List.map_ofFn]
  have : (List.ofFn fun i : Fin n => PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) i
      ((code i).map (beadValue S g ginv φ)).prod).prod =
      PiTensorProduct.tprod k fun i => ((code i).map (beadValue S g ginv φ)).prod := by
    show (List.ofFn fun i : Fin n => PiTensorProduct.tprodMonoidHom k
      (Pi.mulSingle i ((code i).map (beadValue S g ginv φ)).prod)).prod = _
    rw [show (List.ofFn fun i : Fin n => PiTensorProduct.tprodMonoidHom k
        (Pi.mulSingle i ((code i).map (beadValue S g ginv φ)).prod :
          Fin n → A)) = (List.ofFn fun i : Fin n =>
        (Pi.mulSingle i ((code i).map (beadValue S g ginv φ)).prod : Fin n → A)).map
          (PiTensorProduct.tprodMonoidHom k) by rw [List.map_ofFn]; rfl,
      ← map_list_prod, PiTensorProduct.tprodMonoidHom_apply]
    refine congrArg _ (funext fun r => ?_)
    show Pi.evalMonoidHom (fun _ : Fin n => A) r (List.ofFn fun i : Fin n =>
      (Pi.mulSingle i ((code i).map (beadValue S g ginv φ)).prod : Fin n → A)).prod = _
    rw [map_list_prod, List.map_ofFn, prod_ofFn_eq_of_forall_ne _ r fun p hp => by
      simp [Pi.mulSingle_eq_of_ne hp.symm]]
    simp
  rw [← this]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_apply, List.map_map]
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun b _ => hb i b)

/-- The product of beads as a sum, over summands of `R` or `Rinv` at the crossings of the given
pieces, of the tensors of the products along the strands. -/
theorem lift_beadMul_eq_keySum {ι : Type*} (R Rinv : A ⊗[k] A)
    (code : Fin n → List Bead) (T : Bool → Finset ι) (x y : Bool → ι → A)
    (hR : R = ∑ e ∈ T true, x true e ⊗ₜ[k] y true e)
    (hRinv : Rinv = ∑ e ∈ T false, x false e ⊗ₜ[k] y false e)
    (l : List Piece) (hl : (l.map Piece.key).Nodup)
    (hlegs : ∀ P ∈ l, P.kind.isCross = true → HasLegs (beadSlots (List.ofFn code)) P.key)
    (hsign : ∀ i c second inv anti, (i, Sum.inl (c, second, inv, anti)) ∈
      beadSlots (List.ofFn code) → ∃ P ∈ l, P.key = c ∧
        P.kind = if inv then Diagram.Elementary.crossNeg else Diagram.Elementary.crossPos)
    (φ : ℕ × ℕ → A × A) :
    PiTensorProduct.lift
        (beadMul k S n (beadSlots (List.ofFn code)).length (beadSlots (List.ofFn code)))
        (List.ofFn (slotElement k R Rinv g ginv (beadSlots (List.ofFn code)).length
          (beadSlots (List.ofFn code)))).prod = keySum T x y l
      (fun φ' => PiTensorProduct.tprod k fun i =>
        ((code i).map (beadValue S g ginv φ')).prod) φ := by
  set slots := beadSlots (List.ofFn code) with hslots
  have hall : ∀ i c second inv anti, (i, Sum.inl (c, second, inv, anti)) ∈ slots →
      HasLegs slots c := fun i c s inv a hb => by
    obtain ⟨P, hP, rfl, hk⟩ := hsign i c s inv a hb
    exact hlegs P hP (by cases inv <;> simp [hk, Diagram.Elementary.isCross])
  -- the value when the crossings of `l'` carry sums and the others pairs
  have key : ∀ (l' : List Piece), (l'.map Piece.key).Nodup → (∀ P ∈ l', P ∈ l) →
      ∀ (φ : ℕ × ℕ → A × A) (Z : ℕ × ℕ → A ⊗[k] A),
      (∀ P ∈ l', P.kind = .crossPos → Z P.key = R) →
      (∀ P ∈ l', P.kind = .crossNeg → Z P.key = Rinv) →
      (∀ c, (∀ P ∈ l', P.key = c → P.kind.isCross = false) → Z c = (φ c).1 ⊗ₜ[k] (φ c).2) →
      slotsValue S n Z g ginv slots = keySum T x y l'
        (fun φ' => PiTensorProduct.tprod k fun i =>
          ((code i).map (beadValue S g ginv φ')).prod) φ := by
    intro l'
    induction l' with
    | nil =>
      intro _ _ φ Z _ _ h
      rw [show Z = fun c => (φ c).1 ⊗ₜ[k] (φ c).2 from funext fun c => h c (by simp),
        slotsValue_tmul φ hall, hslots, prod_map_slotMap]
      rfl
    | cons P l' ih =>
      intro hnd hsub φ Z hpos hneg hrest
      rw [List.map_cons, List.nodup_cons] at hnd
      have hsub' : ∀ Q ∈ l', Q ∈ l := fun Q hQ => hsub Q (List.mem_cons_of_mem _ hQ)
      have step : ∀ (e : ι) (o : Bool), P.kind.isCross = true →
          slotsValue S n (Function.update Z P.key (x o e ⊗ₜ[k] y o e))
            g ginv slots = keySum T x y l'
            (fun φ' => PiTensorProduct.tprod k fun i =>
              ((code i).map (beadValue S g ginv φ')).prod)
            (Function.update φ P.key (x o e, y o e)) := by
        intro e o hP
        have hne : ∀ Q ∈ l', Q.key ≠ P.key := fun Q hQ e' =>
          hnd.1 (e' ▸ List.mem_map_of_mem hQ)
        refine ih hnd.2 hsub' _ _ (fun Q hQ hk => ?_) (fun Q hQ hk => ?_) fun c hc => ?_
        · rw [Function.update_of_ne (hne Q hQ)]
          exact hpos Q (List.mem_cons_of_mem _ hQ) hk
        · rw [Function.update_of_ne (hne Q hQ)]
          exact hneg Q (List.mem_cons_of_mem _ hQ) hk
        · by_cases hcP : c = P.key
          · subst hcP; simp
          · rw [Function.update_of_ne hcP, Function.update_of_ne hcP]
            refine hrest c fun Q hQ hQc => ?_
            rcases List.mem_cons.1 hQ with rfl | hQ
            exacts [absurd hQc.symm hcP, hc Q hQ hQc]
      have other : P.kind.isCross = false →
          slotsValue S n Z g ginv slots = keySum T x y l'
            (fun φ' => PiTensorProduct.tprod k fun i =>
              ((code i).map (beadValue S g ginv φ')).prod)
            φ := fun hP =>
        ih hnd.2 hsub' φ Z (fun Q hQ => hpos Q (List.mem_cons_of_mem _ hQ))
          (fun Q hQ => hneg Q (List.mem_cons_of_mem _ hQ)) fun c hc => hrest c fun Q hQ hQc => by
            rcases List.mem_cons.1 hQ with rfl | hQ
            exacts [hP, hc Q hQ hQc]
      rw [keySum]
      rcases hk : P.kind with _ | _ | _ | _ | _ <;> simp only
      case crossPos =>
        have hP : P.kind.isCross = true := by simp [hk, Diagram.Elementary.isCross]
        conv_lhs =>
          rw [← Function.update_eq_self P.key Z, hpos P List.mem_cons_self hk, hR,
            slotsValue_update_sum _ _ _ (hlegs P (hsub P List.mem_cons_self) hP)]
        exact Finset.sum_congr rfl fun e _ => step e true hP
      case crossNeg =>
        have hP : P.kind.isCross = true := by simp [hk, Diagram.Elementary.isCross]
        conv_lhs =>
          rw [← Function.update_eq_self P.key Z, hneg P List.mem_cons_self hk, hRinv,
            slotsValue_update_sum _ _ _ (hlegs P (hsub P List.mem_cons_self) hP)]
        exact Finset.sum_congr rfl fun e _ => step e false hP
      all_goals exact other (by simp [hk, Diagram.Elementary.isCross])
  classical
  let Z : ℕ × ℕ → A ⊗[k] A := fun c =>
    if h : ∃ P ∈ l, P.key = c ∧ P.kind.isCross = true then
      if h.choose.kind = .crossPos then R else Rinv
    else (φ c).1 ⊗ₜ[k] (φ c).2
  have huniq : ∀ P ∈ l, ∀ Q ∈ l, P.key = Q.key → P = Q := fun P hP Q hQ e =>
    List.inj_on_of_nodup_map hl hP hQ e
  have hZ : ∀ P ∈ l, P.kind.isCross = true →
      Z P.key = if P.kind = .crossPos then R else Rinv := fun P hP hc => by
    have h : ∃ Q ∈ l, Q.key = P.key ∧ Q.kind.isCross = true := ⟨P, hP, rfl, hc⟩
    simp only [Z, dif_pos h, huniq _ h.choose_spec.1 _ hP h.choose_spec.2.1]
  rw [lift_beadMul_eq_slotsValue R Rinv _ Z fun i c s inv a hb => ?_]
  · refine key l hl (fun _ h => h) φ Z (fun P hP hk => ?_) (fun P hP hk => ?_) fun c hc => ?_
    · rw [hZ P hP (by simp [hk, Diagram.Elementary.isCross]), if_pos hk]
    · rw [hZ P hP (by simp [hk, Diagram.Elementary.isCross]), if_neg (by simp [hk])]
    · refine dif_neg ?_
      rintro ⟨P, hP, hPc, hcross⟩
      simp [hc P hP hPc] at hcross
  · obtain ⟨P, hP, rfl, hk⟩ := hsign i c s inv a hb
    rw [hZ P hP (by cases inv <;> simp [hk, Diagram.Elementary.isCross])]
    cases inv <;> simp [hk]

/-- The product of beads as a sum, over summands of `R` or `R⁻¹` at the crossings of the given
pieces, of the tensors of the products along the strands. -/
theorem beadProduct_eq_keySum {H ι : Type*} [Ring H] [HopfAlgebra k H] (R : H ⊗[k] H) (g : H)
    {n : ℕ} (code : Fin n → List Bead) (T : Bool → Finset ι) (x y : Bool → ι → H)
    (hR : R = ∑ e ∈ T true, x true e ⊗ₜ[k] y true e)
    (hRinv : Ring.inverse R = ∑ e ∈ T false, x false e ⊗ₜ[k] y false e)
    (l : List Piece) (hl : (l.map Piece.key).Nodup)
    (hlegs : ∀ P ∈ l, P.kind.isCross = true → HasLegs (beadSlots (List.ofFn code)) P.key)
    (hsign : ∀ i c second inv anti, (i, Sum.inl (c, second, inv, anti)) ∈
      beadSlots (List.ofFn code) → ∃ P ∈ l, P.key = c ∧
        P.kind = if inv then Diagram.Elementary.crossNeg else Diagram.Elementary.crossPos)
    (φ : ℕ × ℕ → H × H) :
    beadProduct k R g n (List.ofFn code) = keySum T x y l
      (fun φ' => PiTensorProduct.tprod k fun i =>
        ((code i).map (beadValue (HopfAlgebra.antipode k) g (Ring.inverse g) φ')).prod) φ :=
  lift_beadMul_eq_keySum R _ code T x y hR hRinv l hl hlegs hsign φ

end Hopf

end
