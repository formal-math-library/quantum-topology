import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict.StringDiagram

/-!
# String diagrams tensored with an object

A string diagram of an unbiased semistrict symmetric monoidal 2-category can be tensored with an
object `z` on either side: the words that label its regions gain the letter `z`, the labels of its
ordinary strings and coupons are tensored with an identity, and the permutations of its marked
strings and coupons fix the new letter.

* `UnbiasedWire.tensorLeft`, `UnbiasedWire.tensorRight`: strings tensored with an object. By (USS.2)
  they stand for the tensor product (`UnbiasedWire.eval_tensorLeft`,
  `UnbiasedWire.eval_tensorRight`).
* `UnbiasedDiagram.tensorLeft`, `UnbiasedDiagram.tensorRight`: diagrams tensored with an object.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
  {U : TensorUnit S} {π : Pentagonator S} {ν : TwoUnitors U}
  (E : UnbiasedSemistrictSymmetricMonoidal S π ν)

/-- The value of a marked string is `β^σ`. -/
theorem UnbiasedWire.eval_braid_heq {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → M)
    (h : y = x ∘ σ) : HEq ((braid (S := S) (U := U) σ x y h).eval E) (E.braid σ x) := by
  subst h; rfl

/-- A string tensored with `z` on the left: the word `x` becomes `z x`, the label `f` becomes
`1_z ⊗ f`, and `β^σ` becomes `β^{id ⊔ σ}`, where `id ⊔ σ` fixes the first letter.

See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 125. -/
def UnbiasedWire.tensorLeft (z : M) : {a b : Σ n, Fin n → M} → UnbiasedWire S U a b →
    UnbiasedWire S U ⟨a.1 + 1, Fin.cons z a.2⟩ ⟨b.1 + 1, Fin.cons z b.2⟩
  | _, _, .arc f => .arc (S.tensorHom (𝟙 z) f)
  | _, _, .braid σ x y h => .braid (Equiv.Perm.decomposeFin.symm (0, σ)) _ _ (by
      subst h; funext i; refine Fin.cases ?_ (fun j => ?_) i <;>
        simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, Equiv.swap_self,
          Equiv.refl_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
          Equiv.Perm.decomposeFin_symm_apply_succ])
  | _, _, .id _ => .id _
  | _, _, .comp p q => .comp (p.tensorLeft z) (q.tensorLeft z)

/-- By (USS.2), `β^{id ⊔ σ}` at the word `z x` is `1_z ⊗ β^σ`. -/
theorem UnbiasedSemistrictSymmetricMonoidal.braid_cons_heq {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : M)
    (x : Fin n → M) : HEq (E.braid (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons z x))
      (S.tensorHom (𝟙 z) (E.braid σ x)) := by
  have hs (i : Fin n) : finCongr (Nat.add_comm 1 n) (Fin.natAdd 1 i) = i.succ :=
    Fin.ext (Nat.add_comm 1 i)
  have hσ : Equiv.Perm.decomposeFin.symm (0, σ) = (finCongr (Nat.add_comm 1 n)).permCongr
      (finSumFinEquiv.permCongr (Equiv.sumCongr 1 σ)) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : (finCongr (Nat.add_comm 1 n)).symm 0 = Fin.castAdd n (0 : Fin 1) := rfl
      simp only [Equiv.permCongr_apply, h0, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.Perm.coe_one, id_eq,
        Equiv.Perm.decomposeFin_symm_apply_zero]
      rfl
    · have hj : (finCongr (Nat.add_comm 1 n)).symm j.succ = Fin.natAdd 1 j := by
        rw [← hs, Equiv.symm_apply_apply]
      simp only [Equiv.permCongr_apply, hj, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, hs,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  have hβ : ∀ {m k : ℕ} (e : m = k) (τ : Equiv.Perm (Fin m)) (y : Fin k → M),
      HEq (E.braid ((finCongr e).permCongr τ) y) (E.braid τ fun i => y (finCongr e i)) := by
    rintro m _ rfl τ y; rfl
  have hx : (fun i => (Fin.cons z x : Fin (n + 1) → M)
      (finCongr (Nat.add_comm 1 n) (Fin.natAdd 1 i))) = x := by
    funext i; rw [hs]; rfl
  have hz : tensorPow S U (fun i : Fin 1 => (Fin.cons z x : Fin (n + 1) → M)
      (finCongr (Nat.add_comm 1 n) (Fin.castAdd n i))) = z :=
    E.isGrayMonoid.tensorObj_unit_right z
  rw [hσ]
  refine (hβ _ _ _).trans ((E.braid_sum_left (k := 1) σ _).trans ?_)
  rw [hz, hx]

/-- A string tensored with `z` on the left stands for `1_z ⊗ -` of its 1-cell. -/
theorem UnbiasedWire.eval_tensorLeft (z : M) {a b : Σ n, Fin n → M} (p : UnbiasedWire S U a b) :
    (p.tensorLeft z).eval E = S.tensorHom (𝟙 z) (p.eval E) := by
  induction p with
  | arc f => rfl
  | braid σ x y h =>
    subst h
    exact eq_of_heq ((eval_braid_heq E _ _ _ _).trans (E.braid_cons_heq σ z x))
  | id a => exact (E.isGrayMonoid.isCubical.1 (z, tensorPow S U a.2)).choose.symm
  | comp p q hp hq =>
    obtain ⟨e, -⟩ := E.isGrayMonoid.isCubical.2.1 (𝟙 z) (p.eval E) (q.eval E)
    exact (congrArg₂ (· ≫ ·) hp hq).trans (e.symm.trans
      (congrArg S.tensor.map (Prod.ext (Bicategory.Strict.id_comp _) rfl)))

variable {E}

/-- A diagram tensored with `z` on the left: the label `φ` of a coupon becomes `1_{1_z} ⊗ φ`, and
the marked coupons at `σ` become those at `id ⊔ σ`.

See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 125. -/
def UnbiasedDiagram.tensorLeft (z : M) : {a b : Σ n, Fin n → M} → {p q : UnbiasedWire S U a b} →
    UnbiasedDiagram E p q → UnbiasedDiagram E (p.tensorLeft z) (q.tensorLeft z)
  | _, _, p, q, .coupon φ => .coupon (eqToHom (p.eval_tensorLeft E z) ≫
      S.tensor.map₂ (𝟙 (𝟙 z) ×ₘ φ) ≫ eqToHom (q.eval_tensorLeft E z).symm)
  | _, _, _, _, @UnbiasedDiagram.braidNat _ _ _ _ _ _ _ _ n σ x y x' y' f g hx hy hg => by
      refine .braidNat (x := Fin.cons z x) (y := Fin.cons z y) (x' := Fin.cons z x')
        (y' := Fin.cons z y') (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons (𝟙 z) f)
        (Fin.cons (𝟙 z) g) _ _ fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Equiv.Perm.decomposeFin_symm_apply_zero]; rfl
      · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
        exact hg j
  | _, _, _, _, @UnbiasedDiagram.braidNatInv _ _ _ _ _ _ _ _ n σ x y x' y' f g hx hy hg => by
      refine .braidNatInv (x := Fin.cons z x) (y := Fin.cons z y) (x' := Fin.cons z x')
        (y' := Fin.cons z y') (Equiv.Perm.decomposeFin.symm (0, σ)) (Fin.cons (𝟙 z) f)
        (Fin.cons (𝟙 z) g) _ _ fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Equiv.Perm.decomposeFin_symm_apply_zero]; rfl
      · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
        exact hg j
  | _, _, _, _, .X σ σ' ρ x y w h h' hρ => .X _ _ (Equiv.Perm.decomposeFin.symm (0, ρ)) _ _ _ _ _
      (by
        subst hρ; ext i; refine Fin.cases ?_ (fun j => ?_) i <;>
        simp only [Nat.succ_eq_add_one, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.Perm.mul_apply,
        Equiv.refl_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ])
  | _, _, _, _, .XInv σ σ' ρ x y w h h' hρ => .XInv _ _ (Equiv.Perm.decomposeFin.symm (0, ρ))
      _ _ _ _ _
      (by
        subst hρ; ext i; refine Fin.cases ?_ (fun j => ?_) i <;>
        simp only [Nat.succ_eq_add_one, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.Perm.mul_apply,
        Equiv.refl_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ])
  | _, _, _, _, .Xe ρ x hρ => .Xe (Equiv.Perm.decomposeFin.symm (0, ρ)) _
      (by
        subst hρ; ext i; refine Fin.cases ?_ (fun j => ?_) i <;>
        simp only [Nat.succ_eq_add_one, Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self,
        Equiv.refl_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ, Equiv.Perm.coe_one,
        id_eq])
  | _, _, _, _, .XeInv ρ x hρ => .XeInv (Equiv.Perm.decomposeFin.symm (0, ρ)) _
      (by
        subst hρ; ext i; refine Fin.cases ?_ (fun j => ?_) i <;>
        simp only [Nat.succ_eq_add_one, Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self,
        Equiv.refl_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_succ, Equiv.Perm.coe_one,
        id_eq])
  | _, _, _, _, .id p => .id _
  | _, _, _, _, .vcomp d d' => .vcomp (d.tensorLeft z) (d'.tensorLeft z)
  | _, _, _, _, .whiskerLeft p d => .whiskerLeft _ (d.tensorLeft z)
  | _, _, _, _, .whiskerRight q d => .whiskerRight _ (d.tensorLeft z)

/-- `⊗ⁿ⁺¹ (x, z) = ⊗ⁿ x ⊗ z` in a Gray monoid. -/
theorem IsGrayMonoid.tensorPow_snoc (hG : IsGrayMonoid S π ν) (z : M) {n : ℕ} {X : Fin (n + 1) → M}
    {x : Fin n → M} (hx : ∀ i, X i.castSucc = x i) (hz : X (Fin.last n) = z) :
    tensorPow S U X = S.tensorObj (tensorPow S U x) z := by
  induction n with
  | zero =>
    change S.tensorObj (X (Fin.last 0)) U.unit = S.tensorObj U.unit z
    rw [hz, hG.tensorObj_unit_left, hG.tensorObj_unit_right]
  | succ n ih =>
    change S.tensorObj (X (Fin.castSucc 0)) (tensorPow S U fun i => X i.succ) =
      S.tensorObj (S.tensorObj (x 0) (tensorPow S U fun i => x i.succ)) z
    rw [hx, ih (fun i => (congrArg X (Fin.succ_castSucc i)).trans (hx i.succ))
      ((congrArg X (Fin.succ_last n)).trans hz), hG.tensorObj_assoc]

/-- `⊗ⁿ⁺¹ (f, 1_z) = ⊗ⁿ f ⊗ 1_z` in a Gray monoid. -/
theorem IsGrayMonoid.tensorPowHom_snoc_heq (hG : IsGrayMonoid S π ν) (z : M) {n : ℕ}
    {X Y : Fin (n + 1) → M} {x y : Fin n → M} (F : ∀ i, X i ⟶ Y i) (f : ∀ i, x i ⟶ y i)
    (hx : ∀ i, X i.castSucc = x i) (hy : ∀ i, Y i.castSucc = y i) (hX : X (Fin.last n) = z)
    (hY : Y (Fin.last n) = z) (hf : ∀ i, HEq (F i.castSucc) (f i))
    (hF : HEq (F (Fin.last n)) (𝟙 z)) :
    HEq (tensorPowHom S U F) (S.tensorHom (tensorPowHom S U f) (𝟙 z)) := by
  have C : ∀ {a a' b b' : M} (p : a = a') (q : b = b') {k : a ⟶ b} {k' : a' ⟶ b'},
      k ≫ eqToHom q = eqToHom p ≫ k' → HEq k k' := by
    intro _ _ _ _ p q _ _ h
    exact (conj_eqToHom_iff_heq _ _ p q).1
      (by rw [(comp_eqToHom_iff q _ _).1 h, Category.assoc])
  have T : ∀ {a b c d a' b' c' d' : M} {k : a ⟶ b} {k' : a' ⟶ b'} {l : c ⟶ d}
      {l' : c' ⟶ d'}, a = a' → b = b' → c = c' → d = d' → HEq k k' → HEq l l' →
      HEq (S.tensorHom k l) (S.tensorHom k' l') := by
    intro a b c d a' b' c' d' k k' l l' ha hb hc hd hk hl
    subst ha hb hc hd; cases hk; cases hl; rfl
  induction n with
  | zero =>
    change HEq (S.tensorHom (F (Fin.last 0)) (𝟙 U.unit)) (S.tensorHom (𝟙 U.unit) (𝟙 z))
    obtain ⟨e, -⟩ := hG.rNat (𝟙 z)
    obtain ⟨e', -⟩ := hG.lNat (𝟙 z)
    simp only [hG.rApp] at e
    simp only [hG.lApp] at e'
    exact (T hX hY rfl rfl hF HEq.rfl).trans ((C _ _ e).trans (C _ _ e').symm)
  | succ n ih =>
    change HEq (S.tensorHom (F (Fin.castSucc 0)) (tensorPowHom S U fun i => F i.succ))
      (S.tensorHom (S.tensorHom (f 0) (tensorPowHom S U fun i => f i.succ)) (𝟙 z))
    have hx' : ∀ i, X (Fin.castSucc i).succ = x i.succ :=
      fun i => (congrArg X (Fin.succ_castSucc i)).trans (hx i.succ)
    have hy' : ∀ i, Y (Fin.castSucc i).succ = y i.succ :=
      fun i => (congrArg Y (Fin.succ_castSucc i)).trans (hy i.succ)
    have hX' := (congrArg X (Fin.succ_last n)).trans hX
    have hY' := (congrArg Y (Fin.succ_last n)).trans hY
    obtain ⟨e, -⟩ := hG.assocNat (f 0) (tensorPowHom S U fun i => f i.succ) (𝟙 z)
    simp only [hG.assocApp] at e
    refine HEq.trans ?_ (C _ _ e).symm
    exact T (hx 0) (hy 0) (hG.tensorPow_snoc z hx' hX') (hG.tensorPow_snoc z hy' hY') (hf 0)
      (ih (fun i => F i.succ) (fun i => f i.succ) hx' hy' hX' hY'
        (fun i => (congr_arg_heq F (Fin.succ_castSucc i)).trans (hf i.succ))
        ((congr_arg_heq F (Fin.succ_last n)).trans hF))

/-- The family of 1-cells `(f₀, …, fₙ₋₁, 1_z)` over the words `x z` and `y z`. -/
def snocHom (z : M) {n : ℕ} {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) :
    ∀ i, Fin.snoc (α := fun _ => M) x z i ⟶ Fin.snoc (α := fun _ => M) y z i :=
  Fin.lastCases
    (motive := fun i => Fin.snoc (α := fun _ => M) x z i ⟶ Fin.snoc (α := fun _ => M) y z i)
    (eqToHom (Fin.snoc_last (α := fun _ => M) z x) ≫ 𝟙 z ≫
      eqToHom (Fin.snoc_last (α := fun _ => M) z y).symm)
    (fun j => eqToHom (Fin.snoc_castSucc (α := fun _ => M) z x j) ≫ f j ≫
      eqToHom (Fin.snoc_castSucc (α := fun _ => M) z y j).symm)

/-- The first `n` members of `snocHom z f` are those of `f`. -/
theorem snocHom_castSucc_heq (z : M) {n : ℕ} {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) (i : Fin n) :
    HEq (snocHom z f i.castSucc) (f i) := by
  simp only [snocHom, Fin.lastCases_castSucc]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The last member of `snocHom z f` is `1_z`. -/
theorem snocHom_last_heq (z : M) {n : ℕ} {x y : Fin n → M} (f : ∀ i, x i ⟶ y i) :
    HEq (snocHom z f (Fin.last n)) (𝟙 z) := by
  simp only [snocHom, Fin.lastCases_last]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- `f ⊗ 1_z` as a 1-cell between the tensor products `⊗ⁿ⁺¹ (x, z) = ⊗ⁿ x ⊗ z` and
`⊗ᵐ⁺¹ (y, z) = ⊗ᵐ y ⊗ z`. -/
def tensorRightHom (hG : IsGrayMonoid S π ν) (z : M) {a b : Σ n, Fin n → M}
    (f : tensorPow S U a.2 ⟶ tensorPow S U b.2) :
    tensorPow S U (Fin.snoc (α := fun _ => M) a.2 z) ⟶
      tensorPow S U (Fin.snoc (α := fun _ => M) b.2 z) :=
  eqToHom (hG.tensorPow_snoc z (Fin.snoc_castSucc (α := fun _ => M) z a.2) (Fin.snoc_last _ _)) ≫
    S.tensorHom f (𝟙 z) ≫ eqToHom
      (hG.tensorPow_snoc z (Fin.snoc_castSucc (α := fun _ => M) z b.2) (Fin.snoc_last _ _)).symm

theorem tensorRightHom_heq (hG : IsGrayMonoid S π ν) (z : M) {a b : Σ n, Fin n → M}
    (f : tensorPow S U a.2 ⟶ tensorPow S U b.2) :
    HEq (tensorRightHom hG z f) (S.tensorHom f (𝟙 z)) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- `⊗ⁿ⁺¹ (f, 1_z)` is `⊗ⁿ f ⊗ 1_z`. -/
theorem tensorPowHom_snocHom (hG : IsGrayMonoid S π ν) (z : M) {n : ℕ} {x y : Fin n → M}
    (f : ∀ i, x i ⟶ y i) : tensorPowHom S U (snocHom z f) =
      tensorRightHom hG z (a := ⟨n, x⟩) (b := ⟨n, y⟩) (tensorPowHom S U f) :=
  (conj_eqToHom_iff_heq _ _
    (hG.tensorPow_snoc z (Fin.snoc_castSucc (α := fun _ => M) z _) (Fin.snoc_last _ _))
    (hG.tensorPow_snoc z (Fin.snoc_castSucc (α := fun _ => M) z _) (Fin.snoc_last _ _))).2
    (hG.tensorPowHom_snoc_heq z _ f (Fin.snoc_castSucc (α := fun _ => M) z _)
      (Fin.snoc_castSucc (α := fun _ => M) z _) (Fin.snoc_last _ _) (Fin.snoc_last _ _)
      (snocHom_castSucc_heq z f) (snocHom_last_heq z f))

/-- `σ ⊔ id` fixes the last letter. -/
theorem _root_.Equiv.Perm.sumOneRight_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sumOneRight (Fin.last n) = Fin.last n := by
  simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_last, Equiv.sumCongr_apply,
    Equiv.Perm.coe_one, Sum.map_inr, id_eq, finSumFinEquiv_apply_right]
  rfl

/-- `σ ⊔ id` is `σ` on the first `n` letters. -/
theorem _root_.Equiv.Perm.sumOneRight_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    σ.sumOneRight i.castSucc = (σ i).castSucc := by
  simp only [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castSucc, Equiv.sumCongr_apply,
    Sum.map_inl, finSumFinEquiv_apply_left]
  rfl

omit [Bicategory.{w, v} M] [Bicategory.Strict M] in
/-- The word `x z` read in the order of `σ ⊔ id`. -/
theorem snoc_eq_comp_sumOneRight (z : M) {n : ℕ} {σ : Equiv.Perm (Fin n)} {x y : Fin n → M}
    (h : y = x ∘ σ) :
    Fin.snoc (α := fun _ => M) y z = Fin.snoc (α := fun _ => M) x z ∘ σ.sumOneRight := by
  subst h; funext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, σ.sumOneRight_last, Fin.snoc_last]
  · simp only [Function.comp_apply, σ.sumOneRight_castSucc, Fin.snoc_castSucc]

/-- If `g` is `f` in the order of `σ`, then `(g, 1_z)` is `(f, 1_z)` in the order of `σ ⊔ id`. -/
theorem snocHom_heq (z : M) {n : ℕ} {σ : Equiv.Perm (Fin n)} {x y x' y' : Fin n → M}
    {f : ∀ i, x i ⟶ y i} {g : ∀ i, x' i ⟶ y' i} (hg : ∀ i, HEq (g i) (f (σ i)))
    (i : Fin (n + 1)) : HEq (snocHom z g i) (snocHom z f (σ.sumOneRight i)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (snocHom_last_heq z g).trans ((snocHom_last_heq z f).symm.trans
      (congr_arg_heq (snocHom z f) σ.sumOneRight_last.symm))
  · exact (snocHom_castSucc_heq z g j).trans ((hg j).trans ((snocHom_castSucc_heq z f _).symm.trans
      (congr_arg_heq (snocHom z f) (σ.sumOneRight_castSucc j).symm)))

/-- A string tensored with `z` on the right: the word `x` becomes `x z`, the label `f` becomes
`f ⊗ 1_z`, and `β^σ` becomes `β^{σ ⊔ id}`, where `σ ⊔ id` fixes the last letter.

See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 125. -/
def UnbiasedWire.tensorRight (hG : IsGrayMonoid S π ν) (z : M) :
    {a b : Σ n, Fin n → M} → UnbiasedWire S U a b →
    UnbiasedWire S U ⟨a.1 + 1, Fin.snoc (α := fun _ => M) a.2 z⟩
      ⟨b.1 + 1, Fin.snoc (α := fun _ => M) b.2 z⟩
  | _, _, .arc f => .arc (tensorRightHom hG z f)
  | _, _, .braid σ _ _ h => .braid σ.sumOneRight _ _ (snoc_eq_comp_sumOneRight z h)
  | _, _, .id _ => .id _
  | _, _, .comp p q => .comp (p.tensorRight hG z) (q.tensorRight hG z)

/-- A string tensored with `z` on the right stands for `- ⊗ 1_z` of its 1-cell: for `β^σ` this is
(USS.2). -/
theorem UnbiasedWire.eval_tensorRight (E : UnbiasedSemistrictSymmetricMonoidal S π ν) (z : M)
    {a b : Σ n, Fin n → M} (p : UnbiasedWire S U a b) :
    (p.tensorRight E.isGrayMonoid z).eval E = tensorRightHom E.isGrayMonoid z (p.eval E) := by
  induction p with
  | arc f => rfl
  | braid σ x y h =>
    subst h
    have hx : (fun i => Fin.snoc (α := fun _ => M) x z (Fin.castAdd 1 i)) = x :=
      funext (Fin.snoc_castSucc (α := fun _ => M) z x)
    have hz : tensorPow S U (fun i => Fin.snoc (α := fun _ => M) x z (Fin.natAdd _ i)) = z :=
      (E.isGrayMonoid.tensorObj_unit_right _).trans (Fin.snoc_last (α := fun _ => M) z x)
    refine eq_of_heq ((eval_braid_heq E _ _ _ _).trans ((E.braid_sum_right σ _).trans ?_))
    rw [hx, hz]
    exact (tensorRightHom_heq E.isGrayMonoid z (a := ⟨_, x⟩) (b := ⟨_, x ∘ σ⟩) (E.braid σ x)).symm
  | id a =>
    obtain ⟨e, -⟩ := E.isGrayMonoid.isCubical.1 (tensorPow S U a.2, z)
    refine eq_of_heq (HEq.trans ?_ (tensorRightHom_heq E.isGrayMonoid z (𝟙 _)).symm)
    exact (congr_arg_heq (fun c => 𝟙 c) (E.isGrayMonoid.tensorPow_snoc z
      (Fin.snoc_castSucc (α := fun _ => M) z _) (Fin.snoc_last _ _))).trans (heq_of_eq e.symm)
  | comp p q hp hq =>
    obtain ⟨e, -⟩ := E.isGrayMonoid.isCubical.2.2 (p.eval E) (q.eval E) (𝟙 z)
    have h : S.tensorHom (p.eval E) (𝟙 z) ≫ S.tensorHom (q.eval E) (𝟙 z) =
        S.tensorHom (p.eval E ≫ q.eval E) (𝟙 z) :=
      e.symm.trans (congrArg S.tensor.map (Prod.ext rfl (Bicategory.Strict.id_comp _)))
    refine (congrArg₂ (· ≫ ·) hp hq).trans ?_
    simp only [tensorRightHom, eval, ← h, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]

/-- The coupon between two ordinary strings with equal labels. -/
def UnbiasedDiagram.relabel {E : UnbiasedSemistrictSymmetricMonoidal S π ν} {a b : Σ n, Fin n → M}
    {f g : tensorPow S U a.2 ⟶ tensorPow S U b.2} (h : f = g) :
    UnbiasedDiagram E (.arc f) (.arc g) :=
  .coupon (eqToHom h)

/-- A diagram tensored with `z` on the right: the label `φ` of a coupon becomes `φ ⊗ 1_{1_z}`, and
the marked coupons at `σ` become those at `σ ⊔ id`, for `β^σ_{(f)}` after `⊗ⁿ f ⊗ 1_z` has been
read as `⊗ⁿ⁺¹ (f, 1_z)`.

See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 125. -/
def UnbiasedDiagram.tensorRight {E : UnbiasedSemistrictSymmetricMonoidal S π ν} (z : M) :
    {a b : Σ n, Fin n → M} → {p q : UnbiasedWire S U a b} → UnbiasedDiagram E p q →
    UnbiasedDiagram E (p.tensorRight E.isGrayMonoid z) (q.tensorRight E.isGrayMonoid z)
  | _, _, p, q, .coupon φ => .coupon (eqToHom (p.eval_tensorRight E z) ≫
      (eqToHom _ ◁ S.tensor.map₂ (φ ×ₘ 𝟙 (𝟙 z)) ▷ eqToHom _) ≫
        eqToHom (q.eval_tensorRight E z).symm)
  | _, _, _, _, .braidNat σ f g hx hy hg =>
      .vcomp (.whiskerRight _ (.relabel (tensorPowHom_snocHom E.isGrayMonoid z f).symm))
        (.vcomp
          (.braidNat σ.sumOneRight (snocHom z f) (snocHom z g) (snoc_eq_comp_sumOneRight z hx)
            (snoc_eq_comp_sumOneRight z hy) (snocHom_heq z hg))
          (.whiskerLeft _ (.relabel (tensorPowHom_snocHom E.isGrayMonoid z g))))
  | _, _, _, _, .braidNatInv σ f g hx hy hg =>
      .vcomp (.whiskerLeft _ (.relabel (tensorPowHom_snocHom E.isGrayMonoid z g).symm))
        (.vcomp
          (.braidNatInv σ.sumOneRight (snocHom z f) (snocHom z g) (snoc_eq_comp_sumOneRight z hx)
            (snoc_eq_comp_sumOneRight z hy) (snocHom_heq z hg))
          (.whiskerRight _ (.relabel (tensorPowHom_snocHom E.isGrayMonoid z f))))
  | _, _, _, _, .X σ σ' ρ x y w h h' hρ => .X _ _ ρ.sumOneRight _ _ _ _ _ (by
      subst hρ
      simp only [Equiv.Perm.sumOneRight, ← Equiv.permCongr_mul, Equiv.Perm.sumCongr_mul, mul_one])
  | _, _, _, _, .XInv σ σ' ρ x y w h h' hρ => .XInv _ _ ρ.sumOneRight _ _ _ _ _ (by
      subst hρ
      simp only [Equiv.Perm.sumOneRight, ← Equiv.permCongr_mul, Equiv.Perm.sumCongr_mul, mul_one])
  | _, _, _, _, .Xe ρ x hρ => .Xe ρ.sumOneRight _ (by
      subst hρ; ext i
      simp only [Equiv.Perm.sumOneRight, Equiv.Perm.sumCongr_one, Equiv.permCongr_apply,
        Equiv.Perm.coe_one, id_eq, Equiv.apply_symm_apply])
  | _, _, _, _, .XeInv ρ x hρ => .XeInv ρ.sumOneRight _ (by
      subst hρ; ext i
      simp only [Equiv.Perm.sumOneRight, Equiv.Perm.sumCongr_one, Equiv.permCongr_apply,
        Equiv.Perm.coe_one, id_eq, Equiv.apply_symm_apply])
  | _, _, _, _, .id p => .id _
  | _, _, _, _, .vcomp d d' => .vcomp (d.tensorRight z) (d'.tensorRight z)
  | _, _, _, _, .whiskerLeft p d => .whiskerLeft _ (d.tensorRight z)
  | _, _, _, _, .whiskerRight q d => .whiskerRight _ (d.tensorRight z)

end CategoryTheory.Bicategory
