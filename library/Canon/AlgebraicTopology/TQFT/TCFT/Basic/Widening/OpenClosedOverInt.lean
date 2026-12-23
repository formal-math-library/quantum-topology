import Canon.AlgebraicTopology.TQFT.TCFT.Basic


namespace OpenClosedTCFTOverInt

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

def deg0 (n : ℤ) : Submodule ℤ ℤ where
  carrier := {x | n = 0 ∨ x = 0}
  add_mem' := by
    rintro a b (h | rfl) hb
    · exact Or.inl h
    · simpa using hb
  zero_mem' := Or.inr rfl
  smul_mem' := by
    rintro r x (h | rfl)
    · exact Or.inl h
    · exact Or.inr (smul_zero r)

@[instance_reducible]
def deg0Decomposition : DirectSum.Decomposition deg0 :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof ℤ ℤ (fun n => deg0 n) 0 ∘ₗ
      LinearMap.id.codRestrict (deg0 0) (fun _ => Or.inl rfl))
    (by ext; simp; rfl)
    (by
      refine DirectSum.linearMap_ext ℤ fun i => ?_
      apply LinearMap.ext
      rintro ⟨x, hx | hx⟩
      · subst hx; simp; rfl
      · subst hx
        have h0 : (⟨0, Or.inr rfl⟩ : deg0 i) = 0 := rfl
        rw [h0, map_zero, map_zero])

theorem deg0_mul {p q : ℤ} {f g : ℤ} (hf : p = 0 ∨ f = 0) (hg : q = 0 ∨ g = 0) :
    p + q = 0 ∨ f * g = 0 := by
  rcases hf with rfl | rfl
  · rcases hg with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (mul_zero f)
  · exact Or.inr (zero_mul g)

theorem deg0_interchange {p q : ℤ} {f g f' g' : ℤ} (hf : p = 0 ∨ f = 0) :
    f * g * (f' * g') = (p * q).negOnePow • (f * f' * (g * g')) := by
  rcases hf with rfl | rfl
  · simp only [zero_mul, Int.negOnePow_zero, one_smul]; ring
  · simp

theorem deg0_braid {p q : ℤ} {f g : ℤ} (hf : p = 0 ∨ f = 0) :
    f * g * 1 = (p * q).negOnePow • (1 * (g * f)) := by
  rcases hf with rfl | rfl
  · simp only [zero_mul, Int.negOnePow_zero, one_smul]; ring
  · simp

theorem deg0_leibniz (p : ℤ) (f g : ℤ) : (0 : ℤ) = 0 * g + p.negOnePow • (f * 0) := by simp

theorem mul_neg_one_comm (a : ℤ) : a * -1 = -1 * a := by ring

theorem mul_mul_neg_one_comm (a b : ℤ) : a * b * -1 = -1 * (a * b) := by ring

theorem z_add_mul (a b c : ℤ) : (a + b) * c = a * c + b * c := add_mul a b c

theorem z_mul_add (a b c : ℤ) : a * (b + c) = a * b + a * c := mul_add a b c

theorem z_smul_mul (r a b : ℤ) : (r • a) * b = r • (a * b) := smul_mul_assoc r a b

theorem z_mul_smul (r a b : ℤ) : a * (r • b) = r • (a * b) := mul_smul_comm r a b

theorem z_assoc (f g h : ℤ) : f * g * h * 1 = 1 * (f * (g * h)) := by ring

def ZPt : Type := PUnit.{1}

def ZPt.pt : ZPt := PUnit.unit

instance : Category.{0} ZPt where
  Hom _ _ := ℤ
  id _ := (1 : ℤ)
  comp f g := (f * g : ℤ)
  id_comp f := one_mul (f : ℤ)
  comp_id f := mul_one (f : ℤ)
  assoc f g h := mul_assoc (f : ℤ) g h

instance : Preadditive ZPt where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℤ)
  add_comp _ _ _ f f' g := z_add_mul f f' g
  comp_add _ _ _ f g g' := z_mul_add f g g'

instance : Linear ℤ ZPt where
  homModule _ _ := inferInstanceAs (Module ℤ ℤ)
  smul_comp _ _ _ r f g := z_smul_mul r f g
  comp_smul _ _ _ f r g := z_mul_smul r f g

instance : ChainDGCategory ℤ ZPt where
  homDeg _ _ := deg0
  decomposition _ _ := deg0Decomposition
  d _ _ := 0
  d_mem _ := Or.inr rfl
  d_d _ := rfl
  id_mem _ := Or.inl rfl
  comp_mem hf hg := deg0_mul hf hg
  d_comp f g hg := by simp

def zTensor : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun a b => a * b) add_mul smul_mul_assoc mul_add mul_smul_comm

instance : DGSymmetricMonoidalCategory ℤ ZPt where
  tensorObj X _ := X
  tensorHom := zTensor
  tensorHom_mem := by
    intro _ _ _ _ _ _ _ _ hf hg
    exact deg0_mul hf hg
  d_tensorHom := by
    intro _ _ _ _ p f g _
    exact deg0_leibniz p f g
  tensorHom_id _ _ := mul_one (1 : ℤ)
  tensorHom_comp := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hf _
    exact deg0_interchange hf
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := ⟨Or.inl rfl, rfl⟩
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    exact z_assoc f g h
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := ⟨Or.inl rfl, rfl⟩
  braiding_naturality := by
    intro _ _ _ _ _ _ _ _ hf _
    exact deg0_braid hf
  pentagon _ _ _ _ := rfl
  hexagon _ _ _ := rfl
  symmetry _ _ := mul_one (1 : ℤ)

def val {X Y : ZPt} (f : X ⟶ Y) : ℤ := f

def negOne (X Y : ZeroCycleCategory ZPt) : X ⟶ Y := ⟨(-1 : ℤ), Or.inl rfl, rfl⟩

instance isIso_negOne (X Y : ZeroCycleCategory ZPt) : IsIso (negOne X Y) :=
  ⟨⟨negOne Y X, WideSubcategory.hom_ext _ rfl, WideSubcategory.hom_ext _ rfl⟩⟩

def negFunctor : DGSymmetricMonoidalFunctor ℤ ZPt ZPt where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := (-1 : ℤ)
  μ_mem _ _ := ⟨Or.inl rfl, rfl⟩
  μ_natural f g := mul_mul_neg_one_comm f g
  associativity _ _ _ := rfl
  symmetry _ _ := rfl

theorem negFunctor_isHSplit : negFunctor.IsHSplit := fun X Y => by
  show IsIso ((Quotient.functor (zeroBoundaryRel ZPt)).map (negOne _ _))
  infer_instance

theorem id_isHSplit : (DGSymmetricMonoidalFunctor.id ℤ ZPt).IsHSplit := fun X Y => by
  show IsIso ((Quotient.functor _).map (𝟙 (⟨tensorObj X Y⟩ : ZeroCycleCategory ZPt)))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

abbrev fam : Type → Type := fun _ => ZPt

def indNeg : ∀ {Λ Λ' : Type}, (Λ → Λ') → DGSymmetricMonoidalFunctor ℤ (fam Λ) (fam Λ') :=
  fun _ => negFunctor

def ocId : OpenClosedTCFT ℤ ZPt fam := ⟨Bool, .id ℤ ZPt, id_isHSplit⟩

def ocNeg : OpenClosedTCFT ℤ ZPt fam := ⟨Bool, negFunctor, negFunctor_isHSplit⟩

def swapHom : OpenClosedTCFT.Hom indNeg ocId ocId where
  toFun := not
  hom :=
    { app := fun _ => (-1 : ℤ)
      app_mem := fun _ => ⟨Or.inl rfl, rfl⟩
      naturality := fun f => mul_neg_one_comm f
      app_μ := fun _ _ => rfl }

theorem openClosedTCFT_over_int :
    val (ocNeg.toDGSymmetricMonoidalFunctor.μ ZPt.pt ZPt.pt) = -1 ∧
      val ((negFunctor.comp negFunctor).μ ZPt.pt ZPt.pt) = 1 ∧
      ∃ η : OpenClosedTCFT.Hom indNeg ocId ocId,
        η.toFun true = false ∧ val (η.hom.app ZPt.pt) = -1 :=
  ⟨rfl, rfl, ⟨swapHom, rfl, rfl⟩⟩

theorem int_not_isField : ¬ IsField ℤ := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (two_ne_zero : (2 : ℤ) ≠ 0)
  omega

theorem indNeg_id_ne_id :
    val ((indNeg (id : Bool → Bool)).μ ZPt.pt ZPt.pt) ≠
      val ((DGSymmetricMonoidalFunctor.id ℤ (fam Bool)).μ ZPt.pt ZPt.pt) := by
  show (-1 : ℤ) ≠ 1
  decide


namespace Dual

def mul (f g : ℤ × ℤ) : ℤ × ℤ := (f.1 * g.1, f.1 * g.2 + f.2 * g.1)

theorem one_mul' (f : ℤ × ℤ) : mul (1, 0) f = f := by
  ext <;> simp [mul]

theorem mul_one' (f : ℤ × ℤ) : mul f (1, 0) = f := by
  ext <;> simp [mul]

theorem mul_assoc' (f g h : ℤ × ℤ) : mul (mul f g) h = mul f (mul g h) := by
  ext <;> simp [mul] <;> ring

theorem mul_comm' (f g : ℤ × ℤ) : mul f g = mul g f := by
  ext <;> simp [mul] <;> ring

theorem add_mul' (f f' g : ℤ × ℤ) : mul (f + f') g = mul f g + mul f' g := by
  ext <;> simp [mul] <;> ring

theorem mul_add' (f g g' : ℤ × ℤ) : mul f (g + g') = mul f g + mul f g' := by
  ext <;> simp [mul] <;> ring

theorem smul_mul' (r : ℤ) (f g : ℤ × ℤ) : mul (r • f) g = r • mul f g := by
  ext <;> simp [mul] <;> ring

theorem mul_smul' (f : ℤ × ℤ) (r : ℤ) (g : ℤ × ℤ) : mul f (r • g) = r • mul f g := by
  ext <;> simp [mul] <;> ring

def KObj : Type := PUnit.{1}

def KObj.pt : KObj := PUnit.unit

instance : Category.{0} KObj where
  Hom _ _ := ℤ × ℤ
  id _ := (1, 0)
  comp f g := mul f g
  id_comp := one_mul'
  comp_id := mul_one'
  assoc := mul_assoc'

instance : Preadditive KObj where
  homGroup _ _ := inferInstanceAs (AddCommGroup (ℤ × ℤ))
  add_comp _ _ _ f f' g := add_mul' f f' g
  comp_add _ _ _ f g g' := mul_add' f g g'

instance : Linear ℤ KObj where
  homModule _ _ := inferInstanceAs (Module ℤ (ℤ × ℤ))
  smul_comp _ _ _ r f g := smul_mul' r f g
  comp_smul _ _ _ f r g := mul_smul' f r g

def deg (n : ℤ) : Submodule ℤ (ℤ × ℤ) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ (n ≠ 1 → x.2 = 0)}
  add_mem' := by
    intro x y hx hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [hx.1 h, hy.1 h]
    · simp [hx.2 h, hy.2 h]
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    intro c x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp [hx.1 h]
    · simp [hx.2 h]

def dLin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (3 * x.2, 0)
  map_add' := by
    intro x y
    ext
    · simp
      ring
    · simp
  map_smul' := by
    intro c x
    ext
    · simp
      ring
    · simp

theorem dLin_apply (x : ℤ × ℤ) : dLin x = (3 * x.2, 0) := rfl

def p0 : (ℤ × ℤ) →+ deg 0 where
  toFun x := ⟨(x.1, 0), ⟨fun h => absurd rfl h, fun _ => rfl⟩⟩
  map_zero' := rfl
  map_add' := by
    intro x y
    ext <;> simp

def p1 : (ℤ × ℤ) →+ deg 1 where
  toFun x := ⟨(0, x.2), ⟨fun _ => rfl, fun h => absurd rfl h⟩⟩
  map_zero' := rfl
  map_add' := by
    intro x y
    ext <;> simp

noncomputable def dec : (ℤ × ℤ) →+ DirectSum ℤ fun i => deg i :=
  (DirectSum.of (fun i => deg i) 0).comp p0 + (DirectSum.of (fun i => deg i) 1).comp p1

theorem dec_left : (DirectSum.coeAddMonoidHom deg).comp dec = AddMonoidHom.id _ := by
  ext x <;> simp [dec, p0, p1]

theorem dec_apply (x : ℤ × ℤ) :
    dec x = DirectSum.of (fun i => deg i) 0 (p0 x) + DirectSum.of (fun i => deg i) 1 (p1 x) :=
  rfl

theorem p0_zero_snd (u : ℤ) (h : (u, (0 : ℤ)) ∈ deg 0) : p0 (u, 0) = ⟨(u, 0), h⟩ := rfl

theorem p1_zero_snd (u : ℤ) : p1 (u, 0) = 0 := rfl

theorem p0_zero_fst (v : ℤ) : p0 (0, v) = 0 := rfl

theorem p1_zero_fst (v : ℤ) (h : ((0 : ℤ), v) ∈ deg 1) : p1 (0, v) = ⟨(0, v), h⟩ := rfl

theorem dec_right : dec.comp (DirectSum.coeAddMonoidHom deg) = AddMonoidHom.id _ := by
  refine DirectSum.addHom_ext fun i y => ?_
  rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply, dec_apply]
  obtain ⟨⟨u, v⟩, hy⟩ := y
  have h1 : i ≠ 0 → u = 0 := hy.1
  have h2 : i ≠ 1 → v = 0 := hy.2
  by_cases hi0 : i = 0
  · subst hi0
    have hv : v = 0 := h2 (by decide)
    subst hv
    rw [p1_zero_snd, map_zero, add_zero, p0_zero_snd u hy]
  · by_cases hi1 : i = 1
    · subst hi1
      have hu : u = 0 := h1 (by decide)
      subst hu
      rw [p0_zero_fst, map_zero, zero_add, p1_zero_fst v hy]
    · have hu : u = 0 := h1 hi0
      have hv : v = 0 := h2 hi1
      subst hu
      subst hv
      rw [p0_zero_fst, p1_zero_snd, map_zero, map_zero, add_zero]
      exact (map_zero (DirectSum.of (fun i => deg i) i)).symm

@[instance_reducible]
noncomputable def degDecomp : DirectSum.Decomposition deg :=
  DirectSum.Decomposition.ofAddHom deg dec dec_left dec_right

theorem one_mem_deg : ((1 : ℤ), (0 : ℤ)) ∈ deg 0 := ⟨fun h => absurd rfl h, fun _ => rfl⟩

theorem two_mem_deg : ((2 : ℤ), (0 : ℤ)) ∈ deg 0 := ⟨fun h => absurd rfl h, fun _ => rfl⟩

theorem eps_mem_deg : ((0 : ℤ), (1 : ℤ)) ∈ deg 1 := ⟨fun _ => rfl, fun h => absurd rfl h⟩

theorem mul_mem_deg {p q : ℤ} {f g : ℤ × ℤ} (hf : f ∈ deg p) (hg : g ∈ deg q) :
    mul f g ∈ deg (p + q) := by
  obtain ⟨a, b⟩ := f
  obtain ⟨a', b'⟩ := g
  have hf1 : p ≠ 0 → a = 0 := hf.1
  have hf2 : p ≠ 1 → b = 0 := hf.2
  have hg1 : q ≠ 0 → a' = 0 := hg.1
  have hg2 : q ≠ 1 → b' = 0 := hg.2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show a * a' = 0
    by_cases hp : p = 0
    · have hq : q ≠ 0 := by omega
      rw [hg1 hq, mul_zero]
    · rw [hf1 hp, zero_mul]
  · show a * b' + b * a' = 0
    by_cases hp : p = 0
    · have hq : q ≠ 1 := by omega
      have hp1 : p ≠ 1 := by omega
      rw [hg2 hq, hf2 hp1, mul_zero, zero_mul, add_zero]
    · by_cases hq : q = 0
      · have hp1 : p ≠ 1 := by omega
        have hq1 : q ≠ 1 := by omega
        rw [hg2 hq1, hf2 hp1, mul_zero, zero_mul, add_zero]
      · rw [hf1 hp, hg1 hq, mul_zero, zero_mul, add_zero]

theorem dLin_mem_deg {n : ℤ} {f : ℤ × ℤ} (hf : f ∈ deg n) : dLin f ∈ deg (n - 1) := by
  refine ⟨fun h => ?_, fun _ => rfl⟩
  have hn : n ≠ 1 := by omega
  show 3 * f.2 = 0
  rw [hf.2 hn, mul_zero]

theorem dLin_dLin (f : ℤ × ℤ) : dLin (dLin f) = 0 := by
  ext <;> simp [dLin_apply]

theorem dLin_one : dLin ((1 : ℤ), (0 : ℤ)) = 0 := by
  ext <;> simp [dLin_apply]

theorem dLin_two : dLin ((2 : ℤ), (0 : ℤ)) = 0 := by
  ext <;> simp [dLin_apply]

theorem fst_eq_zero_of_odd {p : ℤ} {f : ℤ × ℤ} (hf : f ∈ deg p) (hp : Odd p) : f.1 = 0 :=
  hf.1 (fun h => by subst h; exact absurd hp (by decide))

theorem snd_eq_zero_of_even {p : ℤ} {f : ℤ × ℤ} (hf : f ∈ deg p) (hp : Even p) : f.2 = 0 :=
  hf.2 (fun h => by subst h; exact absurd hp (by decide))

theorem dLin_mul_right (f : ℤ × ℤ) {g : ℤ × ℤ} {q : ℤ} (hg : g ∈ deg q) :
    dLin (mul f g) = mul f (dLin g) + q.negOnePow • mul (dLin f) g := by
  obtain ⟨a, b⟩ := f
  obtain ⟨a', b'⟩ := g
  rcases Int.even_or_odd q with hq | hq
  · have hb' : b' = 0 := snd_eq_zero_of_even hg hq
    subst hb'
    rw [Int.negOnePow_even q hq, one_smul]
    ext <;> simp [mul, dLin_apply]
    ring
  · have ha' : a' = 0 := fst_eq_zero_of_odd hg hq
    subst ha'
    rw [Int.negOnePow_odd q hq, Units.neg_smul, one_smul]
    ext <;> simp [mul, dLin_apply] <;> ring

theorem dLin_mul_left {f : ℤ × ℤ} (g : ℤ × ℤ) {p : ℤ} (hf : f ∈ deg p) :
    dLin (mul f g) = mul (dLin f) g + p.negOnePow • mul f (dLin g) := by
  obtain ⟨a, b⟩ := f
  obtain ⟨a', b'⟩ := g
  rcases Int.even_or_odd p with hp | hp
  · have hb : b = 0 := snd_eq_zero_of_even hf hp
    subst hb
    rw [Int.negOnePow_even p hp, one_smul]
    ext <;> simp [mul, dLin_apply]
    ring
  · have ha : a = 0 := fst_eq_zero_of_odd hf hp
    subst ha
    rw [Int.negOnePow_odd p hp, Units.neg_smul, one_smul]
    ext <;> simp [mul, dLin_apply] <;> ring

theorem mul_comm_sign {p q : ℤ} {f g : ℤ × ℤ} (hf : f ∈ deg p) (hg : g ∈ deg q) :
    mul f g = (p * q).negOnePow • mul g f := by
  obtain ⟨a, b⟩ := f
  obtain ⟨a', b'⟩ := g
  rcases Int.even_or_odd (p * q) with h | h
  · rw [Int.negOnePow_even _ h, one_smul]
    exact mul_comm' _ _
  · rw [Int.odd_mul] at h
    have ha : a = 0 := fst_eq_zero_of_odd hf h.1
    have ha' : a' = 0 := fst_eq_zero_of_odd hg h.2
    subst ha
    subst ha'
    rw [Int.negOnePow_odd _ (Int.odd_mul.mpr h), Units.neg_smul, one_smul]
    ext <;> simp [mul]

theorem mul_mul_sign {p q : ℤ} {f : ℤ × ℤ} (f' g : ℤ × ℤ) {g' : ℤ × ℤ}
    (hf : f ∈ deg p) (hg' : g' ∈ deg q) :
    mul (mul f g) (mul f' g') = (p * q).negOnePow • mul (mul f f') (mul g g') := by
  obtain ⟨a, b⟩ := f
  obtain ⟨c, d⟩ := g'
  rcases Int.even_or_odd (p * q) with h | h
  · rw [Int.negOnePow_even _ h, one_smul]
    ext <;> simp [mul] <;> ring
  · have h' := Int.odd_mul.mp h
    have ha : a = 0 := fst_eq_zero_of_odd hf h'.1
    have hc : c = 0 := fst_eq_zero_of_odd hg' h'.2
    subst ha
    subst hc
    rw [Int.negOnePow_odd _ h, Units.neg_smul, one_smul]
    ext <;> simp [mul]

noncomputable instance : ChainDGCategory ℤ KObj where
  homDeg _ _ := deg
  decomposition _ _ := degDecomp
  d _ _ := dLin
  d_mem := fun hf => dLin_mem_deg hf
  d_d := fun f => dLin_dLin f
  id_mem _ := one_mem_deg
  comp_mem := fun hf hg => mul_mem_deg hf hg
  d_comp := fun f _ hg => dLin_mul_right f hg

def mulLin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ mul add_mul' smul_mul' mul_add' (fun c m n => mul_smul' m c n)

theorem mul_assoc_one (f g h : ℤ × ℤ) :
    mul (mul (mul f g) h) (1, 0) = mul (1, 0) (mul f (mul g h)) := by
  rw [mul_one', one_mul', mul_assoc']

theorem mul_comm_sign_one {p q : ℤ} {f g : ℤ × ℤ} (hf : f ∈ deg p) (hg : g ∈ deg q) :
    mul (mul f g) (1, 0) = (p * q).negOnePow • mul (1, 0) (mul g f) := by
  rw [mul_one', one_mul']
  exact mul_comm_sign hf hg

noncomputable instance : DGSymmetricMonoidalCategory ℤ KObj where
  tensorObj X _ := X
  tensorHom := mulLin
  tensorHom_mem := fun hf hg => mul_mem_deg hf hg
  d_tensorHom := fun g hf => dLin_mul_left g hf
  tensorHom_id _ _ := rfl
  tensorHom_comp := fun f' g _ hf hg' => mul_mul_sign f' g hf hg'
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := ⟨one_mem_deg, dLin_one⟩
  associator_naturality := fun f g h => mul_assoc_one f g h
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := ⟨one_mem_deg, dLin_one⟩
  braiding_naturality := fun hf hg => mul_comm_sign_one hf hg
  pentagon _ _ _ _ := rfl
  hexagon _ _ _ := rfl
  symmetry _ _ := rfl

def dval {X Y : KObj} (f : X ⟶ Y) : ℤ × ℤ := f

def two (X Y : KObj) : X ⟶ Y := ((2 : ℤ), (0 : ℤ))

def eps (X Y : KObj) : X ⟶ Y := ((0 : ℤ), (1 : ℤ))

theorem two_closed (X Y : KObj) : closedDegZero KObj (two X Y) :=
  ⟨two_mem_deg, dLin_two⟩

noncomputable def twoFunctor : DGSymmetricMonoidalFunctor ℤ KObj KObj where
  toFunctor := 𝟭 KObj
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mem := fun h => h
  map_d := fun _ => rfl
  μ _ _ := two _ _
  μ_mem _ _ := two_closed _ _
  μ_natural := fun f g => mul_comm' (mul f g) (2, 0)
  associativity _ _ _ := rfl
  symmetry _ _ := rfl

theorem quot_comp_eq_id {X Y : ZeroCycleCategory KObj} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : zeroBoundaryRel KObj (f ≫ g) (𝟙 X)) :
    (Quotient.functor (zeroBoundaryRel KObj)).map f ≫
      (Quotient.functor (zeroBoundaryRel KObj)).map g = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, CategoryTheory.Quotient.sound _ h,
    CategoryTheory.Functor.map_id]

theorem twoFunctor_isHSplit : twoFunctor.IsHSplit := by
  intro X Y
  show IsIso _
  refine ⟨⟨(Quotient.functor _).map ⟨two _ _, two_closed _ _⟩, ?_, ?_⟩⟩
  · exact quot_comp_eq_id _ _ ⟨eps _ _, eps_mem_deg, rfl⟩
  · exact quot_comp_eq_id _ _ ⟨eps _ _, eps_mem_deg, rfl⟩

abbrev dualFam : Type → Type := fun _ => KObj

noncomputable def dualOC : OpenClosedTCFT ℤ KObj dualFam :=
  ⟨Bool, twoFunctor, twoFunctor_isHSplit⟩

theorem dualOC_μ_not_isIso :
    dval (dualOC.toDGSymmetricMonoidalFunctor.μ KObj.pt KObj.pt) = (2, 0) ∧
      ¬ IsIso (dualOC.toDGSymmetricMonoidalFunctor.μ KObj.pt KObj.pt) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨⟨⟨a, b⟩, h, -⟩⟩
  have h1 : (2 : ℤ) * a = 1 := congrArg Prod.fst h
  omega

theorem dualOC_ring_not_field : ¬ IsField ℤ ∧ ¬ IsUnit (2 : ℤ) := by
  refine ⟨int_not_isField, fun h => ?_⟩
  rcases Int.isUnit_iff.mp h with h2 | h2 <;> omega

end Dual

end OpenClosedTCFTOverInt
