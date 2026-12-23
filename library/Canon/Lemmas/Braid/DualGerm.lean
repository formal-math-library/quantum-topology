import Canon.Lemmas.Braid.OrthoschemeComplex.Proper
import Canon.Lemmas.GarsideBaxter.Garside.GermGroup
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Simples

/-!
# The dual simple elements as a germ, and meets of braids

The simple elements of the dual Garside structure, with the products that are simple again, form a
Garside germ, and the braid group is the group of this germ. So any two braids have a greatest
common lower bound for the prefix order.

## Main results

* `Braid.DualGarside.germ`: the germ of the simple elements.
* `Braid.DualGarside.exists_mulEquiv_germ`: its group is the braid group.
* `Braid.DualGarside.exists_glb`: the meet of two braids.
-/

open GarsideBaxter Braid.DualSimples

namespace Braid.DualGarside

variable {n : ℕ}

/-- The complement of a prefix of a simple element in it. -/
theorem exists_simple_mul_eq {a b : BraidGroup n}
    (ha : a ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hb : b ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    (∃ x : Garside.simples (bandGenerators n) (dualGarside n), a * x = b) ↔ dualPrefixLE a b := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ⟨⟨a⁻¹ * b, ?_⟩, mul_inv_cancel_left _ _⟩⟩
  · rw [dualPrefixLE, ← hx, inv_mul_cancel_left]
    exact x.2.1
  · exact inv_mul_mem_simples hb (one_le_iff.2 ha.1) h (dualPrefixLE_refl b)

/-- The simple elements of the dual Garside structure of the braid group, as a germ. -/
noncomputable def germ (n : ℕ) :
    GarsideGerm (Garside.simples (bandGenerators n) (dualGarside n)) where
  one := ⟨1, mem_simples_iff.2
    ⟨dualPrefixLE_refl 1, one_le_iff.2 (dualGarside_mem_bandSubmonoid n)⟩⟩
  top := ⟨dualGarside n, mem_simples_iff.2
    ⟨one_le_iff.2 (dualGarside_mem_bandSubmonoid n), dualPrefixLE_refl _⟩⟩
  len s := (dualRank (s : BraidGroup n)).toNat
  IsMul a b c := (a : BraidGroup n) * b = c
  unique h h' := Subtype.ext (h.symm.trans h')
  cancel_left h h' := Subtype.ext (mul_left_cancel (h.trans h'.symm))
  cancel_right h h' := Subtype.ext (mul_right_cancel (h.trans h'.symm))
  one_isMul a := one_mul _
  isMul_one a := mul_one _
  assoc := by
    rintro a b c d
    constructor
    · rintro ⟨ab, h, h'⟩
      have e : (a : BraidGroup n) * (b * c) = d := by rw [← h', ← h, mul_assoc]
      exact ⟨⟨b * c, mem_simples_of_mul_mul_eq a.2.1 (mul_mem b.2.1 c.2.1) d.2.2
        (by rw [e, mul_inv_cancel_left])⟩, rfl, e⟩
    · rintro ⟨bc, h, h'⟩
      have e : (a : BraidGroup n) * b * c = d := by rw [← h', ← h, mul_assoc]
      exact ⟨⟨a * b, mem_simples_of_mul_mul_eq (one_mem _) (mul_mem a.2.1 b.2.1)
        (mul_mem c.2.1 d.2.2) (by rw [one_mul, ← mul_assoc, e, mul_inv_cancel_left])⟩, rfl, e⟩
  len_add := by
    rintro a b c h
    have ha : 0 ≤ dualRank (a : BraidGroup n) := toAdd_exponentSum_nonneg a.2.1
    have hb : 0 ≤ dualRank (b : BraidGroup n) := toAdd_exponentSum_nonneg b.2.1
    rw [← h, OrthoschemeComplex.dualRank_mul]
    exact Int.toNat_add ha hb
  eq_one := by
    rintro a h
    exact Subtype.ext (eq_one_of_exponentSum_eq_zero a.2.1
      (le_antisymm (Int.toNat_eq_zero.1 h) (toAdd_exponentSum_nonneg a.2.1)))
  exists_rc a := by
    refine ⟨⟨(a : BraidGroup n)⁻¹ * dualGarside n, a.2.2, ?_⟩, mul_inv_cancel_left _ _⟩
    rw [show ((a : BraidGroup n)⁻¹ * dualGarside n)⁻¹ * dualGarside n =
      (dualGarside n)⁻¹ * a * dualGarside n by group]
    exact dualGarside_inv_conj_mem a.2.1
  exists_lc a := by
    refine ⟨⟨dualGarside n * (a : BraidGroup n)⁻¹, ?_, ?_⟩, inv_mul_cancel_right _ _⟩
    · rw [show dualGarside n * (a : BraidGroup n)⁻¹ =
        dualGarside n * ((a : BraidGroup n)⁻¹ * dualGarside n) * (dualGarside n)⁻¹ by group]
      exact dualGarside_conj_mem a.2.2
    · simpa using a.2.1
  exists_meet a b := by
    obtain ⟨t, ht, -, hta, htb, hmax⟩ := FurtherTheorems.BandWordProblem.exists_meet a.2 b.2
    exact ⟨⟨t, ht⟩, (exists_simple_mul_eq ht a.2).2 hta, (exists_simple_mul_eq ht b.2).2 htb,
      fun e hea heb => (exists_simple_mul_eq e.2 ht).2
        (hmax e e.2 ((exists_simple_mul_eq e.2 a.2).1 hea) ((exists_simple_mul_eq e.2 b.2).1 heb))⟩

/-- The braid group is the group of the germ: an isomorphism takes the generator of a simple element
to this element, and the products of generators to the products of band generators. -/
theorem exists_mulEquiv_germ (n : ℕ) : ∃ e : (germ n).Group ≃* BraidGroup n,
    (∀ s, e ((germ n).gen s) = s) ∧ (germ n).pos.map e.toMonoidHom = bandSubmonoid n := by
  classical
  let f : (germ n).Group →* BraidGroup n := (germ n).lift (fun s => s) fun _ _ _ h => h
  obtain ⟨g, hg⟩ := exists_hom_eqOn_simples (n := n) (G := (germ n).Group)
    (fun x => if hx : x ∈ Garside.simples (bandGenerators n) (dualGarside n) then
      (germ n).gen ⟨x, hx⟩ else 1) fun s hs t ht hst => by
        simp only [hs, ht, hst, dif_pos]
        exact (germ n).gen_mul_gen rfl
  have hgs : ∀ s : Garside.simples (bandGenerators n) (dualGarside n),
      g s = (germ n).gen s := fun s => (hg s.2).trans (dif_pos s.2)
  have hfs : ∀ s, f ((germ n).gen s) = s := (germ n).lift_gen _ _
  have hgf : g.comp f = MonoidHom.id _ := by
    refine PresentedGroup.ext fun s => ?_
    show g (f ((germ n).gen s)) = (germ n).gen s
    rw [hfs, hgs]
  have hfg : f.comp g = MonoidHom.id _ := by
    refine MonoidHom.eq_of_eqOn_dense (closure_bandGenerators_eq_top n) fun x hx => ?_
    obtain ⟨i, j, hij, rfl⟩ := hx
    show f (g _) = _
    rw [hgs ⟨_, band_mem_simples i j⟩, hfs]
    rfl
  refine ⟨MonoidHom.toMulEquiv f g hgf hfg, hfs, ?_⟩
  rw [GarsideGerm.pos_eq_closure, MonoidHom.map_mclosure]
  refine le_antisymm (Submonoid.closure_le.2 ?_) (Submonoid.closure_mono ?_)
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact (hfs s).symm ▸ s.2.1
  · rintro x ⟨i, j, hij, rfl⟩
    exact ⟨_, ⟨⟨_, band_mem_simples i j⟩, rfl⟩, hfs _⟩

/-- **Meets of braids.**  Any two braids have a greatest common lower bound for the prefix order of
the dual structure. -/
theorem exists_glb (g h : BraidGroup n) : ∃ d, dualPrefixLE d g ∧ dualPrefixLE d h ∧
    ∀ e, dualPrefixLE e g → dualPrefixLE e h → dualPrefixLE e d := by
  obtain ⟨φ, -, hφ⟩ := exists_mulEquiv_germ n
  have key : ∀ x y, x⁻¹ * y ∈ (germ n).pos ↔ dualPrefixLE (φ x) (φ y) := fun x y => by
    rw [dualPrefixLE, ← map_inv, ← map_mul, ← hφ]
    exact (Submonoid.mem_map_iff_mem φ.injective).symm
  obtain ⟨d, hd, hd', hmax⟩ := GarsideGerm.exists_glb (φ.symm g) (φ.symm h)
  rw [key, φ.apply_symm_apply] at hd hd'
  refine ⟨φ d, hd, hd', fun e he he' => ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective e
  refine (key x d).1 (hmax x ((key _ _).2 ?_) ((key _ _).2 ?_)) <;> rwa [φ.apply_symm_apply]

end Braid.DualGarside
